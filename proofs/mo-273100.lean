import OMAStatements.S_mo_273100
import Mathlib

namespace OMA.S_mo_273100

noncomputable section

def width (ε x : ℝ) : ℝ := x ^ (1 - ε)

def shortAP (q : ℕ) : Prop :=
  ∃ ε X : ℝ, 0 < ε ∧ ε < 1 ∧ 1 < X ∧
    ∀ x : ℝ, X ≤ x → ∀ b : ℕ, Nat.Coprime b q →
      ∃ p : ℕ, p.Prime ∧ p ≡ b [MOD q] ∧ x < (p : ℝ) ∧ (p : ℝ) < x + width ε x

def gap (z : ℂ) : ℝ := 1 - z.re

def orderL {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q) (z : ℂ) : ℕ :=
  if z = 1 then 0 else analyticOrderNatAt (DirichletCharacter.LFunction ξ) z

def copies {n : ℕ} (z : Fin n → ℂ) (s : ℂ) : ℕ :=
  (Finset.univ.filter fun i => z i = s).card

open scoped Classical in
def localLaw (q : ℕ) [NeZero q] : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (ξ : DirichletCharacter ℂ q) (t : ℝ),
    let a : ℂ := ⟨2, t⟩
    let B := C * Real.log (3 + |t|)
    ∃ (n : ℕ) (z : Fin n → ℂ) (E : ℂ → ℂ),
      (n : ℝ) ≤ B ∧
      (∀ u : ℂ, copies z u = if ‖u - a‖ ≤ 7 / 4 then orderL ξ u else 0) ∧
      ∀ s : ℂ, ‖s - a‖ ≤ 3 / 2 →
        AnalyticAt ℂ E s ∧ ‖E s‖ ≤ B ∧
        (s ≠ 1 → DirichletCharacter.LFunction ξ s ≠ 0 →
          deriv (DirichletCharacter.LFunction ξ) s / DirichletCharacter.LFunction ξ s =
            (∑ i, (s - z i)⁻¹) - (if ξ = 1 then (s - 1)⁻¹ else 0) + E s)

def region (q : ℕ) [NeZero q] : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (ξ : DirichletCharacter ℂ q) (Y : ℝ), 3 ≤ Y →
    ∀ u : ℂ, 0 < orderL ξ u → 1 / 2 ≤ u.re → |u.im| ≤ Y →
      c ≤ gap u * Real.log Y

def nearList {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q)
    (δ Y : ℝ) {n : ℕ} (z : Fin n → ℂ) : Prop :=
  (∀ u : ℂ, copies z u ≤ orderL ξ u) ∧
  Monotone (fun i => gap (z i)) ∧
  ∀ i, 0 < orderL ξ (z i) ∧ 1 / 2 ≤ (z i).re ∧ |(z i).im| ≤ Y ∧ gap (z i) ≤ δ

def density (q : ℕ) [NeZero q] : Prop :=
  ∃ A C δ Y₀ : ℝ, 0 < A ∧ 0 < C ∧ 0 < δ ∧ δ < 1 / 4 ∧
    ∀ Y : ℝ, Y₀ ≤ Y → ∀ (ξ : DirichletCharacter ℂ q) (n : ℕ) (z : Fin n → ℂ),
      nearList ξ δ Y z → ∀ i : Fin n,
        (i.val : ℝ) + 1 ≤ C * Real.exp (A * (gap (z i) * Real.log Y))

def bump (u : ℝ) : ℝ :=
  if 0 < u ∧ u < 1 then 2772 * (u * (1 - u)) ^ 5 else 0

def primeMass (q b : ℕ) (ε x : ℝ) : ℝ :=
  ∑ p ∈ Finset.range (⌊x + width ε x⌋₊ + 1),
    if p.Prime ∧ p ≡ b [MOD q] ∧ x < (p : ℝ) ∧ (p : ℝ) < x + width ε x
    then Real.log p * bump (((p : ℝ) - x) / width ε x) else 0

def budget (q : ℕ) : ℝ := 1 / (2 * ((q : ℝ) + 1))

def height (ε x : ℝ) : ℝ := Real.exp (3 * ε * Real.log x)

def explicitBound (q : ℕ) [NeZero q] : Prop :=
  ∀ δ ε : ℝ, 0 < δ → δ < 1 / 4 → 0 < ε → ε < 1 / 100 → ε < δ / 4 →
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ b : ℕ, Nat.Coprime b q →
      ∃ (ξ : DirichletCharacter ℂ q) (n : ℕ) (z : Fin n → ℂ),
        nearList ξ δ (height ε x) z ∧
        width ε x * (budget q - ∑ i, Real.exp (-(gap (z i) * Real.log x))) ≤
          primeMass q b ε x

def powerSum : Prop :=
  ∀ (n M : ℕ), 1 ≤ n → n ≤ M → ∀ w : Fin n → ℂ, (∀ i, ‖w i‖ ≤ 1) →
    (∃ i, 1 / 4 < ‖w i‖) → ∃ k : ℕ, M ≤ k ∧ k < M + n ∧
      Real.exp (-21 * (M : ℝ)) ≤ ‖∑ i, w i ^ k‖

def tailTerm {q : ℕ} (ξ : DirichletCharacter ℂ q) (η T : ℝ)
    (j : ℕ) (t : ℝ) (n : ℕ) : ℂ :=
  if T ^ 4 < (n : ℝ) then
    let u := η * Real.log n
    let a : ℝ := η * ArithmeticFunction.vonMangoldt n / n * Real.exp (-u) *
      u ^ j / j.factorial
    ξ (n : ZMod q) * a * Complex.exp (-(t : ℂ) * Complex.I * Real.log n)
  else 0

def tailMS (q : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (ξ : DirichletCharacter ℂ q) (η T : ℝ),
    0 < η → η ≤ 1 / 4 → 3 ≤ T → ∀ j : ℕ,
      (∀ t : ℝ, Summable (tailTerm ξ η T j t)) ∧
      Continuous (fun t : ℝ => ∑' n, tailTerm ξ η T j t n) ∧
      (∫ t in (-2 * T)..(2 * T), ‖∑' n, tailTerm ξ η T j t n‖ ^ 2) ≤ C * η * 2 ^ j

section
open DirichletCharacter Filter Topology
open scoped Classical

variable {q : ℕ} [NeZero q]

private theorem orderL_left {ξ : DirichletCharacter ℂ q} {u : ℂ}
    (hu : 0 < orderL ξ u) : u.re < 1 := by
  by_contra! hr
  unfold orderL at hu
  split at hu
  · simp at hu
  next h =>
    exact LFunction_ne_zero_of_one_le_re ξ (Or.inr h) hr
      (apply_eq_zero_of_analyticOrderNatAt_ne_zero hu.ne')

private theorem copies_pos {n : ℕ} {z : Fin n → ℂ} {u : ℂ} :
    0 < copies z u ↔ ∃ i, z i = u := by
  simp [copies, Finset.card_pos, Finset.Nonempty]

private theorem near_center (u : ℂ) (hr : 1 / 2 ≤ u.re) (hl : u.re ≤ 1) :
    ‖u - (⟨2, u.im⟩ : ℂ)‖ ≤ 3 / 2 := by
  rw [show u - (⟨2, u.im⟩ : ℂ) = ↑(u.re - 2) by apply Complex.ext <;> simp,
    Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

private def llList (ξ : DirichletCharacter ℂ q) (t : ℝ) {n : ℕ}
    (z : Fin n → ℂ) : Prop :=
  ∀ u : ℂ, copies z u = if ‖u - (⟨2, t⟩ : ℂ)‖ ≤ 7 / 4 then orderL ξ u else 0

private theorem llList.left {ξ : DirichletCharacter ℂ q} {t : ℝ} {n : ℕ}
    {z : Fin n → ℂ} (hz : llList ξ t z) (i : Fin n) : (z i).re < 1 := by
  have hp : 0 < copies z (z i) := copies_pos.mpr ⟨i, rfl⟩
  rw [hz (z i)] at hp
  split at hp
  · exact orderL_left hp
  · simp at hp

private theorem low_height (hl : localLaw q) :
    ∃ d : ℝ, 0 < d ∧ ∀ (ξ : DirichletCharacter ℂ q) (u : ℂ),
      0 < orderL ξ u → 1 / 2 ≤ u.re → |u.im| ≤ 1 / 4 → d ≤ gap u := by
  obtain ⟨C, _, h⟩ := hl
  suffices ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∀ (ξ : DirichletCharacter ℂ q) (u : ℂ),
      0 < orderL ξ u → 1 / 2 ≤ u.re → |u.im| ≤ 1 / 4 → d ≤ gap u by
    exact ((show ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), 0 < d from self_mem_nhdsWithin).and this).exists
  apply eventually_all.mpr
  intro ξ
  obtain ⟨n, z, _, _, hz, _⟩ := h ξ 0
  change llList ξ 0 z at hz
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∀ i, d ≤ gap (z i) := by
    refine eventually_all.mpr fun i => ?_
    exact (eventually_le_nhds (sub_pos.mpr (hz.left i))).filter_mono nhdsWithin_le_nhds
  filter_upwards [hsmall] with d hd u hu hr hi
  have hdist : ‖u - (⟨2, 0⟩ : ℂ)‖ ≤ 7 / 4 := by
    have he : (⟨2, u.im⟩ : ℂ) - (⟨2, 0⟩ : ℂ) = (u.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    have hh := dist_triangle u (⟨2, u.im⟩ : ℂ) (⟨2, 0⟩ : ℂ)
    simp only [dist_eq_norm] at hh
    rw [he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at hh
    linarith [near_center u hr (orderL_left hu).le]
  obtain ⟨i, rfl⟩ := copies_pos.mp (show 0 < copies z u by rw [hz u, if_pos hdist]; exact hu)
  exact hd i

private theorem llList.lower {ξ : DirichletCharacter ℂ q} {t v : ℝ} {n : ℕ}
    {z : Fin n → ℂ} (hz : llList ξ t z) (hv : 0 < v) (i : Fin n) :
    0 ≤ (((⟨1+v, t⟩ : ℂ) - z i)⁻¹).re := by
  rw [Complex.inv_re]
  exact div_nonneg (by simp; linarith [hz.left i]) (Complex.normSq_nonneg _)

private theorem llList.kept {ξ : DirichletCharacter ℂ q} {v : ℝ} {n : ℕ} {u : ℂ}
    {z : Fin n → ℂ} (hz : llList ξ u.im z) (hv : 0 < v)
    (hu : 0 < orderL ξ u) (hr : 1 / 2 ≤ u.re) :
    1 / (v + gap u) ≤ ∑ i, (((⟨1+v, u.im⟩ : ℂ) - z i)⁻¹).re := by
  have hdist : ‖u - (⟨2, u.im⟩ : ℂ)‖ ≤ 7 / 4 :=
    (near_center u hr (orderL_left hu).le).trans (by norm_num)
  obtain ⟨i, hi⟩ := copies_pos.mp (show 0 < copies z u by rw [hz u, if_pos hdist]; exact hu)
  apply le_trans _ (Finset.single_le_sum (fun j _ => hz.lower hv j) (Finset.mem_univ i))
  rw [hi, show (⟨1+v, u.im⟩ : ℂ) - u = ↑(v + gap u) by apply Complex.ext <;> simp [gap] <;> ring,
    ← Complex.ofReal_inv, Complex.ofReal_re, one_div]

private def llD (ξ : DirichletCharacter ℂ q) (v t : ℝ) : ℝ :=
  let s : ℂ := ⟨1+v, t⟩
  (-(deriv (LFunction ξ) s / LFunction ξ s)).re

private theorem from_list {C : ℝ} (h : ∀ (ξ : DirichletCharacter ℂ q) (t : ℝ),
    let a : ℂ := ⟨2, t⟩
    let B := C * Real.log (3 + |t|)
    ∃ (n : ℕ) (z : Fin n → ℂ) (E : ℂ → ℂ),
      (n : ℝ) ≤ B ∧ llList ξ t z ∧
      ∀ s : ℂ, ‖s - a‖ ≤ 3 / 2 →
        AnalyticAt ℂ E s ∧ ‖E s‖ ≤ B ∧
        (s ≠ 1 → LFunction ξ s ≠ 0 →
          deriv (LFunction ξ) s / LFunction ξ s =
            (∑ i, (s - z i)⁻¹) - (if ξ = 1 then (s - 1)⁻¹ else 0) + E s))
    (ξ : DirichletCharacter ℂ q) {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1) (t : ℝ)
    (X P : ℝ) (hp : 0 < P) (hb : (((⟨1+v,t⟩ : ℂ) - 1)⁻¹).re ≤ P)
    (hX : ∀ {n} {z : Fin n → ℂ}, llList ξ t z →
      X ≤ ∑ i, (((⟨1+v,t⟩ : ℂ) - z i)⁻¹).re) :
    llD ξ v t ≤ P - X + C * Real.log (3 + |t|) := by
  let s : ℂ := ⟨1+v,t⟩
  have hs : s ≠ 1 := fun he => by
    have : s.re = (1 : ℂ).re := congrArg Complex.re he
    simp [s] at this
    linarith
  have hd : ‖s - (⟨2,t⟩ : ℂ)‖ ≤ 3 / 2 := by
    rw [show s - (⟨2,t⟩ : ℂ) = ↑(1+v-2 : ℝ) by apply Complex.ext <;> simp [s],
      Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  obtain ⟨n,z,E,_,hz,he⟩ := h ξ t
  obtain ⟨_,hE,hd'⟩ := he s hd
  have hb' : (if ξ = 1 then (s - 1)⁻¹ else 0 : ℂ).re ≤ P := by
    split
    · exact hb
    · exact hp.le
  have hx := hX hz
  change (-(deriv (LFunction ξ) s / LFunction ξ s)).re ≤ _
  rw [hd' hs (LFunction_ne_zero_of_one_le_re ξ (Or.inr hs) (by simp [s]; exact hv.le)),
    Complex.neg_re, Complex.add_re, Complex.sub_re, Complex.re_sum]
  change (∑ i, ((s - z i)⁻¹).re) ≥ X at hx
  linarith only [hx, hb', hE, (abs_le.mp (Complex.abs_re_le_norm (E s))).1]

private theorem pole_far {v t : ℝ} (ht : 1 / 4 ≤ |t|) :
    (((⟨1+v,t⟩ : ℂ) - 1)⁻¹).re ≤ 4 := by
  apply (Complex.re_le_norm _).trans
  rw [norm_inv, inv_le_comm₀ _ (by norm_num : (0:ℝ) < 4)]
  · exact le_trans (by norm_num : (4:ℝ)⁻¹ ≤ 1 / 4)
      (ht.trans (by simpa using Complex.abs_im_le_norm ((⟨1+v,t⟩ : ℂ) - 1)))
  · exact lt_of_lt_of_le (by linarith : 0 < |t|)
      (by simpa using Complex.abs_im_le_norm ((⟨1+v,t⟩ : ℂ) - 1))

private theorem crude_log {Y t : ℝ} (hY : 3 ≤ Y) (ht : |t| ≤ 2 * Y) :
    Real.log (3 + |t|) ≤ 2 * Real.log Y := by
  rw [← show Real.log (Y^2) = 2 * Real.log Y by rw [Real.log_pow]; norm_num]
  exact Real.log_le_log (by positivity) (by nlinarith)

private theorem derive_gap {v g K L : ℝ} (hK : 0 < K) (hL : 0 < L)
    (hv : v = 1 / (2 * K * L)) (hg : 0 < g)
    (h : 4 * (1 / (v + g)) ≤ 3 * (1 / v) + K * L) :
    1 / (14 * K) ≤ g * L := by
  have hv' : 0 < v := by rw [hv]; positivity
  have hv2 : K * L = (1 / v) / 2 := by rw [hv]; field_simp
  rw [hv2] at h
  have h1 : 8 / (v+g) ≤ 7 / v := by
    rw [show 8 / (v+g) = 8 * (1 / (v+g)) by ring, show 7/v = 7 * (1/v) by ring]
    linarith only [h]
  have h2 : v ≤ 7 * g := by linarith [(div_le_div_iff₀ (by positivity : 0 < v+g) hv').mp h1]
  rw [hv, div_le_iff₀ (by positivity)] at h2
  rw [div_le_iff₀ (by positivity)]
  linarith

private theorem ll_region (hl : localLaw q)
    (hpos : ∀ (ξ : DirichletCharacter ℂ q) (v t : ℝ), 0 < v →
      0 ≤ 3 * llD (1 : DirichletCharacter ℂ q) v 0 + 4 * llD ξ v t +
        llD (ξ ^ 2) v (2*t)) : region q := by
  obtain ⟨d,hd,hd'⟩ := low_height hl
  obtain ⟨C,hC,h⟩ := hl
  have hl3 := Real.log_pos (show (1:ℝ) < 3 by norm_num)
  let K := 20 / Real.log 3 + 16 * C
  have hK : 0 < K := by unfold K; positivity
  refine ⟨min (d * Real.log 3) (1 / (14 * K)), lt_min (by positivity) (by positivity), ?_⟩
  intro ξ Y hY u hu hr hi
  have h3 := Real.log_le_log (by norm_num) hY
  have hL := hl3.trans_le h3
  by_cases ht : |u.im| ≤ 1 / 4
  · apply le_trans (min_le_left _ _)
    exact mul_le_mul (hd' ξ u hu hr ht) h3 hl3.le (hd.le.trans (hd' ξ u hu hr ht))
  apply le_trans (min_le_right _ _)
  have h20 : 20 + 16 * C * Real.log Y ≤ K * Real.log Y := by
    unfold K
    rw [add_mul]
    suffices 20 ≤ 20 / Real.log 3 * Real.log Y by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hl3]
    linarith
  have hge : 20 ≤ K * Real.log Y :=
    (le_add_of_nonneg_right (by positivity)).trans h20
  let v := 1 / (2 * K * Real.log Y)
  have hv : 0 < v := by unfold v; positivity
  have hv' : v ≤ 1 := by
    unfold v
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h0 := from_list h (1 : DirichletCharacter ℂ q) hv hv' 0 0 (1 / v)
    (by positivity) (by
      rw [show ((⟨1+v,0⟩ : ℂ) - 1) = (v:ℂ) by apply Complex.ext <;> simp,
        ← Complex.ofReal_inv, Complex.ofReal_re, one_div])
    (fun hz => Finset.sum_nonneg fun i _ => hz.lower hv i)
  have h1 := from_list h ξ hv hv' u.im (1 / (v + gap u)) 4 (by norm_num)
    (pole_far (le_of_not_ge ht)) (fun hz => hz.kept hv hu hr)
  have h2 := from_list h (ξ ^ 2) hv hv' (2*u.im) 0 4 (by norm_num)
    (pole_far (by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith))
    (fun hz => Finset.sum_nonneg fun i _ => hz.lower hv i)
  have herr (t : ℝ) (ht' : |t| ≤ 2 * Y) :
      C * Real.log (3 + |t|) ≤ 2 * C * Real.log Y := by
    linarith only [mul_le_mul_of_nonneg_left (crude_log hY ht') hC.le]
  apply derive_gap (g := gap u) (v := v) hK hL rfl (sub_pos.mpr (orderL_left hu))
  -- Use the same error bound at all three heights before taking the weighted sum.
  have h0' := h0.trans (add_le_add le_rfl (herr 0 (by rw [abs_zero]; linarith)))
  have h1' := h1.trans (add_le_add le_rfl (herr u.im (by linarith)))
  have h2' := h2.trans (add_le_add le_rfl (herr (2*u.im)
    (by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)))
  have hsum := (hpos ξ v u.im hv).trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h0' (by norm_num : (0:ℝ) ≤ 3))
    (mul_le_mul_of_nonneg_left h1' (by norm_num : (0:ℝ) ≤ 4))) h2')
  refine le_trans ?_ (add_le_add (le_refl (3 * (1 / v))) h20)
  rw [← sub_nonneg]
  convert hsum using 1 <;> ring

private theorem ll_triangle (w : ℂ) (hw : ‖w‖ ≤ 1) :
    0 ≤ 3 + 4 * w.re + (w^2).re := by
  have h : w.re * w.re + w.im * w.im ≤ 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]
    exact pow_le_one₀ (norm_nonneg _) hw
  rw [sq, Complex.mul_re]
  nlinarith [sq_nonneg (1 + w.re)]

private theorem ll_series {v : ℝ} (hv : 0 < v) (ξ : DirichletCharacter ℂ q) (t : ℝ) :
    HasSum (fun n => (LSeries.term (fun n => ξ (n : ZMod q) *
      (ArithmeticFunction.vonMangoldt n : ℂ)) ⟨1+v,t⟩ n).re) (llD ξ v t) := by
  have hs : 1 < (⟨1+v,t⟩ : ℂ).re := by simp [hv]
  let f : ℕ → ℂ := (fun n : ℕ => ξ (n : ZMod q)) *
    (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))
  let s : ℂ := ⟨1+v,t⟩
  have h : HasSum (LSeries.term f s) (LSeries f s) :=
    (LSeriesSummable_twist_vonMangoldt ξ hs).hasSum
  unfold f at h
  rw [LSeries_twist_vonMangoldt_eq ξ hs, ← deriv_LFunction_eq_deriv_LSeries ξ hs,
    ← LFunction_eq_LSeries ξ hs, neg_div] at h
  exact Complex.hasSum_re h

private theorem ll_term {v t : ℝ} (ξ : DirichletCharacter ℂ q) (n : ℕ) :
    let A := fun (χ : DirichletCharacter ℂ q) (u : ℝ) =>
      (LSeries.term (fun n => χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ))
        ⟨1+v,u⟩ n).re
    0 ≤ 3 * A 1 0 + 4 * A ξ t + A (ξ^2) (2*t) := by
  dsimp only
  by_cases hn : n = 0
  · simp [hn, LSeries.term]
  simp only [LSeries.term, if_neg hn]
  by_cases hu : IsUnit (n : ZMod q)
  case neg =>
    have hz (χ : DirichletCharacter ℂ q) := MulChar.map_nonunit χ hu
    simp [hz]
  let R : ℝ := ArithmeticFunction.vonMangoldt n * Real.exp (-(Real.log n * (1+v)))
  let W : ℝ → ℂ := fun u => Complex.exp (↑(-(Real.log n * u)) * Complex.I)
  have he (χ : DirichletCharacter ℂ q) (u : ℝ) :
      χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) /
        (n : ℂ) ^ (⟨1+v,u⟩ : ℂ) = ↑R * (χ (n : ZMod q) * W u) := by
    have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn
    rw [div_eq_mul_inv, Complex.cpow_def_of_ne_zero hn', ← Complex.exp_neg]
    have hlog : Complex.log n = (Real.log n : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity)]
    rw [hlog, show -((Real.log n:ℂ) * (⟨1+v,u⟩ : ℂ)) =
        ↑(-(Real.log n * (1+v))) + ↑(-(Real.log n * u)) * Complex.I by
          apply Complex.ext <;> simp <;> ring, Complex.exp_add]
    unfold R W
    push_cast
    ring
  let w := ξ (n : ZMod q) * W t
  have hw : ‖w‖ ≤ 1 := by
    unfold w W
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact DirichletCharacter.norm_le_one _ _
  have e2 : (ξ ^ 2) (n : ZMod q) * W (2*t) = w^2 := by
    have hW : W (2*t) = (W t)^2 := by
      unfold W
      rw [sq, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hW, sq, MulChar.mul_apply]
    unfold w
    ring
  rw [he, he, he, e2, MulChar.one_apply hu, show W 0 = 1 by simp [W], one_mul,
    mul_one, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have hr : 0 ≤ R := mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.exp_pos _).le
  change 0 ≤ 3 * R + 4 * (R * w.re) + R * (w^2).re
  linarith only [mul_nonneg hr (ll_triangle w hw)]

private theorem ll_pos (ξ : DirichletCharacter ℂ q) (v t : ℝ) (hv : 0 < v) :
    0 ≤ 3 * llD (1 : DirichletCharacter ℂ q) v 0 + 4 * llD ξ v t +
      llD (ξ ^ 2) v (2*t) := by
  have h := (((ll_series hv (1 : DirichletCharacter ℂ q) 0).mul_left 3).add
    ((ll_series hv ξ t).mul_left 4)).add (ll_series hv (ξ^2) (2*t))
  exact h.nonneg (fun n => ll_term (v := v) (t := t) ξ n)

private theorem ll_implies (hl : localLaw q) : region q := ll_region hl ll_pos

open Metric
open scoped ComplexConjugate

private def llR : ℝ := 15 / 8

private def llFactor (a u s : ℂ) : ℂ :=
  ((llR:ℂ)^2 - conj (u - a) * (s - a)) / (llR:ℂ)

private theorem llR_pos : 0 < llR := by norm_num [llR]

private theorem llFactor_norm (a u s : ℂ) (hu : ‖u-a‖ ≤ 7/4)
    (hs : s ∈ closedBall a llR) : 1/8 ≤ ‖llFactor a u s‖ := by
  have hp := llR_pos
  have hs' : ‖s-a‖ ≤ llR := by simpa [mem_closedBall, dist_eq_norm] using hs
  unfold llFactor
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
    le_div_iff₀ hp]
  apply le_trans _ (norm_sub_norm_le _ _)
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, norm_mul,
    Complex.norm_conj]
  have h1 := mul_le_mul hu hs' (norm_nonneg _) (by norm_num)
  unfold llR at *
  linarith

private theorem llFactor_ne {a u s : ℂ} (hu : ‖u-a‖ ≤ 7/4)
    (hs : s ∈ closedBall a llR) : llFactor a u s ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/8).trans_le (llFactor_norm a u s hu hs))

private theorem llFactor_boundary {a s : ℂ} (u : ℂ) (hs : s ∈ sphere a llR) :
    ‖llFactor a u s‖ = ‖s - u‖ := by
  have hp := llR_pos
  have hh : ‖s-a‖ = llR := by simpa [mem_sphere, dist_eq_norm] using hs
  rw [llFactor, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
    div_eq_iff hp.ne', ← hh, ← norm_mul]
  have he : (↑‖s-a‖:ℂ)^2 = conj (s-a) * (s-a) := by
    rw [← Complex.ofReal_pow, Complex.sq_norm]
    apply Complex.ext <;> simp [Complex.normSq_apply] <;> ring
  rw [he, ← sub_mul, ← map_sub, show s - a - (u - a) = s - u by ring, norm_mul,
    Complex.norm_conj, norm_mul]

private theorem llFactor_center (a u : ℂ) : llFactor a u a = (llR:ℂ) := by
  have h : (llR:ℂ) ≠ 0 := by exact_mod_cast llR_pos.ne'
  simp [llFactor, sq, h]

private theorem llFactor_analytic (a u s : ℂ) : AnalyticAt ℂ (llFactor a u) s := by
  unfold llFactor
  fun_prop (disch := exact_mod_cast llR_pos.ne')

private theorem ll_dslope_apply (f : ℂ → ℂ) (a w : ℂ) :
    (w-a) * dslope f a w = f w - f a := by
  exact sub_smul_dslope f a w

private theorem ll_dslope {f : ℂ → ℂ} {w : ℂ} (a : ℂ) (hf : AnalyticAt ℂ f w) :
    AnalyticAt ℂ (dslope f a) w := by
  by_cases h : w = a
  · subst w
    obtain ⟨p,hp⟩ := hf
    exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
  have he : dslope f a =ᶠ[𝓝 w] fun x => (f x - f a) / (x-a) := by
    filter_upwards [eventually_ne_nhds h] with x hx
    rw [dslope_of_ne _ hx, slope_def_field]
  have hn : AnalyticAt ℂ (fun x => f x - f a) w := hf.sub analyticAt_const
  have hd : AnalyticAt ℂ (fun x : ℂ => x-a) w := analyticAt_id.sub analyticAt_const
  exact (hn.div hd (sub_ne_zero.mpr h)).congr he.symm

private theorem ll_max {f : ℂ → ℂ} {a : ℂ} {r M : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall a r)) (hb : ∀ w ∈ sphere a r, ‖f w‖ ≤ M)
    {s : ℂ} (hs : s ∈ closedBall a r) : ‖f s‖ ≤ M := by
  have hdc : DiffContOnCl ℂ f (closedBall a r) :=
    ⟨hf.differentiableOn, by rw [isClosed_closedBall.closure_eq]; exact hf.continuousOn⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall hdc
    (fun w hw => hb w ?_) (subset_closure hs)
  have hw' : w ∈ closure (closedBall a r) ∧ w ∉ interior (closedBall a r) := hw
  rw [isClosed_closedBall.closure_eq] at hw'
  exact mem_sphere.mpr (le_antisymm (mem_closedBall.mp hw'.1)
    (le_of_not_gt fun h => hw'.2 (mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball.mpr h)) ball_subset_closedBall))))


private def llOutput (a : ℂ) (f : ℂ → ℂ) (n : ℕ) : Prop :=
  ∃ (z : Fin n → ℂ) (H : ℂ → ℂ),
    (∀ i, ‖z i - a‖ ≤ 7/4) ∧
    AnalyticOnNhd ℂ H (closedBall a llR) ∧
    (∀ s : ℂ, ‖s-a‖ ≤ 7/4 → H s ≠ 0) ∧
    ∀ s ∈ closedBall a llR, f s = (∏ i, (s - z i)) * H s

private theorem llOutput_step {a u : ℂ} {f g : ℂ → ℂ} {n : ℕ}
    (hu : ‖u-a‖ ≤ 7/4)
    (he : ∀ s, (s - u) * g s = f s * llFactor a u s)
    (hg : llOutput a g n) : llOutput a f (n+1) := by
  obtain ⟨z,H,hz,hH,hn,heq⟩ := hg
  refine ⟨Fin.cons u z, fun s => H s / llFactor a u s, ?_, ?_, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa using hu
    | succ i => simpa using hz i
  · exact fun s hs => (hH s hs).div (llFactor_analytic _ _ _) (llFactor_ne hu hs)
  · intro s hs
    exact div_ne_zero (hn s hs) (llFactor_ne hu
      (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hs.trans (by norm_num [llR]))))
  · intro s hs
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hne := llFactor_ne hu hs
    rw [← mul_div_assoc, eq_div_iff hne, ← he, heq s hs]
    ring

private theorem llOutput_base {a : ℂ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall a llR))
    (hn : ∀ s, ‖s-a‖ ≤ 7/4 → f s ≠ 0) : llOutput a f 0 :=
  ⟨Fin.elim0, f, fun i => Fin.elim0 i, hf, hn, by simp⟩

private theorem ll_step {a u : ℂ} {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall a llR))
    (hu : ‖u-a‖ ≤ 7/4) (hfu : f u = 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall a llR) ∧
      (∀ s, (s - u) * g s = f s * llFactor a u s) ∧
      (∀ s ∈ sphere a llR, ‖g s‖ = ‖f s‖) ∧
      (15/14) * ‖f a‖ ≤ ‖g a‖ := by
  let g := fun s => dslope f u s * llFactor a u s
  have he (s : ℂ) : (s-u) * g s = f s * llFactor a u s := by
    dsimp [g]
    rw [← mul_assoc, ll_dslope_apply, hfu, sub_zero]
  refine ⟨g, ?_, he, ?_, ?_⟩
  · intro s hs
    apply AnalyticAt.mul _ (llFactor_analytic _ _ _)
    exact ll_dslope u (hf s hs)
  · intro s hs
    have hsu : s ≠ u := by
      rintro rfl
      rw [mem_sphere, dist_eq_norm] at hs
      unfold llR at hs
      linarith
    have h1 := congrArg norm (he s)
    rw [norm_mul (s-u) (g s), norm_mul (f s) (llFactor a u s), llFactor_boundary u hs, mul_comm ‖f s‖] at h1
    exact mul_left_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hsu)) h1
  · have h1 := congrArg norm (he a)
    rw [norm_mul (a-u) (g a), norm_mul (f a) (llFactor a u a), llFactor_center, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos llR_pos, norm_sub_rev a u] at h1
    unfold llR at h1
    linarith [mul_le_mul_of_nonneg_right hu (norm_nonneg (g a))]

private theorem ll_factor {a : ℂ} {M : ℝ} (k : ℕ) (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (closedBall a llR))
    (hb : ∀ s ∈ sphere a llR, ‖f s‖ ≤ M)
    (ha : M < (15/14)^k * ‖f a‖) :
    ∃ n : ℕ, n ≤ k ∧ llOutput a f n := by
  induction k generalizing f with
  | zero =>
    rw [pow_zero, one_mul] at ha
    exact (ha.not_ge (ll_max hf hb (mem_closedBall_self llR_pos.le))).elim
  | succ k ih =>
    by_cases hn : ∀ u, ‖u-a‖ ≤ 7/4 → f u ≠ 0
    · exact ⟨0, Nat.zero_le _, llOutput_base hf hn⟩
    push Not at hn
    obtain ⟨u, hu, hfu⟩ := hn
    obtain ⟨g,hg,he,hb',hc⟩ := ll_step hf hu hfu
    have ha' : M < (15/14)^k * ‖g a‖ := by
      rw [pow_succ, mul_assoc] at ha
      exact ha.trans_le (mul_le_mul_of_nonneg_left hc (by positivity))
    obtain ⟨n,hn,hout⟩ := ih g hg (fun s hs => (hb' s hs).le.trans (hb s hs)) ha'
    exact ⟨n+1, Nat.succ_le_succ hn, llOutput_step hu he hout⟩

private theorem ll_ld_congr {f g : ℂ → ℂ} {s : ℂ}
    (he : f =ᶠ[𝓝 s] g) : logDeriv f s = logDeriv g s := by
  change deriv f s / f s = deriv g s / g s
  rw [he.deriv_eq, he.eq_of_nhds]

private theorem ll_ld_mul (f g : ℂ → ℂ) {s : ℂ} (hf : f s ≠ 0) (hg : g s ≠ 0)
    (hdf : DifferentiableAt ℂ f s) (hdg : DifferentiableAt ℂ g s) :
    logDeriv (f*g) s = logDeriv f s + logDeriv g s := by
  exact logDeriv_mul s hf hg hdf hdg

private theorem ll_ld_sub (s u : ℂ) : logDeriv (fun w => w - u) s = (s-u)⁻¹ := by
  change deriv (fun w => w-u) s / (s-u) = _
  rw [((hasDerivAt_id' s).sub_const u).deriv, one_div]

private theorem ll_prod_analytic {n : ℕ} (z : Fin n → ℂ) (s : ℂ) :
    AnalyticAt ℂ (fun w => ∏ i, (w - z i)) s := by
  fun_prop

private theorem ll_order_lin (s u : ℂ) :
    analyticOrderAt (fun w => w-u) s = if u = s then 1 else 0 := by
  split
  next h =>
    subst u
    exact analyticOrderAt_id_sub_const_self
  next h =>
    exact analyticOrderAt_id_sub_const_of_ne (Ne.symm h)

private theorem ll_order_prod {n : ℕ} (z : Fin n → ℂ) (s : ℂ) :
    analyticOrderAt (fun w => ∏ i, (w - z i)) s = (copies z s : ENat) := by
  induction n with
  | zero =>
    simp [copies, analyticOrderAt_eq_zero]
  | succ n ih =>
    have he : (fun w => ∏ i, (w - z i)) =
        (fun w => w - z 0) * (fun w => ∏ i : Fin n, (w - z i.succ)) := by
      ext w : 1
      rw [Fin.prod_univ_succ, Pi.mul_apply]
    have han : AnalyticAt ℂ (fun w : ℂ => w - z 0) s := analyticAt_id.sub analyticAt_const
    rw [he, analyticOrderAt_mul han
      (ll_prod_analytic (fun i : Fin n => z i.succ) s), ll_order_lin, ih]
    simp only [copies, ← Finset.sum_boole, Fin.sum_univ_succ]

private theorem ll_order {a : ℂ} {f H : ℂ → ℂ} {n : ℕ} {z : Fin n → ℂ}
    (hz : ∀ i, ‖z i - a‖ ≤ 7/4)
    (hH : AnalyticOnNhd ℂ H (closedBall a llR))
    (hn : ∀ s, ‖s-a‖ ≤ 7/4 → H s ≠ 0)
    (heq : ∀ s ∈ closedBall a llR, f s = (∏ i, (s - z i)) * H s) (u : ℂ) :
    copies z u = if ‖u - a‖ ≤ 7/4 then analyticOrderNatAt f u else 0 := by
  split
  next hu =>
    have hm : u ∈ ball a llR := mem_ball.mpr (by rw [dist_eq_norm]; exact hu.trans_lt (by norm_num [llR]))
    have he : f =ᶠ[𝓝 u] (fun s => ∏ i, (s - z i)) * H :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hm) fun w hw => heq w (ball_subset_closedBall hw)
    rw [analyticOrderNatAt, analyticOrderAt_congr he, analyticOrderAt_mul (ll_prod_analytic z u)
      (hH u (ball_subset_closedBall hm)), ll_order_prod,
      (hH u (ball_subset_closedBall hm)).analyticOrderAt_eq_zero.mpr (hn u hu)]
    simp
  next hu =>
    by_contra hc
    obtain ⟨i,rfl⟩ := copies_pos.mp (Nat.pos_of_ne_zero hc)
    exact hu (hz i)

private theorem ll_log_prod {n : ℕ} (z : Fin n → ℂ) (s : ℂ)
    (hn : (∏ i, (s - z i)) ≠ 0) :
    logDeriv (fun w => ∏ i, (w - z i)) s = ∑ i, (s - z i)⁻¹ := by
  have hd (i : Fin n) (_ : i ∈ Finset.univ) :
      DifferentiableAt ℂ (fun w => w - z i) s := by fun_prop
  have h0 : ∀ i ∈ Finset.univ, s - z i ≠ 0 := Finset.prod_ne_zero_iff.mp hn
  rw [logDeriv_prod (f := fun i w => w - z i) h0 hd]
  exact Finset.sum_congr rfl fun i _ => ll_ld_sub s (z i)

private theorem ll_log {a : ℂ} {f H : ℂ → ℂ} {n : ℕ} {z : Fin n → ℂ}
    (hH : AnalyticOnNhd ℂ H (closedBall a llR))
    (heq : ∀ s ∈ closedBall a llR, f s = (∏ i, (s - z i)) * H s)
    (s : ℂ) (hs : ‖s-a‖ ≤ 3/2) (hf : f s ≠ 0) :
    logDeriv f s = (∑ i, (s - z i)⁻¹) + logDeriv H s := by
  have hm : s ∈ ball a llR := mem_ball.mpr (by rw [dist_eq_norm]; exact hs.trans_lt (by norm_num [llR]))
  have he : f =ᶠ[𝓝 s] (fun w => ∏ i, (w - z i)) * H :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hm) fun w hw => heq w (ball_subset_closedBall hw)
  rw [heq s (ball_subset_closedBall hm), mul_ne_zero_iff] at hf
  rw [ll_ld_congr he, ll_ld_mul (fun w => ∏ i, (w - z i)) H hf.1 hf.2
    (ll_prod_analytic z s).differentiableAt (hH s (ball_subset_closedBall hm)).differentiableAt,
    ll_log_prod z s hf.1]

private theorem ll_upper {a : ℂ} {f H : ℂ → ℂ} {n : ℕ} {z : Fin n → ℂ}
    {M : ℝ} (hb : ∀ s ∈ sphere a llR, ‖f s‖ ≤ M)
    (hz : ∀ i, ‖z i - a‖ ≤ 7/4)
    (hH : AnalyticOnNhd ℂ H (closedBall a llR))
    (heq : ∀ s ∈ closedBall a llR, f s = (∏ i, (s - z i)) * H s)
    (s : ℂ) (hs : s ∈ closedBall a llR) : ‖H s‖ ≤ 8^n * M := by
  refine ll_max hH ?_ hs
  intro w hw
  have h1 := hb w hw
  rw [heq w (sphere_subset_closedBall hw), norm_mul, norm_prod] at h1
  have h2 : (1/8:ℝ)^n ≤ ∏ i, ‖w - z i‖ := by
    rw [show (1/8:ℝ)^n = ∏ _i : Fin n, (1/8:ℝ) by simp]
    apply Finset.prod_le_prod (fun _ _ => by norm_num)
    intro i _
    rw [mem_sphere, dist_eq_norm] at hw
    unfold llR at hw
    have hh := dist_triangle w (z i) a
    simp only [dist_eq_norm] at hh
    linarith [hz i]
  have h3 := (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans h1
  rw [one_div, inv_pow, inv_mul_le_iff₀ (by positivity)] at h3
  exact h3

private theorem ll_lower {a : ℂ} {f H : ℂ → ℂ} {n : ℕ} {z : Fin n → ℂ}
    (hz : ∀ i, ‖z i - a‖ ≤ 7/4)
    (heq : ∀ s ∈ closedBall a llR, f s = (∏ i, (s - z i)) * H s) :
    ‖f a‖ ≤ 2^n * ‖H a‖ := by
  rw [heq a (mem_closedBall_self llR_pos.le), norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [show (2:ℝ)^n = ∏ _i : Fin n, (2:ℝ) by simp]
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_sub_rev]
  exact (hz i).trans (by norm_num)

private theorem ll_cap {M m D : ℝ} (hm : 0 < m) (hD : 0 < D)
    (hr : M ≤ Real.exp D * m) :
    ∃ k : ℕ, (k : ℝ) ≤ D / Real.log (15/14) + 1 ∧ M < (15/14)^k * m := by
  have hp : 0 < Real.log (15/14) := Real.log_pos (by norm_num)
  let k := ⌊D / Real.log (15/14)⌋₊ + 1
  have h1 : D < (k:ℝ) * Real.log (15/14) := by
    rw [← div_lt_iff₀ hp]
    unfold k
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  refine ⟨k, ?_, hr.trans_lt (mul_lt_mul_of_pos_right ?_ hm)⟩
  · unfold k
    rw [Nat.cast_add, Nat.cast_one]
    gcongr
    exact Nat.floor_le (by positivity)
  · rw [← Real.log_pow, Real.lt_log_iff_exp_lt (by positivity)] at h1
    exact h1

private theorem ll_ratio {M D x y : ℝ} {n : ℕ}
    (hD : 0 < D) (hx : 0 < x) (hy : 0 < y)
    (hr : M ≤ Real.exp D * x) (hl : x ≤ 2^n * y) :
    8 ^ n * M ≤ Real.exp (D + n * Real.log 16) * y := by
  rw [Real.exp_add, ← Real.log_pow, Real.exp_log (by positivity)]
  calc
    _ ≤ 8^n * (Real.exp D * (2^n * y)) := by
      gcongr
      exact hr.trans (by gcongr)
    _ = _ := by rw [show (16:ℝ) = 8*2 by norm_num, mul_pow]; ring

private theorem ll_caratheodory {g : ℂ → ℂ} {a : ℂ} {D : ℝ} (hD : 0 < D)
    (hg : AnalyticOnNhd ℂ g (ball a (7/4))) (ha : g a = 0)
    (hb : ∀ w ∈ ball a (7/4), (g w).re ≤ D)
    (s : ℂ) (hs : ‖s-a‖ ≤ 13/8) : ‖g s‖ ≤ 52 * D := by
  let f := fun w : ℂ => g (w+a)
  have hm (w : ℂ) (hw : w ∈ ball (0:ℂ) (7/4)) : w+a ∈ ball a (7/4) := by
    simpa [mem_ball, dist_eq_norm] using hw
  have hf : DifferentiableOn ℂ f (ball 0 (7/4)) := by
    intro w hw
    exact ((hg (w+a) (hm w hw)).differentiableAt.comp w
      (differentiableAt_id.add_const a)).differentiableWithinAt
  have hb' : Set.MapsTo f (ball 0 (7/4)) {z : ℂ | z.re ≤ D} :=
    fun w hw => hb _ (hm w hw)
  have h1 := Complex.borelCaratheodory_zero hD hf hb' (by norm_num)
    (show s-a ∈ ball (0:ℂ) (7/4) by rw [mem_ball, dist_zero_right]; linarith)
    (by simp [f,ha])
  unfold f at h1
  rw [sub_add_cancel] at h1
  apply h1.trans
  rw [div_le_iff₀ (by linarith : 0 < 7/4 - ‖s-a‖)]
  nlinarith [mul_le_mul_of_nonneg_left hs hD.le]

private theorem ll_cauchy {g : ℂ → ℂ} {a : ℂ} {D : ℝ} (hD : 0 < D)
    (hg : AnalyticOnNhd ℂ g (ball a (7/4))) (ha : g a = 0)
    (hb : ∀ w ∈ ball a (7/4), (g w).re ≤ D)
    (s : ℂ) (hs : ‖s-a‖ ≤ 3/2) : ‖deriv g s‖ ≤ 416 * D := by
  have hs' (w : ℂ) (hw : w ∈ closedBall s (1/8)) : ‖w-a‖ ≤ 13/8 := by
    rw [mem_closedBall, dist_eq_norm] at hw
    have hh := dist_triangle w s a
    simp only [dist_eq_norm] at hh
    linarith
  have hsub : closedBall s (1/8) ⊆ ball a (7/4) := by
    intro w hw
    rw [mem_ball, dist_eq_norm]
    linarith [hs' w hw]
  have hh (w : ℂ) (hw : w ∈ sphere s (1/8)) : ‖g w‖ ≤ 52 * D :=
    ll_caratheodory hD hg ha hb w (hs' w (sphere_subset_closedBall hw))
  have hdc := hg.differentiableOn.diffContOnCl_ball hsub
  have hd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ)<1/8)
    hdc hh
  linarith

private theorem ll_primitive {a : ℂ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball a (7/4))) :
    ∃ g : ℂ → ℂ, g a = 0 ∧ ∀ z ∈ ball a (7/4), HasDerivAt g (F z) z := by
  have he : ∃ f : ℂ → ℂ, ∀ w ∈ ball a (7/4), HasDerivAt f (F w) w := by
    exact hF.isExactOn_ball
  obtain ⟨f,hf⟩ := he
  exact ⟨fun z => f z - f a, sub_self _, fun z hz => (hf z hz).sub_const _⟩

private theorem ll_log_bound {H : ℂ → ℂ} {a : ℂ} {D : ℝ} (hD : 0 < D)
    (hH : AnalyticOnNhd ℂ H (closedBall a llR))
    (hn : ∀ s : ℂ, ‖s-a‖ ≤ 7/4 → H s ≠ 0)
    (hb : ∀ s ∈ closedBall a llR, ‖H s‖ ≤ Real.exp D * ‖H a‖)
    (s : ℂ) (hs : ‖s-a‖ ≤ 3/2) :
    AnalyticAt ℂ (logDeriv H) s ∧ ‖logDeriv H s‖ ≤ 416 * D := by
  have hsub : ball a (7/4) ⊆ closedBall a llR :=
    (ball_subset_ball (by norm_num [llR] : (7:ℝ)/4 ≤ llR)).trans ball_subset_closedBall
  have hne (w : ℂ) (hw : w ∈ ball a (7/4)) : H w ≠ 0 :=
    hn w (le_of_lt (by simpa [mem_ball, dist_eq_norm] using hw))
  have hlog : AnalyticOnNhd ℂ (logDeriv H) (ball a (7/4)) := by
    intro w hw
    have hh := hH w (hsub hw)
    exact hh.deriv.div hh (hne w hw)
  have hm : s ∈ ball a (7/4) := by rw [mem_ball, dist_eq_norm]; linarith
  refine ⟨hlog s hm, ?_⟩
  obtain ⟨g,hga,hg⟩ := ll_primitive hlog.differentiableOn
  have hg' : AnalyticOnNhd ℂ g (ball a (7/4)) :=
    DifferentiableOn.analyticOnNhd (fun w hw => (hg w hw).differentiableAt.differentiableWithinAt)
      isOpen_ball
  let V := fun w => H w * Complex.exp (-g w)
  have hd (w : ℂ) (hw : w ∈ ball a (7/4)) : HasDerivAt V 0 w := by
    have hh := (hH w (hsub hw)).differentiableAt.hasDerivAt
    have hprod := hh.mul ((hg w hw).neg.cexp)
    have he : deriv H w * Complex.exp (-g w) +
        H w * (Complex.exp (-g w) * -logDeriv H w) = 0 := by
      change _ + H w * (Complex.exp (-g w) * -(deriv H w / H w)) = 0
      field_simp [hne w hw]
      <;> ring
    convert hprod using 1 <;> first | rfl | exact he.symm
  have ham : a ∈ ball a (7/4) := mem_ball_self (by norm_num)
  have he (w : ℂ) (hw : w ∈ ball a (7/4)) : V w = V a :=
    (convex_ball a (7/4)).is_const_of_fderivWithin_eq_zero
      (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => by
        rw [fderivWithin_of_mem_nhds (isOpen_ball.mem_nhds hz), (hd z hz).hasFDerivAt.fderiv]
        simp) hw ham
  have hr (w : ℂ) (hw : w ∈ ball a (7/4)) : (g w).re ≤ D := by
    have h1 := congrArg norm (he w hw)
    unfold V at h1
    rw [hga, neg_zero, Complex.exp_zero, mul_one, norm_mul, Complex.norm_exp,
      Complex.neg_re, Real.exp_neg, ← div_eq_mul_inv, div_eq_iff (Real.exp_pos _).ne'] at h1
    have h2 := hb w (hsub hw)
    rw [h1, mul_comm ‖H a‖] at h2
    exact Real.exp_le_exp.mp (le_of_mul_le_mul_right h2 (norm_pos_iff.mpr (hne a ham)))
  rw [← (hg s hm).deriv]
  exact ll_cauchy hD hg' hga hr s hs

private def llA (ξ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  ∑ i ∈ Finset.range n, ξ ((i + 1 : ℕ) : ZMod q)

private def llMean (ξ : DirichletCharacter ℂ q) : ℂ := llA ξ q / q

private theorem ll_discrepancy (ξ : DirichletCharacter ℂ q) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, ∀ x ∈ Set.Icc (n:ℝ) (n+1),
      ‖llMean ξ * (x:ℂ) - llA ξ n‖ ≤ K := by
  let E := fun n : ℕ => llMean ξ * n - llA ξ n
  have hp (n : ℕ) : E (n+q) = E n := by
    have ha : llA ξ (n+q) = llA ξ q + llA ξ n := by
      unfold llA
      rw [Nat.add_comm n, Finset.sum_range_add]
      simp
    have hq : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
    unfold E
    rw [ha, Nat.cast_add, mul_add, show llMean ξ * q = llA ξ q from div_mul_cancel₀ _ hq]
    ring
  have hm (n : ℕ) : E n = E (n % q) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < q
      · rw [Nat.mod_eq_of_lt hn]
      · have hn' : q ≤ n := le_of_not_gt hn
        have hq := NeZero.pos q
        rw [← Nat.sub_add_cancel hn', hp, Nat.add_mod_right]
        exact ih (n-q) (by omega)
  let C := ∑ n ∈ Finset.range q, ‖E n‖
  have hC : 0 ≤ C := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  refine ⟨‖llMean ξ‖ + C + 1, by positivity, ?_⟩
  intro n x hx
  have h1 : ‖E n‖ ≤ C := by
    rw [hm n]
    exact Finset.single_le_sum (f := fun k => ‖E k‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.mpr (Nat.mod_lt n (NeZero.pos _)))
  have h2 : ‖llMean ξ * ↑(x-n:ℝ)‖ ≤ ‖llMean ξ‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.1)]
    exact mul_le_of_le_one_right (norm_nonneg _) (by linarith [hx.2])
  rw [show llMean ξ * (x:ℂ) - llA ξ n = llMean ξ * ↑(x-n:ℝ) + E n by
    unfold E; push_cast; ring]
  exact (norm_add_le _ _).trans ((add_le_add h2 h1).trans (le_add_of_nonneg_right zero_le_one))

private def llAux (ξ : DirichletCharacter ℂ q) (n : ℕ) (s : ℂ) (x : ℝ) : ℂ :=
  (s - 1) * llA ξ n * (x:ℂ)^(-s) - llMean ξ * s * (x:ℂ)^(1-s)

private def llTerm (ξ : DirichletCharacter ℂ q) (n : ℕ) (s : ℂ) : ℂ :=
  llAux ξ (n+1) s (n+1) - llAux ξ (n+1) s (n+1+1)

private theorem llAux_deriv (ξ : DirichletCharacter ℂ q) (n : ℕ) (s : ℂ)
    (x : ℝ) (hx : 0 < x) :
    HasDerivAt (llAux ξ n s)
      ((s*(s-1)) * (llMean ξ * x - llA ξ n) * (x:ℂ)^(-s-1)) x := by
  have hx' : (x:ℂ) ∈ Complex.slitPlane := by simp [Complex.mem_slitPlane_iff, hx]
  have hc (w : ℂ) : HasDerivAt (fun y : ℝ => (y:ℂ)^w)
      (w * (x:ℂ)^(w-1)) x := by
    by_cases hw : w = 0
    · subst w
      simpa using (hasDerivAt_const x (1:ℂ))
    exact hasDerivAt_ofReal_cpow_const hx.ne' hw
  have h := ((hc (-s)).const_mul ((s-1) * llA ξ n)).sub
    ((hc (1-s)).const_mul (llMean ξ * s))
  have hpow : (x:ℂ)^(1-s-1) = (x:ℂ) * (x:ℂ)^(-s-1) := by
    rw [show 1-s-1 = 1+(-s-1) by ring, Complex.cpow_add _ _ (by exact_mod_cast hx.ne'),
      Complex.cpow_one]
  rw [hpow] at h
  convert h using 1 <;> first | rfl | ring

private theorem llTerm_bound (ξ : DirichletCharacter ℂ q) {K : ℝ}
    (hK : 0 < K) (h : ∀ n : ℕ, ∀ x ∈ Set.Icc (n:ℝ) (n+1),
      ‖llMean ξ * (x:ℂ) - llA ξ n‖ ≤ K)
    (n : ℕ) (s : ℂ) (hs : 1/16 ≤ s.re) :
    ‖llTerm ξ n s‖ ≤ ‖s*(s-1)‖ * K * ((n:ℝ)+1)^(-(1/16:ℝ)-1) := by
  let N : ℝ := (n:ℝ)+1
  have hN : 1 ≤ N := by unfold N; simp
  let f := llAux ξ (n+1) s
  let b := ‖s*(s-1)‖ * K * N^(-(1/16:ℝ)-1)
  have hf (x : ℝ) (hx : x ∈ Set.Icc N (N+1)) : DifferentiableAt ℝ f x ∧ ‖deriv f x‖ ≤ b := by
    have hx' := hN.trans hx.1
    have hd := llAux_deriv ξ (n+1) s x (zero_lt_one.trans_le hx')
    refine ⟨hd.differentiableAt, ?_⟩
    unfold f b
    rw [hd.deriv, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < x)]
    have h1 := h (n+1) x (by simpa [N] using hx)
    have h2 : x^(-s-1).re ≤ N ^ (-(1/16:ℝ)-1) := by
      apply le_trans (Real.rpow_le_rpow_of_exponent_le hx'
        (show (-s-1).re ≤ -(1/16:ℝ)-1 by simp; linarith))
      exact Real.rpow_le_rpow_of_nonpos (by linarith) hx.1 (by norm_num)
    gcongr
  have ht := (convex_Icc N (N+1)).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (hf x hx).1) (fun x hx => (hf x hx).2)
    (Set.left_mem_Icc.mpr (by linarith : N ≤ N+1)) (Set.right_mem_Icc.mpr (by linarith))
  simpa [llTerm, f, b, N, norm_sub_rev] using ht

private def llSeq (ξ : DirichletCharacter ℂ q) (n : ℕ) (s : ℂ) : ℂ :=
  ξ ((n+1 : ℕ) : ZMod q) * ((n:ℂ)+1)^(-s)

private theorem ll_hasSum (ξ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n => llSeq ξ n s) (LFunction ξ s) := by
  have h : HasSum (LSeries.term (fun n => ξ (n : ZMod q)) s)
      (LSeries (fun n => ξ (n : ZMod q)) s) :=
    (DirichletCharacter.LSeriesSummable_of_one_lt_re ξ hs).hasSum
  rw [← LFunction_eq_LSeries ξ hs] at h
  have h' := (hasSum_nat_add_iff' 1).mpr h
  simpa [llSeq, LSeries.term, Complex.cpow_neg, div_eq_mul_inv] using h'

private theorem llSeq_norm (ξ : DirichletCharacter ℂ q) (n : ℕ) (s : ℂ) :
    ‖llSeq ξ n s‖ ≤ ((n:ℝ)+1)^(-s.re) := by
  rw [llSeq, norm_mul]
  have h1 : ‖((n:ℂ)+1)^(-s)‖ = ((n:ℝ)+1)^(-s.re) := by
    rw [← show (↑((n:ℝ)+1):ℂ) = (n:ℂ)+1 by simp,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0:ℝ)<n+1), Complex.neg_re]
  rw [h1]
  exact mul_le_of_le_one_left (by positivity) (DirichletCharacter.norm_le_one _ _)

private theorem ll_tail (ξ : DirichletCharacter ℂ q) (s : ℂ) (hs : s.re = 2)
    (n : ℕ) :
    ‖(∑ i ∈ Finset.range (n+2), llSeq ξ i s) - 1‖ ≤ 3/4 - 1/((n:ℝ)+2) := by
  have hb (i : ℕ) : ‖llSeq ξ i s‖ ≤ 1/((i:ℝ)+1)^2 := by
    have h := llSeq_norm ξ i s
    rw [hs, Real.rpow_neg (by positivity), Real.rpow_two] at h
    simpa [one_div] using h
  induction n with
  | zero =>
    have he : llSeq ξ 0 s = 1 := by simp [llSeq]
    rw [Nat.zero_add, Finset.sum_range_succ, Finset.sum_range_one, he,
      add_sub_cancel_left]
    norm_num at *
    linarith [show ‖llSeq ξ 1 s‖ ≤ 1 / ((1:ℝ)+1)^2 by simpa using hb 1]
  | succ n ih =>
    rw [Nat.succ_add, Finset.sum_range_succ, add_sub_right_comm]
    apply le_trans (norm_add_le _ _)
    apply le_trans (add_le_add ih (hb (n+2)))
    push_cast
    field_simp
    linarith

private theorem ll_L_lower (ξ : DirichletCharacter ℂ q) (s : ℂ) (hs : s.re = 2) :
    1/4 ≤ ‖LFunction ξ s‖ := by
  have ht := ((ll_hasSum ξ (s := s) (by rw [hs]; norm_num)).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 2)).sub_const 1
  have hb : ‖LFunction ξ s - 1‖ ≤ 3/4 :=
    le_of_tendsto ht.norm (Eventually.of_forall fun n =>
      (ll_tail ξ s hs n).trans (sub_le_self _ (by positivity)))
  have h1 := norm_sub_norm_le (1:ℂ) (LFunction ξ s)
  rw [norm_sub_rev, norm_one] at h1
  linarith

private theorem ll_sum_eq (ξ : DirichletCharacter ℂ q) (s : ℂ) (N : ℕ) :
    (∑ n ∈ Finset.range N, llTerm ξ n s) =
    (s-1) * (∑ n ∈ Finset.range N, llSeq ξ n s) - llMean ξ * s - llAux ξ N s (N+1) := by
  induction N with
  | zero => simp [llAux, llA]
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hA : llA ξ (N+1) = llA ξ N + ξ ((N+1:ℕ) : ZMod q) := Finset.sum_range_succ _ _
    unfold llTerm llAux llSeq
    rw [hA, Nat.cast_succ]
    push_cast
    ring

private theorem ll_aux_tends (ξ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N : ℕ => llAux ξ N s (N+1)) atTop (𝓝 0) := by
  have hp : Tendsto (fun N : ℕ => ((N:ℝ)+1)^(1 - s.re)) atTop (𝓝 0) := by
    rw [show 1-s.re = -(s.re-1) by ring]
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp
      (show Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop from
        tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
          tendsto_natCast_atTop_atTop)
  have hA (N : ℕ) : ‖llA ξ N‖ ≤ (N:ℝ)+1 := by
    apply le_trans (norm_sum_le _ _)
    apply le_trans (Finset.sum_le_sum (g := fun _ => (1:ℝ))
      (fun i _ => DirichletCharacter.norm_le_one _ _))
    simp
  apply squeeze_zero_norm (a := fun N : ℕ =>
    (‖s-1‖ + ‖llMean ξ * s‖) * ((N:ℝ)+1)^(1 - s.re))
  · intro N
    apply le_trans (norm_sub_le _ _)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos
      (by positivity : (0:ℝ)<N+1), Complex.norm_cpow_eq_rpow_re_of_pos
      (by positivity : (0:ℝ)<N+1), Complex.neg_re, Complex.sub_re, Complex.one_re, add_mul]
    refine add_le_add ?_ le_rfl
    rw [show 1-s.re = 1 + -s.re by ring,
      Real.rpow_add (by positivity : (0:ℝ)<N+1), Real.rpow_one, ← mul_assoc]
    gcongr
    exact hA N
  · simpa using hp.const_mul (‖s-1‖ + ‖llMean ξ * s‖)

private def llSum (ξ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  (∑' n, llTerm ξ n s) + llMean ξ * s

private theorem ll_sum_boundable : Summable (fun n : ℕ => ((n:ℝ)+1)^(-(1/16:ℝ)-1)) := by
  have h : Summable (fun n : ℕ => (n:ℝ)^(-(1/16:ℝ)-1)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  simpa using (summable_nat_add_iff 1).mpr h

private theorem ll_sum_summable (ξ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1/16 ≤ s.re) :
    Summable (fun n => llTerm ξ n s) := by
  obtain ⟨K,hK,h⟩ := ll_discrepancy ξ
  exact (ll_sum_boundable.mul_left (‖s*(s-1)‖ * K)).of_norm_bounded
    (fun n => llTerm_bound ξ hK h n s hs)

private theorem ll_sum_right (ξ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    llSum ξ s = (s-1)*LFunction ξ s := by
  have h := ((((ll_hasSum ξ hs).tendsto_sum_nat.const_mul (s-1)).sub_const
    (llMean ξ * s)).sub (ll_aux_tends ξ hs))
  rw [sub_zero] at h
  simp only [← ll_sum_eq] at h
  unfold llSum
  exact sub_eq_iff_eq_add.mp
    (tendsto_nhds_unique h (ll_sum_summable ξ (s := s) (by linarith)).hasSum.tendsto_sum_nat)
    |>.symm

private theorem ll_sum_analytic (ξ : DirichletCharacter ℂ q) :
    AnalyticOnNhd ℂ (llSum ξ) {s : ℂ | 1/16 < s.re} := by
  have ho : IsOpen {s : ℂ | 1/16 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd (n : ℕ) : Differentiable ℂ (llTerm ξ n) := by
    unfold llTerm llAux
    have h1 : ((↑((n:ℝ)+1):ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (n:ℝ)+1 ≠ 0)
    have h2 : ((↑((n:ℝ)+1+1):ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (n:ℝ)+1+1 ≠ 0)
    fun_prop (disch := first | assumption | left; assumption)
  obtain ⟨K,hK,h⟩ := ll_discrepancy ξ
  intro s hs
  have hopen : IsOpen ({s : ℂ | 1/16 < s.re} ∩ ball s 1) := ho.inter isOpen_ball
  have hm : s ∈ ({s : ℂ | 1/16 < s.re} ∩ ball s 1) := ⟨hs, mem_ball_self zero_lt_one⟩
  let B := (‖s‖+1) * (‖s‖+2) * K
  have hB (n : ℕ) (w : ℂ) (hw : w ∈ ({s : ℂ | 1/16 < s.re} ∩ ball s 1)) :
      ‖llTerm ξ n w‖ ≤ B * ((n:ℝ)+1)^(-(1/16:ℝ)-1) := by
    apply le_trans (llTerm_bound ξ hK h n w (le_of_lt hw.1))
    have h1 : ‖w‖ ≤ ‖s‖+1 := by
      have h2 := mem_ball.mp hw.2
      rw [dist_eq_norm] at h2
      linarith [norm_sub_norm_le w s]
    have h2 : ‖w-1‖ ≤ ‖s‖+2 := by
      have ht := norm_sub_le w (1:ℂ)
      rw [norm_one] at ht
      linarith
    rw [norm_mul]
    unfold B
    gcongr
  have ht := tendstoUniformlyOn_tsum (ll_sum_boundable.mul_left B) hB
  have ha := ht.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall (fun t => (Differentiable.fun_sum fun n _ => hd n).differentiableOn))
    hopen
  exact (ha.analyticOnNhd hopen s hm).add (analyticAt_const.mul analyticAt_id)

private def llClean (ξ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  if ξ = 1 then LFunctionTrivChar₁ q else LFunction ξ

private theorem ll_clean_diff (ξ : DirichletCharacter ℂ q) : Differentiable ℂ (llClean ξ) := by
  unfold llClean
  split
  · exact differentiable_LFunctionTrivChar₁ q
  next h =>
    intro s
    exact differentiableAt_LFunction ξ s (Or.inr h)

private theorem ll_clean_analytic (ξ : DirichletCharacter ℂ q) (s : ℂ) :
    AnalyticAt ℂ (llClean ξ) s :=
  (ll_clean_diff ξ).analyticAt _

private theorem ll_clean_apply (ξ : DirichletCharacter ℂ q) {s : ℂ} (hs : s ≠ 1) :
    llClean ξ s = if ξ = 1 then (s-1)*LFunction ξ s else LFunction ξ s := by
  unfold llClean
  split
  next h =>
    subst ξ
    rw [LFunctionTrivChar₁, Function.update_of_ne hs]
  · rfl

private theorem ll_clean_one (ξ : DirichletCharacter ℂ q) : llClean ξ 1 ≠ 0 := by
  unfold llClean
  split
  · exact LFunctionTrivChar₁_apply_one_ne_zero q
  next h => exact LFunction_ne_zero_of_one_le_re ξ (Or.inl h) (by simp)

private theorem ll_clean_ne (ξ : DirichletCharacter ℂ q) {s : ℂ} (hs : s ≠ 1)
    (h : LFunction ξ s ≠ 0) : llClean ξ s ≠ 0 := by
  rw [ll_clean_apply ξ hs]
  split
  · exact mul_ne_zero (sub_ne_zero.mpr hs) h
  · exact h

private theorem ll_clean_eq (ξ : DirichletCharacter ℂ q) {s : ℂ} (hs : s ≠ 1) (hξ : ξ = 1) :
    llClean ξ =ᶠ[𝓝 s] (fun w => w-1) * LFunction ξ := by
  filter_upwards [eventually_ne_nhds hs] with w hw
  rw [ll_clean_apply ξ hw, if_pos hξ, Pi.mul_apply]

private theorem ll_anal_L (ξ : DirichletCharacter ℂ q) {s : ℂ} (hs : s ≠ 1) :
    AnalyticAt ℂ (LFunction ξ) s := by
  have hd : DifferentiableOn ℂ (LFunction ξ) {1}ᶜ := fun w hw =>
    (differentiableAt_LFunction ξ w (Or.inl hw)).differentiableWithinAt
  exact hd.analyticOnNhd isClosed_singleton.isOpen_compl s hs

private theorem ll_clean_order (ξ : DirichletCharacter ℂ q) (s : ℂ) :
    analyticOrderNatAt (llClean ξ) s = orderL ξ s := by
  unfold orderL
  split
  next h =>
    subst s
    unfold analyticOrderNatAt
    rw [(ll_clean_analytic ξ 1).analyticOrderAt_eq_zero.mpr (ll_clean_one ξ)]
    simp
  next hs =>
    by_cases hξ : ξ = 1
    · unfold analyticOrderNatAt
      have han : AnalyticAt ℂ (fun w : ℂ => w - 1) s := analyticAt_id.sub analyticAt_const
      rw [analyticOrderAt_congr (ll_clean_eq ξ hs hξ), analyticOrderAt_mul han (ll_anal_L ξ hs), ll_order_lin,
        if_neg (Ne.symm hs), zero_add]
    · simp [llClean, hξ]

private theorem ll_clean_log (ξ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : s ≠ 1) (h : LFunction ξ s ≠ 0) :
    logDeriv (llClean ξ) s = (if ξ = 1 then (s-1)⁻¹ else 0) +
      deriv (LFunction ξ) s / LFunction ξ s := by
  by_cases hξ : ξ = 1
  · rw [if_pos hξ, ll_ld_congr (ll_clean_eq ξ hs hξ),
      ll_ld_mul (fun w => w-1) (LFunction ξ) (sub_ne_zero.mpr hs) h (by fun_prop)
        (ll_anal_L ξ hs).differentiableAt]
    rw [ll_ld_sub]
    rfl
  · simp [llClean, hξ, logDeriv]

private theorem ll_clean_lower (ξ : DirichletCharacter ℂ q) (t : ℝ) :
    1/4 ≤ ‖llClean ξ ⟨2,t⟩‖ := by
  have hs : (⟨2,t⟩ : ℂ) ≠ 1 := fun h => by
    have := congrArg Complex.re h
    norm_num at this
  rw [ll_clean_apply ξ hs]
  have hh := ll_L_lower ξ ⟨2,t⟩ rfl
  split
  · rw [norm_mul]
    exact hh.trans (le_mul_of_one_le_left (norm_nonneg _)
      (by have h := Complex.re_le_norm ((⟨2,t⟩ : ℂ)-1); simp at h; linarith))
  · exact hh

private theorem ll_identity (ξ : DirichletCharacter ℂ q) (s : ℂ) (hs : 1/16 < s.re)
    (hne : s ≠ 1) : llSum ξ s = (s-1)*LFunction ξ s := by
  let f := fun s : ℂ => (if ξ = 1 then 1 else s-1) * llClean ξ s
  have hf : AnalyticOnNhd ℂ f {s : ℂ | 1/16 < s.re} := by
    intro w _
    apply AnalyticAt.mul _ (ll_clean_analytic ξ _)
    by_cases h : ξ = 1 <;> simp only [h, if_true, if_false] <;> fun_prop
  have he (w : ℂ) (hw : w ≠ 1) : f w = (w-1)*LFunction ξ w := by
    unfold f
    rw [ll_clean_apply ξ hw]
    split <;> simp
  have H : IsPreconnected {s : ℂ | 1/16 < s.re} := by
    have hc : Convex ℝ {s : ℂ | 1/16 < s.re} := by
      intro x hx y hy a b ha hb hab
      change 1/16 < x.re at hx
      change 1/16 < y.re at hy
      change 1/16 < Complex.reCLM (a • x + b • y)
      rw [map_add, map_smul, map_smul]
      change 1/16 < a*x.re + b*y.re
      rcases ha.eq_or_lt with ha|ha
      · subst a
        simp at hab
        simpa [hab] using hy
      nlinarith [mul_lt_mul_of_pos_left hx ha, mul_le_mul_of_nonneg_left hy.le hb]
    exact hc.isPreconnected
  have he' : llSum ξ =ᶠ[𝓝 (2:ℂ)] f := by
    filter_upwards [(isOpen_lt (continuous_const (y := (1:ℝ))) Complex.continuous_re).mem_nhds
      (show (2:ℂ) ∈ {s : ℂ | 1 < s.re} by norm_num)] with w hw
    exact (ll_sum_right ξ hw).trans (he w (by intro h; subst w; simp at hw)).symm
  exact ((ll_sum_analytic ξ).eqOn_of_preconnected_of_eventuallyEq hf H
    (by norm_num : (2:ℂ) ∈ {s : ℂ | 1/16 < s.re}) he' hs).trans (he s hne)

private theorem ll_clean_upper (ξ : DirichletCharacter ℂ q) :
    ∃ B : ℝ, 0 < B ∧ ∀ (t : ℝ) (s : ℂ), s ∈ sphere (⟨2,t⟩ : ℂ) llR →
      ‖llClean ξ s‖ ≤ B * (3 + |t|)^2 := by
  obtain ⟨K, hK,h⟩ := ll_discrepancy ξ
  obtain ⟨M,hM⟩ := (isCompact_closedBall (1:ℂ) 1).exists_bound_of_continuousOn
    (ll_clean_diff ξ).continuous.continuousOn
  let P : ℝ := ∑' n : ℕ, ((n:ℝ)+1)^(-(1/16:ℝ)-1)
  have hP : 0 ≤ P := tsum_nonneg (fun _ => by positivity)
  let B := |M| + 4*K*P + 2*‖llMean ξ‖ + 1
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B,hB,?_⟩
  intro t s hs
  let T := 3 + |t|
  have ht : 1 ≤ T := by unfold T; linarith [abs_nonneg t]
  have ht' : 0 < T := zero_lt_one.trans_le ht
  change ‖llClean ξ s‖ ≤ B * T^2
  by_cases hm : ‖s-1‖ ≤ 1
  · have h1 : s ∈ closedBall (1:ℂ) 1 := by rwa [mem_closedBall, dist_eq_norm]
    have h2 : M ≤ B := by
      unfold B
      linarith [le_abs_self M, mul_nonneg hK.le hP, norm_nonneg (llMean ξ)]
    exact ((hM s h1).trans h2).trans (le_mul_of_one_le_right hB.le (one_le_pow₀ ht))
  have hn : s ≠ 1 := by intro he; apply hm; simp [he]
  rw [mem_sphere, dist_eq_norm] at hs
  have hre : 1/16 < s.re := by
    have h1 := Complex.abs_re_le_norm (s - (⟨2,t⟩ : ℂ))
    rw [hs, Complex.sub_re, abs_le] at h1
    change -(15/8) ≤ s.re - 2 ∧ s.re - 2 ≤ 15/8 at h1
    linarith
  have h1 : ‖s‖ ≤ 2*T := by
    have h2 := norm_sub_norm_le s (⟨2,t⟩ : ℂ)
    rw [hs] at h2
    have h3 : ‖(⟨2,t⟩ : ℂ)‖ ≤ 2 + |t| := by
      rw [show (⟨2,t⟩ : ℂ) = 2 + (t:ℂ)*Complex.I by apply Complex.ext <;> simp]
      apply le_trans (norm_add_le _ _)
      simp
    unfold T
    unfold llR at h2
    linarith [abs_nonneg t]
  have h2 : ‖s-1‖ ≤ 2*T := by
    have h3 := dist_triangle s (⟨2,t⟩ : ℂ) 1
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, hs,
      show (⟨2,t⟩ : ℂ) - 1 = 1 + (t:ℂ)*Complex.I by apply Complex.ext <;> simp <;> norm_num] at h3
    have h4 : ‖1+(t:ℂ)*Complex.I‖ ≤ 1+|t| := by
      apply le_trans (norm_add_le _ _)
      simp
    unfold T
    unfold llR at h3
    linarith [abs_nonneg t]
  have h3 : ‖llClean ξ s‖ ≤ ‖llSum ξ s‖ := by
    rw [ll_identity ξ s hre hn, ll_clean_apply ξ hn]
    split
    · exact le_rfl
    · rw [norm_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) (le_of_not_ge hm)
  have h4 : ‖∑' n, llTerm ξ n s‖ ≤ ‖s*(s-1)‖ * K * P := by
    unfold P
    rw [← tsum_mul_left]
    have hsm := ll_sum_summable ξ hre.le
    exact (norm_tsum_le_tsum_norm hsm.norm).trans
      (hsm.norm.tsum_le_tsum (fun n => llTerm_bound ξ hK h n s hre.le)
        (ll_sum_boundable.mul_left _))
  apply h3.trans
  unfold llSum
  apply le_trans (norm_add_le _ _)
  rw [norm_mul] at h4
  rw [norm_mul]
  calc
    _ ≤ (2*T)*(2*T)*K*P + ‖llMean ξ‖*(2*T) := by
      exact add_le_add (h4.trans (by gcongr)) (by gcongr)
    _ ≤ (4*K*P + 2*‖llMean ξ‖) * T^2 := by
      nlinarith [mul_nonneg (norm_nonneg (llMean ξ))
        (show 0 ≤ T^2-T by nlinarith)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      unfold B
      linarith [abs_nonneg M]

private theorem ll_common_bound (q : ℕ) [NeZero q] :
    ∃ C : ℝ, 0 < C ∧ ∀ (ξ : DirichletCharacter ℂ q) (t : ℝ) (s : ℂ),
      s ∈ sphere (⟨2,t⟩ : ℂ) llR →
      ‖llClean ξ s‖ ≤ Real.exp (C * Real.log (3+|t|)) * ‖llClean ξ ⟨2,t⟩‖ := by
  have hl := Real.log_pos (show (1:ℝ) < 3 by norm_num)
  suffices ∀ᶠ C : ℝ in atTop, ∀ (ξ : DirichletCharacter ℂ q) (t : ℝ) (s : ℂ),
      s ∈ sphere (⟨2,t⟩ : ℂ) llR →
      ‖llClean ξ s‖ ≤ Real.exp (C * Real.log (3+|t|)) * ‖llClean ξ ⟨2,t⟩‖ by
    exact ((eventually_gt_atTop 0).and this).exists
  apply eventually_all.mpr
  intro ξ
  obtain ⟨B,hB,h⟩ := ll_clean_upper ξ
  filter_upwards [eventually_ge_atTop (4*B / Real.log 3 + 2)] with C hC t s hs
  have hp := Real.log_le_log (by norm_num : (0:ℝ) < 3) (le_add_of_nonneg_right (abs_nonneg t))
  have h1 : 4*B + 2*Real.log (3+|t|) ≤ C*Real.log (3+|t|) := by
    have h2 : 4*B ≤ (C-2)*Real.log 3 := (div_le_iff₀ hl).mp (by linarith)
    have hc : 0 ≤ C-2 := by linarith [show 0 ≤ 4*B / Real.log 3 by positivity]
    linarith [mul_le_mul_of_nonneg_left hp hc]
  apply (h t s hs).trans
  apply le_trans _ (mul_le_mul (Real.exp_le_exp.mpr h1) (ll_clean_lower ξ t)
    (by norm_num) (Real.exp_pos _).le)
  rw [Real.exp_add, ← show Real.log ((3+|t|)^2) = 2*Real.log (3+|t|) by
    rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (4*B)) (sq_nonneg (3+|t|))]

private theorem ll_local (q : ℕ) [NeZero q] : localLaw q := by
  obtain ⟨C,hC,h⟩ := ll_common_bound q
  have hp := Real.log_pos (show (1:ℝ) < 15/14 by norm_num)
  have hp' := Real.log_pos (show (1:ℝ) < 16 by norm_num)
  have h3 := Real.log_pos (show (1:ℝ) < 3 by norm_num)
  let K := C / Real.log (15/14) + 1 / Real.log 3
  have hK : 0 < K := by unfold K; positivity
  let B := K + 416*(C + K*Real.log 16)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B, hB, ?_⟩
  intro ξ t
  let a : ℂ := ⟨2,t⟩
  let L := Real.log (3+|t|)
  have hL3 : Real.log 3 ≤ L :=
    Real.log_le_log (by norm_num) (le_add_of_nonneg_right (abs_nonneg t))
  have hL := h3.trans_le hL3
  let f := llClean ξ
  have hf : AnalyticOnNhd ℂ f (closedBall a llR) := fun w _ => ll_clean_analytic ξ w
  have hm : 0 < ‖f a‖ := lt_of_lt_of_le (by norm_num) (ll_clean_lower ξ t)
  let M := Real.exp (C*L) * ‖f a‖
  have hb : ∀ w ∈ sphere a llR, ‖f w‖ ≤ M := h ξ t
  obtain ⟨k,hk,hkm⟩ := ll_cap (M := M) hm (mul_pos hC hL) le_rfl
  obtain ⟨n,hn,z,H,hz,hH,hne,heq⟩ := ll_factor k f hf hb hkm
  have hnK : (n:ℝ) ≤ K*L := by
    apply le_trans (Nat.cast_le.mpr hn)
    apply hk.trans
    have h1 : 1 ≤ 1 / Real.log 3 * L := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h3]
      simpa using hL3
    unfold K
    rw [add_mul, div_mul_eq_mul_div]
    linarith
  have hnB : (n:ℝ) ≤ B*L := hnK.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hL.le)
  have ha : 0 < ‖H a‖ := norm_pos_iff.mpr (hne a (by norm_num))
  have hHB (w : ℂ) (hw : w ∈ closedBall a llR) :
      ‖H w‖ ≤ Real.exp (C*L + n * Real.log 16) * ‖H a‖ :=
    (ll_upper hb hz hH heq w hw).trans
      (ll_ratio (mul_pos hC hL) hm ha le_rfl (ll_lower hz heq))
  refine ⟨n,z,logDeriv H,hnB,?_,?_⟩
  · intro u
    rw [ll_order hz hH hne heq u]
    simp only [f, a, ll_clean_order]
  intro s hs
  obtain ⟨haE,heE⟩ := ll_log_bound (by positivity) hH hne hHB s hs
  refine ⟨haE, heE.trans ?_, ?_⟩
  · change _ ≤ B * L
    unfold B
    linarith only [mul_le_mul_of_nonneg_right hnK hp'.le, mul_pos hK hL]
  · intro hs' hls
    have h1 := ll_log hH heq s hs (ll_clean_ne ξ hs' hls)
    change logDeriv (llClean ξ) s = _ at h1
    rw [ll_clean_log ξ hs' hls] at h1
    linear_combination h1


end

theorem localAndRegion (q : ℕ) [NeZero q] : localLaw q ∧ region q := by
  exact ⟨ll_local q, ll_implies (ll_local q)⟩

private theorem expCoeff {x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    x ^ j / j.factorial ≤ Real.exp x := by
  exact Real.pow_div_factorial_le_exp x hx j

private theorem lambdaPos (n : ℕ) : 0 ≤ ArithmeticFunction.vonMangoldt n := by
  first
  | exact ArithmeticFunction.vonMangoldt_nonneg
  | exact ArithmeticFunction.vonMangoldt_nonneg n

private def deltaStep (h : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => f x
  | k + 1, x => deltaStep h f k (x+h) - deltaStep h f k x

private theorem deltaSucc (h : ℝ) (f : ℝ → ℝ) (k : ℕ) (x : ℝ) :
    deltaStep h f (k+1) x = deltaStep h f k (x+h) - deltaStep h f k x := by
  rw [deltaStep]

private theorem deltaMul (h a : ℝ) (f : ℝ → ℝ) (k : ℕ) (x : ℝ) :
    deltaStep h (fun y => (y-a)*f y) (k+1) x =
    (x-a)*deltaStep h f (k+1) x + ((k : ℝ)+1)*h*deltaStep h f k (x+h) := by
  induction k generalizing x with
  | zero => simp [deltaStep]; ring
  | succ k ih =>
    rw [deltaStep, ih, ih, deltaSucc h f (k+1), Nat.cast_succ]
    simp only [deltaSucc h f k]
    ring

private theorem deltaMonic {n : ℕ} (w : Fin n → ℂ) (h : ℝ) (s : Finset (Fin n)) (x : ℝ) :
    deltaStep h (fun y => ∏ i ∈ s, (y-‖w i‖)) s.card x =
      (s.card.factorial : ℝ) * h ^ s.card := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp [deltaStep]
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, deltaMul,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    rw [deltaStep, ih, ih]
    ring

private theorem deltaBound (h : ℝ) (hh : 0 ≤ h) (f : ℝ → ℝ) (k : ℕ) (x : ℝ) :
    ∃ y : ℝ, x ≤ y ∧ y ≤ x + k*h ∧ |deltaStep h f k x| ≤ 2^k * |f y| := by
  induction k generalizing x with
  | zero => exact ⟨x, le_rfl, by simp, by simp [deltaStep]⟩
  | succ k ih =>
    obtain ⟨y, hy, hy', hfy⟩ := ih x
    obtain ⟨z, hz, hz', hfz⟩ := ih (x+h)
    rw [Nat.cast_succ, pow_succ, deltaStep]
    have hab := (abs_sub _ _).trans (add_le_add hfz hfy)
    rcases le_total |f y| |f z| with hle|hle
    · exact ⟨z, by linarith, by linarith, by nlinarith [mul_le_mul_of_nonneg_left hle (show (0:ℝ) ≤ 2^k by positivity)]⟩
    · exact ⟨y, hy, by linarith, by nlinarith [mul_le_mul_of_nonneg_left hle (show (0:ℝ) ≤ 2^k by positivity)]⟩

private theorem goodRadius {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℂ) :
    ∃ v : ℝ, 1/8 ≤ v ∧ v ≤ 1/4 ∧
      Real.exp (-6 * (n:ℝ)) ≤ ∏ i, |v - ‖w i‖| := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  let h : ℝ := 1 / (8 * n)
  have hh : 0 < h := by unfold h; positivity
  have hh' : (n:ℝ)*h = 1/8 := by unfold h; field_simp
  obtain ⟨v, hv, hv', hprod⟩ := deltaBound h hh.le (fun y => ∏ i, (y - ‖w i‖)) n (1/8)
  refine ⟨v, hv, by linarith, ?_⟩
  have hf : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hid := deltaMonic w h Finset.univ (1/8)
  rw [Finset.card_univ, Fintype.card_fin] at hid
  rw [hid, abs_of_nonneg (by positivity)] at hprod
  have hlo : (1/8:ℝ)^n ≤ Real.exp n * (2^n * |∏ i, (v - ‖w i‖)|) := by
    have he := expCoeff hn'.le n

    have he' := (div_le_iff₀ hf).mp he
    rw [← hh', mul_pow]
    calc
      _ ≤ Real.exp n * n.factorial * h^n := by gcongr
      _ ≤ _ := by rw [mul_assoc]; gcongr
  have h16 : (16:ℝ)^n ≤ Real.exp (5*n) := by
    rw [mul_comm (5:ℝ), Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by norm_num) _ _
    have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    calc
      (16:ℝ) ≤ 2^5 := by norm_num
      _ ≤ (Real.exp 1)^5 := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hres : Real.exp (-6 * (n:ℝ)) ≤ |∏ i, (v - ‖w i‖)| := by
    rw [show -6 * (n:ℝ) = -(5*n+n) by ring, Real.exp_neg, inv_eq_one_div, div_le_iff₀
        (Real.exp_pos _), Real.exp_add]
    calc
      (1:ℝ) = (1/8:ℝ)^n * 8^n := by rw [← mul_pow]; norm_num
      _ ≤ Real.exp n * (2^n * |∏ i, (v - ‖w i‖)|) * 8^n := by gcongr
      _ = |∏ i, (v - ‖w i‖)| * (16^n * Real.exp n) := by
        rw [show (16:ℝ)^n = 2^n*8^n by rw [← mul_pow]; norm_num]
        ring
      _ ≤ _ := by gcongr
  rwa [Finset.abs_prod] at hres

private def moments {n : ℕ} (w a : Fin n → ℂ) (l : ℕ) (B : ℝ) : Prop :=
  ∀ k : ℕ, k < l → ‖∑ i, a i * w i ^ k‖ ≤ B

private theorem momentStep {n l : ℕ} {B : ℝ} {w a : Fin n → ℂ}
    (h : moments w a (l+1) B) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    moments w (fun j => a j * (w j - z)) l (2 * B) := by
  intro k hk
  have he : (∑ j, a j * (w j - z) * w j ^ k) = (∑ j, a j * w j ^ (k+1)) -
      z * (∑ j, a j * w j ^ k) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [he, two_mul]
  refine (norm_sub_le _ _).trans (add_le_add (h _ (by omega)) ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (h _ (by omega))

private theorem momentKill {n l : ℕ} {B : ℝ} {w a : Fin n → ℂ}
    (hw : ∀ i, ‖w i‖ ≤ 1) (s : Finset (Fin n)) (h : moments w a (l+s.card) B) :
    moments w (fun i => a i * ∏ j ∈ s, (w i - w j)) l (2 ^ s.card * B) := by
  induction s using Finset.induction_on generalizing l with
  | empty => simpa using h
  | @insert i s hi ih =>
    simp only [Finset.card_insert_of_notMem hi, Finset.prod_insert hi] at h ⊢
    rw [show l + (s.card+1) = l+1+s.card by omega] at h
    have hh := momentStep (ih h) (w i) (hw i)
    rw [pow_succ', mul_assoc]
    have eq : (fun k => a k * ((w k - w i) * ∏ j ∈ s, (w k - w j))) =
        (fun k => a k * (∏ j ∈ s, (w k - w j)) * (w k - w i)) := by
      funext k
      ring
    rw [eq]
    exact hh

private def radialGap (r : ℝ) (z : ℂ) := |r - ‖z‖|

set_option maxHeartbeats 1000000 in
private theorem divideMoments {n : ℕ} {ι : Type} (w : Fin n → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1)
    (r : ℝ) (hr : 0 ≤ r) (c : ι → ℂ) (s : Finset (Fin n)) (u : Finset ι)
    (hs : ∀ i ∈ s, r < ‖w i‖) (hu : ∀ j ∈ u, ‖c j‖ < r)
    (a : Fin n → ℂ) (ha : ∀ i, i ∉ s → a i = 0)
    (B : ℝ) (hB : 0 ≤ B) (h : moments w a s.card B) :
    (∏ i ∈ s, radialGap r (w i)) * (∏ j ∈ u, radialGap r (c j)) *
      ‖∑ i, a i / ∏ j ∈ u, (w i - c j)‖ ≤ 3 ^ (s.card + u.card) * B := by
  classical
  induction s using Finset.induction_on generalizing u a B with
  | empty =>
    have hzero : a = 0 := funext fun i => ha i (by simp)
    simp only [hzero, Pi.zero_apply, zero_div, Finset.sum_const_zero, norm_zero, mul_zero]
    positivity
  | @insert i s hi ih =>
    have hri := hs i (Finset.mem_insert_self i s)
    rw [Finset.card_insert_of_notMem hi] at h
    induction u using Finset.induction_on with
    | empty =>
      have hsum : ‖∑ j, a j‖ ≤ B := by simpa using h 0 (by omega)
      simp only [Finset.prod_empty, div_one, Finset.card_empty, add_zero, mul_one]
      have hprod : (∏ j ∈ insert i s, radialGap r (w j)) ≤
          (3:ℝ) ^ (insert i s).card := by
        rw [← Finset.prod_const]
        refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun j hj => ?_
        unfold radialGap
        rw [abs_of_neg (sub_neg.mpr (hs j hj))]
        linarith [hw j]
      exact mul_le_mul hprod hsum (norm_nonneg _) (by positivity)
    | @insert j u hj jh =>
      have hjr := hu j (Finset.mem_insert_self j u)
      have D := (norm_sub_norm_le (w i) (c j))
      have hD : 0 < ‖w i - c j‖ := by linarith
      have hdi : radialGap r (w i) ≤ ‖w i - c j‖ := by
        unfold radialGap
        rw [abs_of_neg (sub_neg.mpr hri)]
        linarith
      have hdj : radialGap r (c j) ≤ ‖w i - c j‖ := by
        unfold radialGap
        rw [abs_of_pos (sub_pos.mpr hjr)]
        linarith
      let b := fun k => a k * (w k - w i)
      have hb : ∀ k, k ∉ s → b k = 0 := by
        intro k hk
        by_cases hki : k = i
        · simp [b, hki]
        · simp [b, ha k (by simp [hki, hk])]
      have hm := ih (u := insert j u) (a := b) (B := 2*B)
        (fun k hk => hs k (Finset.mem_insert_of_mem hk)) hu
        hb (by positivity) (momentStep h _ (hw i))
      have hl := jh (fun k hk => hu k (Finset.mem_insert_of_mem hk))
      let F (v : Finset ι) (f : Fin n → ℂ) := ∑ k, f k / ∏ t ∈ v, (w k - c t)
      have hid : (w i - c j) * F (insert j u) a = F u a - F (insert j u) b := by
        unfold F
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k ∈ insert i s
        · have hk' := hs k hk
          have hne : w k - c j ≠ 0 := sub_ne_zero.mpr (fun he => by rw [he] at hk'; linarith)
          rw [Finset.prod_insert hj]
          dsimp [b]
          have hprod : (∏ t ∈ u, (w k - c t)) ≠ 0 := by
            refine Finset.prod_ne_zero_iff.mpr fun t ht => sub_ne_zero.mpr ?_
            intro he
            rw [he] at hk'
            exact (lt_asymm hk') (hu t (Finset.mem_insert_of_mem ht))
          field_simp
          ring
        · simp [b, ha k hk]
      let X := ∏ k ∈ s, radialGap r (w k)
      let Y := ∏ t ∈ u, radialGap r (c t)
      let d := ‖w i - c j‖
      let p := radialGap r (w i)
      let q := radialGap r (c j)
      have hx : 0 ≤ X := Finset.prod_nonneg (fun _ _ => abs_nonneg _)
      have hy : 0 ≤ Y := Finset.prod_nonneg (fun _ _ => abs_nonneg _)
      have hp : 0 ≤ p := abs_nonneg _
      have hq : 0 ≤ q := abs_nonneg _
      rw [Finset.prod_insert hi, Finset.prod_insert hj,
        Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem hj]
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi] at hl
      rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj] at hm
      apply le_of_mul_le_mul_left _ hD
      calc
        _ = p*X*(q*Y) * ‖(w i - c j) * F (insert j u) a‖ := by rw [norm_mul]; dsimp [p,X,q,Y,F]; ring
        _ ≤ p*X*(q*Y) * (‖F u a‖ + ‖F (insert j u) b‖) := by
          rw [hid]; exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
        _ = q*(p*X*Y*‖F u a‖) + p*(X*(q*Y)*‖F (insert j u) b‖) := by ring
        _ ≤ d*(3^(s.card+1+u.card) * B) + d*(3^(s.card+(u.card+1)) * (2*B)) :=
          add_le_add (mul_le_mul hdj hl (by positivity) hD.le) (mul_le_mul hdi hm (by positivity) hD.le)
        _ = _ := by rw [show s.card+1+u.card = s.card+(u.card+1) by omega,
            show s.card+1+(u.card+1) = s.card+(u.card+1)+1 by omega, pow_succ _ (s.card+(u.card+1))]; dsimp [d]; ring

private theorem powerNumeric {n M u : ℕ} (hn : 1 ≤ n) (hnM : n ≤ M) (hu : u ≤ n)
    {r : ℝ} (hr : 1/8 ≤ r) :
    (3:ℝ) ^ (n+M) * (2^u * Real.exp (-21*(M:ℝ))) < Real.exp (-6*(n:ℝ)) * r^M := by
  have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h3 : (3:ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
  have h8 : Real.exp (-3) ≤ r := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    have he8 : (8:ℝ) ≤ Real.exp 3 := by
      rw [show (3:ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
      exact (show (8:ℝ) = 2*2*2 by norm_num).le.trans
        (mul_le_mul (mul_le_mul h2 h2 (by norm_num) (Real.exp_pos _).le)
          h2 (by norm_num) (by positivity))
    nlinarith
  calc
    _ ≤ Real.exp 2 ^ (n+M) * (Real.exp 1 ^ u * Real.exp (-21*(M:ℝ))) := by gcongr
    _ < Real.exp (-6*(n:ℝ)) * Real.exp (-3) ^ M := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
        ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_lt_exp, Nat.cast_add]
      linarith [show (u:ℝ) ≤ n by exact_mod_cast hu,
        show (n:ℝ) ≤ M by exact_mod_cast hnM, show (1:ℝ) ≤ n by exact_mod_cast hn]
    _ ≤ _ := by gcongr

set_option maxHeartbeats 1000000 in
private theorem provePower : powerSum := by
  classical
  intro n M hn hnM w hw hw'
  obtain ⟨i₀, hi₀⟩ := hw'
  obtain ⟨r, hr, hr', hp⟩ := goodRadius hn w
  have hr0 : 0 < r := by linarith
  have hne : ∀ i, r ≠ ‖w i‖ := by
    intro i hi
    have hz : (∏ j, |r - ‖w j‖|) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    exact (not_le.mpr (Real.exp_pos _)) (hp.trans_eq hz)
  let s := Finset.univ.filter fun i => r < ‖w i‖
  let t := Finset.univ.filter fun i => ¬ r < ‖w i‖
  have hs : ∀ i ∈ s, r < ‖w i‖ := fun _ hi => (Finset.mem_filter.mp hi).2
  have ht : ∀ i ∈ t, ‖w i‖ < r := fun i hi =>
    lt_of_le_of_ne (le_of_not_gt (Finset.mem_filter.mp hi).2) (hne i).symm
  have hcard : s.card + t.card = n := by
    dsimp [s,t]
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hpos : 1 ≤ s.card :=
    Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩⟩
  by_contra! hsmall
  let B := Real.exp (-21*(M:ℝ))
  have hB : 0 < B := Real.exp_pos _
  have hm : moments w (fun i => w i ^ M) (s.card+t.card) B := by
    intro k hk
    simpa only [pow_add] using (hsmall (M+k) (by omega) (by omega)).le
  let a := fun i => w i ^ M * ∏ j ∈ t, (w i - w j)
  have ha : ∀ i, i ∉ s → a i = 0 := by
    intro i hi
    have hit : i ∈ t := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
    have hz : (∏ j ∈ t, (w i - w j)) = 0 := Finset.prod_eq_zero hit (by simp)
    simp [a, hz]
  let c : Fin n ⊕ Fin M → ℂ := Sum.elim w (fun _ => 0)
  let u := t.disjSum (Finset.univ : Finset (Fin M))
  have hu : ∀ j ∈ u, ‖c j‖ < r := by
    rintro (j|j) hj
    · exact ht j (by simpa [u] using hj)
    · simpa [c] using hr0
  have hmain := divideMoments w hw r hr0.le c s u hs hu a ha (2^t.card * B)
    (by positivity) (momentKill hw t hm)
  have hid : (∑ i, a i / ∏ j ∈ u, (w i - c j)) = (s.card:ℂ) := by
    rw [← Finset.sum_subset (Finset.subset_univ s) (by
      intro i _ hi; simp [ha i hi])]
    calc
      _ = ∑ _i ∈ s, (1:ℂ) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := hs i hi
        have hw0 : w i ≠ 0 := norm_pos_iff.mp (hr0.trans hi')
        have hprod : (∏ j ∈ t, (w i - w j)) ≠ 0 := by
          refine Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr ?_
          intro he
          rw [he] at hi'
          exact (lt_asymm hi') (ht j hj)
        simp only [u, Finset.prod_disjSum, c, Sum.elim_inl, Sum.elim_inr, sub_zero,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [mul_comm (∏ j ∈ t, (w i - w j))]
        exact div_self (mul_ne_zero (pow_ne_zero _ hw0) hprod)
      _ = _ := by simp
  have hgap : (∏ i ∈ s, radialGap r (w i)) * (∏ j ∈ u, radialGap r (c j)) =
      (∏ i, |r - ‖w i‖|) * r^M := by
    have hz : radialGap r 0 = r := by simp [radialGap, abs_of_pos hr0]
    simp only [u, Finset.prod_disjSum, c, Sum.elim_inl, Sum.elim_inr, hz,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_assoc]
    unfold s t
    rw [Finset.prod_filter_mul_prod_filter_not] <;> rfl
  have hcu : s.card + u.card = n+M := by
    simp only [u, Finset.card_disjSum, Finset.card_univ, Fintype.card_fin]
    omega
  rw [hid, Complex.norm_natCast, hgap, hcu] at hmain
  apply (not_lt_of_ge hmain)
  refine (powerNumeric hn hnM (show t.card ≤ n by omega) hr).trans_le ?_
  exact (mul_le_mul_of_nonneg_right hp (by positivity)).trans
    (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hpos))

private def blockBound (a d : ℕ → ℝ) (A : ℝ) : Prop :=
  ∀ (x : ℝ) (s : Finset ℕ), (∀ i ∈ s, x ≤ d i ∧ d i ≤ x + 1) → (∑ i ∈ s, a i) ≤ A

private theorem decaySum (a d : ℕ → ℝ) (A : ℝ) (ha : ∀ i, 0 ≤ a i)
    (hd : ∀ i, 0 ≤ d i) (hA : 0 ≤ A) (h : blockBound a d A)
    (b : ℝ) (hb : 0 < b) (s : Finset ℕ) :
    (∑ i ∈ s, a i * Real.exp (-b * d i)) ≤ (1+b)*A/b := by
  classical
  let B := (1+b)*A/b
  have hstep : A + Real.exp (-b)*B ≤ B := by
    rw [Real.exp_neg]
    have h1 : (Real.exp b)⁻¹ ≤ (1+b)⁻¹ :=
      by rw [← one_div, ← one_div]; exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp b])
    calc
      _ ≤ A + (1+b)⁻¹ * B := by unfold B; gcongr
      _ = B := by unfold B; field_simp; ring
  have aux (k : ℕ) (x : ℝ) (u : Finset ℕ) (hu : ∀ i ∈ u, x ≤ d i ∧ d i < x + k) :
      (∑ i ∈ u, a i * Real.exp (-b * (d i - x))) ≤ B := by
    induction k generalizing x u with
    | zero =>
      have he : u = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
        intro i hi
        have := hu i hi
        simp at this
        exact (not_lt_of_ge this.1) this.2)
      rw [he, Finset.sum_empty]
      unfold B
      positivity
    | succ k ih =>
      rw [← Finset.sum_filter_add_sum_filter_not u (fun i => d i < x + 1)]
      refine le_trans (add_le_add ?_ ?_) hstep
      · refine le_trans (Finset.sum_le_sum ?_) (h x _ ?_)
        · intro i hi
          obtain ⟨hi, _⟩ := Finset.mem_filter.mp hi
          exact mul_le_of_le_one_right (ha i) (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le)
              (sub_nonneg.mpr (hu i hi).1)))
        · intro i hi
          obtain ⟨hi, hi'⟩ := Finset.mem_filter.mp hi
          exact ⟨(hu i hi).1, hi'.le⟩
      · let v := u.filter fun i => ¬ d i < x+1
        have hv : ∀ i ∈ v, x+1 ≤ d i ∧ d i < x+1+k := by
          intro i hi
          obtain ⟨hi, hi'⟩ := Finset.mem_filter.mp hi
          have hh := (hu i hi).2
          rw [Nat.cast_succ] at hh
          exact ⟨le_of_not_gt hi', by linarith⟩
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (x+1) v hv) (Real.exp_pos (-b)).le)
        rw [Finset.mul_sum]
        apply le_of_eq
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_left_comm, ← Real.exp_add]
        ring_nf
  obtain ⟨m, hm⟩ := exists_nat_gt (∑ i ∈ s, d i)
  have hu : ∀ i ∈ s, 0 ≤ d i ∧ d i < 0 + (m:ℝ) := by
    intro i hi
    rw [zero_add]
    exact ⟨hd i, lt_of_le_of_lt (Finset.single_le_sum (fun j _ => hd j) hi) hm⟩
  simpa only [sub_zero] using aux m 0 s hu

private theorem gaussRow (a d : ℕ → ℝ) (A : ℝ) (ha : ∀ i, 0 ≤ a i)
    (hA : 0 ≤ A) (h : blockBound a d A) (y : ℝ) (s : Finset ℕ) :
    (∑ i ∈ s, a i * Real.exp (-((d i - y)^2))) ≤ 4 * Real.exp 1 * A := by
  have hh : blockBound a (fun i => |d i - y|) (2*A) := by
    intro x u hu
    rw [← Finset.sum_filter_add_sum_filter_not u (fun i => y ≤ d i), two_mul]
    refine add_le_add (h (x+y) _ ?_) (h (y-x-1) _ ?_)
    · intro i hi
      obtain ⟨hi, hi'⟩ := Finset.mem_filter.mp hi
      have ht := hu i hi
      dsimp only at ht
      rw [abs_of_nonneg (sub_nonneg.mpr hi')] at ht
      constructor <;> linarith
    · intro i hi
      obtain ⟨hi, hi'⟩ := Finset.mem_filter.mp hi
      have ht := hu i hi
      dsimp only at ht
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hi'))] at ht
      constructor <;> linarith
  have he := decaySum a _ (2*A) ha (fun i => abs_nonneg _) (by positivity) hh 1 (by norm_num) s
  calc
    _ ≤ Real.exp 1 * ∑ i ∈ s, a i * Real.exp (-1 * |d i - y|) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_left_comm, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (ha i)
      rw [Real.exp_le_exp]
      nlinarith [sq_abs (d i - y), sq_nonneg (|d i - y| - 1/2)]
    _ ≤ Real.exp 1 * ((1+1)*(2*A)/1) := mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
    _ = _ := by ring

private def tailWeight (η T : ℝ) (n : ℕ) : ℝ :=
  if T ^ 4 < (n:ℝ) then η * ArithmeticFunction.vonMangoldt n / n else 0

private def tailAmp (η T : ℝ) (j n : ℕ) : ℝ :=
  tailWeight η T n * Real.exp (-(η * Real.log n)) *
    (η * Real.log n) ^ j / j.factorial

private def freq (T : ℝ) (n : ℕ) : ℝ := T * Real.log n

private theorem natLogPos (n : ℕ) : 0 ≤ Real.log n := by
  rcases Nat.eq_zero_or_pos n with hn|hn
  · simp [hn]
  exact Real.log_nonneg (by exact_mod_cast hn)

private theorem weightPos {η : ℝ} (hη : 0 < η) (T : ℝ) (n : ℕ) :
    0 ≤ tailWeight η T n := by
  unfold tailWeight
  split
  · exact div_nonneg (mul_nonneg hη.le (lambdaPos n)) (by positivity)
  · exact le_rfl

private theorem ampPos {η : ℝ} (hη : 0 < η) (T : ℝ) (j n : ℕ) :
    0 ≤ tailAmp η T j n := by
  have hw := weightPos hη T n
  have hn := natLogPos n
  unfold tailAmp
  positivity

private theorem ampLe {η : ℝ} (hη : 0 < η) (T : ℝ) (j n : ℕ) :
    tailAmp η T j n ≤ tailWeight η T n := by
  let u := η * Real.log n
  have hu : 0 ≤ u := mul_nonneg hη.le (natLogPos n)
  have he := expCoeff hu j
  calc
    _ = tailWeight η T n * (Real.exp (-u) * (u ^ j / j.factorial)) := by
      unfold tailAmp u
      ring
    _ ≤ tailWeight η T n * (Real.exp (-u) * Real.exp u) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le) (weightPos hη T n)
    _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

private theorem ampLeExp {η T : ℝ} (hη : 0 < η) (hT : 0 < T) (j n : ℕ) :
    tailAmp η T j n ≤ 2^j * (tailWeight η T n * Real.exp (-(η/(2*T)) * freq T n)) := by
  let u := η * Real.log n
  have hu : 0 ≤ u := mul_nonneg hη.le (natLogPos n)
  have he := expCoeff (div_nonneg hu (by norm_num : (0:ℝ) ≤ 2)) j
  calc
    _ = 2^j * (tailWeight η T n * (Real.exp (-u) * ((u/2)^j / j.factorial))) := by
      unfold tailAmp u
      rw [div_pow]
      field_simp
    _ ≤ 2^j * (tailWeight η T n * (Real.exp (-u) * Real.exp (u/2))) := by
      have := weightPos hη T n
      gcongr
    _ = _ := by
      rw [← Real.exp_add, show -u + u/2 = -(η/(2*T)) * freq T n by
        unfold u freq; field_simp; ring]

private theorem ampSum {η T C : ℝ} (hη : 0 < η) (hη' : η ≤ 1/4) (hT : 3 ≤ T)
    (hC : 0 < C) (hb : blockBound (tailWeight η T) (freq T) (C*η/T))
    (j : ℕ) (s : Finset ℕ) : (∑ i ∈ s, tailAmp η T j i) ≤ 2^j * (4*C) := by
  have ht : 0 < T := by linarith
  have he := decaySum _ _ _ (weightPos hη T) (fun i => mul_nonneg ht.le (natLogPos i))
    (by positivity : 0 ≤ C*η/T) hb (η/(2*T)) (by positivity) s
  refine (Finset.sum_le_sum (fun i _ => ampLeExp hη ht j i)).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (he.trans ?_) (by positivity)
  calc
    _ = (1 + η/(2*T)) * (2*C) := by field_simp
    _ ≤ (1 + 1) * (2*C) := by
      have h1 : η/(2*T) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
      gcongr
    _ = _ := by ring

private theorem ampSummable {η T : ℝ} (hη : 0 < η) (hT : 0 < T) (j : ℕ) :
    Summable (tailAmp η T j) := by
  have hs : Summable (fun n : ℕ => 1 / (n:ℝ) ^ (1+η/4)) :=
    Real.summable_one_div_nat_rpow.mpr (by linarith)
  refine Summable.of_nonneg_of_le (ampPos hη T j) ?_ (hs.mul_left ((2:ℝ)^j * 4))
  intro n
  refine (ampLeExp hη hT j n).trans ?_
  rw [mul_assoc ((2:ℝ)^j)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold tailWeight
  split
  next hn =>
    have hn0 : (0:ℝ) < n := lt_trans (by positivity) hn
    let v := η / 4 * Real.log n
    have hv : η * ArithmeticFunction.vonMangoldt n ≤ 4 * Real.exp v := by
      have hl : ArithmeticFunction.vonMangoldt n ≤ Real.log n :=
        by first | exact ArithmeticFunction.vonMangoldt_le_log | exact ArithmeticFunction.vonMangoldt_le_log n
      have he := Real.add_one_le_exp v
      unfold v at he
      linarith only [he, mul_le_mul_of_nonneg_left hl hη.le]
    have he : -(η / (2*T)) * freq T n = -v + -v := by
      unfold v freq
      field_simp
      <;> ring
    rw [he, Real.rpow_def_of_pos hn0, show Real.log n * (1+η/4) = Real.log n + v by
      unfold v; ring, Real.exp_add (Real.log n), Real.exp_log hn0]
    calc
      _ ≤ (4 * Real.exp v / n) * Real.exp (-v + -v) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hv hn0.le) (Real.exp_pos _).le
      _ = _ := by
        rw [Real.exp_add, Real.exp_neg]
        field_simp
  next => rw [zero_mul]; positivity


private theorem termNorm {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q)
    {η : ℝ} (hη : 0 < η) (T : ℝ) (j : ℕ) (t : ℝ) (n : ℕ) :
    ‖tailTerm ξ η T j t n‖ ≤ tailAmp η T j n := by
  have ha := ampPos hη T j n
  by_cases h : T ^ 4 < (n:ℝ)
  · have he : tailTerm ξ η T j t n =
        ξ (n : ZMod q) * (tailAmp η T j n : ℂ) *
          Complex.exp (-(t : ℂ) * Complex.I * Real.log n) := by
      simp only [tailTerm, tailAmp, tailWeight, if_pos h]
    rw [he, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha,
      Complex.norm_exp, show (-(t:ℂ) * Complex.I * (Real.log (n:ℝ) : ℂ)).re = 0 by
        simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_im, Complex.neg_im,
          Complex.I_re, zero_mul, mul_zero, sub_zero, neg_zero, add_zero],
      Real.exp_zero, mul_one]
    exact mul_le_of_le_one_left ha (DirichletCharacter.norm_le_one ξ _)
  · simp [tailTerm, h, ha]

private theorem termCont {q : ℕ} (ξ : DirichletCharacter ℂ q)
    (η T : ℝ) (j n : ℕ) : Continuous fun t => tailTerm ξ η T j t n := by
  by_cases h : T ^ 4 < (n:ℝ) <;> simp only [tailTerm, h, if_true, if_false] <;> fun_prop

private theorem seriesRegular {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q)
    {η T : ℝ} (hη : 0 < η) (hT : 0 < T) (j : ℕ) :
    (∀ t : ℝ, Summable (tailTerm ξ η T j t)) ∧
      Continuous (fun t : ℝ => ∑' n, tailTerm ξ η T j t n) := by
  have hs := ampSummable hη hT j
  refine ⟨fun t => Summable.of_norm_bounded hs (termNorm ξ hη T j t), ?_⟩
  exact continuous_tsum (fun n => termCont ξ η T j n) hs (fun n t => termNorm ξ hη T j t n)

private def weightLaw : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (η T : ℝ), 0 < η → η ≤ 1/4 → 3 ≤ T →
    blockBound (tailWeight η T) (freq T) (C*η/T)

private def gaussianLaw : Prop :=
  ∃ G : ℝ, 0 < G ∧ ∀ (q : ℕ) [NeZero q] (ξ : DirichletCharacter ℂ q)
    (η T : ℝ), 0 < η → 3 ≤ T → ∀ (j : ℕ) (s : Finset ℕ),
      (∫ t in (-2*T)..(2*T), ‖∑ n ∈ s, tailTerm ξ η T j t n‖^2) ≤
        G*T * ∑ i ∈ s, tailAmp η T j i *
          ∑ k ∈ s, tailAmp η T j k * Real.exp (-((freq T k - freq T i)^2))

private theorem kernelBound {η T C : ℝ} (hη : 0 < η) (hη' : η ≤ 1/4) (hT : 3 ≤ T)
    (hC : 0 < C) (hb : blockBound (tailWeight η T) (freq T) (C*η/T))
    (j : ℕ) (s : Finset ℕ) :
    (∑ i ∈ s, tailAmp η T j i *
      ∑ k ∈ s, tailAmp η T j k * Real.exp (-((freq T k - freq T i)^2))) ≤
        (2^j * (4*C)) * (4 * Real.exp 1 * (C*η/T)) := by
  have ht : 0 < T := by linarith
  have ha : blockBound (tailAmp η T j) (freq T) (C*η/T) := by
    intro x u hu
    exact (Finset.sum_le_sum fun i _ => ampLe hη T j i).trans (hb x u hu)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ampSum hη hη' hT hC hb j s) (by positivity))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (gaussRow _ _ _ (ampPos hη T j) (by positivity) ha (freq T i) s) (ampPos hη T j i)

private theorem tailFromLaws (q : ℕ) [NeZero q] (hw : weightLaw) (hg : gaussianLaw) :
    tailMS q := by
  obtain ⟨C, hC, hw⟩ := hw
  obtain ⟨G, hG, hg⟩ := hg
  refine ⟨16 * G * Real.exp 1 * C^2, by positivity, ?_⟩
  intro ξ η T hη hη' hT j
  have ht : 0 < T := by linarith
  have hb := hw η T hη hη' hT
  obtain ⟨hs, hc⟩ := seriesRegular ξ hη ht j
  refine ⟨hs, hc, ?_⟩
  let f (N : ℕ) (t : ℝ) := ‖∑ i ∈ Finset.range N, tailTerm ξ η T j t i‖^2
  let g (t : ℝ) := ‖∑' n, tailTerm ξ η T j t n‖^2
  have hfin (N : ℕ) : (∫ t in (-2*T)..(2*T), f N t) ≤
      16 * G * Real.exp 1 * C^2 * η * 2^j := by
    refine (hg q ξ η T hη hT j _).trans ?_
    refine (mul_le_mul_of_nonneg_left (kernelBound hη hη' hT hC hb j _) (by positivity)).trans ?_
    apply le_of_eq
    field_simp
    <;> ring
  have hfc (N : ℕ) : Continuous (f N) := by
    unfold f
    exact (continuous_finsetSum _ (fun i _ => termCont ξ η T j i)).norm.pow _
  have hbd (N : ℕ) (t : ℝ) : ‖f N t‖ ≤ (2^j * (4*C))^2 := by
    unfold f
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    refine (norm_sum_le _ _).trans ?_
    exact (Finset.sum_le_sum (fun i _ => termNorm ξ hη T j t i)).trans
      (ampSum hη hη' hT hC hb j _)
  have hlim (t : ℝ) : Filter.Tendsto (fun N => f N t) Filter.atTop (nhds (g t)) :=
    ((hs t).hasSum.tendsto_sum_nat.norm.pow 2)
  have hab : -2*T ≤ 2*T := by linarith
  have hconv : Filter.Tendsto (fun N => ∫ t in (-2*T)..(2*T), f N t) Filter.atTop
      (nhds (∫ t in (-2*T)..(2*T), g t)) := by
    simp only [intervalIntegral.integral_of_le hab]
    exact MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ => (2^j * (4*C))^2)
      (fun N => (hfc N).aestronglyMeasurable)
      (MeasureTheory.integrableOn_const (by simp))
      (fun N => Filter.Eventually.of_forall (hbd N))
      (Filter.Eventually.of_forall hlim)
  exact le_of_tendsto hconv (Filter.Eventually.of_forall hfin)

private def envelope (T t : ℝ) := Real.exp (-((t/(2*T))^2))
private def wave (v t : ℝ) := Complex.exp ((v:ℂ)*t*Complex.I)
private def gaussianTransform : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 3 ≤ T → ∀ v : ℝ,
    MeasureTheory.Integrable (fun t => (envelope T t : ℂ) * wave v t) ∧
      ‖∫ t : ℝ, (envelope T t : ℂ) * wave v t‖ ≤
        K * T * Real.exp (-((T*v)^2))

private def coeff {q : ℕ} (ξ : DirichletCharacter ℂ q) (η T : ℝ) (j i : ℕ) : ℂ :=
  ξ (i : ZMod q) * (tailAmp η T j i : ℂ)

private theorem coeffBound {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q)
    {η : ℝ} (hη : 0 < η) (T : ℝ) (j i : ℕ) :
    ‖coeff ξ η T j i‖ ≤ tailAmp η T j i := by
  unfold coeff
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ampPos hη T j i)]
  exact mul_le_of_le_one_left (ampPos hη T j i) (DirichletCharacter.norm_le_one ξ _)

private theorem termWave {q : ℕ} (ξ : DirichletCharacter ℂ q)
    (η T : ℝ) (j : ℕ) (t : ℝ) (i : ℕ) :
    tailTerm ξ η T j t i = coeff ξ η T j i * wave (-Real.log i) t := by
  unfold coeff tailTerm tailAmp tailWeight wave
  split
  · congr 2
    push_cast
    ring
  · simp

open scoped ComplexConjugate in
private theorem envelopeSquare {q : ℕ} (ξ : DirichletCharacter ℂ q)
    (η T : ℝ) (j : ℕ) (s : Finset ℕ) (t : ℝ) :
    ((envelope T t * ‖∑ i ∈ s, tailTerm ξ η T j t i‖^2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ k ∈ s, (coeff ξ η T j i * conj (coeff ξ η T j k)) *
        ((envelope T t:ℂ) * wave (Real.log k - Real.log i) t) := by
  have hh (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_mul, hh, map_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [termWave, termWave, map_mul]
  have he : wave (-Real.log i) t * conj (wave (-Real.log k) t) =
      wave (Real.log k - Real.log i) t := by
    unfold wave
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [← he]
  ring

private theorem envelopeBound (T : ℝ) (hT : 3 ≤ T) (f : ℝ → ℝ)
    (hf : Continuous f) (hp : ∀ t, 0 ≤ f t)
    (hi : MeasureTheory.Integrable (fun t => ((envelope T t * f t : ℝ) : ℂ))) :
    (∫ t in (-2*T)..(2*T), f t) ≤
      Real.exp 1 * ‖∫ t : ℝ, ((envelope T t * f t : ℝ) : ℂ)‖ := by
  have ht : 0 < T := by linarith
  have hr : MeasureTheory.Integrable (fun t => envelope T t * f t) := by
    exact hi.re
  have hc : Continuous (fun t => Real.exp 1 * (envelope T t * f t)) := by
    unfold envelope
    fun_prop
  have he : (∫ t : ℝ, ((envelope T t * f t : ℝ) : ℂ)) =
      ((∫ t : ℝ, envelope T t * f t : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ) (f := fun t => envelope T t * f t)
  rw [intervalIntegral.integral_of_le (by linarith : -2*T ≤ 2*T), he, Complex.norm_real]
  calc
    _ ≤ ∫ t in Set.Ioc (-2*T) (2*T), Real.exp 1 * (envelope T t * f t) := by
      refine MeasureTheory.setIntegral_mono_on (hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        ?_ measurableSet_Ioc ?_
      · exact (hr.const_mul _).integrableOn
      intro t ht'
      have h1 : -1 ≤ t/(2*T) := by
        rw [le_div_iff₀ (by positivity)]
        linarith [ht'.1]
      have h2 : t/(2*T) ≤ 1 := by
        rw [div_le_iff₀ (by positivity)]
        linarith [ht'.2]
      rw [← mul_assoc]
      apply le_mul_of_one_le_left (hp t)
      unfold envelope
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
    _ ≤ ∫ t : ℝ, Real.exp 1 * (envelope T t * f t) := by
      refine MeasureTheory.setIntegral_le_integral (hr.const_mul _) (Filter.Eventually.of_forall ?_)
      intro t
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (hp t))
    _ ≤ _ := by
      rw [MeasureTheory.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le

open scoped ComplexConjugate in
set_option maxHeartbeats 1000000 in
private theorem gaussianFromTransform (h : gaussianTransform) : gaussianLaw := by
  obtain ⟨K, hK, hk⟩ := h
  refine ⟨Real.exp 1*K, by positivity, ?_⟩
  intro q hq ξ η T hη hT j s
  have ht : 0 < T := by linarith
  let f := fun t => ‖∑ i ∈ s, tailTerm ξ η T j t i‖^2
  let b := coeff ξ η T j
  let g := fun (i k : ℕ) (t : ℝ) => (b i * conj (b k)) *
    ((envelope T t:ℂ) * wave (Real.log k - Real.log i) t)
  have hi (i k : ℕ) : MeasureTheory.Integrable (g i k) :=
    (hk T hT _).1.const_mul _
  have his (i : ℕ) : MeasureTheory.Integrable (fun t => ∑ k ∈ s, g i k t) :=
    MeasureTheory.integrable_finsetSum _ (fun k _ => hi i k)
  have he : (fun t => ((envelope T t * f t : ℝ) : ℂ)) =
      (fun t => ∑ i ∈ s, ∑ k ∈ s, g i k t) := funext (envelopeSquare ξ η T j s)
  have hi' : MeasureTheory.Integrable (fun t => ((envelope T t * f t : ℝ) : ℂ)) := by
    rw [he]
    exact MeasureTheory.integrable_finsetSum _ (fun i _ => his i)
  have hf : Continuous f :=
    (continuous_finsetSum _ (fun i _ => termCont ξ η T j i)).norm.pow _
  refine (envelopeBound T hT f hf (fun _ => sq_nonneg _) hi').trans ?_
  rw [he, MeasureTheory.integral_finsetSum s (fun i _ => his i),
    mul_assoc (Real.exp 1), mul_assoc (Real.exp 1)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [MeasureTheory.integral_finsetSum s (fun k _ => hi i k), Finset.mul_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  unfold g
  rw [MeasureTheory.integral_const_mul, norm_mul, norm_mul, RCLike.norm_conj]
  refine (mul_le_mul (mul_le_mul (coeffBound ξ hη T j i) (coeffBound ξ hη T j k)
    (norm_nonneg _) (ampPos hη T j i)) (hk T hT _).2 (norm_nonneg _)
      (mul_nonneg (ampPos hη T j i) (ampPos hη T j k))).trans ?_
  unfold freq
  rw [mul_sub T]
  exact le_of_eq (by ring)

private theorem transformBound : gaussianTransform := by
  have hπ := Real.pi_pos
  refine ⟨2 * Real.sqrt Real.pi, by positivity, ?_⟩
  intro T hT v
  have ht : 0 < T := by linarith
  let b : ℂ := ((1 / (2*T)^2 : ℝ) : ℂ)
  have hb : 0 < b.re := by
    change 0 < (1:ℝ) / (2*T)^2
    positivity
  have hb0 : b ≠ 0 := by
    intro he
    rw [he, Complex.zero_re] at hb
    exact lt_irrefl _ hb
  let A : ℂ := Real.pi / b
  have hA : A ≠ 0 := div_ne_zero (by exact_mod_cast hπ.ne') hb0
  have hc : ‖A ^ (1/2:ℂ)‖ = 2 * Real.sqrt Real.pi * T := by
    have hsq : ‖A ^ (1/2:ℂ)‖^2 = (2 * Real.sqrt Real.pi * T)^2 := by
      rw [← norm_pow, sq, ← Complex.cpow_add _ _ hA, show (1/2:ℂ) + 1/2 = 1 by norm_num,
        Complex.cpow_one]
      unfold A b
      rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hπ.le,
        Real.norm_of_nonneg (by positivity), mul_pow (2 * Real.sqrt Real.pi) T,
        mul_pow 2 (Real.sqrt Real.pi), Real.sq_sqrt hπ.le]
      field_simp
      <;> ring
    nlinarith [norm_nonneg (A ^ (1/2:ℂ)), show 0 ≤ 2 * Real.sqrt Real.pi * T by positivity]
  have hi : (∫ x : ℝ, (envelope T x:ℂ) * wave v x) =
      A ^ (1/2:ℂ) * Complex.exp (-(v:ℂ)^2/(4*b)) := by
    refine Eq.trans ?_ (fourierIntegral_gaussian hb (v:ℂ))
    congr 1
    funext x
    unfold wave envelope b
    rw [mul_comm, Complex.ofReal_exp]
    push_cast
    have ht' : (T:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    congr 2 <;> field_simp <;> ring
  have hn : ‖∫ x : ℝ, (envelope T x:ℂ) * wave v x‖ =
      2 * Real.sqrt Real.pi * T * Real.exp (-((T*v)^2)) := by
    rw [hi, norm_mul, hc, Complex.norm_exp]
    have he : -(v:ℂ)^2/(4*b) = ((-((T*v)^2):ℝ):ℂ) := by
      have ht' : (T:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      unfold b
      push_cast
      field_simp
      <;> ring
    rw [he, Complex.ofReal_re]
  refine ⟨?_, hn.le⟩
  by_contra h
  rw [MeasureTheory.integral_undef h, norm_zero] at hn
  exact (show 0 < 2 * Real.sqrt Real.pi * T * Real.exp (-((T*v)^2)) by positivity).ne hn


private def localLambda : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (T : ℝ), 3 ≤ T → T^4 < (N:ℝ) →
    ∀ s : Finset ℕ, (∀ n ∈ s, N ≤ n ∧ (n:ℝ) ≤ (N:ℝ) + 2*(N:ℝ)/T) →
      (∑ n ∈ s, ArithmeticFunction.vonMangoldt n) ≤ C*N/T

private theorem freqWindow {N n : ℕ} {T : ℝ} (hT : 3 ≤ T) (hN : T^4 < (N:ℝ))
    (hn : N ≤ n) (hf : freq T n ≤ freq T N + 1) :
    (n:ℝ) ≤ (N:ℝ) + 2*(N:ℝ)/T := by
  have ht : 0 < T := by linarith
  have hN0 : (0:ℝ) < N := lt_trans (by positivity) hN
  have hn0 : (0:ℝ) < n := hN0.trans_le (by exact_mod_cast hn)
  have he : 1-1/T ≤ (N:ℝ)/n := by
    calc
      _ ≤ Real.exp (Real.log N - Real.log n) := by
        refine le_trans ?_ (Real.add_one_le_exp _)
        unfold freq at hf
        have hlog : Real.log n - Real.log N ≤ 1/T := by
          rw [le_div_iff₀ ht]; linarith
        linarith
      _ = _ := by rw [Real.exp_sub, Real.exp_log hN0, Real.exp_log hn0]
  have he' : (T-1)*n ≤ T*N := by
    rw [le_div_iff₀ hn0] at he
    field_simp at he
    linarith
  have h2 : (n:ℝ) ≤ 2*N := by
    apply le_of_mul_le_mul_left _ (show 0 < T-1 by linarith)
    nlinarith [mul_nonneg (show 0 ≤ T-2 by linarith) hN0.le]
  rw [← sub_le_iff_le_add', le_div_iff₀ ht]
  linarith

private theorem weightOfLocal (h : localLambda) : weightLaw := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, ?_⟩
  intro η T hη _ hT x s hs
  have ht : 0 < T := by linarith
  let u := s.filter fun i : ℕ => T^4 < (i:ℝ)
  have he : (∑ i ∈ s, tailWeight η T i) =
      ∑ i ∈ u, η * ArithmeticFunction.vonMangoldt i / i := by
    simp only [tailWeight, u, Finset.sum_filter]
  rw [he]
  rcases u.eq_empty_or_nonempty with hu|hu
  · rw [hu, Finset.sum_empty]
    positivity
  let N := u.min' hu
  have hNu : N ∈ u := u.min'_mem hu
  obtain ⟨hNs, hN⟩ := Finset.mem_filter.mp hNu
  have hN0 : (0:ℝ) < N := lt_trans (by positivity) hN
  have hw : ∀ n ∈ u, N ≤ n ∧ (n:ℝ) ≤ (N:ℝ) + 2*(N:ℝ)/T := by
    intro n hn
    have hle : N ≤ n := u.min'_le n hn
    refine ⟨hle, freqWindow hT hN hle ?_⟩
    linarith [(hs n (Finset.mem_filter.mp hn).1).2, (hs N hNs).1]
  calc
    _ ≤ ∑ i ∈ u, η * ArithmeticFunction.vonMangoldt i / N := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hl : (N:ℝ) ≤ i := by exact_mod_cast (hw i hi).1
      exact div_le_div_of_nonneg_left
        (mul_nonneg hη.le (lambdaPos i)) hN0 hl
    _ = η * (∑ i ∈ u, ArithmeticFunction.vonMangoldt i) / N := by
      rw [← Finset.sum_div, ← Finset.mul_sum]
    _ ≤ η * (C*N/T) / N := by have := h N T hT hN u hw; gcongr
    _ = _ := by field_simp

private theorem gramExpand (J D : Finset ℕ) (a b : ℕ → ℝ) (X : ℕ → ℕ → ℝ) :
    (∑ n ∈ J, b n * (∑ d ∈ D, a d * X n d)^2) =
      ∑ d ∈ D, ∑ e ∈ D, a d * a e * ∑ n ∈ J, b n * X n d * X n e := by
  calc
    _ = ∑ n ∈ J, ∑ d ∈ D, ∑ e ∈ D, a d * a e * (b n * X n d * X n e) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun e _ => (Finset.mul_sum _ _ _).symm

private theorem selbergSquare (J D : Finset ℕ) (a φ : ℕ → ℝ) (X Y : ℕ → ℕ → ℝ)
    (H G R : ℝ) (hH : 0 ≤ H)
    (hX : ∀ d ∈ D, ∀ e ∈ D, |(∑ n ∈ J, X n d * X n e) -
      H * ∑ l ∈ D, φ l * Y l d * Y l e| ≤ 1)
    (hG : (∑ l ∈ D, φ l * (∑ d ∈ D, a d * Y l d)^2) ≤ G)
    (hR : (∑ d ∈ D, |a d|) ≤ R) :
    (∑ n ∈ J, (∑ d ∈ D, a d * X n d)^2) ≤ H*G + R^2 := by
  have hprod := gramExpand J D a (fun _ => 1) X
  simp only [one_mul] at hprod
  have hm := gramExpand D D a φ Y
  rw [hprod]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hG hH)
    (pow_le_pow_left₀ (Finset.sum_nonneg fun d _ => abs_nonneg _) hR 2))
  rw [hm, Finset.mul_sum, sq, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d hd => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e he => ?_
  let v := ∑ n ∈ J, X n d * X n e
  let m := ∑ l ∈ D, φ l * Y l d * Y l e
  calc
    a d*a e*v = H*(a d*a e*m) + (a d*a e)*(v-H*m) := by ring
    _ ≤ _ := by
      refine add_le_add le_rfl ((le_abs_self _).trans ?_)
      rw [abs_mul, abs_mul]
      exact mul_le_of_le_one_right (by positivity) (hX d hd e he)

private def sieveFrame (B : ℝ) (N : ℕ) (T : ℝ) (s : Finset ℕ) : Prop :=
  ∃ (J D b : Finset ℕ) (a φ : ℕ → ℝ) (X Y : ℕ → ℕ → ℝ) (G R : ℝ),
    1 ≤ G ∧ R^2 ≤ (N:ℝ)/T ∧ s ⊆ J ∧ b ⊆ s ∧
    (∀ d ∈ D, ∀ e ∈ D, |(∑ n ∈ J, X n d * X n e) -
      (2*(N:ℝ)/T) * ∑ l ∈ D, φ l * Y l d * Y l e| ≤ 1) ∧
    (∑ l ∈ D, φ l * (∑ d ∈ D, a d * Y l d)^2) ≤ G ∧
    (∑ d ∈ D, |a d|) ≤ R ∧
    (∑ i ∈ b, ArithmeticFunction.vonMangoldt i) ≤ |B| * (N:ℝ)/T ∧
    ∀ i ∈ s, i ∉ b → ArithmeticFunction.vonMangoldt i ≠ 0 →
      ArithmeticFunction.vonMangoldt i ≤ 18*G ∧ (∑ d ∈ D, a d * X i d) = G

private theorem lambdaOfSieve (B : ℝ)
    (h : ∀ (N : ℕ) (T : ℝ), 3 ≤ T → T^4 < (N:ℝ) →
      ∀ s : Finset ℕ, (∀ n ∈ s, N ≤ n ∧ (n:ℝ) ≤ (N:ℝ) + 2*(N:ℝ)/T) → sieveFrame B N T s) :
    localLambda := by
  refine ⟨54 + |B|, by positivity, ?_⟩
  intro N T hT hN s hs
  have ht : 0 < T := by linarith
  obtain ⟨J,D,b,a,φ,X,Y,G,R,hG,hR,hJ,hb,hX,hm,hl,hbad,hgood⟩ := h N T hT hN s hs
  have hg : 0 < G := by linarith
  have hh := selbergSquare J D a φ X Y _ G R (by positivity : 0 ≤ 2*(N:ℝ)/T) hX hm hl
  let W i := ∑ d ∈ D, a d * X i d
  have hu : (∑ i ∈ s \ b, ArithmeticFunction.vonMangoldt i) ≤ 54 * (N:ℝ) / T := by
    apply le_of_mul_le_mul_left _ hg
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ s \ b, 18 * W i ^ 2 := by
        refine Finset.sum_le_sum fun i hi => ?_
        by_cases hi' : ArithmeticFunction.vonMangoldt i = 0
        · rw [hi', mul_zero]; positivity
        obtain ⟨his, hib⟩ := Finset.mem_sdiff.mp hi
        obtain ⟨hle, he⟩ := hgood i his hib hi'
        unfold W
        rw [he]
        exact (mul_le_mul_of_nonneg_left hle hg.le).trans_eq (by ring)
      _ ≤ ∑ i ∈ J, 18 * W i ^ 2 := by
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi => hJ (Finset.mem_sdiff.mp hi).1) (fun i _ _ => by positivity)
      _ ≤ 18 * (2*(N:ℝ)/T * G + R^2) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hh (by norm_num)
      _ ≤ _ := by
        have hnr : R^2 ≤ N/T*G := hR.trans (le_mul_of_one_le_right (by positivity) hG)
        calc
          _ ≤ 18 * (2*(N:ℝ)/T * G + N/T*G) := by gcongr
          _ = _ := by ring
  rw [← Finset.sum_sdiff hb]
  exact (add_le_add hu hbad).trans_eq (by ring)

private def small (z : ℕ) := Finset.Icc 1 z
private def hits (i d : ℕ) : ℝ := if d ∣ i then 1 else 0
private def row (l d : ℕ) : ℝ := if l ∣ d then 1 / (d:ℝ) else 0

private theorem smallMem {z d : ℕ} : d ∈ small z ↔ 1 ≤ d ∧ d ≤ z :=
  Finset.mem_Icc

private theorem meanEntry {z d e : ℕ} (hd : d ∈ small z) (he : e ∈ small z) :
    (∑ l ∈ small z, (Nat.totient l : ℝ) * row l d * row l e) =
      1 / (Nat.lcm d e : ℝ) := by
  have hd0 : 0 < d := (smallMem.mp hd).1
  have he0 : 0 < e := (smallMem.mp he).1
  have hg := Nat.gcd_pos_of_pos_left e hd0
  have hl := Nat.lcm_pos hd0 he0
  have hset : (small z).filter (fun l => l ∣ Nat.gcd d e) = (Nat.gcd d e).divisors := by
    ext l
    rw [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2, hg.ne'⟩, fun h =>
      ⟨smallMem.mpr ⟨Nat.pos_of_dvd_of_pos h.1 hg,
        (Nat.le_of_dvd hd0 (dvd_trans h.1 (Nat.gcd_dvd_left _ _))).trans (smallMem.mp hd).2⟩,
        h.1⟩⟩
  calc
    _ = ∑ l ∈ small z,
        if l ∣ Nat.gcd d e then (Nat.totient l : ℝ) / (d*e : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases h₁ : l ∣ d <;> by_cases h₂ : l ∣ e <;>
        simp [row, Nat.dvd_gcd_iff, h₁, h₂, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
    _ = _ := by
      rw [← Finset.sum_filter, hset, ← Finset.sum_div, ← Nat.cast_sum, Nat.sum_totient]
      have hid : (Nat.gcd d e : ℝ) * Nat.lcm d e = (d:ℝ)*e := by
        exact_mod_cast Nat.gcd_mul_lcm d e
      rw [div_eq_div_iff (by positivity) (by positivity), one_mul]
      exact hid

private theorem multipleCount (a b m : ℕ) (hm : 0 < m) :
    ((Finset.Ioc a b).filter fun i => m ∣ i).card = b / m - a / m := by
  rw [← Nat.card_Ioc]
  symm
  refine Finset.card_bij (fun i _ => i*m) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ioc.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨(Nat.div_lt_iff_lt_mul hm).mp hlo, (Nat.le_div_iff_mul_le hm).mp hhi⟩,
      dvd_mul_left _ _⟩
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_right hm h
  · intro i hi
    obtain ⟨hi, hd⟩ := Finset.mem_filter.mp hi
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ioc.mp hi
    have he := Nat.div_mul_cancel hd
    refine ⟨i/m, Finset.mem_Ioc.mpr ⟨?_, Nat.div_le_div_right hhi⟩, he⟩
    rw [Nat.div_lt_iff_lt_mul hm, he]
    exact hlo

private theorem multipleApprox {N m : ℕ} (hN : 0 < N) (hm : 0 < m) (H : ℝ) (hH : 0 ≤ H) :
    |(((⌊(N:ℝ) + H⌋₊ / m - (N-1) / m : ℕ) : ℝ)) - H * (1 / (m:ℝ))| ≤ 1 := by
  let a := (N-1) / m
  let b := ⌊(N:ℝ) + H⌋₊ / m
  have ha : a*m < N := by
    have : a*m ≤ N-1 := Nat.div_mul_le_self _ _
    omega
  have ha' : N ≤ (a+1)*m := by
    have : N-1 < (a+1)*m := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)
    omega
  have hle : N ≤ ⌊(N:ℝ) + H⌋₊ := Nat.le_floor (by linarith)
  have hab : a ≤ b := Nat.div_le_div_right ((Nat.sub_le _ _).trans hle)
  have hb : (b:ℝ)*m ≤ (N:ℝ)+H := by
    refine le_trans ?_ (Nat.floor_le (by positivity))
    exact_mod_cast (show b*m ≤ ⌊(N:ℝ) + H⌋₊ from Nat.div_mul_le_self _ _)
  have hb' : (N:ℝ)+H < ((b:ℝ)+1)*m := by
    refine (Nat.lt_floor_add_one _).trans_le ?_
    exact_mod_cast (show ⌊(N:ℝ) + H⌋₊ + 1 ≤ (b+1)*m from
      (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _))
  have ha₁ : (a:ℝ)*m < N := by exact_mod_cast ha
  have ha₂ : (N:ℝ) ≤ ((a:ℝ)+1)*m := by exact_mod_cast ha'
  rw [Nat.cast_sub hab, abs_le]
  change -1 ≤ (b:ℝ) - a - H * (1 / (m:ℝ)) ∧ (b:ℝ) - a - H * (1 / (m:ℝ)) ≤ 1
  constructor <;> field_simp <;> linarith

private theorem pairApprox {N z d e : ℕ} (hN : 0 < N) (H : ℝ) (hH : 0 ≤ H)
    (hd : d ∈ small z) (he : e ∈ small z) :
    |(∑ n ∈ Finset.Ioc (N-1) ⌊(N:ℝ) + H⌋₊, hits n d * hits n e) -
      H * ∑ l ∈ small z, (Nat.totient l:ℝ) * row l d * row l e| ≤ 1 := by
  have hl : 0 < Nat.lcm d e :=
    Nat.lcm_pos (smallMem.mp hd).1 (smallMem.mp he).1
  have h (n : ℕ) : hits n d * hits n e = if Nat.lcm d e ∣ n then (1:ℝ) else 0 := by
    by_cases hd' : d ∣ n <;> by_cases he' : e ∣ n <;>
      simp [hits, Nat.lcm_dvd_iff, hd', he']
  simp only [h, meanEntry hd he, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    multipleCount _ _ _ hl]
  exact multipleApprox hN hl H hH

private def mob (j : ℕ) : ℝ := (ArithmeticFunction.moebius j : ℝ)

private theorem mobBound (n : ℕ) : |mob n| ≤ 1 := by
  unfold mob
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))

private theorem mobSq {n : ℕ} (hn : Squarefree n) : mob n ^ 2 = 1 := by
  unfold mob
  exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hn

private theorem mobSum {n : ℕ} (hn : n ≠ 0) :
    (∑ i ∈ n.divisors, mob i) = if n = 1 then 1 else 0 := by
  unfold mob
  have hζ (k : ℕ) (hk : k ≠ 0) :
      (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ) k = 1 := by
    change ((ArithmeticFunction.zeta k : ℕ) : ℤ) = 1
    have h : ArithmeticFunction.zeta k = 1 := by
      change (if k = 0 then (0:ℕ) else 1) = 1
      exact if_neg hk
    rw [h, Nat.cast_one]
  have he : (∑ i ∈ n.divisors, ArithmeticFunction.moebius i) =
      (ArithmeticFunction.moebius * (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n := by
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
      (f := fun i j => ArithmeticFunction.moebius i *
        (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ) j)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hd := (Nat.mem_divisors.mp hi).1
    have hn' := Nat.pos_of_ne_zero hn
    have hpos := Nat.div_pos (Nat.le_of_dvd hn' hd) (Nat.pos_of_dvd_of_pos hd hn')
    simp only [hζ (n/i) hpos.ne', mul_one]
  rw [← Int.cast_sum, he, ArithmeticFunction.moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply]
  split <;> simp

private def mass (z : ℕ) : ℝ := ∑ j ∈ small z, mob j ^ 2 / (j:ℝ)

private def factor (d j : ℕ) : ℝ :=
  if d ∣ j then (d : ℝ) * mob (j/d) * (mob j / (j:ℝ)) else 0

private def sieveA (z d : ℕ) := ∑ j ∈ small z, factor d j

private theorem sieveOne (z : ℕ) : sieveA z 1 = mass z := by
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [factor, sq, mul_div_assoc]

private theorem massLower {z : ℕ} (hz : 1 ≤ z) : 1 ≤ mass z := by
  have h : 1 ∈ small z := smallMem.mpr ⟨le_rfl,hz⟩
  have hle := Finset.single_le_sum (f := fun j : ℕ => mob j ^ 2 / (j:ℝ))
    (s := small z) (fun j _ => by positivity) h
  simpa [mass, mob] using hle

private theorem factorBound {z d j : ℕ} (hj : j ∈ small z) : |factor d j| ≤ 1 := by
  have hj0 : 0 < j := (smallMem.mp hj).1
  unfold factor
  split
  next h =>
    have hd : (d:ℝ) ≤ j := by exact_mod_cast Nat.le_of_dvd hj0 h
    rw [abs_mul, abs_mul, abs_div, Nat.abs_cast, Nat.abs_cast]
    calc
      _ ≤ (j:ℝ) * 1 * (1 / (j:ℝ)) := by
        have h₁ := mobBound (j/d)
        have h₂ := mobBound j
        gcongr
      _ = 1 := by field_simp
  next => norm_num

private theorem coeffTotal (z : ℕ) :
    (∑ d ∈ small z, |sieveA z d|) ≤ (z:ℝ)^2 := by
  have hc : (small z).card = z := by simp [small, Nat.card_Icc]
  calc
    _ ≤ ∑ _d ∈ small z, ∑ _j ∈ small z, (1 : ℝ) := by
      refine Finset.sum_le_sum fun d _ => ?_
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j hj => factorBound hj)
    _ = _ := by simp [hc, sq]

private theorem swapDivisor {j l d : ℕ} (hlj : l ∣ j) (hdj : d ∣ j) (hld : l ∣ d) :
    j / d ∣ j / l := by
  rw [Nat.dvd_div_iff_mul_dvd hlj]
  have h := mul_dvd_mul_right hld (j / d)
  rwa [Nat.mul_div_cancel' hdj] at h

private theorem mobInverse {z l j : ℕ} (hl : l ∈ small z) (hj : j ∈ small z) :
    (∑ d ∈ small z, if l ∣ d ∧ d ∣ j then mob (j/d) else 0) =
      if l = j then 1 else 0 := by
  rw [← Finset.sum_filter]
  by_cases hlj : l ∣ j
  · have hj0 : 0 < j := (smallMem.mp hj).1
    have hdiv : 0 < j/l := Nat.div_pos (Nat.le_of_dvd hj0 hlj) (smallMem.mp hl).1
    have heq : j/l = 1 ↔ l = j := by
      constructor
      · intro he
        simpa [he] using Nat.mul_div_cancel' hlj
      · rintro rfl
        exact Nat.div_self hj0
    calc
      _ = ∑ r ∈ (j/l).divisors, mob r := by
        refine Finset.sum_bij (fun d _ => j / d) ?_ ?_ ?_ (fun d _ => rfl)
        · intro d hd
          obtain ⟨_,hld,hdj⟩ := Finset.mem_filter.mp hd
          exact Nat.mem_divisors.mpr ⟨swapDivisor hlj hdj hld, hdiv.ne'⟩
        · intro d hd e he heq'
          have hdj := (Finset.mem_filter.mp hd).2.2
          have hej := (Finset.mem_filter.mp he).2.2
          have h := congrArg (fun t => j / t) heq'
          simpa only [Nat.div_div_self hdj hj0.ne', Nat.div_div_self hej hj0.ne'] using h
        · intro r hr
          have hr' := (Nat.mem_divisors.mp hr).1
          have hrj : r ∣ j := dvd_trans hr' (Nat.div_dvd_of_dvd hlj)
          have hdj : j/r ∣ j := Nat.div_dvd_of_dvd hrj
          have hld : l ∣ j/r := by
            rw [Nat.dvd_div_iff_mul_dvd hrj, mul_comm]
            exact (Nat.dvd_div_iff_mul_dvd hlj).mp hr'
          have hd : j/r ∈ small z := smallMem.mpr ⟨Nat.pos_of_dvd_of_pos hdj hj0,
            (Nat.le_of_dvd hj0 hdj).trans (smallMem.mp hj).2⟩
          exact ⟨j/r, Finset.mem_filter.mpr ⟨hd,hld,hdj⟩, Nat.div_div_self hrj hj0.ne'⟩
      _ = _ := by rw [mobSum hdiv.ne', if_congr heq rfl rfl]
  · rw [if_neg (show l ≠ j from fun he => hlj (by rw [he]))]
    exact Finset.sum_eq_zero fun d hd =>
      (hlj (dvd_trans (Finset.mem_filter.mp hd).2.1 (Finset.mem_filter.mp hd).2.2)).elim

private theorem transformed {z l : ℕ} (hl : l ∈ small z) :
    (∑ d ∈ small z, sieveA z d * row l d) = mob l / (l:ℝ) := by
  unfold sieveA
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j ∈ small z, (if l = j then (1:ℝ) else 0) * (mob j / (j:ℝ)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← mobInverse hl hj, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd0 : 0 < d := (smallMem.mp hd).1
      by_cases h₁ : d ∣ j <;> by_cases h₂ : l ∣ d <;>
        simp [factor, row, h₁, h₂] <;> field_simp
    _ = _ := by simp [ite_mul, hl]

private theorem diagonal (z : ℕ) :
    (∑ l ∈ small z, (Nat.totient l:ℝ) * (∑ d ∈ small z, sieveA z d * row l d)^2) ≤
      mass z := by
  refine Finset.sum_le_sum fun l hl => ?_
  rw [transformed hl]
  have hl0 : 0 < l := (smallMem.mp hl).1
  have ht : (Nat.totient l : ℝ) ≤ l := by exact_mod_cast Nat.totient_le l
  calc
    _ ≤ (l:ℝ) * (mob l / (l:ℝ))^2 := by gcongr
    _ = _ := by field_simp

private theorem sqFreePart (n : ℕ) (hn : 0 < n) :
    ∃ k j : ℕ, n = k^2*j ∧ Squarefree j := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : Squarefree n
    · exact ⟨1,n,by simp,h⟩
    unfold Squarefree at h
    push Not at h
    obtain ⟨d,hd,hu⟩ := h
    have hd0 := Nat.pos_of_dvd_of_pos (dvd_trans (dvd_mul_right d d) hd) hn
    have hd1 : 1 < d := by
      have : d ≠ 1 := fun h => hu (h.symm ▸ isUnit_one)
      omega
    obtain ⟨m,rfl⟩ := hd
    have hm : 0 < m := Nat.pos_of_dvd_of_pos (dvd_mul_left _ _) hn
    have hlt : m < d*d*m := by
      have : 1 < d*d := by nlinarith
      simpa using Nat.mul_lt_mul_of_pos_right this hm
    obtain ⟨k,j,hk,hj⟩ := ih m hlt hm
    exact ⟨d*k,j,by rw [hk]; ring,hj⟩

private theorem invSq (z : ℕ) : (∑ k ∈ small z, (1:ℝ) / (k:ℝ)^2) ≤ 2 := by
  have h : (∑ k ∈ small z, (1:ℝ) / (k:ℝ)^2) ≤ 2 - 2/((z:ℝ)+1) := by
    induction z with
    | zero => simp [small]
    | succ z ih =>
      have he : small (z+1) = insert (z+1) (small z) := by
        ext i
        simp only [smallMem, Finset.mem_insert]
        omega
      have hne : z+1 ∉ small z := by simp [smallMem]
      have hz : (1:ℝ) ≤ (z:ℝ)+1 := by simp
      rw [he, Finset.sum_insert hne, Nat.cast_succ]
      refine (add_le_add le_rfl ih).trans ?_
      field_simp
      <;> nlinarith
  exact h.trans (sub_le_self _ (by positivity))

private theorem dominant (z : ℕ) :
    (∑ n ∈ small z, (1:ℝ) / (n:ℝ)) ≤ 2 * mass z := by
  let F (k j n : ℕ) : ℝ :=
    if n = k^2*j then (1/(k:ℝ)^2)*(mob j ^ 2 / (j:ℝ)) else 0
  have hF (k j n : ℕ) : 0 ≤ F k j n := by unfold F; split <;> positivity
  calc
    _ ≤ ∑ n ∈ small z, ∑ k ∈ small z, ∑ j ∈ small z, F k j n := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hn0 : 0 < n := (smallMem.mp hn).1
      obtain ⟨k,j,he,hj⟩ := sqFreePart n hn0
      have hm (l : ℕ) (hl : l ∣ n) : l ∈ small z := smallMem.mpr
        ⟨Nat.pos_of_dvd_of_pos hl hn0, (Nat.le_of_dvd hn0 hl).trans (smallMem.mp hn).2⟩
      have hk' : k ∈ small z := hm _ (by rw [he,sq]; exact dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _))
      have hj' : j ∈ small z := hm _ (he.symm ▸ dvd_mul_left _ _)
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun k => ∑ j ∈ small z, F k j n) (fun k _ => Finset.sum_nonneg fun j _ => hF k j n) hk')
      refine le_trans ?_ (Finset.single_le_sum (f := fun j => F k j n) (fun j _ => hF k j n) hj')
      unfold F
      rw [if_pos he, he, mobSq hj, Nat.cast_mul, Nat.cast_pow, div_mul_div_comm, one_mul]
    _ ≤ (∑ k ∈ small z, (1:ℝ) / (k:ℝ)^2) * mass z := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [Finset.sum_comm, mass, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      unfold F
      rw [Finset.sum_ite_eq']
      split <;> first | exact le_rfl | positivity
    _ ≤ _ := mul_le_mul_of_nonneg_right (invSq z) (by unfold mass; exact Finset.sum_nonneg fun j _ => by positivity)

private theorem smallLog (z : ℕ) :
    Real.log ((z:ℝ)+1) ≤ ∑ n ∈ small z, (1:ℝ) / (n:ℝ) := by
  induction z with
  | zero => simp [small]
  | succ z ih =>
    have he : small (z+1) = insert (z+1) (small z) := by
      ext i
      simp only [smallMem, Finset.mem_insert]
      omega
    have hne : z+1 ∉ small z := by simp [smallMem]
    rw [he, Finset.sum_insert hne, Nat.cast_succ]
    have h1 : 0 < (z:ℝ)+1 := by positivity
    have h2 : 0 < (z:ℝ)+1+1 := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos h2 h1)
    rw [Real.log_div h2.ne' h1.ne', add_div, div_self h1.ne'] at h
    linarith

private theorem level {N : ℕ} {T : ℝ} (hT : 3 ≤ T) (hN : T^4 < (N:ℝ)) :
    ∃ z : ℕ, 1 ≤ z ∧ z < N ∧ ((z:ℝ)^2)^2 ≤ (N:ℝ)/T ∧ Real.log (2*N) ≤ 18 * mass z := by
  have ht : 0 < T := by linarith
  have ht2 : 1 < T^2 := by nlinarith
  have ht4 : T^2 < T^4 := by nlinarith [mul_lt_mul_of_pos_right ht2 (sq_pos_of_pos ht)]
  have hN1 : 1 < (N:ℝ) := ht2.trans (ht4.trans hN)
  let r := Real.sqrt (Real.sqrt (Real.sqrt (N:ℝ)))
  have hr : r^8 = N := by
    unfold r
    rw [show (8:ℕ) = 2*2*2 by norm_num, pow_mul, pow_mul, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hr0 : 0 ≤ r := by unfold r; positivity
  have hr1 : 1 ≤ r := by
    by_contra! h
    have : r ^ 8 ≤ 1 := pow_le_one₀ hr0 h.le
    linarith
  let z := ⌊r⌋₊
  have hz : 1 ≤ z := Nat.le_floor (by simpa using hr1)
  have hz1 : (1:ℝ) ≤ z := by exact_mod_cast hz
  have hz8 : (z:ℝ)^8 ≤ N := (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hr0) 8).trans_eq hr
  have hzN : z < N := by
    have hzle : (z:ℝ) ≤ N := (le_self_pow₀ hz1 (by norm_num : (8:ℕ) ≠ 0)).trans hz8
    have hlt : (z:ℝ) < N := by
      by_contra! h
      have he := le_antisymm hzle h
      rw [he] at hz8
      have hh : (N:ℝ)^2 ≤ (N:ℝ)^8 := pow_le_pow_right₀ hN1.le (by norm_num)
      nlinarith
    exact_mod_cast hlt
  refine ⟨z,hz,hzN,?_,?_⟩
  · rw [le_div_iff₀ ht]
    have hsq : (((z:ℝ)^2)^2*T)^2 ≤ (N:ℝ)^2 := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
      exact (mul_le_mul hz8 (ht4.trans hN).le (sq_nonneg _) (by positivity)).trans_eq (sq _).symm
    nlinarith [show 0 ≤ ((z:ℝ)^2)^2*T by positivity]
  · have hN' : (N:ℝ) ≤ ((z:ℝ)+1)^8 := by
      rw [← hr]
      exact pow_le_pow_left₀ hr0 (Nat.lt_floor_add_one r).le _
    have hlog : Real.log (2*N) ≤ Real.log (((z:ℝ)+1)^9) := by
      refine Real.log_le_log (by positivity) ?_
      rw [show (9:ℕ) = 8+1 by norm_num, pow_succ'] <;> gcongr <;> linarith
    rw [Real.log_pow] at hlog
    norm_num at hlog
    linarith [(smallLog z).trans (dominant z)]

private theorem hitsPrime {z i : ℕ} (hz : 1 ≤ z) (hi : Nat.Prime i) (hzi : z < i) :
    (∑ d ∈ small z, sieveA z d * hits i d) = mass z := by
  rw [Finset.sum_eq_single_of_mem 1 (smallMem.mpr ⟨le_rfl,hz⟩), sieveOne]
  · simp [hits]
  · intro d hd hne
    have hnd : ¬ d ∣ i := by
      intro h
      have he : d = i := (hi.eq_one_or_self_of_dvd _ h).resolve_left hne
      exact (not_lt_of_ge (smallMem.mp hd).2) (he.symm ▸ hzi)
    simp [hits,hnd]

private theorem badBound (B : ℝ) (hB : ∀ x, Chebyshev.psi x - Chebyshev.theta x ≤ B * Real.sqrt x)
    {N : ℕ} {T : ℝ} (hT : 3 ≤ T) (hN : T^4 < (N:ℝ))
    (s : Finset ℕ) (hlo : ∀ i ∈ s, 0 < i) (hhi : ∀ i ∈ s, (i:ℝ) ≤ 2*N) :
    (∑ i ∈ s.filter (fun i => ¬ Nat.Prime i), ArithmeticFunction.vonMangoldt i) ≤ |B| * (N:ℝ)/T := by
  have ht : 0 < T := by linarith
  have hN' : (0:ℝ) < N := lt_trans (by positivity) hN
  have hroot : Real.sqrt (2*N) ≤ (N:ℝ)/T := by
    rw [le_div_iff₀ ht]
    have hT' : 2 ≤ T^2 := by nlinarith
    have h : T^2*2 ≤ (N:ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hT' (sq_nonneg T)]
    have hs : (Real.sqrt (2*N)*T)^2 ≤ (N:ℝ)^2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h hN'.le]
    nlinarith [show 0 ≤ Real.sqrt (2*N)*T by positivity]
  calc
    _ ≤ Chebyshev.psi (2*N) - Chebyshev.theta (2*N) := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => lambdaPos i)
      intro i hi
      obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo i hi,Nat.le_floor (hhi i hi)⟩,hp⟩
    _ ≤ B * Real.sqrt (2*N) := hB _
    _ ≤ |B| * ((N:ℝ)/T) :=
      mul_le_mul (le_abs_self B) hroot (Real.sqrt_nonneg _) (abs_nonneg _)
    _ = _ := by ring

private theorem buildFrame (B : ℝ) (hB : ∀ x, Chebyshev.psi x - Chebyshev.theta x ≤ B * Real.sqrt x)
    (N : ℕ) (T : ℝ) (hT : 3 ≤ T) (hN : T^4 < (N:ℝ))
    (s : Finset ℕ) (hs : ∀ n ∈ s, N ≤ n ∧ (n:ℝ) ≤ (N:ℝ) + 2*(N:ℝ)/T) :
    sieveFrame B N T s := by
  have ht : 0 < T := by linarith
  have hN' : (0:ℝ) < N := lt_trans (by positivity) hN
  have hN0 : 0 < N := by exact_mod_cast hN'
  have hhi (i : ℕ) (hi : i ∈ s) : (i:ℝ) ≤ 2*N := by
    have hle : 2*(N:ℝ)/T ≤ N := by
      rw [div_le_iff₀ ht]
      nlinarith
    linarith [(hs i hi).2]
  obtain ⟨z,hz,hzN,hR,hlog⟩ := level hT hN
  let H := 2*(N:ℝ)/T
  let b := s.filter fun i => ¬ Nat.Prime i
  refine ⟨Finset.Ioc (N-1) ⌊(N:ℝ)+H⌋₊, small z, b, sieveA z,
    fun l => (Nat.totient l:ℝ), hits, row, mass z, (z:ℝ)^2, massLower hz,
    hR, ?_, Finset.filter_subset _ _, fun _ hd _ he => pairApprox hN0 H (by unfold H; positivity) hd he,
    diagonal z, coeffTotal z, ?_, ?_⟩
  · intro i hi
    obtain ⟨h₁,h₂⟩ := hs i hi
    exact Finset.mem_Ioc.mpr ⟨by omega, Nat.le_floor h₂⟩
  · exact badBound B hB hT hN s (fun i hi => hN0.trans_le (hs i hi).1) hhi
  · intro i hi hib _
    have hp : Nat.Prime i := by
      by_contra hn
      exact hib (Finset.mem_filter.mpr ⟨hi,hn⟩)
    have hi0 : (0:ℝ) < i := by exact_mod_cast hp.pos
    have h : ArithmeticFunction.vonMangoldt i ≤ Real.log i :=
      by first | exact ArithmeticFunction.vonMangoldt_le_log | exact ArithmeticFunction.vonMangoldt_le_log i
    exact ⟨h.trans ((Real.log_le_log hi0 (hhi i hi)).trans hlog),
      hitsPrime hz hp (hzN.trans_le (hs i hi).1)⟩

theorem meanAndPower (q : ℕ) [NeZero q] : tailMS q ∧ powerSum := by
  obtain ⟨B,hB⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  exact ⟨tailFromLaws q (weightOfLocal (lambdaOfSieve B (buildFrame B hB)))
    (gaussianFromTransform transformBound), provePower⟩

private def cnS (η t : ℝ) : ℂ := ⟨1 + η, t⟩

private def cnW (η t : ℝ) (u : ℂ) : ℂ := (η : ℂ) / (cnS η t - u)

private theorem cnLeft {q : ℕ} [NeZero q] {ξ : DirichletCharacter ℂ q}
    (hr : region q) {u : ℂ} (hu : 0 < orderL ξ u) : u.re ≤ 1 := by
  obtain ⟨c,hc,h⟩ := hr
  by_contra! hn
  have hh := h ξ (max 3 |u.im|) (le_max_left _ _) u hu (by linarith) (le_max_right _ _)
  exact (not_lt_of_ge (hc.le.trans hh))
    (mul_neg_of_neg_of_pos (sub_neg.mpr hn)
      (Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_left _ _))))

private theorem cnBasic {η t : ℝ} (hη : 0 < η) {u : ℂ} (hu : u.re ≤ 1) :
    cnS η t ≠ u ∧ ‖cnW η t u‖ ≤ 1 ∧ ‖cnW η t u‖ ^ 2 ≤ (cnW η t u).re := by
  have hr : η ≤ (cnS η t - u).re := by
    simp only [Complex.sub_re, cnS]
    linarith
  have hn := hr.trans (Complex.re_le_norm _)
  have hp := hη.trans_le hn
  have hne := sub_ne_zero.mp (norm_pos_iff.mp hp)
  refine ⟨hne, ?_, ?_⟩
  · rw [cnW, norm_div, Complex.norm_real, Real.norm_of_nonneg hη.le]
    exact div_le_one_of_le₀ hn hp.le
  rw [cnW, norm_div, Complex.norm_real, Real.norm_of_nonneg hη.le, div_pow,
    div_eq_mul_inv (η : ℂ), Complex.re_ofReal_mul, Complex.inv_re,
    Complex.normSq_eq_norm_sq, ← mul_div_assoc, sq η]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr hη.le) (by positivity)

private theorem cnClose {η t : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 4)
    {u : ℂ} (hu : u.re ≤ 1) (hg : gap u ≤ η) (ht : |t - u.im| ≤ η) :
    ‖u - (⟨2,t⟩ : ℂ)‖ ≤ 7 / 4 ∧ 1 / 4 < ‖cnW η t u‖ := by
  unfold gap at hg
  constructor
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re, Complex.sub_im, abs_of_nonpos (show u.re - 2 ≤ 0 by linarith),
      abs_sub_comm u.im]
    linarith
  rw [cnW, norm_div, Complex.norm_real, Real.norm_of_nonneg hη.le,
    lt_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (cnBasic (t := t) hη hu).1))]
  have h := Complex.norm_le_abs_re_add_abs_im (cnS η t - u)
  simp only [cnS, Complex.sub_re, Complex.sub_im,
    abs_of_nonneg (show 0 ≤ 1 + η - u.re by linarith)] at h
  unfold cnS
  linarith

private theorem cnLocal {q : ℕ} [NeZero q] {ξ : DirichletCharacter ℂ q}
    {t : ℝ} {m : ℕ} {v : Fin m → ℂ}
    (hl : ∀ u : ℂ, copies v u = if ‖u - (⟨2,t⟩ : ℂ)‖ ≤ 7 / 4 then orderL ξ u else 0)
    (hr : region q) (i : Fin m) : (v i).re ≤ 1 := by
  have h : 0 < copies v (v i) :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  rw [hl] at h
  split at h
  · exact cnLeft hr h
  · simp at h

private theorem cnCut :
    Real.exp (-60) < 1 / 4 := by
  rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos _) (by norm_num : (0:ℝ) < 4)]
  linarith [Real.add_one_le_exp 60]

private theorem cnPow {m : ℕ} {w : Fin m → ℂ} {M : ℕ} (hM : 4 ≤ M)
    (hw : ∀ i, ‖w i‖ ≤ 1) (he : ∃ i, 1 / 4 < ‖w i‖)
    (hb : (∑ i, ‖w i‖ ^ 2) ≤ (M : ℝ) * Real.exp (-60) ^ 2) (hp : powerSum) :
    ∃ j : ℕ, M ≤ j ∧ j ≤ 2 * M ∧
      Real.exp (-21 * ((M : ℝ) + 1)) ≤ ‖∑ i, w i ^ (j + 1)‖ +
        (M : ℝ) * Real.exp (-60 * ((M : ℝ) - 1)) := by
  classical
  let s := Finset.univ.filter fun i => Real.exp (-60) ≤ ‖w i‖
  have hs : s.card ≤ M := by
    have h : (s.card : ℝ) * Real.exp (-60) ^ 2 ≤ (M : ℝ) * Real.exp (-60) ^ 2 := calc
      _ = ∑ _i ∈ s, Real.exp (-60) ^ 2 := by simp
      _ ≤ ∑ i ∈ s, ‖w i‖ ^ 2 := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := (Finset.mem_filter.mp hi).2
        gcongr
      _ ≤ ∑ i, ‖w i‖ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
      _ ≤ _ := hb
    exact_mod_cast le_of_mul_le_mul_right h (by positivity)
  obtain ⟨i,hi⟩ := he
  have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (cnCut.trans hi).le⟩
  let e := s.equivFin
  obtain ⟨k,hk,hk',hk''⟩ := hp s.card (M+1) (Finset.card_pos.mpr ⟨i,his⟩)
    (by omega) (fun l => w (e.symm l)) (fun l => hw _) ⟨e ⟨i,his⟩, by simpa using hi⟩
  have hsum : (∑ l, w (e.symm l) ^ k) = ∑ l ∈ s, w l ^ k :=
    (Equiv.sum_comp e.symm (fun l : s => w l ^ k)).trans (Finset.sum_attach s (fun l => w l ^ k))
  rw [hsum, Nat.cast_add, Nat.cast_one] at hk''
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  refine ⟨j, by omega, by omega, hk''.trans ?_⟩
  let r := Finset.univ.filter fun l => ¬Real.exp (-60) ≤ ‖w l‖
  have hsplit : (∑ l ∈ s, w l ^ (j+1)) + (∑ l ∈ r, w l ^ (j+1)) =
      ∑ l, w l ^ (j+1) := Finset.sum_filter_add_sum_filter_not _ _ _
  have htail : ‖∑ l ∈ r, w l ^ (j+1)‖ ≤ (M : ℝ) * Real.exp (-60 * ((M : ℝ) - 1)) := calc
    _ ≤ ∑ l ∈ r, ‖w l ^ (j+1)‖ := norm_sum_le _ _
    _ ≤ ∑ l ∈ r, ‖w l‖ ^ 2 * Real.exp (-60 * ((M : ℝ) - 1)) := by
      refine Finset.sum_le_sum fun l hl => ?_
      have hl' : ‖w l‖ ≤ Real.exp (-60) := (lt_of_not_ge (Finset.mem_filter.mp hl).2).le
      rw [norm_pow, show j + 1 = 2 + (j - 1) by omega, pow_add]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      refine (pow_le_pow_left₀ (norm_nonneg _) hl' _).trans ?_
      rw [← Real.exp_nat_mul, Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one,
        Real.exp_le_exp]
      linarith [show (M : ℝ) ≤ j by exact_mod_cast (show M ≤ j by omega)]
    _ = (∑ l ∈ r, ‖w l‖ ^ 2) * Real.exp (-60 * ((M : ℝ) - 1)) := (Finset.sum_mul ..).symm
    _ ≤ _ := by
      have hsum' : (∑ l ∈ r, ‖w l‖ ^ 2) ≤ ∑ l, ‖w l‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
      have h1 : Real.exp (-60) ^ 2 ≤ 1 := pow_le_one₀ (Real.exp_pos _).le (by linarith [cnCut])
      exact mul_le_mul_of_nonneg_right
        (hsum'.trans (hb.trans (mul_le_of_le_one_right (by positivity) h1))) (by positivity)
  have heq := eq_sub_of_add_eq hsplit
  exact (congrArg norm heq).le.trans ((norm_sub_le _ _).trans (add_le_add le_rfl htail))

private theorem cnCompare {n m : ℕ} (z : Fin n → ℂ) (v : Fin m → ℂ)
    (s : Finset (Fin n)) (r : Finset (Fin m)) (h : ∀ i ∈ s, copies z (z i) ≤ copies v (z i))
    (hr : ∀ i ∈ s, ∀ l, v l = z i → l ∈ r) : s.card ≤ r.card := by
  classical
  let d := s.image z
  calc
    _ = ∑ u ∈ d, (s.filter fun i => z i = u).card := by
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      apply congrArg Finset.card
      ext i
      rw [Finset.mem_filter]
      exact ⟨fun hi => ⟨hi, Finset.mem_image_of_mem z hi⟩, And.left⟩
    _ ≤ ∑ u ∈ d, (r.filter fun l => v l = u).card := by
      apply Finset.sum_le_sum
      intro u hu
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
      refine (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans
        ((h i hi).trans (Finset.card_le_card ?_))
      intro l hl
      exact Finset.mem_filter.mpr ⟨hr i hi l (Finset.mem_filter.mp hl).2, (Finset.mem_filter.mp hl).2⟩
    _ ≤ r.card := by
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      exact Finset.card_le_card (Finset.filter_subset _ _)

private theorem cnOverlap {n m : ℕ} (z : Fin n → ℂ) (v : Fin m → ℂ)
    (s : Finset (Fin n)) {η t : ℝ} {M : ℕ} (h : ∀ i ∈ s, copies z (z i) ≤ copies v (z i))
    (hclose : ∀ i ∈ s, 1 / 4 < ‖cnW η t (z i)‖)
    (hb : (∑ l, ‖cnW η t (v l)‖ ^ 2) ≤ (M : ℝ) * Real.exp (-60) ^ 2)
    (hs : s.Nonempty) :
    (s.card : ℝ) ≤ M ∧ ∃ l, 1 / 4 < ‖cnW η t (v l)‖ := by
  let r := Finset.univ.filter fun l => 1 / 4 < ‖cnW η t (v l)‖
  have hr : s.card ≤ r.card := cnCompare z v s r h (by
    intro i hi l he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm ▸ hclose i hi⟩)
  obtain ⟨l,hl⟩ := Finset.card_pos.mp ((Finset.card_pos.mpr hs).trans_le hr)
  refine ⟨?_, l, (Finset.mem_filter.mp hl).2⟩
  apply le_of_mul_le_mul_right _ (show 0 < Real.exp (-60) ^ 2 by positivity)
  calc
    _ ≤ (r.card : ℝ) * Real.exp (-60) ^ 2 := by gcongr
    _ = ∑ _l ∈ r, Real.exp (-60) ^ 2 := by simp
    _ ≤ ∑ l ∈ r, ‖cnW η t (v l)‖ ^ 2 := by
      refine Finset.sum_le_sum fun l hmem => pow_le_pow_left₀ (Real.exp_pos _).le
        (cnCut.trans (Finset.mem_filter.mp hmem).2).le _
    _ ≤ ∑ l, ‖cnW η t (v l)‖ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    _ ≤ _ := hb

private def cnSeries {q : ℕ} (ξ : DirichletCharacter ℂ q) (η T : ℝ)
    (j : ℕ) (t : ℝ) := ∑' n, tailTerm ξ η T j t n

private theorem cnIntegrate {n : ℕ} (z : Fin n → ℂ) (s : Finset (Fin n))
    {M : ℕ} {η T C : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 4)
    (hT : 3 ≤ T) (hC : 0 < C) (hz : ∀ i ∈ s, |(z i).im| ≤ T)
    (V : ℕ → ℝ → ℂ) (hv : ∀ j, Continuous (V j))
    (hm : ∀ j, (∫ t in (-2*T)..(2*T), ‖V j t‖ ^ 2) ≤ C * η * 2 ^ j)
    (hd : ∀ t : ℝ, let r := s.filter fun i => t ∈ Set.Ioc ((z i).im - η) ((z i).im + η)
      r.Nonempty → (r.card : ℝ) ≤ M ∧
        ∃ j : ℕ, j ≤ 2 * M ∧ Real.exp (-21 * ((M : ℝ) + 1)) ≤ 2 * ‖V j t‖) :
    (s.card : ℝ) ≤ 4 * C * Real.exp (50 * ((M : ℝ) + 1)) := by
  classical
  let I := Set.Ioc (-2*T) (2*T)
  let J := fun i => Set.Ioc ((z i).im - η) ((z i).im + η)
  let f := fun i => (J i).indicator (fun _ => (1 : ℝ))
  let a := Real.exp (-21 * ((M : ℝ) + 1))
  have ha : 0 < a := Real.exp_pos _
  have hI : -2*T ≤ 2*T := by linarith
  let d := Finset.range (2*M+1)
  have hpt (t : ℝ) : (∑ i ∈ s, f i t) * a ^ 2 ≤ 4 * (M : ℝ) * ∑ j ∈ d, ‖V j t‖ ^ 2 := by
    let r := s.filter fun i => t ∈ J i
    have he : (∑ i ∈ s, f i t) = (r.card : ℝ) := by
      simp [f, Set.indicator, r]
      apply congrArg Finset.card
      ext l
      simp
    rw [he]
    by_cases hr : r.Nonempty
    · obtain ⟨hb, j, hj, h⟩ := hd t hr
      have hj' : j ∈ d := Finset.mem_range.mpr (by omega)
      have hsq : a ^ 2 ≤ (2 * ‖V j t‖) ^ 2 := pow_le_pow_left₀ ha.le h _
      have hj'' := Finset.single_le_sum (f := fun k => ‖V k t‖ ^ 2)
        (fun _ _ => sq_nonneg _) hj'
      calc
        _ ≤ (M : ℝ) * (2 * ‖V j t‖) ^ 2 := mul_le_mul hb hsq (sq_nonneg _) (by positivity)
        _ = 4 * (M : ℝ) * ‖V j t‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hj'' (by positivity)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hr, Finset.card_empty, Nat.cast_zero, zero_mul]
      positivity
  have hfi (i) : MeasureTheory.IntegrableOn (f i) I :=
    (MeasureTheory.integrableOn_const (by simp [I])).indicator measurableSet_Ioc
  have hgi (j) : MeasureTheory.IntegrableOn (fun t => ‖V j t‖ ^ 2) I :=
    ((hv j).norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hfi' (i) (hi : i ∈ s) : (∫ t in I, f i t) = 2 * η := by
    have hsub : J i ⊆ I := by
      obtain ⟨hl,hu⟩ := abs_le.mp (hz i hi)
      exact Set.Ioc_subset_Ioc (by linarith) (by linarith)
    unfold f
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right hsub]
    unfold J
    rw [← intervalIntegral.integral_of_le (by linarith : (z i).im - η ≤ (z i).im + η),
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hu : (s.card : ℝ) * (2*η) * a ^ 2 ≤ 4 * (M : ℝ) * ∑ j ∈ d, C * η * 2 ^ j := by
    have h := MeasureTheory.integral_mono
      ((MeasureTheory.integrable_finsetSum s (fun i _ => hfi i)).mul_const (a ^ 2))
      ((MeasureTheory.integrable_finsetSum d (fun j _ => hgi j)).const_mul (4 * (M : ℝ))) hpt
    rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum s (fun i _ => hfi i),
      MeasureTheory.integral_finsetSum d (fun j _ => hgi j),
      Finset.sum_congr rfl hfi', Finset.sum_const, nsmul_eq_mul] at h
    refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity))
    simpa only [intervalIntegral.integral_of_le hI] using hm j
  have hM : 0 ≤ (M : ℝ) := by positivity
  have hM' : (M : ℝ) ≤ Real.exp ((M : ℝ) + 1) := by linarith [Real.add_one_le_exp ((M:ℝ)+1)]
  have hcard : (d.card : ℝ) ≤ Real.exp (2 * ((M : ℝ) + 1)) := by
    simp only [d, Finset.card_range, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith [Real.add_one_le_exp (2 * ((M:ℝ)+1))]
  have hsum : (∑ j ∈ d, C * η * 2 ^ j) ≤ Real.exp (2*((M:ℝ)+1)) *
      (C * η * Real.exp (2*((M:ℝ)+1))) := calc
    _ ≤ ∑ _j ∈ d, C * η * Real.exp (2*((M:ℝ)+1)) := by
      refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hj' : j ≤ 2*M := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      refine (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
        (show (2:ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]) j).trans ?_
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      linarith [show (j:ℝ) ≤ 2*(M:ℝ) by exact_mod_cast hj']
    _ = (d.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < 2 * η * a ^ 2 by positivity)
  rw [← mul_assoc]
  refine hu.trans ?_
  calc
    _ ≤ 4 * Real.exp ((M:ℝ)+1) * (Real.exp (2*((M:ℝ)+1)) *
        (C * η * Real.exp (2*((M:ℝ)+1)))) := by gcongr
    _ = 4 * C * η * Real.exp (5*((M:ℝ)+1)) := by
      rw [show 5*((M:ℝ)+1) = ((M:ℝ)+1) + (2*((M:ℝ)+1) + 2*((M:ℝ)+1)) by ring,
        Real.exp_add ((M:ℝ)+1) _, Real.exp_add (2*((M:ℝ)+1)) _]
      ring
    _ ≤ 4 * C * (2*η) * Real.exp (50*((M:ℝ)+1) +
        (-21*((M:ℝ)+1) + -21*((M:ℝ)+1))) := by gcongr <;> linarith
    _ = _ := by rw [Real.exp_add, Real.exp_add]; unfold a; ring

private def cnLaw (q : ℕ) [NeZero q] (C : ℝ) : Prop :=
  ∀ (ξ : DirichletCharacter ℂ q) (t : ℝ),
    let a : ℂ := ⟨2, t⟩
    let B := C * Real.log (3 + |t|)
    ∃ (n : ℕ) (z : Fin n → ℂ) (E : ℂ → ℂ),
      (n : ℝ) ≤ B ∧
      (∀ u : ℂ, copies z u = if ‖u - a‖ ≤ 7 / 4 then orderL ξ u else 0) ∧
      ∀ s : ℂ, ‖s - a‖ ≤ 3 / 2 →
        AnalyticAt ℂ E s ∧ ‖E s‖ ≤ B ∧
        (s ≠ 1 → DirichletCharacter.LFunction ξ s ≠ 0 →
          deriv (DirichletCharacter.LFunction ξ) s / DirichletCharacter.LFunction ξ s =
            (∑ i, (s - z i)⁻¹) - (if ξ = 1 then (s - 1)⁻¹ else 0) + E s)

private def cnD (C : ℝ) := 2 + 2 * C * Real.log 3 + 3 * C

private def cnB (C : ℝ) := Real.exp 120 * cnD C + 4 * Real.exp 60

private theorem cnBpos {C : ℝ} (hC : 0 < C) : 0 < cnB C := by
  have h3 := Real.log_pos (by norm_num : (1:ℝ) < 3)
  unfold cnB cnD
  positivity

private theorem cnParams {C T η t : ℝ} {M : ℕ}
    (hC : 0 < C) (hT : 3 ≤ T) (hη : 0 < η) (ht : |t| ≤ T+1)
    (hM : cnB C * (1 + η * Real.log T) ≤ M) :
    2 + 2 * C * Real.log 3 + η * (C * Real.log (3 + |t|)) ≤
      (M : ℝ) * Real.exp (-60) ^ 2 ∧
    Real.exp 60 * (4 * (η * Real.log T)) ≤ M := by
  have h3 := Real.log_pos (by norm_num : (1:ℝ) < 3)
  have hlog := Real.log_pos (show 1 < T by linarith)
  have hD : 0 < cnD C := by unfold cnD; positivity
  have hlt : Real.log (3 + |t|) ≤ 3 * Real.log T := calc
    _ ≤ Real.log (T * T * T) := Real.log_le_log (by positivity) (by
      have hTT : 3 * T ≤ T * T := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hTT (show 0 ≤ T by linarith)])
    _ = _ := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
      ring
  unfold cnB at hM
  constructor
  · have h : Real.exp 120 * cnD C * (1 + η * Real.log T) ≤ M :=
      le_trans (by gcongr; exact le_add_of_nonneg_right (by positivity)) hM
    rw [sq, ← Real.exp_add, show (-60:ℝ) + -60 = -120 by norm_num, Real.exp_neg, ← div_eq_mul_inv,
      le_div_iff₀ (Real.exp_pos _)]
    rw [mul_comm]
    refine le_trans ?_ h
    rw [mul_assoc (Real.exp 120)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have he := mul_le_mul_of_nonneg_left hlt (show 0 ≤ η*C by positivity)
    unfold cnD
    linarith only [he, hC, show 0 ≤ (2 + 2 * C * Real.log 3) * (η * Real.log T) by positivity]
  · calc
      _ = 4 * Real.exp 60 * (η * Real.log T) := by ring
      _ ≤ (Real.exp 120 * cnD C + 4 * Real.exp 60) * (1 + η * Real.log T) := by
        gcongr <;> exact le_add_of_nonneg_left (by positivity)
      _ ≤ _ := hM

private theorem cnSmall {M : ℕ} (hM : 4 ≤ M) :
    4 * (M : ℝ) * Real.exp (-60 * ((M : ℝ) - 1) + M) ≤
      Real.exp (-21 * ((M : ℝ) + 1)) / 2 := by
  have h4 : 4 ≤ (M : ℝ) := by exact_mod_cast hM
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  calc
    _ = (8 * (M:ℝ)) * Real.exp (-60 * ((M : ℝ) - 1) + M) := by ring
    _ ≤ Real.exp (8 * (M:ℝ)) * Real.exp (-60 * ((M : ℝ) - 1) + M) := by
      gcongr
      linarith [Real.add_one_le_exp (8 * (M:ℝ))]
    _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith

private def cnBase (η : ℝ) (n : ℕ) : ℝ :=
  η * ArithmeticFunction.vonMangoldt n / n * Real.exp (-(η * Real.log n))

private def cnFull {q : ℕ} (ξ : DirichletCharacter ℂ q) (η : ℝ) (j : ℕ)
    (t : ℝ) (n : ℕ) : ℂ :=
  let u := η * Real.log n
  let a : ℝ := cnBase η n * u ^ j / j.factorial
  ξ (n : ZMod q) * a * Complex.exp (-(t : ℂ) * Complex.I * Real.log n)

private def cnScale (η : ℝ) (j : ℕ) : ℂ :=
  (-1 : ℂ) ^ j * (η : ℂ) ^ (j+1) / (j.factorial : ℂ)

private def cnCoef {q : ℕ} (ξ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  ξ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)

private def cnMass {q : ℕ} (ξ : DirichletCharacter ℂ q) (η : ℝ) (n : ℕ) : ℝ :=
  ‖cnFull ξ η 0 0 n‖

private theorem cnNormFull {q : ℕ} (ξ : DirichletCharacter ℂ q) {η : ℝ}
    (hη : 0 < η) (j : ℕ) (t : ℝ) (n : ℕ) :
    ‖cnFull ξ η j t n‖ =
      ‖ξ (n : ZMod q)‖ * cnBase η n * ((η * Real.log n) ^ j / j.factorial) := by
  have hv := ArithmeticFunction.vonMangoldt_nonneg (n := n)
  have hlog : 0 ≤ Real.log (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    exact Real.log_nonneg (by exact_mod_cast hn)
  have hb : 0 ≤ cnBase η n := by unfold cnBase; positivity
  simp only [cnFull, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (show 0 ≤ cnBase η n * (η * Real.log n) ^ j / j.factorial by positivity),
    Complex.norm_exp, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  simp
  ring

private theorem cnNormLe {q : ℕ} (ξ : DirichletCharacter ℂ q) {η : ℝ}
    (hη : 0 < η) (j : ℕ) (t : ℝ) (n : ℕ) :
    ‖cnFull ξ η j t n‖ ≤
      cnMass (1 : DirichletCharacter ℂ q) η n * ((η * Real.log n) ^ j / j.factorial) := by
  have hv := ArithmeticFunction.vonMangoldt_nonneg (n := n)
  have hlog : 0 ≤ Real.log (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    exact Real.log_nonneg (by exact_mod_cast hn)
  have hb : 0 ≤ cnBase η n := by unfold cnBase; positivity
  rw [cnNormFull ξ hη, cnMass, cnNormFull _ hη]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ hb
  by_cases h : IsUnit (n : ZMod q)
  · rw [MulChar.one_apply h, norm_one]
    exact DirichletCharacter.norm_le_one _ _
  · rw [MulChar.map_nonunit _ h, norm_zero]
    exact norm_nonneg _

private theorem cnHead {q : ℕ} (ξ : DirichletCharacter ℂ q)
    {η T t : ℝ} {j M : ℕ} (hη : 0 < η) (hT : 3 ≤ T) (hj : M ≤ j)
    (hM : Real.exp 60 * (4 * (η * Real.log T)) ≤ M)
    (n : ℕ) :
    ‖cnFull ξ η j t n - tailTerm ξ η T j t n‖ ≤
      cnMass (1 : DirichletCharacter ℂ q) η n * Real.exp (-60 * ((M:ℝ)-1) + M) := by
  by_cases hn : T ^ 4 < (n : ℝ)
  · have he : tailTerm ξ η T j t n = cnFull ξ η j t n := if_pos hn
    rw [he, sub_self, norm_zero]
    exact mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have he : tailTerm ξ η T j t n = 0 := if_neg hn
  rw [he, sub_zero]
  refine (cnNormLe ξ hη j t n).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have hlog : 0 ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ 4 * Real.log T := by
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · simp only [Nat.cast_zero, Real.log_zero]
      exact ⟨le_rfl, mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))⟩
    refine ⟨Real.log_nonneg (by exact_mod_cast hn'), ?_⟩
    have h := Real.log_le_log (show (0:ℝ) < n by positivity) (le_of_not_gt hn)
    rw [Real.log_pow, Nat.cast_ofNat] at h
    exact h
  have hu : 0 ≤ η * Real.log n := mul_nonneg hη.le hlog.1
  have hm : Real.exp 60 * (η * Real.log n) ≤ (M:ℝ) := by
    refine le_trans ?_ hM
    rw [mul_left_comm 4 η]
    gcongr
    exact hlog.2
  have hj' : (M:ℝ) ≤ j := by exact_mod_cast hj
  calc
    _ = Real.exp (-60 * (j:ℝ)) *
        ((Real.exp 60 * (η * Real.log n)) ^ j / j.factorial) := by
      rw [mul_comm (-60:ℝ), Real.exp_nat_mul, mul_pow (Real.exp 60) (η * Real.log n) j, ← mul_div_assoc, ← mul_assoc (Real.exp (-60)^j),
        ← mul_pow (Real.exp (-60)) (Real.exp 60), ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_pow, one_mul]
    _ ≤ Real.exp (-60 * (j:ℝ)) * Real.exp (Real.exp 60 * (η * Real.log n)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact Real.pow_div_factorial_le_exp _ (by positivity) _
    _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith

private theorem cnDist {η t : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 4) :
    ‖cnS η t - (⟨2,t⟩ : ℂ)‖ ≤ 1 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im, cnS, sub_self, abs_zero, add_zero]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem cnInDisk {η t : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 4)
    {s : ℂ} (hs : ‖s - cnS η t‖ ≤ 1 / 4) : ‖s - (⟨2,t⟩ : ℂ)‖ ≤ 3 / 2 := by
  have h := dist_triangle s (cnS η t) (⟨2,t⟩ : ℂ)
  simp only [dist_eq_norm] at h
  linarith [cnDist (t := t) hη hη']

private theorem cnInv (u : ℂ) (j : ℕ) (s : ℂ) (hs : s ≠ u) :
    iteratedDeriv j (fun z : ℂ => (z - u)⁻¹) s =
    (-1 : ℂ) ^ j * (j.factorial : ℂ) * ((s - u)⁻¹) ^ (j+1) := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv j (fun z : ℂ => (z-u)⁻¹) =ᶠ[nhds s]
        fun z => (-1 : ℂ) ^ j * (j.factorial : ℂ) * ((z-u)⁻¹) ^ (j+1) := by
      filter_upwards [eventually_ne_nhds hs] with z hz
      exact ih z hz
    rw [he.deriv_eq]
    have h := ((((hasDerivAt_id' s).sub_const u).inv (sub_ne_zero.mpr hs)).pow
      (j+1)).const_mul ((-1 : ℂ)^j * j.factorial)
    refine h.deriv.trans ?_
    simp only [Pi.inv_apply]
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ (-1:ℂ), Nat.add_sub_cancel,
      pow_succ _ (j+1), pow_succ _ j, div_eq_mul_inv, ← inv_pow]
    ring

private theorem cnScaleInv {η t : ℝ} (j : ℕ) {u : ℂ} (hu : cnS η t ≠ u) :
    cnScale η j * iteratedDeriv j (fun s : ℂ => (s - u)⁻¹) (cnS η t) =
      cnW η t u ^ (j+1) := by
  rw [cnInv _ _ _ hu, cnScale, cnW, div_eq_mul_inv (η : ℂ), mul_pow]
  have h : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have he : (-1 : ℂ)^j * (-1 : ℂ)^j = 1 := by rw [← mul_pow]; simp
  calc
    _ = ((-1:ℂ)^j * (-1:ℂ)^j) * ((j.factorial:ℂ) / j.factorial) *
        ((η:ℂ)^(j+1) * ((cnS η t - u)⁻¹)^(j+1)) := by ring
    _ = _ := by rw [he, div_self h, one_mul, one_mul]

private theorem cnCauchy {η t B : ℝ} {E : ℂ → ℂ} (j : ℕ)
    (hη : 0 < η) (hη' : η ≤ 1/4)
    (he : ∀ s, ‖s - (⟨2,t⟩ : ℂ)‖ ≤ 3/2 → AnalyticAt ℂ E s ∧ ‖E s‖ ≤ B) :
    ‖cnScale η j * iteratedDeriv j E (cnS η t)‖ ≤ η * B * (4 * η) ^ j := by
  have hdiff : DifferentiableOn ℂ E (Metric.closedBall (cnS η t) (1/4)) := by
    intro s hs
    rw [Metric.mem_closedBall, dist_eq_norm] at hs
    exact (he s (cnInDisk hη hη' hs)).1.differentiableAt.differentiableWithinAt
  have hdc : DiffContOnCl ℂ E (Metric.ball (cnS η t) (1/4)) := by
    apply DifferentiableOn.diffContOnCl
    exact hdiff.mono Metric.closure_ball_subset_closedBall
  have hb : ∀ s ∈ Metric.sphere (cnS η t) (1/4), ‖E s‖ ≤ B := by
    intro s hs
    rw [Metric.mem_sphere, dist_eq_norm] at hs
    exact (he s (cnInDisk hη hη' hs.le)).2
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j (by norm_num) hdc hb
  rw [norm_mul, cnScale, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg hη.le, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
  rw [pow_succ, mul_pow, div_pow]
  field_simp <;> simp

private theorem cnSeriesEq {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (cnCoef ξ) s =
      -(deriv (DirichletCharacter.LFunction ξ) s / DirichletCharacter.LFunction ξ s) := by
  rw [DirichletCharacter.LFunction_eq_LSeries _ hs,
    DirichletCharacter.deriv_LFunction_eq_deriv_LSeries _ hs, ← neg_div]
  exact DirichletCharacter.LSeries_twist_vonMangoldt_eq ξ hs

private theorem cnNonzero {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    s ≠ 1 ∧ DirichletCharacter.LFunction ξ s ≠ 0 := by
  have h : s ≠ 1 := by rintro rfl; simp at hs
  exact ⟨h, DirichletCharacter.LFunction_ne_zero_of_one_le_re ξ (Or.inr h) hs.le⟩

private theorem cnLocalId {q : ℕ} [NeZero q] {ξ : DirichletCharacter ℂ q}
    {η t B : ℝ} {m : ℕ} {v : Fin m → ℂ} {E : ℂ → ℂ}
    (hη : 0 < η) (hη' : η ≤ 1/4) (hv : ∀ i, (v i).re ≤ 1)
    (he : ∀ s, ‖s - (⟨2,t⟩ : ℂ)‖ ≤ 3/2 →
        AnalyticAt ℂ E s ∧ ‖E s‖ ≤ B ∧
        (s ≠ 1 → DirichletCharacter.LFunction ξ s ≠ 0 →
          deriv (DirichletCharacter.LFunction ξ) s / DirichletCharacter.LFunction ξ s =
            (∑ i, (s - v i)⁻¹) - (if ξ = 1 then (s - 1)⁻¹ else 0) + E s))
    (j : ℕ) :
    cnScale η j * iteratedDeriv j (LSeries (cnCoef ξ)) (cnS η t) =
      -((∑ i, cnW η t (v i) ^ (j+1)) -
        (if ξ = 1 then cnW η t 1 ^ (j+1) else 0) +
        cnScale η j * iteratedDeriv j E (cnS η t)) := by
  let s := cnS η t
  have hs : 1 < s.re := by simp [s, cnS, hη]
  have hu := (cnNonzero ξ hs).1
  have hn (i) : s ≠ v i := (cnBasic (t := t) hη (hv i)).1
  have hc : AnalyticAt ℂ E s :=
    (he s ((cnDist hη hη').trans (by norm_num))).1
  have ht : LSeries (cnCoef ξ) =ᶠ[nhds s]
      fun z => -((∑ i, (z - v i)⁻¹) - (if ξ = 1 then (z - 1)⁻¹ else 0) + E z) := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hs),
      Metric.ball_mem_nhds s (by norm_num : (0:ℝ) < 1/4)] with z hz hz'
    have hz1 : 1 < z.re := hz
    rw [Metric.mem_ball, dist_eq_norm] at hz'
    rw [cnSeriesEq ξ hz1, (he z (cnInDisk hη hη' hz'.le)).2.2
      (cnNonzero ξ hz1).1 (cnNonzero ξ hz1).2]
  have hi (u : ℂ) (h : s ≠ u) : ContDiffAt ℂ j (fun z => (z-u)⁻¹) s :=
    ((contDiffAt_id.sub contDiffAt_const).inv (sub_ne_zero.mpr h))
  have hsum : ContDiffAt ℂ j (fun z => ∑ i, (z - v i)⁻¹) s :=
    ContDiffAt.sum (fun i _ => hi (v i) (hn i))
  have hp : ContDiffAt ℂ j (fun z => if ξ = 1 then (z - 1)⁻¹ else 0) s := by
    by_cases h : ξ = 1
    · simp only [if_pos h]; exact hi 1 hu
    · simp only [if_neg h]; exact contDiffAt_const
  have hp' : cnScale η j * iteratedDeriv j (fun z : ℂ => if ξ = 1 then
      (z - 1)⁻¹ else 0) s = (if ξ = 1 then cnW η t 1 ^ (j+1) else 0) := by
    by_cases h : ξ = 1
    · simp only [if_pos h]; exact cnScaleInv j hu
    · simp [h]
  rw [ht.iteratedDeriv_eq j, iteratedDeriv_fun_neg, mul_neg,
    iteratedDeriv_fun_add (f := fun z => (∑ i, (z - v i)⁻¹) - (if ξ = 1 then (z - 1)⁻¹ else 0)) (hsum.sub hp) hc.contDiffAt,
    iteratedDeriv_fun_sub hsum hp,
    iteratedDeriv_fun_sum (f := fun i z => (z - v i)⁻¹) (fun i _ => hi (v i) (hn i)),
    mul_add, mul_sub, hp', Finset.mul_sum]
  have ho (i) := cnScaleInv (η := η) (t := t) j (hn i)
  simp only [s, ho]

private theorem cnTerm {q : ℕ} (ξ : DirichletCharacter ℂ q)
    {η : ℝ} (hη : 0 < η) (j : ℕ) (t : ℝ) (n : ℕ) :
    cnScale η j * ((-1:ℂ)^j *
      LSeries.term (LSeries.logMul^[j] (cnCoef ξ)) (cnS η t) n) =
    cnFull ξ η j t n := by
  have hlog0 : Complex.log (n:ℂ) = (Real.log n : ℂ) := by
    rw [Complex.ofReal_log (by positivity), Complex.ofReal_natCast]
  have hcoef (k : ℕ) :
      (LSeries.logMul^[k] (cnCoef ξ)) n =
        (Real.log n : ℂ) ^ k * cnCoef ξ n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', LSeries.logMul]
      simp only [ih, pow_succ', hlog0]
      ring
  by_cases hn : n = 0
  · simp [hn, LSeries.term, cnFull, cnBase]
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by positivity
  have hlog : Complex.log (n:ℂ) = (Real.log n : ℂ) := by
    rw [Complex.ofReal_log hp.le, Complex.ofReal_natCast]
  have hc : ((n:ℂ) ^ cnS η t)⁻¹ =
      (n:ℂ)⁻¹ * (Real.exp (-(η * Real.log n)) : ℂ) *
        Complex.exp (-(t : ℂ) * Complex.I * Real.log n) := by
    have hs : cnS η t = 1 + (η:ℂ) + (t:ℂ) * Complex.I := by
      apply Complex.ext <;> simp [cnS]
    rw [Complex.cpow_def_of_ne_zero hn', ← Complex.exp_neg, hs,
      show -(Complex.log (n:ℂ) * (1 + (η:ℂ) + (t:ℂ) * Complex.I)) =
        -Complex.log (n:ℂ) + -((η:ℂ) * Complex.log (n:ℂ)) +
        -(t:ℂ) * Complex.I * Complex.log (n:ℂ) by ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_neg, Complex.exp_log hn', hlog,
      Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul]
  simp only [LSeries.term, if_neg hn, hcoef, cnCoef, cnScale, cnFull, cnBase,
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_mul, Complex.ofReal_inv,
    div_eq_mul_inv, hc]
  have he : (-1:ℂ)^j * (-1:ℂ)^j = 1 := by rw [← mul_pow]; simp
  rw [mul_pow, pow_succ (η:ℂ)]
  calc
    _ = ((-1:ℂ)^j * (-1:ℂ)^j) * cnFull ξ η j t n := by
      simp only [cnFull, cnBase, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
        Complex.ofReal_mul, Complex.ofReal_inv, mul_pow]
      ring
    _ = _ := by
      rw [he, one_mul]
      simp only [cnFull, cnBase, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
        Complex.ofReal_mul, Complex.ofReal_inv, mul_pow]
      ring

private theorem cnFullSum {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q)
    {η : ℝ} (hη : 0 < η) (j : ℕ) (t : ℝ) :
    HasSum (cnFull ξ η j t)
      (cnScale η j * iteratedDeriv j (LSeries (cnCoef ξ)) (cnS η t)) := by
  have hs : 1 < (cnS η t).re := by simp [cnS, hη]
  have hsum (z : ℂ) (hz : 1 < z.re) : LSeriesSummable (cnCoef ξ) z :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt ξ hz
  have ha : LSeries.abscissaOfAbsConv (cnCoef ξ) < (cnS η t).re := by
    refine lt_of_le_of_lt ((hsum (cnS (η/2) t) (by simp [cnS]; positivity)).abscissaOfAbsConv_le) ?_
    simp only [cnS]
    gcongr
    linarith
  have hh (k : ℕ) :
      LSeries.abscissaOfAbsConv (LSeries.logMul^[k] (cnCoef ξ)) =
      LSeries.abscissaOfAbsConv (cnCoef ξ) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', LSeries.abscissaOfAbsConv_logMul, ih]
  have hj : Summable (LSeries.term (LSeries.logMul^[j] (cnCoef ξ)) (cnS η t)) := by
    cases j with
    | zero => exact hsum _ hs
    | succ k =>
      rw [Function.iterate_succ_apply']
      apply LSeriesSummable_logMul_of_lt_re
      rw [hh]
      exact ha
  have hx : (fun n => cnScale η j * ((-1:ℂ)^j *
      LSeries.term (LSeries.logMul^[j] (cnCoef ξ)) (cnS η t) n)) = cnFull ξ η j t :=
    funext (cnTerm ξ hη j t)
  rw [LSeries_iteratedDeriv j ha, ← hx]
  exact (hj.hasSum.mul_left ((-1:ℂ)^j)).mul_left (cnScale η j)

private theorem cnMassSum {q : ℕ} [NeZero q] {C : ℝ}
    (hC : 0 < C) (hl : cnLaw q C) (hr : region q)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/4) :
    Summable (cnMass (1 : DirichletCharacter ℂ q) η) ∧
    (∑' n, cnMass (1 : DirichletCharacter ℂ q) η n) ≤ 1 + 2 * C * Real.log 3 := by
  let ξ : DirichletCharacter ℂ q := 1
  have ha := cnFullSum ξ hη 0 0
  have hmass (n : ℕ) : (cnFull ξ η 0 0 n).re = cnMass ξ η n := by
    rw [cnMass, cnNormFull ξ hη]
    by_cases h : IsUnit (n : ZMod q)
    · simp [cnFull, ξ, MulChar.one_apply h]
    · simp [cnFull, ξ, MulChar.map_nonunit _ h]
  have he : HasSum (cnMass ξ η)
      (cnScale η 0 * iteratedDeriv 0 (LSeries (cnCoef ξ)) (cnS η 0)).re := by
    have h := (Complex.continuous_re.tendsto _).comp ha
    simpa only [HasSum, Function.comp_def, Complex.re_sum, hmass] using h
  refine ⟨he.summable, ?_⟩
  obtain ⟨m,v,E,hm,hv,hE⟩ := hl ξ 0
  simp only [abs_zero, add_zero] at hm hE
  have hv' := cnLocal hv hr
  have hid := cnLocalId hη hη' hv' hE 0
  have herr := cnCauchy 0 hη hη' (t := 0)
    (fun s hs => ⟨(hE s hs).1, (hE s hs).2.1⟩)
  rw [pow_zero, mul_one] at herr
  change (∑' n, cnMass ξ η n) ≤ _
  rw [he.tsum_eq, hid]
  have hw : ‖∑ i, cnW η 0 (v i) ^ (0+1)‖ ≤ (m:ℝ) := calc
    _ ≤ ∑ i, ‖cnW η 0 (v i) ^ (0+1)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin m, (1:ℝ) := Finset.sum_le_sum fun i _ => by
      rw [pow_one]; exact (cnBasic hη (hv' i)).2.1
    _ = _ := by simp
  have hp : ‖if ξ = 1 then cnW η 0 1 ^ (0+1) else 0‖ ≤ 1 := by
    rw [if_pos rfl, pow_one]
    exact (cnBasic hη (by simp)).2.1
  have h3 := Real.log_pos (by norm_num : (1:ℝ) < 3)
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_neg]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add hw hp)) herr).trans ?_)
  linarith [mul_le_of_le_one_left (show 0 ≤ C * Real.log 3 by positivity)
    (show η ≤ 1 by linarith)]

private theorem cnZeroNorm {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q)
    {η t : ℝ} (hη : 0 < η) (hm : Summable (cnMass (1 : DirichletCharacter ℂ q) η)) :
    ‖cnScale η 0 * iteratedDeriv 0 (LSeries (cnCoef ξ)) (cnS η t)‖ ≤
      ∑' n, cnMass (1 : DirichletCharacter ℂ q) η n := by
  rw [← (cnFullSum ξ hη 0 t).tsum_eq]
  have hs := (cnFullSum ξ hη 0 t).summable.norm
  exact (norm_tsum_le_tsum_norm hs).trans
    (hs.tsum_le_tsum (fun n => by simpa using cnNormLe ξ hη 0 t n) hm)

private theorem cnPole {η t : ℝ} (hη : 0 < η) (ht : 1 ≤ |t|) :
    ‖cnW η t 1‖ ≤ η := by
  have h : 1 ≤ ‖cnS η t - 1‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simpa [cnS] using ht
  rw [cnW, norm_div, Complex.norm_real, Real.norm_of_nonneg hη.le]
  exact div_le_self hη.le h

private theorem cnTailBound {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q)
    {η T t : ℝ} {j M : ℕ} (hη : 0 < η) (hT : 3 ≤ T) (hj : M ≤ j)
    (hM : Real.exp 60 * (4 * (η * Real.log T)) ≤ M)
    (hm : Summable (cnMass (1 : DirichletCharacter ℂ q) η))
    (hb : (∑' n, cnMass (1 : DirichletCharacter ℂ q) η n) ≤ M) :
    ‖cnScale η j * iteratedDeriv j (LSeries (cnCoef ξ)) (cnS η t)‖ ≤
      ‖cnSeries ξ η T j t‖ + (M:ℝ) * Real.exp (-60 * ((M:ℝ)-1) + M) := by
  have hd := cnHead ξ (t := t) hη hT hj hM
  have hs := hm.mul_right (Real.exp (-60 * ((M:ℝ)-1) + M))
  have hdiff := Summable.of_norm_bounded hs hd
  have hf := cnFullSum ξ hη j t
  have ht : Summable (tailTerm ξ η T j t) := by
    simpa only [Pi.sub_def, sub_sub_cancel] using hf.summable.sub hdiff
  have h := (norm_tsum_le_tsum_norm hdiff.norm).trans ((hdiff.norm.tsum_le_tsum hd hs).trans
    (show (∑' n, cnMass (1 : DirichletCharacter ℂ q) η n *
      Real.exp (-60 * ((M:ℝ)-1) + M)) ≤ (M:ℝ) * Real.exp (-60 * ((M:ℝ)-1) + M) by
      rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right hb (by positivity)))
  rw [hf.summable.tsum_sub ht, hf.tsum_eq] at h
  unfold cnSeries
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add h le_rfl).trans (add_comm _ _).le)

private theorem cnDetect {q : ℕ} [NeZero q] {C : ℝ}
    (hC : 0 < C) (hl : cnLaw q C) (hr : region q) (hp : powerSum)
    (ξ : DirichletCharacter ℂ q) {T η t : ℝ} {M : ℕ}
    (hT : 3 ≤ T) (hη : 0 < η) (hη' : η ≤ 1 / 4) (hsmall : 4 * η ≤ Real.exp (-60))
    (ht : 1 ≤ |t|) (ht' : |t| ≤ T + 1)
    (hM : 4 ≤ M) (hb : cnB C * (1 + η * Real.log T) ≤ M)
    {n : ℕ} (z : Fin n → ℂ) (r : Finset (Fin n))
    (hc : ∀ u, copies z u ≤ orderL ξ u)
    (hz : ∀ i ∈ r, 0 < orderL ξ (z i) ∧ gap (z i) ≤ η ∧ |t - (z i).im| ≤ η)
    (hne : r.Nonempty) :
    (r.card : ℝ) ≤ M ∧ ∃ j : ℕ, j ≤ 2 * M ∧
      Real.exp (-21 * ((M : ℝ) + 1)) ≤ 2 * ‖cnSeries ξ η T j t‖ := by
  obtain ⟨m,v,E,_,hv,hE⟩ := hl ξ t
  have hv' := cnLocal hv hr
  have hid := cnLocalId hη hη' hv' hE
  let B := C * Real.log (3 + |t|)
  have hB : 0 < B := mul_pos hC (Real.log_pos (by linarith [abs_nonneg t]))
  have h3 := Real.log_pos (by norm_num : (1:ℝ) < 3)
  have hm : (4:ℝ) ≤ M := by exact_mod_cast hM
  have h0 : 0 ≤ (M:ℝ) := by positivity
  obtain ⟨hbd,hcut⟩ := cnParams hC hT hη ht' hb
  change 2 + 2 * C * Real.log 3 + η * B ≤ _ at hbd
  have hbd' : 2 + 2 * C * Real.log 3 + η * B ≤ M := hbd.trans
    (mul_le_of_le_one_right h0 (pow_le_one₀ (Real.exp_pos _).le (by linarith [cnCut])))
  obtain ⟨hmass,hma⟩ := cnMassSum hC hl hr hη hη'
  have hma' : (∑' n, cnMass (1 : DirichletCharacter ℂ q) η n) ≤ M := by
    linarith [mul_pos hη hB]
  have herr (j : ℕ) : ‖cnScale η j * iteratedDeriv j E (cnS η t)‖ ≤ η * B * (4*η)^j :=
    cnCauchy j hη hη' (fun s hs => ⟨(hE s hs).1, (hE s hs).2.1⟩)
  have hpow (j : ℕ) : ‖∑ i, cnW η t (v i) ^ (j+1)‖ ≤
      ‖cnScale η j * iteratedDeriv j (LSeries (cnCoef ξ)) (cnS η t)‖ +
      (4*η)^(j+1) + η * B * (4*η)^j := by
    have hpole : ‖if ξ = 1 then cnW η t 1 ^ (j+1) else 0‖ ≤ (4*η)^(j+1) := by
      split
      · rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((cnPole hη ht).trans (by linarith)) _
      · rw [norm_zero]; positivity
    rw [hid j, norm_neg]
    have htri (x y z : ℂ) : ‖x‖ ≤ ‖x - y + z‖ + ‖y‖ + ‖z‖ := by
      have hx := norm_sub_le (x-y+z) z
      rw [add_sub_cancel_right] at hx
      linarith [norm_le_norm_sub_add x y]
    exact (htri _ _ _).trans (add_le_add (add_le_add le_rfl hpole) (herr j))
  have hs : (∑ i, ‖cnW η t (v i)‖ ^ 2) ≤ (M:ℝ) * Real.exp (-60) ^ 2 := by
    have h := hpow 0
    simp only [pow_zero, mul_one, zero_add, pow_one] at h
    refine le_trans ?_ hbd
    calc
      _ ≤ ∑ i, (cnW η t (v i)).re :=
        Finset.sum_le_sum fun i _ => (cnBasic hη (hv' i)).2.2
      _ = (∑ i, cnW η t (v i)).re := (Complex.re_sum ..).symm
      _ ≤ _ := (Complex.re_le_norm _).trans (h.trans (by
        linarith [(cnZeroNorm (t := t) ξ hη hmass).trans hma]))
  have hnear (i) (hi : i ∈ r) := cnClose hη hη' (cnLeft hr (hz i hi).1)
    (hz i hi).2.1 (hz i hi).2.2
  have hcop (i) (hi : i ∈ r) : copies z (z i) ≤ copies v (z i) := by
    rw [hv, if_pos (hnear i hi).1]
    exact hc _
  obtain ⟨hcard,hex⟩ := cnOverlap z v r hcop (fun i hi => (hnear i hi).2) hs hne
  obtain ⟨j,hj,hj',hlarge⟩ := cnPow hM (fun i => (cnBasic hη (hv' i)).2.1) hex hs hp
  refine ⟨hcard,j,hj',?_⟩
  have htail := cnTailBound (t := t) ξ hη hT hj hcut hmass hma'
  let e := Real.exp (-60 * ((M:ℝ)-1) + M)
  have he : 0 < e := Real.exp_pos _
  have hj' : (M:ℝ) ≤ j := by exact_mod_cast hj
  have h1 : (4*η)^j ≤ e := by
    refine (pow_le_pow_left₀ (by positivity) hsmall j).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    linarith
  have h2 : (4*η)^(j+1) ≤ (M:ℝ) * e := by
    rw [pow_succ']
    exact mul_le_mul (by linarith) h1 (by positivity) h0
  have h3' : η * B * (4*η)^j ≤ (M:ℝ) * e :=
    mul_le_mul (by linarith [show 0 < 2 * C * Real.log 3 by positivity]) h1 (by positivity) h0
  have h4 : (M:ℝ) * Real.exp (-60 * ((M:ℝ)-1)) ≤ (M:ℝ) * e := by
    apply mul_le_mul_of_nonneg_left _ h0
    exact Real.exp_le_exp.mpr (by linarith)
  unfold e at h2 h3' h4
  linarith only [hlarge,hpow j,htail,h2,h3',h4,cnSmall hM]

theorem countNear (q : ℕ) [NeZero q] (hl : localLaw q) (hr : region q)
    (hm : tailMS q) (hp : powerSum) : density q := by
  classical
  obtain ⟨C,hC,hlaw⟩ := hl
  obtain ⟨c,hc,hreg⟩ := hr
  obtain ⟨P,hP,hmean⟩ := hm
  have hB := cnBpos hC
  have h3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  obtain ⟨δ,hδ,hδ'⟩ := exists_between
    (show (0:ℝ) < min (min (1/4) (Real.exp (-60) / 4)) (c / Real.log 3) from
      lt_min (lt_min (by norm_num) (by positivity)) (by positivity))
  obtain ⟨hd,hdc⟩ := lt_min_iff.mp hδ'
  obtain ⟨hd1,hd2⟩ := lt_min_iff.mp hd
  refine ⟨50 * cnB C, 4 * P * Real.exp (50 * (cnB C + 6)), δ, 3,
    by positivity, by positivity, hδ, hd1, ?_⟩
  intro Y hY ξ n z hz i
  let η := gap (z i)
  have hlog := Real.log_pos (show 1 < Y by linarith)
  have hη : 0 < η := pos_of_mul_pos_left
    (hc.trans_le (hreg ξ Y hY _ (hz.2.2 i).1 (hz.2.2 i).2.1 (hz.2.2 i).2.2.1)) hlog.le
  have hηδ : η ≤ δ := (hz.2.2 i).2.2.2
  have hη' : η ≤ 1 / 4 := hηδ.trans hd1.le
  let M := ⌈cnB C * (1 + η * Real.log Y)⌉₊ + 4
  have hM : 4 ≤ M := by unfold M; omega
  have hM' : cnB C * (1 + η * Real.log Y) ≤ (M : ℝ) := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (show ⌈cnB C * (1 + η * Real.log Y)⌉₊ ≤ M by unfold M; omega)
  let s := Finset.Iic i
  have hh := hmean ξ η Y hη hη' hY
  have hcnt : (s.card : ℝ) ≤ 4 * P * Real.exp (50 * ((M : ℝ) + 1)) := by
    refine cnIntegrate z s hη hη' hY hP (fun l _ => (hz.2.2 l).2.2.1) (cnSeries ξ η Y)
      (fun j => (hh j).2.1) (fun j => (hh j).2.2) ?_
    intro t r hne
    have hclose (l) (hl : l ∈ r) : |t - (z l).im| ≤ η := by
      obtain ⟨hl₁,hl₂⟩ := (Finset.mem_filter.mp hl).2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    obtain ⟨l,hl⟩ := hne
    obtain ⟨ho,hre,him,hgap⟩ := hz.2.2 l
    have hgt : 3 < |(z l).im| := by
      by_contra! hn
      have h1 := hreg ξ 3 le_rfl _ ho hre hn
      exact (not_lt_of_ge h1) (lt_div_iff₀ h3 |>.mp (hgap.trans_lt hdc))
    have ht : 1 ≤ |t| := by
      have h := abs_add_le ((z l).im - t) t
      rw [sub_add_cancel, abs_sub_comm] at h
      linarith [hclose l hl]
    have ht' : |t| ≤ Y + 1 := by
      have h := abs_add_le (t - (z l).im) (z l).im
      rw [sub_add_cancel] at h
      linarith [hclose l hl]
    refine cnDetect hC hlaw ⟨c,hc,hreg⟩ hp ξ hY hη hη' (by linarith) ht ht' hM hM'
      z r hz.1 ?_ ⟨l,hl⟩
    intro k hk
    exact ⟨(hz.2.2 k).1, hz.2.1 (Finset.mem_Iic.mp (Finset.mem_filter.mp hk).1), hclose k hk⟩
  have hc' : (i.val : ℝ) + 1 = s.card := by simp [s, Fin.card_Iic]
  rw [hc']
  refine hcnt.trans ?_
  rw [mul_assoc (4 * P) (Real.exp (50 * (cnB C + 6))), ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ cnB C * (1 + η * Real.log Y) by positivity)
  simp only [M, Nat.cast_add, Nat.cast_ofNat]
  change 50 * _ ≤ 50 * (cnB C + 6) + 50 * cnB C * (η * Real.log Y)
  linarith

section

open Filter

private def wt (ε x : ℝ) (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n * bump (((n : ℝ) - x) / width ε x)

private def twist {q : ℕ} (ξ : DirichletCharacter ℂ q) (ε x : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (⌊x + width ε x⌋₊ + 1), ξ (n : ZMod q) * (wt ε x n : ℂ)

private def classMass (q b : ℕ) (ε x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊x + width ε x⌋₊ + 1), if n ≡ b [MOD q] then wt ε x n else 0

private theorem bump_bounds (u : ℝ) : 0 ≤ bump u ∧ bump u ≤ 2772 := by
  unfold bump
  split
  · rename_i hu
    have h : 0 ≤ u * (1 - u) := mul_nonneg hu.1.le (by linarith [hu.2])
    refine ⟨by positivity, ?_⟩
    exact mul_le_of_le_one_right (by norm_num)
      (pow_le_one₀ h (by nlinarith [sq_nonneg (u - 1 / 2)]))
  · norm_num

private theorem wt_prime {n : ℕ} (ε x : ℝ) (hw : 0 < width ε x) (hn : n.Prime) :
    wt ε x n = if x < (n : ℝ) ∧ (n : ℝ) < x + width ε x
    then Real.log n * bump (((n : ℝ) - x) / width ε x) else 0 := by
  rw [wt, ArithmeticFunction.vonMangoldt_apply_prime hn]
  split
  · rfl
  · rename_i h
    rw [bump, if_neg, mul_zero]
    intro hu
    exact h ⟨sub_pos.mp ((div_pos_iff_of_pos_right hw).mp hu.1),
      by linarith [(div_lt_one hw).mp hu.2]⟩

private theorem width_le {ε x : ℝ} (hε : 0 ≤ ε) (hx : 1 ≤ x) : width ε x ≤ x := by
  exact (Real.rpow_le_rpow_of_exponent_le hx (show 1 - ε ≤ 1 by linarith)).trans
    (Real.rpow_one x).le

private theorem sqrt_small {ε B K : ℝ} (he : ε < 1 / 2) (hb : 0 < B) :
    ∀ᶠ x : ℝ in Filter.atTop, K * Real.sqrt x ≤ width ε x * B := by
  have ht : Tendsto (fun x : ℝ => Real.exp ((1 / 2 - ε) * Real.log x)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_log_atTop.const_mul_atTop
      (show 0 < 1 / 2 - ε by linarith))
  filter_upwards [ht.eventually (Filter.eventually_ge_atTop (K / B)),
      Filter.eventually_gt_atTop (0 : ℝ)] with x hx hx0
  rw [Real.sqrt_eq_rpow, width, show 1 - ε = 1 / (2 : ℝ) + (1 / 2 - ε) by ring,
    Real.rpow_add hx0, mul_assoc, mul_comm K]
  have hpow : K / B ≤ x ^ (1 / 2 - ε) := by
    rw [Real.rpow_def_of_pos hx0, mul_comm (Real.log x)]
    exact hx
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hb).mp hpow) (by positivity)

private theorem powers_upper {q b : ℕ} {ε x : ℝ} (hx : 0 < x) :
    classMass q b ε x - primeMass q b ε x ≤
      2772 * (Chebyshev.psi (x + width ε x) - Chebyshev.theta (x + width ε x)) := by
  have hw : 0 < width ε x := Real.rpow_pos_of_pos hx _
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
  unfold classMass primeMass
  rw [← Finset.sum_sub_distrib]
  let N := ⌊x + width ε x⌋₊
  have hI : Finset.Ioc 0 N = (Finset.range (N + 1)).erase 0 := by
    ext n
    rw [Finset.mem_Ioc, Finset.mem_erase, Finset.mem_range]
    omega
  rw [hI, Finset.sum_filter, Finset.mul_sum, ← Finset.add_sum_erase _
    _ (Finset.mem_range.mpr (Nat.succ_pos N) : 0 ∈ Finset.range (N + 1))]
  have hzero : wt ε x 0 = 0 := by simp [wt]
  simp only [hzero, Nat.not_prime_zero, false_and, if_false, ite_self, sub_zero, zero_add]
  refine Finset.sum_le_sum fun n _ => ?_
  by_cases hn : n.Prime
  · rw [wt_prime ε x hw hn]
    by_cases hc : n ≡ b [MOD q] <;> simp [hn, hc]
  · have hv := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    by_cases hc : n ≡ b [MOD q]
    · simp only [hn, hc, true_and, false_and, if_true, if_false, not_false_eq_true, sub_zero]
      exact (mul_le_mul_of_nonneg_left (bump_bounds _).2 hv).trans_eq (mul_comm _ _)
    · simp only [hn, hc, false_and, if_false, not_false_eq_true, if_true, sub_zero]
      exact mul_nonneg (by norm_num) hv

private theorem remove_powers (q : ℕ) {ε : ℝ} (he : 0 < ε) (he' : ε < 1 / 100) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ b : ℕ,
      classMass q b ε x ≤ primeMass q b ε x + width ε x * (budget q / 2) := by
  have hb : 0 < budget q / 2 := by unfold budget; positivity
  obtain ⟨K, hk⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
    sqrt_small (K := 2772 * |K| * Real.sqrt 2) (by linarith : ε < 1 / 2) hb] with x hx hs
  intro b
  have hx' : 0 < x := by linarith
  have hw : 0 < width ε x := Real.rpow_pos_of_pos hx' _
  rw [add_comm, ← sub_le_iff_le_add]
  calc
    _ ≤ _ := powers_upper hx'
    _ ≤ 2772 * (K * Real.sqrt (x + width ε x)) :=
      mul_le_mul_of_nonneg_left (hk _) (by norm_num)
    _ ≤ 2772 * (|K| * Real.sqrt (2 * x)) := by
      have h := width_le he.le hx
      exact mul_le_mul_of_nonneg_left (mul_le_mul (le_abs_self K)
        (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _) (abs_nonneg _)) (by norm_num)
    _ = 2772 * |K| * Real.sqrt 2 * Real.sqrt x := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    _ ≤ _ := hs

private def loss {n : ℕ} (z : Fin n → ℂ) (x : ℝ) : ℝ :=
  ∑ i, Real.exp (-(gap (z i) * Real.log x))

private theorem reorder {q n : ℕ} [NeZero q] {ξ : DirichletCharacter ℂ q}
    {δ Y : ℝ} (x : ℝ) (z : Fin n → ℂ)
    (hc : ∀ u, copies z u ≤ orderL ξ u)
    (hm : ∀ i, 0 < orderL ξ (z i) ∧ 1 / 2 ≤ (z i).re ∧
      |(z i).im| ≤ Y ∧ gap (z i) ≤ δ) :
    ∃ w : Fin n → ℂ, nearList ξ δ Y w ∧ loss z x = loss w x := by
  let σ := Tuple.sort (fun i => gap (z i))
  refine ⟨z ∘ σ, ⟨?_, Tuple.monotone_sort (fun i => gap (z i)), fun i => hm (σ i)⟩, ?_⟩
  · intro u
    apply le_trans _ (hc u)
    unfold copies
    apply Finset.card_le_card_of_injOn σ
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · exact σ.injective.injOn
  · exact (Equiv.sum_comp σ (fun i => Real.exp (-(gap (z i) * Real.log x)))).symm

private theorem cut_near {q n : ℕ} [NeZero q] {ξ : DirichletCharacter ℂ q}
    {δ Y : ℝ} {x : ℝ} (hx : 1 ≤ x) (z : Fin n → ℂ)
    (hc : ∀ u, copies z u ≤ orderL ξ u)
    (hm : ∀ i, 0 < orderL ξ (z i) ∧ 1 / 2 ≤ (z i).re ∧ |(z i).im| ≤ Y) :
    ∃ (m : ℕ) (w : Fin m → ℂ), nearList ξ δ Y w ∧
      loss z x ≤ loss w x + n * Real.exp (-(δ * Real.log x)) := by
  let s := Finset.univ.filter fun i => gap (z i) ≤ δ
  let e := s.equivFin.symm
  let f : Fin s.card → Fin n := fun i => (e i).val
  have hinj : Function.Injective f := Subtype.val_injective.comp e.injective
  have hc' : ∀ u, copies (z ∘ f) u ≤ orderL ξ u := by
    intro u
    apply le_trans _ (hc u)
    unfold copies
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · exact hinj.injOn
  have hm' : ∀ i, 0 < orderL ξ ((z ∘ f) i) ∧ 1 / 2 ≤ ((z ∘ f) i).re ∧
      |((z ∘ f) i).im| ≤ Y ∧ gap ((z ∘ f) i) ≤ δ := by
    intro i
    obtain ⟨ho, hr, hi⟩ := hm (f i)
    exact ⟨ho, hr, hi, (Finset.mem_filter.mp (e i).property).2⟩
  obtain ⟨w, hw, he⟩ := reorder (δ := δ) x (z ∘ f) hc' hm'
  refine ⟨_, w, hw, ?_⟩
  rw [← he]
  let F := fun i => Real.exp (-(gap (z i) * Real.log x))
  have heq : loss (z ∘ f) x = ∑ i ∈ s, F i :=
    (Equiv.sum_comp e (fun a : s => F a.val)).trans (Finset.sum_attach s F)
  rw [heq, show loss z x = ∑ i, F i from rfl,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => gap (z i) ≤ δ)]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∑ _i : Fin n, Real.exp (-(δ * Real.log x)) := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro i _
      split
      · rename_i h
        exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
          (le_of_not_ge h) (Real.log_nonneg hx)))
      · exact (Real.exp_pos _).le
    _ = _ := by simp

open scoped Classical in
private def residueMain {q : ℕ} (ξ : DirichletCharacter ℂ q) (ε x : ℝ) : ℂ :=
  if ξ = 1 then (width ε x : ℂ) else 0

private def twistEstimate (q : ℕ) [NeZero q] (δ ε x : ℝ) : Prop :=
  ∀ ξ : DirichletCharacter ℂ q, ∃ (m : ℕ) (w : Fin m → ℂ),
    nearList ξ δ (height ε x) w ∧
    ‖twist ξ ε x - residueMain ξ ε x‖ ≤ width ε x * (loss w x + budget q / 2)

private theorem max_twist {q : ℕ} [NeZero q] {δ ε x : ℝ} (hx : 0 < x)
    (he : twistEstimate q δ ε x) :
    ∃ (ξ : DirichletCharacter ℂ q) (m : ℕ) (w : Fin m → ℂ),
      nearList ξ δ (height ε x) w ∧
      ∀ χ : DirichletCharacter ℂ q,
        ‖twist χ ε x - residueMain χ ε x‖ ≤ width ε x * (loss w x + budget q / 2) := by
  unfold twistEstimate at he
  choose m w hw he using he
  obtain ⟨ξ, _, hξ⟩ := Finset.exists_max_image Finset.univ (fun ξ => loss (w ξ) x)
    Finset.univ_nonempty
  refine ⟨ξ, m ξ, w ξ, hw ξ, fun χ => (he χ).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (add_le_add (hξ χ (Finset.mem_univ _)) le_rfl)
    (Real.rpow_pos_of_pos hx _).le

private theorem budget_main {q : ℕ} [NeZero q] :
    2 * budget q ≤ (Nat.totient q : ℝ)⁻¹ := by
  have hq : 0 < q := NeZero.pos q
  have ht : 0 < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have ht' : (Nat.totient q : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  rw [budget, show 2 * (1 / (2 * ((q : ℝ) + 1))) = ((q : ℝ) + 1)⁻¹ by
    field_simp]
  rw [← one_div, ← one_div]
  exact one_div_le_one_div_of_le ht (by linarith)

private theorem weighted_orth {q : ℕ} [NeZero q] (b : ℕ) (hb : b.Coprime q)
    (ε x : ℝ) :
    (∑ ξ : DirichletCharacter ℂ q, ξ ((b : ZMod q)⁻¹) * twist ξ ε x) =
      (Nat.totient q : ℂ) * (classMass q b ε x : ℂ) := by
  have hu : IsUnit (b : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr hb
  unfold twist classMass
  simp only [Finset.mul_sum, Complex.ofReal_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.sum_mul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
  by_cases h : n ≡ b [MOD q]
  · have he : (b : ZMod q) = n := by
      rw [ZMod.natCast_eq_natCast_iff]
      exact h.symm
    simp [he, h]
  · have he : (b : ZMod q) ≠ n := by
      intro e
      rw [ZMod.natCast_eq_natCast_iff] at e
      exact h e.symm
    simp [he, h]

private theorem weighted_main {q : ℕ} [NeZero q] (b : ℕ) (hb : b.Coprime q)
    (ε x : ℝ) :
    (∑ ξ : DirichletCharacter ℂ q, ξ ((b : ZMod q)⁻¹) * residueMain ξ ε x) =
      (width ε x : ℂ) := by
  have hu : IsUnit (b : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr hb
  rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ q)]
  · have hmul : (b : ZMod q) * (b : ZMod q)⁻¹ = 1 := by
      apply ZMod.mul_inv_of_unit
      exact hu
    have hinv : IsUnit ((b : ZMod q)⁻¹) :=
      ⟨⟨_, (b : ZMod q), (mul_comm _ _).trans hmul, hmul⟩, rfl⟩
    simp [residueMain, MulChar.one_apply hinv]
  · exact fun ξ _ hn => by simp [residueMain, hn]
  · simp

private theorem class_lower {q : ℕ} [NeZero q] {b : ℕ} (hb : b.Coprime q)
    {ε x D : ℝ}
    (he : ∀ ξ : DirichletCharacter ℂ q, ‖twist ξ ε x - residueMain ξ ε x‖ ≤ D) :
    width ε x * (Nat.totient q : ℝ)⁻¹ - D ≤ classMass q b ε x := by
  have hc : ‖(Nat.totient q : ℂ) * (classMass q b ε x : ℂ) - (width ε x : ℂ)‖ ≤
      (Nat.totient q : ℝ) * D := by
    rw [← weighted_orth b hb, ← weighted_main b hb, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ _ξ : DirichletCharacter ℂ q, D := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ _ => ?_)
        rw [← mul_sub, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (DirichletCharacter.norm_le_one _ _)).trans (he ξ)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hr : |(Nat.totient q : ℝ) * classMass q b ε x - width ε x| ≤
      (Nat.totient q : ℝ) * D := by
    simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] using hc
  have ht : 0 < (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  rw [sub_le_iff_le_add, ← div_eq_mul_inv, div_le_iff₀ ht]
  linarith [(abs_le.mp hr).1]

private theorem conclude_weighted (q : ℕ) [NeZero q]
    (hb : ∀ δ ε : ℝ, 0 < δ → δ < 1 / 4 → 0 < ε → ε < 1 / 100 → ε < δ / 4 →
      ∀ᶠ x : ℝ in Filter.atTop, twistEstimate q δ ε x) : explicitBound q := by
  intro δ ε hδ hu he he' hd
  have hf := hb δ ε hδ hu he he' hd
  have hp := remove_powers q he he'
  rw [← Filter.eventually_atTop]
  filter_upwards [hf, hp, Filter.eventually_gt_atTop (0 : ℝ)] with x htw hP hx
  intro b hcop
  obtain ⟨ξ, n, z, hz, hall⟩ := max_twist hx htw
  refine ⟨ξ, n, z, hz, ?_⟩
  change width ε x * (budget q - loss z x) ≤ _
  have hw : 0 < width ε x := Real.rpow_pos_of_pos hx _
  linarith only [class_lower hcop hall, hP b, mul_le_mul_of_nonneg_left
    (budget_main (q := q)) hw.le]

private theorem copies_pos_pk010 {n : ℕ} (z : Fin n → ℂ) (u : ℂ) :
    0 < copies z u ↔ u ∈ Finset.univ.image z := by
  simp [copies, Finset.card_pos, Finset.Nonempty]

private theorem sum_copies {n : ℕ} (z : Fin n → ℂ)
    {M : Type} [AddCommMonoid M] (F : ℂ → M) :
    ∑ u ∈ Finset.univ.image z, copies z u • F u = ∑ i, F (z i) := by
  calc
    _ = ∑ u ∈ Finset.univ.image z, ∑ i ∈ Finset.univ.filter (fun i => z i = u),
        F (z i) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [copies, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun i hi => congrArg F (Finset.mem_filter.mp hi).2.symm
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem z hi) _

private theorem sum_copies_nat {n : ℕ} (z : Fin n → ℂ) :
    ∑ u ∈ Finset.univ.image z, copies z u = n := by
  simpa using sum_copies z (fun _ => (1 : ℕ))

private def regularSet {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q) (Y : ℝ)
    (s : Finset ℂ) : Prop :=
  ∀ u, u ∈ s ↔ 0 < orderL ξ u ∧ 1 / 2 ≤ u.re ∧ |u.im| ≤ Y

private theorem make_list {q : ℕ} [NeZero q] {ξ : DirichletCharacter ℂ q}
    {Y : ℝ} {s : Finset ℂ} (hs : regularSet ξ Y s) :
    ∃ (n : ℕ) (z : Fin n → ℂ),
      n = ∑ u ∈ s, orderL ξ u ∧ (∀ u, copies z u ≤ orderL ξ u) ∧
      (∀ i, 0 < orderL ξ (z i) ∧ 1 / 2 ≤ (z i).re ∧ |(z i).im| ≤ Y) ∧
      ∀ F : ℂ → ℂ, ∑ i, F (z i) = ∑ u ∈ s, orderL ξ u • F u := by
  let A := (u : s) × Fin (orderL ξ u.val)
  let e := (Fintype.equivFin A).symm
  let z := fun i => (e i).1.val
  have eqsum {M : Type} [AddCommMonoid M] (F : ℂ → M) :
      ∑ i, F (z i) = ∑ u ∈ s, orderL ξ u • F u := by
    calc
      _ = ∑ a : A, F a.1.val := Equiv.sum_comp e (fun a : A => F a.1.val)
      _ = ∑ u : s, orderL ξ u.val • F u.val := by
        dsimp [A]
        rw [Fintype.sum_sigma]
        simp
      _ = _ := Finset.sum_attach s (fun u => orderL ξ u • F u)
  refine ⟨_, z, ?_, ?_, fun i => (hs _).mp (e i).1.property, fun F => eqsum F⟩
  · simpa using eqsum (fun _ => (1 : ℕ))
  · intro u
    have h := eqsum (fun v => if v = u then (1 : ℕ) else 0)
    have he : copies z u = ∑ i, if z i = u then (1 : ℕ) else 0 := by
      rw [← Finset.sum_filter]
      simp [copies]
    rw [he]
    simp only [smul_ite, smul_zero, nsmul_eq_mul, mul_one, Finset.sum_ite_eq'] at h
    rw [h]
    split <;> simp

open scoped Classical in
private def localData {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q)
    (C t : ℝ) {n : ℕ} (z : Fin n → ℂ) (E : ℂ → ℂ) : Prop :=
  let a : ℂ := ⟨2, t⟩
  let B := C * Real.log (3 + |t|)
  (n : ℝ) ≤ B ∧
  (∀ u : ℂ, copies z u = if ‖u - a‖ ≤ 7 / 4 then orderL ξ u else 0) ∧
  ∀ w : ℂ, ‖w - a‖ ≤ 3 / 2 →
    AnalyticAt ℂ E w ∧ ‖E w‖ ≤ B ∧
    (w ≠ 1 → DirichletCharacter.LFunction ξ w ≠ 0 →
      deriv (DirichletCharacter.LFunction ξ) w / DirichletCharacter.LFunction ξ w =
        (∑ i, (w - z i)⁻¹) - (if ξ = 1 then (w - 1)⁻¹ else 0) + E w)

private theorem local_copy {q : ℕ} [NeZero q] {ξ : DirichletCharacter ℂ q}
    {n : ℕ} {C t : ℝ} {z : Fin n → ℂ} {E : ℂ → ℂ} (h : localData ξ C t z E)
    {u : ℂ} (hu : u ∈ Finset.univ.image z) : copies z u = orderL ξ u := by
  have hp := (copies_pos_pk010 z u).mpr hu
  rw [h.2.1 u] at hp ⊢
  split at hp
  · rename_i hd
    exact if_pos hd
  · exact False.elim (lt_irrefl _ hp)

private theorem count_disk {q : ℕ} [NeZero q] {ξ : DirichletCharacter ℂ q}
    {n : ℕ} {C t : ℝ} {z : Fin n → ℂ} {E : ℂ → ℂ} (h : localData ξ C t z E) :
    ∑ u ∈ Finset.univ.image z, orderL ξ u = n := by
  refine Eq.trans ?_ (sum_copies_nat z)
  exact Finset.sum_congr rfl fun u hu => (local_copy h hu).symm

private theorem order_re {q : ℕ} [NeZero q] {ξ : DirichletCharacter ℂ q}
    {u : ℂ} (h : 0 < orderL ξ u) : u.re < 1 := by
  by_contra! hle
  unfold orderL at h
  split at h
  · exact (lt_irrefl _ h)
  · rename_i hne
    have hn : DirichletCharacter.LFunction ξ u ≠ 0 := by
      apply DirichletCharacter.LFunction_ne_zero_of_one_le_re <;>
        first | exact Or.inr hne | exact hle
    have ha : analyticOrderAt (DirichletCharacter.LFunction ξ) u = 0 :=
      analyticOrderAt_eq_zero.mpr (Or.inr hn)
    simp [analyticOrderNatAt, ha] at h

private theorem disk_in {u : ℂ} {t : ℝ}
    (hr : 1 / 2 ≤ u.re) (hr' : u.re ≤ 1) (ht : |u.im - t| ≤ 1 / 2) :
    ‖u - (⟨2, t⟩ : ℂ)‖ ≤ 7 / 4 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]
  obtain ⟨hl, hu⟩ := abs_le.mp ht
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hr'),
    mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

private def volumeBound (C Y : ℝ) := (2 * Y + 2) * (C * Real.log (4 + Y))

private theorem union_bound (S : Finset ℕ) (V : ℕ → Finset ℂ) (f : ℂ → ℕ) :
    (∑ u ∈ S.biUnion V, f u) ≤ ∑ k ∈ S, ∑ u ∈ V k, f u := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hu : (insert a S).biUnion V = V a ∪ S.biUnion V := by
      ext u
      simp [Finset.mem_biUnion]
    rw [hu, Finset.sum_insert ha]
    have ht := Finset.sum_union_inter (s₁ := V a) (s₂ := S.biUnion V) (f := f)
    omega

private theorem global_set {q : ℕ} [NeZero q] {ξ : DirichletCharacter ℂ q}
    {C : ℝ} (hC : 0 < C) (hh : ∀ t, ∃ (n : ℕ) (z : Fin n → ℂ) (E : ℂ → ℂ), localData ξ C t z E)
    {Y : ℝ} (hY : 1 ≤ Y) :
    ∃ s, regularSet ξ Y s ∧ ((∑ u ∈ s, orderL ξ u : ℕ) : ℝ) ≤ volumeBound C Y := by
  classical
  choose n z E h using hh
  let S := Finset.range (⌊2 * Y + 1⌋₊ + 1)
  let V (k : ℕ) := Finset.univ.image (z (k - Y))
  let R (u : ℂ) := 0 < orderL ξ u ∧ 1 / 2 ≤ u.re ∧ |u.im| ≤ Y
  let s := (S.biUnion V).filter R
  have hs : regularSet ξ Y s := by
    intro u
    refine ⟨fun hu => (Finset.mem_filter.mp hu).2, fun hu => ?_⟩
    refine Finset.mem_filter.mpr ⟨?_, hu⟩
    obtain ⟨ho, hr, hi⟩ := hu
    obtain ⟨hl, hu'⟩ := abs_le.mp hi
    let k := ⌊u.im + Y + 1 / 2⌋₊
    have hk : k ∈ S := Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_mono (by linarith : u.im + Y + 1 / 2 ≤ 2 * Y + 1)))
    have h₁ : (k : ℝ) ≤ u.im + Y + 1 / 2 := Nat.floor_le (by linarith)
    have h₂ : u.im + Y + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    refine Finset.mem_biUnion.mpr ⟨k, hk, (copies_pos_pk010 _ _).mp ?_⟩
    rw [(h _).2.1, if_pos (disk_in hr (order_re ho).le (abs_le.mpr ⟨by linarith, by linarith⟩))]
    exact ho
  refine ⟨s, hs, ?_⟩
  have hS : (S.card : ℝ) ≤ 2 * Y + 2 := by
    simp only [S, Finset.card_range, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ 2 * Y + 1 by linarith)]
  calc
    _ ≤ ((∑ u ∈ S.biUnion V, orderL ξ u : ℕ) : ℝ) := by
      exact_mod_cast Finset.sum_le_sum_of_subset (Finset.filter_subset R _)
    _ ≤ ((∑ k ∈ S, ∑ u ∈ V k, orderL ξ u : ℕ) : ℝ) := by
      exact_mod_cast union_bound S V (orderL ξ)
    _ ≤ ∑ _k ∈ S, C * Real.log (4 + Y) := by
      rw [Nat.cast_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' : (k : ℝ) ≤ 2 * Y + 1 := (Nat.le_floor_iff (by linarith)).mp
        (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
      rw [show ∑ u ∈ V k, orderL ξ u = n (k - Y) from count_disk (h _)]
      apply (h _).1.trans
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply Real.log_le_log (by positivity)
      have : |(k : ℝ) - Y| ≤ 1 + Y := abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) k],
        by linarith⟩
      linarith
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hS
        (mul_nonneg hC.le (Real.log_nonneg (by linarith)))

private theorem height_ge {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) :
    1 ≤ height ε x := by
  have hL := Real.log_nonneg hx
  exact Real.one_le_exp_iff.mpr (by positivity : 0 ≤ 3 * ε * Real.log x)

private theorem large_power (a : ℝ) (ha : 0 < a) (D : ℝ) :
    ∀ᶠ x : ℝ in Filter.atTop, D ≤ Real.exp (a * Real.log x) :=
  (Real.tendsto_exp_atTop.comp (Real.tendsto_log_atTop.const_mul_atTop ha)).eventually
    (Filter.eventually_ge_atTop D)

private theorem volume_est {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) :
    ∀ᶠ x : ℝ in Filter.atTop, volumeBound C (height ε x) ≤ Real.exp (4 * ε * Real.log x) := by
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
    large_power (ε / 2) (by positivity) (40 * C)] with x hx hD
  let Y := height ε x
  have hY : 1 ≤ Y := height_ge hx hε
  have hL := Real.log_nonneg hx
  have hlog : Real.log (4 + Y) ≤ 10 * Real.exp (ε / 2 * Real.log x) := by
    calc
      _ ≤ Real.log (5 * Y) := Real.log_le_log (by linarith) (by linarith)
      _ = Real.log 5 + 3 * ε * Real.log x := by
        rw [Real.log_mul (by norm_num) (by linarith : Y ≠ 0)]
        simp only [Y, height, Real.log_exp]
      _ ≤ _ := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5),
          Real.add_one_le_exp (ε / 2 * Real.log x), mul_nonneg hε.le hL]
  calc
    _ ≤ 4 * Y * (C * (10 * Real.exp (ε / 2 * Real.log x))) := by
      change (2 * Y + 2) * (C * Real.log (4 + Y)) ≤ _
      have hn : 0 ≤ Y := by linarith
      exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hlog hC.le)
        (mul_nonneg hC.le (Real.log_nonneg (by linarith))) (by positivity)
    _ = 40 * C * (Y * Real.exp (ε / 2 * Real.log x)) := by ring
    _ ≤ Real.exp (ε / 2 * Real.log x) * (Y * Real.exp (ε / 2 * Real.log x)) :=
      mul_le_mul_of_nonneg_right hD (by unfold Y height; positivity)
    _ = _ := by
      unfold Y height
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

private theorem volume_small {ε δ C B : ℝ} (hε : 0 < ε) (he : ε < δ / 4)
    (hC : 0 < C) (hb : 0 < B) :
    ∀ᶠ x : ℝ in Filter.atTop, volumeBound C (height ε x) *
      Real.exp (-(δ * Real.log x)) ≤ B := by
  filter_upwards [volume_est hε hC,
    large_power (δ - 4 * ε) (by linarith) (1 / B)] with x hV hD
  refine (mul_le_mul_of_nonneg_right hV (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, show 4 * ε * Real.log x + -(δ * Real.log x) =
    -((δ - 4 * ε) * Real.log x) by ring, Real.exp_neg, inv_eq_one_div,
    div_le_iff₀ (Real.exp_pos _), mul_comm]
  exact (div_le_iff₀ hb).mp hD

private def window (t : ℝ) := {w : ℂ | 3 / 5 < w.re ∧ w.re < 3 / 2 ∧
    |w.im - t| < 1 / 4}

private theorem window_open (t : ℝ) : IsOpen (window t) := by
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
    (isOpen_lt ((Complex.continuous_im.sub continuous_const).abs) continuous_const))

private theorem window_convex (t : ℝ) : Convex ℝ (window t) := by
  intro v hv w hw a b ha hb hab
  obtain ⟨hvl, hvh, hvd⟩ := hv
  obtain ⟨hwl, hwh, hwd⟩ := hw
  obtain ⟨hvi, hvj⟩ := abs_lt.mp hvd
  obtain ⟨hwi, hwj⟩ := abs_lt.mp hwd
  change 3 / 5 < (a • v + b • w).re ∧ (a • v + b • w).re < 3 / 2 ∧
    |(a • v + b • w).im - t| < 1 / 4
  have hre : ∀ (c : ℝ) (z : ℂ), (c • z).re = c * z.re :=
    fun c z => Complex.reLm.map_smul c z
  have him : ∀ (c : ℝ) (z : ℂ), (c • z).im = c * z.im :=
    fun c z => Complex.imLm.map_smul c z
  simp only [Complex.add_re, Complex.add_im, hre, him, abs_lt]
  rcases ha.eq_or_lt with e | ha
  · subst a
    norm_num at hab
    subst b
    simp_all
  · refine ⟨?_, ?_, ?_, ?_⟩
    · linarith [mul_lt_mul_of_pos_left hvl ha, mul_le_mul_of_nonneg_left hwl.le hb]
    · linarith [mul_lt_mul_of_pos_left hvh ha, mul_le_mul_of_nonneg_left hwh.le hb]
    · linarith [mul_lt_mul_of_pos_left hvi ha, mul_le_mul_of_nonneg_left hwi.le hb,
        congrArg (fun u => u * t) hab]
    · linarith [mul_lt_mul_of_pos_left hvj ha, mul_le_mul_of_nonneg_left hwj.le hb,
        congrArg (fun u => u * t) hab]

private theorem window_disk {t : ℝ} {w : ℂ} (hw : w ∈ window t) :
    ‖w - (⟨2, t⟩ : ℂ)‖ ≤ 3 / 2 := by
  obtain ⟨hl, hh, hd⟩ := hw
  obtain ⟨hi, hj⟩ := abs_lt.mp hd
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]
  nlinarith [mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr hh.le),
    mul_nonneg (sub_nonneg.mpr hi.le) (sub_nonneg.mpr hj.le)]

private def poles {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q) (s : Finset ℂ)
    (w : ℂ) : ℂ := ∑ u ∈ s, orderL ξ u • (w - u)⁻¹

private theorem poles_analytic {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q)
    {s : Finset ℂ} {w : ℂ} (h : ∀ u ∈ s, 1 / 10 ≤ ‖w - u‖) :
    AnalyticAt ℂ (poles ξ s) w := by
  let F : ℂ → ℂ → ℂ := fun u v => (orderL ξ u : ℂ) * (v - u)⁻¹
  have he : poles ξ s = ∑ u ∈ s, F u := by
    funext v
    simp only [poles, Finset.sum_apply, F, nsmul_eq_mul]
  rw [he]
  refine s.analyticAt_sum (f := F) fun u hu => ?_
  have hn : w - u ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (h u hu))
  have hi : AnalyticAt ℂ (fun v : ℂ => v - u) w :=
    analyticAt_id.sub analyticAt_const
  exact analyticAt_const.mul (hi.inv hn)

private theorem poles_bound {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q)
    {s : Finset ℂ} {w : ℂ} (h : ∀ u ∈ s, 1 / 10 ≤ ‖w - u‖) :
    ‖poles ξ s w‖ ≤ ((∑ u ∈ s, orderL ξ u : ℕ) : ℝ) * 10 := by
  rw [Nat.cast_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u hu => ?_)
  rw [nsmul_eq_mul, norm_mul, Complex.norm_natCast, norm_inv]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hu' := h u hu
  rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
  linarith

private theorem poles_diff {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q)
    (s v : Finset ℂ) (w : ℂ) :
    poles ξ (s \ v) w - poles ξ (v \ s) w = poles ξ s w - poles ξ v w := by
  unfold poles
  rw [← Finset.sum_inter_add_sum_sdiff s v, ← Finset.sum_inter_add_sum_sdiff v s,
    Finset.inter_comm v s]
  abel

private theorem local_sep {q : ℕ} [NeZero q] {ξ : DirichletCharacter ℂ q}
    {n : ℕ} {C t : ℝ} {z : Fin n → ℂ} {E : ℂ → ℂ} (h : localData ξ C t z E)
    {Y : ℝ} {s : Finset ℂ} (hs : regularSet ξ Y s) {w : ℂ} (hw : w ∈ window t)
    (ht : |t| ≤ Y - 1) :
    (∀ u ∈ s \ Finset.univ.image z, 1 / 10 ≤ ‖w - u‖) ∧
    (∀ u ∈ Finset.univ.image z \ s, 1 / 10 ≤ ‖w - u‖) := by
  constructor
  · intro u hu
    obtain ⟨hu, hv⟩ := Finset.mem_sdiff.mp hu
    have ho := ((hs u).mp hu).1
    have hf : ¬ ‖u - (⟨2, t⟩ : ℂ)‖ ≤ 7 / 4 := by
      intro hd
      apply hv
      rw [← copies_pos_pk010, h.2.1, if_pos hd]
      exact ho
    have htr := norm_sub_le_norm_sub_add_norm_sub u w (⟨2, t⟩ : ℂ)
    rw [norm_sub_rev u w] at htr
    linarith [window_disk hw]
  · intro u hu
    obtain ⟨hu, hv⟩ := Finset.mem_sdiff.mp hu
    have ho := (copies_pos_pk010 z u).mpr hu
    rw [h.2.1] at ho
    split at ho
    · by_contra! hd
      apply hv
      apply (hs u).mpr
      have hr := (abs_lt.mp ((Complex.abs_re_le_norm (w - u)).trans_lt hd))
      have hi := (abs_lt.mp ((Complex.abs_im_le_norm (w - u)).trans_lt hd))
      simp only [Complex.sub_re, Complex.sub_im] at hr hi
      have h₁ := abs_lt.mp hw.2.2
      have h₂ := abs_le.mp ht
      exact ⟨ho, by linarith [hw.1], abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · exact False.elim (lt_irrefl _ ho)

open scoped Classical in
private def regularPart {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q)
    (s : Finset ℂ) (w : ℂ) : ℂ :=
  -(deriv (DirichletCharacter.LFunction ξ) w / DirichletCharacter.LFunction ξ w) -
    (if ξ = 1 then (w - 1)⁻¹ else 0) + poles ξ s w

private theorem local_poles {q : ℕ} [NeZero q] {ξ : DirichletCharacter ℂ q}
    {n : ℕ} {C t : ℝ} {z : Fin n → ℂ} {E : ℂ → ℂ} (h : localData ξ C t z E)
    (w : ℂ) :
    poles ξ (Finset.univ.image z) w = ∑ i, (w - z i)⁻¹ := by
  rw [← sum_copies z (fun u => (w - u)⁻¹)]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [local_copy h hu]

private def windowData (F G : ℂ → ℂ) (B t : ℝ) : Prop :=
  ∀ w ∈ window t, AnalyticAt ℂ G w ∧ ‖G w‖ ≤ B ∧ (1 < w.re → G w = F w)

private theorem local_window {q : ℕ} [NeZero q] {ξ : DirichletCharacter ℂ q}
    {n : ℕ} {C t : ℝ} {z : Fin n → ℂ} {E : ℂ → ℂ} (h : localData ξ C t z E)
    {Y : ℝ} {s : Finset ℂ} (hs : regularSet ξ Y s)
    (hC : 0 < C) (hY : 1 ≤ Y) (ht : |t| ≤ Y - 1)
    (hV : ((∑ u ∈ s, orderL ξ u : ℕ) : ℝ) ≤ volumeBound C Y) :
    ∃ G, windowData (regularPart ξ s) G (21 * volumeBound C Y) t := by
  let v := Finset.univ.image z
  refine ⟨fun w => poles ξ (s \ v) w - poles ξ (v \ s) w - E w, ?_⟩
  intro w hw
  obtain ⟨hf, hg⟩ := local_sep h hs hw ht
  obtain ⟨ha, he, hder⟩ := h.2.2 w (window_disk hw)
  refine ⟨((poles_analytic ξ hf).sub (poles_analytic ξ hg)).sub ha, ?_, ?_⟩
  · have hb : C * Real.log (3 + |t|) ≤ volumeBound C Y := by
      calc
        _ ≤ C * Real.log (4 + Y) := mul_le_mul_of_nonneg_left
          (Real.log_le_log (by positivity) (by linarith)) hC.le
        _ ≤ _ := le_mul_of_one_le_left (mul_nonneg hC.le (Real.log_nonneg
          (by linarith))) (show 1 ≤ 2 * Y + 2 by linarith)
    have h₁ : ((∑ u ∈ s \ v, orderL ξ u : ℕ) : ℝ) ≤ volumeBound C Y := by
      refine le_trans ?_ hV
      exact_mod_cast Finset.sum_le_sum_of_subset (Finset.sdiff_subset)
    have h₂ : ((∑ u ∈ v \ s, orderL ξ u : ℕ) : ℝ) ≤ volumeBound C Y := by
      refine le_trans ?_ (h.1.trans hb)
      refine le_trans ?_ (congrArg (fun k : ℕ => (k : ℝ)) (count_disk h)).le
      exact_mod_cast Finset.sum_le_sum_of_subset Finset.sdiff_subset
    refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) he).trans ?_)
    have hb₁ := (poles_bound ξ hf).trans (mul_le_mul_of_nonneg_right h₁
      (by norm_num : (0 : ℝ) ≤ 10))
    have hb₂ := (poles_bound ξ hg).trans (mul_le_mul_of_nonneg_right h₂
      (by norm_num : (0 : ℝ) ≤ 10))
    exact (add_le_add (add_le_add hb₁ hb₂) hb).trans (by linarith)
  · intro hr
    have hw1 : w ≠ 1 := by
      intro e
      simp [e] at hr
    have hn : DirichletCharacter.LFunction ξ w ≠ 0 := by
      apply DirichletCharacter.LFunction_ne_zero_of_one_le_re <;>
        first | exact Or.inr hw1 | exact hr.le
    change poles ξ (s \ v) w - poles ξ (v \ s) w - E w = regularPart ξ s w
    rw [poles_diff, regularPart, hder hw1 hn, show poles ξ v w = ∑ i, (w - z i)⁻¹
      from local_poles h w]
    abel

private theorem glue_window (F : ℂ → ℂ) (B Y : ℝ)
    (hl : ∀ t, |t| ≤ Y - 1 → ∃ G, windowData F G B t) :
    ∃ H : ℂ → ℂ, ∀ w : ℂ, 3 / 5 < w.re → w.re < 3 / 2 → |w.im| < Y - 1 →
      AnalyticAt ℂ H w ∧ ‖H w‖ ≤ B ∧ (1 < w.re → H w = F w) := by
  classical
  have hh : ∀ t : ℝ, ∃ G, |t| ≤ Y - 1 → windowData F G B t := by
    intro t
    by_cases ht : |t| ≤ Y - 1
    · obtain ⟨G, hG⟩ := hl t ht
      exact ⟨G, fun _ => hG⟩
    · exact ⟨0, fun h => False.elim (ht h)⟩
  choose G hG using hh
  let H := fun w : ℂ => G w.im w
  refine ⟨H, ?_⟩
  intro w hw hw' hi
  have mem : w ∈ window w.im := ⟨hw, hw', by norm_num⟩
  obtain ⟨ha, hb, hr⟩ := hG w.im hi.le w mem
  refine ⟨ha.congr ?_, hb, hr⟩
  filter_upwards [(window_open _).mem_nhds mem,
    (isOpen_lt (Complex.continuous_im.abs) (continuous_const (y := Y - 1))).mem_nhds
      (show w ∈ {u : ℂ | |u.im| < Y - 1} from hi)] with u hu hui
  change |u.im| < Y - 1 at hui
  let T := window w.im ∩ window u.im
  have ht : IsOpen T := (window_open _).inter (window_open _)
  have ha₁ : AnalyticOnNhd ℂ (G w.im) T := fun v hv => (hG _ hi.le _ hv.1).1
  have ha₂ : AnalyticOnNhd ℂ (G u.im) T := fun v hv => (hG _ hui.le _ hv.2).1
  let v : ℂ := ⟨5 / 4, u.im⟩
  have hv : v ∈ T := ⟨⟨by norm_num [v], by norm_num [v], hu.2.2⟩,
    ⟨by norm_num [v], by norm_num [v], by norm_num [v]⟩⟩
  have he : G w.im =ᶠ[nhds v] G u.im := by
    filter_upwards [ht.mem_nhds hv, (isOpen_lt (continuous_const (y := (1 : ℝ)))
      Complex.continuous_re).mem_nhds (show v ∈ {z : ℂ | 1 < z.re} by norm_num [v])]
        with z hz hz'
    exact ((hG _ hi.le z hz.1).2.2 hz').trans ((hG _ hui.le z hz.2).2.2 hz').symm
  exact ha₁.eqOn_of_preconnected_of_eventuallyEq ha₂
    ((window_convex _).inter (window_convex _)).isPreconnected hv he
    (show u ∈ T from ⟨hu, hu.1, hu.2.1, by norm_num⟩)

open scoped Classical in
private def expansion {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q)
    (Y V : ℝ) {n : ℕ} (z : Fin n → ℂ) (H : ℂ → ℂ) : Prop :=
  (n : ℝ) ≤ V ∧
  (∀ u, copies z u ≤ orderL ξ u) ∧
  (∀ i, 0 < orderL ξ (z i) ∧ 1 / 2 ≤ (z i).re ∧ |(z i).im| ≤ Y) ∧
  ∀ w : ℂ, 3 / 5 < w.re → w.re < 3 / 2 → |w.im| < Y - 1 →
    AnalyticAt ℂ H w ∧ ‖H w‖ ≤ 21 * V ∧
    (1 < w.re → H w = -(deriv (DirichletCharacter.LFunction ξ) w /
        DirichletCharacter.LFunction ξ w) -
      (if ξ = 1 then (w - 1)⁻¹ else 0) + ∑ i, (w - z i)⁻¹)

private theorem get_expansion {q : ℕ} [NeZero q] (hl : localLaw q) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ ξ : DirichletCharacter ℂ q,
      ∃ (n : ℕ) (z : Fin n → ℂ) (H : ℂ → ℂ), expansion ξ Y (volumeBound C Y) z H := by
  obtain ⟨C, hC, hh⟩ := hl
  refine ⟨C, hC, ?_⟩
  intro Y hY ξ
  have hd : ∀ t, ∃ (n : ℕ) (z : Fin n → ℂ) (E : ℂ → ℂ), localData ξ C t z E := hh ξ
  obtain ⟨s, hs, hV⟩ := global_set hC hd hY
  have hG : ∀ t, |t| ≤ Y - 1 → ∃ G,
      windowData (regularPart ξ s) G (21 * volumeBound C Y) t := by
    intro t ht
    obtain ⟨n, z, E, he⟩ := hd t
    exact local_window he hs hC hY ht hV
  obtain ⟨H, hH⟩ := glue_window _ _ _ hG
  obtain ⟨n, z, hn, hc, hm, hsum⟩ := make_list hs
  refine ⟨n, z, H, by rw [hn]; exact hV, hc, hm, ?_⟩
  intro w hr hr' hi
  obtain ⟨ha, hb, he⟩ := hH w hr hr' hi
  refine ⟨ha, hb, fun hw => ?_⟩
  rw [he hw, hsum (fun u => (w - u)⁻¹)] <;> rfl

private def analyticStep (q : ℕ) [NeZero q] : Prop :=
  ∀ ε C : ℝ, 0 < ε → ε < 1 / 100 → 0 < C →
    ∀ᶠ x : ℝ in Filter.atTop, ∀ (ξ : DirichletCharacter ℂ q)
      (n : ℕ) (z : Fin n → ℂ) (H : ℂ → ℂ),
      expansion ξ (height ε x) (volumeBound C (height ε x)) z H →
      ‖twist ξ ε x - residueMain ξ ε x‖ ≤ width ε x * (loss z x + budget q / 4)

private theorem twist_of_analytic {q : ℕ} [NeZero q] (hl : localLaw q) (ha : analyticStep q)
    (δ ε : ℝ) (hε : 0 < ε) (he : ε < 1 / 100) (hd : ε < δ / 4) :
    ∀ᶠ x : ℝ in Filter.atTop, twistEstimate q δ ε x := by
  obtain ⟨C, hC, hg⟩ := get_expansion hl
  have hb : 0 < budget q / 4 := by unfold budget; positivity
  filter_upwards [ha ε C hε he hC, volume_small hε hd hC hb,
    Filter.eventually_ge_atTop (1 : ℝ)] with x hc hV hx
  intro ξ
  obtain ⟨n, z, H, hz⟩ := hg _ (height_ge hx hε) ξ
  obtain ⟨m, w, hw, hL⟩ := cut_near (δ := δ) hx z hz.2.1 hz.2.2.1
  refine ⟨m, w, hw, (hc ξ n z H hz).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos (by linarith : 0 < x) _).le
  linarith only [hL, (mul_le_mul_of_nonneg_right hz.1 (Real.exp_pos _).le).trans hV]

private theorem weighted_reduction {q : ℕ} [NeZero q] (hl : localLaw q)
    (ha : analyticStep q) : explicitBound q :=
  conclude_weighted q fun δ ε _ _ he he' hd => twist_of_analytic hl ha δ ε he he' hd

private def scale (ε x : ℝ) := Real.exp (ε / 4 * Real.log x)
private def rightEdge (ε : ℝ) := 1 + ε / 4
private def cap (ε x : ℝ) := height ε x / 2

private theorem scale_pos (ε x : ℝ) : 0 < scale ε x := Real.exp_pos _

private theorem scale_atTop {ε : ℝ} (h : 0 < ε) :
    Filter.Tendsto (scale ε) Filter.atTop Filter.atTop :=
  Real.tendsto_exp_atTop.comp
    (Real.tendsto_log_atTop.const_mul_atTop (show 0 < ε / 4 by positivity))

private theorem scale_pow (ε x : ℝ) (m : ℕ) :
    scale ε x ^ m = Real.exp ((m : ℝ) * (ε / 4 * Real.log x)) :=
  (Real.exp_nat_mul _ _).symm

private theorem height_pow (ε x : ℝ) : height ε x = scale ε x ^ 12 := by
  rw [height, scale_pow]
  congr 1
  norm_num
  ring

private theorem scale_width {x : ℝ} (hx : 0 < x) (ε : ℝ) :
    width ε x * scale ε x ^ 4 = x := by
  rw [width, Real.rpow_def_of_pos hx, scale_pow, ← Real.exp_add]
  convert Real.exp_log hx using 2
  norm_num
  ring

private theorem scale_volume {ε C : ℝ} (he : 0 < ε) (hC : 0 < C) :
    ∀ᶠ x : ℝ in Filter.atTop, volumeBound C (height ε x) ≤ scale ε x ^ 16 := by
  filter_upwards [volume_est he hC] with x h
  apply h.trans_eq
  rw [scale_pow]
  congr 1
  norm_num
  ring

private theorem scale_right {x : ℝ} (hx : 0 < x) (ε : ℝ) :
    x ^ (rightEdge ε - 1) = scale ε x := by
  rw [Real.rpow_def_of_pos hx, scale, rightEdge, add_sub_cancel_left, mul_comm]

private theorem scale_left {x ε : ℝ} (hx : 1 ≤ x) (he : ε < 1 / 100) :
    x ^ ((7 : ℝ) / 10 - 1) ≤ (scale ε x ^ 40)⁻¹ := by
  rw [Real.rpow_def_of_pos (by linarith : 0 < x), scale_pow, ← Real.exp_neg,
    Real.exp_le_exp]
  have := Real.log_nonneg hx
  norm_num
  nlinarith

private theorem residue_control {q : ℕ} [NeZero q] {ξ : DirichletCharacter ℂ q}
    {ε x : ℝ} {n : ℕ} {z : Fin n → ℂ} {W : ℂ → ℂ}
    (hw : ∀ i, ‖W (z i)‖ ≤ width ε x * Real.exp (-(gap (z i) * Real.log x)))
    (he : ‖twist ξ ε x - residueMain ξ ε x + ∑ i, W (z i)‖ ≤
      width ε x * (budget q / 4)) :
    ‖twist ξ ε x - residueMain ξ ε x‖ ≤ width ε x * (loss z x + budget q / 4) := by
  have hz : ‖∑ i, W (z i)‖ ≤ width ε x * loss z x := by
    rw [loss, Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hw i)
  let a := twist ξ ε x - residueMain ξ ε x
  let b := ∑ i, W (z i)
  calc
    _ = ‖a + b - b‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖a + b‖ + ‖b‖ := norm_sub_le _ _
    _ ≤ _ := (add_le_add he hz).trans_eq (by ring)

private theorem bump_eq {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    bump t = 2772 * (t * (1 - t)) ^ 5 := by
  rcases ht.1.eq_or_lt with e | hl
  · rw [← e]
    norm_num [bump]
  rcases ht.2.eq_or_lt with e | hr
  · rw [e]
    norm_num [bump]
  · exact if_pos ⟨hl, hr⟩

private theorem bump_int : (∫ t : ℝ in (0 : ℝ)..1, bump t) = 1 := by
  let f := fun t : ℝ =>
    462 * t ^ 6 - 1980 * t ^ 7 + 3465 * t ^ 8 - 3080 * t ^ 9 +
      1386 * t ^ 10 - 252 * t ^ 11
  let g := fun t : ℝ => 2772 * (t * (1 - t)) ^ 5
  have hf : ∀ t, HasDerivAt f (g t) t := by
    intro t
    unfold f g
    convert! ((((((hasDerivAt_id' t).pow 6).const_mul (462 : ℝ)).sub
      (((hasDerivAt_id' t).pow 7).const_mul (1980 : ℝ))).add
      (((hasDerivAt_id' t).pow 8).const_mul (3465 : ℝ))).sub
      (((hasDerivAt_id' t).pow 9).const_mul (3080 : ℝ))).add
      (((hasDerivAt_id' t).pow 10).const_mul (1386 : ℝ)) |>.sub
      (((hasDerivAt_id' t).pow 11).const_mul (252 : ℝ)) using 1 <;> norm_num <;> ring
  have hg : Continuous g := by unfold g; fun_prop
  calc
    _ = ∫ t : ℝ in (0 : ℝ)..1, g t := by
      refine intervalIntegral.integral_congr fun t ht => bump_eq ?_
      rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    _ = f 1 - f 0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t)
      (hg.intervalIntegrable _ _)
    _ = 1 := by norm_num [f]

private def Wt (ε x : ℝ) (w : ℂ) : ℂ :=
  (width ε x : ℂ) * ∫ t : ℝ in (0 : ℝ)..1,
    (bump t : ℂ) * ((↑(x + width ε x * t) : ℂ) ^ (w - 1))

private theorem Wt_one (ε x : ℝ) : Wt ε x 1 = (width ε x : ℂ) := by
  simp only [Wt, sub_self, Complex.cpow_zero, mul_one]
  rw [intervalIntegral.integral_ofReal, bump_int, Complex.ofReal_one, mul_one]

private theorem Wt_zero_bound {ε x : ℝ} (hx : 0 < x) {u : ℂ} (hr : u.re ≤ 1) :
    ‖Wt ε x u‖ ≤ width ε x * Real.exp (-(gap u * Real.log x)) := by
  have hw : 0 < width ε x := Real.rpow_pos_of_pos hx _
  rw [Wt, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw]
  apply mul_le_mul_of_nonneg_left _ hw.le
  let F := fun t : ℝ => (bump t : ℂ) * ((↑(x + width ε x * t) : ℂ) ^ (u - 1))
  let g := fun t : ℝ => bump t * Real.exp (-(gap u * Real.log x))
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖F t‖ ≤ g t := by
    intro t ht
    have hy : x ≤ x + width ε x * t := le_add_of_nonneg_right (mul_nonneg hw.le ht.1)
    unfold F g
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bump_bounds t).1,
      Complex.norm_cpow_eq_rpow_re_of_pos (hx.trans_le hy), Complex.sub_re, Complex.one_re,
      Real.rpow_def_of_pos (hx.trans_le hy)]
    apply mul_le_mul_of_nonneg_left _ (bump_bounds _).1
    apply Real.exp_le_exp.mpr
    rw [gap]
    nlinarith [Real.log_le_log hx hy]
  have hint : IntervalIntegrable g MeasureTheory.volume 0 1 := by
    let F₀ := fun t : ℝ => 2772 * (t * (1 - t)) ^ 5 * Real.exp (-(gap u * Real.log x))
    have hf₀ : Continuous F₀ := by unfold F₀; fun_prop
    refine IntervalIntegrable.congr (f := F₀) ?_ (hf₀.intervalIntegrable _ _)
    intro t ht
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    simp only [F₀, g, bump_eq (t := t) ⟨ht.1.le, ht.2⟩]
  calc
    _ ≤ ∫ t : ℝ in (0 : ℝ)..1, g t := intervalIntegral.norm_integral_le_of_norm_le
      (f := F) (by norm_num) (Filter.Eventually.of_forall fun t ht =>
        hbound t ⟨ht.1.le, ht.2⟩) hint
    _ = _ := by unfold g; rw [intervalIntegral.integral_mul_const, bump_int, one_mul]

private theorem scale_big {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop, 2 ≤ scale ε x ∧ 4 ≤ height ε x := by
  have ht : Filter.Tendsto (height ε) Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp
      (Real.tendsto_log_atTop.const_mul_atTop (show 0 < 3 * ε by positivity))
  exact ((scale_atTop he).eventually (Filter.eventually_ge_atTop _)).and
    (ht.eventually (Filter.eventually_ge_atTop _))

private theorem bound_left {P h K : ℝ} (hP : 1 ≤ P) (hh : 0 < h) (hK : 0 < K) :
    (P ^ 12) * (21 * P ^ 16 * (K * h / P ^ 40)) ≤ 21 * K * h / P := by
  have hpos : 0 < P := by linarith
  calc
    _ = 21 * K * h / P ^ 12 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hpos
      (le_self_pow₀ hP (by norm_num))

private theorem bound_top {P h K : ℝ} (hP : 1 ≤ P) (hh : 0 < h) (hK : 0 < K) :
    21 * P ^ 16 * (K * h * P ^ 17 / (P ^ 12 / 2) ^ 4) ≤
      336 * K * h / P := by
  have hpos : 0 < P := by linarith
  calc
    _ = 336 * K * h / P ^ 15 := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hpos
      (le_self_pow₀ hP (by norm_num))

private theorem bound_tail {P h K D : ℝ} (hP : 1 ≤ P) (hh : 0 < h)
    (hK : 0 < K) (hD : 0 < D) :
    (D * P ^ 16) * (K * h * P ^ 17) / (P ^ 12 / 2) ^ 3 ≤
      8 * D * K * h / P := by
  have hpos : 0 < P := by linarith
  calc
    _ = 8 * D * K * h / P ^ 3 := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hpos
      (le_self_pow₀ hP (by norm_num))

private theorem bound_absorb {ε B K : ℝ} (he : 0 < ε) (hb : 0 < B) :
    ∀ᶠ x : ℝ in Filter.atTop, K * width ε x / scale ε x ≤ width ε x * B := by
  filter_upwards [(scale_atTop he).eventually (Filter.eventually_ge_atTop (K / B)),
    Filter.eventually_gt_atTop (0 : ℝ)] with x hk hx
  have hw : 0 < width ε x := Real.rpow_pos_of_pos hx _
  rw [div_le_iff₀ (scale_pos ε x)]
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mp hk) hw.le]

private theorem bound_edge {ε x C : ℝ} (he : 0 < ε) (he' : ε < 1 / 100)
    (hx : 1 ≤ x) (hy : 4 ≤ height ε x) (hv : volumeBound C (height ε x) ≤ scale ε x ^ 16)
    {q : ℕ} [NeZero q] {ξ : DirichletCharacter ℂ q} {n : ℕ} {z : Fin n → ℂ}
    {H : ℂ → ℂ} (hd : expansion ξ (height ε x) (volumeBound C (height ε x)) z H)
    (w : ℂ) (hr : 7 / 10 ≤ w.re) (hr' : w.re ≤ rightEdge ε) (hi : |w.im| ≤ cap ε x) :
    AnalyticAt ℂ H w ∧ ‖H w‖ ≤ 21 * scale ε x ^ 16 := by
  unfold rightEdge at hr'
  unfold cap at hi
  obtain ⟨ha, hb, _⟩ := hd.2.2.2 w (by linarith) (by linarith) (by linarith)
  exact ⟨ha, hb.trans (mul_le_mul_of_nonneg_left hv (by norm_num))⟩

private def vertical (ε x : ℝ) (H : ℂ → ℂ) (σ : ℝ) : ℂ :=
  ∫ t in (-cap ε x)..(cap ε x), H (⟨σ,t⟩ : ℂ) * Wt ε x (⟨σ,t⟩ : ℂ)

private def horizontal (ε x : ℝ) (H : ℂ → ℂ) (t : ℝ) : ℂ :=
  ∫ σ in (7/10 : ℝ)..(rightEdge ε), H (⟨σ,t⟩ : ℂ) * Wt ε x (⟨σ,t⟩ : ℂ)

private def edgeEst (ε x K : ℝ) : Prop :=
  (∀ t : ℝ, ‖Wt ε x (⟨7/10,t⟩ : ℂ)‖ ≤ K * width ε x / scale ε x ^ 40) ∧
  ∀ σ t : ℝ, 7 / 10 ≤ σ → σ ≤ rightEdge ε → |t| = cap ε x →
    ‖Wt ε x (⟨σ,t⟩ : ℂ)‖ ≤ K * width ε x * scale ε x ^ 17 / cap ε x ^ 4

private def sideComparison (ε x : ℝ) (H : ℂ → ℂ) : Prop :=
  ‖vertical ε x H (rightEdge ε)‖ ≤ ‖vertical ε x H (7 / 10)‖ +
    ‖horizontal ε x H (cap ε x)‖ + ‖horizontal ε x H (-cap ε x)‖

private theorem rectangle_norm (f : ℂ → ℂ) (a b c d : ℝ)
    (hd : DifferentiableOn ℂ f (Complex.reProdIm (Set.uIcc a b) (Set.uIcc c d))) :
    ‖∫ t in c..d, f (⟨b,t⟩ : ℂ)‖ ≤ ‖∫ t in c..d, f (⟨a,t⟩ : ℂ)‖ +
      ‖∫ σ in a..b, f (⟨σ,d⟩ : ℂ)‖ + ‖∫ σ in a..b, f (⟨σ,c⟩ : ℂ)‖ := by
  have he := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    (⟨a,c⟩ : ℂ) (⟨b,d⟩ : ℂ) hd
  have hm : ∀ x y : ℝ, (x : ℂ) + (y : ℂ) * Complex.I = (⟨x,y⟩ : ℂ) := by
    intro x y
    exact Complex.re_add_im (⟨x,y⟩ : ℂ)
  let U : ℂ := ∫ σ in a..b, f (⟨σ,d⟩ : ℂ)
  let L : ℂ := ∫ σ in a..b, f (⟨σ,c⟩ : ℂ)
  let B : ℂ := ∫ t in c..d, f (⟨b,t⟩ : ℂ)
  let A : ℂ := ∫ t in c..d, f (⟨a,t⟩ : ℂ)
  simp only [hm, smul_eq_mul] at he
  change L - U + Complex.I * B - Complex.I * A = 0 at he
  have h : Complex.I * B = Complex.I * A + U - L := by linear_combination he
  calc
    _ = ‖Complex.I * B‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    _ = ‖Complex.I * A + U - L‖ := congrArg _ h
    _ ≤ ‖Complex.I * A‖ + ‖U‖ + ‖L‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = _ := by rw [norm_mul, Complex.norm_I, one_mul]

private theorem side_of_kernel {ε x C : ℝ} (he : 0 < ε) (he' : ε < 1 / 100)
    (hx : 1 ≤ x) (hy : 4 ≤ height ε x)
    (hv : volumeBound C (height ε x) ≤ scale ε x ^ 16)
    {q : ℕ} [NeZero q] {ξ : DirichletCharacter ℂ q} {n : ℕ} {z : Fin n → ℂ}
    {H : ℂ → ℂ} (hd : expansion ξ (height ε x) (volumeBound C (height ε x)) z H)
    (hw : Differentiable ℂ (Wt ε x)) : sideComparison ε x H := by
  unfold sideComparison vertical horizontal
  apply rectangle_norm (fun w => H w * Wt ε x w)
  intro w h
  have hr : w.re ∈ Set.uIcc (7 / 10) (rightEdge ε) := h.1
  have hi : w.im ∈ Set.uIcc (-cap ε x) (cap ε x) := h.2
  rw [Set.uIcc_of_le (by unfold rightEdge; linarith)] at hr
  rw [Set.uIcc_of_le (by unfold cap; linarith)] at hi
  have ha := (bound_edge he he' hx hy hv hd w hr.1 hr.2 (abs_le.mpr hi)).1
  exact (ha.differentiableAt.mul (hw w)).differentiableWithinAt

private def transformed_pk010 {q : ℕ} (ξ : DirichletCharacter ℂ q) (ε x : ℝ)
    {n : ℕ} (z : Fin n → ℂ) : ℂ :=
  twist ξ ε x - residueMain ξ ε x + ∑ i, Wt ε x (z i)

private def truncatedFormula (q : ℕ) [NeZero q] : Prop :=
  ∀ ε C : ℝ, 0 < ε → ε < 1 / 100 → 0 < C →
    ∃ K D : ℝ, 0 < K ∧ 0 < D ∧ ∀ᶠ x : ℝ in Filter.atTop,
      Differentiable ℂ (Wt ε x) ∧ edgeEst ε x K ∧ ∀ (ξ : DirichletCharacter ℂ q) (n : ℕ) (z : Fin n → ℂ) (H : ℂ → ℂ),
        expansion ξ (height ε x) (volumeBound C (height ε x)) z H →
        ‖transformed_pk010 ξ ε x z‖ ≤ ‖vertical ε x H (rightEdge ε)‖ +
          (D * scale ε x ^ 16) * (K * width ε x * scale ε x ^ 17) / cap ε x ^ 3

private theorem line_norm {a b M : ℝ} (hab : a ≤ b)
    (f : ℝ → ℂ) (hf : ∀ t : ℝ, a ≤ t → t ≤ b → ‖f t‖ ≤ M) :
    ‖∫ t in a..b, f t‖ ≤ (b - a) * M := by
  rw [mul_comm, ← abs_of_nonneg (sub_nonneg.mpr hab)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  have hi : t ∈ Set.uIcc a b := by
    first | exact ht | exact Set.uIoc_subset_uIcc ht
  rw [Set.uIcc_of_le hab] at hi
  exact hf _ hi.1 hi.2

private theorem three_sides {ε x K : ℝ} (he : 0 < ε) (he' : ε < 1 / 100)
    (hx : 1 ≤ x) (hP : 1 ≤ scale ε x) (hK : 0 < K) {H : ℂ → ℂ}
    (hw : edgeEst ε x K) (hc : sideComparison ε x H)
    (hH : ∀ w : ℂ, 7 / 10 ≤ w.re → w.re ≤ rightEdge ε → |w.im| ≤ cap ε x →
      ‖H w‖ ≤ 21 * scale ε x ^ 16) :
    ‖vertical ε x H (rightEdge ε)‖ ≤ 693 * K * width ε x / scale ε x := by
  have hh : 0 < width ε x := Real.rpow_pos_of_pos (by linarith) _
  have hT : 0 < cap ε x := by unfold cap height; positivity
  have ha : 7 / 10 ≤ rightEdge ε := by unfold rightEdge; linarith
  have hleft : ‖vertical ε x H (7 / 10)‖ ≤ 21 * K * width ε x / scale ε x := by
    apply le_trans _ (bound_left hP hh hK)
    have hlen : scale ε x ^ 12 = cap ε x - -cap ε x := by
      unfold cap
      rw [height_pow]
      ring
    rw [hlen]
    apply line_norm (by linarith)
    intro t ht ht'
    rw [norm_mul]
    exact mul_le_mul (hH ⟨7/10,t⟩ le_rfl ha (abs_le.mpr ⟨ht, ht'⟩)) (hw.1 t)
      (norm_nonneg _) (by positivity)
  have hhor : ∀ t : ℝ, |t| = cap ε x →
      ‖horizontal ε x H t‖ ≤ 336 * K * width ε x / scale ε x := by
    intro t ht
    apply le_trans _ (bound_top hP hh hK)
    rw [show scale ε x ^ 12 / 2 = cap ε x from congrArg (· / 2) (height_pow ε x).symm]
    refine le_trans (line_norm ha _ ?_) (mul_le_of_le_one_left (by positivity)
      (show rightEdge ε - 7 / 10 ≤ 1 by unfold rightEdge; linarith))
    intro σ hσ hσ'
    rw [norm_mul]
    exact mul_le_mul (hH ⟨σ,t⟩ hσ hσ' ht.le) (hw.2 _ _ hσ hσ' ht)
      (norm_nonneg _) (by positivity)
  have hup := hhor _ (abs_of_pos hT)
  have hdn := hhor (-cap ε x) (by rw [abs_neg, abs_of_pos hT])
  unfold sideComparison at hc
  exact hc.trans ((add_le_add (add_le_add hleft hup) hdn).trans_eq (by ring))

private theorem analytic_of_truncated {q : ℕ} [NeZero q] (ht : truncatedFormula q) :
    analyticStep q := by
  intro ε C he he' hC
  obtain ⟨K, D, hK, hD, hF⟩ := ht ε C he he' hC
  have hb : 0 < budget q / 4 := by unfold budget; positivity
  filter_upwards [hF, scale_volume he hC, scale_big he, Filter.eventually_ge_atTop (1 : ℝ),
    bound_absorb (K := 693 * K + 8 * D * K) he hb] with x hf hv hp hx hs
  intro ξ n z H hexp
  have hx' : 0 < x := by linarith
  have hh : 0 < width ε x := Real.rpow_pos_of_pos hx' _
  have hP : 1 ≤ scale ε x := by linarith [hp.1]
  obtain ⟨hwt, hw, htr⟩ := hf
  have hc := side_of_kernel he he' hx hp.2 hv hexp hwt
  have hnorm := htr ξ n z H hexp
  apply residue_control (W := Wt ε x)
  · exact fun i => Wt_zero_bound hx' (order_re (hexp.2.2.1 i).1).le
  · have hsides := three_sides he he' hx hP hK hw hc
      (fun w h₁ h₂ h₃ => (bound_edge he he' hx hp.2 hv hexp w h₁ h₂ h₃).2)
    apply hnorm.trans
    rw [cap, height_pow]
    refine (add_le_add hsides (bound_tail hP hh hK hD)).trans ?_
    exact le_trans (le_of_eq (by ring)) hs

private theorem weighted_of_truncated {q : ℕ} [NeZero q] (hl : localLaw q)
    (ht : truncatedFormula q) : explicitBound q :=
  weighted_reduction hl (analytic_of_truncated ht)

private def bp0 (t : ℝ) :=
  (2772 : ℝ) * t ^ 5 +
  (-13860 : ℝ) * t ^ 6 +
  (27720 : ℝ) * t ^ 7 +
  (-27720 : ℝ) * t ^ 8 +
  (13860 : ℝ) * t ^ 9 +
  (-2772 : ℝ) * t ^ 10

private def bp1 (t : ℝ) :=
  (13860 : ℝ) * t ^ 4 +
  (-83160 : ℝ) * t ^ 5 +
  (194040 : ℝ) * t ^ 6 +
  (-221760 : ℝ) * t ^ 7 +
  (124740 : ℝ) * t ^ 8 +
  (-27720 : ℝ) * t ^ 9

private def bp2 (t : ℝ) :=
  (55440 : ℝ) * t ^ 3 +
  (-415800 : ℝ) * t ^ 4 +
  (1164240 : ℝ) * t ^ 5 +
  (-1552320 : ℝ) * t ^ 6 +
  (997920 : ℝ) * t ^ 7 +
  (-249480 : ℝ) * t ^ 8

private def bp3 (t : ℝ) :=
  (166320 : ℝ) * t ^ 2 +
  (-1663200 : ℝ) * t ^ 3 +
  (5821200 : ℝ) * t ^ 4 +
  (-9313920 : ℝ) * t ^ 5 +
  (6985440 : ℝ) * t ^ 6 +
  (-1995840 : ℝ) * t ^ 7

private def bp4 (t : ℝ) :=
  (332640 : ℝ) * t ^ 1 +
  (-4989600 : ℝ) * t ^ 2 +
  (23284800 : ℝ) * t ^ 3 +
  (-46569600 : ℝ) * t ^ 4 +
  (41912640 : ℝ) * t ^ 5 +
  (-13970880 : ℝ) * t ^ 6

private theorem bp_der0 (t : ℝ) : HasDerivAt bp0 (bp1 t) t := by
  unfold bp0 bp1
  convert! ((((((((hasDerivAt_id' t).pow 5).const_mul (2772 : ℝ)).add
    (((hasDerivAt_id' t).pow 6).const_mul (-13860 : ℝ))).add
    (((hasDerivAt_id' t).pow 7).const_mul (27720 : ℝ))).add
    (((hasDerivAt_id' t).pow 8).const_mul (-27720 : ℝ))).add
    (((hasDerivAt_id' t).pow 9).const_mul (13860 : ℝ))).add
    (((hasDerivAt_id' t).pow 10).const_mul (-2772 : ℝ))) using 1 <;> norm_num <;> ring

private theorem bp_der1 (t : ℝ) : HasDerivAt bp1 (bp2 t) t := by
  unfold bp1 bp2
  convert! ((((((((hasDerivAt_id' t).pow 4).const_mul (13860 : ℝ)).add
    (((hasDerivAt_id' t).pow 5).const_mul (-83160 : ℝ))).add
    (((hasDerivAt_id' t).pow 6).const_mul (194040 : ℝ))).add
    (((hasDerivAt_id' t).pow 7).const_mul (-221760 : ℝ))).add
    (((hasDerivAt_id' t).pow 8).const_mul (124740 : ℝ))).add
    (((hasDerivAt_id' t).pow 9).const_mul (-27720 : ℝ))) using 1 <;> norm_num <;> ring

private theorem bp_der2 (t : ℝ) : HasDerivAt bp2 (bp3 t) t := by
  unfold bp2 bp3
  convert! ((((((((hasDerivAt_id' t).pow 3).const_mul (55440 : ℝ)).add
    (((hasDerivAt_id' t).pow 4).const_mul (-415800 : ℝ))).add
    (((hasDerivAt_id' t).pow 5).const_mul (1164240 : ℝ))).add
    (((hasDerivAt_id' t).pow 6).const_mul (-1552320 : ℝ))).add
    (((hasDerivAt_id' t).pow 7).const_mul (997920 : ℝ))).add
    (((hasDerivAt_id' t).pow 8).const_mul (-249480 : ℝ))) using 1 <;> norm_num <;> ring

private theorem bp_der3 (t : ℝ) : HasDerivAt bp3 (bp4 t) t := by
  unfold bp3 bp4
  convert! ((((((((hasDerivAt_id' t).pow 2).const_mul (166320 : ℝ)).add
    (((hasDerivAt_id' t).pow 3).const_mul (-1663200 : ℝ))).add
    (((hasDerivAt_id' t).pow 4).const_mul (5821200 : ℝ))).add
    (((hasDerivAt_id' t).pow 5).const_mul (-9313920 : ℝ))).add
    (((hasDerivAt_id' t).pow 6).const_mul (6985440 : ℝ))).add
    (((hasDerivAt_id' t).pow 7).const_mul (-1995840 : ℝ))) using 1 <;> norm_num <;> ring

open MeasureTheory Set

private def piece (x h : ℝ) (f : ℝ → ℝ) (w : ℂ) : ℂ :=
  ∫ t : ℝ in (0 : ℝ)..1, (f t : ℂ) * (↑(x + h * t) : ℂ) ^ (w - 1)

private theorem piece_ibp {x h : ℝ} (hx : 0 < x) (hh : 0 < h)
    {f g : ℝ → ℝ} (hd : ∀ t : ℝ, HasDerivAt f (g t) t)
    (hg : Continuous g) (h0 : f 0 = 0) (h1 : f 1 = 0) (w : ℂ) :
    (|w.im| * h) * ‖piece x h f w‖ ≤ ‖piece x h g (w + 1)‖ := by
  let u := fun t : ℝ => (f t : ℂ)
  let u' := fun t : ℝ => (g t : ℂ)
  let v := fun t : ℝ => (↑(x + h * t) : ℂ) ^ w
  let v' := fun t : ℝ => (w * (h : ℂ)) * (↑(x + h * t) : ℂ) ^ (w - 1)
  have hy : ∀ t ∈ Set.uIcc (0 : ℝ) 1, 0 < x + h * t := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact fun t ht => add_pos_of_pos_of_nonneg hx (mul_nonneg hh.le ht.1)
  have hu : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' t) t := by
    intro t _
    exact (hd t).ofReal_comp
  have hv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v (v' t) t := by
    intro t ht
    have hz : (x : ℂ) + (h : ℂ) * (t : ℂ) ∈ Complex.slitPlane := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_add]
      exact Complex.ofReal_mem_slitPlane.mpr (hy t ht)
    have he := ((((hasDerivAt_id' (t : ℂ)).const_mul (h : ℂ)).const_add (x : ℂ)).cpow_const
      (c := w) hz).comp_ofReal
    unfold v v'
    simp only [Complex.ofReal_add, Complex.ofReal_mul]
    convert! he using 1 <;> ring
  have hu' : Continuous u' := Complex.continuous_ofReal.comp hg
  have hv' : ContinuousOn v' (Set.uIcc (0 : ℝ) 1) := by
    intro t ht
    have hc : Continuous (fun t : ℝ => (↑(x + h * t) : ℂ)) := by fun_prop
    exact (continuousAt_const.mul (hc.continuousAt.cpow continuousAt_const
      (Complex.ofReal_mem_slitPlane.mpr (hy t ht)))).continuousWithinAt
  have e := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (hu'.intervalIntegrable _ _) hv'.intervalIntegrable
  have e' : w * (h : ℂ) * piece x h f w = -piece x h g (w + 1) := by
    rw [piece, piece, add_sub_cancel_right, ← intervalIntegral.integral_const_mul]
    convert! e using 1
    · apply intervalIntegral.integral_congr
      intro t _
      unfold u v'
      ring
    · simp [u, u', v, h0, h1]
  calc
    _ ≤ (‖w‖ * h) * ‖piece x h f w‖ := by gcongr; exact Complex.abs_im_le_norm w
    _ = ‖w * (h : ℂ) * piece x h f w‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
    _ = _ := by rw [e', norm_neg]

private theorem four_parts {ε x : ℝ} (hx : 0 < x) (w : ℂ) :
    (|w.im| * width ε x) ^ 4 * ‖Wt ε x w‖ ≤
      width ε x * ‖piece x (width ε x) bp4 (w + 1 + 1 + 1 + 1)‖ := by
  let h := width ε x
  have hh : 0 < h := Real.rpow_pos_of_pos hx _
  have eq : Wt ε x w = (h : ℂ) * piece x h bp0 w := by
    unfold Wt piece
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    dsimp only
    rw [bump_eq ht, show 2772 * (t * (1 - t)) ^ 5 = bp0 t by unfold bp0; ring]
  have e0 := piece_ibp hx hh bp_der0 (by unfold bp1; fun_prop)
    (by norm_num [bp0]) (by norm_num [bp0]) w
  have e1 := piece_ibp hx hh bp_der1 (by unfold bp2; fun_prop)
    (by norm_num [bp1]) (by norm_num [bp1]) (w + 1)
  have e2 := piece_ibp hx hh bp_der2 (by unfold bp3; fun_prop)
    (by norm_num [bp2]) (by norm_num [bp2]) (w + 1 + 1)
  have e3 := piece_ibp hx hh bp_der3 (by unfold bp4; fun_prop)
    (by norm_num [bp3]) (by norm_num [bp3]) (w + 1 + 1 + 1)
  simp only [Complex.add_im, Complex.one_im, add_zero] at e1 e2 e3
  have hnn : 0 ≤ |w.im| * h := by positivity
  rw [eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left e0 hnn).trans e1) hnn).trans e2) hnn).trans e3) hh.le)
  dsimp [h]
  ring

private theorem last_power {ε x : ℝ} (hx : 1 ≤ x) (he : 0 < ε) (he' : ε < 1 / 100)
    (w : ℂ) (ha : 7 / 10 ≤ w.re) (hb : w.re ≤ rightEdge ε)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖(↑(x + width ε x * t) : ℂ) ^ (w + 1 + 1 + 1 + 1 - 1)‖ ≤
      32 * (x ^ (4 : ℕ) * scale ε x) := by
  have hx' : 0 < x := by linarith
  have hh : 0 < width ε x := Real.rpow_pos_of_pos hx' _
  have hy : x ≤ x + width ε x * t := le_add_of_nonneg_right (mul_nonneg hh.le ht.1)
  have hy' : x + width ε x * t ≤ 2 * x := by
    linarith [mul_le_of_le_one_right hh.le ht.2, width_le he.le hx]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (hx'.trans_le hy)]
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re]
  calc
    _ ≤ (2 * x) ^ (4 + (rightEdge ε - 1) : ℝ) :=
      (Real.rpow_le_rpow (hx'.le.trans hy) hy' (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    _ = (2 : ℝ) ^ (4 + (rightEdge ε - 1) : ℝ) * (x ^ (4 : ℕ) * scale ε x) := by
      rw [Real.mul_rpow (by norm_num) hx'.le, Real.rpow_add hx', scale_right hx']
      norm_num
    _ ≤ _ := by
      have h := scale_pos ε x
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (show 4 + (rightEdge ε - 1) ≤ (5 : ℝ) by unfold rightEdge; linarith)).trans
        (by norm_num)

private def decay (ε x K : ℝ) : Prop :=
  ∀ w : ℂ, 7 / 10 ≤ w.re → w.re ≤ rightEdge ε → w.im ≠ 0 →
    ‖Wt ε x w‖ ≤ K * width ε x * scale ε x ^ 17 / |w.im| ^ 4

private theorem kernel_bound :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ ε x : ℝ, 0 < ε → ε < 1 / 100 → 1 ≤ x → decay ε x K := by
  have hc : Continuous bp4 := by unfold bp4; fun_prop
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) hc.continuousOn
  let B := |M| + 1
  have hB : 1 ≤ B := le_add_of_nonneg_left (abs_nonneg _)
  refine ⟨B * 32, by linarith, ?_⟩
  intro ε x he he' hx w ha hb hi
  have hx' : 0 < x := by linarith
  have hh : 0 < width ε x := Real.rpow_pos_of_pos hx' _
  have hL : ‖piece x (width ε x) bp4 (w + 1 + 1 + 1 + 1)‖ ≤
      B * (32 * (x ^ 4 * scale ε x)) := by
    unfold piece
    refine le_trans (line_norm (by norm_num : (0 : ℝ) ≤ 1) _
      (M := B * (32 * (x ^ 4 * scale ε x))) ?_) (by simp)
    intro t ht ht'
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul ((hM t ⟨ht, ht'⟩).trans (by unfold B; linarith [le_abs_self M]))
      (last_power hx he he' w ha hb ⟨ht, ht'⟩) (norm_nonneg _) (by linarith)
  apply (le_div_iff₀ (pow_pos (abs_pos.mpr hi) _)).mpr
  apply le_of_mul_le_mul_right _ (pow_pos hh 4)
  refine le_trans (le_of_eq ?_) ((four_parts (ε := ε) hx' w).trans
    ((mul_le_mul_of_nonneg_left hL hh.le).trans_eq ?_))
  · ring
  · have hv := congrArg (fun y : ℝ => y ^ 4) (scale_width hx' ε)
    rw [← hv]
    ring

private theorem edges {ε x K : ℝ} (hx : 1 ≤ x) (he' : ε < 1 / 100)
    (hK : 1 ≤ K) (hd : decay ε x K) : edgeEst ε x K := by
  constructor
  · intro t
    have hx' : 0 < x := by linarith
    have hh : 0 < width ε x := Real.rpow_pos_of_pos hx' _
    have heq : Real.exp (-(gap (⟨7 / 10,t⟩ : ℂ) * Real.log x)) = x ^ ((7 : ℝ) / 10 - 1) := by
      rw [Real.rpow_def_of_pos hx', gap]
      congr 1
      dsimp
      ring
    refine (Wt_zero_bound hx' (by norm_num : (⟨7 / 10,t⟩ : ℂ).re ≤ 1)).trans ?_
    rw [heq, div_eq_mul_inv]
    exact mul_le_mul (le_mul_of_one_le_left hh.le hK) (scale_left hx he')
      (by positivity) (by positivity)
  · intro σ t ha hb ht
    have hc : 0 < cap ε x := by unfold cap height; positivity
    rw [← ht]
    exact hd ⟨σ,t⟩ ha hb (abs_pos.mp (by rw [ht]; exact hc : 0 < |t|))

private def major (A T : ℝ) : ℝ → ℝ :=
  Set.indicator (Set.Ioi T) (fun t => A * t ^ (-4 : ℝ))

private theorem major_data {A T : ℝ} (ht : 0 < T) :
    Integrable (major A T) ∧ (∫ t : ℝ, major A T t) = A / (3 * T ^ 3) := by
  have hs : (-4 : ℝ) < -1 := by norm_num
  unfold major
  constructor
  · apply (integrable_indicator_iff measurableSet_Ioi).mpr
    exact (integrableOn_Ioi_rpow_of_lt hs ht).const_mul _
  · rw [integral_indicator measurableSet_Ioi, integral_const_mul, integral_Ioi_rpow_of_lt hs ht]
    rw [show (-4 : ℝ) + 1 = -(3 : ℝ) by norm_num, Real.rpow_neg ht.le]
    norm_num
    ring

private theorem major_sum {A T : ℝ} (ha : 0 ≤ A) (ht : 0 < T) (t : ℝ) :
    0 ≤ major A T t + major A T (-t) ∧
      (t ∉ Set.Icc (-T) T → A / |t| ^ 4 ≤ major A T t + major A T (-t)) := by
  have h : ∀ u : ℝ, T < u → major A T u = A / u ^ 4 := by
    intro u hu
    rw [major, Set.indicator_of_mem (Set.mem_Ioi.mpr hu), Real.rpow_neg (ht.trans hu).le]
    norm_num [div_eq_mul_inv]
  have hp : ∀ u, 0 ≤ major A T u := by
    intro u
    by_cases hu : T < u
    · rw [h _ hu]
      positivity
    · rw [major, Set.indicator_of_notMem (show u ∉ Set.Ioi T from hu)]
  refine ⟨add_nonneg (hp _) (hp _), ?_⟩
  intro hne
  rcases lt_or_ge T t with h₁ | h₁
  · rw [abs_of_pos (ht.trans h₁), ← h t h₁]
    exact le_add_of_nonneg_right (hp _)
  · have h₂ : t < -T := lt_of_not_ge fun hx => hne ⟨hx, h₁⟩
    rw [abs_of_neg (by linarith : t < 0), ← h (-t) (by linarith)]
    exact le_add_of_nonneg_left (hp _)

private theorem integrable_decay {A T : ℝ} (ha : 0 ≤ A) (ht : 0 < T)
    {F : ℝ → ℂ} (hc : Continuous F) (hf : ∀ t : ℝ, t ≠ 0 → ‖F t‖ ≤ A / |t| ^ 4) :
    Integrable F := by
  let s := Set.Icc (-T) T
  have h := (major_data (A := A) ht).1
  have hi : Integrable (s.indicator fun t => ‖F t‖) :=
    (integrable_indicator_iff measurableSet_Icc).mpr hc.norm.integrableOn_Icc
  refine (hi.add (h.add h.comp_neg)).mono' hc.aestronglyMeasurable ?_
  filter_upwards with t
  simp only [Pi.add_apply, Function.comp_apply]
  by_cases hmem : t ∈ s
  · rw [Set.indicator_of_mem hmem]
    exact le_add_of_nonneg_right (major_sum ha ht t).1
  · rw [Set.indicator_of_notMem hmem, zero_add]
    exact (hf t (by intro e; apply hmem; rw [e]; exact ⟨by linarith, ht.le⟩)).trans
      ((major_sum ha ht t).2 hmem)

private theorem truncate {A T : ℝ} (ha : 0 ≤ A) (ht : 0 < T)
    {F : ℝ → ℂ} (hi : Integrable F) (hf : ∀ t : ℝ, t ≠ 0 → ‖F t‖ ≤ A / |t| ^ 4) :
    ‖∫ t : ℝ, F t‖ ≤ ‖∫ t in (-T)..T, F t‖ + A / T ^ 3 := by
  let s := Set.Icc (-T) T
  have hs : MeasurableSet s := measurableSet_Icc
  obtain ⟨h, he⟩ := major_data (A := A) ht
  have hb : ‖∫ t : ℝ, (F t - s.indicator F t)‖ ≤
      ∫ t : ℝ, (major A T t + major A T (-t)) := by
    refine norm_integral_le_of_norm_le (h.add h.comp_neg) ?_
    filter_upwards with t
    by_cases hmem : t ∈ s
    · rw [Set.indicator_of_mem hmem, sub_self, norm_zero]
      exact (major_sum ha ht t).1
    · rw [Set.indicator_of_notMem hmem, sub_zero]
      exact (hf t (by intro e; apply hmem; rw [e]; exact ⟨by linarith, ht.le⟩)).trans
        ((major_sum ha ht t).2 hmem)
  have hneg := integral_neg_eq_self (major A T) volume
  rw [integral_sub hi (hi.indicator hs), integral_indicator hs, integral_add h h.comp_neg,
    hneg, he] at hb
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  have hsum := norm_add_le (∫ t in s, F t) ((∫ t, F t) - ∫ t in s, F t)
  rw [add_comm, sub_add_cancel] at hsum
  refine hsum.trans (add_le_add le_rfl (hb.trans ?_))
  field_simp <;> linarith

private def ray (σ t : ℝ) : ℂ := ⟨σ,t⟩

private theorem ray_eq (σ t : ℝ) :
    (σ : ℂ) + (t : ℂ) * Complex.I = ray σ t :=
  Complex.re_add_im (ray σ t)

private theorem ray_cont (σ : ℝ) : Continuous (ray σ) := by
  rw [show ray σ = fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I by
    funext t; exact (ray_eq _ _).symm]
  fun_prop

private def lineWt (ε x t : ℝ) := Wt ε x (ray (rightEdge ε) t)

private theorem line_integrable {ε x K : ℝ} (he : 0 < ε) (hx : 0 < x)
    (hK : 0 < K) (hd : decay ε x K) (hw : Differentiable ℂ (Wt ε x)) :
    Integrable (lineWt ε x) := by
  have hh : 0 < width ε x := Real.rpow_pos_of_pos hx _
  have hp := scale_pos ε x
  apply integrable_decay (A := K * width ε x * scale ε x ^ 17) (by positivity)
    (by norm_num : (0 : ℝ) < 1) (hw.continuous.comp (ray_cont _))
  intro t ht
  exact hd _ (by dsimp [ray, rightEdge]; linarith) le_rfl ht

private def lineValue (ε x : ℝ) (G : ℝ → ℂ) (v : ℂ) : Prop :=
  Integrable (fun t => G t * lineWt ε x t) ∧
  (∫ t, G t * lineWt ε x t) = (2 * (Real.pi : ℂ)) * v

private theorem value_add {ε x : ℝ} {G H : ℝ → ℂ} {v w : ℂ}
    (h₁ : lineValue ε x G v) (h₂ : lineValue ε x H w) :
    lineValue ε x (fun t => G t + H t) (v + w) := by
  unfold lineValue
  simp only [add_mul, mul_add]
  exact ⟨h₁.1.add h₂.1, by rw [integral_add h₁.1 h₂.1, h₁.2, h₂.2]⟩

private theorem value_sub {ε x : ℝ} {G H : ℝ → ℂ} {v w : ℂ}
    (h₁ : lineValue ε x G v) (h₂ : lineValue ε x H w) :
    lineValue ε x (fun t => G t - H t) (v - w) := by
  unfold lineValue
  simp only [sub_mul, mul_sub]
  exact ⟨h₁.1.sub h₂.1, by rw [integral_sub h₁.1 h₂.1, h₁.2, h₂.2]⟩

private theorem value_sum {ε x : ℝ} {n : ℕ} {G : Fin n → ℝ → ℂ} {v : Fin n → ℂ}
    (h : ∀ i, lineValue ε x (G i) (v i)) :
    lineValue ε x (fun t => ∑ i, G i t) (∑ i, v i) := by
  unfold lineValue
  simp only [Finset.sum_mul, Finset.mul_sum]
  have hi := fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => (h i).1
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun i _ => (h i).2

private def poleTerm (ε : ℝ) (u : ℂ) (t : ℝ) := (ray (rightEdge ε) t - u)⁻¹

private theorem pole_est {ε : ℝ} (he : 0 < ε) {u : ℂ} (hu : u.re ≤ 1) (t : ℝ) :
    ‖poleTerm ε u t‖ ≤ (ε / 4)⁻¹ := by
  unfold poleTerm
  rw [norm_inv]
  have h : ε / 4 ≤ (ray (rightEdge ε) t - u).re := by
    simp only [Complex.sub_re, ray, rightEdge]
    linarith
  exact inv_anti₀ (by positivity)
    (h.trans (Complex.re_le_norm _))

private def direct {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q) (ε t : ℝ) :=
  -(deriv (DirichletCharacter.LFunction ξ) (ray (rightEdge ε) t) /
    DirichletCharacter.LFunction ξ (ray (rightEdge ε) t))

open scoped Classical in
private def remLine {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q) (ε : ℝ)
    {n : ℕ} (z : Fin n → ℂ) (t : ℝ) : ℂ :=
  direct ξ ε t - (if ξ = 1 then poleTerm ε 1 t else 0) + ∑ i, poleTerm ε (z i) t

private theorem rem_est {ε M P : ℝ} (he : 0 < ε) (hP : 1 ≤ P) (hM : 0 < M)
    {q : ℕ} [NeZero q] {ξ : DirichletCharacter ℂ q}
    (hdir : ∀ t, ‖direct ξ ε t‖ ≤ M)
    {n : ℕ} {z : Fin n → ℂ} (hn : (n : ℝ) ≤ P ^ 16) (hz : ∀ i, (z i).re ≤ 1)
    (t : ℝ) :
    ‖remLine ξ ε z t‖ ≤ (M + 2 * (ε / 4)⁻¹) * P ^ 16 := by
  classical
  have hp := one_le_pow₀ (n := 16) hP
  have h₁ : ‖if ξ = 1 then poleTerm ε 1 t else 0‖ ≤ (ε / 4)⁻¹ := by
    split
    · exact pole_est he (by simp) t
    · rw [norm_zero]; positivity
  have h₂ : ‖∑ i, poleTerm ε (z i) t‖ ≤ P ^ 16 * (ε / 4)⁻¹ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (fun i _ => pole_est he (hz i) t)).trans ?_)
    simpa using mul_le_mul_of_nonneg_right hn (show 0 ≤ (ε / 4)⁻¹ by positivity)
  unfold remLine
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_sub_le _ _).trans (add_le_add (hdir t) h₁)) h₂).trans
  linarith only [le_mul_of_one_le_right (show 0 ≤ M + (ε / 4)⁻¹ by positivity) hp]

private theorem line_truncate {ε x K D : ℝ} (he : 0 < ε) (he' : ε < 1 / 100)
    (hx : 0 < x) (hy : 4 ≤ height ε x) (hK : 0 < K) (hD : 0 < D)
    (hd : decay ε x K) {C : ℝ} {q : ℕ} [NeZero q] {ξ : DirichletCharacter ℂ q}
    {n : ℕ} {z : Fin n → ℂ} {H : ℂ → ℂ}
    (hex : expansion ξ (height ε x) (volumeBound C (height ε x)) z H)
    (hv : lineValue ε x (remLine ξ ε z) (transformed_pk010 ξ ε x z))
    (hR : ∀ t, ‖remLine ξ ε z t‖ ≤ D * scale ε x ^ 16) :
    ‖transformed_pk010 ξ ε x z‖ ≤ ‖vertical ε x H (rightEdge ε)‖ +
      (D * scale ε x ^ 16) * (K * width ε x * scale ε x ^ 17) / cap ε x ^ 3 := by
  classical
  have hc : 0 < cap ε x := by unfold cap; linarith
  have hp := scale_pos ε x
  have hh : 0 < width ε x := Real.rpow_pos_of_pos hx _
  let F := fun t => remLine ξ ε z t * lineWt ε x t
  have hb : ∀ t, t ≠ 0 → ‖F t‖ ≤
      (D * scale ε x ^ 16) * (K * width ε x * scale ε x ^ 17) / |t| ^ 4 := by
    intro t ht
    unfold F
    rw [mul_div_assoc, norm_mul]
    exact mul_le_mul (hR t) (hd (ray (rightEdge ε) t)
      (by dsimp [ray, rightEdge]; linarith) le_rfl ht) (norm_nonneg _) (by positivity)
  have eq : (∫ t in (-cap ε x)..cap ε x, F t) = vertical ε x H (rightEdge ε) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith : -cap ε x ≤ cap ε x)] at ht
    have hr : 1 < rightEdge ε := by unfold rightEdge; linarith
    have hhi : |t| < height ε x - 1 :=
      (abs_le.mpr ht).trans_lt (by unfold cap; linarith)
    have e := (hex.2.2.2 (ray (rightEdge ε) t)
      (show 3 / 5 < rightEdge ε by linarith)
      (show rightEdge ε < 3 / 2 by unfold rightEdge; linarith) hhi).2.2 hr
    exact congrArg (· * lineWt ε x t) e.symm
  have h := truncate (A := (D * scale ε x ^ 16) * (K * width ε x * scale ε x ^ 17)) (by positivity) hc hv.1 hb
  rw [hv.2, eq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos] at h
  refine le_trans (le_mul_of_one_le_left (norm_nonneg _) ?_) h
  
  norm_num <;> linarith [Real.pi_gt_three]

private def kernel (ε x y : ℝ) : ℂ := (bump ((y - x) / width ε x) : ℂ)

private theorem kernel_cont (ε x : ℝ) : Continuous (kernel ε x) := by
  have he : bump = fun u => 2772 * (max (u * (1 - u)) 0) ^ 5 := by
    funext u
    unfold bump
    split
    · rename_i hu
      rw [max_eq_left (mul_nonneg hu.1.le (sub_nonneg.mpr hu.2.le))]
    · rename_i hu
      have h : u * (1 - u) ≤ 0 := by
        by_cases hl : 0 < u
        · exact mul_nonpos_of_nonneg_of_nonpos hl.le
            (sub_nonpos.mpr (le_of_not_gt fun h => hu ⟨hl, h⟩))
        · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hl) (by linarith)
      norm_num [max_eq_right h]
  unfold kernel
  rw [he]
  fun_prop

private theorem kernel_zero {ε x : ℝ} (hx : 0 < x) {y : ℝ}
    (hy : y ∉ Set.Ioc x (x + width ε x)) : kernel ε x y = 0 := by
  have hh : 0 < width ε x := Real.rpow_pos_of_pos hx _
  unfold kernel bump
  rw [if_neg, Complex.ofReal_zero]
  exact fun h => hy ⟨sub_pos.mp ((div_pos_iff_of_pos_right hh).mp h.1),
    by linarith [(div_lt_one hh).mp h.2]⟩

private theorem kernel_support {ε x : ℝ} (hx : 0 < x) (s : ℂ) :
    Function.support (fun y : ℝ => (y : ℂ) ^ (s - 1) • kernel ε x y) ⊆
      Set.Ioc x (x + width ε x) := by
  intro y hy
  by_contra hn
  apply hy
  simp [kernel_zero (ε := ε) hx hn]

private theorem kernel_conv {ε x : ℝ} (hx : 0 < x) (s : ℂ) :
    MellinConvergent (kernel ε x) s := by
  have hc : ContinuousOn (fun y : ℝ => (y : ℂ) ^ (s - 1) • kernel ε x y)
      (Set.Icc x (x + width ε x)) := by
    intro y hy
    have hs := Complex.ofReal_mem_slitPlane.mpr (hx.trans_le hy.1)
    exact ((Complex.continuous_ofReal.continuousAt.cpow continuousAt_const hs).smul
      (kernel_cont ε x).continuousAt).continuousWithinAt
  have hi := (hc.integrableOn_Icc (μ := volume)).mono_set Set.Ioc_subset_Icc_self
  exact ((integrableOn_iff_integrable_of_support_subset
    (kernel_support hx s)).mp hi).integrableOn

private theorem kernel_differentiable {ε x : ℝ} (hx : 0 < x) :
    Differentiable ℂ (mellin (kernel ε x)) := by
  intro s
  have hloc := (kernel_cont ε x).locallyIntegrable (μ := volume)
  have htop : ∀ a : ℝ, Asymptotics.IsBigO atTop (kernel ε x) (fun t : ℝ => t ^ a) := by
    intro a
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [eventually_gt_atTop (x + width ε x)] with t ht
    rw [kernel_zero hx (fun h => (not_le_of_gt ht) h.2), norm_zero]
    positivity
  have hbot : ∀ a : ℝ, Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (kernel ε x) (fun t : ℝ => t ^ a) := by
    intro a
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx)] with t ht
    have ht' : t < x := ht
    rw [kernel_zero hx (fun h => (not_lt_of_ge ht'.le) h.1), norm_zero]
    positivity
  exact mellin_differentiableAt_of_isBigO_rpow (a := s.re + 1) (b := s.re - 1)
    (hloc.locallyIntegrableOn _) (htop _) (by linarith) (hbot _) (by linarith)

private theorem kernel_eq_interval {ε x a : ℝ} (hx : 0 < x) (ha : a ≤ x) (s : ℂ) :
    (∫ y in Set.Ioi a, (y : ℂ) ^ (s - 1) * kernel ε x y) =
      ∫ y in x..(x + width ε x), (y : ℂ) ^ (s - 1) * kernel ε x y := by
  have hh : 0 < width ε x := Real.rpow_pos_of_pos hx _
  have hs : Function.support (fun y : ℝ => (y : ℂ) ^ (s - 1) * kernel ε x y) ⊆
      Set.Ioc x (x + width ε x) := kernel_support hx s
  rw [intervalIntegral.integral_of_le (by linarith),
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi a)
      (fun y hy => not_not.mp fun h => hy (ha.trans_lt (hs h).1)),
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc x (x + width ε x))
      (fun y hy => not_not.mp fun h => hy (hs h))]

private theorem kernel_mellin {ε x : ℝ} (hx : 0 < x) :
    mellin (kernel ε x) = Wt ε x := by
  have hh : 0 < width ε x := Real.rpow_pos_of_pos hx _
  funext s
  unfold mellin
  simp only [smul_eq_mul]
  rw [kernel_eq_interval hx hx.le]
  let F := fun y : ℝ => (y : ℂ) ^ (s - 1) * kernel ε x y
  calc
    _ = ∫ y in (0 : ℝ)..width ε x, F (x + y) := by
      rw [intervalIntegral.integral_comp_add_left, add_zero]
    _ = (width ε x : ℂ) * ∫ t : ℝ in (0 : ℝ)..1, F (x + width ε x * t) := by
      have he := intervalIntegral.integral_comp_mul_left
        (fun y => F (x + y)) hh.ne' (a := 0) (b := 1)
      simp only [mul_zero, mul_one] at he
      rw [he, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀
        (Complex.ofReal_ne_zero.mpr hh.ne'), one_mul]
    _ = _ := by
      unfold Wt
      congr 1
      apply intervalIntegral.integral_congr
      intro t _
      simp only [F, kernel, add_sub_cancel_left, mul_div_cancel_left₀ _ hh.ne']
      exact mul_comm _ _

private theorem Wt_diff {ε x : ℝ} (hx : 0 < x) : Differentiable ℂ (Wt ε x) := by
  rw [← kernel_mellin hx]
  exact kernel_differentiable hx

private theorem inverse_kernel {ε x : ℝ} (hx : 0 < x) (hi : Integrable (lineWt ε x))
    {y : ℝ} (hy : 0 < y) :
    (∫ t : ℝ, (y : ℂ) ^ (-ray (rightEdge ε) t) * lineWt ε x t) =
      2 * (Real.pi : ℂ) * kernel ε x y := by
  have hm : Integrable (fun t : ℝ =>
      mellin (kernel ε x) ((rightEdge ε : ℂ) + (t : ℂ) * Complex.I)) := by
    simp_rw [kernel_mellin hx, ray_eq]
    exact hi
  have h := mellinInv_mellin_eq (rightEdge ε) (kernel ε x) hy (kernel_conv hx (rightEdge ε : ℂ)) hm
    (kernel_cont ε x).continuousAt
  unfold mellinInv at h
  simp only [kernel_mellin hx, ray_eq, smul_eq_mul, Complex.real_smul, one_div,
    Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat] at h
  have hp : 2 * (Real.pi : ℂ) ≠ 0 := mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  rw [← h, ← mul_assoc, mul_inv_cancel₀ hp, one_mul] <;> rfl

private theorem pow_ray {y : ℝ} (hy : 0 < y) (σ t : ℝ) :
    ‖(y : ℂ) ^ (-ray σ t)‖ = y ^ (-σ) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hy, Complex.neg_re]
  rfl

private theorem ray_meas (σ : ℝ) (y : ℝ) :
    Measurable (fun t => (y : ℂ) ^ (-ray σ t)) := by
  have hc := (ray_cont σ).measurable
  fun_prop

private theorem inv_integrable {ε x : ℝ} (hi : Integrable (lineWt ε x))
    {y : ℝ} (hy : 0 < y) :
    Integrable (fun t : ℝ => (y : ℂ) ^ (-ray (rightEdge ε) t) * lineWt ε x t) := by
  refine (hi.norm.const_mul (y ^ (-rightEdge ε))).mono'
    ((ray_meas _ _).aestronglyMeasurable.mul hi.1) ?_
  filter_upwards with t
  change ‖_ * _‖ ≤ _ * _
  rw [norm_mul, pow_ray hy]

private theorem reciprocal_value {ε x : ℝ} (he : 0 < ε) (hx : 1 ≤ x)
    (hi : Integrable (lineWt ε x)) {u : ℂ} (hu : u.re ≤ 1) :
    lineValue ε x (poleTerm ε u) (Wt ε x u) := by
  let σ := rightEdge ε
  let v := fun t => u - 1 - ray σ t
  let r := u.re - 1 - σ
  have hr : r < -1 := by unfold r σ rightEdge; linarith
  have hv : ∀ t, (v t).re = r := by intro t; simp [v, r, ray]
  have hx' : 0 < x := by linarith
  have hw := (Wt_diff (ε := ε) hx').continuous.comp (ray_cont σ)
  let F := fun (t y : ℝ) => (y : ℂ) ^ v t * lineWt ε x t
  have hi₁ : ∀ t, IntegrableOn (F t) (Set.Ioi 1) :=
    fun t => (integrableOn_Ioi_cpow_of_lt ((hv t).trans_lt hr)
      (by norm_num : (0 : ℝ) < 1)).mul_const _
  have he₁ : ∀ t, (∫ y in Set.Ioi (1 : ℝ), F t y) =
      poleTerm ε u t * lineWt ε x t := by
    intro t
    unfold F
    rw [integral_mul_const, integral_Ioi_cpow_of_lt ((hv t).trans_lt hr) (by norm_num)]
    rw [show v t + 1 = -(ray σ t - u) by unfold v; ring]
    rw [Complex.ofReal_one, Complex.one_cpow, div_eq_mul_inv, inv_neg, neg_mul_neg, one_mul] <;> rfl
  have hm : Measurable (Function.uncurry F) := by
    have h1 : Measurable (lineWt ε x) := hw.measurable
    have h2 : Measurable (ray σ) := (ray_cont _).measurable
    unfold Function.uncurry F v
    fun_prop
  have hprod : Integrable (Function.uncurry F)
      (volume.prod (volume.restrict (Set.Ioi (1 : ℝ)))) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall hi₁, ?_⟩
    refine (hi.norm.const_mul (∫ y in Set.Ioi (1 : ℝ), y ^ r)).congr ?_
    filter_upwards with t
    change (∫ y in Set.Ioi (1 : ℝ), y ^ r) * ‖lineWt ε x t‖ =
      ∫ y in Set.Ioi (1 : ℝ), ‖F t y‖
    rw [← integral_mul_const]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    have hy' : 0 < y := lt_trans zero_lt_one hy
    dsimp only [F]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy', hv]
  constructor
  · simp_rw [← he₁]
    exact hprod.integral_prod_left
  · simp_rw [← he₁]
    rw [integral_integral_swap hprod]
    calc
      _ = ∫ y in Set.Ioi (1 : ℝ), (2 * (Real.pi : ℂ)) *
          ((y : ℂ) ^ (u - 1) * kernel ε x y) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro y hy
        have hy' : 0 < y := lt_trans zero_lt_one hy
        have eq : ∀ t, F t y = (y : ℂ) ^ (u - 1) *
            ((y : ℂ) ^ (-ray σ t) * lineWt ε x t) := by
          intro t
          dsimp only [F, v]
          rw [sub_eq_add_neg _ (ray σ t), Complex.cpow_add _ _
            (Complex.ofReal_ne_zero.mpr hy'.ne'), mul_assoc]
        simp_rw [eq]
        rw [integral_const_mul, inverse_kernel hx' hi hy']
        ring
      _ = _ := by
        rw [integral_const_mul, kernel_eq_interval hx' hx]
        conv_rhs => rw [← kernel_mellin hx']
        simp only [mellin, smul_eq_mul, kernel_eq_interval hx' hx'.le]

private def coeff_pk010 {q : ℕ} (ξ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  ξ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)

private def termWt {q : ℕ} (ξ : DirichletCharacter ℂ q) (ε : ℝ) (n : ℕ) (t : ℝ) :=
  coeff_pk010 ξ n * ((n : ℂ) ^ (-ray (rightEdge ε) t))

private def absWt {q : ℕ} (ξ : DirichletCharacter ℂ q) (ε : ℝ) (n : ℕ) :=
  ‖coeff_pk010 ξ n‖ * (n : ℝ) ^ (-rightEdge ε)

private theorem wt_norm {q : ℕ} (ξ : DirichletCharacter ℂ q) (ε : ℝ) (n : ℕ) (t : ℝ) :
    ‖termWt ξ ε n t‖ = absWt ξ ε n := by
  by_cases hn : n = 0
  · simp [termWt, hn, absWt, coeff_pk010]
  rw [termWt, norm_mul, absWt, ← Complex.ofReal_natCast, pow_ray (by positivity)]

private theorem term_eq {q : ℕ} (ξ : DirichletCharacter ℂ q) (ε : ℝ) (n : ℕ) (t : ℝ) :
    LSeries.term (coeff_pk010 ξ) (ray (rightEdge ε) t) n = termWt ξ ε n t := by
  by_cases hn : n = 0
  · simp [LSeries.term, hn, termWt, coeff_pk010]
  simp [LSeries.term, hn, termWt, Complex.cpow_neg, div_eq_mul_inv]

private theorem direct_series {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q)
    {ε : ℝ} (he : 0 < ε) (t : ℝ) :
    HasSum (fun n => termWt ξ ε n t) (direct ξ ε t) := by
  have hr : 1 < (ray (rightEdge ε) t).re := by dsimp [ray, rightEdge]; linarith
  have h₁ : LSeriesSummable (coeff_pk010 ξ) (ray (rightEdge ε) t) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt ξ hr
  have h₂ : LSeries (coeff_pk010 ξ) (ray (rightEdge ε) t) = direct ξ ε t := by
    unfold direct
    rw [DirichletCharacter.LFunction_eq_LSeries ξ hr,
      DirichletCharacter.deriv_LFunction_eq_deriv_LSeries ξ hr, ← neg_div]
    exact DirichletCharacter.LSeries_twist_vonMangoldt_eq ξ hr
  rw [← h₂]
  simp_rw [← term_eq]
  exact Summable.hasSum h₁

private theorem abs_sum {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q) {ε : ℝ}
    (he : 0 < ε) : Summable (absWt ξ ε) := by
  have hn := (direct_series ξ he 0).summable.norm
  simpa only [wt_norm] using hn

private theorem direct_uniform (q : ℕ) [NeZero q] {ε : ℝ} (he : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ ξ : DirichletCharacter ℂ q, ∀ t, ‖direct ξ ε t‖ ≤ M := by
  classical
  let S := fun ξ : DirichletCharacter ℂ q => ∑' n, absWt ξ ε n
  obtain ⟨χ, _, hχ⟩ := Finset.exists_max_image Finset.univ S Finset.univ_nonempty
  refine ⟨|S χ| + 1, by positivity, ?_⟩
  intro ξ t
  have hs := direct_series ξ he t
  rw [← hs.tsum_eq]
  apply (norm_tsum_le_tsum_norm hs.summable.norm).trans
  simp only [wt_norm]
  exact (hχ ξ (Finset.mem_univ ξ)).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

private theorem direct_value {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q)
    {ε x : ℝ} (he : 0 < ε) (hx : 0 < x) (hi : Integrable (lineWt ε x)) :
    lineValue ε x (direct ξ ε) (twist ξ ε x) := by
  let F := fun (n : ℕ) (t : ℝ) => termWt ξ ε n t * lineWt ε x t
  have hi₁ : ∀ n, Integrable (F n) := by
    intro n
    by_cases hn : n = 0
    · simp [F, termWt, coeff_pk010, hn]
    · have hpos : 0 < (n : ℝ) := by positivity
      simpa only [F, termWt, Complex.ofReal_natCast, mul_assoc] using
        (inv_integrable hi hpos).const_mul (coeff_pk010 ξ n)
  have hsum : Summable (fun n => ∫ t, ‖F n t‖) := by
    simp only [F, norm_mul, wt_norm, integral_const_mul]
    exact (abs_sum ξ he).mul_right _
  have heq : ∀ t : ℝ, direct ξ ε t * lineWt ε x t = ∑' n, F n t :=
    fun t => ((direct_series ξ he t).mul_right (lineWt ε x t)).tsum_eq.symm
  have heval : ∀ n, (∫ t, F n t) =
      (2 * (Real.pi : ℂ)) * (coeff_pk010 ξ n * kernel ε x (n : ℝ)) := by
    intro n
    by_cases hn : n = 0
    · simp [F, hn, termWt, coeff_pk010]
    have hn' : 0 < (n : ℝ) := by positivity
    have h := inverse_kernel hx hi hn'
    rw [Complex.ofReal_natCast] at h
    simp only [F, termWt, mul_assoc]
    rw [integral_const_mul, h]
    ring
  unfold lineValue
  constructor
  · obtain ⟨M, _, hM⟩ := direct_uniform q he
    have hm : Measurable (direct ξ ε) := by
      have he' : direct ξ ε = fun t => ∑' n, termWt ξ ε n t :=
        funext fun t => (direct_series ξ he t).tsum_eq.symm
      rw [he']
      have hmeas : ∀ n, Measurable (termWt ξ ε n) := by
        intro n
        have hc := (ray_cont (rightEdge ε)).measurable
        unfold termWt
        fun_prop
      exact Measurable.tsum hmeas
    refine (hi.norm.const_mul M).mono' (hm.aestronglyMeasurable.mul hi.1) ?_
    filter_upwards with t
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM ξ t) (norm_nonneg _)
  · simp_rw [heq]
    rw [← integral_tsum_of_summable_integral_norm hi₁ hsum]
    simp_rw [heval]
    rw [tsum_eq_sum (s := Finset.range (⌊x + width ε x⌋₊ + 1)) ?_]
    · rw [twist, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      simp only [wt, coeff_pk010, kernel, Complex.ofReal_mul, mul_assoc]
    · intro n hn
      have hn' : ⌊x + width ε x⌋₊ + 1 ≤ n := le_of_not_gt (mt Finset.mem_range.mpr hn)
      have hx' : x + width ε x < (n : ℝ) := by
        refine (Nat.lt_floor_add_one _).trans_le ?_
        exact_mod_cast hn'
      have hz : kernel ε x (n : ℝ) = 0 :=
        kernel_zero hx (fun h => (not_le_of_gt hx') h.2)
      rw [hz, mul_zero, mul_zero]

private theorem prove_truncated (q : ℕ) [NeZero q] : truncatedFormula q := by
  classical
  intro ε C he he' hC
  obtain ⟨K, hk, hdecay⟩ := kernel_bound
  obtain ⟨M, hm, hdir⟩ := direct_uniform q he
  have hK : 0 < K := by linarith
  have hD : 0 < M + 2 * (ε / 4)⁻¹ := by positivity
  refine ⟨K, M + 2 * (ε / 4)⁻¹, hK, hD, ?_⟩
  filter_upwards [scale_volume he hC, scale_big he, Filter.eventually_ge_atTop (1 : ℝ)]
    with x hv hp hx
  have hx' : 0 < x := by linarith
  have hP : 1 ≤ scale ε x := by linarith [hp.1]
  have hd := hdecay ε x he he' hx
  have hw := Wt_diff (ε := ε) hx'
  refine ⟨hw, edges hx he' hk hd, ?_⟩
  intro ξ n z H hex
  have hz : ∀ i, (z i).re ≤ 1 := fun i => (order_re (hex.2.2.1 i).1).le
  have hi := line_integrable he hx' hK hd hw
  have h₁ : lineValue ε x (fun t => if ξ = 1 then poleTerm ε 1 t else 0)
      (residueMain ξ ε x) := by
    by_cases hξ : ξ = 1
    · simp only [residueMain, if_pos hξ]
      rw [← Wt_one ε x]
      exact reciprocal_value he hx hi (by simp)
    · simp [residueMain, hξ, lineValue]
  have h₂ := value_sum (G := fun i => poleTerm ε (z i)) (v := fun i => Wt ε x (z i))
    (fun i => reciprocal_value he hx hi (hz i))
  exact line_truncate he he' hx' hp.2 hK hD hd hex
    (value_add (value_sub (direct_value ξ he hx' hi) h₁) h₂)
    (rem_est he hP hm (hdir ξ) (hex.1.trans hv) hz)

end

theorem weightedBound (q : ℕ) [NeZero q] (hl : localLaw q) : explicitBound q := by
  apply weighted_of_truncated hl
  exact prove_truncated q

private theorem telescoping (n : ℕ) :
    (∑ i : Fin n, (((i.val : ℝ) + 1)⁻¹ - ((i.val : ℝ) + 2)⁻¹)) =
      1 - ((n : ℝ) + 1)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_succ]
    ring

private theorem rankBound (a g L D A C K : ℝ) (ha : 0 ≤ a)
    (hrank : a + 1 ≤ C * Real.exp (A * D))
    (hexp : K + 2 * A * D ≤ g * L) :
    Real.exp (-(g * L)) ≤
      2 * C ^ 2 / Real.exp K * ((a + 1)⁻¹ - (a + 2)⁻¹) := by
  have hprod : (a + 1) * (a + 2) ≤ 2 * (C * Real.exp (A * D)) ^ 2 := by
    calc
      _ ≤ 2 * (a + 1) ^ 2 := by nlinarith
      _ ≤ _ := by gcongr
  have hdiff : (a + 1)⁻¹ - (a + 2)⁻¹ = ((a + 1) * (a + 2))⁻¹ := by
    field_simp
    ring
  rw [hdiff, ← div_eq_mul_inv, le_div_iff₀ (by positivity), le_div_iff₀ (Real.exp_pos K)]
  calc
    _ ≤ Real.exp (-(g * L)) * (2 * (C * Real.exp (A * D)) ^ 2) * Real.exp K := by
      gcongr
    _ = 2 * C ^ 2 * Real.exp (-(g * L) + (A * D + A * D) + K) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_add]
      ring
    _ ≤ 2 * C ^ 2 :=
      mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith))

private theorem smallSum {n : ℕ} (z : Fin n → ℂ) (x ε c A C K : ℝ)
    (hc : 0 < c) (hK : 0 < K) (hεpos : 0 < 3 * ε)
    (hε : (K / c + 2 * A) * (3 * ε) ≤ 1)
    (hregion : ∀ i, c ≤ gap (z i) * Real.log (height ε x))
    (hrank : ∀ i, (i.val : ℝ) + 1 ≤ C * Real.exp (A * (gap (z i) * Real.log (height ε x)))) :
    (∑ i, Real.exp (-(gap (z i) * Real.log x))) ≤ 2 * C ^ 2 / Real.exp K := by
  calc
    _ ≤ ∑ i : Fin n, 2 * C ^ 2 / Real.exp K *
        (((i.val : ℝ) + 1)⁻¹ - ((i.val : ℝ) + 2)⁻¹) := by
      refine Finset.sum_le_sum fun i _ => ?_
      apply rankBound _ _ _ _ _ _ _ (by positivity) (hrank i)
      have h₁ := hregion i
      have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ K / c by positivity)
      rw [div_mul_cancel₀ K hc.ne'] at h₂
      have h₃ : 0 ≤ gap (z i) * Real.log x := by
        by_contra! hn
        rw [height, Real.log_exp, show gap (z i) * (3 * ε * Real.log x) =
          3 * ε * (gap (z i) * Real.log x) by ring] at h₁
        exact (not_lt_of_ge (hc.le.trans h₁)) (mul_neg_of_pos_of_neg hεpos hn)
      have h₄ := mul_le_mul_of_nonneg_right hε h₃
      rw [height, Real.log_exp] at h₂ ⊢
      linarith only [h₂, h₄]
    _ = 2 * C ^ 2 / Real.exp K * (1 - ((n : ℝ) + 1)⁻¹) := by
      rw [← Finset.mul_sum, telescoping]
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

private theorem primeOfMass (q b : ℕ) (ε x : ℝ) (h : 0 < primeMass q b ε x) :
    ∃ p : ℕ, p.Prime ∧ p ≡ b [MOD q] ∧ x < (p : ℝ) ∧ (p : ℝ) < x + width ε x := by
  by_contra hn
  apply h.ne'
  unfold primeMass
  apply Finset.sum_eq_zero
  intro p _
  exact if_neg (fun hp => hn ⟨p, hp⟩)

theorem chooseExponent (q : ℕ) [NeZero q] (hr : region q) (hd : density q)
    (hw : explicitBound q) : shortAP q := by
  obtain ⟨c, hc, hregion⟩ := hr
  obtain ⟨A, C, δ, Y₀, hA, hC, hδ, hδ', hrank⟩ := hd
  have hb : 0 < budget q := by unfold budget; positivity
  let K := 2 * C ^ 2 / budget q
  have hK : 0 < K := by unfold K; positivity
  have hsmall : 2 * C ^ 2 / Real.exp K < budget q := by
    rw [div_lt_iff₀ (Real.exp_pos K), mul_comm (budget q), ← div_lt_iff₀ hb]
    change K < Real.exp K
    linarith [Real.add_one_le_exp K]
  let D := K / c + 2 * A
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨ε, hε, hε'⟩ := exists_between
    (show (0 : ℝ) < min (min (1 / 100) (δ / 4)) (1 / (3 * D)) by
      exact lt_min (lt_min (by norm_num) (by positivity)) (by positivity))
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hε'
  obtain ⟨h₃, h₄⟩ := lt_min_iff.mp h₁
  have h₅ : D * (3 * ε) ≤ 1 := by
    linarith only [(lt_div_iff₀ (by positivity : 0 < 3 * D)).mp h₂]
  obtain ⟨X, hX⟩ := hw δ ε hδ hδ' hε h₃ h₄
  have ht : Filter.Tendsto (height ε) Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp
      (Real.tendsto_log_atTop.const_mul_atTop (show 0 < 3 * ε by positivity))
  obtain ⟨Z, hZ⟩ := Filter.eventually_atTop.1
    (ht.eventually (Filter.eventually_ge_atTop (max 3 Y₀)))
  refine ⟨ε, max (max 2 X) Z, hε, by linarith only [h₃], ?_, ?_⟩
  · exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) ((le_max_left _ _).trans (le_max_left _ _))
  intro x hx b hcop
  obtain ⟨hx', hz⟩ := max_le_iff.mp hx
  obtain ⟨hx₂, hxx⟩ := max_le_iff.mp hx'
  obtain ⟨hy₃, hy₀⟩ := max_le_iff.mp (hZ x hz)
  obtain ⟨ξ, n, z, hlist, hbound⟩ := hX x hxx b hcop
  have hzreg : ∀ i, c ≤ gap (z i) * Real.log (height ε x) := by
    intro i
    obtain ⟨ho, hre, him, _⟩ := hlist.2.2 i
    exact hregion ξ _ hy₃ _ ho hre him
  have hsum := smallSum z x ε c A C K hc hK (by positivity) h₅ hzreg (hrank _ hy₀ ξ n z hlist)
  have hwpos : 0 < width ε x := Real.rpow_pos_of_pos (by linarith only [hx₂]) _
  apply primeOfMass
  exact lt_of_lt_of_le (mul_pos hwpos (sub_pos.mpr (hsum.trans_lt hsmall))) hbound

theorem reduceAP (h : ∀ (q : ℕ) [NeZero q], shortAP q) : type_of% @OMA.S_mo_273100.main := by
  intro d m a hd hm hdm ham χ _ _ _
  letI : NeZero (d * m) := ⟨(Nat.mul_pos hd hm).ne'⟩
  obtain ⟨b, hbd, hbm⟩ := Nat.chineseRemainder hdm 1 a
  have transfer {u v N : ℕ} (he : u ≡ v [MOD N]) (hv : Nat.Coprime v N) :
      Nat.Coprime u N := by
    have hg : Nat.gcd u N = Nat.gcd v N := by
      rw [Nat.gcd_comm u N, Nat.gcd_comm v N, Nat.gcd_rec N u, Nat.gcd_rec N v,
        show u % N = v % N from he]
    exact hg.trans hv
  have h₁ : Nat.Coprime b d := transfer hbd (Nat.coprime_one_left _)
  have h₂ : Nat.Coprime b m := transfer hbm ham
  obtain ⟨ε, X, hε, _, _, hall⟩ := h (d * m)
  refine ⟨ε, X, hε, ?_⟩
  intro x hx
  obtain ⟨p, hp, hpb, hx₁, hx₂⟩ := hall x hx b (h₁.mul_right h₂)
  have hpd : p ≡ 1 [MOD d] := (hpb.of_dvd (dvd_mul_right d m)).trans hbd
  have hpm : p ≡ a [MOD m] := (hpb.of_dvd (dvd_mul_left m d)).trans hbm
  refine ⟨p, hp, hpm, hx₁, hx₂, ?_⟩
  have hcast : (p : ZMod d) = (↑(1 : ℕ) : ZMod d) := by
    rw [ZMod.natCast_eq_natCast_iff]
    exact hpd
  rw [hcast, Nat.cast_one, map_one]

theorem main_proof : type_of% @OMA.S_mo_273100.main := by
  apply reduceAP
  intro q hq
  obtain ⟨hl, hr⟩ := localAndRegion q
  obtain ⟨hm, hp⟩ := meanAndPower q
  exact chooseExponent q hr (countNear q hl hr hm hp) (weightedBound q hl)

end

end OMA.S_mo_273100
theorem OMA.solution : type_of% @OMA.S_mo_273100.main := OMA.S_mo_273100.main_proof
