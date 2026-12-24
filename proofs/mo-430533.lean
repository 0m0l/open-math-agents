import OMAStatements.S_mo_430533
import Mathlib

/-!
Proof of `OMA.S_mo_430533.main`.

Outline. Let `omega` be a non-zero multiplicative linear functional on `l^1(G)`.
1. `l^1(G)` is closed under convolution with `||a * b||_1 <= ||a||_1 ||b||_1` (`young1`).
2. Automatic continuity (`char_bound`): `|omega(a)| <= ||a||_1`. Otherwise rescale to `omega(a) = 1`,
   `||a||_1 < 1`, take the fixed point `b = a + a * b` of a contraction of `l^1(G)` and apply `omega`.
3. `chi(g) = omega(delta_g)` is multiplicative with `|chi(g)| = 1`, and `omega(x) = sum_h x(h) chi(h)`.
4. Test vectors (`test_vec`): for finite `S, F` and `y = chi(g^{-1}) 1_F(g)`, the value of `x * y`
   at each `g` with `S^{-1} g` inside `F` has modulus at least `|omega(x)|` minus the `l^1` tail of
   `x` outside `S`, while `||y||_p^p = |F|`.
5. With `F = B S (n+1)` and the points `g` in `B S n`, where `B S n` is the set of products of
   inverses of elements of `S` with exponents at most `n`, an operator bound `C < |omega(x)|` would
   give `|B S (n+1)| >= rho |B S n|` with `rho > 1` for all `n`, against `|B S n| <= (n+1)^|S|`.
-/

namespace MO430533

open OMA.S_mo_430533
open scoped ENNReal

variable {G : Type*} [CommGroup G]

lemma summable_norm_one (a : lp (fun _ : G => ℂ) 1) : Summable (fun g => ‖a g‖) := by
  have h := (lp.memℓp a).summable (by simp)
  simpa using h

lemma norm_one_eq (a : lp (fun _ : G => ℂ) 1) : ‖a‖ = ∑' g, ‖a g‖ := by
  have h := lp.norm_eq_tsum_rpow (p := 1) (by simp) a
  simpa using h

lemma mem_one (f : G → ℂ) (hf : Summable fun g => ‖f g‖) : Memℓp f 1 := by
  apply memℓp_gen
  simpa using hf

lemma young_aux (a b : G → ℂ) (ha : Summable fun g => ‖a g‖) (hb : Summable fun g => ‖b g‖) :
    Summable (fun q : G × G => ‖a q.2‖ * ‖b (q.2⁻¹ * q.1)‖) ∧
      ∑' q : G × G, ‖a q.2‖ * ‖b (q.2⁻¹ * q.1)‖ = (∑' g, ‖a g‖) * (∑' g, ‖b g‖) := by
  let e : G × G ≃ G × G :=
    ⟨fun q => (q.2, q.2⁻¹ * q.1), fun q => (q.1 * q.2, q.1), fun q => by simp, fun q => by simp⟩
  have h0 : Summable (fun q : G × G => ‖a q.1‖ * ‖b q.2‖) :=
    ha.mul_of_nonneg hb (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have h1 : Summable ((fun q : G × G => ‖a q.1‖ * ‖b q.2‖) ∘ e) := (e.summable_iff).mpr h0
  refine ⟨h1, ?_⟩
  have h2 : ∑' q : G × G, ‖a q.2‖ * ‖b (q.2⁻¹ * q.1)‖ = ∑' q : G × G, ‖a q.1‖ * ‖b q.2‖ :=
    e.tsum_eq (fun q : G × G => ‖a q.1‖ * ‖b q.2‖)
  rw [h2]
  exact (ha.tsum_mul_tsum hb h0).symm

lemma conv_term_summable (a b : G → ℂ) (ha : Summable fun g => ‖a g‖)
    (hb : Summable fun g => ‖b g‖) (g : G) : Summable (fun h => a h * b (h⁻¹ * g)) := by
  have h := (young_aux a b ha hb).1.prod_factor g
  refine Summable.of_norm ?_
  simpa [norm_mul] using h

lemma young1 (a b : G → ℂ) (ha : Summable fun g => ‖a g‖) (hb : Summable fun g => ‖b g‖) :
    Summable (fun g => ‖conv a b g‖) ∧
      ∑' g, ‖conv a b g‖ ≤ (∑' g, ‖a g‖) * (∑' g, ‖b g‖) := by
  obtain ⟨h1, h2⟩ := young_aux a b ha hb
  have h3 : Summable (fun g => ∑' h, ‖a h‖ * ‖b (h⁻¹ * g)‖) := h1.prod
  have hle : ∀ g, ‖conv a b g‖ ≤ ∑' h, ‖a h‖ * ‖b (h⁻¹ * g)‖ := by
    intro g
    have hs := h1.prod_factor g
    have hs' : Summable (fun h => ‖a h * b (h⁻¹ * g)‖) := by simpa [norm_mul] using hs
    refine (norm_tsum_le_tsum_norm hs').trans_eq ?_
    simp [norm_mul]
  have hsum : Summable (fun g => ‖conv a b g‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle h3
  refine ⟨hsum, ?_⟩
  calc ∑' g, ‖conv a b g‖ ≤ ∑' g, ∑' h, ‖a h‖ * ‖b (h⁻¹ * g)‖ := hsum.tsum_le_tsum hle h3
    _ = ∑' q : G × G, ‖a q.2‖ * ‖b (q.2⁻¹ * q.1)‖ := (h1.tsum_prod).symm
    _ = _ := h2

/-- Convolution as an operation on `l^1(G)`. -/
noncomputable def convL (a b : lp (fun _ : G => ℂ) 1) : lp (fun _ : G => ℂ) 1 :=
  ⟨conv (fun h => a h) (fun h => b h),
    mem_one _ (young1 _ _ (summable_norm_one a) (summable_norm_one b)).1⟩

lemma convL_apply (a b : lp (fun _ : G => ℂ) 1) (g : G) :
    convL a b g = conv (fun h => a h) (fun h => b h) g := rfl

lemma norm_convL_le (a b : lp (fun _ : G => ℂ) 1) : ‖convL a b‖ ≤ ‖a‖ * ‖b‖ := by
  rw [norm_one_eq, norm_one_eq a, norm_one_eq b]
  exact (young1 _ _ (summable_norm_one a) (summable_norm_one b)).2

lemma convL_sub (a b c : lp (fun _ : G => ℂ) 1) : convL a b - convL a c = convL a (b - c) := by
  apply lp.ext
  funext g
  rw [lp.coeFn_sub, Pi.sub_apply, convL_apply, convL_apply, convL_apply]
  unfold conv
  rw [← (conv_term_summable _ _ (summable_norm_one a) (summable_norm_one b) g).tsum_sub
    (conv_term_summable _ _ (summable_norm_one a) (summable_norm_one c) g)]
  congr 1
  funext h
  simp only [lp.coeFn_sub, Pi.sub_apply, mul_sub]

/-- Automatic continuity of a non-zero multiplicative functional. -/
lemma char_bound (ω : lp (fun _ : G => ℂ) 1 →ₗ[ℂ] ℂ) (hω : IsCharacter ω)
    (a : lp (fun _ : G => ℂ) 1) : ‖ω a‖ ≤ ‖a‖ := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < ‖ω a‖ := lt_of_le_of_lt (norm_nonneg _) hlt
  have hne : ω a ≠ 0 := norm_pos_iff.1 hpos
  set a' : lp (fun _ : G => ℂ) 1 := (ω a)⁻¹ • a with ha'def
  have ha' : ‖a'‖ < 1 := by
    rw [ha'def, norm_smul, norm_inv, inv_mul_lt_iff₀ hpos]
    simpa using hlt
  have hωa' : ω a' = 1 := by
    rw [ha'def, map_smul, smul_eq_mul, inv_mul_cancel₀ hne]
  let T : lp (fun _ : G => ℂ) 1 → lp (fun _ : G => ℂ) 1 := fun b => a' + convL a' b
  have hT : ∀ b c, dist (T b) (T c) ≤ ‖a'‖ * dist b c := by
    intro b c
    rw [dist_eq_norm, dist_eq_norm]
    have : T b - T c = convL a' (b - c) := by
      show a' + convL a' b - (a' + convL a' c) = _
      rw [add_sub_add_left_eq_sub, convL_sub]
    rw [this]
    exact norm_convL_le _ _
  have hc : ContractingWith ⟨‖a'‖, norm_nonneg _⟩ T :=
    ⟨by exact_mod_cast ha', LipschitzWith.of_dist_le_mul hT⟩
  have hb : T (ContractingWith.fixedPoint T hc) = ContractingWith.fixedPoint T hc :=
    hc.fixedPoint_isFixedPt
  set b := ContractingWith.fixedPoint T hc
  have h1 := hω.2 a' b (convL a' b) (fun g => rfl)
  have h2 : ω b = ω a' + ω (convL a' b) := by
    rw [← map_add]
    exact congrArg ω hb.symm
  rw [h1, hωa', one_mul] at h2
  have : (1 : ℂ) = 0 := by
    have h3 : ω b + 0 = 1 + ω b := by rw [add_zero]; exact h2
    have h4 : ω b + 0 = ω b + 1 := by rw [h3, add_comm]
    exact (add_left_cancel h4).symm
  exact one_ne_zero this

open Classical in
/-- The point mass at `g`. -/
noncomputable def δ (g : G) : lp (fun _ : G => ℂ) 1 := lp.single 1 g (1 : ℂ)

open Classical in
lemma δ_apply (g u : G) : δ g u = if u = g then 1 else 0 := by
  classical
  by_cases h : u = g
  · subst h
    simp [δ]
  · rw [if_neg h]
    exact lp.single_apply_ne (E := fun _ : G => ℂ) 1 g (1 : ℂ) h

lemma conv_δ_left (g : G) (b : G → ℂ) (u : G) :
    conv (fun h => δ g h) b u = b (g⁻¹ * u) := by
  unfold conv
  rw [tsum_eq_single g]
  · simp [δ_apply]
  · intro h hne
    simp [δ_apply, hne]

lemma χ_mul (ω : lp (fun _ : G => ℂ) 1 →ₗ[ℂ] ℂ) (hω : IsCharacter ω) (g h : G) :
    ω (δ (g * h)) = ω (δ g) * ω (δ h) := by
  apply hω.2
  intro u
  rw [conv_δ_left, δ_apply, δ_apply]
  have : (u = g * h) ↔ (g⁻¹ * u = h) := by
    constructor
    · intro e
      rw [e, inv_mul_cancel_left]
    · intro e
      rw [← e, mul_inv_cancel_left]
  by_cases e : u = g * h
  · rw [if_pos e, if_pos (this.1 e)]
  · rw [if_neg e, if_neg (fun e' => e (this.2 e'))]

lemma χ_one (ω : lp (fun _ : G => ℂ) 1 →ₗ[ℂ] ℂ) (hω : IsCharacter ω) : ω (δ 1) = 1 := by
  have hex : ∃ a, ω a ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hω.1 (LinearMap.ext (fun a => by simpa using hcon a))
  obtain ⟨a, ha⟩ := hex
  have h := hω.2 (δ 1) a a (fun u => by
    rw [conv_δ_left]
    show a u = a (1⁻¹ * u)
    rw [inv_one, one_mul])
  have h2 : 1 * ω a = ω (δ 1) * ω a := by rw [one_mul]; exact h
  exact (mul_right_cancel₀ ha h2).symm

lemma χ_norm (ω : lp (fun _ : G => ℂ) 1 →ₗ[ℂ] ℂ) (hω : IsCharacter ω) (g : G) :
    ‖ω (δ g)‖ = 1 := by
  classical
  have hle : ∀ u : G, ‖ω (δ u)‖ ≤ 1 := by
    intro u
    refine (char_bound ω hω (δ u)).trans_eq ?_
    rw [δ, lp.norm_single (by simp)]
    simp
  have h1 : ω (δ g) * ω (δ g⁻¹) = 1 := by
    rw [← χ_mul ω hω, mul_inv_cancel, χ_one ω hω]
  have h2 : ‖ω (δ g)‖ * ‖ω (δ g⁻¹)‖ = 1 := by
    rw [← norm_mul, h1, norm_one]
  have h3 := hle g
  have h4 := hle g⁻¹
  nlinarith [norm_nonneg (ω (δ g)), norm_nonneg (ω (δ g⁻¹))]

lemma χ_hasSum (ω : lp (fun _ : G => ℂ) 1 →ₗ[ℂ] ℂ) (hω : IsCharacter ω)
    (x : lp (fun _ : G => ℂ) 1) : HasSum (fun h => x h * ω (δ h)) (ω x) := by
  classical
  let ωc : lp (fun _ : G => ℂ) 1 →L[ℂ] ℂ :=
    ω.mkContinuous 1 (fun a => by simpa using char_bound ω hω a)
  have h := (lp.hasSum_single (by simp : (1 : ℝ≥0∞) ≠ ⊤) x).mapL ωc
  have he : (fun h => x h * ω (δ h)) = fun h => ωc (lp.single 1 h (x h)) := by
    funext h
    have : lp.single 1 h (x h) = x h • δ h := by
      rw [δ, ← lp.single_smul]
      simp
    show _ = ω (lp.single 1 h (x h))
    rw [this, map_smul, smul_eq_mul]
  rw [he]
  exact h

open Classical in
/-- Products of inverses of elements of `S` with exponents at most `n`. -/
noncomputable def B (S : Finset G) (n : ℕ) : Finset G :=
  (Fintype.piFinset (fun _ : S => Finset.range (n + 1))).image
    (fun k : S → ℕ => ∏ s : S, ((s : G)⁻¹) ^ k s)

lemma B_card (S : Finset G) (n : ℕ) : (B S n).card ≤ (n + 1) ^ S.card := by
  classical
  unfold B
  refine Finset.card_image_le.trans ?_
  simp [Fintype.card_piFinset]

lemma one_mem_B (S : Finset G) (n : ℕ) : (1 : G) ∈ B S n := by
  classical
  unfold B
  rw [Finset.mem_image]
  refine ⟨fun _ => 0, ?_, ?_⟩
  · simp [Fintype.mem_piFinset]
  · simp

lemma B_step (S : Finset G) (n : ℕ) (s : G) (hs : s ∈ S) (g : G) (hg : g ∈ B S n) :
    s⁻¹ * g ∈ B S (n + 1) := by
  classical
  unfold B at hg ⊢
  rw [Finset.mem_image] at hg ⊢
  obtain ⟨k, hk, rfl⟩ := hg
  rw [Fintype.mem_piFinset] at hk
  refine ⟨k + Pi.single (⟨s, hs⟩ : S) 1, ?_, ?_⟩
  · rw [Fintype.mem_piFinset]
    intro t
    have h1 := hk t
    rw [Finset.mem_range] at h1 ⊢
    have h2 : (Pi.single (⟨s, hs⟩ : S) (1 : ℕ) : S → ℕ) t ≤ 1 := by
      by_cases ht : t = ⟨s, hs⟩
      · rw [ht, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne ht]
        exact Nat.zero_le 1
    rw [Pi.add_apply]
    omega
  · simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    have h3 : ∏ t : S, ((t : G)⁻¹) ^ (Pi.single (⟨s, hs⟩ : S) (1 : ℕ) : S → ℕ) t = s⁻¹ := by
      rw [Fintype.prod_eq_single (⟨s, hs⟩ : S)]
      · rw [Pi.single_eq_same, pow_one]
      · intro t ht
        rw [Pi.single_eq_of_ne ht, pow_zero]
    rw [h3, mul_comm]

lemma growth (m : ℕ) (ρ : ℝ) (hρ : 1 < ρ) : ∃ n : ℕ, ((n : ℝ) + 1) ^ m < ρ ^ n := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt m hρ
  have h2 := (h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 ^ m by positivity))).and
    (Filter.eventually_ge_atTop 1)
  obtain ⟨n, hn, hn1⟩ := h2.exists
  refine ⟨n, ?_⟩
  have hρn : 0 < ρ ^ n := by positivity
  rw [div_lt_div_iff₀ hρn (by positivity)] at hn
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  calc ((n : ℝ) + 1) ^ m ≤ (2 * (n : ℝ)) ^ m :=
        pow_le_pow_left₀ (by positivity) (by linarith) m
    _ = (n : ℝ) ^ m * 2 ^ m := by rw [mul_pow]; ring
    _ < ρ ^ n := by linarith

open Classical in
lemma tail_hasSum (x : lp (fun _ : G => ℂ) 1) (S : Finset G) :
    HasSum (fun h => if h ∈ S then 0 else ‖x h‖) ((∑' h, ‖x h‖) - ∑ h ∈ S, ‖x h‖) := by
  classical
  have h1 : HasSum (fun h => ‖x h‖) (∑' h, ‖x h‖) := (summable_norm_one x).hasSum
  have h2 : HasSum (fun h => if h ∈ S then ‖x h‖ else 0) (∑ h ∈ S, ‖x h‖) := by
    have h3 : HasSum (fun h => if h ∈ S then ‖x h‖ else 0)
        (∑ h ∈ S, (if h ∈ S then ‖x h‖ else 0)) :=
      hasSum_sum_of_ne_finset_zero (fun h hh => by simp [hh])
    have h4 : ∑ h ∈ S, (if h ∈ S then ‖x h‖ else 0) = ∑ h ∈ S, ‖x h‖ :=
      Finset.sum_congr rfl (fun h hh => by simp [hh])
    rw [h4] at h3
    exact h3
  have h5 := h1.sub h2
  have h6 : (fun h => ‖x h‖ - if h ∈ S then ‖x h‖ else 0) =
      fun h => if h ∈ S then 0 else ‖x h‖ := by
    funext h
    by_cases hh : h ∈ S <;> simp [hh]
  rw [h6] at h5
  exact h5

/-- The test vectors. -/
lemma test_vec (p : ℝ≥0∞) (hq0 : 0 < p.toReal) (hp1 : 1 ≤ p) (x : lp (fun _ : G => ℂ) 1)
    (χ : G → ℂ) (hχmul : ∀ u v, χ (u * v) = χ u * χ v) (hχn : ∀ u, ‖χ u‖ = 1) (w : ℂ)
    (hsum : HasSum (fun h => x h * χ h) w) (S F : Finset G) :
    ∃ y z : lp (fun _ : G => ℂ) p, (∀ g, z g = conv (fun h => x h) (fun h => y h) g) ∧
      ‖y‖ ^ p.toReal = F.card ∧
      ∀ g, (∀ s ∈ S, s⁻¹ * g ∈ F) →
        ‖w‖ - ((∑' h, ‖x h‖) - ∑ h ∈ S, ‖x h‖) ≤ ‖z g‖ := by
  classical
  let yf : G → ℂ := fun g => if g ∈ F then χ g⁻¹ else 0
  have hyf_le : ∀ g, ‖yf g‖ ≤ 1 := by
    intro g
    by_cases hg : g ∈ F
    · simp [yf, hg, hχn]
    · simp [yf, hg]
  have hy : Memℓp yf p := by
    apply memℓp_gen
    apply summable_of_ne_finset_zero (s := F)
    intro g hg
    simp [yf, hg, Real.zero_rpow hq0.ne']
  have hxp : Memℓp (fun g => x g) p := (lp.memℓp x).of_exponent_ge hp1
  have htr : ∀ f : G, Memℓp (fun g => x (g * f⁻¹)) p := by
    intro f
    apply memℓp_gen
    exact ((Equiv.mulRight f⁻¹).summable_iff (f := fun g => ‖x g‖ ^ p.toReal)).mpr
      (hxp.summable hq0)
  let zf : G → ℂ := fun g => ∑ f ∈ F, χ f⁻¹ * x (g * f⁻¹)
  have hz : Memℓp zf p := by
    have h := Memℓp.finsetSum (p := p) F (f := fun f => fun g => χ f⁻¹ * x (g * f⁻¹))
      (fun f _ => (htr f).const_mul (χ f⁻¹))
    have he : zf = fun g => ∑ f ∈ F, (fun f => fun g => χ f⁻¹ * x (g * f⁻¹)) f g := rfl
    rw [he]
    exact h
  have hconv : ∀ g, zf g = conv (fun h => x h) yf g := by
    intro g
    unfold conv
    have h1 : ∑' h, x h * yf (h⁻¹ * g) = ∑' f, x (g * f⁻¹) * yf f := by
      rw [← ((Equiv.inv G).trans (Equiv.mulLeft g)).tsum_eq]
      congr 1
      funext f
      simp
    rw [h1, tsum_eq_sum (s := F) (fun f hf => by simp [yf, hf])]
    apply Finset.sum_congr rfl
    intro f hf
    simp [yf, hf, mul_comm]
  refine ⟨⟨yf, hy⟩, ⟨zf, hz⟩, hconv, ?_, ?_⟩
  · rw [lp.norm_rpow_eq_tsum hq0]
    show ∑' g, ‖yf g‖ ^ p.toReal = F.card
    rw [tsum_eq_sum (s := F) (fun g hg => by simp [yf, hg, Real.zero_rpow hq0.ne'])]
    rw [Finset.sum_congr rfl (fun g hg => by
      show ‖yf g‖ ^ p.toReal = 1
      simp [yf, hg, hχn])]
    simp
  · intro g hg
    show ‖w‖ - ((∑' h, ‖x h‖) - ∑ h ∈ S, ‖x h‖) ≤ ‖zf g‖
    have hs1 : HasSum (fun h => x h * χ ((h⁻¹ * g)⁻¹)) (w * χ g⁻¹) := by
      have h := hsum.mul_right (χ g⁻¹)
      have he : (fun h => x h * χ ((h⁻¹ * g)⁻¹)) = fun h => x h * χ h * χ g⁻¹ := by
        funext h
        rw [mul_inv_rev, inv_inv, mul_comm g⁻¹ h, hχmul, mul_assoc]
      rw [he]
      exact h
    have hs2 : HasSum (fun h => x h * yf (h⁻¹ * g)) (zf g) := by
      rw [hconv g]
      apply Summable.hasSum
      refine Summable.of_norm_bounded (summable_norm_one x) ?_
      intro h
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hyf_le _)
    have hd := hs1.sub hs2
    have hb : ‖w * χ g⁻¹ - zf g‖ ≤ (∑' h, ‖x h‖) - ∑ h ∈ S, ‖x h‖ := by
      rw [← hd.tsum_eq]
      apply tsum_of_norm_bounded (tail_hasSum x S)
      intro h
      rw [← mul_sub, norm_mul]
      by_cases hS : h ∈ S
      · have hF := hg h hS
        simp [yf, hF, hS]
      · rw [if_neg hS]
        apply mul_le_of_le_one_right (norm_nonneg _)
        by_cases hF : h⁻¹ * g ∈ F
        · simp [yf, hF]
        · simp [yf, hF, hχn]
    have h1 : ‖w * χ g⁻¹‖ = ‖w‖ := by rw [norm_mul, hχn, mul_one]
    have h2 := norm_sub_norm_le (w * χ g⁻¹) (zf g)
    linarith

theorem core (p : ℝ≥0∞) (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (x : lp (fun _ : G => ℂ) 1)
    (ω : lp (fun _ : G => ℂ) 1 →ₗ[ℂ] ℂ) (hω : IsCharacter ω) (C : ℝ) (hC : IsOpBound p x C) :
    ‖ω x‖ ≤ C := by
  have : Fact (1 ≤ p) := ⟨hp1⟩
  have hq1 : 1 ≤ p.toReal := by
    have h := (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp).2 hp1
    simpa using h
  have hq0 : 0 < p.toReal := lt_of_lt_of_le one_pos hq1
  by_contra hlt
  push Not at hlt
  -- the basic inequality for all `S`, `n`
  have key : ∀ (S : Finset G) (n : ℕ),
      ∃ y z : lp (fun _ : G => ℂ) p, ‖z‖ ≤ C * ‖y‖ ∧ ‖y‖ ^ p.toReal = (B S (n + 1)).card ∧
        ∀ g ∈ B S n, ‖ω x‖ - ((∑' h, ‖x h‖) - ∑ h ∈ S, ‖x h‖) ≤ ‖z g‖ := by
    intro S n
    obtain ⟨y, z, h1, h2, h3⟩ := test_vec p hq0 hp1 x (fun g => ω (δ g)) (χ_mul ω hω)
      (χ_norm ω hω) (ω x) (χ_hasSum ω hω x) S (B S (n + 1))
    exact ⟨y, z, hC y z h1, h2, fun g hg => h3 g (fun s hs => B_step S n s hs g hg)⟩
  have hcard1 : ∀ (S : Finset G) (n : ℕ), (1 : ℝ) ≤ ((B S n).card : ℝ) := by
    intro S n
    have : 0 < (B S n).card := Finset.card_pos.2 ⟨1, one_mem_B S n⟩
    exact_mod_cast this
  -- `0 ≤ C`
  have hC0 : 0 ≤ C := by
    obtain ⟨y, z, h1, h2, -⟩ := key ∅ 0
    have hy : 0 < ‖y‖ := by
      rcases (norm_nonneg y).lt_or_eq with h | h
      · exact h
      · rw [← h, Real.zero_rpow hq0.ne'] at h2
        have := hcard1 (∅ : Finset G) 1
        linarith
    by_contra hneg
    push Not at hneg
    have := norm_nonneg z
    nlinarith
  -- choose `S`
  have hε : 0 < (‖ω x‖ - C) / 2 := by linarith
  have hev := (summable_norm_one x).hasSum.eventually
    (lt_mem_nhds (show (∑' h, ‖x h‖) - (‖ω x‖ - C) / 2 < ∑' h, ‖x h‖ by linarith))
  obtain ⟨S, hS⟩ := hev.exists
  set r : ℝ := ‖ω x‖ - ((∑' h, ‖x h‖) - ∑ h ∈ S, ‖x h‖) with hr
  have hCr : C < r := by rw [hr]; linarith
  have hr0 : 0 ≤ r := hC0.trans hCr.le
  set A : ℝ := r ^ p.toReal with hA
  set D : ℝ := C ^ p.toReal with hD
  have hDA : D < A := Real.rpow_lt_rpow hC0 hCr hq0
  have hD0 : 0 ≤ D := Real.rpow_nonneg hC0 _
  have step : ∀ n : ℕ, A * ((B S n).card : ℝ) ≤ D * ((B S (n + 1)).card : ℝ) := by
    intro n
    obtain ⟨y, z, h1, h2, h3⟩ := key S n
    have ha : A * ((B S n).card : ℝ) ≤ ‖z‖ ^ p.toReal := by
      refine le_trans ?_ (lp.sum_rpow_le_norm_rpow hq0 z (B S n))
      have : ∑ g ∈ B S n, A ≤ ∑ g ∈ B S n, ‖z g‖ ^ p.toReal :=
        Finset.sum_le_sum (fun g hg => Real.rpow_le_rpow hr0 (h3 g hg) hq0.le)
      rw [Finset.sum_const, nsmul_eq_mul] at this
      linarith
    have hb : ‖z‖ ^ p.toReal ≤ D * ((B S (n + 1)).card : ℝ) := by
      rw [← h2, hD, ← Real.mul_rpow hC0 (norm_nonneg y)]
      exact Real.rpow_le_rpow (norm_nonneg z) h1 hq0.le
    exact ha.trans hb
  have hA0 : 0 < A := lt_of_le_of_lt hD0 hDA
  rcases hD0.lt_or_eq with hDpos | hDzero
  · have hρ : 1 < A / D := by rw [lt_div_iff₀ hDpos]; linarith
    have hgrow : ∀ n : ℕ, (A / D) ^ n ≤ ((B S n).card : ℝ) := by
      intro n
      induction n with
      | zero => simpa using hcard1 S 0
      | succ n ih =>
        have h1 := step n
        have h2 : (A / D) ^ (n + 1) ≤ A / D * ((B S n).card : ℝ) := by
          rw [pow_succ, mul_comm]
          exact mul_le_mul_of_nonneg_left ih (by positivity)
        have h3 : A / D * ((B S n).card : ℝ) ≤ ((B S (n + 1)).card : ℝ) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hDpos]
          linarith
        exact h2.trans h3
    obtain ⟨n, hn⟩ := growth S.card (A / D) hρ
    have h1 := hgrow n
    have h2 : ((B S n).card : ℝ) ≤ ((n : ℝ) + 1) ^ S.card := by
      exact_mod_cast B_card S n
    linarith
  · have h1 := step 0
    rw [← hDzero, zero_mul] at h1
    have h2 := hcard1 S 0
    nlinarith

end MO430533

theorem OMA.solution : type_of% @OMA.S_mo_430533.main := by
  intro G _ p hp1 hp x ω hω C hC
  exact MO430533.core p hp1 hp x ω hω C hC
