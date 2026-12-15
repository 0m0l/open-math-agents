import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib
abbrev Fs := Finset
abbrev Zm := ZMod
abbrev Ms := Multiset
namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
open Filter Finset Real
open scoped Classical
def H1 : Prop := ∀ (P : MvPolynomial (Fin 2) ℤ) (D : ℕ) (S M : ℝ) (X : Fs (ℤ × ℤ)),
 P ≠ 0 -> P.totalDegree ≤ D -> 0 ≤ S -> 1 ≤ M ->
 (∀ v ∈ X, 0 ≤ (v.1 : ℝ) /\ (v.1 : ℝ) ≤ S /\ 0 ≤ (v.2 : ℝ) /\ (v.2 : ℝ) ≤ S) ->
 (∀ v ∈ X, MvPolynomial.eval ![v.1, v.2] P = 0) ->
 Set.InjOn Prod.fst (X : Set (ℤ × ℤ)) ->
 182 * (D : ℝ) ^ 4 * (1 + S ^ ((2 : ℝ) / 3)) + (D : ℝ) * M < (X.card : ℝ) ->
 ∃ (d : ℕ) (m b : ℤ) (Y : Fs (ℤ × ℤ)),
  0 < d /\ Nat.Coprime m.natAbs d /\ Y ⊆ X /\ M < (Y.card : ℝ) /\
  (∀ v ∈ Y, (d : ℤ) * v.2 = m * v.1 + b) /\
  (d : ℝ) ≤ 2 * S / (Y.card : ℝ) /\ |(m : ℝ)| ≤ 2 * S / (Y.card : ℝ) /\
  |(b : ℝ)| ≤ 4 * S ^ 2 / (Y.card : ℝ)
def H2 : Prop := ∀ η α c : ℝ, 0 < η -> 0 < α -> 0 < c -> ∀ᶠ z : ℝ in atTop,
 let Z := exp (log z / log (log z))
 ∀ R θ S : ℝ, z ^ α ≤ R -> R ≤ z ^ ((1 : ℝ) / 100) -> η ≤ θ -> θ ≤ 1 -> 0 ≤ S -> S ≤ z ^ 3 ->
  let P := (Nat.primesLE ⌊(1 + θ) * R⌋₊) \ (Nat.primesLE ⌊R⌋₊)
  0 < P.card /\
  (∀ a : ℕ -> ℤ, ∃ V : Fs ℚ, V.card ≤ ⌈2 / c ^ 2⌉₊ /\
   ∀ r : ℚ, r ∈ V ↔ |(r.num : ℝ)| ≤ S * R * Z ^ 10 /\ (r.den : ℝ) ≤ R * Z ^ 10 /\
    c * (P.card : ℝ) ≤ ((P.filter fun p => (r.den : Zm p) * (a p : Zm p) = (r.num : Zm p)).card : ℝ)) /\
  (∀ (a : ℕ -> ℤ) (T : ℕ -> Fs ℤ),
   (∑ p ∈ P, ((T p).card : ℝ)) ≤ (P.card : ℝ) * R / (log z) ^ 6 ->
   (∃ Q : MvPolynomial (Fin 2) ℤ, Q ≠ 0 /\ Q.totalDegree ≤ ⌊R / (log z) ^ 2⌋₊ /\
    ∀ x y : ℤ, 0 ≤ (x : ℝ) -> (x : ℝ) ≤ S -> 0 ≤ (y : ℝ) -> (y : ℝ) ≤ S ->
     c * (P.card : ℝ) ≤ ((P.filter fun p => ∃ s ∈ T p, (y : Zm p) = (a p : Zm p) - (s : Zm p) * (x : Zm p)).card : ℝ) ->
     MvPolynomial.eval ![x, y] Q = 0) /\
   (∀ (d : ℕ) (m b : ℤ) (Y : Fs (ℤ × ℤ)), 0 < d -> Nat.Coprime m.natAbs d -> (d : ℝ) ≤ R * Z ^ 10 ->
    (∀ v ∈ Y, (d : ℤ) * v.2 = m * v.1 + b /\ 0 ≤ (v.1 : ℝ) /\ (v.1 : ℝ) ≤ S /\ 0 ≤ (v.2 : ℝ) /\ (v.2 : ℝ) ≤ S) ->
    Set.InjOn Prod.fst (Y : Set (ℤ × ℤ)) -> z ^ ((93 : ℝ) / 100) ≤ (Y.card : ℝ) ->
    let r : ℚ := (b : ℚ) / (d : ℚ)
    (∑ p ∈ P.filter (fun p => p ∣ d \/ (r.den : Zm p) * (a p : Zm p) ≠ (r.num : Zm p)),
     ((Y.filter fun v => ∃ s ∈ T p, (v.2 : Zm p) = (a p : Zm p) - (s : Zm p) * (v.1 : Zm p)).card : ℝ)) ≤
    (c / 2) * (P.card : ℝ) * (Y.card : ℝ)))
def H3 : Prop := ∀ C1 σ α x : ℝ, 0 ≤ C1 -> 0 < σ -> 0 < α -> 0 < x -> x ≤ 1 ->
 ∀ᶠ z : ℝ in atTop,
  let L := log z; let w := L / (log L) ^ 2; let B := L / log w; let Z := exp (L / log L)
  let M0 := ∏ p ∈ Nat.primesLE ⌊w⌋₊, p
  let M := ⌈log (z / w) / log (1 + x)⌉₊; let δl := log (z / w) / (M : ℝ)
  let J := fun b : Fin M => (Nat.primesLE ⌊w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)⌋₊) \
    (Nat.primesLE ⌊w * exp ((b.1 : ℝ) * δl)⌋₊)
  ∀ (m : Fin M -> ℕ) (i j : Fin M) (a : ℕ -> ℕ) (W : (ℕ × ℕ) -> ℕ -> Prop),
   ((∑ b, m b : ℕ) : ℝ) ≤ C1 * log B ->
   let Q := (Fintype.piFinset fun b => (J b).powersetCard (m b)).image fun f => ∏ b, ∏ p ∈ f b, p
   let S := ∏ b : Fin M, (w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)) ^ (m b)
   z ^ α ≤ w * exp ((i.1 : ℝ) * δl) ->
   σ * (∑ p ∈ J i, (p : ℝ)⁻¹) * (∑ q ∈ Q, (q : ℝ)⁻¹) * (∑ u ∈ J j, (u : ℝ)⁻¹) <
     ∑ t ∈ ((J i ×ˢ Q) ×ˢ J j).filter (fun t => W t.1 t.2), ((t.1.1 : ℝ) * t.1.2 * t.2)⁻¹ ->
   ∃ (C : Fs ℕ) (q0 : ℕ) (fh : ℝ) (hit : ℕ -> ℕ),
    C ⊆ Q /\ q0 ∈ C /\ S / Z ≤ (C.card : ℝ) /\
    (σ / 16) * (((J i ×ˢ C).card : ℝ) * ((J j).card : ℝ)) ≤
      ((((J i ×ˢ C) ×ˢ J j).filter fun t => W t.1 t.2).card : ℝ) /\
    (∀ q ∈ C, 0 < q /\ Squarefree q /\ (q : ℝ) ≤ fh /\ fh ≤ (1 + x) * (q : ℝ) /\
      1 ≤ hit q /\ hit q ≤ q /\ (∀ ℓ ∈ q.primeFactors, hit q ≡ a ℓ [MOD ℓ]) /\
      q ≡ q0 [MOD M0] /\ hit q ≡ hit q0 [MOD M0])
def H4 : Prop := ∀ K α δ β : ℝ, 0 ≤ K -> 0 < α -> 0 < δ -> 0 < β -> β ≤ 1 ->
 ∃ c : ℝ, 0 < c /\ ∃ x0 : ℝ, 0 < x0 /\ x0 ≤ 1 /\ ∀ x : ℝ, 0 < x -> x ≤ x0 -> ∀ᶠ z : ℝ in atTop,
  let L := log z; let Y := ⌊z ^ 2 / L ^ 2⌋₊; let w := L / (log L) ^ 2; let Z := exp (L / log L)
  let Qs := Nat.primesLE ⌊w⌋₊; let M0 := ∏ p ∈ Qs, p; let μ := (Y : ℝ) * (∏ p ∈ Qs, (1 - (p : ℝ)⁻¹))
  ∀ (R U θ fh S : ℝ) (C : Fs ℕ) (q0 : ℕ) (a hit : ℕ -> ℕ) (ns : ℕ -> ℕ -> Prop),
   z ^ α ≤ R -> w ≤ U -> U ≤ w ^ K -> x / 4 ≤ θ -> θ ≤ x ->
   let P := (Nat.primesLE ⌊(1 + θ) * R⌋₊) \ (Nat.primesLE ⌊R⌋₊)
   let ui := (Nat.primesLE ⌊(1 + θ) * U⌋₊) \ (Nat.primesLE ⌊U⌋₊)
   q0 ∈ C -> 0 < q0 -> S / Z ≤ (C.card : ℝ) ->
   (∀ q ∈ C, Squarefree q /\ (q : ℝ) ≤ S /\ (q : ℝ) ≤ fh /\ fh ≤ (1 + x) * (q : ℝ) /\
    1 ≤ hit q /\ hit q ≤ q /\ (∀ ℓ ∈ q.primeFactors, hit q ≡ a ℓ [MOD ℓ]) /\ q ≡ q0 [MOD M0] /\ hit q ≡ hit q0 [MOD M0]) ->
   (∀ p ∈ P, ∀ u ∈ ui, p.Coprime u /\ ∀ q ∈ C, q.Coprime p /\ q.Coprime u /\
    (∀ t ∈ Qs, (p * q).Coprime t) /\ (3 : ℝ) / 400 ≤ log ((Y : ℝ) / ((p : ℝ) * q * u)) / log w) ->
   let cnt := fun d : ℕ => ((Icc 1 Y).filter fun n =>
    (∀ p ∈ d.primeFactors, n ≡ a p [MOD p]) /\ ∀ p ∈ Qs, ¬(n ≡ a p [MOD p])).card
   β * (((P ×ˢ C).card : ℝ) * (ui.card : ℝ)) ≤ ((((P ×ˢ C) ×ˢ ui).filter fun t =>
    ns t.1.1 t.1.2 /\ δ * (μ / ((t.1.1 : ℝ) * t.1.2 * t.2)) < |(cnt (t.1.1 * t.1.2 * t.2) : ℝ) - (cnt (t.1.1 * t.1.2) : ℝ) / t.2|).card : ℝ) ->
   ∃ (T : ℕ -> Fs ℤ) (D : Fs ℕ), D ⊆ C /\ S / Z ^ 4 ≤ (D.card : ℝ) /\
    (∑ p ∈ P, ((T p).card : ℝ)) ≤ (P.card : ℝ) * R / L ^ 6 /\
    ∀ q ∈ D, c * (P.card : ℝ) ≤ ((P.filter fun p => ns p q /\ ∃ s ∈ T p, (hit q : Zm p) = (a p : Zm p) - (s : Zm p) * (q : Zm p)).card : ℝ)
section
lemma log_le_rpow_div {L p : ℝ} (hL : 0 < L) (hp : 0 < p) :
    Real.log L ≤ L ^ p / p := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL p)
  rw [Real.log_rpow hL] at h1
  rw [le_div_iff₀ hp]
  linarith only [h1]
lemma ik :
    Tendsto (fun z : ℝ => log z / (log (log z)) ^ 2) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_log_atTop).const_mul_atTop
      (by norm_num : (0 : ℝ) < 1 / 16))
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop 16] with z hz
  have hL : 0 < log z := by linarith only [hz]
  have zu : 0 < log (log z) := log_pos (by linarith only [hz])
  have hle := log_le_rpow_div hL (by norm_num : (0 : ℝ) < 1 / 4)
  have hsq : (log (log z)) ^ 2 ≤ 16 * (log z) ^ ((1 : ℝ) / 2) := by
    have h1 : (log (log z)) ^ 2 ≤ ((log z) ^ ((1 : ℝ) / 4) / (1 / 4)) ^ 2 :=
      pow_le_pow_left₀ zu.le hle 2
    calc (log (log z)) ^ 2 ≤ 16 * ((log z) ^ ((1 : ℝ) / 4)) ^ 2 := by linarith only [h1]
      _ = 16 * (log z) ^ ((1 : ℝ) / 2) := by
        rw [← rpow_natCast ((log z) ^ ((1 : ℝ) / 4)) 2, ← rpow_mul hL.le]; norm_num
  rw [le_div_iff₀ (sq_pos_of_pos zu)]
  calc 1 / 16 * (log z) ^ ((1 : ℝ) / 2) * (log (log z)) ^ 2
      ≤ 1 / 16 * (log z) ^ ((1 : ℝ) / 2) * (16 * (log z) ^ ((1 : ℝ) / 2)) := by gcongr
    _ = (log z) ^ ((1 : ℝ) / 2) * (log z) ^ ((1 : ℝ) / 2) := by ring
    _ = log z := by rw [← rpow_add hL]; norm_num
lemma gk (C1 C2 x : ℝ) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hx : 0 < x) (hx1 : x ≤ 1) :
    ∀ᶠ z : ℝ in atTop,
      let L := log z; let Y := ⌊z ^ 2 / L ^ 2⌋₊; let w := L / (log L) ^ 2
      let B := L / log w; let Z := exp (L / log L)
      let M := ⌈log (z / w) / log (1 + x)⌉₊; let δl := log (z / w) / (M : ℝ)
      2 ≤ z /\ 1 ≤ L /\ 2 ≤ w /\ w < z /\ 1 ≤ log w /\ 1 ≤ B /\ B ≤ L /\
      2 ≤ Z /\ Z ≤ z ^ ((1 : ℝ) / 100) /\ 1 ≤ M /\ 0 < δl /\
      x / 4 ≤ exp δl - 1 /\ exp δl - 1 ≤ x /\
      (1 + x) ^ (C1 * log B) ≤ z ^ ((1 : ℝ) / 10) /\
      (Y : ℝ) ≤ z ^ 2 /\ z ^ ((19 : ℝ) / 10) ≤ (Y : ℝ) /\
      w ^ C2 ≤ z ^ ((1 : ℝ) / 100) /\
      728 < z ^ ((19 : ℝ) / 75) /\ 4 * z ^ ((1 : ℝ) / 100) ≤ z ^ ((1 : ℝ) / 10) := by
  have htL : Tendsto log atTop atTop := tendsto_log_atTop
  have aaq : Tendsto (fun z : ℝ => log (log z)) atTop atTop := htL.comp htL
  have qd : Tendsto (fun z : ℝ => log z / log (log z)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ ik
    filter_upwards [aaq.eventually_ge_atTop 1, htL.eventually_ge_atTop 1] with z hLL hL
    exact div_le_div_of_nonneg_left (by linarith only [hL]) (by linarith only [hLL]) (by nlinarith only [hLL])
  have qe : Tendsto (fun z : ℝ => log (log z) / log z) atTop (nhds 0) := by
    have h0 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp aaq
    refine h0.congr' ?_
    filter_upwards [htL.eventually_gt_atTop (0 : ℝ)] with z hz
    simp only [Function.comp_apply, pow_one, exp_neg, exp_log hz, div_eq_mul_inv]
  have og : Tendsto (fun z : ℝ => (log z) ^ 2 / z ^ ((1 : ℝ) / 10)) atTop (nhds 0) := by
    have h0 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (htL.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 10))
    have h1 := h0.const_mul 100
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    simp only [Function.comp_apply, exp_neg]
    rw [rpow_def_of_pos hz, div_eq_mul_inv]
    have heq : 1 * 10⁻¹ * log z = log z * (1 * 10⁻¹) := by ring
    rw [heq]; ring
  filter_upwards [
    eventually_ge_atTop (16 : ℝ),
    htL.eventually_ge_atTop (max 16 (4 * log (1 + x) + 4)),
    aaq.eventually_ge_atTop 100,
    ik.eventually_ge_atTop 4,
    qd.eventually_ge_atTop (log 2 + 1),
    qe.eventually (eventually_le_nhds (by positivity : 0 < (1 : ℝ) / (100 * (C1 + C2 + 1)))),
    og.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 19 / 75)).eventually_gt_atTop 728,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 100)).eventually_ge_atTop 4
  ] with z hz16 hL_ge hLL100 hw4 hZ_ge hLL_L hL2z h728 h4z
  set L := log z
  set Y := ⌊z ^ 2 / L ^ 2⌋₊
  set w := L / (log L) ^ 2
  set B := L / log w
  set Z := exp (L / log L)
  set M := ⌈log (z / w) / log (1 + x)⌉₊
  set δl := log (z / w) / (M : ℝ)
  have av : 0 < z := by linarith only [hz16]
  have acg : 16 ≤ L := (le_max_left _ _).trans hL_ge
  have lz : 0 < L := by linarith only [acg]
  have ms : 0 < log L := by linarith only [hLL100]
  have cf : 0 < w := by linarith only [hw4]
  have ft : 1 ≤ log w := by
    have : exp 1 ≤ w := by linarith only [hw4, exp_one_lt_d9]
    simpa [log_exp] using log_le_log (exp_pos 1) this
  have tp : 0 < log w := by linarith only [ft]
  have sr : w ≤ L := div_le_self lz.le (by nlinarith only [hLL100])
  have zg : L < z := by linarith only [Real.log_le_sub_one_of_pos av]
  have sp : w < z := sr.trans_lt zg
  have ja : log w ≤ log L := log_le_log cf sr
  have po : B ≤ L := div_le_self lz.le ft
  have hB1 : 1 ≤ B := by
    rw [one_le_div tp]
    have ub : log L ≤ L := by linarith only [Real.log_le_sub_one_of_pos lz]
    exact ja.trans ub
  have hZ2 : 2 ≤ Z := by
    have h1 : log 2 ≤ L / log L := by linarith only [hZ_ge]
    simpa [exp_log (by norm_num : (0 : ℝ) < 2)] using exp_le_exp.mpr h1
  have ta : Z ≤ z ^ ((1 : ℝ) / 100) := by
    rw [rpow_def_of_pos av]
    apply exp_le_exp.mpr
    rw [div_le_iff₀ ms]
    have : L ≤ (1 / 100) * L * log L := by nlinarith only [lz, hLL100]
    linarith only [this]
  have gy : 0 < log (1 + x) := log_pos (by linarith only [hx])
  have tq : log (1 + x) ≤ 1 := by
    have h1 : 1 + x ≤ exp 1 := by linarith only [hx1, add_one_le_exp (1 : ℝ)]
    simpa [log_exp] using log_le_log (by linarith only [hx]) h1
  have nt : 100 * (C1 + C2 + 1) * log L ≤ L := by
    have h1 := (div_le_div_iff₀ lz (by positivity : 0 < 100 * (C1 + C2 + 1))).mp hLL_L
    linarith only [h1]
  have om : log (1 + x) ≤ log (z / w) := by
    rw [log_div av.ne' cf.ne']
    change log (1 + x) ≤ L - log w
    have hL4 : 4 * log (1 + x) + 4 ≤ L := (le_max_right _ _).trans hL_ge
    have h100 : 100 * log L ≤ L := by
      have hc : (100 : ℝ) ≤ 100 * (C1 + C2 + 1) := by linarith only [hC1, hC2]
      exact (mul_le_mul_of_nonneg_right hc ms.le).trans nt
    linarith only [ja, h100, hL4, gy]
  have kk : 1 ≤ log (z / w) / log (1 + x) := (one_le_div gy).mpr om
  have hM1 : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ (M : ℝ) := kk.trans (Nat.le_ceil _)
    exact_mod_cast h1
  have sk : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hM_le : (M : ℝ) ≤ 2 * (log (z / w) / log (1 + x)) := by
    have hlt : (M : ℝ) < log (z / w) / log (1 + x) + 1 :=
      Nat.ceil_lt_add_one (by linarith only [kk])
    linarith only [hlt, kk]
  have hδl_pos : 0 < δl := div_pos (gy.trans_le om) sk
  have hδl_le : δl ≤ log (1 + x) := by
    rw [div_le_iff₀ sk]
    have h1 := (div_le_iff₀ gy).mp (Nat.le_ceil (log (z / w) / log (1 + x)))
    linarith only [h1]
  have hδl_ge : log (1 + x) / 2 ≤ δl := by
    rw [le_div_iff₀ sk]
    have h1 := mul_le_mul_of_nonneg_left hM_le (by positivity : 0 ≤ log (1 + x) / 2)
    have h2 : log (1 + x) / 2 * (2 * (log (z / w) / log (1 + x))) = log (z / w) := by field_simp
    linarith only [h1, h2]
  have yn : exp δl - 1 ≤ x := by
    have h1 : exp δl ≤ 1 + x := by
      simpa [exp_log (by linarith only [hx] : 0 < 1 + x)] using exp_le_exp.mpr hδl_le
    linarith only [h1]
  have yo : x / 4 ≤ exp δl - 1 := by
    have h1 : 1 - (1 + x)⁻¹ ≤ log (1 + x) := Real.one_sub_inv_le_log_of_pos (by linarith only [hx])
    have h2 : x / 2 ≤ 1 - (1 + x)⁻¹ := by
      have h1x : 0 < 1 + x := by linarith only [hx]
      have heq : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [h1x.ne']; ring
      rw [heq]
      exact div_le_div_of_nonneg_left hx.le h1x (by linarith only [hx1])
    have aby := add_one_le_exp δl
    linarith only [h1, h2, hδl_ge, aby]
  have qq : log B ≤ log L := log_le_log (by linarith only [hB1]) po
  have qr : (1 + x) ^ (C1 * log B) ≤ z ^ ((1 : ℝ) / 10) := by
    rw [rpow_def_of_pos (by linarith only [hx]), rpow_def_of_pos av]
    apply exp_le_exp.mpr
    have h0 : 0 ≤ C1 * log B := mul_nonneg hC1 (log_nonneg hB1)
    have h1 : log (1 + x) * (C1 * log B) ≤ C1 * log L := by
      calc log (1 + x) * (C1 * log B) ≤ 1 * (C1 * log B) := mul_le_mul_of_nonneg_right tq h0
        _ = C1 * log B := one_mul _
        _ ≤ C1 * log L := mul_le_mul_of_nonneg_left qq hC1
    have h2 : 10 * C1 * log L ≤ L := by
      have hc : 10 * C1 ≤ 100 * (C1 + C2 + 1) := by linarith only [hC1, hC2]
      exact (mul_le_mul_of_nonneg_right hc ms.le).trans nt
    linarith only [h1, h2]
  have wj : (Y : ℝ) ≤ z ^ 2 := by
    have h1 : (Y : ℝ) ≤ z ^ 2 / L ^ 2 := Nat.floor_le (by positivity)
    exact h1.trans (div_le_self (sq_nonneg z) (by nlinarith only [acg]))
  have oq : z ^ ((19 : ℝ) / 10) ≤ (Y : ℝ) := by
    have h1 : 4 * L ^ 2 ≤ z ^ ((1 : ℝ) / 10) := by
      have := (div_le_iff₀ (rpow_pos_of_pos av _)).mp hL2z
      linarith only [this]
    have h2 : 4 * z ^ ((19 : ℝ) / 10) ≤ z ^ 2 / L ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos lz)]
      calc 4 * z ^ ((19 : ℝ) / 10) * L ^ 2
          = z ^ ((19 : ℝ) / 10) * (4 * L ^ 2) := by ring
        _ ≤ z ^ ((19 : ℝ) / 10) * z ^ ((1 : ℝ) / 10) := by gcongr
        _ = z ^ ((19 : ℝ) / 10 + (1 : ℝ) / 10) := (rpow_add av _ _).symm
        _ = z ^ 2 := by norm_num
    have h3 : 1 ≤ z ^ ((19 : ℝ) / 10) := one_le_rpow (by linarith only [hz16]) (by norm_num)
    have h4 : z ^ 2 / L ^ 2 - 1 ≤ (Y : ℝ) := by linarith only [Nat.lt_floor_add_one (z ^ 2 / L ^ 2)]
    linarith only [h2, h3, h4]
  have oz : w ^ C2 ≤ z ^ ((1 : ℝ) / 100) := by
    rw [rpow_def_of_pos cf, rpow_def_of_pos av]
    apply exp_le_exp.mpr
    have h1 : log w * C2 ≤ C2 * log L := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left ja hC2
    have h2 : 100 * C2 * log L ≤ L := by
      have hc : 100 * C2 ≤ 100 * (C1 + C2 + 1) := by linarith only [hC1, hC2]
      exact (mul_le_mul_of_nonneg_right hc ms.le).trans nt
    linarith only [h1, h2]
  have acn : 4 * z ^ ((1 : ℝ) / 100) ≤ z ^ ((1 : ℝ) / 10) := by
    calc 4 * z ^ ((1 : ℝ) / 100)
        ≤ z ^ ((9 : ℝ) / 100) * z ^ ((1 : ℝ) / 100) := by gcongr
      _ = z ^ ((9 : ℝ) / 100 + (1 : ℝ) / 100) := (rpow_add av _ _).symm
      _ = z ^ ((1 : ℝ) / 10) := by norm_num
  exact ⟨by linarith only [hz16], by linarith only [acg], by linarith only [hw4], sp,
    ft, hB1, po, hZ2, ta, hM1, hδl_pos, yo, yn, qr, wj, oq,
    oz, h728, acn⟩
lemma cd (x : ℝ) (hx : 0 ≤ x) (p : ℕ) :
    p ∈ Nat.primesLE ⌊x⌋₊ ↔ p.Prime /\ (p : ℝ) ≤ x := by
  rw [Nat.mem_primesLE, Nat.le_floor_iff hx, and_comm]
lemma as {w δl : ℝ} (hw : 0 < w) (b : ℕ) (p : ℕ) :
    p ∈ Nat.primesLE ⌊w * exp (((b + 1 : ℕ) : ℝ) * δl)⌋₊ \
        Nat.primesLE ⌊w * exp ((b : ℝ) * δl)⌋₊ ↔
      p.Prime /\ w * exp ((b : ℝ) * δl) < (p : ℝ) /\
        (p : ℝ) ≤ w * exp (((b + 1 : ℕ) : ℝ) * δl) := by
  have hlo : 0 ≤ w * exp ((b : ℝ) * δl) := by positivity
  have hhi : 0 ≤ w * exp (((b + 1 : ℕ) : ℝ) * δl) := by positivity
  simp only [Finset.mem_sdiff, cd _ hhi, cd _ hlo]
  constructor
  · rintro ⟨⟨hp, h2⟩, gx⟩
    refine ⟨hp, ?_, h2⟩
    by_contra hle; exact gx ⟨hp, not_lt.mp hle⟩
  · rintro ⟨hp, h1, h2⟩
    exact ⟨⟨hp, h2⟩, fun h => not_lt.mpr h.2 h1⟩
lemma ke (w δl : ℝ) (b : ℕ) :
    Nat.primesLE ⌊w * exp (((b + 1 : ℕ) : ℝ) * δl)⌋₊ \
      Nat.primesLE ⌊w * exp ((b : ℝ) * δl)⌋₊ =
    Nat.primesLE ⌊(1 + (exp δl - 1)) * (w * exp ((b : ℝ) * δl))⌋₊ \
      Nat.primesLE ⌊w * exp ((b : ℝ) * δl)⌋₊ := by
  have heq : (1 + (exp δl - 1)) * (w * exp ((b : ℝ) * δl)) =
      w * exp (((b + 1 : ℕ) : ℝ) * δl) := by
    calc (1 + (exp δl - 1)) * (w * exp ((b : ℝ) * δl))
        = w * (exp ((b : ℝ) * δl) * exp δl) := by ring
      _ = w * exp ((b : ℝ) * δl + δl) := by rw [← exp_add]
      _ = w * exp (((b + 1 : ℕ) : ℝ) * δl) := by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  rw [heq]
lemma eo {M : ℕ} {w δl : ℝ} (hw : 0 < w) (hδl : 0 < δl) :
    Pairwise fun a b : Fin M =>
      Disjoint
        (Nat.primesLE ⌊w * exp (((a.1 + 1 : ℕ) : ℝ) * δl)⌋₊ \ Nat.primesLE ⌊w * exp ((a.1 : ℝ) * δl)⌋₊)
        (Nat.primesLE ⌊w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)⌋₊ \ Nat.primesLE ⌊w * exp ((b.1 : ℝ) * δl)⌋₊) := by
  intro a b hab
  rw [Finset.disjoint_left]
  intro p hpa hpb
  have ha := (as hw a.1 p).mp hpa
  have hb := (as hw b.1 p).mp hpb
  have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : ((a.1 + 1 : ℕ) : ℝ) ≤ (b.1 : ℝ) := by exact_mod_cast hlt
    have oh : w * exp (((a.1 + 1 : ℕ) : ℝ) * δl) ≤ w * exp ((b.1 : ℝ) * δl) := by
      gcongr
    linarith only [ha.2.2, hb.2.1, oh]
  · have hle : ((b.1 + 1 : ℕ) : ℝ) ≤ (a.1 : ℝ) := by exact_mod_cast hgt
    have oh : w * exp (((b.1 + 1 : ℕ) : ℝ) * δl) ≤ w * exp ((a.1 : ℝ) * δl) := by
      gcongr
    linarith only [hb.2.2, ha.2.1, oh]
lemma bi {M : ℕ} {w δl : ℝ} (hw : 0 < w) (hδl : 0 < δl)
    (m : Fin M -> ℕ) :
    let J := fun b : Fin M =>
      Nat.primesLE ⌊w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)⌋₊ \ Nat.primesLE ⌊w * exp ((b.1 : ℝ) * δl)⌋₊
    let Q := (Fintype.piFinset fun b => (J b).powersetCard (m b)).image fun f => ∏ b, ∏ p ∈ f b, p
    let S := ∏ b : Fin M, (w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)) ^ (m b)
    ∀ q ∈ Q, 0 < q /\ (q : ℝ) ≤ S /\ S ≤ (q : ℝ) * exp (((∑ b, m b : ℕ) : ℝ) * δl) /\
      (∀ t : ℕ, t.Prime -> (t : ℝ) ≤ w -> q.Coprime t) /\
      (∀ b : Fin M, m b = 0 -> ∀ p ∈ J b, q.Coprime p) := by
  intro J Q S q hq
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hq
  have hfb : ∀ b : Fin M, f b ⊆ J b /\ (f b).card = m b := fun b =>
    mem_powersetCard.mp ((Fintype.mem_piFinset.mp hf) b)
  have iz : 0 < ∏ b : Fin M, ∏ p ∈ f b, p :=
    Finset.prod_pos fun b _ => Finset.prod_pos fun p hp => ((as hw b.1 p).mp ((hfb b).1 hp)).1.pos
  have hle_S : ((∏ b : Fin M, ∏ p ∈ f b, p : ℕ) : ℝ) ≤ S := by
    push_cast
    apply Finset.prod_le_prod (fun b _ => Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
    intro b _
    calc (∏ p ∈ f b, (p : ℝ)) ≤ ∏ _p ∈ f b, (w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)) :=
          Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _)
            (fun p hp => ((as hw b.1 p).mp ((hfb b).1 hp)).2.2)
      _ = (w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)) ^ (f b).card := Finset.prod_const _
      _ = (w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)) ^ (m b) := by rw [(hfb b).2]
  have hS_le : S ≤ ((∏ b : Fin M, ∏ p ∈ f b, p : ℕ) : ℝ) * exp (((∑ b, m b : ℕ) : ℝ) * δl) := by
    push_cast
    rw [Finset.sum_mul, Real.exp_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod (fun b _ => by positivity)
    intro b _
    have pc : (w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)) ^ (m b) =
        (w * exp ((b.1 : ℝ) * δl)) ^ (m b) * exp ((m b : ℝ) * δl) := by
      rw [Real.exp_nat_mul δl (m b), ← mul_pow]
      congr 1
      calc w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)
          = w * exp ((b.1 : ℝ) * δl + δl) := by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        _ = w * (exp ((b.1 : ℝ) * δl) * exp δl) := by rw [exp_add]
        _ = w * exp ((b.1 : ℝ) * δl) * exp δl := by ring
    rw [pc]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    calc (w * exp ((b.1 : ℝ) * δl)) ^ (m b)
        = ∏ _p ∈ f b, (w * exp ((b.1 : ℝ) * δl)) := by rw [Finset.prod_const, (hfb b).2]
      _ ≤ ∏ p ∈ f b, (p : ℝ) :=
        Finset.prod_le_prod (fun _ _ => by positivity)
          (fun p hp => ((as hw b.1 p).mp ((hfb b).1 hp)).2.1.le)
  have sg : ∀ t : ℕ, t.Prime -> (t : ℝ) ≤ w -> (∏ b : Fin M, ∏ p ∈ f b, p).Coprime t := by
    intro t ht htw
    rw [Nat.coprime_prod_left_iff]
    intro b _
    rw [Nat.coprime_prod_left_iff]
    intro p hp
    have hbp := (as hw b.1 p).mp ((hfb b).1 hp)
    have hwp : w < (p : ℝ) := by
      have h1 : (1 : ℝ) ≤ exp ((b.1 : ℝ) * δl) := one_le_exp (by positivity)
      nlinarith only [h1, hw, hbp.2.1]
    exact (Nat.coprime_primes hbp.1 ht).mpr fun heq => by linarith only [hwp, htw, show (p : ℝ) = t by exact_mod_cast heq]
  have vy : ∀ b : Fin M, m b = 0 -> ∀ p ∈ J b, (∏ c : Fin M, ∏ r ∈ f c, r).Coprime p := by
    intro b hmb p hp
    have hpp := ((as hw b.1 p).mp hp).1
    rw [Nat.coprime_prod_left_iff]
    intro c _
    rw [Nat.coprime_prod_left_iff]
    intro r hr
    have hrc := (hfb c).1 hr
    have hne : c ≠ b := by
      intro hcb
      subst hcb
      have vr : f c = ∅ := Finset.card_eq_zero.mp ((hfb c).2.trans hmb)
      rw [vr] at hr
      exact Finset.notMem_empty r hr
    have je := eo hw hδl hne
    have hpr : r ≠ p := fun h => Finset.disjoint_left.mp je hrc (h ▸ hp)
    exact (Nat.coprime_primes ((as hw c.1 r).mp hrc).1 hpp).mpr hpr
  exact ⟨iz, hle_S, hS_le, sg, vy⟩
lemma ju {Y p q u : ℕ} {w : ℝ} (hp : 0 < p) (hq : 0 < q) (hu : 1 ≤ u)
    (hw : 1 < w) (db : (3 : ℝ) / 400 ≤ log ((Y : ℝ) / ((p : ℝ) * q * u)) / log w) :
    (p : ℝ) * (q : ℝ) ≤ (Y : ℝ) := by
  have hlw : 0 < log w := log_pos hw
  have iz : 0 < log ((Y : ℝ) / ((p : ℝ) * q * u)) := by
    have h1 := (le_div_iff₀ hlw).mp db
    nlinarith only [h1, hlw]
  have mj : 0 < (p : ℝ) * q * u := by positivity
  have hgt1 : 1 < (Y : ℝ) / ((p : ℝ) * q * u) :=
    (Real.log_pos_iff (div_nonneg (Nat.cast_nonneg _) mj.le)).mp iz
  have tn := (lt_div_iff₀ mj).mp hgt1
  have huR : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have h1 : (p : ℝ) * q ≤ (p : ℝ) * q * u := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left huR (by positivity : 0 ≤ (p : ℝ) * q)
  linarith only [h1, tn]
lemma fv {z Y p q R S Z C2 : ℝ} {D : ℕ}
    (hz : 2 ≤ z) (hL1 : 1 ≤ log z) (oq : z ^ ((19 : ℝ) / 10) ≤ Y)
    (cf : 0 < log z / (log (log z)) ^ 2) (ft : 1 ≤ log (log z / (log (log z)) ^ 2))
    (hwC2 : (log z / (log (log z)) ^ 2) ^ C2 ≤ z ^ ((1 : ℝ) / 100))
    (hZ2 : 2 ≤ Z) (ta : Z ≤ z ^ ((1 : ℝ) / 100))
    (h728 : 728 < z ^ ((19 : ℝ) / 75)) (h4z : 4 * z ^ ((1 : ℝ) / 100) ≤ z ^ ((1 : ℝ) / 10))
    (hp : 0 < p) (hq : 0 < q) (hpR : p ≤ 2 * R) (nr : 0 < R) (hR_hi : R ≤ z ^ ((1 : ℝ) / 100))
    (hqS : q ≤ S) (hD_le : (D : ℝ) ≤ R / (log z) ^ 2)
    (hparent : log (Y / (p * q)) / log (log z / (log (log z)) ^ 2) ≤ C2) :
    z ^ ((93 : ℝ) / 100) ≤ S / (R * Z ^ 6) /\ 1 ≤ S / (R * Z ^ 6) /\
    182 * (D : ℝ) ^ 4 * (1 + S ^ ((2 : ℝ) / 3)) + (D : ℝ) * (S / (R * Z ^ 6)) < S / Z ^ 4 := by
  have av : 0 < z := by linarith only [hz]
  have hz1 : 1 ≤ z := by linarith only [hz]
  have acb : 0 < Z := by linarith only [hZ2]
  have mq : z ≤ S := by
    have nq : 0 < Y := (rpow_pos_of_pos av _).trans_le oq
    have yf : log (Y / (p * q)) ≤ C2 * log (log z / (log (log z)) ^ 2) :=
      (div_le_iff₀ (by linarith only [ft])).mp hparent
    have xx : Y / (p * q) ≤ (log z / (log (log z)) ^ 2) ^ C2 := by
      have h1 := exp_le_exp.mpr yf
      rw [exp_log (div_pos nq (mul_pos hp hq)), mul_comm C2, ← rpow_def_of_pos cf] at h1
      exact h1
    have wi : Y ≤ p * q * z ^ ((1 : ℝ) / 100) := by
      have h1 := (div_le_iff₀ (mul_pos hp hq)).mp (xx.trans hwC2)
      linarith only [h1]
    have h1 : z ^ ((19 : ℝ) / 10) ≤ (2 * z ^ ((1 : ℝ) / 100)) * q * z ^ ((1 : ℝ) / 100) := by
      calc z ^ ((19 : ℝ) / 10) ≤ Y := oq
        _ ≤ p * q * z ^ ((1 : ℝ) / 100) := wi
        _ ≤ (2 * R) * q * z ^ ((1 : ℝ) / 100) := by gcongr
        _ ≤ (2 * z ^ ((1 : ℝ) / 100)) * q * z ^ ((1 : ℝ) / 100) := by gcongr
    have h2 : (2 * z ^ ((1 : ℝ) / 100)) * z ^ ((1 : ℝ) / 100) ≤ z ^ ((1 : ℝ) / 10) * z ^ ((1 : ℝ) / 10) := by
      have h2a : 2 * z ^ ((1 : ℝ) / 100) ≤ z ^ ((1 : ℝ) / 10) := by
        have : 0 ≤ z ^ ((1 : ℝ) / 100) := by positivity
        linarith only [h4z, this]
      have h2b : z ^ ((1 : ℝ) / 100) ≤ z ^ ((1 : ℝ) / 10) :=
        rpow_le_rpow_of_exponent_le hz1 (by norm_num)
      gcongr
    have h3 : z ^ ((19 : ℝ) / 10) ≤ z ^ ((2 : ℝ) / 10) * q := by
      have h3a : (2 * z ^ ((1 : ℝ) / 100)) * q * z ^ ((1 : ℝ) / 100) =
          ((2 * z ^ ((1 : ℝ) / 100)) * z ^ ((1 : ℝ) / 100)) * q := by ring
      have h3b : z ^ ((1 : ℝ) / 10) * z ^ ((1 : ℝ) / 10) = z ^ ((2 : ℝ) / 10) := by
        rw [← rpow_add av]; norm_num
      rw [h3a] at h1
      calc z ^ ((19 : ℝ) / 10) ≤ ((2 * z ^ ((1 : ℝ) / 100)) * z ^ ((1 : ℝ) / 100)) * q := h1
        _ ≤ (z ^ ((1 : ℝ) / 10) * z ^ ((1 : ℝ) / 10)) * q := by gcongr
        _ = z ^ ((2 : ℝ) / 10) * q := by rw [h3b]
    have ade : z ^ ((17 : ℝ) / 10) ≤ q := by
      rw [← mul_le_mul_iff_right₀ (rpow_pos_of_pos av ((2 : ℝ) / 10))]
      calc z ^ ((2 : ℝ) / 10) * z ^ ((17 : ℝ) / 10)
          = z ^ ((19 : ℝ) / 10) := by rw [← rpow_add av]; norm_num
        _ ≤ z ^ ((2 : ℝ) / 10) * q := h3
    have xn : z ≤ z ^ ((17 : ℝ) / 10) := by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hz1 (by norm_num : (1 : ℝ) ≤ 17 / 10)
    exact xn.trans (ade.trans hqS)
  have wn : 0 < S := av.trans_le mq
  have hS1 : 1 ≤ S := hz1.trans mq
  have hZ6 : Z ^ 6 ≤ z ^ ((6 : ℝ) / 100) := by
    calc Z ^ 6 ≤ (z ^ ((1 : ℝ) / 100)) ^ 6 := by gcongr
      _ = z ^ ((6 : ℝ) / 100) := by rw [← rpow_natCast, ← rpow_mul av.le]; norm_num
  have hRZ6 : R * Z ^ 6 ≤ z ^ ((7 : ℝ) / 100) := by
    calc R * Z ^ 6 ≤ z ^ ((1 : ℝ) / 100) * z ^ ((6 : ℝ) / 100) := by gcongr
      _ = z ^ ((7 : ℝ) / 100) := by rw [← rpow_add av]; norm_num
  have aaf : z ^ ((93 : ℝ) / 100) ≤ S / (R * Z ^ 6) := by
    rw [le_div_iff₀ (by positivity)]
    calc z ^ ((93 : ℝ) / 100) * (R * Z ^ 6)
        ≤ z ^ ((93 : ℝ) / 100) * z ^ ((7 : ℝ) / 100) := by gcongr
      _ = z ^ ((93 : ℝ) / 100 + (7 : ℝ) / 100) := (rpow_add av _ _).symm
      _ = z := by norm_num
      _ ≤ S := mq
  have hM1 : 1 ≤ S / (R * Z ^ 6) := (one_le_rpow hz1 (by norm_num)).trans aaf
  have hD_le_R : (D : ℝ) ≤ R := hD_le.trans (div_le_self nr.le (by nlinarith only [hL1]))
  have ur : (D : ℝ) * (S / (R * Z ^ 6)) ≤ S / (4 * Z ^ 4) := by
    have h1 : (D : ℝ) * (S / (R * Z ^ 6)) ≤ R * (S / (R * Z ^ 6)) := by gcongr
    have h2 : R * (S / (R * Z ^ 6)) = S / Z ^ 6 := by field_simp [nr.ne', acb.ne']
    have h3 : S / Z ^ 6 ≤ S / (4 * Z ^ 4) := by
      apply div_le_div_of_nonneg_left wn.le (by positivity)
      have hZsq : 4 ≤ Z ^ 2 := by nlinarith only [hZ2]
      calc 4 * Z ^ 4 ≤ Z ^ 2 * Z ^ 4 := by gcongr
        _ = Z ^ 6 := by ring
    linarith only [h1, h2, h3]
  have us : 182 * (D : ℝ) ^ 4 * (1 + S ^ ((2 : ℝ) / 3)) < S / (2 * Z ^ 4) := by
    have h1S : 1 + S ^ ((2 : ℝ) / 3) ≤ 2 * S ^ ((2 : ℝ) / 3) := by
      have : 1 ≤ S ^ ((2 : ℝ) / 3) := one_le_rpow hS1 (by norm_num)
      linarith only [this]
    have hD4 : (D : ℝ) ^ 4 ≤ z ^ ((4 : ℝ) / 100) := by
      calc (D : ℝ) ^ 4 ≤ R ^ 4 := by gcongr
        _ ≤ (z ^ ((1 : ℝ) / 100)) ^ 4 := by gcongr
        _ = z ^ ((4 : ℝ) / 100) := by rw [← rpow_natCast, ← rpow_mul av.le]; norm_num
    have hZ4 : Z ^ 4 ≤ z ^ ((4 : ℝ) / 100) := by
      calc Z ^ 4 ≤ (z ^ ((1 : ℝ) / 100)) ^ 4 := by gcongr
        _ = z ^ ((4 : ℝ) / 100) := by rw [← rpow_natCast, ← rpow_mul av.le]; norm_num
    have hS13 : z ^ ((1 : ℝ) / 3) ≤ S ^ ((1 : ℝ) / 3) :=
      rpow_le_rpow av.le mq (by norm_num)
    have zd : S = S ^ ((2 : ℝ) / 3) * S ^ ((1 : ℝ) / 3) := by
      rw [← rpow_add wn]; norm_num
    rw [lt_div_iff₀ (by positivity : 0 < 2 * Z ^ 4)]
    calc 182 * (D : ℝ) ^ 4 * (1 + S ^ ((2 : ℝ) / 3)) * (2 * Z ^ 4)
        ≤ 182 * z ^ ((4 : ℝ) / 100) * (2 * S ^ ((2 : ℝ) / 3)) * (2 * z ^ ((4 : ℝ) / 100)) := by gcongr
      _ = 728 * (z ^ ((4 : ℝ) / 100) * z ^ ((4 : ℝ) / 100)) * S ^ ((2 : ℝ) / 3) := by ring
      _ = 728 * z ^ ((8 : ℝ) / 100) * S ^ ((2 : ℝ) / 3) := by
        rw [← rpow_add av]; norm_num
      _ < z ^ ((19 : ℝ) / 75) * z ^ ((8 : ℝ) / 100) * S ^ ((2 : ℝ) / 3) := by gcongr
      _ = z ^ ((1 : ℝ) / 3) * S ^ ((2 : ℝ) / 3) := by
        rw [← rpow_add av]; norm_num
      _ ≤ S ^ ((1 : ℝ) / 3) * S ^ ((2 : ℝ) / 3) := by gcongr
      _ = S := by rw [mul_comm, ← zd]
  have ir : S / (2 * Z ^ 4) + S / (4 * Z ^ 4) < S / Z ^ 4 := by
    have : 0 < S / Z ^ 4 := by positivity
    have heq : S / (2 * Z ^ 4) + S / (4 * Z ^ 4) = 3 / 4 * (S / Z ^ 4) := by ring
    linarith only [this, heq]
  exact ⟨aaf, hM1, by linarith only [us, ur, ir]⟩
lemma fi {d : ℕ} {m b : ℤ} {q h : ℕ} {a : ℕ -> ℕ}
    (hd : 0 < d) (ez : (d : ℤ) * (h : ℤ) = m * (q : ℤ) + b)
    (hclass : ∀ ℓ ∈ q.primeFactors, h ≡ a ℓ [MOD ℓ]) :
    let r : ℚ := (b : ℚ) / (d : ℚ)
    let al := fun (p : ℕ) => (r.den : Zm p) * (a p : Zm p) = (r.num : Zm p)
    r.den * (∏ ℓ ∈ q.primeFactors.filter (fun ℓ => ¬al ℓ), ℓ) ≤ d := by
  intro r al
  set g : ℕ := Nat.gcd b.natAbs d
  have jb : 0 < g := Nat.gcd_pos_of_pos_right _ hd
  have sc : g ∣ d := Nat.gcd_dvd_right _ _
  have sd : (g : ℤ) ∣ b := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  obtain ⟨D0, hD0⟩ := sc
  obtain ⟨B0, hB0⟩ := sd
  have ia : 0 < D0 := by
    by_contra h0; push Not at h0
    have : D0 = 0 := by omega
    rw [this, mul_zero] at hD0; omega
  have bl : Nat.Coprime B0.natAbs D0 := by
    have h1 : g * Nat.gcd B0.natAbs D0 = g := by
      have hba : b.natAbs = g * B0.natAbs := by
        rw [hB0, Int.natAbs_mul, Int.natAbs_natCast]
      calc g * Nat.gcd B0.natAbs D0 = Nat.gcd (g * B0.natAbs) (g * D0) := (Nat.gcd_mul_left g _ _).symm
        _ = Nat.gcd b.natAbs d := by rw [← hba, ← hD0]
        _ = g := rfl
    have h2 : Nat.gcd B0.natAbs D0 = 1 := Nat.eq_of_mul_eq_mul_left jb (by simpa using h1)
    exact h2
  have qg : r = Rat.mk' B0 D0 ia.ne' bl := by
    have h0 : (Rat.mk' B0 D0 ia.ne' bl : ℚ) = (B0 : ℚ) / (D0 : ℚ) :=
      (Rat.num_div_den (Rat.mk' B0 D0 ia.ne' bl)).symm
    rw [h0]
    dsimp only [r]
    rw [hB0, hD0, Int.cast_mul, Nat.cast_mul, Int.cast_natCast]
    have hgq : (g : ℚ) ≠ 0 := by exact_mod_cast jb.ne'
    exact mul_div_mul_left _ _ hgq
  have pb : r.den = D0 := by rw [qg]
  have rt : r.num = B0 := by rw [qg]
  have tk : (∏ ℓ ∈ q.primeFactors.filter (fun ℓ => ¬al ℓ), ℓ) ∣ g := by
    apply Finset.prod_primes_dvd g
    · intro ℓ hℓ; exact (Nat.prime_of_mem_primeFactors (mem_filter.mp hℓ).1).prime
    · intro ℓ hℓ
      obtain ⟨hℓq, hna⟩ := mem_filter.mp hℓ
      have hℓp : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓq
      have eq := congrArg (fun x : ℤ => (x : Zm ℓ)) ez
      simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast] at eq
      have hq0 : (q : Zm ℓ) = 0 := (ZMod.natCast_eq_zero_iff q ℓ).mpr (Nat.dvd_of_mem_primeFactors hℓq)
      have hh_eq : (h : Zm ℓ) = (a ℓ : Zm ℓ) := (ZMod.natCast_eq_natCast_iff h (a ℓ) ℓ).mpr (hclass ℓ hℓq)
      rw [hq0, mul_zero, zero_add, hh_eq, hD0, hB0] at eq
      simp only [Nat.cast_mul, Int.cast_mul, Int.cast_natCast] at eq
      have fb : (g : Zm ℓ) * ((r.den : Zm ℓ) * (a ℓ : Zm ℓ) - (r.num : Zm ℓ)) = 0 := by
        rw [pb, rt]
        linear_combination eq
      have : Fact ℓ.Prime := ⟨hℓp⟩
      have hne : (r.den : Zm ℓ) * (a ℓ : Zm ℓ) - (r.num : Zm ℓ) ≠ 0 := by
        intro h0; exact hna (sub_eq_zero.mp h0)
      have hg0 : (g : Zm ℓ) = 0 := (mul_eq_zero.mp fb).resolve_right hne
      exact (ZMod.natCast_eq_zero_iff g ℓ).mp hg0
  have hle_g : ∏ ℓ ∈ q.primeFactors.filter (fun ℓ => ¬al ℓ), ℓ ≤ g := Nat.le_of_dvd jb tk
  calc r.den * (∏ ℓ ∈ q.primeFactors.filter (fun ℓ => ¬al ℓ), ℓ)
      ≤ r.den * g := Nat.mul_le_mul_left r.den hle_g
    _ = g * D0 := by rw [pb, mul_comm]
    _ = d := hD0.symm
lemma ks {b : ℤ} {d : ℕ} (hd : 0 < d) :
    let r : ℚ := (b : ℚ) / (d : ℚ)
    |(r.num : ℝ)| ≤ |(b : ℝ)| /\ (r.den : ℝ) ≤ (d : ℝ) := by
  intro r
  set g : ℕ := Nat.gcd b.natAbs d
  have jb : 0 < g := Nat.gcd_pos_of_pos_right _ hd
  have sc : g ∣ d := Nat.gcd_dvd_right _ _
  have sd : (g : ℤ) ∣ b := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  obtain ⟨D0, hD0⟩ := sc
  obtain ⟨B0, hB0⟩ := sd
  have ia : 0 < D0 := by
    by_contra h0; push Not at h0
    have : D0 = 0 := by omega
    rw [this, mul_zero] at hD0; omega
  have bl : Nat.Coprime B0.natAbs D0 := by
    have h1 : g * Nat.gcd B0.natAbs D0 = g := by
      have hba : b.natAbs = g * B0.natAbs := by rw [hB0, Int.natAbs_mul, Int.natAbs_natCast]
      calc g * Nat.gcd B0.natAbs D0 = Nat.gcd (g * B0.natAbs) (g * D0) := (Nat.gcd_mul_left g _ _).symm
        _ = Nat.gcd b.natAbs d := by rw [← hba, ← hD0]
        _ = g := rfl
    exact Nat.eq_of_mul_eq_mul_left jb (by simpa using h1)
  have qg : r = Rat.mk' B0 D0 ia.ne' bl := by
    have h0 : (Rat.mk' B0 D0 ia.ne' bl : ℚ) = (B0 : ℚ) / (D0 : ℚ) :=
      (Rat.num_div_den (Rat.mk' B0 D0 ia.ne' bl)).symm
    rw [h0]
    dsimp only [r]
    rw [hB0, hD0, Int.cast_mul, Nat.cast_mul, Int.cast_natCast]
    have hgq : (g : ℚ) ≠ 0 := by exact_mod_cast jb.ne'
    exact mul_div_mul_left _ _ hgq
  have pb : r.den = D0 := by rw [qg]
  have rt : r.num = B0 := by rw [qg]
  constructor
  · rw [rt, hB0, Int.cast_mul, Int.cast_natCast, abs_mul]
    have hga : |(g : ℝ)| = (g : ℝ) := abs_of_nonneg (Nat.cast_nonneg g)
    rw [hga]
    have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast jb
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hg1 (abs_nonneg (B0 : ℝ))
  · rw [pb, hD0, Nat.cast_mul]
    have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast jb
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hg1 (Nat.cast_nonneg D0)
theorem main : H1 -> H2 -> H3 -> H4 ->
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 C1 C2 K α δ σ hC1 hC2 hK hα _hα1 hδ hσ hσ1
  obtain ⟨c, hc, x0, hx0, hx01, h4_ev⟩ := h4 K α δ (σ / 16) hK hα hδ (by positivity) (by linarith only [hσ1])
  refine ⟨⌈2 / (c / 4) ^ 2⌉₊, x0, hx0, hx01, ?_⟩
  intro x hx hx_le
  have hx1 : x ≤ 1 := hx_le.trans hx01
  filter_upwards [
    gk C1 C2 x hC1 hC2 hx hx1,
    h2 (x / 4) α (c / 4) (by positivity) hα (by positivity),
    h2 (x / 4) α c (by positivity) hα hc,
    h3 C1 σ α x hC1 hσ hα hx hx1,
    h4_ev x hx hx_le
  ] with z hsc h2_list h2_main h3_z h4_z
  dsimp only at hsc h2_list h2_main h3_z h4_z ⊢
  set L := log z
  set Y := ⌊z ^ 2 / L ^ 2⌋₊
  set w := L / (log L) ^ 2
  set B := L / log w
  set Z := exp (L / log L)
  set Qs := Nat.primesLE ⌊w⌋₊
  set μ := (Y : ℝ) * (∏ p ∈ Qs, (1 - (p : ℝ)⁻¹))
  set M := ⌈log (z / w) / log (1 + x)⌉₊
  set δl := log (z / w) / (M : ℝ)
  set J := fun b : Fin M => (Nat.primesLE ⌊w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)⌋₊) \
    (Nat.primesLE ⌊w * exp ((b.1 : ℝ) * δl)⌋₊)
  obtain ⟨hz2, hL1, hw2, sp, ft, hB1, po, hZ2, ta, hM1, hδl_pos,
    hθ_lo, hθ_hi, qr, wj, oq, oz, h728, h4z⟩ := hsc
  have av : 0 < z := by linarith only [hz2]
  have cf : 0 < w := by linarith only [hw2]
  have hθ_le1 : exp δl - 1 ≤ 1 := hθ_hi.trans hx1
  intro m i j hij hmi hmj hm_card
  set Q := (Fintype.piFinset fun b => (J b).powersetCard (m b)).image fun f => ∏ b, ∏ p ∈ f b, p
  set S := ∏ b : Fin M, (w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)) ^ (m b)
  set R := w * exp ((i.1 : ℝ) * δl)
  set U := w * exp ((j.1 : ℝ) * δl)
  intro hR_lo hR_hi hU_hi hparent hchild a
  set al := fun (r : ℚ) (p : ℕ) => (r.den : Zm p) * (a p : Zm p) = (r.num : Zm p)
  set cnt := fun d : ℕ => ((Icc 1 Y).filter fun n =>
    (∀ p ∈ d.primeFactors, n ≡ a p [MOD p]) /\ ∀ p ∈ Qs, ¬(n ≡ a p [MOD p])).card
  by_cases hne_all : (J i).Nonempty /\ Q.Nonempty /\ (J j).Nonempty
  · obtain ⟨⟨p0, hp0⟩, ⟨q0', hq0'⟩, ⟨u0, hu0⟩⟩ := hne_all
    have hq0'_info := bi cf hδl_pos m q0' hq0'
    have nj := (as cf i.1 p0).mp hp0
    have uq := (as cf j.1 u0).mp hu0
    have hp0q0 : (p0 : ℝ) * (q0' : ℝ) ≤ (Y : ℝ) :=
      ju nj.1.pos hq0'_info.1 uq.1.one_lt.le (by linarith only [hw2])
        (hchild q0' hq0' p0 hp0 u0 hu0)
    have hq0'_le_z2 : (q0' : ℝ) ≤ z ^ 2 := by
      have yb : (1 : ℝ) ≤ p0 := by exact_mod_cast nj.1.one_lt.le
      have h1 : (q0' : ℝ) ≤ (p0 : ℝ) * (q0' : ℝ) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right yb (Nat.cast_nonneg q0')
      exact h1.trans (hp0q0.trans wj)
    have hexp_δl_le : exp δl ≤ 1 + x := by linarith only [hθ_hi]
    have rd : S ≤ z ^ 3 := by
      have h1 : exp (((∑ b, m b : ℕ) : ℝ) * δl) ≤ (1 + x) ^ (C1 * log B) := by
        rw [rpow_def_of_pos (by linarith only [hx])]
        apply exp_le_exp.mpr
        have hδl_le_log : δl ≤ log (1 + x) := by
          have := log_le_log (exp_pos δl) hexp_δl_le
          rwa [log_exp] at this
        have h0 : 0 ≤ ((∑ b, m b : ℕ) : ℝ) := Nat.cast_nonneg _
        calc ((∑ b, m b : ℕ) : ℝ) * δl ≤ ((∑ b, m b : ℕ) : ℝ) * log (1 + x) :=
              mul_le_mul_of_nonneg_left hδl_le_log h0
          _ ≤ (C1 * log B) * log (1 + x) :=
              mul_le_mul_of_nonneg_right hm_card (log_nonneg (by linarith only [hx]))
          _ = log (1 + x) * (C1 * log B) := by ring
      have h2 : S ≤ z ^ 2 * z ^ ((1 : ℝ) / 10) := by
        calc S ≤ (q0' : ℝ) * exp (((∑ b, m b : ℕ) : ℝ) * δl) := hq0'_info.2.2.1
          _ ≤ z ^ 2 * (1 + x) ^ (C1 * log B) := by gcongr
          _ ≤ z ^ 2 * z ^ ((1 : ℝ) / 10) := by gcongr
      calc S ≤ z ^ 2 * z ^ ((1 : ℝ) / 10) := h2
        _ = z ^ ((21 : ℝ) / 10) := by
          rw [← rpow_natCast z 2, ← rpow_add av]; norm_num
        _ ≤ z ^ (3 : ℝ) := rpow_le_rpow_of_exponent_le (by linarith only [hz2]) (by norm_num)
        _ = z ^ 3 := by norm_cast
    have rc : 0 ≤ S := Finset.prod_nonneg fun _ _ => by positivity
    have wx : J i = Nat.primesLE ⌊(1 + (exp δl - 1)) * R⌋₊ \ Nat.primesLE ⌊R⌋₊ :=
      ke w δl i.1
    have ach : J j = Nat.primesLE ⌊(1 + (exp δl - 1)) * U⌋₊ \ Nat.primesLE ⌊U⌋₊ :=
      ke w δl j.1
    have h2L := h2_list R (exp δl - 1) S hR_lo hR_hi hθ_lo hθ_le1 rc rd
    have h2M := h2_main R (exp δl - 1) S hR_lo hR_hi hθ_lo hθ_le1 rc rd
    rw [← wx] at h2L h2M
    obtain ⟨V, hV_card, hV_mem⟩ := h2L.2.1 (fun p => (a p : ℤ))
    refine ⟨V, hV_card, ?_, ?_⟩
    · intro r hr
      have hm := (hV_mem r).mp hr
      exact ⟨hm.1, hm.2.1⟩
    · by_contra hbad_sum
      replace hbad_sum := lt_of_not_ge hbad_sum
      let ns : ℕ -> ℕ -> Prop := fun p q =>
        ¬∃ r ∈ V, al r p /\ ((r.den * ∏ ℓ ∈ q.primeFactors.filter (fun ℓ => ¬al r ℓ), ℓ : ℕ) : ℝ) ≤ R * Z ^ 10
      let W : (ℕ × ℕ) -> ℕ -> Prop := fun pq u =>
        ns pq.1 pq.2 /\ δ * (μ / ((pq.1 : ℝ) * pq.2 * u)) < |(cnt (pq.1 * pq.2 * u) : ℝ) - (cnt (pq.1 * pq.2) : ℝ) / u|
      obtain ⟨C, q0, fh, hit, hCQ0, hq0C, hC_card, hW_card, hC_spec⟩ :=
        h3_z m i j a W hm_card hR_lo (by
          convert hbad_sum using 1
          · congr 2
          · apply Finset.sum_congr
            · ext t; simp only [mem_filter, mem_product, W, ns, al, cnt, Q, J, R, U, mem_image]
            · intro _ _; rfl)
      have hCQ : C ⊆ Q := fun q hq => by
        have := hCQ0 hq
        simpa only [Q, J, mem_image] using this
      have xp : w ≤ U := by
        have h1 : (1 : ℝ) ≤ exp ((j.1 : ℝ) * δl) := one_le_exp (by positivity)
        nlinarith only [h1, cf]
      have te : ∀ q ∈ C, Squarefree q /\ (q : ℝ) ≤ S /\ (q : ℝ) ≤ fh /\ fh ≤ (1 + x) * (q : ℝ) /\
          1 ≤ hit q /\ hit q ≤ q /\ (∀ ℓ ∈ q.primeFactors, hit q ≡ a ℓ [MOD ℓ]) /\
          q ≡ q0 [MOD ∏ p ∈ Qs, p] /\ hit q ≡ hit q0 [MOD ∏ p ∈ Qs, p] := by
        intro q hq
        have hs := hC_spec q hq
        have hqb := bi cf hδl_pos m q (hCQ hq)
        exact ⟨hs.2.1, hqb.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
          hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2⟩
      have yu : ∀ p ∈ J i, ∀ u ∈ J j, p.Coprime u /\ ∀ q ∈ C, q.Coprime p /\ q.Coprime u /\
          (∀ t ∈ Qs, (p * q).Coprime t) /\ (3 : ℝ) / 400 ≤ log ((Y : ℝ) / ((p : ℝ) * q * u)) / log w := by
        intro p hp u hu
        have hpp := (as cf i.1 p).mp hp
        have hup := (as cf j.1 u).mp hu
        have hpu : p.Coprime u := by
          have je := eo cf hδl_pos hij
          exact (Nat.coprime_primes hpp.1 hup.1).mpr fun he => Finset.disjoint_left.mp je hp (he ▸ hu)
        refine ⟨hpu, fun q hq => ?_⟩
        have hqb := bi cf hδl_pos m q (hCQ hq)
        refine ⟨hqb.2.2.2.2 i hmi p hp, hqb.2.2.2.2 j hmj u hu, ?_, hchild q (hCQ hq) p hp u hu⟩
        intro t ht
        have htp := (cd w cf.le t).mp ht
        have hwp : w < (p : ℝ) := by
          have h1 : (1 : ℝ) ≤ exp ((i.1 : ℝ) * δl) := one_le_exp (by positivity)
          nlinarith only [h1, cf, hpp.2.1]
        have hpt : p.Coprime t := (Nat.coprime_primes hpp.1 htp.1).mpr fun he => by
          linarith only [hwp, htp.2, show (p : ℝ) = t by exact_mod_cast he]
        exact hpt.mul_left (hqb.2.2.2.1 t htp.1 htp.2)
      have tf := h4_z R U (exp δl - 1) fh S C q0 a hit ns hR_lo xp hU_hi hθ_lo hθ_hi
      rw [← wx, ← ach] at tf
      obtain ⟨T, D, hDC, pn, hT_thin, hD_rich⟩ :=
        tf hq0C (hC_spec q0 hq0C).1 hC_card te yu (by
          refine hW_card.trans_eq ?_
          congr 2
          ext t
          simp only [mem_filter, mem_product, W, J, cnt])
      let X : Fs (ℤ × ℤ) := D.image (fun q : ℕ => ((q : ℤ), (hit q : ℤ)))
      have vi : Function.Injective (fun q : ℕ => ((q : ℤ), (hit q : ℤ))) := by
        intro q₁ q₂ heq
        have hfst : (q₁ : ℤ) = (q₂ : ℤ) := congrArg Prod.fst heq
        exact_mod_cast hfst
      have zb : X.card = D.card := Finset.card_image_of_injective D vi
      have wl : Set.InjOn Prod.fst (X : Set (ℤ × ℤ)) := by
        intro v₁ hv₁ v₂ hv₂ heq
        obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp (mem_coe.mp hv₁)
        obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp (mem_coe.mp hv₂)
        dsimp only at heq
        have : q₁ = q₂ := by exact_mod_cast heq
        rw [this]
      have si : ∀ v ∈ X, 0 ≤ (v.1 : ℝ) /\ (v.1 : ℝ) ≤ S /\ 0 ≤ (v.2 : ℝ) /\ (v.2 : ℝ) ≤ S := by
        intro v hv
        obtain ⟨q, hqD, rfl⟩ := Finset.mem_image.mp hv
        have hqC := te q (hDC hqD)
        have tr : (hit q : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqC.2.2.2.2.2.1
        refine ⟨by positivity, ?_, by positivity, ?_⟩
        · simpa only [Int.cast_natCast] using hqC.2.1
        · simpa only [Int.cast_natCast] using tr.trans hqC.2.1
      obtain ⟨Qpoly, hQne, hQdeg, hQvan⟩ := (h2M.2.2 (fun p => (a p : ℤ)) T hT_thin).1
      have za : ∀ v ∈ X, MvPolynomial.eval ![v.1, v.2] Qpoly = 0 := by
        intro v hv
        obtain ⟨q, hqD, rfl⟩ := Finset.mem_image.mp hv
        have hbv := si _ hv
        apply hQvan (q : ℤ) (hit q : ℤ) hbv.1 hbv.2.1 hbv.2.2.1 hbv.2.2.2
        apply (hD_rich q hqD).trans
        apply Nat.cast_le.mpr
        apply Finset.card_le_card
        intro p hp
        have hp' : p ∈ (J i).filter fun p => ns p q /\ ∃ s ∈ T p, (hit q : Zm p) = (a p : Zm p) - (s : Zm p) * (q : Zm p) := by
          convert hp
        obtain ⟨hpP, _, s, hs, hinc⟩ := mem_filter.mp hp'
        refine mem_filter.mpr ⟨hpP, s, hs, ?_⟩
        simpa only [Int.cast_natCast] using hinc
      have nr : 0 < R := (rpow_pos_of_pos av α).trans_le hR_lo
      have tm : (p0 : ℝ) ≤ 2 * R := by
        have h1 : (p0 : ℝ) ≤ (1 + (exp δl - 1)) * R := by
          have := (as cf i.1 p0).mp hp0
          have heq : (1 + (exp δl - 1)) * R = w * exp (((i.1 + 1 : ℕ) : ℝ) * δl) := by
            dsimp only [R]
            calc (1 + (exp δl - 1)) * (w * exp ((i.1 : ℝ) * δl))
                = w * (exp ((i.1 : ℝ) * δl) * exp δl) := by ring
              _ = w * exp ((i.1 : ℝ) * δl + δl) := by rw [← exp_add]
              _ = w * exp (((i.1 + 1 : ℕ) : ℝ) * δl) := by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          linarith only [this.2.2, heq]
        nlinarith only [h1, hθ_le1, nr]
      have tw := fv hz2 hL1 oq cf ft oz hZ2 ta h728 h4z
        (by exact_mod_cast nj.1.pos) (by exact_mod_cast (hC_spec q0 hq0C).1) tm nr hR_hi
        (te q0 hq0C).2.1 (Nat.floor_le (by positivity) : (⌊R / L ^ 2⌋₊ : ℝ) ≤ R / L ^ 2)
        (hparent q0 (hCQ hq0C) p0 hp0)
      have wk : 182 * (⌊R / L ^ 2⌋₊ : ℝ) ^ 4 * (1 + S ^ ((2 : ℝ) / 3)) +
          (⌊R / L ^ 2⌋₊ : ℝ) * (S / (R * Z ^ 6)) < (X.card : ℝ) := by
        rw [zb]; exact tw.2.2.trans_le pn
      obtain ⟨d, m_l, b_l, Y_pts, ho, hcop_l, hY_sub, hY_gt, hY_line, hd_le, _hm_le, hb_le⟩ :=
        h1 Qpoly ⌊R / L ^ 2⌋₊ S (S / (R * Z ^ 6)) X hQne hQdeg rc tw.2.1 si za wl wk
      have nq : (0 : ℝ) < Y_pts.card := (by linarith only [tw.2.1] : (0 : ℝ) < S / (R * Z ^ 6)).trans hY_gt
      have yz : z ^ ((93 : ℝ) / 100) ≤ (Y_pts.card : ℝ) := tw.1.trans hY_gt.le
      have ws : 0 < R * Z ^ 6 := by positivity
      have wo : S / (Y_pts.card : ℝ) ≤ R * Z ^ 6 := by
        rw [div_le_iff₀ nq]
        have h1 := (div_lt_iff₀ ws).mp hY_gt
        linarith only [h1]
      have tb : 4 ≤ Z ^ 4 := by
        have hZ2' : 4 ≤ Z ^ 2 := by nlinarith only [hZ2]
        nlinarith only [hZ2']
      have km : (d : ℝ) ≤ R * Z ^ 10 := by
        have h1 : (d : ℝ) ≤ 2 * (R * Z ^ 6) := hd_le.trans (by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left wo (by norm_num))
        have h2 : 2 * (R * Z ^ 6) ≤ R * Z ^ 10 := by
          have : 0 ≤ R * Z ^ 6 := by positivity
          calc 2 * (R * Z ^ 6) ≤ Z ^ 4 * (R * Z ^ 6) := by nlinarith only [tb, this]
            _ = R * Z ^ 10 := by ring
        exact h1.trans h2
      have ra : |(b_l : ℝ)| ≤ S * R * Z ^ 10 := by
        have h1 : |(b_l : ℝ)| ≤ 4 * S * (R * Z ^ 6) := hb_le.trans (by
          rw [show 4 * S ^ 2 / (Y_pts.card : ℝ) = (4 * S) * (S / (Y_pts.card : ℝ)) by ring]
          exact mul_le_mul_of_nonneg_left wo (by positivity))
        have h2 : 4 * S * (R * Z ^ 6) ≤ S * R * Z ^ 10 := by
          have : 0 ≤ S * R * Z ^ 6 := by positivity
          calc 4 * S * (R * Z ^ 6) = 4 * (S * R * Z ^ 6) := by ring
            _ ≤ Z ^ 4 * (S * R * Z ^ 6) := by nlinarith only [tb, this]
            _ = S * R * Z ^ 10 := by ring
        exact h1.trans h2
      have qz := (h2M.2.2 (fun p => (a p : ℤ)) T hT_thin).2 d m_l b_l Y_pts ho hcop_l
        km (fun v hv => ⟨hY_line v hv, si v (hY_sub hv)⟩)
        (fun v₁ hv₁ v₂ hv₂ heq => wl (hY_sub hv₁) (hY_sub hv₂) heq) yz
      set r : ℚ := (b_l : ℚ) / (d : ℚ)
      let kt : ℤ × ℤ -> ℕ -> Prop := fun v p =>
        ns p v.1.toNat /\ ∃ s ∈ T p, (v.2 : Zm p) = ((a p : ℤ) : Zm p) - (s : Zm p) * (v.1 : Zm p)
      let md : ℤ × ℤ -> ℕ -> Prop := fun v p =>
        ∃ s ∈ T p, (v.2 : Zm p) = ((a p : ℤ) : Zm p) - (s : Zm p) * (v.1 : Zm p)
      have yy : ∀ v ∈ Y_pts, c * ((J i).card : ℝ) ≤ (((J i).filter (kt v)).card : ℝ) := by
        intro v hv
        obtain ⟨q, hqD, rfl⟩ := Finset.mem_image.mp (hY_sub hv)
        apply (hD_rich q hqD).trans
        apply Nat.cast_le.mpr
        apply Finset.card_le_card
        intro p hp
        have hp' : p ∈ (J i).filter fun p => ns p q /\ ∃ s ∈ T p, (hit q : Zm p) = (a p : Zm p) - (s : Zm p) * (q : Zm p) := by
          convert hp
        obtain ⟨hpP, hns, s, hs, hinc⟩ := mem_filter.mp hp'
        refine mem_filter.mpr ⟨hpP, ?_, s, hs, ?_⟩
        · simpa only [Int.toNat_natCast] using hns
        · simpa only [Int.cast_natCast] using hinc
      have nk : c * ((J i).card : ℝ) * (Y_pts.card : ℝ) ≤
          ∑ p ∈ J i, ((Y_pts.filter fun v => kt v p).card : ℝ) := by
        have kv : (∑ v ∈ Y_pts, (((J i).filter (kt v)).card : ℝ)) =
            ∑ p ∈ J i, ((Y_pts.filter fun v => kt v p).card : ℝ) := by
          exact_mod_cast Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow kt (s := Y_pts) (t := J i)
        rw [← kv]
        calc c * ((J i).card : ℝ) * (Y_pts.card : ℝ)
            = ∑ _v ∈ Y_pts, c * ((J i).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ v ∈ Y_pts, (((J i).filter (kt v)).card : ℝ) := Finset.sum_le_sum yy
      have rb : c * ((J i).card : ℝ) * (Y_pts.card : ℝ) ≤
          ∑ p ∈ J i, ((Y_pts.filter fun v => md v p).card : ℝ) := by
        apply nk.trans
        apply Finset.sum_le_sum
        intro p _
        exact Nat.cast_le.mpr (Finset.card_le_card fun v hv =>
          mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.2⟩)
      set Pbad := (J i).filter (fun p => p ∣ d \/ (r.den : Zm p) * ((a p : ℤ) : Zm p) ≠ (r.num : Zm p))
      set Pgood := (J i).filter (fun p => ¬(p ∣ d \/ (r.den : Zm p) * ((a p : ℤ) : Zm p) ≠ (r.num : Zm p)))
      have rq : (∑ p ∈ J i, ((Y_pts.filter fun v => md v p).card : ℝ)) =
          (∑ p ∈ Pbad, ((Y_pts.filter fun v => md v p).card : ℝ)) +
          (∑ p ∈ Pgood, ((Y_pts.filter fun v => md v p).card : ℝ)) := by
        rw [← Finset.sum_filter_add_sum_filter_not (J i)
          (fun p => p ∣ d \/ (r.den : Zm p) * ((a p : ℤ) : Zm p) ≠ (r.num : Zm p))]
      have ty : (∑ p ∈ Pgood, ((Y_pts.filter fun v => md v p).card : ℝ)) ≤
          (Pgood.card : ℝ) * (Y_pts.card : ℝ) := by
        calc (∑ p ∈ Pgood, ((Y_pts.filter fun v => md v p).card : ℝ))
            ≤ ∑ _p ∈ Pgood, (Y_pts.card : ℝ) := Finset.sum_le_sum fun p _ =>
              Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
          _ = (Pgood.card : ℝ) * (Y_pts.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      have rf : (c / 2) * ((J i).card : ℝ) ≤ (Pgood.card : ℝ) := by
        have h1 : (c / 2) * ((J i).card : ℝ) * (Y_pts.card : ℝ) ≤ (Pgood.card : ℝ) * (Y_pts.card : ℝ) := by
          linarith only [rb, rq, qz, ty]
        exact le_of_mul_le_mul_right h1 nq
      have tz : (c / 4) * ((J i).card : ℝ) ≤
          (((J i).filter fun p => (r.den : Zm p) * ((a p : ℤ) : Zm p) = (r.num : Zm p)).card : ℝ) := by
        have cz : Pgood ⊆ (J i).filter fun p => (r.den : Zm p) * ((a p : ℤ) : Zm p) = (r.num : Zm p) := by
          intro p hp
          obtain ⟨hpJ, gx⟩ := mem_filter.mp hp
          push Not at gx
          exact mem_filter.mpr ⟨hpJ, gx.2⟩
        have hle : (Pgood.card : ℝ) ≤
            (((J i).filter fun p => (r.den : Zm p) * ((a p : ℤ) : Zm p) = (r.num : Zm p)).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card cz)
        have hnn : 0 ≤ ((J i).card : ℝ) := Nat.cast_nonneg _
        nlinarith only [rf, hle, hc, hnn]
      have uz := ks (b := b_l) ho
      have uy : r ∈ V := (hV_mem r).mpr ⟨uz.1.trans ra, uz.2.trans km, tz⟩
      have nl : ∀ p ∈ Pgood, (Y_pts.filter fun v => kt v p) = ∅ := by
        intro p hp
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro v hv
        obtain ⟨hvY, hns_v, _⟩ := mem_filter.mp hv
        obtain ⟨q, hqD, rfl⟩ := Finset.mem_image.mp (hY_sub hvY)
        simp only [Int.toNat_natCast] at hns_v
        apply hns_v
        have gx := (mem_filter.mp hp).2
        push Not at gx
        refine ⟨r, uy, ?_, ?_⟩
        · simpa only [Int.cast_natCast] using gx.2
        · have hle_d : r.den * (∏ ℓ ∈ q.primeFactors.filter (fun ℓ => ¬al r ℓ), ℓ) ≤ d :=
            fi ho (hY_line _ hvY) (te q (hDC hqD)).2.2.2.2.2.2.1
          exact (Nat.cast_le.mpr hle_d).trans km
      have rv : (∑ p ∈ J i, ((Y_pts.filter fun v => kt v p).card : ℝ)) ≤
          (c / 2) * ((J i).card : ℝ) * (Y_pts.card : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not (J i)
          (fun p => p ∣ d \/ (r.den : Zm p) * ((a p : ℤ) : Zm p) ≠ (r.num : Zm p))]
        have na : (∑ p ∈ Pgood, ((Y_pts.filter fun v => kt v p).card : ℝ)) = 0 :=
          Finset.sum_eq_zero fun p hp => by rw [nl p hp, Finset.card_empty, Nat.cast_zero]
        rw [na, add_zero]
        apply le_trans _ qz
        apply Finset.sum_le_sum
        intro p _
        exact Nat.cast_le.mpr (Finset.card_le_card fun v hv =>
          mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.2⟩)
      have or : (0 : ℝ) < (J i).card := by exact_mod_cast h2M.1
      have tl : 0 < c * ((J i).card : ℝ) * (Y_pts.card : ℝ) := mul_pos (mul_pos hc or) nq
      linarith only [nk, rv, tl]
  · refine ⟨∅, by simp, by simp, ?_⟩
    have vr : ((J i ×ˢ Q) ×ˢ J j) = ∅ := by
      rcases not_and_or.mp hne_all with h | h
      · rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp
      · rcases not_and_or.mp h with h | h
        · rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp
        · rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp
    rw [vr, Finset.filter_empty, Finset.sum_empty]
    have h1 : 0 ≤ ∑ p ∈ J i, (p : ℝ)⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
    have h2 : 0 ≤ ∑ q ∈ Q, (q : ℝ)⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
    have h3' : 0 ≤ ∑ u ∈ J j, (u : ℝ)⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
    positivity
end
end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
namespace OMACombCase1
namespace OMA.RichLine
open MvPolynomial Finset
open scoped Classical
noncomputable def toPP (K : Type*) [Field K] :
    MvPolynomial (Fin 2) K ≃ₐ[K] Polynomial (Polynomial K) :=
  (MvPolynomial.finSuccEquiv K 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1)))
lemma gj (d : Fin 2 →₀ ℕ) : d.sum (fun _ e => e) = d 0 + d 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
lemma an {K : Type*} [Field K] (p : MvPolynomial (Fin 2) K) :
    p.totalDegree = p.support.sup (fun d => d 0 + d 1) := by
  simp only [MvPolynomial.totalDegree, gj]
lemma ot {K : Type*} [Field K] (r : K) :
    toPP K (C r) = Polynomial.C (Polynomial.C r) := by
  rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
  rfl
lemma mn {K : Type*} [Field K] :
    toPP K (X (0 : Fin 2)) = Polynomial.X := by
  simp [toPP, MvPolynomial.finSuccEquiv_X_zero]
lemma os {K : Type*} [Field K] :
    toPP K (X (1 : Fin 2)) = Polynomial.C Polynomial.X := by
  change Polynomial.map (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingHom
    (MvPolynomial.finSuccEquiv K 1 (X (Fin.succ (0 : Fin 1)))) = Polynomial.C Polynomial.X
  rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
  simp [MvPolynomial.uniqueAlgEquiv_apply]
lemma dt {K : Type*} [Field K] (d : Fin 2 →₀ ℕ) (r : K) :
    toPP K (monomial d r) = Polynomial.monomial (d 0) (Polynomial.monomial (d 1) r) := by
  have hm : monomial d r = C r * (X (0 : Fin 2)) ^ (d 0) * (X (1 : Fin 2)) ^ (d 1) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two, mul_assoc]
  rw [hm, map_mul, map_mul, map_pow, map_pow, ot, mn, os]
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
    map_mul, map_pow]
  ring
lemma mb {K : Type*} [Field K] (G : MvPolynomial (Fin 2) K) (v u : K) :
    ((toPP K G).map (Polynomial.evalRingHom u)).eval v = MvPolynomial.eval ![v, u] G := by
  have vk : ((Polynomial.evalRingHom v).comp
      ((Polynomial.mapRingHom (Polynomial.evalRingHom u)).comp (toPP K).toRingHom)) =
      MvPolynomial.eval ![v, u] := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change ((toPP K (C r)).map (Polynomial.evalRingHom u)).eval v = _
      simp [ot]
    · intro i
      fin_cases i
      · change ((toPP K (X 0)).map (Polynomial.evalRingHom u)).eval v = _
        simp [mn]
      · change ((toPP K (X 1)).map (Polynomial.evalRingHom u)).eval v = _
        simp [os]
  exact RingHom.congr_fun vk G
lemma cv {K : Type*} [Field K] (G : MvPolynomial (Fin 2) K)
    {k : ℕ} (hk : G.totalDegree < k) : (toPP K G).coeff k = 0 := by
  conv_lhs => rw [G.as_sum, map_sum, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro d hd
  rw [dt, Polynomial.coeff_monomial]
  have hle : d 0 + d 1 ≤ G.totalDegree := by
    rw [an]
    exact Finset.le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 + e 1) hd
  rw [if_neg (by omega)]
lemma df {K : Type*} [Field K] (G : MvPolynomial (Fin 2) K) (k : ℕ) :
    ((toPP K G).coeff k).natDegree ≤ G.totalDegree - k := by
  conv_lhs => rw [G.as_sum, map_sum, Polynomial.finsetSum_coeff]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  rw [dt, Polynomial.coeff_monomial]
  split_ifs with h0
  · have hle : d 0 + d 1 ≤ G.totalDegree := by
      rw [an]
      exact Finset.le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 + e 1) hd
    exact (Polynomial.natDegree_monomial_le _).trans (by omega)
  · simp
noncomputable def shearAlgEquiv {K : Type*} [Field K] (c : K) :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![X (0 : Fin 2), X (1 : Fin 2) + C c * X (0 : Fin 2)])
    (MvPolynomial.aeval ![X (0 : Fin 2), X (1 : Fin 2) - C c * X (0 : Fin 2)])
    (by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i <;> simp)
    (by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i <;> simp)
lemma nv {K : Type*} [Field K] (c : K) (G : MvPolynomial (Fin 2) K) (v u : K) :
    MvPolynomial.eval ![v, u] (shearAlgEquiv c G) = MvPolynomial.eval ![v, u + c * v] G := by
  have vk : (MvPolynomial.eval ![v, u]).comp (shearAlgEquiv c).toAlgHom.toRingHom =
      MvPolynomial.eval ![v, u + c * v] := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [shearAlgEquiv]
    · intro i; fin_cases i <;> simp [shearAlgEquiv]
  exact RingHom.congr_fun vk G
lemma ip {K : Type*} [Field K] (f : Fin 2 -> MvPolynomial (Fin 2) K)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (F : MvPolynomial (Fin 2) K) : (MvPolynomial.aeval f F).totalDegree ≤ F.totalDegree := by
  conv_lhs => rw [F.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  apply Finset.sup_le
  intro d hd
  rw [MvPolynomial.aeval_monomial]
  have h1 : ((algebraMap K (MvPolynomial (Fin 2) K)) (coeff d F) * d.prod fun i e => f i ^ e).totalDegree
      ≤ (d.prod fun i e => f i ^ e).totalDegree := by
    have hc : ((algebraMap K (MvPolynomial (Fin 2) K)) (coeff d F)).totalDegree = 0 := by
      simp [MvPolynomial.algebraMap_eq]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  refine h1.trans ?_
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  have hp (i : Fin 2) : (f i ^ d i).totalDegree ≤ d i :=
    (MvPolynomial.totalDegree_pow _ _).trans
      ((Nat.mul_le_mul_left (d i) (hf i)).trans_eq (Nat.mul_one _))
  refine ((MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hp 0) (hp 1))).trans ?_
  rw [an]
  exact Finset.le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 + e 1) hd
lemma bo {K : Type*} [Field K] (c : K) (G : MvPolynomial (Fin 2) K) :
    (shearAlgEquiv c G).totalDegree ≤ G.totalDegree := by
  let f : Fin 2 -> MvPolynomial (Fin 2) K := ![X (0 : Fin 2), X (1 : Fin 2) + C c * X (0 : Fin 2)]
  have hf : ∀ i, (f i).totalDegree ≤ 1 := by
    intro i; fin_cases i
    · simp [f]
    · change (X (1 : Fin 2) + C c * X (0 : Fin 2) : MvPolynomial (Fin 2) K).totalDegree ≤ 1
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  exact ip f hf G
lemma dn {K : Type*} [Field K] (c : K) (k : ℕ) :
    let B : Polynomial (Polynomial K) := Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C c) * Polynomial.X
    (B ^ k).natDegree ≤ k /\ (B ^ k).coeff k = Polynomial.C (c ^ k) := by
  intro B
  induction k with
  | zero => simp [B]
  | succ k ih =>
    have xc : B.natDegree ≤ 1 := by
      dsimp only [B]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact Polynomial.natDegree_mul_le.trans (by simp)
    have dp : (B ^ (k + 1)).natDegree ≤ k + 1 := by
      rw [pow_succ]
      exact Polynomial.natDegree_mul_le.trans (by omega)
    refine ⟨dp, ?_⟩
    rw [pow_succ]
    dsimp only [B]
    rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
      ← mul_assoc, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
    have h0 : (B ^ k).coeff (k + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h0, zero_mul, zero_add, ih.2, ← Polynomial.C_mul, pow_succ]
noncomputable def topPoly {K : Type*} [Field K] (G : MvPolynomial (Fin 2) K) : Polynomial K :=
  ∑ d ∈ G.support.filter (fun d => d 0 + d 1 = G.totalDegree),
    Polynomial.C (G.coeff d) * Polynomial.X ^ (d 1)
lemma ii {K : Type*} [Field K] {G : MvPolynomial (Fin 2) K} (hG : G ≠ 0) :
    topPoly G ≠ 0 := by
  have hne : G.support.Nonempty := MvPolynomial.support_nonempty.mpr hG
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup G.support hne (fun d => d 0 + d 1)
  have abg : m 0 + m 1 = G.totalDegree := by
    rw [an, ← hmax]
  intro na
  have lx := congrArg (fun p : Polynomial K => p.coeff (m 1)) na
  rw [Polynomial.coeff_zero] at lx
  dsimp only [topPoly] at lx
  rw [Polynomial.finsetSum_coeff] at lx
  rw [Finset.sum_eq_single m] at lx
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one] at lx
    exact MvPolynomial.mem_support_iff.mp hm lx
  · intro d hd hdm
    have hd_deg : d 0 + d 1 = G.totalDegree := (Finset.mem_filter.mp hd).2
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with h1
    · exfalso
      apply hdm
      ext i; fin_cases i
      · exact (by omega : d 0 = m 0)
      · exact h1.symm
    · rw [mul_zero]
  · intro gx
    exact absurd (Finset.mem_filter.mpr ⟨hm, abg⟩) gx
lemma du {K : Type*} [Field K] (c : K) (G : MvPolynomial (Fin 2) K) :
    (toPP K (shearAlgEquiv c G)).coeff G.totalDegree = Polynomial.C ((topPoly G).eval c) := by
  let B : Polynomial (Polynomial K) :=
    Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C c) * Polynomial.X
  have acr : ∀ d ∈ G.support,
      (toPP K (shearAlgEquiv c (monomial d (G.coeff d)))).coeff G.totalDegree =
        if d 0 + d 1 = G.totalDegree then Polynomial.C (G.coeff d * c ^ (d 1)) else 0 := by
    intro d hd
    have hm : monomial d (G.coeff d) = C (G.coeff d) * (X (0 : Fin 2)) ^ (d 0) * (X (1 : Fin 2)) ^ (d 1) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two, mul_assoc]
    have hmap : toPP K (shearAlgEquiv c (monomial d (G.coeff d))) =
        Polynomial.C (Polynomial.C (G.coeff d)) * (Polynomial.X ^ (d 0) * B ^ (d 1)) := by
      rw [hm, map_mul, map_mul, map_pow, map_pow, map_mul, map_mul, map_pow, map_pow]
      have hC : shearAlgEquiv c (C (G.coeff d)) = C (G.coeff d) := by simp [shearAlgEquiv]
      have hX0 : shearAlgEquiv c (X (0 : Fin 2)) = X (0 : Fin 2) := by simp [shearAlgEquiv]
      have hX1 : shearAlgEquiv c (X (1 : Fin 2)) = X (1 : Fin 2) + C c * X (0 : Fin 2) := by
        simp [shearAlgEquiv]
      rw [hC, hX0, hX1, ot, mn, map_add, map_mul, os, ot, mn, mul_assoc]
    rw [hmap]
    obtain ⟨xc, hBtop⟩ := dn c (d 1)
    have xc' : (B ^ d 1).natDegree ≤ d 1 := xc
    have hle : d 0 + d 1 ≤ G.totalDegree := by
      rw [an]
      exact Finset.le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 + e 1) hd
    split_ifs with heq
    · rw [Polynomial.coeff_C_mul, ← heq, Polynomial.coeff_X_pow_mul', if_pos (by omega)]
      have cz : d 0 + d 1 - d 0 = d 1 := by omega
      rw [cz, hBtop, ← Polynomial.C_mul]
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hd1 : (Polynomial.C (Polynomial.C (G.coeff d)) * (Polynomial.X ^ d 0 * B ^ d 1)).natDegree
          ≤ (Polynomial.X ^ d 0 * B ^ d 1).natDegree := Polynomial.natDegree_C_mul_le _ _
      have hd2 : (Polynomial.X ^ d 0 * B ^ d 1).natDegree ≤ d 0 + d 1 := by
        refine Polynomial.natDegree_mul_le.trans ?_
        rw [Polynomial.natDegree_X_pow]
        omega
      omega
  have hGsum : toPP K (shearAlgEquiv c G) =
      ∑ d ∈ G.support, toPP K (shearAlgEquiv c (monomial d (G.coeff d))) := by
    conv_lhs => rw [G.as_sum, map_sum, map_sum]
  rw [hGsum, Polynomial.finsetSum_coeff]
  rw [Finset.sum_congr rfl acr, ← Finset.sum_filter]
  dsimp only [topPoly]
  rw [Polynomial.eval_finsetSum, map_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp
lemma ex {K : Type*} [Field K]
    {f1 f2 : Polynomial (Polynomial K)}
    (rz : f1 ≠ 0)
    (bl : ∀ H : Polynomial (Polynomial K), H ∣ f1 -> H ∣ f2 -> IsUnit H) :
    IsCoprime (f1.map (algebraMap (Polynomial K) (FractionRing (Polynomial K))))
              (f2.map (algebraMap (Polynomial K) (FractionRing (Polynomial K)))) := by
  let R := Polynomial K
  let F := FractionRing R
  let ι : R →+* F := algebraMap R F
  have ee : Function.Injective ι := IsFractionRing.injective R F
  let g : Polynomial F := EuclideanDomain.gcd (f1.map ι) (f2.map ι)
  by_cases hg_unit : IsUnit g
  · obtain ⟨u, hu⟩ := hg_unit
    have hbez : g = f1.map ι * EuclideanDomain.gcdA (f1.map ι) (f2.map ι) +
        f2.map ι * EuclideanDomain.gcdB (f1.map ι) (f2.map ι) :=
      EuclideanDomain.gcd_eq_gcd_ab (f1.map ι) (f2.map ι)
    refine ⟨EuclideanDomain.gcdA (f1.map ι) (f2.map ι) * (↑u⁻¹ : Polynomial F),
            EuclideanDomain.gcdB (f1.map ι) (f2.map ι) * (↑u⁻¹ : Polynomial F), ?_⟩
    calc EuclideanDomain.gcdA (f1.map ι) (f2.map ι) * (↑u⁻¹ : Polynomial F) * f1.map ι +
            EuclideanDomain.gcdB (f1.map ι) (f2.map ι) * (↑u⁻¹ : Polynomial F) * f2.map ι
        = (f1.map ι * EuclideanDomain.gcdA (f1.map ι) (f2.map ι) +
            f2.map ι * EuclideanDomain.gcdB (f1.map ι) (f2.map ι)) * (↑u⁻¹ : Polynomial F) := by ring
      _ = (u : Polynomial F) * (↑u⁻¹ : Polynomial F) := by rw [← hbez, hu]
      _ = 1 := Units.mul_inv u
  · exfalso
    have sx : g ∣ f1.map ι := EuclideanDomain.gcd_dvd_left _ _
    have yj : g ∣ f2.map ι := EuclideanDomain.gcd_dvd_right _ _
    have sa : f1.map ι ≠ 0 := by
      intro h0
      exact rz (Polynomial.map_injective ι ee (by simpa using h0))
    have hg_ne : g ≠ 0 := ne_zero_of_dvd_ne_zero sa sx
    let kd : Polynomial R := IsLocalization.integerNormalization (nonZeroDivisors R) g
    let q : Polynomial R := kd.primPart
    have sw : q.IsPrimitive := Polynomial.isPrimitive_primPart kd
    have qi : ¬ IsUnit q := fun hqu =>
      hg_unit (Polynomial.isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart hg_ne hqu)
    obtain ⟨b, hb, hbg⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) g
    have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hιb_ne : ι b ≠ 0 := fun h0 => hb_ne (ee (by simpa using h0))
    have qj : q.map ι ∣ g := by
      have h1 : kd = Polynomial.C kd.content * q := kd.eq_C_content_mul_primPart
      have h2 : kd.map ι = Polynomial.C (ι b) * g := by
        rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hbg
        exact hbg
      refine ⟨Polynomial.C ((ι b)⁻¹ * ι kd.content), ?_⟩
      have h3 : Polynomial.C (ι kd.content) * q.map ι = Polynomial.C (ι b) * g := by
        rw [← Polynomial.map_C, ← Polynomial.map_mul, ← h1, h2]
      calc g = Polynomial.C (ι b)⁻¹ * (Polynomial.C (ι b) * g) := by
            rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hιb_ne, map_one, one_mul]
        _ = Polynomial.C (ι b)⁻¹ * (Polynomial.C (ι kd.content) * q.map ι) := by rw [← h3]
        _ = q.map ι * Polynomial.C ((ι b)⁻¹ * ι kd.content) := by
            rw [map_mul]; ring
    have xz : q ∣ f1 :=
      sw.dvd_of_fraction_map_dvd_fraction_map (dvd_trans qj sx)
    have xy : q ∣ f2 :=
      sw.dvd_of_fraction_map_dvd_fraction_map (dvd_trans qj yj)
    exact qi (bl q xz xy)
lemma gt {K : Type*} [Field K]
    (f1 f2 : Polynomial (Polynomial K)) (d1 d2 : ℕ)
    (hf1 : ∀ k, (f1.coeff k).natDegree ≤ d1 - k)
    (hf2 : ∀ k, (f2.coeff k).natDegree ≤ d2 - k) :
    (Polynomial.resultant f1 f2 d1 d2).natDegree ≤ d1 * d2 := by
  rw [Polynomial.resultant, Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  have acv : (Equiv.Perm.sign σ • ∏ j : Fin (d1 + d2), f1.sylvester f2 d1 d2 (σ j) j).natDegree ≤
      (∏ j : Fin (d1 + d2), f1.sylvester f2 d1 d2 (σ j) j).natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  refine acv.trans ?_
  by_cases fl : (∏ j : Fin (d1 + d2), f1.sylvester f2 d1 d2 (σ j) j) = 0
  · rw [fl, Polynomial.natDegree_zero]; exact Nat.zero_le _
  have hnz : ∀ j : Fin (d1 + d2), f1.sylvester f2 d1 d2 (σ j) j ≠ 0 := by
    intro j hj
    apply fl
    exact Finset.prod_eq_zero (Finset.mem_univ j) hj
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  let li : Fin (d1 + d2) -> ℕ :=
    fun j => j.addCases (fun j1 => d2 + (j1 : ℕ)) (fun j2 => d1 + (j2 : ℕ))
  have abb : ∀ j : Fin (d1 + d2),
      (f1.sylvester f2 d1 d2 (σ j) j).natDegree + (σ j : ℕ) ≤ li j := by
    intro j
    have hnj := hnz j
    induction j using Fin.addCases with
    | left j1 =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc] at hnj ⊢
      split_ifs at hnj with kl
      · simp only [li, Fin.addCases_left, if_pos kl]
        have dp := hf2 ((σ (Fin.castAdd d2 j1) : ℕ) - (j1 : ℕ))
        omega
      · exact absurd rfl hnj
    | right j2 =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc] at hnj ⊢
      split_ifs at hnj with kl
      · simp only [li, Fin.addCases_right, if_pos kl]
        have dp := hf1 ((σ (Fin.natAdd d1 j2) : ℕ) - (j2 : ℕ))
        omega
      · exact absurd rfl hnj
  have ss : (∑ j : Fin (d1 + d2), (f1.sylvester f2 d1 d2 (σ j) j).natDegree) +
      (∑ j : Fin (d1 + d2), (σ j : ℕ)) ≤ ∑ j : Fin (d1 + d2), li j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => abb j
  have adf : (∑ j : Fin (d1 + d2), (σ j : ℕ)) = ∑ i : Fin (d1 + d2), (i : ℕ) :=
    Equiv.sum_comp σ (fun i : Fin (d1 + d2) => (i : ℕ))
  have xr : (∑ i : Fin (d1 + d2), (i : ℕ)) =
      (∑ j1 : Fin d1, (j1 : ℕ)) + (∑ j2 : Fin d2, (d1 + (j2 : ℕ))) := by
    rw [Fin.sum_univ_add]
    simp
  have aar : (∑ j : Fin (d1 + d2), li j) =
      d1 * d2 + ((∑ j1 : Fin d1, (j1 : ℕ)) + (∑ j2 : Fin d2, (d1 + (j2 : ℕ)))) := by
    rw [Fin.sum_univ_add]
    simp only [li, Fin.addCases_left, Fin.addCases_right, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  rw [adf, xr, aar] at ss
  omega
lemma kb {K : Type*} [Field K] [Infinite K]
    (G1 G2 : MvPolynomial (Fin 2) K) (h1 : G1 ≠ 0) (h2 : G2 ≠ 0)
    (bl : ∀ H : MvPolynomial (Fin 2) K, H ∣ G1 -> H ∣ G2 -> IsUnit H)
    (T : Fs (K × K))
    (hT : ∀ p ∈ T, MvPolynomial.eval ![p.1, p.2] G1 = 0 /\ MvPolynomial.eval ![p.1, p.2] G2 = 0) :
    T.card ≤ G1.totalDegree * G2.totalDegree := by
  let d1 := G1.totalDegree
  let d2 := G2.totalDegree
  let aaj : Fs K :=
    ((T ×ˢ T).filter (fun pq => pq.1.1 ≠ pq.2.1)).image
      (fun pq => (pq.1.2 - pq.2.2) / (pq.1.1 - pq.2.1))
  let bad : Fs K := aaj ∪ (topPoly G1).roots.toFinset ∪ (topPoly G2).roots.toFinset
  obtain ⟨c, hc_not_mem⟩ := Infinite.exists_notMem_finset bad
  have wa : c ∉ aaj := fun h =>
    hc_not_mem (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have wc : c ∉ (topPoly G1).roots.toFinset := fun h =>
    hc_not_mem (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have wb : c ∉ (topPoly G2).roots.toFinset := fun h =>
    hc_not_mem (Finset.mem_union_right _ h)
  have nd : (topPoly G1).eval c ≠ 0 := by
    intro h0
    apply wc
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (ii h1)).mpr h0)
  have qc : (topPoly G2).eval c ≠ 0 := by
    intro h0
    apply wb
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (ii h2)).mpr h0)
  let e : MvPolynomial (Fin 2) K ≃ₐ[K] Polynomial (Polynomial K) :=
    (shearAlgEquiv c).trans (toPP K)
  let f1 : Polynomial (Polynomial K) := e G1
  let f2 : Polynomial (Polynomial K) := e G2
  have fu : f1.coeff d1 = Polynomial.C ((topPoly G1).eval c) :=
    du c G1
  have kc : f2.coeff d2 = Polynomial.C ((topPoly G2).eval c) :=
    du c G2
  have jd : ∀ k, d1 < k -> f1.coeff k = 0 := fun k hk =>
    cv (shearAlgEquiv c G1)
      (lt_of_le_of_lt (bo c G1) hk)
  have jc : ∀ k, d2 < k -> f2.coeff k = 0 := fun k hk =>
    cv (shearAlgEquiv c G2)
      (lt_of_le_of_lt (bo c G2) hk)
  have yl : f1.natDegree = d1 := by
    apply le_antisymm
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr jd
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [fu]
      exact Polynomial.C_ne_zero.mpr nd
  have yk : f2.natDegree = d2 := by
    apply le_antisymm
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr jc
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [kc]
      exact Polynomial.C_ne_zero.mpr qc
  have rz : f1 ≠ 0 := fun h0 => h1 (e.injective (by simpa [f1] using h0))
  have ym : ∀ H : Polynomial (Polynomial K), H ∣ f1 -> H ∣ f2 -> IsUnit H := by
    intro H hH1 hH2
    have h1' : e.symm H ∣ G1 := by
      obtain ⟨q, hq⟩ := hH1
      refine ⟨e.symm q, ?_⟩
      have := congrArg e.symm hq
      simpa [f1, map_mul] using this
    have h2' : e.symm H ∣ G2 := by
      obtain ⟨q, hq⟩ := hH2
      refine ⟨e.symm q, ?_⟩
      have := congrArg e.symm hq
      simpa [f2, map_mul] using this
    have hu : IsUnit (e.symm H) := bl (e.symm H) h1' h2'
    simpa using hu.map e.toRingHom
  let R : Polynomial K := Polynomial.resultant f1 f2 d1 d2
  have hR_ne : R ≠ 0 := by
    let ι := algebraMap (Polynomial K) (FractionRing (Polynomial K))
    have ee : Function.Injective ι := IsFractionRing.injective _ _
    have vx := ex rz ym
    have sv := Polynomial.resultant_ne_zero (f1.map ι) (f2.map ι) vx
    rw [Polynomial.natDegree_map_eq_of_injective ee, Polynomial.natDegree_map_eq_of_injective ee,
      yl, yk, Polynomial.resultant_map_map] at sv
    intro hR0
    apply sv
    simp [R, hR0]
  have acc : R.natDegree ≤ d1 * d2 := by
    apply gt f1 f2 d1 d2
    · intro k
      exact (df (shearAlgEquiv c G1) k).trans
        (Nat.sub_le_sub_right (bo c G1) k)
    · intro k
      exact (df (shearAlgEquiv c G2) k).trans
        (Nat.sub_le_sub_right (bo c G2) k)
  let rm : K × K -> K := fun p => p.2 - c * p.1
  have tj : Set.InjOn rm (T : Set (K × K)) := by
    intro p hp q hq heq
    dsimp only [rm] at heq
    by_cases h1eq : p.1 = q.1
    · ext
      · exact h1eq
      · rw [h1eq] at heq; exact sub_left_inj.mp heq
    · exfalso
      apply wa
      refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hp, hq⟩, h1eq⟩, ?_⟩
      have xt : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr h1eq
      rw [div_eq_iff xt]
      linear_combination heq
  have ru : ∀ p ∈ T, R.eval (rm p) = 0 := by
    intro p hp
    let u := rm p
    let ev : Polynomial K →+* K := Polynomial.evalRingHom u
    have xg : (f1.map ev).natDegree = d1 := by
      apply le_antisymm
      · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
          rw [Polynomial.coeff_map, jd k hk, map_zero]
      · apply Polynomial.le_natDegree_of_ne_zero
        rw [Polynomial.coeff_map, fu]
        simpa [ev] using nd
    have xf : (f2.map ev).natDegree = d2 := by
      apply le_antisymm
      · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
          rw [Polynomial.coeff_map, jc k hk, map_zero]
      · apply Polynomial.le_natDegree_of_ne_zero
        rw [Polynomial.coeff_map, kc]
        simpa [ev] using qc
    have ue : (f1.map ev).eval p.1 = 0 := by
      change ((toPP K (shearAlgEquiv c G1)).map ev).eval p.1 = 0
      rw [mb, nv]
      have hu : u + c * p.1 = p.2 := by dsimp only [u, rm]; ring
      rw [hu]
      exact (hT p hp).1
    have uc : (f2.map ev).eval p.1 = 0 := by
      change ((toPP K (shearAlgEquiv c G2)).map ev).eval p.1 = 0
      rw [mb, nv]
      have hu : u + c * p.1 = p.2 := by dsimp only [u, rm]; ring
      rw [hu]
      exact (hT p hp).2
    have zm : f1.map ev ≠ 0 := by
      intro h0
      have := congrArg (fun q : Polynomial K => q.coeff d1) h0
      rw [Polynomial.coeff_zero, Polynomial.coeff_map, fu] at this
      exact nd (by simpa [ev] using this)
    have yc : ¬ IsCoprime (f1.map ev) (f2.map ev) := by
      intro hcp
      have hd1 : Polynomial.X - Polynomial.C p.1 ∣ f1.map ev :=
        Polynomial.dvd_iff_isRoot.mpr ue
      have hd2 : Polynomial.X - Polynomial.C p.1 ∣ f2.map ev :=
        Polynomial.dvd_iff_isRoot.mpr uc
      have aam : IsUnit (Polynomial.X - Polynomial.C p.1) := hcp.isUnit_of_dvd' hd1 hd2
      have hdeg0 : (Polynomial.X - Polynomial.C p.1).natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit aam
      rw [Polynomial.natDegree_X_sub_C] at hdeg0
      omega
    have acy : Polynomial.resultant (f1.map ev) (f2.map ev) d1 d2 = 0 := by
      rw [← xg, ← xf]
      exact Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl zm, yc⟩
    change ev R = 0
    rw [← Polynomial.resultant_map_map]
    exact acy
  have cz : (T.image rm).val ⊆ R.roots := by
    intro u hu
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    exact (Polynomial.mem_roots hR_ne).mpr (ru p hp)
  have cr := Polynomial.card_le_degree_of_subset_roots cz
  rw [Finset.card_image_of_injOn tj] at cr
  exact cr.trans acc
abbrev cc := MvPolynomial (Fin 2) ℝ
noncomputable def ar (F : cc) (p : ℝ × ℝ) : ℝ :=
  MvPolynomial.eval ![p.1, p.2] F
lemma cq (F : cc) : Continuous (ar F) := by
  apply (MvPolynomial.continuous_eval (p := F)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd
lemma dd {F G : cc} (hF : Irreducible F)
    (hnd : ¬ F ∣ G) (T : Fs (ℝ × ℝ))
    (hT : ∀ p ∈ T, ar F p = 0 /\ ar G p = 0) :
    T.card ≤ F.totalDegree * G.totalDegree := by
  refine kb F G hF.ne_zero (fun h => hnd (h ▸ dvd_zero F)) ?_ T hT
  intro H hHF hHG
  obtain ⟨Q, hQ⟩ := hHF
  rcases hF.isUnit_or_isUnit hQ with hH | hQunit
  · exact hH
  · have abx : Associated H F := ⟨hQunit.unit, by simpa using hQ.symm⟩
    exact (hnd (abx.dvd'.trans hHG)).elim
lemma dw {F G : cc} (hG : G ≠ 0)
    (h : G.totalDegree < F.totalDegree) : ¬ F ∣ G := by
  rintro ⟨Q, rfl⟩
  have hF : F ≠ 0 := left_ne_zero_of_mul hG
  have hQ : Q ≠ 0 := right_ne_zero_of_mul hG
  rw [MvPolynomial.totalDegree_mul_of_isDomain hF hQ] at h
  omega
noncomputable def affine (a b c : ℝ) : cc :=
  C a * X 0 + C b * X 1 + C c
lemma gq (a b c : ℝ) (p : ℝ × ℝ) :
    ar (affine a b c) p = a * p.1 + b * p.2 + c := by
  simp [ar, affine]
lemma oj (a b c : ℝ) : (affine a b c).totalDegree ≤ 1 := by
  unfold affine
  refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  all_goals exact (totalDegree_mul _ _).trans (by simp)
lemma nz {a b c : ℝ} (h : a ≠ 0 \/ b ≠ 0) : affine a b c ≠ 0 := by
  intro hz
  have eval_zero (p : ℝ × ℝ) : a * p.1 + b * p.2 + c = 0 := by
    rw [← gq, hz, ar, map_zero]
  have hc : c = 0 := by simpa using eval_zero (0, 0)
  have ha : a = 0 := by simpa [hc] using eval_zero (1, 0)
  have hb : b = 0 := by simpa [hc] using eval_zero (0, 1)
  exact h.elim (fun h => h ha) (fun h => h hb)
lemma fd (F : cc) (hF : F.totalDegree ≤ 1) :
    ∃ a b c : ℝ, F = affine a b c := by
  let e₀ : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let e₁ : Fin 2 →₀ ℕ := Finsupp.single 1 1
  refine ⟨coeff e₀ F, coeff e₁ F, coeff 0 F, ?_⟩
  have h0 : (0 : Fin 2 →₀ ℕ) ≠ e₀ := by
    intro h
    simpa [e₀] using congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
  have h1 : (0 : Fin 2 →₀ ℕ) ≠ e₁ := by
    intro h
    simpa [e₁] using congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
  have h01 : e₀ ≠ e₁ := by
    intro h
    simpa [e₀, e₁, Finsupp.single_eq_of_ne] using congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
  have he (d : Fin 2 →₀ ℕ) (hd : d ∈ F.support) : d = 0 \/ d = e₀ \/ d = e₁ := by
    have hh := Finset.le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 + e 1) hd
    rw [← an] at hh
    have he' : d 0 + d 1 ≤ 1 := hh.trans hF
    have abu : (d 0 = 0 /\ d 1 = 0) \/ (d 0 = 1 /\ d 1 = 0) \/ (d 0 = 0 /\ d 1 = 1) := by
      omega
    rcases abu with h | h | h
    · left
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
    · right; left
      ext i
      fin_cases i
      · simpa [e₀] using h.1
      · simpa [e₀, Finsupp.single_eq_of_ne] using h.2
    · right; right
      ext i
      fin_cases i
      · simpa [e₁, Finsupp.single_eq_of_ne] using h.1
      · simpa [e₁] using h.2
  ext d
  have ha (a : ℝ) (i : Fin 2) : C a * X i = monomial (Finsupp.single i 1) a := by
    simpa using (C_mul_X_pow_eq_monomial (s := i) (a := a) (n := 1))
  unfold affine
  rw [ha, ha]
  change coeff d F = coeff d (monomial e₀ (coeff e₀ F) +
    monomial e₁ (coeff e₁ F) + C (coeff 0 F))
  simp only [coeff_add, coeff_monomial, coeff_C]
  rcases eq_or_ne d 0 with rfl | hd0
  · simp [h0.symm, h1.symm]
  rcases eq_or_ne d e₀ with rfl | hd₀
  · simp [h0, h01.symm]
  rcases eq_or_ne d e₁ with rfl | hd₁
  · simp [h1, h01]
  have hd : d ∉ F.support := fun h => (he d h).elim hd0 fun h => h.elim hd₀ hd₁
  simp [hd0.symm, hd₀.symm, hd₁.symm, notMem_support_iff.mp hd]
lemma dh {F : cc} (hF : Irreducible F) (dp : 1 < F.totalDegree)
    {a b c : ℝ} (hab : a ≠ 0 \/ b ≠ 0) (T : Fs (ℝ × ℝ))
    (hT : ∀ p ∈ T, ar F p = 0 /\ a * p.1 + b * p.2 + c = 0) :
    T.card ≤ F.totalDegree := by
  have hL := oj a b c
  have hnd := dw (nz (c := c) hab) (hL.trans_lt dp)
  have h := dd hF hnd T fun p hp => ⟨(hT p hp).1, by
    rw [gq]; exact (hT p hp).2⟩
  exact h.trans (by simpa using Nat.mul_le_mul_left F.totalDegree hL)
noncomputable def translate (v : ℝ × ℝ) (F : cc) : cc :=
  MvPolynomial.aeval (fun i => X i + C (![v.1, v.2] i)) F
lemma ig (v : ℝ × ℝ) (F : cc) (p : ℝ × ℝ) :
    ar (translate v F) p = ar F (p + v) := by
  have vk :
      (MvPolynomial.eval ![p.1, p.2]).comp
          (MvPolynomial.aeval (fun i => X i + C (![v.1, v.2] i))).toRingHom =
        MvPolynomial.eval ![(p + v).1, (p + v).2] := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; fin_cases i <;> simp
  exact RingHom.congr_fun vk F
lemma lj (v : ℝ × ℝ) (F : cc) :
    (translate v F).totalDegree ≤ F.totalDegree :=
  ip _ (fun i => (totalDegree_add _ _).trans (by simp)) F
lemma kp {F : cc} (hF : Irreducible F) (dp : 1 < F.totalDegree)
    {p v : ℝ × ℝ} (hp : ar F p = 0) (hv : v ≠ 0) :
    ¬ F ∣ translate v F := by
  rintro ⟨G, hG⟩
  have hz (n : ℕ) : ar F (p.1 + (n : ℝ) * v.1, p.2 + (n : ℝ) * v.2) = 0 := by
    induction n with
    | zero => simpa using hp
    | succ n ih =>
      have he :
          (p.1 + (n : ℝ) * v.1, p.2 + (n : ℝ) * v.2) + v =
            (p.1 + ((n + 1 : ℕ) : ℝ) * v.1, p.2 + ((n + 1 : ℕ) : ℝ) * v.2) := by
        ext <;> simp <;> ring
      rw [← he, ← ig, hG, ar, map_mul, show
        MvPolynomial.eval ![p.1 + (n : ℝ) * v.1, p.2 + (n : ℝ) * v.2] F = 0 from ih, zero_mul]
  let f (n : ℕ) : ℝ × ℝ := (p.1 + (n : ℝ) * v.1, p.2 + (n : ℝ) * v.2)
  have hnv : v.1 ≠ 0 \/ v.2 ≠ 0 := by
    by_contra! h
    exact hv (Prod.ext h.1 h.2)
  have hi : Function.Injective f := by
    intro x y he
    have hf : (x : ℝ) = y := by
      rcases hnv with hv | hv
      · apply mul_right_cancel₀ hv
        exact add_left_cancel (congrArg Prod.fst he)
      · apply mul_right_cancel₀ hv
        exact add_left_cancel (congrArg Prod.snd he)
    exact_mod_cast hf
  let T := (Finset.range (F.totalDegree + 1)).image f
  have hT := dh hF dp (a := v.2) (b := -v.1) (c := v.1 * p.2 - v.2 * p.1)
    (hnv.symm.imp_right (fun h => neg_ne_zero.mpr h)) T (by
      intro q hq
      obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨hz n, by dsimp [f]; ring⟩)
  simp [T, Finset.card_image_of_injective _ hi] at hT
noncomputable def horizontalSlice (F : cc) (y : ℝ) : Polynomial ℝ :=
  (toPP ℝ F).map (Polynomial.evalRingHom y)
lemma bd (F : cc) (x y : ℝ) :
    (horizontalSlice F y).eval x = ar F (x, y) :=
  mb F x y
lemma gh {F : cc} (hF : Irreducible F)
    (dp : 1 < F.totalDegree) (y : ℝ) : horizontalSlice F y ≠ 0 := by
  intro hz
  let f (n : ℕ) : ℝ × ℝ := ((n : ℝ), y)
  have ee : Function.Injective f := by
    intro a b hab
    have hc : (a : ℝ) = b := congrArg Prod.fst hab
    exact_mod_cast hc
  let T := (Finset.range (F.totalDegree + 1)).image f
  have hT := dh hF dp (a := 0) (b := 1) (c := -y)
    (Or.inr one_ne_zero) T (by
      intro p hp
      obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp hp
      refine ⟨?_, by simp [f]⟩
      change ar F ((n : ℝ), y) = 0
      rw [← bd, hz, Polynomial.eval_zero])
  simp [T, Finset.card_image_of_injective _ ee] at hT
lemma pu (F : cc) :
    toPP ℝ (pderiv 0 F) = (toPP ℝ F).derivative := by
  induction F using MvPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial d a =>
    rw [pderiv_monomial, dt, dt, Polynomial.derivative_monomial]
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), Nat.sub_zero]
    rw [← Polynomial.C_eq_natCast, Polynomial.monomial_mul_C]
lemma dl (F : cc) (y : ℝ) :
    (horizontalSlice F y).derivative = horizontalSlice (pderiv 0 F) y := by
  simp [horizontalSlice, Polynomial.derivative_map, pu]
lemma ln {F : cc} (dp : 0 < F.totalDegree) :
    (pderiv 0 F).totalDegree < F.totalDegree := by
  rw [an]
  refine lt_of_le_of_lt (Finset.sup_le ?_) (Nat.sub_lt dp (by decide : 0 < 1))
  intro e he
  have hc : coeff (e + Finsupp.single 0 1) F ≠ 0 := by
    intro h
    exact (mem_support_iff.mp he) (by rw [coeff_pderiv, h, zero_mul])
  have hd := le_totalDegree (mem_support_iff.mpr hc)
  rw [gj] at hd
  simp [Finsupp.add_apply, Finsupp.single_eq_of_ne] at hd
  omega
lemma mw {F : cc} (hF : Irreducible F)
    (dp : 1 < F.totalDegree) {p : ℝ × ℝ} (hp : ar F p = 0) : pderiv 0 F ≠ 0 := by
  intro hz
  let f := horizontalSlice F p.2
  have hf : f.derivative = 0 := by
    change (horizontalSlice F p.2).derivative = 0
    rw [dl, hz]
    simp [horizontalSlice]
  have hr : f.eval p.1 = 0 := by simpa [f, bd] using hp
  have hC := Polynomial.eq_C_of_derivative_eq_zero hf
  have hc : f.coeff 0 = 0 := by rwa [hC, Polynomial.eval_C] at hr
  exact gh hF dp p.2 (by simpa only [hc, map_zero] using hC)
lemma ma {f : ℝ -> ℝ} (hf : Continuous f) {l y : ℝ}
    (hly : l < y) (hy : f y < 0) : ∃ z ∈ Set.Ioo l y, f z < 0 := by
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hf.continuousAt (-f y) (by linarith)
  let e := min δ (y - l) / 2
  have he : 0 < e := half_pos (lt_min hδ (sub_pos.mpr hly))
  have heδ : e < δ := by have := min_le_left δ (y - l); dsimp [e]; linarith
  have hel : e < y - l := by have := min_le_right δ (y - l); dsimp [e]; linarith
  refine ⟨y - e, ⟨by linarith, by linarith⟩, ?_⟩
  have h := hclose (x := y - e) (by simpa [Real.dist_eq, abs_of_nonneg he.le] using heδ :
    dist (y - e) y < δ)
  rw [Real.dist_eq, abs_lt] at h
  linarith [h.2]
lemma gw {f : Polynomial ℝ} {a l u : ℝ}
    (hla : l < a) (hau : a < u) (ha : f.eval a = 0) (hd : f.derivative.eval a ≠ 0) :
    ∃ x ∈ Set.Ioo l u, ∃ y ∈ Set.Ioo l u, x ≤ y /\ f.eval x * f.eval y < 0 := by
  obtain ⟨g, hg⟩ := Polynomial.dvd_iff_isRoot.mpr ha
  have hga : g.eval a ≠ 0 := by
    intro hz
    exact hd (by simp [hg, Polynomial.derivative_mul, hz])
  let h (e : ℝ) := g.eval (a - e) * g.eval (a + e)
  have hh : Continuous h := by
    exact (g.continuous.comp (continuous_const.sub continuous_id)).mul
      (g.continuous.comp (continuous_const.add continuous_id))
  have h0 : 0 < h 0 := by simpa [h] using mul_self_pos.mpr hga
  have hh0 : ContinuousAt h 0 := hh.continuousAt
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hh0 (h 0) h0
  let e := min δ (min (a - l) (u - a)) / 2
  have he : 0 < e := half_pos (lt_min hδ (lt_min (sub_pos.mpr hla) (sub_pos.mpr hau)))
  have heδ : e < δ := by
    have := min_le_left δ (min (a - l) (u - a))
    dsimp [e]
    linarith
  have hel : e < a - l := by
    have := (min_le_right δ _).trans (min_le_left (a - l) (u - a))
    dsimp [e]
    linarith
  have heu : e < u - a := by
    have := (min_le_right δ _).trans (min_le_right (a - l) (u - a))
    dsimp [e]
    linarith
  have iz : 0 < h e := by
    have ht := hclose (x := e) (by simpa [Real.dist_eq, abs_of_pos he] using heδ)
    rw [Real.dist_eq, abs_lt] at ht
    linarith [ht.1]
  refine ⟨a - e, ⟨by linarith, by linarith⟩, a + e, ⟨by linarith, by linarith⟩, by linarith, ?_⟩
  have heq : f.eval (a - e) * f.eval (a + e) = -(e ^ 2) * h e := by
    simp only [hg, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, h]
    ring
  rw [heq]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos he)) iz
lemma mf (F : cc) (l u b t : ℝ)
    (hne : ∃ p ∈ (Set.Icc l u ×ˢ Set.Icc b t), ar F p = 0) :
    ∃ p ∈ (Set.Icc l u ×ˢ Set.Icc b t), ar F p = 0 /\
      (p.1 = l \/ p.1 = u \/ p.2 = b \/ p.2 = t \/ ar (pderiv 0 F) p = 0) := by
  let Z := (Set.Icc l u ×ˢ Set.Icc b t) ∩ {p | ar F p = 0}
  have vz : IsCompact Z :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_singleton.preimage (cq F))
  have hZ : Z.Nonempty := by
    obtain ⟨p, hp, hz⟩ := hne
    exact ⟨p, hp, hz⟩
  obtain ⟨p, hp, hmin⟩ := vz.exists_isMinOn hZ continuous_snd.continuousOn
  have ql : p ∈ (Set.Icc l u ×ˢ Set.Icc b t) := hp.1
  have va : ar F p = 0 := hp.2
  refine ⟨p, ql, va, ?_⟩
  by_contra! h
  have hxlo : l < p.1 := lt_of_le_of_ne ql.1.1 (Ne.symm h.1)
  have hxhi : p.1 < u := lt_of_le_of_ne ql.1.2 h.2.1
  have hylo : b < p.2 := lt_of_le_of_ne ql.2.1 (Ne.symm h.2.2.1)
  obtain ⟨a, ha, c, hc, hac, hop⟩ := gw hxlo hxhi
    (by simpa only [bd] using va : (horizontalSlice F p.2).eval p.1 = 0)
    (by simpa only [dl, bd] using h.2.2.2.2)
  let g (y : ℝ) := ar F (a, y) * ar F (c, y)
  have hg : Continuous g := (cq F |>.comp (continuous_const.prodMk continuous_id)).mul
    (cq F |>.comp (continuous_const.prodMk continuous_id))
  have hgp : g p.2 < 0 := by simpa only [bd] using hop
  obtain ⟨y, hy, hgy⟩ := ma hg hylo hgp
  have hfx : ContinuousOn (fun x => ar F (x, y)) (Set.Icc a c) :=
    ((cq F).comp (continuous_id.prodMk continuous_const)).continuousOn
  have hz : (0 : ℝ) ∈ (fun x => ar F (x, y)) '' Set.Icc a c := by
    rcases mul_neg_iff.mp hgy with hsgn | hsgn
    · exact intermediate_value_Icc' hac hfx ⟨hsgn.2.le, hsgn.1.le⟩
    · exact intermediate_value_Icc hac hfx ⟨hsgn.1.le, hsgn.2.le⟩
  obtain ⟨x, hx, na⟩ := hz
  have hp' : (x, y) ∈ Z :=
    ⟨⟨⟨ha.1.le.trans hx.1, hx.2.trans hc.2.le⟩, ⟨hy.1.le, hy.2.le.trans ql.2.2⟩⟩, na⟩
  exact (not_lt_of_ge (hmin hp')) hy.2
def gp (S : ℝ) (v : ℤ × ℤ) : Prop :=
  0 ≤ (v.1 : ℝ) /\ (v.1 : ℝ) ≤ S /\ 0 ≤ (v.2 : ℝ) /\ (v.2 : ℝ) ≤ S
def pt (S M : ℝ) (X : Fs (ℤ × ℤ)) : Prop :=
  ∃ (d : ℕ) (m b : ℤ) (Y : Fs (ℤ × ℤ)),
    0 < d /\ Nat.Coprime m.natAbs d /\ Y ⊆ X /\ M < (Y.card : ℝ) /\
    (∀ v ∈ Y, (d : ℤ) * v.2 = m * v.1 + b) /\
    (d : ℝ) ≤ 2 * S / (Y.card : ℝ) /\ |(m : ℝ)| ≤ 2 * S / (Y.card : ℝ) /\
    |(b : ℝ)| ≤ 4 * S ^ 2 / (Y.card : ℝ)
lemma pt.mono {S M : ℝ} {Y X : Fs (ℤ × ℤ)} (h : pt S M Y) (cz : Y ⊆ X) :
    pt S M X := by
  obtain ⟨d, m, b, U, hd, hc, hU, hrest⟩ := h
  exact ⟨d, m, b, U, hd, hc, hU.trans cz, hrest⟩
lemma mx {Y : Fs (ℤ × ℤ)} {S M a b : ℝ}
    (hM : 1 ≤ M) (hY : M < (Y.card : ℝ))
    (hbox : ∀ v ∈ Y, gp S v) (ee : Set.InjOn Prod.fst (Y : Set (ℤ × ℤ)))
    (hgraph : ∀ v ∈ Y, (v.2 : ℝ) = a * (v.1 : ℝ) + b) : pt S M Y := by
  have hn : 1 < Y.card := by exact_mod_cast hM.trans_lt hY
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hn
  have hqx : (q.1 : ℝ) - (p.1 : ℝ) ≠ 0 := by
    refine sub_ne_zero.mpr ?_
    intro h
    exact hpq (ee hp hq (by exact_mod_cast h.symm))
  let r : ℚ := ((q.2 : ℚ) - (p.2 : ℚ)) / ((q.1 : ℚ) - (p.1 : ℚ))
  let d := r.den
  let m := r.num
  let c : ℤ := (d : ℤ) * p.2 - m * p.1
  have hd : 0 < d := r.den_pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have bl : Nat.Coprime m.natAbs d := r.reduced
  have hra : (r : ℝ) = a := by
    simp only [r, Rat.cast_div, Rat.cast_sub, Rat.cast_intCast]
    exact (div_eq_iff hqx).mpr (by linarith only [hgraph p hp, hgraph q hq])
  have ham : a * (d : ℝ) = (m : ℝ) := by
    rw [← hra, Rat.cast_def]
    exact div_mul_cancel₀ _ hdR.ne'
  have ez (v : ℤ × ℤ) (hv : v ∈ Y) :
      (d : ℤ) * (v.2 - p.2) = m * (v.1 - p.1) := by
    have hz : (v.2 : ℝ) - (p.2 : ℝ) = a * ((v.1 : ℝ) - (p.1 : ℝ)) := by
      linarith only [hgraph p hp, hgraph v hv]
    have hr : (d : ℝ) * ((v.2 : ℝ) - (p.2 : ℝ)) = (m : ℝ) * ((v.1 : ℝ) - (p.1 : ℝ)) := by
      rw [hz, ← mul_assoc, mul_comm (d : ℝ) a, ham]
    exact_mod_cast hr
  have bl' : IsCoprime (d : ℤ) m := Int.isCoprime_iff_gcd_eq_one.mpr (by
    simpa [Int.gcd, Nat.Coprime] using bl.symm)
  obtain ⟨A, B, hAB⟩ := bl'
  let k (v : ℤ × ℤ) := A * (v.1 - p.1) + B * (v.2 - p.2)
  have hkx (v : ℤ × ℤ) (hv : v ∈ Y) :
      (d : ℤ) * k v = v.1 - p.1 := by
    dsimp [k]
    linear_combination (v.1 - p.1) * hAB + B * ez v hv
  have hky (v : ℤ × ℤ) (hv : v ∈ Y) :
      m * k v = v.2 - p.2 := by
    dsimp [k]
    linear_combination (v.2 - p.2) * hAB - A * ez v hv
  have hki : Set.InjOn k (Y : Set (ℤ × ℤ)) := by
    intro u hu v hv he
    apply ee hu hv
    have h := hkx u hu
    rw [he, hkx v hv] at h
    omega
  let K := Y.image k
  have hKn : K.Nonempty := ⟨k p, mem_image_of_mem k hp⟩
  let lo := K.min' hKn
  let hi := K.max' hKn
  have hlo : lo ∈ K := K.min'_mem hKn
  have hhi : hi ∈ K := K.max'_mem hKn
  have hKsub : K ⊆ Finset.Icc lo hi := fun z hz =>
    Finset.mem_Icc.mpr ⟨K.min'_le z hz, K.le_max' z hz⟩
  have uv := Finset.card_le_card hKsub
  rw [Int.card_Icc, show K.card = Y.card from Finset.card_image_of_injOn hki] at uv
  have aal : 0 ≤ hi + 1 - lo := by
    have hh : lo ≤ hi := K.min'_le _ hhi
    omega
  have aav : (Y.card : ℤ) ≤ hi + 1 - lo := by
    exact (Int.toNat_of_nonneg aal) ▸ (Int.ofNat_le.mpr uv)
  have hspanR : (Y.card : ℝ) ≤ (hi : ℝ) + 1 - (lo : ℝ) := by exact_mod_cast aav
  let ou : ℝ := (hi : ℝ) - (lo : ℝ)
  have hY2 : (2 : ℝ) ≤ Y.card := by exact_mod_cast hn
  have qs : (Y.card : ℝ) / 2 ≤ ou := by dsimp [ou]; linarith
  have aaw : 0 ≤ ou := by linarith
  obtain ⟨u, hu, hku⟩ := Finset.mem_image.mp hlo
  obtain ⟨v, hv, hkv⟩ := Finset.mem_image.mp hhi
  have hdx : (d : ℝ) * ou = (v.1 : ℝ) - (u.1 : ℝ) := by
    have hZ : (d : ℤ) * (hi - lo) = v.1 - u.1 := by
      rw [← hku, ← hkv]
      linarith only [hkx u hu, hkx v hv]
    dsimp [ou]
    exact_mod_cast hZ
  have hmy : (m : ℝ) * ou = (v.2 : ℝ) - (u.2 : ℝ) := by
    have hZ : m * (hi - lo) = v.2 - u.2 := by
      rw [← hku, ← hkv]
      linarith only [hky u hu, hky v hv]
    dsimp [ou]
    exact_mod_cast hZ
  have hdu : (d : ℝ) * ou ≤ S := by
    rw [hdx]
    linarith only [(hbox u hu).1, (hbox v hv).2.1]
  have hmu : |(m : ℝ)| * ou ≤ S := by
    rw [← abs_of_nonneg aaw, ← abs_mul, hmy]
    refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · linarith only [(hbox u hu).2.2.1, (hbox v hv).2.2.2]
    · linarith only [(hbox v hv).2.2.1, (hbox u hu).2.2.2]
  have oo : 0 < (Y.card : ℝ) := by linarith
  have hdb : (d : ℝ) ≤ 2 * S / (Y.card : ℝ) := by
    refine (le_div_iff₀ oo).mpr ?_
    linarith only [mul_le_mul_of_nonneg_left qs hdR.le, hdu]
  have hmb : |(m : ℝ)| ≤ 2 * S / (Y.card : ℝ) := by
    refine (le_div_iff₀ oo).mpr ?_
    linarith only [mul_le_mul_of_nonneg_left qs (abs_nonneg (m : ℝ)), hmu]
  refine ⟨d, m, c, Y, hd, bl, fun _ hv => hv, hY, ?_, hdb, hmb, ?_⟩
  · intro v hv
    dsimp [c]
    linarith only [ez v hv]
  · have hp0 := hbox p hp
    have hS0 : 0 ≤ S := hp0.1.trans hp0.2.1
    calc
      |(c : ℝ)| = |(d : ℝ) * (p.2 : ℝ) - (m : ℝ) * (p.1 : ℝ)| := by push_cast [c]; rfl
      _ ≤ |(d : ℝ) * (p.2 : ℝ)| + |(m : ℝ) * (p.1 : ℝ)| := abs_sub _ _
      _ = (d : ℝ) * (p.2 : ℝ) + |(m : ℝ)| * (p.1 : ℝ) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hdR.le, abs_of_nonneg hp0.2.2.1,
          abs_of_nonneg hp0.1]
      _ ≤ (2 * S / (Y.card : ℝ)) * S + (2 * S / (Y.card : ℝ)) * S :=
        add_le_add (mul_le_mul hdb hp0.2.2.2 hp0.2.2.1 (by positivity))
          (mul_le_mul hmb hp0.2.1 hp0.1 (by positivity))
      _ = 4 * S ^ 2 / (Y.card : ℝ) := by ring
noncomputable def latticeCast (p : ℤ × ℤ) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))
lemma dk : Function.Injective latticeCast := by
  intro p q h
  apply Prod.ext
  · have hx : (p.1 : ℝ) = (q.1 : ℝ) := congrArg Prod.fst h
    exact_mod_cast hx
  · have hy : (p.2 : ℝ) = (q.2 : ℝ) := congrArg Prod.snd h
    exact_mod_cast hy
lemma ls : latticeCast 0 = 0 := by
  ext <;> simp [latticeCast]
lemma mh (p q : ℤ × ℤ) :
    latticeCast (p - q) = latticeCast p - latticeCast q := by
  ext <;> simp [latticeCast]
lemma mu {F : cc} {X : Fs (ℤ × ℤ)} {S M : ℝ}
    (hF : F ≠ 0) (dp : F.totalDegree ≤ 1) (hM : 1 ≤ M) (cr : M < (X.card : ℝ))
    (hbox : ∀ v ∈ X, gp S v) (ee : Set.InjOn Prod.fst (X : Set (ℤ × ℤ)))
    (hvan : ∀ v ∈ X, ar F (latticeCast v) = 0) : pt S M X := by
  obtain ⟨a, b, c, rfl⟩ := fd F dp
  have hn : 1 < X.card := by exact_mod_cast hM.trans_lt cr
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hn
  have ey (v : ℤ × ℤ) (hv : v ∈ X) :
      a * (v.1 : ℝ) + b * (v.2 : ℝ) + c = 0 := by
    simpa only [gq, latticeCast] using hvan v hv
  have hb : b ≠ 0 := by
    intro hb
    have hp' := ey p hp
    have hq' := ey q hq
    have hne : (p.1 : ℝ) - (q.1 : ℝ) ≠ 0 := by
      refine sub_ne_zero.mpr ?_
      intro h
      exact hpq (ee hp hq (by exact_mod_cast h))
    have ha : a = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_right hne
      rw [hb] at hp' hq'
      linarith only [hp', hq']
    have hc : c = 0 := by simpa [ha, hb] using hp'
    exact hF (by simp [affine, ha, hb, hc])
  apply mx (a := -a / b) (b := -c / b) hM cr hbox ee
  intro v hv
  rw [div_mul_eq_mul_div, ← add_div, eq_div_iff hb]
  linarith only [ey v hv]
def uh (T : ℕ) (i : ℤ) : Set ℝ :=
  Set.Icc ((i : ℝ) * (T : ℝ)) (((i : ℝ) + 1) * (T : ℝ))
def uf (T : ℕ) (i : ℤ × ℤ) : Set (ℝ × ℝ) :=
  uh T i.1 ×ˢ uh T i.2
noncomputable def gridIndex (T : ℕ) (p : ℝ × ℝ) : ℤ × ℤ :=
  (⌊p.1 / (T : ℝ)⌋, ⌊p.2 / (T : ℝ)⌋)
lemma iy {T : ℕ} (hT : (0 : ℝ) < T) (x : ℝ) :
    x ∈ uh T ⌊x / (T : ℝ)⌋ :=
  ⟨(le_div_iff₀ hT).mp (Int.floor_le _), ((div_lt_iff₀ hT).mp (Int.lt_floor_add_one _)).le⟩
lemma cx {T : ℕ} (hT : (0 : ℝ) < T) (p : ℝ × ℝ) :
    p ∈ uf T (gridIndex T p) :=
  ⟨iy hT p.1, iy hT p.2⟩
lemma fp {T : ℕ} (hT : (0 : ℝ) < T) {x : ℝ} {i : ℤ}
    (hx : x ∈ uh T i) : i ∈ Finset.Icc (⌊x / (T : ℝ)⌋ - 1) ⌊x / (T : ℝ)⌋ := by
  refine Finset.mem_Icc.mpr ⟨?_, Int.le_floor.mpr ((le_div_iff₀ hT).mpr hx.1)⟩
  have hh : ((⌊x / (T : ℝ)⌋ : ℤ) : ℝ) ≤ (i : ℝ) + 1 :=
    (Int.floor_le _).trans ((div_le_iff₀ hT).mpr hx.2)
  have hz : ⌊x / (T : ℝ)⌋ ≤ i + 1 := by exact_mod_cast hh
  omega
lemma iq {T : ℕ} {i : ℤ} {x y : ℝ}
    (hx : x ∈ uh T i) (hy : y ∈ uh T i) : |x - y| ≤ (T : ℝ) := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · linarith only [hx.2, hy.1]
  · linarith only [hy.2, hx.1]
lemma ix {F : cc} (hF : Irreducible F)
    (dp : 1 < F.totalDegree) {p₀ : ℝ × ℝ} (hp₀ : ar F p₀ = 0)
    {T : ℕ} (hT : (0 : ℝ) < T) {N : ℤ} (hN : 0 ≤ N)
    (E : Fs (ℤ × ℤ)) (hE : E ⊆ (Finset.Icc 0 N ×ˢ Finset.Icc 0 N))
    (ey : ∀ i ∈ E, ∃ p ∈ uf T i, ar F p = 0) :
    E.card ≤ 4 * (2 * (N.toNat + 2) * F.totalDegree + F.totalDegree ^ 2) := by
  have hw (i : {i // i ∈ E}) : ∃ p ∈ uf T i.1, ar F p = 0 /\
      (p.1 = (i.1.1 : ℝ) * T \/ p.1 = ((i.1.1 : ℝ) + 1) * T \/
       p.2 = (i.1.2 : ℝ) * T \/ p.2 = ((i.1.2 : ℝ) + 1) * T \/ ar (pderiv 0 F) p = 0) :=
    mf F _ _ _ _ (ey i.1 i.2)
  choose f hf using hw
  let P := E.attach.image f
  let B := Finset.Icc (0 : ℤ) (N + 1)
  let V (i : ℤ) := P.filter (fun p => p.1 = (i : ℝ) * T)
  let H (i : ℤ) := P.filter (fun p => p.2 = (i : ℝ) * T)
  let C₀ := P.filter (fun p => ar (pderiv 0 F) p = 0)
  have hP (p : ℝ × ℝ) (hp : p ∈ P) : ar F p = 0 := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    exact (hf i).2.1
  have hB (i : ℤ) (hi : i ∈ Finset.Icc (0 : ℤ) N) : i ∈ B /\ i + 1 ∈ B := by
    obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hi
    exact ⟨Finset.mem_Icc.mpr ⟨hl, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hPsub : P ⊆ (B.biUnion V ∪ B.biUnion H) ∪ C₀ := by
    intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp (hE i.2)
    rcases (hf i).2.2 with he | he | he | he | he
    · exact mem_union_left _ (mem_union_left _
        (mem_biUnion.mpr ⟨i.1.1, (hB _ hi).1, mem_filter.mpr ⟨hp, he⟩⟩))
    · exact mem_union_left _ (mem_union_left _
        (mem_biUnion.mpr ⟨i.1.1 + 1, (hB _ hi).2, mem_filter.mpr ⟨hp, by push_cast; exact he⟩⟩))
    · exact mem_union_left _ (mem_union_right _
        (mem_biUnion.mpr ⟨i.1.2, (hB _ hj).1, mem_filter.mpr ⟨hp, he⟩⟩))
    · exact mem_union_left _ (mem_union_right _
        (mem_biUnion.mpr ⟨i.1.2 + 1, (hB _ hj).2, mem_filter.mpr ⟨hp, by push_cast; exact he⟩⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hp, he⟩)
  have hV (i : ℤ) : (V i).card ≤ F.totalDegree := by
    refine dh hF dp (a := 1) (b := 0) (c := -((i : ℝ) * T))
      (Or.inl one_ne_zero) _ ?_
    intro p hp
    obtain ⟨kl, he⟩ := mem_filter.mp hp
    exact ⟨hP p kl, by simp [he]⟩
  have hH (i : ℤ) : (H i).card ≤ F.totalDegree := by
    refine dh hF dp (a := 0) (b := 1) (c := -((i : ℝ) * T))
      (Or.inr one_ne_zero) _ ?_
    intro p hp
    obtain ⟨kl, he⟩ := mem_filter.mp hp
    exact ⟨hP p kl, by simp [he]⟩
  have aah := ln (by omega : 0 < F.totalDegree)
  have hnd := dw (mw hF dp hp₀) aah
  have hC₀ : C₀.card ≤ F.totalDegree ^ 2 := by
    refine (dd hF hnd C₀ (fun p hp => ?_)).trans ?_
    · obtain ⟨kl, hz⟩ := mem_filter.mp hp
      exact ⟨hP p kl, hz⟩
    · rw [pow_two]
      exact Nat.mul_le_mul_left _ aah.le
  have hBC : B.card = N.toNat + 2 := by
    rw [Int.card_Icc]
    omega
  have uo (L : ℤ -> Fs (ℝ × ℝ)) (hL : ∀ i, (L i).card ≤ F.totalDegree) :
      (B.biUnion L).card ≤ (N.toNat + 2) * F.totalDegree := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      ∑ i ∈ B, (L i).card ≤ ∑ _i ∈ B, F.totalDegree := Finset.sum_le_sum fun i _ => hL i
      _ = (N.toNat + 2) * F.totalDegree := by simp [hBC]
  have hPL : P.card ≤ 2 * (N.toNat + 2) * F.totalDegree + F.totalDegree ^ 2 := by
    have hu := (Finset.card_le_card hPsub).trans (Finset.card_union_le _ _)
    have hu' := Finset.card_union_le (B.biUnion V) (B.biUnion H)
    have hV' := uo V hV
    have hH' := uo H hH
    linarith only [hu, hu', hV', hH', hC₀]
  have hEfib (p : ℝ × ℝ) : (E.attach.filter (fun i => f i = p)).card ≤ 4 := by
    let I (x : ℝ) := Finset.Icc (⌊x / (T : ℝ)⌋ - 1) ⌊x / (T : ℝ)⌋
    have hI (x : ℝ) : (I x).card = 2 := by
      dsimp only [I]
      rw [Int.card_Icc]
      omega
    have cr := Finset.card_le_card_of_injOn
      (s := E.attach.filter (fun i => f i = p)) (t := I p.1 ×ˢ I p.2)
      Subtype.val (by
        intro i hi
        have hfp := (mem_filter.mp hi).2
        have hm := (hf i).1
        rw [hfp] at hm
        exact Finset.mem_product.mpr ⟨fp hT hm.1, fp hT hm.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
    simpa [hI] using cr
  have hEP : E.card ≤ 4 * P.card := by
    have he := Finset.card_eq_sum_card_fiberwise (s := E.attach) (t := P) (f := f)
      (fun i hi => mem_image_of_mem f hi)
    rw [Finset.card_attach] at he
    calc
      E.card = ∑ p ∈ P, (E.attach.filter (fun i => f i = p)).card := he
      _ ≤ ∑ _p ∈ P, 4 := Finset.sum_le_sum fun p _ => hEfib p
      _ = 4 * P.card := by simp [Nat.mul_comm]
  exact hEP.trans (Nat.mul_le_mul_left _ hPL)
lemma kj {F : cc} (hF : Irreducible F)
    (dp : 1 < F.totalDegree) {p₀ : ℝ × ℝ} (hp₀ : ar F p₀ = 0)
    {T : ℕ} (hT : (0 : ℝ) < T) {N : ℤ} (hN : 0 ≤ N)
    (X : Fs (ℤ × ℤ))
    (hidx : ∀ p ∈ X, gridIndex T (latticeCast p) ∈ (Finset.Icc 0 N ×ˢ Finset.Icc 0 N))
    (ey : ∀ p ∈ X, ar F (latticeCast p) = 0) :
    X.card ≤ 4 * (2 * (N.toNat + 2) * F.totalDegree + F.totalDegree ^ 2) +
      (2 * T + 1) ^ 2 * F.totalDegree ^ 2 := by
  let idx (p : ℤ × ℤ) := gridIndex T (latticeCast p)
  let E := X.image idx
  have hE : E ⊆ (Finset.Icc 0 N ×ˢ Finset.Icc 0 N) := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
    exact hidx p hp
  have hEc := ix hF dp hp₀ hT hN E hE (by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
    exact ⟨latticeCast p, cx hT _, ey p hp⟩)
  let rep (i : ℤ × ℤ) := if hi : i ∈ E then (mem_image.mp hi).choose else 0
  have acz (i : ℤ × ℤ) (hi : i ∈ E) : rep i ∈ X /\ idx (rep i) = i := by
    simpa only [rep, dif_pos hi] using (mem_image.mp hi).choose_spec
  let Δ (p : ℤ × ℤ) := p - rep (idx p)
  let J := Finset.Icc (-(T : ℤ)) (T : ℤ)
  let A := J ×ˢ J
  have xe : Set.MapsTo Δ (X : Set (ℤ × ℤ)) (A : Set (ℤ × ℤ)) := by
    intro p hp
    have hq := (acz (idx p) (mem_image_of_mem idx hp)).2
    have hp' : latticeCast p ∈ uf T (idx p) := cx hT _
    have hq' : latticeCast (rep (idx p)) ∈ uf T (idx p) := by
      have hh := cx hT (latticeCast (rep (idx p)))
      change latticeCast (rep (idx p)) ∈ uf T (idx (rep (idx p))) at hh
      rwa [hq] at hh
    apply Finset.mem_product.mpr
    constructor
    · apply Finset.mem_Icc.mpr
      have hh := abs_le.mp (iq hp'.1 hq'.1)
      change -((T : ℝ)) ≤ (p.1 : ℝ) - ((rep (idx p)).1 : ℝ) /\
        (p.1 : ℝ) - ((rep (idx p)).1 : ℝ) ≤ (T : ℝ) at hh
      exact_mod_cast hh
    · apply Finset.mem_Icc.mpr
      have hh := abs_le.mp (iq hp'.2 hq'.2)
      change -((T : ℝ)) ≤ (p.2 : ℝ) - ((rep (idx p)).2 : ℝ) /\
        (p.2 : ℝ) - ((rep (idx p)).2 : ℝ) ≤ (T : ℝ) at hh
      exact_mod_cast hh
  have na : (X.filter (fun p => Δ p = 0)).card ≤ E.card := by
    refine Finset.card_le_card_of_injOn idx (fun _ hp => mem_image_of_mem idx (mem_filter.mp hp).1) ?_
    intro p hp q hq he
    calc
      p = rep (idx p) := sub_eq_zero.mp (mem_filter.mp hp).2
      _ = rep (idx q) := congrArg rep he
      _ = q := (sub_eq_zero.mp (mem_filter.mp hq).2).symm
  have vc (v : ℤ × ℤ) (hv : v ≠ 0) :
      (X.filter (fun p => Δ p = v)).card ≤ F.totalDegree ^ 2 := by
    let U := X.filter (fun p => Δ p = v)
    have hv' : -latticeCast v ≠ 0 := by
      intro hz
      exact hv (dk (by rw [ls]; exact neg_eq_zero.mp hz))
    have hnd := kp hF dp hp₀ hv'
    have hB := dd hF hnd (U.image latticeCast) (by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
      obtain ⟨hqX, hqv⟩ := mem_filter.mp hq
      refine ⟨ey q hqX, ?_⟩
      rw [ig, ← sub_eq_add_neg, ← mh]
      change q - rep (idx q) = v at hqv
      rw [← hqv, sub_sub_cancel]
      exact ey _ (acz (idx q) (mem_image_of_mem idx hqX)).1)
    rw [Finset.card_image_of_injective _ dk] at hB
    rw [pow_two]
    exact hB.trans (Nat.mul_le_mul_left _ (lj _ _))
  have ir : X.card ≤ E.card + A.card * F.totalDegree ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise xe]
    calc
      ∑ v ∈ A, (X.filter (fun p => Δ p = v)).card ≤
          ∑ v ∈ A, ((if v = 0 then E.card else 0) + F.totalDegree ^ 2) := by
        apply Finset.sum_le_sum
        intro v _
        split_ifs with hv
        · subst v
          exact na.trans (Nat.le_add_right _ _)
        · simpa using vc v hv
      _ ≤ E.card + A.card * F.totalDegree ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, Nat.nsmul_eq_mul]
        split_ifs <;> omega
  have hJ : J.card = 2 * T + 1 := by
    dsimp only [J]
    rw [Int.card_Icc]
    omega
  rw [show A.card = (2 * T + 1) ^ 2 by simp [A, hJ, pow_two]] at ir
  exact ir.trans (Nat.add_le_add_right hEc _)
lemma ge {F : cc} (hF : Irreducible F)
    (dp : 1 < F.totalDegree) {S : ℝ} (hS : 0 ≤ S) (X : Fs (ℤ × ℤ))
    (hbox : ∀ p ∈ X, gp S p) (hvan : ∀ p ∈ X, ar F (latticeCast p) = 0) :
    (X.card : ℝ) ≤ 40 * (F.totalDegree : ℝ) ^ 2 * (1 + S ^ ((2 : ℝ) / 3)) := by
  rcases X.eq_empty_or_nonempty with hX | ⟨p₀, hp₀⟩
  · simp only [hX, Finset.card_empty, Nat.cast_zero]
    positivity
  let r := S ^ ((1 : ℝ) / 3)
  have hr : 0 ≤ r := Real.rpow_nonneg hS _
  have hr3 : r ^ 3 = S := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS]
    norm_num
  have hr2 : r ^ 2 = S ^ ((2 : ℝ) / 3) := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS]
    norm_num
  let T := ⌊r⌋₊ + 1
  have hTr : r < (T : ℝ) := by simpa [T] using Nat.lt_floor_add_one r
  have hT : (0 : ℝ) < T := hr.trans_lt hTr
  have hTle : (T : ℝ) ≤ r + 1 := by
    simpa [T] using add_le_add_right (Nat.floor_le hr) (1 : ℝ)
  let N := ⌊S / (T : ℝ)⌋
  have hSN : 0 ≤ S / (T : ℝ) := div_nonneg hS hT.le
  have hN0 : 0 ≤ N := Int.floor_nonneg.mpr hSN
  have hN : (N.toNat : ℝ) ≤ r ^ 2 := by
    have hc : (N.toNat : ℝ) = (N : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hN0
    rw [hc]
    refine (Int.floor_le _).trans ((div_le_iff₀ hT).mpr ?_)
    calc S = r ^ 2 * r := by rw [← hr3]; ring
      _ ≤ r ^ 2 * (T : ℝ) := mul_le_mul_of_nonneg_left hTr.le (sq_nonneg r)
  have vj (x : ℝ) (hx : 0 ≤ x) (hxs : x ≤ S) :
      ⌊x / (T : ℝ)⌋ ∈ Finset.Icc 0 N := by
    refine Finset.mem_Icc.mpr ⟨Int.floor_nonneg.mpr (div_nonneg hx hT.le), ?_⟩
    exact Int.floor_le_floor (div_le_div_of_nonneg_right hxs hT.le)
  have hgrid := kj hF dp (hvan p₀ hp₀) hT hN0 X (by
    intro p hp
    obtain ⟨hx, hx', hy, hy'⟩ := hbox p hp
    exact Finset.mem_product.mpr ⟨vj _ hx hx', vj _ hy hy'⟩) hvan
  have hT2 : (2 * (T : ℝ) + 1) ^ 2 ≤ 8 * r ^ 2 + 18 := by
    calc
      (2 * (T : ℝ) + 1) ^ 2 ≤ (2 * r + 3) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hTle]) 2
      _ ≤ 8 * r ^ 2 + 18 := by nlinarith only [sq_nonneg (2 * r - 3)]
  let d : ℝ := F.totalDegree
  have hd : 1 ≤ d := by
    dsimp [d]
    exact_mod_cast dp.le
  have hd2 : d ≤ d ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hd (by linarith only [hd] : 0 ≤ d)
    linarith only [h, show d ^ 2 = d * d by ring]
  rw [← hr2]
  calc
    (X.card : ℝ) ≤ 4 * (2 * ((N.toNat : ℝ) + 2) * d + d ^ 2) +
        (2 * (T : ℝ) + 1) ^ 2 * d ^ 2 := by
      dsimp only [d]
      exact_mod_cast hgrid
    _ ≤ 4 * (2 * (r ^ 2 + 2) * d ^ 2 + d ^ 2) + (8 * r ^ 2 + 18) * d ^ 2 := by
      have hA : 2 * ((N.toNat : ℝ) + 2) * d ≤ 2 * (r ^ 2 + 2) * d ^ 2 := by
        gcongr
      gcongr
    _ ≤ 40 * d ^ 2 * (1 + r ^ 2) := by
      nlinarith only [sq_nonneg d, mul_nonneg (sq_nonneg d) (sq_nonneg r)]
lemma ic (S M : ℝ) (hS : 0 ≤ S) (hM : 1 ≤ M)
    (F : cc) (hF : F ≠ 0) (X : Fs (ℤ × ℤ))
    (hbox : ∀ p ∈ X, gp S p) (ee : Set.InjOn Prod.fst (X : Set (ℤ × ℤ)))
    (hvan : ∀ p ∈ X, ar F (latticeCast p) = 0) (gx : ¬ pt S M X) :
    (X.card : ℝ) ≤ 40 * (F.totalDegree : ℝ) ^ 2 * (1 + S ^ ((2 : ℝ) / 3)) +
      (F.totalDegree : ℝ) * M := by
  let W := 1 + S ^ ((2 : ℝ) / 3)
  have hW : 0 ≤ W := by
    have := Real.rpow_nonneg hS ((2 : ℝ) / 3)
    dsimp [W]
    linarith
  change (X.card : ℝ) ≤ 40 * (F.totalDegree : ℝ) ^ 2 * W + (F.totalDegree : ℝ) * M
  induction F using WfDvdMonoid.induction_on_irreducible generalizing X with
  | zero => exact (hF rfl).elim
  | unit u hu =>
    have hX : X = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact (hu.map (MvPolynomial.eval ![(p.1 : ℝ), (p.2 : ℝ)])).ne_zero (hvan p hp)
    simp only [hX, Finset.card_empty, Nat.cast_zero]
    have hM0 : 0 ≤ M := by linarith
    positivity
  | mul F G hFn hGi ih =>
    let Y := X.filter (fun p => ar G (latticeCast p) = 0)
    let Z := X.filter (fun p => ¬ ar G (latticeCast p) = 0)
    have wh : Y ⊆ X := Finset.filter_subset _ _
    have sz : Z ⊆ X := Finset.filter_subset _ _
    have aab : ∀ p ∈ Y, ar G (latticeCast p) = 0 := fun p hp => (mem_filter.mp hp).2
    have hZvan : ∀ p ∈ Z, ar F (latticeCast p) = 0 := by
      intro p hp
      have hh := hvan p (sz hp)
      rw [ar, map_mul] at hh
      exact (mul_eq_zero.mp hh).resolve_left (mem_filter.mp hp).2
    have hYn : ¬ pt S M Y := fun h => gx (h.mono wh)
    have hZn : ¬ pt S M Z := fun h => gx (h.mono sz)
    have aac : ∀ p ∈ Y, gp S p := fun p hp => hbox p (wh hp)
    have hZbox : ∀ p ∈ Z, gp S p := fun p hp => hbox p (sz hp)
    have hYinj : Set.InjOn Prod.fst (Y : Set (ℤ × ℤ)) := ee.mono wh
    have hZinj : Set.InjOn Prod.fst (Z : Set (ℤ × ℤ)) := ee.mono sz
    have hZb := ih hFn Z hZbox hZinj hZvan hZn
    have hM₀ : 0 ≤ M := by linarith
    have hYb : (Y.card : ℝ) ≤ 40 * (G.totalDegree : ℝ) ^ 2 * W + (G.totalDegree : ℝ) * M := by
      by_cases hg : 1 < G.totalDegree
      · exact le_add_of_le_of_nonneg (ge hGi hg hS Y aac aab) (by positivity)
      · have hb : (Y.card : ℝ) ≤ M := by
          by_contra! hlt
          exact hYn (mu hGi.ne_zero (le_of_not_gt hg) hM hlt aac hYinj aab)
        have hGpos : 0 < G.totalDegree := by
          by_contra! h
          have he := (totalDegree_eq_zero_iff_eq_C (p := G)).mp (by omega)
          have hc : coeff 0 G ≠ 0 := by
            intro hz
            exact hGi.ne_zero (by rw [he, hz, map_zero])
          exact hGi.not_isUnit (isUnit_iff_totalDegree_of_isReduced.mpr
            ⟨isUnit_iff_ne_zero.mpr hc, by omega⟩)
        have hd : (1 : ℝ) ≤ G.totalDegree := by exact_mod_cast hGpos
        calc
          (Y.card : ℝ) ≤ M := hb
          _ ≤ (G.totalDegree : ℝ) * M := by
            simpa using mul_le_mul_of_nonneg_right hd hM₀
          _ ≤ _ := le_add_of_nonneg_left (by positivity)
    have hXc : (X.card : ℝ) = (Y.card : ℝ) + (Z.card : ℝ) := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not
        (s := X) (fun p => ar G (latticeCast p) = 0)).symm
    rw [hXc, MvPolynomial.totalDegree_mul_of_isDomain hGi.ne_zero hFn, Nat.cast_add]
    refine (add_le_add hYb hZb).trans ?_
    have fl : 0 ≤ (G.totalDegree : ℝ) * (F.totalDegree : ℝ) * W := by positivity
    nlinarith only [fl]
end OMA.RichLine
open OMA.RichLine in
theorem ah : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro P D S M X hP dp hS hM hbox hvan ee cr
  change pt S M X
  by_contra gx
  let f := Int.castRingHom ℝ
  let F : cc := MvPolynomial.map f P
  have hf : Function.Injective f := Int.cast_injective
  have hF : F ≠ 0 := by
    intro hz
    exact hP (MvPolynomial.map_injective f hf (by simpa only [map_zero] using hz))
  have hFD : F.totalDegree ≤ D := by
    change (MvPolynomial.map f P).totalDegree ≤ D
    rw [MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective P hf]
    exact dp
  have ada (p : ℤ × ℤ) (hp : p ∈ X) : ar F (latticeCast p) = 0 := by
    have hc := congrArg f (hvan p hp)
    rw [MvPolynomial.map_eval, map_zero] at hc
    have he : f ∘ ![p.1, p.2] = ![(p.1 : ℝ), (p.2 : ℝ)] := by
      funext i
      fin_cases i <;> rfl
    rw [he] at hc
    exact hc
  have fc := ic S M hS hM F hF X hbox ee ada gx
  have hD : (F.totalDegree : ℝ) ≤ (D : ℝ) := by exact_mod_cast hFD
  have hD4 : (D : ℝ) ^ 2 ≤ (D : ℝ) ^ 4 := by
    rcases Nat.eq_zero_or_pos D with hz | hp
    · simp [hz]
    · have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hp
      exact pow_le_pow_right₀ hD1 (by decide)
  have hW : 0 ≤ 1 + S ^ ((2 : ℝ) / 3) := by positivity
  have hM0 : 0 ≤ M := by linarith
  have h1 : 40 * (F.totalDegree : ℝ) ^ 2 ≤ 182 * (D : ℝ) ^ 4 := by
    have h2 := (pow_le_pow_left₀ (Nat.cast_nonneg F.totalDegree) hD 2).trans hD4
    nlinarith only [h2, pow_nonneg (Nat.cast_nonneg D : (0 : ℝ) ≤ D) 4]
  have vz := add_le_add (mul_le_mul_of_nonneg_right h1 hW)
    (mul_le_mul_of_nonneg_right hD hM0)
  exact (not_lt_of_ge (fc.trans vz)) cr
end OMACombCase1
namespace OMACombCase2
section PrimeNumberTheorem
open Complex MeasureTheory Filter Topology Set Asymptotics
open scoped Interval
namespace Erdos687PrimeBinPNT
noncomputable def RI (f : ℂ -> ℂ) (x0 x1 y0 y1 : ℝ) : ℂ :=
  (∫ x : ℝ in x0..x1, f (x + y0 * I)) - (∫ x : ℝ in x0..x1, f (x + y1 * I)) +
    I * (∫ y : ℝ in y0..y1, f (x1 + y * I)) - I * (∫ y : ℝ in y0..y1, f (x0 + y * I))
theorem cp {f : ℂ -> ℂ} {x0 x1 y0 y1 : ℝ}
    (H : DifferentiableOn ℂ f ([[x0, x1]] ×ℂ [[y0, y1]])) : RI f x0 x1 y0 y1 = 0 := by
  have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (x0 + y0 * I)
    (x1 + y1 * I) (by simpa using H)
  simpa [RI, smul_eq_mul] using this
theorem aj {a b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ in (-a)..a, b / (x ^ 2 + b ^ 2) = 2 * Real.arctan (a / b) := by
  have hd : ∀ x ∈ [[-a, a]], HasDerivAt (fun x => Real.arctan (x / b)) (b / (x ^ 2 + b ^ 2)) x := by
    intro x _
    have h1 := (Real.hasDerivAt_arctan (x / b)).comp x ((hasDerivAt_id x).div_const b)
    have hb' : b ≠ 0 := hb.ne'
    have h2 : (1 / (1 + (x / b) ^ 2) * (1 / b)) = b / (x ^ 2 + b ^ 2) := by
      field_simp; ring
    rw [h2] at h1; exact h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp [neg_div, Real.arctan_neg]; ring
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x _; positivity
theorem br (x b : ℝ) (hb : 0 < b) :
    ((x : ℂ) + (-b : ℝ) * I)⁻¹ - ((x : ℂ) + b * I)⁻¹ = 2 * I * ((b / (x ^ 2 + b ^ 2) : ℝ) : ℂ) := by
  have h1 : ((x : ℂ) + (-b : ℝ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h2 : ((x : ℂ) + b * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h3 : ((x : ℂ) ^ 2 + (b : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < x ^ 2 + b ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hp : ((x : ℂ) + (-b : ℝ) * I) * ((x : ℂ) + b * I) = (x : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [inv_sub_inv h1 h2, hp, div_eq_iff h3]
  push_cast
  field_simp
  ring
theorem bv (y a : ℝ) (ha : 0 < a) :
    I * ((a : ℂ) + y * I)⁻¹ - I * (((-a : ℝ) : ℂ) + y * I)⁻¹ =
      2 * I * ((a / (y ^ 2 + a ^ 2) : ℝ) : ℂ) := by
  have h1 : ((a : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h2 : (((-a : ℝ) : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h3 : ((y : ℂ) ^ 2 + (a : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < y ^ 2 + a ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hp : ((a : ℂ) + y * I) * (((-a : ℝ) : ℂ) + y * I) = -((y : ℂ) ^ 2 + (a : ℂ) ^ 2) := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [← mul_sub, inv_sub_inv h1 h2, hp]
  push_cast
  field_simp
  ring
theorem ai {c : ℝ} (hc : c ≠ 0) (x0 x1 : ℝ) :
    IntervalIntegrable (fun x : ℝ => ((x : ℂ) + c * I)⁻¹) volume x0 x1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.im h; simp at this; exact hc this)
theorem ca {c : ℝ} (hc : c ≠ 0) (y0 y1 : ℝ) :
    IntervalIntegrable (fun y : ℝ => ((c : ℂ) + y * I)⁻¹) volume y0 y1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.re h; simp at this; exact hc this)
theorem fg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    RI (fun z => z⁻¹) (-a) a (-b) b = 2 * Real.pi * I := by
  unfold RI
  have e1 : (∫ x : ℝ in (-a)..a, ((x : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹) -
      (∫ x : ℝ in (-a)..a, ((x : ℂ) + (b : ℂ) * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (a / b)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_sub (ai (by linarith) _ _)
      (ai hb.ne' _ _)]
    simp_rw [br _ _ hb]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      aj hb]
  have e2 : I * (∫ y : ℝ in (-b)..b, ((a : ℂ) + y * I)⁻¹) -
      I * (∫ y : ℝ in (-b)..b, (((-a : ℝ) : ℂ) + y * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (b / a)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((ca ha.ne' _ _).const_mul _)
        ((ca (by linarith) _ _).const_mul _)]
    simp_rw [bv _ _ ha]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      aj ha]
  have da : ∀ p q r t : ℂ, p - q + r - t = (p - q) + (r - t) := fun _ _ _ _ => by ring
  rw [da, e1, e2]
  have hab : b / a = (a / b)⁻¹ := by rw [inv_div]
  rw [hab, Real.arctan_inv_of_pos (div_pos ha hb)]
  push_cast
  ring
def ff (f : ℂ -> ℂ) (x0 x1 y0 y1 : ℝ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 x1 /\
  IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 x1 /\
  IntervalIntegrable (fun y : ℝ => f (x1 + y * I)) volume y0 y1 /\
  IntervalIntegrable (fun y : ℝ => f (x0 + y * I)) volume y0 y1
theorem az {f : ℂ -> ℂ} {x0 x1 y0 y1 : ℝ}
    (hf : ContinuousOn f ([[x0, x1]] ×ℂ [[y0, y1]] \ {0}))
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) : ff f x0 x1 y0 y1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply ContinuousOn.intervalIntegrable <;>
    refine hf.comp (Continuous.continuousOn (by fun_prop)) ?_ <;> intro t ht <;>
    simp only [Set.mem_sdiff, mem_reProdIm, mem_singleton_iff] <;>
    refine ⟨⟨by simp [ht], by simp [ht]⟩, fun h => ?_⟩ <;>
    first
    | (have := congrArg Complex.im h; simp at this; tauto)
    | (have := congrArg Complex.re h; simp at this; tauto)
theorem ob {f g : ℂ -> ℂ} {x0 x1 y0 y1 : ℝ} (hf : ff f x0 x1 y0 y1)
    (hg : ff g x0 x1 y0 y1) :
    RI (fun z => f z + g z) x0 x1 y0 y1 = RI f x0 x1 y0 y1 + RI g x0 x1 y0 y1 := by
  unfold RI
  rw [intervalIntegral.integral_add hf.1 hg.1, intervalIntegral.integral_add hf.2.1 hg.2.1,
    intervalIntegral.integral_add hf.2.2.1 hg.2.2.1, intervalIntegral.integral_add hf.2.2.2 hg.2.2.2]
  ring
theorem di (k : ℂ) (f : ℂ -> ℂ) (x0 x1 y0 y1 : ℝ) :
    RI (fun z => k * f z) x0 x1 y0 y1 = k * RI f x0 x1 y0 y1 := by
  unfold RI
  simp only [intervalIntegral.integral_const_mul]
  ring
theorem jp {f g : ℂ -> ℂ} {x0 x1 y0 y1 : ℝ} (h : ∀ z, z ≠ 0 -> f z = g z)
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) :
    RI f x0 x1 y0 y1 = RI g x0 x1 y0 y1 := by
  unfold RI
  have e1 : ∀ c : ℝ, c ≠ 0 -> ∀ x : ℝ, f (x + c * I) = g (x + c * I) := fun c hc x =>
    h _ (fun h' => by have := congrArg Complex.im h'; simp at this; exact hc this)
  have e2 : ∀ c : ℝ, c ≠ 0 -> ∀ y : ℝ, f (c + y * I) = g (c + y * I) := fun c hc y =>
    h _ (fun h' => by have := congrArg Complex.re h'; simp at this; exact hc this)
  simp only [e1 _ hy0, e1 _ hy1, e2 _ hx0, e2 _ hx1]
theorem jo {f : ℂ -> ℂ} {x0 m x1 y0 y1 : ℝ}
    (h1 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 m)
    (h2 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume m x1)
    (h3 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 m)
    (h4 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume m x1) :
    RI f x0 x1 y0 y1 = RI f x0 m y0 y1 + RI f m x1 y0 y1 := by
  unfold RI
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    ← intervalIntegral.integral_add_adjacent_intervals h3 h4]
  ring
theorem oa {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c) :
    RI (fun z => z⁻¹) (-a) c (-b) b = 2 * Real.pi * I := by
  rw [jo (m := a) (ai (by simp; linarith) _ _) (ai (by simp; linarith) _ _)
    (ai hb.ne' _ _) (ai hb.ne' _ _), fg ha hb, cp, add_zero]
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  apply differentiableAt_inv
  intro h
  rw [mem_reProdIm, h] at hz
  simp [uIcc_of_le hac] at hz
  linarith [hz.1]
theorem fq {H : ℂ -> ℂ} {V : Set ℂ} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c)
    (hV : IsOpen V) (hR : [[-a, c]] ×ℂ [[-b, b]] ⊆ V) (hH : DifferentiableOn ℂ H V) :
    RI (fun z => H z / z) (-a) c (-b) b = 2 * Real.pi * I * H 0 := by
  have h0 : (0 : ℂ) ∈ V := hR (by
    simp only [mem_reProdIm, zero_re, zero_im]
    exact ⟨mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩),
      mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)⟩)
  have hg : DifferentiableOn ℂ (dslope H 0) V :=
    (differentiableOn_dslope (hV.mem_nhds h0)).mpr hH
  have hx0 : (-a) ≠ 0 := by linarith
  have hx1 : c ≠ 0 := by linarith
  have hy0 : (-b) ≠ 0 := by linarith
  have hy1 : b ≠ 0 := by linarith
  have np : RI (fun z => H z / z) (-a) c (-b) b =
      RI (fun z => dslope H 0 z + H 0 * z⁻¹) (-a) c (-b) b := by
    apply jp _ hx0 hx1 hy0 hy1
    intro z hz
    rw [dslope_of_ne _ hz, slope_def_field]
    field_simp
    ring
  have hgc : ContinuousOn (dslope H 0) ([[-a, c]] ×ℂ [[-b, b]] \ {0}) :=
    hg.continuousOn.mono (sdiff_subset.trans hR)
  have hic : ContinuousOn (fun z : ℂ => H 0 * z⁻¹) ([[-a, c]] ×ℂ [[-b, b]] \ {0}) := by
    apply ContinuousOn.mul continuousOn_const
    exact continuousOn_inv₀.mono (fun z hz => hz.2)
  rw [np, ob (az hgc hx0 hx1 hy0 hy1) (az hic hx0 hx1 hy0 hy1),
    di, oa ha hb hac, cp (hg.mono hR)]
  ring
noncomputable def GX (a : ℝ -> ℝ) (X : ℝ) (z : ℂ) : ℂ :=
  ∫ x in (1 : ℝ)..X, (a x : ℂ) * (x : ℂ) ^ (-z - 1)
noncomputable def Gint (a : ℝ -> ℝ) (z : ℂ) : ℂ :=
  ∫ x in Ioi (1 : ℝ), (a x : ℂ) * (x : ℂ) ^ (-z - 1)
section analytic
variable {a : ℝ -> ℝ} {B : ℝ}
theorem ak (hbd : ∀ x, 1 ≤ x -> |a x| ≤ B) (z : ℂ) {x : ℝ} (hx : 1 ≤ x) :
    ‖(a x : ℂ) * (x : ℂ) ^ (-z - 1)‖ ≤ B * x ^ (-z.re - 1) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos (by linarith)]
  simp only [sub_re, neg_re, one_re]
  exact mul_le_mul_of_nonneg_right (hbd x hx) (Real.rpow_nonneg (by linarith) _)
theorem cn (hmeas : Measurable a) (z : ℂ) (μ : Measure ℝ) :
    AEStronglyMeasurable (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) μ := by
  apply Measurable.aestronglyMeasurable
  exact (Complex.measurable_ofReal.comp hmeas).mul (Complex.measurable_ofReal.pow_const _)
theorem ac (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x -> |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {c : ℝ} (hc : 1 ≤ c) :
    IntegrableOn (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) (Ioi c) := by
  refine Integrable.mono'
    ((integrableOn_Ioi_rpow_of_lt (by linarith : -z.re - 1 < -1) (by linarith)).const_mul B)
    (cn hmeas z _) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  exact ak hbd z (le_trans hc (le_of_lt hx))
theorem kq (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x -> |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    Gint a z - GX a X z = ∫ x in Ioi X, (a x : ℂ) * (x : ℂ) ^ (-z - 1) := by
  unfold Gint GX
  rw [intervalIntegral.integral_of_le hX, ← Ioc_union_Ioi_eq_Ioi hX,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((ac hmeas hbd hz le_rfl).mono_set Ioc_subset_Ioi_self)
      (ac hmeas hbd hz hX)]
  ring
theorem es (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x -> |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ ≤ B * (X ^ (-z.re) / z.re) := by
  rw [kq hmeas hbd hz hX]
  have vh := (integrableOn_Ioi_rpow_of_lt (by linarith : -z.re - 1 < -1)
    (by linarith : (0 : ℝ) < X)).const_mul B
  calc _ ≤ ∫ x in Ioi X, B * x ^ (-z.re - 1) := by
        refine norm_integral_le_of_norm_le vh ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
        exact ak hbd z (le_trans hX (le_of_lt hx))
    _ = B * (X ^ (-z.re) / z.re) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (by linarith)]
        congr 1
        rw [show -z.re - 1 + 1 = -z.re by ring, neg_div, div_neg, neg_neg]
theorem fa (hbd : ∀ x, 1 ≤ x -> |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ ≤ B * (X ^ (-z.re) / (-z.re)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have h0 : (0 : ℝ) ∉ [[1, X]] := by
    rw [uIcc_of_le hX]; intro h; linarith [h.1]
  unfold GX
  calc _ ≤ ∫ x in (1 : ℝ)..X, B * x ^ (-z.re - 1) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hX
          (Eventually.of_forall fun x hx => ak hbd z (le_of_lt hx.1)) ?_
        exact (intervalIntegral.intervalIntegrable_rpow (Or.inr h0)).const_mul B
    _ = B * ((X ^ (-z.re) - 1) / (-z.re)) := by
        rw [intervalIntegral.integral_const_mul,
          integral_rpow (Or.inr ⟨by intro h; linarith, h0⟩)]
        congr 1
        rw [show -z.re - 1 + 1 = -z.re by ring, Real.one_rpow]
    _ ≤ B * (X ^ (-z.re) / (-z.re)) := by
        apply mul_le_mul_of_nonneg_left _ hB
        apply div_le_div_of_nonneg_right _ (by linarith)
        linarith
theorem ax {X σ : ℝ} (hX : 0 < X) :
    X ^ (-σ) * Real.exp (σ * Real.log X) = 1 := by
  rw [Real.rpow_def_of_pos hX, ← Real.exp_add]
  simp only [mul_neg, Real.exp_eq_one_iff]
  ring
theorem bc (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x -> |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / z.re := by
  have h := mul_le_mul_of_nonneg_right (es hmeas hbd hz hX)
    (Real.exp_pos (z.re * Real.log X)).le
  calc _ ≤ _ := h
    _ = B / z.re * (X ^ (-z.re) * Real.exp (z.re * Real.log X)) := by ring
    _ = B / z.re := by rw [ax (by linarith), mul_one]
theorem be (hbd : ∀ x, 1 ≤ x -> |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / (-z.re) := by
  have h := mul_le_mul_of_nonneg_right (fa hbd hz hX)
    (Real.exp_pos (z.re * Real.log X)).le
  calc _ ≤ _ := h
    _ = B / (-z.re) * (X ^ (-z.re) * Real.exp (z.re * Real.log X)) := by ring
    _ = B / (-z.re) := by rw [ax (by linarith), mul_one]
theorem aw (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x -> |a x| ≤ B)
    {X : ℝ} (hX : 1 ≤ X) : Differentiable ℂ (GX a X) := by
  set f : ℝ -> ℂ := (Ioc 1 X).indicator (fun t => (a t : ℂ)) with hf
  have hfe : ∀ z, GX a X z = mellin f (-z) := by
    intro z
    unfold GX mellin
    rw [intervalIntegral.integral_of_le hX]
    have : ∀ t : ℝ, (t : ℂ) ^ (-z - 1) • f t =
        (Ioc 1 X).indicator (fun t => (a t : ℂ) * (t : ℂ) ^ (-z - 1)) t := by
      intro t; by_cases ht : t ∈ Ioc 1 X <;> simp [f, ht, mul_comm]
    simp_rw [this]
    rw [setIntegral_indicator measurableSet_Ioc]
    have cz : Ioi (0 : ℝ) ∩ Ioc 1 X = Ioc 1 X := inter_eq_right.mpr
      (fun t (ht : t ∈ Ioc 1 X) => show t ∈ Ioi (0 : ℝ) from by simp only [mem_Ioi]; linarith [ht.1])
    rw [cz]
  have vn : GX a X = fun z => mellin f (-z) := funext hfe
  rw [vn]
  intro z
  have hm : DifferentiableAt ℂ (mellin f) (-z) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := -z.re + 1) (b := -z.re - 1) ?_ ?_ ?_ ?_ ?_
    · refine LocallyIntegrable.locallyIntegrableOn (Integrable.locallyIntegrable ?_) _
      rw [hf, integrable_indicator_iff measurableSet_Ioc]
      refine Measure.integrableOn_of_bounded (M := B) (by simp [Real.volume_Ioc])
        (Complex.measurable_ofReal.comp hmeas).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_)
      simpa using hbd x (le_of_lt hx.1)
    · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_gt_atTop X] with t ht
      simp [f, ht.not_ge]
    · simp
    · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      have : t ∉ Ioc 1 X := fun h => by linarith [h.1, ht.2]
      simp [f, this]
    · simp
  exact hm.comp z differentiableAt_id.neg
end analytic
noncomputable def KN (L R : ℝ) (z : ℂ) : ℂ := Complex.exp (z * L) * (1 + z ^ 2 / (R : ℂ) ^ 2)
theorem fs (L R : ℝ) : KN L R 0 = 1 := by simp [KN]
theorem ad (L R : ℝ) : Differentiable ℂ (KN L R) := by
  unfold KN; fun_prop
theorem ku (P z : ℂ) (L R : ℝ) :
    ‖P * KN L R z / z‖ = ‖P‖ * Real.exp (z.re * L) * ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ / ‖z‖ := by
  unfold KN
  rw [norm_div, norm_mul, norm_mul, Complex.norm_exp]
  simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  ring
theorem bk {P z : ℂ} {L R c d e : ℝ} (hP : ‖P‖ * Real.exp (z.re * L) ≤ c)
    (hq : ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ d) (hz : e ≤ ‖z‖) (he : 0 < e) (hd : 0 ≤ d) :
    ‖P * KN L R z / z‖ ≤ c * d / e := by
  rw [ku]
  have h1 : 0 ≤ ‖P‖ * Real.exp (z.re * L) := by positivity
  have hc : 0 ≤ c := le_trans h1 hP
  apply div_le_div₀ (mul_nonneg hc hd) (mul_le_mul hP hq (norm_nonneg _) hc) he hz
theorem fk {z : ℂ} {R : ℝ} (hR : 0 < R) (hy : |z.im| = R) (hx : |z.re| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 * |z.re| / R := by
  set x := z.re
  set y := z.im
  have hz : z = x + y * I := (re_add_im z).symm
  have hy2 : (y : ℂ) ^ 2 = (R : ℂ) ^ 2 := by
    have : y ^ 2 = R ^ 2 := by rw [← sq_abs y, hy]
    exact_mod_cast this
  have hR2 : (R : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (pow_pos hR 2).ne'
  have e : 1 + z ^ 2 / (R : ℂ) ^ 2 = ((x : ℂ) ^ 2 + 2 * x * y * I) / (R : ℂ) ^ 2 := by
    rw [eq_div_iff hR2, add_mul, div_mul_cancel₀ _ hR2, hz]
    linear_combination (-1 : ℂ) * hy2 + (y : ℂ) ^ 2 * I_sq
  rw [e, norm_div]
  have hn : ‖(x : ℂ) ^ 2 + 2 * x * y * I‖ ≤ |x| ^ 2 + 2 * |x| * |y| := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    simp [Complex.norm_real]
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
    div_le_div_iff₀ (by positivity) hR]
  have hx0 := abs_nonneg x
  rw [hy] at hn
  nlinarith [mul_le_mul_of_nonneg_left hx hx0]
theorem iw {z : ℂ} {R : ℝ} (hR : 0 < R) (hx : |z.re| ≤ R) (hy : |z.im| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 5 := by
  have hzn : ‖z‖ ≤ 2 * R := by
    calc ‖z‖ = ‖(z.re : ℂ) + z.im * I‖ := by rw [re_add_im]
      _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * I‖ := norm_add_le _ _
      _ = |z.re| + |z.im| := by simp [Complex.norm_real]
      _ ≤ 2 * R := by linarith
  calc ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ 2 / (R : ℂ) ^ 2‖ := norm_add_le _ _
    _ = 1 + ‖z‖ ^ 2 / R ^ 2 := by
        rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
          norm_one]
    _ ≤ 1 + (2 * R) ^ 2 / R ^ 2 := by
        gcongr
    _ = 5 := by field_simp; ring
theorem co {x L : ℝ} (hx : x ≤ 0) (hL : 0 < L) :
    |x| * Real.exp (x * L) ≤ 1 / L := by
  rw [abs_of_nonpos hx, le_div_iff₀ hL]
  have h1 := Real.add_one_le_exp (-(x * L))
  have h2 : Real.exp (-(x * L)) * Real.exp (x * L) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (x * L)
  nlinarith
theorem eb {F : ℂ -> ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ x ∈ [[p, q]], (x : ℂ) + c * I ∈ S) :
    IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume p q :=
  (hF.comp (Continuous.continuousOn (by fun_prop)) h).intervalIntegrable
theorem qb {F : ℂ -> ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ y ∈ [[p, q]], (c : ℂ) + y * I ∈ S) :
    IntervalIntegrable (fun y : ℝ => F (c + y * I)) volume p q :=
  (hF.comp (Continuous.continuousOn (by fun_prop)) h).intervalIntegrable
theorem dz {x c x0 x1 y0 y1 : ℝ} (hx : x ∈ [[x0, x1]]) (hc : c ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (x : ℂ) + c * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0} := by
  refine ⟨by simp [mem_reProdIm, hx, hc], fun h => ?_⟩
  have := congrArg Complex.im (mem_singleton_iff.mp h); simp at this; exact hc0 this
theorem pz {c y x0 x1 y0 y1 : ℝ} (hc : c ∈ [[x0, x1]]) (hy : y ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (c : ℂ) + y * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0} := by
  refine ⟨by simp [mem_reProdIm, hy, hc], fun h => ?_⟩
  have := congrArg Complex.re (mem_singleton_iff.mp h); simp at this; exact hc0 this
theorem ao {x a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hca : c ≤ a) (hbd : b ≤ d)
    (hx : x ∈ [[a, b]]) : x ∈ [[c, d]] := by
  rw [uIcc_of_le hab] at hx; rw [uIcc_of_le hcd]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
theorem nb {F : ℝ -> ℂ} {C a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Ioc a b, ‖F x‖ ≤ C) :
    ‖∫ x in a..b, F x‖ ≤ C * (b - a) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (f := F) (C := C)
    (fun x hx => h x (by rwa [uIoc_of_le hab] at hx))
  rwa [abs_of_nonneg (by linarith)] at this
theorem py (a1 a2 a3 f1 f2 f3 h1 h2 h3 : ℂ) :
    ‖(a1 - a2 + I * a3) + (f1 - f2 - I * f3) - (h1 - h2 - I * h3)‖ ≤
      ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖f1‖ + ‖f2‖ + ‖f3‖ + ‖h1‖ + ‖h2‖ + ‖h3‖ := by
  have hI : ∀ w : ℂ, ‖I * w‖ = ‖w‖ := fun w => by rw [norm_mul, Complex.norm_I, one_mul]
  have e1 := norm_sub_le ((a1 - a2 + I * a3) + (f1 - f2 - I * f3)) (h1 - h2 - I * h3)
  have e2 := norm_add_le (a1 - a2 + I * a3) (f1 - f2 - I * f3)
  have e3 := norm_add_le (a1 - a2) (I * a3)
  have e4 := norm_sub_le a1 a2
  have e5 := norm_sub_le (f1 - f2) (I * f3)
  have e6 := norm_sub_le f1 f2
  have e7 := norm_sub_le (h1 - h2) (I * h3)
  have e8 := norm_sub_le h1 h2
  rw [hI] at e3 e5 e7
  linarith
section core
variable {a : ℝ -> ℝ} {B : ℝ}
theorem dy (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x -> |a x| ≤ B)
    {G : ℂ -> ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re -> z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re -> G z = Gint a z)
    {R : ℝ} (hR : 0 < R) :
    ∃ C δ : ℝ, 0 < δ /\ ∀ X : ℝ, 1 < X ->
      2 * Real.pi * ‖G 0 - GX a X 0‖ ≤
        32 * B / R + C / Real.log X + C * Real.exp (-(δ * Real.log X)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have hK0 : IsCompact ([[0, R]] ×ℂ [[-R, R]]) := isCompact_uIcc.reProdIm isCompact_uIcc
  have rg : [[0, R]] ×ℂ [[-R, R]] ⊆ U := fun z hz => hHP z (by
    rw [mem_reProdIm, uIcc_of_le hR.le] at hz; exact hz.1.1)
  obtain ⟨δ0, hδ0, hthick⟩ := hK0.exists_cthickening_subset_open hU rg
  set δ := min δ0 R with hδdef
  have hδ : 0 < δ := lt_min hδ0 hR
  have hδR : δ ≤ R := min_le_right _ _
  have hδδ0 : δ ≤ δ0 := min_le_left _ _
  have hDU : [[-δ, R]] ×ℂ [[-R, R]] ⊆ U := by
    intro z hz
    rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)] at hz
    by_cases h0 : 0 ≤ z.re
    · exact rg (by
        rw [mem_reProdIm, uIcc_of_le hR.le, uIcc_of_le (by linarith)]
        exact ⟨⟨h0, hz.1.2⟩, hz.2⟩)
    · apply hthick
      refine Metric.mem_cthickening_of_dist_le z ((z.im : ℂ) * I) δ0 _ ?_ ?_
      · rw [mem_reProdIm, uIcc_of_le hR.le, uIcc_of_le (by linarith)]
        simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          mul_im, add_zero]
        exact ⟨⟨le_rfl, hR.le⟩, hz.2⟩
      · rw [Complex.dist_eq]
        have : z - (z.im : ℂ) * I = (z.re : ℂ) := by
          apply Complex.ext <;> simp
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
        linarith [hz.1.1]
  have hDc : IsCompact ([[-δ, R]] ×ℂ [[-R, R]]) := isCompact_uIcc.reProdIm isCompact_uIcc
  obtain ⟨M0, hM0⟩ := hDc.exists_bound_of_continuousOn (hG.continuousOn.mono hDU)
  set M := max M0 0
  have hM : 0 ≤ M := le_max_right _ _
  have hGM : ∀ z ∈ [[-δ, R]] ×ℂ [[-R, R]], ‖G z‖ ≤ M :=
    fun z hz => (hM0 z hz).trans (le_max_left _ _)
  refine ⟨6 * M * δ / R ^ 2 + 10 * M * R / δ, δ, hδ, fun X hX => ?_⟩
  set L := Real.log X with hLdef
  have hL : 0 < L := Real.log_pos hX
  have hX1 : 1 ≤ X := hX.le
  set f : ℂ -> ℂ := fun z => G z * KN L R z / z with hfdef
  set g : ℂ -> ℂ := fun z => GX a X z * KN L R z / z with hgdef
  have hP1 : RI f (-δ) R (-R) R = 2 * Real.pi * I * G 0 := by
    have := fq (H := fun z => G z * KN L R z) hδ hR hδR hU hDU
      (hG.mul (ad L R).differentiableOn)
    rw [fs, mul_one] at this
    exact this
  have hP2 : RI g (-R) R (-R) R = 2 * Real.pi * I * GX a X 0 := by
    have := fq (H := fun z => GX a X z * KN L R z) hR hR le_rfl isOpen_univ (subset_univ _)
      ((aw hmeas hbd hX1).mul (ad L R)).differentiableOn
    rw [fs, mul_one] at this
    exact this
  have hfc : ContinuousOn f ([[-δ, R]] ×ℂ [[-R, R]] \ {0}) := by
    apply ContinuousOn.div ((hG.continuousOn.mono (sdiff_subset.trans hDU)).mul
      (ad L R).continuous.continuousOn) continuousOn_id
    intro z hz; exact hz.2
  have hgc : ContinuousOn g ([[-R, R]] ×ℂ [[-R, R]] \ {0}) := by
    apply ContinuousOn.div ((aw hmeas hbd hX1).continuous.continuousOn.mul
      (ad L R).continuous.continuousOn) continuousOn_id
    intro z hz; exact hz.2
  have hR0 : R ≠ 0 := hR.ne'
  have ky : (-R) ≠ 0 := by linarith
  have kx : (-R) ∈ [[-R, R]] := left_mem_uIcc
  have hRm : R ∈ [[-R, R]] := right_mem_uIcc
  have wr : R ∈ [[-δ, R]] := right_mem_uIcc
  have hRδ : -R ≤ -δ := by linarith
  have fb1 : IntervalIntegrable (fun x : ℝ => f (x + ((-R : ℝ) : ℂ) * I)) volume (-δ) 0 :=
    eb hfc (fun x hx => dz (ao (by linarith) (by linarith) le_rfl hR.le hx) kx ky)
  have fb2 : IntervalIntegrable (fun x : ℝ => f (x + ((-R : ℝ) : ℂ) * I)) volume 0 R :=
    eb hfc (fun x hx => dz (ao hR.le (by linarith) (by linarith) le_rfl hx) kx ky)
  have ft1 : IntervalIntegrable (fun x : ℝ => f (x + (R : ℂ) * I)) volume (-δ) 0 :=
    eb hfc (fun x hx => dz (ao (by linarith) (by linarith) le_rfl hR.le hx) hRm hR0)
  have ft2 : IntervalIntegrable (fun x : ℝ => f (x + (R : ℂ) * I)) volume 0 R :=
    eb hfc (fun x hx => dz (ao hR.le (by linarith) (by linarith) le_rfl hx) hRm hR0)
  have gb1 : IntervalIntegrable (fun x : ℝ => g (x + ((-R : ℝ) : ℂ) * I)) volume (-R) 0 :=
    eb hgc (fun x hx => dz (ao (by linarith) (by linarith) le_rfl hR.le hx) kx ky)
  have gb2 : IntervalIntegrable (fun x : ℝ => g (x + ((-R : ℝ) : ℂ) * I)) volume 0 R :=
    eb hgc (fun x hx => dz (ao hR.le (by linarith) (by linarith) le_rfl hx) kx ky)
  have gt1 : IntervalIntegrable (fun x : ℝ => g (x + (R : ℂ) * I)) volume (-R) 0 :=
    eb hgc (fun x hx => dz (ao (by linarith) (by linarith) le_rfl hR.le hx) hRm hR0)
  have gt2 : IntervalIntegrable (fun x : ℝ => g (x + (R : ℂ) * I)) volume 0 R :=
    eb hgc (fun x hx => dz (ao hR.le (by linarith) (by linarith) le_rfl hx) hRm hR0)
  have fr : IntervalIntegrable (fun y : ℝ => f ((R : ℂ) + y * I)) volume (-R) R :=
    qb hfc (fun y hy => pz wr hy hR0)
  have gr : IntervalIntegrable (fun y : ℝ => g ((R : ℂ) + y * I)) volume (-R) R :=
    qb hgc (fun y hy => pz hRm hy hR0)
  unfold RI at hP1 hP2
  rw [← intervalIntegral.integral_add_adjacent_intervals fb1 fb2,
    ← intervalIntegral.integral_add_adjacent_intervals ft1 ft2] at hP1
  rw [← intervalIntegral.integral_add_adjacent_intervals gb1 gb2,
    ← intervalIntegral.integral_add_adjacent_intervals gt1 gt2] at hP2
  have hA1 := intervalIntegral.integral_sub fb2 gb2
  have hA2 := intervalIntegral.integral_sub ft2 gt2
  have hA3 := intervalIntegral.integral_sub fr gr
  have key : 2 * Real.pi * I * (G 0 - GX a X 0) =
      ((∫ x in (0 : ℝ)..R, (f (x + ((-R : ℝ) : ℂ) * I) - g (x + ((-R : ℝ) : ℂ) * I))) -
        (∫ x in (0 : ℝ)..R, (f (x + (R : ℂ) * I) - g (x + (R : ℂ) * I))) +
        I * (∫ y in (-R)..R, (f ((R : ℂ) + y * I) - g ((R : ℂ) + y * I)))) +
      ((∫ x in (-δ)..0, f (x + ((-R : ℝ) : ℂ) * I)) - (∫ x in (-δ)..0, f (x + (R : ℂ) * I)) -
        I * (∫ y in (-R)..R, f (((-δ : ℝ) : ℂ) + y * I))) -
      ((∫ x in (-R)..0, g (x + ((-R : ℝ) : ℂ) * I)) - (∫ x in (-R)..0, g (x + (R : ℂ) * I)) -
        I * (∫ y in (-R)..R, g (((-R : ℝ) : ℂ) + y * I))) := by
    rw [mul_sub, ← hP1, ← hP2, hA1, hA2, hA3]
    ring
  have wp : 0 < R ^ 2 := by positivity
  have pA : ∀ z : ℂ, 0 < z.re -> z.re ≤ R -> |z.im| = R -> ‖f z - g z‖ ≤ 3 * B / R ^ 2 := by
    intro z h1 h2 h3
    have e : f z - g z = (Gint a z - GX a X z) * KN L R z / z := by
      simp only [hfdef, hgdef, hGeq z h1]; ring
    rw [e]
    have := bk (L := L) (R := R) (P := Gint a z - GX a X z) (z := z)
      (bc hmeas hbd h1 hX1) (fk hR h3 (by rw [abs_of_pos h1]; exact h2))
      (by rw [← h3]; exact abs_im_le_norm z) hR (by positivity)
    calc _ ≤ _ := this
      _ = 3 * B / R ^ 2 := by rw [abs_of_pos h1]; have := h1.ne'; field_simp
  have pAv : ∀ z : ℂ, z.re = R -> |z.im| ≤ R -> ‖f z - g z‖ ≤ 5 * B / R ^ 2 := by
    intro z h1 h3
    have h1' : 0 < z.re := h1 ▸ hR
    have e : f z - g z = (Gint a z - GX a X z) * KN L R z / z := by
      simp only [hfdef, hgdef, hGeq z h1']; ring
    rw [e]
    have := bk (L := L) (R := R) (P := Gint a z - GX a X z) (z := z)
      (bc hmeas hbd h1' hX1) (iw hR (by rw [h1, abs_of_pos hR]) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_of_pos hR] at this; exact this) hR (by norm_num)
    calc _ ≤ _ := this
      _ = 5 * B / R ^ 2 := by rw [h1]; field_simp
  have pH : ∀ z : ℂ, -R ≤ z.re -> z.re ≤ 0 -> |z.im| = R -> ‖g z‖ ≤ 3 * B / R ^ 2 := by
    intro z h1 h2 h3
    have hzR : |z.re| ≤ R := abs_le.mpr ⟨h1, by linarith⟩
    have hzn : R ≤ ‖z‖ := by rw [← h3]; exact abs_im_le_norm z
    rcases lt_or_eq_of_le h2 with h2 | h2
    · have := bk (L := L) (R := R) (P := GX a X z) (z := z)
        (be hbd h2 hX1) (fk hR h3 hzR) hzn hR (by positivity)
      calc _ ≤ _ := this
        _ = 3 * B / R ^ 2 := by
          rw [abs_of_neg h2]; have : z.re ≠ 0 := by linarith
          field_simp
    · have := bk (L := L) (R := R) (P := GX a X z) (z := z) le_rfl (fk hR h3 hzR) hzn hR
        (by positivity)
      rw [h2] at this
      simp only [abs_zero, mul_zero, zero_div] at this
      exact this.trans (by positivity)
  have pHv : ∀ z : ℂ, z.re = -R -> |z.im| ≤ R -> ‖g z‖ ≤ 5 * B / R ^ 2 := by
    intro z h1 h3
    have h1' : z.re < 0 := by linarith
    have := bk (L := L) (R := R) (P := GX a X z) (z := z)
      (be hbd h1' hX1) (iw hR (by rw [h1, abs_neg, abs_of_pos hR]) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_neg, abs_of_pos hR] at this; exact this) hR
      (by norm_num)
    calc _ ≤ _ := this
      _ = 5 * B / R ^ 2 := by rw [h1, neg_neg]; field_simp
  have pF : ∀ z : ℂ, -δ ≤ z.re -> z.re ≤ 0 -> |z.im| = R -> ‖f z‖ ≤ 3 * M / (R ^ 2 * L) := by
    intro z h1 h2 h3
    have hzR : |z.re| ≤ R := abs_le.mpr ⟨by linarith, by linarith⟩
    have hzD : z ∈ [[-δ, R]] ×ℂ [[-R, R]] := by
      rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact ⟨⟨h1, by linarith⟩, abs_le.mp h3.le⟩
    have hP : ‖G z‖ * Real.exp (z.re * L) ≤ M * Real.exp (z.re * L) :=
      mul_le_mul_of_nonneg_right (hGM z hzD) (Real.exp_pos _).le
    have := bk (L := L) (R := R) (P := G z) (z := z) hP (fk hR h3 hzR)
      (by rw [← h3]; exact abs_im_le_norm z) hR (by positivity)
    have hk := co h2 hL
    calc ‖f z‖ = ‖G z * KN L R z / z‖ := rfl
      _ ≤ _ := this
      _ = 3 * M / R ^ 2 * (|z.re| * Real.exp (z.re * L)) := by field_simp
      _ ≤ 3 * M / R ^ 2 * (1 / L) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = 3 * M / (R ^ 2 * L) := by field_simp
  have pFv : ∀ z : ℂ, z.re = -δ -> |z.im| ≤ R -> ‖f z‖ ≤ 5 * M * Real.exp (-(δ * L)) / δ := by
    intro z h1 h3
    have hzD : z ∈ [[-δ, R]] ×ℂ [[-R, R]] := by
      rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact ⟨⟨by linarith, by linarith⟩, abs_le.mp h3⟩
    have hP : ‖G z‖ * Real.exp (z.re * L) ≤ M * Real.exp (-(δ * L)) := by
      rw [h1, neg_mul]
      exact mul_le_mul_of_nonneg_right (hGM z hzD) (Real.exp_pos _).le
    have := bk (L := L) (R := R) (P := G z) (z := z) hP
      (iw hR (by rw [h1, abs_neg, abs_of_pos hδ]; exact hδR) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_neg, abs_of_pos hδ] at this; exact this) hδ
      (by norm_num)
    calc ‖f z‖ = ‖G z * KN L R z / z‖ := rfl
      _ ≤ _ := this
      _ = 5 * M * Real.exp (-(δ * L)) / δ := by ring
  have jf : |(-R)| = R := by rw [abs_neg, abs_of_pos hR]
  have n1 : ‖∫ x in (0 : ℝ)..R, (f (x + ((-R : ℝ) : ℂ) * I) - g (x + ((-R : ℝ) : ℂ) * I))‖ ≤
      3 * B / R ^ 2 * (R - 0) :=
    nb hR.le (fun x hx => pA _ (by simpa using hx.1) (by simpa using hx.2) (by simpa using jf))
  have n2 : ‖∫ x in (0 : ℝ)..R, (f (x + (R : ℂ) * I) - g (x + (R : ℂ) * I))‖ ≤
      3 * B / R ^ 2 * (R - 0) :=
    nb hR.le (fun x hx => pA _ (by simpa using hx.1) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n3 : ‖∫ y in (-R)..R, (f ((R : ℂ) + y * I) - g ((R : ℂ) + y * I))‖ ≤
      5 * B / R ^ 2 * (R - -R) :=
    nb (by linarith) (fun y hy => pAv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have n4 : ‖∫ x in (-δ)..0, f (x + ((-R : ℝ) : ℂ) * I)‖ ≤ 3 * M / (R ^ 2 * L) * (0 - -δ) :=
    nb (by linarith) (fun x hx => pF _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simpa using jf))
  have n5 : ‖∫ x in (-δ)..0, f (x + (R : ℂ) * I)‖ ≤ 3 * M / (R ^ 2 * L) * (0 - -δ) :=
    nb (by linarith) (fun x hx => pF _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n6 : ‖∫ y in (-R)..R, f (((-δ : ℝ) : ℂ) + y * I)‖ ≤
      5 * M * Real.exp (-(δ * L)) / δ * (R - -R) :=
    nb (by linarith) (fun y hy => pFv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have n7 : ‖∫ x in (-R)..0, g (x + ((-R : ℝ) : ℂ) * I)‖ ≤ 3 * B / R ^ 2 * (0 - -R) :=
    nb (by linarith) (fun x hx => pH _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simpa using jf))
  have n8 : ‖∫ x in (-R)..0, g (x + (R : ℂ) * I)‖ ≤ 3 * B / R ^ 2 * (0 - -R) :=
    nb (by linarith) (fun x hx => pH _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n9 : ‖∫ y in (-R)..R, g (((-R : ℝ) : ℂ) + y * I)‖ ≤ 5 * B / R ^ 2 * (R - -R) :=
    nb (by linarith) (fun y hy => pHv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have qm : ‖2 * Real.pi * I * (G 0 - GX a X 0)‖ = 2 * Real.pi * ‖G 0 - GX a X 0‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    simp
  rw [← qm, key]
  refine (py _ _ _ _ _ _ _ _ _).trans ?_
  set e := Real.exp (-(δ * L)) with hedef
  have he : 0 ≤ e := (Real.exp_pos _).le
  have c1 : 3 * B / R ^ 2 * (R - 0) = 3 * B / R := by field_simp; ring
  have c3 : 5 * B / R ^ 2 * (R - -R) = 10 * B / R := by field_simp; ring
  have c7 : 3 * B / R ^ 2 * (0 - -R) = 3 * B / R := by field_simp; ring
  have c4 : 3 * M / (R ^ 2 * L) * (0 - -δ) = 3 * M * δ / R ^ 2 / L := by field_simp; ring
  have c6 : 5 * M * e / δ * (R - -R) = 10 * M * R / δ * e := by field_simp; ring
  have hCL : (6 * M * δ / R ^ 2 + 10 * M * R / δ) / L =
      6 * M * δ / R ^ 2 / L + 10 * M * R / δ / L := add_div _ _ _
  have hCe : (6 * M * δ / R ^ 2 + 10 * M * R / δ) * e =
      6 * M * δ / R ^ 2 * e + 10 * M * R / δ * e := add_mul _ _ _
  have p1 : 0 ≤ 10 * M * R / δ / L := by positivity
  have p2 : 0 ≤ 6 * M * δ / R ^ 2 * e := by positivity
  have c32 : 32 * B / R = 3 * B / R + 3 * B / R + 10 * B / R + 3 * B / R + 3 * B / R +
      10 * B / R := by ring
  have c44 : 6 * M * δ / R ^ 2 / L = 3 * M * δ / R ^ 2 / L + 3 * M * δ / R ^ 2 / L := by ring
  linarith
end core
section newmanthm
variable {a : ℝ -> ℝ} {B : ℝ}
theorem my (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x -> |a x| ≤ B)
    {G : ℂ -> ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re -> z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re -> G z = Gint a z) :
    Tendsto (fun X => GX a X 0) atTop (𝓝 (G 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have hpe : 0 < Real.pi * ε := mul_pos Real.pi_pos hε
  set R := 32 * (B + 1) / (Real.pi * ε) with hRdef
  have hR : 0 < R := by positivity
  obtain ⟨C, δ, hδ, hb⟩ := dy hmeas hbd hU hHP hG hGeq hR
  have hT : Tendsto (fun X => C / Real.log X + C * Real.exp (-(δ * Real.log X))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun X => C / Real.log X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h2 : Tendsto (fun X => Real.exp (-(δ * Real.log X))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_log_atTop.const_mul_atTop hδ)
    simpa using h1.add (h2.const_mul C)
  have hev := (hT.eventually (gt_mem_nhds hpe)).and (eventually_gt_atTop (1 : ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun X hX => ?_⟩
  obtain ⟨hE, hX1⟩ := hN X hX
  have h32 : 32 * B / R < Real.pi * ε := by
    rw [hRdef, div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have := hb X hX1
  rw [dist_eq_norm, norm_sub_rev]
  nlinarith [Real.pi_pos]
theorem dx (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x -> |a x| ≤ B)
    {G : ℂ -> ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re -> z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re -> G z = Gint a z) :
    Tendsto (fun X => ∫ x in (1 : ℝ)..X, a x / x) atTop (𝓝 (G 0).re) := by
  have h := (Complex.continuous_re.tendsto _).comp (my hmeas hbd hU hHP hG hGeq)
  refine h.congr (fun X => ?_)
  simp only [Function.comp, GX]
  have : ∀ x : ℝ, (a x : ℂ) * (x : ℂ) ^ (-(0 : ℂ) - 1) = ((a x / x : ℝ) : ℂ) := by
    intro x
    rw [neg_zero, zero_sub, cpow_neg_one]
    push_cast
    ring
  simp_rw [this, intervalIntegral.integral_ofReal, ofReal_re]
end newmanthm
section tauberian
theorem uj {S : ℝ -> ℝ} {c l : ℝ} (hc : 0 < c) (ec : Monotone S)
    (hI : Tendsto (fun X => ∫ x in (1 : ℝ)..X, (S x / x - c) / x) atTop (𝓝 l)) :
    Tendsto (fun x => S x / x) atTop (𝓝 c) := by
  set F : ℝ -> ℝ := fun x => (S x / x - c) / x with hF
  set I : ℝ -> ℝ := fun X => ∫ x in (1 : ℝ)..X, F x with hIdef
  have hii : ∀ p q : ℝ, 0 < p -> 0 < q -> IntervalIntegrable F volume p q := by
    intro p q hp hq
    have h0 : ∀ x ∈ [[p, q]], x ≠ 0 := by
      intro x hx
      rcases le_total p q with h | h
      · rw [uIcc_of_le h] at hx; linarith [hx.1]
      · rw [uIcc_of_ge h] at hx; linarith [hx.1]
    have h1 : IntervalIntegrable (fun x => S x * (x⁻¹ * x⁻¹)) volume p q :=
      (ec.intervalIntegrable).mul_continuousOn
        ((continuousOn_inv₀.mono (fun x hx => h0 x hx)).mul
          (continuousOn_inv₀.mono (fun x hx => h0 x hx)))
    have h2 : IntervalIntegrable (fun x : ℝ => c * x⁻¹) volume p q :=
      (ContinuousOn.intervalIntegrable
        (continuousOn_const.mul (continuousOn_inv₀.mono (fun x hx => h0 x hx))))
    refine (h1.sub h2).congr ?_
    intro x _
    simp only [hF]
    ring
  have fb : ∀ p q : ℝ, 1 ≤ p -> 1 ≤ q -> I q - I p = ∫ x in p..q, F x := by
    intro p q hp hq
    exact intervalIntegral.integral_interval_sub_left (hii 1 q one_pos (by linarith))
      (hii 1 p one_pos (by linarith))
  have hC : ∀ μ : ℝ, 0 < μ -> Tendsto (fun x => I (μ * x) - I x) atTop (𝓝 0) := by
    intro μ hμ
    have := (hI.comp (tendsto_id.const_mul_atTop hμ)).sub hI
    simpa using this
  have up : ∀ ε > 0, ∀ᶠ x in atTop, S x / x ≤ c + ε := by
    intro ε hε
    by_contra h
    rw [not_eventually] at h
    set μ := 1 + ε / (2 * c) with hμ
    have hμ1 : 1 < μ := by have : 0 < ε / (2 * c) := by positivity
                           linarith
    have hμ0 : 0 < μ := by linarith
    set d := (c + ε) / μ - c with hd
    have ef : 0 < d := by
      rw [hd, sub_pos, lt_div_iff₀ hμ0, hμ]
      field_simp
      nlinarith
    set κ := d * (μ - 1) / μ with hκ
    have hκpos : 0 < κ := by positivity
    obtain ⟨x, hxS, hxC, hx1⟩ :=
      (h.and_eventually (((hC μ hμ0).eventually (eventually_lt_nhds hκpos)).and
        (eventually_ge_atTop 1))).exists
    have hx0 : 0 < x := by linarith
    have hxS' : (c + ε) * x < S x := by
      rw [not_le, lt_div_iff₀ hx0] at hxS; exact hxS
    have nc : x ≤ μ * x := by nlinarith
    have hge : κ ≤ ∫ t in x..μ * x, F t := by
      have hm := intervalIntegral.integral_mono_on nc
        (intervalIntegrable_const (c := d / (μ * x))) (hii x (μ * x) hx0 (by positivity)) ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        refine le_trans (le_of_eq ?_) hm
        rw [hκ]; field_simp
      · intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hSt : (c + ε) * x < S t := lt_of_lt_of_le hxS' (ec ht.1)
        have h2 : d ≤ S t / t - c := by
          rw [hd, sub_le_sub_iff_right, div_le_div_iff₀ hμ0 ht0]
          have : (c + ε) * t ≤ (c + ε) * (μ * x) := by
            apply mul_le_mul_of_nonneg_left ht.2; linarith
          nlinarith
        have h3 : d / (μ * x) ≤ d / t := div_le_div_of_nonneg_left ef.le ht0 ht.2
        have h4 : d / t ≤ (S t / t - c) / t := div_le_div_of_nonneg_right h2 ht0.le
        simp only [hF]
        linarith
    have := fb x (μ * x) hx1 (by nlinarith)
    simp only [hIdef] at hxC this
    linarith
  have lo : ∀ ε > 0, ε < c -> ∀ᶠ x in atTop, c - ε ≤ S x / x := by
    intro ε hε hεc
    by_contra h
    rw [not_eventually] at h
    set μ := 1 + ε / (2 * c) with hμ
    have hμ1 : 1 < μ := by have : 0 < ε / (2 * c) := by positivity
                           linarith
    have hμ0 : 0 < μ := by linarith
    set d := c - (c - ε) * μ with hd
    have ef : 0 < d := by
      rw [hd, hμ]
      have : (c - ε) * (1 + ε / (2 * c)) = c - ε / 2 - ε ^ 2 / (2 * c) := by field_simp; ring
      rw [this]
      have : 0 < ε ^ 2 / (2 * c) := by positivity
      linarith
    set κ := d * (1 - μ⁻¹) with hκ
    have hκpos : 0 < κ := by
      have : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ1
      have : 0 < 1 - μ⁻¹ := by linarith
      positivity
    have hC' : Tendsto (fun y => I (μ⁻¹ * y) - I y) atTop (𝓝 0) := hC μ⁻¹ (inv_pos.mpr hμ0)
    obtain ⟨y, hyS, hyC, hy1⟩ :=
      (h.and_eventually ((hC'.eventually (eventually_lt_nhds hκpos)).and
        (eventually_ge_atTop μ))).exists
    have hy0 : 0 < y := by linarith
    set x := μ⁻¹ * y with hxdef
    have hx0 : 0 < x := by positivity
    have hx1 : 1 ≤ x := by
      rw [hxdef, ← div_eq_inv_mul, le_div_iff₀ hμ0]; linarith
    have hyx : y = μ * x := by rw [hxdef]; field_simp
    have hyS' : S y < (c - ε) * y := by
      rw [not_le, div_lt_iff₀ hy0] at hyS; exact hyS
    have nc : x ≤ y := by rw [hyx]; nlinarith
    have hle : ∫ t in x..y, F t ≤ -κ := by
      have hm := intervalIntegral.integral_mono_on nc (hii x y hx0 hy0)
        (intervalIntegrable_const (c := -d / y)) ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        refine le_trans hm (le_of_eq ?_)
        rw [hκ, hyx]; field_simp
      · intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hSt : S t < (c - ε) * y := lt_of_le_of_lt (ec ht.2) hyS'
        have hyt : y ≤ μ * t := by rw [hyx]; nlinarith [ht.1]
        have h2 : S t / t - c ≤ -d := by
          rw [hd, div_sub' ht0.ne', div_le_iff₀ ht0]
          have : (c - ε) * y ≤ (c - ε) * (μ * t) :=
            mul_le_mul_of_nonneg_left hyt (by linarith)
          nlinarith
        have h3 : (S t / t - c) / t ≤ -d / t := div_le_div_of_nonneg_right h2 ht0.le
        have h4 : -d / t ≤ -d / y := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left ef.le ht0 ht.2
        simp only [hF]
        linarith
    have := fb x y hx1 (by linarith)
    simp only [hIdef] at hyC this
    linarith
  rw [tendsto_order]
  constructor
  · intro a' ha'
    set ε := min ((c - a') / 2) (c / 2) with hε
    have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
    have hεc : ε < c := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hεa : ε < c - a' := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    filter_upwards [lo ε hε0 hεc] with x hx
    linarith
  · intro a' ha'
    filter_upwards [up ((a' - c) / 2) (by linarith)] with x hx
    linarith
end tauberian
section application
open ArithmeticFunction ArithmeticFunction.vonMangoldt DirichletCharacter
variable {q : ℕ}
noncomputable def psiAP (b : Zm q) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, residueClass b k
theorem bq (b : Zm q) (x : ℝ) : 0 ≤ psiAP b x :=
  Finset.sum_nonneg fun k _ => residueClass_nonneg b k
theorem eu (b : Zm q) : Monotone (psiAP b) := by
  intro x y hxy
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor hxy))
  intro k _ _; exact residueClass_nonneg b k
theorem ap (n : ℕ) : Finset.Icc 1 n = Finset.Ioc 0 n := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
theorem dv (b : Zm q) {x : ℝ} (hx : 0 ≤ x) : psiAP b x ≤ (Real.log 4 + 4) * x := by
  refine le_trans ?_ (Chebyshev.psi_le_const_mul_self hx)
  rw [Chebyshev.psi, psiAP, ap]
  exact Finset.sum_le_sum fun k _ => residueClass_le b k
theorem ay (b : Zm q) : Measurable (psiAP b) :=
  (measurable_from_nat (f := fun n => ∑ k ∈ Finset.Icc 1 n, residueClass b k)).comp
    Nat.measurable_floor
theorem bb (b : Zm q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x| ≤ Real.log 4 + 4 := by
  have hx0 : 0 < x := by linarith
  rw [abs_of_nonneg (div_nonneg (bq b x) hx0.le), div_le_iff₀ hx0]
  exact dv b hx0.le
theorem lh (b : Zm q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x - (q.totient : ℝ)⁻¹| ≤ Real.log 4 + 4 + (q.totient : ℝ)⁻¹ := by
  have h1 := bb b hx
  have h2 : 0 ≤ (q.totient : ℝ)⁻¹ := by positivity
  calc _ ≤ |psiAP b x / x| + |(q.totient : ℝ)⁻¹| := abs_sub _ _
    _ ≤ _ := by rw [abs_of_nonneg h2]; linarith
theorem dj (b : Zm q) :
    Measurable (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) :=
  ((ay b).div measurable_id).sub measurable_const
variable [NeZero q]
def Uq (q : ℕ) [NeZero q] : Set ℂ :=
  {z | z + 1 ≠ 0} ∩ {z | LFunctionTrivChar₁ q (z + 1) ≠ 0} ∩
    ⋂ χ ∈ {χ : DirichletCharacter ℂ q | χ ≠ 1}, {z | LFunction χ (z + 1) ≠ 0}
theorem lg : IsOpen (Uq q) := by
  refine ((isOpen_ne_fun (by fun_prop) continuous_const).inter
    (isOpen_ne_fun ((differentiable_LFunctionTrivChar₁ q).continuous.comp (by fun_prop))
      continuous_const)).inter ?_
  refine Set.Finite.isOpen_biInter (Set.toFinite _) fun χ hχ => ?_
  exact isOpen_ne_fun ((differentiable_LFunction hχ).continuous.comp (by fun_prop))
    continuous_const
theorem LFunctionTrivChar₁_ne_zero {s : ℂ} (hs : 1 ≤ s.re) : LFunctionTrivChar₁ q s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | h1
  · exact LFunctionTrivChar₁_apply_one_ne_zero q
  · simp only [LFunctionTrivChar₁, Function.update_of_ne h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (LFunction_ne_zero_of_one_le_re 1 (.inr h1) hs)
theorem mz {z : ℂ} (hz : 0 ≤ z.re) : z ∈ Uq q := by
  have hs : 1 ≤ (z + 1).re := by simp; linarith
  refine ⟨⟨?_, LFunctionTrivChar₁_ne_zero hs⟩, ?_⟩
  · intro h; have := congrArg Complex.re h; simp at this; linarith
  · simp only [mem_iInter₂, mem_ofPred_eq]
    intro χ hχ
    exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs
noncomputable def Gq (b : Zm q) (z : ℂ) : ℂ :=
  (LFunctionResidueClassAux b (z + 1) - (q.totient : ℂ)⁻¹) / (z + 1)
theorem bg (b : Zm q) {s : ℂ} (h1 : LFunctionTrivChar₁ q s ≠ 0)
    (h2 : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 -> LFunction χ s ≠ 0) :
    DifferentiableAt ℂ (LFunctionResidueClassAux b) s := by
  unfold LFunctionResidueClassAux
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.sub
  · apply DifferentiableAt.div _ (differentiable_LFunctionTrivChar₁ q s) h1
    exact (((differentiable_LFunctionTrivChar₁ q).analyticAt s).deriv.differentiableAt).neg
  · apply DifferentiableAt.fun_sum
    intro χ hχ
    have hχ1 : χ ≠ 1 := by simpa using hχ
    apply DifferentiableAt.div _ (differentiable_LFunction hχ1 s) (h2 χ hχ1)
    exact (((differentiable_LFunction hχ1).analyticAt s).deriv.differentiableAt).const_mul _
theorem bh (b : Zm q) : DifferentiableOn ℂ (Gq b) (Uq q) := by
  intro z hz
  obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hz
  simp only [mem_iInter₂, mem_ofPred_eq] at hz1 hz2 hz3
  apply DifferentiableAt.differentiableWithinAt
  unfold Gq
  have hD : DifferentiableAt ℂ
      (fun w => LFunctionResidueClassAux b (w + 1) - (q.totient : ℂ)⁻¹) z :=
    ((bg b hz2 hz3).comp z (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w + 1) z)).sub_const _
  exact hD.div (by fun_prop) hz1
theorem rl (b : Zm q) (hb : IsUnit b) {z : ℂ} (hz : 0 < z.re) :
    Gq b z = Gint (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) z := by
  set s := z + 1 with hsdef
  have hs : 1 < s.re := by simp [hsdef]; linarith
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
  have hre : (-z - 1).re < -1 := by simp; linarith
  have I1 : IntegrableOn (fun t : ℝ => ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) (Ioi 1) :=
    ac ((ay b).div measurable_id)
      (fun x hx => bb b hx) hz le_rfl
  have I2 : IntegrableOn (fun t : ℝ => ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1)) (Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt hre one_pos).const_mul _
  have h1 : Gint (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) z =
      (∫ t in Ioi (1 : ℝ), ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) -
        ∫ t in Ioi (1 : ℝ), ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1) := by
    unfold Gint
    rw [← integral_sub I1 I2]
    congr 1; ext t; push_cast; ring
  have h2 : ∫ t in Ioi (1 : ℝ), ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1) =
      ((q.totient : ℝ)⁻¹ : ℂ) / z := by
    rw [integral_const_mul, integral_Ioi_cpow_of_lt hre one_pos]
    simp only [ofReal_one, one_cpow, sub_add_cancel]
    field_simp
  have h3 : ∫ t in Ioi (1 : ℝ), ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) =
      ∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ((residueClass b k : ℝ) : ℂ)) *
        (t : ℂ) ^ (-(s + 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by simp at ht; linarith)
    have e : -(s + 1) = (-z - 1) - 1 := by rw [hsdef]; ring
    simp only [e, cpow_sub _ _ ht0, cpow_one, psiAP]
    push_cast
    field_simp
  have hS : LSeriesSummable (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re
      ((abscissaOfAbsConv_residueClass_le_one b).trans_lt (by exact_mod_cast hs))
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) k) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (Real.log 4 + 4) (Eventually.of_forall fun n => ?_)
    have e : (∑ k ∈ Finset.Icc 1 n, (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) k) = ((psiAP b n : ℝ) : ℂ) := by
      simp [psiAP, Nat.floor_natCast]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bq b _),
      Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact dv b (Nat.cast_nonneg _)
  have h4 := LSeries_eq_mul_integral (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) zero_le_one hs hS hO
  have h5 := eqOn_LFunctionResidueClassAux hb (show s ∈ {s : ℂ | 1 < s.re} from hs)
  simp only at h5
  have hsz : s - 1 = z := by rw [hsdef]; ring
  rw [hsz] at h5
  rw [h1, h2, h3]
  unfold Gq
  rw [← hsdef, h5, h4]
  push_cast
  field_simp
  ring
theorem cw (b : Zm q) (hb : IsUnit b) :
    Tendsto (fun x => psiAP b x / x) atTop (𝓝 (q.totient : ℝ)⁻¹) := by
  have hc : 0 < (q.totient : ℝ)⁻¹ := by
    have : 0 < q.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    positivity
  exact uj hc (eu b)
    (dx (dj b) (fun x hx => lh b hx) lg (fun z hz => mz hz)
      (bh b) (fun z hz => rl b hb hz))
end application
section pnt
theorem gc (x : ℝ) : psiAP (1 : Zm 1) x = Chebyshev.psi x := by
  rw [psiAP, Chebyshev.psi, ap]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Set.indicator_of_mem (s := {n : ℕ | (n : Zm 1) = 1}) (Subsingleton.elim _ _) _
theorem cg : Tendsto (fun x => Chebyshev.psi x / x) atTop (𝓝 1) := by
  have := cw (q := 1) (1 : Zm 1) isUnit_one
  simpa [gc] using this
theorem tendsto_theta_div : Tendsto (fun x => Chebyshev.theta x / x) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have h0 : Tendsto (fun x => (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (𝓝 0) := by
    have vg : Tendsto (fun x : ℝ => C / Real.sqrt x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    refine squeeze_zero' ?_ ?_ vg
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact div_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x)) hx.le
    · filter_upwards [eventually_gt_atTop 0] with x hx
      have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
      calc (Chebyshev.psi x - Chebyshev.theta x) / x ≤ C * Real.sqrt x / x :=
            div_le_div_of_nonneg_right (hC x) hx.le
        _ = C / Real.sqrt x := by
            rw [div_eq_div_iff hx.ne' hs.ne', mul_assoc, hsq]
  have := cg.sub h0
  simp only [sub_zero] at this
  refine this.congr fun x => ?_
  ring
end pnt
end Erdos687PrimeBinPNT
end PrimeNumberTheorem
namespace Erdos687PrimeBin
open Filter Finset Real Topology
open scoped Classical
noncomputable def primeBin (R xi : ℝ) : Fs ℕ :=
  Nat.primesLE ⌊(1+xi)*R⌋₊ \ Nat.primesLE ⌊R⌋₊
theorem mem_primeBin {R xi : ℝ} (hR : 0 ≤ R) (hxi : 0 ≤ xi) (p : ℕ) :
    p ∈ primeBin R xi ↔ p.Prime /\ R < (p : ℝ) /\ (p : ℝ) ≤ (1+xi)*R := by
  have hb : 0 ≤ (1+xi)*R := by positivity
  constructor
  · intro hp
    obtain ⟨hpB,hpR⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hup,au⟩ := Nat.mem_primesLE.mp hpB
    refine ⟨au,?_,(Nat.le_floor_iff hb).mp hup⟩
    by_contra! nm
    exact hpR (Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hR).mpr nm,au⟩)
  · rintro ⟨au,hlo,hhi⟩
    apply Finset.mem_sdiff.mpr
    refine ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hb).mpr hhi,au⟩,?_⟩
    intro hpR
    exact (not_le_of_gt hlo) ((Nat.le_floor_iff hR).mp (Nat.mem_primesLE.mp hpR).1)
theorem primeBin_log_sum {R xi : ℝ} (hR : 0 ≤ R) (hxi : 0 ≤ xi) :
    (∑ p ∈ primeBin R xi,Real.log p) = Chebyshev.theta ((1+xi)*R)-Chebyshev.theta R := by
  have cz : Nat.primesLE ⌊R⌋₊ ⊆ Nat.primesLE ⌊(1+xi)*R⌋₊ := by
    intro p hp
    obtain ⟨hle,au⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hle.trans (Nat.floor_mono (by nlinarith)),au⟩
  rw [Chebyshev.theta_eq_sum_primesLE,Chebyshev.theta_eq_sum_primesLE]
  simpa only [primeBin] using (Finset.sum_sdiff_eq_sub (f := fun p : ℕ => Real.log p) cz)
theorem ce {R xi : ℝ} (hR : 2 ≤ R) (hxi : 0 ≤ xi) (hxi1 : xi ≤ 1) :
    (∑ p ∈ primeBin R xi,Real.log p) ≤ (primeBin R xi).card*(2*Real.log R) := by
  have hR0 : 0 < R := by linarith
  have lt : (1+xi)*R ≤ R^2 := by nlinarith
  have hb0 : 0 < (1+xi)*R := by positivity
  have db : Real.log ((1+xi)*R) ≤ 2*Real.log R := by
    have h := Real.log_le_log hb0 lt
    simpa only [Real.log_pow,Nat.cast_ofNat] using h
  calc
    _ ≤ ∑ _p ∈ primeBin R xi,2*Real.log R := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨au,_,hhi⟩ := (mem_primeBin hR0.le hxi p).mp hp
      exact (Real.log_le_log (by exact_mod_cast au.pos) hhi).trans db
    _ = _ := by simp
theorem gv {R xi : ℝ} (hR : 0 < R) (hxi : 0 ≤ xi) :
    (primeBin R xi).card*Real.log R ≤ ∑ p ∈ primeBin R xi,Real.log p := by
  calc
    _ = ∑ _p ∈ primeBin R xi,Real.log R := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hp
      exact Real.log_le_log hR ((mem_primeBin hR.le hxi p).mp hp).2.1.le
theorem bt {η : ℝ} (hη : 0<η) :
    ∀ᶠ R : ℝ in atTop, 2 ≤ R /\ ∀ t : ℝ,η ≤ t -> t ≤ 1 ->
      |Chebyshev.theta ((1+t)*R)-Chebyshev.theta R-t*R| ≤ t*R/2 := by
  have hl := (Metric.tendsto_atTop.mp Erdos687PrimeBinPNT.tendsto_theta_div) (η/8) (by positivity)
  obtain ⟨M,hM⟩ := hl
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop (2:ℝ)] with R hm hR
  refine ⟨hR,?_⟩
  intro t ht ht1
  have hr : 0 < R := by linarith
  have ht0 := hη.le.trans ht
  have hge : R≤(1+t)*R := by nlinarith
  have hle : (1+t)*R≤2*R := by nlinarith
  have fc (y : ℝ) (hy : R≤y) : |Chebyshev.theta y-y| ≤ η/8*y := by
    have h := (hM y (hm.trans hy)).le
    rw [Real.dist_eq] at h
    have hy0 := hr.trans_le hy
    rw [show Chebyshev.theta y/y-1=(Chebyshev.theta y-y)/y by field_simp] at h
    rw [abs_div,abs_of_pos hy0] at h
    simpa only [one_mul] using (div_le_iff₀ hy0).mp h
  have h := abs_sub (Chebyshev.theta ((1+t)*R) - (1+t)*R) (Chebyshev.theta R-R)
  rw [show Chebyshev.theta ((1+t)*R)-Chebyshev.theta R-t*R =
      (Chebyshev.theta ((1+t)*R)-(1+t)*R)-(Chebyshev.theta R-R) by ring]
  have hb := (fc _ hge).trans (mul_le_mul_of_nonneg_left hle (by positivity))
  have nm := fc _ le_rfl
  have hηR := mul_le_mul_of_nonneg_right ht hr.le
  linarith
theorem ga {eta : ℝ} (heta : 0 < eta) :
    ∀ᶠ R : ℝ in atTop,2 ≤ R /\ ∀ xi : ℝ,eta ≤ xi -> xi ≤ 1 ->
      xi*R/(4*Real.log R) ≤ (primeBin R xi).card /\
      (primeBin R xi).card ≤ 2*xi*R/Real.log R := by
  filter_upwards [bt heta] with R hR
  refine ⟨hR.1,?_⟩
  intro xi hxi hxi1
  have xo := heta.le.trans hxi
  have hR0 : 0 < R := by linarith [hR.1]
  have db : 0 < Real.log R := Real.log_pos (by linarith [hR.1])
  have he := hR.2 xi hxi hxi1
  rw [← primeBin_log_sum hR0.le xo] at he
  have nm := (abs_le.mp he).1
  have hhigh := (abs_le.mp he).2
  have qu := ce hR.1 xo hxi1
  have qv := gv hR0 xo
  constructor
  · apply (div_le_iff₀ (show 0 < 4*Real.log R by positivity)).mpr
    nlinarith only [nm,qu]
  · apply (le_div_iff₀ db).mpr
    have fl := mul_nonneg xo hR0.le
    nlinarith only [hhigh,qv,fl]
lemma cu {z α C : ℝ} (hz : 1 < z) (hα : 0 < α)
    (P : Fs ℕ) {n : ℕ} (hn : 0 < n)
    (hP : ∀ p ∈ P, p.Prime /\ z ^ α ≤ (p : ℝ) /\ p ∣ n)
    (pg : (n : ℝ) ≤ z ^ C) : (P.card : ℝ) ≤ C / α := by
  have mi : (∏ p ∈ P, p) ∣ n :=
    Finset.prod_primes_dvd n (fun p hp => (hP p hp).1.prime) (fun p hp => (hP p hp).2.2)
  have he : z ^ (α * (P.card : ℝ)) ≤ z ^ C := calc
    _ = ∏ _p ∈ P, z ^ α := by rw [Finset.prod_const, Real.rpow_mul_natCast (by positivity)]
    _ ≤ ∏ p ∈ P, (p : ℝ) :=
      Finset.prod_le_prod (fun _ _ => by positivity) (fun p hp => (hP p hp).2.1)
    _ = ((∏ p ∈ P, p : ℕ) : ℝ) := by simp
    _ ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_dvd hn mi
    _ ≤ _ := pg
  exact (le_div_iff₀ hα).mpr (by simpa only [mul_comm] using (Real.rpow_le_rpow_left_iff hz).mp he)
lemma io {ι ν : Type*} (I : Fs ι) (V : Fs ν)
    (ed : ι -> ν -> Prop) [∀ i v, Decidable (ed i v)] {A B : ℝ} (hB : 0 ≤ B)
    (vt : ∀ v ∈ V, ((I.filter (fun i => ed i v)).card : ℝ) ≤ A)
    (abe : ∀ v ∈ V, ∀ w ∈ V, v ≠ w ->
      ((I.filter fun i => ed i v /\ ed i w).card : ℝ) ≤ B) :
    (∑ i ∈ I, ((V.filter (ed i)).card : ℝ)) ^ 2 ≤
      (I.card : ℝ) * ((V.card : ℝ) * A + (V.card : ℝ) ^ 2 * B) := by
  let E (i : ι) (vw : ν × ν) := ed i vw.1 /\ ed i vw.2
  have hpair (i : ι) : (V ×ˢ V).filter (E i) = (V.filter (ed i)) ×ˢ (V.filter (ed i)) := by
    ext ⟨v, w⟩
    simp only [mem_filter, mem_product, E]
    tauto
  have kv : (∑ i ∈ I, ((V.filter (ed i)).card : ℝ) ^ 2) =
      ∑ vw ∈ V ×ˢ V, ((I.filter fun i => E i vw).card : ℝ) := by
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow E (s := I) (t := V ×ˢ V)
    exact_mod_cast (by simpa only [Finset.bipartiteAbove, Finset.bipartiteBelow, hpair, card_product, pow_two] using h :
      (∑ i ∈ I, (V.filter (ed i)).card ^ 2) =
        ∑ vw ∈ V ×ˢ V, (I.filter fun i => E i vw).card)
  have ir : (∑ i ∈ I, ((V.filter (ed i)).card : ℝ) ^ 2) ≤
      (V.card : ℝ) * A + (V.card : ℝ) ^ 2 * B := by
    rw [kv, Finset.sum_product]
    calc
      _ ≤ ∑ v ∈ V, ∑ w ∈ V, ((if v = w then A else 0) + B) := by
        refine Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun w hw => ?_
        by_cases he : v = w
        · subst w
          simpa only [E, and_self, if_true] using (vt v hv).trans (le_add_of_nonneg_right hB)
        · simpa only [E, if_neg he, zero_add] using abe v hv w hw he
      _ = _ := by
        simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, pow_two]
        ring
  exact (sq_sum_le_card_mul_sum_sq (s := I) (f := fun i => ((V.filter (ed i)).card : ℝ))).trans
    (mul_le_mul_of_nonneg_left ir (Nat.cast_nonneg _))
abbrev de (a : ℕ -> ℤ) (r : ℚ) (p : ℕ) : Prop :=
  (r.den : Zm p) * (a p : Zm p) = (r.num : Zm p)
def fn (q r : ℚ) : ℤ := q.num * (r.den : ℤ) - r.num * (q.den : ℤ)
lemma jz {q r : ℚ} (hqr : q ≠ r) : fn q r ≠ 0 := by
  intro h
  exact hqr (Rat.eq_iff_mul_eq_mul.mpr (sub_eq_zero.mp h))
lemma jk (a : ℕ -> ℤ) (q r : ℚ) (p : ℕ)
    (hq : de a q p) (hr : de a r p) : (p : ℤ) ∣ fn q r := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simp only [fn, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  change _ = _ at hq hr
  rw [← hq, ← hr]
  ring
lemma ki {z α : ℝ} (hz : 2 ≤ z) (hα : 0 < α)
    (P : Fs ℕ) (hP : ∀ p ∈ P, p.Prime /\ z ^ α ≤ (p : ℝ)) (a : ℕ -> ℤ)
    {q r : ℚ} (hqr : q ≠ r)
    (hq : |(q.num : ℝ)| ≤ z ^ 4 /\ (q.den : ℝ) ≤ z)
    (hr : |(r.num : ℝ)| ≤ z ^ 4 /\ (r.den : ℝ) ≤ z) :
    ((P.filter fun p => de a q p /\ de a r p).card : ℝ) ≤ 6 / α := by
  apply cu (by linarith : 1 < z) hα _
    (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (jz hqr)))
  · intro p hp
    obtain ⟨hp, hqp, hrp⟩ := mem_filter.mp hp
    exact ⟨(hP p hp).1, (hP p hp).2, Int.natCast_dvd.mp (jk a q r p hqp hrp)⟩
  · rw [Nat.cast_natAbs, Int.cast_abs, fn, Int.cast_sub, Int.cast_mul, Int.cast_mul,
      Int.cast_natCast, Int.cast_natCast, show (6 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast]
    calc
      _ ≤ |(q.num : ℝ) * (r.den : ℝ)| + |(r.num : ℝ) * (q.den : ℝ)| := abs_sub _ _
      _ ≤ z ^ 4 * z + z ^ 4 * z := by
        rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (r.den : ℝ) from Nat.cast_nonneg _),
          abs_of_nonneg (show (0 : ℝ) ≤ (q.den : ℝ) from Nat.cast_nonneg _)]
        exact add_le_add (mul_le_mul hq.1 hr.2 (Nat.cast_nonneg _) (by positivity))
          (mul_le_mul hr.1 hq.2 (Nat.cast_nonneg _) (by positivity))
      _ ≤ z ^ 6 := by nlinarith only [mul_le_mul_of_nonneg_right hz (show 0 ≤ z ^ 5 by positivity)]
lemma oc {z α c A D : ℝ} (hz : 2 ≤ z) (hα : 0 < α) (hc : 0 < c)
    (P : Fs ℕ) (or : 0 < (P.card : ℝ))
    (hP : ∀ p ∈ P, p.Prime /\ z ^ α ≤ (p : ℝ)) (a : ℕ -> ℤ)
    (hA : A ≤ z ^ 4) (hD : D ≤ z) (cm : 6 / α ≤ c ^ 2 * (P.card : ℝ) / 2) :
    ∃ V : Fs ℚ, V.card ≤ ⌈2 / c ^ 2⌉₊ /\
      ∀ r : ℚ, r ∈ V ↔ |(r.num : ℝ)| ≤ A /\ (r.den : ℝ) ≤ D /\
        c * (P.card : ℝ) ≤ ((P.filter (de a r)).card : ℝ) := by
  let U := ((Finset.Icc (-⌊A⌋) ⌊A⌋) ×ˢ Finset.Icc 0 ⌊D⌋₊).image
    (fun x : ℤ × ℕ => (x.1 : ℚ) / (x.2 : ℚ))
  let rj (r : ℚ) := |(r.num : ℝ)| ≤ A /\ (r.den : ℝ) ≤ D /\
    c * (P.card : ℝ) ≤ ((P.filter (de a r)).card : ℝ)
  let V := U.filter rj
  have hV (r : ℚ) : r ∈ V ↔ rj r := by
    refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
    refine mem_image.mpr ⟨(r.num, r.den), mem_product.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩,
      mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩⟩, Rat.num_div_den r⟩
    · rw [neg_le]
      exact Int.le_floor.mpr (by push_cast; exact (neg_le_abs _).trans h.1)
    · exact Int.le_floor.mpr ((le_abs_self _).trans h.1)
    · exact (Nat.le_floor_iff ((Nat.cast_nonneg r.den).trans h.2.1)).mpr h.2.1
  refine ⟨V, ?_, hV⟩
  have kv : (∑ v ∈ V, ((P.filter (de a v)).card : ℝ)) =
      ∑ p ∈ P, ((V.filter fun v => de a v p).card : ℝ) := by
    exact_mod_cast (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (de a) (s := V) (t := P))
  have aao : c * (P.card : ℝ) * (V.card : ℝ) ≤
      ∑ p ∈ P, ((V.filter fun v => de a v p).card : ℝ) := by
    rw [← kv]
    calc
      _ = ∑ _v ∈ V, c * (P.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun v hv => ((hV v).mp hv).2.2
  have hsq := io P V (fun p v => de a v p) (A := (P.card : ℝ)) (B := 6 / α)
    (by positivity) (fun v _ => Nat.cast_le.mpr (Finset.card_filter_le ..))
    (fun v hv w hw hn => ki hz hα P hP a hn
      ⟨((hV v).mp hv).1.trans hA, ((hV v).mp hv).2.1.trans hD⟩
      ⟨((hV w).mp hw).1.trans hA, ((hV w).mp hw).2.1.trans hD⟩)
  have fc : (V.card : ℝ) ≤ 2 / c ^ 2 := by
    by_cases h0 : V.card = 0
    · simp [h0, div_nonneg zero_le_two (sq_nonneg c)]
    have hVpos : 0 < (V.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    have he := (pow_le_pow_left₀ (by positivity) aao 2).trans hsq
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cm (sq_nonneg (V.card : ℝ))) or.le
    have yw : (c ^ 2 * (V.card : ℝ) - 2) * ((P.card : ℝ) ^ 2 * (V.card : ℝ)) ≤ 0 := by
      linarith only [he, hh]
    exact (le_div_iff₀ (sq_pos_of_pos hc)).mpr (by
      have := nonpos_of_mul_nonpos_left yw (by positivity : 0 < (P.card : ℝ) ^ 2 * (V.card : ℝ))
      linarith only [this])
  exact_mod_cast fc.trans (Nat.le_ceil _)
noncomputable def boxExponent {k : ℕ} (ij : Fin k × Fin k) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 ij.1.val + Finsupp.single 1 ij.2.val
lemma dr {k : ℕ} (ij : Fin k × Fin k) : boxExponent ij 0 = ij.1.val := by
  simp [boxExponent]
lemma em {k : ℕ} (ij : Fin k × Fin k) : boxExponent ij 1 = ij.2.val := by
  simp [boxExponent]
lemma iu (k : ℕ) : Function.Injective (@boxExponent k) := by
  intro i j h
  exact Prod.ext (Fin.ext (by simpa only [dr] using congrFun (congrArg DFunLike.coe h) 0))
    (Fin.ext (by simpa only [em] using congrFun (congrArg DFunLike.coe h) 1))
noncomputable def boxPolynomial {k : ℕ} (u : Fin k × Fin k -> ℤ) : MvPolynomial (Fin 2) ℤ :=
  ∑ ij, MvPolynomial.monomial (boxExponent ij) (u ij)
lemma ka {k : ℕ} (u : Fin k × Fin k -> ℤ) (ij : Fin k × Fin k) :
    (boxPolynomial u).coeff (boxExponent ij) = u ij := by
  have he (ab : Fin k × Fin k) : boxExponent ab = boxExponent ij ↔ ab = ij :=
    (iu k).eq_iff
  simp [boxPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, he]
lemma jm {n : ℕ} (u : Fin (n + 1) × Fin (n + 1) -> ℤ) :
    (boxPolynomial u).totalDegree ≤ 2 * n := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro ij _
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two, dr, em]
  simp only [id_eq]
  have := ij.1.isLt
  have := ij.2.isLt
  omega
lemma fe {k : ℕ} (u : Fin k × Fin k -> ℤ) (x y : ℤ) :
    MvPolynomial.eval ![x, y] (boxPolynomial u) = ∑ ij, u ij * x ^ ij.1.val * y ^ ij.2.val := by
  simp only [boxPolynomial, map_sum, MvPolynomial.eval_monomial]
  apply Finset.sum_congr rfl
  intro ij _
  rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, dr, em]
  simp [mul_assoc]
lemma fy {n : ℕ} (u : Fin (n + 1) × Fin (n + 1) -> ℤ) {B M : ℝ}
    (hB : 0 ≤ B) (hM : 1 ≤ M) (hu : ∀ i, |(u i : ℝ)| ≤ B) (x y : ℤ)
    (hx : 0 ≤ (x : ℝ)) (hxx : (x : ℝ) ≤ M) (hy : 0 ≤ (y : ℝ)) (hyy : (y : ℝ) ≤ M) :
    |(MvPolynomial.eval ![x, y] (boxPolynomial u) : ℝ)| ≤
      ((n + 1 : ℕ) : ℝ) ^ 2 * B * M ^ (2 * n) := by
  rw [fe]
  push_cast
  calc
    _ ≤ ∑ ij, |(u ij : ℝ) * (x : ℝ) ^ ij.1.val * (y : ℝ) ^ ij.2.val| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ij : Fin (n + 1) × Fin (n + 1), B * M ^ (2 * n) := by
      refine Finset.sum_le_sum fun ij _ => ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hx _), abs_of_nonneg (pow_nonneg hy _)]
      calc
        _ ≤ B * M ^ ij.1.val * M ^ ij.2.val := by gcongr; exact hu ij
        _ = B * M ^ (ij.1.val + ij.2.val) := by rw [pow_add, mul_assoc]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM ?_) hB
          have := ij.1.isLt
          have := ij.2.isLt
          omega
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_prod, pow_two]; ring
lemma jn {z R S c : ℝ} (hz : 3 ≤ z) (hL : 1 ≤ log z)
    (hR : 2 ≤ R) (hRz : R ≤ z) (lu : 2 ≤ R / (log z) ^ 2) (hS : S ≤ z ^ 3)
    (P : Fs ℕ) (hP : ∀ p ∈ P, p.Prime /\ R < (p : ℝ) /\ (p : ℝ) ≤ 2 * R)
    (wu : (P.card : ℝ) ≤ 2 * R)
    (jr : 140 * R / log z < c * (P.card : ℝ) * log R)
    (a : ℕ -> ℤ) (T : ℕ -> Fs ℤ)
    (hT : (∑ p ∈ P, ((T p).card : ℝ)) ≤ (P.card : ℝ) * R / (log z) ^ 6) :
    ∃ Q : MvPolynomial (Fin 2) ℤ, Q ≠ 0 /\ Q.totalDegree ≤ ⌊R / (log z) ^ 2⌋₊ /\
      ∀ x y : ℤ, 0 ≤ (x : ℝ) -> (x : ℝ) ≤ S -> 0 ≤ (y : ℝ) -> (y : ℝ) ≤ S ->
        c * (P.card : ℝ) ≤ ((P.filter fun p => ∃ s ∈ T p,
          (y : Zm p) = (a p : Zm p) - (s : Zm p) * (x : Zm p)).card : ℝ) ->
        MvPolynomial.eval ![x, y] Q = 0 := by
  let L := log z
  have hL0 : 0 < L := by linarith
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hR0 : 0 < R := by linarith
  let n := ⌊R / (2 * L ^ 2)⌋₊
  let k := n + 1
  let H := 64 * k
  let B := ⌊2 * R⌋₊ + 1
  have zv : 0 < (k : ℝ) := by dsimp [k]; positivity
  have vl (x : ℝ) (hx : 0 ≤ x) : x - 1 < (⌊x⌋₊ : ℝ) /\ (⌊x⌋₊ : ℝ) ≤ x :=
    ⟨by linarith only [Nat.lt_floor_add_one x], Nat.floor_le hx⟩
  have hn := vl (R / (2 * L ^ 2)) (by positivity)
  have hklo : R / L ^ 2 ≤ 2 * (k : ℝ) := by
    dsimp only [k, n]
    push_cast
    linarith only [hn.1, show R / (2 * L ^ 2) = R / L ^ 2 / 2 by ring]
  have hkhi : (k : ℝ) ≤ R / L ^ 2 := by
    dsimp only [k, n]
    push_cast
    linarith only [hn.2, lu, show R / (2 * L ^ 2) = R / L ^ 2 / 2 by ring]
  have ys : 2 * n ≤ ⌊R / L ^ 2⌋₊ := by
    apply (Nat.le_floor_iff (by positivity : 0 ≤ R / L ^ 2)).mpr
    push_cast
    linarith only [hn.2, show R / (2 * L ^ 2) = R / L ^ 2 / 2 by ring]
  have hB (p : ℕ) (hp : p ∈ P) : p < B := by
    exact Nat.lt_succ_of_le ((Nat.le_floor_iff (by positivity)).mpr (hP p hp).2.2)
  have hBgt : 1 < B := by
    dsimp [B]
    have hb : (2 : ℕ) ≤ ⌊2 * R⌋₊ := (Nat.le_floor_iff (by positivity)).mpr (by push_cast; linarith)
    omega
  let I := P.sigma (fun p => T p ×ˢ Finset.range p)
  have hI : (I.card : ℝ) ≤ 4 * (R / L ^ 2) ^ 3 := by
    simp only [I, Finset.card_sigma, Finset.card_product, Finset.card_range, Nat.cast_sum, Nat.cast_mul]
    calc
      _ ≤ ∑ p ∈ P, ((T p).card : ℝ) * (2 * R) := Finset.sum_le_sum fun p hp => by gcongr; exact (hP p hp).2.2
      _ = (∑ p ∈ P, ((T p).card : ℝ)) * (2 * R) := by rw [Finset.sum_mul]
      _ ≤ ((P.card : ℝ) * R / L ^ 6) * (2 * R) := by gcongr
      _ ≤ ((2 * R) * R / L ^ 6) * (2 * R) := by gcongr
      _ = _ := by ring
  have abv : I.card < H * (k * k) := by
    have hh := hI.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hklo 3) (by norm_num : (0 : ℝ) ≤ 4))
    have hc : (I.card : ℝ) < (H : ℝ) * ((k : ℝ) * k) := calc
      _ ≤ 4 * (2 * (k : ℝ)) ^ 3 := hh
      _ < 64 * (k : ℝ) ^ 3 := by nlinarith only [pow_pos zv 3]
      _ = _ := by dsimp only [H]; push_cast; ring
    exact_mod_cast hc
  let tg := (Fin k × Fin k) -> Fin (B ^ H)
  let ar (u : tg) (p : ℕ) (s : ℤ) (x : Zm p) : Zm p :=
    ∑ ij, ((u ij).val : Zm p) * x ^ ij.1.val *
      ((a p : Zm p) - (s : Zm p) * x) ^ ij.2.val
  let uk (u : tg) (t : I) : Fin B := by
    have hp : t.1.1 ∈ P := (mem_sigma.mp t.2).1
    letI : NeZero t.1.1 := ⟨(hP _ hp).1.ne_zero⟩
    exact ⟨(ar u t.1.1 t.1.2.1 (t.1.2.2 : Zm t.1.1)).val,
      (ZMod.val_lt _).trans (hB _ hp)⟩
  have ya : Fintype.card (I -> Fin B) < Fintype.card tg := by
    simp only [tg, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Fintype.card_prod, ← pow_mul]
    exact pow_lt_pow_right₀ hBgt abv
  obtain ⟨u, v, huv, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt uk ya
  let coeff (ij : Fin k × Fin k) : ℤ := ((u ij).val : ℤ) - ((v ij).val : ℤ)
  let Q := boxPolynomial coeff
  have hQ : Q ≠ 0 := by
    intro h
    apply huv
    funext ij
    apply Fin.ext
    have hcq := congrArg (MvPolynomial.coeff (boxExponent ij)) h
    change (boxPolynomial coeff).coeff (boxExponent ij) = (0 : MvPolynomial (Fin 2) ℤ).coeff _ at hcq
    rw [ka, MvPolynomial.coeff_zero] at hcq
    exact_mod_cast sub_eq_zero.mp hcq
  refine ⟨Q, hQ, (jm coeff).trans ys, ?_⟩
  intro x y hx hxx hy hyy hhit
  let W := P.filter (fun p => ∃ s ∈ T p,
    (y : Zm p) = (a p : Zm p) - (s : Zm p) * (x : Zm p))
  let e := MvPolynomial.eval ![x, y] Q
  have eq (p : ℕ) (hp : p ∈ W) : p ∣ e.natAbs := by
    obtain ⟨hpP, s, hs, hys⟩ := mem_filter.mp hp
    let : NeZero p := ⟨(hP p hpP).1.ne_zero⟩
    let t : I := ⟨⟨p, (s, (x : Zm p).val)⟩,
      mem_sigma.mpr ⟨hpP, mem_product.mpr ⟨hs, mem_range.mpr (ZMod.val_lt _)⟩⟩⟩
    have he := congrArg (fun f : I -> Fin B => (f t).val) heq
    have he' : ar u p s (x : Zm p) = ar v p s (x : Zm p) := by
      apply ZMod.val_injective p
      simpa only [uk, t, ZMod.natCast_zmod_val] using he
    apply Int.natCast_dvd.mp
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp only [e, Q, coeff, fe, Int.cast_sum, Int.cast_mul, Int.cast_pow,
      Int.cast_sub, Int.cast_natCast, hys, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr he'
  by_contra he0
  have mi : (∏ p ∈ W, p) ∣ e.natAbs := Finset.prod_primes_dvd _
    (fun p hp => (hP p (mem_filter.mp hp).1).1.prime) eq
  have zq : R ^ W.card ≤ |(e : ℝ)| := calc
    _ = ∏ _p ∈ W, R := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ W, (p : ℝ) := Finset.prod_le_prod (fun _ _ => hR0.le)
      (fun p hp => (hP p (mem_filter.mp hp).1).2.1.le)
    _ = ((∏ p ∈ W, p : ℕ) : ℝ) := by simp
    _ ≤ (e.natAbs : ℝ) := by exact_mod_cast Nat.le_of_dvd (by simpa using he0) mi
    _ = _ := by rw [Nat.cast_natAbs, Int.cast_abs]
  have ve := Real.log_le_log (pow_pos hR0 _) zq
  rw [Real.log_pow] at ve
  have aaz : c * (P.card : ℝ) * log R ≤ log |(e : ℝ)| :=
    (mul_le_mul_of_nonneg_right hhit (Real.log_nonneg (by linarith))).trans ve
  have qw (ij : Fin k × Fin k) : |(coeff ij : ℝ)| ≤ (B : ℝ) ^ H := by
    have hu0 : ((u ij).val : ℝ) < (B : ℝ) ^ H := by exact_mod_cast (u ij).isLt
    have hv0 : ((v ij).val : ℝ) < (B : ℝ) ^ H := by exact_mod_cast (v ij).isLt
    simp only [coeff, Int.cast_sub, Int.cast_natCast]
    exact abs_le.mpr ⟨by linarith only [hv0, Nat.cast_nonneg (α := ℝ) (u ij).val],
      by linarith only [hu0, Nat.cast_nonneg (α := ℝ) (v ij).val]⟩
  have hz0 : 0 < z := by linarith
  have hB0 : 0 < (B : ℝ) := by dsimp [B]; positivity
  have vf : log (B : ℝ) ≤ 2 * L := by
    have hBz : (B : ℝ) ≤ z ^ 2 := by
      have hb := (vl (2 * R) (by positivity)).2
      dsimp only [B]
      push_cast
      nlinarith only [hb, hRz, hz, mul_nonneg hz0.le (sub_nonneg.mpr hz)]
    simpa only [L, Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hB0 hBz
  have zx := fy coeff (B := (B : ℝ) ^ H) (M := z ^ 3)
    (by positivity) (one_le_pow₀ (by linarith)) qw x y hx (hxx.trans hS) hy (hyy.trans hS)
  change |(e : ℝ)| ≤ (k : ℝ) ^ 2 * (B : ℝ) ^ H * (z ^ 3) ^ (2 * n) at zx
  have pe := Real.log_le_log (lt_of_lt_of_le (pow_pos hR0 _) zq) zx
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at pe
  simp only [Nat.cast_mul, Nat.cast_ofNat] at pe
  have hkL : (k : ℝ) * L ≤ R / L := calc
    _ ≤ (R / L ^ 2) * L := mul_le_mul_of_nonneg_right hkhi hL0.le
    _ = _ := by field_simp
  have hnL : (n : ℝ) * L ≤ R / L := by
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hL0.le).trans hkL
  have hkRL : (k : ℝ) ≤ R / L := by
    exact (by simpa using mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg k) :
      (k : ℝ) ≤ (k : ℝ) * L).trans hkL
  have hlogk := Real.log_le_sub_one_of_pos zv
  have hHB := mul_le_mul_of_nonneg_left vf (Nat.cast_nonneg H)
  have hHeq : (H : ℝ) * (2 * L) = 128 * ((k : ℝ) * L) := by dsimp only [H]; push_cast; ring
  change 140 * R / L < c * (P.card : ℝ) * log R at jr
  change _ ≤ 2 * log (k : ℝ) + (H : ℝ) * log (B : ℝ) + 2 * (n : ℝ) * (3 * L) at pe
  rw [hHeq] at hHB
  linarith only [pe, aaz, jr, hkRL, hkL, hnL, hlogk, hHB,
    show 140 * R / L = 140 * (R / L) by ring]
abbrev jq (a : ℕ -> ℤ) (T : ℕ -> Fs ℤ) (p : ℕ) (v : ℤ × ℤ) : Prop :=
  ∃ s ∈ T p, (v.2 : Zm p) = (a p : Zm p) - (s : Zm p) * (v.1 : Zm p)
set_option maxHeartbeats 1200000 in
lemma ko {z R S α η c : ℝ} (hz : 2 ≤ z) (hL : 1 ≤ log z)
    (hα : 0 < α) (hη : 0 < η) (hc : 0 < c) (hS : S ≤ z ^ 3)
    (P : Fs ℕ) (hP : ∀ p ∈ P, p.Prime /\ z ^ α ≤ (p : ℝ))
    (qy : η * R / 4 ≤ (P.card : ℝ) * log z)
    (lw : 6 / α ≤ (c / 4) * (P.card : ℝ))
    (cm : 1 + 4 * (6 / α) / η ≤ (c / 4) ^ 2 * (log z) ^ 5)
    (a : ℕ -> ℤ) (T : ℕ -> Fs ℤ)
    (hT : (∑ p ∈ P, ((T p).card : ℝ)) ≤ (P.card : ℝ) * R / (log z) ^ 6)
    (d : ℕ) (m b : ℤ) (Y : Fs (ℤ × ℤ)) (hd : 0 < d) (hdz : (d : ℝ) ≤ z)
    (ez : ∀ v ∈ Y, (d : ℤ) * v.2 = m * v.1 + b /\
      0 ≤ (v.1 : ℝ) /\ (v.1 : ℝ) ≤ S /\ 0 ≤ (v.2 : ℝ) /\ (v.2 : ℝ) ≤ S)
    (ee : Set.InjOn Prod.fst (Y : Set (ℤ × ℤ))) (hY : R ≤ (Y.card : ℝ)) :
    let r : ℚ := (b : ℚ) / (d : ℚ)
    (∑ p ∈ P.filter (fun p => p ∣ d \/ ¬de a r p), ((Y.filter (jq a T p)).card : ℝ)) ≤
      (c / 2) * (P.card : ℝ) * (Y.card : ℝ) := by
  intro r
  let E := P.filter (fun p => p ∣ d)
  let F := P.filter (fun p => ¬ p ∣ d /\ ¬de a r p)
  let N := (P.card : ℝ)
  let M := (Y.card : ℝ)
  let L := log z
  let C := 6 / α
  have hz1 : 1 < z := by linarith
  have hL0 : 0 < L := by linarith
  have hC : 0 ≤ C := by positivity
  have hz6 : z ≤ z ^ (6 : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hz1.le (by norm_num : (1 : ℝ) ≤ 6)
  have hE : (E.card : ℝ) ≤ C :=
    cu hz1 hα E hd
      (fun p hp => ⟨(hP p (mem_filter.mp hp).1).1, (hP p (mem_filter.mp hp).1).2, (mem_filter.mp hp).2⟩)
      (hdz.trans hz6)
  have hEsum : ∑ p ∈ E, ((Y.filter (jq a T p)).card : ℝ) ≤ (c / 4) * N * M := calc
    _ ≤ ∑ _p ∈ E, M := Finset.sum_le_sum fun p _ => Nat.cast_le.mpr (card_filter_le ..)
    _ = (E.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hE.trans lw) (by positivity)
  let iv (p : ℕ) : Fs (Zm p) := (T p).image fun (s : ℤ) =>
    ((d : Zm p) * (a p : Zm p) - (b : Zm p)) *
      ((m : Zm p) + (d : Zm p) * (s : Zm p))⁻¹
  have hrat : r.num * (d : ℤ) = b * (r.den : ℤ) := by
    have he := (div_eq_div_iff (by exact_mod_cast r.den_ne_zero : (r.den : ℚ) ≠ 0)
      (by exact_mod_cast hd.ne' : (d : ℚ) ≠ 0)).mp (Rat.num_div_den r)
    exact_mod_cast he
  have hres (p : ℕ) (hp : p ∈ F) (v : ℤ × ℤ) (hv : v ∈ Y.filter (jq a T p)) :
      (v.1 : Zm p) ∈ iv p := by
    obtain ⟨hpP, hpd, hpbad⟩ := mem_filter.mp hp
    obtain ⟨hvY, s, hs, hys⟩ := mem_filter.mp hv
    let : Fact p.Prime := ⟨(hP p hpP).1⟩
    have hd0 : (d : Zm p) ≠ 0 := fun h => hpd ((ZMod.natCast_eq_zero_iff d p).mp h)
    have vu := congrArg (fun x : ℤ => (x : Zm p)) hrat
    simp only [Int.cast_mul, Int.cast_natCast] at vu
    have ha0 : (d : Zm p) * (a p : Zm p) - (b : Zm p) ≠ 0 := by
      intro he
      apply hpbad
      unfold de
      apply mul_left_cancel₀ hd0
      calc
        _ = (r.den : Zm p) * ((d : Zm p) * (a p : Zm p)) := by ring
        _ = (r.den : Zm p) * (b : Zm p) := by rw [sub_eq_zero.mp he]
        _ = _ := by linear_combination -vu
    have eq := congrArg (fun x : ℤ => (x : Zm p)) (ez v hvY).1
    simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast] at eq
    rw [hys] at eq
    have he : ((m : Zm p) + (d : Zm p) * (s : Zm p)) * (v.1 : Zm p) =
        (d : Zm p) * (a p : Zm p) - (b : Zm p) := by
      linear_combination -eq
    have hne : (m : Zm p) + (d : Zm p) * (s : Zm p) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at he
      exact ha0 he.symm
    apply mem_image.mpr
    refine ⟨s, hs, ?_⟩
    rw [← div_eq_mul_inv]
    exact (div_eq_iff hne).mpr (he.symm.trans (mul_comm _ _))
  let I := F.sigma iv
  let ed (i : Σ p : ℕ, Zm p) (v : ℤ × ℤ) := (v.1 : Zm i.1) = i.2
  let (i : Σ p : ℕ, Zm p) (v : ℤ × ℤ) : Decidable (ed i v) := Classical.propDecidable _
  have hI : (I.card : ℝ) ≤ N * R / L ^ 6 := by
    simp only [I, Finset.card_sigma, Nat.cast_sum]
    calc
      _ ≤ ∑ p ∈ F, ((T p).card : ℝ) := Finset.sum_le_sum fun p _ =>
        Nat.cast_le.mpr (Finset.card_image_le)
      _ ≤ ∑ p ∈ P, ((T p).card : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ _ := hT
  have ir : ∑ p ∈ F, ((Y.filter (jq a T p)).card : ℝ) ≤
      ∑ i ∈ I, ((Y.filter (ed i)).card : ℝ) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_le_sum fun p hp => ?_
    let Yp := Y.filter (fun v => (v.1 : Zm p) ∈ iv p)
    have kl : ∀ v ∈ Yp, (v.1 : Zm p) ∈ iv p := fun _ hv => (mem_filter.mp hv).2
    have kn := Finset.card_eq_sum_card_fiberwise (f := fun v : ℤ × ℤ => (v.1 : Zm p)) kl
    calc
      _ ≤ (Yp.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card fun v hv =>
        mem_filter.mpr ⟨(mem_filter.mp hv).1, hres p hp v hv⟩)
      _ = _ := by
        have he (j : Zm p) (hj : j ∈ iv p) :
            Yp.filter (fun v => (v.1 : Zm p) = j) = Y.filter (ed ⟨p, j⟩) := by
          ext v
          simp only [Yp, mem_filter, ed]
          constructor
          · rintro ⟨⟨hv, _⟩, he⟩
            exact ⟨hv, he⟩
          · rintro ⟨hv, he⟩
            exact ⟨⟨hv, he ▸ hj⟩, he⟩
        rw [kn, Nat.cast_sum]
        exact Finset.sum_congr rfl fun j hj => by rw [he j hj]
  have zp (v : ℤ × ℤ) (J : Fs (Σ p : ℕ, Zm p))
      (hf : ∀ i ∈ J, ed i v) : Set.InjOn Sigma.fst (J : Set (Σ p : ℕ, Zm p)) := by
    intro i hi j hj hij
    have hv := hf i hi
    have hw := hf j hj
    obtain ⟨p, x⟩ := i
    obtain ⟨q, y⟩ := j
    change p = q at hij
    subst q
    have : x = y := hv.symm.trans hw
    subst y
    rfl
  have vt (v : ℤ × ℤ) (_hv : v ∈ Y) : ((I.filter (fun i => ed i v)).card : ℝ) ≤ N := by
    apply Nat.cast_le.mpr
    exact Finset.card_le_card_of_injOn Sigma.fst
      (fun i hi => (mem_filter.mp (mem_sigma.mp (mem_filter.mp hi).1).1).1)
      (zp v _ fun _ hi => (mem_filter.mp hi).2)
  have abe (v : ℤ × ℤ) (hv : v ∈ Y) (w : ℤ × ℤ) (hw : w ∈ Y) (hvne : v ≠ w) :
      ((I.filter fun i => ed i v /\ ed i w).card : ℝ) ≤ C := by
    let n := (v.1 - w.1).natAbs
    have hn : 0 < n := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr
      (fun h => hvne (ee hv hw h))))
    have pg : (n : ℝ) ≤ z ^ (6 : ℝ) := by
      have hvb := (ez v hv).2
      have hwb := (ez w hw).2
      dsimp only [n]
      rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
      have habs : |(v.1 : ℝ) - (w.1 : ℝ)| ≤ S := abs_le.mpr
        ⟨by linarith only [hvb.1, hwb.2.1], by linarith only [hvb.2.1, hwb.1]⟩
      refine habs.trans (hS.trans ?_)
      rw [show (6 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_right₀ hz1.le (by decide : 3 ≤ 6)
    let D := P.filter (fun p => p ∣ n)
    have hD : (D.card : ℝ) ≤ C := cu hz1 hα D hn
      (fun p hp => ⟨(hP p (mem_filter.mp hp).1).1, (hP p (mem_filter.mp hp).1).2, (mem_filter.mp hp).2⟩) pg
    apply le_trans _ hD
    apply Nat.cast_le.mpr
    refine Finset.card_le_card_of_injOn Sigma.fst (fun i hi => ?_)
      (zp v _ fun _ hi => ((mem_filter (p := fun i => ed i v /\ ed i w)).mp hi).2.1)
    obtain ⟨hiI, hiv, hiw⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨(mem_filter.mp (mem_sigma.mp hiI).1).1, ?_⟩
    apply Int.natCast_dvd.mp
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub]
    exact sub_eq_zero.mpr (hiv.trans hiw.symm)
  have st := io I Y ed hC vt abe
  change (∑ i ∈ I, ((Y.filter (ed i)).card : ℝ)) ^ 2 ≤ (I.card : ℝ) * (M * N + M ^ 2 * C) at st
  have nu := (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) ir 2).trans
    (st.trans (mul_le_mul_of_nonneg_right hI (by positivity)))
  have hRbin : R ≤ (4 / η) * (N * L) := by
    field_simp [hη.ne']
    linarith only [qy]
  have hcore : R * (M * N + M ^ 2 * C) ≤ M ^ 2 * N * L * (1 + 4 * C / η) := calc
    _ = R * M * N + R * M ^ 2 * C := by ring
    _ ≤ M * M * N + ((4 / η) * (N * L)) * M ^ 2 * C := by gcongr
    _ ≤ L * (M * M * N) + ((4 / η) * (N * L)) * M ^ 2 * C :=
      add_le_add (le_mul_of_one_le_left (show 0 ≤ M * M * N by positivity) hL) (le_refl _)
    _ = _ := by ring
  have nu' : (N * R / L ^ 6) * (M * N + M ^ 2 * C) ≤ ((c / 4) * N * M) ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hL0 _)]
    calc
      _ = N * (R * (M * N + M ^ 2 * C)) := by ring
      _ ≤ N * (M ^ 2 * N * L * (1 + 4 * C / η)) := by gcongr
      _ ≤ N * (M ^ 2 * N * L * ((c / 4) ^ 2 * L ^ 5)) := by gcongr
      _ = _ := by ring
  have hFsum : ∑ p ∈ F, ((Y.filter (jq a T p)).card : ℝ) ≤ (c / 4) * N * M := by
    by_contra! h
    exact (not_lt_of_ge (nu.trans nu')) (pow_lt_pow_left₀ h (by dsimp [N, M]; positivity) (by decide : (2 : ℕ) ≠ 0))
  let bad := P.filter (fun p => p ∣ d \/ ¬de a r p)
  have xv : bad.filter (fun p => p ∣ d) = E := by
    ext p
    simp only [bad, E, mem_filter]
    tauto
  have xu : bad.filter (fun p => ¬ p ∣ d) = F := by
    ext p
    simp only [bad, F, mem_filter]
    tauto
  change (∑ p ∈ bad, ((Y.filter (jq a T p)).card : ℝ)) ≤ (c / 2) * N * M
  rw [← Finset.sum_filter_add_sum_filter_not bad (fun p => p ∣ d), xv, xu]
  linarith only [hEsum, hFsum]
lemma eh {α K : ℝ} (hα : 0 < α) (hK : 0 < K) :
    ∀ᶠ z : ℝ in atTop, K * (log z) ^ 2 ≤ z ^ α := by
  have hε : 0 < 1 / Real.sqrt K := by positivity
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    (isLittleO_log_rpow_atTop (r := α / 2) (by positivity)).bound hε] with z hz h
  have hz0 : 0 < z := by linarith
  have db : 0 ≤ log z := Real.log_nonneg (by linarith)
  simp only [Real.norm_eq_abs, abs_of_nonneg db, abs_of_nonneg (Real.rpow_nonneg hz0.le _)] at h
  rw [one_div_mul_eq_div] at h
  have hl : Real.sqrt K * log z ≤ z ^ (α / 2) := by
    simpa only [mul_comm] using (le_div_iff₀ (Real.sqrt_pos.mpr hK)).mp h
  calc
    K * (log z) ^ 2 = (Real.sqrt K * log z) ^ 2 := by rw [mul_pow, Real.sq_sqrt hK.le]
    _ ≤ (z ^ (α / 2)) ^ 2 := pow_le_pow_left₀ (mul_nonneg (by positivity) db) hl 2
    _ = z ^ α := by rw [← Real.rpow_natCast, ← Real.rpow_mul hz0.le]; norm_num
end Erdos687PrimeBin
open Erdos687PrimeBin Filter Finset Real
open scoped Classical
set_option maxHeartbeats 1000000 in
theorem ag : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro η α c hη hα hc
  let C := (6 : ℝ) / α
  let K₁ := 8 * C / (η * c ^ 2)
  let K₂ := 16 * C / (η * c)
  let K := 2 + K₁ + K₂
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁, C]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp [K₂, C]; positivity
  have hK : 0 < K := by dsimp only [K]; linarith only [hK₁, hK₂]
  obtain ⟨R₀, kn⟩ := eventually_atTop.mp (ga hη)
  filter_upwards [eventually_ge_atTop (3 : ℝ), tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (100 : ℝ),
    (tendsto_rpow_atTop hα).eventually_ge_atTop R₀, eh hα hK,
    tendsto_log_atTop.eventually_gt_atTop (560 / (c * η)),
    tendsto_log_atTop.eventually_ge_atTop ((1 + 4 * C / η) / (c / 4) ^ 2)] with
    z hz hL hLL hzR hscaleZ hlogPoly hlogLine
  change 100 ≤ log (log z) at hLL
  dsimp only
  intro R θ S hRlo hRhi hθlo hθhi _hS0 hS
  let P := primeBin R θ
  let Z := exp (log z / log (log z))
  change 0 < P.card /\ _ /\ _
  have hz0 : 0 < z := by linarith
  have hz1 : 1 ≤ z := by linarith
  have hL0 : 0 < log z := by linarith
  have hθ0 : 0 ≤ θ := hη.le.trans hθlo
  obtain ⟨hR2, hcountR⟩ := kn R (hzR.trans hRlo)
  have hR0 : 0 < R := by linarith
  have hR1 : 1 < R := by linarith
  have hRz : R ≤ z := hRhi.trans (by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hz1 (by norm_num : (1 : ℝ) / 100 ≤ 1))
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime /\ R < (p : ℝ) /\ (p : ℝ) ≤ 2 * R := by
    obtain ⟨au, hlo, hhi⟩ := (mem_primeBin hR0.le hθ0 p).mp hp
    refine ⟨au, hlo, hhi.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by linarith) hR0.le
  have hPα (p : ℕ) (hp : p ∈ P) : p.Prime /\ z ^ α ≤ (p : ℝ) :=
    ⟨(hP p hp).1, hRlo.trans (hP p hp).2.1.le⟩
  have wu : (P.card : ℝ) ≤ 2 * R := by
    have hs : P ⊆ Finset.Icc 1 ⌊2 * R⌋₊ := by
      intro p hp
      exact mem_Icc.mpr ⟨(hP p hp).1.one_lt.le,
        (Nat.le_floor_iff (by positivity)).mpr (hP p hp).2.2⟩
    have hb := Finset.card_le_card hs
    rw [Nat.card_Icc] at hb
    have hn : P.card ≤ ⌊2 * R⌋₊ := by omega
    exact (Nat.cast_le.mpr hn).trans (Nat.floor_le (by positivity))
  have hlR : 0 < log R := log_pos hR1
  have wf : η * R / 4 ≤ (P.card : ℝ) * log R := by
    have hcR := (div_le_iff₀ (by positivity : 0 < 4 * log R)).mp (hcountR θ hθlo hθhi).1
    have hηR := mul_le_mul_of_nonneg_right hθlo hR0.le
    change θ * R ≤ (P.card : ℝ) * (4 * log R) at hcR
    linarith only [hcR, hηR]
  have qy : η * R / 4 ≤ (P.card : ℝ) * log z :=
    wf.trans (mul_le_mul_of_nonneg_left (log_le_log hR0 hRz) (Nat.cast_nonneg _))
  have or : 0 < (P.card : ℝ) :=
    pos_of_mul_pos_left ((by positivity : 0 < η * R / 4).trans_le wf) hlR.le
  have la := hscaleZ.trans hRlo
  have tc : 2 ≤ R / (log z) ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hL0)).mpr
    exact (mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith only [hK₁, hK₂]) (sq_nonneg _)).trans la
  have tc' : K * log z ≤ R := by
    have hLL' : log z ≤ (log z) ^ 2 := by
      simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hL hL0.le
    exact (mul_le_mul_of_nonneg_left hLL' hK.le).trans la
  have hcardK : η * K / 4 ≤ (P.card : ℝ) := by
    apply le_of_mul_le_mul_right _ hL0
    calc
      _ = η * (K * log z) / 4 := by ring
      _ ≤ η * R / 4 := by gcongr
      _ ≤ _ := qy
  have hcoll : C ≤ c ^ 2 * (P.card : ℝ) / 2 := calc
    C = c ^ 2 * (η * K₁ / 4) / 2 := by
      dsimp only [K₁]
      field_simp [hc.ne', hη.ne']
      ring
    _ ≤ c ^ 2 * (η * K / 4) / 2 := by
      gcongr
      dsimp only [K]
      linarith only [hK₂]
    _ ≤ _ := by gcongr
  have mj : C ≤ (c / 4) * (P.card : ℝ) := calc
    C = (c / 4) * (η * K₂ / 4) := by
      dsimp only [K₂]
      field_simp [hc.ne', hη.ne']
      ring
    _ ≤ (c / 4) * (η * K / 4) := by
      gcongr
      dsimp only [K]
      linarith only [hK₁]
    _ ≤ _ := by gcongr
  have cm : 1 + 4 * C / η ≤ (c / 4) ^ 2 * (log z) ^ 5 := calc
    _ ≤ log z * (c / 4) ^ 2 := (div_le_iff₀ (sq_pos_of_pos (by positivity : 0 < c / 4))).mp hlogLine
    _ ≤ _ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [pow_one] using (pow_le_pow_right₀ hL (by decide : 1 ≤ 5))) (sq_nonneg _)
  have jr : 140 * R / log z < c * (P.card : ℝ) * log R := calc
    _ < (c * η / 4) * R := by
      apply (div_lt_iff₀ hL0).mpr
      have hh := (div_lt_iff₀ (mul_pos hc hη)).mp hlogPoly
      nlinarith only [mul_lt_mul_of_pos_right hh hR0]
    _ = c * (η * R / 4) := by ring
    _ ≤ c * ((P.card : ℝ) * log R) := mul_le_mul_of_nonneg_left wf hc.le
    _ = _ := by ring
  have hR_half : R ≤ z ^ ((1 : ℝ) / 2) := hRhi.trans (rpow_le_rpow_of_exponent_le hz1 (by norm_num))
  have hZ10 : Z ^ 10 ≤ z ^ ((1 : ℝ) / 2) := by
    dsimp only [Z]
    rw [← Real.exp_nat_mul, rpow_def_of_pos hz0]
    apply exp_le_exp.mpr
    have ye := div_le_div_of_nonneg_left hL0.le (by norm_num : (0 : ℝ) < 100) hLL
    push_cast
    linarith only [ye, hL]
  have hRZ : R * Z ^ 10 ≤ z := calc
    _ ≤ z ^ ((1 : ℝ) / 2) * z ^ ((1 : ℝ) / 2) := by gcongr
    _ = _ := by rw [← rpow_add hz0]; norm_num
  have hSRZ : S * R * Z ^ 10 ≤ z ^ 4 := calc
    _ = S * (R * Z ^ 10) := by ring
    _ ≤ z ^ 3 * z := mul_le_mul hS hRZ (by dsimp [Z]; positivity) (by positivity)
    _ = _ := by ring
  refine ⟨by exact_mod_cast or, ?_, ?_⟩
  · intro a
    exact oc (by linarith only [hz]) hα hc P or hPα a hSRZ hRZ hcoll
  · intro a T hT
    refine ⟨jn hz hL hR2 hRz tc hS P hP wu jr a T hT, ?_⟩
    intro d m b Y hd _hcop hdz ez ee hY
    have hRY : R ≤ (Y.card : ℝ) :=
      hRhi.trans ((rpow_le_rpow_of_exponent_le hz1 (by norm_num)).trans hY)
    exact ko (by linarith only [hz]) hL hα hη hc hS P hPα qy mj cm a T hT
      d m b Y hd (hdz.trans hRZ) ez ee hRY
end OMACombCase2
namespace OMACombCase3
section kitPNT
open Complex MeasureTheory Filter Topology Set Asymptotics
open scoped Interval
namespace H3PrimeEstimates
noncomputable def RI (f : ℂ -> ℂ) (x0 x1 y0 y1 : ℝ) : ℂ :=
  (∫ x : ℝ in x0..x1, f (x + y0 * I)) - (∫ x : ℝ in x0..x1, f (x + y1 * I)) +
    I * (∫ y : ℝ in y0..y1, f (x1 + y * I)) - I * (∫ y : ℝ in y0..y1, f (x0 + y * I))
theorem cp {f : ℂ -> ℂ} {x0 x1 y0 y1 : ℝ}
    (H : DifferentiableOn ℂ f ([[x0, x1]] ×ℂ [[y0, y1]])) : RI f x0 x1 y0 y1 = 0 := by
  have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (x0 + y0 * I)
    (x1 + y1 * I) (by simpa using H)
  simpa [RI, smul_eq_mul] using this
theorem aj {a b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ in (-a)..a, b / (x ^ 2 + b ^ 2) = 2 * Real.arctan (a / b) := by
  have hd : ∀ x ∈ [[-a, a]], HasDerivAt (fun x => Real.arctan (x / b)) (b / (x ^ 2 + b ^ 2)) x := by
    intro x _
    have h1 := (Real.hasDerivAt_arctan (x / b)).comp x ((hasDerivAt_id x).div_const b)
    have hb' : b ≠ 0 := hb.ne'
    have h2 : (1 / (1 + (x / b) ^ 2) * (1 / b)) = b / (x ^ 2 + b ^ 2) := by
      field_simp; ring
    rw [h2] at h1; exact h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp [neg_div, Real.arctan_neg]; ring
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x _; positivity
theorem br (x b : ℝ) (hb : 0 < b) :
    ((x : ℂ) + (-b : ℝ) * I)⁻¹ - ((x : ℂ) + b * I)⁻¹ = 2 * I * ((b / (x ^ 2 + b ^ 2) : ℝ) : ℂ) := by
  have h1 : ((x : ℂ) + (-b : ℝ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h2 : ((x : ℂ) + b * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h3 : ((x : ℂ) ^ 2 + (b : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < x ^ 2 + b ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hp : ((x : ℂ) + (-b : ℝ) * I) * ((x : ℂ) + b * I) = (x : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [inv_sub_inv h1 h2, hp, div_eq_iff h3]
  push_cast
  field_simp
  ring
theorem bv (y a : ℝ) (ha : 0 < a) :
    I * ((a : ℂ) + y * I)⁻¹ - I * (((-a : ℝ) : ℂ) + y * I)⁻¹ =
      2 * I * ((a / (y ^ 2 + a ^ 2) : ℝ) : ℂ) := by
  have h1 : ((a : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h2 : (((-a : ℝ) : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h3 : ((y : ℂ) ^ 2 + (a : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < y ^ 2 + a ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hp : ((a : ℂ) + y * I) * (((-a : ℝ) : ℂ) + y * I) = -((y : ℂ) ^ 2 + (a : ℂ) ^ 2) := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [← mul_sub, inv_sub_inv h1 h2, hp]
  push_cast
  field_simp
  ring
theorem ai {c : ℝ} (hc : c ≠ 0) (x0 x1 : ℝ) :
    IntervalIntegrable (fun x : ℝ => ((x : ℂ) + c * I)⁻¹) volume x0 x1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.im h; simp at this; exact hc this)
theorem ca {c : ℝ} (hc : c ≠ 0) (y0 y1 : ℝ) :
    IntervalIntegrable (fun y : ℝ => ((c : ℂ) + y * I)⁻¹) volume y0 y1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.re h; simp at this; exact hc this)
theorem fg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    RI (fun z => z⁻¹) (-a) a (-b) b = 2 * Real.pi * I := by
  unfold RI
  have e1 : (∫ x : ℝ in (-a)..a, ((x : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹) -
      (∫ x : ℝ in (-a)..a, ((x : ℂ) + (b : ℂ) * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (a / b)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_sub (ai (by linarith) _ _)
      (ai hb.ne' _ _)]
    simp_rw [br _ _ hb]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      aj hb]
  have e2 : I * (∫ y : ℝ in (-b)..b, ((a : ℂ) + y * I)⁻¹) -
      I * (∫ y : ℝ in (-b)..b, (((-a : ℝ) : ℂ) + y * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (b / a)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((ca ha.ne' _ _).const_mul _)
        ((ca (by linarith) _ _).const_mul _)]
    simp_rw [bv _ _ ha]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      aj ha]
  have da : ∀ p q r t : ℂ, p - q + r - t = (p - q) + (r - t) := fun _ _ _ _ => by ring
  rw [da, e1, e2]
  have hab : b / a = (a / b)⁻¹ := by rw [inv_div]
  rw [hab, Real.arctan_inv_of_pos (div_pos ha hb)]
  push_cast
  ring
def ff (f : ℂ -> ℂ) (x0 x1 y0 y1 : ℝ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 x1 /\
  IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 x1 /\
  IntervalIntegrable (fun y : ℝ => f (x1 + y * I)) volume y0 y1 /\
  IntervalIntegrable (fun y : ℝ => f (x0 + y * I)) volume y0 y1
theorem az {f : ℂ -> ℂ} {x0 x1 y0 y1 : ℝ}
    (hf : ContinuousOn f ([[x0, x1]] ×ℂ [[y0, y1]] \ {0}))
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) : ff f x0 x1 y0 y1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply ContinuousOn.intervalIntegrable <;>
    refine hf.comp (Continuous.continuousOn (by fun_prop)) ?_ <;> intro t ht <;>
    simp only [Set.mem_sdiff, mem_reProdIm, mem_singleton_iff] <;>
    refine ⟨⟨by simp [ht], by simp [ht]⟩, fun h => ?_⟩ <;>
    first
    | (have := congrArg Complex.im h; simp at this; tauto)
    | (have := congrArg Complex.re h; simp at this; tauto)
theorem ob {f g : ℂ -> ℂ} {x0 x1 y0 y1 : ℝ} (hf : ff f x0 x1 y0 y1)
    (hg : ff g x0 x1 y0 y1) :
    RI (fun z => f z + g z) x0 x1 y0 y1 = RI f x0 x1 y0 y1 + RI g x0 x1 y0 y1 := by
  unfold RI
  rw [intervalIntegral.integral_add hf.1 hg.1, intervalIntegral.integral_add hf.2.1 hg.2.1,
    intervalIntegral.integral_add hf.2.2.1 hg.2.2.1, intervalIntegral.integral_add hf.2.2.2 hg.2.2.2]
  ring
theorem di (k : ℂ) (f : ℂ -> ℂ) (x0 x1 y0 y1 : ℝ) :
    RI (fun z => k * f z) x0 x1 y0 y1 = k * RI f x0 x1 y0 y1 := by
  unfold RI
  simp only [intervalIntegral.integral_const_mul]
  ring
theorem jp {f g : ℂ -> ℂ} {x0 x1 y0 y1 : ℝ} (h : ∀ z, z ≠ 0 -> f z = g z)
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) :
    RI f x0 x1 y0 y1 = RI g x0 x1 y0 y1 := by
  unfold RI
  have e1 : ∀ c : ℝ, c ≠ 0 -> ∀ x : ℝ, f (x + c * I) = g (x + c * I) := fun c hc x =>
    h _ (fun h' => by have := congrArg Complex.im h'; simp at this; exact hc this)
  have e2 : ∀ c : ℝ, c ≠ 0 -> ∀ y : ℝ, f (c + y * I) = g (c + y * I) := fun c hc y =>
    h _ (fun h' => by have := congrArg Complex.re h'; simp at this; exact hc this)
  simp only [e1 _ hy0, e1 _ hy1, e2 _ hx0, e2 _ hx1]
theorem jo {f : ℂ -> ℂ} {x0 m x1 y0 y1 : ℝ}
    (h1 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 m)
    (h2 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume m x1)
    (h3 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 m)
    (h4 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume m x1) :
    RI f x0 x1 y0 y1 = RI f x0 m y0 y1 + RI f m x1 y0 y1 := by
  unfold RI
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    ← intervalIntegral.integral_add_adjacent_intervals h3 h4]
  ring
theorem oa {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c) :
    RI (fun z => z⁻¹) (-a) c (-b) b = 2 * Real.pi * I := by
  rw [jo (m := a) (ai (by simp; linarith) _ _) (ai (by simp; linarith) _ _)
    (ai hb.ne' _ _) (ai hb.ne' _ _), fg ha hb, cp, add_zero]
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  apply differentiableAt_inv
  intro h
  rw [mem_reProdIm, h] at hz
  simp [uIcc_of_le hac] at hz
  linarith [hz.1]
theorem fq {H : ℂ -> ℂ} {V : Set ℂ} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c)
    (hV : IsOpen V) (hR : [[-a, c]] ×ℂ [[-b, b]] ⊆ V) (hH : DifferentiableOn ℂ H V) :
    RI (fun z => H z / z) (-a) c (-b) b = 2 * Real.pi * I * H 0 := by
  have h0 : (0 : ℂ) ∈ V := hR (by
    simp only [mem_reProdIm, zero_re, zero_im]
    exact ⟨mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩),
      mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)⟩)
  have hg : DifferentiableOn ℂ (dslope H 0) V :=
    (differentiableOn_dslope (hV.mem_nhds h0)).mpr hH
  have hx0 : (-a) ≠ 0 := by linarith
  have hx1 : c ≠ 0 := by linarith
  have hy0 : (-b) ≠ 0 := by linarith
  have hy1 : b ≠ 0 := by linarith
  have np : RI (fun z => H z / z) (-a) c (-b) b =
      RI (fun z => dslope H 0 z + H 0 * z⁻¹) (-a) c (-b) b := by
    apply jp _ hx0 hx1 hy0 hy1
    intro z hz
    rw [dslope_of_ne _ hz, slope_def_field]
    field_simp
    ring
  have hgc : ContinuousOn (dslope H 0) ([[-a, c]] ×ℂ [[-b, b]] \ {0}) :=
    hg.continuousOn.mono (sdiff_subset.trans hR)
  have hic : ContinuousOn (fun z : ℂ => H 0 * z⁻¹) ([[-a, c]] ×ℂ [[-b, b]] \ {0}) := by
    apply ContinuousOn.mul continuousOn_const
    exact continuousOn_inv₀.mono (fun z hz => hz.2)
  rw [np, ob (az hgc hx0 hx1 hy0 hy1) (az hic hx0 hx1 hy0 hy1),
    di, oa ha hb hac, cp (hg.mono hR)]
  ring
noncomputable def GX (a : ℝ -> ℝ) (X : ℝ) (z : ℂ) : ℂ :=
  ∫ x in (1 : ℝ)..X, (a x : ℂ) * (x : ℂ) ^ (-z - 1)
noncomputable def Gint (a : ℝ -> ℝ) (z : ℂ) : ℂ :=
  ∫ x in Ioi (1 : ℝ), (a x : ℂ) * (x : ℂ) ^ (-z - 1)
section analytic
variable {a : ℝ -> ℝ} {B : ℝ}
theorem ak (hbd : ∀ x, 1 ≤ x -> |a x| ≤ B) (z : ℂ) {x : ℝ} (hx : 1 ≤ x) :
    ‖(a x : ℂ) * (x : ℂ) ^ (-z - 1)‖ ≤ B * x ^ (-z.re - 1) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos (by linarith)]
  simp only [sub_re, neg_re, one_re]
  exact mul_le_mul_of_nonneg_right (hbd x hx) (Real.rpow_nonneg (by linarith) _)
theorem cn (hmeas : Measurable a) (z : ℂ) (μ : Measure ℝ) :
    AEStronglyMeasurable (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) μ := by
  apply Measurable.aestronglyMeasurable
  exact (Complex.measurable_ofReal.comp hmeas).mul (Complex.measurable_ofReal.pow_const _)
theorem ac (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x -> |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {c : ℝ} (hc : 1 ≤ c) :
    IntegrableOn (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) (Ioi c) := by
  refine Integrable.mono'
    ((integrableOn_Ioi_rpow_of_lt (by linarith : -z.re - 1 < -1) (by linarith)).const_mul B)
    (cn hmeas z _) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  exact ak hbd z (le_trans hc (le_of_lt hx))
theorem kq (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x -> |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    Gint a z - GX a X z = ∫ x in Ioi X, (a x : ℂ) * (x : ℂ) ^ (-z - 1) := by
  unfold Gint GX
  rw [intervalIntegral.integral_of_le hX, ← Ioc_union_Ioi_eq_Ioi hX,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((ac hmeas hbd hz le_rfl).mono_set Ioc_subset_Ioi_self)
      (ac hmeas hbd hz hX)]
  ring
theorem es (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x -> |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ ≤ B * (X ^ (-z.re) / z.re) := by
  rw [kq hmeas hbd hz hX]
  have vh := (integrableOn_Ioi_rpow_of_lt (by linarith : -z.re - 1 < -1)
    (by linarith : (0 : ℝ) < X)).const_mul B
  calc _ ≤ ∫ x in Ioi X, B * x ^ (-z.re - 1) := by
        refine norm_integral_le_of_norm_le vh ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
        exact ak hbd z (le_trans hX (le_of_lt hx))
    _ = B * (X ^ (-z.re) / z.re) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (by linarith)]
        congr 1
        rw [show -z.re - 1 + 1 = -z.re by ring, neg_div, div_neg, neg_neg]
theorem fa (hbd : ∀ x, 1 ≤ x -> |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ ≤ B * (X ^ (-z.re) / (-z.re)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have h0 : (0 : ℝ) ∉ [[1, X]] := by
    rw [uIcc_of_le hX]; intro h; linarith [h.1]
  unfold GX
  calc _ ≤ ∫ x in (1 : ℝ)..X, B * x ^ (-z.re - 1) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hX
          (Eventually.of_forall fun x hx => ak hbd z (le_of_lt hx.1)) ?_
        exact (intervalIntegral.intervalIntegrable_rpow (Or.inr h0)).const_mul B
    _ = B * ((X ^ (-z.re) - 1) / (-z.re)) := by
        rw [intervalIntegral.integral_const_mul,
          integral_rpow (Or.inr ⟨by intro h; linarith, h0⟩)]
        congr 1
        rw [show -z.re - 1 + 1 = -z.re by ring, Real.one_rpow]
    _ ≤ B * (X ^ (-z.re) / (-z.re)) := by
        apply mul_le_mul_of_nonneg_left _ hB
        apply div_le_div_of_nonneg_right _ (by linarith)
        linarith
theorem ax {X σ : ℝ} (hX : 0 < X) :
    X ^ (-σ) * Real.exp (σ * Real.log X) = 1 := by
  rw [Real.rpow_def_of_pos hX, ← Real.exp_add]
  simp only [mul_neg, Real.exp_eq_one_iff]
  ring
theorem bc (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x -> |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / z.re := by
  have h := mul_le_mul_of_nonneg_right (es hmeas hbd hz hX)
    (Real.exp_pos (z.re * Real.log X)).le
  calc _ ≤ _ := h
    _ = B / z.re * (X ^ (-z.re) * Real.exp (z.re * Real.log X)) := by ring
    _ = B / z.re := by rw [ax (by linarith), mul_one]
theorem be (hbd : ∀ x, 1 ≤ x -> |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / (-z.re) := by
  have h := mul_le_mul_of_nonneg_right (fa hbd hz hX)
    (Real.exp_pos (z.re * Real.log X)).le
  calc _ ≤ _ := h
    _ = B / (-z.re) * (X ^ (-z.re) * Real.exp (z.re * Real.log X)) := by ring
    _ = B / (-z.re) := by rw [ax (by linarith), mul_one]
theorem aw (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x -> |a x| ≤ B)
    {X : ℝ} (hX : 1 ≤ X) : Differentiable ℂ (GX a X) := by
  set f : ℝ -> ℂ := (Ioc 1 X).indicator (fun t => (a t : ℂ)) with hf
  have hfe : ∀ z, GX a X z = mellin f (-z) := by
    intro z
    unfold GX mellin
    rw [intervalIntegral.integral_of_le hX]
    have : ∀ t : ℝ, (t : ℂ) ^ (-z - 1) • f t =
        (Ioc 1 X).indicator (fun t => (a t : ℂ) * (t : ℂ) ^ (-z - 1)) t := by
      intro t; by_cases ht : t ∈ Ioc 1 X <;> simp [f, ht, mul_comm]
    simp_rw [this]
    rw [setIntegral_indicator measurableSet_Ioc]
    have cz : Ioi (0 : ℝ) ∩ Ioc 1 X = Ioc 1 X := inter_eq_right.mpr
      (fun t (ht : t ∈ Ioc 1 X) => show t ∈ Ioi (0 : ℝ) from by simp only [mem_Ioi]; linarith [ht.1])
    rw [cz]
  have vn : GX a X = fun z => mellin f (-z) := funext hfe
  rw [vn]
  intro z
  have hm : DifferentiableAt ℂ (mellin f) (-z) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := -z.re + 1) (b := -z.re - 1) ?_ ?_ ?_ ?_ ?_
    · refine LocallyIntegrable.locallyIntegrableOn (Integrable.locallyIntegrable ?_) _
      rw [hf, integrable_indicator_iff measurableSet_Ioc]
      refine Measure.integrableOn_of_bounded (M := B) (by simp [Real.volume_Ioc])
        (Complex.measurable_ofReal.comp hmeas).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_)
      simpa using hbd x (le_of_lt hx.1)
    · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_gt_atTop X] with t ht
      simp [f, ht.not_ge]
    · simp
    · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      have : t ∉ Ioc 1 X := fun h => by linarith [h.1, ht.2]
      simp [f, this]
    · simp
  exact hm.comp z differentiableAt_id.neg
end analytic
noncomputable def KN (L R : ℝ) (z : ℂ) : ℂ := Complex.exp (z * L) * (1 + z ^ 2 / (R : ℂ) ^ 2)
theorem fs (L R : ℝ) : KN L R 0 = 1 := by simp [KN]
theorem ad (L R : ℝ) : Differentiable ℂ (KN L R) := by
  unfold KN; fun_prop
theorem ku (P z : ℂ) (L R : ℝ) :
    ‖P * KN L R z / z‖ = ‖P‖ * Real.exp (z.re * L) * ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ / ‖z‖ := by
  unfold KN
  rw [norm_div, norm_mul, norm_mul, Complex.norm_exp]
  simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  ring
theorem bk {P z : ℂ} {L R c d e : ℝ} (hP : ‖P‖ * Real.exp (z.re * L) ≤ c)
    (hq : ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ d) (hz : e ≤ ‖z‖) (he : 0 < e) (hd : 0 ≤ d) :
    ‖P * KN L R z / z‖ ≤ c * d / e := by
  rw [ku]
  have h1 : 0 ≤ ‖P‖ * Real.exp (z.re * L) := by positivity
  have hc : 0 ≤ c := le_trans h1 hP
  apply div_le_div₀ (mul_nonneg hc hd) (mul_le_mul hP hq (norm_nonneg _) hc) he hz
theorem fk {z : ℂ} {R : ℝ} (hR : 0 < R) (hy : |z.im| = R) (hx : |z.re| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 * |z.re| / R := by
  set x := z.re
  set y := z.im
  have hz : z = x + y * I := (re_add_im z).symm
  have hy2 : (y : ℂ) ^ 2 = (R : ℂ) ^ 2 := by
    have : y ^ 2 = R ^ 2 := by rw [← sq_abs y, hy]
    exact_mod_cast this
  have hR2 : (R : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (pow_pos hR 2).ne'
  have e : 1 + z ^ 2 / (R : ℂ) ^ 2 = ((x : ℂ) ^ 2 + 2 * x * y * I) / (R : ℂ) ^ 2 := by
    rw [eq_div_iff hR2, add_mul, div_mul_cancel₀ _ hR2, hz]
    linear_combination (-1 : ℂ) * hy2 + (y : ℂ) ^ 2 * I_sq
  rw [e, norm_div]
  have hn : ‖(x : ℂ) ^ 2 + 2 * x * y * I‖ ≤ |x| ^ 2 + 2 * |x| * |y| := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    simp [Complex.norm_real]
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
    div_le_div_iff₀ (by positivity) hR]
  have hx0 := abs_nonneg x
  rw [hy] at hn
  nlinarith [mul_le_mul_of_nonneg_left hx hx0]
theorem iw {z : ℂ} {R : ℝ} (hR : 0 < R) (hx : |z.re| ≤ R) (hy : |z.im| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 5 := by
  have hzn : ‖z‖ ≤ 2 * R := by
    calc ‖z‖ = ‖(z.re : ℂ) + z.im * I‖ := by rw [re_add_im]
      _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * I‖ := norm_add_le _ _
      _ = |z.re| + |z.im| := by simp [Complex.norm_real]
      _ ≤ 2 * R := by linarith
  calc ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ 2 / (R : ℂ) ^ 2‖ := norm_add_le _ _
    _ = 1 + ‖z‖ ^ 2 / R ^ 2 := by
        rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
          norm_one]
    _ ≤ 1 + (2 * R) ^ 2 / R ^ 2 := by
        gcongr
    _ = 5 := by field_simp; ring
theorem co {x L : ℝ} (hx : x ≤ 0) (hL : 0 < L) :
    |x| * Real.exp (x * L) ≤ 1 / L := by
  rw [abs_of_nonpos hx, le_div_iff₀ hL]
  have h1 := Real.add_one_le_exp (-(x * L))
  have h2 : Real.exp (-(x * L)) * Real.exp (x * L) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (x * L)
  nlinarith
theorem eb {F : ℂ -> ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ x ∈ [[p, q]], (x : ℂ) + c * I ∈ S) :
    IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume p q :=
  (hF.comp (Continuous.continuousOn (by fun_prop)) h).intervalIntegrable
theorem qb {F : ℂ -> ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ y ∈ [[p, q]], (c : ℂ) + y * I ∈ S) :
    IntervalIntegrable (fun y : ℝ => F (c + y * I)) volume p q :=
  (hF.comp (Continuous.continuousOn (by fun_prop)) h).intervalIntegrable
theorem dz {x c x0 x1 y0 y1 : ℝ} (hx : x ∈ [[x0, x1]]) (hc : c ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (x : ℂ) + c * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0} := by
  refine ⟨by simp [mem_reProdIm, hx, hc], fun h => ?_⟩
  have := congrArg Complex.im (mem_singleton_iff.mp h); simp at this; exact hc0 this
theorem pz {c y x0 x1 y0 y1 : ℝ} (hc : c ∈ [[x0, x1]]) (hy : y ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (c : ℂ) + y * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0} := by
  refine ⟨by simp [mem_reProdIm, hy, hc], fun h => ?_⟩
  have := congrArg Complex.re (mem_singleton_iff.mp h); simp at this; exact hc0 this
theorem ao {x a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hca : c ≤ a) (hbd : b ≤ d)
    (hx : x ∈ [[a, b]]) : x ∈ [[c, d]] := by
  rw [uIcc_of_le hab] at hx; rw [uIcc_of_le hcd]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
theorem nb {F : ℝ -> ℂ} {C a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Ioc a b, ‖F x‖ ≤ C) :
    ‖∫ x in a..b, F x‖ ≤ C * (b - a) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (f := F) (C := C)
    (fun x hx => h x (by rwa [uIoc_of_le hab] at hx))
  rwa [abs_of_nonneg (by linarith)] at this
theorem py (a1 a2 a3 f1 f2 f3 h1 h2 h3 : ℂ) :
    ‖(a1 - a2 + I * a3) + (f1 - f2 - I * f3) - (h1 - h2 - I * h3)‖ ≤
      ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖f1‖ + ‖f2‖ + ‖f3‖ + ‖h1‖ + ‖h2‖ + ‖h3‖ := by
  have hI : ∀ w : ℂ, ‖I * w‖ = ‖w‖ := fun w => by rw [norm_mul, Complex.norm_I, one_mul]
  have e1 := norm_sub_le ((a1 - a2 + I * a3) + (f1 - f2 - I * f3)) (h1 - h2 - I * h3)
  have e2 := norm_add_le (a1 - a2 + I * a3) (f1 - f2 - I * f3)
  have e3 := norm_add_le (a1 - a2) (I * a3)
  have e4 := norm_sub_le a1 a2
  have e5 := norm_sub_le (f1 - f2) (I * f3)
  have e6 := norm_sub_le f1 f2
  have e7 := norm_sub_le (h1 - h2) (I * h3)
  have e8 := norm_sub_le h1 h2
  rw [hI] at e3 e5 e7
  linarith
section core
variable {a : ℝ -> ℝ} {B : ℝ}
theorem dy (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x -> |a x| ≤ B)
    {G : ℂ -> ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re -> z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re -> G z = Gint a z)
    {R : ℝ} (hR : 0 < R) :
    ∃ C δ : ℝ, 0 < δ /\ ∀ X : ℝ, 1 < X ->
      2 * Real.pi * ‖G 0 - GX a X 0‖ ≤
        32 * B / R + C / Real.log X + C * Real.exp (-(δ * Real.log X)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have hK0 : IsCompact ([[0, R]] ×ℂ [[-R, R]]) := isCompact_uIcc.reProdIm isCompact_uIcc
  have rg : [[0, R]] ×ℂ [[-R, R]] ⊆ U := fun z hz => hHP z (by
    rw [mem_reProdIm, uIcc_of_le hR.le] at hz; exact hz.1.1)
  obtain ⟨δ0, hδ0, hthick⟩ := hK0.exists_cthickening_subset_open hU rg
  set δ := min δ0 R with hδdef
  have hδ : 0 < δ := lt_min hδ0 hR
  have hδR : δ ≤ R := min_le_right _ _
  have hδδ0 : δ ≤ δ0 := min_le_left _ _
  have hDU : [[-δ, R]] ×ℂ [[-R, R]] ⊆ U := by
    intro z hz
    rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)] at hz
    by_cases h0 : 0 ≤ z.re
    · exact rg (by
        rw [mem_reProdIm, uIcc_of_le hR.le, uIcc_of_le (by linarith)]
        exact ⟨⟨h0, hz.1.2⟩, hz.2⟩)
    · apply hthick
      refine Metric.mem_cthickening_of_dist_le z ((z.im : ℂ) * I) δ0 _ ?_ ?_
      · rw [mem_reProdIm, uIcc_of_le hR.le, uIcc_of_le (by linarith)]
        simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          mul_im, add_zero]
        exact ⟨⟨le_rfl, hR.le⟩, hz.2⟩
      · rw [Complex.dist_eq]
        have : z - (z.im : ℂ) * I = (z.re : ℂ) := by
          apply Complex.ext <;> simp
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
        linarith [hz.1.1]
  have hDc : IsCompact ([[-δ, R]] ×ℂ [[-R, R]]) := isCompact_uIcc.reProdIm isCompact_uIcc
  obtain ⟨M0, hM0⟩ := hDc.exists_bound_of_continuousOn (hG.continuousOn.mono hDU)
  set M := max M0 0
  have hM : 0 ≤ M := le_max_right _ _
  have hGM : ∀ z ∈ [[-δ, R]] ×ℂ [[-R, R]], ‖G z‖ ≤ M :=
    fun z hz => (hM0 z hz).trans (le_max_left _ _)
  refine ⟨6 * M * δ / R ^ 2 + 10 * M * R / δ, δ, hδ, fun X hX => ?_⟩
  set L := Real.log X with hLdef
  have hL : 0 < L := Real.log_pos hX
  have hX1 : 1 ≤ X := hX.le
  set f : ℂ -> ℂ := fun z => G z * KN L R z / z with hfdef
  set g : ℂ -> ℂ := fun z => GX a X z * KN L R z / z with hgdef
  have hP1 : RI f (-δ) R (-R) R = 2 * Real.pi * I * G 0 := by
    have := fq (H := fun z => G z * KN L R z) hδ hR hδR hU hDU
      (hG.mul (ad L R).differentiableOn)
    rw [fs, mul_one] at this
    exact this
  have hP2 : RI g (-R) R (-R) R = 2 * Real.pi * I * GX a X 0 := by
    have := fq (H := fun z => GX a X z * KN L R z) hR hR le_rfl isOpen_univ (subset_univ _)
      ((aw hmeas hbd hX1).mul (ad L R)).differentiableOn
    rw [fs, mul_one] at this
    exact this
  have hfc : ContinuousOn f ([[-δ, R]] ×ℂ [[-R, R]] \ {0}) := by
    apply ContinuousOn.div ((hG.continuousOn.mono (sdiff_subset.trans hDU)).mul
      (ad L R).continuous.continuousOn) continuousOn_id
    intro z hz; exact hz.2
  have hgc : ContinuousOn g ([[-R, R]] ×ℂ [[-R, R]] \ {0}) := by
    apply ContinuousOn.div ((aw hmeas hbd hX1).continuous.continuousOn.mul
      (ad L R).continuous.continuousOn) continuousOn_id
    intro z hz; exact hz.2
  have hR0 : R ≠ 0 := hR.ne'
  have ky : (-R) ≠ 0 := by linarith
  have kx : (-R) ∈ [[-R, R]] := left_mem_uIcc
  have hRm : R ∈ [[-R, R]] := right_mem_uIcc
  have wr : R ∈ [[-δ, R]] := right_mem_uIcc
  have hRδ : -R ≤ -δ := by linarith
  have fb1 : IntervalIntegrable (fun x : ℝ => f (x + ((-R : ℝ) : ℂ) * I)) volume (-δ) 0 :=
    eb hfc (fun x hx => dz (ao (by linarith) (by linarith) le_rfl hR.le hx) kx ky)
  have fb2 : IntervalIntegrable (fun x : ℝ => f (x + ((-R : ℝ) : ℂ) * I)) volume 0 R :=
    eb hfc (fun x hx => dz (ao hR.le (by linarith) (by linarith) le_rfl hx) kx ky)
  have ft1 : IntervalIntegrable (fun x : ℝ => f (x + (R : ℂ) * I)) volume (-δ) 0 :=
    eb hfc (fun x hx => dz (ao (by linarith) (by linarith) le_rfl hR.le hx) hRm hR0)
  have ft2 : IntervalIntegrable (fun x : ℝ => f (x + (R : ℂ) * I)) volume 0 R :=
    eb hfc (fun x hx => dz (ao hR.le (by linarith) (by linarith) le_rfl hx) hRm hR0)
  have gb1 : IntervalIntegrable (fun x : ℝ => g (x + ((-R : ℝ) : ℂ) * I)) volume (-R) 0 :=
    eb hgc (fun x hx => dz (ao (by linarith) (by linarith) le_rfl hR.le hx) kx ky)
  have gb2 : IntervalIntegrable (fun x : ℝ => g (x + ((-R : ℝ) : ℂ) * I)) volume 0 R :=
    eb hgc (fun x hx => dz (ao hR.le (by linarith) (by linarith) le_rfl hx) kx ky)
  have gt1 : IntervalIntegrable (fun x : ℝ => g (x + (R : ℂ) * I)) volume (-R) 0 :=
    eb hgc (fun x hx => dz (ao (by linarith) (by linarith) le_rfl hR.le hx) hRm hR0)
  have gt2 : IntervalIntegrable (fun x : ℝ => g (x + (R : ℂ) * I)) volume 0 R :=
    eb hgc (fun x hx => dz (ao hR.le (by linarith) (by linarith) le_rfl hx) hRm hR0)
  have fr : IntervalIntegrable (fun y : ℝ => f ((R : ℂ) + y * I)) volume (-R) R :=
    qb hfc (fun y hy => pz wr hy hR0)
  have gr : IntervalIntegrable (fun y : ℝ => g ((R : ℂ) + y * I)) volume (-R) R :=
    qb hgc (fun y hy => pz hRm hy hR0)
  unfold RI at hP1 hP2
  rw [← intervalIntegral.integral_add_adjacent_intervals fb1 fb2,
    ← intervalIntegral.integral_add_adjacent_intervals ft1 ft2] at hP1
  rw [← intervalIntegral.integral_add_adjacent_intervals gb1 gb2,
    ← intervalIntegral.integral_add_adjacent_intervals gt1 gt2] at hP2
  have hA1 := intervalIntegral.integral_sub fb2 gb2
  have hA2 := intervalIntegral.integral_sub ft2 gt2
  have hA3 := intervalIntegral.integral_sub fr gr
  have key : 2 * Real.pi * I * (G 0 - GX a X 0) =
      ((∫ x in (0 : ℝ)..R, (f (x + ((-R : ℝ) : ℂ) * I) - g (x + ((-R : ℝ) : ℂ) * I))) -
        (∫ x in (0 : ℝ)..R, (f (x + (R : ℂ) * I) - g (x + (R : ℂ) * I))) +
        I * (∫ y in (-R)..R, (f ((R : ℂ) + y * I) - g ((R : ℂ) + y * I)))) +
      ((∫ x in (-δ)..0, f (x + ((-R : ℝ) : ℂ) * I)) - (∫ x in (-δ)..0, f (x + (R : ℂ) * I)) -
        I * (∫ y in (-R)..R, f (((-δ : ℝ) : ℂ) + y * I))) -
      ((∫ x in (-R)..0, g (x + ((-R : ℝ) : ℂ) * I)) - (∫ x in (-R)..0, g (x + (R : ℂ) * I)) -
        I * (∫ y in (-R)..R, g (((-R : ℝ) : ℂ) + y * I))) := by
    rw [mul_sub, ← hP1, ← hP2, hA1, hA2, hA3]
    ring
  have wp : 0 < R ^ 2 := by positivity
  have pA : ∀ z : ℂ, 0 < z.re -> z.re ≤ R -> |z.im| = R -> ‖f z - g z‖ ≤ 3 * B / R ^ 2 := by
    intro z h1 h2 h3
    have e : f z - g z = (Gint a z - GX a X z) * KN L R z / z := by
      simp only [hfdef, hgdef, hGeq z h1]; ring
    rw [e]
    have := bk (L := L) (R := R) (P := Gint a z - GX a X z) (z := z)
      (bc hmeas hbd h1 hX1) (fk hR h3 (by rw [abs_of_pos h1]; exact h2))
      (by rw [← h3]; exact abs_im_le_norm z) hR (by positivity)
    calc _ ≤ _ := this
      _ = 3 * B / R ^ 2 := by rw [abs_of_pos h1]; have := h1.ne'; field_simp
  have pAv : ∀ z : ℂ, z.re = R -> |z.im| ≤ R -> ‖f z - g z‖ ≤ 5 * B / R ^ 2 := by
    intro z h1 h3
    have h1' : 0 < z.re := h1 ▸ hR
    have e : f z - g z = (Gint a z - GX a X z) * KN L R z / z := by
      simp only [hfdef, hgdef, hGeq z h1']; ring
    rw [e]
    have := bk (L := L) (R := R) (P := Gint a z - GX a X z) (z := z)
      (bc hmeas hbd h1' hX1) (iw hR (by rw [h1, abs_of_pos hR]) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_of_pos hR] at this; exact this) hR (by norm_num)
    calc _ ≤ _ := this
      _ = 5 * B / R ^ 2 := by rw [h1]; field_simp
  have pH : ∀ z : ℂ, -R ≤ z.re -> z.re ≤ 0 -> |z.im| = R -> ‖g z‖ ≤ 3 * B / R ^ 2 := by
    intro z h1 h2 h3
    have hzR : |z.re| ≤ R := abs_le.mpr ⟨h1, by linarith⟩
    have hzn : R ≤ ‖z‖ := by rw [← h3]; exact abs_im_le_norm z
    rcases lt_or_eq_of_le h2 with h2 | h2
    · have := bk (L := L) (R := R) (P := GX a X z) (z := z)
        (be hbd h2 hX1) (fk hR h3 hzR) hzn hR (by positivity)
      calc _ ≤ _ := this
        _ = 3 * B / R ^ 2 := by
          rw [abs_of_neg h2]; have : z.re ≠ 0 := by linarith
          field_simp
    · have := bk (L := L) (R := R) (P := GX a X z) (z := z) le_rfl (fk hR h3 hzR) hzn hR
        (by positivity)
      rw [h2] at this
      simp only [abs_zero, mul_zero, zero_div] at this
      exact this.trans (by positivity)
  have pHv : ∀ z : ℂ, z.re = -R -> |z.im| ≤ R -> ‖g z‖ ≤ 5 * B / R ^ 2 := by
    intro z h1 h3
    have h1' : z.re < 0 := by linarith
    have := bk (L := L) (R := R) (P := GX a X z) (z := z)
      (be hbd h1' hX1) (iw hR (by rw [h1, abs_neg, abs_of_pos hR]) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_neg, abs_of_pos hR] at this; exact this) hR
      (by norm_num)
    calc _ ≤ _ := this
      _ = 5 * B / R ^ 2 := by rw [h1, neg_neg]; field_simp
  have pF : ∀ z : ℂ, -δ ≤ z.re -> z.re ≤ 0 -> |z.im| = R -> ‖f z‖ ≤ 3 * M / (R ^ 2 * L) := by
    intro z h1 h2 h3
    have hzR : |z.re| ≤ R := abs_le.mpr ⟨by linarith, by linarith⟩
    have hzD : z ∈ [[-δ, R]] ×ℂ [[-R, R]] := by
      rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact ⟨⟨h1, by linarith⟩, abs_le.mp h3.le⟩
    have hP : ‖G z‖ * Real.exp (z.re * L) ≤ M * Real.exp (z.re * L) :=
      mul_le_mul_of_nonneg_right (hGM z hzD) (Real.exp_pos _).le
    have := bk (L := L) (R := R) (P := G z) (z := z) hP (fk hR h3 hzR)
      (by rw [← h3]; exact abs_im_le_norm z) hR (by positivity)
    have hk := co h2 hL
    calc ‖f z‖ = ‖G z * KN L R z / z‖ := rfl
      _ ≤ _ := this
      _ = 3 * M / R ^ 2 * (|z.re| * Real.exp (z.re * L)) := by field_simp
      _ ≤ 3 * M / R ^ 2 * (1 / L) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = 3 * M / (R ^ 2 * L) := by field_simp
  have pFv : ∀ z : ℂ, z.re = -δ -> |z.im| ≤ R -> ‖f z‖ ≤ 5 * M * Real.exp (-(δ * L)) / δ := by
    intro z h1 h3
    have hzD : z ∈ [[-δ, R]] ×ℂ [[-R, R]] := by
      rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact ⟨⟨by linarith, by linarith⟩, abs_le.mp h3⟩
    have hP : ‖G z‖ * Real.exp (z.re * L) ≤ M * Real.exp (-(δ * L)) := by
      rw [h1, neg_mul]
      exact mul_le_mul_of_nonneg_right (hGM z hzD) (Real.exp_pos _).le
    have := bk (L := L) (R := R) (P := G z) (z := z) hP
      (iw hR (by rw [h1, abs_neg, abs_of_pos hδ]; exact hδR) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_neg, abs_of_pos hδ] at this; exact this) hδ
      (by norm_num)
    calc ‖f z‖ = ‖G z * KN L R z / z‖ := rfl
      _ ≤ _ := this
      _ = 5 * M * Real.exp (-(δ * L)) / δ := by ring
  have jf : |(-R)| = R := by rw [abs_neg, abs_of_pos hR]
  have n1 : ‖∫ x in (0 : ℝ)..R, (f (x + ((-R : ℝ) : ℂ) * I) - g (x + ((-R : ℝ) : ℂ) * I))‖ ≤
      3 * B / R ^ 2 * (R - 0) :=
    nb hR.le (fun x hx => pA _ (by simpa using hx.1) (by simpa using hx.2) (by simpa using jf))
  have n2 : ‖∫ x in (0 : ℝ)..R, (f (x + (R : ℂ) * I) - g (x + (R : ℂ) * I))‖ ≤
      3 * B / R ^ 2 * (R - 0) :=
    nb hR.le (fun x hx => pA _ (by simpa using hx.1) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n3 : ‖∫ y in (-R)..R, (f ((R : ℂ) + y * I) - g ((R : ℂ) + y * I))‖ ≤
      5 * B / R ^ 2 * (R - -R) :=
    nb (by linarith) (fun y hy => pAv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have n4 : ‖∫ x in (-δ)..0, f (x + ((-R : ℝ) : ℂ) * I)‖ ≤ 3 * M / (R ^ 2 * L) * (0 - -δ) :=
    nb (by linarith) (fun x hx => pF _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simpa using jf))
  have n5 : ‖∫ x in (-δ)..0, f (x + (R : ℂ) * I)‖ ≤ 3 * M / (R ^ 2 * L) * (0 - -δ) :=
    nb (by linarith) (fun x hx => pF _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n6 : ‖∫ y in (-R)..R, f (((-δ : ℝ) : ℂ) + y * I)‖ ≤
      5 * M * Real.exp (-(δ * L)) / δ * (R - -R) :=
    nb (by linarith) (fun y hy => pFv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have n7 : ‖∫ x in (-R)..0, g (x + ((-R : ℝ) : ℂ) * I)‖ ≤ 3 * B / R ^ 2 * (0 - -R) :=
    nb (by linarith) (fun x hx => pH _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simpa using jf))
  have n8 : ‖∫ x in (-R)..0, g (x + (R : ℂ) * I)‖ ≤ 3 * B / R ^ 2 * (0 - -R) :=
    nb (by linarith) (fun x hx => pH _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n9 : ‖∫ y in (-R)..R, g (((-R : ℝ) : ℂ) + y * I)‖ ≤ 5 * B / R ^ 2 * (R - -R) :=
    nb (by linarith) (fun y hy => pHv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have qm : ‖2 * Real.pi * I * (G 0 - GX a X 0)‖ = 2 * Real.pi * ‖G 0 - GX a X 0‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    simp
  rw [← qm, key]
  refine (py _ _ _ _ _ _ _ _ _).trans ?_
  set e := Real.exp (-(δ * L)) with hedef
  have he : 0 ≤ e := (Real.exp_pos _).le
  have c1 : 3 * B / R ^ 2 * (R - 0) = 3 * B / R := by field_simp; ring
  have c3 : 5 * B / R ^ 2 * (R - -R) = 10 * B / R := by field_simp; ring
  have c7 : 3 * B / R ^ 2 * (0 - -R) = 3 * B / R := by field_simp; ring
  have c4 : 3 * M / (R ^ 2 * L) * (0 - -δ) = 3 * M * δ / R ^ 2 / L := by field_simp; ring
  have c6 : 5 * M * e / δ * (R - -R) = 10 * M * R / δ * e := by field_simp; ring
  have hCL : (6 * M * δ / R ^ 2 + 10 * M * R / δ) / L =
      6 * M * δ / R ^ 2 / L + 10 * M * R / δ / L := add_div _ _ _
  have hCe : (6 * M * δ / R ^ 2 + 10 * M * R / δ) * e =
      6 * M * δ / R ^ 2 * e + 10 * M * R / δ * e := add_mul _ _ _
  have p1 : 0 ≤ 10 * M * R / δ / L := by positivity
  have p2 : 0 ≤ 6 * M * δ / R ^ 2 * e := by positivity
  have c32 : 32 * B / R = 3 * B / R + 3 * B / R + 10 * B / R + 3 * B / R + 3 * B / R +
      10 * B / R := by ring
  have c44 : 6 * M * δ / R ^ 2 / L = 3 * M * δ / R ^ 2 / L + 3 * M * δ / R ^ 2 / L := by ring
  linarith
end core
section newmanthm
variable {a : ℝ -> ℝ} {B : ℝ}
theorem my (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x -> |a x| ≤ B)
    {G : ℂ -> ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re -> z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re -> G z = Gint a z) :
    Tendsto (fun X => GX a X 0) atTop (𝓝 (G 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have hpe : 0 < Real.pi * ε := mul_pos Real.pi_pos hε
  set R := 32 * (B + 1) / (Real.pi * ε) with hRdef
  have hR : 0 < R := by positivity
  obtain ⟨C, δ, hδ, hb⟩ := dy hmeas hbd hU hHP hG hGeq hR
  have hT : Tendsto (fun X => C / Real.log X + C * Real.exp (-(δ * Real.log X))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun X => C / Real.log X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h2 : Tendsto (fun X => Real.exp (-(δ * Real.log X))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_log_atTop.const_mul_atTop hδ)
    simpa using h1.add (h2.const_mul C)
  have hev := (hT.eventually (gt_mem_nhds hpe)).and (eventually_gt_atTop (1 : ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun X hX => ?_⟩
  obtain ⟨hE, hX1⟩ := hN X hX
  have h32 : 32 * B / R < Real.pi * ε := by
    rw [hRdef, div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have := hb X hX1
  rw [dist_eq_norm, norm_sub_rev]
  nlinarith [Real.pi_pos]
theorem dx (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x -> |a x| ≤ B)
    {G : ℂ -> ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re -> z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re -> G z = Gint a z) :
    Tendsto (fun X => ∫ x in (1 : ℝ)..X, a x / x) atTop (𝓝 (G 0).re) := by
  have h := (Complex.continuous_re.tendsto _).comp (my hmeas hbd hU hHP hG hGeq)
  refine h.congr (fun X => ?_)
  simp only [Function.comp, GX]
  have : ∀ x : ℝ, (a x : ℂ) * (x : ℂ) ^ (-(0 : ℂ) - 1) = ((a x / x : ℝ) : ℂ) := by
    intro x
    rw [neg_zero, zero_sub, cpow_neg_one]
    push_cast
    ring
  simp_rw [this, intervalIntegral.integral_ofReal, ofReal_re]
end newmanthm
section tauberian
theorem uj {S : ℝ -> ℝ} {c l : ℝ} (hc : 0 < c) (ec : Monotone S)
    (hI : Tendsto (fun X => ∫ x in (1 : ℝ)..X, (S x / x - c) / x) atTop (𝓝 l)) :
    Tendsto (fun x => S x / x) atTop (𝓝 c) := by
  set F : ℝ -> ℝ := fun x => (S x / x - c) / x with hF
  set I : ℝ -> ℝ := fun X => ∫ x in (1 : ℝ)..X, F x with hIdef
  have hii : ∀ p q : ℝ, 0 < p -> 0 < q -> IntervalIntegrable F volume p q := by
    intro p q hp hq
    have h0 : ∀ x ∈ [[p, q]], x ≠ 0 := by
      intro x hx
      rcases le_total p q with h | h
      · rw [uIcc_of_le h] at hx; linarith [hx.1]
      · rw [uIcc_of_ge h] at hx; linarith [hx.1]
    have h1 : IntervalIntegrable (fun x => S x * (x⁻¹ * x⁻¹)) volume p q :=
      (ec.intervalIntegrable).mul_continuousOn
        ((continuousOn_inv₀.mono (fun x hx => h0 x hx)).mul
          (continuousOn_inv₀.mono (fun x hx => h0 x hx)))
    have h2 : IntervalIntegrable (fun x : ℝ => c * x⁻¹) volume p q :=
      (ContinuousOn.intervalIntegrable
        (continuousOn_const.mul (continuousOn_inv₀.mono (fun x hx => h0 x hx))))
    refine (h1.sub h2).congr ?_
    intro x _
    simp only [hF]
    ring
  have fb : ∀ p q : ℝ, 1 ≤ p -> 1 ≤ q -> I q - I p = ∫ x in p..q, F x := by
    intro p q hp hq
    exact intervalIntegral.integral_interval_sub_left (hii 1 q one_pos (by linarith))
      (hii 1 p one_pos (by linarith))
  have hC : ∀ μ : ℝ, 0 < μ -> Tendsto (fun x => I (μ * x) - I x) atTop (𝓝 0) := by
    intro μ hμ
    have := (hI.comp (tendsto_id.const_mul_atTop hμ)).sub hI
    simpa using this
  have up : ∀ ε > 0, ∀ᶠ x in atTop, S x / x ≤ c + ε := by
    intro ε hε
    by_contra h
    rw [not_eventually] at h
    set μ := 1 + ε / (2 * c) with hμ
    have hμ1 : 1 < μ := by have : 0 < ε / (2 * c) := by positivity
                           linarith
    have hμ0 : 0 < μ := by linarith
    set d := (c + ε) / μ - c with hd
    have ef : 0 < d := by
      rw [hd, sub_pos, lt_div_iff₀ hμ0, hμ]
      field_simp
      nlinarith
    set κ := d * (μ - 1) / μ with hκ
    have hκpos : 0 < κ := by positivity
    obtain ⟨x, hxS, hxC, hx1⟩ :=
      (h.and_eventually (((hC μ hμ0).eventually (eventually_lt_nhds hκpos)).and
        (eventually_ge_atTop 1))).exists
    have hx0 : 0 < x := by linarith
    have hxS' : (c + ε) * x < S x := by
      rw [not_le, lt_div_iff₀ hx0] at hxS; exact hxS
    have nc : x ≤ μ * x := by nlinarith
    have hge : κ ≤ ∫ t in x..μ * x, F t := by
      have hm := intervalIntegral.integral_mono_on nc
        (intervalIntegrable_const (c := d / (μ * x))) (hii x (μ * x) hx0 (by positivity)) ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        refine le_trans (le_of_eq ?_) hm
        rw [hκ]; field_simp
      · intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hSt : (c + ε) * x < S t := lt_of_lt_of_le hxS' (ec ht.1)
        have h2 : d ≤ S t / t - c := by
          rw [hd, sub_le_sub_iff_right, div_le_div_iff₀ hμ0 ht0]
          have : (c + ε) * t ≤ (c + ε) * (μ * x) := by
            apply mul_le_mul_of_nonneg_left ht.2; linarith
          nlinarith
        have h3 : d / (μ * x) ≤ d / t := div_le_div_of_nonneg_left ef.le ht0 ht.2
        have h4 : d / t ≤ (S t / t - c) / t := div_le_div_of_nonneg_right h2 ht0.le
        simp only [hF]
        linarith
    have := fb x (μ * x) hx1 (by nlinarith)
    simp only [hIdef] at hxC this
    linarith
  have lo : ∀ ε > 0, ε < c -> ∀ᶠ x in atTop, c - ε ≤ S x / x := by
    intro ε hε hεc
    by_contra h
    rw [not_eventually] at h
    set μ := 1 + ε / (2 * c) with hμ
    have hμ1 : 1 < μ := by have : 0 < ε / (2 * c) := by positivity
                           linarith
    have hμ0 : 0 < μ := by linarith
    set d := c - (c - ε) * μ with hd
    have ef : 0 < d := by
      rw [hd, hμ]
      have : (c - ε) * (1 + ε / (2 * c)) = c - ε / 2 - ε ^ 2 / (2 * c) := by field_simp; ring
      rw [this]
      have : 0 < ε ^ 2 / (2 * c) := by positivity
      linarith
    set κ := d * (1 - μ⁻¹) with hκ
    have hκpos : 0 < κ := by
      have : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ1
      have : 0 < 1 - μ⁻¹ := by linarith
      positivity
    have hC' : Tendsto (fun y => I (μ⁻¹ * y) - I y) atTop (𝓝 0) := hC μ⁻¹ (inv_pos.mpr hμ0)
    obtain ⟨y, hyS, hyC, hy1⟩ :=
      (h.and_eventually ((hC'.eventually (eventually_lt_nhds hκpos)).and
        (eventually_ge_atTop μ))).exists
    have hy0 : 0 < y := by linarith
    set x := μ⁻¹ * y with hxdef
    have hx0 : 0 < x := by positivity
    have hx1 : 1 ≤ x := by
      rw [hxdef, ← div_eq_inv_mul, le_div_iff₀ hμ0]; linarith
    have hyx : y = μ * x := by rw [hxdef]; field_simp
    have hyS' : S y < (c - ε) * y := by
      rw [not_le, div_lt_iff₀ hy0] at hyS; exact hyS
    have nc : x ≤ y := by rw [hyx]; nlinarith
    have hle : ∫ t in x..y, F t ≤ -κ := by
      have hm := intervalIntegral.integral_mono_on nc (hii x y hx0 hy0)
        (intervalIntegrable_const (c := -d / y)) ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        refine le_trans hm (le_of_eq ?_)
        rw [hκ, hyx]; field_simp
      · intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hSt : S t < (c - ε) * y := lt_of_le_of_lt (ec ht.2) hyS'
        have hyt : y ≤ μ * t := by rw [hyx]; nlinarith [ht.1]
        have h2 : S t / t - c ≤ -d := by
          rw [hd, div_sub' ht0.ne', div_le_iff₀ ht0]
          have : (c - ε) * y ≤ (c - ε) * (μ * t) :=
            mul_le_mul_of_nonneg_left hyt (by linarith)
          nlinarith
        have h3 : (S t / t - c) / t ≤ -d / t := div_le_div_of_nonneg_right h2 ht0.le
        have h4 : -d / t ≤ -d / y := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left ef.le ht0 ht.2
        simp only [hF]
        linarith
    have := fb x y hx1 (by linarith)
    simp only [hIdef] at hyC this
    linarith
  rw [tendsto_order]
  constructor
  · intro a' ha'
    set ε := min ((c - a') / 2) (c / 2) with hε
    have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
    have hεc : ε < c := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hεa : ε < c - a' := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    filter_upwards [lo ε hε0 hεc] with x hx
    linarith
  · intro a' ha'
    filter_upwards [up ((a' - c) / 2) (by linarith)] with x hx
    linarith
end tauberian
section application
open ArithmeticFunction ArithmeticFunction.vonMangoldt DirichletCharacter
variable {q : ℕ}
noncomputable def psiAP (b : Zm q) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, residueClass b k
theorem bq (b : Zm q) (x : ℝ) : 0 ≤ psiAP b x :=
  Finset.sum_nonneg fun k _ => residueClass_nonneg b k
theorem eu (b : Zm q) : Monotone (psiAP b) := by
  intro x y hxy
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor hxy))
  intro k _ _; exact residueClass_nonneg b k
theorem ap (n : ℕ) : Finset.Icc 1 n = Finset.Ioc 0 n := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
theorem dv (b : Zm q) {x : ℝ} (hx : 0 ≤ x) : psiAP b x ≤ (Real.log 4 + 4) * x := by
  refine le_trans ?_ (Chebyshev.psi_le_const_mul_self hx)
  rw [Chebyshev.psi, psiAP, ap]
  exact Finset.sum_le_sum fun k _ => residueClass_le b k
theorem ay (b : Zm q) : Measurable (psiAP b) :=
  (measurable_from_nat (f := fun n => ∑ k ∈ Finset.Icc 1 n, residueClass b k)).comp
    Nat.measurable_floor
theorem bb (b : Zm q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x| ≤ Real.log 4 + 4 := by
  have hx0 : 0 < x := by linarith
  rw [abs_of_nonneg (div_nonneg (bq b x) hx0.le), div_le_iff₀ hx0]
  exact dv b hx0.le
theorem lh (b : Zm q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x - (q.totient : ℝ)⁻¹| ≤ Real.log 4 + 4 + (q.totient : ℝ)⁻¹ := by
  have h1 := bb b hx
  have h2 : 0 ≤ (q.totient : ℝ)⁻¹ := by positivity
  calc _ ≤ |psiAP b x / x| + |(q.totient : ℝ)⁻¹| := abs_sub _ _
    _ ≤ _ := by rw [abs_of_nonneg h2]; linarith
theorem dj (b : Zm q) :
    Measurable (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) :=
  ((ay b).div measurable_id).sub measurable_const
variable [NeZero q]
def Uq (q : ℕ) [NeZero q] : Set ℂ :=
  {z | z + 1 ≠ 0} ∩ {z | LFunctionTrivChar₁ q (z + 1) ≠ 0} ∩
    ⋂ χ ∈ {χ : DirichletCharacter ℂ q | χ ≠ 1}, {z | LFunction χ (z + 1) ≠ 0}
theorem lg : IsOpen (Uq q) := by
  refine ((isOpen_ne_fun (by fun_prop) continuous_const).inter
    (isOpen_ne_fun ((differentiable_LFunctionTrivChar₁ q).continuous.comp (by fun_prop))
      continuous_const)).inter ?_
  refine Set.Finite.isOpen_biInter (Set.toFinite _) fun χ hχ => ?_
  exact isOpen_ne_fun ((differentiable_LFunction hχ).continuous.comp (by fun_prop))
    continuous_const
theorem LFunctionTrivChar₁_ne_zero {s : ℂ} (hs : 1 ≤ s.re) : LFunctionTrivChar₁ q s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | h1
  · exact LFunctionTrivChar₁_apply_one_ne_zero q
  · simp only [LFunctionTrivChar₁, Function.update_of_ne h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (LFunction_ne_zero_of_one_le_re 1 (.inr h1) hs)
theorem mz {z : ℂ} (hz : 0 ≤ z.re) : z ∈ Uq q := by
  have hs : 1 ≤ (z + 1).re := by simp; linarith
  refine ⟨⟨?_, LFunctionTrivChar₁_ne_zero hs⟩, ?_⟩
  · intro h; have := congrArg Complex.re h; simp at this; linarith
  · simp only [mem_iInter₂, mem_ofPred_eq]
    intro χ hχ
    exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs
noncomputable def Gq (b : Zm q) (z : ℂ) : ℂ :=
  (LFunctionResidueClassAux b (z + 1) - (q.totient : ℂ)⁻¹) / (z + 1)
theorem bg (b : Zm q) {s : ℂ} (h1 : LFunctionTrivChar₁ q s ≠ 0)
    (h2 : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 -> LFunction χ s ≠ 0) :
    DifferentiableAt ℂ (LFunctionResidueClassAux b) s := by
  unfold LFunctionResidueClassAux
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.sub
  · apply DifferentiableAt.div _ (differentiable_LFunctionTrivChar₁ q s) h1
    exact (((differentiable_LFunctionTrivChar₁ q).analyticAt s).deriv.differentiableAt).neg
  · apply DifferentiableAt.fun_sum
    intro χ hχ
    have hχ1 : χ ≠ 1 := by simpa using hχ
    apply DifferentiableAt.div _ (differentiable_LFunction hχ1 s) (h2 χ hχ1)
    exact (((differentiable_LFunction hχ1).analyticAt s).deriv.differentiableAt).const_mul _
theorem bh (b : Zm q) : DifferentiableOn ℂ (Gq b) (Uq q) := by
  intro z hz
  obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hz
  simp only [mem_iInter₂, mem_ofPred_eq] at hz1 hz2 hz3
  apply DifferentiableAt.differentiableWithinAt
  unfold Gq
  have hD : DifferentiableAt ℂ
      (fun w => LFunctionResidueClassAux b (w + 1) - (q.totient : ℂ)⁻¹) z :=
    ((bg b hz2 hz3).comp z (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w + 1) z)).sub_const _
  exact hD.div (by fun_prop) hz1
theorem rl (b : Zm q) (hb : IsUnit b) {z : ℂ} (hz : 0 < z.re) :
    Gq b z = Gint (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) z := by
  set s := z + 1 with hsdef
  have hs : 1 < s.re := by simp [hsdef]; linarith
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
  have hre : (-z - 1).re < -1 := by simp; linarith
  have I1 : IntegrableOn (fun t : ℝ => ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) (Ioi 1) :=
    ac ((ay b).div measurable_id)
      (fun x hx => bb b hx) hz le_rfl
  have I2 : IntegrableOn (fun t : ℝ => ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1)) (Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt hre one_pos).const_mul _
  have h1 : Gint (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) z =
      (∫ t in Ioi (1 : ℝ), ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) -
        ∫ t in Ioi (1 : ℝ), ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1) := by
    unfold Gint
    rw [← integral_sub I1 I2]
    congr 1; ext t; push_cast; ring
  have h2 : ∫ t in Ioi (1 : ℝ), ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1) =
      ((q.totient : ℝ)⁻¹ : ℂ) / z := by
    rw [integral_const_mul, integral_Ioi_cpow_of_lt hre one_pos]
    simp only [ofReal_one, one_cpow, sub_add_cancel]
    field_simp
  have h3 : ∫ t in Ioi (1 : ℝ), ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) =
      ∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ((residueClass b k : ℝ) : ℂ)) *
        (t : ℂ) ^ (-(s + 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by simp at ht; linarith)
    have e : -(s + 1) = (-z - 1) - 1 := by rw [hsdef]; ring
    simp only [e, cpow_sub _ _ ht0, cpow_one, psiAP]
    push_cast
    field_simp
  have hS : LSeriesSummable (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re
      ((abscissaOfAbsConv_residueClass_le_one b).trans_lt (by exact_mod_cast hs))
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) k) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (Real.log 4 + 4) (Eventually.of_forall fun n => ?_)
    have e : (∑ k ∈ Finset.Icc 1 n, (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) k) = ((psiAP b n : ℝ) : ℂ) := by
      simp [psiAP, Nat.floor_natCast]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bq b _),
      Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact dv b (Nat.cast_nonneg _)
  have h4 := LSeries_eq_mul_integral (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) zero_le_one hs hS hO
  have h5 := eqOn_LFunctionResidueClassAux hb (show s ∈ {s : ℂ | 1 < s.re} from hs)
  simp only at h5
  have hsz : s - 1 = z := by rw [hsdef]; ring
  rw [hsz] at h5
  rw [h1, h2, h3]
  unfold Gq
  rw [← hsdef, h5, h4]
  push_cast
  field_simp
  ring
theorem cw (b : Zm q) (hb : IsUnit b) :
    Tendsto (fun x => psiAP b x / x) atTop (𝓝 (q.totient : ℝ)⁻¹) := by
  have hc : 0 < (q.totient : ℝ)⁻¹ := by
    have : 0 < q.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    positivity
  exact uj hc (eu b)
    (dx (dj b) (fun x hx => lh b hx) lg (fun z hz => mz hz)
      (bh b) (fun z hz => rl b hb hz))
end application
section pnt
theorem gc (x : ℝ) : psiAP (1 : Zm 1) x = Chebyshev.psi x := by
  rw [psiAP, Chebyshev.psi, ap]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Set.indicator_of_mem (s := {n : ℕ | (n : Zm 1) = 1}) (Subsingleton.elim _ _) _
theorem cg : Tendsto (fun x => Chebyshev.psi x / x) atTop (𝓝 1) := by
  have := cw (q := 1) (1 : Zm 1) isUnit_one
  simpa [gc] using this
theorem tendsto_theta_div : Tendsto (fun x => Chebyshev.theta x / x) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have h0 : Tendsto (fun x => (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (𝓝 0) := by
    have vg : Tendsto (fun x : ℝ => C / Real.sqrt x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    refine squeeze_zero' ?_ ?_ vg
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact div_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x)) hx.le
    · filter_upwards [eventually_gt_atTop 0] with x hx
      have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
      calc (Chebyshev.psi x - Chebyshev.theta x) / x ≤ C * Real.sqrt x / x :=
            div_le_div_of_nonneg_right (hC x) hx.le
        _ = C / Real.sqrt x := by
            rw [div_eq_div_iff hx.ne' hs.ne', mul_assoc, hsq]
  have := cg.sub h0
  simp only [sub_zero] at this
  refine this.congr fun x => ?_
  ring
end pnt
end H3PrimeEstimates
end kitPNT
namespace H3Cofactors
open Filter Finset Real Topology
open scoped Classical
noncomputable def primeBin (R xi : ℝ) : Fs ℕ :=
  Nat.primesLE ⌊(1+xi)*R⌋₊ \ Nat.primesLE ⌊R⌋₊
theorem mem_primeBin {R xi : ℝ} (hR : 0 ≤ R) (hxi : 0 ≤ xi) (p : ℕ) :
    p ∈ primeBin R xi ↔ p.Prime /\ R < (p : ℝ) /\ (p : ℝ) ≤ (1+xi)*R := by
  have hb : 0 ≤ (1+xi)*R := by positivity
  constructor
  · intro hp
    obtain ⟨hpB,hpR⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hup,au⟩ := Nat.mem_primesLE.mp hpB
    refine ⟨au,?_,(Nat.le_floor_iff hb).mp hup⟩
    by_contra! nm
    exact hpR (Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hR).mpr nm,au⟩)
  · rintro ⟨au,hlo,hhi⟩
    apply Finset.mem_sdiff.mpr
    refine ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hb).mpr hhi,au⟩,?_⟩
    intro hpR
    exact (not_le_of_gt hlo) ((Nat.le_floor_iff hR).mp (Nat.mem_primesLE.mp hpR).1)
theorem primeBin_log_sum {R xi : ℝ} (hR : 0 ≤ R) (hxi : 0 ≤ xi) :
    (∑ p ∈ primeBin R xi,Real.log p) = Chebyshev.theta ((1+xi)*R)-Chebyshev.theta R := by
  have cz : Nat.primesLE ⌊R⌋₊ ⊆ Nat.primesLE ⌊(1+xi)*R⌋₊ := by
    intro p hp
    obtain ⟨hle,au⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hle.trans (Nat.floor_mono (by nlinarith)),au⟩
  rw [Chebyshev.theta_eq_sum_primesLE,Chebyshev.theta_eq_sum_primesLE]
  simpa only [primeBin] using (Finset.sum_sdiff_eq_sub (f := fun p : ℕ => Real.log p) cz)
theorem ce {R xi : ℝ} (hR : 2 ≤ R) (hxi : 0 ≤ xi) (hxi1 : xi ≤ 1) :
    (∑ p ∈ primeBin R xi,Real.log p) ≤ (primeBin R xi).card*(2*Real.log R) := by
  have hR0 : 0 < R := by linarith
  have lt : (1+xi)*R ≤ R^2 := by nlinarith
  have hb0 : 0 < (1+xi)*R := by positivity
  have db : Real.log ((1+xi)*R) ≤ 2*Real.log R := by
    have h := Real.log_le_log hb0 lt
    simpa only [Real.log_pow,Nat.cast_ofNat] using h
  calc
    _ ≤ ∑ _p ∈ primeBin R xi,2*Real.log R := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨au,_,hhi⟩ := (mem_primeBin hR0.le hxi p).mp hp
      exact (Real.log_le_log (by exact_mod_cast au.pos) hhi).trans db
    _ = _ := by simp
noncomputable def binCount (w z xi : ℝ) : ℕ := ⌈Real.log (z/w)/Real.log (1+xi)⌉₊
noncomputable def logWidth (w z xi : ℝ) : ℝ := Real.log (z/w)/(binCount w z xi:ℝ)
noncomputable def effectiveWidth (w z xi : ℝ) : ℝ := Real.exp (logWidth w z xi)-1
theorem gs {w z : ℝ} (hw : 0 < w) (hwz : w < z) : 0 < Real.log (z/w) := by
  apply Real.log_pos
  exact (lt_div_iff₀ hw).mpr (by simpa only [one_mul] using hwz)
theorem er {w z xi : ℝ} (hw : 0 < w) (hwz : w < z) (hxi : 0 < xi) :
    0 < binCount w z xi :=
  Nat.ceil_pos.mpr (div_pos (gs hw hwz) (Real.log_pos (by linarith)))
theorem oy {w z xi : ℝ} (hw : 0 < w) (hwz : w < z) (hxi : 0 < xi) :
    0 < logWidth w z xi :=
  div_pos (gs hw hwz) (by exact_mod_cast er hw hwz hxi)
theorem qa {w z xi : ℝ} (hw : 0 < w) (hwz : w < z) (hxi : 0 < xi) :
    logWidth w z xi ≤ Real.log (1+xi) := by
  have db : 0 < Real.log (1+xi) := Real.log_pos (by linarith)
  have hc := Nat.le_ceil (Real.log (z/w)/Real.log (1+xi))
  have hm := (div_le_iff₀ db).mp hc
  change Real.log (z/w) ≤ (binCount w z xi:ℝ)*Real.log (1+xi) at hm
  apply (div_le_iff₀ (by exact_mod_cast er hw hwz hxi : (0:ℝ) < binCount w z xi)).mpr
  exact (by nlinarith : Real.log (z/w) ≤ Real.log (1+xi)*(binCount w z xi:ℝ))
theorem lr {w z xi : ℝ} (hw : 0 < w) (hwz : w < z) (hxi : 0 < xi)
    (su : Real.log (1+xi) ≤ Real.log (z/w)) :
    Real.log (1+xi)/2 ≤ logWidth w z xi := by
  have db : 0 < Real.log (1+xi) := Real.log_pos (by linarith)
  have hc := Nat.ceil_lt_add_one (div_pos (gs hw hwz) db).le
  have hm := mul_lt_mul_of_pos_right hc db
  have he : (Real.log (z/w)/Real.log (1+xi)+1)*Real.log (1+xi) =
      Real.log (z/w)+Real.log (1+xi) := by field_simp [db.ne']
  rw [he] at hm
  apply (le_div_iff₀ (by exact_mod_cast er hw hwz hxi : (0:ℝ) < binCount w z xi)).mpr
  change _ ≤ Real.log (z/w)
  change (binCount w z xi:ℝ)*Real.log (1+xi) < _ at hm
  nlinarith
theorem lc {w z xi : ℝ} (hw : 0 < w) (hwz : w < z) (hxi : 0 < xi) :
    effectiveWidth w z xi ≤ xi := by
  have he := Real.exp_le_exp.mpr (qa hw hwz hxi)
  rw [Real.exp_log (by linarith : 0 < 1+xi)] at he
  exact sub_le_iff_le_add.mpr (by linarith)
theorem fj {w z xi : ℝ} (hw : 0 < w) (hwz : w < z)
    (hxi : 0 < xi) (hxi1 : xi ≤ 1) (su : Real.log (1+xi) ≤ Real.log (z/w)) :
    xi/4 ≤ effectiveWidth w z xi := by
  have iz : 0 < 1+xi := by linarith
  have hl := Real.one_sub_inv_le_log_of_pos iz
  have he : 1-(1+xi)⁻¹ = xi/(1+xi) := by field_simp [iz.ne']; ring
  rw [he] at hl
  have hf : xi/2 ≤ xi/(1+xi) := div_le_div_of_nonneg_left hxi.le iz (by linarith)
  have hwide := lr hw hwz hxi su
  have oh := Real.add_one_le_exp (logWidth w z xi)
  unfold effectiveWidth
  linarith
theorem bt {η : ℝ} (hη : 0<η) :
    ∀ᶠ R : ℝ in atTop, 2 ≤ R /\ ∀ t : ℝ,η ≤ t -> t ≤ 1 ->
      |Chebyshev.theta ((1+t)*R)-Chebyshev.theta R-t*R| ≤ t*R/2 := by
  have hl := (Metric.tendsto_atTop.mp H3PrimeEstimates.tendsto_theta_div) (η/8) (by positivity)
  obtain ⟨M,hM⟩ := hl
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop (2:ℝ)] with R hm hR
  refine ⟨hR,?_⟩
  intro t ht ht1
  have hr : 0 < R := by linarith
  have ht0 := hη.le.trans ht
  have hge : R≤(1+t)*R := by nlinarith
  have hle : (1+t)*R≤2*R := by nlinarith
  have fc (y : ℝ) (hy : R≤y) : |Chebyshev.theta y-y| ≤ η/8*y := by
    have h := (hM y (hm.trans hy)).le
    rw [Real.dist_eq] at h
    have hy0 := hr.trans_le hy
    rw [show Chebyshev.theta y/y-1=(Chebyshev.theta y-y)/y by field_simp] at h
    rw [abs_div,abs_of_pos hy0] at h
    simpa only [one_mul] using (div_le_iff₀ hy0).mp h
  have h := abs_sub (Chebyshev.theta ((1+t)*R) - (1+t)*R) (Chebyshev.theta R-R)
  rw [show Chebyshev.theta ((1+t)*R)-Chebyshev.theta R-t*R =
      (Chebyshev.theta ((1+t)*R)-(1+t)*R)-(Chebyshev.theta R-R) by ring]
  have hb := (fc _ hge).trans (mul_le_mul_of_nonneg_left hle (by positivity))
  have nm := fc _ le_rfl
  have hηR := mul_le_mul_of_nonneg_right ht hr.le
  linarith
theorem fz {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, 2 ≤ R /\ ∀ θ : ℝ, η ≤ θ -> θ ≤ 1 ->
      θ * R / (4 * log R) ≤ (primeBin R θ).card := by
  filter_upwards [bt hη] with R hR
  refine ⟨hR.1, ?_⟩
  intro θ hθ hθ1
  have hθ0 := hη.le.trans hθ
  have hR0 : 0 < R := by linarith only [hR.1]
  have db : 0 < log R := log_pos (by linarith only [hR.1])
  have he := hR.2 θ hθ hθ1
  rw [← primeBin_log_sum hR0.le hθ0] at he
  have nm := (abs_le.mp he).1
  have kn := ce hR.1 hθ0 hθ1
  apply (div_le_iff₀ (show 0 < 4 * log R by positivity)).mpr
  nlinarith only [nm, kn]
noncomputable def cofactorSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ι -> Fs ℕ) (m : ι -> ℕ) : Fs ℕ :=
  (Fintype.piFinset fun b => (J b).powersetCard (m b)).image fun f => ∏ b, ∏ p ∈ f b, p
lemma ld {ι : Type*} [Fintype ι] [DecidableEq ι] (J : ι -> Fs ℕ) (m : ι -> ℕ)
    (lo hi : ι -> ℝ) (hlo : ∀ b, 0 ≤ lo b) (je : Pairwise fun b c => Disjoint (J b) (J c))
    (kl : ∀ b p, p ∈ J b -> p.Prime /\ lo b ≤ (p : ℝ) /\ (p : ℝ) ≤ hi b) :
    (cofactorSet J m).card = ∏ b, (J b).card.choose (m b) /\
      ∀ q ∈ cofactorSet J m, 0 < q /\ Squarefree q /\
        (∏ b, (lo b) ^ (m b)) ≤ (q : ℝ) /\ (q : ℝ) ≤ ∏ b, (hi b) ^ (m b) := by
  let F := Fintype.piFinset fun b => (J b).powersetCard (m b)
  let U := fun f : ι -> Fs ℕ => univ.biUnion f
  let g := fun f : ι -> Fs ℕ => ∏ b, ∏ p ∈ f b, p
  have gz {f} (hf : f ∈ F) (b : ι) : f b ⊆ J b /\ (f b).card = m b :=
    mem_powersetCard.mp (Fintype.mem_piFinset.mp hf b)
  have au {f} (hf : f ∈ F) (p : ℕ) (hp : p ∈ U f) : p.Prime := by
    obtain ⟨b, _, hpb⟩ := mem_biUnion.mp hp
    exact (kl b p ((gz hf b).1 hpb)).1
  have fl {f} (hf : f ∈ F) : ∏ p ∈ U f, p = g f := by
    apply Finset.prod_biUnion
    intro b _ c _ hbc
    exact (je hbc).mono (gz hf b).1 (gz hf c).1
  have qf {f} (hf : f ∈ F) (b : ι) : (g f).primeFactors ∩ J b = f b := by
    rw [← fl hf, Nat.primeFactors_prod (au hf)]
    ext p
    constructor
    · intro hp
      obtain ⟨hu, hj⟩ := mem_inter.mp hp
      obtain ⟨c, _, hc⟩ := mem_biUnion.mp hu
      have hcb : c = b := by
        by_contra hne
        exact Finset.disjoint_left.mp (je hne) ((gz hf c).1 hc) hj
      simpa only [hcb] using hc
    · intro hp
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨b, mem_univ _, hp⟩, (gz hf b).1 hp⟩
  have ee : Set.InjOn g (F : Set (ι -> Fs ℕ)) := by
    intro f hf f' hf' hff'
    funext b
    rw [← qf (mem_coe.mp hf) b, ← qf (mem_coe.mp hf') b, hff']
  constructor
  · change (F.image g).card = _
    rw [Finset.card_image_of_injOn ee, Fintype.card_piFinset]
    simp only [Finset.card_powersetCard]
  · intro q hq
    obtain ⟨f, hf, rfl⟩ := (show q ∈ F.image g from hq) |> Finset.mem_image.mp
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← fl hf]
      exact Finset.prod_pos fun p hp => (au hf p hp).pos
    · rw [← fl hf]
      apply Finset.squarefree_prod_of_pairwise_isCoprime
      · intro p hp r hr hne
        exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (au hf p hp) (au hf r hr)).mpr hne)
      · exact fun p hp => (au hf p hp).prime.squarefree
    · dsimp only [g]
      push_cast
      refine Finset.prod_le_prod (fun b _ => pow_nonneg (hlo b) _) fun b _ => ?_
      rw [← (gz hf b).2, ← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => hlo b) fun p hp => (kl b p ((gz hf b).1 hp)).2.1
    · dsimp only [g]
      push_cast
      refine Finset.prod_le_prod (fun b _ => Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) fun b _ => ?_
      rw [← (gz hf b).2, ← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun p hp => (kl b p ((gz hf b).1 hp)).2.2
lemma jx (a : ℕ -> ℕ) :
    ∃ hit : ℕ -> ℕ, ∀ q, Squarefree q ->
      1 ≤ hit q /\ hit q ≤ q /\ ∀ p ∈ q.primeFactors, hit q ≡ a p [MOD p] := by
  have h (q : ℕ) (hq : Squarefree q) : ∃ t,
      1 ≤ t /\ t ≤ q /\ ∀ p ∈ q.primeFactors, t ≡ a p [MOD p] := by
    have hne (p : ℕ) (hp : p ∈ q.primeFactors) : id p ≠ 0 :=
      (Nat.prime_of_mem_primeFactors hp).ne_zero
    have bl : Set.Pairwise (q.primeFactors : Set ℕ) (fun p r => (id p).Coprime (id r)) := by
      intro p hp r hr hpr
      exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hr)).mpr hpr
    let t := Nat.chineseRemainderOfFinset a id q.primeFactors hne bl
    have ht : (t : ℕ) < q := by
      simpa only [id_eq, Nat.prod_primeFactors_of_squarefree hq] using
        Nat.chineseRemainderOfFinset_lt_prod a id hne bl
    by_cases ht0 : (t : ℕ) = 0
    · refine ⟨q, Nat.pos_of_ne_zero hq.ne_zero, le_rfl, ?_⟩
      intro p hp
      have hz := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
      exact hz.trans (ht0 ▸ t.prop p hp)
    · exact ⟨t, Nat.pos_of_ne_zero ht0, ht.le, t.prop⟩
  choose get hget using h
  refine ⟨fun q => if hq : Squarefree q then get q hq else 1, ?_⟩
  intro q hq
  simpa only [dif_pos hq] using hget q hq
lemma pr {n k : ℕ} (h : 2 * k ≤ n) {A t : ℝ}
    (ht : 0 ≤ t) (hn : t ≤ (n : ℝ) / 2) (hk : (k : ℝ) ≤ A) :
    (t / A) ^ k ≤ (n.choose k : ℝ) := by
  have hn' : (n : ℝ) / 2 ≤ ((n + 1 - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : k ≤ n + 1), Nat.cast_add, Nat.cast_one]
    have h' : (2 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
    linarith
  have hkf : (k.factorial : ℝ) ≤ A ^ k := by
    calc (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
      _ ≤ A ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hk _
  calc (t / A) ^ k = t ^ k / A ^ k := div_pow _ _ _
    _ ≤ t ^ k / (k.factorial : ℝ) :=
      div_le_div_of_nonneg_left (pow_nonneg ht _) (by exact_mod_cast Nat.factorial_pos k) hkf
    _ ≤ ((n + 1 - k : ℕ) : ℝ) ^ k / (k.factorial : ℝ) := by
      gcongr
      exact hn.trans hn'
    _ ≤ (n.choose k : ℝ) := Nat.pow_le_choose k n
lemma ib {G r q : ℝ} (hG : 0 < G) (hr : 1 ≤ r)
    (hq : G ≤ q) {k : ℕ} (hq' : q ≤ G * r ^ k) :
    ∃ j : Fin (k + 1), q ≤ G * r ^ (j : ℕ) /\ G * r ^ (j : ℕ) ≤ r * q := by
  induction k with
  | zero =>
    refine ⟨0, hq', ?_⟩
    simp only [Fin.val_zero, pow_zero, mul_one]
    exact hq.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hr (hG.le.trans hq))
  | succ k ih =>
    by_cases h : q ≤ G * r ^ k
    · obtain ⟨j, hj⟩ := ih h
      exact ⟨j.castSucc, hj⟩
    · refine ⟨Fin.last (k + 1), hq', ?_⟩
      change G * r ^ (k + 1) ≤ r * q
      rw [pow_succ, ← mul_assoc, mul_comm _ r]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (zero_le_one.trans hr)
noncomputable def witnessRow (P U : Fs ℕ) (W : (ℕ × ℕ) -> ℕ -> Prop) (q : ℕ) :
    Fs (ℕ × ℕ) := (P ×ˢ U).filter fun v => W (v.1, q) v.2
noncomputable def witnessTriples (P Q U : Fs ℕ) (W : (ℕ × ℕ) -> ℕ -> Prop) :
    Fs ((ℕ × ℕ) × ℕ) := ((P ×ˢ Q) ×ˢ U).filter fun t => W t.1 t.2
lemma gb (P Q U : Fs ℕ) (W : (ℕ × ℕ) -> ℕ -> Prop)
    (f : ℕ -> ℕ -> ℕ -> ℝ) :
    ∑ t ∈ witnessTriples P Q U W, f t.1.1 t.1.2 t.2 =
      ∑ q ∈ Q, ∑ v ∈ witnessRow P U W q, f v.1 q v.2 := by
  simp only [witnessTriples, witnessRow]
  simp_rw [Finset.sum_filter, Finset.sum_product]
  exact Finset.sum_comm
lemma bm (A : Fs ℕ) (D : ℝ)
    (h : ∀ a ∈ A, 0 < (a : ℝ) /\ (a : ℝ) ≤ D) :
    (A.card : ℝ) ≤ D * ∑ a ∈ A, (a : ℝ)⁻¹ := by
  rw [Finset.mul_sum]
  calc (A.card : ℝ) = ∑ _a ∈ A, (1 : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun a ha => by
      rw [← div_eq_mul_inv, le_div_iff₀ (h a ha).1, one_mul]
      exact (h a ha).2
lemma mv {P Q U : Fs ℕ} {W : (ℕ × ℕ) -> ℕ -> Prop}
    {R V G S ratio σ : ℝ} (hR : 0 < R) (hV : 0 < V) (hG : 0 < G) (hS : 0 < S) (hσ : 0 < σ)
    (hP : ∀ p ∈ P, R ≤ (p : ℝ) /\ (p : ℝ) ≤ 2 * R)
    (hU : ∀ u ∈ U, V ≤ (u : ℝ) /\ (u : ℝ) ≤ 2 * V)
    (hQ : ∀ q ∈ Q, G ≤ (q : ℝ) /\ (q : ℝ) ≤ S) (nh : S ≤ ratio * G)
    (hP0 : 0 < P.card) (hU0 : 0 < U.card)
    (hW : σ * (∑ p ∈ P, (p : ℝ)⁻¹) * (∑ q ∈ Q, (q : ℝ)⁻¹) * (∑ u ∈ U, (u : ℝ)⁻¹) <
      ∑ t ∈ witnessTriples P Q U W, ((t.1.1 : ℝ) * t.1.2 * t.2)⁻¹) :
    let A := Q.filter fun q => (σ / 8) * ((P.card : ℝ) * (U.card : ℝ)) ≤
      ((witnessRow P U W q).card : ℝ)
    (σ / 8) * (Q.card : ℝ) < ratio * (A.card : ℝ) := by
  let N := (P.card : ℝ) * (U.card : ℝ)
  let d := σ / 8
  let ll := ∑ q ∈ Q, (q : ℝ)⁻¹
  let xl := ∑ p ∈ P, (p : ℝ)⁻¹
  let xk := ∑ u ∈ U, (u : ℝ)⁻¹
  let aak := fun q => d * N ≤ ((witnessRow P U W q).card : ℝ)
  let A := Q.filter aak
  change d * (Q.card : ℝ) < ratio * (A.card : ℝ)
  have hN : 0 < N := by
    dsimp only [N]
    exact mul_pos (by exact_mod_cast hP0) (by exact_mod_cast hU0)
  have hd : 0 < d := by dsimp [d]; positivity
  have hQsum : 0 ≤ ll := Finset.sum_nonneg fun q _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  have hPsum : 0 ≤ xl := Finset.sum_nonneg fun p _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  have hUsum : 0 ≤ xk := Finset.sum_nonneg fun u _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  have hPcount : (P.card : ℝ) ≤ (2 * R) * xl :=
    bm P _ fun p hp => ⟨hR.trans_le (hP p hp).1, (hP p hp).2⟩
  have hUcount : (U.card : ℝ) ≤ (2 * V) * xk :=
    bm U _ fun u hu => ⟨hV.trans_le (hU u hu).1, (hU u hu).2⟩
  have zf : (Q.card : ℝ) ≤ S * ll :=
    bm Q _ fun q hq => ⟨hG.trans_le (hQ q hq).1, (hQ q hq).2⟩
  have hmass : (2 * d) * N * ll <
      ∑ q ∈ Q, ((witnessRow P U W q).card : ℝ) * (q : ℝ)⁻¹ := by
    calc (2 * d) * N * ll ≤ (2 * d) * (((2 * R) * xl) * ((2 * V) * xk)) * ll := by
          dsimp only [N]
          gcongr
      _ = (R * V) * (σ * xl * ll * xk) := by dsimp only [d]; ring
      _ < (R * V) * ∑ t ∈ witnessTriples P Q U W, ((t.1.1 : ℝ) * t.1.2 * t.2)⁻¹ :=
          mul_lt_mul_of_pos_left hW (mul_pos hR hV)
      _ = ∑ q ∈ Q, ∑ v ∈ witnessRow P U W q, (R * V) * ((v.1 : ℝ) * q * v.2)⁻¹ := by
          rw [gb P Q U W (fun p q u => ((p : ℝ) * q * u)⁻¹)]
          simp only [Finset.mul_sum]
      _ ≤ ∑ q ∈ Q, ∑ _v ∈ witnessRow P U W q, (q : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun v hv => ?_
          obtain ⟨hp, hu⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hv).1
          have hpR := hP _ hp
          have huV := hU _ hu
          have hp0 := hR.trans_le hpR.1
          have hu0 := hV.trans_le huV.1
          have hq0 := hG.trans_le (hQ _ hq).1
          rw [← div_eq_mul_inv, div_le_iff₀ (mul_pos (mul_pos hp0 hq0) hu0)]
          have he : (q : ℝ)⁻¹ * ((v.1 : ℝ) * q * v.2) = (v.1 : ℝ) * (v.2 : ℝ) := by
            field_simp [hq0.ne']
          rw [he]
          exact mul_le_mul hpR.1 huV.1 hV.le hp0.le
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
  have da : (∑ q ∈ Q, ((witnessRow P U W q).card : ℝ) * (q : ℝ)⁻¹) ≤
      (d * N) * ll + N * ∑ q ∈ A, (q : ℝ)⁻¹ := by
    calc _ ≤ ∑ q ∈ Q, ((d * N) * (q : ℝ)⁻¹ + if aak q then N * (q : ℝ)⁻¹ else 0) := by
          refine Finset.sum_le_sum fun q _ => ?_
          have hq0 : 0 ≤ (q : ℝ)⁻¹ := by positivity
          by_cases hq : aak q
          · have aay : ((witnessRow P U W q).card : ℝ) ≤ N := by
              dsimp only [N]
              rw [← Nat.cast_mul, ← Finset.card_product]
              exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
            simp only [hq, if_true]
            exact (mul_le_mul_of_nonneg_right aay hq0).trans (le_add_of_nonneg_left (by positivity))
          · simp only [hq, if_false, add_zero]
            exact mul_le_mul_of_nonneg_right (le_of_not_ge hq) hq0
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, ← Finset.mul_sum]
  have rs : d * ll < ∑ q ∈ A, (q : ℝ)⁻¹ := by
    apply (mul_lt_mul_iff_right₀ hN).mp
    calc N * (d * ll) = (2 * d) * N * ll - (d * N) * ll := by ring
      _ < N * (∑ q ∈ A, (q : ℝ)⁻¹) := by linarith only [hmass, da]
  have zl : G * (∑ q ∈ A, (q : ℝ)⁻¹) ≤ (A.card : ℝ) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ _q ∈ A, (1 : ℝ) := Finset.sum_le_sum fun q hq => by
          have hq' := (hQ q (Finset.mem_of_mem_filter q hq)).1
          rw [← div_eq_mul_inv, div_le_iff₀ (hG.trans_le hq'), one_mul]
          exact hq'
      _ = _ := by simp
  have xw : 0 ≤ ratio := nonneg_of_mul_nonneg_left (hS.le.trans nh) hG
  calc d * (Q.card : ℝ) ≤ d * (S * ll) := mul_le_mul_of_nonneg_left zf hd.le
    _ = S * (d * ll) := by ring
    _ < S * (∑ q ∈ A, (q : ℝ)⁻¹) := mul_lt_mul_of_pos_left rs hS
    _ ≤ (ratio * G) * (∑ q ∈ A, (q : ℝ)⁻¹) := by gcongr
    _ = ratio * (G * (∑ q ∈ A, (q : ℝ)⁻¹)) := by ring
    _ ≤ ratio * (A.card : ℝ) := mul_le_mul_of_nonneg_left zl xw
lemma oe {β : Type*} [Fintype β] [DecidableEq β] (hβ : Nonempty β)
    (A : Fs ℕ) (f : ℕ -> β) :
    ∃ b : β, A.card ≤ Fintype.card β * (A.filter fun q => f q = b).card := by
  obtain ⟨b0⟩ := hβ
  obtain ⟨b, _, hb⟩ := Finset.exists_max_image (univ : Fs β)
    (fun b => (A.filter fun q => f q = b).card) ⟨b0, mem_univ _⟩
  refine ⟨b, ?_⟩
  calc A.card = ∑ t : β, (A.filter fun q => f q = t).card :=
        Finset.card_eq_sum_card_fiberwise fun _ _ => mem_univ _
    _ ≤ ∑ _t : β, (A.filter fun q => f q = b).card := Finset.sum_le_sum hb
    _ = _ := by simp
lemma jy (K : ℝ) (hK : 0 < K) :
    ∀ᶠ L : ℝ in atTop, K * (log L) ^ 4 ≤ L := by
  have cm := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) (s := 1) one_pos).bound
    (inv_pos.mpr hK)
  filter_upwards [cm, eventually_gt_atTop (1 : ℝ)] with L h hL
  have hl := log_nonneg hL.le
  have h' : (log L) ^ 4 ≤ K⁻¹ * L := by
    simpa only [Real.rpow_ofNat, Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hl 4), abs_of_pos (zero_lt_one.trans hL)] using h
  calc K * (log L) ^ 4 ≤ K * (K⁻¹ * L) := mul_le_mul_of_nonneg_left h' hK.le
    _ = L := by rw [← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul]
lemma mg {w : ℝ} (hw : 0 ≤ w) :
    let M0 := ∏ p ∈ Nat.primesLE ⌊w⌋₊, p
    0 < M0 /\ (M0 : ℝ) ≤ exp (2 * w) := by
  intro M0
  have hp (p : ℕ) (hp : p ∈ Nat.primesLE ⌊w⌋₊) : 0 < p := (Nat.mem_primesLE.mp hp).2.pos
  refine ⟨Finset.prod_pos hp, ?_⟩
  have he : exp (Chebyshev.theta w) = (M0 : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE, exp_sum]
    dsimp only [M0]
    push_cast
    exact Finset.prod_congr rfl fun p h => exp_log (by exact_mod_cast hp p h)
  rw [← he]
  apply exp_le_exp.mpr
  refine (Chebyshev.theta_le_log4_mul_x hw).trans (mul_le_mul_of_nonneg_right ?_ hw)
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
  have hl := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at hl ⊢
  linarith only [hl]
lemma it {c R n : ℝ} (hc : 0 < c) (hR : 1 < R)
    (hn : c * R / log R ≤ n) : c / 2 * √R ≤ n := by
  have hR0 := zero_lt_one.trans hR
  have db : log R ≤ 2 * √R := by
    have hl := log_le_rpow_div hR0.le (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at hl
    linarith only [hl]
  refine le_trans ?_ hn
  rw [le_div_iff₀ (log_pos hR)]
  calc (c / 2 * √R) * log R ≤ (c / 2 * √R) * (2 * √R) :=
        mul_le_mul_of_nonneg_left db (by positivity)
    _ = c * R := by rw [show c / 2 * √R * (2 * √R) = c * (√R * √R) by ring, mul_self_sqrt hR0.le]
lemma gm {C L : ℝ} {k : ℕ} (hC : 0 ≤ C) (hℓ : 1 ≤ log L)
    (kw : (8 * C + 4) * (log L) ^ 4 ≤ L) (hk : (k : ℝ) ≤ C * log L) :
    ((k + 1 : ℕ) : ℝ) ≤ L := by
  calc ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
    _ ≤ C * log L + log L := add_le_add hk hℓ
    _ = (C + 1) * log L := by ring
    _ ≤ (8 * C + 4) * (log L) ^ 4 := by
      apply mul_le_mul (by linarith only [hC]) _ (by linarith only [hℓ]) (by positivity)
      simpa only [pow_one] using pow_le_pow_right₀ hℓ (by norm_num : (1 : ℕ) ≤ 4)
    _ ≤ L := kw
lemma rk {C σ L w : ℝ} {M0 k : ℕ} (hC : 0 ≤ C) (hL : 2 ≤ L)
    (hℓ : 8 ≤ log L) (kw : (8 * C + 4) * (log L) ^ 4 ≤ L) (hσL : 8 / σ ≤ L)
    (hk : (k : ℝ) ≤ C * log L) (hw : w = L / (log L) ^ 2) (hM0 : (M0 : ℝ) ≤ exp (2 * w)) :
    (8 / σ) * L ^ (3 * k) * (2 : ℝ) ^ k * ((k + 1 : ℕ) : ℝ) * (M0 : ℝ) ^ 2 ≤ exp (L / log L) := by
  let ℓ := log L
  have hL0 : 0 < L := by linarith only [hL]
  have hℓ1 : 1 ≤ ℓ := by dsimp only [ℓ]; linarith only [hℓ]
  have hℓ0 : 0 < ℓ := zero_lt_one.trans_le hℓ1
  have hk1 := gm hC hℓ1 kw hk
  have kw' : (4 * (k : ℝ) + 2) * ℓ ≤ L / (2 * ℓ) := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc (4 * (k : ℝ) + 2) * ℓ * (2 * ℓ) = (8 * (k : ℝ) + 4) * ℓ ^ 2 := by ring
      _ ≤ (8 * (C * ℓ) + 4 * ℓ) * ℓ ^ 2 := by
        gcongr
        linarith only [hℓ1]
      _ = (8 * C + 4) * ℓ ^ 3 := by ring
      _ ≤ (8 * C + 4) * ℓ ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hℓ1 (by norm_num)) (by positivity)
      _ ≤ L := kw
  have hpoly_exp : L ^ (4 * k + 2) ≤ exp (L / (2 * ℓ)) := by
    calc L ^ (4 * k + 2) = exp (((4 * k + 2 : ℕ) : ℝ) * ℓ) := by rw [exp_nat_mul, exp_log hL0]
      _ ≤ _ := exp_le_exp.mpr (by push_cast; exact kw')
  have hprim_exp : (M0 : ℝ) ^ 2 ≤ exp (L / (2 * ℓ)) := by
    calc (M0 : ℝ) ^ 2 ≤ exp (2 * w) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hM0 _
      _ = exp (4 * w) := by rw [← exp_nat_mul]; push_cast; ring_nf
      _ ≤ _ := by
        apply exp_le_exp.mpr
        rw [hw, show 4 * (L / (log L) ^ 2) = L / (ℓ ^ 2 / 4) by dsimp only [ℓ]; ring]
        apply div_le_div_of_nonneg_left hL0.le (by positivity)
        nlinarith only [mul_nonneg hℓ0.le (sub_nonneg.mpr hℓ : 0 ≤ ℓ - 8)]
  have pc : L * L ^ (3 * k) * L ^ k * L = L ^ (4 * k + 2) := by
    calc L * L ^ (3 * k) * L ^ k * L = L ^ (3 * k) * L ^ k * L ^ 2 := by ring
      _ = L ^ (3 * k + k + 2) := by rw [pow_add, pow_add]
      _ = _ := by congr 1; omega
  calc (8 / σ) * L ^ (3 * k) * (2 : ℝ) ^ k * ((k + 1 : ℕ) : ℝ) * (M0 : ℝ) ^ 2
      ≤ L * L ^ (3 * k) * L ^ k * L * (M0 : ℝ) ^ 2 := by gcongr
    _ = L ^ (4 * k + 2) * (M0 : ℝ) ^ 2 := by rw [pc]
    _ ≤ exp (L / (2 * ℓ)) * exp (L / (2 * ℓ)) := by gcongr
    _ = exp (L / log L) := by rw [← exp_add]; congr 1; dsimp only [ℓ]; ring
end H3Cofactors
open H3Cofactors Filter Finset Real
open scoped Classical
set_option maxHeartbeats 1500000 in
theorem af : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro C1 σ α x hC1 hσ _hα hx hx1
  let c : ℝ := x / 16
  have hc : 0 < c := by dsimp only [c]; positivity
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (fz (η := x / 4) (by positivity))
  let K := max 4 T + (4 * C1 / c) ^ 2 + (8 * C1 + 4)
  have hK0 : 0 < K := by
    dsimp only [K]
    linarith only [le_max_left (4 : ℝ) T, sq_nonneg (4 * C1 / c), hC1]
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop 8,
    tendsto_log_atTop.eventually (jy K hK0),
    tendsto_log_atTop.eventually_ge_atTop (max 2 (8 / σ)),
    (tendsto_log_atTop.const_mul_atTop hc).eventually_ge_atTop 4] with z hz hℓ8 la hLlarge hcL
  dsimp only
  set L := log z
  set ℓ := log L
  change 8 ≤ ℓ at hℓ8
  set w := L / ℓ ^ 2
  set B := L / log w
  set Z := exp (L / ℓ)
  set M0 := ∏ p ∈ Nat.primesLE ⌊w⌋₊, p
  set M := ⌈log (z / w) / log (1 + x)⌉₊
  set δl := log (z / w) / (M : ℝ)
  set J := fun b : Fin M => (Nat.primesLE ⌊w * exp (((b.1 + 1 : ℕ) : ℝ) * δl)⌋₊) \
    (Nat.primesLE ⌊w * exp ((b.1 : ℝ) * δl)⌋₊)
  have hz0 : 0 < z := zero_lt_one.trans_le hz
  have hL2 : 2 ≤ L := (le_max_left _ _).trans hLlarge
  have hσL : 8 / σ ≤ L := (le_max_right _ _).trans hLlarge
  have hL0 : 0 < L := by linarith only [hL2]
  have hℓ1 : 1 ≤ ℓ := by linarith only [hℓ8]
  have hℓ0 : 0 < ℓ := zero_lt_one.trans_le hℓ1
  have hℓsq : 1 ≤ ℓ ^ 2 := by nlinarith only [hℓ1]
  have lu : K * ℓ ^ 2 ≤ w := by
    apply (le_div_iff₀ (sq_pos_of_pos hℓ0)).mpr
    calc (K * ℓ ^ 2) * ℓ ^ 2 = K * ℓ ^ 4 := by ring
      _ ≤ L := la
  have so : max 4 T ≤ w := by
    have hK : max 4 T ≤ K := by
      dsimp only [K]
      linarith only [sq_nonneg (4 * C1 / c), hC1]
    exact hK.trans ((le_mul_of_one_le_right hK0.le hℓsq).trans lu)
  have hw4 : 4 ≤ w := (le_max_left _ _).trans so
  have hw0 : 0 < w := by linarith only [hw4]
  have hwL : w ≤ L := div_le_self hL0.le hℓsq
  have kw : (8 * C1 + 4) * ℓ ^ 4 ≤ L := by
    have hle : 8 * C1 + 4 ≤ K := by
      dsimp only [K]
      linarith only [le_max_left (4 : ℝ) T, sq_nonneg (4 * C1 / c)]
    exact (mul_le_mul_of_nonneg_right hle (pow_nonneg hℓ0.le 4)).trans la
  have acu : (4 * C1 / c) * ℓ ≤ √w := by
    have hle : (4 * C1 / c) ^ 2 ≤ K := by
      dsimp only [K]
      linarith only [le_max_left (4 : ℝ) T, hC1]
    have hsq : ((4 * C1 / c) * ℓ) ^ 2 ≤ w := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_right hle (sq_nonneg ℓ)).trans lu
    simpa only [Real.sqrt_sq (by positivity : 0 ≤ (4 * C1 / c) * ℓ)] using sqrt_le_sqrt hsq
  have hLz : L ≤ z / 2 := by
    have h := log_le_sub_one_of_pos (by positivity : 0 < z / 2)
    rw [log_div hz0.ne' (by norm_num)] at h
    have h2 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith only [h, h2]
  have ol : (1 + x) * w ≤ z := by
    calc (1 + x) * w ≤ 2 * w := mul_le_mul_of_nonneg_right (by linarith only [hx1]) hw0.le
      _ ≤ 2 * L := by gcongr
      _ ≤ z := by linarith only [hLz]
  have hwz : w < z := by
    have hm := mul_pos hx hw0
    exact (by nlinarith only [hm] : w < (1 + x) * w).trans_le ol
  have su : log (1 + x) ≤ log (z / w) :=
    log_le_log (by linarith only [hx]) ((le_div_iff₀ hw0).mpr ol)
  have hM : 0 < M := er hw0 hwz hx
  have hδl : 0 < δl := oy hw0 hwz hx
  let θ := exp δl - 1
  have hθ0 : x / 4 ≤ θ := fj hw0 hwz hx hx1 su
  have hθx : θ ≤ x := lc hw0 hwz hx
  have hθnn : 0 ≤ θ := (by positivity : 0 ≤ x / 4).trans hθ0
  have oh : exp δl ≤ 1 + x := by dsimp only [θ] at hθx; linarith only [hθx]
  have ft : 1 ≤ log w := by
    have he : exp 1 ≤ w := by linarith only [hw4, exp_one_lt_d9]
    simpa only [log_exp] using log_le_log (exp_pos 1) he
  have vf : log B ≤ ℓ :=
    log_le_log (div_pos hL0 (zero_lt_one.trans_le ft)) (div_le_self hL0.le ft)
  obtain ⟨hM0, hM0_bound⟩ := mg hw0.le
  let sl := fun n : ℕ => w * exp ((n : ℝ) * δl)
  let lo := fun b : Fin M => sl b.1
  let hi := fun b : Fin M => sl (b.1 + 1)
  have ec : Monotone sl := by
    intro n n' hnn'
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hnn') hδl.le)) hw0.le
  have ro (b : Fin M) : w ≤ lo b := by
    simpa only [sl, Nat.cast_zero, zero_mul, exp_zero, mul_one] using ec (Nat.zero_le b.1)
  have pf (b : Fin M) : 0 < lo b := hw0.trans_le (ro b)
  have zt (b : Fin M) : lo b ≤ hi b := ec (Nat.le_succ b.1)
  have hhi0 (b : Fin M) : 0 < hi b := (pf b).trans_le (zt b)
  have wz (b : Fin M) : hi b = exp δl * lo b := by
    dsimp only [hi, lo, sl]
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, exp_add]
    ring
  have abn (b : Fin M) : hi b ≤ 2 * lo b := by
    rw [wz]
    exact mul_le_mul_of_nonneg_right (by linarith only [oh, hx1]) (pf b).le
  have hhiZ (b : Fin M) : hi b ≤ z := by
    have acd : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    have he : (M : ℝ) * δl = log (z / w) := by dsimp only [δl]; field_simp [acd]
    calc hi b ≤ sl M := ec b.2
      _ = z := by
        dsimp only [sl]
        rw [he, exp_log (div_pos hz0 hw0)]
        field_simp [hw0.ne']
  have lt (b : Fin M) : (1 + θ) * lo b = hi b := by
    rw [wz]
    dsimp only [θ]
    ring
  have hJ (b : Fin M) : J b = primeBin (lo b) θ := by rw [primeBin, lt]
  have rh (b : Fin M) (p : ℕ) (hp : p ∈ J b) :
      p.Prime /\ lo b < (p : ℝ) /\ (p : ℝ) ≤ hi b := by
    rw [hJ] at hp
    obtain ⟨hp', hlo, hhi⟩ := (mem_primeBin (pf b).le hθnn p).mp hp
    exact ⟨hp', hlo, hhi.trans_eq (lt b)⟩
  have aci : Pairwise fun b b' : Fin M => Disjoint (J b) (J b') := by
    intro b b' hbb'
    rw [Finset.disjoint_left]
    intro p hp hp'
    have hb := rh b p hp
    have hb' := rh b' p hp'
    rcases lt_or_gt_of_ne (show b.1 ≠ b'.1 from fun he => hbb' (Fin.ext he)) with h | h
    · exact (not_lt_of_ge (hb.2.2.trans (ec h))) hb'.2.1
    · exact (not_lt_of_ge (hb'.2.2.trans (ec h))) hb.2.1
  have qy (b : Fin M) : c * lo b / log (lo b) ≤ ((J b).card : ℝ) := by
    have h := (hT (lo b) ((le_max_right _ _).trans (so.trans (ro b)))).2 θ
      hθ0 (hθx.trans hx1)
    rw [← hJ] at h
    have hl : 0 < log (lo b) := log_pos (by linarith only [hw4, ro b])
    calc c * lo b / log (lo b) = (x / 4) * lo b / (4 * log (lo b)) := by dsimp only [c]; ring
      _ ≤ θ * lo b / (4 * log (lo b)) := by gcongr
      _ ≤ _ := h
  have qx (b : Fin M) : 0 < (J b).card := by
    have h : 0 < c * lo b / log (lo b) :=
      div_pos (mul_pos hc (pf b)) (log_pos (by linarith only [hw4, ro b]))
    exact_mod_cast h.trans_le (qy b)
  have we (b : Fin M) : hi b / L ^ 2 ≤ ((J b).card : ℝ) / 2 := by
    have qw : 2 / L ≤ c / 2 := (div_le_iff₀ hL0).mpr (by nlinarith only [hcL])
    have hl : 0 < log (lo b) := log_pos (by linarith only [hw4, ro b])
    have hlL : log (lo b) ≤ L := log_le_log (pf b) ((zt b).trans (hhiZ b))
    calc hi b / L ^ 2 ≤ (2 * lo b) / L ^ 2 := by gcongr; exact abn b
      _ = (2 / L) * (lo b / L) := by ring
      _ ≤ (c / 2) * (lo b / L) := mul_le_mul_of_nonneg_right qw (by positivity)
      _ = (c * lo b / L) / 2 := by ring
      _ ≤ (c * lo b / log (lo b)) / 2 := by gcongr
      _ ≤ _ := by gcongr; exact qy b
  intro m i j a W hm _hR hW
  let Q := cofactorSet J m
  set S := ∏ b : Fin M, (hi b) ^ (m b)
  let G := ∏ b : Fin M, (lo b) ^ (m b)
  let k := ∑ b, m b
  have hk : (k : ℝ) ≤ C1 * ℓ := hm.trans (mul_le_mul_of_nonneg_left vf hC1)
  have hmb (b : Fin M) : (m b : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (Finset.single_le_sum (f := m) (fun b _ => Nat.zero_le (m b)) (mem_univ b))
  have hkL : (k : ℝ) ≤ L := by
    have h := gm hC1 hℓ1 kw hk
    push_cast at h
    linarith only [h]
  have hcap (b : Fin M) : 2 * m b ≤ (J b).card := by
    have ey : (4 * C1 / c) * ℓ ≤ √(lo b) := acu.trans (sqrt_le_sqrt (ro b))
    have vv := mul_le_mul_of_nonneg_left ey (show 0 ≤ c / 2 by positivity)
    have he : (c / 2) * (4 * C1 / c * ℓ) = 2 * C1 * ℓ := by field_simp [hc.ne']; ring
    rw [he] at vv
    have hb := it hc (by linarith only [hw4, ro b]) (qy b)
    have h : (2 : ℝ) * (m b : ℝ) ≤ ((J b).card : ℝ) := calc
      _ ≤ 2 * (C1 * ℓ) := mul_le_mul_of_nonneg_left ((hmb b).trans hk) (by norm_num)
      _ ≤ _ := by rw [← mul_assoc]; exact vv.trans hb
    exact_mod_cast h
  have hG : 0 < G := Finset.prod_pos fun b _ => pow_pos (pf b) _
  have hS : 0 < S := Finset.prod_pos fun b _ => pow_pos (hhi0 b) _
  obtain ⟨hQcard, hqinfo⟩ := ld J m lo hi (fun b => (pf b).le) aci
    (fun b p hp => let h := rh b p hp; ⟨h.1, h.2.1.le, h.2.2⟩)
  have hSe : S = (exp δl) ^ k * G := by
    change (∏ b : Fin M, (hi b) ^ (m b)) = _
    simp only [wz, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, k, G]
  have hSr : S ≤ G * (1 + x) ^ k := by
    rw [hSe, mul_comm G]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le oh _) hG.le
  have hS2 : S ≤ (2 : ℝ) ^ k * G := by
    rw [hSe]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (exp_pos _).le (by linarith only [oh, hx1]) _) hG.le
  have ze : S ≤ (Q.card : ℝ) * L ^ (3 * k) := by
    apply (div_le_iff₀ (pow_pos hL0 _)).mp
    have he : (∏ b : Fin M, (hi b / L ^ 3) ^ (m b)) = S / L ^ (3 * k) := by
      simp_rw [div_pow]
      rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, ← pow_mul]
    rw [← he, hQcard, Nat.cast_prod]
    refine Finset.prod_le_prod (fun b _ => by positivity) fun b _ => ?_
    calc (hi b / L ^ 3) ^ (m b) = ((hi b / L ^ 2) / L) ^ (m b) := by
          rw [div_div, ← pow_succ]
      _ ≤ _ := pr (hcap b) (by positivity) (we b) ((hmb b).trans hkL)
  let A := Q.filter fun q => (σ / 8) * (((J i).card : ℝ) * ((J j).card : ℝ)) ≤
    ((witnessRow (J i) (J j) W q).card : ℝ)
  have hA : (σ / 8) * (Q.card : ℝ) < (2 : ℝ) ^ k * (A.card : ℝ) :=
    mv (P := J i) (Q := Q) (U := J j) (W := W) (pf i) (pf j) hG hS hσ
      (fun p hp => let h := rh i p hp; ⟨h.2.1.le, h.2.2.trans (abn i)⟩)
      (fun u hu => let h := rh j u hu; ⟨h.2.1.le, h.2.2.trans (abn j)⟩)
      (fun q hq => (hqinfo q hq).2.2) hS2 (qx i) (qx j) hW
  have hQA : (Q.card : ℝ) ≤ (8 / σ) * (2 : ℝ) ^ k * (A.card : ℝ) := by
    calc (Q.card : ℝ) ≤ ((2 : ℝ) ^ k * (A.card : ℝ)) / (σ / 8) :=
          (le_div_iff₀ (by positivity)).mpr (by linarith only [hA])
      _ = _ := by field_simp [hσ.ne']
  obtain ⟨hit, hhit⟩ := jx a
  have rr (q : ℕ) (hq : q ∈ Q) : ∃ t : Fin (k + 1),
      (q : ℝ) ≤ G * (1 + x) ^ (t : ℕ) /\ G * (1 + x) ^ (t : ℕ) ≤ (1 + x) * (q : ℝ) :=
    ib hG (by linarith only [hx]) (hqinfo q hq).2.2.1
      ((hqinfo q hq).2.2.2.trans hSr)
  choose slice rr using rr
  let jt (q : ℕ) : Fin (k + 1) × Fin M0 × Fin M0 :=
    (if hq : q ∈ Q then slice q hq else 0,
      ⟨q % M0, Nat.mod_lt _ hM0⟩, ⟨hit q % M0, Nat.mod_lt _ hM0⟩)
  have hkeys : Nonempty (Fin (k + 1) × Fin M0 × Fin M0) := ⟨(0, ⟨0, hM0⟩, ⟨0, hM0⟩)⟩
  obtain ⟨key, hfiber⟩ := oe hkeys A jt
  let C := A.filter fun q => jt q = key
  have sh : Fintype.card (Fin (k + 1) × Fin M0 × Fin M0) = (k + 1) * M0 ^ 2 := by
    simp only [Fintype.card_prod, Fintype.card_fin, pow_two]
  have hAC : (A.card : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (M0 : ℝ) ^ 2 * (C.card : ℝ) := by
    rw [sh] at hfiber
    exact_mod_cast hfiber
  have hcost : (8 / σ) * L ^ (3 * k) * (2 : ℝ) ^ k * ((k + 1 : ℕ) : ℝ) * (M0 : ℝ) ^ 2 ≤ Z :=
    rk hC1 hL2 hℓ8 kw hσL hk rfl hM0_bound
  have hCS : S ≤ Z * (C.card : ℝ) := by
    calc S ≤ (Q.card : ℝ) * L ^ (3 * k) := ze
      _ ≤ ((8 / σ) * (2 : ℝ) ^ k * (A.card : ℝ)) * L ^ (3 * k) := by gcongr
      _ ≤ ((8 / σ) * (2 : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) * (M0 : ℝ) ^ 2 * (C.card : ℝ))) *
          L ^ (3 * k) := by gcongr
      _ = ((8 / σ) * L ^ (3 * k) * (2 : ℝ) ^ k * ((k + 1 : ℕ) : ℝ) * (M0 : ℝ) ^ 2) *
          (C.card : ℝ) := by ring
      _ ≤ _ := by gcongr
  have xb : S / Z ≤ (C.card : ℝ) :=
    (div_le_iff₀ (exp_pos _)).mpr (by simpa only [mul_comm] using hCS)
  have hCpos : 0 < (C.card : ℝ) := (div_pos hS (exp_pos _)).trans_le xb
  obtain ⟨q0, hq0⟩ := Finset.card_pos.mp (show 0 < C.card by exact_mod_cast hCpos)
  have hCA : C ⊆ A := Finset.filter_subset _ _
  have hCQ : C ⊆ Q := hCA.trans (Finset.filter_subset _ _)
  let fh := G * (1 + x) ^ (key.1 : ℕ)
  refine ⟨C, q0, fh, hit, hCQ, hq0, xb, ?_, ?_⟩
  · change _ ≤ ((witnessTriples (J i) C (J j) W).card : ℝ)
    have kv : ((witnessTriples (J i) C (J j) W).card : ℝ) =
        ∑ q ∈ C, ((witnessRow (J i) (J j) W q).card : ℝ) := by
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
        gb (J i) C (J j) W (fun _ _ _ => (1 : ℝ))
    rw [kv, Finset.card_product, Nat.cast_mul]
    calc (σ / 16) * ((((J i).card : ℝ) * (C.card : ℝ)) * ((J j).card : ℝ)) =
        ∑ _q ∈ C, (σ / 16) * (((J i).card : ℝ) * ((J j).card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ _ := by
        refine Finset.sum_le_sum fun q hq => ?_
        have aay := (Finset.mem_filter.mp (hCA hq)).2
        exact (mul_le_mul_of_nonneg_right (by linarith only [hσ]) (by positivity)).trans aay
  · intro q hq
    have hqQ := hCQ hq
    obtain ⟨iz, hsq, _, _⟩ := hqinfo q hqQ
    obtain ⟨hhit1, hhitq, eq⟩ := hhit q hsq
    have abh (n : ℕ) (hn : n ∈ C) : jt n = key := (Finset.mem_filter.mp hn).2
    have zo : jt q = jt q0 := (abh q hq).trans (abh q0 hq0).symm
    have ti : slice q hqQ = key.1 := by
      simpa only [jt, dif_pos hqQ] using congrArg Prod.fst (abh q hq)
    have ni := rr q hqQ
    rw [ti] at ni
    refine ⟨iz, hsq, ni.1, ni.2, hhit1, hhitq, eq, ?_, ?_⟩
    · exact congrArg (fun t => (t.2.1 : ℕ)) zo
    · exact congrArg (fun t => (t.2.2 : ℕ)) zo
end OMACombCase3
namespace OMACombCase4
namespace Erdos687H3P1.Mertens
open Finset Real
lemma ea (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp
lemma dq {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this
lemma ep (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith
lemma lp (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N
lemma lq (N : ℕ) : N * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div hNp.ne' hf.ne', Real.log_pow] at h2
  linarith
lemma ej :
    Summable (fun n : ℕ => Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (Real.log_nonneg (by linarith))
      nlinarith
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have db : Real.log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        Real.log_le_rpow_div hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← Real.rpow_add hn]; norm_num; ring
      have iz : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn _
      have mj : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have zy : 0 < (n : ℝ) * n / 2 := by positivity
      calc Real.log n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ Real.log n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) zy mj
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right db zy.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring
lemma kf (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) ≤ Real.log (N.factorial : ℝ) := by
    rw [ea]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := ep N p hpp.pos
      _ ≤ _ := by exact_mod_cast dq hpp N
  have da : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := lp N
  rw [da] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr
noncomputable def primePowerConst : ℝ := ∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))
lemma bj (s : Fs ℕ) :
    ∑ p ∈ s, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ primePowerConst := by
  apply ej.sum_le_tsum s
  intro n _
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (Real.log_nonneg (by linarith))
    nlinarith
lemma kg (N : ℕ) :
    Real.log N - 1 - primePowerConst ≤ ∑ p ∈ Nat.primesLE N, Real.log p / p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := bj ∅
    simp at this ⊢
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : Real.log (N.factorial : ℝ) ≤
      ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [ea]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hpp N
    have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpp.one_lt.le]; simp
    rw [h3] at h2
    have h4 : (N : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have da : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ Nat.primesLE N, Real.log p / p +
        ∑ p ∈ Nat.primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [da] at key
  have hK := bj (Nat.primesLE N)
  have hf := lq N
  have : (N : ℝ) * (Real.log N - 1 - primePowerConst) ≤ N * ∑ p ∈ Nat.primesLE N, Real.log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr
lemma dg : 0 ≤ primePowerConst := by
  have := bj ∅
  simpa using this
noncomputable def CM : ℝ := Real.log 4 + 1 + primePowerConst
lemma xj : 0 < CM := by
  have h1 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h2 := dg
  unfold CM
  linarith
lemma ds (N : ℕ) :
    |∑ p ∈ Nat.primesLE N, Real.log p / p - Real.log N| ≤ CM := by
  have h1 := kf N
  have h2 := kg N
  have h3 := dg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]; unfold CM; constructor <;> linarith
lemma lk (g : ℕ -> ℝ) {A B : ℕ} (hAB : A ≤ B) :
    ∑ n ∈ Finset.Ioc A B, (g n - g (n - 1)) = g B - g A := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have acj : Finset.Ioc A (k + 1) = insert (k + 1) (Finset.Ioc A k) := by
      ext x; simp only [mem_Ioc, mem_insert]; omega
    rw [acj, Finset.sum_insert (by simp), ih]
    simp only [Nat.add_sub_cancel]
    ring
lemma lf {E f : ℕ -> ℝ} {C : ℝ} {A B : ℕ} (hAB : A ≤ B)
    (hE : ∀ n, A ≤ n -> n ≤ B -> |E n| ≤ C)
    (hf_nn : ∀ n, A ≤ n -> n ≤ B -> 0 ≤ f n)
    (hf_anti : ∀ n, A ≤ n -> n < B -> f (n + 1) ≤ f n) :
    ∑ n ∈ Finset.Ioc A B, (E n - E (n - 1)) * f n ≤ 2 * C * f A := by
  have aap : ∀ m, A ≤ m ->
      ∑ n ∈ Finset.Ioc A m, (E n - E (n - 1)) * f n =
        E m * f m - E A * f A + ∑ n ∈ Finset.Ico A m, E n * (f n - f (n + 1)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ j hj ihj =>
      have acj : Finset.Ioc A (j + 1) = insert (j + 1) (Finset.Ioc A j) := by
        ext x; simp only [mem_Ioc, mem_insert]; omega
      have ack : Finset.Ico A (j + 1) = insert j (Finset.Ico A j) := by
        ext x; simp only [mem_Ico, mem_insert]; omega
      rw [acj, Finset.sum_insert (by simp), ack, Finset.sum_insert (by simp), ihj]
      simp only [Nat.add_sub_cancel]
      ring
  rw [aap B hAB]
  have ss : ∑ n ∈ Finset.Ico A B, E n * (f n - f (n + 1)) ≤
      ∑ n ∈ Finset.Ico A B, C * (f n - f (n + 1)) := by
    apply Finset.sum_le_sum
    intro n hn
    have hn' := mem_Ico.mp hn
    have fb : 0 ≤ f n - f (n + 1) := sub_nonneg.mpr (hf_anti n hn'.1 hn'.2)
    have hEn : E n ≤ C := (abs_le.mp (hE n hn'.1 hn'.2.le)).2
    exact mul_le_mul_of_nonneg_right hEn fb
  have htelesc : ∑ n ∈ Finset.Ico A B, C * (f n - f (n + 1)) = C * (f A - f B) := by
    rw [← Finset.mul_sum]
    congr 1
    have cz : ∀ m, A ≤ m -> ∑ n ∈ Finset.Ico A m, (f n - f (n + 1)) = f A - f m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ j hj ihj =>
        have ack : Finset.Ico A (j + 1) = insert j (Finset.Ico A j) := by
          ext x; simp only [mem_Ico, mem_insert]; omega
        rw [ack, Finset.sum_insert (by simp), ihj]
        ring
    exact cz B hAB
  have h1 : E B * f B ≤ C * f B :=
    mul_le_mul_of_nonneg_right (abs_le.mp (hE B hAB le_rfl)).2 (hf_nn B hAB le_rfl)
  have h2 : -E A * f A ≤ C * f A := by
    have := (abs_le.mp (hE A le_rfl hAB)).1
    have := hf_nn A le_rfl hAB
    nlinarith
  linarith
lemma et {f : ℕ -> ℝ} {A B : ℕ} :
    ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (Real.log p / p) * f p =
      ∑ n ∈ Finset.Ioc A B,
        ((∑ p ∈ Nat.primesLE n, Real.log p / p) -
         (∑ p ∈ Nat.primesLE (n - 1), Real.log p / p)) * f n := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  have hn1 : 1 ≤ n := by have := (mem_Ioc.mp hn).1; omega
  have act : Nat.primesLE n =
      if n.Prime then insert n (Nat.primesLE (n - 1)) else Nat.primesLE (n - 1) := by
    ext p
    split_ifs with hp
    · simp only [Nat.mem_primesLE, mem_insert]
      constructor
      · rintro ⟨hpn, hpp⟩
        rcases eq_or_lt_of_le hpn with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨by omega, hpp⟩
      · rintro (rfl | ⟨hpn, hpp⟩)
        · exact ⟨le_rfl, hp⟩
        · exact ⟨by omega, hpp⟩
    · simp only [Nat.mem_primesLE]
      constructor
      · rintro ⟨hpn, hpp⟩
        refine ⟨?_, hpp⟩
        rcases eq_or_lt_of_le hpn with rfl | hlt
        · exact absurd hpp hp
        · omega
      · rintro ⟨hpn, hpp⟩
        exact ⟨by omega, hpp⟩
  rw [act]
  split_ifs with hp
  · have gx : n ∉ Nat.primesLE (n - 1) := by
      rw [Nat.mem_primesLE]; omega
    rw [Finset.sum_insert gx, add_sub_cancel_right]
  · simp
lemma sum_inv_p_Ioc_le {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (p : ℝ)⁻¹ ≤
      Real.log (Real.log B / Real.log A) + 2 * CM / Real.log A := by
  let f : ℕ -> ℝ := fun n => 1 / Real.log n
  let E : ℕ -> ℝ := fun n => (∑ p ∈ Nat.primesLE n, Real.log p / p) - Real.log n
  have uw : ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (p : ℝ)⁻¹ =
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (Real.log p / p) * f p := by
    apply Finset.sum_congr rfl
    intro p hp
    have hpp := (mem_filter.mp hp).2
    have hlp : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast hpp.one_lt)).ne'
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.pos.ne'
    dsimp [f]
    field_simp
  rw [uw, et]
  have da : ∑ n ∈ Finset.Ioc A B,
      ((∑ p ∈ Nat.primesLE n, Real.log p / p) -
        (∑ p ∈ Nat.primesLE (n - 1), Real.log p / p)) * f n =
      (∑ n ∈ Finset.Ioc A B, (Real.log n - Real.log (n - 1 : ℕ)) * f n) +
      (∑ n ∈ Finset.Ioc A B, (E n - E (n - 1)) * f n) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    dsimp [E]
    ring
  rw [da]
  have zs : ∑ n ∈ Finset.Ioc A B, (Real.log n - Real.log (n - 1 : ℕ)) * f n ≤
      Real.log (Real.log B / Real.log A) := by
    have hle : ∑ n ∈ Finset.Ioc A B, (Real.log n - Real.log (n - 1 : ℕ)) * f n ≤
        ∑ n ∈ Finset.Ioc A B, (Real.log (Real.log n) - Real.log (Real.log (n - 1 : ℕ))) := by
      apply Finset.sum_le_sum
      intro n hn
      have hnA : A < n := (mem_Ioc.mp hn).1
      have hnm1 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n - 1 by omega)
      have hl1 : 0 < Real.log (n - 1 : ℕ) := Real.log_pos (by linarith)
      have hl2 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have ux : 0 < Real.log n / Real.log (n - 1 : ℕ) := div_pos hl2 hl1
      have h1 : 1 - (Real.log n / Real.log (n - 1 : ℕ))⁻¹ ≤
          Real.log (Real.log n / Real.log (n - 1 : ℕ)) := by
        have h := Real.add_one_le_exp (-Real.log (Real.log n / Real.log (n - 1 : ℕ)))
        rw [Real.exp_neg, Real.exp_log ux] at h
        linarith
      rw [Real.log_div hl2.ne' hl1.ne'] at h1
      dsimp [f]
      have heq : (Real.log n - Real.log (n - 1 : ℕ)) * (1 / Real.log n) =
          1 - (Real.log n / Real.log (n - 1 : ℕ))⁻¹ := by
        field_simp
      rwa [heq]
    have aap := lk (fun n => Real.log (Real.log (n : ℝ))) hAB
    have hlA : 0 < Real.log A := Real.log_pos (by exact_mod_cast (show 1 < A by omega))
    have hlB : 0 < Real.log B := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
    rw [Real.log_div hlB.ne' hlA.ne']
    exact hle.trans_eq aap
  have herr : ∑ n ∈ Finset.Ioc A B, (E n - E (n - 1)) * f n ≤ 2 * CM / Real.log A := by
    have h1 := lf (E := E) (f := f) (C := CM) hAB
      (fun n _ _ => ds n)
      (fun n hn _ => by
        dsimp [f]
        have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
        positivity)
      (fun n hn _ => by
        dsimp [f]
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (hA.trans hn)
        have hl1 : 0 < Real.log n := Real.log_pos (by linarith)
        have hle : Real.log n ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
          Real.log_le_log (by linarith) (by exact_mod_cast Nat.le_succ n)
        exact div_le_div_of_nonneg_left zero_le_one hl1 hle)
    have heq : 2 * CM * f A = 2 * CM / Real.log A := by dsimp [f]; ring
    linarith
  linarith
lemma one_sub_inv_inv_le_exp_two {p : ℕ} (hp : 2 ≤ p) :
    (1 - (p : ℝ)⁻¹)⁻¹ ≤ Real.exp (2 * (p : ℝ)⁻¹) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have yh : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
  have ud : 0 < 1 - (p : ℝ)⁻¹ := by linarith
  have h1 : (1 - (p : ℝ)⁻¹)⁻¹ ≤ 1 + 2 * (p : ℝ)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ ud]
    have hsq : (p : ℝ)⁻¹ * (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ * (p : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right yh (by positivity)
    nlinarith
  exact h1.trans (by linarith [Real.add_one_le_exp (2 * (p : ℝ)⁻¹)])
lemma eulerProd_pos (S : Fs ℕ) (hS : ∀ p ∈ S, p.Prime) :
    0 < ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by
  apply Finset.prod_pos
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
  have : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
  linarith
end Erdos687H3P1.Mertens
namespace Erdos687H3P1.BrunSieve
open Finset Real Erdos687H3P1.Mertens
lemma ie {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) =
      (-1 : ℝ) ^ m * ((n - 1).choose m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hpas : n.choose (m + 1) = (n - 1).choose m + (n - 1).choose (m + 1) := by
      have h := Nat.choose_succ_succ (n - 1) m
      rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hn] at h
      exact h
    have abd : (n.choose (m + 1) : ℝ) = ((n - 1).choose m : ℝ) + ((n - 1).choose (m + 1) : ℝ) := by
      exact_mod_cast hpas
    rw [abd, pow_succ (-1 : ℝ) m]
    ring
lemma go (B : Fs ℕ) (M : ℕ) :
    ∑ D ∈ B.powerset.filter (fun D => D.card ≤ M), (-1 : ℝ) ^ D.card =
      ∑ j ∈ Finset.range (M + 1), (-1 : ℝ) ^ j * (B.card.choose j : ℝ) := by
  have hpart : B.powerset.filter (fun D => D.card ≤ M) =
      (Finset.range (M + 1)).biUnion (fun j => B.powersetCard j) := by
    ext D
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    constructor
    · rintro ⟨hDB, cr⟩
      exact ⟨D.card, by omega, hDB, rfl⟩
    · rintro ⟨j, hj, hDB, rfl⟩
      exact ⟨hDB, by omega⟩
  have hpw : (Finset.range (M + 1) : Set ℕ).PairwiseDisjoint (fun j => B.powersetCard j) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro D hDi hDj
    have hi := (mem_powersetCard.mp hDi).2
    have hj := (mem_powersetCard.mp hDj).2
    exact hij (hi.symm.trans hj)
  rw [hpart, Finset.sum_biUnion hpw]
  refine Finset.sum_congr rfl fun j _ => ?_
  have abs : ∑ D ∈ B.powersetCard j, (-1 : ℝ) ^ D.card =
      ∑ _D ∈ B.powersetCard j, (-1 : ℝ) ^ j :=
    Finset.sum_congr rfl fun D hD => by rw [(mem_powersetCard.mp hD).2]
  rw [abs, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, mul_comm]
lemma cy {a b : ℕ} (h : a ≤ b + 1) :
    Icc a (b + 1) = insert (b + 1) (Icc a b) := by
  ext x
  simp only [mem_Icc, mem_insert]
  omega
def ci (upper : Bool) (b : ℕ -> ℕ) (i : ℕ) : ℕ :=
  if upper then 2 * b i else 2 * b i - 1
def fo (upper : Bool) (Q : ℕ -> Fs ℕ) (b : ℕ -> ℕ) (i : ℕ) (D : Fs ℕ) : Prop :=
  ∀ j ∈ Ico 1 i, (D ∩ Q j).card ≤ ci upper b j
instance instDecidableBrunPredIco (upper : Bool) (Q : ℕ -> Fs ℕ) (b : ℕ -> ℕ) (i : ℕ) :
    DecidablePred (fo upper Q b i) :=
  fun _ => Finset.decidableDforallFinset
def bs (upper : Bool) (Q : ℕ -> Fs ℕ) (b : ℕ -> ℕ) (r : ℕ) (D : Fs ℕ) : Prop :=
  ∀ i ∈ Icc 1 r, (D ∩ Q i).card ≤ ci upper b i
instance instDecidableBrunPred (upper : Bool) (Q : ℕ -> Fs ℕ) (b : ℕ -> ℕ) (r : ℕ) :
    DecidablePred (bs upper Q b r) :=
  fun _ => Finset.decidableDforallFinset
lemma ny (upper : Bool) (P : ℕ -> Fs ℕ) (b : ℕ -> ℕ)
    (hb1 : 1 ≤ b 1) (hb_mono : ∀ i, 1 ≤ i -> b i ≤ b (i + 1))
    (je : ∀ i j, 1 ≤ i -> 1 ≤ j -> i ≠ j -> Disjoint (P i) (P j)) :
    ∀ (r : ℕ) (B : Fs ℕ), B ⊆ (Icc 1 r).biUnion P ->
      let sgn : ℝ := if upper then 1 else -1
      0 ≤ sgn * (∑ D ∈ B.powerset.filter (bs upper (fun k => (Icc 1 k).biUnion P) b r),
          (-1 : ℝ) ^ D.card - (if B = ∅ then (1 : ℝ) else 0)) := by
  have abw : ∀ k, 1 ≤ k -> 1 ≤ b k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hb1
    | succ m hm ih => exact ih.trans (hb_mono m hm)
  have op : ∀ i, 1 ≤ i -> ci upper b i ≤ ci upper b (i + 1) := by
    intro i hi
    have := hb_mono i hi
    cases upper <;> dsimp [ci] <;> omega
  intro r
  induction r with
  | zero =>
    intro B hB
    have hBe : B = ∅ := by
      rw [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.biUnion_empty] at hB
      exact Finset.subset_empty.mp hB
    subst hBe
    have vm : (∅ : Fs ℕ).powerset.filter
        (bs upper (fun k => (Icc 1 k).biUnion P) b 0) = {∅} := by
      ext D; simp [bs]
    dsimp only
    rw [vm]; simp
  | succ r ih =>
    intro B hB
    let Q : ℕ -> Fs ℕ := fun k => (Icc 1 k).biUnion P
    have pk : Q (r + 1) = Q r ∪ P (r + 1) := by
      dsimp [Q]
      rw [cy (by omega : 1 ≤ r + 1), Finset.biUnion_insert, Finset.union_comm]
    have jg : Disjoint (Q r) (P (r + 1)) := by
      rw [Finset.disjoint_left]
      intro x hxQ hxP
      rw [mem_biUnion] at hxQ
      obtain ⟨j, hj, hxj⟩ := hxQ
      have abj := mem_Icc.mp hj
      exact Finset.disjoint_left.mp (je j (r + 1) abj.1 (by omega) (by omega)) hxj hxP
    let B' := B ∩ Q r
    let B₁ := B ∩ P (r + 1)
    have ri : B = B' ∪ B₁ := by
      ext x
      simp only [B', B₁, mem_union, mem_inter]
      constructor
      · intro hxB
        have hxQ : x ∈ Q (r + 1) := hB hxB
        rw [pk, mem_union] at hxQ
        rcases hxQ with h | h
        · exact Or.inl ⟨hxB, h⟩
        · exact Or.inr ⟨hxB, h⟩
      · rintro (⟨hxB, _⟩ | ⟨hxB, _⟩) <;> exact hxB
    by_cases hB₁_empty : B₁ = ∅
    · have hBeq : B = B' := by rw [ri, hB₁_empty, Finset.union_empty]
      have xd : B ⊆ Q r := by rw [hBeq]; exact Finset.inter_subset_right
      have no :
          B.powerset.filter (bs upper Q b (r + 1)) =
          B.powerset.filter (bs upper Q b r) := by
        ext D
        simp only [mem_filter, mem_powerset, bs]
        constructor
        · rintro ⟨hDB, hall⟩
          exact ⟨hDB, fun i hi => hall i (mem_Icc.mpr ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans (Nat.le_succ r)⟩)⟩
        · rintro ⟨hDB, hall⟩
          refine ⟨hDB, fun i hi => ?_⟩
          have hi' := mem_Icc.mp hi
          by_cases hir : i ≤ r
          · exact hall i (mem_Icc.mpr ⟨hi'.1, hir⟩)
          · have abl : i = r + 1 := by omega
            subst abl
            have me : D ⊆ Q r := hDB.trans xd
            have hDQ : D ∩ Q (r + 1) = D := by
              rw [pk]
              exact Finset.inter_eq_left.mpr (me.trans Finset.subset_union_left)
            rw [hDQ]
            by_cases hr0 : r = 0
            · subst hr0
              have hDe : D = ∅ := by
                dsimp [Q] at me
                rw [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.biUnion_empty] at me
                exact Finset.subset_empty.mp me
              subst hDe
              simp only [Finset.card_empty]
              exact Nat.zero_le _
            · have hr1 : 1 ≤ r := by omega
              have hDr := hall r (mem_Icc.mpr ⟨hr1, le_rfl⟩)
              rw [Finset.inter_eq_left.mpr me] at hDr
              exact hDr.trans (op r hr1)
      dsimp only
      change 0 ≤ (if upper then (1 : ℝ) else -1) *
        (∑ D ∈ B.powerset.filter (bs upper Q b (r + 1)), (-1 : ℝ) ^ D.card -
          if B = ∅ then 1 else 0)
      rw [no]
      exact ih B xd
    · have hB₁_ne : B₁.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB₁_empty
      have hB_ne : B ≠ ∅ := by
        intro h
        obtain ⟨x, hx⟩ := hB₁_ne
        simp [B₁, h] at hx
      dsimp only
      rw [if_neg hB_ne, sub_zero]
      let M := ci upper b (r + 1)
      have ace : (if upper then (1 : ℝ) else -1) * (-1 : ℝ) ^ M = 1 := by
        cases upper
        · simp only [Bool.false_eq_true, ↓reduceIte, M, ci]
          have hbr1 : 1 ≤ b (r + 1) := abw (r + 1) (by omega)
          have hMeq : 2 * b (r + 1) - 1 = 2 * (b (r + 1) - 1) + 1 := by omega
          rw [hMeq, pow_succ, pow_mul]; norm_num
        · simp only [↓reduceIte, M, ci, one_mul]
          rw [pow_mul]; norm_num
      let sm := B'.powerset.filter (bs upper Q b r)
      let xh := B.powerset.filter (bs upper Q b (r + 1))
      let S_sig := sm.sigma fun D' => B₁.powerset.filter (fun D₁ => D₁.card ≤ M - D'.card)
      have hD'_le_M : ∀ D' ∈ sm, D'.card ≤ M := by
        intro D' hD'
        have hD'sub : D' ⊆ Q r := (mem_powerset.mp (mem_filter.mp hD').1).trans Finset.inter_subset_right
        by_cases hr0 : r = 0
        · subst hr0
          dsimp [Q] at hD'sub
          rw [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.biUnion_empty] at hD'sub
          rw [Finset.subset_empty.mp hD'sub]
          simp [M]
        · have hr1 : 1 ≤ r := by omega
          have h := (mem_filter.mp hD').2 r (mem_Icc.mpr ⟨hr1, le_rfl⟩)
          rw [Finset.inter_eq_left.mpr hD'sub] at h
          exact h.trans (op r hr1)
      have hbij : ∑ D ∈ xh, (-1 : ℝ) ^ D.card =
          ∑ x ∈ S_sig, (-1 : ℝ) ^ (x.1 ∪ x.2).card := by
        refine (Finset.sum_nbij (fun x => x.1 ∪ x.2) ?_ ?_ ?_ ?_).symm
        · intro x hx
          rw [mem_sigma] at hx
          obtain ⟨hD', hD₁⟩ := hx
          have hD'p := mem_filter.mp hD'
          have hD₁p := mem_filter.mp hD₁
          have hD'B' : x.1 ⊆ B' := mem_powerset.mp hD'p.1
          have hD₁B₁ : x.2 ⊆ B₁ := mem_powerset.mp hD₁p.1
          have yp : Disjoint x.1 x.2 :=
            Disjoint.mono (hD'B'.trans Finset.inter_subset_right)
              (hD₁B₁.trans Finset.inter_subset_right) jg
          refine mem_filter.mpr ⟨mem_powerset.mpr ?_, fun i hi => ?_⟩
          · rw [ri]; exact Finset.union_subset_union hD'B' hD₁B₁
          · have hi' := mem_Icc.mp hi
            by_cases hir : i ≤ r
            · have pm : Q i ⊆ Q r :=
                Finset.biUnion_subset_biUnion_of_subset_left P (Finset.Icc_subset_Icc_right hir)
              have yr : Disjoint x.2 (Q i) :=
                Disjoint.mono (hD₁B₁.trans Finset.inter_subset_right) pm jg.symm
              have ry : (x.1 ∪ x.2) ∩ Q i = x.1 ∩ Q i := by
                rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp yr,
                  Finset.union_empty]
              rw [ry]
              exact hD'p.2 i (mem_Icc.mpr ⟨hi'.1, hir⟩)
            · have abl : i = r + 1 := by omega
              subst abl
              have aas : x.1 ∪ x.2 ⊆ Q (r + 1) := by
                rw [pk]
                exact Finset.union_subset_union (hD'B'.trans Finset.inter_subset_right)
                  (hD₁B₁.trans Finset.inter_subset_right)
              rw [Finset.inter_eq_left.mpr aas, Finset.card_union_of_disjoint yp]
              have h1 := hD'_le_M x.1 hD'
              have h2 : x.2.card ≤ M - x.1.card := hD₁p.2
              change x.1.card + x.2.card ≤ M
              omega
        · intro x hx y hy hxy
          rw [mem_coe, mem_sigma] at hx hy
          have hx1 : x.1 ⊆ Q r := (mem_powerset.mp (mem_filter.mp hx.1).1).trans Finset.inter_subset_right
          have hx2 : x.2 ⊆ P (r + 1) := (mem_powerset.mp (mem_filter.mp hx.2).1).trans Finset.inter_subset_right
          have hy1 : y.1 ⊆ Q r := (mem_powerset.mp (mem_filter.mp hy.1).1).trans Finset.inter_subset_right
          have hy2 : y.2 ⊆ P (r + 1) := (mem_powerset.mp (mem_filter.mp hy.2).1).trans Finset.inter_subset_right
          have abp : x.1 = y.1 := by
            have := congrArg (· ∩ Q r) hxy
            simpa only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hx1,
              Finset.inter_eq_left.mpr hy1,
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hx2 jg.symm),
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hy2 jg.symm),
              Finset.union_empty] using this
          have abo : x.2 = y.2 := by
            have := congrArg (· ∩ P (r + 1)) hxy
            simpa only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hx2,
              Finset.inter_eq_left.mpr hy2,
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hx1 jg),
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hy1 jg),
              Finset.empty_union] using this
          exact Sigma.ext abp (heq_of_eq abo)
        · intro D hD
          rw [mem_coe] at hD
          have hDp := mem_filter.mp hD
          have hDB : D ⊆ B := mem_powerset.mp hDp.1
          let D' := D ∩ Q r
          let D₁ := D ∩ P (r + 1)
          have aai : D' ∪ D₁ = D := by
            ext z
            simp only [D', D₁, mem_union, mem_inter]
            constructor
            · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
            · intro hz
              have hzQ : z ∈ Q (r + 1) := hB (hDB hz)
              rw [pk, mem_union] at hzQ
              rcases hzQ with h | h
              · exact Or.inl ⟨hz, h⟩
              · exact Or.inr ⟨hz, h⟩
          have hD'mem : D' ∈ sm := by
            refine mem_filter.mpr ⟨mem_powerset.mpr (Finset.inter_subset_inter_right hDB), fun i hi => ?_⟩
            have hi' := mem_Icc.mp hi
            have pm : Q i ⊆ Q r :=
              Finset.biUnion_subset_biUnion_of_subset_left P (Finset.Icc_subset_Icc_right hi'.2)
            have ry : D' ∩ Q i = D ∩ Q i := by
              dsimp [D']
              rw [Finset.inter_assoc, Finset.inter_eq_right.mpr pm]
            rw [ry]
            exact hDp.2 i (mem_Icc.mpr ⟨hi'.1, hi'.2.trans (Nat.le_succ r)⟩)
          have hD₁mem : D₁ ∈ B₁.powerset.filter (fun E => E.card ≤ M - D'.card) := by
            refine mem_filter.mpr ⟨mem_powerset.mpr (Finset.inter_subset_inter_right hDB), ?_⟩
            have pj : Disjoint D' D₁ :=
              Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right jg
            have htot := hDp.2 (r + 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
            have hDQ : D ∩ Q (r + 1) = D := Finset.inter_eq_left.mpr (hDB.trans hB)
            rw [hDQ, ← aai, Finset.card_union_of_disjoint pj] at htot
            change D₁.card ≤ M - D'.card
            dsimp [M]
            omega
          exact ⟨⟨D', D₁⟩, mem_coe.mpr (mem_sigma.mpr ⟨hD'mem, hD₁mem⟩), aai⟩
        · intro _ _; rfl
      change 0 ≤ (if upper then (1 : ℝ) else -1) * ∑ D ∈ xh, (-1 : ℝ) ^ D.card
      rw [hbij, Finset.sum_sigma, Finset.mul_sum]
      refine Finset.sum_nonneg fun D' hD' => ?_
      have hD'sub : D' ⊆ Q r := (mem_powerset.mp (mem_filter.mp hD').1).trans Finset.inter_subset_right
      have fm : ∑ D₁ ∈ B₁.powerset.filter (fun E => E.card ≤ M - D'.card),
          (-1 : ℝ) ^ (D' ∪ D₁).card =
          (-1 : ℝ) ^ D'.card *
            ∑ D₁ ∈ B₁.powerset.filter (fun E => E.card ≤ M - D'.card), (-1 : ℝ) ^ D₁.card := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun D₁ hD₁ => ?_
        have hD₁sub : D₁ ⊆ P (r + 1) :=
          (mem_powerset.mp (mem_filter.mp hD₁).1).trans Finset.inter_subset_right
        have pj : Disjoint D' D₁ := Disjoint.mono hD'sub hD₁sub jg
        rw [Finset.card_union_of_disjoint pj, pow_add]
      rw [fm, go,
        ie (Finset.card_pos.mpr hB₁_ne)]
      have aba : (if upper then (1 : ℝ) else -1) *
          ((-1 : ℝ) ^ D'.card * ((-1 : ℝ) ^ (M - D'.card) * ((B₁.card - 1).choose (M - D'.card) : ℝ))) =
          ((if upper then (1 : ℝ) else -1) * ((-1 : ℝ) ^ D'.card * (-1 : ℝ) ^ (M - D'.card))) *
            ((B₁.card - 1).choose (M - D'.card) : ℝ) := by ring
      rw [aba, ← pow_add, Nat.add_sub_of_le (hD'_le_M D' hD'), ace, one_mul]
      exact Nat.cast_nonneg _
lemma is {d : ℕ} (hd : 0 < d) (k y : ℕ) :
    |(((Icc 1 y).filter fun m => m ≡ k [MOD d]).card : ℝ) - (y : ℝ) / (d : ℝ)| ≤ 1 := by
  let r := k % d
  let r' := if r = 0 then d else r
  have adb : r < d := Nat.mod_lt k hd
  have hr'1 : 1 ≤ r' := by dsimp [r', r]; split_ifs <;> omega
  have hr'd : r' ≤ d := by dsimp [r', r]; split_ifs <;> omega
  have hr'mod : r' % d = r := by
    dsimp [r', r]
    split_ifs with h
    · rw [Nat.mod_self, h]
    · exact Nat.mod_eq_of_lt adb
  have ho : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  by_cases hyr : y < r'
  · have vr : ((Icc 1 y).filter fun m => m ≡ k [MOD d]) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro m hm
      rw [mem_filter, mem_Icc] at hm
      have eq : m % d = r := hm.2
      have hm_lt : m < d := by omega
      have hmr : m = r := by rwa [Nat.mod_eq_of_lt hm_lt] at eq
      dsimp [r'] at hyr
      split_ifs at hyr with h0 <;> omega
    rw [vr, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg,
      abs_of_nonneg (by positivity), div_le_one ho]
    exact_mod_cast (show y ≤ d by omega)
  · push Not at hyr
    let q := (y - r') / d
    have cr : ((Icc 1 y).filter fun m => m ≡ k [MOD d]).card = q + 1 := by
      have himg : ((Icc 1 y).filter fun m => m ≡ k [MOD d]) =
          (Finset.range (q + 1)).image (fun j => j * d + r') := by
        ext m
        simp only [mem_filter, mem_Icc, mem_image, mem_range]
        constructor
        · rintro ⟨⟨hm1, hmy⟩, eq⟩
          have hmr' : r' ≤ m := by
            by_contra hlt
            push Not at hlt
            have yd : m < d := by omega
            have := Nat.mod_eq_of_lt yd
            have hmd : m % d = r := eq
            dsimp [r'] at hlt
            split_ifs at hlt with h0 <;> omega
          have mi : d ∣ m - r' := by
            have h1 : m ≡ r' [MOD d] := eq.trans (Nat.ModEq.symm (by
              change r' % d = k % d; exact hr'mod))
            exact (Nat.modEq_iff_dvd' hmr').mp h1.symm
          obtain ⟨j, hj⟩ := mi
          have hmeq : j * d + r' = m := by rw [Nat.mul_comm]; omega
          refine ⟨j, ?_, hmeq⟩
          have zw : j ≤ q := by
            dsimp [q]; exact (Nat.le_div_iff_mul_le hd).mpr (by omega)
          omega
        · rintro ⟨j, hj, rfl⟩
          have zw : j ≤ q := by omega
          have tn : j * d ≤ y - r' := by
            have add : q * d ≤ y - r' := Nat.div_mul_le_self (y - r') d
            exact (Nat.mul_le_mul_right d zw).trans add
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          change (j * d + r') % d = k % d
          rw [Nat.mul_add_mod_self_right, hr'mod]
      rw [himg, Finset.card_image_of_injective _ (fun j₁ j₂ h => by
        exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_right_cancel h)), Finset.card_range]
    rw [cr, abs_le]
    have yg : q * d ≤ y := (Nat.div_mul_le_self (y - r') d).trans (Nat.sub_le y r')
    have yi : y < (q + 2) * d := by
      have hlt : y - r' < (q + 1) * d := by
        dsimp [q]
        rw [Nat.add_mul, Nat.one_mul]
        have hdm : ((y - r') / d) * d + (y - r') % d = y - r' := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod (y - r') d
        have := Nat.mod_lt (y - r') hd
        omega
      rw [show q + 2 = (q + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
      omega
    have hlo : (q : ℝ) ≤ (y : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ ho]; exact_mod_cast yg
    have hhi : (y : ℝ) / (d : ℝ) ≤ (q : ℝ) + 2 := by
      rw [div_le_iff₀ ho]
      have : (y : ℝ) < ((q + 2 : ℕ) : ℝ) * (d : ℝ) := by exact_mod_cast yi
      push_cast at this; linarith
    push_cast
    constructor <;> linarith
lemma bw {D : Fs ℕ} {n : ℕ}
    (bl : Set.Pairwise (D : Set ℕ) (Function.onFun Nat.Coprime id))
    (mi : ∀ p ∈ D, p ∣ n) : (∏ p ∈ D, p) ∣ n := by
  induction D using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.prod_cons]
    have abr : Set.Pairwise (s : Set ℕ) (Function.onFun Nat.Coprime id) :=
      bl.mono fun x hx => Finset.mem_coe.mpr (Finset.mem_cons_of_mem (Finset.mem_coe.mp hx))
    have aax : (∏ p ∈ s, p) ∣ n := ih abr (fun p hp => mi p (Finset.mem_cons_of_mem hp))
    have abz : a ∣ n := mi a (Finset.mem_cons_self a s)
    have aca : Nat.Coprime a (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right fun p hp =>
        bl (Finset.mem_coe.mpr (Finset.mem_cons_self a s))
          (Finset.mem_coe.mpr (Finset.mem_cons_of_mem hp))
          (fun heq => has (heq ▸ hp))
    exact aca.mul_dvd_of_dvd_of_dvd abz aax
lemma exists_crt_residue {D : Fs ℕ} (hD : ∀ p ∈ D, p.Prime) (a : ℕ -> ℕ) :
    ∃ k : ℕ, ∀ m : ℕ, (∀ p ∈ D, m ≡ a p [MOD p]) ↔ m ≡ k [MOD (∏ p ∈ D, p)] := by
  let d := ∏ p ∈ D, p
  have hs : ∀ p ∈ D, id p ≠ 0 := fun p hp => (hD p hp).ne_zero
  have pp : Set.Pairwise (D : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (hD p hp) (hD q hq)).2 hpq
  let k := Nat.chineseRemainderOfFinset a id D hs pp
  refine ⟨k, fun m => ?_⟩
  constructor
  · intro hm
    have hmk : ∀ p ∈ D, m ≡ (k : ℕ) [MOD p] := fun p hp => (hm p hp).trans (k.2 p hp).symm
    rcases le_total (k : ℕ) m with hle | hle
    · apply Nat.ModEq.symm
      apply (Nat.modEq_iff_dvd' hle).mpr
      exact bw pp fun p hp => (Nat.modEq_iff_dvd' hle).mp (hmk p hp).symm
    · apply (Nat.modEq_iff_dvd' hle).mpr
      exact bw pp fun p hp => (Nat.modEq_iff_dvd' hle).mp (hmk p hp)
  · intro hmd p hp
    have hpd : p ∣ d := Finset.dvd_prod_of_mem id hp
    exact (hmd.of_dvd hpd).trans (k.2 p hp)
lemma fw {D : Fs ℕ} (hD : ∀ p ∈ D, p.Prime)
    (a : ℕ -> ℕ) (y : ℕ) :
    |(((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ) -
      (y : ℝ) * (∏ p ∈ D, (p : ℝ)⁻¹)| ≤ 1 := by
  let d := ∏ p ∈ D, p
  have ho : 0 < d := Finset.prod_pos fun p hp => (hD p hp).pos
  obtain ⟨k, hk⟩ := exists_crt_residue hD a
  have vm : ((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]) =
      ((Icc 1 y).filter fun m => m ≡ k [MOD d]) := by
    ext m; simp only [mem_filter]; exact and_congr_right fun _ => hk m
  have fl : (y : ℝ) * (∏ p ∈ D, (p : ℝ)⁻¹) = (y : ℝ) / (d : ℝ) := by
    rw [div_eq_mul_inv]; congr 1; dsimp [d]; rw [Nat.cast_prod, Finset.prod_inv_distrib]
  rw [vm, fl]
  exact is ho k y
lemma cs (S : Fs ℕ) :
    ∏ p ∈ S, (1 - (p : ℝ)⁻¹) =
      ∑ D ∈ S.powerset, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹) := by
  have h1 : ∏ p ∈ S, (1 - (p : ℝ)⁻¹) = ∏ p ∈ S, (-(p : ℝ)⁻¹ + 1) :=
    Finset.prod_congr rfl fun _ _ => by ring
  rw [h1, Finset.prod_add]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_neg]
lemma mc {z : ℕ} (hz : 1 ≤ z) :
    (z : ℝ)⁻¹ ≤ ∏ p ∈ (range (z + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹) := by
  have ut : ∏ n ∈ Icc 2 z, (1 - (n : ℝ)⁻¹) = (z : ℝ)⁻¹ := by
    induction z, hz using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.prod_Icc_succ_top (by omega : 2 ≤ m + 1), ih]
      have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
      push_cast; field_simp; ring
  rw [← ut]
  have cz : (range (z + 1)).filter Nat.Prime ⊆ Icc 2 z := by
    intro p hp
    rw [mem_filter, mem_range] at hp
    exact mem_Icc.mpr ⟨hp.2.two_le, by omega⟩
  rw [← Finset.prod_sdiff cz]
  have hle1 : ∏ n ∈ Icc 2 z \ (range (z + 1)).filter Nat.Prime, (1 - (n : ℝ)⁻¹) ≤ 1 := by
    apply Finset.prod_le_one
    · intro n hn
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (mem_Icc.mp (mem_sdiff.mp hn).1).1
      have hinv : (n : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hn2
      linarith
    · intro n _; have : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
      linarith
  have iz : 0 ≤ ∏ p ∈ (range (z + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹) :=
    (eulerProd_pos _ fun _ hp => (mem_filter.mp hp).2).le
  calc (∏ n ∈ Icc 2 z \ (range (z + 1)).filter Nat.Prime, (1 - (n : ℝ)⁻¹)) *
        (∏ p ∈ (range (z + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹))
      ≤ 1 * (∏ p ∈ (range (z + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_right hle1 iz
    _ = _ := one_mul _
lemma ml (Q : Fs ℕ) (m : ℕ) :
    ∑ D ∈ Q.powerset.filter (fun D => m ≤ D.card), (∏ p ∈ D, (p : ℝ)⁻¹) ≤
      Real.exp (-(m : ℝ) + Real.exp 1 * ∑ p ∈ Q, (p : ℝ)⁻¹) := by
  have h1 : ∑ D ∈ Q.powerset.filter (fun D => m ≤ D.card), (∏ p ∈ D, (p : ℝ)⁻¹) ≤
      Real.exp (-(m : ℝ)) *
        ∑ D ∈ Q.powerset, (∏ p ∈ D, (Real.exp 1 * (p : ℝ)⁻¹)) := by
    rw [Finset.mul_sum]
    calc ∑ D ∈ Q.powerset.filter (fun D => m ≤ D.card), (∏ p ∈ D, (p : ℝ)⁻¹)
        ≤ ∑ D ∈ Q.powerset.filter (fun D => m ≤ D.card),
            Real.exp (-(m : ℝ)) * (∏ p ∈ D, (Real.exp 1 * (p : ℝ)⁻¹)) := by
          refine Finset.sum_le_sum fun D hD => ?_
          have hmD : (m : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast (mem_filter.mp hD).2
          rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_nat_mul, mul_one,
            ← mul_assoc, ← Real.exp_add]
          have vq : (1 : ℝ) ≤ Real.exp (-(m : ℝ) + (D.card : ℝ)) :=
            Real.one_le_exp (by linarith)
          have vb : 0 ≤ ∏ p ∈ D, (p : ℝ)⁻¹ := Finset.prod_nonneg fun _ _ => by positivity
          calc ∏ p ∈ D, (p : ℝ)⁻¹ = 1 * ∏ p ∈ D, (p : ℝ)⁻¹ := (one_mul _).symm
            _ ≤ Real.exp (-(m : ℝ) + (D.card : ℝ)) * ∏ p ∈ D, (p : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right vq vb
      _ ≤ ∑ D ∈ Q.powerset, Real.exp (-(m : ℝ)) * (∏ p ∈ D, (Real.exp 1 * (p : ℝ)⁻¹)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => ?_
          positivity
  have h2 : ∑ D ∈ Q.powerset, (∏ p ∈ D, (Real.exp 1 * (p : ℝ)⁻¹)) =
      ∏ p ∈ Q, (1 + Real.exp 1 * (p : ℝ)⁻¹) := by
    have aby := Finset.prod_add (fun p : ℕ => Real.exp 1 * (p : ℝ)⁻¹) (fun _ => (1 : ℝ)) Q
    have hcomm : ∏ p ∈ Q, (1 + Real.exp 1 * (p : ℝ)⁻¹) =
        ∏ p ∈ Q, (Real.exp 1 * (p : ℝ)⁻¹ + 1) :=
      Finset.prod_congr rfl fun _ _ => add_comm _ _
    rw [hcomm, aby]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [Finset.prod_const_one, mul_one]
  have h3 : ∏ p ∈ Q, (1 + Real.exp 1 * (p : ℝ)⁻¹) ≤
      Real.exp (Real.exp 1 * ∑ p ∈ Q, (p : ℝ)⁻¹) := by
    rw [Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_le_prod
    · intro _ _; positivity
    · intro p _; linarith [Real.add_one_le_exp (Real.exp 1 * (p : ℝ)⁻¹)]
  calc ∑ D ∈ Q.powerset.filter (fun D => m ≤ D.card), (∏ p ∈ D, (p : ℝ)⁻¹)
      ≤ Real.exp (-(m : ℝ)) * Real.exp (Real.exp 1 * ∑ p ∈ Q, (p : ℝ)⁻¹) :=
        h1.trans (mul_le_mul_of_nonneg_left (h2.le.trans h3) (by positivity))
    _ = Real.exp (-(m : ℝ) + Real.exp 1 * ∑ p ∈ Q, (p : ℝ)⁻¹) := (Real.exp_add _ _).symm
lemma gd (P : Fs ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Set.InjOn (fun D : Fs ℕ => ∏ p ∈ D, p) (P.powerset : Set (Fs ℕ)) := by
  intro D₁ hD₁ D₂ hD₂ heq
  have hD₁p : ∀ p ∈ D₁, p.Prime := fun p hp => hP p (mem_powerset.mp (mem_coe.mp hD₁) hp)
  have hD₂p : ∀ p ∈ D₂, p.Prime := fun p hp => hP p (mem_powerset.mp (mem_coe.mp hD₂) hp)
  dsimp only at heq
  ext p
  constructor
  · intro hp
    have mi : p ∣ ∏ q ∈ D₂, q := by rw [← heq]; exact Finset.dvd_prod_of_mem id hp
    obtain ⟨q, hq, hpq⟩ := ((hD₁p p hp).prime.dvd_finsetProd_iff id).mp mi
    have abc : p = q := ((hD₂p q hq).eq_one_or_self_of_dvd p hpq).resolve_left (hD₁p p hp).ne_one
    rwa [abc]
  · intro hp
    have mi : p ∣ ∏ q ∈ D₁, q := by rw [heq]; exact Finset.dvd_prod_of_mem id hp
    obtain ⟨q, hq, hpq⟩ := ((hD₂p p hp).prime.dvd_finsetProd_iff id).mp mi
    have abc : p = q := ((hD₁p q hq).eq_one_or_self_of_dvd p hpq).resolve_left (hD₂p p hp).ne_one
    rwa [abc]
lemma fx (b K : ℕ) :
    ∀ r : ℕ, 1 ≤ r ->
      ((2 * b + 2 * K * r : ℝ) / (2 : ℝ) ^ (r - 1)) +
        ∑ i ∈ Icc 1 (r - 1), ((2 * b + 2 * K * i : ℝ) / (2 : ℝ) ^ i) =
      (2 * b + 4 * K : ℝ) - (2 * K : ℝ) / (2 : ℝ) ^ (r - 1) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => simp; ring
  | succ m hm ih =>
    have cz : m + 1 - 1 = m := by omega
    rw [cz]
    have wy : Icc 1 m = insert m (Icc 1 (m - 1)) := by
      ext i; simp only [mem_Icc, mem_insert]; omega
    have pd : m ∉ Icc 1 (m - 1) := by simp only [mem_Icc]; omega
    rw [wy, Finset.sum_insert pd]
    have pc : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hm]
    have xs : ∑ i ∈ Icc 1 (m - 1), ((2 * b + 2 * K * i : ℝ) / (2 : ℝ) ^ i) =
        (2 * b + 4 * K : ℝ) - (2 * K : ℝ) / (2 : ℝ) ^ (m - 1) -
          ((2 * b + 2 * K * m : ℝ) / (2 : ℝ) ^ (m - 1)) := by linarith
    rw [xs, pc]
    have h2m : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
    push_cast; field_simp; ring
lemma jh (r : ℕ) :
    ∑ i ∈ Icc 1 r, ((1 / 2 : ℝ) ^ i) ≤ 1 := by
  have heq : ∀ n : ℕ, ∑ i ∈ Icc 1 n, ((1 / 2 : ℝ) ^ i) = 1 - (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih, pow_succ]; ring
  rw [heq r]
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r := by positivity
  linarith
lemma el : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h1 : Real.exp 1 ≤ (2 : ℝ) ^ 2 := by linarith [Real.exp_one_lt_d9]
  have h2 := Real.log_le_log (Real.exp_pos 1) h1
  rw [Real.log_exp, Real.log_pow] at h2
  push_cast at h2; linarith
lemma gn {z i : ℕ} (hz : 16 ≤ z) (hi : 1 ≤ i) :
    let L := Nat.log 2 z + 1
    let c := min z (2 ^ (L / 2 ^ i))
    ∑ q ∈ (Ioc c z).filter Nat.Prime, (q : ℝ)⁻¹ ≤ (4 * CM + 1) + 2 * (i : ℝ) := by
  intro L c
  have gi : 0 < Real.log 2 := by linarith [el]
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hL_ge5 : 5 ≤ L := by
    dsimp [L]
    have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by omega : 2 ^ 4 ≤ z)
    omega
  have wd : c = 2 ^ (L / 2 ^ i) := by
    dsimp [c]
    apply min_eq_right
    have lw : L / 2 ^ i ≤ L - 1 := by
      have h2i : 2 ≤ 2 ^ i := calc
        2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi
      have hq : L / 2 ^ i ≤ L / 2 := Nat.div_le_div_left h2i (by norm_num)
      omega
    have h1 : 2 ^ (L / 2 ^ i) ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) lw
    have h2 : 2 ^ (L - 1) ≤ z := by
      rw [show L - 1 = Nat.log 2 z from Nat.add_sub_cancel _ 1]
      exact Nat.pow_log_le_self 2 (by omega)
    exact h1.trans h2
  have yx : c ≤ z := min_le_left _ _
  have ul : (z : ℝ) < (2 : ℝ) ^ L := by
    have : z < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) z
    exact_mod_cast this
  have qo : Real.log (z : ℝ) ≤ (L : ℝ) * Real.log 2 := by
    have av : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
    calc Real.log (z : ℝ) ≤ Real.log ((2 : ℝ) ^ L) := Real.log_le_log av ul.le
      _ = (L : ℝ) * Real.log 2 := Real.log_pow 2 L
  have on : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  by_cases hc2 : 2 ≤ c
  · have hq1 : 1 ≤ L / 2 ^ i := by
      by_contra h0
      push Not at h0
      have h0' : L / 2 ^ i = 0 := Nat.lt_one_iff.mp h0
      rw [h0', pow_zero] at wd
      omega
    have zz := sum_inv_p_Ioc_le hc2 yx
    have qp : Real.log (c : ℝ) = ((L / 2 ^ i : ℕ) : ℝ) * Real.log 2 := by
      rw [wd]; push_cast; rw [Real.log_pow]
    have hlogc_ge_half : (1 : ℝ) / 2 ≤ Real.log (c : ℝ) := by
      rw [qp]
      have h1 : (1 : ℝ) ≤ ((L / 2 ^ i : ℕ) : ℝ) := by exact_mod_cast hq1
      nlinarith [el]
    have lv : 0 < Real.log (c : ℝ) := by linarith
    have nh : Real.log (z : ℝ) / Real.log (c : ℝ) ≤ (2 : ℝ) ^ (i + 1) := by
      rw [div_le_iff₀ lv, qp]
      have hnat : L ≤ 2 ^ (i + 1) * (L / 2 ^ i) := by
        rw [pow_succ, Nat.mul_assoc]
        have hdm := Nat.div_add_mod L (2 ^ i)
        have eq := Nat.mod_lt L (Nat.two_pow_pos i)
        have ww : L ≤ 2 ^ i * (L / 2 ^ i + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        exact ww.trans (Nat.mul_le_mul_left _ (by omega : L / 2 ^ i + 1 ≤ 2 * (L / 2 ^ i)))
      have abf : (L : ℝ) ≤ (2 : ℝ) ^ (i + 1) * ((L / 2 ^ i : ℕ) : ℝ) := by exact_mod_cast hnat
      calc Real.log (z : ℝ) ≤ (L : ℝ) * Real.log 2 := qo
        _ ≤ ((2 : ℝ) ^ (i + 1) * ((L / 2 ^ i : ℕ) : ℝ)) * Real.log 2 :=
            mul_le_mul_of_nonneg_right abf gi.le
        _ = (2 : ℝ) ^ (i + 1) * (((L / 2 ^ i : ℕ) : ℝ) * Real.log 2) := by ring
    have rx : Real.log (Real.log (z : ℝ) / Real.log (c : ℝ)) ≤ (i : ℝ) + 1 := by
      calc Real.log (Real.log (z : ℝ) / Real.log (c : ℝ))
          ≤ Real.log ((2 : ℝ) ^ (i + 1)) := Real.log_le_log (div_pos on lv) nh
        _ = ((i + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (i + 1)
        _ ≤ (i : ℝ) + 1 := by push_cast; nlinarith
    have herr : 2 * CM / Real.log (c : ℝ) ≤ 4 * CM := by
      rw [div_le_iff₀ lv]; have := xj; nlinarith
    have hi_r : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    linarith
  · push Not at hc2
    have hdiv0 : L / 2 ^ i = 0 := by
      by_contra hne
      have h1 : 1 ≤ L / 2 ^ i := Nat.pos_of_ne_zero hne
      have h2 : 2 ≤ 2 ^ (L / 2 ^ i) := calc
        2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (L / 2 ^ i) := Nat.pow_le_pow_right (by norm_num) h1
      rw [← wd] at h2; omega
    have hL_lt : L < 2 ^ i := (Nat.div_eq_zero_iff.mp hdiv0).resolve_left (Nat.two_pow_pos i).ne'
    have cz : (Ioc c z).filter Nat.Prime ⊆
        insert 2 ((Ioc 2 z).filter Nat.Prime) := by
      intro q hq
      rw [mem_filter, mem_Ioc] at hq
      rw [mem_insert, mem_filter, mem_Ioc]
      by_cases hq2 : q = 2
      · exact Or.inl hq2
      · have := hq.2.two_le; exact Or.inr ⟨⟨by omega, hq.1.2⟩, hq.2⟩
    have aco : 2 ∉ (Ioc 2 z).filter Nat.Prime := by simp
    have hsum_split : ∑ q ∈ (Ioc c z).filter Nat.Prime, (q : ℝ)⁻¹ ≤
        (2 : ℝ)⁻¹ + ∑ q ∈ (Ioc 2 z).filter Nat.Prime, (q : ℝ)⁻¹ := by
      calc ∑ q ∈ (Ioc c z).filter Nat.Prime, (q : ℝ)⁻¹
          ≤ ∑ q ∈ insert 2 ((Ioc 2 z).filter Nat.Prime), (q : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg cz (fun _ _ _ => by positivity)
        _ = (2 : ℝ)⁻¹ + ∑ q ∈ (Ioc 2 z).filter Nat.Prime, (q : ℝ)⁻¹ := by
            rw [Finset.sum_insert aco]; norm_num
    have zz := sum_inv_p_Ioc_le (show 2 ≤ 2 by norm_num) (by omega : 2 ≤ z)
    have nh : Real.log (z : ℝ) / Real.log (2 : ℝ) ≤ (2 : ℝ) ^ i := by
      rw [div_le_iff₀ gi]
      have ww : (L : ℝ) ≤ (2 : ℝ) ^ i := by exact_mod_cast hL_lt.le
      calc Real.log (z : ℝ) ≤ (L : ℝ) * Real.log 2 := qo
        _ ≤ (2 : ℝ) ^ i * Real.log 2 := mul_le_mul_of_nonneg_right ww gi.le
    have rx : Real.log (Real.log (z : ℝ) / Real.log (2 : ℝ)) ≤ (i : ℝ) := by
      calc Real.log (Real.log (z : ℝ) / Real.log (2 : ℝ))
          ≤ Real.log ((2 : ℝ) ^ i) := Real.log_le_log (div_pos on gi) nh
        _ = (i : ℝ) * Real.log 2 := Real.log_pow 2 i
        _ ≤ (i : ℝ) := by nlinarith
    have herr : 2 * CM / Real.log (2 : ℝ) ≤ 4 * CM := by
      rw [div_le_iff₀ gi]; have := xj; nlinarith [el]
    have hi_r : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    have abt : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rw [abt] at zz
    linarith
lemma ps {z b K : ℕ} (hz : 16 ≤ z)
    (D : Fs ℕ) (hD_sub : D ⊆ (range (z + 1)).filter Nat.Prime)
    (hD_brun :
      let L := Nat.log 2 z + 1
      let r := Nat.log 2 L + 1
      let cut : ℕ -> ℕ := fun i => if i = 0 then z else min z (2 ^ (L / 2 ^ i))
      ∀ i ∈ Icc 1 r, (D ∩ (Ioc (cut i) z).filter Nat.Prime).card ≤ 2 * (b + K * i)) :
    ∏ p ∈ D, p ≤ z ^ (4 * b + 8 * K) := by
  let L := Nat.log 2 z + 1
  let r := Nat.log 2 L + 1
  let cut : ℕ -> ℕ := fun i => if i = 0 then z else min z (2 ^ (L / 2 ^ i))
  let P : ℕ -> Fs ℕ := fun i => (Ioc (cut i) (cut (i - 1))).filter Nat.Prime
  have pa : 1 ≤ r := by dsimp [r]; omega
  have bn : Antitone cut := by
    intro i j hij
    by_cases hi0 : i = 0
    · subst hi0; dsimp only [cut]; rw [if_pos rfl]; split_ifs
      · exact le_rfl
      · exact min_le_left z _
    · have hj0 : j ≠ 0 := by omega
      dsimp only [cut]; rw [if_neg hi0, if_neg hj0]
      apply min_le_min_left z
      exact Nat.pow_le_pow_right (by norm_num)
        (Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) hij) (Nat.two_pow_pos i))
  have sf : cut r = 1 := by
    dsimp [cut, r]
    have hlt : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) L
    rw [Nat.div_eq_of_lt hlt, pow_zero]
    exact min_eq_right (by omega)
  have qt : ∀ i : ℕ, cut i ≤ 2 ^ (L / 2 ^ i) := by
    intro i; dsimp [cut]; split_ifs with h0
    · subst h0; rw [pow_zero, Nat.div_one]
      exact le_of_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) z)
    · exact min_le_right _ _
  have mr : (Icc 1 r : Set ℕ).PairwiseDisjoint P := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpi hpj
    have h1 := mem_Ioc.mp (mem_filter.mp hpi).1
    have h2 := mem_Ioc.mp (mem_filter.mp hpj).1
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : cut (j - 1) ≤ cut i := bn (by omega); omega
    · have : cut (i - 1) ≤ cut j := bn (by omega); omega
  have kz : ∀ k ≤ r, (Icc 1 k).biUnion P = (Ioc (cut k) z).filter Nat.Prime := by
    intro k hk
    induction k with
    | zero => simp [cut]
    | succ m hm =>
      rw [cy (by omega : 1 ≤ m + 1), Finset.biUnion_insert, hm (by omega)]
      ext p
      simp only [P, mem_union, mem_filter, mem_Ioc, Nat.add_sub_cancel]
      have hm1 : cut (m + 1) ≤ cut m := bn (Nat.le_succ m)
      have hm2 : cut m ≤ z := bn (Nat.zero_le m)
      constructor
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, h2.trans hm2⟩, hp⟩
        · exact ⟨⟨lt_of_le_of_lt hm1 h1, h2⟩, hp⟩
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hpm : p ≤ cut m
        · exact Or.inl ⟨⟨h1, hpm⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
  have zh : D = (Icc 1 r).biUnion (fun i => D ∩ P i) := by
    have hfull : (range (z + 1)).filter Nat.Prime = (Icc 1 r).biUnion P := by
      rw [kz r le_rfl, sf]
      ext p; simp only [mem_filter, mem_range, mem_Ioc]
      constructor
      · rintro ⟨hpz, hpp⟩; exact ⟨⟨hpp.one_lt, by omega⟩, hpp⟩
      · rintro ⟨⟨_, hpz⟩, hpp⟩; exact ⟨by omega, hpp⟩
    rw [← Finset.inter_biUnion, ← hfull, Finset.inter_eq_left.mpr hD_sub]
  have xa : (Icc 1 r : Set ℕ).PairwiseDisjoint (fun i => D ∩ P i) := by
    intro i hi j hj hij
    rw [Function.onFun]
    exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (mr hi hj hij)
  have qk : ∏ p ∈ D, p ≤ 2 ^ (∑ i ∈ Icc 1 r, (D ∩ P i).card * (L / 2 ^ (i - 1))) := by
    conv_lhs => rw [zh]
    rw [Finset.prod_biUnion xa, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod' fun i _ => ?_
    calc ∏ p ∈ D ∩ P i, p ≤ ∏ _p ∈ D ∩ P i, 2 ^ (L / 2 ^ (i - 1)) := by
          refine Finset.prod_le_prod' fun p hp => ?_
          have hp_le : p ≤ cut (i - 1) := (mem_Ioc.mp (mem_filter.mp (mem_inter.mp hp).2).1).2
          exact hp_le.trans (qt (i - 1))
      _ = (2 ^ (L / 2 ^ (i - 1))) ^ (D ∩ P i).card := Finset.prod_const _
      _ = 2 ^ ((D ∩ P i).card * (L / 2 ^ (i - 1))) := by rw [← pow_mul, Nat.mul_comm]
  let N : ℕ -> ℝ := fun k => ((D ∩ (Ioc (cut k) z).filter Nat.Prime).card : ℝ)
  have hN0 : N 0 = 0 := by simp [N, cut]
  have td : ∀ i ∈ Icc 1 r, ((D ∩ P i).card : ℝ) = N i - N (i - 1) := by
    intro i hi
    have hi' := mem_Icc.mp hi
    have yq : Disjoint (D ∩ (Ioc (cut (i - 1)) z).filter Nat.Prime) (D ∩ P i) := by
      rw [← kz (i - 1) (by omega), Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (mem_inter.mp hp1).2
      have h2 := (mem_inter.mp hp2).2
      rw [mem_biUnion] at h1
      obtain ⟨j, hj, hpj⟩ := h1
      have hj' := mem_Icc.mp hj
      exact Finset.disjoint_left.mp
        (mr (mem_coe.mpr (mem_Icc.mpr ⟨hj'.1, by omega⟩)) (mem_coe.mpr hi) (by omega)) hpj h2
    have un : D ∩ (Ioc (cut i) z).filter Nat.Prime =
        (D ∩ (Ioc (cut (i - 1)) z).filter Nat.Prime) ∪ (D ∩ P i) := by
      rw [← kz i hi'.2, ← kz (i - 1) (by omega)]
      have wy : Icc 1 i = insert i (Icc 1 (i - 1)) := by
        ext j; simp only [mem_Icc, mem_insert]; omega
      rw [wy, Finset.biUnion_insert, Finset.inter_union_distrib_left, Finset.union_comm]
    have tv : (D ∩ (Ioc (cut i) z).filter Nat.Prime).card =
        (D ∩ (Ioc (cut (i - 1)) z).filter Nat.Prime).card + (D ∩ P i).card := by
      rw [un, Finset.card_union_of_disjoint yq]
    have sy : N i = N (i - 1) + ((D ∩ P i).card : ℝ) := by
      dsimp [N]; exact_mod_cast tv
    linarith
  have aae : ∀ i ∈ Icc 1 r, N i ≤ (2 * b + 2 * K * i : ℝ) := by
    intro i hi
    have hle_r : N i ≤ ((2 * (b + K * i) : ℕ) : ℝ) := by dsimp [N]; exact_mod_cast hD_brun i hi
    push_cast at hle_r; linarith
  have ts : ((∑ i ∈ Icc 1 r, (D ∩ P i).card * (L / 2 ^ (i - 1)) : ℕ) : ℝ) ≤
      ((2 * b + 4 * K) * L : ℝ) := by
    push_cast
    have h1 : ∑ i ∈ Icc 1 r, ((D ∩ P i).card : ℝ) * ((L / 2 ^ (i - 1) : ℕ) : ℝ) ≤
        ∑ i ∈ Icc 1 r, (N i - N (i - 1)) * ((L : ℝ) / (2 : ℝ) ^ (i - 1)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [td i hi]
      have hnn : 0 ≤ N i - N (i - 1) := by rw [← td i hi]; exact Nat.cast_nonneg _
      have lw : ((L / 2 ^ (i - 1) : ℕ) : ℝ) ≤ (L : ℝ) / (2 : ℝ) ^ (i - 1) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self L (2 ^ (i - 1))
      exact mul_le_mul_of_nonneg_left lw hnn
    have hsbp : ∑ i ∈ Icc 1 r, (N i - N (i - 1)) * ((L : ℝ) / (2 : ℝ) ^ (i - 1)) =
        (L : ℝ) * (N r / (2 : ℝ) ^ (r - 1) + ∑ i ∈ Icc 1 (r - 1), N i / (2 : ℝ) ^ i) := by
      have ut : ∀ n : ℕ, 1 ≤ n ->
          ∑ i ∈ Icc 1 n, (N i - N (i - 1)) * ((L : ℝ) / (2 : ℝ) ^ (i - 1)) =
          (L : ℝ) * (N n / (2 : ℝ) ^ (n - 1) + ∑ i ∈ Icc 1 (n - 1), N i / (2 : ℝ) ^ i) := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => simp [hN0]; ring
        | succ m hm ih =>
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih]
          rw [show m + 1 - 1 = m by omega]
          have wy : Icc 1 m = insert m (Icc 1 (m - 1)) := by
            ext i; simp only [mem_Icc, mem_insert]; omega
          have pd : m ∉ Icc 1 (m - 1) := by simp only [mem_Icc]; omega
          rw [wy, Finset.sum_insert pd]
          have pc : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hm]
          rw [pc]
          have h2m : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
          field_simp; ring
      exact ut r pa
    have h2 : N r / (2 : ℝ) ^ (r - 1) + ∑ i ∈ Icc 1 (r - 1), N i / (2 : ℝ) ^ i ≤
        (2 * b + 4 * K : ℝ) := by
      have us : N r / (2 : ℝ) ^ (r - 1) ≤ (2 * b + 2 * K * r : ℝ) / (2 : ℝ) ^ (r - 1) :=
        div_le_div_of_nonneg_right (aae r (mem_Icc.mpr ⟨pa, le_rfl⟩)) (by positivity)
      have ur : ∑ i ∈ Icc 1 (r - 1), N i / (2 : ℝ) ^ i ≤
          ∑ i ∈ Icc 1 (r - 1), (2 * b + 2 * K * i : ℝ) / (2 : ℝ) ^ i := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := mem_Icc.mp hi
        exact div_le_div_of_nonneg_right (aae i (mem_Icc.mpr ⟨hi'.1, by omega⟩)) (by positivity)
      have hident := fx b K r pa
      have hKnn : (0 : ℝ) ≤ (2 * K : ℝ) / (2 : ℝ) ^ (r - 1) := by positivity
      linarith
    calc ∑ i ∈ Icc 1 r, ((D ∩ P i).card : ℝ) * ((L / 2 ^ (i - 1) : ℕ) : ℝ)
        ≤ (L : ℝ) * (N r / (2 : ℝ) ^ (r - 1) + ∑ i ∈ Icc 1 (r - 1), N i / (2 : ℝ) ^ i) :=
          h1.trans_eq hsbp
      _ ≤ (L : ℝ) * (2 * b + 4 * K : ℝ) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg L)
      _ = ((2 * b + 4 * K) * L : ℝ) := by ring
  have vp : ∑ i ∈ Icc 1 r, (D ∩ P i).card * (L / 2 ^ (i - 1)) ≤ (2 * b + 4 * K) * L := by
    exact_mod_cast ts
  have acp : 2 ^ L ≤ z ^ 2 := by
    have h1 : 2 ^ (Nat.log 2 z) ≤ z := Nat.pow_log_le_self 2 (by omega)
    dsimp [L]; rw [pow_succ, sq]; nlinarith
  calc ∏ p ∈ D, p ≤ 2 ^ (∑ i ∈ Icc 1 r, (D ∩ P i).card * (L / 2 ^ (i - 1))) := qk
    _ ≤ 2 ^ ((2 * b + 4 * K) * L) := Nat.pow_le_pow_right (by norm_num) vp
    _ = (2 ^ L) ^ (2 * b + 4 * K) := by rw [Nat.mul_comm, pow_mul]
    _ ≤ (z ^ 2) ^ (2 * b + 4 * K) := Nat.pow_le_pow_left acp _
    _ = z ^ (4 * b + 8 * K) := by rw [← pow_mul]; congr 1; ring
noncomputable def kBrun0 : ℕ := ⌈2 + Real.exp 1⌉₊
noncomputable def kBrun : ℕ := kBrun0 + 1
noncomputable def aBrun : ℝ := (kBrun0 : ℝ) * (4 * CM + 1)
noncomputable def sBrun : ℕ := 16 * kBrun + 12
noncomputable def cBrun : ℝ := Real.exp (aBrun + 4 * (kBrun : ℝ) + 3) + 1
lemma cBrun_pos : 0 < cBrun := by
  unfold cBrun; positivity
lemma il : 12 ≤ sBrun := by
  unfold sBrun; omega
def sievedCount (y z : ℕ) (a : ℕ -> ℕ) : ℕ :=
  ((Icc 1 y).filter fun m => ∀ p ≤ z, p.Prime -> ¬ (m ≡ a p [MOD p])).card
noncomputable def Vprod (z : ℕ) : ℝ :=
  ∏ p ∈ (range (z + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹)
set_option maxHeartbeats 800000 in
lemma ei (upper : Bool) {z y : ℕ} {s : ℝ}
    (hz16 : 16 ≤ z) (hs : (sBrun : ℝ) ≤ s) (hzy : (z : ℝ) ^ s ≤ (y : ℝ)) (a : ℕ -> ℕ) :
    let sgn : ℝ := if upper then 1 else -1
    sgn * ((sievedCount y z a : ℝ) - (y : ℝ) * Vprod z) ≤
      cBrun * Real.exp (-s / 4) * ((y : ℝ) * Vprod z) := by
  intro sgn
  have hK0 : 2 + Real.exp 1 ≤ (kBrun0 : ℝ) := Nat.le_ceil _
  let K := kBrun
  let A := aBrun
  let lm := ⌊s⌋₊
  have ng : sBrun ≤ lm := Nat.le_floor hs
  have hsNat_le_s : (lm : ℝ) ≤ s := Nat.floor_le (by have := il; linarith [show (12 : ℝ) ≤ (sBrun : ℝ) by exact_mod_cast this])
  have hs_lt_succ : s < (lm : ℝ) + 1 := Nat.lt_floor_add_one s
  let b : ℕ := (lm - 16 * K - 4) / 8
  have hb1 : 1 ≤ b := by
    dsimp [b, K]
    exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 8)).mpr (by unfold sBrun at ng; omega)
  have acw : 8 * b + 16 * K + 4 ≤ lm := by
    have tn : b * 8 ≤ lm - 16 * K - 4 := Nat.div_mul_le_self (lm - 16 * K - 4) 8
    unfold sBrun at ng; dsimp [K] at *; omega
  have acx : lm ≤ 8 * b + 16 * K + 11 := by
    have hdm : b * 8 + (lm - 16 * K - 4) % 8 = lm - 16 * K - 4 := by
      dsimp [b]; rw [Nat.mul_comm]; exact Nat.div_add_mod _ 8
    have hlt : (lm - 16 * K - 4) % 8 < 8 := Nat.mod_lt _ (by norm_num)
    unfold sBrun at ng; dsimp [K] at *; omega
  let en := (range (z + 1)).filter Nat.Prime
  let L := Nat.log 2 z + 1
  let r := Nat.log 2 L + 1
  let cut : ℕ -> ℕ := fun i => if i = 0 then z else min z (2 ^ (L / 2 ^ i))
  let P : ℕ -> Fs ℕ := fun i => (Ioc (cut i) (cut (i - 1))).filter Nat.Prime
  let Q : ℕ -> Fs ℕ := fun i => (Ioc (cut i) z).filter Nat.Prime
  let bf : ℕ -> ℕ := fun i => b + K * i
  have pa : 1 ≤ r := by dsimp [r]; omega
  have bn : Antitone cut := by
    intro i j hij
    by_cases hi0 : i = 0
    · subst hi0; dsimp only [cut]; rw [if_pos rfl]; split_ifs
      · exact le_rfl
      · exact min_le_left z _
    · have hj0 : j ≠ 0 := by omega
      dsimp only [cut]; rw [if_neg hi0, if_neg hj0]
      apply min_le_min_left z
      exact Nat.pow_le_pow_right (by norm_num)
        (Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) hij) (Nat.two_pow_pos i))
  have sf : cut r = 1 := by
    dsimp [cut, r]
    have hlt : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) L
    rw [Nat.div_eq_of_lt hlt, pow_zero]
    exact min_eq_right (by omega)
  have mr : ∀ i j, 1 ≤ i -> 1 ≤ j -> i ≠ j -> Disjoint (P i) (P j) := by
    intro i j _ _ hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    have h1 := mem_Ioc.mp (mem_filter.mp hpi).1
    have h2 := mem_Ioc.mp (mem_filter.mp hpj).1
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : cut (j - 1) ≤ cut i := bn (by omega); omega
    · have : cut (i - 1) ≤ cut j := bn (by omega); omega
  have wt : ∀ k ≤ r, (Icc 1 k).biUnion P = Q k := by
    intro k hk
    induction k with
    | zero => simp [Q, cut]
    | succ m hm =>
      rw [cy (by omega : 1 ≤ m + 1), Finset.biUnion_insert, hm (by omega)]
      ext p
      simp only [P, Q, mem_union, mem_filter, mem_Ioc, Nat.add_sub_cancel]
      have hm1 : cut (m + 1) ≤ cut m := bn (Nat.le_succ m)
      have hm2 : cut m ≤ z := bn (Nat.zero_le m)
      constructor
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, h2.trans hm2⟩, hp⟩
        · exact ⟨⟨lt_of_le_of_lt hm1 h1, h2⟩, hp⟩
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hpm : p ≤ cut m
        · exact Or.inl ⟨⟨h1, hpm⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
  have ua : en = (Icc 1 r).biUnion P := by
    rw [wt r le_rfl]
    dsimp [en, Q]; rw [sf]
    ext p; simp only [mem_filter, mem_range, mem_Ioc]
    constructor
    · rintro ⟨hpz, hpp⟩; exact ⟨⟨hpp.one_lt, by omega⟩, hpp⟩
    · rintro ⟨⟨_, hpz⟩, hpp⟩; exact ⟨by omega, hpp⟩
  let am := en.powerset.filter (bs upper Q bf r)
  have aau :
      sgn * (sievedCount y z a : ℝ) ≤
      sgn * ∑ D ∈ am, (-1 : ℝ) ^ D.card *
        (((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ) := by
    let B : ℕ -> Fs ℕ := fun m => en.filter (fun p => m ≡ a p [MOD p])
    have zn : (sievedCount y z a : ℝ) = ∑ m ∈ Icc 1 y, (if B m = ∅ then (1 : ℝ) else 0) := by
      unfold sievedCount
      rw [Finset.sum_boole]
      congr 2; ext m
      simp only [B, en, mem_filter, Finset.eq_empty_iff_forall_notMem, mem_range]
      refine and_congr_right fun _ => ?_
      constructor
      · intro h p ⟨⟨hpz, hpp⟩, eq⟩; exact h p (by omega) hpp eq
      · intro h p hpz hpp eq; exact h p ⟨⟨by omega, hpp⟩, eq⟩
    have kv :
        ∑ D ∈ am, (-1 : ℝ) ^ D.card *
          (((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ) =
        ∑ m ∈ Icc 1 y, ∑ D ∈ am,
          if ∀ p ∈ D, m ≡ a p [MOD p] then (-1 : ℝ) ^ D.card else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_comm]
    rw [zn, kv, ← sub_nonneg, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_nonneg fun m _ => ?_
    have zi : B m ⊆ (Icc 1 r).biUnion P := by rw [← ua]; exact Finset.filter_subset _ _
    have no : am.filter (fun D => ∀ p ∈ D, m ≡ a p [MOD p]) =
        (B m).powerset.filter (bs upper (fun k => (Icc 1 k).biUnion P) bf r) := by
      ext D
      simp only [am, B, bs, mem_filter, mem_powerset]
      constructor
      · rintro ⟨⟨hDP, hDb⟩, hDm⟩
        refine ⟨fun p hp => mem_filter.mpr ⟨hDP hp, hDm p hp⟩, fun i hi => ?_⟩
        rw [wt i (mem_Icc.mp hi).2]; exact hDb i hi
      · rintro ⟨hDB, hDb⟩
        refine ⟨⟨fun p hp => (mem_filter.mp (hDB hp)).1, fun i hi => ?_⟩,
          fun p hp => (mem_filter.mp (hDB hp)).2⟩
        rw [← wt i (mem_Icc.mp hi).2]; exact hDb i hi
    rw [← Finset.sum_filter, no]
    exact ny upper P bf (by dsimp [bf]; omega)
      (fun i _ => by dsimp [bf]; rw [Nat.mul_succ]; omega) mr r (B m) zi
  have aat :
      sgn * ∑ D ∈ am, (-1 : ℝ) ^ D.card *
        (((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ) ≤
      sgn * ((y : ℝ) * ∑ D ∈ am, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹)) +
        (am.card : ℝ) := by
    have fb :
        |∑ D ∈ am, (-1 : ℝ) ^ D.card *
          ((((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ) -
            (y : ℝ) * (∏ p ∈ D, (p : ℝ)⁻¹))| ≤ (am.card : ℝ) := by
      calc |∑ D ∈ am, (-1 : ℝ) ^ D.card *
              ((((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ) -
                (y : ℝ) * (∏ p ∈ D, (p : ℝ)⁻¹))|
          ≤ ∑ D ∈ am, |(-1 : ℝ) ^ D.card *
              ((((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ) -
                (y : ℝ) * (∏ p ∈ D, (p : ℝ)⁻¹))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _D ∈ am, (1 : ℝ) := by
            refine Finset.sum_le_sum fun D hD => ?_
            have hDp : ∀ p ∈ D, p.Prime := fun p hp =>
              (mem_filter.mp (mem_powerset.mp (mem_filter.mp hD).1 hp)).2
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            exact fw hDp a y
        _ = (am.card : ℝ) := by simp
    have hrew : ∑ D ∈ am, (-1 : ℝ) ^ D.card *
          ((((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ) -
            (y : ℝ) * (∏ p ∈ D, (p : ℝ)⁻¹)) =
        (∑ D ∈ am, (-1 : ℝ) ^ D.card *
          (((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ)) -
        (y : ℝ) * ∑ D ∈ am, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew] at fb
    have nf : |sgn| = 1 := by dsimp [sgn]; cases upper <;> norm_num
    have vd : |sgn * ((∑ D ∈ am, (-1 : ℝ) ^ D.card *
          (((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ)) -
        (y : ℝ) * ∑ D ∈ am, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹))| ≤ (am.card : ℝ) := by
      rw [abs_mul, nf, one_mul]; exact fb
    have tn := (abs_le.mp vd).2
    linarith
  have mo : 0 < Vprod z := eulerProd_pos _ fun _ hp => (mem_filter.mp hp).2
  have aan :
      |Vprod z - ∑ D ∈ am, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹)| ≤
        Real.exp (A - 2 * (b : ℝ)) * Vprod z := by
    have rp : am ⊆ en.powerset := Finset.filter_subset _ _
    let Bad : ℕ -> Fs (Fs ℕ) := fun i =>
      en.powerset.filter fun D =>
        fo upper Q bf i D /\ ci upper bf i + 1 ≤ (D ∩ Q i).card
    have zj : (Icc 1 r : Set ℕ).PairwiseDisjoint Bad := by
      intro i hi j hj hij
      rw [Function.onFun, Finset.disjoint_left]
      intro D hDi hDj
      have h1 := (mem_filter.mp hDi).2
      have h2 := (mem_filter.mp hDj).2
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have := h2.1 i (mem_Ico.mpr ⟨(mem_Icc.mp hi).1, hlt⟩); omega
      · have := h1.1 j (mem_Ico.mpr ⟨(mem_Icc.mp hj).1, hgt⟩); omega
    have zk : en.powerset \ am = (Icc 1 r).biUnion Bad := by
      ext D
      simp only [Finset.mem_sdiff, mem_biUnion, am, Bad, mem_filter]
      simp only [bs, fo]
      constructor
      · rintro ⟨hDP, gx⟩
        let S := (Icc 1 r).filter fun i => ci upper bf i + 1 ≤ (D ∩ Q i).card
        have aad : S.Nonempty := by
          by_contra hnone
          rw [Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem] at hnone
          refine gx ⟨hDP, fun i hi => ?_⟩
          have hni := hnone i
          simp only [S, mem_filter, hi, true_and, not_le] at hni; omega
        let i := S.min' aad
        have abm := mem_filter.mp (Finset.min'_mem S aad)
        refine ⟨i, abm.1, hDP, fun j hj => ?_, abm.2⟩
        have hj' := mem_Ico.mp hj
        have abi : j ∉ S := fun hjS => (not_le_of_gt hj'.2) (Finset.min'_le S j hjS)
        have abk : j ∈ Icc 1 r := mem_Icc.mpr ⟨hj'.1, hj'.2.le.trans (mem_Icc.mp abm.1).2⟩
        simp only [S, mem_filter, abk, true_and, not_le] at abi; omega
      · rintro ⟨i, hi, hDP, _, hviol⟩
        refine ⟨hDP, fun h => ?_⟩
        have hle := h.2 i hi; omega
    have vs : Vprod z - ∑ D ∈ am, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹) =
        ∑ i ∈ Icc 1 r, ∑ D ∈ Bad i, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹) := by
      rw [show Vprod z = ∑ D ∈ en.powerset, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹) from
        cs en, ← Finset.sum_sdiff rp, add_sub_cancel_right,
        zk, Finset.sum_biUnion zj]
    rw [vs]
    have xq : ∀ i ∈ Icc 1 r,
        |∑ D ∈ Bad i, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹)| ≤
          Real.exp (A - 2 * (b : ℝ)) * ((1 / 2 : ℝ) ^ i) * Vprod z := by
      intro i hi
      have hi' := mem_Icc.mp hi
      let mm := (range (cut i + 1)).filter Nat.Prime
      have eg : Disjoint (Q i) mm := by
        rw [Finset.disjoint_left]
        intro p hpQ hpL
        have h1 := (mem_Ioc.mp (mem_filter.mp hpQ).1).1
        have h2 := mem_range.mp (mem_filter.mp hpL).1
        omega
      have ly : Q i ∪ mm = en := by
        ext p
        simp only [Q, mm, en, mem_union, mem_filter, mem_Ioc, mem_range]
        have hcz : cut i ≤ z := bn (Nat.zero_le i)
        constructor
        · rintro (⟨⟨_, h2⟩, hp⟩ | ⟨h1, hp⟩) <;> exact ⟨by omega, hp⟩
        · rintro ⟨h1, hp⟩
          by_cases hpc : p ≤ cut i
          · exact Or.inr ⟨by omega, hp⟩
          · exact Or.inl ⟨⟨by omega, by omega⟩, hp⟩
      let A_i := (Q i).powerset.filter fun D₁ =>
        fo upper Q bf i D₁ /\ ci upper bf i + 1 ≤ D₁.card
      have hfac : ∑ D ∈ Bad i, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹) =
          (∑ D₁ ∈ A_i, (-1 : ℝ) ^ D₁.card * (∏ p ∈ D₁, (p : ℝ)⁻¹)) * Vprod (cut i) := by
        rw [show Vprod (cut i) = ∑ D₂ ∈ mm.powerset, (-1 : ℝ) ^ D₂.card * (∏ p ∈ D₂, (p : ℝ)⁻¹) from
          cs mm, Finset.sum_mul_sum, ← Finset.sum_product']
        refine (Finset.sum_nbij (fun x : Fs ℕ × Fs ℕ => x.1 ∪ x.2) ?_ ?_ ?_ ?_).symm
        · intro x hx
          rw [mem_product] at hx
          obtain ⟨hD₁, hD₂⟩ := hx
          have hD₁p := mem_filter.mp hD₁
          have hD₁Q : x.1 ⊆ Q i := mem_powerset.mp hD₁p.1
          have hD₂L : x.2 ⊆ mm := mem_powerset.mp hD₂
          refine mem_filter.mpr ⟨mem_powerset.mpr ?_, fun j hj => ?_, ?_⟩
          · rw [← ly]; exact Finset.union_subset_union hD₁Q hD₂L
          · have hj' := mem_Ico.mp hj
            have pl : Q j ⊆ Q i := by
              intro p hp
              rw [mem_filter, mem_Ioc] at hp ⊢
              have : cut i ≤ cut j := bn hj'.2.le
              exact ⟨⟨lt_of_le_of_lt this hp.1.1, hp.1.2⟩, hp.2⟩
            have se : Disjoint x.2 (Q j) := Disjoint.mono hD₂L pl eg.symm
            rw [Finset.union_inter_distrib_right,
              Finset.disjoint_iff_inter_eq_empty.mp se, Finset.union_empty]
            exact hD₁p.2.1 j hj
          · have se : Disjoint x.2 (Q i) := Disjoint.mono_left hD₂L eg.symm
            rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hD₁Q,
              Finset.disjoint_iff_inter_eq_empty.mp se, Finset.union_empty]
            exact hD₁p.2.2
        · intro x hx y hy hxy
          rw [mem_coe, mem_product] at hx hy
          have hx1 : x.1 ⊆ Q i := mem_powerset.mp (mem_filter.mp hx.1).1
          have hx2 : x.2 ⊆ mm := mem_powerset.mp hx.2
          have hy1 : y.1 ⊆ Q i := mem_powerset.mp (mem_filter.mp hy.1).1
          have hy2 : y.2 ⊆ mm := mem_powerset.mp hy.2
          have abp : x.1 = y.1 := by
            have := congrArg (· ∩ Q i) hxy
            simpa only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hx1,
              Finset.inter_eq_left.mpr hy1,
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hx2 eg.symm),
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hy2 eg.symm),
              Finset.union_empty] using this
          have abo : x.2 = y.2 := by
            have := congrArg (· ∩ mm) hxy
            simpa only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hx2,
              Finset.inter_eq_left.mpr hy2,
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hx1 eg),
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hy1 eg),
              Finset.empty_union] using this
          exact Prod.ext abp abo
        · intro D hD
          rw [mem_coe] at hD
          have hDp := mem_filter.mp hD
          have hDP : D ⊆ en := mem_powerset.mp hDp.1
          let D₁ := D ∩ Q i
          let D₂ := D ∩ mm
          have hDeq : D₁ ∪ D₂ = D := by
            rw [← Finset.inter_union_distrib_left, ly, Finset.inter_eq_left.mpr hDP]
          have hD₁mem : D₁ ∈ A_i := by
            refine mem_filter.mpr ⟨mem_powerset.mpr Finset.inter_subset_right, fun j hj => ?_, hDp.2.2⟩
            have hj' := mem_Ico.mp hj
            have pl : Q j ⊆ Q i := by
              intro p hp
              rw [mem_filter, mem_Ioc] at hp ⊢
              have : cut i ≤ cut j := bn hj'.2.le
              exact ⟨⟨lt_of_le_of_lt this hp.1.1, hp.1.2⟩, hp.2⟩
            dsimp [D₁]; rw [Finset.inter_assoc, Finset.inter_eq_right.mpr pl]
            exact hDp.2.1 j hj
          exact ⟨(D₁, D₂), mem_coe.mpr (mem_product.mpr ⟨hD₁mem, mem_powerset.mpr Finset.inter_subset_right⟩), hDeq⟩
        · intro x hx
          rw [mem_product] at hx
          have hx1 : x.1 ⊆ Q i := mem_powerset.mp (mem_filter.mp hx.1).1
          have hx2 : x.2 ⊆ mm := mem_powerset.mp hx.2
          have je : Disjoint x.1 x.2 := Disjoint.mono hx1 hx2 eg
          rw [Finset.card_union_of_disjoint je, pow_add, Finset.prod_union je]; ring
      have tx : 0 < Vprod (cut i) := eulerProd_pos _ fun _ hp => (mem_filter.mp hp).2
      rw [hfac, abs_mul, abs_of_pos tx]
      have acm : |∑ D₁ ∈ A_i, (-1 : ℝ) ^ D₁.card * (∏ p ∈ D₁, (p : ℝ)⁻¹)| ≤
          ∑ D₁ ∈ (Q i).powerset.filter (fun D₁ => 2 * bf i ≤ D₁.card),
            (∏ p ∈ D₁, (p : ℝ)⁻¹) := by
        calc |∑ D₁ ∈ A_i, (-1 : ℝ) ^ D₁.card * (∏ p ∈ D₁, (p : ℝ)⁻¹)|
            ≤ ∑ D₁ ∈ A_i, |(-1 : ℝ) ^ D₁.card * (∏ p ∈ D₁, (p : ℝ)⁻¹)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ D₁ ∈ A_i, (∏ p ∈ D₁, (p : ℝ)⁻¹) := by
              refine Finset.sum_congr rfl fun D₁ _ => ?_
              rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                abs_of_nonneg (Finset.prod_nonneg fun _ _ => by positivity)]
          _ ≤ ∑ D₁ ∈ (Q i).powerset.filter (fun D₁ => 2 * bf i ≤ D₁.card),
                (∏ p ∈ D₁, (p : ℝ)⁻¹) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
                Finset.prod_nonneg fun _ _ => by positivity)
              intro D₁ hD₁
              have h := mem_filter.mp hD₁
              have hbf1 : 1 ≤ bf i := by dsimp [bf]; omega
              have hge : 2 * bf i ≤ ci upper bf i + 1 := by
                cases upper <;> dsimp [ci] <;> omega
              exact mem_filter.mpr ⟨h.1, hge.trans h.2.2⟩
      let S_i := ∑ q ∈ Q i, (q : ℝ)⁻¹
      have wm : Vprod (cut i) ≤ Real.exp (2 * S_i) * Vprod z := by
        have zc : Vprod z = Vprod (cut i) * ∏ q ∈ Q i, (1 - (q : ℝ)⁻¹) := by
          dsimp [Vprod]
          rw [show (range (z + 1)).filter Nat.Prime = Q i ∪ mm from ly.symm,
            Finset.prod_union eg, mul_comm]
        have sj : 0 < ∏ q ∈ Q i, (1 - (q : ℝ)⁻¹) :=
          eulerProd_pos _ fun _ hq => (mem_filter.mp hq).2
        have hQinv : (∏ q ∈ Q i, (1 - (q : ℝ)⁻¹))⁻¹ ≤ Real.exp (2 * S_i) := by
          rw [← Finset.prod_inv_distrib, Finset.mul_sum, Real.exp_sum]
          apply Finset.prod_le_prod
          · intro q hq
            have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (mem_filter.mp hq).2.two_le
            have hinv : (q : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hq2
            exact inv_nonneg.mpr (by linarith)
          · intro q hq; exact one_sub_inv_inv_le_exp_two (mem_filter.mp hq).2.two_le
        rw [zc]
        calc Vprod (cut i) = Vprod (cut i) * ((∏ q ∈ Q i, (1 - (q : ℝ)⁻¹))⁻¹ *
              (∏ q ∈ Q i, (1 - (q : ℝ)⁻¹))) := by rw [inv_mul_cancel₀ sj.ne', mul_one]
          _ ≤ Vprod (cut i) * (Real.exp (2 * S_i) * (∏ q ∈ Q i, (1 - (q : ℝ)⁻¹))) := by
              gcongr
          _ = Real.exp (2 * S_i) * (Vprod (cut i) * ∏ q ∈ Q i, (1 - (q : ℝ)⁻¹)) := by ring
      have hS_i : S_i ≤ (4 * CM + 1) + 2 * (i : ℝ) := by
        have yt : cut i = min z (2 ^ (L / 2 ^ i)) := if_neg (by omega)
        dsimp [S_i, Q]; rw [yt]; exact gn hz16 hi'.1
      have acs := ml (Q i) (2 * bf i)
      have tu : -(2 * bf i : ℕ) + Real.exp 1 * S_i + 2 * S_i ≤
          A - 2 * (b : ℝ) - 2 * (i : ℝ) := by
        have rc : 0 ≤ S_i := Finset.sum_nonneg fun _ _ => by positivity
        have h1 : (2 + Real.exp 1) * S_i ≤ (kBrun0 : ℝ) * ((4 * CM + 1) + 2 * (i : ℝ)) :=
          mul_le_mul hK0 hS_i rc (by positivity)
        have wg : ((2 * bf i : ℕ) : ℝ) = 2 * (b : ℝ) + 2 * ((kBrun0 : ℝ) + 1) * (i : ℝ) := by
          dsimp [bf, K, kBrun]; push_cast; ring
        rw [wg]
        dsimp [A, aBrun]; linarith
      have tt : Real.exp (-2 * (i : ℝ)) ≤ (1 / 2 : ℝ) ^ i := by
        have h2e : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
        have he_le : Real.exp (-2 : ℝ) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h2e
        have pc : Real.exp (-2 * (i : ℝ)) = (Real.exp (-2 : ℝ)) ^ i := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [pc]; exact pow_le_pow_left₀ (by positivity) he_le i
      calc |∑ D₁ ∈ A_i, (-1 : ℝ) ^ D₁.card * (∏ p ∈ D₁, (p : ℝ)⁻¹)| * Vprod (cut i)
          ≤ Real.exp (-(2 * bf i : ℕ) + Real.exp 1 * S_i) * (Real.exp (2 * S_i) * Vprod z) :=
            mul_le_mul (acm.trans acs) wm
              (eulerProd_pos _ fun _ hp => (mem_filter.mp hp).2).le (by positivity)
        _ = Real.exp (-(2 * bf i : ℕ) + Real.exp 1 * S_i + 2 * S_i) * Vprod z := by
            rw [← mul_assoc, ← Real.exp_add]
        _ ≤ Real.exp (A - 2 * (b : ℝ) - 2 * (i : ℝ)) * Vprod z :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr tu) mo.le
        _ = Real.exp (A - 2 * (b : ℝ)) * Real.exp (-2 * (i : ℝ)) * Vprod z := by
            rw [← Real.exp_add]; congr 2; ring
        _ ≤ Real.exp (A - 2 * (b : ℝ)) * ((1 / 2 : ℝ) ^ i) * Vprod z := by
            have h1 := mul_le_mul_of_nonneg_left tt (by positivity : 0 ≤ Real.exp (A - 2 * (b : ℝ)))
            exact mul_le_mul_of_nonneg_right h1 mo.le
    calc |∑ i ∈ Icc 1 r, ∑ D ∈ Bad i, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹)|
        ≤ ∑ i ∈ Icc 1 r, |∑ D ∈ Bad i, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Icc 1 r, Real.exp (A - 2 * (b : ℝ)) * ((1 / 2 : ℝ) ^ i) * Vprod z :=
          Finset.sum_le_sum xq
      _ = Real.exp (A - 2 * (b : ℝ)) * (∑ i ∈ Icc 1 r, (1 / 2 : ℝ) ^ i) * Vprod z := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ Real.exp (A - 2 * (b : ℝ)) * 1 * Vprod z := by
          have h1 := mul_le_mul_of_nonneg_left (jh r)
            (by positivity : 0 ≤ Real.exp (A - 2 * (b : ℝ)))
          exact mul_le_mul_of_nonneg_right h1 mo.le
      _ = Real.exp (A - 2 * (b : ℝ)) * Vprod z := by rw [mul_one]
  have pn : am.card ≤ z ^ (4 * b + 8 * K) := by
    have rp : am ⊆ en.powerset := Finset.filter_subset _ _
    have ee : Set.InjOn (fun D : Fs ℕ => ∏ p ∈ D, p) (am : Set (Fs ℕ)) :=
      (gd en fun _ hp => (mem_filter.mp hp).2).mono
        (Finset.coe_subset.mpr rp)
    have hmaps : Set.MapsTo (fun D : Fs ℕ => ∏ p ∈ D, p) (am : Set (Fs ℕ))
        (Icc 1 (z ^ (4 * b + 8 * K)) : Set ℕ) := by
      intro D hD
      rw [mem_coe] at hD ⊢
      have hDp := mem_filter.mp hD
      have me : D ⊆ en := mem_powerset.mp hDp.1
      have iz : 1 ≤ ∏ p ∈ D, p :=
        Finset.prod_pos fun p hp => (mem_filter.mp (me hp)).2.pos
      have yv : ∀ i ∈ Icc 1 r, (D ∩ Q i).card ≤ 2 * (b + K * i) := fun i hi => by
        have h1 := hDp.2 i hi
        cases upper <;> dsimp [ci, bf] at h1 ⊢ <;> omega
      exact mem_Icc.mpr ⟨iz, ps hz16 D me yv⟩
    have hle := Finset.card_le_card_of_injOn (fun D : Fs ℕ => ∏ p ∈ D, p) hmaps ee
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hle
  have sb : Real.exp (A - 2 * (b : ℝ)) ≤
      Real.exp (A + 4 * (K : ℝ) + 3) * Real.exp (-s / 4) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hs_hi_r : (lm : ℝ) ≤ 8 * (b : ℝ) + 16 * (K : ℝ) + 11 := by exact_mod_cast acx
    linarith
  have herr_crt : (am.card : ℝ) ≤ Real.exp (-s / 4) * ((y : ℝ) * Vprod z) := by
    have av : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
    have hVz_ge : (z : ℝ)⁻¹ ≤ Vprod z := mc (by omega)
    have hlogz_ge1 : (1 : ℝ) ≤ Real.log (z : ℝ) := by
      have h1 : Real.exp 1 ≤ (z : ℝ) := by
        have : (16 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz16
        linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
    have hs_pos : 0 < s := by
      have : (12 : ℝ) ≤ (sBrun : ℝ) := by exact_mod_cast il
      linarith
    have ph : Real.exp (s / 4) ≤ (z : ℝ) ^ (s / 4) := by
      rw [Real.rpow_def_of_pos av]
      apply Real.exp_le_exp.mpr
      nlinarith
    have vo : ((4 * b + 8 * K + 1 : ℕ) : ℝ) + s / 4 ≤ s := by
      have hlo_r : (8 * (b : ℝ) + 16 * (K : ℝ) + 4) ≤ (lm : ℝ) := by exact_mod_cast acw
      push_cast; linarith
    have acl : (am.card : ℝ) * (z : ℝ) * Real.exp (s / 4) ≤ (y : ℝ) := by
      have sy : (am.card : ℝ) ≤ (z : ℝ) ^ (4 * b + 8 * K) := by exact_mod_cast pn
      calc (am.card : ℝ) * (z : ℝ) * Real.exp (s / 4)
          ≤ (z : ℝ) ^ (4 * b + 8 * K) * (z : ℝ) * (z : ℝ) ^ (s / 4) := by
            have h1 := mul_le_mul_of_nonneg_right sy av.le
            exact mul_le_mul h1 ph (Real.exp_pos _).le (by positivity)
        _ = (z : ℝ) ^ ((4 * b + 8 * K + 1 : ℕ) : ℝ) * (z : ℝ) ^ (s / 4) := by
            rw [Real.rpow_natCast, pow_succ]
        _ = (z : ℝ) ^ (((4 * b + 8 * K + 1 : ℕ) : ℝ) + s / 4) := (Real.rpow_add av _ _).symm
        _ ≤ (z : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ z by omega)) vo
        _ ≤ (y : ℝ) := hzy
    have qn := mul_le_mul_of_nonneg_right acl (mul_nonneg (inv_nonneg.mpr av.le) (Real.exp_pos (-s / 4)).le)
    have hlhs : (am.card : ℝ) * (z : ℝ) * Real.exp (s / 4) * ((z : ℝ)⁻¹ * Real.exp (-s / 4)) =
        (am.card : ℝ) := by
      have h1 : Real.exp (s / 4) * Real.exp (-s / 4) = 1 := by
        rw [← Real.exp_add, show s / 4 + -s / 4 = 0 by ring, Real.exp_zero]
      have acq : (z : ℝ) ≠ 0 := av.ne'
      calc (am.card : ℝ) * (z : ℝ) * Real.exp (s / 4) * ((z : ℝ)⁻¹ * Real.exp (-s / 4))
          = (am.card : ℝ) * ((z : ℝ) * (z : ℝ)⁻¹) * (Real.exp (s / 4) * Real.exp (-s / 4)) := by ring
        _ = (am.card : ℝ) := by rw [mul_inv_cancel₀ acq, h1, mul_one, mul_one]
    rw [hlhs] at qn
    calc (am.card : ℝ) ≤ (y : ℝ) * ((z : ℝ)⁻¹ * Real.exp (-s / 4)) := qn
      _ = Real.exp (-s / 4) * ((y : ℝ) * (z : ℝ)⁻¹) := by ring
      _ ≤ Real.exp (-s / 4) * ((y : ℝ) * Vprod z) := by gcongr
  have nf : |sgn| = 1 := by dsimp [sgn]; cases upper <;> norm_num
  have zs : sgn * (∑ D ∈ am, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹) - Vprod z) ≤
      Real.exp (A + 4 * (K : ℝ) + 3) * Real.exp (-s / 4) * Vprod z := by
    have h1 : |sgn * (∑ D ∈ am, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹) - Vprod z)| ≤
        Real.exp (A - 2 * (b : ℝ)) * Vprod z := by
      rw [abs_mul, nf, one_mul, abs_sub_comm]; exact aan
    exact (abs_le.mp h1).2.trans (mul_le_mul_of_nonneg_right sb mo.le)
  have hmain_y := mul_le_mul_of_nonneg_left zs (Nat.cast_nonneg y)
  have hcomb : sgn * ((sievedCount y z a : ℝ) - (y : ℝ) * Vprod z) ≤
      (y : ℝ) * (Real.exp (A + 4 * (K : ℝ) + 3) * Real.exp (-s / 4) * Vprod z) +
        (am.card : ℝ) := by
    have h12 := aau.trans aat
    linarith
  have hcb_eq : cBrun * Real.exp (-s / 4) * ((y : ℝ) * Vprod z) =
      (y : ℝ) * (Real.exp (A + 4 * (K : ℝ) + 3) * Real.exp (-s / 4) * Vprod z) +
        Real.exp (-s / 4) * ((y : ℝ) * Vprod z) := by
    dsimp [cBrun, A, K]; ring
  linarith
lemma brun_sieve_two_sided {z y : ℕ} {s : ℝ} (hz : 16 ≤ z) (hs : (sBrun : ℝ) ≤ s)
    (hzy : (z : ℝ) ^ s ≤ (y : ℝ)) (a : ℕ -> ℕ) :
    |(sievedCount y z a : ℝ) - (y : ℝ) * Vprod z| ≤
      cBrun * Real.exp (-s / 4) * ((y : ℝ) * Vprod z) := by
  rw [abs_le]
  have hup := ei true hz hs hzy a
  have hlo := ei false hz hs hzy a
  simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul] at hup hlo
  constructor <;> linarith
end Erdos687H3P1.BrunSieve
section kitPNT
open Complex MeasureTheory Filter Topology Set Asymptotics
open scoped Interval
namespace OMAPNT
noncomputable def RI (f : ℂ -> ℂ) (x0 x1 y0 y1 : ℝ) : ℂ :=
  (∫ x : ℝ in x0..x1, f (x + y0 * I)) - (∫ x : ℝ in x0..x1, f (x + y1 * I)) +
    I * (∫ y : ℝ in y0..y1, f (x1 + y * I)) - I * (∫ y : ℝ in y0..y1, f (x0 + y * I))
theorem cp {f : ℂ -> ℂ} {x0 x1 y0 y1 : ℝ}
    (H : DifferentiableOn ℂ f ([[x0, x1]] ×ℂ [[y0, y1]])) : RI f x0 x1 y0 y1 = 0 := by
  have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (x0 + y0 * I)
    (x1 + y1 * I) (by simpa using H)
  simpa [RI, smul_eq_mul] using this
theorem aj {a b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ in (-a)..a, b / (x ^ 2 + b ^ 2) = 2 * Real.arctan (a / b) := by
  have hd : ∀ x ∈ [[-a, a]], HasDerivAt (fun x => Real.arctan (x / b)) (b / (x ^ 2 + b ^ 2)) x := by
    intro x _
    have h1 := (Real.hasDerivAt_arctan (x / b)).comp x ((hasDerivAt_id x).div_const b)
    have hb' : b ≠ 0 := hb.ne'
    have h2 : (1 / (1 + (x / b) ^ 2) * (1 / b)) = b / (x ^ 2 + b ^ 2) := by
      field_simp; ring
    rw [h2] at h1; exact h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp [neg_div, Real.arctan_neg]; ring
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x _; positivity
theorem br (x b : ℝ) (hb : 0 < b) :
    ((x : ℂ) + (-b : ℝ) * I)⁻¹ - ((x : ℂ) + b * I)⁻¹ = 2 * I * ((b / (x ^ 2 + b ^ 2) : ℝ) : ℂ) := by
  have h1 : ((x : ℂ) + (-b : ℝ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h2 : ((x : ℂ) + b * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h3 : ((x : ℂ) ^ 2 + (b : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < x ^ 2 + b ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hp : ((x : ℂ) + (-b : ℝ) * I) * ((x : ℂ) + b * I) = (x : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [inv_sub_inv h1 h2, hp, div_eq_iff h3]
  push_cast
  field_simp
  ring
theorem bv (y a : ℝ) (ha : 0 < a) :
    I * ((a : ℂ) + y * I)⁻¹ - I * (((-a : ℝ) : ℂ) + y * I)⁻¹ =
      2 * I * ((a / (y ^ 2 + a ^ 2) : ℝ) : ℂ) := by
  have h1 : ((a : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h2 : (((-a : ℝ) : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h3 : ((y : ℂ) ^ 2 + (a : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < y ^ 2 + a ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hp : ((a : ℂ) + y * I) * (((-a : ℝ) : ℂ) + y * I) = -((y : ℂ) ^ 2 + (a : ℂ) ^ 2) := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [← mul_sub, inv_sub_inv h1 h2, hp]
  push_cast
  field_simp
  ring
theorem ai {c : ℝ} (hc : c ≠ 0) (x0 x1 : ℝ) :
    IntervalIntegrable (fun x : ℝ => ((x : ℂ) + c * I)⁻¹) volume x0 x1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.im h; simp at this; exact hc this)
theorem ca {c : ℝ} (hc : c ≠ 0) (y0 y1 : ℝ) :
    IntervalIntegrable (fun y : ℝ => ((c : ℂ) + y * I)⁻¹) volume y0 y1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.re h; simp at this; exact hc this)
theorem fg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    RI (fun z => z⁻¹) (-a) a (-b) b = 2 * Real.pi * I := by
  unfold RI
  have e1 : (∫ x : ℝ in (-a)..a, ((x : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹) -
      (∫ x : ℝ in (-a)..a, ((x : ℂ) + (b : ℂ) * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (a / b)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_sub (ai (by linarith) _ _)
      (ai hb.ne' _ _)]
    simp_rw [br _ _ hb]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      aj hb]
  have e2 : I * (∫ y : ℝ in (-b)..b, ((a : ℂ) + y * I)⁻¹) -
      I * (∫ y : ℝ in (-b)..b, (((-a : ℝ) : ℂ) + y * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (b / a)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((ca ha.ne' _ _).const_mul _)
        ((ca (by linarith) _ _).const_mul _)]
    simp_rw [bv _ _ ha]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      aj ha]
  have da : ∀ p q r t : ℂ, p - q + r - t = (p - q) + (r - t) := fun _ _ _ _ => by ring
  rw [da, e1, e2]
  have hab : b / a = (a / b)⁻¹ := by rw [inv_div]
  rw [hab, Real.arctan_inv_of_pos (div_pos ha hb)]
  push_cast
  ring
def ff (f : ℂ -> ℂ) (x0 x1 y0 y1 : ℝ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 x1 /\
  IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 x1 /\
  IntervalIntegrable (fun y : ℝ => f (x1 + y * I)) volume y0 y1 /\
  IntervalIntegrable (fun y : ℝ => f (x0 + y * I)) volume y0 y1
theorem az {f : ℂ -> ℂ} {x0 x1 y0 y1 : ℝ}
    (hf : ContinuousOn f ([[x0, x1]] ×ℂ [[y0, y1]] \ {0}))
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) : ff f x0 x1 y0 y1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply ContinuousOn.intervalIntegrable <;>
    refine hf.comp (Continuous.continuousOn (by fun_prop)) ?_ <;> intro t ht <;>
    simp only [Set.mem_sdiff, mem_reProdIm, mem_singleton_iff] <;>
    refine ⟨⟨by simp [ht], by simp [ht]⟩, fun h => ?_⟩ <;>
    first
    | (have := congrArg Complex.im h; simp at this; tauto)
    | (have := congrArg Complex.re h; simp at this; tauto)
theorem ob {f g : ℂ -> ℂ} {x0 x1 y0 y1 : ℝ} (hf : ff f x0 x1 y0 y1)
    (hg : ff g x0 x1 y0 y1) :
    RI (fun z => f z + g z) x0 x1 y0 y1 = RI f x0 x1 y0 y1 + RI g x0 x1 y0 y1 := by
  unfold RI
  rw [intervalIntegral.integral_add hf.1 hg.1, intervalIntegral.integral_add hf.2.1 hg.2.1,
    intervalIntegral.integral_add hf.2.2.1 hg.2.2.1, intervalIntegral.integral_add hf.2.2.2 hg.2.2.2]
  ring
theorem di (k : ℂ) (f : ℂ -> ℂ) (x0 x1 y0 y1 : ℝ) :
    RI (fun z => k * f z) x0 x1 y0 y1 = k * RI f x0 x1 y0 y1 := by
  unfold RI
  simp only [intervalIntegral.integral_const_mul]
  ring
theorem jp {f g : ℂ -> ℂ} {x0 x1 y0 y1 : ℝ} (h : ∀ z, z ≠ 0 -> f z = g z)
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) :
    RI f x0 x1 y0 y1 = RI g x0 x1 y0 y1 := by
  unfold RI
  have e1 : ∀ c : ℝ, c ≠ 0 -> ∀ x : ℝ, f (x + c * I) = g (x + c * I) := fun c hc x =>
    h _ (fun h' => by have := congrArg Complex.im h'; simp at this; exact hc this)
  have e2 : ∀ c : ℝ, c ≠ 0 -> ∀ y : ℝ, f (c + y * I) = g (c + y * I) := fun c hc y =>
    h _ (fun h' => by have := congrArg Complex.re h'; simp at this; exact hc this)
  simp only [e1 _ hy0, e1 _ hy1, e2 _ hx0, e2 _ hx1]
theorem jo {f : ℂ -> ℂ} {x0 m x1 y0 y1 : ℝ}
    (h1 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 m)
    (h2 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume m x1)
    (h3 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 m)
    (h4 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume m x1) :
    RI f x0 x1 y0 y1 = RI f x0 m y0 y1 + RI f m x1 y0 y1 := by
  unfold RI
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    ← intervalIntegral.integral_add_adjacent_intervals h3 h4]
  ring
theorem oa {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c) :
    RI (fun z => z⁻¹) (-a) c (-b) b = 2 * Real.pi * I := by
  rw [jo (m := a) (ai (by simp; linarith) _ _) (ai (by simp; linarith) _ _)
    (ai hb.ne' _ _) (ai hb.ne' _ _), fg ha hb, cp, add_zero]
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  apply differentiableAt_inv
  intro h
  rw [mem_reProdIm, h] at hz
  simp [uIcc_of_le hac] at hz
  linarith [hz.1]
theorem fq {H : ℂ -> ℂ} {V : Set ℂ} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c)
    (hV : IsOpen V) (hR : [[-a, c]] ×ℂ [[-b, b]] ⊆ V) (hH : DifferentiableOn ℂ H V) :
    RI (fun z => H z / z) (-a) c (-b) b = 2 * Real.pi * I * H 0 := by
  have h0 : (0 : ℂ) ∈ V := hR (by
    simp only [mem_reProdIm, zero_re, zero_im]
    exact ⟨mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩),
      mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)⟩)
  have hg : DifferentiableOn ℂ (dslope H 0) V :=
    (differentiableOn_dslope (hV.mem_nhds h0)).mpr hH
  have hx0 : (-a) ≠ 0 := by linarith
  have hx1 : c ≠ 0 := by linarith
  have hy0 : (-b) ≠ 0 := by linarith
  have hy1 : b ≠ 0 := by linarith
  have np : RI (fun z => H z / z) (-a) c (-b) b =
      RI (fun z => dslope H 0 z + H 0 * z⁻¹) (-a) c (-b) b := by
    apply jp _ hx0 hx1 hy0 hy1
    intro z hz
    rw [dslope_of_ne _ hz, slope_def_field]
    field_simp
    ring
  have hgc : ContinuousOn (dslope H 0) ([[-a, c]] ×ℂ [[-b, b]] \ {0}) :=
    hg.continuousOn.mono (sdiff_subset.trans hR)
  have hic : ContinuousOn (fun z : ℂ => H 0 * z⁻¹) ([[-a, c]] ×ℂ [[-b, b]] \ {0}) := by
    apply ContinuousOn.mul continuousOn_const
    exact continuousOn_inv₀.mono (fun z hz => hz.2)
  rw [np, ob (az hgc hx0 hx1 hy0 hy1) (az hic hx0 hx1 hy0 hy1),
    di, oa ha hb hac, cp (hg.mono hR)]
  ring
noncomputable def GX (a : ℝ -> ℝ) (X : ℝ) (z : ℂ) : ℂ :=
  ∫ x in (1 : ℝ)..X, (a x : ℂ) * (x : ℂ) ^ (-z - 1)
noncomputable def Gint (a : ℝ -> ℝ) (z : ℂ) : ℂ :=
  ∫ x in Ioi (1 : ℝ), (a x : ℂ) * (x : ℂ) ^ (-z - 1)
section analytic
variable {a : ℝ -> ℝ} {B : ℝ}
theorem ak (hbd : ∀ x, 1 ≤ x -> |a x| ≤ B) (z : ℂ) {x : ℝ} (hx : 1 ≤ x) :
    ‖(a x : ℂ) * (x : ℂ) ^ (-z - 1)‖ ≤ B * x ^ (-z.re - 1) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos (by linarith)]
  simp only [sub_re, neg_re, one_re]
  exact mul_le_mul_of_nonneg_right (hbd x hx) (Real.rpow_nonneg (by linarith) _)
theorem cn (hmeas : Measurable a) (z : ℂ) (μ : Measure ℝ) :
    AEStronglyMeasurable (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) μ := by
  apply Measurable.aestronglyMeasurable
  exact (Complex.measurable_ofReal.comp hmeas).mul (Complex.measurable_ofReal.pow_const _)
theorem ac (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x -> |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {c : ℝ} (hc : 1 ≤ c) :
    IntegrableOn (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) (Ioi c) := by
  refine Integrable.mono'
    ((integrableOn_Ioi_rpow_of_lt (by linarith : -z.re - 1 < -1) (by linarith)).const_mul B)
    (cn hmeas z _) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  exact ak hbd z (le_trans hc (le_of_lt hx))
theorem kq (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x -> |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    Gint a z - GX a X z = ∫ x in Ioi X, (a x : ℂ) * (x : ℂ) ^ (-z - 1) := by
  unfold Gint GX
  rw [intervalIntegral.integral_of_le hX, ← Ioc_union_Ioi_eq_Ioi hX,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((ac hmeas hbd hz le_rfl).mono_set Ioc_subset_Ioi_self)
      (ac hmeas hbd hz hX)]
  ring
theorem es (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x -> |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ ≤ B * (X ^ (-z.re) / z.re) := by
  rw [kq hmeas hbd hz hX]
  have vh := (integrableOn_Ioi_rpow_of_lt (by linarith : -z.re - 1 < -1)
    (by linarith : (0 : ℝ) < X)).const_mul B
  calc _ ≤ ∫ x in Ioi X, B * x ^ (-z.re - 1) := by
        refine norm_integral_le_of_norm_le vh ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
        exact ak hbd z (le_trans hX (le_of_lt hx))
    _ = B * (X ^ (-z.re) / z.re) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (by linarith)]
        congr 1
        rw [show -z.re - 1 + 1 = -z.re by ring, neg_div, div_neg, neg_neg]
theorem fa (hbd : ∀ x, 1 ≤ x -> |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ ≤ B * (X ^ (-z.re) / (-z.re)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have h0 : (0 : ℝ) ∉ [[1, X]] := by
    rw [uIcc_of_le hX]; intro h; linarith [h.1]
  unfold GX
  calc _ ≤ ∫ x in (1 : ℝ)..X, B * x ^ (-z.re - 1) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hX
          (Eventually.of_forall fun x hx => ak hbd z (le_of_lt hx.1)) ?_
        exact (intervalIntegral.intervalIntegrable_rpow (Or.inr h0)).const_mul B
    _ = B * ((X ^ (-z.re) - 1) / (-z.re)) := by
        rw [intervalIntegral.integral_const_mul,
          integral_rpow (Or.inr ⟨by intro h; linarith, h0⟩)]
        congr 1
        rw [show -z.re - 1 + 1 = -z.re by ring, Real.one_rpow]
    _ ≤ B * (X ^ (-z.re) / (-z.re)) := by
        apply mul_le_mul_of_nonneg_left _ hB
        apply div_le_div_of_nonneg_right _ (by linarith)
        linarith
theorem ax {X σ : ℝ} (hX : 0 < X) :
    X ^ (-σ) * Real.exp (σ * Real.log X) = 1 := by
  rw [Real.rpow_def_of_pos hX, ← Real.exp_add]
  simp only [mul_neg, Real.exp_eq_one_iff]
  ring
theorem bc (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x -> |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / z.re := by
  have h := mul_le_mul_of_nonneg_right (es hmeas hbd hz hX)
    (Real.exp_pos (z.re * Real.log X)).le
  calc _ ≤ _ := h
    _ = B / z.re * (X ^ (-z.re) * Real.exp (z.re * Real.log X)) := by ring
    _ = B / z.re := by rw [ax (by linarith), mul_one]
theorem be (hbd : ∀ x, 1 ≤ x -> |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / (-z.re) := by
  have h := mul_le_mul_of_nonneg_right (fa hbd hz hX)
    (Real.exp_pos (z.re * Real.log X)).le
  calc _ ≤ _ := h
    _ = B / (-z.re) * (X ^ (-z.re) * Real.exp (z.re * Real.log X)) := by ring
    _ = B / (-z.re) := by rw [ax (by linarith), mul_one]
theorem aw (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x -> |a x| ≤ B)
    {X : ℝ} (hX : 1 ≤ X) : Differentiable ℂ (GX a X) := by
  set f : ℝ -> ℂ := (Ioc 1 X).indicator (fun t => (a t : ℂ)) with hf
  have hfe : ∀ z, GX a X z = mellin f (-z) := by
    intro z
    unfold GX mellin
    rw [intervalIntegral.integral_of_le hX]
    have : ∀ t : ℝ, (t : ℂ) ^ (-z - 1) • f t =
        (Ioc 1 X).indicator (fun t => (a t : ℂ) * (t : ℂ) ^ (-z - 1)) t := by
      intro t; by_cases ht : t ∈ Ioc 1 X <;> simp [f, ht, mul_comm]
    simp_rw [this]
    rw [setIntegral_indicator measurableSet_Ioc]
    have cz : Ioi (0 : ℝ) ∩ Ioc 1 X = Ioc 1 X := inter_eq_right.mpr
      (fun t (ht : t ∈ Ioc 1 X) => show t ∈ Ioi (0 : ℝ) from by simp only [mem_Ioi]; linarith [ht.1])
    rw [cz]
  have vn : GX a X = fun z => mellin f (-z) := funext hfe
  rw [vn]
  intro z
  have hm : DifferentiableAt ℂ (mellin f) (-z) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := -z.re + 1) (b := -z.re - 1) ?_ ?_ ?_ ?_ ?_
    · refine LocallyIntegrable.locallyIntegrableOn (Integrable.locallyIntegrable ?_) _
      rw [hf, integrable_indicator_iff measurableSet_Ioc]
      refine Measure.integrableOn_of_bounded (M := B) (by simp [Real.volume_Ioc])
        (Complex.measurable_ofReal.comp hmeas).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_)
      simpa using hbd x (le_of_lt hx.1)
    · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_gt_atTop X] with t ht
      simp [f, ht.not_ge]
    · simp
    · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      have : t ∉ Ioc 1 X := fun h => by linarith [h.1, ht.2]
      simp [f, this]
    · simp
  exact hm.comp z differentiableAt_id.neg
end analytic
noncomputable def KN (L R : ℝ) (z : ℂ) : ℂ := Complex.exp (z * L) * (1 + z ^ 2 / (R : ℂ) ^ 2)
theorem fs (L R : ℝ) : KN L R 0 = 1 := by simp [KN]
theorem ad (L R : ℝ) : Differentiable ℂ (KN L R) := by
  unfold KN; fun_prop
theorem ku (P z : ℂ) (L R : ℝ) :
    ‖P * KN L R z / z‖ = ‖P‖ * Real.exp (z.re * L) * ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ / ‖z‖ := by
  unfold KN
  rw [norm_div, norm_mul, norm_mul, Complex.norm_exp]
  simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  ring
theorem bk {P z : ℂ} {L R c d e : ℝ} (hP : ‖P‖ * Real.exp (z.re * L) ≤ c)
    (hq : ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ d) (hz : e ≤ ‖z‖) (he : 0 < e) (hd : 0 ≤ d) :
    ‖P * KN L R z / z‖ ≤ c * d / e := by
  rw [ku]
  have h1 : 0 ≤ ‖P‖ * Real.exp (z.re * L) := by positivity
  have hc : 0 ≤ c := le_trans h1 hP
  apply div_le_div₀ (mul_nonneg hc hd) (mul_le_mul hP hq (norm_nonneg _) hc) he hz
theorem fk {z : ℂ} {R : ℝ} (hR : 0 < R) (hy : |z.im| = R) (hx : |z.re| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 * |z.re| / R := by
  set x := z.re
  set y := z.im
  have hz : z = x + y * I := (re_add_im z).symm
  have hy2 : (y : ℂ) ^ 2 = (R : ℂ) ^ 2 := by
    have : y ^ 2 = R ^ 2 := by rw [← sq_abs y, hy]
    exact_mod_cast this
  have hR2 : (R : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (pow_pos hR 2).ne'
  have e : 1 + z ^ 2 / (R : ℂ) ^ 2 = ((x : ℂ) ^ 2 + 2 * x * y * I) / (R : ℂ) ^ 2 := by
    rw [eq_div_iff hR2, add_mul, div_mul_cancel₀ _ hR2, hz]
    linear_combination (-1 : ℂ) * hy2 + (y : ℂ) ^ 2 * I_sq
  rw [e, norm_div]
  have hn : ‖(x : ℂ) ^ 2 + 2 * x * y * I‖ ≤ |x| ^ 2 + 2 * |x| * |y| := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    simp [Complex.norm_real]
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
    div_le_div_iff₀ (by positivity) hR]
  have hx0 := abs_nonneg x
  rw [hy] at hn
  nlinarith [mul_le_mul_of_nonneg_left hx hx0]
theorem iw {z : ℂ} {R : ℝ} (hR : 0 < R) (hx : |z.re| ≤ R) (hy : |z.im| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 5 := by
  have hzn : ‖z‖ ≤ 2 * R := by
    calc ‖z‖ = ‖(z.re : ℂ) + z.im * I‖ := by rw [re_add_im]
      _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * I‖ := norm_add_le _ _
      _ = |z.re| + |z.im| := by simp [Complex.norm_real]
      _ ≤ 2 * R := by linarith
  calc ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ 2 / (R : ℂ) ^ 2‖ := norm_add_le _ _
    _ = 1 + ‖z‖ ^ 2 / R ^ 2 := by
        rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
          norm_one]
    _ ≤ 1 + (2 * R) ^ 2 / R ^ 2 := by
        gcongr
    _ = 5 := by field_simp; ring
theorem co {x L : ℝ} (hx : x ≤ 0) (hL : 0 < L) :
    |x| * Real.exp (x * L) ≤ 1 / L := by
  rw [abs_of_nonpos hx, le_div_iff₀ hL]
  have h1 := Real.add_one_le_exp (-(x * L))
  have h2 : Real.exp (-(x * L)) * Real.exp (x * L) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (x * L)
  nlinarith
theorem eb {F : ℂ -> ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ x ∈ [[p, q]], (x : ℂ) + c * I ∈ S) :
    IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume p q :=
  (hF.comp (Continuous.continuousOn (by fun_prop)) h).intervalIntegrable
theorem qb {F : ℂ -> ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ y ∈ [[p, q]], (c : ℂ) + y * I ∈ S) :
    IntervalIntegrable (fun y : ℝ => F (c + y * I)) volume p q :=
  (hF.comp (Continuous.continuousOn (by fun_prop)) h).intervalIntegrable
theorem dz {x c x0 x1 y0 y1 : ℝ} (hx : x ∈ [[x0, x1]]) (hc : c ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (x : ℂ) + c * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0} := by
  refine ⟨by simp [mem_reProdIm, hx, hc], fun h => ?_⟩
  have := congrArg Complex.im (mem_singleton_iff.mp h); simp at this; exact hc0 this
theorem pz {c y x0 x1 y0 y1 : ℝ} (hc : c ∈ [[x0, x1]]) (hy : y ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (c : ℂ) + y * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0} := by
  refine ⟨by simp [mem_reProdIm, hy, hc], fun h => ?_⟩
  have := congrArg Complex.re (mem_singleton_iff.mp h); simp at this; exact hc0 this
theorem ao {x a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hca : c ≤ a) (hbd : b ≤ d)
    (hx : x ∈ [[a, b]]) : x ∈ [[c, d]] := by
  rw [uIcc_of_le hab] at hx; rw [uIcc_of_le hcd]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
theorem nb {F : ℝ -> ℂ} {C a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Ioc a b, ‖F x‖ ≤ C) :
    ‖∫ x in a..b, F x‖ ≤ C * (b - a) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (f := F) (C := C)
    (fun x hx => h x (by rwa [uIoc_of_le hab] at hx))
  rwa [abs_of_nonneg (by linarith)] at this
theorem py (a1 a2 a3 f1 f2 f3 h1 h2 h3 : ℂ) :
    ‖(a1 - a2 + I * a3) + (f1 - f2 - I * f3) - (h1 - h2 - I * h3)‖ ≤
      ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖f1‖ + ‖f2‖ + ‖f3‖ + ‖h1‖ + ‖h2‖ + ‖h3‖ := by
  have hI : ∀ w : ℂ, ‖I * w‖ = ‖w‖ := fun w => by rw [norm_mul, Complex.norm_I, one_mul]
  have e1 := norm_sub_le ((a1 - a2 + I * a3) + (f1 - f2 - I * f3)) (h1 - h2 - I * h3)
  have e2 := norm_add_le (a1 - a2 + I * a3) (f1 - f2 - I * f3)
  have e3 := norm_add_le (a1 - a2) (I * a3)
  have e4 := norm_sub_le a1 a2
  have e5 := norm_sub_le (f1 - f2) (I * f3)
  have e6 := norm_sub_le f1 f2
  have e7 := norm_sub_le (h1 - h2) (I * h3)
  have e8 := norm_sub_le h1 h2
  rw [hI] at e3 e5 e7
  linarith
section core
variable {a : ℝ -> ℝ} {B : ℝ}
theorem dy (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x -> |a x| ≤ B)
    {G : ℂ -> ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re -> z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re -> G z = Gint a z)
    {R : ℝ} (hR : 0 < R) :
    ∃ C δ : ℝ, 0 < δ /\ ∀ X : ℝ, 1 < X ->
      2 * Real.pi * ‖G 0 - GX a X 0‖ ≤
        32 * B / R + C / Real.log X + C * Real.exp (-(δ * Real.log X)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have hK0 : IsCompact ([[0, R]] ×ℂ [[-R, R]]) := isCompact_uIcc.reProdIm isCompact_uIcc
  have rg : [[0, R]] ×ℂ [[-R, R]] ⊆ U := fun z hz => hHP z (by
    rw [mem_reProdIm, uIcc_of_le hR.le] at hz; exact hz.1.1)
  obtain ⟨δ0, hδ0, hthick⟩ := hK0.exists_cthickening_subset_open hU rg
  set δ := min δ0 R with hδdef
  have hδ : 0 < δ := lt_min hδ0 hR
  have hδR : δ ≤ R := min_le_right _ _
  have hδδ0 : δ ≤ δ0 := min_le_left _ _
  have hDU : [[-δ, R]] ×ℂ [[-R, R]] ⊆ U := by
    intro z hz
    rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)] at hz
    by_cases h0 : 0 ≤ z.re
    · exact rg (by
        rw [mem_reProdIm, uIcc_of_le hR.le, uIcc_of_le (by linarith)]
        exact ⟨⟨h0, hz.1.2⟩, hz.2⟩)
    · apply hthick
      refine Metric.mem_cthickening_of_dist_le z ((z.im : ℂ) * I) δ0 _ ?_ ?_
      · rw [mem_reProdIm, uIcc_of_le hR.le, uIcc_of_le (by linarith)]
        simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          mul_im, add_zero]
        exact ⟨⟨le_rfl, hR.le⟩, hz.2⟩
      · rw [Complex.dist_eq]
        have : z - (z.im : ℂ) * I = (z.re : ℂ) := by
          apply Complex.ext <;> simp
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
        linarith [hz.1.1]
  have hDc : IsCompact ([[-δ, R]] ×ℂ [[-R, R]]) := isCompact_uIcc.reProdIm isCompact_uIcc
  obtain ⟨M0, hM0⟩ := hDc.exists_bound_of_continuousOn (hG.continuousOn.mono hDU)
  set M := max M0 0
  have hM : 0 ≤ M := le_max_right _ _
  have hGM : ∀ z ∈ [[-δ, R]] ×ℂ [[-R, R]], ‖G z‖ ≤ M :=
    fun z hz => (hM0 z hz).trans (le_max_left _ _)
  refine ⟨6 * M * δ / R ^ 2 + 10 * M * R / δ, δ, hδ, fun X hX => ?_⟩
  set L := Real.log X with hLdef
  have hL : 0 < L := Real.log_pos hX
  have hX1 : 1 ≤ X := hX.le
  set f : ℂ -> ℂ := fun z => G z * KN L R z / z with hfdef
  set g : ℂ -> ℂ := fun z => GX a X z * KN L R z / z with hgdef
  have hP1 : RI f (-δ) R (-R) R = 2 * Real.pi * I * G 0 := by
    have := fq (H := fun z => G z * KN L R z) hδ hR hδR hU hDU
      (hG.mul (ad L R).differentiableOn)
    rw [fs, mul_one] at this
    exact this
  have hP2 : RI g (-R) R (-R) R = 2 * Real.pi * I * GX a X 0 := by
    have := fq (H := fun z => GX a X z * KN L R z) hR hR le_rfl isOpen_univ (subset_univ _)
      ((aw hmeas hbd hX1).mul (ad L R)).differentiableOn
    rw [fs, mul_one] at this
    exact this
  have hfc : ContinuousOn f ([[-δ, R]] ×ℂ [[-R, R]] \ {0}) := by
    apply ContinuousOn.div ((hG.continuousOn.mono (sdiff_subset.trans hDU)).mul
      (ad L R).continuous.continuousOn) continuousOn_id
    intro z hz; exact hz.2
  have hgc : ContinuousOn g ([[-R, R]] ×ℂ [[-R, R]] \ {0}) := by
    apply ContinuousOn.div ((aw hmeas hbd hX1).continuous.continuousOn.mul
      (ad L R).continuous.continuousOn) continuousOn_id
    intro z hz; exact hz.2
  have hR0 : R ≠ 0 := hR.ne'
  have ky : (-R) ≠ 0 := by linarith
  have kx : (-R) ∈ [[-R, R]] := left_mem_uIcc
  have hRm : R ∈ [[-R, R]] := right_mem_uIcc
  have wr : R ∈ [[-δ, R]] := right_mem_uIcc
  have hRδ : -R ≤ -δ := by linarith
  have fb1 : IntervalIntegrable (fun x : ℝ => f (x + ((-R : ℝ) : ℂ) * I)) volume (-δ) 0 :=
    eb hfc (fun x hx => dz (ao (by linarith) (by linarith) le_rfl hR.le hx) kx ky)
  have fb2 : IntervalIntegrable (fun x : ℝ => f (x + ((-R : ℝ) : ℂ) * I)) volume 0 R :=
    eb hfc (fun x hx => dz (ao hR.le (by linarith) (by linarith) le_rfl hx) kx ky)
  have ft1 : IntervalIntegrable (fun x : ℝ => f (x + (R : ℂ) * I)) volume (-δ) 0 :=
    eb hfc (fun x hx => dz (ao (by linarith) (by linarith) le_rfl hR.le hx) hRm hR0)
  have ft2 : IntervalIntegrable (fun x : ℝ => f (x + (R : ℂ) * I)) volume 0 R :=
    eb hfc (fun x hx => dz (ao hR.le (by linarith) (by linarith) le_rfl hx) hRm hR0)
  have gb1 : IntervalIntegrable (fun x : ℝ => g (x + ((-R : ℝ) : ℂ) * I)) volume (-R) 0 :=
    eb hgc (fun x hx => dz (ao (by linarith) (by linarith) le_rfl hR.le hx) kx ky)
  have gb2 : IntervalIntegrable (fun x : ℝ => g (x + ((-R : ℝ) : ℂ) * I)) volume 0 R :=
    eb hgc (fun x hx => dz (ao hR.le (by linarith) (by linarith) le_rfl hx) kx ky)
  have gt1 : IntervalIntegrable (fun x : ℝ => g (x + (R : ℂ) * I)) volume (-R) 0 :=
    eb hgc (fun x hx => dz (ao (by linarith) (by linarith) le_rfl hR.le hx) hRm hR0)
  have gt2 : IntervalIntegrable (fun x : ℝ => g (x + (R : ℂ) * I)) volume 0 R :=
    eb hgc (fun x hx => dz (ao hR.le (by linarith) (by linarith) le_rfl hx) hRm hR0)
  have fr : IntervalIntegrable (fun y : ℝ => f ((R : ℂ) + y * I)) volume (-R) R :=
    qb hfc (fun y hy => pz wr hy hR0)
  have gr : IntervalIntegrable (fun y : ℝ => g ((R : ℂ) + y * I)) volume (-R) R :=
    qb hgc (fun y hy => pz hRm hy hR0)
  unfold RI at hP1 hP2
  rw [← intervalIntegral.integral_add_adjacent_intervals fb1 fb2,
    ← intervalIntegral.integral_add_adjacent_intervals ft1 ft2] at hP1
  rw [← intervalIntegral.integral_add_adjacent_intervals gb1 gb2,
    ← intervalIntegral.integral_add_adjacent_intervals gt1 gt2] at hP2
  have hA1 := intervalIntegral.integral_sub fb2 gb2
  have hA2 := intervalIntegral.integral_sub ft2 gt2
  have hA3 := intervalIntegral.integral_sub fr gr
  have key : 2 * Real.pi * I * (G 0 - GX a X 0) =
      ((∫ x in (0 : ℝ)..R, (f (x + ((-R : ℝ) : ℂ) * I) - g (x + ((-R : ℝ) : ℂ) * I))) -
        (∫ x in (0 : ℝ)..R, (f (x + (R : ℂ) * I) - g (x + (R : ℂ) * I))) +
        I * (∫ y in (-R)..R, (f ((R : ℂ) + y * I) - g ((R : ℂ) + y * I)))) +
      ((∫ x in (-δ)..0, f (x + ((-R : ℝ) : ℂ) * I)) - (∫ x in (-δ)..0, f (x + (R : ℂ) * I)) -
        I * (∫ y in (-R)..R, f (((-δ : ℝ) : ℂ) + y * I))) -
      ((∫ x in (-R)..0, g (x + ((-R : ℝ) : ℂ) * I)) - (∫ x in (-R)..0, g (x + (R : ℂ) * I)) -
        I * (∫ y in (-R)..R, g (((-R : ℝ) : ℂ) + y * I))) := by
    rw [mul_sub, ← hP1, ← hP2, hA1, hA2, hA3]
    ring
  have wp : 0 < R ^ 2 := by positivity
  have pA : ∀ z : ℂ, 0 < z.re -> z.re ≤ R -> |z.im| = R -> ‖f z - g z‖ ≤ 3 * B / R ^ 2 := by
    intro z h1 h2 h3
    have e : f z - g z = (Gint a z - GX a X z) * KN L R z / z := by
      simp only [hfdef, hgdef, hGeq z h1]; ring
    rw [e]
    have := bk (L := L) (R := R) (P := Gint a z - GX a X z) (z := z)
      (bc hmeas hbd h1 hX1) (fk hR h3 (by rw [abs_of_pos h1]; exact h2))
      (by rw [← h3]; exact abs_im_le_norm z) hR (by positivity)
    calc _ ≤ _ := this
      _ = 3 * B / R ^ 2 := by rw [abs_of_pos h1]; have := h1.ne'; field_simp
  have pAv : ∀ z : ℂ, z.re = R -> |z.im| ≤ R -> ‖f z - g z‖ ≤ 5 * B / R ^ 2 := by
    intro z h1 h3
    have h1' : 0 < z.re := h1 ▸ hR
    have e : f z - g z = (Gint a z - GX a X z) * KN L R z / z := by
      simp only [hfdef, hgdef, hGeq z h1']; ring
    rw [e]
    have := bk (L := L) (R := R) (P := Gint a z - GX a X z) (z := z)
      (bc hmeas hbd h1' hX1) (iw hR (by rw [h1, abs_of_pos hR]) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_of_pos hR] at this; exact this) hR (by norm_num)
    calc _ ≤ _ := this
      _ = 5 * B / R ^ 2 := by rw [h1]; field_simp
  have pH : ∀ z : ℂ, -R ≤ z.re -> z.re ≤ 0 -> |z.im| = R -> ‖g z‖ ≤ 3 * B / R ^ 2 := by
    intro z h1 h2 h3
    have hzR : |z.re| ≤ R := abs_le.mpr ⟨h1, by linarith⟩
    have hzn : R ≤ ‖z‖ := by rw [← h3]; exact abs_im_le_norm z
    rcases lt_or_eq_of_le h2 with h2 | h2
    · have := bk (L := L) (R := R) (P := GX a X z) (z := z)
        (be hbd h2 hX1) (fk hR h3 hzR) hzn hR (by positivity)
      calc _ ≤ _ := this
        _ = 3 * B / R ^ 2 := by
          rw [abs_of_neg h2]; have : z.re ≠ 0 := by linarith
          field_simp
    · have := bk (L := L) (R := R) (P := GX a X z) (z := z) le_rfl (fk hR h3 hzR) hzn hR
        (by positivity)
      rw [h2] at this
      simp only [abs_zero, mul_zero, zero_div] at this
      exact this.trans (by positivity)
  have pHv : ∀ z : ℂ, z.re = -R -> |z.im| ≤ R -> ‖g z‖ ≤ 5 * B / R ^ 2 := by
    intro z h1 h3
    have h1' : z.re < 0 := by linarith
    have := bk (L := L) (R := R) (P := GX a X z) (z := z)
      (be hbd h1' hX1) (iw hR (by rw [h1, abs_neg, abs_of_pos hR]) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_neg, abs_of_pos hR] at this; exact this) hR
      (by norm_num)
    calc _ ≤ _ := this
      _ = 5 * B / R ^ 2 := by rw [h1, neg_neg]; field_simp
  have pF : ∀ z : ℂ, -δ ≤ z.re -> z.re ≤ 0 -> |z.im| = R -> ‖f z‖ ≤ 3 * M / (R ^ 2 * L) := by
    intro z h1 h2 h3
    have hzR : |z.re| ≤ R := abs_le.mpr ⟨by linarith, by linarith⟩
    have hzD : z ∈ [[-δ, R]] ×ℂ [[-R, R]] := by
      rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact ⟨⟨h1, by linarith⟩, abs_le.mp h3.le⟩
    have hP : ‖G z‖ * Real.exp (z.re * L) ≤ M * Real.exp (z.re * L) :=
      mul_le_mul_of_nonneg_right (hGM z hzD) (Real.exp_pos _).le
    have := bk (L := L) (R := R) (P := G z) (z := z) hP (fk hR h3 hzR)
      (by rw [← h3]; exact abs_im_le_norm z) hR (by positivity)
    have hk := co h2 hL
    calc ‖f z‖ = ‖G z * KN L R z / z‖ := rfl
      _ ≤ _ := this
      _ = 3 * M / R ^ 2 * (|z.re| * Real.exp (z.re * L)) := by field_simp
      _ ≤ 3 * M / R ^ 2 * (1 / L) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = 3 * M / (R ^ 2 * L) := by field_simp
  have pFv : ∀ z : ℂ, z.re = -δ -> |z.im| ≤ R -> ‖f z‖ ≤ 5 * M * Real.exp (-(δ * L)) / δ := by
    intro z h1 h3
    have hzD : z ∈ [[-δ, R]] ×ℂ [[-R, R]] := by
      rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact ⟨⟨by linarith, by linarith⟩, abs_le.mp h3⟩
    have hP : ‖G z‖ * Real.exp (z.re * L) ≤ M * Real.exp (-(δ * L)) := by
      rw [h1, neg_mul]
      exact mul_le_mul_of_nonneg_right (hGM z hzD) (Real.exp_pos _).le
    have := bk (L := L) (R := R) (P := G z) (z := z) hP
      (iw hR (by rw [h1, abs_neg, abs_of_pos hδ]; exact hδR) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_neg, abs_of_pos hδ] at this; exact this) hδ
      (by norm_num)
    calc ‖f z‖ = ‖G z * KN L R z / z‖ := rfl
      _ ≤ _ := this
      _ = 5 * M * Real.exp (-(δ * L)) / δ := by ring
  have jf : |(-R)| = R := by rw [abs_neg, abs_of_pos hR]
  have n1 : ‖∫ x in (0 : ℝ)..R, (f (x + ((-R : ℝ) : ℂ) * I) - g (x + ((-R : ℝ) : ℂ) * I))‖ ≤
      3 * B / R ^ 2 * (R - 0) :=
    nb hR.le (fun x hx => pA _ (by simpa using hx.1) (by simpa using hx.2) (by simpa using jf))
  have n2 : ‖∫ x in (0 : ℝ)..R, (f (x + (R : ℂ) * I) - g (x + (R : ℂ) * I))‖ ≤
      3 * B / R ^ 2 * (R - 0) :=
    nb hR.le (fun x hx => pA _ (by simpa using hx.1) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n3 : ‖∫ y in (-R)..R, (f ((R : ℂ) + y * I) - g ((R : ℂ) + y * I))‖ ≤
      5 * B / R ^ 2 * (R - -R) :=
    nb (by linarith) (fun y hy => pAv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have n4 : ‖∫ x in (-δ)..0, f (x + ((-R : ℝ) : ℂ) * I)‖ ≤ 3 * M / (R ^ 2 * L) * (0 - -δ) :=
    nb (by linarith) (fun x hx => pF _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simpa using jf))
  have n5 : ‖∫ x in (-δ)..0, f (x + (R : ℂ) * I)‖ ≤ 3 * M / (R ^ 2 * L) * (0 - -δ) :=
    nb (by linarith) (fun x hx => pF _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n6 : ‖∫ y in (-R)..R, f (((-δ : ℝ) : ℂ) + y * I)‖ ≤
      5 * M * Real.exp (-(δ * L)) / δ * (R - -R) :=
    nb (by linarith) (fun y hy => pFv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have n7 : ‖∫ x in (-R)..0, g (x + ((-R : ℝ) : ℂ) * I)‖ ≤ 3 * B / R ^ 2 * (0 - -R) :=
    nb (by linarith) (fun x hx => pH _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simpa using jf))
  have n8 : ‖∫ x in (-R)..0, g (x + (R : ℂ) * I)‖ ≤ 3 * B / R ^ 2 * (0 - -R) :=
    nb (by linarith) (fun x hx => pH _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n9 : ‖∫ y in (-R)..R, g (((-R : ℝ) : ℂ) + y * I)‖ ≤ 5 * B / R ^ 2 * (R - -R) :=
    nb (by linarith) (fun y hy => pHv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have qm : ‖2 * Real.pi * I * (G 0 - GX a X 0)‖ = 2 * Real.pi * ‖G 0 - GX a X 0‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    simp
  rw [← qm, key]
  refine (py _ _ _ _ _ _ _ _ _).trans ?_
  set e := Real.exp (-(δ * L)) with hedef
  have he : 0 ≤ e := (Real.exp_pos _).le
  have c1 : 3 * B / R ^ 2 * (R - 0) = 3 * B / R := by field_simp; ring
  have c3 : 5 * B / R ^ 2 * (R - -R) = 10 * B / R := by field_simp; ring
  have c7 : 3 * B / R ^ 2 * (0 - -R) = 3 * B / R := by field_simp; ring
  have c4 : 3 * M / (R ^ 2 * L) * (0 - -δ) = 3 * M * δ / R ^ 2 / L := by field_simp; ring
  have c6 : 5 * M * e / δ * (R - -R) = 10 * M * R / δ * e := by field_simp; ring
  have hCL : (6 * M * δ / R ^ 2 + 10 * M * R / δ) / L =
      6 * M * δ / R ^ 2 / L + 10 * M * R / δ / L := add_div _ _ _
  have hCe : (6 * M * δ / R ^ 2 + 10 * M * R / δ) * e =
      6 * M * δ / R ^ 2 * e + 10 * M * R / δ * e := add_mul _ _ _
  have p1 : 0 ≤ 10 * M * R / δ / L := by positivity
  have p2 : 0 ≤ 6 * M * δ / R ^ 2 * e := by positivity
  have c32 : 32 * B / R = 3 * B / R + 3 * B / R + 10 * B / R + 3 * B / R + 3 * B / R +
      10 * B / R := by ring
  have c44 : 6 * M * δ / R ^ 2 / L = 3 * M * δ / R ^ 2 / L + 3 * M * δ / R ^ 2 / L := by ring
  linarith
end core
section newmanthm
variable {a : ℝ -> ℝ} {B : ℝ}
theorem my (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x -> |a x| ≤ B)
    {G : ℂ -> ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re -> z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re -> G z = Gint a z) :
    Tendsto (fun X => GX a X 0) atTop (𝓝 (G 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have hpe : 0 < Real.pi * ε := mul_pos Real.pi_pos hε
  set R := 32 * (B + 1) / (Real.pi * ε) with hRdef
  have hR : 0 < R := by positivity
  obtain ⟨C, δ, hδ, hb⟩ := dy hmeas hbd hU hHP hG hGeq hR
  have hT : Tendsto (fun X => C / Real.log X + C * Real.exp (-(δ * Real.log X))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun X => C / Real.log X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h2 : Tendsto (fun X => Real.exp (-(δ * Real.log X))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_log_atTop.const_mul_atTop hδ)
    simpa using h1.add (h2.const_mul C)
  have hev := (hT.eventually (gt_mem_nhds hpe)).and (eventually_gt_atTop (1 : ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun X hX => ?_⟩
  obtain ⟨hE, hX1⟩ := hN X hX
  have h32 : 32 * B / R < Real.pi * ε := by
    rw [hRdef, div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have := hb X hX1
  rw [dist_eq_norm, norm_sub_rev]
  nlinarith [Real.pi_pos]
theorem dx (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x -> |a x| ≤ B)
    {G : ℂ -> ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re -> z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re -> G z = Gint a z) :
    Tendsto (fun X => ∫ x in (1 : ℝ)..X, a x / x) atTop (𝓝 (G 0).re) := by
  have h := (Complex.continuous_re.tendsto _).comp (my hmeas hbd hU hHP hG hGeq)
  refine h.congr (fun X => ?_)
  simp only [Function.comp, GX]
  have : ∀ x : ℝ, (a x : ℂ) * (x : ℂ) ^ (-(0 : ℂ) - 1) = ((a x / x : ℝ) : ℂ) := by
    intro x
    rw [neg_zero, zero_sub, cpow_neg_one]
    push_cast
    ring
  simp_rw [this, intervalIntegral.integral_ofReal, ofReal_re]
end newmanthm
section tauberian
theorem uj {S : ℝ -> ℝ} {c l : ℝ} (hc : 0 < c) (ec : Monotone S)
    (hI : Tendsto (fun X => ∫ x in (1 : ℝ)..X, (S x / x - c) / x) atTop (𝓝 l)) :
    Tendsto (fun x => S x / x) atTop (𝓝 c) := by
  set F : ℝ -> ℝ := fun x => (S x / x - c) / x with hF
  set I : ℝ -> ℝ := fun X => ∫ x in (1 : ℝ)..X, F x with hIdef
  have hii : ∀ p q : ℝ, 0 < p -> 0 < q -> IntervalIntegrable F volume p q := by
    intro p q hp hq
    have h0 : ∀ x ∈ [[p, q]], x ≠ 0 := by
      intro x hx
      rcases le_total p q with h | h
      · rw [uIcc_of_le h] at hx; linarith [hx.1]
      · rw [uIcc_of_ge h] at hx; linarith [hx.1]
    have h1 : IntervalIntegrable (fun x => S x * (x⁻¹ * x⁻¹)) volume p q :=
      (ec.intervalIntegrable).mul_continuousOn
        ((continuousOn_inv₀.mono (fun x hx => h0 x hx)).mul
          (continuousOn_inv₀.mono (fun x hx => h0 x hx)))
    have h2 : IntervalIntegrable (fun x : ℝ => c * x⁻¹) volume p q :=
      (ContinuousOn.intervalIntegrable
        (continuousOn_const.mul (continuousOn_inv₀.mono (fun x hx => h0 x hx))))
    refine (h1.sub h2).congr ?_
    intro x _
    simp only [hF]
    ring
  have fb : ∀ p q : ℝ, 1 ≤ p -> 1 ≤ q -> I q - I p = ∫ x in p..q, F x := by
    intro p q hp hq
    exact intervalIntegral.integral_interval_sub_left (hii 1 q one_pos (by linarith))
      (hii 1 p one_pos (by linarith))
  have hC : ∀ μ : ℝ, 0 < μ -> Tendsto (fun x => I (μ * x) - I x) atTop (𝓝 0) := by
    intro μ hμ
    have := (hI.comp (tendsto_id.const_mul_atTop hμ)).sub hI
    simpa using this
  have up : ∀ ε > 0, ∀ᶠ x in atTop, S x / x ≤ c + ε := by
    intro ε hε
    by_contra h
    rw [not_eventually] at h
    set μ := 1 + ε / (2 * c) with hμ
    have hμ1 : 1 < μ := by have : 0 < ε / (2 * c) := by positivity
                           linarith
    have hμ0 : 0 < μ := by linarith
    set d := (c + ε) / μ - c with hd
    have ef : 0 < d := by
      rw [hd, sub_pos, lt_div_iff₀ hμ0, hμ]
      field_simp
      nlinarith
    set κ := d * (μ - 1) / μ with hκ
    have hκpos : 0 < κ := by positivity
    obtain ⟨x, hxS, hxC, hx1⟩ :=
      (h.and_eventually (((hC μ hμ0).eventually (eventually_lt_nhds hκpos)).and
        (eventually_ge_atTop 1))).exists
    have hx0 : 0 < x := by linarith
    have hxS' : (c + ε) * x < S x := by
      rw [not_le, lt_div_iff₀ hx0] at hxS; exact hxS
    have nc : x ≤ μ * x := by nlinarith
    have hge : κ ≤ ∫ t in x..μ * x, F t := by
      have hm := intervalIntegral.integral_mono_on nc
        (intervalIntegrable_const (c := d / (μ * x))) (hii x (μ * x) hx0 (by positivity)) ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        refine le_trans (le_of_eq ?_) hm
        rw [hκ]; field_simp
      · intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hSt : (c + ε) * x < S t := lt_of_lt_of_le hxS' (ec ht.1)
        have h2 : d ≤ S t / t - c := by
          rw [hd, sub_le_sub_iff_right, div_le_div_iff₀ hμ0 ht0]
          have : (c + ε) * t ≤ (c + ε) * (μ * x) := by
            apply mul_le_mul_of_nonneg_left ht.2; linarith
          nlinarith
        have h3 : d / (μ * x) ≤ d / t := div_le_div_of_nonneg_left ef.le ht0 ht.2
        have h4 : d / t ≤ (S t / t - c) / t := div_le_div_of_nonneg_right h2 ht0.le
        simp only [hF]
        linarith
    have := fb x (μ * x) hx1 (by nlinarith)
    simp only [hIdef] at hxC this
    linarith
  have lo : ∀ ε > 0, ε < c -> ∀ᶠ x in atTop, c - ε ≤ S x / x := by
    intro ε hε hεc
    by_contra h
    rw [not_eventually] at h
    set μ := 1 + ε / (2 * c) with hμ
    have hμ1 : 1 < μ := by have : 0 < ε / (2 * c) := by positivity
                           linarith
    have hμ0 : 0 < μ := by linarith
    set d := c - (c - ε) * μ with hd
    have ef : 0 < d := by
      rw [hd, hμ]
      have : (c - ε) * (1 + ε / (2 * c)) = c - ε / 2 - ε ^ 2 / (2 * c) := by field_simp; ring
      rw [this]
      have : 0 < ε ^ 2 / (2 * c) := by positivity
      linarith
    set κ := d * (1 - μ⁻¹) with hκ
    have hκpos : 0 < κ := by
      have : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ1
      have : 0 < 1 - μ⁻¹ := by linarith
      positivity
    have hC' : Tendsto (fun y => I (μ⁻¹ * y) - I y) atTop (𝓝 0) := hC μ⁻¹ (inv_pos.mpr hμ0)
    obtain ⟨y, hyS, hyC, hy1⟩ :=
      (h.and_eventually ((hC'.eventually (eventually_lt_nhds hκpos)).and
        (eventually_ge_atTop μ))).exists
    have hy0 : 0 < y := by linarith
    set x := μ⁻¹ * y with hxdef
    have hx0 : 0 < x := by positivity
    have hx1 : 1 ≤ x := by
      rw [hxdef, ← div_eq_inv_mul, le_div_iff₀ hμ0]; linarith
    have hyx : y = μ * x := by rw [hxdef]; field_simp
    have hyS' : S y < (c - ε) * y := by
      rw [not_le, div_lt_iff₀ hy0] at hyS; exact hyS
    have nc : x ≤ y := by rw [hyx]; nlinarith
    have hle : ∫ t in x..y, F t ≤ -κ := by
      have hm := intervalIntegral.integral_mono_on nc (hii x y hx0 hy0)
        (intervalIntegrable_const (c := -d / y)) ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        refine le_trans hm (le_of_eq ?_)
        rw [hκ, hyx]; field_simp
      · intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hSt : S t < (c - ε) * y := lt_of_le_of_lt (ec ht.2) hyS'
        have hyt : y ≤ μ * t := by rw [hyx]; nlinarith [ht.1]
        have h2 : S t / t - c ≤ -d := by
          rw [hd, div_sub' ht0.ne', div_le_iff₀ ht0]
          have : (c - ε) * y ≤ (c - ε) * (μ * t) :=
            mul_le_mul_of_nonneg_left hyt (by linarith)
          nlinarith
        have h3 : (S t / t - c) / t ≤ -d / t := div_le_div_of_nonneg_right h2 ht0.le
        have h4 : -d / t ≤ -d / y := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left ef.le ht0 ht.2
        simp only [hF]
        linarith
    have := fb x y hx1 (by linarith)
    simp only [hIdef] at hyC this
    linarith
  rw [tendsto_order]
  constructor
  · intro a' ha'
    set ε := min ((c - a') / 2) (c / 2) with hε
    have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
    have hεc : ε < c := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hεa : ε < c - a' := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    filter_upwards [lo ε hε0 hεc] with x hx
    linarith
  · intro a' ha'
    filter_upwards [up ((a' - c) / 2) (by linarith)] with x hx
    linarith
end tauberian
section application
open ArithmeticFunction ArithmeticFunction.vonMangoldt DirichletCharacter
variable {q : ℕ}
noncomputable def psiAP (b : Zm q) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, residueClass b k
theorem bq (b : Zm q) (x : ℝ) : 0 ≤ psiAP b x :=
  Finset.sum_nonneg fun k _ => residueClass_nonneg b k
theorem eu (b : Zm q) : Monotone (psiAP b) := by
  intro x y hxy
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor hxy))
  intro k _ _; exact residueClass_nonneg b k
theorem ap (n : ℕ) : Finset.Icc 1 n = Finset.Ioc 0 n := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
theorem dv (b : Zm q) {x : ℝ} (hx : 0 ≤ x) : psiAP b x ≤ (Real.log 4 + 4) * x := by
  refine le_trans ?_ (Chebyshev.psi_le_const_mul_self hx)
  rw [Chebyshev.psi, psiAP, ap]
  exact Finset.sum_le_sum fun k _ => residueClass_le b k
theorem ay (b : Zm q) : Measurable (psiAP b) :=
  (measurable_from_nat (f := fun n => ∑ k ∈ Finset.Icc 1 n, residueClass b k)).comp
    Nat.measurable_floor
theorem bb (b : Zm q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x| ≤ Real.log 4 + 4 := by
  have hx0 : 0 < x := by linarith
  rw [abs_of_nonneg (div_nonneg (bq b x) hx0.le), div_le_iff₀ hx0]
  exact dv b hx0.le
theorem lh (b : Zm q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x - (q.totient : ℝ)⁻¹| ≤ Real.log 4 + 4 + (q.totient : ℝ)⁻¹ := by
  have h1 := bb b hx
  have h2 : 0 ≤ (q.totient : ℝ)⁻¹ := by positivity
  calc _ ≤ |psiAP b x / x| + |(q.totient : ℝ)⁻¹| := abs_sub _ _
    _ ≤ _ := by rw [abs_of_nonneg h2]; linarith
theorem dj (b : Zm q) :
    Measurable (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) :=
  ((ay b).div measurable_id).sub measurable_const
variable [NeZero q]
def Uq (q : ℕ) [NeZero q] : Set ℂ :=
  {z | z + 1 ≠ 0} ∩ {z | LFunctionTrivChar₁ q (z + 1) ≠ 0} ∩
    ⋂ χ ∈ {χ : DirichletCharacter ℂ q | χ ≠ 1}, {z | LFunction χ (z + 1) ≠ 0}
theorem lg : IsOpen (Uq q) := by
  refine ((isOpen_ne_fun (by fun_prop) continuous_const).inter
    (isOpen_ne_fun ((differentiable_LFunctionTrivChar₁ q).continuous.comp (by fun_prop))
      continuous_const)).inter ?_
  refine Set.Finite.isOpen_biInter (Set.toFinite _) fun χ hχ => ?_
  exact isOpen_ne_fun ((differentiable_LFunction hχ).continuous.comp (by fun_prop))
    continuous_const
theorem LFunctionTrivChar₁_ne_zero {s : ℂ} (hs : 1 ≤ s.re) : LFunctionTrivChar₁ q s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | h1
  · exact LFunctionTrivChar₁_apply_one_ne_zero q
  · simp only [LFunctionTrivChar₁, Function.update_of_ne h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (LFunction_ne_zero_of_one_le_re 1 (.inr h1) hs)
theorem mz {z : ℂ} (hz : 0 ≤ z.re) : z ∈ Uq q := by
  have hs : 1 ≤ (z + 1).re := by simp; linarith
  refine ⟨⟨?_, LFunctionTrivChar₁_ne_zero hs⟩, ?_⟩
  · intro h; have := congrArg Complex.re h; simp at this; linarith
  · simp only [mem_iInter₂, mem_ofPred_eq]
    intro χ hχ
    exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs
noncomputable def Gq (b : Zm q) (z : ℂ) : ℂ :=
  (LFunctionResidueClassAux b (z + 1) - (q.totient : ℂ)⁻¹) / (z + 1)
theorem bg (b : Zm q) {s : ℂ} (h1 : LFunctionTrivChar₁ q s ≠ 0)
    (h2 : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 -> LFunction χ s ≠ 0) :
    DifferentiableAt ℂ (LFunctionResidueClassAux b) s := by
  unfold LFunctionResidueClassAux
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.sub
  · apply DifferentiableAt.div _ (differentiable_LFunctionTrivChar₁ q s) h1
    exact (((differentiable_LFunctionTrivChar₁ q).analyticAt s).deriv.differentiableAt).neg
  · apply DifferentiableAt.fun_sum
    intro χ hχ
    have hχ1 : χ ≠ 1 := by simpa using hχ
    apply DifferentiableAt.div _ (differentiable_LFunction hχ1 s) (h2 χ hχ1)
    exact (((differentiable_LFunction hχ1).analyticAt s).deriv.differentiableAt).const_mul _
theorem bh (b : Zm q) : DifferentiableOn ℂ (Gq b) (Uq q) := by
  intro z hz
  obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hz
  simp only [mem_iInter₂, mem_ofPred_eq] at hz1 hz2 hz3
  apply DifferentiableAt.differentiableWithinAt
  unfold Gq
  have hD : DifferentiableAt ℂ
      (fun w => LFunctionResidueClassAux b (w + 1) - (q.totient : ℂ)⁻¹) z :=
    ((bg b hz2 hz3).comp z (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w + 1) z)).sub_const _
  exact hD.div (by fun_prop) hz1
theorem rl (b : Zm q) (hb : IsUnit b) {z : ℂ} (hz : 0 < z.re) :
    Gq b z = Gint (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) z := by
  set s := z + 1 with hsdef
  have hs : 1 < s.re := by simp [hsdef]; linarith
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
  have hre : (-z - 1).re < -1 := by simp; linarith
  have I1 : IntegrableOn (fun t : ℝ => ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) (Ioi 1) :=
    ac ((ay b).div measurable_id)
      (fun x hx => bb b hx) hz le_rfl
  have I2 : IntegrableOn (fun t : ℝ => ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1)) (Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt hre one_pos).const_mul _
  have h1 : Gint (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) z =
      (∫ t in Ioi (1 : ℝ), ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) -
        ∫ t in Ioi (1 : ℝ), ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1) := by
    unfold Gint
    rw [← integral_sub I1 I2]
    congr 1; ext t; push_cast; ring
  have h2 : ∫ t in Ioi (1 : ℝ), ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1) =
      ((q.totient : ℝ)⁻¹ : ℂ) / z := by
    rw [integral_const_mul, integral_Ioi_cpow_of_lt hre one_pos]
    simp only [ofReal_one, one_cpow, sub_add_cancel]
    field_simp
  have h3 : ∫ t in Ioi (1 : ℝ), ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) =
      ∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ((residueClass b k : ℝ) : ℂ)) *
        (t : ℂ) ^ (-(s + 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by simp at ht; linarith)
    have e : -(s + 1) = (-z - 1) - 1 := by rw [hsdef]; ring
    simp only [e, cpow_sub _ _ ht0, cpow_one, psiAP]
    push_cast
    field_simp
  have hS : LSeriesSummable (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re
      ((abscissaOfAbsConv_residueClass_le_one b).trans_lt (by exact_mod_cast hs))
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) k) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (Real.log 4 + 4) (Eventually.of_forall fun n => ?_)
    have e : (∑ k ∈ Finset.Icc 1 n, (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) k) = ((psiAP b n : ℝ) : ℂ) := by
      simp [psiAP, Nat.floor_natCast]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bq b _),
      Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact dv b (Nat.cast_nonneg _)
  have h4 := LSeries_eq_mul_integral (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) zero_le_one hs hS hO
  have h5 := eqOn_LFunctionResidueClassAux hb (show s ∈ {s : ℂ | 1 < s.re} from hs)
  simp only at h5
  have hsz : s - 1 = z := by rw [hsdef]; ring
  rw [hsz] at h5
  rw [h1, h2, h3]
  unfold Gq
  rw [← hsdef, h5, h4]
  push_cast
  field_simp
  ring
theorem cw (b : Zm q) (hb : IsUnit b) :
    Tendsto (fun x => psiAP b x / x) atTop (𝓝 (q.totient : ℝ)⁻¹) := by
  have hc : 0 < (q.totient : ℝ)⁻¹ := by
    have : 0 < q.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    positivity
  exact uj hc (eu b)
    (dx (dj b) (fun x hx => lh b hx) lg (fun z hz => mz hz)
      (bh b) (fun z hz => rl b hb hz))
end application
section pnt
theorem gc (x : ℝ) : psiAP (1 : Zm 1) x = Chebyshev.psi x := by
  rw [psiAP, Chebyshev.psi, ap]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Set.indicator_of_mem (s := {n : ℕ | (n : Zm 1) = 1}) (Subsingleton.elim _ _) _
theorem cg : Tendsto (fun x => Chebyshev.psi x / x) atTop (𝓝 1) := by
  have := cw (q := 1) (1 : Zm 1) isUnit_one
  simpa [gc] using this
theorem tendsto_theta_div : Tendsto (fun x => Chebyshev.theta x / x) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have h0 : Tendsto (fun x => (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (𝓝 0) := by
    have vg : Tendsto (fun x : ℝ => C / Real.sqrt x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    refine squeeze_zero' ?_ ?_ vg
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact div_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x)) hx.le
    · filter_upwards [eventually_gt_atTop 0] with x hx
      have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
      calc (Chebyshev.psi x - Chebyshev.theta x) / x ≤ C * Real.sqrt x / x :=
            div_le_div_of_nonneg_right (hC x) hx.le
        _ = C / Real.sqrt x := by
            rw [div_eq_div_iff hx.ne' hs.ne', mul_assoc, hsq]
  have := cg.sub h0
  simp only [sub_zero] at this
  refine this.congr fun x => ?_
  ring
end pnt
end OMAPNT
end kitPNT
namespace SearchCollision
open Filter Finset Real Topology
open scoped Classical
noncomputable def primeBin (R xi : ℝ) : Fs ℕ :=
  Nat.primesLE ⌊(1+xi)*R⌋₊ \ Nat.primesLE ⌊R⌋₊
theorem mem_primeBin {R xi : ℝ} (hR : 0 ≤ R) (hxi : 0 ≤ xi) (p : ℕ) :
    p ∈ primeBin R xi ↔ p.Prime /\ R < (p : ℝ) /\ (p : ℝ) ≤ (1+xi)*R := by
  have hb : 0 ≤ (1+xi)*R := by positivity
  constructor
  · intro hp
    obtain ⟨hpB,hpR⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hup,au⟩ := Nat.mem_primesLE.mp hpB
    refine ⟨au,?_,(Nat.le_floor_iff hb).mp hup⟩
    by_contra! nm
    exact hpR (Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hR).mpr nm,au⟩)
  · rintro ⟨au,hlo,hhi⟩
    apply Finset.mem_sdiff.mpr
    refine ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hb).mpr hhi,au⟩,?_⟩
    intro hpR
    exact (not_le_of_gt hlo) ((Nat.le_floor_iff hR).mp (Nat.mem_primesLE.mp hpR).1)
theorem primeBin_log_sum {R xi : ℝ} (hR : 0 ≤ R) (hxi : 0 ≤ xi) :
    (∑ p ∈ primeBin R xi,Real.log p) = Chebyshev.theta ((1+xi)*R)-Chebyshev.theta R := by
  have cz : Nat.primesLE ⌊R⌋₊ ⊆ Nat.primesLE ⌊(1+xi)*R⌋₊ := by
    intro p hp
    obtain ⟨hle,au⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hle.trans (Nat.floor_mono (by nlinarith)),au⟩
  rw [Chebyshev.theta_eq_sum_primesLE,Chebyshev.theta_eq_sum_primesLE]
  simpa only [primeBin] using (Finset.sum_sdiff_eq_sub (f := fun p : ℕ => Real.log p) cz)
end SearchCollision
namespace Erdos687H4
open Filter Finset Real Topology Asymptotics
open scoped Classical
def aa (F : Fs ℕ) : ℕ := ∏ p ∈ F, p
noncomputable def density (F : Fs ℕ) : ℝ :=
  ∏ p ∈ F, (1 - (p : ℝ)⁻¹)
def ct (A F : Fs ℕ) (r : ℕ) : Fs ℕ :=
  A.filter fun j => ∀ p ∈ F, ¬ j ≡ r [MOD p]
lemma cb {F : Fs ℕ} (hF : ∀ p ∈ F, p.Prime) :
    0 < density F := Erdos687H3P1.Mertens.eulerProd_pos F hF
lemma nx {F : Fs ℕ} (hF : ∀ p ∈ F, p.Prime) :
    density F ≤ 1 := by
  unfold density
  apply Finset.prod_le_one
  · intro p hp
    have h := cb (F := {p}) (by simpa using hF p hp)
    simpa [density] using h.le
  · intro p hp
    simp
lemma bz {F : Fs ℕ} (hF : ∀ p ∈ F, p.Prime) :
    0 < aa F := Finset.prod_pos fun p hp => (hF p hp).pos
lemma pw {A F : Fs ℕ} {r b : ℕ}
    (h : r ≡ b [MOD aa F]) : ct A F r = ct A F b := by
  ext j
  simp only [ct, mem_filter]
  refine and_congr_right (fun _ => ?_)
  apply forall₂_congr
  intro p hp
  have hp' := h.of_dvd (Finset.dvd_prod_of_mem id hp)
  exact not_congr ⟨fun hj => hj.trans hp', fun hj => hj.trans hp'.symm⟩
lemma mt (A : Fs ℕ) {F G : Fs ℕ} {r b c : ℕ}
    (hb : r ≡ b [MOD aa F]) (hc : r ≡ c [MOD aa G]) :
    ct A (F ∪ G) r = ct (ct A F b) G c := by
  rw [← pw hb, ← pw hc]
  ext j
  simp only [ct, mem_filter, mem_union, or_imp, forall_and, and_assoc]
lemma sn {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (bl : m.Coprime n)
    (f : ℕ -> ℝ) (g : ℕ -> ℕ -> ℝ)
    (hf : ∀ r < m * n, f r = g (r % m) (r % n)) :
    ∑ r ∈ range (m * n), f r = ∑ a ∈ range m, ∑ b ∈ range n, g a b := by
  rw [← Finset.sum_product']
  apply Finset.sum_bij (fun r _ => (r % m, r % n))
  · intro r hr
    simp [Nat.mod_lt _ hm, Nat.mod_lt _ hn]
  · intro r hr s hs heq
    have eq : r ≡ s [MOD m * n] := (Nat.modEq_and_modEq_iff_modEq_mul bl).mp
      ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp hr),
      Nat.mod_eq_of_lt (mem_range.mp hs)] using eq
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    let r := (Nat.chineseRemainder bl a b : ℕ) % (m * n)
    have h := (Nat.chineseRemainder bl a b).property
    refine ⟨r, mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hm hn)), Prod.ext ?_ ?_⟩
    · change r % m = a
      rw [show r % m = (Nat.chineseRemainder bl a b : ℕ) % m from
        Nat.mod_mod_of_dvd _ (dvd_mul_right m n)]
      exact Eq.trans h.1 (Nat.mod_eq_of_lt (mem_range.mp ha))
    · change r % n = b
      rw [show r % n = (Nat.chineseRemainder bl a b : ℕ) % n from
        Nat.mod_mod_of_dvd _ (dvd_mul_left n m)]
      exact Eq.trans h.2 (Nat.mod_eq_of_lt (mem_range.mp hb))
  · intro r hr
    exact hf r (mem_range.mp hr)
lemma ox {A : Fs ℕ} {N p r : ℕ} (hA : A ⊆ range N) (hp : 0 < p) :
    (((A.filter fun j => j ≡ r [MOD p]).card : ℕ) : ℝ) ≤ (N : ℝ) / p + 1 := by
  have hc : (A.filter fun j => j ≡ r [MOD p]).card ≤ N / p + 1 := by
    refine (Finset.card_le_card_of_injOn (fun j => j / p) ?_ ?_).trans_eq (card_range _)
    · intro j hj
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp (hA (mem_filter.mp hj).1)).le))
    · intro i hi j hj hij
      have hi' := (mem_filter.mp hi).2
      have hj' := (mem_filter.mp hj).2
      have heq : i % p = j % p := hi'.trans hj'.symm
      have h₁ := Nat.mod_add_div i p
      have h₂ := Nat.mod_add_div j p
      change i / p = j / p at hij
      rw [heq, hij] at h₁
      omega
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hd : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := by
    rw [le_div_iff₀ hpR, ← Nat.cast_mul]
    exact_mod_cast Nat.div_mul_le_self N p
  exact (by exact_mod_cast hc : ((_ : ℕ) : ℝ) ≤ ((N / p : ℕ) : ℝ) + 1).trans
    (add_le_add_left hd 1)
lemma px {p : ℕ} (hp : 0 < p) (B m t v : ℝ)
    (_hB : 0 ≤ B) (hv : v ∈ Set.Icc (0 : ℝ) 1) (ht : |t| * B ≤ 1)
    (f : ℕ -> ℝ) (hf : ∀ r ∈ range p, f r ∈ Set.Icc (0 : ℝ) B)
    (hm : ∑ r ∈ range p, f r = (p : ℝ) * m) :
    ∑ r ∈ range p, exp (t * (v * (m - f r))) ≤ (p : ℝ) * exp (t ^ 2 * B * m) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hm0 : 0 ≤ m := (mul_nonneg_iff_of_pos_left hpR).mp (hm ▸ sum_nonneg fun r hr => (hf r hr).1)
  have hmB : m ≤ B := by
    apply le_of_mul_le_mul_left _ hpR
    calc
      (p : ℝ) * m = ∑ r ∈ range p, f r := hm.symm
      _ ≤ ∑ _r ∈ range p, B := sum_le_sum fun r hr => (hf r hr).2
      _ = (p : ℝ) * B := by simp
  let x := fun r => t * (v * (m - f r))
  have hx r (hr : r ∈ range p) : |x r| ≤ 1 := by
    have hh : |m - f r| ≤ B := abs_le.mpr ⟨by linarith [(hf r hr).2], by linarith [(hf r hr).1]⟩
    dsimp [x]
    rw [abs_mul, abs_mul, abs_of_nonneg hv.1]
    calc
      _ ≤ |t| * (1 * B) := by gcongr; exact hv.2
      _ ≤ 1 := by simpa using ht
  have ir : ∑ r ∈ range p, x r = 0 := by
    simp [x, ← mul_assoc, ← mul_sum, sum_sub_distrib, hm]
  have hsq : ∑ r ∈ range p, (x r) ^ 2 ≤ (p : ℝ) * (t ^ 2 * B * m) := by
    have hf2 : ∑ r ∈ range p, (f r) ^ 2 ≤ B * (p * m) := by
      rw [← hm, mul_sum]
      exact sum_le_sum fun r hr => by nlinarith [(hf r hr).1, (hf r hr).2]
    have cz : ∑ r ∈ range p, (m - f r) ^ 2 ≤ B * (p * m) := by
      simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range,
        nsmul_eq_mul, hm]
      nlinarith [mul_nonneg hpR.le (sq_nonneg m)]
    calc
      _ ≤ ∑ r ∈ range p, t ^ 2 * (m - f r) ^ 2 := by
        apply sum_le_sum
        intro r hr
        dsimp [x]
        rw [mul_pow, mul_pow]
        gcongr
        have hsqv : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
        simpa using mul_le_mul_of_nonneg_right hsqv (sq_nonneg (m - f r))
      _ = t ^ 2 * ∑ r ∈ range p, (m - f r) ^ 2 := by rw [mul_sum]
      _ ≤ (p : ℝ) * (t ^ 2 * B * m) := by
        have h := mul_le_mul_of_nonneg_left cz (sq_nonneg t)
        linarith
  calc
    _ ≤ ∑ r ∈ range p, (1 + x r + (x r) ^ 2) := by
      apply sum_le_sum
      intro r hr
      have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hx r hr))).2
      linarith
    _ ≤ (p : ℝ) * (1 + t ^ 2 * B * m) := by
      simp only [sum_add_distrib, ir, sum_const, card_range, nsmul_eq_mul, mul_one, add_zero]
      linarith [hsq]
    _ ≤ (p : ℝ) * exp (t ^ 2 * B * m) := by gcongr; simpa only [add_comm] using Real.add_one_le_exp (t ^ 2 * B * m)
lemma pv (F : Fs ℕ) (hF : ∀ p ∈ F, p.Prime)
    {N : ℕ} (t : ℝ) (ht : ∀ p ∈ F, |t| * ((N : ℝ) / p + 1) ≤ 1)
    (A : Fs ℕ) (hA : A ⊆ range N) :
    ∑ r ∈ range (aa F), exp (t * ((ct A F r).card - (A.card : ℝ) * density F)) ≤
      (aa F : ℝ) * exp (t ^ 2 * ∑ p ∈ F, ((N : ℝ) / p + 1) * ((N : ℝ) / p)) := by
  induction F using Finset.induction_on generalizing A with
  | empty => simp [aa, density, ct]
  | @insert p F hpF ih =>
    have hp := hF p (mem_insert_self _ _)
    have hF' : ∀ q ∈ F, q.Prime := fun q hq => hF q (mem_insert_of_mem hq)
    have bl : p.Coprime (aa F) := by
      unfold aa
      rw [Nat.coprime_prod_right_iff]
      exact fun q hq => (Nat.coprime_primes hp (hF' q hq)).mpr (fun he => hpF (he ▸ hq))
    let Ap := fun r => ct A {p} r
    let B : ℝ := (N : ℝ) / p + 1
    let m : ℝ := (A.card : ℝ) / p
    let f : ℕ -> ℝ := fun r => (A.filter fun j => j ≡ r [MOD p]).card
    let V := density F
    have hAp r : (Ap r).card = (A.card : ℝ) - f r := by
      dsimp [Ap, ct, f]
      simp only [mem_singleton, forall_eq]
      have h := Finset.card_filter_add_card_filter_not (s := A) (fun j => j ≡ r [MOD p])
      have h' : (((A.filter fun j => j ≡ r [MOD p]).card : ℕ) : ℝ) +
          (((A.filter fun j => ¬ j ≡ r [MOD p]).card : ℕ) : ℝ) = A.card := by exact_mod_cast h
      linarith
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hmf : ∑ r ∈ range p, f r = (p : ℝ) * m := by
      rw [show (p : ℝ) * m = (A.card : ℝ) by dsimp [m]; field_simp]
      have h := (Finset.card_eq_sum_card_fiberwise (s := A) (t := range p)
        (f := fun j => j % p) (fun j _ => mem_range.mpr (Nat.mod_lt j hp.pos))).symm
      rw [← Nat.cast_sum]
      exact_mod_cast (by
        refine (Finset.sum_congr rfl fun r hr => ?_).trans h
        congr 1
        ext j
        simp [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp hr)] :
          (∑ r ∈ range p, (A.filter fun j => j ≡ r [MOD p]).card) = A.card)
    rw [show aa (insert p F) = p * aa F by simp [aa, hpF]]
    have mj : density (insert p F) = (1 - (p : ℝ)⁻¹) * V := by simp [density, V, hpF]
    rw [sn hp.pos (bz hF') bl
      (fun r => exp (t * ((ct A (insert p F) r).card - (A.card : ℝ) * density (insert p F))))
      (fun r s => exp (t * ((ct (Ap r) F s).card - (A.card : ℝ) * density (insert p F)))) ?_]
    swap
    · intro r hr
      have hre : ct A (insert p F) r = ct (Ap (r % p)) F (r % aa F) := by
        rw [show insert p F = {p} ∪ F by simp]
        exact mt A (by simpa [aa] using (Nat.mod_modEq r p).symm)
          (Nat.mod_modEq r (aa F)).symm
      rw [hre]
    let E := exp (t ^ 2 * ∑ q ∈ F, ((N : ℝ) / q + 1) * ((N : ℝ) / q))
    have ir (r : ℕ) :
        ∑ s ∈ range (aa F),
          exp (t * ((ct (Ap r) F s).card - (A.card : ℝ) * density (insert p F))) ≤
        exp (t * (V * (m - f r))) * ((aa F : ℝ) * E) := by
      have fm (s : ℕ) :
          exp (t * ((ct (Ap r) F s).card - (A.card : ℝ) * density (insert p F))) =
          exp (t * (V * (m - f r))) *
            exp (t * ((ct (Ap r) F s).card - ((Ap r).card : ℝ) * V)) := by
        rw [← exp_add, mj, hAp]
        congr 1
        dsimp [m]; ring
      simp_rw [fm, ← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      exact ih hF' (fun q hq => ht q (mem_insert_of_mem hq)) (Ap r)
        (fun j hj => hA (mem_filter.mp hj).1)
    calc
      _ ≤ ∑ r ∈ range p, exp (t * (V * (m - f r))) * ((aa F : ℝ) * E) :=
        sum_le_sum fun r _ => ir r
      _ ≤ ((p : ℝ) * exp (t ^ 2 * B * m)) * ((aa F : ℝ) * E) := by
        rw [← sum_mul]
        apply mul_le_mul_of_nonneg_right _ (by dsimp [E]; positivity)
        apply px hp.pos B m t V (by dsimp [B]; positivity)
          ⟨(cb hF').le, nx hF'⟩ (ht p (mem_insert_self _ _)) f
          (fun r _ => ⟨Nat.cast_nonneg _, ox hA hp.pos⟩) hmf
      _ ≤ ((p * aa F : ℕ) : ℝ) *
          exp (t ^ 2 * ∑ q ∈ insert p F, ((N : ℝ) / q + 1) * ((N : ℝ) / q)) := by
        push_cast
        rw [sum_insert hpF, show t ^ 2 * ((((N : ℝ) / p + 1) * ((N : ℝ) / p)) +
            ∑ q ∈ F, ((N : ℝ) / q + 1) * ((N : ℝ) / q)) =
          t ^ 2 * (((N : ℝ) / p + 1) * ((N : ℝ) / p)) +
            t ^ 2 * ∑ q ∈ F, ((N : ℝ) / q + 1) * ((N : ℝ) / q) from mul_add .., exp_add]
        dsimp [E]
        calc
          _ ≤ ((p : ℝ) * exp (t ^ 2 * (B * ((N : ℝ) / p)))) * ((aa F : ℝ) *
                exp (t ^ 2 * ∑ q ∈ F, ((N : ℝ) / q + 1) * ((N : ℝ) / q))) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              apply mul_le_mul_of_nonneg_left _ hpR.le
              apply exp_le_exp.mpr
              rw [mul_assoc]
              apply mul_le_mul_of_nonneg_left _ (sq_nonneg t)
              apply mul_le_mul_of_nonneg_left _ (show 0 ≤ B by dsimp [B]; positivity)
              dsimp [m]
              have cr : (A.card : ℝ) ≤ (N : ℝ) := by
                exact_mod_cast (card_le_card hA).trans_eq (card_range N)
              exact div_le_div_of_nonneg_right cr hpR.le
          _ = _ := by dsimp [B]; ring
lemma ji (η : ℝ) (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, ∀ θ ≥ η, (SearchCollision.primeBin R θ).Nonempty := by
  have ht := OMAPNT.tendsto_theta_div
  have ht' := ht.comp (tendsto_id.const_mul_atTop (by linarith : 0 < 1 + η))
  have hd := (ht'.const_mul (1 + η)).sub ht
  have hd' : Tendsto (fun R : ℝ => (1 + η) *
      (Chebyshev.theta ((1 + η) * R) / ((1 + η) * R)) - Chebyshev.theta R / R)
      atTop (𝓝 η) := by simpa [Function.comp_def] using hd
  filter_upwards [hd'.eventually (eventually_gt_nhds hη), eventually_ge_atTop (1 : ℝ)]
    with R hR hR1 θ hθη
  have hRp : 0 < R := by linarith
  have heq : (1 + η) * (Chebyshev.theta ((1 + η) * R) / ((1 + η) * R)) -
      Chebyshev.theta R / R =
      (Chebyshev.theta ((1 + η) * R) - Chebyshev.theta R) / R := by
    field_simp [hRp.ne', (by linarith : (1 + η) ≠ 0)]
  rw [heq, div_pos_iff_of_pos_right hRp, ← SearchCollision.primeBin_log_sum hRp.le hη.le] at hR
  obtain ⟨p, hp⟩ : (SearchCollision.primeBin R η).Nonempty := by
    by_contra h
    simp [Finset.not_nonempty_iff_eq_empty.mp h] at hR
  have hp' := (SearchCollision.mem_primeBin hRp.le hη.le p).mp hp
  exact ⟨p, (SearchCollision.mem_primeBin hRp.le (hη.le.trans hθη) p).mpr
    ⟨hp'.1, hp'.2.1, hp'.2.2.trans (by gcongr)⟩⟩
noncomputable def exceptional (F : Fs ℕ) (N : ℕ) (e : ℝ) : Fs ℕ :=
  (range (aa F)).filter fun r =>
    e * ((N : ℝ) * density F) < |((ct (range N) F r).card : ℝ) - (N : ℝ) * density F|
lemma lb {F G : Fs ℕ} (hFG : Disjoint F G)
    (hF : ∀ p ∈ F, p.Prime) (hG : ∀ p ∈ G, p.Prime)
    (N : ℕ) (e t : ℝ) (ht : 0 < t)
    (htG : ∀ p ∈ G, t * ((N : ℝ) / p + 1) ≤ 1)
    (hFmean : ∀ r ∈ range (aa F),
      |((ct (range N) F r).card : ℝ) - N * density F| ≤ (e / 2) * (N * density F)) :
    ((exceptional (F ∪ G) N e).card : ℝ) ≤
      (aa (F ∪ G) : ℝ) *
        (2 * exp (t ^ 2 * ∑ p ∈ G, ((N : ℝ) / p + 1) * ((N : ℝ) / p) -
          t * ((e / 2) * (N * density (F ∪ G))))) := by
  let V := density (F ∪ G)
  have hV : V = density F * density G := Finset.prod_union hFG
  have hM : aa (F ∪ G) = aa F * aa G := Finset.prod_union hFG
  have bl : (aa F).Coprime (aa G) := by
    unfold aa
    rw [Nat.coprime_prod_left_iff]
    intro p hp
    rw [Nat.coprime_prod_right_iff]
    intro q hq
    exact (Nat.coprime_primes (hF p hp) (hG q hq)).mpr
      (fun he => (Finset.disjoint_left.mp hFG hp) (he ▸ hq))
  let B := t ^ 2 * ∑ p ∈ G, ((N : ℝ) / p + 1) * ((N : ℝ) / p)
  let a := (e / 2) * (N * V)
  let A := fun r => ct (range N) F r
  let g : ℕ -> ℕ -> ℝ := fun r s =>
    if e * (N * V) < |((ct (A r) G s).card : ℝ) - N * V| then 1 else 0
  have ir (r : ℕ) (hr : r ∈ range (aa F)) :
      ∑ s ∈ range (aa G), g r s ≤ (aa G : ℝ) * (2 * exp (B - t * a)) := by
    let d := fun s => ((ct (A r) G s).card : ℝ) - ((A r).card : ℝ) * density G
    have zr : |((A r).card : ℝ) * density G - N * V| ≤ a := by
      rw [hV, ← mul_assoc, ← sub_mul, abs_mul, abs_of_nonneg (cb hG).le]
      have h := mul_le_mul_of_nonneg_right (hFmean r hr) (cb hG).le
      simpa only [a, hV, mul_assoc] using h
    have hs (s : ℕ) : g r s * exp (t * a) ≤ exp (t * d s) + exp (-t * d s) := by
      dsimp [g]
      split_ifs with h
      · rw [one_mul]
        have hlarge : a < |d s| := by
          have htri := abs_add_le (d s) (((A r).card : ℝ) * density G - N * V)
          have heq : d s + (((A r).card : ℝ) * density G - N * V) =
              ((ct (A r) G s).card : ℝ) - N * V := by dsimp [d]; ring
          rw [heq] at htri
          linarith [show e * (N * V) = 2 * a by dsimp [a]; ring]
        have hh : exp (t * a) ≤ exp (t * |d s|) := by gcongr
        apply hh.trans
        rcases le_total 0 (d s) with h | h
        · rw [abs_of_nonneg h]
          exact le_add_of_nonneg_right (exp_pos _).le
        · rw [abs_of_nonpos h, mul_neg, ← neg_mul]
          exact le_add_of_nonneg_left (exp_pos _).le
      · rw [zero_mul]
        positivity
    have hs' := sum_le_sum (s := range (aa G)) (fun s _ => hs s)
    rw [← sum_mul, sum_add_distrib] at hs'
    have hAs : A r ⊆ range N := fun j hj => (mem_filter.mp hj).1
    have ht' (p : ℕ) (hp : p ∈ G) : |t| * ((N : ℝ) / p + 1) ≤ 1 := by
      rw [abs_of_pos ht]; exact htG p hp
    have ht'' (p : ℕ) (hp : p ∈ G) : |-t| * ((N : ℝ) / p + 1) ≤ 1 := by
      rw [abs_neg]; exact ht' p hp
    have hp := pv G hG t ht' (A r) hAs
    have hn := pv G hG (-t) ht'' (A r) hAs
    rw [neg_sq] at hn
    have fc : (∑ s ∈ range (aa G), g r s) * exp (t * a) ≤
        (aa G : ℝ) * (2 * exp B) := by
      dsimp [d] at hs'
      linarith [show _ ≤ _ * exp B from hp, show _ ≤ _ * exp B from hn]
    apply le_of_mul_le_mul_right _ (exp_pos (t * a))
    rw [exp_sub, mul_assoc (aa G : ℝ), mul_assoc,
      div_mul_cancel₀ _ (exp_ne_zero _), ← mul_assoc]
    simpa only [a, mul_assoc] using fc
  unfold exceptional
  rw [card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hM]
  rw [sn (bz hF) (bz hG) bl _ g]
  · have hs' := sum_le_sum (s := range (aa F)) (fun r hr => ir r hr)
    simpa [sum_const, nsmul_eq_mul, ← mul_assoc, B, a, hM, V] using hs'
  · intro r hr
    dsimp [g, A]
    rw [mt (range N) (Nat.mod_modEq _ _).symm (Nat.mod_modEq _ _).symm]
lemma jv (b : ℝ) (hb : 0 < b) :
    ∀ᶠ w : ℝ in atTop, 2 ≤ w /\
      (∑ p ∈ Nat.primesLE ⌊w⌋₊, (p : ℝ)⁻¹) ≤ w ^ b /\
      w ^ (-b) ≤ density (Nat.primesLE ⌊w⌋₊) := by
  let C : ℝ := 1 / 2 - log (log 2) + 2 * Erdos687H3P1.Mertens.CM / log 2
  have db := (Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop).def
    (by linarith : 0 < b / 4)
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (4 * C / b), db] with w hw hC hl
  let W := ⌊w⌋₊
  let F := Nat.primesLE W
  let S := ∑ p ∈ F, (p : ℝ)⁻¹
  have hwp : 0 < w := by linarith
  have hW : 2 ≤ W := Nat.le_floor hw
  have hWp : (0 : ℝ) < W := by exact_mod_cast (show 0 < W by omega)
  have hlW : 0 < log W := Real.log_pos (by exact_mod_cast (show 1 < W by omega))
  have hl2 : 0 < log 2 := Real.log_pos (by norm_num)
  have da : F = insert 2 ((Ioc 2 W).filter Nat.Prime) := by
    ext p
    have au : p.Prime -> 2 ≤ p := Nat.Prime.two_le
    simp only [F, Nat.mem_primesLE, mem_insert, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨hpW, hp⟩
      rcases eq_or_lt_of_le (au hp) with he | hlt
      · exact Or.inl he.symm
      · exact Or.inr ⟨⟨hlt, hpW⟩, hp⟩
    · rintro (rfl | ⟨⟨_, h⟩, hp⟩)
      · exact ⟨hW, Nat.prime_two⟩
      · exact ⟨h, hp⟩
  have hS : S ≤ C + log (log w) := by
    have h := Erdos687H3P1.Mertens.sum_inv_p_Ioc_le (A := 2) (B := W) (by omega) hW
    push_cast at h
    rw [log_div hlW.ne' hl2.ne'] at h
    dsimp [S]
    rw [da, sum_insert (by simp)]
    have hlogle := log_le_log hlW (log_le_log hWp (Nat.floor_le hwp.le))
    dsimp [C]
    linarith
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => by positivity
  have hC' : 4 * C ≤ log w * b := (div_le_iff₀ hb).mp hC
  have hl' : log (log w) ≤ (b / 4) * log w := by
    have hh : log (log w) ≤ |log (log w)| := le_abs_self _
    apply hh.trans
    simpa [Function.comp_def, Real.norm_eq_abs, abs_of_nonneg (log_nonneg (by linarith : 1 ≤ w))] using hl
  have oh : 2 * S ≤ log w * b := by linarith
  refine ⟨hw, ?_, ?_⟩
  · rw [rpow_def_of_pos hwp]
    linarith [Real.add_one_le_exp (log w * b)]
  · have hVp : 0 < density F := cb fun p hp => (Nat.mem_primesLE.mp hp).2
    have fl : (density F)⁻¹ ≤ exp (2 * S) := by
      unfold density
      rw [← Finset.prod_inv_distrib, show 2 * S = ∑ p ∈ F, 2 * (p : ℝ)⁻¹ by exact mul_sum .., exp_sum]
      apply Finset.prod_le_prod (fun p _ => by
        have hp : (0 : ℝ) < p := by
          exact_mod_cast (Nat.prime_of_mem_primesLE (n := W) ‹p ∈ F›).pos
        have hp1 : (1 : ℝ) < p := by
          exact_mod_cast (Nat.prime_of_mem_primesLE (n := W) ‹p ∈ F›).one_lt
        exact inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀ hp1.le)))
      exact fun p hp => Erdos687H3P1.Mertens.one_sub_inv_inv_le_exp_two (Nat.two_le_of_mem_primesLE hp)
    rw [rpow_neg hwp.le, rpow_def_of_pos hwp]
    have h := fl.trans (exp_le_exp.mpr oh)
    simpa using inv_anti₀ (inv_pos.mpr hVp) h
lemma kh (N y r : ℕ) :
    (ct (range N) (Nat.primesLE y) r).card =
      Erdos687H3P1.BrunSieve.sievedCount N y (fun _ => r + 1) := by
  unfold Erdos687H3P1.BrunSieve.sievedCount
  apply Finset.card_bij (fun i _ => i + 1)
  · intro j hj
    obtain ⟨hj, hs⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, mem_range.mp hj⟩, fun p hp hpr he => ?_⟩
    exact hs p (Nat.mem_primesLE.mpr ⟨hp, hpr⟩) (Nat.ModEq.add_right_cancel' 1 he)
  · intro i _ j _ he
    omega
  · intro j hj
    obtain ⟨hj, hs⟩ := mem_filter.mp hj
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hj
    refine ⟨j - 1, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, by omega⟩
    intro p hp he
    obtain ⟨hpW, hpr⟩ := Nat.mem_primesLE.mp hp
    apply hs p hpW hpr
    simpa only [Nat.sub_add_cancel hlo] using he.add_right 1
lemma jj (γ e A : ℝ) (hγ : 0 < γ) (he : 0 < e) (hA : 0 ≤ A) :
    ∀ᶠ w : ℝ in atTop, ∀ N : ℕ, w ^ γ ≤ (N : ℝ) ->
      ((exceptional (Nat.primesLE ⌊w⌋₊) N e).card : ℝ) ≤
        (aa (Nat.primesLE ⌊w⌋₊) : ℝ) * w ^ (-A) := by
  open Erdos687H3P1.BrunSieve in
  let s : ℝ := max (sBrun : ℝ) (max 1 (4 * log (cBrun / (e / 2))))
  have hs : (Erdos687H3P1.BrunSieve.sBrun : ℝ) ≤ s := le_max_left _ _
  have hs1 : 1 ≤ s := (le_max_left _ _).trans (le_max_right _ _)
  let b : ℝ := min 1 γ / (2 * s)
  have hb : 0 < b := div_pos (lt_min zero_lt_one hγ) (by linarith)
  have hb1 : b ≤ 1 := (div_le_iff₀ (by linarith : 0 < 2 * s)).mpr
    (by linarith [min_le_left (1 : ℝ) γ])
  have hbγ : b ≤ γ := (div_le_iff₀ (by linarith : 0 < 2 * s)).mpr
    ((min_le_right (1 : ℝ) γ).trans (by nlinarith))
  have hbs : b * s ≤ γ := by dsimp [b]; field_simp; linarith [min_le_right (1 : ℝ) γ]
  have hcut : Erdos687H3P1.BrunSieve.cBrun * exp (-s / 4) ≤ e / 2 := by
    have hc := Erdos687H3P1.BrunSieve.cBrun_pos
    have hep : 0 < e / 2 := by positivity
    have hh : log (Erdos687H3P1.BrunSieve.cBrun / (e / 2)) ≤ s / 4 := by
      have hh := (le_max_right (1 : ℝ) (4 * log (Erdos687H3P1.BrunSieve.cBrun / (e / 2)))).trans
        (le_max_right (Erdos687H3P1.BrunSieve.sBrun : ℝ) _)
      change 4 * log (Erdos687H3P1.BrunSieve.cBrun / (e / 2)) ≤ s at hh
      linarith
    have hh' : exp (-s / 4) ≤ exp (-log (Erdos687H3P1.BrunSieve.cBrun / (e / 2))) :=
      exp_le_exp.mpr (by linarith)
    rw [exp_neg (log _), exp_log (div_pos hc hep)] at hh'
    have h := mul_le_mul_of_nonneg_left hh' hc.le
    have heq : Erdos687H3P1.BrunSieve.cBrun * (Erdos687H3P1.BrunSieve.cBrun / (e / 2))⁻¹ = e / 2 := by
      field_simp
    linarith
  have ht := (isLittleO_log_rpow_atTop (show 0 < b / 32 by positivity)).def
    (show 0 < (e / 4) / (A + 1) by positivity)
  have ht' := (tendsto_rpow_atTop (show 0 < b / 32 by positivity)).eventually_ge_atTop
    (4 * (2 + log 2) / e)
  filter_upwards [jv (b / 32) (by positivity),
    (tendsto_rpow_atTop (show 0 < b / 2 by positivity)).eventually_ge_atTop 17,
    (tendsto_rpow_atTop (show 0 < b / 4 by positivity)).eventually_ge_atTop 2, ht, ht']
    with w hw hy1 hy2 db hex N hN
  obtain ⟨hw, ir, mj⟩ := hw
  have hwp : 0 < w := by linarith
  have hw1 : 1 ≤ w := by linarith
  let y := ⌊w ^ b⌋₊
  let F := Nat.primesLE y
  let Q := Nat.primesLE ⌊w⌋₊
  let G := Q \ F
  have hy : w ^ (b / 2) ≤ (y : ℝ) := by
    have hh : w ^ b < (y : ℝ) + 1 := Nat.lt_floor_add_one (w ^ b)
    have hsq : w ^ b = (w ^ (b / 2)) ^ 2 := by
      rw [← rpow_natCast, ← rpow_mul hwp.le]; congr 1; norm_num
    rw [hsq] at hh
    nlinarith [sq_nonneg (w ^ (b / 2) - 1)]
  have hy16 : 16 ≤ y := by exact_mod_cast (by linarith : (16 : ℝ) ≤ y)
  have hFQ : F ⊆ Q := Nat.primesLE_mono (Nat.floor_mono (by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hw1 hb1))
  have hFG : Disjoint F G := Finset.disjoint_sdiff
  have hun : F ∪ G = Q := Finset.union_sdiff_of_subset hFQ
  have hF : ∀ p ∈ F, p.Prime := fun p hp => Nat.prime_of_mem_primesLE hp
  have hG : ∀ p ∈ G, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1
  have hNy : (y : ℝ) ^ s ≤ N := by
    have hy' : (y : ℝ) ≤ w ^ b := Nat.floor_le (rpow_nonneg hwp.le _)
    calc
      _ ≤ (w ^ b) ^ s := rpow_le_rpow (Nat.cast_nonneg _) hy' (by linarith)
      _ = w ^ (b * s) := (rpow_mul hwp.le _ _).symm
      _ ≤ _ := (rpow_le_rpow_of_exponent_le hw1 hbs).trans hN
  have hN0 : (0 : ℝ) < N := (rpow_pos_of_pos hwp _).trans_le hN
  let t : ℝ := w ^ (b / 16) / N
  have ht0 : 0 < t := div_pos (rpow_pos_of_pos hwp _) hN0
  have hpg p (hp : p ∈ G) : w ^ (b / 2) ≤ (p : ℝ) := by
    apply hy.trans
    exact_mod_cast (le_of_not_ge (fun hh => (mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨hh, hG p hp⟩)))
  have htG p (hp : p ∈ G) : t * ((N : ℝ) / p + 1) ≤ 1 := by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hG p hp).pos
    have qs : 2 * w ^ (b / 16) ≤ w ^ (b / 2) := by
      calc
        _ ≤ w ^ (b / 4) * w ^ (b / 16) := by gcongr
        _ ≤ _ := by rw [← rpow_add hwp]; exact rpow_le_rpow_of_exponent_le hw1 (by linarith)
    have h1 := (div_le_iff₀ hp0).mpr (show w ^ (b / 16) ≤ (1 / 2) * (p : ℝ) by
      linarith [qs.trans (hpg p hp)])
    have h2 := (div_le_iff₀ hN0).mpr (show w ^ (b / 16) ≤ (1 / 2) * (N : ℝ) by
      linarith [qs.trans ((rpow_le_rpow_of_exponent_le hw1 (by linarith : b / 2 ≤ γ)).trans hN)])
    have heq : t * ((N : ℝ) / p + 1) = w ^ (b / 16) / p + w ^ (b / 16) / N := by
      dsimp [t]; field_simp
    linarith
  have hvar : t ^ 2 * (∑ p ∈ G, ((N : ℝ) / p + 1) * ((N : ℝ) / p)) ≤ 2 := by
    have qw : ∀ p ∈ G, ((N : ℝ) / p + 1) ≤ (N : ℝ) / w ^ (b / 2) + 1 := by
      intro p hp
      gcongr
      exact hpg p hp
    have ir' : ∑ p ∈ G, (p : ℝ)⁻¹ ≤ w ^ (b / 32) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (fun _ hp => (mem_sdiff.mp hp).1)
        (fun _ _ _ => by positivity)).trans ir
    let B : ℝ := (N : ℝ) / w ^ (b / 2) + 1
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hh : (∑ p ∈ G, ((N : ℝ) / p + 1) * ((N : ℝ) / p)) ≤
        (B * N) * (∑ p ∈ G, (p : ℝ)⁻¹) := by
      rw [mul_sum]
      apply sum_le_sum
      intro p hp
      rw [mul_assoc, ← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (qw p hp) (by positivity)
    calc
      _ ≤ t ^ 2 * (B * N * w ^ (b / 32)) :=
        mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left ir'
          (mul_nonneg hB hN0.le))) (sq_nonneg t)
      _ = w ^ (b / 8 + b / 32) / w ^ (b / 2) + w ^ (b / 8 + b / 32) / N := by
        dsimp [t, B]
        rw [rpow_add hwp, show w ^ (b / 8) = (w ^ (b / 16)) ^ 2 by
          rw [← rpow_natCast, ← rpow_mul hwp.le]; congr 1; norm_num; ring]
        field_simp
      _ ≤ 1 + 1 := by
        apply add_le_add
        · rw [div_le_one (rpow_pos_of_pos hwp _)]
          exact rpow_le_rpow_of_exponent_le hw1 (by linarith)
        · rw [div_le_one hN0]
          exact (rpow_le_rpow_of_exponent_le hw1 (by linarith : b / 8 + b / 32 ≤ γ)).trans hN
      _ = 2 := by norm_num
  have zr r (hr : r ∈ range (aa F)) :
      |((ct (range N) F r).card : ℝ) - N * density F| ≤ (e / 2) * (N * density F) := by
    rw [kh]
    have hh := Erdos687H3P1.BrunSieve.brun_sieve_two_sided hy16 hs hNy (fun _ => r + 1)
    have hv : Erdos687H3P1.BrunSieve.Vprod y = density F := by
      simp [Erdos687H3P1.BrunSieve.Vprod, density, F, Nat.primesLE_eq_filter_range]
    rw [hv] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hcut
      (mul_nonneg hN0.le (cb hF).le))
  have zn : (e / 2) * w ^ (b / 32) ≤ t * ((e / 2) * (N * density Q)) := by
    have hh : w ^ (b / 32) = w ^ (b / 16) * w ^ (-(b / 32)) := by
      rw [← rpow_add hwp]; congr 1; ring
    have ht' : t * N = w ^ (b / 16) := by dsimp [t]; field_simp
    rw [hh, show t * ((e / 2) * (N * density Q)) = (e / 2) * ((t * N) * density Q) by ring, ht']
    gcongr
  have db' : log w ≤ (e / 4 / (A + 1)) * w ^ (b / 32) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (log_nonneg hw1),
      abs_of_nonneg (rpow_nonneg hwp.le _)] using db
  have db'' := (le_div_iff₀ (by positivity : 0 < A + 1)).mp (show
      log w ≤ ((e / 4) * w ^ (b / 32)) / (A + 1) by
        simpa only [div_mul_eq_mul_div] using db')
  have hex' := (div_le_iff₀ he).mp hex
  have abq : 2 * exp (t ^ 2 * ∑ p ∈ G, ((N : ℝ) / p + 1) * ((N : ℝ) / p) -
      t * ((e / 2) * (N * density Q))) ≤ w ^ (-A) := by
    nth_rw 1 [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [← exp_add, rpow_def_of_pos hwp]
    apply exp_le_exp.mpr
    linarith [log_nonneg hw1]
  have h := lb hFG hF hG N e t ht0 htG zr
  rw [hun] at h
  exact h.trans (mul_le_mul_of_nonneg_left abq (Nat.cast_nonneg _))
lemma od {r b : ℕ} (F : Fs ℕ) (hF : ∀ p ∈ F, p.Prime) :
    r ≡ b [MOD aa F] ↔ ∀ p ∈ F, r ≡ b [MOD p] := by
  constructor
  · intro h p hp
    exact h.of_dvd (Finset.dvd_prod_of_mem id hp)
  · induction F using Finset.induction_on with
    | empty => intro _; simp [aa, Nat.ModEq, Nat.mod_one]
    | @insert p F hpF ih =>
      have hp := hF p (mem_insert_self _ _)
      have hF' : ∀ q ∈ F, q.Prime := fun q hq => hF q (mem_insert_of_mem hq)
      have bl : p.Coprime (aa F) := by
        unfold aa
        rw [Nat.coprime_prod_right_iff]
        exact fun q hq => (Nat.coprime_primes hp (hF' q hq)).mpr (fun he => hpF (he ▸ hq))
      rw [show aa (insert p F) = p * aa F by simp [aa, hpF],
        ← Nat.modEq_and_modEq_iff_modEq_mul bl]
      exact fun h => ⟨h p (mem_insert_self _ _), ih hF' (fun q hq => h q (mem_insert_of_mem hq))⟩
def cl (m d b s : ℕ) : ℕ :=
  (((b : Zm m) - (s : Zm m)) * (d : Zm m)⁻¹).val
lemma ok {m d b s : ℕ} (hm : 0 < m) : cl m d b s < m := by
  let _ : NeZero m := ⟨hm.ne'⟩
  exact ZMod.val_lt _
lemma ew {m d b s j : ℕ} (hm : 0 < m) (bl : d.Coprime m) :
    j ≡ cl m d b s [MOD m] ↔ s + d * j ≡ b [MOD m] := by
  let _ : NeZero m := ⟨hm.ne'⟩
  simp only [← ZMod.natCast_eq_natCast_iff, cl, ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_mul]
  have hi := ZMod.mul_inv_of_unit (d : Zm m) ((ZMod.isUnit_iff_coprime d m).mpr bl)
  constructor
  · intro h
    calc
      _ = (s : Zm m) + ((d : Zm m) * (d : Zm m)⁻¹) * ((b : Zm m) - (s : Zm m)) := by rw [h]; ring
      _ = _ := by rw [hi]; ring
  · intro h
    calc
      (j : Zm m) = (d : Zm m) * (j : Zm m) * (d : Zm m)⁻¹ := by
        calc
          _ = (j : Zm m) * ((d : Zm m) * (d : Zm m)⁻¹) := by simp [hi]
          _ = _ := by ring
      _ = _ := by rw [← h]; ring
lemma ow {m d b s s' : ℕ} (hm : 0 < m) (bl : d.Coprime m)
    (h : cl m d b s = cl m d b s') : s ≡ s' [MOD m] := by
  have h1 := (ew (s := s) hm bl).mp (Nat.ModEq.refl (cl m d b s))
  have h2 := (ew (s := s') hm bl).mp (Nat.ModEq.refl (cl m d b s'))
  rw [← h] at h2
  exact Nat.ModEq.add_right_cancel' _ (h1.trans h2.symm)
lemma gf {F : Fs ℕ} {d b N : ℕ} {e B : ℝ}
    (hm : 0 < aa F) (hd : aa F ≤ d) (bl : d.Coprime (aa F))
    (_hB : 0 ≤ B) (h : ((exceptional F N e).card : ℝ) ≤ (aa F : ℝ) * B) :
    (((range d).filter fun s => cl (aa F) d b s ∈ exceptional F N e).card : ℝ) ≤
      2 * (d : ℝ) * B := by
  let M := aa F
  let E := exceptional F N e
  have cr : ((range d).filter (fun s => cl M d b s ∈ E)).card ≤
      d / M * E.card + E.card := by
    have hh := Finset.card_le_card_of_injOn
      (s := (range d).filter (fun s => cl M d b s ∈ E))
      (t := range (d / M + 1) ×ˢ E) (fun s => (s / M, cl M d b s))
      (fun s hs => mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hs).1).le)), (mem_filter.mp hs).2⟩)
      (by
        intro s hs s' hs' he
        have h1 := congrArg Prod.fst he
        have h2 := ow hm bl (congrArg Prod.snd he)
        change s / M = s' / M at h1
        change s % M = s' % M at h2
        exact (Nat.mod_add_div s M).symm.trans
          ((congrArg₂ (fun a b => a + M * b) h2 h1).trans (Nat.mod_add_div s' M)))
    simpa [add_mul] using hh
  have hMR : (0 : ℝ) < M := by exact_mod_cast hm
  have lw : ((d / M : ℕ) : ℝ) + 1 ≤ 2 * (d : ℝ) / M := by
    rw [le_div_iff₀ hMR, add_mul, one_mul, ← Nat.cast_mul]
    have h₁ : ((d / M * M : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.div_mul_le_self d M
    have h₂ : (M : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  calc
    _ ≤ (((d / M : ℕ) : ℝ) + 1) * (E.card : ℝ) := by
      rw [add_mul, one_mul, ← Nat.cast_mul, ← Nat.cast_add]
      exact_mod_cast cr
    _ ≤ (2 * (d : ℝ) / M) * ((M : ℝ) * B) :=
      mul_le_mul lw h (Nat.cast_nonneg _) (by positivity)
    _ = _ := by field_simp
def cj (F : Fs ℕ) (Y : ℕ) (a : ℕ -> ℕ) (d : ℕ) : ℕ :=
  ((Icc 1 Y).filter fun n =>
    (∀ p ∈ d.primeFactors, n ≡ a p [MOD p]) /\ ∀ p ∈ F, ¬ n ≡ a p [MOD p]).card
lemma jw {F : Fs ℕ} {Y q d h h₀ q₀ b s : ℕ} {a : ℕ -> ℕ}
    (hF : ∀ p ∈ F, p.Prime) (hq : Squarefree q) (hd : Squarefree d)
    (hqd : q.Coprime d) (hh : 1 ≤ h) (hhq : h ≤ q) (hs : s < d)
    (hqa : ∀ p ∈ q.primeFactors, h ≡ a p [MOD p])
    (hda : ∀ p ∈ d.primeFactors, h + q * s ≡ a p [MOD p])
    (hq₀ : q ≡ q₀ [MOD aa F]) (hh₀ : h ≡ h₀ [MOD aa F])
    (cm : ∀ p ∈ F, h₀ + q₀ * b ≡ a p [MOD p])
    (qh : q₀.Coprime (aa F)) (hdcop : d.Coprime (aa F))
    {J₁ J₂ : ℕ} (hJ₁ : (J₁ : ℝ) ≤ (Y : ℝ) / ((q : ℝ) * d))
    (hJ₂ : (Y : ℝ) / ((q : ℝ) * d) ≤ (J₂ : ℝ)) :
    let r := cl (aa F) d b s
    (ct (range J₁) F r).card ≤ cj F Y a (q * d) /\
      cj F Y a (q * d) ≤ (ct (range J₂) F r).card := by
  intro r
  have hM := bz hF
  have fm (k n : ℕ) (hk : Squarefree k) :
      n ≡ (h + q * s) [MOD k] ↔ ∀ p ∈ k.primeFactors, n ≡ (h + q * s) [MOD p] := by
    have heq : aa k.primeFactors = k := by
      unfold aa
      exact Nat.prod_primeFactors_of_squarefree hk
    simpa only [heq] using (od (r := n) (b := h + q * s)
      k.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp))
  have ey p (hp : p ∈ (q * d).primeFactors) : h + q * s ≡ a p [MOD p] := by
    rw [hqd.primeFactors_mul] at hp
    rcases mem_union.mp hp with hp | hp
    · have hq0 := (Nat.dvd_of_mem_primeFactors hp).modEq_zero_nat
      simpa using (Nat.ModEq.refl h).add (hq0.mul_right s) |>.trans (by simpa using hqa p hp)
    · exact hda p hp
  have hbig n : (∀ p ∈ (q * d).primeFactors, n ≡ a p [MOD p]) ↔
      n ≡ (h + q * s) [MOD q * d] := by
    rw [fm (q * d) n (Nat.squarefree_mul hqd |>.mpr ⟨hq, hd⟩)]
    exact ⟨fun g p hp => (g p hp).trans (ey p hp).symm,
      fun g p hp => (g p hp).trans (ey p hp)⟩
  let f := fun j => h + q * s + (q * d) * j
  have iz : 0 < h + q * s := by omega
  have uu : h + q * s ≤ q * d := by
    have ht := Nat.mul_le_mul_left q (Nat.succ_le_of_lt hs)
    rw [Nat.mul_succ] at ht
    omega
  have cm' j p (hp : p ∈ F) : f j ≡ a p [MOD p] ↔ j ≡ r [MOD p] := by
    have lw : p ∣ aa F := Finset.dvd_prod_of_mem id hp
    have hcq : q₀.Coprime p := qh.coprime_dvd_right lw
    have hcd : d.Coprime p := hdcop.coprime_dvd_right lw
    have hqr := (ZMod.natCast_eq_natCast_iff q q₀ p).mpr (hq₀.of_dvd lw)
    have hhr := (ZMod.natCast_eq_natCast_iff h h₀ p).mpr (hh₀.of_dvd lw)
    have hba := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (cm p hp)
    have hr := (ew (s := s) hM hdcop).mp (Nat.ModEq.refl r)
    have hr' := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (hr.of_dvd lw)
    simp only [Nat.cast_add, Nat.cast_mul] at hba hr'
    let _ : Fact p.Prime := ⟨hF p hp⟩
    have hcqn : (q₀ : Zm p) ≠ 0 := ((ZMod.isUnit_iff_coprime q₀ p).mpr hcq).ne_zero
    have hcdn : (d : Zm p) ≠ 0 := ((ZMod.isUnit_iff_coprime d p).mpr hcd).ne_zero
    simp only [← ZMod.natCast_eq_natCast_iff, f, Nat.cast_add, Nat.cast_mul, hqr, hhr, ← hba, ← hr']
    constructor
    · intro he
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (_ : (q₀ : Zm p) * d * ((j : Zm p) - (r : Zm p)) = 0)).resolve_left
        (mul_ne_zero hcqn hcdn)
      linear_combination he
    · intro he
      rw [he]; ring
  have mj : 0 < (q : ℝ) * d := by
    exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hq.ne_zero)
      (by exact_mod_cast Nat.pos_of_ne_zero hd.ne_zero)
  have hlo : q * d * J₁ ≤ Y := by
    have h := (le_div_iff₀ mj).mp hJ₁
    exact_mod_cast (show (q : ℝ) * d * J₁ ≤ Y by linarith)
  have hhi : Y ≤ q * d * J₂ := by
    have h := (div_le_iff₀ mj).mp hJ₂
    exact_mod_cast (show (Y : ℝ) ≤ (q : ℝ) * d * J₂ by linarith)
  let A := ct (range J₁) F r
  let B := ct (range J₂) F r
  let E := (Icc 1 Y).filter fun n => (∀ p ∈ (q * d).primeFactors, n ≡ a p [MOD p]) /\
    ∀ p ∈ F, ¬ n ≡ a p [MOD p]
  have xe : ∀ j ∈ A, f j ∈ E := by
    intro j hj
    obtain ⟨hj, hjs⟩ := mem_filter.mp hj
    have tn := Nat.mul_le_mul_left (q * d) (mem_range.mp hj)
    rw [Nat.mul_succ] at tn
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩,
      hbig _ |>.mpr ?_, fun p hp h => hjs p hp ((cm' j p hp).mp h)⟩
    simp [f, Nat.ModEq]
  have hfinj : Function.Injective f := by
    intro i j he
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.pos_of_ne_zero hq.ne_zero)
      (Nat.pos_of_ne_zero hd.ne_zero)) (Nat.add_left_cancel he)
  refine ⟨Finset.card_le_card_of_injOn f xe hfinj.injOn, ?_⟩
  have cz : E ⊆ B.image f := by
    intro n hn
    obtain ⟨hnt, hnp, hns⟩ := mem_filter.mp hn
    have hn' := (hbig n).mp hnp
    have ef : 0 < q * d := Nat.mul_pos (Nat.pos_of_ne_zero hq.ne_zero) (Nat.pos_of_ne_zero hd.ne_zero)
    have hns0 : h + q * s ≤ n := by
      by_contra! hcontra
      have hnr : n < q * d := hcontra.trans_le uu
      by_cases he : h + q * s = q * d
      · have : n % (q * d) = 0 := by
          change n % (q * d) = (h + q * s) % (q * d) at hn'
          simpa [he] using hn'
        rw [Nat.mod_eq_of_lt hnr] at this
        have := (mem_Icc.mp hnt).1
        omega
      · have hst : h + q * s < q * d := lt_of_le_of_ne uu he
        change n % (q * d) = (h + q * s) % (q * d) at hn'
        rw [Nat.mod_eq_of_lt hnr, Nat.mod_eq_of_lt hst] at hn'
        omega
    obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hns0).mp hn'.symm
    have hnj : n = f j := by dsimp [f]; omega
    refine mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, hnj.symm⟩
    · by_contra! hle
      have := Nat.mul_le_mul_left (q * d) hle
      have := (mem_Icc.mp hnt).2
      dsimp [f] at hnj
      omega
    · intro p hp h
      exact hns p hp (hnj ▸ (cm' j p hp).mpr h)
  exact (card_le_card cz).trans (card_image_le)
lemma ov {e x H J V n l u : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hx : x ≤ e)
    (hH : 0 ≤ H) (hV : 0 ≤ V) (hH' : 1 ≤ e * H)
    (hJ₁ : H ≤ J) (hJ₂ : J ≤ (1 + x) * H)
    (hl : H - 1 ≤ l) (hu : u ≤ (1 + x) * H + 1)
    (hlo : (1 - e) * l * V ≤ n) (hhi : n ≤ (1 + e) * u * V) :
    |n - J * V| ≤ 5 * e * (J * V) := by
  have hLo : (1 - 2 * e) * H * V ≤ n := by
    refine le_trans ?_ hlo
    apply mul_le_mul_of_nonneg_right _ hV
    have hh := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ 1 - e)
    nlinarith
  have hHi : n ≤ (1 + 5 * e) * H * V := by
    refine hhi.trans (mul_le_mul_of_nonneg_right ?_ hV)
    have h1 := mul_le_mul_of_nonneg_right hx hH
    have h2 : u ≤ (1 + 2 * e) * H := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 + e)
    have h4 : e * e ≤ e := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h4 hH]
  have hJV : H * V ≤ J * V := mul_le_mul_of_nonneg_right hJ₁ hV
  have hhJV : J * V ≤ (1 + e) * H * V := by
    apply mul_le_mul_of_nonneg_right _ hV
    exact hJ₂.trans (by gcongr)
  have heJV := mul_le_mul_of_nonneg_left hJV he.le
  rw [abs_le]
  constructor <;> linarith
lemma oi {F : Fs ℕ} {Y q₀ h₀ b d p : ℕ} {a : ℕ -> ℕ}
    {x e H B : ℝ} (hF : ∀ t ∈ F, t.Prime)
    (hd : Squarefree d) (hp : p ∈ d.primeFactors)
    (hM : aa F ≤ d) (hdM : d.Coprime (aa F)) (hqM : q₀.Coprime (aa F))
    (cm : ∀ t ∈ F, h₀ + q₀ * b ≡ a t [MOD t])
    (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hx : x ≤ e)
    (hH : 0 ≤ H) (hH' : 1 ≤ e * H)
    (hlo : ((exceptional F ⌊H⌋₊ e).card : ℝ) ≤ (aa F : ℝ) * B)
    (hhi : ((exceptional F ⌈(1 + x) * H⌉₊ e).card : ℝ) ≤ (aa F : ℝ) * B) :
    ∃ T : Fs ℤ, (T.card : ℝ) ≤ 4 * (d : ℝ) * B /\
      ∀ (q h : ℕ), Squarefree q -> q.Coprime d -> 1 ≤ h -> h ≤ q ->
      (∀ t ∈ q.primeFactors, h ≡ a t [MOD t]) ->
      q ≡ q₀ [MOD aa F] -> h ≡ h₀ [MOD aa F] ->
      H ≤ (Y : ℝ) / ((q : ℝ) * d) -> (Y : ℝ) / ((q : ℝ) * d) ≤ (1 + x) * H ->
      |(cj F Y a (q * d) : ℝ) - ((Y : ℝ) / ((q : ℝ) * d)) * density F| ≤
        5 * e * (((Y : ℝ) / ((q : ℝ) * d)) * density F) \/
      ∃ s ∈ T, (h : Zm p) = (a p : Zm p) - (s : Zm p) * (q : Zm p) := by
  let Ls := (range d).filter fun s => cl (aa F) d b s ∈ exceptional F ⌊H⌋₊ e
  let Us := (range d).filter fun s => cl (aa F) d b s ∈ exceptional F ⌈(1 + x) * H⌉₊ e
  let T := (Ls ∪ Us).image (fun s : ℕ => (s : ℤ))
  refine ⟨T, ?_, ?_⟩
  · have hl := gf (b := b) (bz hF) hM hdM hB hlo
    have hu := gf (b := b) (bz hF) hM hdM hB hhi
    have cr : (T.card : ℝ) ≤ (Ls.card : ℝ) + Us.card := by
      exact_mod_cast (card_image_le (s := Ls ∪ Us) (f := fun s : ℕ => (s : ℤ))).trans (card_union_le Ls Us)
    exact cr.trans (by linarith [show (Ls.card : ℝ) ≤ _ from hl, show (Us.card : ℝ) ≤ _ from hu])
  · intro q h hq hqd hh hhq hqa hq₀ hh₀ hjlo hjhi
    obtain ⟨a₀, ha₀⟩ := Erdos687H3P1.BrunSieve.exists_crt_residue
      (D := d.primeFactors) (fun _ hp => Nat.prime_of_mem_primeFactors hp) a
    let s := cl d q a₀ h
    have ef : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
    have hs : s < d := ok ef
    have hsa : ∀ t ∈ d.primeFactors, h + q * s ≡ a t [MOD t] := by
      intro t ht
      have h := (ew (s := h) ef hqd).mp (Nat.ModEq.refl s)
      have ha := (ha₀ a₀).mpr (Nat.ModEq.refl a₀) t ht
      exact (h.of_dvd (Nat.dvd_of_mem_primeFactors ht)).trans ha
    by_cases hT : s ∈ Ls ∪ Us
    · right
      refine ⟨(s : ℤ), mem_image_of_mem _ hT, ?_⟩
      have hh := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (hsa p hp)
      push_cast at hh ⊢
      linear_combination hh
    · left
      let r := cl (aa F) d b s
      have hr : r < aa F := ok (bz hF)
      have good (N : ℕ) (hn : r ∉ exceptional F N e) :
          |((ct (range N) F r).card : ℝ) - (N : ℝ) * density F| ≤ e * ((N : ℝ) * density F) := by
        exact le_of_not_gt fun h => hn (mem_filter.mpr ⟨mem_range.mpr hr, h⟩)
      have gl := good ⌊H⌋₊ (fun h => hT (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hs, h⟩)))
      have gu := good ⌈(1 + x) * H⌉₊ (fun h => hT (mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr hs, h⟩)))
      have hc := jw hF hq hd hqd hh hhq hs hqa hsa hq₀ hh₀ cm hqM hdM
        ((Nat.floor_le hH).trans hjlo) (hjhi.trans (Nat.le_ceil _))
      have hc1 : ((ct (range ⌊H⌋₊) F r).card : ℝ) ≤ cj F Y a (q * d) := by exact_mod_cast hc.1
      have hc2 : (cj F Y a (q * d) : ℝ) ≤ (ct (range ⌈(1 + x) * H⌉₊) F r).card := by exact_mod_cast hc.2
      have hceil : (⌈(1 + x) * H⌉₊ : ℝ) ≤ (1 + x) * H + 1 := by
        have h0 : 0 ≤ (1 + x) * H := by linarith [hjlo.trans hjhi]
        exact (Nat.ceil_lt_add_one h0).le
      exact ov (l := (⌊H⌋₊ : ℝ)) he he1 hx hH (cb hF).le hH' hjlo hjhi
        (by linarith [Nat.lt_floor_add_one H]) hceil
        (by linarith [(abs_le.mp gl).1]) (by linarith [(abs_le.mp gu).2])
lemma nw {ι κ υ : Type*} (P : Fs ι) (C : Fs κ) (U : Fs υ)
    (hP : P.Nonempty) (hU : U.Nonempty) (W : ι -> κ -> υ -> Prop) {β : ℝ} (hβ : 0 < β)
    (h : β * ((P.card : ℝ) * C.card) * U.card ≤
      ((((P ×ˢ C) ×ˢ U).filter fun t => W t.1.1 t.1.2 t.2).card : ℝ)) :
    ∃ u ∈ U, ∃ D ⊆ C, β / 2 * (C.card : ℝ) ≤ (D.card : ℝ) /\
      ∀ q ∈ D, β / 2 * (P.card : ℝ) ≤ ((P.filter fun p => W p q u).card : ℝ) := by
  let V := fun u => (P ×ˢ C).filter fun t => W t.1 t.2 u
  let f := fun u => (V u).card
  have kn : (((P ×ˢ C) ×ˢ U).filter fun t => W t.1.1 t.1.2 t.2).card = ∑ u ∈ U, f u := by
    rw [card_filter, sum_product, sum_comm]
    simp only [f, V, card_filter]
  rw [kn, Nat.cast_sum] at h
  have h' : (∑ u ∈ U, β * ((P.card : ℝ) * C.card)) ≤ ∑ u ∈ U, (f u : ℝ) := by
    rwa [sum_const, nsmul_eq_mul, mul_comm (U.card : ℝ)]
  obtain ⟨u, hu, hfu⟩ := Finset.exists_le_of_sum_le hU h'
  let n := fun q => (P.filter fun p => W p q u).card
  have hs : f u = ∑ q ∈ C, n q := by
    simp only [f, V, n, card_filter, sum_product]
    exact sum_comm
  rw [hs, Nat.cast_sum] at hfu
  let D := C.filter fun q => β / 2 * (P.card : ℝ) ≤ (n q : ℝ)
  have hDp : D ⊆ C := filter_subset _ _
  refine ⟨u, hu, D, hDp, ?_, fun q hq => (mem_filter.mp hq).2⟩
  have hle : (∑ q ∈ C, (n q : ℝ)) ≤ (D.card : ℝ) * P.card + C.card * (β / 2 * P.card) := by
    calc
      _ ≤ ∑ q ∈ C, ((if q ∈ D then (P.card : ℝ) else 0) + β / 2 * P.card) := by
        apply sum_le_sum
        intro q hq
        have hb : (0 : ℝ) ≤ β / 2 * (P.card : ℝ) := by positivity
        split_ifs with hD
        · have hb' : (n q : ℝ) ≤ P.card := by exact_mod_cast card_filter_le _ _
          linarith
        · have gx : ¬ β / 2 * (P.card : ℝ) ≤ (n q : ℝ) := fun h => hD (mem_filter.mpr ⟨hq, h⟩)
          linarith
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hDp]
        simp [nsmul_eq_mul]
  have hp0 : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
  apply le_of_mul_le_mul_right _ hp0
  linarith
lemma kr :
    ∀ᶠ z : ℝ in atTop, let L := log z; let w := L / (log L) ^ 2
      0 < z /\ 1 ≤ log L /\ sqrt L ≤ w /\ w ≤ L /\ L ≤ w ^ 2 := by
  have ht := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).def zero_lt_one
  filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop 1,
    tendsto_log_atTop.eventually_ge_atTop 1, tendsto_log_atTop.eventually ht] with z hz hLL hL1 db
  let L := log z
  let w := L / (log L) ^ 2
  change 1 ≤ log L at hLL
  change 1 ≤ L at hL1
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have acf : 0 < log L := zero_lt_one.trans_le hLL
  have cm : log L ≤ L ^ ((1 : ℝ) / 4) := by
    change ‖log L‖ ≤ 1 * ‖L ^ ((1 : ℝ) / 4)‖ at db
    simpa [Real.norm_eq_abs, abs_of_nonneg acf.le,
      abs_of_nonneg (rpow_nonneg hL.le _)] using db
  have heq : (L ^ ((1 : ℝ) / 4)) ^ 2 = sqrt L := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hL.le]; norm_num
  have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ log L) cm 2
  rw [heq] at hsq
  have hle : sqrt L ≤ w := by
    apply (le_div_iff₀ (by positivity : 0 < (log L) ^ 2)).mpr
    calc
      _ ≤ sqrt L * sqrt L := by gcongr
      _ = L := Real.mul_self_sqrt hL.le
  exact ⟨hz, hLL, hle, div_le_self hL.le (by nlinarith), by nlinarith [sq_sqrt hL.le, sqrt_nonneg L]⟩
lemma th : Tendsto (fun z : ℝ => log z / (log (log z)) ^ 2) atTop atTop :=
  tendsto_atTop_mono' atTop (kr.mono fun _ h => h.2.2.1)
    (tendsto_sqrt_atTop.comp tendsto_log_atTop)
lemma rn {w : ℝ} (hw : 1 ≤ w) :
    (aa (Nat.primesLE ⌊w⌋₊) : ℝ) ≤ exp (w * log w) := by
  let F := Nat.primesLE ⌊w⌋₊
  have cr : (F.card : ℝ) ≤ w := by
    have h : F.card ≤ ⌊w⌋₊ := by
      dsimp [F]
      rw [Nat.primesLE_eq_filter_Ioc_zero]
      exact (card_filter_le _ _).trans (by simp)
    exact (by exact_mod_cast h : (F.card : ℝ) ≤ (⌊w⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
  unfold aa
  rw [Nat.cast_prod]
  calc
    _ ≤ ∏ _p ∈ F, w := Finset.prod_le_prod (fun p _ => Nat.cast_nonneg p) fun p hp =>
      (by exact_mod_cast Nat.le_of_mem_primesLE hp : (p : ℝ) ≤ (⌊w⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
    _ = exp ((F.card : ℝ) * log w) := by rw [prod_const, exp_nat_mul, exp_log (by linarith)]
    _ ≤ _ := exp_le_exp.mpr (mul_le_mul_of_nonneg_right cr (log_nonneg hw))
set_option maxHeartbeats 4000000 in
open OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1 in
theorem proveH4 : H4 := by
  intro K α δ β hK hα hδ hβ hβ1
  let e := min 1 δ / 16
  let γ : ℝ := 3 / 800
  let A := K + 14
  have he : 0 < e := div_pos (lt_min zero_lt_one hδ) (by norm_num)
  have he1 : e ≤ 1 := by dsimp [e]; linarith [min_le_left (1 : ℝ) δ]
  have heδ : 10 * e ≤ δ := by dsimp [e]; linarith [min_le_right (1 : ℝ) δ]
  refine ⟨β / 2, by positivity, e, he, he1, ?_⟩
  intro x hx hxe
  obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp (ji (x / 4) (by positivity))
  have htW := th
  have htWγ := (tendsto_rpow_atTop (by norm_num : 0 < γ)).comp htW
  have htZ := tendsto_exp_atTop.comp htW
  filter_upwards [kr, htW.eventually_ge_atTop (max 6 U₀),
    htWγ.eventually_ge_atTop (max 4 (1 / e)),
    htZ.eventually_ge_atTop (max 1 (2 / β)),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (1 / α),
    htW.eventually (jj γ e A (by norm_num) he (by dsimp [A]; positivity))]
    with z lu hw hγw hZw hαz hconc
  intro L Y w Z Qs M0 μ R U θ fh S C q₀ a hit ns hR hU hUK hθx hθ
    P ui hq₀ hq₀pos hC hspec bl cnt hbad
  obtain ⟨hz, hLL, ey, hwL, hLw⟩ := lu
  have hw6 : 6 ≤ w := (le_max_left _ _).trans hw
  have hw1 : 1 ≤ w := by linarith
  have gg : 0 < w := by linarith
  have wv : 0 < L := gg.trans_le hwL
  have hZge : exp w ≤ Z := by
    apply exp_le_exp.mpr
    change L / (log L) ^ 2 ≤ L / log L
    exact div_le_div_of_nonneg_left wv.le (by linarith) (by nlinarith)
  have hZ1 : 1 ≤ Z := (le_max_left _ _).trans (hZw.trans hZge)
  have hZβ : 2 / β ≤ Z := (le_max_right _ _).trans (hZw.trans hZge)
  have hZα : Z ≤ z ^ α := by
    rw [rpow_def_of_pos hz]
    apply exp_le_exp.mpr
    change L / log L ≤ L * α
    rw [div_le_iff₀ (by linarith : 0 < log L)]
    have hh := (div_le_iff₀ hα).mp hαz
    change 1 ≤ log L * α at hh
    nlinarith only [mul_le_mul_of_nonneg_left hh wv.le]
  have hMZ : (M0 : ℝ) ≤ Z := by
    apply (rn hw1).trans
    apply exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left (log_le_log gg hwL) gg.le
    have heq : w * log L = L / log L := by change L / (log L) ^ 2 * log L = _; field_simp
    exact hh.trans_eq heq
  have aaa : S / Z ^ 4 ≤ (β / 2) * (C.card : ℝ) := by
    have hS0 : 0 ≤ S := (Nat.cast_nonneg q₀).trans (hspec q₀ hq₀).2.1
    have hZ0 : 0 < Z := by linarith
    have hZ3 : Z ≤ Z ^ 3 := by
      simpa only [pow_one] using (pow_le_pow_right₀ hZ1 (show (1 : ℕ) ≤ 3 by decide))
    have hbZ : 1 ≤ β / 2 * Z ^ 3 := by
      have hh := (div_le_iff₀ hβ).mp hZβ
      have := mul_le_mul_of_nonneg_left hZ3 (by positivity : 0 ≤ β)
      linarith
    have fm := mul_le_mul_of_nonneg_right hbZ (show 0 ≤ S / Z ^ 4 by positivity)
    have heq : β / 2 * Z ^ 3 * (S / Z ^ 4) = (β / 2) * (S / Z) := by field_simp
    rw [one_mul, heq] at fm
    exact fm.trans (mul_le_mul_of_nonneg_left hC (by positivity))
  by_cases hP : P.Nonempty
  swap
  · have hPe := Finset.not_nonempty_iff_eq_empty.mp hP
    refine ⟨fun _ => ∅, C, Subset.rfl, aaa.trans ?_, by simp [hPe], by simp [hPe]⟩
    nlinarith only [mul_le_mul_of_nonneg_right hβ1 (Nat.cast_nonneg C.card : (0 : ℝ) ≤ C.card),
      (Nat.cast_nonneg C.card : (0 : ℝ) ≤ C.card)]
  have hθ0 : 0 ≤ θ := by linarith
  have hθ1 : θ ≤ 1 := hθ.trans (hxe.trans he1)
  have hUset : ui.Nonempty := hU₀ _ ((le_max_right _ _).trans (hw.trans hU)) θ hθx
  let W := fun (p q u : ℕ) => ns p q /\
    δ * (μ / ((p : ℝ) * q * u)) < |(cnt (p * q * u) : ℝ) - (cnt (p * q) : ℝ) / u|
  have hwit := nw P C ui hP hUset W hβ
  obtain ⟨u, hu, D, hDC, hDcard, hDrich⟩ := hwit (by
    convert hbad using 1
    · simp [Nat.cast_mul, mul_assoc]
    · congr 2
      ext t
      simp only [mem_filter, W])
  have hu' := (SearchCollision.mem_primeBin (gg.le.trans hU) hθ0 u).mp hu
  have um : (0 : ℝ) < u := by exact_mod_cast hu'.1.pos
  have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast hu'.1.one_lt.le
  have huUp : (u : ℝ) ≤ 2 * w ^ K := by
    exact hu'.2.2.trans (by nlinarith only [mul_le_mul_of_nonneg_right hθ1 (gg.le.trans hU),
      mul_le_mul_of_nonneg_left hUK (by norm_num : (0 : ℝ) ≤ 2)])
  have hF : ∀ t ∈ Qs, t.Prime := fun _ h => Nat.prime_of_mem_primesLE h
  have hM : 0 < M0 := bz hF
  have hv := cb hF
  obtain ⟨p₀, hp₀⟩ := hP
  have hqM : q₀.Coprime M0 := by
    change q₀.Coprime (aa Qs)
    rw [aa, Nat.coprime_prod_right_iff]
    exact fun t ht => ((bl p₀ hp₀ u hu).2 q₀ hq₀).2.2.1 t ht |>.coprime_dvd_left (dvd_mul_left q₀ p₀)
  obtain ⟨a₀, ha₀⟩ := Erdos687H3P1.BrunSieve.exists_crt_residue hF a
  let b := cl M0 q₀ a₀ (hit q₀)
  have cm : ∀ t ∈ Qs, hit q₀ + q₀ * b ≡ a t [MOD t] := by
    intro t ht
    have h := (ew (s := hit q₀) hM hqM).mp (Nat.ModEq.refl b)
    have ha := (ha₀ a₀).mpr (Nat.ModEq.refl a₀) t ht
    exact (h.of_dvd (Finset.dvd_prod_of_mem id ht)).trans ha
  have hQpos : 0 < fh := (by exact_mod_cast hq₀pos : (0 : ℝ) < q₀).trans_le (hspec q₀ hq₀).2.2.1
  have wq : 0 < R := (rpow_pos_of_pos hz α).trans_le hR
  let B : ℝ := w ^ (-A)
  have hB : 0 ≤ B := rpow_nonneg gg.le _
  have hor (p : ℕ) (hp : p ∈ P) :
      ∃ T : Fs ℤ, (T.card : ℝ) ≤ R / L ^ 6 /\
        ∀ q ∈ C, W p q u -> ∃ s ∈ T,
          (hit q : Zm p) = (a p : Zm p) - (s : Zm p) * (q : Zm p) := by
    have hp' := (SearchCollision.mem_primeBin wq.le hθ0 p).mp hp
    have adg : p ∣ p * u := dvd_mul_right p u
    have hpr : (0 : ℝ) < p := by exact_mod_cast hp'.1.pos
    have hpUp : (p : ℝ) ≤ 2 * R := hp'.2.2.trans (by nlinarith only [mul_le_mul_of_nonneg_right hθ1 wq.le])
    have hpu := (bl p hp u hu).1
    have hMle : M0 ≤ p := by
      exact_mod_cast (hMZ.trans (hZα.trans (hR.trans hp'.2.1.le)))
    have hpcm : p.Coprime M0 := by
      change p.Coprime (aa Qs)
      rw [aa, Nat.coprime_prod_right_iff]
      exact fun t ht => ((bl p hp u hu).2 q₀ hq₀).2.2.1 t ht |>.coprime_dvd_left (dvd_mul_right p q₀)
    have hucm : u.Coprime M0 := by
      change u.Coprime (aa Qs)
      rw [aa, Nat.coprime_prod_right_iff]
      intro t ht
      have htw : (t : ℝ) ≤ w :=
        (Nat.le_floor_iff gg.le).mp (Nat.le_of_mem_primesLE ht)
      exact (Nat.coprime_primes hu'.1 (hF t ht)).mpr fun heq => by
        subst t
        linarith [hu'.2.1]
    have hlen : w ^ ((3 : ℝ) / 400) ≤ (Y : ℝ) / ((p : ℝ) * q₀ * u) := by
      have hh := ((bl p hp u hu).2 q₀ hq₀).2.2.2
      have hh' := (le_div_iff₀ (log_pos (by linarith : 1 < w))).mp hh
      have hhpos : 0 < log ((Y : ℝ) / ((p : ℝ) * q₀ * u)) := by
        have := log_pos (by linarith : 1 < w)
        linarith
      have hh0 : 0 < (Y : ℝ) / ((p : ℝ) * q₀ * u) := by
        have hnn : 0 ≤ (Y : ℝ) / ((p : ℝ) * q₀ * u) := by positivity
        exact zero_lt_one.trans ((Real.log_pos_iff hnn).mp hhpos)
      rw [rpow_def_of_pos gg, ← exp_log hh0]
      exact exp_le_exp.mpr (by linarith)
    have mk (d : ℕ) (hd : Squarefree d) (hpd : p ∈ d.primeFactors)
        (hdM : d.Coprime M0) (hMd : M0 ≤ d) (hdu : (d : ℝ) ≤ (p : ℝ) * u) :
        ∃ T : Fs ℤ, (T.card : ℝ) ≤ 4 * (d : ℝ) * B /\
          ∀ q ∈ C, q.Coprime d ->
          |(cj Qs Y a (q * d) : ℝ) - ((Y : ℝ) / ((q : ℝ) * d)) * density Qs| ≤
              5 * e * (((Y : ℝ) / ((q : ℝ) * d)) * density Qs) \/
            ∃ s ∈ T, (hit q : Zm p) = (a p : Zm p) - (s : Zm p) * (q : Zm p) := by
      let H : ℝ := (Y : ℝ) / ((d : ℝ) * fh)
      have ef : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd.ne_zero
      have hx1 : x ≤ 1 := hxe.trans he1
      have aag : w ^ ((3 : ℝ) / 400) ≤ (1 + x) * H := by
        have hQ := (hspec q₀ hq₀).2.2.2.1
        have adc : (0 : ℝ) < q₀ := by exact_mod_cast hq₀pos
        calc
          _ ≤ (Y : ℝ) / ((p : ℝ) * q₀ * u) := hlen
          _ ≤ (Y : ℝ) / ((d : ℝ) * q₀) := by
            apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
            calc (d : ℝ) * q₀ ≤ ((p : ℝ) * u) * q₀ := by gcongr
                 _ = _ := by ring
          _ ≤ _ := by
            dsimp [H]
            rw [← mul_div_assoc]
            apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
            nlinarith only [mul_le_mul_of_nonneg_left hQ (show 0 ≤ (Y : ℝ) * d by positivity)]
      have hH0 : 0 ≤ H := by dsimp [H]; positivity
      have hγ4 : 4 ≤ w ^ γ := (le_max_left _ _).trans hγw
      have hγe : 1 / e ≤ w ^ γ := (le_max_right _ _).trans hγw
      have hHγ : 2 * w ^ γ ≤ H := by
        have heq : w ^ ((3 : ℝ) / 400) = (w ^ γ) ^ 2 := by
          rw [← rpow_natCast, ← rpow_mul gg.le]; congr 1; norm_num [γ]
        rw [heq] at aag
        have h1 := mul_le_mul_of_nonneg_right hx1 hH0
        have h2 := mul_le_mul_of_nonneg_right hγ4 (rpow_nonneg gg.le γ)
        nlinarith only [h1, h2, aag]
      have hH' : 1 ≤ e * H := by
        have h := (div_le_iff₀ he).mp hγe
        have h1 : w ^ γ ≤ H := by linarith only [hHγ, rpow_pos_of_pos gg γ]
        linarith only [h, mul_le_mul_of_nonneg_left h1 he.le]
      have hJlo : w ^ γ ≤ (⌊H⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one H]
      have hJhi : w ^ γ ≤ (⌈(1 + x) * H⌉₊ : ℝ) := by
        have h := mul_nonneg hx.le hH0
        linarith [Nat.le_ceil ((1 + x) * H)]
      obtain ⟨T, hTc, hT⟩ := oi (b := b) (Y := Y) hF hd hpd hMd hdM hqM
        cm hB he he1 hxe hH0 hH' (hconc _ hJlo) (hconc _ hJhi)
      refine ⟨T, hTc, fun q hq hqd => ?_⟩
      obtain ⟨hqs, _, hQ1, hQ2, hh, hhq, hqa, hq₁, hh₁⟩ := hspec q hq
      have adc : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hqs.ne_zero
      apply hT q (hit q) hqs hqd hh hhq hqa hq₁ hh₁
      · change (Y : ℝ) / ((d : ℝ) * fh) ≤ _
        apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        simpa [mul_comm] using mul_le_mul_of_nonneg_left hQ1 ef.le
      · dsimp [H]
        rw [← mul_div_assoc]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        nlinarith only [mul_le_mul_of_nonneg_left hQ2 (show 0 ≤ (Y : ℝ) * d by positivity)]
    obtain ⟨T₁, hT₁, hpar⟩ := mk p hp'.1.squarefree (by simp [hp'.1.primeFactors])
      hpcm hMle (by simpa using mul_le_mul_of_nonneg_left hu1 hpr.le)
    have hpMem : p ∈ (p * u).primeFactors := Nat.mem_primeFactors.mpr
      ⟨hp'.1, adg, Nat.mul_ne_zero hp'.1.ne_zero hu'.1.ne_zero⟩
    obtain ⟨T₂, hT₂, hchild⟩ := mk (p * u) ((Nat.squarefree_mul hpu).mpr ⟨hp'.1.squarefree, hu'.1.squarefree⟩)
      hpMem (hpcm.mul_left hucm) (hMle.trans (Nat.le_mul_of_pos_right _ hu'.1.pos)) (by simp)
    refine ⟨T₁ ∪ T₂, ?_, ?_⟩
    · have cr : (((T₁ ∪ T₂).card : ℕ) : ℝ) ≤ (T₁.card : ℝ) + T₂.card := by exact_mod_cast card_union_le T₁ T₂
      have tw : 32 * w ^ K * B ≤ 1 / L ^ 6 := by
        have hB' : w ^ K * B = (w ^ (14 : ℕ))⁻¹ := by
          dsimp [B, A]
          rw [← rpow_add gg, show K + -(K + 14) = -14 by ring, rpow_neg gg.le]
          norm_num
        rw [mul_assoc, hB']
        have hL6 : L ^ 6 ≤ w ^ 12 := by
          change L ≤ w ^ 2 at hLw
          rw [show (12 : ℕ) = 2 * 6 by decide, pow_mul]
          exact pow_le_pow_left₀ wv.le hLw 6
        have hp12 : 0 ≤ w ^ 12 := by positivity
        have hp14 : w ^ 14 = w ^ 12 * w ^ 2 := by ring
        rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul, hp14]
        have h32 : 32 ≤ w ^ 2 := by
          exact (by norm_num : (32 : ℝ) ≤ 6 ^ 2).trans (pow_le_pow_left₀ (by norm_num) hw6 2)
        nlinarith only [mul_le_mul_of_nonneg_right h32 hp12,
          mul_le_mul_of_nonneg_left hL6 (by norm_num : (0 : ℝ) ≤ 32)]
      apply cr.trans
      calc
        _ ≤ 4 * (p : ℝ) * B + 4 * ((p * u : ℕ) : ℝ) * B := add_le_add hT₁ hT₂
        _ ≤ 8 * (p : ℝ) * u * B := by push_cast; nlinarith only [mul_le_mul_of_nonneg_right hu1 (show 0 ≤ (p : ℝ) * B by positivity)]
        _ ≤ R * (32 * w ^ K * B) := by
          calc
            _ ≤ 8 * (2 * R) * (2 * w ^ K) * B := by gcongr
            _ = _ := by ring
        _ ≤ _ := by
          simpa only [mul_one_div] using mul_le_mul_of_nonneg_left tw wq.le
    · intro q hq hW
      have qh := (bl p hp u hu).2 q hq
      rcases hpar q hq qh.1 with hpa | ⟨s, hs, ez⟩
      · rcases hchild q hq (qh.1.mul_right qh.2.1) with hch | ⟨s, hs, ez⟩
        · have hpq : 0 < (p : ℝ) * q := mul_pos hpr (by exact_mod_cast Nat.pos_of_ne_zero (hspec q hq).1.ne_zero)
          have heq₁ : ((Y : ℝ) / ((q : ℝ) * p)) * density Qs = μ / ((p : ℝ) * q) := by dsimp [μ, density]; ring
          have heq₂ : ((Y : ℝ) / ((q : ℝ) * (p * u : ℕ))) * density Qs = μ / ((p : ℝ) * q * u) := by
            push_cast; dsimp [μ, density]; ring
          have hrel : (μ / ((p : ℝ) * q)) / u = μ / ((p : ℝ) * q * u) := by rw [div_div]
          rw [heq₁] at hpa
          rw [heq₂] at hch
          have hpa' : |(cnt (p * q) : ℝ) / u - μ / ((p : ℝ) * q * u)| ≤
              5 * e * (μ / ((p : ℝ) * q * u)) := by
            rw [← hrel, ← sub_div, abs_div, abs_of_pos um, ← mul_div_assoc]
            apply div_le_div_of_nonneg_right _ um.le
            simpa [cnt, cj, mul_comm q p] using hpa
          have hch' : |(cnt (p * q * u) : ℝ) - μ / ((p : ℝ) * q * u)| ≤
              5 * e * (μ / ((p : ℝ) * q * u)) := by
            simpa only [cj, cnt, show q * (p * u) = p * q * u by ring] using hch
          have h := abs_sub_le (cnt (p * q * u) : ℝ) (μ / ((p : ℝ) * q * u)) ((cnt (p * q) : ℝ) / u)
          rw [abs_sub_comm (μ / ((p : ℝ) * q * u))] at h
          have jr := mul_le_mul_of_nonneg_right heδ
            (div_nonneg (mul_nonneg (Nat.cast_nonneg Y) hv.le) (mul_nonneg hpq.le um.le))
          exfalso
          apply (not_lt_of_ge ?_) hW.2
          calc
            _ ≤ _ := h
            _ ≤ 5 * e * (μ / ((p : ℝ) * q * u)) + 5 * e * (μ / ((p : ℝ) * q * u)) :=
              add_le_add hch' hpa'
            _ = (10 * e) * (μ / ((p : ℝ) * q * u)) := by ring
            _ ≤ _ := jr
        · exact ⟨s, mem_union_right _ hs, ez⟩
      · exact ⟨s, mem_union_left _ hs, ez⟩
  classical
  let T : ℕ -> Fs ℤ := fun p => if hp : p ∈ P then (hor p hp).choose else ∅
  have hT p (hp : p ∈ P) := (hor p hp).choose_spec
  refine ⟨T, D, hDC, aaa.trans hDcard, ?_, ?_⟩
  · calc
      _ ≤ ∑ p ∈ P, R / L ^ 6 := sum_le_sum fun p hp => by simpa [T, hp] using (hT p hp).1
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_div_assoc]
  · intro q hq
    refine (hDrich q hq).trans (Nat.cast_le.mpr (card_le_card ?_))
    intro p hp
    obtain ⟨hpP, hw⟩ := (@Finset.mem_filter ℕ (fun j => W j q u)
      (fun j => Classical.propDecidable (W j q u)) P p).mp hp
    refine mem_filter.mpr ⟨hpP, hw.1, ?_⟩
    simpa [T, hpP] using (hT p hpP).2 q (hDC hq) hw
end Erdos687H4
theorem ae :
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 :=
  Erdos687H4.proveH4
end OMACombCase4
theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 :=
  OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.main OMACombCase1.ah OMACombCase2.ag OMACombCase3.af OMACombCase4.ae
