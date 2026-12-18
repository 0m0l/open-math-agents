import OMAStatements.S_mo_227959
open OMA.S_mo_227959
open scoped BigOperators Matrix

namespace SurfaceCalculation


lemma pd_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Coordinates → E} {L : Coordinates →L[ℝ] E} {p : Coordinates}
    (h : HasFDerivAt f L p) (i : Fin 2) :
    partialDeriv i f p = L (Pi.single i 1) := by
  rw [partialDeriv, h.fderiv]

lemma smooth_pd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Coordinates → E} {U : Set Coordinates} {m n : WithTop ℕ∞}
    (hf : ContDiffOn ℝ n f U) (hu : IsOpen U) (hm : m + 1 ≤ n) (i : Fin 2) :
    ContDiffOn ℝ m (partialDeriv i f) U :=
  by
    change ContDiffOn ℝ m
      ((ContinuousLinearMap.apply ℝ E (Pi.single i 1)) ∘ fderiv ℝ f) U
    exact (ContinuousLinearMap.apply ℝ E (Pi.single i 1)).contDiff.comp_contDiffOn
      (hf.fderiv_of_isOpen hu hm)

lemma pd_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Coordinates → E} {U : Set Coordinates} {p : Coordinates}
    (hf : ContDiffOn ℝ 2 f U) (hu : IsOpen U) (hp : p ∈ U) (i j : Fin 2) :
    partialDeriv i (partialDeriv j f) p = partialDeriv j (partialDeriv i f) p := by
  have hd := (hf.fderiv_of_isOpen hu (m := 1) (by norm_num)).differentiableOn
    (by norm_num) p hp
  have hh := (hd.differentiableAt (hu.mem_nhds hp)).hasFDerivAt
  have he (k : Fin 2) : HasFDerivAt (partialDeriv k f)
      ((ContinuousLinearMap.apply ℝ E (Pi.single k 1)) ∘L fderiv ℝ (fderiv ℝ f) p) p := by
    change HasFDerivAt ((ContinuousLinearMap.apply ℝ E (Pi.single k 1)) ∘ fderiv ℝ f) _ _
    exact (ContinuousLinearMap.apply ℝ E (Pi.single k 1)).hasFDerivAt.comp p hh
  rw [pd_eval (he j) i, pd_eval (he i) j]
  exact ((hf.contDiffAt (hu.mem_nhds hp)).isSymmSndFDerivAt
    (by simp)).eq _ _

lemma pd_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Coordinates → E} {U : Set Coordinates} {p : Coordinates}
    (hu : IsOpen U) (hp : p ∈ U) (h : ∀ x ∈ U, f x = g x) (i : Fin 2) :
    partialDeriv i f p = partialDeriv i g p := by
  have hh : f =ᶠ[nhds p] g := (hu.eventually_mem hp).mono h
  simp only [partialDeriv, hh.fderiv_eq]

lemma coord_smooth {f : Coordinates → Ambient} {U : Set Coordinates} {n : WithTop ℕ∞}
    (hf : ContDiffOn ℝ n f U) (k : Fin 3) :
    ContDiffOn ℝ n (fun x => f x k) U :=
  (ContinuousLinearMap.proj k : Ambient →L[ℝ] ℝ).contDiff.comp_contDiffOn hf

lemma smooth_dot {f g : Coordinates → Ambient} {U : Set Coordinates} {n : WithTop ℕ∞}
    (hf : ContDiffOn ℝ n f U) (hg : ContDiffOn ℝ n g U) :
    ContDiffOn ℝ n (fun x => f x ⬝ᵥ g x) U := by
  exact ContDiffOn.sum fun k _ => (coord_smooth hf k).mul (coord_smooth hg k)

lemma smooth_cross {f g : Coordinates → Ambient} {U : Set Coordinates} {n : WithTop ℕ∞}
    (hf : ContDiffOn ℝ n f U) (hg : ContDiffOn ℝ n g U) :
    ContDiffOn ℝ n (fun x => crossProduct (f x) (g x)) U := by
  apply contDiffOn_pi.mpr
  intro k
  fin_cases k <;> exact ((coord_smooth hf _).mul (coord_smooth hg _)).sub
    ((coord_smooth hf _).mul (coord_smooth hg _))

lemma pd_dot {f g : Coordinates → Ambient} {p : Coordinates}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (i : Fin 2) :
    partialDeriv i (fun x => f x ⬝ᵥ g x) p =
      partialDeriv i f p ⬝ᵥ g p + f p ⬝ᵥ partialDeriv i g p := by
  have h (k : Fin 3) := ((ContinuousLinearMap.proj k : Ambient →L[ℝ] ℝ).hasFDerivAt.comp p
    hf.hasFDerivAt).mul ((ContinuousLinearMap.proj k : Ambient →L[ℝ] ℝ).hasFDerivAt.comp p
    hg.hasFDerivAt)
  have hh : HasFDerivAt (fun x => f x ⬝ᵥ g x) _ p :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => h k
  rw [pd_eval hh]
  simp [partialDeriv, dotProduct, Finset.sum_add_distrib, mul_comm, add_comm]

lemma pd_const {p : Coordinates} (i : Fin 2) (c : ℝ) :
    partialDeriv i (fun _ => c) p = 0 := by simp [partialDeriv]

abbrev Gram (a b c : ℝ) : Fin 2 → Fin 2 → ℝ := !![a,b;b,c]
abbrev Adj (a b c : ℝ) : Fin 2 → Fin 2 → ℝ := !![c,-b;-b,a]

lemma cross_sq (u v : Ambient) :
    crossProduct u v ⬝ᵥ crossProduct u v =
      (u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v)^2 := by
  simp [crossProduct, dotProduct, Fin.sum_univ_three]
  ring

lemma cross_orth (u v : Ambient) :
    crossProduct u v ⬝ᵥ u = 0 ∧ crossProduct u v ⬝ᵥ v = 0 := by
  constructor <;> simp [crossProduct, dotProduct, Fin.sum_univ_three] <;> ring

lemma dot_nonneg (u : Ambient) : 0 ≤ u ⬝ᵥ u := by
  simp only [dotProduct, Fin.sum_univ_three]
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

lemma frame_raw (u v z : Ambient) :
    let a := u ⬝ᵥ u
    let b := u ⬝ᵥ v
    let c := v ⬝ᵥ v
    let w := crossProduct u v
    (a*c-b*b) • z =
      (c*(z ⬝ᵥ u)-b*(z ⬝ᵥ v)) • u +
      (a*(z ⬝ᵥ v)-b*(z ⬝ᵥ u)) • v + (z ⬝ᵥ w) • w := by
  dsimp only
  funext k
  fin_cases k <;> simp [crossProduct, dotProduct, Fin.sum_univ_three, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul] <;> ring

end SurfaceCalculation

namespace SurfaceCalculation

structure Chart where
  U : Set Coordinates
  X : Coordinates → Ambient
  openU : IsOpen U
  smooth : ContDiffOn ℝ 3 X U
  regular : ∀ p ∈ U, crossProduct (tangent X 0 p) (tangent X 1 p) ≠ 0

namespace Chart

variable (s : Chart)

noncomputable abbrev T (i : Fin 2) := tangent s.X i
noncomputable abbrev S (i j : Fin 2) := partialDeriv i (s.T j)
noncomputable abbrev N := gaussMap s.X
noncomputable abbrev g (p : Coordinates) := metric s.X p
noncomputable abbrev h (p : Coordinates) := secondFundamentalForm s.X p
noncomputable abbrev q (p : Coordinates) (i j k : Fin 2) := s.S i j p ⬝ᵥ s.T k p
noncomputable abbrev w (p : Coordinates) := crossProduct (s.T 0 p) (s.T 1 p)
noncomputable abbrev a (p : Coordinates) := s.g p 0 0
noncomputable abbrev b (p : Coordinates) := s.g p 0 1
noncomputable abbrev c (p : Coordinates) := s.g p 1 1
noncomputable def d (p : Coordinates) := s.a p * s.c p - s.b p * s.b p
noncomputable def I (p : Coordinates) (i j : Fin 2) := Adj (s.a p) (s.b p) (s.c p) i j / s.d p

lemma g_eq (p : Coordinates) : s.g p = Gram (s.a p) (s.b p) (s.c p) := by
  funext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact dotProduct_comm _ _

lemma det_g (p : Coordinates) : (s.g p).det = s.d p := by
  rw [Matrix.det_fin_two]
  change s.a p * s.c p - s.b p * (s.T 1 p ⬝ᵥ s.T 0 p) = _
  rw [dotProduct_comm (s.T 1 p) (s.T 0 p)]
  rfl

lemma inv_eq (p : Coordinates) (i j : Fin 2) : inverseMetric s.X p i j = s.I p i j := by
  change (!![s.c p, -s.b p; -(s.T 1 p ⬝ᵥ s.T 0 p), s.a p] : Matrix (Fin 2) (Fin 2) ℝ) i j /
    (s.g p).det = _
  rw [s.det_g]
  rw [dotProduct_comm (s.T 1 p) (s.T 0 p)]
  rfl

lemma w_sq (p : Coordinates) : s.w p ⬝ᵥ s.w p = s.d p := by
  rw [cross_sq]
  exact congrArg (fun x : ℝ => s.a p * s.c p - x) (pow_two (s.b p))

lemma dpos {p : Coordinates} (hp : p ∈ s.U) : 0 < s.d p := by
  rw [← s.w_sq]
  exact lt_of_le_of_ne (dot_nonneg _) (Ne.symm (mt dotProduct_self_eq_zero.mp (s.regular p hp)))

lemma N_eq (p : Coordinates) : s.N p = (Real.sqrt (s.d p))⁻¹ • s.w p := by
  change (√(s.w p ⬝ᵥ s.w p))⁻¹ • s.w p = _
  rw [s.w_sq]

lemma N_orth (p : Coordinates) (i : Fin 2) : s.N p ⬝ᵥ s.T i p = 0 := by
  rw [s.N_eq, smul_dotProduct]
  fin_cases i
  · change (√(s.d p))⁻¹ • (s.w p ⬝ᵥ s.T 0 p) = _
    rw [show s.w p ⬝ᵥ s.T 0 p = 0 from (cross_orth _ _).1, smul_zero]
  · change (√(s.d p))⁻¹ • (s.w p ⬝ᵥ s.T 1 p) = _
    rw [show s.w p ⬝ᵥ s.T 1 p = 0 from (cross_orth _ _).2, smul_zero]

lemma N_sq {p : Coordinates} (hp : p ∈ s.U) : s.N p ⬝ᵥ s.N p = 1 := by
  have hd := s.dpos hp
  have hr := Real.sqrt_ne_zero'.2 hd
  have hs := Real.sq_sqrt hd.le
  rw [s.N_eq, smul_dotProduct, dotProduct_smul, s.w_sq]
  simp only [smul_eq_mul]
  field_simp [hr]
  nlinarith only [hs]

lemma frame {p : Coordinates} (hp : p ∈ s.U) (z : Ambient) :
    z = (∑ i, (∑ j, s.I p i j * (z ⬝ᵥ s.T j p)) • s.T i p) + (z ⬝ᵥ s.N p) • s.N p := by
  have hd := (s.dpos hp).ne'
  have hr := Real.sqrt_ne_zero'.2 (s.dpos hp)
  have hs := Real.sq_sqrt (s.dpos hp).le
  have he : (√(s.d p))⁻¹ * (√(s.d p))⁻¹ = (s.d p)⁻¹ := by
    rw [← mul_inv, ← pow_two, hs]
  have hz := frame_raw (s.T 0 p) (s.T 1 p) z
  dsimp only at hz
  change s.d p • z = _ at hz
  funext k
  have hk := congrFun hz k
  simp only [Fin.sum_univ_two, I, Adj, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    s.N_eq, dotProduct_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
  simp only [div_eq_mul_inv]
  rw [show (√(s.d p))⁻¹ * (z ⬝ᵥ s.w p) * ((√(s.d p))⁻¹ * s.w p k) =
      (s.d p)⁻¹ * (z ⬝ᵥ s.w p) * s.w p k by
    rw [← he]
    ring]
  field_simp [hd]
  change s.d p * z k =
    (s.c p * (z ⬝ᵥ s.T 0 p) - s.b p * (z ⬝ᵥ s.T 1 p)) * s.T 0 p k +
    (s.a p * (z ⬝ᵥ s.T 1 p) - s.b p * (z ⬝ᵥ s.T 0 p)) * s.T 1 p k +
    (z ⬝ᵥ s.w p) * s.w p k at hk
  linear_combination hk

lemma smooth_T (i : Fin 2) : ContDiffOn ℝ 2 (s.T i) s.U :=
  smooth_pd s.smooth s.openU (by norm_num) i

lemma smooth_S (i j : Fin 2) : ContDiffOn ℝ 1 (s.S i j) s.U :=
  smooth_pd (s.smooth_T j) s.openU (by norm_num) i

lemma smooth_N : ContDiffOn ℝ 2 s.N s.U := by
  have hw := smooth_cross (s.smooth_T 0) (s.smooth_T 1)
  have hd := smooth_dot hw hw
  exact ((hd.sqrt (fun p hp => mt dotProduct_self_eq_zero.mp (s.regular p hp))).inv
    (fun p hp => Real.sqrt_ne_zero'.2 (s.w_sq p ▸ s.dpos hp))).smul hw

lemma diff_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Coordinates → E} {p : Coordinates} {n : WithTop ℕ∞}
    (hp : p ∈ s.U) (hf : ContDiffOn ℝ n f s.U) (hn : n ≠ 0) :
    DifferentiableAt ℝ f p :=
  (hf.differentiableOn hn p hp).differentiableAt (s.openU.mem_nhds hp)

lemma S_symm {p : Coordinates} (hp : p ∈ s.U) (i j : Fin 2) :
    s.S i j p = s.S j i p :=
  pd_symm (s.smooth.of_le (by norm_num)) s.openU hp i j

lemma R_swap {p : Coordinates} (hp : p ∈ s.U) (i j k : Fin 2) :
    partialDeriv i (s.S j k) p = partialDeriv k (s.S i j) p := by
  calc
    _ = partialDeriv i (s.S k j) p :=
      pd_congr s.openU hp (fun _ hx => s.S_symm hx j k) i
    _ = _ := pd_symm (s.smooth_T j) s.openU hp i k

lemma dn_orth {p : Coordinates} (hp : p ∈ s.U) (i : Fin 2) :
    partialDeriv i s.N p ⬝ᵥ s.N p = 0 := by
  have hd := s.diff_at hp s.smooth_N (by norm_num)
  have he := pd_congr s.openU hp (fun _ hq => s.N_sq hq) i
  rw [pd_dot hd hd, pd_const, dotProduct_comm (s.N p)] at he
  linarith

lemma dn_tan {p : Coordinates} (hp : p ∈ s.U) (i j : Fin 2) :
    partialDeriv i s.N p ⬝ᵥ s.T j p = -s.h p i j := by
  have he := pd_congr s.openU hp (fun q _ => s.N_orth q j) i
  rw [pd_dot (s.diff_at hp s.smooth_N (by norm_num))
    (s.diff_at hp (s.smooth_T j) (by norm_num)), pd_const, dotProduct_comm (s.N p)] at he
  change _ + s.h p i j = 0 at he
  linarith

end Chart
end SurfaceCalculation

namespace SurfaceCalculation

lemma pd_mul {f g : Coordinates → ℝ} {p : Coordinates}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (i : Fin 2) :
    partialDeriv i (fun x => f x * g x) p =
      partialDeriv i f p * g p + f p * partialDeriv i g p := by
  rw [pd_eval (hf.hasFDerivAt.fun_mul hg.hasFDerivAt)]
  simp [partialDeriv, mul_comm, add_comm]

lemma pd_sub {f g : Coordinates → ℝ} {p : Coordinates}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (i : Fin 2) :
    partialDeriv i (fun x => f x - g x) p =
      partialDeriv i f p - partialDeriv i g p := by
  rw [pd_eval (hf.hasFDerivAt.fun_sub hg.hasFDerivAt)]
  simp [partialDeriv]

lemma pd_add {f g : Coordinates → ℝ} {p : Coordinates}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (i : Fin 2) :
    partialDeriv i (fun x => f x + g x) p =
      partialDeriv i f p + partialDeriv i g p := by
  rw [pd_eval (hf.hasFDerivAt.fun_add hg.hasFDerivAt)]
  rfl

noncomputable def pair (I h : Fin 2 → Fin 2 → ℝ) (q : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (i j k : Fin 2) : ℝ := -(∑ l, (∑ m, I l m * h i m) * q j k l)

noncomputable def gamma (I : Fin 2 → Fin 2 → ℝ) (q : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (i j k : Fin 2) : ℝ := ∑ l, I k l * q i j l

namespace Chart

variable (s : Chart)

noncomputable abbrev R (p : Coordinates) (i j k : Fin 2) :=
  partialDeriv i (s.S j k) p ⬝ᵥ s.N p

lemma gamma_eq (p : Coordinates) (i j k : Fin 2) :
    christoffel s.X p i j k = gamma (s.I p) (s.q p) i j k := by
  simp only [christoffel, gamma, s.inv_eq]

lemma dn_proj {p : Coordinates} (hp : p ∈ s.U) (i : Fin 2) (z : Ambient) :
    partialDeriv i s.N p ⬝ᵥ z =
      -(∑ l, (∑ m, s.I p l m * s.h p i m) * (z ⬝ᵥ s.T l p)) := by
  have he := congrArg (fun v => v ⬝ᵥ z) (s.frame hp (partialDeriv i s.N p))
  simp only [Fin.sum_univ_two, add_dotProduct, smul_dotProduct, smul_eq_mul, s.dn_tan hp,
    s.dn_orth hp, zero_mul, add_zero] at he ⊢
  rw [dotProduct_comm (s.T 0 p), dotProduct_comm (s.T 1 p)] at he
  linear_combination he

lemma pd_g {p : Coordinates} (hp : p ∈ s.U) (k i j : Fin 2) :
    partialDeriv k (fun x => s.g x i j) p = s.q p k i j + s.q p k j i := by
  change partialDeriv k (fun x => s.T i x ⬝ᵥ s.T j x) p = _
  rw [pd_dot (s.diff_at hp (s.smooth_T i) (by norm_num))
     (s.diff_at hp (s.smooth_T j) (by norm_num)), dotProduct_comm (s.T i p)]

lemma pd_h {p : Coordinates} (hp : p ∈ s.U) (k i j : Fin 2) :
    partialDeriv k (fun x => s.h x i j) p =
      s.R p k i j + pair (s.I p) (s.h p) (s.q p) k i j := by
  change partialDeriv k (fun x => s.S i j x ⬝ᵥ s.N x) p = _
  rw [pd_dot (s.diff_at hp (s.smooth_S i j) (by norm_num))
    (s.diff_at hp s.smooth_N (by norm_num)), dotProduct_comm (s.S i j p), s.dn_proj hp]
  rfl

lemma pd2_tan {p : Coordinates} (hp : p ∈ s.U) (i j k : Fin 2) :
    partialDeriv i (partialDeriv j s.N) p ⬝ᵥ s.T k p =
      -s.R p k i j - pair (s.I p) (s.h p) (s.q p) i j k -
        pair (s.I p) (s.h p) (s.q p) j i k := by
  have he := pd_congr s.openU hp
    (fun x hx => show partialDeriv j s.N x ⬝ᵥ s.T k x = -s.h x j k from s.dn_tan hx j k) i
  have hN := s.diff_at hp (smooth_pd s.smooth_N s.openU (m := 1) (by norm_num) j)
    (by norm_num)
  have hh := s.diff_at hp (smooth_dot (s.smooth_S j k) (s.smooth_N.of_le (by norm_num)))
    (by norm_num)
  have hn := pd_eval hh.hasFDerivAt.neg i
  change partialDeriv i (fun x => -s.h x j k) p = _ at hn
  rw [pd_dot hN (s.diff_at hp (s.smooth_T k) (by norm_num)), hn,
    neg_apply, ← partialDeriv, s.dn_proj hp] at he
  change _ = -partialDeriv i (fun x => s.h x j k) p at he
  rw [s.pd_h hp] at he
  change _ + pair (s.I p) (s.h p) (s.q p) j i k = _ at he
  have hr : s.R p i j k = s.R p k i j := by
    exact congrArg (fun v => v ⬝ᵥ s.N p) (s.R_swap hp i j k)
  rw [hr] at he
  linarith

lemma pd2_norm {p : Coordinates} (hp : p ∈ s.U) (i j : Fin 2) :
    partialDeriv i (partialDeriv j s.N) p ⬝ᵥ s.N p =
      -(∑ l, (∑ m, s.I p l m * s.h p i m) * s.h p j l) := by
  have he := pd_congr s.openU hp
    (fun x hx => show partialDeriv j s.N x ⬝ᵥ s.N x = 0 from s.dn_orth hx j) i
  rw [pd_dot (s.diff_at hp (smooth_pd s.smooth_N s.openU (m := 1) (by norm_num) j)
    (by norm_num)) (s.diff_at hp s.smooth_N (by norm_num)), pd_const,
    dotProduct_comm (partialDeriv j s.N p), s.dn_proj hp] at he
  simp only [s.dn_tan hp, Fin.sum_univ_two] at he ⊢
  linear_combination he

end Chart
end SurfaceCalculation

namespace SurfaceCalculation

noncomputable def weight (a b c : ℝ) (i j : Fin 2) : ℝ :=
  Adj a b c i j / (a*c-b*b)

noncomputable def numerator (a b c : ℝ) (h : Fin 2 → Fin 2 → ℝ) : ℝ :=
  c*h 0 0 - b*h 0 1 - b*h 1 0 + a*h 1 1

noncomputable def deltaD (a b c a' b' c' : ℝ) : ℝ :=
  a'*c+a*c'-b'*b-b*b'

noncomputable def deltaNum (a b c a' b' c' : ℝ) (h h' : Fin 2 → Fin 2 → ℝ) : ℝ :=
  (c'*h 0 0+c*h' 0 0)-(b'*h 0 1+b*h' 0 1)-
  (b'*h 1 0+b*h' 1 0)+(a'*h 1 1+a*h' 1 1)

noncomputable def tangentLap (I h : Fin 2 → Fin 2 → ℝ)
    (q : Fin 2 → Fin 2 → Fin 2 → ℝ) (r : Fin 2 → Fin 2 → ℝ) (k : Fin 2) : ℝ :=
  ∑ i, ∑ j, I i j * (-r i j - pair I h q i j k - pair I h q j i k +
    ∑ l, gamma I q i j l * h l k)

lemma algebra_tangent (a b c : ℝ) (h r : Fin 2 → Fin 2 → ℝ)
    (q : Fin 2 → Fin 2 → Fin 2 → ℝ) (k : Fin 2)
    (hd : a*c-b*b ≠ 0) (hh : h 1 0 = h 0 1)
    (hq : ∀ l, q 1 0 l = q 0 1 l) :
    let I := weight a b c
    let a' := q k 0 0 + q k 0 0
    let b' := q k 0 1 + q k 1 0
    let c' := q k 1 1 + q k 1 1
    tangentLap I h q r k * (a*c-b*b) =
      -(deltaNum a b c a' b' c' h (fun i j => r i j + pair I h q k i j)) +
      numerator a b c h / (a*c-b*b) * deltaD a b c a' b' c' := by
  have hk : k = 0 ∨ k = 1 := by omega
  rcases hk with rfl | rfl <;>
    simp only [tangentLap, pair, gamma, weight, Adj, numerator, deltaNum, deltaD,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      hh, hq] <;> generalize he : a*c-b*b = d at * <;>
      field_simp [hd] <;> subst d <;> ring

lemma algebra_normal (a b c : ℝ) (h : Fin 2 → Fin 2 → ℝ)
    (hd : a*c-b*b ≠ 0) (hh : h 1 0 = h 0 1) :
    let I := weight a b c
    (∑ i, ∑ j, I i j * (-(∑ l, (∑ m, I l m * h i m) * h j l))) =
      -(2 * (2 * (numerator a b c h / (a*c-b*b) / 2)^2 -
        (h 0 0 * h 1 1 - h 0 1 * h 1 0)/(a*c-b*b))) := by
  simp only [weight, Adj, numerator, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, hh]
  generalize he : a*c-b*b = d at *
  field_simp [hd]
  subst d
  ring

lemma algebra_inverse (a b c : ℝ) (hd : a*c-b*b ≠ 0) (v : Fin 2 → ℝ) (k : Fin 2) :
    (∑ i, ∑ j, weight a b c i j * v i * Gram a b c j k) = v k := by
  have hk : k = 0 ∨ k = 1 := by omega
  rcases hk with rfl | rfl <;> simp only [weight, Adj, Gram, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    generalize he : a*c-b*b = d at * <;> field_simp [hd] <;> subst d <;> ring

end SurfaceCalculation

namespace SurfaceCalculation
namespace Chart

variable (s : Chart)

lemma smooth_g (i j : Fin 2) : ContDiffOn ℝ 1 (fun x => s.g x i j) s.U :=
  (smooth_dot (s.smooth_T i) (s.smooth_T j)).of_le (by norm_num)

lemma smooth_h (i j : Fin 2) : ContDiffOn ℝ 1 (fun x => s.h x i j) s.U :=
  smooth_dot (s.smooth_S i j) (s.smooth_N.of_le (by norm_num))

lemma smooth_d : ContDiffOn ℝ 1 s.d s.U :=
  ((s.smooth_g 0 0).mul (s.smooth_g 1 1)).sub ((s.smooth_g 0 1).mul (s.smooth_g 0 1))

lemma smooth_num :
    ContDiffOn ℝ 1 (fun x => numerator (s.a x) (s.b x) (s.c x) (s.h x)) s.U :=
  ((((s.smooth_g 1 1).mul (s.smooth_h 0 0)).sub
    ((s.smooth_g 0 1).mul (s.smooth_h 0 1))).sub
    ((s.smooth_g 0 1).mul (s.smooth_h 1 0))).add
    ((s.smooth_g 0 0).mul (s.smooth_h 1 1))

lemma mean_eq (p : Coordinates) :
    meanCurvature s.X p = numerator (s.a p) (s.b p) (s.c p) (s.h p) / s.d p / 2 := by
  simp only [meanCurvature, s.inv_eq, I, Adj, numerator, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (s.c p / s.d p * s.h p 0 0 + -s.b p / s.d p * s.h p 0 1 +
    (-s.b p / s.d p * s.h p 1 0 + s.a p / s.d p * s.h p 1 1)) / 2 = _
  simp only [div_eq_mul_inv]
  ring

lemma smooth_mean : ContDiffOn ℝ 1 (meanCurvature s.X) s.U := by
  have hh := (s.smooth_num.mul (s.smooth_d.inv (fun p hp => (s.dpos hp).ne'))).mul
    (contDiffOn_const (c := (2 : ℝ)⁻¹))
  apply hh.congr
  intro p _
  change meanCurvature s.X p = numerator (s.a p) (s.b p) (s.c p) (s.h p) * (s.d p)⁻¹ * 2⁻¹
  simp only [s.mean_eq, div_eq_mul_inv]

lemma mean_times (p : Coordinates) (hp : p ∈ s.U) :
    (2 * meanCurvature s.X p) * s.d p = numerator (s.a p) (s.b p) (s.c p) (s.h p) := by
  rw [s.mean_eq]
  field_simp [(s.dpos hp).ne']

lemma deriv_mean {p : Coordinates} (hp : p ∈ s.U) (k : Fin 2) :
    let a' := s.q p k 0 0 + s.q p k 0 0
    let b' := s.q p k 0 1 + s.q p k 1 0
    let c' := s.q p k 1 1 + s.q p k 1 1
    2 * partialDeriv k (meanCurvature s.X) p * s.d p +
      (2 * meanCurvature s.X p) * deltaD (s.a p) (s.b p) (s.c p) a' b' c' =
      deltaNum (s.a p) (s.b p) (s.c p) a' b' c' (s.h p)
        (fun i j => s.R p k i j + pair (s.I p) (s.h p) (s.q p) k i j) := by
  have hg (i j : Fin 2) := s.diff_at hp (s.smooth_g i j) (by norm_num)
  have hh (i j : Fin 2) := s.diff_at hp (s.smooth_h i j) (by norm_num)
  have hd := s.diff_at hp s.smooth_d (by norm_num)
  have hm := s.diff_at hp s.smooth_mean (by norm_num)
  have hc : DifferentiableAt ℝ (fun _ : Coordinates => (2 : ℝ)) p := differentiableAt_const _
  have he := pd_congr s.openU hp s.mean_times k
  have hcm : DifferentiableAt ℝ (fun x => 2 * meanCurvature s.X x) p := hc.mul hm
  rw [pd_mul hcm hd, pd_mul hc hm, pd_const] at he
  have hD : partialDeriv k s.d p = deltaD (s.a p) (s.b p) (s.c p)
    (s.q p k 0 0 + s.q p k 0 0) (s.q p k 0 1 + s.q p k 1 0)
    (s.q p k 1 1 + s.q p k 1 1) := by
    unfold d deltaD
    have hac : DifferentiableAt ℝ (fun x => s.a x * s.c x) p := (hg 0 0).mul (hg 1 1)
    have hbb : DifferentiableAt ℝ (fun x => s.b x * s.b x) p := (hg 0 1).mul (hg 0 1)
    rw [pd_sub hac hbb, pd_mul (hg 0 0) (hg 1 1), pd_mul (hg 0 1) (hg 0 1)]
    simp only [s.pd_g hp] <;> ring
  have hnum : partialDeriv k (fun x => numerator (s.a x) (s.b x) (s.c x) (s.h x)) p =
      deltaNum (s.a p) (s.b p) (s.c p)
        (s.q p k 0 0 + s.q p k 0 0) (s.q p k 0 1 + s.q p k 1 0)
        (s.q p k 1 1 + s.q p k 1 1) (s.h p)
        (fun i j => s.R p k i j + pair (s.I p) (s.h p) (s.q p) k i j) := by
    unfold numerator deltaNum
    have h₀ : DifferentiableAt ℝ (fun x => s.c x * s.h x 0 0) p := (hg 1 1).mul (hh 0 0)
    have h₁ : DifferentiableAt ℝ (fun x => s.b x * s.h x 0 1) p := (hg 0 1).mul (hh 0 1)
    have h₂ : DifferentiableAt ℝ (fun x => s.b x * s.h x 1 0) p := (hg 0 1).mul (hh 1 0)
    have h₃ : DifferentiableAt ℝ (fun x => s.a x * s.h x 1 1) p := (hg 0 0).mul (hh 1 1)
    have h₄ : DifferentiableAt ℝ (fun x => s.c x * s.h x 0 0 - s.b x * s.h x 0 1) p :=
      h₀.sub h₁
    have h₅ : DifferentiableAt ℝ
        (fun x => s.c x * s.h x 0 0 - s.b x * s.h x 0 1 - s.b x * s.h x 1 0) p :=
      h₄.sub h₂
    rw [pd_add h₅ h₃, pd_sub h₄ h₂, pd_sub h₀ h₁,
      pd_mul (hg 1 1) (hh 0 0), pd_mul (hg 0 1) (hh 0 1),
      pd_mul (hg 0 1) (hh 1 0), pd_mul (hg 0 0) (hh 1 1)]
    simp only [s.pd_g hp, s.pd_h hp] <;> ring
  rw [hD, hnum] at he
  simpa only [zero_mul, zero_add] using he

lemma lap_proj (p : Coordinates) (v : Ambient) :
    laplaceBeltrami s.X s.N p ⬝ᵥ v =
      ∑ i, ∑ j, s.I p i j * (partialDeriv i (partialDeriv j s.N) p ⬝ᵥ v -
        ∑ l, gamma (s.I p) (s.q p) i j l * (partialDeriv l s.N p ⬝ᵥ v)) := by
  simp only [laplaceBeltrami, s.inv_eq, s.gamma_eq, Fin.sum_univ_two,
    add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]

lemma h_symm {p : Coordinates} (hp : p ∈ s.U) : s.h p 1 0 = s.h p 0 1 :=
  congrArg (fun z => z ⬝ᵥ s.N p) (s.S_symm hp 1 0)

lemma lap_tan {p : Coordinates} (hp : p ∈ s.U) (k : Fin 2) :
    laplaceBeltrami s.X s.N p ⬝ᵥ s.T k p = -2 * partialDeriv k (meanCurvature s.X) p := by
  rw [s.lap_proj]
  simp only [s.pd2_tan hp, s.dn_tan hp]
  have hel :
      (∑ i, ∑ j, s.I p i j *
        (-s.R p k i j - pair (s.I p) (s.h p) (s.q p) i j k -
          pair (s.I p) (s.h p) (s.q p) j i k -
          ∑ l, gamma (s.I p) (s.q p) i j l * -s.h p l k)) =
        tangentLap (s.I p) (s.h p) (s.q p) (s.R p k) k := by
    simp only [tangentLap, Fin.sum_univ_two]
    ring
  rw [hel]
  have ha := algebra_tangent (s.a p) (s.b p) (s.c p) (s.h p) (s.R p k)
    (s.q p) k (s.dpos hp).ne' (s.h_symm hp)
    (fun l => congrArg (fun z => z ⬝ᵥ s.T l p) (s.S_symm hp 1 0))
  have hi : weight (s.a p) (s.b p) (s.c p) = s.I p := rfl
  dsimp only at ha
  rw [hi] at ha
  change tangentLap (s.I p) (s.h p) (s.q p) (s.R p k) k * s.d p =
    -_ + numerator (s.a p) (s.b p) (s.c p) (s.h p) / s.d p * _ at ha
  have hb := s.deriv_mean hp k
  have he : numerator (s.a p) (s.b p) (s.c p) (s.h p) / s.d p =
      2 * meanCurvature s.X p := by rw [s.mean_eq]; ring
  rw [he] at ha
  apply mul_right_cancel₀ (s.dpos hp).ne'
  linear_combination ha + hb

lemma lap_norm {p : Coordinates} (hp : p ∈ s.U) :
    laplaceBeltrami s.X s.N p ⬝ᵥ s.N p =
      -(2 * (2 * meanCurvature s.X p ^ 2 - gaussianCurvature s.X p)) := by
  rw [s.lap_proj, s.mean_eq]
  simp only [s.pd2_norm hp, s.dn_orth hp, mul_zero, Finset.sum_const_zero, sub_zero]
  have he := algebra_normal (s.a p) (s.b p) (s.c p) (s.h p) (s.dpos hp).ne' (s.h_symm hp)
  change _ = -(2 * (2 * (numerator (s.a p) (s.b p) (s.c p) (s.h p) / s.d p / 2)^2 -
    (s.h p).det / (s.g p).det))
  rw [s.det_g, Matrix.det_fin_two]
  exact he

noncomputable abbrev grad (p : Coordinates) : Ambient :=
  ∑ i, ∑ j, (inverseMetric s.X p i j * partialDeriv i (meanCurvature s.X) p) • s.T j p

lemma grad_tan {p : Coordinates} (hp : p ∈ s.U) (k : Fin 2) :
    s.grad p ⬝ᵥ s.T k p = partialDeriv k (meanCurvature s.X) p := by
  have he := algebra_inverse (s.a p) (s.b p) (s.c p) (s.dpos hp).ne'
    (fun i => partialDeriv i (meanCurvature s.X) p) k
  change (∑ i, ∑ j, s.I p i j * partialDeriv i (meanCurvature s.X) p *
    Gram (s.a p) (s.b p) (s.c p) j k) = _ at he
  rw [← s.g_eq] at he
  simp only [s.inv_eq, Fin.sum_univ_two, add_dotProduct, smul_dotProduct, smul_eq_mul]
  simp only [Fin.sum_univ_two] at he
  exact he

lemma grad_norm (p : Coordinates) : s.grad p ⬝ᵥ s.N p = 0 := by
  have hh (j : Fin 2) : s.T j p ⬝ᵥ s.N p = 0 := by rw [dotProduct_comm, s.N_orth]
  simp only [Fin.sum_univ_two, add_dotProduct, smul_dotProduct, smul_eq_mul,
    hh, mul_zero, add_zero]

lemma frame_ext {p : Coordinates} (hp : p ∈ s.U) (u v : Ambient)
    (ht : ∀ i, u ⬝ᵥ s.T i p = v ⬝ᵥ s.T i p) (hn : u ⬝ᵥ s.N p = v ⬝ᵥ s.N p) : u = v := by
  calc
    u = _ := s.frame hp u
    _ = _ := by simp only [ht, hn]
    _ = v := (s.frame hp v).symm

end Chart
end SurfaceCalculation

theorem OMA.solution : type_of% @OMA.S_mo_227959.main := by
  intro U hU X hX hreg p hp
  let s : SurfaceCalculation.Chart := ⟨U, X, hU, hX, hreg⟩
  let C := 2 * (2 * meanCurvature X p ^ 2 - gaussianCurvature X p)
  change laplaceBeltrami s.X s.N p = (-2 : ℝ) • s.grad p - C • s.N p
  apply s.frame_ext hp
  · intro k
    rw [s.lap_tan hp, sub_dotProduct, smul_dotProduct, smul_dotProduct,
      s.grad_tan hp, s.N_orth, smul_zero, sub_zero]
    rfl
  · rw [s.lap_norm hp, sub_dotProduct, smul_dotProduct, smul_dotProduct,
      s.grad_norm, s.N_sq hp, smul_zero]
    change -C = 0 - C * 1
    ring
