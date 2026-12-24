import OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1

-- Problem: Erdős Problem 99 (Step R3.H3.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1)
-- Credit: @Stratkoss

/-! # Free capacity of a disk: a rational two-for-three replacement on a translated triangular lattice

The entries in the certificate use thousandths for phase and slope,
millionths for the radial cutoff and the coordinates. -/

namespace FreeCapacity

structure Row where
  d : ℤ
  stop : ℤ
  p : ℤ
  q : ℤ
  a : ℤ
  b : ℤ
  x : ℤ
  y : ℤ
  c : ℤ
  e : ℤ

def table : List Row := [
  ⟨0,50,77,997049,1128815,777565,1888960,127801,2741067,651178⟩,
  ⟨50,100,80,996816,1127043,778994,1885640,127424,2738998,648759⟩,
  ⟨100,150,82,996655,1125129,780531,1882040,127003,2736752,646116⟩,
  ⟨150,200,85,996407,1123097,782155,1878200,126539,2734353,643271⟩,
  ⟨200,250,88,996151,1120926,783879,1874080,126025,2731776,640192⟩,
  ⟨250,300,91,995886,1118599,785717,1869640,125451,2728996,636840⟩,
  ⟨300,350,95,995518,1116077,787696,1864800,124803,2725960,633147⟩,
  ⟨350,400,99,995136,1113364,789810,1859560,124074,2722669,629102⟩,
  ⟨400,450,103,994738,1110424,792085,1853840,123246,2719071,624629⟩,
  ⟨450,500,108,994219,1107222,794542,1847560,122297,2715114,619650⟩,
  ⟨500,550,113,993676,1103706,797217,1840600,121199,2710722,614046⟩,
  ⟨550,600,119,992994,1099827,800139,1832840,119914,2705816,607687⟩,
  ⟨600,650,125,992278,1095503,803363,1824080,118389,2700268,600368⟩,
  ⟨650,700,133,991272,1090658,806932,1814120,116557,2693949,591857⟩,
  ⟨700,750,142,990068,1085173,810918,1802640,114316,2686653,581788⟩,
  ⟨750,800,153,988498,1078836,815454,1789080,111488,2678019,569524⟩,
  ⟨800,850,166,986501,1071371,820702,1772640,107795,2667533,554085⟩,
  ⟨850,900,183,983665,1062323,826928,1751920,102724,2654302,533672⟩,
  ⟨900,925,207,979241,1050854,834612,1724080,95165,2636518,504390⟩,
  ⟨925,950,224,975819,1043638,839330,1705400,89605,2624599,483408⟩,
  ⟨950,965,247,970824,1034834,844967,1680960,81726,2609046,454103⟩,
  ⟨965,980,267,966155,1028300,849068,1661240,74857,2596549,428700⟩,
  ⟨980,990,296,958876,1020133,854095,1633800,64521,2579276,390224⟩,
  ⟨990,1000,300,957827,1012930,858440,1605400,52838,2561600,345561⟩]

def Good (r : Row) : Prop :=
  0 ≤ r.d ∧ r.d < r.stop ∧ r.stop ≤ 1000 ∧
  0 < r.p ∧ r.p ≤ 300 ∧ 950000 < r.q ∧ r.q ≤ 998000 ∧
  r.q^2*(1000000+r.p^2) ≥ 10^18 ∧ r.p*(3750-r.d) ≤ 828000 ∧
  1000000 ≤ r.a ∧ r.a ≤ 1130000 ∧ 140000 ≤ r.b ∧ r.b ≤ 860000 ∧
  1500000 ≤ r.x ∧ r.x ≤ 2000000 ∧ 0 ≤ r.y ∧ r.y ≤ 860000 ∧
  2560000 ≤ r.c ∧ r.c ≤ 2750000 ∧ 140000 ≤ r.e ∧ r.e ≤ 860000 ∧
  r.p*(r.a-1000*r.d)+1000*r.b ≤ 865985000 ∧
  r.p*(r.x-1000*r.d)+1000*r.y ≤ 865985000 ∧
  r.p*(r.c-1000*r.d)+1000*r.e ≤ 865985000 ∧
  (r.a-500000)^2+r.b^2 ≥ 10^12 ∧
  (r.a-r.x)^2+(r.b-r.y)^2 ≥ 10^12 ∧
  (r.c-r.x)^2+(r.e-r.y)^2 ≥ 10^12 ∧
  (3500000-r.c)^2+r.e^2 ≥ 10^12 ∧
  (2000000-r.x)^2+(866025+r.y)^2 ≥ 10^12

instance (r : Row) : Decidable (Good r) := by unfold Good; infer_instance

def adjacent : ℤ → List Row → Bool
  | d, [] => d == 1000
  | d, r :: tail => (r.d == d) && adjacent r.stop tail

set_option maxHeartbeats 3000000 in
theorem certificate :
    table.all (fun r => decide (Good r)) = true ∧ adjacent 0 table = true ∧
    (table.map fun r => (r.stop-r.d)*(1000000-r.q)).sum = 9025435 ∧
    (table.map fun r => r.stop-r.d).sum = 1000 := by
  decide +kernel

lemma table_good (r : Row) (hr : r ∈ table) : Good r :=
  of_decide_eq_true ((List.all_eq_true.mp certificate.1) r hr)

open Real

lemma height : 0.866025 < √3/2 ∧ √3/2 < 0.866026 := by
  constructor <;> nlinarith [Real.sqrt_nonneg (3:ℝ),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

lemma patch_inside {R X Y p q d₀ d s t : ℝ} (hR : 10^6 ≤ R)
    (circle : X^2+Y^2=R^2) (_hX : 0 ≤ X) (hY : q*R ≤ Y)
    (hp : 0 < p) (hq : 0.95 < q) (slope : 1 ≤ q^2*(1+p^2))
    (hd₀ : 0 ≤ d₀) (hd : d₀ ≤ d) (hd' : d < 1)
    (hs : 1 ≤ s) (hs' : s ≤ 2.75) (ht : 0 ≤ t) (ht' : t ≤ 0.86)
    (fit : p*(s-d₀)+t ≤ 0.865985) :
    (X-d+s)^2+(Y-√3/2+t)^2 < R^2 := by
  have hy : 950000 ≤ Y := by nlinarith
  have hsl : X ≤ p*Y := by
    have hh := pow_le_pow_left₀ (by nlinarith : 0 ≤ q*R) hY 2
    have h1 := mul_le_mul_of_nonneg_right hh (show 0 ≤ 1+p^2 by positivity)
    have h2 := mul_le_mul_of_nonneg_right slope (sq_nonneg R)
    have h3 : X^2 ≤ (p*Y)^2 := by linarith only [h1,h2,circle]
    nlinarith [mul_nonneg hp.le (by linarith : 0 ≤ Y)]
  have l : (s-d)^2 ≤ 2.75^2 := by
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have k : (√3/2-t)^2 ≤ 1^2 := by
    exact pow_le_pow_left₀ (by linarith [height.1]) (by linarith [height.2]) _
  have hfit : p*(s-d)+t ≤ √3/2-0.00004 := by
    linarith only [mul_le_mul_of_nonneg_left hd hp.le,fit,height.1]
  linarith only [circle,l,k,hy,mul_le_mul_of_nonneg_left hfit (by linarith : 0 ≤ Y),
    mul_le_mul_of_nonneg_right hsl (by linarith : 0 ≤ s-d)]

lemma different_anchors {X Y X' Y' d d' d₀ p : ℝ}
    (circle : X^2+Y^2=X'^2+Y'^2) (hx : 0 ≤ X) (hx' : 0 ≤ X')
    (hy : 950000 ≤ Y) (hy' : 0 ≤ Y') (gap : Y'+√3/2 ≤ Y)
    (slope : X ≤ p*Y) (step : p*(3.75-d₀) ≤ 0.828)
    (h0 : 0 ≤ d₀) (h1 : d₀ ≤ d) (h2 : d < 1) (h3 : d' < 1) :
    X-d+2.75 < X'-d' := by
  have hh := pow_le_pow_left₀ hy' (show Y' ≤ Y-√3/2 by linarith) 2
  have hm := mul_le_mul_of_nonneg_right slope (by linarith : 0 ≤ 3.75-d₀)
  have he := mul_le_mul_of_nonneg_left step (by linarith : 0 ≤ Y)
  have hr := pow_le_pow_left₀ (show 0 ≤ 3.75-d₀ by linarith) (show 3.75-d₀ ≤ 4 by linarith) 2
  have hsq : (X+(3.75-d₀))^2 < X'^2 := by
    linarith only [circle,hh,hm,he,hr,hy,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
      mul_le_mul_of_nonneg_right height.1.le (by linarith : 0 ≤ Y)]
  have : X+(3.75-d₀) < X' := by nlinarith
  linarith

theorem gain {R : ℝ} (hR : 10^6 ≤ R) :
    R/8 ≤ 12/(√3/2)*(((table.map fun r => (r.stop-r.d)*(1000000-r.q)).sum : ℤ) / (10^9:ℝ)*R -
      ((table.map fun r => r.stop-r.d).sum : ℤ)/(1000:ℝ)) := by
  rw [certificate.2.2.1,certificate.2.2.2,div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < √3/2)]
  push_cast
  nlinarith only [hR,mul_le_mul_of_nonneg_left height.2.le (by linarith : 0 ≤ R)]

end FreeCapacity

namespace FreeCapacity
open Set Metric MeasureTheory Real EuclideanGeometry
noncomputable section
open scoped ENNReal InnerProductSpace

lemma hex_norm_sq (u v : ℝ) :
    ‖(WithLp.toLp 2 ![u + v / 2, Real.sqrt 3 / 2 * v] : ℝ²)‖ ^ 2 = u ^ 2 + u * v + v ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith only [h3]

lemma hex_int_quad_pos {u v : ℤ} (h : u ≠ 0 ∨ v ≠ 0) :
    (1 : ℝ) ≤ (u : ℝ) ^ 2 + (u : ℝ) * (v : ℝ) + (v : ℝ) ^ 2 := by
  have hint : (2 : ℤ) ≤ 2 * (u ^ 2 + u * v + v ^ 2) := by
    have hsq : 2 * (u ^ 2 + u * v + v ^ 2) = u ^ 2 + v ^ 2 + (u + v) ^ 2 := by ring
    rw [hsq]
    have hsq1 : ∀ x : ℤ, x ≠ 0 → (1 : ℤ) ≤ x ^ 2 := fun x hx => by
      rcases lt_or_gt_of_ne hx with hlt | hgt <;> nlinarith
    rcases h with hu | hv
    · have hu1 := hsq1 u hu
      by_cases hv0 : v = 0
      · subst hv0; nlinarith
      · have hv1 := hsq1 v hv0
        nlinarith [sq_nonneg (u + v)]
    · have hv1 := hsq1 v hv
      by_cases hu0 : u = 0
      · subst hu0; nlinarith
      · have hu1 := hsq1 u hu0
        nlinarith [sq_nonneg (u + v)]
  have h1 : (1 : ℤ) ≤ u ^ 2 + u * v + v ^ 2 := by omega
  exact_mod_cast h1

lemma planar_ball_volume {p : ℝ²} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume (Metric.ball p ρ) = ENNReal.ofReal (Real.pi * ρ ^ 2) := by
  rw [EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  have hsqpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hgam : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
    have : (2 : ℝ) / 2 + 1 = 2 := by norm_num
    rw [this, Real.Gamma_two]
  rw [hsqpi, hgam, div_one, ← ENNReal.ofReal_pow hρ, ← ENNReal.ofReal_mul (sq_nonneg ρ)]
  congr 1; ring

lemma dist_ge_of_coord0 {p q : ℝ²} (h : 1 ≤ |p 0 - q 0|) : 1 ≤ dist p q := by
  have h1 : |p 0 - q 0| ≤ ‖p - q‖ := by
    simpa [PiLp.sub_apply] using PiLp.norm_apply_le (p - q) 0
  rw [dist_eq_norm]; linarith

lemma dist_ge_of_coord1 {p q : ℝ²} (h : 1 ≤ |p 1 - q 1|) : 1 ≤ dist p q := by
  have h1 : |p 1 - q 1| ≤ ‖p - q‖ := by
    simpa [PiLp.sub_apply] using PiLp.norm_apply_le (p - q) 1
  rw [dist_eq_norm]; linarith

abbrev pt (x y : ℝ) : ℝ² := WithLp.toLp 2 ![x,y]
noncomputable abbrev H : ℝ := √3/2
lemma hs : H^2 = 3/4 := by unfold H; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
lemma ns (x : ℝ²) : ‖x‖^2 = x 0^2+x 1^2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.norm_eq_abs]
lemma ds (x y : ℝ²) : dist x y^2 = (x 0-y 0)^2+(x 1-y 1)^2 := by
  rw [dist_eq_norm,ns]; rfl

noncomputable def lat (i : ℤ × ℤ) := pt (i.1+i.2/2 : ℝ) (H*i.2)
lemma lsub (i j : ℤ × ℤ) : lat i-lat j = lat (i-j) := by
  ext k; fin_cases k <;> simp [lat,pt] <;> ring
lemma lsep (i j : ℤ × ℤ) (hne : i ≠ j) : 1 ≤ dist (lat i) (lat j) := by
  have hn : i.1-j.1 ≠ 0 ∨ i.2-j.2 ≠ 0 := by
    by_contra! h; apply hne; ext <;> omega
  have hh : 1 ≤ dist (lat i) (lat j)^2 := by
    rw [dist_eq_norm,lsub,lat,hex_norm_sq]
    simpa using hex_int_quad_pos hn
  nlinarith [dist_nonneg (x := lat i) (y := lat j)]

def axes : Finset (ℤ × ℤ) := {(1,0),(-1,0),(0,1),(0,-1),(-1,1),(1,-1)}
abbrev Frame := ↥axes × Bool
lemma axsq (i : ↥axes) : (lat i.val) 0 ^2 + (lat i.val) 1 ^2 = 1 := by
  rw [← ns,lat,hex_norm_sq]
  obtain ⟨i,hi⟩ := i
  simp [axes] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

noncomputable def rot (i : ↥axes) : ℝ² ≃ₗᵢ[ℝ] ℝ² :=
  let u := lat i.val
  let L : ℝ² →ₗ[ℝ] ℝ² :=
    { toFun := fun z => pt (u 0*z 0-u 1*z 1) (u 1*z 0+u 0*z 1)
      map_add' := fun x y => by ext k; fin_cases k <;> simp [pt] <;> ring
      map_smul' := fun c x => by ext k; fin_cases k <;> simp [pt] <;> ring }
  { L with
    invFun := fun z => pt (u 0*z 0+u 1*z 1) (-u 1*z 0+u 0*z 1)
    left_inv := fun z => by
      have hh : u 0^2+u 1^2=1 := axsq i
      ext k; fin_cases k <;> simp [L]
      · linear_combination z 0 * hh
      · linear_combination z 1 * hh
    right_inv := fun z => by
      have hh : u 0^2+u 1^2=1 := axsq i
      ext k; fin_cases k <;> simp [L]
      · linear_combination z 0 * hh
      · linear_combination z 1 * hh
    norm_map' := fun z => by
      change ‖L z‖ = ‖z‖
      have hh : u 0^2+u 1^2=1 := axsq i
      have he : ‖L z‖^2=‖z‖^2 := by
        rw [ns,ns]; simp [L,pt]
        linear_combination (z 0^2+z 1^2)*hh
      nlinarith [norm_nonneg (L z),norm_nonneg z] }

noncomputable def mirror : ℝ² ≃ₗᵢ[ℝ] ℝ² :=
  let L : ℝ² →ₗ[ℝ] ℝ² :=
    { toFun := fun z => pt (-z 0) (z 1)
      map_add' := fun x y => by ext k; fin_cases k <;> simp [pt]; ring
      map_smul' := fun c x => by ext k; fin_cases k <;> simp [pt] }
  { L with
    invFun := L
    left_inv := fun z => by ext k; fin_cases k <;> simp [L,pt]
    right_inv := fun z => by ext k; fin_cases k <;> simp [L,pt]
    norm_map' := fun z => by
      change ‖L z‖ = ‖z‖
      have he : ‖L z‖^2=‖z‖^2 := by rw [ns,ns]; simp [L,pt]
      nlinarith [norm_nonneg (L z),norm_nonneg z] }

noncomputable def frame (i : Frame) : ℝ² ≃ₗᵢ[ℝ] ℝ² :=
  if i.2 then (rot i.1).trans mirror else rot i.1

lemma frame_lat (i : Frame) (j : ℤ × ℤ) : ∃ k, frame i (lat j) = lat k := by
  let m := i.1.val.1
  let n := i.1.val.2
  let a := m*j.1-n*j.2
  let b := m*j.2+n*j.1+n*j.2
  have e : rot i.1 (lat j) = lat (a,b) := by
    change pt _ _ = _
    ext k; fin_cases k <;> simp [lat,pt,a,b,m,n]
    · linear_combination -(i.1.val.2:ℝ)*(j.2:ℝ)*hs
    · ring
  unfold frame; split
  · refine ⟨(-a-b,b),?_⟩
    rw [LinearIsometryEquiv.trans_apply,e]
    change pt _ _ = _
    ext k; fin_cases k <;> simp [lat,pt]; ring
  · exact ⟨_,e⟩




def pole (i : ↥axes) (R : ℝ) := pt (R * lat i.val 1) (R * lat i.val 0)

lemma frame_pole (i : Frame) (R : ℝ) : frame i (pole i.1 R) = pt 0 R := by
  have hh : rot i.1 (pole i.1 R) = pt 0 R := by
    change pt _ _ = _
    ext k; fin_cases k <;> simp [pole,pt]
    · ring
    · linear_combination R * axsq i.1
  unfold frame; split
  · rw [LinearIsometryEquiv.trans_apply,hh]
    change pt _ _ = _
    simp [pt]
  · exact hh

def Sector (R : ℝ) (x : ℝ²) : Prop :=
  2 ≤ x 0 ∧ x 0 ≤ 0.31*R ∧ 0.94*R ≤ x 1 ∧ x 1 ≤ R

lemma sector_dist {i : Frame} {R : ℝ} (hR : 10^6 ≤ R) {x : ℝ²}
    (hx : Sector R (frame i x)) : dist x (pole i.1 R) ≤ 0.4*R := by
  obtain ⟨a,b,c,d⟩ := hx
  rw [← (frame i).isometry.dist_eq x,frame_pole]
  have h := ds (frame i x) (pt 0 R)
  simp [pt] at h
  have h1 := pow_le_pow_left₀ (by linarith : 0 ≤ frame i x 0) b 2
  have h2 := pow_le_pow_left₀ (sub_nonneg.mpr d)
    (show R-frame i x 1 ≤ 0.06*R by linarith) 2
  nlinarith only [h,h1,h2,hR,sq_nonneg R]

lemma sector_sep {i j : Frame} {R : ℝ} (hR : 10^6 ≤ R) {x y : ℝ²}
    (hx : Sector R (frame i x)) (hy : Sector R (frame j y)) (hne : i ≠ j) :
    1 ≤ dist x y := by
  by_cases same : i.1 = j.1
  · obtain ⟨i,u⟩ := i; obtain ⟨j,v⟩ := j
    change i = j at same
    subst j
    rw [← (rot i).isometry.dist_eq x]
    apply dist_ge_of_coord0
    have a := hx.1
    have b := hy.1
    cases u <;> cases v <;> first | exact (hne rfl).elim |
      (simp [frame,mirror,pt] at a b; rw [le_abs]; first | left;linarith | right;linarith)
  have he : R ≤ dist (pole i.1 R) (pole j.1 R) := by
    have h := lsep i.1.val j.1.val (fun h => same (Subtype.ext h))
    have hh : dist (pole i.1 R) (pole j.1 R)^2 =
        (R*dist (lat i.1.val) (lat j.1.val))^2 := by
      rw [ds,mul_pow,ds]; simp [pole,pt]; ring
    have hle : R ≤ R*dist (lat i.1.val) (lat j.1.val) := by nlinarith
    nlinarith only [hR,hh,hle,dist_nonneg (x := pole i.1 R) (y := pole j.1 R)]
  have ex := sector_dist hR hx
  have ey := sector_dist hR hy
  rw [dist_comm x] at ex
  linarith only [he,ex,ey,hR,dist_triangle (pole i.1 R) x (pole j.1 R),
    dist_triangle x y (pole j.1 R)]

def Row.d0 (r : Row) : ℝ := r.d/1000
def Row.d1 (r : Row) : ℝ := r.stop/1000
def Row.slope (r : Row) : ℝ := r.p/1000
def Row.cut (r : Row) : ℝ := r.q/1000000
def Row.xs (r : Row) : Fin 3 → ℝ :=
  ![r.a/1000000,r.x/1000000,r.c/1000000]
def Row.ys (r : Row) : Fin 3 → ℝ :=
  ![r.b/1000000,r.y/1000000,r.e/1000000]

def Valid (r : Row) : Prop :=
  0 ≤ r.d0 ∧ r.d0 < r.d1 ∧ r.d1 ≤ 1 ∧
  0 < r.slope ∧ r.slope ≤ 0.3 ∧ 0.95 < r.cut ∧ r.cut ≤ 0.998 ∧
  1 ≤ r.cut^2*(1+r.slope^2) ∧ r.slope*(3.75-r.d0) ≤ 0.828 ∧
  (∀ k, 1 ≤ r.xs k ∧ r.xs k ≤ 2.75 ∧ 0 ≤ r.ys k ∧ r.ys k ≤ 0.86 ∧
    r.slope*(r.xs k-r.d0)+r.ys k ≤ 0.865985) ∧
  (∀ k l, k ≠ l → 1 ≤ (r.xs k-r.xs l)^2+(r.ys k-r.ys l)^2) ∧
  (∀ k, 1 ≤ (r.xs k-0.5)^2+(r.ys k)^2 ∧ 1 ≤ (r.xs k-3.5)^2+(r.ys k)^2) ∧
  (∀ k, 1 ≤ H+r.ys k ∨ (1.5 ≤ r.xs k ∧ r.xs k ≤ 2 ∧
    1 ≤ (2-r.xs k)^2+(H+r.ys k)^2))


/-
## Part (a): `Good r → Valid r` and `table_valid` (`t-neon`)
-/

lemma good_valid {r : Row} (hr : Good r) : Valid r := by
  obtain ⟨hd0, hds, hs1000, hp0, hp300, hqlo, hqhi, hqslope, hstep,
    ha_lo, ha_hi, hb_lo, hb_hi, hx_lo, hx_hi, hy_lo, hy_hi, hc_lo, hc_hi, he_lo, he_hi,
    hfita, hfitx, hfitc, hd_a5, hd_ax, hd_cx, hd_c35, hd_xbot⟩ := hr
  have hd0' : (0 : ℝ) ≤ (r.d : ℝ) := by exact_mod_cast hd0
  have hds' : (r.d : ℝ) < (r.stop : ℝ) := by exact_mod_cast hds
  have hs1000' : (r.stop : ℝ) ≤ 1000 := by exact_mod_cast hs1000
  have hp0' : (0 : ℝ) < (r.p : ℝ) := by exact_mod_cast hp0
  have hp300' : (r.p : ℝ) ≤ 300 := by exact_mod_cast hp300
  have hqlo' : (950000 : ℝ) < (r.q : ℝ) := by exact_mod_cast hqlo
  have hqhi' : (r.q : ℝ) ≤ 998000 := by exact_mod_cast hqhi
  have hqslope' : (10 ^ 18 : ℝ) ≤ (r.q : ℝ) ^ 2 * (1000000 + (r.p : ℝ) ^ 2) := by
    exact_mod_cast hqslope
  have hstep' : (r.p : ℝ) * (3750 - (r.d : ℝ)) ≤ 828000 := by exact_mod_cast hstep
  have ha_lo' : (1000000 : ℝ) ≤ (r.a : ℝ) := by exact_mod_cast ha_lo
  have ha_hi' : (r.a : ℝ) ≤ 1130000 := by exact_mod_cast ha_hi
  have hb_lo' : (140000 : ℝ) ≤ (r.b : ℝ) := by exact_mod_cast hb_lo
  have hb_hi' : (r.b : ℝ) ≤ 860000 := by exact_mod_cast hb_hi
  have hx_lo' : (1500000 : ℝ) ≤ (r.x : ℝ) := by exact_mod_cast hx_lo
  have hx_hi' : (r.x : ℝ) ≤ 2000000 := by exact_mod_cast hx_hi
  have hy_lo' : (0 : ℝ) ≤ (r.y : ℝ) := by exact_mod_cast hy_lo
  have hy_hi' : (r.y : ℝ) ≤ 860000 := by exact_mod_cast hy_hi
  have hc_lo' : (2560000 : ℝ) ≤ (r.c : ℝ) := by exact_mod_cast hc_lo
  have hc_hi' : (r.c : ℝ) ≤ 2750000 := by exact_mod_cast hc_hi
  have he_lo' : (140000 : ℝ) ≤ (r.e : ℝ) := by exact_mod_cast he_lo
  have he_hi' : (r.e : ℝ) ≤ 860000 := by exact_mod_cast he_hi
  have hfita' : (r.p : ℝ) * ((r.a : ℝ) - 1000 * (r.d : ℝ)) + 1000 * (r.b : ℝ) ≤ 865985000 := by
    exact_mod_cast hfita
  have hfitx' : (r.p : ℝ) * ((r.x : ℝ) - 1000 * (r.d : ℝ)) + 1000 * (r.y : ℝ) ≤ 865985000 := by
    exact_mod_cast hfitx
  have hfitc' : (r.p : ℝ) * ((r.c : ℝ) - 1000 * (r.d : ℝ)) + 1000 * (r.e : ℝ) ≤ 865985000 := by
    exact_mod_cast hfitc
  have hd_a5' : (10 ^ 12 : ℝ) ≤ ((r.a : ℝ) - 500000) ^ 2 + (r.b : ℝ) ^ 2 := by
    exact_mod_cast hd_a5
  have hd_ax' : (10 ^ 12 : ℝ) ≤ ((r.a : ℝ) - (r.x : ℝ)) ^ 2 + ((r.b : ℝ) - (r.y : ℝ)) ^ 2 := by
    exact_mod_cast hd_ax
  have hd_cx' : (10 ^ 12 : ℝ) ≤ ((r.c : ℝ) - (r.x : ℝ)) ^ 2 + ((r.e : ℝ) - (r.y : ℝ)) ^ 2 := by
    exact_mod_cast hd_cx
  have hd_c35' : (10 ^ 12 : ℝ) ≤ (3500000 - (r.c : ℝ)) ^ 2 + (r.e : ℝ) ^ 2 := by
    exact_mod_cast hd_c35
  have hd_xbot' : (10 ^ 12 : ℝ) ≤ (2000000 - (r.x : ℝ)) ^ 2 + (866025 + (r.y : ℝ)) ^ 2 := by
    exact_mod_cast hd_xbot
  unfold Valid Row.d0 Row.d1 Row.slope Row.cut
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith only [hqslope']
  · nlinarith only [hstep']
  · intro k; fin_cases k <;> simp [Row.xs, Row.ys] <;>
      refine ⟨by linarith, by linarith, by linarith, by linarith, by nlinarith⟩
  · intro k l hne; fin_cases k <;> fin_cases l <;>
      (try exact (hne rfl).elim) <;>
      simp [Row.xs, Row.ys]
    · nlinarith only [hd_ax']
    · nlinarith only [ha_hi', hc_lo']
    · nlinarith only [hd_ax']
    · nlinarith only [hd_cx']
    · nlinarith only [ha_hi', hc_lo']
    · nlinarith only [hd_cx']
  · intro k; fin_cases k <;> simp [Row.xs, Row.ys]
    · exact ⟨by nlinarith only [hd_a5'], by nlinarith only [ha_hi']⟩
    · exact ⟨by nlinarith only [hx_lo'], by nlinarith only [hx_hi']⟩
    · exact ⟨by nlinarith only [hc_lo'], by nlinarith only [hd_c35']⟩
  · intro k; fin_cases k <;> simp [Row.xs, Row.ys]
    · left; have := height.1; unfold H; linarith
    · right; refine ⟨by linarith, by linarith, ?_⟩
      have hH : (0.866025 : ℝ) < H := height.1
      nlinarith only [hd_xbot', hH, hy_lo']
    · left; have := height.1; unfold H; linarith

lemma table_valid {r : Row} (hr : r ∈ table) : Valid r :=
  good_valid (table_good r hr)

/-
## Part (b): Local geometry and separation of a single replacement from the entire shifted lattice (`t-neon`)
-/

def anchorPt (r : Row) (R : ℝ) (p : ℝ²) : Prop :=
  r.cut * R ≤ p 1 ∧ p 1 ≤ R - 1 ∧
  √(R ^ 2 - p 1 ^ 2) - r.d1 < p 0 ∧ p 0 < √(R ^ 2 - p 1 ^ 2) - r.d0

noncomputable def patchPt (r : Row) (anchor : ℝ²) (k : Fin 3) : ℝ² :=
  anchor + pt (r.xs k) (r.ys k - H)

lemma anchor_X_bounds {r : Row} {R : ℝ} {p : ℝ²} (hR : 10 ^ 6 ≤ R) (hr : Valid r)
    (hp : anchorPt r R p) :
    1000 < √(R ^ 2 - p 1 ^ 2) ∧ √(R ^ 2 - p 1 ^ 2) ≤ r.slope * p 1 := by
  obtain ⟨_, _, _, hp_pos, _, hq_lo, _, hq_slope, _, _, _, _, _⟩ := hr
  obtain ⟨hY_lo, hY_hi, _, _⟩ := hp
  have hY_ge : 950000 ≤ p 1 := by nlinarith only [hY_lo, hq_lo, hR]
  have hR2_sub : 1000 ^ 2 < R ^ 2 - p 1 ^ 2 := by nlinarith only [hR, hY_hi, hY_ge]
  have hX_gt : 1000 < √(R ^ 2 - p 1 ^ 2) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000)]
    exact Real.sqrt_lt_sqrt (by positivity) hR2_sub
  have hX_sq : √(R ^ 2 - p 1 ^ 2) ^ 2 = R ^ 2 - p 1 ^ 2 :=
    Real.sq_sqrt (by nlinarith only [hR2_sub])
  have hX_le : √(R ^ 2 - p 1 ^ 2) ≤ r.slope * p 1 := by
    have hh := pow_le_pow_left₀ (by nlinarith only [hq_lo, hR] : 0 ≤ r.cut * R) hY_lo 2
    have h1 := mul_le_mul_of_nonneg_right hh (show 0 ≤ 1 + r.slope ^ 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_right hq_slope (sq_nonneg R)
    have h3 : √(R ^ 2 - p 1 ^ 2) ^ 2 ≤ (r.slope * p 1) ^ 2 := by linarith only [h1, h2, hX_sq]
    nlinarith only [h3, Real.sqrt_nonneg (R ^ 2 - p 1 ^ 2), mul_nonneg hp_pos.le (by linarith : 0 ≤ p 1)]
  exact ⟨hX_gt, hX_le⟩

lemma anchor_in_disk {r : Row} {R : ℝ} {p : ℝ²} (hR : 10 ^ 6 ≤ R) (hr : Valid r)
    (hp : anchorPt r R p) : ‖p‖ < R := by
  have hX := (anchor_X_bounds hR hr hp).1
  have hX_sq : √(R ^ 2 - p 1 ^ 2) ^ 2 = R ^ 2 - p 1 ^ 2 := by
    refine Real.sq_sqrt ?_
    by_contra hlt; push Not at hlt
    rw [Real.sqrt_eq_zero_of_nonpos hlt.le] at hX; linarith
  have hp0_pos : 0 < p 0 := by linarith [hp.2.2.1, hr.2.2.1]
  have hp0_lt : p 0 < √(R ^ 2 - p 1 ^ 2) := by linarith [hp.2.2.2, hr.1]
  have hns : ‖p‖ ^ 2 < R ^ 2 := by
    rw [ns]; nlinarith only [hp0_pos, hp0_lt, hX_sq]
  nlinarith only [hns, norm_nonneg p, hR]

lemma patch_in_disk {r : Row} {R : ℝ} {anchor : ℝ²} (hR : 10 ^ 6 ≤ R) (hr : Valid r)
    (ha : anchorPt r R anchor) (k : Fin 3) : ‖patchPt r anchor k‖ < R := by
  set X := √(R ^ 2 - anchor 1 ^ 2)
  set d := X - anchor 0
  have hX_gt := (anchor_X_bounds hR hr ha).1
  have hX_sq : X ^ 2 + anchor 1 ^ 2 = R ^ 2 := by
    have hnn : 0 ≤ R ^ 2 - anchor 1 ^ 2 := by
      by_contra hlt; push Not at hlt
      rw [Real.sqrt_eq_zero_of_nonpos hlt.le] at hX_gt; linarith
    have h := Real.sq_sqrt hnn
    linarith
  have hd_lo : r.d0 ≤ d := by linarith [ha.2.2.2]
  have hd_hi : d < 1 := by linarith [ha.2.2.1, hr.2.2.1]
  have hk := hr.2.2.2.2.2.2.2.2.2.1 k
  have hlt := patch_inside hR hX_sq (by linarith) ha.1 hr.2.2.2.1 hr.2.2.2.2.2.1
    hr.2.2.2.2.2.2.2.1 hr.1 hd_lo hd_hi hk.1 hk.2.1 hk.2.2.1 hk.2.2.2.1 hk.2.2.2.2
  have hns : ‖patchPt r anchor k‖ ^ 2 < R ^ 2 := by
    rw [ns]
    have h0 : (patchPt r anchor k) 0 = X - d + r.xs k := by
      simp [patchPt, pt, d]
    have h1 : (patchPt r anchor k) 1 = anchor 1 - √3 / 2 + r.ys k := by
      simp [patchPt, pt, H]; ring
    rw [h0, h1]; exact hlt
  nlinarith only [hns, norm_nonneg (patchPt r anchor k), hR]

lemma anchor_in_sector {r : Row} {R : ℝ} {anchor : ℝ²} (hR : 10 ^ 6 ≤ R) (hr : Valid r)
    (ha : anchorPt r R anchor) : Sector R anchor := by
  obtain ⟨hX_gt, hX_le⟩ := anchor_X_bounds hR hr ha
  have hY_ge : 950000 ≤ anchor 1 := by nlinarith only [ha.1, hr.2.2.2.2.2.1, hR]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [ha.2.2.1, hr.2.2.1, hX_gt]
  · nlinarith only [ha.2.2.2, hr.1, hX_le, hr.2.2.2.2.1, ha.2.1, hY_ge, hR]
  · nlinarith only [ha.1, hr.2.2.2.2.2.1, hR]
  · linarith [ha.2.1]

lemma patch_in_sector {r : Row} {R : ℝ} {anchor : ℝ²} (hR : 10 ^ 6 ≤ R) (hr : Valid r)
    (ha : anchorPt r R anchor) (k : Fin 3) : Sector R (patchPt r anchor k) := by
  obtain ⟨hX_gt, hX_le⟩ := anchor_X_bounds hR hr ha
  have hY_ge : 950000 ≤ anchor 1 := by nlinarith only [ha.1, hr.2.2.2.2.2.1, hR]
  have hk := hr.2.2.2.2.2.2.2.2.2.1 k
  have h0 : (patchPt r anchor k) 0 = anchor 0 + r.xs k := by simp [patchPt, pt]
  have h1 : (patchPt r anchor k) 1 = anchor 1 + (r.ys k - H) := by simp [patchPt, pt]
  rw [Sector, h0, h1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [ha.2.2.1, hr.2.2.1, hX_gt, hk.1]
  · nlinarith only [ha.2.2.2, hr.1, hX_le, hr.2.2.2.2.1, ha.2.1, hY_ge, hk.2.1, hR]
  · have hH : H < 0.866026 := height.2
    nlinarith only [ha.1, hr.2.2.2.2.2.1, hk.2.2.1, hH, hR]
  · have hH : 0.866025 < H := height.1
    linarith [ha.2.1, hk.2.2.2.1, hH]

lemma removed_in_sector {r : Row} {R : ℝ} {anchor : ℝ²} (hR : 10 ^ 6 ≤ R) (hr : Valid r)
    (ha : anchorPt r R anchor) :
    Sector R (anchor + lat (2, -1)) ∧ Sector R (anchor + lat (3, -1)) := by
  obtain ⟨hX_gt, hX_le⟩ := anchor_X_bounds hR hr ha
  have hY_ge : 950000 ≤ anchor 1 := by nlinarith only [ha.1, hr.2.2.2.2.2.1, hR]
  have hH1 : 0.866025 < H := height.1
  have hH2 : H < 0.866026 := height.2
  constructor <;> (
    rw [Sector]
    simp only [PiLp.add_apply, lat, pt, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    refine ⟨by linarith [ha.2.2.1, hr.2.2.1, hX_gt],
      by nlinarith only [ha.2.2.2, hr.1, hX_le, hr.2.2.2.2.1, ha.2.1, hY_ge, hR],
      by nlinarith only [ha.1, hr.2.2.2.2.2.1, hH2, hR],
      by linarith [ha.2.1, hH1]⟩)

lemma patch_sep_self {r : Row} {anchor : ℝ²} (hr : Valid r) {k l : Fin 3} (hne : k ≠ l) :
    1 ≤ dist (patchPt r anchor k) (patchPt r anchor l) := by
  have hsq : 1 ≤ dist (patchPt r anchor k) (patchPt r anchor l) ^ 2 := by
    rw [ds]
    have h0 : (patchPt r anchor k) 0 - (patchPt r anchor l) 0 = r.xs k - r.xs l := by
      simp [patchPt, pt]
    have h1 : (patchPt r anchor k) 1 - (patchPt r anchor l) 1 = r.ys k - r.ys l := by
      simp [patchPt, pt]
    rw [h0, h1]
    exact hr.2.2.2.2.2.2.2.2.2.2.1 k l hne
  nlinarith only [hsq, dist_nonneg (x := patchPt r anchor k) (y := patchPt r anchor l)]

lemma patch_sep_lat {r : Row} {R : ℝ} {anchor : ℝ²} (hR : 10 ^ 6 ≤ R) (hr : Valid r)
    (ha : anchorPt r R anchor) (z : ℤ × ℤ) (hz_in : ‖anchor + lat z‖ < R)
    (hz_ne2 : z ≠ (2, -1)) (hz_ne3 : z ≠ (3, -1)) (k : Fin 3) :
    1 ≤ dist (patchPt r anchor k) (anchor + lat z) := by
  have hk := hr.2.2.2.2.2.2.2.2.2.1 k
  have hk_mid := hr.2.2.2.2.2.2.2.2.2.2.2.1 k
  have hk_bot := hr.2.2.2.2.2.2.2.2.2.2.2.2 k
  have h0_diff : (patchPt r anchor k) 0 - (anchor + lat z) 0 = r.xs k - ((z.1 : ℝ) + (z.2 : ℝ) / 2) := by
    simp [patchPt, lat, pt]
  have h1_diff : (patchPt r anchor k) 1 - (anchor + lat z) 1 = r.ys k - H - H * (z.2 : ℝ) := by
    simp [patchPt, lat, pt]
  have hH1 : 0.866025 < H := height.1
  by_cases hle3 : z.2 ≤ -3
  · apply dist_ge_of_coord1
    rw [h1_diff]
    have hz2 : (z.2 : ℝ) ≤ -3 := by exact_mod_cast hle3
    have hpos : 1 ≤ r.ys k - H - H * (z.2 : ℝ) := by nlinarith only [hk.2.2.1, hH1, hz2]
    exact hpos.trans (le_abs_self _)
  · by_cases heq2 : z.2 = -2
    · rcases hk_bot with hH_ge | ⟨hx_lo, hx_hi, hbot_sq⟩
      · apply dist_ge_of_coord1
        rw [h1_diff, heq2]; push_cast
        have hpos : 1 ≤ r.ys k - H - H * (-2) := by linarith
        exact hpos.trans (le_abs_self _)
      · have hsq : 1 ≤ dist (patchPt r anchor k) (anchor + lat z) ^ 2 := by
          rw [ds, h0_diff, h1_diff, heq2]; push_cast
          have h1eq : r.ys k - H - H * (-2) = H + r.ys k := by ring
          rw [h1eq]
          have hdx : (2 - r.xs k) ^ 2 ≤ (r.xs k - ((z.1 : ℝ) + (-2 : ℝ) / 2)) ^ 2 := by
            by_cases hz1 : z.1 = 3
            · rw [hz1]; push_cast; nlinarith
            · have hor : z.1 ≤ 2 ∨ 4 ≤ z.1 := by omega
              rcases hor with h2 | h4
              · have h2r : (z.1 : ℝ) ≤ 2 := by exact_mod_cast h2
                nlinarith only [hx_lo, hx_hi, h2r]
              · have h4r : (4 : ℝ) ≤ (z.1 : ℝ) := by exact_mod_cast h4
                nlinarith only [hx_lo, hx_hi, h4r]
          linarith only [hbot_sq, hdx]
        nlinarith only [hsq, dist_nonneg (x := patchPt r anchor k) (y := anchor + lat z)]
    · by_cases heq1 : z.2 = -1
      · have hne21 : z.1 ≠ 2 := fun h => hz_ne2 (Prod.ext h heq1)
        have hne31 : z.1 ≠ 3 := fun h => hz_ne3 (Prod.ext h heq1)
        have hor : z.1 ≤ 1 ∨ 4 ≤ z.1 := by omega
        have hsq : 1 ≤ dist (patchPt r anchor k) (anchor + lat z) ^ 2 := by
          rw [ds, h0_diff, h1_diff, heq1]; push_cast
          have h1eq : r.ys k - H - H * (-1) = r.ys k := by ring
          rw [h1eq]
          rcases hor with h1 | h4
          · have h1r : (z.1 : ℝ) ≤ 1 := by exact_mod_cast h1
            have hdx : (r.xs k - 0.5) ^ 2 ≤ (r.xs k - ((z.1 : ℝ) + (-1 : ℝ) / 2)) ^ 2 := by
              nlinarith only [hk.1, h1r]
            linarith only [hk_mid.1, hdx]
          · have h4r : (4 : ℝ) ≤ (z.1 : ℝ) := by exact_mod_cast h4
            have hdx : (r.xs k - 3.5) ^ 2 ≤ (r.xs k - ((z.1 : ℝ) + (-1 : ℝ) / 2)) ^ 2 := by
              nlinarith only [hk.2.1, h4r]
            linarith only [hk_mid.2, hdx]
        nlinarith only [hsq, dist_nonneg (x := patchPt r anchor k) (y := anchor + lat z)]
      · by_cases heq0 : z.2 = 0
        · apply dist_ge_of_coord0
          rw [h0_diff, heq0]; push_cast
          have hz1_le : z.1 ≤ 0 := by
            by_contra hgt; push Not at hgt
            have hz1_ge : (1 : ℝ) ≤ (z.1 : ℝ) := by exact_mod_cast hgt
            have hX_gt := (anchor_X_bounds hR hr ha).1
            have hX_sq : √(R ^ 2 - anchor 1 ^ 2) ^ 2 = R ^ 2 - anchor 1 ^ 2 := by
              refine Real.sq_sqrt ?_
              by_contra hlt; push Not at hlt
              rw [Real.sqrt_eq_zero_of_nonpos hlt.le] at hX_gt; linarith
            have hx_gt : √(R ^ 2 - anchor 1 ^ 2) < (anchor + lat z) 0 := by
              simp [lat, pt, heq0]; linarith [ha.2.2.1, hr.2.2.1, hz1_ge]
            have hy_eq : (anchor + lat z) 1 = anchor 1 := by simp [lat, pt, heq0]
            have hns : R ^ 2 < ‖anchor + lat z‖ ^ 2 := by
              rw [ns, hy_eq]; nlinarith only [hx_gt, hX_gt, hX_sq]
            have hlt : ‖anchor + lat z‖ ^ 2 < R ^ 2 := by
              nlinarith only [hz_in, norm_nonneg (anchor + lat z), hR]
            linarith
          have hz1_r : (z.1 : ℝ) ≤ 0 := by exact_mod_cast hz1_le
          have hpos : 1 ≤ r.xs k - ((z.1 : ℝ) + 0 / 2) := by linarith [hk.1, hz1_r]
          exact hpos.trans (le_abs_self _)
        · -- z.2 ≥ 1
          have hz2_ge1 : (1 : ℝ) ≤ (z.2 : ℝ) := by
            have : (1 : ℤ) ≤ z.2 := by omega
            exact_mod_cast this
          obtain ⟨hX_gt, hX_le⟩ := anchor_X_bounds hR hr ha
          have hX_sq : √(R ^ 2 - anchor 1 ^ 2) ^ 2 = R ^ 2 - anchor 1 ^ 2 := by
            refine Real.sq_sqrt ?_
            by_contra hlt; push Not at hlt
            rw [Real.sqrt_eq_zero_of_nonpos hlt.le] at hX_gt; linarith
          have hY_ge : 950000 ≤ anchor 1 := by nlinarith only [ha.1, hr.2.2.2.2.2.1, hR]
          have hY_hi_pt : anchor 1 + H ≤ (anchor + lat z) 1 := by
            simp [lat, pt]; nlinarith only [hz2_ge1, hH1]
          have hgt_R2 : R ^ 2 < (√(R ^ 2 - anchor 1 ^ 2) - 1) ^ 2 + (anchor 1 + H) ^ 2 := by
            have hslope03 : √(R ^ 2 - anchor 1 ^ 2) ≤ 0.3 * anchor 1 := by
              nlinarith only [hX_le, hr.2.2.2.2.1, hY_ge]
            nlinarith only [hX_sq, hslope03, hH1, hY_ge]
          have hlt_R2 : (anchor + lat z) 0 ^ 2 + (anchor + lat z) 1 ^ 2 < R ^ 2 := by
            rw [← ns]; nlinarith only [hz_in, norm_nonneg (anchor + lat z), hR]
          have hx_lt : (anchor + lat z) 0 < √(R ^ 2 - anchor 1 ^ 2) - 1 := by
            have hsq_lt : (anchor + lat z) 0 ^ 2 < (√(R ^ 2 - anchor 1 ^ 2) - 1) ^ 2 := by
              nlinarith only [hgt_R2, hlt_R2, hY_hi_pt, hY_ge, hH1]
            nlinarith only [hsq_lt, hX_gt]
          have hx_lt_anc : (anchor + lat z) 0 < anchor 0 := by
            linarith [hx_lt, ha.2.2.1, hr.2.2.1]
          apply dist_ge_of_coord0
          have hpos : 1 ≤ (patchPt r anchor k) 0 - (anchor + lat z) 0 := by
            have : (patchPt r anchor k) 0 = anchor 0 + r.xs k := by simp [patchPt, pt]
            linarith [this, hk.1, hx_lt_anc]
          exact hpos.trans (le_abs_self _)

/-
## Part (c): Translational averaging over the lattice fundamental cell and anchor-region area (`t-neon`)
-/

open Classical in
lemma lattice_avg_sum (R : ℝ) (hR : 1 ≤ R) (U₁ U₂ : Set ℝ²)
    (hU₁_meas : MeasurableSet U₁) (hU₂_meas : MeasurableSet U₂)
    (hU₁_sub : U₁ ⊆ Metric.ball (0 : ℝ²) R) (hU₂_sub : U₂ ⊆ Metric.ball (0 : ℝ²) R) :
    ∃ x0 : ℝ², (0 ≤ x0 0 ∧ x0 0 < 1) ∧ (0 ≤ x0 1 ∧ x0 1 < H) ∧
      ∃ S : Finset (ℤ × ℤ),
        (∀ z : ℤ × ℤ, ‖lat z + x0‖ < R → z ∈ S) ∧
        (volume U₁).toReal / H + (volume U₂).toReal / H ≤
          ((S.filter (fun z => lat z + x0 ∈ U₁)).card : ℝ) +
          ((S.filter (fun z => lat z + x0 ∈ U₂)).card : ℝ) := by
  classical
  have hs3_pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hH_pos : 0 < H := half_pos hs3_pos
  have hR_pos : 0 < R := by linarith
  let P : Set ℝ² :=
    WithLp.ofLp ⁻¹' (Set.univ.pi fun i : Fin 2 =>
      Set.Ico (![(0 : ℝ), 0] i) (![(1 : ℝ), H] i))
  have hP_meas : MeasurableSet P :=
    (PiLp.continuous_ofLp 2 _).measurable (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
  have hP_vol : volume P = ENNReal.ofReal H := by
    have hm : MeasurableSet (Set.univ.pi fun i : Fin 2 =>
        Set.Ico (![(0 : ℝ), 0] i) (![(1 : ℝ), H] i)) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Ico
    dsimp only [P]
    rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hm.nullMeasurableSet]
    rw [show (volume : Measure (Fin 2 → ℝ)) = Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ)) from rfl,
      Measure.pi_pi]
    simp only [Real.volume_Ico, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_zero, ENNReal.ofReal_one, one_mul]
  let M : ℤ := Int.ceil (2 * R + 4) + 1
  let S : Finset (ℤ × ℤ) := Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M
  have hmemS : ∀ z : ℤ × ℤ, ∀ x ∈ P, ‖lat z + x‖ < R → z ∈ S := by
    intro z x hxP hlt
    have hx0_lo : 0 ≤ x 0 := (hxP 0 (Set.mem_univ 0)).1
    have hx0_hi : x 0 < 1 := (hxP 0 (Set.mem_univ 0)).2
    have hx1_lo : 0 ≤ x 1 := (hxP 1 (Set.mem_univ 1)).1
    have hx1_hi : x 1 < H := (hxP 1 (Set.mem_univ 1)).2
    have hx_norm : ‖x‖ ≤ 2 := by
      have hsq : ‖x‖ ^ 2 ≤ 4 := by
        rw [ns]
        have h0 : x 0 ^ 2 ≤ 1 := by nlinarith
        have h1 : x 1 ^ 2 ≤ 3 / 4 := by nlinarith only [hx1_lo, hx1_hi, hs]
        linarith
      nlinarith [norm_nonneg x]
    have hlat_norm : ‖lat z‖ ≤ R + 2 := by
      have heq : lat z = (lat z + x) - x := by abel
      rw [heq]
      exact (norm_sub_le _ _).trans (by linarith)
    have hc0 : |(lat z) 0| ≤ ‖lat z‖ := by simpa using PiLp.norm_apply_le (lat z) 0
    have hc1 : |(lat z) 1| ≤ ‖lat z‖ := by simpa using PiLp.norm_apply_le (lat z) 1
    have hv_abs : |(z.2 : ℝ)| ≤ 2 * R + 4 := by
      have habs1 : |(lat z) 1| = H * |(z.2 : ℝ)| := by
        change |H * (z.2 : ℝ)| = _
        rw [abs_mul, abs_of_pos hH_pos]
      have hs3_gt1 : (1 : ℝ) < √3 := by nlinarith only [hs3_sq, hs3_pos]
      have hH_gt : (1 : ℝ) / 2 < H := by unfold H; linarith
      nlinarith only [hc1, hlat_norm, habs1, hH_gt, abs_nonneg (z.2 : ℝ)]
    have hu_abs : |(z.1 : ℝ)| ≤ 2 * R + 4 := by
      have h0 : |(z.1 : ℝ) + (z.2 : ℝ) / 2| ≤ R + 2 := by
        have h0eq : (lat z) 0 = (z.1 : ℝ) + (z.2 : ℝ) / 2 := rfl
        rw [← h0eq]; exact hc0.trans hlat_norm
      have htri : |(z.1 : ℝ)| ≤ |(z.1 : ℝ) + (z.2 : ℝ) / 2| + |(z.2 : ℝ)| / 2 := by
        have := abs_add_le ((z.1 : ℝ) + (z.2 : ℝ) / 2) (-(z.2 : ℝ) / 2)
        have heq : (z.1 : ℝ) + (z.2 : ℝ) / 2 + -(z.2 : ℝ) / 2 = (z.1 : ℝ) := by ring
        have habs : |-(z.2 : ℝ) / 2| = |(z.2 : ℝ)| / 2 := by
          rw [neg_div, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [heq, habs] at this; exact this
      linarith
    have hM_ge : 2 * R + 4 ≤ (M : ℝ) := by
      dsimp only [M]; push_cast; linarith [Int.le_ceil (2 * R + 4)]
    have huM := abs_le.mp (hu_abs.trans hM_ge)
    have hvM := abs_le.mp (hv_abs.trans hM_ge)
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast huM.1, by exact_mod_cast huM.2⟩,
       Finset.mem_Icc.mpr ⟨by exact_mod_cast hvM.1, by exact_mod_cast hvM.2⟩⟩
  have hsum_vol : ∀ U : Set ℝ², MeasurableSet U → U ⊆ Metric.ball (0 : ℝ²) R →
      volume U ≤ ∑ z ∈ S, volume (P ∩ {x : ℝ² | lat z + x ∈ U}) := by
    intro U hU_meas hU_sub
    have hcover : U ⊆ ⋃ z ∈ S, (fun x : ℝ² => lat z + x) '' (P ∩ {x : ℝ² | lat z + x ∈ U}) := by
      intro y hy
      have hyR : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hU_sub hy
      let v : ℤ := ⌊y 1 / H⌋
      let u : ℤ := ⌊y 0 - (v : ℝ) / 2⌋
      let x : ℝ² := y - lat (u, v)
      have hxP : x ∈ P := by
        simp only [P, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ico]
        intro i; fin_cases i
        · constructor
          · change 0 ≤ y 0 - ((u : ℝ) + (v : ℝ) / 2); linarith [Int.floor_le (y 0 - (v : ℝ) / 2)]
          · change y 0 - ((u : ℝ) + (v : ℝ) / 2) < 1; linarith [Int.lt_floor_add_one (y 0 - (v : ℝ) / 2)]
        · have hc : H * (y 1 / H) = y 1 := mul_div_cancel₀ _ hH_pos.ne'
          constructor
          · change 0 ≤ y 1 - H * (v : ℝ)
            have hm := mul_le_mul_of_nonneg_left (Int.floor_le (y 1 / H)) hH_pos.le
            dsimp only [v]; linarith
          · change y 1 - H * (v : ℝ) < H
            have hm := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (y 1 / H)) hH_pos
            dsimp only [v]; linarith
      have hsum : lat (u, v) + x = y := by dsimp only [x]; abel
      have hmem : (u, v) ∈ S := hmemS (u, v) x hxP (by rwa [hsum])
      exact Set.mem_biUnion hmem ⟨x, ⟨hxP, by simpa [hsum] using hy⟩, hsum⟩
    calc volume U
        ≤ volume (⋃ z ∈ S, (fun x : ℝ² => lat z + x) '' (P ∩ {x : ℝ² | lat z + x ∈ U})) :=
          measure_mono hcover
      _ ≤ ∑ z ∈ S, volume ((fun x : ℝ² => lat z + x) '' (P ∩ {x : ℝ² | lat z + x ∈ U})) :=
          measure_biUnion_finset_le _ _
      _ = ∑ z ∈ S, volume (P ∩ {x : ℝ² | lat z + x ∈ U}) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          have himg : (fun x : ℝ² => lat z + x) '' (P ∩ {x : ℝ² | lat z + x ∈ U}) =
              (fun y : ℝ² => -lat z + y) ⁻¹' (P ∩ {x : ℝ² | lat z + x ∈ U}) := by
            ext y; simp only [Set.mem_image, Set.mem_preimage]
            constructor
            · rintro ⟨x, hx, rfl⟩; simpa using hx
            · intro hy; exact ⟨-lat z + y, hy, by abel⟩
          rw [himg]
          exact (measurePreserving_add_left volume (-lat z)).measure_preimage
            (hP_meas.inter ((continuous_const.add continuous_id).measurable hU_meas)).nullMeasurableSet
  have hE_meas : ∀ U : Set ℝ², MeasurableSet U → ∀ z : ℤ × ℤ,
      MeasurableSet (P ∩ {x : ℝ² | lat z + x ∈ U}) := fun U hU z =>
    hP_meas.inter ((continuous_const.add continuous_id).measurable hU)
  let f : ℝ² → ℝ≥0∞ := fun x =>
    (∑ z ∈ S, (P ∩ {y : ℝ² | lat z + y ∈ U₁}).indicator (fun _ => (1 : ℝ≥0∞)) x) +
    (∑ z ∈ S, (P ∩ {y : ℝ² | lat z + y ∈ U₂}).indicator (fun _ => (1 : ℝ≥0∞)) x)
  have hf_int : ∫⁻ x in P, f x =
      (∑ z ∈ S, volume (P ∩ {y : ℝ² | lat z + y ∈ U₁})) +
      (∑ z ∈ S, volume (P ∩ {y : ℝ² | lat z + y ∈ U₂})) := by
    have h1 : ∀ U : Set ℝ², MeasurableSet U →
        ∫⁻ x in P, ∑ z ∈ S, (P ∩ {y : ℝ² | lat z + y ∈ U}).indicator (fun _ => (1 : ℝ≥0∞)) x =
        ∑ z ∈ S, volume (P ∩ {y : ℝ² | lat z + y ∈ U}) := by
      intro U hU
      rw [lintegral_finsetSum _ (fun z _ => measurable_const.indicator (hE_meas U hU z))]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [setLIntegral_indicator (hE_meas U hU z), Set.inter_eq_left.mpr Set.inter_subset_left,
        setLIntegral_one]
    dsimp only [f]
    rw [lintegral_add_left
      (Finset.measurable_sum _ fun z _ => measurable_const.indicator (hE_meas U₁ hU₁_meas z)),
      h1 U₁ hU₁_meas, h1 U₂ hU₂_meas]
  have hvol_le : volume U₁ + volume U₂ ≤ ∫⁻ x in P, f x := by
    rw [hf_int]; exact add_le_add (hsum_vol U₁ hU₁_meas hU₁_sub) (hsum_vol U₂ hU₂_meas hU₂_sub)
  have hball_lt_top : volume (Metric.ball (0 : ℝ²) R) < ⊤ := by
    rw [planar_ball_volume hR_pos.le]; exact ENNReal.ofReal_lt_top
  have hU₁_fin : volume U₁ ≠ ⊤ := ((measure_mono hU₁_sub).trans_lt hball_lt_top).ne
  have hU₂_fin : volume U₂ ≠ ⊤ := ((measure_mono hU₂_sub).trans_lt hball_lt_top).ne
  let A : ℝ := (volume U₁).toReal / H + (volume U₂).toReal / H
  have hA_nn : 0 ≤ A := add_nonneg (div_nonneg ENNReal.toReal_nonneg hH_pos.le)
    (div_nonneg ENNReal.toReal_nonneg hH_pos.le)
  have hfx_eq : ∀ x ∈ P, f x = (((S.filter (fun z => lat z + x ∈ U₁)).card +
      (S.filter (fun z => lat z + x ∈ U₂)).card : ℕ) : ℝ≥0∞) := by
    intro x hxP
    have hcard_eq : ∀ U : Set ℝ²,
        ∑ z ∈ S, (P ∩ {y : ℝ² | lat z + y ∈ U}).indicator (fun _ => (1 : ℝ≥0∞)) x =
        (((S.filter (fun z => lat z + x ∈ U)).card : ℕ) : ℝ≥0∞) := by
      intro U
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases h : lat z + x ∈ U
      · simp [Set.indicator, hxP, h]
      · simp [Set.indicator, h]
    dsimp only [f]
    rw [hcard_eq U₁, hcard_eq U₂, Nat.cast_add]
  let avg : ℝ≥0∞ := ENNReal.ofReal A
  have havg_mul : avg * volume P = volume U₁ + volume U₂ := by
    rw [hP_vol]
    have hnn1 : 0 ≤ (volume U₁).toReal := ENNReal.toReal_nonneg
    have hnn2 : 0 ≤ (volume U₂).toReal := ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_mul hA_nn]
    have heq : A * H = (volume U₁).toReal + (volume U₂).toReal := by
      dsimp only [A]; field_simp [hH_pos.ne']
    rw [heq, ENNReal.ofReal_add hnn1 hnn2, ENNReal.ofReal_toReal hU₁_fin,
      ENNReal.ofReal_toReal hU₂_fin]
  have hex : ∃ x0 ∈ P, avg ≤ f x0 := by
    by_cases hA0 : A = 0
    · refine ⟨0, ?_, by simp [avg, hA0]⟩
      simp only [P, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ico]
      intro i; fin_cases i
      · exact ⟨le_rfl, zero_lt_one⟩
      · exact ⟨le_rfl, hH_pos⟩
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      by_contra hall
      push Not at hall
      let N : ℕ := ⌈A⌉₊
      have hN_pos : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hA_pos).ne'
      have hpt : ∀ x ∈ P, f x ≤ ((N - 1 : ℕ) : ℝ≥0∞) := by
        intro x hxP
        have hlt := hall x hxP
        rw [hfx_eq x hxP] at hlt ⊢
        set k := (S.filter (fun z => lat z + x ∈ U₁)).card +
            (S.filter (fun z => lat z + x ∈ U₂)).card
        have hk_lt_A : (k : ℝ) < A := by
          have : ENNReal.ofReal (k : ℝ) < ENNReal.ofReal A := by
            rw [ENNReal.ofReal_natCast]; exact hlt
          exact (ENNReal.ofReal_lt_ofReal_iff hA_pos).mp this
        have hk_lt_N : k < N := by
          have hAN : A ≤ (N : ℝ) := Nat.le_ceil A
          exact_mod_cast (hk_lt_A.trans_le hAN)
        exact_mod_cast (Nat.le_sub_one_of_lt hk_lt_N)
      have hle_tot : ENNReal.ofReal (A * H) ≤ ENNReal.ofReal (((N - 1 : ℕ) : ℝ) * H) := by
        calc ENNReal.ofReal (A * H)
            = avg * volume P := by rw [hP_vol, ← ENNReal.ofReal_mul hA_nn]
          _ = volume U₁ + volume U₂ := havg_mul
          _ ≤ ∫⁻ x in P, f x := hvol_le
          _ ≤ ∫⁻ _x in P, ((N - 1 : ℕ) : ℝ≥0∞) := setLIntegral_mono' hP_meas hpt
          _ = ((N - 1 : ℕ) : ℝ≥0∞) * volume P := by rw [setLIntegral_const]
          _ = ENNReal.ofReal (((N - 1 : ℕ) : ℝ) * H) := by
              rw [hP_vol, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) hH_pos.le)).mp hle_tot
      have hN_sub : ((N - 1 : ℕ) : ℝ) < A := by
        rw [Nat.cast_sub hN_pos, Nat.cast_one]
        linarith [Nat.ceil_lt_add_one hA_nn]
      nlinarith only [hreal, hN_sub, hH_pos]
  obtain ⟨x0, hx0P, hx0_ge⟩ := hex
  refine ⟨x0, ⟨(hx0P 0 (Set.mem_univ 0)).1, (hx0P 0 (Set.mem_univ 0)).2⟩,
    ⟨(hx0P 1 (Set.mem_univ 1)).1, (hx0P 1 (Set.mem_univ 1)).2⟩, S,
    fun z hz => hmemS z x0 hx0P hz, ?_⟩
  rw [hfx_eq x0 hx0P] at hx0_ge
  have hrhs_eq : (((S.filter (fun z => lat z + x0 ∈ U₁)).card +
      (S.filter (fun z => lat z + x0 ∈ U₂)).card : ℕ) : ℝ≥0∞) =
      ENNReal.ofReal (((S.filter (fun z => lat z + x0 ∈ U₁)).card : ℝ) +
        ((S.filter (fun z => lat z + x0 ∈ U₂)).card : ℝ)) := by
    rw [Nat.cast_add, ENNReal.ofReal_add (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rw [hrhs_eq] at hx0_ge
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).mp hx0_ge

lemma measurableSet_anchorPt (r : Row) (R : ℝ) : MeasurableSet { p : ℝ² | anchorPt r R p } := by
  have hc0 : Continuous fun p : ℝ² => p 0 := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)
  have hc1 : Continuous fun p : ℝ² => p 1 := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)
  have hcX : Continuous fun p : ℝ² => √(R ^ 2 - p 1 ^ 2) := by fun_prop
  have h1 : MeasurableSet { p : ℝ² | r.cut * R ≤ p 1 } := isClosed_le continuous_const hc1 |>.measurableSet
  have h2 : MeasurableSet { p : ℝ² | p 1 ≤ R - 1 } := isClosed_le hc1 continuous_const |>.measurableSet
  have h3 : MeasurableSet { p : ℝ² | √(R ^ 2 - p 1 ^ 2) - r.d1 < p 0 } :=
    isOpen_lt (hcX.sub continuous_const) hc0 |>.measurableSet
  have h4 : MeasurableSet { p : ℝ² | p 0 < √(R ^ 2 - p 1 ^ 2) - r.d0 } :=
    isOpen_lt hc0 (hcX.sub continuous_const) |>.measurableSet
  convert ((h1.inter h2).inter h3).inter h4 using 1
  ext p; simp [anchorPt, and_assoc]

lemma volume_anchorPt {r : Row} {R : ℝ} (hr : Valid r) :
    volume { p : ℝ² | anchorPt r R p } = ENNReal.ofReal ((r.d1 - r.d0) * ((1 - r.cut) * R - 1)) := by
  let S2 : Set (ℝ × ℝ) := { q : ℝ × ℝ | r.cut * R ≤ q.2 ∧ q.2 ≤ R - 1 ∧
    √(R ^ 2 - q.2 ^ 2) - r.d1 < q.1 ∧ q.1 < √(R ^ 2 - q.2 ^ 2) - r.d0 }
  have hS2_meas : MeasurableSet S2 := by
    have h1 : MeasurableSet { q : ℝ × ℝ | r.cut * R ≤ q.2 } :=
      isClosed_le continuous_const continuous_snd |>.measurableSet
    have h2 : MeasurableSet { q : ℝ × ℝ | q.2 ≤ R - 1 } :=
      isClosed_le continuous_snd continuous_const |>.measurableSet
    have hcX : Continuous fun q : ℝ × ℝ => √(R ^ 2 - q.2 ^ 2) := by fun_prop
    have h3 : MeasurableSet { q : ℝ × ℝ | √(R ^ 2 - q.2 ^ 2) - r.d1 < q.1 } :=
      isOpen_lt (hcX.sub continuous_const) continuous_fst |>.measurableSet
    have h4 : MeasurableSet { q : ℝ × ℝ | q.1 < √(R ^ 2 - q.2 ^ 2) - r.d0 } :=
      isOpen_lt continuous_fst (hcX.sub continuous_const) |>.measurableSet
    convert ((h1.inter h2).inter h3).inter h4 using 1
    ext q; simp [S2, and_assoc]
  let mp := (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hpre : { p : ℝ² | anchorPt r R p } =
      (MeasurableEquiv.finTwoArrow ∘ WithLp.ofLp) ⁻¹' S2 := by
    ext p; simp [anchorPt, S2, MeasurableEquiv.finTwoArrow]
  rw [hpre, mp.measure_preimage hS2_meas.nullMeasurableSet]
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hS2_meas]
  have hslice : ∀ y : ℝ,
      volume ((fun x : ℝ => (x, y)) ⁻¹' S2) =
        (Set.Icc (r.cut * R) (R - 1)).indicator (fun _ => ENNReal.ofReal (r.d1 - r.d0)) y := by
    intro y
    by_cases hy : y ∈ Set.Icc (r.cut * R) (R - 1)
    · rw [Set.indicator_of_mem hy]
      have heq : ((fun x : ℝ => (x, y)) ⁻¹' S2) = Set.Ioo (√(R ^ 2 - y ^ 2) - r.d1) (√(R ^ 2 - y ^ 2) - r.d0) := by
        ext x; simp [S2, hy.1, hy.2]
      rw [heq, Real.volume_Ioo]
      congr 1; ring
    · rw [Set.indicator_of_notMem hy]
      have heq : ((fun x : ℝ => (x, y)) ⁻¹' S2) = ∅ := by
        ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, S2, Set.mem_empty_iff_false, iff_false]
        intro h; exact hy ⟨h.1, h.2.1⟩
      rw [heq, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith [hr.2.1] : 0 ≤ r.d1 - r.d0)]
  congr 1; ring

/-
## Part (d): Global assembly across the 12 frames and main theorems (`t-neon`)
-/

deriving instance DecidableEq for Row

lemma table_pairwise_disj : table.Pairwise (fun r₁ r₂ => r₁.stop ≤ r₂.d) := by
  decide +kernel

lemma table_nodup : table.Nodup := by
  refine table_pairwise_disj.imp_of_mem fun {r₁ r₂} hr₁ _ hle heq => ?_
  subst heq
  have hg := (table_good r₁ hr₁).2.1
  omega

lemma row_anchor_disjoint {R : ℝ} {r₁ r₂ : Row}
    (hr₁ : r₁ ∈ table) (hr₂ : r₂ ∈ table) (hne : r₁ ≠ r₂) :
    Disjoint { p : ℝ² | anchorPt r₁ R p } { p : ℝ² | anchorPt r₂ R p } := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  have hord : r₁.stop ≤ r₂.d ∨ r₂.stop ≤ r₁.d := by
    have hpw := table_pairwise_disj
    have hmem : ∀ L : List Row, L.Pairwise (fun a b => a.stop ≤ b.d) →
        ∀ a ∈ L, ∀ b ∈ L, a ≠ b → a.stop ≤ b.d ∨ b.stop ≤ a.d := by
      intro L hL
      induction hL with
      | nil => intro a ha; cases ha
      | @cons x xs hx hxs ih =>
        intro a ha b hb hab
        simp only [List.mem_cons] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact (hab rfl).elim
        · exact Or.inl (hx b hb)
        · exact Or.inr (hx a ha)
        · exact ih a ha b hb hab
    exact hmem table hpw r₁ hr₁ r₂ hr₂ hne
  rcases hord with h12 | h21
  · have h12' : (r₁.stop : ℝ) ≤ (r₂.d : ℝ) := by exact_mod_cast h12
    have hd : r₁.d1 ≤ r₂.d0 := by unfold Row.d1 Row.d0; linarith
    linarith [hp₁.2.2.1, hp₂.2.2.2]
  · have h21' : (r₂.stop : ℝ) ≤ (r₁.d : ℝ) := by exact_mod_cast h21
    have hd : r₂.d1 ≤ r₁.d0 := by unfold Row.d1 Row.d0; linarith
    linarith [hp₂.2.2.1, hp₁.2.2.2]

def singleFrameAnchor (R : ℝ) : Set ℝ² :=
  ⋃ r ∈ table, { p : ℝ² | anchorPt r R p }

def anchorRegion (R : ℝ) : Set ℝ² :=
  ⋃ i : Frame, (frame i) ⁻¹' singleFrameAnchor R

lemma singleFrameAnchor_subset_ball {R : ℝ} (hR : 10 ^ 6 ≤ R) :
    singleFrameAnchor R ⊆ Metric.ball (0 : ℝ²) R := by
  intro p hp
  simp only [singleFrameAnchor, Set.mem_iUnion, Set.mem_setOf_eq] at hp
  rcases hp with ⟨r, hr, hanc⟩
  rw [Metric.mem_ball, dist_zero_right]
  exact anchor_in_disk hR (table_valid hr) hanc

lemma anchorRegion_subset_ball {R : ℝ} (hR : 10 ^ 6 ≤ R) :
    anchorRegion R ⊆ Metric.ball (0 : ℝ²) R := by
  intro p hp
  simp only [anchorRegion, Set.mem_iUnion, Set.mem_preimage] at hp
  rcases hp with ⟨i, hi⟩
  have hmem := singleFrameAnchor_subset_ball hR hi
  rw [Metric.mem_ball, dist_zero_right] at hmem ⊢
  simpa [(frame i).norm_map] using hmem

lemma measurableSet_singleFrameAnchor (R : ℝ) : MeasurableSet (singleFrameAnchor R) := by
  rw [singleFrameAnchor]
  have heq : (⋃ r ∈ table, { p : ℝ² | anchorPt r R p }) =
      ⋃ r ∈ table.toFinset, { p : ℝ² | anchorPt r R p } := by
    ext p; simp
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun r _ => measurableSet_anchorPt r R

lemma measurableSet_anchorRegion (R : ℝ) : MeasurableSet (anchorRegion R) := by
  rw [anchorRegion]
  exact MeasurableSet.iUnion fun i =>
    (frame i).continuous.measurable (measurableSet_singleFrameAnchor R)

lemma frame_anchor_disjoint {R : ℝ} (hR : 10 ^ 6 ≤ R) {i j : Frame} (hne : i ≠ j) :
    Disjoint ((frame i) ⁻¹' singleFrameAnchor R) ((frame j) ⁻¹' singleFrameAnchor R) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  simp only [Set.mem_preimage, singleFrameAnchor, Set.mem_iUnion, Set.mem_setOf_eq] at hxi hxj
  rcases hxi with ⟨r₁, hr₁, ha₁⟩
  rcases hxj with ⟨r₂, hr₂, ha₂⟩
  have hs₁ : Sector R (frame i x) := anchor_in_sector hR (table_valid hr₁) ha₁
  have hs₂ : Sector R (frame j x) := anchor_in_sector hR (table_valid hr₂) ha₂
  have h1 := sector_sep hR hs₁ hs₂ hne
  simp at h1
  linarith

lemma volume_singleFrameAnchor {R : ℝ} (hR : 10 ^ 6 ≤ R) :
    volume (singleFrameAnchor R) =
      ENNReal.ofReal
        (((table.map fun r => (r.stop - r.d) * (1000000 - r.q)).sum : ℤ) / (10 ^ 9 : ℝ) * R -
          ((table.map fun r => r.stop - r.d).sum : ℤ) / (1000 : ℝ)) := by
  have heq : singleFrameAnchor R = ⋃ r ∈ table.toFinset, { p : ℝ² | anchorPt r R p } := by
    ext p; simp [singleFrameAnchor]
  rw [heq, measure_biUnion_finset]
  · have hsum :
        ∑ r ∈ table.toFinset, volume { p : ℝ² | anchorPt r R p } =
        ∑ r ∈ table.toFinset, ENNReal.ofReal ((r.d1 - r.d0) * ((1 - r.cut) * R - 1)) := by
      refine Finset.sum_congr rfl fun r hr => volume_anchorPt (table_valid (List.mem_toFinset.mp hr))
    rw [hsum, ← ENNReal.ofReal_sum_of_nonneg]
    · congr 1
      rw [List.sum_toFinset _ table_nodup]
      have hterm : ∀ L : List Row,
          (L.map fun r => (r.d1 - r.d0) * ((1 - r.cut) * R - 1)).sum =
          ((L.map fun r => (r.stop - r.d) * (1000000 - r.q)).sum : ℤ) / (10 ^ 9 : ℝ) * R -
            ((L.map fun r => r.stop - r.d).sum : ℤ) / (1000 : ℝ) := by
        intro L
        induction L with
        | nil => simp
        | cons r tail ih =>
          simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, Int.cast_sub,
            Int.cast_ofNat]
          rw [ih]
          unfold Row.d1 Row.d0 Row.cut
          ring
      exact hterm table
    · intro r hr
      have hv := table_valid (List.mem_toFinset.mp hr)
      have h1 : 0 ≤ r.d1 - r.d0 := by linarith [hv.2.1]
      have h2 : 0 ≤ (1 - r.cut) * R - 1 := by nlinarith [hv.2.2.2.2.2.2.1, hR]
      exact mul_nonneg h1 h2
  · intro r₁ hr₁ r₂ hr₂ hne
    exact row_anchor_disjoint (List.mem_toFinset.mp hr₁) (List.mem_toFinset.mp hr₂) hne
  · intro r _
    exact measurableSet_anchorPt r R

lemma volume_anchorRegion {R : ℝ} (hR : 10 ^ 6 ≤ R) :
    volume (anchorRegion R) =
      12 * volume (singleFrameAnchor R) := by
  have heq : anchorRegion R = ⋃ i ∈ (Finset.univ : Finset Frame),
      (frame i) ⁻¹' singleFrameAnchor R := by
    ext p; simp [anchorRegion]
  rw [heq, measure_biUnion_finset]
  · have hpres : ∀ i : Frame,
        volume ((frame i) ⁻¹' singleFrameAnchor R) = volume (singleFrameAnchor R) := by
      intro i
      exact (frame i).measurePreserving.measure_preimage
        (measurableSet_singleFrameAnchor R).nullMeasurableSet
    simp only [hpres, Finset.sum_const, Finset.card_univ]
    have hcard : Fintype.card Frame = 12 := by
      change Fintype.card (↥axes × Bool) = 12
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool]
      decide
    rw [hcard]; norm_num
  · intro i _ j _ hne
    exact frame_anchor_disjoint hR hne
  · intro i _
    exact (frame i).continuous.measurable (measurableSet_singleFrameAnchor R)

lemma volume_anchorRegion_div_H_ge {R : ℝ} (hR : 10 ^ 6 ≤ R) :
    R / 8 ≤ (volume (anchorRegion R)).toReal / H := by
  rw [volume_anchorRegion hR, volume_singleFrameAnchor hR]
  set S : ℝ :=
    ((table.map fun r => (r.stop - r.d) * (1000000 - r.q)).sum : ℤ) / (10 ^ 9 : ℝ) * R -
      ((table.map fun r => r.stop - r.d).sum : ℤ) / (1000 : ℝ)
  have hS_nn : 0 ≤ S := by
    dsimp only [S]
    rw [certificate.2.2.1, certificate.2.2.2]
    push_cast; linarith
  have h12 : (12 : ℝ≥0∞) * ENNReal.ofReal S = ENNReal.ofReal (12 * S) := by
    rw [← ENNReal.ofReal_ofNat 12, ← ENNReal.ofReal_mul (by norm_num)]
  rw [h12, ENNReal.toReal_ofReal (by linarith)]
  have hgain := gain hR
  have heq : 12 * S / H = 12 / (√3 / 2) * S := by unfold H; ring
  rw [heq]
  exact hgain

lemma same_frame_anc_sep {R : ℝ} (hR : 10 ^ 6 ≤ R) {r₁ r₂ : Row}
    (hr₁ : r₁ ∈ table) (hr₂ : r₂ ∈ table) {a₁ a₂ : ℝ²}
    (ha₁ : anchorPt r₁ R a₁) (ha₂ : anchorPt r₂ R a₂)
    {w : ℤ × ℤ} (hw : a₂ - a₁ = lat w) (hne : w ≠ (0, 0))
    (k₁ k₂ : Fin 3) :
    1 ≤ dist (patchPt r₁ a₁ k₁) (patchPt r₂ a₂ k₂) := by
  have hv₁ := table_valid hr₁
  have hv₂ := table_valid hr₂
  have hH_pos : 0 < H := half_pos (Real.sqrt_pos.mpr (by norm_num))
  have hw2_ne : w.2 ≠ 0 := by
    intro hw2
    have hy : a₂ 1 = a₁ 1 := by
      have h := congr_arg (fun v : ℝ² => v 1) hw
      simp [lat, pt, hw2] at h; linarith
    have hx : a₂ 0 - a₁ 0 = (w.1 : ℝ) := by
      have h := congr_arg (fun v : ℝ² => v 0) hw
      simp [lat, pt, hw2] at h; linarith
    have hw1_ne : w.1 ≠ 0 := fun hw1 => hne (Prod.ext hw1 hw2)
    have hXeq : √(R ^ 2 - a₂ 1 ^ 2) = √(R ^ 2 - a₁ 1 ^ 2) := by rw [hy]
    have hdiff_lt : |a₂ 0 - a₁ 0| < 1 := by
      rw [abs_lt]
      constructor
      · linarith [ha₂.2.2.1, hv₂.2.2.1, ha₁.2.2.2, hv₁.1, hXeq]
      · linarith [ha₁.2.2.1, hv₁.2.2.1, ha₂.2.2.2, hv₂.1, hXeq]
    rw [hx] at hdiff_lt
    have habs : (1 : ℝ) ≤ |(w.1 : ℝ)| := by
      have : (1 : ℤ) ≤ |w.1| := Int.one_le_abs hw1_ne
      exact_mod_cast this
    linarith
  have haux : ∀ {r_hi r_lo : Row}, r_hi ∈ table → r_lo ∈ table →
      ∀ {ah al : ℝ²}, anchorPt r_hi R ah → anchorPt r_lo R al →
      al 1 + H ≤ ah 1 →
      ∀ l₁ l₂ : Fin 3, 1 ≤ dist (patchPt r_hi ah l₁) (patchPt r_lo al l₂) := by
    intro r_hi r_lo hr_hi hr_lo ah al hah hal hgap l₁ l₂
    have hv_hi := table_valid hr_hi
    have hv_lo := table_valid hr_lo
    obtain ⟨hXh_gt, hXh_le⟩ := anchor_X_bounds hR hv_hi hah
    obtain ⟨hXl_gt, _⟩ := anchor_X_bounds hR hv_lo hal
    have hXh_sq : √(R ^ 2 - ah 1 ^ 2) ^ 2 = R ^ 2 - ah 1 ^ 2 := by
      refine Real.sq_sqrt ?_
      by_contra hlt; push Not at hlt
      rw [Real.sqrt_eq_zero_of_nonpos hlt.le] at hXh_gt; linarith
    have hXl_sq : √(R ^ 2 - al 1 ^ 2) ^ 2 = R ^ 2 - al 1 ^ 2 := by
      refine Real.sq_sqrt ?_
      by_contra hlt; push Not at hlt
      rw [Real.sqrt_eq_zero_of_nonpos hlt.le] at hXl_gt; linarith
    have hcirc : √(R ^ 2 - ah 1 ^ 2) ^ 2 + ah 1 ^ 2 = √(R ^ 2 - al 1 ^ 2) ^ 2 + al 1 ^ 2 := by
      linarith
    have hYh : 950000 ≤ ah 1 := by nlinarith only [hah.1, hv_hi.2.2.2.2.2.1, hR]
    have hYl : 0 ≤ al 1 := by nlinarith only [hal.1, hv_lo.2.2.2.2.2.1, hR]
    have hda := different_anchors (d := √(R ^ 2 - ah 1 ^ 2) - ah 0)
      (d' := √(R ^ 2 - al 1 ^ 2) - al 0) hcirc (by linarith) (by linarith) hYh hYl hgap
      hXh_le hv_hi.2.2.2.2.2.2.2.2.1 hv_hi.1 (by linarith [hah.2.2.2])
      (by linarith [hah.2.2.1, hv_hi.2.2.1]) (by linarith [hal.2.2.1, hv_lo.2.2.1])
    have hal_gt : ah 0 + 2.75 < al 0 := by linarith
    have hl₁ := hv_hi.2.2.2.2.2.2.2.2.2.1 l₁
    have hl₂ := hv_lo.2.2.2.2.2.2.2.2.2.1 l₂
    apply dist_ge_of_coord0
    have h0h : (patchPt r_hi ah l₁) 0 = ah 0 + r_hi.xs l₁ := by simp [patchPt, pt]
    have h0l : (patchPt r_lo al l₂) 0 = al 0 + r_lo.xs l₂ := by simp [patchPt, pt]
    rw [h0h, h0l]
    have hneg : (ah 0 + r_hi.xs l₁) - (al 0 + r_lo.xs l₂) ≤ -1 := by linarith [hl₁.2.1, hl₂.1]
    rw [le_abs]; right; linarith
  have hy_diff : a₂ 1 - a₁ 1 = H * (w.2 : ℝ) := by
    have h := congr_arg (fun v : ℝ² => v 1) hw
    simp [lat, pt] at h; exact h
  rcases lt_or_gt_of_ne hw2_ne with hneg | hpos
  · have hw2_le : (w.2 : ℝ) ≤ -1 := by
      have : w.2 ≤ -1 := by omega
      exact_mod_cast this
    have hgap : a₂ 1 + H ≤ a₁ 1 := by nlinarith only [hy_diff, hw2_le, hH_pos]
    exact haux hr₁ hr₂ ha₁ ha₂ hgap k₁ k₂
  · have hw2_ge : (1 : ℝ) ≤ (w.2 : ℝ) := by
      have : (1 : ℤ) ≤ w.2 := by omega
      exact_mod_cast this
    have hgap : a₁ 1 + H ≤ a₂ 1 := by nlinarith only [hy_diff, hw2_ge, hH_pos]
    rw [dist_comm]
    exact haux hr₂ hr₁ ha₂ ha₁ hgap k₂ k₁

theorem free_capacity_disk (R : ℝ) (hR : 10 ^ 6 ≤ R) :
    ∃ A : Finset ℝ²,
      (∀ p ∈ A, ‖p‖ < R) ∧
      (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) ∧
      2 * Real.pi / Real.sqrt 3 * R ^ 2 + R / 8 ≤ (A.card : ℝ) := by
  classical
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hR_pos : 0 < R := by linarith
  have hs3_pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨x0, _, _, S, hS_mem, havg⟩ :=
    lattice_avg_sum R hR1 (Metric.ball (0 : ℝ²) R) (anchorRegion R)
      measurableSet_ball (measurableSet_anchorRegion R) Subset.rfl (anchorRegion_subset_ball hR)
  let latPt : ℤ × ℤ → ℝ² := fun z => lat z + x0
  have hlatPt_inj : Function.Injective latPt := by
    intro z₁ z₂ heq
    by_contra hne
    have h1 := lsep z₁ z₂ hne
    have hdist : dist (lat z₁) (lat z₂) = dist (latPt z₁) (latPt z₂) := by
      simp [latPt, dist_eq_norm]
    rw [hdist, heq, dist_self] at h1
    linarith
  let Bz : Finset (ℤ × ℤ) := S.filter (fun z => latPt z ∈ Metric.ball (0 : ℝ²) R)
  let Anc : Finset (ℤ × ℤ) := S.filter (fun z => latPt z ∈ anchorRegion R)
  let B : Finset ℝ² := Bz.image latPt
  have hB_card : B.card = Bz.card := Finset.card_image_of_injective _ hlatPt_inj
  have hAnc_spec : ∀ z : ℤ × ℤ, latPt z ∈ anchorRegion R →
      ∃ i : Frame, ∃ r ∈ table, anchorPt r R (frame i (latPt z)) := by
    intro z hz
    simp only [anchorRegion, singleFrameAnchor, Set.mem_iUnion, Set.mem_preimage,
      Set.mem_setOf_eq] at hz
    rcases hz with ⟨i, r, hr, hanc⟩
    exact ⟨i, r, hr, hanc⟩
  let ancFrame : ℤ × ℤ → Frame := fun z =>
    if h : latPt z ∈ anchorRegion R then (hAnc_spec z h).choose else (⟨(1, 0), by simp [axes]⟩, false)
  let ancRow : ℤ × ℤ → Row := fun z =>
    if h : latPt z ∈ anchorRegion R then (hAnc_spec z h).choose_spec.choose
    else ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  have hAnc_mem_row : ∀ z ∈ Anc, ancRow z ∈ table := by
    intro z hz
    have h : latPt z ∈ anchorRegion R := (Finset.mem_filter.mp hz).2
    simpa only [ancRow, dif_pos h] using (hAnc_spec z h).choose_spec.choose_spec.1
  have hAnc_pt : ∀ z ∈ Anc, anchorPt (ancRow z) R (frame (ancFrame z) (latPt z)) := by
    intro z hz
    have h : latPt z ∈ anchorRegion R := (Finset.mem_filter.mp hz).2
    simpa only [ancFrame, ancRow, dif_pos h] using (hAnc_spec z h).choose_spec.choose_spec.2
  let remPt0 : ℤ × ℤ → ℝ² := fun z =>
    (frame (ancFrame z)).symm (frame (ancFrame z) (latPt z) + lat (2, -1))
  let remPt1 : ℤ × ℤ → ℝ² := fun z =>
    (frame (ancFrame z)).symm (frame (ancFrame z) (latPt z) + lat (3, -1))
  let addPt : ℤ × ℤ → Fin 3 → ℝ² := fun z k =>
    (frame (ancFrame z)).symm (patchPt (ancRow z) (frame (ancFrame z) (latPt z)) k)
  let Rem : Finset ℝ² := Anc.biUnion (fun z => {remPt0 z, remPt1 z})
  let Add : Finset ℝ² := (Anc ×ˢ (Finset.univ : Finset (Fin 3))).image (fun p => addPt p.1 p.2)
  let A : Finset ℝ² := (B \ Rem) ∪ Add
  have hadd_in_disk : ∀ z ∈ Anc, ∀ k : Fin 3, ‖addPt z k‖ < R := by
    intro z hz k
    dsimp only [addPt]
    rw [(frame (ancFrame z)).symm.norm_map]
    exact patch_in_disk hR (table_valid (hAnc_mem_row z hz)) (hAnc_pt z hz) k
  have hadd_sep_B : ∀ z ∈ Anc, ∀ k : Fin 3, ∀ q ∈ B \ Rem, 1 ≤ dist (addPt z k) q := by
    intro z hz k q hq
    obtain ⟨hqB, hqNotRem⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨zq, hzqBz, rfl⟩ := Finset.mem_image.mp hqB
    have hzq_disk : ‖latPt zq‖ < R := by
      have := (Finset.mem_filter.mp hzqBz).2
      simpa [Metric.mem_ball, dist_zero_right] using this
    let i := ancFrame z
    let r := ancRow z
    obtain ⟨w, hw⟩ := frame_lat i (zq - z)
    have hfq : frame i (latPt zq) = frame i (latPt z) + lat w := by
      have hdiff : latPt zq - latPt z = lat (zq - z) := by
        simp only [latPt, add_sub_add_right_eq_sub, lsub]
      have h1 : frame i (latPt zq) - frame i (latPt z) = lat w := by
        rw [← map_sub, hdiff, hw]
      exact eq_add_of_sub_eq' h1
    have hw_disk : ‖frame i (latPt z) + lat w‖ < R := by
      rw [← hfq, (frame i).norm_map]; exact hzq_disk
    have hw_ne2 : w ≠ (2, -1) := by
      intro h2
      apply hqNotRem
      refine Finset.mem_biUnion.mpr ⟨z, hz, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      left
      dsimp only [remPt0]
      change latPt zq = (frame i).symm (frame i (latPt z) + lat (2, -1))
      rw [← h2, ← hfq, LinearIsometryEquiv.symm_apply_apply]
    have hw_ne3 : w ≠ (3, -1) := by
      intro h3
      apply hqNotRem
      refine Finset.mem_biUnion.mpr ⟨z, hz, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      right
      dsimp only [remPt1]
      change latPt zq = (frame i).symm (frame i (latPt z) + lat (3, -1))
      rw [← h3, ← hfq, LinearIsometryEquiv.symm_apply_apply]
    rw [← (frame i).isometry.dist_eq (addPt z k) (latPt zq)]
    have hfp : frame i (addPt z k) = patchPt r (frame i (latPt z)) k := by
      dsimp only [addPt, i, r]
      exact (frame (ancFrame z)).apply_symm_apply _
    rw [hfp, hfq]
    exact patch_sep_lat hR (table_valid (hAnc_mem_row z hz)) (hAnc_pt z hz) w
      hw_disk hw_ne2 hw_ne3 k
  have hadd_sep_add : ∀ z₁ ∈ Anc, ∀ k₁ : Fin 3, ∀ z₂ ∈ Anc, ∀ k₂ : Fin 3,
      (z₁, k₁) ≠ (z₂, k₂) → 1 ≤ dist (addPt z₁ k₁) (addPt z₂ k₂) := by
    intro z₁ hz₁ k₁ z₂ hz₂ k₂ hne
    by_cases hzeq : z₁ = z₂
    · subst hzeq
      have hk : k₁ ≠ k₂ := fun h => hne (congr_arg (z₁, ·) h)
      rw [← (frame (ancFrame z₁)).isometry.dist_eq (addPt z₁ k₁) (addPt z₁ k₂)]
      dsimp only [addPt]
      rw [(frame (ancFrame z₁)).apply_symm_apply, (frame (ancFrame z₁)).apply_symm_apply]
      exact patch_sep_self (table_valid (hAnc_mem_row z₁ hz₁)) hk
    · by_cases hfeq : ancFrame z₁ = ancFrame z₂
      · let i := ancFrame z₁
        obtain ⟨w, hw⟩ := frame_lat i (z₂ - z₁)
        have hw_ne : w ≠ (0, 0) := by
          intro hw0
          have hlat0 : lat (0, 0) = (0 : ℝ²) := by ext c; fin_cases c <;> simp [lat, pt]
          rw [hw0, hlat0] at hw
          have hsub0 : lat (z₂ - z₁) = 0 := (frame i).injective (by simpa using hw)
          have hle := lsep z₂ z₁ (Ne.symm hzeq)
          rw [dist_eq_norm, lsub, hsub0, norm_zero] at hle
          linarith
        have hdiff : frame i (latPt z₂) - frame i (latPt z₁) = lat w := by
          rw [← map_sub]; simp only [latPt, add_sub_add_right_eq_sub, lsub]; exact hw
        rw [← (frame i).isometry.dist_eq (addPt z₁ k₁) (addPt z₂ k₂)]
        have hfp1 : frame i (addPt z₁ k₁) = patchPt (ancRow z₁) (frame i (latPt z₁)) k₁ := by
          dsimp only [addPt, i]; exact (frame (ancFrame z₁)).apply_symm_apply _
        have hfp2 : frame i (addPt z₂ k₂) = patchPt (ancRow z₂) (frame i (latPt z₂)) k₂ := by
          dsimp only [addPt, i]; rw [hfeq]; exact (frame (ancFrame z₂)).apply_symm_apply _
        rw [hfp1, hfp2]
        have ha₂ : anchorPt (ancRow z₂) R (frame i (latPt z₂)) := by
          dsimp only [i]; rw [hfeq]; exact hAnc_pt z₂ hz₂
        exact same_frame_anc_sep hR (hAnc_mem_row z₁ hz₁) (hAnc_mem_row z₂ hz₂)
          (hAnc_pt z₁ hz₁) ha₂ hdiff hw_ne k₁ k₂
      · have hs₁ : Sector R (frame (ancFrame z₁) (addPt z₁ k₁)) := by
          dsimp only [addPt]; rw [(frame (ancFrame z₁)).apply_symm_apply]
          exact patch_in_sector hR (table_valid (hAnc_mem_row z₁ hz₁)) (hAnc_pt z₁ hz₁) k₁
        have hs₂ : Sector R (frame (ancFrame z₂) (addPt z₂ k₂)) := by
          dsimp only [addPt]; rw [(frame (ancFrame z₂)).apply_symm_apply]
          exact patch_in_sector hR (table_valid (hAnc_mem_row z₂ hz₂)) (hAnc_pt z₂ hz₂) k₂
        exact sector_sep hR hs₁ hs₂ hfeq
  refine ⟨A, ?_, ?_, ?_⟩
  · -- All points of A lie in the open ball of radius R
    intro p hp
    rcases Finset.mem_union.mp hp with hpB | hpAdd
    · obtain ⟨z, hzBz, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hpB).1
      have := (Finset.mem_filter.mp hzBz).2
      simpa [Metric.mem_ball, dist_zero_right] using this
    · obtain ⟨⟨z, k⟩, hzk, rfl⟩ := Finset.mem_image.mp hpAdd
      exact hadd_in_disk z (Finset.mem_product.mp hzk).1 k
  · -- A is 1-separated
    intro p hp q hq hpq
    rcases Finset.mem_union.mp hp with hpB | hpAdd <;>
    rcases Finset.mem_union.mp hq with hqB | hqAdd
    · obtain ⟨z₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hpB).1
      obtain ⟨z₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hqB).1
      have hne : z₁ ≠ z₂ := fun h => hpq (congr_arg latPt h)
      have h1 := lsep z₁ z₂ hne
      simpa [latPt, dist_eq_norm] using h1
    · obtain ⟨⟨z₂, k₂⟩, hzk₂, rfl⟩ := Finset.mem_image.mp hqAdd
      rw [dist_comm]
      exact hadd_sep_B z₂ (Finset.mem_product.mp hzk₂).1 k₂ p hpB
    · obtain ⟨⟨z₁, k₁⟩, hzk₁, rfl⟩ := Finset.mem_image.mp hpAdd
      exact hadd_sep_B z₁ (Finset.mem_product.mp hzk₁).1 k₁ q hqB
    · obtain ⟨⟨z₁, k₁⟩, hzk₁, rfl⟩ := Finset.mem_image.mp hpAdd
      obtain ⟨⟨z₂, k₂⟩, hzk₂, rfl⟩ := Finset.mem_image.mp hqAdd
      have hne : (z₁, k₁) ≠ (z₂, k₂) := fun h => by
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hpq rfl
      exact hadd_sep_add z₁ (Finset.mem_product.mp hzk₁).1 k₁
        z₂ (Finset.mem_product.mp hzk₂).1 k₂ hne
  · -- Cardinality lower bound
    have hdisj : Disjoint (B \ Rem) Add := by
      rw [Finset.disjoint_left]
      intro p hpB hpAdd
      obtain ⟨⟨z, k⟩, hzk, rfl⟩ := Finset.mem_image.mp hpAdd
      have h1 := hadd_sep_B z (Finset.mem_product.mp hzk).1 k (addPt z k) hpB
      simp at h1
      linarith
    have hAdd_card : Add.card = 3 * Anc.card := by
      rw [Finset.card_image_of_injOn]
      · simp [Finset.card_product]; ring
      · intro ⟨z₁, k₁⟩ h₁ ⟨z₂, k₂⟩ h₂ heq
        by_contra hne
        have h1 := hadd_sep_add z₁ (Finset.mem_product.mp h₁).1 k₁
          z₂ (Finset.mem_product.mp h₂).1 k₂ hne
        dsimp only at heq
        rw [heq, dist_self] at h1
        linarith
    have hRem_card : Rem.card ≤ 2 * Anc.card := by
      calc Rem.card
          ≤ ∑ z ∈ Anc, ({remPt0 z, remPt1 z} : Finset ℝ²).card := Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ Anc, 2 := Finset.sum_le_sum fun z _ => Finset.card_le_two
        _ = 2 * Anc.card := by simp [mul_comm]
    have hA_card : Bz.card + Anc.card ≤ A.card := by
      have hu : A.card = (B \ Rem).card + Add.card := Finset.card_union_of_disjoint hdisj
      have hs : B.card - Rem.card ≤ (B \ Rem).card := Finset.le_card_sdiff Rem B
      omega
    have hball_vol : (volume (Metric.ball (0 : ℝ²) R)).toReal / H =
        2 * Real.pi / √3 * R ^ 2 := by
      rw [planar_ball_volume hR_pos.le, ENNReal.toReal_ofReal (by positivity)]
      unfold H; field_simp [hs3_pos.ne']
    have hanc_vol : R / 8 ≤ (volume (anchorRegion R)).toReal / H :=
      volume_anchorRegion_div_H_ge hR
    have hA_r : (Bz.card : ℝ) + (Anc.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA_card
    linarith

lemma exists_dist_eq_diam (B : Finset ℝ²) (hB : B.Nonempty) :
    ∃ p ∈ B, ∃ q ∈ B, dist p q = Metric.diam (B : Set ℝ²) := by
  have hprod : (B ×ˢ B).Nonempty := hB.product hB
  obtain ⟨⟨p, q⟩, hpq, hmax⟩ := Finset.exists_max_image (B ×ˢ B) (fun x => dist x.1 x.2) hprod
  have hp : p ∈ B := (Finset.mem_product.mp hpq).1
  have hq : q ∈ B := (Finset.mem_product.mp hpq).2
  refine ⟨p, hp, q, hq, le_antisymm (Metric.dist_le_diam_of_mem B.finite_toSet.isBounded hp hq) ?_⟩
  exact Metric.diam_le_of_forall_dist_le dist_nonneg fun x hx y hy =>
    hmax (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩)

theorem free_capacity_diam_bound :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ B : Finset ℝ², B.card = n ∧
        (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧
        Metric.diam (B : Set ℝ²) < Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) - 0.0344 := by
  classical
  filter_upwards [Filter.eventually_ge_atTop (10 ^ 13)] with n hn
  have hs3_pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_lo : (1.73205 : ℝ) < √3 := by nlinarith only [hs3_sq, hs3_pos]
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hn_r : (10 ^ 13 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let D0 : ℝ := √(2 * √3 / Real.pi * (n : ℝ))
  have hD0_sq : D0 ^ 2 = 2 * √3 / Real.pi * (n : ℝ) := Real.sq_sqrt (by positivity)
  have hD0_pos : 0 < D0 := Real.sqrt_pos.mpr (by positivity)
  have hD0_ge : 2 * 10 ^ 6 + 1 ≤ D0 := by
    have h1 : (2 * 10 ^ 6 + 1 : ℝ) ^ 2 ≤ 2 * √3 / Real.pi * (n : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hpi_pos]; nlinarith only [hn_r, hs3_lo, hpi_lt]
    nlinarith only [h1, hD0_sq, hD0_pos]
  let δ : ℝ := 0.0344
  let R : ℝ := (D0 - δ) / 2
  have hR_ge : 10 ^ 6 ≤ R := by dsimp only [R, δ]; linarith
  obtain ⟨Q, hQball, hQsep, hQcard⟩ := free_capacity_disk R hR_ge
  have hcard_ge : n ≤ Q.card := by
    have hpi_D0 : 2 * Real.pi / √3 * (D0 / 2) ^ 2 = (n : ℝ) := by
      have : (D0 / 2) ^ 2 = D0 ^ 2 / 4 := by ring
      rw [this, hD0_sq]; field_simp [hpi_pos.ne', hs3_pos.ne']; ring
    have hdiff : 2 * Real.pi / √3 * ((D0 / 2) ^ 2 - R ^ 2) ≤ R / 8 := by
      have halg : (D0 / 2) ^ 2 - R ^ 2 = δ * (D0 - δ / 2) / 2 := by dsimp only [R]; ring
      rw [halg]
      have hcoeff : 2 * Real.pi / √3 < 3.6277 := by
        rw [div_lt_iff₀ hs3_pos]; nlinarith only [hpi_lt, hs3_lo]
      have hpos_rhs : 0 ≤ δ * (D0 - δ / 2) / 2 := by dsimp only [δ]; nlinarith only [hD0_ge]
      have h1 : 2 * Real.pi / √3 * (δ * (D0 - δ / 2) / 2) ≤ 3.6277 * (δ * (D0 - δ / 2) / 2) :=
        mul_le_mul_of_nonneg_right hcoeff.le hpos_rhs
      have h2 : 3.6277 * (δ * (D0 - δ / 2) / 2) ≤ R / 8 := by
        dsimp only [R, δ]; linarith
      exact h1.trans h2
    have hge_r : (n : ℝ) ≤ (Q.card : ℝ) := by linarith
    exact_mod_cast hge_r
  obtain ⟨B, hBQ, hBcard⟩ := Finset.exists_subset_card_eq hcard_ge
  refine ⟨B, hBcard, fun p hp q hq hne => hQsep p (hBQ hp) q (hBQ hq) hne, ?_⟩
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hp, q, hq, hd_eq⟩ := exists_dist_eq_diam B hBne
  rw [← hd_eq]
  have hpR : ‖p‖ < R := hQball p (hBQ hp)
  have hqR : ‖q‖ < R := hQball q (hBQ hq)
  calc dist p q = ‖p - q‖ := dist_eq_norm p q
    _ ≤ ‖p‖ + ‖q‖ := norm_sub_le p q
    _ < R + R := add_lt_add hpR hqR
    _ = D0 - 0.0344 := by dsimp only [R, δ]; ring

end
end FreeCapacity

theorem OMA.solution : OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  filter_upwards [FreeCapacity.free_capacity_diam_bound] with n hn
  obtain ⟨B, h1, h2, h3⟩ := hn
  exact ⟨B, h1, h2, h3.trans_eq (by norm_num)⟩
