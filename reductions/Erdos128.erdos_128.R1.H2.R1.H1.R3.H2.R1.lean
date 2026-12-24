import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H1_R3
import Mathlib
/-
# Sparse halves, the maximum-degree window, and rooted seven-cycles
In every triangle/pentagon-free finite graph the Bedenknecht–Mota–Reiher–Schacht
n²/98 target holds when the maximum degree is at most 3n/20 or at least
8n/25. If just one maximum vertex is on no seven-cycle, the bound is n²/117;
if there are no seven-cycles anywhere it is n²/122. Each conclusion is an
actual floor-half of the original finite graph, even for odd n. Missing edges,
four-cycles and arbitrary degrees are allowed. The proof uses independent
walk endpoint sets, complementary fractional halves of induced remainders,
zero-loss rounding, and rational polynomial certificates over parameter boxes.

For the upper middle-density child of the merged reduction, small one-sided
edit distance to one of these graph classes settles the sparse-half condition.
Any remaining model within 18n²/1525 edge additions must contain a seven-cycle.
At smaller radii either all maximum vertices lie on a seven-cycle or the
maximum degree is in the middle window. The exterior is the other child.
The unrestricted prize problem and the unrestricted n²/98 conjecture for
triangle/pentagon-free graphs remain open. No priority claim.

Credit: @damred. Merged parent #344721 by @damred. The edge-count identity
is from @ashnewmanjones and the finite rounding argument adapts
@bigdegenenergy #260573. Related: @faddat's near-regular two-walk analysis,
https://gist.github.com/faddat/af11f2866fae4eb3865dc9ea72710f64 .
Bedenknecht–Mota–Reiher–Schacht, https://arxiv.org/abs/1609.05712 , Theorem
1.4 and Corollary 1.5, prove n²/98 for generalized Andrásfai-homomorphic
graphs, including δ>n/5. No minimum-degree assumption is used here.
-/
namespace OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H2_R1
namespace OddEsc
set_option maxHeartbeats 1300000 in
theorem succeeds :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  let plan (R x y z:ℝ):ℝ:=(1/R)*y^2*(1-x)^2*z^2 + x*(1-x)*y*z*(1-z)/(4*(1+z))
  ∀ {K R x y z:ℝ} (_hK:0<K)(_hR:0<R)(_hz:0≤ z)(_q:0≤ P K R x y z), plan R x y z ≤ 1/K:=by
  intro P plan
  have result {K R x y z:ℝ} (hK:0<K)(hR:0<R)(hz:0≤ z)(q:0≤ P K R x y z) : plan R x y z ≤ 1/K := by
    have p:0<4*(1+z):=by positivity
    apply le_of_mul_le_mul_right _ p
    unfold plan
    rw[add_mul,div_mul_cancel₀ _ p.ne']
    apply le_of_mul_le_mul_right _ hK
    unfold P at q
    field_simp [hK.ne',hR.ne'] at q ⊢; nlinarith only[q]
  exact @result

set_option maxHeartbeats 1300000 in
theorem mono :
  let plan (R x y z:ℝ):ℝ:=(1/R)*y^2*(1-x)^2*z^2 + x*(1-x)*y*z*(1-z)/(4*(1+z))
  ∀ {R x y Y z:ℝ}(_hR:0<R)(_x0:0≤ x)(_x1:x≤1)(_y0:0≤ y)(_yY:y≤ Y)(_z0:0≤ z)(_z1:z≤1), plan R x y z ≤ plan R x Y z:=by
  intro plan
  have result {R x y Y z:ℝ}(hR:0<R)(x0:0≤ x)(x1:x≤1)(y0:0≤ y)(yY:y≤ Y)(z0:0≤ z)(z1:z≤1) : plan R x y z ≤ plan R x Y z := by
    have xx:0≤1-x:=sub_nonneg.mpr x1
    have zz:0≤1-z:=sub_nonneg.mpr z1
    have h:=pow_le_pow_left₀ y0 yY 2
    unfold plan
    apply add_le_add
    · have m:=mul_le_mul_of_nonneg_right h (show 0≤(1/R)*(1-x)^2*z^2 by positivity)
      linarith only[m]
    · apply div_le_div_of_nonneg_right _ (by positivity)
      have m:=mul_le_mul_of_nonneg_right yY (show 0≤ x*(1-x)*z*(1-z) by positivity)
      linarith only[m]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_1 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(16/117)≤ x)(_h₂:x≤(229/936))(_h₃:(7/8)≤ z)(_h₄:z≤1), 0≤ P 117 88 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:(16/117)≤ x)(h₂:x≤(229/936))(h₃:(7/8)≤ z)(h₄:z≤1) : 0≤ P 117 88 x 1 z := by
    have x₁:0≤ x-(16/117):=sub_nonneg.mpr h₁
    have x₂:0≤(229/936)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(7/8):=sub_nonneg.mpr h₃
    have z₂:0≤1-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((229/936)-x)^2*(2961601344*(1-z)^3 + 6813480960*(z-(7/8))*(1-z)^2 + 4656697344*(z-(7/8))^2*(1-z) + 728432640*(z-(7/8))^3) + (x-(16/117))*((229/936)-x)*(10059152688*(1-z)^3 + 39466297728*(z-(7/8))*(1-z)^2 + 50552266752*(z-(7/8))^2*(1-z) + 21011447808*(z-(7/8))^3) + (x-(16/117))^2*(7690729293*(1-z)^3 + 32862875760*(z-(7/8))*(1-z)^2 + 44291482560*(z-(7/8))^2*(1-z) + 19060853760*(z-(7/8))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:224422*P 117 88 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_2 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(229/936)≤ x)(_h₂:x≤(43/144))(_h₃:(13/16)≤ z)(_h₄:z≤(7/8)), 0≤ P 117 88 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:(229/936)≤ x)(h₂:x≤(43/144))(h₃:(13/16)≤ z)(h₄:z≤(7/8)) : 0≤ P 117 88 x 1 z := by
    have x₁:0≤ x-(229/936):=sub_nonneg.mpr h₁
    have x₂:0≤(43/144)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(13/16):=sub_nonneg.mpr h₃
    have z₂:0≤(7/8)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((43/144)-x)^2*(102789611964*((7/8)-z)^3 + 438111351288*(z-(13/16))*((7/8)-z)^2 + 581659006032*(z-(13/16))^2*((7/8)-z) + 246103337376*(z-(13/16))^3) + (x-(229/936))*((43/144)-x)*(214277244948*((7/8)-z)^3 + 972927642024*(z-(13/16))*((7/8)-z)^2 + 1336448406384*(z-(13/16))^2*((7/8)-z) + 577363569120*(z-(13/16))^3) + (x-(229/936))^2*(122022807543*((7/8)-z)^3 + 561119018382*(z-(13/16))*((7/8)-z)^2 + 775303570548*(z-(13/16))^2*((7/8)-z) + 336005655336*(z-(13/16))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:224422*P 117 88 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_3 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(1219/3744)≤ x)(_h₂:x≤(55/156))(_h₃:(25/32)≤ z)(_h₄:z≤(13/16)), 0≤ P 117 88 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:(1219/3744)≤ x)(h₂:x≤(55/156))(h₃:(25/32)≤ z)(h₄:z≤(13/16)) : 0≤ P 117 88 x 1 z := by
    have x₁:0≤ x-(1219/3744):=sub_nonneg.mpr h₁
    have x₂:0≤(55/156)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(25/32):=sub_nonneg.mpr h₃
    have z₂:0≤(13/16)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((55/156)-x)^2*(1057882836699*((13/16)-z)^3 + 6408106586154*(z-(25/32))*((13/16)-z)^2 + 9816274857636*(z-(25/32))^2*((13/16)-z) + 4465305160056*(z-(25/32))^3) + (x-(1219/3744))*((55/156)-x)*(2340371983248*((13/16)-z)^3 + 13892972681952*(z-(25/32))*((13/16)-z)^2 + 21129499954368*(z-(25/32))^2*((13/16)-z) + 9575467035264*(z-(25/32))^3) + (x-(1219/3744))^2*(1387011397824*((13/16)-z)^3 + 7779161130624*(z-(25/32))*((13/16)-z)^2 + 11587280470272*(z-(25/32))^2*((13/16)-z) + 5194443271680*(z-(25/32))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:224422*P 117 88 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_4 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(43/144)≤ x)(_h₂:x≤(55/156))(_h₃:(13/16)≤ z)(_h₄:z≤(7/8)), 0≤ P 117 88 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:(43/144)≤ x)(h₂:x≤(55/156))(h₃:(13/16)≤ z)(h₄:z≤(7/8)) : 0≤ P 117 88 x 1 z := by
    have x₁:0≤ x-(43/144):=sub_nonneg.mpr h₁
    have x₂:0≤(55/156)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(13/16):=sub_nonneg.mpr h₃
    have z₂:0≤(7/8)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((55/156)-x)^2*(122022807543*((7/8)-z)^3 + 561119018382*(z-(13/16))*((7/8)-z)^2 + 775303570548*(z-(13/16))^2*((7/8)-z) + 336005655336*(z-(13/16))^3) + (x-(43/144))*((55/156)-x)*(273813985224*((7/8)-z)^3 + 1271548431504*(z-(13/16))*((7/8)-z)^2 + 1764765875808*(z-(13/16))^2*((7/8)-z) + 766659052224*(z-(13/16))^3) + (x-(43/144))^2*(162326352240*((7/8)-z)^3 + 736732140768*(z-(13/16))*((7/8)-z)^2 + 1009976475456*(z-(13/16))^2*((7/8)-z) + 435398820480*(z-(13/16))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:224422*P 117 88 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_5 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(229/936)≤ x)(_h₂:x≤(55/156))(_h₃:(7/8)≤ z)(_h₄:z≤1), 0≤ P 117 88 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:(229/936)≤ x)(h₂:x≤(55/156))(h₃:(7/8)≤ z)(h₄:z≤1) : 0≤ P 117 88 x 1 z := by
    have x₁:0≤ x-(229/936):=sub_nonneg.mpr h₁
    have x₂:0≤(55/156)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(7/8):=sub_nonneg.mpr h₃
    have z₂:0≤1-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((55/156)-x)^2*(7690729293*(1-z)^3 + 32862875760*(z-(7/8))*(1-z)^2 + 44291482560*(z-(7/8))^2*(1-z) + 19060853760*(z-(7/8))^3) + (x-(229/936))*((55/156)-x)*(20703764484*(1-z)^3 + 91985205312*(z-(7/8))*(1-z)^2 + 126613663488*(z-(7/8))^2*(1-z) + 55231967232*(z-(7/8))^3) + (x-(229/936))^2*(13606213140*(1-z)^3 + 59332388544*(z-(7/8))*(1-z)^2 + 80718094080*(z-(7/8))^2*(1-z) + 34948952064*(z-(7/8))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:224422*P 117 88 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_6 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(55/156)≤ x)(_h₂:x≤(1421/3744))(_h₃:(25/32)≤ z)(_h₄:z≤(13/16)), 0≤ P 117 88 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:(55/156)≤ x)(h₂:x≤(1421/3744))(h₃:(25/32)≤ z)(h₄:z≤(13/16)) : 0≤ P 117 88 x 1 z := by
    have x₁:0≤ x-(55/156):=sub_nonneg.mpr h₁
    have x₂:0≤(1421/3744)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(25/32):=sub_nonneg.mpr h₃
    have z₂:0≤(13/16)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((1421/3744)-x)^2*(1387011397824*((13/16)-z)^3 + 7779161130624*(z-(25/32))*((13/16)-z)^2 + 11587280470272*(z-(25/32))^2*((13/16)-z) + 5194443271680*(z-(25/32))^3) + (x-(55/156))*((1421/3744)-x)*(3207673608048*((13/16)-z)^3 + 17223671840544*(z-(25/32))*((13/16)-z)^2 + 25219621926720*(z-(25/32))^2*((13/16)-z) + 11202306051456*(z-(25/32))^3) + (x-(55/156))^2*(1925184461499*((13/16)-z)^3 + 9738805744746*(z-(25/32))*((13/16)-z)^2 + 13906396829988*(z-(25/32))^2*((13/16)-z) + 6092144176248*(z-(25/32))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:224422*P 117 88 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_7 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(1421/3744)≤ x)(_h₂:x≤(761/1872))(_h₃:(25/32)≤ z)(_h₄:z≤(13/16)), 0≤ P 117 88 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:(1421/3744)≤ x)(h₂:x≤(761/1872))(h₃:(25/32)≤ z)(h₄:z≤(13/16)) : 0≤ P 117 88 x 1 z := by
    have x₁:0≤ x-(1421/3744):=sub_nonneg.mpr h₁
    have x₂:0≤(761/1872)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(25/32):=sub_nonneg.mpr h₃
    have z₂:0≤(13/16)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((761/1872)-x)^2*(1925184461499*((13/16)-z)^3 + 9738805744746*(z-(25/32))*((13/16)-z)^2 + 13906396829988*(z-(25/32))^2*((13/16)-z) + 6092144176248*(z-(25/32))^3) + (x-(1421/3744))*((761/1872)-x)*(4493064237948*((13/16)-z)^3 + 21731551138440*(z-(25/32))*((13/16)-z)^2 + 30405965393232*(z-(25/32))^2*((13/16)-z) + 13166270653536*(z-(25/32))^3) + (x-(1421/3744))^2*(2672402027724*((13/16)-z)^3 + 12287040428520*(z-(25/32))*((13/16)-z)^2 + 16773623936784*(z-(25/32))^2*((13/16)-z) + 7158407873760*(z-(25/32))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:224422*P 117 88 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_8 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(55/156)≤ x)(_h₂:x≤(761/1872))(_h₃:(13/16)≤ z)(_h₄:z≤(7/8)), 0≤ P 117 88 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:(55/156)≤ x)(h₂:x≤(761/1872))(h₃:(13/16)≤ z)(h₄:z≤(7/8)) : 0≤ P 117 88 x 1 z := by
    have x₁:0≤ x-(55/156):=sub_nonneg.mpr h₁
    have x₂:0≤(761/1872)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(13/16):=sub_nonneg.mpr h₃
    have z₂:0≤(7/8)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((761/1872)-x)^2*(162326352240*((7/8)-z)^3 + 736732140768*(z-(13/16))*((7/8)-z)^2 + 1009976475456*(z-(13/16))^2*((7/8)-z) + 435398820480*(z-(13/16))^3) + (x-(55/156))*((761/1872)-x)*(375491423736*((7/8)-z)^3 + 1675380131568*(z-(13/16))*((7/8)-z)^2 + 2275140026016*(z-(13/16))^2*((7/8)-z) + 974936229696*(z-(13/16))^3) + (x-(55/156))^2*(223700246055*((7/8)-z)^3 + 964950718446*(z-(13/16))*((7/8)-z)^2 + 1285677720756*(z-(13/16))^2*((7/8)-z) + 544282832808*(z-(13/16))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:224422*P 117 88 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_9 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(761/1872)≤ x)(_h₂:x≤(3145/7488))(_h₃:(49/64)≤ z)(_h₄:z≤(25/32)), 0≤ P 117 88 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:(761/1872)≤ x)(h₂:x≤(3145/7488))(h₃:(49/64)≤ z)(h₄:z≤(25/32)) : 0≤ P 117 88 x 1 z := by
    have x₁:0≤ x-(761/1872):=sub_nonneg.mpr h₁
    have x₂:0≤(3145/7488)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(49/64):=sub_nonneg.mpr h₃
    have z₂:0≤(25/32)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((3145/7488)-x)^2*(18935819313840*((25/32)-z)^3 + 121649888913696*(z-(49/64))*((25/32)-z)^2 + 188233245135936*(z-(49/64))^2*((25/32)-z) + 85516864887168*(z-(49/64))^3) + (x-(761/1872))*((3145/7488)-x)*(49246658531928*((25/32)-z)^3 + 279632094792336*(z-(49/64))*((25/32)-z)^2 + 415051519383072*(z-(49/64))^2*((25/32)-z) + 184661566854336*(z-(49/64))^3) + (x-(761/1872))^2*(31222169413227*((25/32)-z)^3 + 160642977776658*(z-(49/64))*((25/32)-z)^2 + 229403895153732*(z-(49/64))^2*((25/32)-z) + 99980879977368*(z-(49/64))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:224422*P 117 88 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_10 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(3145/7488)≤ x)(_h₂:x≤(541/1248))(_h₃:(49/64)≤ z)(_h₄:z≤(25/32)), 0≤ P 117 88 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:(3145/7488)≤ x)(h₂:x≤(541/1248))(h₃:(49/64)≤ z)(h₄:z≤(25/32)) : 0≤ P 117 88 x 1 z := by
    have x₁:0≤ x-(3145/7488):=sub_nonneg.mpr h₁
    have x₂:0≤(541/1248)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(49/64):=sub_nonneg.mpr h₃
    have z₂:0≤(25/32)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((541/1248)-x)^2*(31222169413227*((25/32)-z)^3 + 160642977776658*(z-(49/64))*((25/32)-z)^2 + 229403895153732*(z-(49/64))^2*((25/32)-z) + 99980879977368*(z-(49/64))^3) + (x-(3145/7488))*((541/1248)-x)*(75642019120980*((25/32)-z)^3 + 362939816314296*(z-(49/64))*((25/32)-z)^2 + 502564061231856*(z-(49/64))^2*((25/32)-z) + 215261953055136*(z-(49/64))^3) + (x-(3145/7488))^2*(45331179902892*((25/32)-z)^3 + 204957610435656*(z-(49/64))*((25/32)-z)^2 + 275745786984720*(z-(49/64))^2*((25/32)-z) + 116117251087968*(z-(49/64))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:224422*P 117 88 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_11 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(761/1872)≤ x)(_h₂:x≤(541/1248))(_h₃:(25/32)≤ z)(_h₄:z≤(13/16)), 0≤ P 117 88 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:(761/1872)≤ x)(h₂:x≤(541/1248))(h₃:(25/32)≤ z)(h₄:z≤(13/16)) : 0≤ P 117 88 x 1 z := by
    have x₁:0≤ x-(761/1872):=sub_nonneg.mpr h₁
    have x₂:0≤(541/1248)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(25/32):=sub_nonneg.mpr h₃
    have z₂:0≤(13/16)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((541/1248)-x)^2*(2672402027724*((13/16)-z)^3 + 12287040428520*(z-(25/32))*((13/16)-z)^2 + 16773623936784*(z-(25/32))^2*((13/16)-z) + 7158407873760*(z-(25/32))^3) + (x-(761/1872))*((541/1248)-x)*(6196543872948*((13/16)-z)^3 + 27416610575640*(z-(25/32))*((13/16)-z)^2 + 36688530353904*(z-(25/32))^2*((13/16)-z) + 15467360841504*(z-(25/32))^3) + (x-(761/1872))^2*(3628664096499*((13/16)-z)^3 + 15423865181946*(z-(25/32))*((13/16)-z)^2 + 20188961790660*(z-(25/32))^2*((13/16)-z) + 8393234364216*(z-(25/32))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:224422*P 117 88 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_12 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(541/1248)≤ x)(_h₂:x≤(3347/7488))(_h₃:(49/64)≤ z)(_h₄:z≤(25/32)), 0≤ P 117 88 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:(541/1248)≤ x)(h₂:x≤(3347/7488))(h₃:(49/64)≤ z)(h₄:z≤(25/32)) : 0≤ P 117 88 x 1 z := by
    have x₁:0≤ x-(541/1248):=sub_nonneg.mpr h₁
    have x₂:0≤(3347/7488)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(49/64):=sub_nonneg.mpr h₃
    have z₂:0≤(25/32)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((3347/7488)-x)^2*(45331179902892*((25/32)-z)^3 + 204957610435656*(z-(49/64))*((25/32)-z)^2 + 275745786984720*(z-(49/64))^2*((25/32)-z) + 116117251087968*(z-(49/64))^3) + (x-(541/1248))*((3347/7488)-x)*(105682700490588*((25/32)-z)^3 + 456890625428328*(z-(49/64))*((25/32)-z)^2 + 600419086707024*(z-(49/64))^2*((25/32)-z) + 249207051296736*(z-(49/64))^3) + (x-(541/1248))^2*(61262850782835*((25/32)-z)^3 + 254593786890690*(z-(49/64))*((25/32)-z)^2 + 327258920628900*(z-(49/64))^2*((25/32)-z) + 133925978218968*(z-(49/64))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:224422*P 117 88 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_13 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(3347/7488)≤ x)(_h₂:x≤(431/936))(_h₃:(49/64)≤ z)(_h₄:z≤(25/32)), 0≤ P 117 88 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:(3347/7488)≤ x)(h₂:x≤(431/936))(h₃:(49/64)≤ z)(h₄:z≤(25/32)) : 0≤ P 117 88 x 1 z := by
    have x₁:0≤ x-(3347/7488):=sub_nonneg.mpr h₁
    have x₂:0≤(431/936)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(49/64):=sub_nonneg.mpr h₃
    have z₂:0≤(25/32)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((431/936)-x)^2*(61262850782835*((25/32)-z)^3 + 254593786890690*(z-(49/64))*((25/32)-z)^2 + 327258920628900*(z-(49/64))^2*((25/32)-z) + 133925978218968*(z-(49/64))^3) + (x-(3347/7488))*((431/936)-x)*(139368702640752*((25/32)-z)^3 + 561484522134432*(z-(49/64))*((25/32)-z)^2 + 708616595808576*(z-(49/64))^2*((25/32)-z) + 286496861579136*(z-(49/64))^3) + (x-(3347/7488))^2*(79017182053056*((25/32)-z)^3 + 309551507141760*(z-(49/64))*((25/32)-z)^2 + 383943296086272*(z-(49/64))^2*((25/32)-z) + 153407061370368*(z-(49/64))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:224422*P 117 88 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_14 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(541/1248)≤ x)(_h₂:x≤(431/936))(_h₃:(25/32)≤ z)(_h₄:z≤(13/16)), 0≤ P 117 88 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:(541/1248)≤ x)(h₂:x≤(431/936))(h₃:(25/32)≤ z)(h₄:z≤(13/16)) : 0≤ P 117 88 x 1 z := by
    have x₁:0≤ x-(541/1248):=sub_nonneg.mpr h₁
    have x₂:0≤(431/936)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(25/32):=sub_nonneg.mpr h₃
    have z₂:0≤(13/16)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((431/936)-x)^2*(3628664096499*((13/16)-z)^3 + 15423865181946*(z-(25/32))*((13/16)-z)^2 + 20188961790660*(z-(25/32))^2*((13/16)-z) + 8393234364216*(z-(25/32))^3) + (x-(541/1248))*((431/936)-x)*(8318112513048*((13/16)-z)^3 + 34278850152144*(z-(25/32))*((13/16)-z)^2 + 44067316808736*(z-(25/32))^2*((13/16)-z) + 18105576615360*(z-(25/32))^3) + (x-(541/1248))^2*(4793970667824*((13/16)-z)^3 + 19149280005024*(z-(25/32))*((13/16)-z)^2 + 24152410391616*(z-(25/32))^2*((13/16)-z) + 9796623647616*(z-(25/32))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:224422*P 117 88 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_15 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(761/1872)≤ x)(_h₂:x≤(431/936))(_h₃:(13/16)≤ z)(_h₄:z≤(7/8)), 0≤ P 117 88 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:(761/1872)≤ x)(h₂:x≤(431/936))(h₃:(13/16)≤ z)(h₄:z≤(7/8)) : 0≤ P 117 88 x 1 z := by
    have x₁:0≤ x-(761/1872):=sub_nonneg.mpr h₁
    have x₂:0≤(431/936)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(13/16):=sub_nonneg.mpr h₃
    have z₂:0≤(7/8)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((431/936)-x)^2*(223700246055*((7/8)-z)^3 + 964950718446*(z-(13/16))*((7/8)-z)^2 + 1285677720756*(z-(13/16))^2*((7/8)-z) + 544282832808*(z-(13/16))^3) + (x-(761/1872))*((431/936)-x)*(519309560484*((7/8)-z)^3 + 2184422742216*(z-(13/16))*((7/8)-z)^2 + 2867570857008*(z-(13/16))^2*((7/8)-z) + 1202195101536*(z-(13/16))^3) + (x-(761/1872))^2*(306144488988*((7/8)-z)^3 + 1245774751416*(z-(13/16))*((7/8)-z)^2 + 1602407306448*(z-(13/16))^2*((7/8)-z) + 662657692320*(z-(13/16))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:224422*P 117 88 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_16 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(55/156)≤ x)(_h₂:x≤(431/936))(_h₃:(7/8)≤ z)(_h₄:z≤1), 0≤ P 117 88 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:(55/156)≤ x)(h₂:x≤(431/936))(h₃:(7/8)≤ z)(h₄:z≤1) : 0≤ P 117 88 x 1 z := by
    have x₁:0≤ x-(55/156):=sub_nonneg.mpr h₁
    have x₂:0≤(431/936)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(7/8):=sub_nonneg.mpr h₃
    have z₂:0≤1-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((431/936)-x)^2*(13606213140*(1-z)^3 + 59332388544*(z-(7/8))*(1-z)^2 + 80718094080*(z-(7/8))^2*(1-z) + 34948952064*(z-(7/8))^3) + (x-(55/156))*((431/936)-x)*(33721088076*(1-z)^3 + 145344348864*(z-(7/8))*(1-z)^2 + 196258712832*(z-(7/8))^2*(1-z) + 84563841024*(z-(7/8))^3) + (x-(55/156))^2*(20708052885*(1-z)^3 + 86222019312*(z-(7/8))*(1-z)^2 + 113936531904*(z-(7/8))^2*(1-z) + 48392727552*(z-(7/8))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:224422*P 117 88 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_17 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(431/936)≤ x)(_h₂:x≤(133/234))(_h₃:(3/4)≤ z)(_h₄:z≤1), 0≤ P 117 88 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:(431/936)≤ x)(h₂:x≤(133/234))(h₃:(3/4)≤ z)(h₄:z≤1) : 0≤ P 117 88 x 1 z := by
    have x₁:0≤ x-(431/936):=sub_nonneg.mpr h₁
    have x₂:0≤(133/234)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(3/4):=sub_nonneg.mpr h₃
    have z₂:0≤1-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((133/234)-x)^2*(32085261*(1-z)^3 + 4290016536*(z-(3/4))*(1-z)^2 + 10336860144*(z-(3/4))^2*(1-z) + 6049090944*(z-(3/4))^3) + (x-(431/936))*((133/234)-x)*(585229320*(1-z)^3 + 10905807744*(z-(3/4))*(1-z)^2 + 23994202752*(z-(3/4))^2*(1-z) + 13625883648*(z-(3/4))^3) + (x-(431/936))^2*(793040976*(1-z)^3 + 7064553600*(z-(3/4))*(1-z)^2 + 13714631424*(z-(3/4))^2*(1-z) + 7424022528*(z-(3/4))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:224422*P 117 88 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_18 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(133/234)≤ x)(_h₂:x≤(367/468))(_h₃:(3/4)≤ z)(_h₄:z≤1), 0≤ P 117 88 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:(133/234)≤ x)(h₂:x≤(367/468))(h₃:(3/4)≤ z)(h₄:z≤1) : 0≤ P 117 88 x 1 z := by
    have x₁:0≤ x-(133/234):=sub_nonneg.mpr h₁
    have x₂:0≤(367/468)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(3/4):=sub_nonneg.mpr h₃
    have z₂:0≤1-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((367/468)-x)^2*(198260244*(1-z)^3 + 1766138400*(z-(3/4))*(1-z)^2 + 3428657856*(z-(3/4))^2*(1-z) + 1856005632*(z-(3/4))^3) + (x-(133/234))*((367/468)-x)*(896946804*(1-z)^3 + 5143926528*(z-(3/4))*(1-z)^2 + 8574845760*(z-(3/4))^2*(1-z) + 4323091968*(z-(3/4))^3) + (x-(133/234))^2*(938583477*(1-z)^3 + 3826550520*(z-(3/4))*(1-z)^2 + 5203476720*(z-(3/4))^2*(1-z) + 2314316160*(z-(3/4))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:224422*P 117 88 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_19 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(367/468)≤ x)(_h₂:x≤1)(_h₃:(1/2)≤ z)(_h₄:z≤1), 0≤ P 117 88 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:(367/468)≤ x)(h₂:x≤1)(h₃:(1/2)≤ z)(h₄:z≤1) : 0≤ P 117 88 x 1 z := by
    have x₁:0≤ x-(367/468):=sub_nonneg.mpr h₁
    have x₂:0≤1-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(1/2):=sub_nonneg.mpr h₃
    have z₂:0≤1-z:=sub_nonneg.mpr h₄
    let E:ℝ:=(1-x)^2*(36887877*(1-z)^3 + 179405460*(z-(1/2))*(1-z)^2 + 433000620*(z-(1/2))^2*(1-z) + 289289520*(z-(1/2))^3) + (x-(367/468))*(1-x)*(219243024*(1-z)^3 + 811921968*(z-(1/2))*(1-z)^2 + 1209450528*(z-(1/2))^2*(1-z) + 616771584*(z-(1/2))^3) + (x-(367/468))^2*(231289344*(1-z)^3 + 770964480*(z-(1/2))*(1-z)^2 + 848060928*(z-(1/2))^2*(1-z) + 308385792*(z-(1/2))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:224422*P 117 88 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_20 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(16/117)≤ x)(_h₂:x≤(133/234))(_h₃:0≤ z)(_h₄:z≤(1/2)), 0≤ P 117 88 x (1/2) z:=by
  intro P
  have result (x z:ℝ)(h₁:(16/117)≤ x)(h₂:x≤(133/234))(h₃:0≤ z)(h₄:z≤(1/2)) : 0≤ P 117 88 x (1/2) z := by
    have x₁:0≤ x-(16/117):=sub_nonneg.mpr h₁
    have x₂:0≤(133/234)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-0:=sub_nonneg.mpr h₃
    have z₂:0≤(1/2)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((133/234)-x)^2*(154192896*((1/2)-z)^3 + 406568448*(z-0)*((1/2)-z)^2 + 407563416*(z-0)^2*((1/2)-z) + 150413796*(z-0)^3) + (x-(16/117))*((133/234)-x)*(308385792*((1/2)-z)^3 + 459572256*(z-0)*((1/2)-z)^2 + 294328008*(z-0)^2*((1/2)-z) + 138367476*(z-0)^3) + (x-(16/117))^2*(154192896*((1/2)-z)^3 + 263062800*(z-0)*((1/2)-z)^2 + 199466046*(z-0)^2*((1/2)-z) + 89402625*(z-0)^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:897688*P 117 88 x (1/2) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_21 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(16/117)≤ x)(_h₂:x≤(133/234))(_h₃:(1/2)≤ z)(_h₄:z≤1), 0≤ P 117 88 x (1/2) z:=by
  intro P
  have result (x z:ℝ)(h₁:(16/117)≤ x)(h₂:x≤(133/234))(h₃:(1/2)≤ z)(h₄:z≤1) : 0≤ P 117 88 x (1/2) z := by
    have x₁:0≤ x-(16/117):=sub_nonneg.mpr h₁
    have x₂:0≤(133/234)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(1/2):=sub_nonneg.mpr h₃
    have z₂:0≤1-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((133/234)-x)^2*(150413796*(1-z)^3 + 494919360*(z-(1/2))*(1-z)^2 + 581280336*(z-(1/2))^2*(1-z) + 232000704*(z-(1/2))^3) + (x-(16/117))*((133/234)-x)*(138367476*(1-z)^3 + 535876848*(z-(1/2))*(1-z)^2 + 942669936*(z-(1/2))^2*(1-z) + 540386496*(z-(1/2))^3) + (x-(16/117))^2*(89402625*(1-z)^3 + 336949704*(z-(1/2))*(1-z)^2 + 538030116*(z-(1/2))^2*(1-z) + 289289520*(z-(1/2))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:897688*P 117 88 x (1/2) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_22 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(16/117)≤ x)(_h₂:x≤(55/156))(_h₃:0≤ z)(_h₄:z≤(1/2)), 0≤ P 117 88 x (3/4) z:=by
  intro P
  have result (x z:ℝ)(h₁:(16/117)≤ x)(h₂:x≤(55/156))(h₃:0≤ z)(h₄:z≤(1/2)) : 0≤ P 117 88 x (3/4) z := by
    have x₁:0≤ x-(16/117):=sub_nonneg.mpr h₁
    have x₂:0≤(55/156)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-0:=sub_nonneg.mpr h₃
    have z₂:0≤(1/2)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((55/156)-x)^2*(2467086336*((1/2)-z)^3 + 5440241664*(z-0)*((1/2)-z)^2 + 4732771680*(z-0)^2*((1/2)-z) + 1587749904*(z-0)^3) + (x-(16/117))*((55/156)-x)*(4934172672*((1/2)-z)^3 + 6637707648*(z-0)*((1/2)-z)^2 + 3273246288*(z-0)^2*((1/2)-z) + 1311911640*(z-0)^3) + (x-(16/117))^2*(2467086336*((1/2)-z)^3 + 2457819936*(z-0)*((1/2)-z)^2 + 409522230*(z-0)^2*((1/2)-z) + 322113753*(z-0)^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:3590752*P 117 88 x (3/4) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_23 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(16/117)≤ x)(_h₂:x≤(55/156))(_h₃:(1/2)≤ z)(_h₄:z≤1), 0≤ P 117 88 x (3/4) z:=by
  intro P
  have result (x z:ℝ)(h₁:(16/117)≤ x)(h₂:x≤(55/156))(h₃:(1/2)≤ z)(h₄:z≤1) : 0≤ P 117 88 x (3/4) z := by
    have x₁:0≤ x-(16/117):=sub_nonneg.mpr h₁
    have x₂:0≤(55/156)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(1/2):=sub_nonneg.mpr h₃
    have z₂:0≤1-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((55/156)-x)^2*(1587749904*(1-z)^3 + 4793727744*(z-(1/2))*(1-z)^2 + 5562153792*(z-(1/2))^2*(1-z) + 2184309504*(z-(1/2))^3) + (x-(16/117))*((55/156)-x)*(1311911640*(1-z)^3 + 4598223552*(z-(1/2))*(1-z)^2 + 9287662176*(z-(1/2))^2*(1-z) + 5743550592*(z-(1/2))^3) + (x-(16/117))^2*(322113753*(1-z)^3 + 1523160288*(z-(1/2))*(1-z)^2 + 4685096052*(z-(1/2))^2*(1-z) + 3387374640*(z-(1/2))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:3590752*P 117 88 x (3/4) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_24 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(16/117)≤ x)(_h₂:x≤(229/936))(_h₃:0≤ z)(_h₄:z≤(1/2)), 0≤ P 117 88 x (7/8) z:=by
  intro P
  have result (x z:ℝ)(h₁:(16/117)≤ x)(h₂:x≤(229/936))(h₃:0≤ z)(h₄:z≤(1/2)) : 0≤ P 117 88 x (7/8) z := by
    have x₁:0≤ x-(16/117):=sub_nonneg.mpr h₁
    have x₂:0≤(229/936)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-0:=sub_nonneg.mpr h₃
    have z₂:0≤(1/2)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((229/936)-x)^2*(39473381376*((1/2)-z)^3 + 78525038592*(z-0)*((1/2)-z)^2 + 60960092544*(z-0)^2*((1/2)-z) + 18165566016*(z-0)^3) + (x-(16/117))*((229/936)-x)*(78946762752*((1/2)-z)^3 + 117450837504*(z-0)*((1/2)-z)^2 + 64392760224*(z-0)^2*((1/2)-z) + 19338664176*(z-0)^3) + (x-(16/117))^2*(39473381376*((1/2)-z)^3 + 44807450688*(z-0)*((1/2)-z)^2 + 12138180678*(z-0)^2*((1/2)-z) + 3938477049*(z-0)^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:14363008*P 117 88 x (7/8) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_25 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(16/117)≤ x)(_h₂:x≤(229/936))(_h₃:(1/2)≤ z)(_h₄:z≤1), 0≤ P 117 88 x (7/8) z:=by
  intro P
  have result (x z:ℝ)(h₁:(16/117)≤ x)(h₂:x≤(229/936))(h₃:(1/2)≤ z)(h₄:z≤1) : 0≤ P 117 88 x (7/8) z := by
    have x₁:0≤ x-(16/117):=sub_nonneg.mpr h₁
    have x₂:0≤(229/936)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(1/2):=sub_nonneg.mpr h₃
    have z₂:0≤1-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((229/936)-x)^2*(18165566016*(1-z)^3 + 48033303552*(z-(1/2))*(1-z)^2 + 52671460608*(z-(1/2))^2*(1-z) + 19060853760*(z-(1/2))^3) + (x-(16/117))*((229/936)-x)*(19338664176*(1-z)^3 + 51639224832*(z-(1/2))*(1-z)^2 + 91943766720*(z-(1/2))^2*(1-z) + 53093184768*(z-(1/2))^3) + (x-(16/117))^2*(3938477049*(1-z)^3 + 11492681616*(z-(1/2))*(1-z)^2 + 43516452564*(z-(1/2))^2*(1-z) + 33096613680*(z-(1/2))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:14363008*P 117 88 x (7/8) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_26 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(229/936)≤ x)(_h₂:x≤(43/144))(_h₃:0≤ z)(_h₄:z≤(1/2)), 0≤ P 117 88 x (13/16) z:=by
  intro P
  have result (x z:ℝ)(h₁:(229/936)≤ x)(h₂:x≤(43/144))(h₃:0≤ z)(h₄:z≤(1/2)) : 0≤ P 117 88 x (13/16) z := by
    have x₁:0≤ x-(229/936):=sub_nonneg.mpr h₁
    have x₂:0≤(43/144)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-0:=sub_nonneg.mpr h₃
    have z₂:0≤(1/2)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((43/144)-x)^2*(631574102016*((1/2)-z)^3 + 823604221440*(z-0)*((1/2)-z)^2 + 366870590424*(z-0)^2*((1/2)-z) + 135306413892*(z-0)^3) + (x-(229/936))*((43/144)-x)*(1263148204032*((1/2)-z)^3 + 1440427203072*(z-0)*((1/2)-z)^2 + 434864766024*(z-0)^2*((1/2)-z) + 184165375212*(z-0)^3) + (x-(229/936))^2*(631574102016*((1/2)-z)^3 + 638669116800*(z-0)*((1/2)-z)^2 + 100359969606*(z-0)^2*((1/2)-z) + 59176915785*(z-0)^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:57452032*P 117 88 x (13/16) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_27 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(229/936)≤ x)(_h₂:x≤(43/144))(_h₃:(1/2)≤ z)(_h₄:z≤1), 0≤ P 117 88 x (13/16) z:=by
  intro P
  have result (x z:ℝ)(h₁:(229/936)≤ x)(h₂:x≤(43/144))(h₃:(1/2)≤ z)(h₄:z≤1) : 0≤ P 117 88 x (13/16) z := by
    have x₁:0≤ x-(229/936):=sub_nonneg.mpr h₁
    have x₂:0≤(43/144)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(1/2):=sub_nonneg.mpr h₃
    have z₂:0≤1-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((43/144)-x)^2*(135306413892*(1-z)^3 + 444967892928*(z-(1/2))*(1-z)^2 + 979798826448*(z-(1/2))^2*(1-z) + 630603290304*(z-(1/2))^3) + (x-(229/936))*((43/144)-x)*(184165375212*(1-z)^3 + 670127485248*(z-(1/2))*(1-z)^2 + 1910952641520*(z-(1/2))^2*(1-z) + 1351570139712*(z-(1/2))^3) + (x-(229/936))^2*(59176915785*(1-z)^3 + 254701525104*(z-(1/2))*(1-z)^2 + 947352227796*(z-(1/2))^2*(1-z) + 717739579440*(z-(1/2))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:57452032*P 117 88 x (13/16) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_28 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(43/144)≤ x)(_h₂:x≤(1219/3744))(_h₃:0≤ z)(_h₄:z≤(1/4)), 0≤ P 117 88 x (13/16) z:=by
  intro P
  have result (x z:ℝ)(h₁:(43/144)≤ x)(h₂:x≤(1219/3744))(h₃:0≤ z)(h₄:z≤(1/4)) : 0≤ P 117 88 x (13/16) z := by
    have x₁:0≤ x-(43/144):=sub_nonneg.mpr h₁
    have x₂:0≤(1219/3744)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-0:=sub_nonneg.mpr h₃
    have z₂:0≤(1/4)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((1219/3744)-x)^2*(20210371264512*((1/4)-z)^3 + 40534262765568*(z-0)*((1/4)-z)^2 + 26179364074032*(z-0)^2*((1/4)-z) + 5719120416828*(z-0)^3) + (x-(43/144))*((1219/3744)-x)*(40420742529024*((1/4)-z)^3 + 79763813775360*(z-0)*((1/4)-z)^2 + 50117437085040*(z-0)^2*((1/4)-z) + 10512150153804*(z-0)^3) + (x-(43/144))^2*(20210371264512*((1/4)-z)^3 + 39316935550464*(z-0)*((1/4)-z)^2 + 24090189139692*(z-0)^2*((1/4)-z) + 4857559620615*(z-0)^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:57452032*P 117 88 x (13/16) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_29 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(43/144)≤ x)(_h₂:x≤(1219/3744))(_h₃:(1/4)≤ z)(_h₄:z≤(1/2)), 0≤ P 117 88 x (13/16) z:=by
  intro P
  have result (x z:ℝ)(h₁:(43/144)≤ x)(h₂:x≤(1219/3744))(h₃:(1/4)≤ z)(h₄:z≤(1/2)) : 0≤ P 117 88 x (13/16) z := by
    have x₁:0≤ x-(43/144):=sub_nonneg.mpr h₁
    have x₂:0≤(1219/3744)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(1/4):=sub_nonneg.mpr h₃
    have z₂:0≤(1/2)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((1219/3744)-x)^2*(5719120416828*((1/2)-z)^3 + 8135358426936*(z-(1/4))*((1/2)-z)^2 + 4446251471376*(z-(1/4))^2*((1/2)-z) + 1893661305120*(z-(1/4))^3) + (x-(43/144))*((1219/3744)-x)*(10512150153804*((1/2)-z)^3 + 12955463837784*(z-(1/4))*((1/2)-z)^2 + 5439867280848*(z-(1/4))^2*((1/2)-z) + 2734337911968*(z-(1/4))^3) + (x-(43/144))^2*(4857559620615*((1/2)-z)^3 + 5055168583998*(z-(1/4))*((1/2)-z)^2 + 1246894439076*(z-(1/4))^2*((1/2)-z) + 923220242568*(z-(1/4))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:57452032*P 117 88 x (13/16) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_30 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(43/144)≤ x)(_h₂:x≤(1219/3744))(_h₃:(1/2)≤ z)(_h₄:z≤1), 0≤ P 117 88 x (13/16) z:=by
  intro P
  have result (x z:ℝ)(h₁:(43/144)≤ x)(h₂:x≤(1219/3744))(h₃:(1/2)≤ z)(h₄:z≤1) : 0≤ P 117 88 x (13/16) z := by
    have x₁:0≤ x-(43/144):=sub_nonneg.mpr h₁
    have x₂:0≤(1219/3744)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(1/2):=sub_nonneg.mpr h₃
    have z₂:0≤1-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((1219/3744)-x)^2*(236707663140*(1-z)^3 + 1018806100416*(z-(1/2))*(1-z)^2 + 3789408911184*(z-(1/2))^2*(1-z) + 2870958317760*(z-(1/2))^3) + (x-(43/144))*((1219/3744)-x)*(341792238996*(1-z)^3 + 1716163330752*(z-(1/2))*(1-z)^2 + 7546321450512*(z-(1/2))^2*(1-z) + 5909734673856*(z-(1/2))^3) + (x-(43/144))^2*(115402530321*(1-z)^3 + 726899163120*(z-(1/2))*(1-z)^2 + 3773110952052*(z-(1/2))^2*(1-z) + 3035549086128*(z-(1/2))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:57452032*P 117 88 x (13/16) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_31 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(1219/3744)≤ x)(_h₂:x≤(55/156))(_h₃:0≤ z)(_h₄:z≤(1/2)), 0≤ P 117 88 x (25/32) z:=by
  intro P
  have result (x z:ℝ)(h₁:(1219/3744)≤ x)(h₂:x≤(55/156))(h₃:0≤ z)(h₄:z≤(1/2)) : 0≤ P 117 88 x (25/32) z := by
    have x₁:0≤ x-(1219/3744):=sub_nonneg.mpr h₁
    have x₂:0≤(55/156)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-0:=sub_nonneg.mpr h₃
    have z₂:0≤(1/2)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((55/156)-x)^2*(10105185632256*((1/2)-z)^3 + 10015485232896*(z-0)*((1/2)-z)^2 + 1459310652774*(z-0)^2*((1/2)-z) + 1082793474009*(z-0)^3) + (x-(1219/3744))*((55/156)-x)*(20210371264512*((1/2)-z)^3 + 18944487124992*(z-0)*((1/2)-z)^2 + 1363491106848*(z-0)^2*((1/2)-z) + 1734237496368*(z-0)^3) + (x-(1219/3744))^2*(10105185632256*((1/2)-z)^3 + 9013025488896*(z-0)*((1/2)-z)^2 + 28723953024*(z-0)^2*((1/2)-z) + 691217976384*(z-0)^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:229808128*P 117 88 x (25/32) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_32 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(1219/3744)≤ x)(_h₂:x≤(55/156))(_h₃:(1/2)≤ z)(_h₄:z≤1), 0≤ P 117 88 x (25/32) z:=by
  intro P
  have result (x z:ℝ)(h₁:(1219/3744)≤ x)(h₂:x≤(55/156))(h₃:(1/2)≤ z)(h₄:z≤1) : 0≤ P 117 88 x (25/32) z := by
    have x₁:0≤ x-(1219/3744):=sub_nonneg.mpr h₁
    have x₂:0≤(55/156)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(1/2):=sub_nonneg.mpr h₃
    have z₂:0≤1-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((55/156)-x)^2*(1082793474009*(1-z)^3 + 5037450191280*(z-(1/2))*(1-z)^2 + 17171764309908*(z-(1/2))^2*(1-z) + 12750890014512*(z-(1/2))^3) + (x-(1219/3744))*((55/156)-x)*(1734237496368*(1-z)^3 + 9041933871360*(z-(1/2))*(1-z)^2 + 34301372654016*(z-(1/2))^2*(1-z) + 26098538529024*(z-(1/2))^3) + (x-(1219/3744))^2*(691217976384*(1-z)^3 + 4118583905280*(z-(1/2))*(1-z)^2 + 17192745393408*(z-(1/2))^2*(1-z) + 13335713344512*(z-(1/2))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:229808128*P 117 88 x (25/32) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_33 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(55/156)≤ x)(_h₂:x≤(431/936))(_h₃:0≤ z)(_h₄:z≤(1/4)), 0≤ P 117 88 x (3/4) z:=by
  intro P
  have result (x z:ℝ)(h₁:(55/156)≤ x)(h₂:x≤(431/936))(h₃:0≤ z)(h₄:z≤(1/4)) : 0≤ P 117 88 x (3/4) z := by
    have x₁:0≤ x-(55/156):=sub_nonneg.mpr h₁
    have x₂:0≤(431/936)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-0:=sub_nonneg.mpr h₃
    have z₂:0≤(1/4)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((431/936)-x)^2*(78946762752*((1/4)-z)^3 + 157745263104*(z-0)*((1/4)-z)^2 + 101811368880*(z-0)^2*((1/4)-z) + 22626169020*(z-0)^3) + (x-(55/156))*((431/936)-x)*(157893525504*((1/4)-z)^3 + 301713984000*(z-0)*((1/4)-z)^2 + 180029388240*(z-0)^2*((1/4)-z) + 35564430564*(z-0)^3) + (x-(55/156))^2*(78946762752*((1/4)-z)^3 + 149010136704*(z-0)*((1/4)-z)^2 + 86997530412*(z-0)^2*((1/4)-z) + 16665615135*(z-0)^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:3590752*P 117 88 x (3/4) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_34 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(55/156)≤ x)(_h₂:x≤(431/936))(_h₃:(1/4)≤ z)(_h₄:z≤(1/2)), 0≤ P 117 88 x (3/4) z:=by
  intro P
  have result (x z:ℝ)(h₁:(55/156)≤ x)(h₂:x≤(431/936))(h₃:(1/4)≤ z)(h₄:z≤(1/2)) : 0≤ P 117 88 x (3/4) z := by
    have x₁:0≤ x-(55/156):=sub_nonneg.mpr h₁
    have x₂:0≤(431/936)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(1/4):=sub_nonneg.mpr h₃
    have z₂:0≤(1/2)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((431/936)-x)^2*(22626169020*((1/2)-z)^3 + 33945645240*(z-(1/4))*((1/2)-z)^2 + 22013815824*(z-(1/4))^2*((1/2)-z) + 10307640096*(z-(1/4))^3) + (x-(55/156))*((431/936)-x)*(35564430564*((1/2)-z)^3 + 33357195144*(z-(1/4))*((1/2)-z)^2 + 8369597808*(z-(1/4))^2*((1/2)-z) + 9932334048*(z-(1/4))^3) + (x-(55/156))^2*(16665615135*((1/2)-z)^3 + 12996160398*(z-(1/4))*((1/2)-z)^2 + 1007396676*(z-(1/4))^2*((1/2)-z) + 4408310088*(z-(1/4))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:3590752*P 117 88 x (3/4) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_35 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(55/156)≤ x)(_h₂:x≤(431/936))(_h₃:(1/2)≤ z)(_h₄:z≤1), 0≤ P 117 88 x (3/4) z:=by
  intro P
  have result (x z:ℝ)(h₁:(55/156)≤ x)(h₂:x≤(431/936))(h₃:(1/2)≤ z)(h₄:z≤1) : 0≤ P 117 88 x (3/4) z := by
    have x₁:0≤ x-(55/156):=sub_nonneg.mpr h₁
    have x₂:0≤(431/936)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(1/2):=sub_nonneg.mpr h₃
    have z₂:0≤1-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((431/936)-x)^2*(1288455012*(1-z)^3 + 6092641152*(z-(1/2))*(1-z)^2 + 18740384208*(z-(1/2))^2*(1-z) + 13549498560*(z-(1/2))^3) + (x-(55/156))*((431/936)-x)*(1241541756*(1-z)^3 + 9081476352*(z-(1/2))*(1-z)^2 + 37645828272*(z-(1/2))^2*(1-z) + 29161394496*(z-(1/2))^3) + (x-(55/156))^2*(551038761*(1-z)^3 + 4707499680*(z-(1/2))*(1-z)^2 + 19865031732*(z-(1/2))^2*(1-z) + 15440029488*(z-(1/2))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:3590752*P 117 88 x (3/4) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_36 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(431/936)≤ x)(_h₂:x≤(133/234))(_h₃:0≤ z)(_h₄:z≤(1/4)), 0≤ P 117 88 x (3/4) z:=by
  intro P
  have result (x z:ℝ)(h₁:(431/936)≤ x)(h₂:x≤(133/234))(h₃:0≤ z)(h₄:z≤(1/4)) : 0≤ P 117 88 x (3/4) z := by
    have x₁:0≤ x-(431/936):=sub_nonneg.mpr h₁
    have x₂:0≤(133/234)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-0:=sub_nonneg.mpr h₃
    have z₂:0≤(1/4)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((133/234)-x)^2*(78946762752*((1/4)-z)^3 + 149010136704*(z-0)*((1/4)-z)^2 + 86997530412*(z-0)^2*((1/4)-z) + 16665615135*(z-0)^3) + (x-(431/936))*((133/234)-x)*(157893525504*((1/4)-z)^3 + 294326562816*(z-0)*((1/4)-z)^2 + 167960733408*(z-0)^2*((1/4)-z) + 31098029976*(z-0)^3) + (x-(431/936))^2*(78946762752*((1/4)-z)^3 + 150357841920*(z-0)*((1/4)-z)^2 + 89742714048*(z-0)^2*((1/4)-z) + 18159768432*(z-0)^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:3590752*P 117 88 x (3/4) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_37 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(431/936)≤ x)(_h₂:x≤(133/234))(_h₃:(1/4)≤ z)(_h₄:z≤(3/8)), 0≤ P 117 88 x (3/4) z:=by
  intro P
  have result (x z:ℝ)(h₁:(431/936)≤ x)(h₂:x≤(133/234))(h₃:(1/4)≤ z)(h₄:z≤(3/8)) : 0≤ P 117 88 x (3/4) z := by
    have x₁:0≤ x-(431/936):=sub_nonneg.mpr h₁
    have x₂:0≤(133/234)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(1/4):=sub_nonneg.mpr h₃
    have z₂:0≤(3/8)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((133/234)-x)^2*(133324921080*((3/8)-z)^3 + 251972023212*(z-(1/4))*((3/8)-z)^2 + 153993125754*(z-(1/4))^2*((3/8)-z) + 35077482297*(z-(1/4))^3) + (x-(431/936))*((133/234)-x)*(248784239808*((3/8)-z)^3 + 447686145504*(z-(1/4))*((3/8)-z)^2 + 252417943440*(z-(1/4))^2*((3/8)-z) + 53086371624*(z-(1/4))^3) + (x-(431/936))^2*(145278147456*((3/8)-z)^3 + 294780807360*(z-(1/4))*((3/8)-z)^2 + 204430610592*(z-(1/4))^2*((3/8)-z) + 54756084240*(z-(1/4))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:3590752*P 117 88 x (3/4) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_38 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(431/936)≤ x)(_h₂:x≤(133/234))(_h₃:(3/8)≤ z)(_h₄:z≤(1/2)), 0≤ P 117 88 x (3/4) z:=by
  intro P
  have result (x z:ℝ)(h₁:(431/936)≤ x)(h₂:x≤(133/234))(h₃:(3/8)≤ z)(h₄:z≤(1/2)) : 0≤ P 117 88 x (3/4) z := by
    have x₁:0≤ x-(431/936):=sub_nonneg.mpr h₁
    have x₂:0≤(133/234)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(3/8):=sub_nonneg.mpr h₃
    have z₂:0≤(1/2)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((133/234)-x)^2*(35077482297*((1/2)-z)^3 + 56471768028*(z-(3/8))*((1/2)-z)^2 + 56929307760*(z-(3/8))^2*((1/2)-z) + 35266480704*(z-(3/8))^3) + (x-(431/936))*((133/234)-x)*(53086371624*((1/2)-z)^3 + 66100286304*(z-(3/8))*((1/2)-z)^2 + 75050831232*(z-(3/8))^2*((1/2)-z) + 61607250432*(z-(3/8))^3) + (x-(431/936))^2*(54756084240*((1/2)-z)^3 + 124105894848*(z-(3/8))*((1/2)-z)^2 + 134131375872*(z-(3/8))^2*((1/2)-z) + 64609698816*(z-(3/8))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:3590752*P 117 88 x (3/4) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_39 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(431/936)≤ x)(_h₂:x≤(133/234))(_h₃:(1/2)≤ z)(_h₄:z≤1), 0≤ P 117 88 x (3/4) z:=by
  intro P
  have result (x z:ℝ)(h₁:(431/936)≤ x)(h₂:x≤(133/234))(h₃:(1/2)≤ z)(h₄:z≤1) : 0≤ P 117 88 x (3/4) z := by
    have x₁:0≤ x-(431/936):=sub_nonneg.mpr h₁
    have x₂:0≤(133/234)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(1/2):=sub_nonneg.mpr h₃
    have z₂:0≤1-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((133/234)-x)^2*(551038761*(1-z)^3 + 4707499680*(z-(1/2))*(1-z)^2 + 19865031732*(z-(1/2))^2*(1-z) + 15440029488*(z-(1/2))^3) + (x-(431/936))*((133/234)-x)*(962613288*(1-z)^3 + 9748522368*(z-(1/2))*(1-z)^2 + 41814298656*(z-(1/2))^2*(1-z) + 32598723456*(z-(1/2))^3) + (x-(431/936))^2*(1009526544*(1-z)^3 + 6759687168*(z-(1/2))*(1-z)^2 + 22908854592*(z-(1/2))^2*(1-z) + 16986827520*(z-(1/2))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:3590752*P 117 88 x (3/4) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_40 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(55/156)≤ x)(_h₂:x≤(1421/3744))(_h₃:0≤ z)(_h₄:z≤(1/4)), 0≤ P 117 88 x (25/32) z:=by
  intro P
  have result (x z:ℝ)(h₁:(55/156)≤ x)(h₂:x≤(1421/3744))(h₃:0≤ z)(h₄:z≤(1/4)) : 0≤ P 117 88 x (25/32) z := by
    have x₁:0≤ x-(55/156):=sub_nonneg.mpr h₁
    have x₂:0≤(1421/3744)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-0:=sub_nonneg.mpr h₃
    have z₂:0≤(1/4)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((1421/3744)-x)^2*(80841485058048*((1/4)-z)^3 + 157314329542656*(z-0)*((1/4)-z)^2 + 96740663655168*(z-0)^2*((1/4)-z) + 19838153050560*(z-0)^3) + (x-(55/156))*((1421/3744)-x)*(161682970116096*((1/4)-z)^3 + 310954914496512*(z-0)*((1/4)-z)^2 + 187195496319936*(z-0)^2*((1/4)-z) + 37100025209520*(z-0)^3) + (x-(55/156))^2*(80841485058048*((1/4)-z)^3 + 153976679341056*(z-0)*((1/4)-z)^2 + 91040014049868*(z-0)^2*((1/4)-z) + 17510213208735*(z-0)^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:229808128*P 117 88 x (25/32) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_41 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(55/156)≤ x)(_h₂:x≤(1421/3744))(_h₃:(1/4)≤ z)(_h₄:z≤(3/8)), 0≤ P 117 88 x (25/32) z:=by
  intro P
  have result (x z:ℝ)(h₁:(55/156)≤ x)(h₂:x≤(1421/3744))(h₃:(1/4)≤ z)(h₄:z≤(3/8)) : 0≤ P 117 88 x (25/32) z := by
    have x₁:0≤ x-(55/156):=sub_nonneg.mpr h₁
    have x₂:0≤(1421/3744)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(1/4):=sub_nonneg.mpr h₃
    have z₂:0≤(3/8)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((1421/3744)-x)^2*(158705224404480*((3/8)-z)^3 + 327210855199488*(z-(1/4))*((3/8)-z)^2 + 225000959953536*(z-(1/4))^2*((3/8)-z) + 56065663038528*(z-(1/4))^3) + (x-(55/156))*((1421/3744)-x)*(296800201676160*((3/8)-z)^3 + 586818922262976*(z-(1/4))*((3/8)-z)^2 + 378965234467872*(z-(1/4))^2*((3/8)-z) + 88122987151056*(z-(1/4))^3) + (x-(55/156))^2*(140081705669880*((3/8)-z)^3 + 266207619314988*(z-(1/4))*((3/8)-z)^2 + 161024703355386*(z-(1/4))^2*((3/8)-z) + 34504183152153*(z-(1/4))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:229808128*P 117 88 x (25/32) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_42 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(55/156)≤ x)(_h₂:x≤(1421/3744))(_h₃:(3/8)≤ z)(_h₄:z≤(1/2)), 0≤ P 117 88 x (25/32) z:=by
  intro P
  have result (x z:ℝ)(h₁:(55/156)≤ x)(h₂:x≤(1421/3744))(h₃:(3/8)≤ z)(h₄:z≤(1/2)) : 0≤ P 117 88 x (25/32) z := by
    have x₁:0≤ x-(55/156):=sub_nonneg.mpr h₁
    have x₂:0≤(1421/3744)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(3/8):=sub_nonneg.mpr h₃
    have z₂:0≤(1/2)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((1421/3744)-x)^2*(56065663038528*((1/2)-z)^3 + 111393018277632*(z-(3/8))*((1/2)-z)^2 + 99994971847680*(z-(3/8))^2*((1/2)-z) + 44237950488576*(z-(3/8))^3) + (x-(55/156))*((1421/3744)-x)*(88122987151056*((1/2)-z)^3 + 149772688438464*(z-(3/8))*((1/2)-z)^2 + 128433830204160*(z-(3/8))^2*((1/2)-z) + 65960602186752*(z-(3/8))^3) + (x-(55/156))^2*(34504183152153*((1/2)-z)^3 + 46000395557532*(z-(3/8))*((1/2)-z)^2 + 36159003719280*(z-(3/8))^2*((1/2)-z) + 24268184755776*(z-(3/8))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:229808128*P 117 88 x (25/32) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_43 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(55/156)≤ x)(_h₂:x≤(1421/3744))(_h₃:(1/2)≤ z)(_h₄:z≤1), 0≤ P 117 88 x (25/32) z:=by
  intro P
  have result (x z:ℝ)(h₁:(55/156)≤ x)(h₂:x≤(1421/3744))(h₃:(1/2)≤ z)(h₄:z≤1) : 0≤ P 117 88 x (25/32) z := by
    have x₁:0≤ x-(55/156):=sub_nonneg.mpr h₁
    have x₂:0≤(1421/3744)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(1/2):=sub_nonneg.mpr h₃
    have z₂:0≤1-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((1421/3744)-x)^2*(691217976384*(1-z)^3 + 4118583905280*(z-(1/2))*(1-z)^2 + 17192745393408*(z-(1/2))^2*(1-z) + 13335713344512*(z-(1/2))^3) + (x-(55/156))*((1421/3744)-x)*(1030634409168*(1-z)^3 + 7432401749760*(z-(1/2))*(1-z)^2 + 34469608919616*(z-(1/2))^2*(1-z) + 27244314849024*(z-(1/2))^3) + (x-(55/156))^2*(379190386809*(1-z)^3 + 3427918069680*(z-(1/2))*(1-z)^2 + 17340000575508*(z-(1/2))^2*(1-z) + 13896666334512*(z-(1/2))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:229808128*P 117 88 x (25/32) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_44 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(1421/3744)≤ x)(_h₂:x≤(761/1872))(_h₃:0≤ z)(_h₄:z≤(1/4)), 0≤ P 117 88 x (25/32) z:=by
  intro P
  have result (x z:ℝ)(h₁:(1421/3744)≤ x)(h₂:x≤(761/1872))(h₃:0≤ z)(h₄:z≤(1/4)) : 0≤ P 117 88 x (25/32) z := by
    have x₁:0≤ x-(1421/3744):=sub_nonneg.mpr h₁
    have x₂:0≤(761/1872)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-0:=sub_nonneg.mpr h₃
    have z₂:0≤(1/4)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((761/1872)-x)^2*(80841485058048*((1/4)-z)^3 + 153976679341056*(z-0)*((1/4)-z)^2 + 91040014049868*(z-0)^2*((1/4)-z) + 17510213208735*(z-0)^3) + (x-(1421/3744))*((761/1872)-x)*(161682970116096*((1/4)-z)^3 + 304951802867712*(z-0)*((1/4)-z)^2 + 176964559879536*(z-0)^2*((1/4)-z) + 32940827625420*(z-0)^3) + (x-(1421/3744))^2*(80841485058048*((1/4)-z)^3 + 151311217913856*(z-0)*((1/4)-z)^2 + 86509727214768*(z-0)^2*((1/4)-z) + 15678955466460*(z-0)^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:229808128*P 117 88 x (25/32) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_45 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(1421/3744)≤ x)(_h₂:x≤(761/1872))(_h₃:(1/4)≤ z)(_h₄:z≤(3/8)), 0≤ P 117 88 x (25/32) z:=by
  intro P
  have result (x z:ℝ)(h₁:(1421/3744)≤ x)(h₂:x≤(761/1872))(h₃:(1/4)≤ z)(h₄:z≤(3/8)) : 0≤ P 117 88 x (25/32) z := by
    have x₁:0≤ x-(1421/3744):=sub_nonneg.mpr h₁
    have x₂:0≤(761/1872)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(1/4):=sub_nonneg.mpr h₃
    have z₂:0≤(3/8)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((761/1872)-x)^2*(140081705669880*((3/8)-z)^3 + 266207619314988*(z-(1/4))*((3/8)-z)^2 + 161024703355386*(z-(1/4))^2*((3/8)-z) + 34504183152153*(z-(1/4))^3) + (x-(1421/3744))*((761/1872)-x)*(263526621003360*((3/8)-z)^3 + 478011554996976*(z-(1/4))*((3/8)-z)^2 + 265133578953672*(z-(1/4))^2*((3/8)-z) + 49893745457556*(z-(1/4))^3) + (x-(1421/3744))^2*(125431643731680*((3/8)-z)^3 + 218403487933488*(z-(1/4))*((3/8)-z)^2 + 111169304439336*(z-(1/4))^2*((3/8)-z) + 17836421345028*(z-(1/4))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:229808128*P 117 88 x (25/32) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_46 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(1421/3744)≤ x)(_h₂:x≤(761/1872))(_h₃:(3/8)≤ z)(_h₄:z≤(7/16)), 0≤ P 117 88 x (25/32) z:=by
  intro P
  have result (x z:ℝ)(h₁:(1421/3744)≤ x)(h₂:x≤(761/1872))(h₃:(3/8)≤ z)(h₄:z≤(7/16)) : 0≤ P 117 88 x (25/32) z := by
    have x₁:0≤ x-(1421/3744):=sub_nonneg.mpr h₁
    have x₂:0≤(761/1872)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(3/8):=sub_nonneg.mpr h₃
    have z₂:0≤(7/16)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((761/1872)-x)^2*(276033465217224*((7/16)-z)^3 + 598051780055964*(z-(3/8))*((7/16)-z)^2 + 463344688581606*(z-(3/8))^2*((7/16)-z) + 140931767184741*(z-(3/8))^3) + (x-(1421/3744))*((761/1872)-x)*(399149963660448*((7/16)-z)^3 + 735640520657328*(z-(3/8))*((7/16)-z)^2 + 468682417257912*(z-(3/8))^2*((7/16)-z) + 131436960758532*(z-(3/8))^3) + (x-(1421/3744))^2*(142691370760224*((7/16)-z)^3 + 197433950663664*(z-(3/8))*((7/16)-z)^2 + 65942075226456*(z-(3/8))^2*((7/16)-z) + 10838456430516*(z-(3/8))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:229808128*P 117 88 x (25/32) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_47 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(1421/3744)≤ x)(_h₂:x≤(761/1872))(_h₃:(7/16)≤ z)(_h₄:z≤(15/32)), 0≤ P 117 88 x (25/32) z:=by
  intro P
  have result (x z:ℝ)(h₁:(1421/3744)≤ x)(h₂:x≤(761/1872))(h₃:(7/16)≤ z)(h₄:z≤(15/32)) : 0≤ P 117 88 x (25/32) z := by
    have x₁:0≤ x-(1421/3744):=sub_nonneg.mpr h₁
    have x₂:0≤(761/1872)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(7/16):=sub_nonneg.mpr h₃
    have z₂:0≤(15/32)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((761/1872)-x)^2*(1127454137477928*((15/32)-z)^3 + 3220164864324252*(z-(7/16))*((15/32)-z)^2 + 3246282725108670*(z-(7/16))^2*((15/32)-z) + 1153177391704221*(z-(7/16))^3) + (x-(1421/3744))*((761/1872)-x)*(1051495686068256*((15/32)-z)^3 + 2857000918275504*(z-(7/16))*((15/32)-z)^2 + 2944687915180440*(z-(7/16))^2*((15/32)-z) + 1138427783470692*(z-(7/16))^3) + (x-(1421/3744))^2*(86707651444128*((15/32)-z)^3 + 126416130592752*(z-(7/16))*((15/32)-z)^2 + 188839645857720*(z-(7/16))^2*((15/32)-z) + 148770127816596*(z-(7/16))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:229808128*P 117 88 x (25/32) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_48 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(1421/3744)≤ x)(_h₂:x≤(761/1872))(_h₃:(15/32)≤ z)(_h₄:z≤(1/2)), 0≤ P 117 88 x (25/32) z:=by
  intro P
  have result (x z:ℝ)(h₁:(1421/3744)≤ x)(h₂:x≤(761/1872))(h₃:(15/32)≤ z)(h₄:z≤(1/2)) : 0≤ P 117 88 x (25/32) z := by
    have x₁:0≤ x-(1421/3744):=sub_nonneg.mpr h₁
    have x₂:0≤(761/1872)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(15/32):=sub_nonneg.mpr h₃
    have z₂:0≤(1/2)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((761/1872)-x)^2*(1153177391704221*((1/2)-z)^3 + 3672781625116656*(z-(15/32))*((1/2)-z)^2 + 4073162664340224*(z-(15/32))^2*((1/2)-z) + 1553163824369664*(z-(15/32))^3) + (x-(1421/3744))*((761/1872)-x)*(1138427783470692*((1/2)-z)^3 + 3885878785643712*(z-(15/32))*((1/2)-z)^2 + 4739382659202048*(z-(15/32))^2*((1/2)-z) + 1991176757526528*(z-(15/32))^3) + (x-(1421/3744))^2*(148770127816596*((1/2)-z)^3 + 703781121041856*(z-(15/32))*((1/2)-z)^2 + 1156299080961024*(z-(15/32))^2*((1/2)-z) + 600927048843264*(z-(15/32))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:229808128*P 117 88 x (25/32) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_49 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(1421/3744)≤ x)(_h₂:x≤(761/1872))(_h₃:(1/2)≤ z)(_h₄:z≤1), 0≤ P 117 88 x (25/32) z:=by
  intro P
  have result (x z:ℝ)(h₁:(1421/3744)≤ x)(h₂:x≤(761/1872))(h₃:(1/2)≤ z)(h₄:z≤1) : 0≤ P 117 88 x (25/32) z := by
    have x₁:0≤ x-(1421/3744):=sub_nonneg.mpr h₁
    have x₂:0≤(761/1872)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(1/2):=sub_nonneg.mpr h₃
    have z₂:0≤1-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((761/1872)-x)^2*(379190386809*(1-z)^3 + 3427918069680*(z-(1/2))*(1-z)^2 + 17340000575508*(z-(1/2))^2*(1-z) + 13896666334512*(z-(1/2))^3) + (x-(1421/3744))*((761/1872)-x)*(486127138068*(1-z)^3 + 6279270528960*(z-(1/2))*(1-z)^2 + 34890393382416*(z-(1/2))^2*(1-z) + 28342350489024*(z-(1/2))^3) + (x-(1421/3744))^2*(146710705284*(1-z)^3 + 2965452684480*(z-(1/2))*(1-z)^2 + 17613529856208*(z-(1/2))^2*(1-z) + 14433748984512*(z-(1/2))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:229808128*P 117 88 x (25/32) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_50 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(761/1872)≤ x)(_h₂:x≤(3145/7488))(_h₃:0≤ z)(_h₄:z≤(1/4)), 0≤ P 117 88 x (49/64) z:=by
  intro P
  have result (x z:ℝ)(h₁:(761/1872)≤ x)(h₂:x≤(3145/7488))(h₃:0≤ z)(h₄:z≤(1/4)) : 0≤ P 117 88 x (49/64) z := by
    have x₁:0≤ x-(761/1872):=sub_nonneg.mpr h₁
    have x₂:0≤(3145/7488)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-0:=sub_nonneg.mpr h₃
    have z₂:0≤(1/4)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((3145/7488)-x)^2*(1293463760928768*((1/4)-z)^3 + 2456635041349632*(z-0)*((1/4)-z)^2 + 1447467873179328*(z-0)^2*((1/4)-z) + 278748724720752*(z-0)^3) + (x-(761/1872))*((3145/7488)-x)*(2586927521857536*((1/4)-z)^3 + 4895007845105664*(z-0)*((1/4)-z)^2 + 2863985533849440*(z-0)^2*((1/4)-z) + 545061650345784*(z-0)^3) + (x-(761/1872))^2*(1293463760928768*((1/4)-z)^3 + 2439690293753856*(z-0)*((1/4)-z)^2 + 1418811805629036*(z-0)^2*((1/4)-z) + 267286714951815*(z-0)^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:919232512*P 117 88 x (49/64) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_51 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(761/1872)≤ x)(_h₂:x≤(3145/7488))(_h₃:(1/4)≤ z)(_h₄:z≤(3/8)), 0≤ P 117 88 x (49/64) z:=by
  intro P
  have result (x z:ℝ)(h₁:(761/1872)≤ x)(h₂:x≤(3145/7488))(h₃:(1/4)≤ z)(h₄:z≤(3/8)) : 0≤ P 117 88 x (49/64) z := by
    have x₁:0≤ x-(761/1872):=sub_nonneg.mpr h₁
    have x₂:0≤(3145/7488)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(1/4):=sub_nonneg.mpr h₃
    have z₂:0≤(3/8)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((3145/7488)-x)^2*(2229989797766016*((3/8)-z)^3 + 4245082597229760*(z-(1/4))*((3/8)-z)^2 + 2596086739467936*(z-(1/4))^2*((3/8)-z) + 575446071966480*(z-(1/4))^3) + (x-(761/1872))*((3145/7488)-x)*(4360493202766272*((3/8)-z)^3 + 8166277277050464*(z-(1/4))*((3/8)-z)^2 + 4855518402690384*(z-(1/4))^2*((3/8)-z) + 1038890768150664*(z-(1/4))^3) + (x-(761/1872))^2*(2138293719614520*((3/8)-z)^3 + 3947074515749196*(z-(1/4))*((3/8)-z)^2 + 2287121527357290*(z-(1/4))^2*((3/8)-z) + 473042173370481*(z-(1/4))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:919232512*P 117 88 x (49/64) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_52 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(761/1872)≤ x)(_h₂:x≤(3145/7488))(_h₃:(3/8)≤ z)(_h₄:z≤(1/2)), 0≤ P 117 88 x (49/64) z:=by
  intro P
  have result (x z:ℝ)(h₁:(761/1872)≤ x)(h₂:x≤(3145/7488))(h₃:(3/8)≤ z)(h₄:z≤(1/2)) : 0≤ P 117 88 x (49/64) z := by
    have x₁:0≤ x-(761/1872):=sub_nonneg.mpr h₁
    have x₂:0≤(3145/7488)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(3/8):=sub_nonneg.mpr h₃
    have z₂:0≤(1/2)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((3145/7488)-x)^2*(575446071966480*((1/2)-z)^3 + 856589692330944*(z-(3/8))*((1/2)-z)^2 + 766088502955776*(z-(3/8))^2*((1/2)-z) + 479397014553600*(z-(3/8))^3) + (x-(761/1872))*((3145/7488)-x)*(1038890768150664*((1/2)-z)^3 + 1377826206213600*(z-(3/8))*((1/2)-z)^2 + 1210892884096896*(z-(3/8))^2*((1/2)-z) + 861113885778432*(z-(3/8))^3) + (x-(761/1872))^2*(473042173370481*((1/2)-z)^3 + 551131512865596*(z-(3/8))*((1/2)-z)^2 + 475094486765808*(z-(3/8))^2*((1/2)-z) + 391706589418560*(z-(3/8))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:919232512*P 117 88 x (49/64) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_53 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(761/1872)≤ x)(_h₂:x≤(3145/7488))(_h₃:(1/2)≤ z)(_h₄:z≤1), 0≤ P 117 88 x (49/64) z:=by
  intro P
  have result (x z:ℝ)(h₁:(761/1872)≤ x)(h₂:x≤(3145/7488))(h₃:(1/2)≤ z)(h₄:z≤1) : 0≤ P 117 88 x (49/64) z := by
    have x₁:0≤ x-(761/1872):=sub_nonneg.mpr h₁
    have x₂:0≤(3145/7488)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(1/2):=sub_nonneg.mpr h₃
    have z₂:0≤1-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((3145/7488)-x)^2*(7490578352400*(1-z)^3 + 64478143851264*(z-(1/2))*(1-z)^2 + 297135485165376*(z-(1/2))^2*(1-z) + 234600051628800*(z-(1/2))^3) + (x-(761/1872))*((3145/7488)-x)*(13454904465288*(1-z)^3 + 126142761723264*(z-(1/2))*(1-z)^2 + 596766333889440*(z-(1/2))^2*(1-z) + 473234916375936*(z-(1/2))^3) + (x-(761/1872))^2*(6120415459665*(1-z)^3 + 62112826472112*(z-(1/2))*(1-z)^2 + 299879983462644*(z-(1/2))^2*(1-z) + 238589014598064*(z-(1/2))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:919232512*P 117 88 x (49/64) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_54 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(3145/7488)≤ x)(_h₂:x≤(541/1248))(_h₃:0≤ z)(_h₄:z≤(1/4)), 0≤ P 117 88 x (49/64) z:=by
  intro P
  have result (x z:ℝ)(h₁:(3145/7488)≤ x)(h₂:x≤(541/1248))(h₃:0≤ z)(h₄:z≤(1/4)) : 0≤ P 117 88 x (49/64) z := by
    have x₁:0≤ x-(3145/7488):=sub_nonneg.mpr h₁
    have x₂:0≤(541/1248)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-0:=sub_nonneg.mpr h₃
    have z₂:0≤(1/4)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((541/1248)-x)^2*(1293463760928768*((1/4)-z)^3 + 2439690293753856*(z-0)*((1/4)-z)^2 + 1418811805629036*(z-0)^2*((1/4)-z) + 267286714951815*(z-0)^3) + (x-(3145/7488))*((541/1248)-x)*(2586927521857536*((1/4)-z)^3 + 4863753329909760*(z-0)*((1/4)-z)^2 + 2811261688666704*(z-0)^2*((1/4)-z) + 524085209461476*(z-0)^3) + (x-(3145/7488))^2*(1293463760928768*((1/4)-z)^3 + 2425380526153728*(z-0)*((1/4)-z)^2 + 1394744027996592*(z-0)^2*((1/4)-z) + 257772283836444*(z-0)^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:919232512*P 117 88 x (49/64) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_55 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(3145/7488)≤ x)(_h₂:x≤(541/1248))(_h₃:(1/4)≤ z)(_h₄:z≤(3/8)), 0≤ P 117 88 x (49/64) z:=by
  intro P
  have result (x z:ℝ)(h₁:(3145/7488)≤ x)(h₂:x≤(541/1248))(h₃:(1/4)≤ z)(h₄:z≤(3/8)) : 0≤ P 117 88 x (49/64) z := by
    have x₁:0≤ x-(3145/7488):=sub_nonneg.mpr h₁
    have x₂:0≤(541/1248)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(1/4):=sub_nonneg.mpr h₃
    have z₂:0≤(3/8)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((541/1248)-x)^2*(2138293719614520*((3/8)-z)^3 + 3947074515749196*(z-(1/4))*((3/8)-z)^2 + 2287121527357290*(z-(1/4))^2*((3/8)-z) + 473042173370481*(z-(1/4))^3) + (x-(3145/7488))*((541/1248)-x)*(4192681675691808*((3/8)-z)^3 + 7622020785946320*(z-(1/4))*((3/8)-z)^2 + 4292967706738776*(z-(1/4))^2*((3/8)-z) + 853277925331260*(z-(1/4))^3) + (x-(3145/7488))^2*(2062178270691552*((3/8)-z)^3 + 3700826106125616*(z-(1/4))*((3/8)-z)^2 + 2033536043516328*(z-(1/4))^2*((3/8)-z) + 389833229147076*(z-(1/4))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:919232512*P 117 88 x (49/64) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_56 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(3145/7488)≤ x)(_h₂:x≤(541/1248))(_h₃:(3/8)≤ z)(_h₄:z≤(1/2)), 0≤ P 117 88 x (49/64) z:=by
  intro P
  have result (x z:ℝ)(h₁:(3145/7488)≤ x)(h₂:x≤(541/1248))(h₃:(3/8)≤ z)(h₄:z≤(1/2)) : 0≤ P 117 88 x (49/64) z := by
    have x₁:0≤ x-(3145/7488):=sub_nonneg.mpr h₁
    have x₂:0≤(541/1248)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(3/8):=sub_nonneg.mpr h₃
    have z₂:0≤(1/2)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((541/1248)-x)^2*(473042173370481*((1/2)-z)^3 + 551131512865596*(z-(3/8))*((1/2)-z)^2 + 475094486765808*(z-(3/8))^2*((1/2)-z) + 391706589418560*(z-(3/8))^3) + (x-(3145/7488))*((541/1248)-x)*(853277925331260*((1/2)-z)^3 + 826699845248784*(z-(3/8))*((1/2)-z)^2 + 689485062966336*(z-(3/8))^2*((1/2)-z) + 705712471895808*(z-(3/8))^3) + (x-(3145/7488))^2*(389833229147076*((1/2)-z)^3 + 305463331366128*(z-(3/8))*((1/2)-z)^2 + 244680681825216*(z-(3/8))^2*((1/2)-z) + 323995600670976*(z-(3/8))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:919232512*P 117 88 x (49/64) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_57 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(3145/7488)≤ x)(_h₂:x≤(541/1248))(_h₃:(1/2)≤ z)(_h₄:z≤1), 0≤ P 117 88 x (49/64) z:=by
  intro P
  have result (x z:ℝ)(h₁:(3145/7488)≤ x)(h₂:x≤(541/1248))(h₃:(1/2)≤ z)(h₄:z≤1) : 0≤ P 117 88 x (49/64) z := by
    have x₁:0≤ x-(3145/7488):=sub_nonneg.mpr h₁
    have x₂:0≤(541/1248)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(1/2):=sub_nonneg.mpr h₃
    have z₂:0≤1-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((541/1248)-x)^2*(6120415459665*(1-z)^3 + 62112826472112*(z-(1/2))*(1-z)^2 + 299879983462644*(z-(1/2))^2*(1-z) + 238589014598064*(z-(1/2))^3) + (x-(3145/7488))*((541/1248)-x)*(11026757373372*(1-z)^3 + 122308544165184*(z-(1/2))*(1-z)^2 + 602753599961136*(z-(1/2))^2*(1-z) + 481121142016320*(z-(1/2))^3) + (x-(3145/7488))^2*(5062431260484*(1-z)^3 + 60643926293184*(z-(1/2))*(1-z)^2 + 303122751237072*(z-(1/2))^2*(1-z) + 242486277269184*(z-(1/2))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:919232512*P 117 88 x (49/64) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_58 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(541/1248)≤ x)(_h₂:x≤(3347/7488))(_h₃:0≤ z)(_h₄:z≤(1/4)), 0≤ P 117 88 x (49/64) z:=by
  intro P
  have result (x z:ℝ)(h₁:(541/1248)≤ x)(h₂:x≤(3347/7488))(h₃:0≤ z)(h₄:z≤(1/4)) : 0≤ P 117 88 x (49/64) z := by
    have x₁:0≤ x-(541/1248):=sub_nonneg.mpr h₁
    have x₂:0≤(3347/7488)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-0:=sub_nonneg.mpr h₃
    have z₂:0≤(1/4)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((3347/7488)-x)^2*(1293463760928768*((1/4)-z)^3 + 2425380526153728*(z-0)*((1/4)-z)^2 + 1394744027996592*(z-0)^2*((1/4)-z) + 257772283836444*(z-0)^3) + (x-(541/1248))*((3347/7488)-x)*(2586927521857536*((1/4)-z)^3 + 4837768774705152*(z-0)*((1/4)-z)^2 + 2767714423319664*(z-0)^2*((1/4)-z) + 507003925884300*(z-0)^3) + (x-(541/1248))^2*(1293463760928768*((1/4)-z)^3 + 2413705738549248*(z-0)*((1/4)-z)^2 + 1375264540281996*(z-0)^2*((1/4)-z) + 250205431374639*(z-0)^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:919232512*P 117 88 x (49/64) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_59 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(541/1248)≤ x)(_h₂:x≤(3347/7488))(_h₃:(1/4)≤ z)(_h₄:z≤(3/8)), 0≤ P 117 88 x (49/64) z:=by
  intro P
  have result (x z:ℝ)(h₁:(541/1248)≤ x)(h₂:x≤(3347/7488))(h₃:(1/4)≤ z)(h₄:z≤(3/8)) : 0≤ P 117 88 x (49/64) z := by
    have x₁:0≤ x-(541/1248):=sub_nonneg.mpr h₁
    have x₂:0≤(3347/7488)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(1/4):=sub_nonneg.mpr h₃
    have z₂:0≤(3/8)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((3347/7488)-x)^2*(2062178270691552*((3/8)-z)^3 + 3700826106125616*(z-(1/4))*((3/8)-z)^2 + 2033536043516328*(z-(1/4))^2*((3/8)-z) + 389833229147076*(z-(1/4))^3) + (x-(541/1248))*((3347/7488)-x)*(4056031407074400*((3/8)-z)^3 + 7181283638556144*(z-(1/4))*((3/8)-z)^2 + 3841176467326536*(z-(1/4))^2*((3/8)-z) + 706054991257044*(z-(1/4))^3) + (x-(541/1248))^2*(2001643450997112*((3/8)-z)^3 + 3506337368359020*(z-(1/4))*((3/8)-z)^2 + 1835330287945050*(z-(1/4))^2*((3/8)-z) + 325819239296265*(z-(1/4))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:919232512*P 117 88 x (49/64) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_60 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(541/1248)≤ x)(_h₂:x≤(3347/7488))(_h₃:(3/8)≤ z)(_h₄:z≤(1/2)), 0≤ P 117 88 x (49/64) z:=by
  intro P
  have result (x z:ℝ)(h₁:(541/1248)≤ x)(h₂:x≤(3347/7488))(h₃:(3/8)≤ z)(h₄:z≤(1/2)) : 0≤ P 117 88 x (49/64) z := by
    have x₁:0≤ x-(541/1248):=sub_nonneg.mpr h₁
    have x₂:0≤(3347/7488)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(3/8):=sub_nonneg.mpr h₃
    have z₂:0≤(1/2)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((3347/7488)-x)^2*(389833229147076*((1/2)-z)^3 + 305463331366128*(z-(3/8))*((1/2)-z)^2 + 244680681825216*(z-(3/8))^2*((1/2)-z) + 323995600670976*(z-(3/8))^3) + (x-(541/1248))*((3347/7488)-x)*(706054991257044*((1/2)-z)^3 + 395153480215728*(z-(3/8))*((1/2)-z)^2 + 289237664334528*(z-(3/8))^2*((1/2)-z) + 590269930788096*(z-(3/8))^3) + (x-(541/1248))^2*(325819239296265*((1/2)-z)^3 + 119585147832540*(z-(3/8))*((1/2)-z)^2 + 74847088134000*(z-(3/8))^2*((1/2)-z) + 276264048310848*(z-(3/8))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:919232512*P 117 88 x (49/64) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_61 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(541/1248)≤ x)(_h₂:x≤(3347/7488))(_h₃:(1/2)≤ z)(_h₄:z≤1), 0≤ P 117 88 x (49/64) z:=by
  intro P
  have result (x z:ℝ)(h₁:(541/1248)≤ x)(h₂:x≤(3347/7488))(h₃:(1/2)≤ z)(h₄:z≤1) : 0≤ P 117 88 x (49/64) z := by
    have x₁:0≤ x-(541/1248):=sub_nonneg.mpr h₁
    have x₂:0≤(3347/7488)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(1/2):=sub_nonneg.mpr h₃
    have z₂:0≤1-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((3347/7488)-x)^2*(5062431260484*(1-z)^3 + 60643926293184*(z-(1/2))*(1-z)^2 + 303122751237072*(z-(1/2))^2*(1-z) + 242486277269184*(z-(1/2))^3) + (x-(541/1248))*((3347/7488)-x)*(9222967668564*(1-z)^3 + 120267161007552*(z-(1/2))*(1-z)^2 + 609737404987152*(z-(1/2))^2*(1-z) + 488823967060416*(z-(1/2))^3) + (x-(541/1248))^2*(4316625754857*(1-z)^3 + 60071443314480*(z-(1/2))*(1-z)^2 + 306863788488660*(z-(1/2))^2*(1-z) + 246291839642160*(z-(1/2))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:919232512*P 117 88 x (49/64) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_62 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(3347/7488)≤ x)(_h₂:x≤(431/936))(_h₃:0≤ z)(_h₄:z≤(1/4)), 0≤ P 117 88 x (49/64) z:=by
  intro P
  have result (x z:ℝ)(h₁:(3347/7488)≤ x)(h₂:x≤(431/936))(h₃:0≤ z)(h₄:z≤(1/4)) : 0≤ P 117 88 x (49/64) z := by
    have x₁:0≤ x-(3347/7488):=sub_nonneg.mpr h₁
    have x₂:0≤(431/936)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-0:=sub_nonneg.mpr h₃
    have z₂:0≤(1/4)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((431/936)-x)^2*(1293463760928768*((1/4)-z)^3 + 2413705738549248*(z-0)*((1/4)-z)^2 + 1375264540281996*(z-0)^2*((1/4)-z) + 250205431374639*(z-0)^3) + (x-(3347/7488))*((431/936)-x)*(2586927521857536*((1/4)-z)^3 + 4817054179491840*(z-0)*((1/4)-z)^2 + 2733343737808320*(z-0)^2*((1/4)-z) + 493817799614256*(z-0)^3) + (x-(3347/7488))^2*(1293463760928768*((1/4)-z)^3 + 2404665930940416*(z-0)*((1/4)-z)^2 + 1360373342485248*(z-0)^2*((1/4)-z) + 244586157566400*(z-0)^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:919232512*P 117 88 x (49/64) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_63 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(3347/7488)≤ x)(_h₂:x≤(431/936))(_h₃:(1/4)≤ z)(_h₄:z≤(3/8)), 0≤ P 117 88 x (49/64) z:=by
  intro P
  have result (x z:ℝ)(h₁:(3347/7488)≤ x)(h₂:x≤(431/936))(h₃:(1/4)≤ z)(h₄:z≤(3/8)) : 0≤ P 117 88 x (49/64) z := by
    have x₁:0≤ x-(3347/7488):=sub_nonneg.mpr h₁
    have x₂:0≤(431/936)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(1/4):=sub_nonneg.mpr h₃
    have z₂:0≤(3/8)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((431/936)-x)^2*(2001643450997112*((3/8)-z)^3 + 3506337368359020*(z-(1/4))*((3/8)-z)^2 + 1835330287945050*(z-(1/4))^2*((3/8)-z) + 325819239296265*(z-(1/4))^3) + (x-(3347/7488))*((431/936)-x)*(3950542396914048*((3/8)-z)^3 + 6844065834879936*(z-(1/4))*((3/8)-z)^2 + 3500144684453664*(z-(1/4))^2*((3/8)-z) + 597221965928016*(z-(1/4))^3) + (x-(3347/7488))^2*(1956689260531200*((3/8)-z)^3 + 3363608302449408*(z-(1/4))*((3/8)-z)^2 + 1692504260643456*(z-(1/4))^2*((3/8)-z) + 281000203818048*(z-(1/4))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:919232512*P 117 88 x (49/64) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_64 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(3347/7488)≤ x)(_h₂:x≤(431/936))(_h₃:(3/8)≤ z)(_h₄:z≤(7/16)), 0≤ P 117 88 x (49/64) z:=by
  intro P
  have result (x z:ℝ)(h₁:(3347/7488)≤ x)(h₂:x≤(431/936))(h₃:(3/8)≤ z)(h₄:z≤(7/16)) : 0≤ P 117 88 x (49/64) z := by
    have x₁:0≤ x-(3347/7488):=sub_nonneg.mpr h₁
    have x₂:0≤(431/936)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(3/8):=sub_nonneg.mpr h₃
    have z₂:0≤(7/16)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((431/936)-x)^2*(2606553914370120*((7/16)-z)^3 + 4388171462885340*(z-(3/8))*((7/16)-z)^2 + 2582950203375750*(z-(3/8))^2*((7/16)-z) + 796515523573653*(z-(3/8))^3) + (x-(3347/7488))*((431/936)-x)*(4777775727424128*((7/16)-z)^3 + 7499412035593920*(z-(3/8))*((7/16)-z)^2 + 3936381616428768*(z-(3/8))^2*((7/16)-z) + 1205346027699216*(z-(3/8))^3) + (x-(3347/7488))^2*(2248001630544384*((7/16)-z)^3 + 3345990294875904*(z-(3/8))*((7/16)-z)^2 + 1591176483351936*(z-(3/8))^2*((7/16)-z) + 488602804113216*(z-(3/8))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:919232512*P 117 88 x (49/64) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_65 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(3347/7488)≤ x)(_h₂:x≤(431/936))(_h₃:(7/16)≤ z)(_h₄:z≤(1/2)), 0≤ P 117 88 x (49/64) z:=by
  intro P
  have result (x z:ℝ)(h₁:(3347/7488)≤ x)(h₂:x≤(431/936))(h₃:(7/16)≤ z)(h₄:z≤(1/2)) : 0≤ P 117 88 x (49/64) z := by
    have x₁:0≤ x-(3347/7488):=sub_nonneg.mpr h₁
    have x₂:0≤(431/936)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(7/16):=sub_nonneg.mpr h₃
    have z₂:0≤(1/2)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((431/936)-x)^2*(796515523573653*((1/2)-z)^3 + 2196142938066168*(z-(7/16))*((1/2)-z)^2 + 3614556932266176*(z-(7/16))^2*((1/2)-z) + 2210112386486784*(z-(7/16))^3) + (x-(3347/7488))*((431/936)-x)*(1205346027699216*((1/2)-z)^3 + 3295694549766528*(z-(7/16))*((1/2)-z)^2 + 6218037902269440*(z-(7/16))^2*((1/2)-z) + 4118290099642368*(z-(7/16))^3) + (x-(3347/7488))^2*(488602804113216*((1/2)-z)^3 + 1340440341327360*(z-(7/16))*((1/2)-z)^2 + 2844518010826752*(z-(7/16))^2*((1/2)-z) + 1988095458705408*(z-(7/16))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:919232512*P 117 88 x (49/64) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_66 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(3347/7488)≤ x)(_h₂:x≤(431/936))(_h₃:(1/2)≤ z)(_h₄:z≤1), 0≤ P 117 88 x (49/64) z:=by
  intro P
  have result (x z:ℝ)(h₁:(3347/7488)≤ x)(h₂:x≤(431/936))(h₃:(1/2)≤ z)(h₄:z≤1) : 0≤ P 117 88 x (49/64) z := by
    have x₁:0≤ x-(3347/7488):=sub_nonneg.mpr h₁
    have x₂:0≤(431/936)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(1/2):=sub_nonneg.mpr h₃
    have z₂:0≤1-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((431/936)-x)^2*(4316625754857*(1-z)^3 + 60071443314480*(z-(1/2))*(1-z)^2 + 306863788488660*(z-(1/2))^2*(1-z) + 246291839642160*(z-(1/2))^3) + (x-(3347/7488))*((431/936)-x)*(8043535350864*(1-z)^3 + 120018612250368*(z-(1/2))*(1-z)^2 + 617717748967488*(z-(1/2))^2*(1-z) + 496343391508224*(z-(1/2))^3) + (x-(3347/7488))^2*(3882998942784*(1-z)^3 + 60395377536000*(z-(1/2))*(1-z)^2 + 311103095217408*(z-(1/2))^2*(1-z) + 250005701716992*(z-(1/2))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:919232512*P 117 88 x (49/64) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_67 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(133/234)≤ x)(_h₂:x≤1)(_h₃:0≤ z)(_h₄:z≤1), 0≤ P 117 88 x (1/2) z:=by
  intro P
  have result (x z:ℝ)(h₁:(133/234)≤ x)(h₂:x≤1)(h₃:0≤ z)(h₄:z≤1) : 0≤ P 117 88 x (1/2) z := by
    have x₁:0≤ x-(133/234):=sub_nonneg.mpr h₁
    have x₂:0≤1-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-0:=sub_nonneg.mpr h₃
    have z₂:0≤1-z:=sub_nonneg.mpr h₄
    let E:ℝ:=(1-x)^2*(19274112*(1-z)^3 + 7943364*(z-0)*(1-z)^2 + 26023959*(z-0)^2*(1-z) + 36161190*(z-0)^3) + (x-(133/234))*(1-x)*(38548224*(1-z)^3 + 32525064*(z-0)*(1-z)^2 + 71073288*(z-0)^2*(1-z) + 77096448*(z-0)^3) + (x-(133/234))^2*(19274112*(1-z)^3 + 77096448*(z-0)*(1-z)^2 + 96370560*(z-0)^2*(1-z) + 38548224*(z-0)^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:897688*P 117 88 x (1/2) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_68 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(133/234)≤ x)(_h₂:x≤(367/468))(_h₃:0≤ z)(_h₄:z≤(1/4)), 0≤ P 117 88 x (3/4) z:=by
  intro P
  have result (x z:ℝ)(h₁:(133/234)≤ x)(h₂:x≤(367/468))(h₃:0≤ z)(h₄:z≤(1/4)) : 0≤ P 117 88 x (3/4) z := by
    have x₁:0≤ x-(133/234):=sub_nonneg.mpr h₁
    have x₂:0≤(367/468)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-0:=sub_nonneg.mpr h₃
    have z₂:0≤(1/4)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((367/468)-x)^2*(19736690688*((1/4)-z)^3 + 37589460480*(z-0)*((1/4)-z)^2 + 22435678512*(z-0)^2*((1/4)-z) + 4539942108*(z-0)^3) + (x-(133/234))*((367/468)-x)*(39473381376*((1/4)-z)^3 + 78373481472*(z-0)*((1/4)-z)^2 + 50633704368*(z-0)^2*((1/4)-z) + 11690637660*(z-0)^3) + (x-(133/234))^2*(19736690688*((1/4)-z)^3 + 45825436800*(z-0)*((1/4)-z)^2 + 36977536908*(z-0)^2*((1/4)-z) + 10878049143*(z-0)^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:3590752*P 117 88 x (3/4) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_69 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(133/234)≤ x)(_h₂:x≤(367/468))(_h₃:(1/4)≤ z)(_h₄:z≤(1/2)), 0≤ P 117 88 x (3/4) z:=by
  intro P
  have result (x z:ℝ)(h₁:(133/234)≤ x)(h₂:x≤(367/468))(h₃:(1/4)≤ z)(h₄:z≤(1/2)) : 0≤ P 117 88 x (3/4) z := by
    have x₁:0≤ x-(133/234):=sub_nonneg.mpr h₁
    have x₂:0≤(367/468)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(1/4):=sub_nonneg.mpr h₃
    have z₂:0≤(1/2)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((367/468)-x)^2*(4539942108*((1/2)-z)^3 + 4803974136*(z-(1/4))*((1/2)-z)^2 + 2326051728*(z-(1/4))^2*((1/2)-z) + 2019053088*(z-(1/4))^3) + (x-(133/234))*((367/468)-x)*(11690637660*((1/2)-z)^3 + 19510121592*(z-(1/4))*((1/2)-z)^2 + 16126315920*(z-(1/4))^2*((1/2)-z) + 8263865376*(z-(1/4))^3) + (x-(133/234))^2*(10878049143*((1/2)-z)^3 + 28290757950*(z-(1/4))*((1/2)-z)^2 + 28451878884*(z-(1/4))^2*((1/2)-z) + 11028428424*(z-(1/4))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:3590752*P 117 88 x (3/4) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box117_70 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(133/234)≤ x)(_h₂:x≤(367/468))(_h₃:(1/2)≤ z)(_h₄:z≤1), 0≤ P 117 88 x (3/4) z:=by
  intro P
  have result (x z:ℝ)(h₁:(133/234)≤ x)(h₂:x≤(367/468))(h₃:(1/2)≤ z)(h₄:z≤1) : 0≤ P 117 88 x (3/4) z := by
    have x₁:0≤ x-(133/234):=sub_nonneg.mpr h₁
    have x₂:0≤(367/468)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(1/2):=sub_nonneg.mpr h₃
    have z₂:0≤1-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((367/468)-x)^2*(252381636*(1-z)^3 + 1689921792*(z-(1/2))*(1-z)^2 + 5727213648*(z-(1/2))^2*(1-z) + 4246706880*(z-(1/2))^3) + (x-(133/234))*((367/468)-x)*(1032983172*(1-z)^3 + 5265269568*(z-(1/2))*(1-z)^2 + 13456132560*(z-(1/2))^2*(1-z) + 9180879552*(z-(1/2))^3) + (x-(133/234))^2*(1378553553*(1-z)^3 + 5294012256*(z-(1/2))*(1-z)^2 + 8688506580*(z-(1/2))^2*(1-z) + 4762306224*(z-(1/2))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:3590752*P 117 88 x (3/4) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem either117 :
  let plan (R x y z:ℝ):ℝ:=(1/R)*y^2*(1-x)^2*z^2 + x*(1-x)*y*z*(1-z)/(4*(1+z))
  ∀ (x y z:ℝ)(_hlo:(16/117)≤ x)(_x1:x≤1)(_y0:0≤ y)(_y1:y≤1)(_z0:0≤ z)(_z1:z≤1), plan 88 x 1 y ≤ 1/117 ∨ plan 88 x y z ≤ 1/117:=by
  intro plan
  have result (x y z:ℝ)(hlo:(16/117)≤ x)(x1:x≤1)(y0:0≤ y)(y1:y≤1)(z0:0≤ z)(z1:z≤1) : plan 88 x 1 y ≤ 1/117 ∨ plan 88 x y z ≤ 1/117 := by
    have x0:0≤ x:=by linarith
    by_cases h0_x: x≤(133/234)
    ·
      by_cases h1_y: y≤(1/2)
      ·
        apply Or.inr
        by_cases h0_z: z≤(1/2)
        ·
          exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(1/2)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_20 x z (by linarith) (by linarith) (by linarith) (by linarith)))
        ·
          exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(1/2)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_21 x z (by linarith) (by linarith) (by linarith) (by linarith)))
      ·
        by_cases h2_x: x≤(55/156)
        ·
          by_cases h3_y: y≤(3/4)
          ·
            apply Or.inr
            by_cases h0_z: z≤(1/2)
            ·
              exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(3/4)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_22 x z (by linarith) (by linarith) (by linarith) (by linarith)))
            ·
              exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(3/4)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_23 x z (by linarith) (by linarith) (by linarith) (by linarith)))
          ·
            by_cases h4_x: x≤(229/936)
            ·
              by_cases h5_y: y≤(7/8)
              ·
                apply Or.inr
                by_cases h0_z: z≤(1/2)
                ·
                  exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(7/8)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_24 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                ·
                  exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(7/8)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_25 x z (by linarith) (by linarith) (by linarith) (by linarith)))
              ·
                exact Or.inl (succeeds (by norm_num) (by norm_num) y0 (box117_1 x y (by linarith) (by linarith) (by linarith) (by linarith)))
            ·
              by_cases h5_y: y≤(7/8)
              ·
                by_cases h6_x: x≤(43/144)
                ·
                  by_cases h7_y: y≤(13/16)
                  ·
                    apply Or.inr
                    by_cases h0_z: z≤(1/2)
                    ·
                      exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(13/16)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_26 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                    ·
                      exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(13/16)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_27 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                  ·
                    exact Or.inl (succeeds (by norm_num) (by norm_num) y0 (box117_2 x y (by linarith) (by linarith) (by linarith) (by linarith)))
                ·
                  by_cases h7_y: y≤(13/16)
                  ·
                    by_cases h8_x: x≤(1219/3744)
                    ·
                      apply Or.inr
                      by_cases h0_z: z≤(1/2)
                      ·
                        by_cases h1_z: z≤(1/4)
                        ·
                          exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(13/16)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_28 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                        ·
                          exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(13/16)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_29 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                      ·
                        exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(13/16)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_30 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                    ·
                      by_cases h9_y: y≤(25/32)
                      ·
                        apply Or.inr
                        by_cases h0_z: z≤(1/2)
                        ·
                          exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(25/32)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_31 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                        ·
                          exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(25/32)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_32 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                      ·
                        exact Or.inl (succeeds (by norm_num) (by norm_num) y0 (box117_3 x y (by linarith) (by linarith) (by linarith) (by linarith)))
                  ·
                    exact Or.inl (succeeds (by norm_num) (by norm_num) y0 (box117_4 x y (by linarith) (by linarith) (by linarith) (by linarith)))
              ·
                exact Or.inl (succeeds (by norm_num) (by norm_num) y0 (box117_5 x y (by linarith) (by linarith) (by linarith) (by linarith)))
        ·
          by_cases h3_x: x≤(431/936)
          ·
            by_cases h4_y: y≤(3/4)
            ·
              apply Or.inr
              by_cases h0_z: z≤(1/2)
              ·
                by_cases h1_z: z≤(1/4)
                ·
                  exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(3/4)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_33 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                ·
                  exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(3/4)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_34 x z (by linarith) (by linarith) (by linarith) (by linarith)))
              ·
                exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(3/4)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_35 x z (by linarith) (by linarith) (by linarith) (by linarith)))
            ·
              by_cases h5_y: y≤(7/8)
              ·
                by_cases h6_x: x≤(761/1872)
                ·
                  by_cases h7_y: y≤(13/16)
                  ·
                    by_cases h8_x: x≤(1421/3744)
                    ·
                      by_cases h9_y: y≤(25/32)
                      ·
                        apply Or.inr
                        by_cases h0_z: z≤(1/2)
                        ·
                          by_cases h1_z: z≤(1/4)
                          ·
                            exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(25/32)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_40 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                          ·
                            by_cases h2_z: z≤(3/8)
                            ·
                              exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(25/32)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_41 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                            ·
                              exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(25/32)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_42 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                        ·
                          exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(25/32)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_43 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                      ·
                        exact Or.inl (succeeds (by norm_num) (by norm_num) y0 (box117_6 x y (by linarith) (by linarith) (by linarith) (by linarith)))
                    ·
                      by_cases h9_y: y≤(25/32)
                      ·
                        apply Or.inr
                        by_cases h0_z: z≤(1/2)
                        ·
                          by_cases h1_z: z≤(1/4)
                          ·
                            exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(25/32)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_44 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                          ·
                            by_cases h2_z: z≤(3/8)
                            ·
                              exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(25/32)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_45 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                            ·
                              by_cases h3_z: z≤(7/16)
                              ·
                                exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(25/32)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_46 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                              ·
                                by_cases h4_z: z≤(15/32)
                                ·
                                  exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(25/32)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_47 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                                ·
                                  exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(25/32)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_48 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                        ·
                          exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(25/32)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_49 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                      ·
                        exact Or.inl (succeeds (by norm_num) (by norm_num) y0 (box117_7 x y (by linarith) (by linarith) (by linarith) (by linarith)))
                  ·
                    exact Or.inl (succeeds (by norm_num) (by norm_num) y0 (box117_8 x y (by linarith) (by linarith) (by linarith) (by linarith)))
                ·
                  by_cases h7_y: y≤(13/16)
                  ·
                    by_cases h8_x: x≤(541/1248)
                    ·
                      by_cases h9_y: y≤(25/32)
                      ·
                        by_cases h10_x: x≤(3145/7488)
                        ·
                          by_cases h11_y: y≤(49/64)
                          ·
                            apply Or.inr
                            by_cases h0_z: z≤(1/2)
                            ·
                              by_cases h1_z: z≤(1/4)
                              ·
                                exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(49/64)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_50 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                              ·
                                by_cases h2_z: z≤(3/8)
                                ·
                                  exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(49/64)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_51 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                                ·
                                  exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(49/64)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_52 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                            ·
                              exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(49/64)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_53 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                          ·
                            exact Or.inl (succeeds (by norm_num) (by norm_num) y0 (box117_9 x y (by linarith) (by linarith) (by linarith) (by linarith)))
                        ·
                          by_cases h11_y: y≤(49/64)
                          ·
                            apply Or.inr
                            by_cases h0_z: z≤(1/2)
                            ·
                              by_cases h1_z: z≤(1/4)
                              ·
                                exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(49/64)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_54 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                              ·
                                by_cases h2_z: z≤(3/8)
                                ·
                                  exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(49/64)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_55 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                                ·
                                  exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(49/64)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_56 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                            ·
                              exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(49/64)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_57 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                          ·
                            exact Or.inl (succeeds (by norm_num) (by norm_num) y0 (box117_10 x y (by linarith) (by linarith) (by linarith) (by linarith)))
                      ·
                        exact Or.inl (succeeds (by norm_num) (by norm_num) y0 (box117_11 x y (by linarith) (by linarith) (by linarith) (by linarith)))
                    ·
                      by_cases h9_y: y≤(25/32)
                      ·
                        by_cases h10_x: x≤(3347/7488)
                        ·
                          by_cases h11_y: y≤(49/64)
                          ·
                            apply Or.inr
                            by_cases h0_z: z≤(1/2)
                            ·
                              by_cases h1_z: z≤(1/4)
                              ·
                                exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(49/64)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_58 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                              ·
                                by_cases h2_z: z≤(3/8)
                                ·
                                  exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(49/64)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_59 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                                ·
                                  exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(49/64)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_60 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                            ·
                              exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(49/64)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_61 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                          ·
                            exact Or.inl (succeeds (by norm_num) (by norm_num) y0 (box117_12 x y (by linarith) (by linarith) (by linarith) (by linarith)))
                        ·
                          by_cases h11_y: y≤(49/64)
                          ·
                            apply Or.inr
                            by_cases h0_z: z≤(1/2)
                            ·
                              by_cases h1_z: z≤(1/4)
                              ·
                                exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(49/64)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_62 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                              ·
                                by_cases h2_z: z≤(3/8)
                                ·
                                  exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(49/64)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_63 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                                ·
                                  by_cases h3_z: z≤(7/16)
                                  ·
                                    exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(49/64)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_64 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                                  ·
                                    exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(49/64)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_65 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                            ·
                              exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(49/64)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_66 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                          ·
                            exact Or.inl (succeeds (by norm_num) (by norm_num) y0 (box117_13 x y (by linarith) (by linarith) (by linarith) (by linarith)))
                      ·
                        exact Or.inl (succeeds (by norm_num) (by norm_num) y0 (box117_14 x y (by linarith) (by linarith) (by linarith) (by linarith)))
                  ·
                    exact Or.inl (succeeds (by norm_num) (by norm_num) y0 (box117_15 x y (by linarith) (by linarith) (by linarith) (by linarith)))
              ·
                exact Or.inl (succeeds (by norm_num) (by norm_num) y0 (box117_16 x y (by linarith) (by linarith) (by linarith) (by linarith)))
          ·
            by_cases h4_y: y≤(3/4)
            ·
              apply Or.inr
              by_cases h0_z: z≤(1/2)
              ·
                by_cases h1_z: z≤(1/4)
                ·
                  exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(3/4)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_36 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                ·
                  by_cases h2_z: z≤(3/8)
                  ·
                    exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(3/4)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_37 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                  ·
                    exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(3/4)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_38 x z (by linarith) (by linarith) (by linarith) (by linarith)))
              ·
                exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(3/4)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_39 x z (by linarith) (by linarith) (by linarith) (by linarith)))
            ·
              exact Or.inl (succeeds (by norm_num) (by norm_num) y0 (box117_17 x y (by linarith) (by linarith) (by linarith) (by linarith)))
    ·
      by_cases h1_y: y≤(1/2)
      ·
        apply Or.inr
        exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(1/2)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_67 x z (by linarith) (by linarith) (by linarith) (by linarith)))
      ·
        by_cases h2_x: x≤(367/468)
        ·
          by_cases h3_y: y≤(3/4)
          ·
            apply Or.inr
            by_cases h0_z: z≤(1/2)
            ·
              by_cases h1_z: z≤(1/4)
              ·
                exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(3/4)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_68 x z (by linarith) (by linarith) (by linarith) (by linarith)))
              ·
                exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(3/4)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_69 x z (by linarith) (by linarith) (by linarith) (by linarith)))
            ·
              exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(3/4)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box117_70 x z (by linarith) (by linarith) (by linarith) (by linarith)))
          ·
            exact Or.inl (succeeds (by norm_num) (by norm_num) y0 (box117_18 x y (by linarith) (by linarith) (by linarith) (by linarith)))
        ·
          exact Or.inl (succeeds (by norm_num) (by norm_num) y0 (box117_19 x y (by linarith) (by linarith) (by linarith) (by linarith)))
  exact @result

set_option maxHeartbeats 1300000 in
theorem box122_1 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:0≤ x)(_h₂:x≤(1/4))(_h₃:(93/125)≤ z)(_h₄:z≤(109/125)), 0≤ P 122 122 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:0≤ x)(h₂:x≤(1/4))(h₃:(93/125)≤ z)(h₄:z≤(109/125)) : 0≤ P 122 122 x 1 z := by
    have x₁:0≤ x-0:=sub_nonneg.mpr h₁
    have x₂:0≤(1/4)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(93/125):=sub_nonneg.mpr h₃
    have z₂:0≤(109/125)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((1/4)-x)^2*(12166144*((109/125)-z)^3 + 32201216*(z-(93/125))*((109/125)-z)^2 + 27076608*(z-(93/125))^2*((109/125)-z) + 7008768*(z-(93/125))^3) + (x-0)*((1/4)-x)*(9182216*((109/125)-z)^3 + 29542824*(z-(93/125))*((109/125)-z)^2 + 32249912*(z-(93/125))^2*((109/125)-z) + 11840152*(z-(93/125))^3) + (x-0)^2*(1746331*((109/125)-z)^3 + 9278309*(z-(93/125))*((109/125)-z)^2 + 14316217*(z-(93/125))^2*((109/125)-z) + 6765807*(z-(93/125))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:512*P 122 122 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box122_2 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(1/4)≤ x)(_h₂:x≤(3/8))(_h₃:(93/125)≤ z)(_h₄:z≤(101/125)), 0≤ P 122 122 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:(1/4)≤ x)(h₂:x≤(3/8))(h₃:(93/125)≤ z)(h₄:z≤(101/125)) : 0≤ P 122 122 x 1 z := by
    have x₁:0≤ x-(1/4):=sub_nonneg.mpr h₁
    have x₂:0≤(3/8)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(93/125):=sub_nonneg.mpr h₃
    have z₂:0≤(101/125)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((3/8)-x)^2*(6985324*((101/125)-z)^3 + 29034604*(z-(93/125))*((101/125)-z)^2 + 38111828*(z-(93/125))^2*((101/125)-z) + 16053332*(z-(93/125))^3) + (x-(1/4))*((3/8)-x)*(2591540*((101/125)-z)^3 + 30014340*(z-(93/125))*((101/125)-z)^2 + 54894380*(z-(93/125))^2*((101/125)-z) + 27456220*(z-(93/125))^3) + (x-(1/4))^2*(336475*((101/125)-z)^3 + 14043475*(z-(93/125))*((101/125)-z)^2 + 28584325*(z-(93/125))^2*((101/125)-z) + 14870925*(z-(93/125))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:64*P 122 122 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box122_3 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(3/8)≤ x)(_h₂:x≤(13/32))(_h₃:(93/125)≤ z)(_h₄:z≤(19/25)), 0≤ P 122 122 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:(3/8)≤ x)(h₂:x≤(13/32))(h₃:(93/125)≤ z)(h₄:z≤(19/25)) : 0≤ P 122 122 x 1 z := by
    have x₁:0≤ x-(3/8):=sub_nonneg.mpr h₁
    have x₂:0≤(13/32)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(93/125):=sub_nonneg.mpr h₃
    have z₂:0≤(19/25)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((13/32)-x)^2*(10767200*((19/25)-z)^3 + 136574000*(z-(93/125))*((19/25)-z)^2 + 243860000*(z-(93/125))^2*((19/25)-z) + 118050000*(z-(93/125))^3) + (x-(3/8))*((13/32)-x)*(6185680*((19/25)-z)^3 + 234758600*(z-(93/125))*((19/25)-z)^2 + 457174000*(z-(93/125))^2*((19/25)-z) + 228595000*(z-(93/125))^3) + (x-(3/8))^2*(4878998*((19/25)-z)^3 + 126002635*(z-(93/125))*((19/25)-z)^2 + 240551650*(z-(93/125))^2*((19/25)-z) + 119425125*(z-(93/125))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:2*P 122 122 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box122_4 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(13/32)≤ x)(_h₂:x≤(7/16))(_h₃:(93/125)≤ z)(_h₄:z≤(19/25)), 0≤ P 122 122 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:(13/32)≤ x)(h₂:x≤(7/16))(h₃:(93/125)≤ z)(h₄:z≤(19/25)) : 0≤ P 122 122 x 1 z := by
    have x₁:0≤ x-(13/32):=sub_nonneg.mpr h₁
    have x₂:0≤(7/16)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(93/125):=sub_nonneg.mpr h₃
    have z₂:0≤(19/25)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((7/16)-x)^2*(4878998*((19/25)-z)^3 + 126002635*(z-(93/125))*((19/25)-z)^2 + 240551650*(z-(93/125))^2*((19/25)-z) + 119425125*(z-(93/125))^3) + (x-(13/32))*((7/16)-x)*(13330312*((19/25)-z)^3 + 269251940*(z-(93/125))*((19/25)-z)^2 + 505032600*(z-(93/125))^2*((19/25)-z) + 249105500*(z-(93/125))^3) + (x-(13/32))^2*(17911832*((19/25)-z)^3 + 171067340*(z-(93/125))*((19/25)-z)^2 + 291718600*(z-(93/125))^2*((19/25)-z) + 138560500*(z-(93/125))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:2*P 122 122 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box122_5 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(3/8)≤ x)(_h₂:x≤(7/16))(_h₃:(19/25)≤ z)(_h₄:z≤(97/125)), 0≤ P 122 122 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:(3/8)≤ x)(h₂:x≤(7/16))(h₃:(19/25)≤ z)(h₄:z≤(97/125)) : 0≤ P 122 122 x 1 z := by
    have x₁:0≤ x-(3/8):=sub_nonneg.mpr h₁
    have x₂:0≤(7/16)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(19/25):=sub_nonneg.mpr h₃
    have z₂:0≤(97/125)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((7/16)-x)^2*(29512500*((97/125)-z)^3 + 116110000*(z-(19/25))*((97/125)-z)^2 + 144433500*(z-(19/25))^2*((97/125)-z) + 57835200*(z-(19/25))^3) + (x-(3/8))*((7/16)-x)*(55272500*((97/125)-z)^3 + 224978000*(z-(19/25))*((97/125)-z)^2 + 285734300*(z-(19/25))^2*((97/125)-z) + 116027360*(z-(19/25))^3) + (x-(3/8))^2*(34640125*((97/125)-z)^3 + 134911100*(z-(19/25))*((97/125)-z)^2 + 166729735*(z-(19/25))^2*((97/125)-z) + 66458112*(z-(19/25))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:2*P 122 122 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box122_6 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(7/16)≤ x)(_h₂:x≤(1/2))(_h₃:(93/125)≤ z)(_h₄:z≤(97/125)), 0≤ P 122 122 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:(7/16)≤ x)(h₂:x≤(1/2))(h₃:(93/125)≤ z)(h₄:z≤(97/125)) : 0≤ P 122 122 x 1 z := by
    have x₁:0≤ x-(7/16):=sub_nonneg.mpr h₁
    have x₂:0≤(1/2)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(93/125):=sub_nonneg.mpr h₃
    have z₂:0≤(97/125)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((1/2)-x)^2*(2238979*((97/125)-z)^3 + 36049898*(z-(93/125))*((97/125)-z)^2 + 67042567*(z-(93/125))^2*((97/125)-z) + 33229056*(z-(93/125))^3) + (x-(7/16))*((1/2)-x)*(10101296*((97/125)-z)^3 + 91671152*(z-(93/125))*((97/125)-z)^2 + 156477008*(z-(93/125))^2*((97/125)-z) + 74902544*(z-(93/125))^3) + (x-(7/16))^2*(12592576*((97/125)-z)^3 + 69248512*(z-(93/125))*((97/125)-z)^2 + 102464448*(z-(93/125))^2*((97/125)-z) + 45806464*(z-(93/125))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:8*P 122 122 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box122_7 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(3/8)≤ x)(_h₂:x≤(1/2))(_h₃:(97/125)≤ z)(_h₄:z≤(101/125)), 0≤ P 122 122 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:(3/8)≤ x)(h₂:x≤(1/2))(h₃:(97/125)≤ z)(h₄:z≤(101/125)) : 0≤ P 122 122 x 1 z := by
    have x₁:0≤ x-(3/8):=sub_nonneg.mpr h₁
    have x₂:0≤(1/2)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(97/125):=sub_nonneg.mpr h₃
    have z₂:0≤(101/125)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((1/2)-x)^2*(7229400*((101/125)-z)^3 + 28956225*(z-(97/125))*((101/125)-z)^2 + 36598550*(z-(97/125))^2*((101/125)-z) + 14870925*(z-(97/125))^3) + (x-(3/8))*((1/2)-x)*(14548040*((101/125)-z)^3 + 60281960*(z-(97/125))*((101/125)-z)^2 + 77762680*(z-(97/125))^2*((101/125)-z) + 32027480*(z-(97/125))^3) + (x-(3/8))^2*(11451616*((101/125)-z)^3 + 43093584*(z-(97/125))*((101/125)-z)^2 + 52267072*(z-(97/125))^2*((101/125)-z) + 20624592*(z-(97/125))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:8*P 122 122 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box122_8 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(1/4)≤ x)(_h₂:x≤(1/2))(_h₃:(101/125)≤ z)(_h₄:z≤(109/125)), 0≤ P 122 122 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:(1/4)≤ x)(h₂:x≤(1/2))(h₃:(101/125)≤ z)(h₄:z≤(109/125)) : 0≤ P 122 122 x 1 z := by
    have x₁:0≤ x-(1/4):=sub_nonneg.mpr h₁
    have x₂:0≤(1/2)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(101/125):=sub_nonneg.mpr h₃
    have z₂:0≤(109/125)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((1/2)-x)^2*(4013333*((109/125)-z)^3 + 14552041*(z-(101/125))*((109/125)-z)^2 + 17306819*(z-(101/125))^2*((109/125)-z) + 6765807*(z-(101/125))^3) + (x-(1/4))*((1/2)-x)*(5701444*((109/125)-z)^3 + 25817388*(z-(101/125))*((109/125)-z)^2 + 35342092*(z-(101/125))^2*((109/125)-z) + 15223076*(z-(101/125))^3) + (x-(1/4))^2*(5156148*((109/125)-z)^3 + 20271796*(z-(101/125))*((109/125)-z)^2 + 25508364*(z-(101/125))^2*((109/125)-z) + 10391692*(z-(101/125))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:64*P 122 122 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box122_9 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:0≤ x)(_h₂:x≤(1/2))(_h₃:(109/125)≤ z)(_h₄:z≤1), 0≤ P 122 122 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:0≤ x)(h₂:x≤(1/2))(h₃:(109/125)≤ z)(h₄:z≤1) : 0≤ P 122 122 x 1 z := by
    have x₁:0≤ x-0:=sub_nonneg.mpr h₁
    have x₂:0≤(1/2)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(109/125):=sub_nonneg.mpr h₃
    have z₂:0≤1-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((1/2)-x)^2*(1752192*(1-z)^3 + 3744000*(z-(109/125))*(1-z)^2 + 2000000*(z-(109/125))^2*(1-z)) + (x-0)*((1/2)-x)*(2415692*(1-z)^3 + 11907500*(z-(109/125))*(1-z)^2 + 17312500*(z-(109/125))^2*(1-z) + 7812500*(z-(109/125))^3) + (x-0)^2*(2597923*(1-z)^3 + 10627125*(z-(109/125))*(1-z)^2 + 13890625*(z-(109/125))^2*(1-z) + 5859375*(z-(109/125))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:512*P 122 122 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box122_10 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(1/2)≤ x)(_h₂:x≤1)(_h₃:(93/125)≤ z)(_h₄:z≤1), 0≤ P 122 122 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:(1/2)≤ x)(h₂:x≤1)(h₃:(93/125)≤ z)(h₄:z≤1) : 0≤ P 122 122 x 1 z := by
    have x₁:0≤ x-(1/2):=sub_nonneg.mpr h₁
    have x₂:0≤1-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(93/125):=sub_nonneg.mpr h₃
    have z₂:0≤1-z:=sub_nonneg.mpr h₄
    let E:ℝ:=(1-x)^2*(196759*(1-z)^3 + 4524125*(z-(93/125))*(1-z)^2 + 10203125*(z-(93/125))^2*(1-z) + 5859375*(z-(93/125))^3) + (x-(1/2))*(1-x)*(2279000*(1-z)^3 + 16279000*(z-(93/125))*(1-z)^2 + 29625000*(z-(93/125))^2*(1-z) + 15625000*(z-(93/125))^3) + (x-(1/2))^2*(6812500*(1-z)^3 + 21437500*(z-(93/125))*(1-z)^2 + 22437500*(z-(93/125))^2*(1-z) + 7812500*(z-(93/125))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:4096*P 122 122 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box122_11 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:0≤ x)(_h₂:x≤(1/4))(_h₃:0≤ z)(_h₄:z≤(1/2)), 0≤ P 122 122 x (93/125) z:=by
  intro P
  have result (x z:ℝ)(h₁:0≤ x)(h₂:x≤(1/4))(h₃:0≤ z)(h₄:z≤(1/2)) : 0≤ P 122 122 x (93/125) z := by
    have x₁:0≤ x-0:=sub_nonneg.mpr h₁
    have x₂:0≤(1/4)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-0:=sub_nonneg.mpr h₃
    have z₂:0≤(1/2)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((1/4)-x)^2*(8000000*((1/2)-z)^3 + 28000000*(z-0)*((1/2)-z)^2 + 30892928*(z-0)^2*((1/2)-z) + 10339392*(z-0)^3) + (x-0)*((1/4)-x)*(16000000*((1/2)-z)^3 + 33308000*(z-0)*((1/2)-z)^2 + 28301392*(z-0)^2*((1/2)-z) + 10163088*(z-0)^3) + (x-0)^2*(8000000*((1/2)-z)^3 + 10981000*(z-0)*((1/2)-z)^2 + 5848772*(z-0)^2*((1/2)-z) + 2556408*(z-0)^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:15625*P 122 122 x (93/125) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box122_12 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(1/4)≤ x)(_h₂:x≤(1/2))(_h₃:0≤ z)(_h₄:z≤(1/4)), 0≤ P 122 122 x (93/125) z:=by
  intro P
  have result (x z:ℝ)(h₁:(1/4)≤ x)(h₂:x≤(1/2))(h₃:0≤ z)(h₄:z≤(1/4)) : 0≤ P 122 122 x (93/125) z := by
    have x₁:0≤ x-(1/4):=sub_nonneg.mpr h₁
    have x₂:0≤(1/2)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-0:=sub_nonneg.mpr h₃
    have z₂:0≤(1/4)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((1/2)-x)^2*(64000000*((1/4)-z)^3 + 139924000*(z-0)*((1/4)-z)^2 + 103621544*(z-0)^2*((1/4)-z) + 27386180*(z-0)^3) + (x-(1/4))*((1/2)-x)*(128000000*((1/4)-z)^3 + 234464000*(z-0)*((1/4)-z)^2 + 128651392*(z-0)^2*((1/4)-z) + 21772240*(z-0)^3) + (x-(1/4))^2*(64000000*((1/4)-z)^3 + 117232000*(z-0)*((1/4)-z)^2 + 64602464*(z-0)^2*((1/4)-z) + 11232080*(z-0)^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:15625*P 122 122 x (93/125) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box122_13 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(1/4)≤ x)(_h₂:x≤(3/8))(_h₃:(1/4)≤ z)(_h₄:z≤(1/2)), 0≤ P 122 122 x (93/125) z:=by
  intro P
  have result (x z:ℝ)(h₁:(1/4)≤ x)(h₂:x≤(3/8))(h₃:(1/4)≤ z)(h₄:z≤(1/2)) : 0≤ P 122 122 x (93/125) z := by
    have x₁:0≤ x-(1/4):=sub_nonneg.mpr h₁
    have x₂:0≤(3/8)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(1/4):=sub_nonneg.mpr h₃
    have z₂:0≤(1/2)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((3/8)-x)^2*(109544720*((1/2)-z)^3 + 242782144*(z-(1/4))*((1/2)-z)^2 + 216287936*(z-(1/4))^2*((1/2)-z) + 81805056*(z-(1/4))^3) + (x-(1/4))*((3/8)-x)*(153089200*((1/2)-z)^3 + 246746240*(z-(1/4))*((1/2)-z)^2 + 178538560*(z-(1/4))^2*((1/2)-z) + 82805760*(z-(1/4))^3) + (x-(1/4))^2*(60390500*((1/2)-z)^3 + 65467600*(z-(1/4))*((1/2)-z)^2 + 28804400*(z-(1/4))^2*((1/2)-z) + 22862400*(z-(1/4))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:15625*P 122 122 x (93/125) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box122_14 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(3/8)≤ x)(_h₂:x≤(1/2))(_h₃:(1/4)≤ z)(_h₄:z≤(3/8)), 0≤ P 122 122 x (93/125) z:=by
  intro P
  have result (x z:ℝ)(h₁:(3/8)≤ x)(h₂:x≤(1/2))(h₃:(1/4)≤ z)(h₄:z≤(3/8)) : 0≤ P 122 122 x (93/125) z := by
    have x₁:0≤ x-(3/8):=sub_nonneg.mpr h₁
    have x₂:0≤(1/2)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(1/4):=sub_nonneg.mpr h₃
    have z₂:0≤(3/8)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((1/2)-x)^2*(483124000*((3/8)-z)^3 + 986556400*(z-(1/4))*((3/8)-z)^2 + 681822200*(z-(1/4))^2*((3/8)-z) + 177524900*(z-(1/4))^3) + (x-(3/8))*((1/2)-x)*(707782400*((3/8)-z)^3 + 1122170240*(z-(1/4))*((3/8)-z)^2 + 464691520*(z-(1/4))^2*((3/8)-z) + 48919840*(z-(1/4))^3) + (x-(3/8))^2*(359426560*((3/8)-z)^3 + 583780096*(z-(1/4))*((3/8)-z)^2 + 263067008*(z-(1/4))^2*((3/8)-z) + 38159936*(z-(1/4))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:15625*P 122 122 x (93/125) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box122_15 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(3/8)≤ x)(_h₂:x≤(7/16))(_h₃:(3/8)≤ z)(_h₄:z≤(1/2)), 0≤ P 122 122 x (93/125) z:=by
  intro P
  have result (x z:ℝ)(h₁:(3/8)≤ x)(h₂:x≤(7/16))(h₃:(3/8)≤ z)(h₄:z≤(1/2)) : 0≤ P 122 122 x (93/125) z := by
    have x₁:0≤ x-(3/8):=sub_nonneg.mpr h₁
    have x₂:0≤(7/16)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(3/8):=sub_nonneg.mpr h₃
    have z₂:0≤(1/2)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((7/16)-x)^2*(710099600*((1/2)-z)^3 + 1533308800*(z-(3/8))*((1/2)-z)^2 + 1558265600*(z-(3/8))^2*((1/2)-z) + 731596800*(z-(3/8))^3) + (x-(3/8))*((7/16)-x)*(807939280*((1/2)-z)^3 + 1190963840*(z-(3/8))*((1/2)-z)^2 + 1259150080*(z-(3/8))^2*((1/2)-z) + 869898240*(z-(3/8))^3) + (x-(3/8))^2*(264604676*((1/2)-z)^3 + 178047328*(z-(3/8))*((1/2)-z)^2 + 229439936*(z-(3/8))^2*((1/2)-z) + 313195008*(z-(3/8))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:15625*P 122 122 x (93/125) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box122_16 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(7/16)≤ x)(_h₂:x≤(15/32))(_h₃:(3/8)≤ z)(_h₄:z≤(7/16)), 0≤ P 122 122 x (93/125) z:=by
  intro P
  have result (x z:ℝ)(h₁:(7/16)≤ x)(h₂:x≤(15/32))(h₃:(3/8)≤ z)(h₄:z≤(7/16)) : 0≤ P 122 122 x (93/125) z := by
    have x₁:0≤ x-(7/16):=sub_nonneg.mpr h₁
    have x₂:0≤(15/32)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(3/8):=sub_nonneg.mpr h₃
    have z₂:0≤(7/16)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((15/32)-x)^2*(8467349632*((7/16)-z)^3 + 15549781696*(z-(3/8))*((7/16)-z)^2 + 11034788960*(z-(3/8))^2*((7/16)-z) + 3941147792*(z-(3/8))^3) + (x-(7/16))*((15/32)-x)*(12475020416*((7/16)-z)^3 + 17731091648*(z-(3/8))*((7/16)-z)^2 + 8844784480*(z-(3/8))^2*((7/16)-z) + 3567540496*(z-(3/8))^3) + (x-(7/16))^2*(5341790752*((7/16)-z)^3 + 6264059056*(z-(3/8))*((7/16)-z)^2 + 1949265560*(z-(3/8))^2*((7/16)-z) + 1016999012*(z-(3/8))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:15625*P 122 122 x (93/125) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box122_17 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(15/32)≤ x)(_h₂:x≤(1/2))(_h₃:(3/8)≤ z)(_h₄:z≤(13/32)), 0≤ P 122 122 x (93/125) z:=by
  intro P
  have result (x z:ℝ)(h₁:(15/32)≤ x)(h₂:x≤(1/2))(h₃:(3/8)≤ z)(h₄:z≤(13/32)) : 0≤ P 122 122 x (93/125) z := by
    have x₁:0≤ x-(15/32):=sub_nonneg.mpr h₁
    have x₂:0≤(1/2)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(3/8):=sub_nonneg.mpr h₃
    have z₂:0≤(13/32)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((1/2)-x)^2*(42734326016*((13/32)-z)^3 + 89157725248*(z-(3/8))*((13/32)-z)^2 + 61005511856*(z-(3/8))^2*((13/32)-z) + 14572114380*(z-(3/8))^3) + (x-(15/32))*((1/2)-x)*(71137140736*((13/32)-z)^3 + 136006289408*(z-(3/8))*((13/32)-z)^2 + 80557989376*(z-(3/8))^2*((13/32)-z) + 15670020480*(z-(3/8))^3) + (x-(15/32))^2*(39075774464*((13/32)-z)^3 + 79189000192*(z-(3/8))*((13/32)-z)^2 + 52166733824*(z-(3/8))^2*((13/32)-z) + 12044651520*(z-(3/8))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:15625*P 122 122 x (93/125) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box122_18 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(15/32)≤ x)(_h₂:x≤(1/2))(_h₃:(13/32)≤ z)(_h₄:z≤(7/16)), 0≤ P 122 122 x (93/125) z:=by
  intro P
  have result (x z:ℝ)(h₁:(15/32)≤ x)(h₂:x≤(1/2))(h₃:(13/32)≤ z)(h₄:z≤(7/16)) : 0≤ P 122 122 x (93/125) z := by
    have x₁:0≤ x-(15/32):=sub_nonneg.mpr h₁
    have x₂:0≤(1/2)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(13/32):=sub_nonneg.mpr h₃
    have z₂:0≤(7/16)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((1/2)-x)^2*(14572114380*((7/16)-z)^3 + 26427174424*(z-(13/32))*((7/16)-z)^2 + 20001050384*(z-(13/32))^2*((7/16)-z) + 8135992096*(z-(13/32))^3) + (x-(15/32))*((1/2)-x)*(15670020480*((7/16)-z)^3 + 13462133504*(z-(13/32))*((7/16)-z)^2 + 1814577664*(z-(13/32))^2*((7/16)-z) + 4003644416*(z-(13/32))^3) + (x-(15/32))^2*(12044651520*((7/16)-z)^3 + 20101175296*(z-(13/32))*((7/16)-z)^2 + 15057883136*(z-(13/32))^2*((7/16)-z) + 6992502784*(z-(13/32))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:15625*P 122 122 x (93/125) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box122_19 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(7/16)≤ x)(_h₂:x≤(15/32))(_h₃:(7/16)≤ z)(_h₄:z≤(1/2)), 0≤ P 122 122 x (93/125) z:=by
  intro P
  have result (x z:ℝ)(h₁:(7/16)≤ x)(h₂:x≤(15/32))(h₃:(7/16)≤ z)(h₄:z≤(1/2)) : 0≤ P 122 122 x (93/125) z := by
    have x₁:0≤ x-(7/16):=sub_nonneg.mpr h₁
    have x₂:0≤(15/32)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(7/16):=sub_nonneg.mpr h₃
    have z₂:0≤(1/2)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((15/32)-x)^2*(3941147792*((1/2)-z)^3 + 12612097792*(z-(7/16))*((1/2)-z)^2 + 18704399360*(z-(7/16))^2*((1/2)-z) + 10022240256*(z-(7/16))^3) + (x-(7/16))*((15/32)-x)*(3567540496*((1/2)-z)^3 + 12560458496*(z-(7/16))*((1/2)-z)^2 + 25162439680*(z-(7/16))^2*((1/2)-z) + 16148348928*(z-(7/16))^3) + (x-(7/16))^2*(1016999012*((1/2)-z)^3 + 4152728512*(z-(7/16))*((1/2)-z)^2 + 10670984960*(z-(7/16))^2*((1/2)-z) + 7525257216*(z-(7/16))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:15625*P 122 122 x (93/125) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box122_20 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(15/32)≤ x)(_h₂:x≤(1/2))(_h₃:(7/16)≤ z)(_h₄:z≤(1/2)), 0≤ P 122 122 x (93/125) z:=by
  intro P
  have result (x z:ℝ)(h₁:(15/32)≤ x)(h₂:x≤(1/2))(h₃:(7/16)≤ z)(h₄:z≤(1/2)) : 0≤ P 122 122 x (93/125) z := by
    have x₁:0≤ x-(15/32):=sub_nonneg.mpr h₁
    have x₂:0≤(1/2)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(7/16):=sub_nonneg.mpr h₃
    have z₂:0≤(1/2)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((1/2)-x)^2*(1016999012*((1/2)-z)^3 + 4152728512*(z-(7/16))*((1/2)-z)^2 + 10670984960*(z-(7/16))^2*((1/2)-z) + 7525257216*(z-(7/16))^3) + (x-(15/32))*((1/2)-x)*(500455552*((1/2)-z)^3 + 4050455552*(z-(7/16))*((1/2)-z)^2 + 17521500160*(z-(7/16))^2*((1/2)-z) + 13952679936*(z-(7/16))^3) + (x-(15/32))^2*(874062848*((1/2)-z)^3 + 4102094848*(z-(7/16))*((1/2)-z)^2 + 11063459840*(z-(7/16))^2*((1/2)-z) + 7826571264*(z-(7/16))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:15625*P 122 122 x (93/125) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box122_21 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:0≤ x)(_h₂:x≤(1/4))(_h₃:(1/2)≤ z)(_h₄:z≤1), 0≤ P 122 122 x (93/125) z:=by
  intro P
  have result (x z:ℝ)(h₁:0≤ x)(h₂:x≤(1/4))(h₃:(1/2)≤ z)(h₄:z≤1) : 0≤ P 122 122 x (93/125) z := by
    have x₁:0≤ x-0:=sub_nonneg.mpr h₁
    have x₂:0≤(1/4)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(1/2):=sub_nonneg.mpr h₃
    have z₂:0≤1-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((1/4)-x)^2*(10339392*(1-z)^3 + 31143424*(z-(1/2))*(1-z)^2 + 28500992*(z-(1/2))^2*(1-z) + 7143424*(z-(1/2))^3) + (x-0)*((1/4)-x)*(10163088*(1-z)^3 + 32677136*(z-(1/2))*(1-z)^2 + 42059488*(z-(1/2))^2*(1-z) + 18715136*(z-(1/2))^3) + (x-0)^2*(2556408*(1-z)^3 + 9489676*(z-(1/2))*(1-z)^2 + 18262808*(z-(1/2))^2*(1-z) + 11018176*(z-(1/2))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:15625*P 122 122 x (93/125) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box122_22 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(1/4)≤ x)(_h₂:x≤(1/2))(_h₃:(1/2)≤ z)(_h₄:z≤1), 0≤ P 122 122 x (93/125) z:=by
  intro P
  have result (x z:ℝ)(h₁:(1/4)≤ x)(h₂:x≤(1/2))(h₃:(1/2)≤ z)(h₄:z≤1) : 0≤ P 122 122 x (93/125) z := by
    have x₁:0≤ x-(1/4):=sub_nonneg.mpr h₁
    have x₂:0≤(1/2)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(1/2):=sub_nonneg.mpr h₃
    have z₂:0≤1-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((1/2)-x)^2*(2556408*(1-z)^3 + 9489676*(z-(1/2))*(1-z)^2 + 18262808*(z-(1/2))^2*(1-z) + 11018176*(z-(1/2))^3) + (x-(1/4))*((1/2)-x)*(62544*(1-z)^3 + 5281568*(z-(1/2))*(1-z)^2 + 30991744*(z-(1/2))^2*(1-z) + 25357568*(z-(1/2))^3) + (x-(1/4))^2*(238848*(1-z)^3 + 3747856*(z-(1/2))*(1-z)^2 + 17433248*(z-(1/2))^2*(1-z) + 13785856*(z-(1/2))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:15625*P 122 122 x (93/125) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box122_23 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(1/2)≤ x)(_h₂:x≤(3/4))(_h₃:0≤ z)(_h₄:z≤(1/4)), 0≤ P 122 122 x (93/125) z:=by
  intro P
  have result (x z:ℝ)(h₁:(1/2)≤ x)(h₂:x≤(3/4))(h₃:0≤ z)(h₄:z≤(1/4)) : 0≤ P 122 122 x (93/125) z := by
    have x₁:0≤ x-(1/2):=sub_nonneg.mpr h₁
    have x₂:0≤(3/4)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-0:=sub_nonneg.mpr h₃
    have z₂:0≤(1/4)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((3/4)-x)^2*(64000000*((1/4)-z)^3 + 117232000*(z-0)*((1/4)-z)^2 + 64602464*(z-0)^2*((1/4)-z) + 11232080*(z-0)^3) + (x-(1/2))*((3/4)-x)*(128000000*((1/4)-z)^3 + 234464000*(z-0)*((1/4)-z)^2 + 129758464*(z-0)^2*((1/4)-z) + 23156080*(z-0)^3) + (x-(1/2))^2*(64000000*((1/4)-z)^3 + 139924000*(z-0)*((1/4)-z)^2 + 104728616*(z-0)^2*((1/4)-z) + 28770020*(z-0)^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:15625*P 122 122 x (93/125) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box122_24 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(1/2)≤ x)(_h₂:x≤(5/8))(_h₃:(1/4)≤ z)(_h₄:z≤(3/8)), 0≤ P 122 122 x (93/125) z:=by
  intro P
  have result (x z:ℝ)(h₁:(1/2)≤ x)(h₂:x≤(5/8))(h₃:(1/4)≤ z)(h₄:z≤(3/8)) : 0≤ P 122 122 x (93/125) z := by
    have x₁:0≤ x-(1/2):=sub_nonneg.mpr h₁
    have x₂:0≤(5/8)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(1/4):=sub_nonneg.mpr h₃
    have z₂:0≤(3/8)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((5/8)-x)^2*(359426560*((3/8)-z)^3 + 583780096*(z-(1/4))*((3/8)-z)^2 + 263067008*(z-(1/4))^2*((3/8)-z) + 38159936*(z-(1/4))^3) + (x-(1/2))*((5/8)-x)*(729923840*((3/8)-z)^3 + 1212950144*(z-(1/4))*((3/8)-z)^2 + 587576512*(z-(1/4))^2*((3/8)-z) + 103719904*(z-(1/4))^3) + (x-(1/2))^2*(505265440*((3/8)-z)^3 + 1077336304*(z-(1/4))*((3/8)-z)^2 + 804707192*(z-(1/4))^2*((3/8)-z) + 232324964*(z-(1/4))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:15625*P 122 122 x (93/125) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box122_25 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(1/2)≤ x)(_h₂:x≤(9/16))(_h₃:(3/8)≤ z)(_h₄:z≤(7/16)), 0≤ P 122 122 x (93/125) z:=by
  intro P
  have result (x z:ℝ)(h₁:(1/2)≤ x)(h₂:x≤(9/16))(h₃:(3/8)≤ z)(h₄:z≤(7/16)) : 0≤ P 122 122 x (93/125) z := by
    have x₁:0≤ x-(1/2):=sub_nonneg.mpr h₁
    have x₂:0≤(9/16)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(3/8):=sub_nonneg.mpr h₃
    have z₂:0≤(7/16)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((9/16)-x)^2*(1221117952*((7/16)-z)^3 + 1285958656*(z-(3/8))*((7/16)-z)^2 + 285570560*(z-(3/8))^2*((7/16)-z) + 218515712*(z-(3/8))^3) + (x-(1/2))*((9/16)-x)*(2880636416*((7/16)-z)^3 + 4053179648*(z-(3/8))*((7/16)-z)^2 + 2237284480*(z-(3/8))^2*((7/16)-z) + 1060866496*(z-(3/8))^3) + (x-(1/2))^2*(2993638432*((7/16)-z)^3 + 6849970096*(z-(3/8))*((7/16)-z)^2 + 6090983960*(z-(3/8))^2*((7/16)-z) + 2232957092*(z-(3/8))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:15625*P 122 122 x (93/125) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box122_26 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(1/2)≤ x)(_h₂:x≤(9/16))(_h₃:(7/16)≤ z)(_h₄:z≤(1/2)), 0≤ P 122 122 x (93/125) z:=by
  intro P
  have result (x z:ℝ)(h₁:(1/2)≤ x)(h₂:x≤(9/16))(h₃:(7/16)≤ z)(h₄:z≤(1/2)) : 0≤ P 122 122 x (93/125) z := by
    have x₁:0≤ x-(1/2):=sub_nonneg.mpr h₁
    have x₂:0≤(9/16)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(7/16):=sub_nonneg.mpr h₃
    have z₂:0≤(1/2)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((9/16)-x)^2*(218515712*((1/2)-z)^3 + 1025523712*(z-(7/16))*((1/2)-z)^2 + 2765864960*(z-(7/16))^2*((1/2)-z) + 1956642816*(z-(7/16))^3) + (x-(1/2))*((9/16)-x)*(1060866496*((1/2)-z)^3 + 4127914496*(z-(7/16))*((1/2)-z)^2 + 7834439680*(z-(7/16))^2*((1/2)-z) + 4763516928*(z-(7/16))^3) + (x-(1/2))^2*(2232957092*((1/2)-z)^3 + 7306758592*(z-(7/16))*((1/2)-z)^2 + 9281519360*(z-(7/16))^2*((1/2)-z) + 4206022656*(z-(7/16))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:15625*P 122 122 x (93/125) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box122_27 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(9/16)≤ x)(_h₂:x≤(5/8))(_h₃:(3/8)≤ z)(_h₄:z≤(1/2)), 0≤ P 122 122 x (93/125) z:=by
  intro P
  have result (x z:ℝ)(h₁:(9/16)≤ x)(h₂:x≤(5/8))(h₃:(3/8)≤ z)(h₄:z≤(1/2)) : 0≤ P 122 122 x (93/125) z := by
    have x₁:0≤ x-(9/16):=sub_nonneg.mpr h₁
    have x₂:0≤(5/8)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(3/8):=sub_nonneg.mpr h₃
    have z₂:0≤(1/2)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((5/8)-x)^2*(374204804*((1/2)-z)^3 + 589878112*(z-(3/8))*((1/2)-z)^2 + 743121344*(z-(3/8))^2*((1/2)-z) + 525752832*(z-(3/8))^3) + (x-(9/16))*((5/8)-x)*(1136739664*((1/2)-z)^3 + 2426456192*(z-(3/8))*((1/2)-z)^2 + 2800194304*(z-(3/8))^2*((1/2)-z) + 1507571712*(z-(3/8))^3) + (x-(9/16))^2*(929299856*((1/2)-z)^3 + 2356970368*(z-(3/8))*((1/2)-z)^2 + 2585628416*(z-(3/8))^2*((1/2)-z) + 1156712448*(z-(3/8))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:15625*P 122 122 x (93/125) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box122_28 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(5/8)≤ x)(_h₂:x≤(3/4))(_h₃:(1/4)≤ z)(_h₄:z≤(1/2)), 0≤ P 122 122 x (93/125) z:=by
  intro P
  have result (x z:ℝ)(h₁:(5/8)≤ x)(h₂:x≤(3/4))(h₃:(1/4)≤ z)(h₄:z≤(1/2)) : 0≤ P 122 122 x (93/125) z := by
    have x₁:0≤ x-(5/8):=sub_nonneg.mpr h₁
    have x₂:0≤(3/4)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(1/4):=sub_nonneg.mpr h₃
    have z₂:0≤(1/2)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((3/4)-x)^2*(63158180*((1/2)-z)^3 + 79859536*(z-(1/4))*((1/2)-z)^2 + 53159984*(z-(1/4))^2*((1/2)-z) + 36147264*(z-(1/4))^3) + (x-(5/8))*((3/4)-x)*(161392240*((1/2)-z)^3 + 289922048*(z-(1/4))*((1/2)-z)^2 + 251605312*(z-(1/4))^2*((1/2)-z) + 122660352*(z-(1/4))^3) + (x-(5/8))^2*(115080080*((1/2)-z)^3 + 271566016*(z-(1/4))*((1/2)-z)^2 + 264999104*(z-(1/4))^2*((1/2)-z) + 108374784*(z-(1/4))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:15625*P 122 122 x (93/125) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box122_29 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(3/4)≤ x)(_h₂:x≤1)(_h₃:0≤ z)(_h₄:z≤(1/2)), 0≤ P 122 122 x (93/125) z:=by
  intro P
  have result (x z:ℝ)(h₁:(3/4)≤ x)(h₂:x≤1)(h₃:0≤ z)(h₄:z≤(1/2)) : 0≤ P 122 122 x (93/125) z := by
    have x₁:0≤ x-(3/4):=sub_nonneg.mpr h₁
    have x₂:0≤1-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-0:=sub_nonneg.mpr h₃
    have z₂:0≤(1/2)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=(1-x)^2*(8000000*((1/2)-z)^3 + 10981000*(z-0)*((1/2)-z)^2 + 6402308*(z-0)^2*((1/2)-z) + 3386712*(z-0)^3) + (x-(3/4))*(1-x)*(16000000*((1/2)-z)^3 + 33308000*(z-0)*((1/2)-z)^2 + 29962000*(z-0)^2*((1/2)-z) + 12654000*(z-0)^3) + (x-(3/4))^2*(8000000*((1/2)-z)^3 + 28000000*(z-0)*((1/2)-z)^2 + 32000000*(z-0)^2*((1/2)-z) + 12000000*(z-0)^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:15625*P 122 122 x (93/125) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box122_30 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(1/2)≤ x)(_h₂:x≤1)(_h₃:(1/2)≤ z)(_h₄:z≤1), 0≤ P 122 122 x (93/125) z:=by
  intro P
  have result (x z:ℝ)(h₁:(1/2)≤ x)(h₂:x≤1)(h₃:(1/2)≤ z)(h₄:z≤1) : 0≤ P 122 122 x (93/125) z := by
    have x₁:0≤ x-(1/2):=sub_nonneg.mpr h₁
    have x₂:0≤1-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(1/2):=sub_nonneg.mpr h₃
    have z₂:0≤1-z:=sub_nonneg.mpr h₄
    let E:ℝ:=(1-x)^2*(59712*(1-z)^3 + 936964*(z-(1/2))*(1-z)^2 + 4358312*(z-(1/2))^2*(1-z) + 3446464*(z-(1/2))^3) + (x-(1/2))*(1-x)*(327000*(1-z)^3 + 2981000*(z-(1/2))*(1-z)^2 + 10654000*(z-(1/2))^2*(1-z) + 8000000*(z-(1/2))^3) + (x-(1/2))^2*(3000000*(1-z)^3 + 10000000*(z-(1/2))*(1-z)^2 + 11000000*(z-(1/2))^2*(1-z) + 4000000*(z-(1/2))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:15625*P 122 122 x (93/125) z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem either122 :
  let plan (R x y z:ℝ):ℝ:=(1/R)*y^2*(1-x)^2*z^2 + x*(1-x)*y*z*(1-z)/(4*(1+z))
  ∀ (x y z:ℝ)(_hlo:0≤ x)(_x1:x≤1)(_y0:0≤ y)(_y1:y≤1)(_z0:0≤ z)(_z1:z≤1), plan 122 x 1 y ≤ 1/122 ∨ plan 122 x y z ≤ 1/122:=by
  intro plan
  have result (x y z:ℝ)(hlo:0≤ x)(x1:x≤1)(y0:0≤ y)(y1:y≤1)(z0:0≤ z)(z1:z≤1) : plan 122 x 1 y ≤ 1/122 ∨ plan 122 x y z ≤ 1/122 := by
    have x0:0≤ x:=by linarith
    by_cases h0_y: y≤(93/125)
    ·
      apply Or.inr
      by_cases h0_x: x≤(1/2)
      ·
        by_cases h1_x: x≤(1/4)
        ·
          by_cases h2_z: z≤(1/2)
          ·
            exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(93/125)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box122_11 x z (by linarith) (by linarith) (by linarith) (by linarith)))
          ·
            exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(93/125)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box122_21 x z (by linarith) (by linarith) (by linarith) (by linarith)))
        ·
          by_cases h2_z: z≤(1/2)
          ·
            by_cases h3_z: z≤(1/4)
            ·
              exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(93/125)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box122_12 x z (by linarith) (by linarith) (by linarith) (by linarith)))
            ·
              by_cases h4_x: x≤(3/8)
              ·
                exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(93/125)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box122_13 x z (by linarith) (by linarith) (by linarith) (by linarith)))
              ·
                by_cases h5_z: z≤(3/8)
                ·
                  exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(93/125)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box122_14 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                ·
                  by_cases h6_x: x≤(7/16)
                  ·
                    exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(93/125)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box122_15 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                  ·
                    by_cases h7_x: x≤(15/32)
                    ·
                      by_cases h8_z: z≤(7/16)
                      ·
                        exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(93/125)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box122_16 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                      ·
                        exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(93/125)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box122_19 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                    ·
                      by_cases h8_z: z≤(7/16)
                      ·
                        by_cases h9_z: z≤(13/32)
                        ·
                          exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(93/125)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box122_17 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                        ·
                          exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(93/125)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box122_18 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                      ·
                        exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(93/125)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box122_20 x z (by linarith) (by linarith) (by linarith) (by linarith)))
          ·
            exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(93/125)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box122_22 x z (by linarith) (by linarith) (by linarith) (by linarith)))
      ·
        by_cases h1_z: z≤(1/2)
        ·
          by_cases h2_x: x≤(3/4)
          ·
            by_cases h3_z: z≤(1/4)
            ·
              exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(93/125)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box122_23 x z (by linarith) (by linarith) (by linarith) (by linarith)))
            ·
              by_cases h4_x: x≤(5/8)
              ·
                by_cases h5_z: z≤(3/8)
                ·
                  exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(93/125)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box122_24 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                ·
                  by_cases h6_x: x≤(9/16)
                  ·
                    by_cases h7_z: z≤(7/16)
                    ·
                      exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(93/125)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box122_25 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                    ·
                      exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(93/125)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box122_26 x z (by linarith) (by linarith) (by linarith) (by linarith)))
                  ·
                    exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(93/125)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box122_27 x z (by linarith) (by linarith) (by linarith) (by linarith)))
              ·
                exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(93/125)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box122_28 x z (by linarith) (by linarith) (by linarith) (by linarith)))
          ·
            exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(93/125)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box122_29 x z (by linarith) (by linarith) (by linarith) (by linarith)))
        ·
          exact (mono (by norm_num) x0 x1 y0 (by linarith : y≤(93/125)) z0 z1).trans (succeeds (by norm_num) (by norm_num) z0 (box122_30 x z (by linarith) (by linarith) (by linarith) (by linarith)))
    ·
      by_cases h1_x: x≤(1/2)
      ·
        by_cases h2_y: y≤(109/125)
        ·
          by_cases h3_x: x≤(1/4)
          ·
            exact Or.inl (succeeds (by norm_num) (by norm_num) y0 (box122_1 x y (by linarith) (by linarith) (by linarith) (by linarith)))
          ·
            by_cases h4_y: y≤(101/125)
            ·
              by_cases h5_x: x≤(3/8)
              ·
                exact Or.inl (succeeds (by norm_num) (by norm_num) y0 (box122_2 x y (by linarith) (by linarith) (by linarith) (by linarith)))
              ·
                by_cases h6_y: y≤(97/125)
                ·
                  by_cases h7_x: x≤(7/16)
                  ·
                    by_cases h8_y: y≤(19/25)
                    ·
                      by_cases h9_x: x≤(13/32)
                      ·
                        exact Or.inl (succeeds (by norm_num) (by norm_num) y0 (box122_3 x y (by linarith) (by linarith) (by linarith) (by linarith)))
                      ·
                        exact Or.inl (succeeds (by norm_num) (by norm_num) y0 (box122_4 x y (by linarith) (by linarith) (by linarith) (by linarith)))
                    ·
                      exact Or.inl (succeeds (by norm_num) (by norm_num) y0 (box122_5 x y (by linarith) (by linarith) (by linarith) (by linarith)))
                  ·
                    exact Or.inl (succeeds (by norm_num) (by norm_num) y0 (box122_6 x y (by linarith) (by linarith) (by linarith) (by linarith)))
                ·
                  exact Or.inl (succeeds (by norm_num) (by norm_num) y0 (box122_7 x y (by linarith) (by linarith) (by linarith) (by linarith)))
            ·
              exact Or.inl (succeeds (by norm_num) (by norm_num) y0 (box122_8 x y (by linarith) (by linarith) (by linarith) (by linarith)))
        ·
          exact Or.inl (succeeds (by norm_num) (by norm_num) y0 (box122_9 x y (by linarith) (by linarith) (by linarith) (by linarith)))
      ·
        exact Or.inl (succeeds (by norm_num) (by norm_num) y0 (box122_10 x y (by linarith) (by linarith) (by linarith) (by linarith)))
  exact @result

set_option maxHeartbeats 1300000 in
theorem box98_1 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(8/49)≤ x)(_h₂:x≤(227/980))(_h₃:0≤ z)(_h₄:z≤(1/2)), 0≤ P 98 88 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:(8/49)≤ x)(h₂:x≤(227/980))(h₃:0≤ z)(h₄:z≤(1/2)) : 0≤ P 98 88 x 1 z := by
    have x₁:0≤ x-(8/49):=sub_nonneg.mpr h₁
    have x₂:0≤(227/980)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-0:=sub_nonneg.mpr h₃
    have z₂:0≤(1/2)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((227/980)-x)^2*(338060800*((1/2)-z)^3 + 617478400*(z-0)*((1/2)-z)^2 + 437746400*(z-0)^2*((1/2)-z) + 125381200*(z-0)^3) + (x-(8/49))*((227/980)-x)*(676121600*((1/2)-z)^3 + 1044280160*(z-0)*((1/2)-z)^2 + 600246080*(z-0)^2*((1/2)-z) + 171576440*(z-0)^3) + (x-(8/49))^2*(338060800*((1/2)-z)^3 + 446158328*(z-0)*((1/2)-z)^2 + 191094610*(z-0)^2*((1/2)-z) + 55213641*(z-0)^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:49379*P 98 88 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box98_2 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(8/49)≤ x)(_h₂:x≤(227/980))(_h₃:(1/2)≤ z)(_h₄:z≤1), 0≤ P 98 88 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:(8/49)≤ x)(h₂:x≤(227/980))(h₃:(1/2)≤ z)(h₄:z≤1) : 0≤ P 98 88 x 1 z := by
    have x₁:0≤ x-(8/49):=sub_nonneg.mpr h₁
    have x₂:0≤(227/980)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(1/2):=sub_nonneg.mpr h₃
    have z₂:0≤1-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((227/980)-x)^2*(125381200*(1-z)^3 + 314540800*(z-(1/2))*(1-z)^2 + 371067200*(z-(1/2))^2*(1-z) + 148960000*(z-(1/2))^3) + (x-(8/49))*((227/980)-x)*(171576440*(1-z)^3 + 429212560*(z-(1/2))*(1-z)^2 + 702213120*(z-(1/2))^2*(1-z) + 384065920*(z-(1/2))^3) + (x-(8/49))^2*(55213641*(1-z)^3 + 140187236*(z-(1/2))*(1-z)^2 + 344343580*(z-(1/2))^2*(1-z) + 231586544*(z-(1/2))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:49379*P 98 88 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box98_3 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(227/980)≤ x)(_h₂:x≤(3/10))(_h₃:0≤ z)(_h₄:z≤(1/2)), 0≤ P 98 88 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:(227/980)≤ x)(h₂:x≤(3/10))(h₃:0≤ z)(h₄:z≤(1/2)) : 0≤ P 98 88 x 1 z := by
    have x₁:0≤ x-(227/980):=sub_nonneg.mpr h₁
    have x₂:0≤(3/10)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-0:=sub_nonneg.mpr h₃
    have z₂:0≤(1/2)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((3/10)-x)^2*(338060800*((1/2)-z)^3 + 446158328*(z-0)*((1/2)-z)^2 + 191094610*(z-0)^2*((1/2)-z) + 55213641*(z-0)^3) + (x-(227/980))*((3/10)-x)*(676121600*((1/2)-z)^3 + 740353152*(z-0)*((1/2)-z)^2 + 164132360*(z-0)^2*((1/2)-z) + 49278124*(z-0)^3) + (x-(227/980))^2*(338060800*((1/2)-z)^3 + 313551392*(z-0)*((1/2)-z)^2 + 1632680*(z-0)^2*((1/2)-z) + 3082884*(z-0)^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:49379*P 98 88 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box98_4 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(227/980)≤ x)(_h₂:x≤(3/10))(_h₃:(1/2)≤ z)(_h₄:z≤1), 0≤ P 98 88 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:(227/980)≤ x)(h₂:x≤(3/10))(h₃:(1/2)≤ z)(h₄:z≤1) : 0≤ P 98 88 x 1 z := by
    have x₁:0≤ x-(227/980):=sub_nonneg.mpr h₁
    have x₂:0≤(3/10)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(1/2):=sub_nonneg.mpr h₃
    have z₂:0≤1-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((3/10)-x)^2*(55213641*(1-z)^3 + 140187236*(z-(1/2))*(1-z)^2 + 344343580*(z-(1/2))^2*(1-z) + 231586544*(z-(1/2))^3) + (x-(227/980))*((3/10)-x)*(49278124*(1-z)^3 + 131536384*(z-(1/2))*(1-z)^2 + 675161200*(z-(1/2))^2*(1-z) + 542280256*(z-(1/2))^3) + (x-(227/980))^2*(3082884*(1-z)^3 + 16864624*(z-(1/2))*(1-z)^2 + 344015280*(z-(1/2))^2*(1-z) + 307174336*(z-(1/2))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:49379*P 98 88 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box98_5 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(16/25)≤ x)(_h₂:x≤(73/100))(_h₃:0≤ z)(_h₄:z≤(1/4)), 0≤ P 98 88 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:(16/25)≤ x)(h₂:x≤(73/100))(h₃:0≤ z)(h₄:z≤(1/4)) : 0≤ P 98 88 x 1 z := by
    have x₁:0≤ x-(16/25):=sub_nonneg.mpr h₁
    have x₂:0≤(73/100)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-0:=sub_nonneg.mpr h₃
    have z₂:0≤(1/4)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((73/100)-x)^2*(28160000*((1/4)-z)^3 + 51780608*(z-0)*((1/4)-z)^2 + 28762048*(z-0)^2*((1/4)-z) + 5077936*(z-0)^3) + (x-(16/25))*((73/100)-x)*(56320000*((1/4)-z)^3 + 107907712*(z-0)*((1/4)-z)^2 + 65257472*(z-0)^2*((1/4)-z) + 13574504*(z-0)^3) + (x-(16/25))^2*(28160000*((1/4)-z)^3 + 57524192*(z-0)*((1/4)-z)^2 + 38924452*(z-0)^2*((1/4)-z) + 9524539*(z-0)^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:891*P 98 88 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box98_6 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(16/25)≤ x)(_h₂:x≤(137/200))(_h₃:(1/4)≤ z)(_h₄:z≤(3/8)), 0≤ P 98 88 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:(16/25)≤ x)(h₂:x≤(137/200))(h₃:(1/4)≤ z)(h₄:z≤(3/8)) : 0≤ P 98 88 x 1 z := by
    have x₁:0≤ x-(16/25):=sub_nonneg.mpr h₁
    have x₂:0≤(137/200)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(1/4):=sub_nonneg.mpr h₃
    have z₂:0≤(3/8)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((137/200)-x)^2*(162493952*((3/8)-z)^3 + 271030016*(z-(1/4))*((3/8)-z)^2 + 130500736*(z-(1/4))^2*((3/8)-z) + 21710656*(z-(1/4))^3) + (x-(16/25))*((137/200)-x)*(379686016*((3/8)-z)^3 + 726334528*(z-(1/4))*((3/8)-z)^2 + 461998688*(z-(1/4))^2*((3/8)-z) + 114905648*(z-(1/4))^3) + (x-(16/25))^2*(225415832*((3/8)-z)^3 + 482595356*(z-(1/4))*((3/8)-z)^2 + 360654226*(z-(1/4))^2*((3/8)-z) + 103280221*(z-(1/4))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:891*P 98 88 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box98_7 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(16/25)≤ x)(_h₂:x≤(53/80))(_h₃:(3/8)≤ z)(_h₄:z≤(7/16)), 0≤ P 98 88 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:(16/25)≤ x)(h₂:x≤(53/80))(h₃:(3/8)≤ z)(h₄:z≤(7/16)) : 0≤ P 98 88 x 1 z := by
    have x₁:0≤ x-(16/25):=sub_nonneg.mpr h₁
    have x₂:0≤(53/80)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(3/8):=sub_nonneg.mpr h₃
    have z₂:0≤(7/16)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((53/80)-x)^2*(694740992*((7/16)-z)^3 + 1038322688*(z-(3/8))*((7/16)-z)^2 + 593706496*(z-(3/8))^2*((7/16)-z) + 249108736*(z-(3/8))^3) + (x-(16/25))*((53/80)-x)*(2533231360*((7/16)-z)^3 + 5615539840*(z-(3/8))*((7/16)-z)^2 + 4820886080*(z-(3/8))^2*((7/16)-z) + 1736672480*(z-(3/8))^3) + (x-(16/25))^2*(1919172200*((7/16)-z)^3 + 4823660300*(z-(3/8))*((7/16)-z)^2 + 4476488350*(z-(3/8))^2*((7/16)-z) + 1571107225*(z-(3/8))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:891*P 98 88 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box98_8 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(16/25)≤ x)(_h₂:x≤(53/80))(_h₃:(7/16)≤ z)(_h₄:z≤(1/2)), 0≤ P 98 88 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:(16/25)≤ x)(h₂:x≤(53/80))(h₃:(7/16)≤ z)(h₄:z≤(1/2)) : 0≤ P 98 88 x 1 z := by
    have x₁:0≤ x-(16/25):=sub_nonneg.mpr h₁
    have x₂:0≤(53/80)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(7/16):=sub_nonneg.mpr h₃
    have z₂:0≤(1/2)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((53/80)-x)^2*(249108736*((1/2)-z)^3 + 900945920*(z-(7/16))*((1/2)-z)^2 + 1652801536*(z-(7/16))^2*((1/2)-z) + 999948288*(z-(7/16))^3) + (x-(16/25))*((53/80)-x)*(1736672480*((1/2)-z)^3 + 5599148800*(z-(7/16))*((1/2)-z)^2 + 7172065280*(z-(7/16))^2*((1/2)-z) + 3307683840*(z-(7/16))^3) + (x-(16/25))^2*(1571107225*((1/2)-z)^3 + 4950155000*(z-(7/16))*((1/2)-z)^2 + 5770993600*(z-(7/16))^2*((1/2)-z) + 2391052800*(z-(7/16))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:891*P 98 88 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box98_9 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(53/80)≤ x)(_h₂:x≤(137/200))(_h₃:(3/8)≤ z)(_h₄:z≤(1/2)), 0≤ P 98 88 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:(53/80)≤ x)(h₂:x≤(137/200))(h₃:(3/8)≤ z)(h₄:z≤(1/2)) : 0≤ P 98 88 x 1 z := by
    have x₁:0≤ x-(53/80):=sub_nonneg.mpr h₁
    have x₂:0≤(137/200)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(3/8):=sub_nonneg.mpr h₃
    have z₂:0≤(1/2)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((137/200)-x)^2*(239896525*((1/2)-z)^3 + 486225500*(z-(3/8))*((1/2)-z)^2 + 546103600*(z-(3/8))^2*((1/2)-z) + 298881600*(z-(3/8))^3) + (x-(53/80))*((137/200)-x)*(642932180*((1/2)-z)^3 + 1490978800*(z-(3/8))*((1/2)-z)^2 + 1631779520*(z-(3/8))^2*((1/2)-z) + 782065920*(z-(3/8))^3) + (x-(53/80))^2*(413120884*((1/2)-z)^3 + 1036108400*(z-(3/8))*((1/2)-z)^2 + 1117364416*(z-(3/8))^2*((1/2)-z) + 493598976*(z-(3/8))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:891*P 98 88 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box98_10 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(137/200)≤ x)(_h₂:x≤(73/100))(_h₃:(1/4)≤ z)(_h₄:z≤(1/2)), 0≤ P 98 88 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:(137/200)≤ x)(h₂:x≤(73/100))(h₃:(1/4)≤ z)(h₄:z≤(1/2)) : 0≤ P 98 88 x 1 z := by
    have x₁:0≤ x-(137/200):=sub_nonneg.mpr h₁
    have x₂:0≤(73/100)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(1/4):=sub_nonneg.mpr h₃
    have z₂:0≤(1/2)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((73/100)-x)^2*(28176979*((1/2)-z)^3 + 36117902*(z-(1/4))*((1/2)-z)^2 + 23560372*(z-(1/4))^2*((1/2)-z) + 15424968*(z-(1/4))^3) + (x-(137/200))*((73/100)-x)*(65247164*((1/2)-z)^3 + 105270232*(z-(1/4))*((1/2)-z)^2 + 84027152*(z-(1/4))^2*((1/2)-z) + 43670688*(z-(1/4))^3) + (x-(137/200))^2*(38098156*((1/2)-z)^3 + 72891128*(z-(1/4))*((1/2)-z)^2 + 64483408*(z-(1/4))^2*((1/2)-z) + 29547552*(z-(1/4))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:891*P 98 88 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box98_11 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(73/100)≤ x)(_h₂:x≤(41/50))(_h₃:0≤ z)(_h₄:z≤(1/2)), 0≤ P 98 88 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:(73/100)≤ x)(h₂:x≤(41/50))(h₃:0≤ z)(h₄:z≤(1/2)) : 0≤ P 98 88 x 1 z := by
    have x₁:0≤ x-(73/100):=sub_nonneg.mpr h₁
    have x₂:0≤(41/50)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-0:=sub_nonneg.mpr h₃
    have z₂:0≤(1/2)-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((41/50)-x)^2*(3520000*((1/2)-z)^3 + 3821048*(z-0)*((1/2)-z)^2 + 1260130*(z-0)^2*((1/2)-z) + 923361*(z-0)^3) + (x-(73/100))*((41/50)-x)*(7040000*((1/2)-z)^3 + 9427264*(z-0)*((1/2)-z)^2 + 5245640*(z-0)^2*((1/2)-z) + 2810748*(z-0)^3) + (x-(73/100))^2*(3520000*((1/2)-z)^3 + 5955488*(z-0)*((1/2)-z)^2 + 4501480*(z-0)^2*((1/2)-z) + 2050116*(z-0)^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:891*P 98 88 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box98_12 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(16/25)≤ x)(_h₂:x≤(41/50))(_h₃:(1/2)≤ z)(_h₄:z≤1), 0≤ P 98 88 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:(16/25)≤ x)(h₂:x≤(41/50))(h₃:(1/2)≤ z)(h₄:z≤1) : 0≤ P 98 88 x 1 z := by
    have x₁:0≤ x-(16/25):=sub_nonneg.mpr h₁
    have x₂:0≤(41/50)-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-(1/2):=sub_nonneg.mpr h₃
    have z₂:0≤1-z:=sub_nonneg.mpr h₄
    let E:ℝ:=((41/50)-x)^2*(30516*(1-z)^3 + 420416*(z-(1/2))*(1-z)^2 + 1911760*(z-(1/2))^2*(1-z) + 1505984*(z-(1/2))^3) + (x-(16/25))*((41/50)-x)*(380316*(1-z)^3 + 1909816*(z-(1/2))*(1-z)^2 + 4811360*(z-(1/2))^2*(1-z) + 3265984*(z-(1/2))^3) + (x-(16/25))^2*(512529*(1-z)^3 + 1949804*(z-(1/2))*(1-z)^2 + 3137740*(z-(1/2))^2*(1-z) + 1696496*(z-(1/2))^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:891*P 98 88 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem box98_13 :
  let P (K R x y z:ℝ):ℝ:=4*(1+z)*(1-(K/R)*y^2*(1-x)^2*z^2)-K*y*x*(1-x)*z*(1-z)
  ∀ (x z:ℝ)(_h₁:(41/50)≤ x)(_h₂:x≤1)(_h₃:0≤ z)(_h₄:z≤1), 0≤ P 98 88 x 1 z:=by
  intro P
  have result (x z:ℝ)(h₁:(41/50)≤ x)(h₂:x≤1)(h₃:0≤ z)(h₄:z≤1) : 0≤ P 98 88 x 1 z := by
    have x₁:0≤ x-(41/50):=sub_nonneg.mpr h₁
    have x₂:0≤1-x:=sub_nonneg.mpr h₂
    have z₁:0≤ z-0:=sub_nonneg.mpr h₃
    have z₂:0≤1-z:=sub_nonneg.mpr h₄
    let E:ℝ:=(1-x)^2*(110000*(1-z)^3 + 42218*(z-0)*(1-z)^2 + 148249*(z-0)^2*(1-z) + 212062*(z-0)^3) + (x-(41/50))*(1-x)*(220000*(1-z)^3 + 394900*(z-0)*(1-z)^2 + 614900*(z-0)^2*(1-z) + 440000*(z-0)^3) + (x-(41/50))^2*(110000*(1-z)^3 + 440000*(z-0)*(1-z)^2 + 550000*(z-0)^2*(1-z) + 220000*(z-0)^3)
    have he:0≤ E:=by dsimp only[E];positivity
    have hr:891*P 98 88 x 1 z=E:=by dsimp only[E,P];ring
    linarith only[he,hr]
  exact @result

set_option maxHeartbeats 1300000 in
theorem bandlow :
  let plan (R x y z:ℝ):ℝ:=(1/R)*y^2*(1-x)^2*z^2 + x*(1-x)*y*z*(1-z)/(4*(1+z))
  ∀ (x y:ℝ)(_hx:(8/49)≤ x)(_x1:x≤(3/10))(_y0:0≤ y)(_y1:y≤1), plan 88 x 1 y≤1/98:=by
  intro plan
  have result (x y:ℝ)(hx:(8/49)≤ x)(x1:x≤(3/10))(y0:0≤ y)(y1:y≤1) : plan 88 x 1 y≤1/98 := by
    by_cases h0_x: x≤(227/980)
    ·
      by_cases h1_y: y≤(1/2)
      ·
        exact succeeds (by norm_num) (by norm_num) y0 (box98_1 x y (by linarith) (by linarith) (by linarith) (by linarith))
      ·
        exact succeeds (by norm_num) (by norm_num) y0 (box98_2 x y (by linarith) (by linarith) (by linarith) (by linarith))
    ·
      by_cases h1_y: y≤(1/2)
      ·
        exact succeeds (by norm_num) (by norm_num) y0 (box98_3 x y (by linarith) (by linarith) (by linarith) (by linarith))
      ·
        exact succeeds (by norm_num) (by norm_num) y0 (box98_4 x y (by linarith) (by linarith) (by linarith) (by linarith))
  exact @result

set_option maxHeartbeats 1300000 in
theorem bandhigh :
  let plan (R x y z:ℝ):ℝ:=(1/R)*y^2*(1-x)^2*z^2 + x*(1-x)*y*z*(1-z)/(4*(1+z))
  ∀ (x y:ℝ)(_hx:(16/25)≤ x)(_x1:x≤1)(_y0:0≤ y)(_y1:y≤1), plan 88 x 1 y≤1/98:=by
  intro plan
  have result (x y:ℝ)(hx:(16/25)≤ x)(x1:x≤1)(y0:0≤ y)(y1:y≤1) : plan 88 x 1 y≤1/98 := by
    by_cases h0_x: x≤(41/50)
    ·
      by_cases h1_y: y≤(1/2)
      ·
        by_cases h2_x: x≤(73/100)
        ·
          by_cases h3_y: y≤(1/4)
          ·
            exact succeeds (by norm_num) (by norm_num) y0 (box98_5 x y (by linarith) (by linarith) (by linarith) (by linarith))
          ·
            by_cases h4_x: x≤(137/200)
            ·
              by_cases h5_y: y≤(3/8)
              ·
                exact succeeds (by norm_num) (by norm_num) y0 (box98_6 x y (by linarith) (by linarith) (by linarith) (by linarith))
              ·
                by_cases h6_x: x≤(53/80)
                ·
                  by_cases h7_y: y≤(7/16)
                  ·
                    exact succeeds (by norm_num) (by norm_num) y0 (box98_7 x y (by linarith) (by linarith) (by linarith) (by linarith))
                  ·
                    exact succeeds (by norm_num) (by norm_num) y0 (box98_8 x y (by linarith) (by linarith) (by linarith) (by linarith))
                ·
                  exact succeeds (by norm_num) (by norm_num) y0 (box98_9 x y (by linarith) (by linarith) (by linarith) (by linarith))
            ·
              exact succeeds (by norm_num) (by norm_num) y0 (box98_10 x y (by linarith) (by linarith) (by linarith) (by linarith))
        ·
          exact succeeds (by norm_num) (by norm_num) y0 (box98_11 x y (by linarith) (by linarith) (by linarith) (by linarith))
      ·
        exact succeeds (by norm_num) (by norm_num) y0 (box98_12 x y (by linarith) (by linarith) (by linarith) (by linarith))
    ·
      exact succeeds (by norm_num) (by norm_num) y0 (box98_13 x y (by linarith) (by linarith) (by linarith) (by linarith))
  exact @result

end OddEsc
namespace OddMob
open OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3.RadiusSparse
theorem golden {a b d:ℝ}(ha:0≤ a)(hb:0≤ b)(hd:0≤ d):
    ((11+5*Real.sqrt 5)/2)*a*b*d≤(a+b)*(b+d)*(a+b+d):=by
  let w:=Real.sqrt (a*d)
  have ww:0≤ w:=Real.sqrt_nonneg _
  have s:w^2=a*d:=Real.sq_sqrt (mul_nonneg ha hd)
  have av:2*w≤ a+d:=by
    by_contra! h
    have q:=mul_pos (sub_pos.mpr h) (show 0<2*w+(a+d) by linarith)
    nlinarith only[q,s,sq_nonneg (a-d)]
  have l:(w+b)^2≤(a+b)*(b+d):=by nlinarith only[s,mul_le_mul_of_nonneg_right av hb]
  have z:=mul_le_mul l (show 2*w+b≤ a+b+d by linarith)
    (show 0≤2*w+b by positivity) (show 0≤(a+b)*(b+d) by positivity)
  let h:ℝ:=(Real.sqrt 5-1)/2
  have sq5:(Real.sqrt 5)^2=5:=Real.sq_sqrt (by norm_num)
  have hh:h^2+h-1=0:=by dsimp[h];nlinarith only[sq5]
  have hp:0≤ h:=by
    dsimp[h]
    have z:1≤ Real.sqrt 5:=by exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    linarith
  have fac:(w+b)^2*(2*w+b)-(8+5*h)*w^2*b=(b-h*w)^2*(b+(4+2*h)*w):=by
    linear_combination (3*b*w^2-2*h*w^3-2*w^3)*hh
  have nonneg:0≤(b-h*w)^2*(b+(4+2*h)*w):=by positivity
  have gem:(11+5*Real.sqrt 5)/2=8+5*h:=by dsimp[h];ring
  rw[gem];rw[s]at fac
  nlinarith only[fac,nonneg,z]
theorem golden_endgame {n a δ t:ℝ}(ha:0≤ a)(hδ:0≤δ)(ht:0≤ t)(hn:n=2*(a+δ)+2*t):
    (44+20*Real.sqrt 5)*a*δ*t≤(n^2-4*t^2)*(2*t+δ):=by
  have z:=golden ha hδ (show 0≤2*t by positivity)
  rw[hn];nlinarith only[z]
theorem policies {e f r q a c k:ℚ}(hk:0≤ k)(hs:0≤1-2*k)(ef:e≤ f)(deg:q+2*r≤ a*c):
  2*k*(e+(1-2*k)*(r-e-f)+(1-2*k)^2*f)+
    (1-2*k)*(k*q+2*k^2*(e+f))≤4*k^2*e+(1-2*k)*k*a*c:=by
  have z:=mul_le_mul_of_nonneg_right deg (mul_nonneg hs hk)
  have h:=mul_le_mul_of_nonneg_right ef (mul_nonneg hs (sq_nonneg k))
  nlinarith only[z,h]
open Finset SimpleGraph
open OddEsc
set_option maxHeartbeats 20000000 in
theorem oddCycleFacts {V:Type} [Fintype V] (H:SimpleGraph V)(tri:H.CliqueFree 3)
    (no5:(∀v:V,¬ ∃ b c d e : V, [v,b,c,d,e].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e v)) :
  let c7 : V → Prop := fun v : V => ∃ b c d e f g : V, [v,b,c,d,e,f,g].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e f ∧ H.Adj f g ∧ H.Adj g v
  let halfAt := fun K : ℕ => ∃ S:Finset V,S.card=Fintype.card V/2 ∧ K*(H.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2
  halfAt 88 ∧ (((∀u:V,20*(H.neighborSet u).ncard≤3*Fintype.card V) ∨ (∃u:V,8*Fintype.card V≤25*(H.neighborSet u).ncard)) → halfAt 98) ∧ (∀v:V,(∀u:V,(H.neighborSet u).ncard≤(H.neighborSet v).ncard) → ¬ c7 v → halfAt 117) ∧ ((∀v:V,¬ c7 v) → halfAt 122) :=by
  classical
  intro c7 halfAt
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0
  have sum_guard {V:Type} [Fintype V] [DecidableEq V] (S:Finset V)(f:V→ℚ):
      (∑x:V,if x∈S then f x else 0)=∑x∈S,f x :=by
    simpa only [filter_mem_eq_inter,univ_inter] using (sum_filter (s:=(univ:Finset V)) (fun x=>x∈S) f).symm
  have sum_mark {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) : (∑x:V,mark S x)=(S.card:ℚ) :=by
    rw[show (∑x:V,mark S x)=(∑x:V,if x∈S then (1:ℚ) else 0) by rfl,sum_guard];simp
  have symmetric {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ):
      energy G f g=energy G g f:=by
    unfold energy;rw[sum_comm];apply sum_congr rfl;intro x _;apply sum_congr rfl;intro y _
    by_cases e:G.Adj x y
    · simp[e,e.symm,mul_comm]
    · have ne:¬G.Adj y x:=fun h=>e h.symm
      simp[e,ne]
  have linR {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g h:V→ℚ)(s:ℚ):
      energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h :=by
    unfold energy;rw[mul_sum,←sum_add_distrib];apply sum_congr rfl;intro x _
    rw[mul_sum,←sum_add_distrib];apply sum_congr rfl;intro y _
    by_cases e:G.Adj x y
    · simp[e];ring
    · simp[e]
  have quadratic {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ)(s:ℚ):
    energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
      energy G f f+2*s*energy G f g+s^2*energy G g g:=by
    have left (h:V→ℚ):energy G (fun x=>f x+s*g x) h=energy G f h+s*energy G g h:=by
      calc _=energy G h (fun x=>f x+s*g x):=symmetric G _ _
           _=_:=by rw[linR,symmetric G h f,symmetric G h g]
    rw[linR,left f,left g,symmetric G g f];ring
  have monoR {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g h:V→ℚ)(hf:∀x,0≤ f x)(hg:∀x,g x≤ h x):
    energy G f g≤ energy G f h:=by
    unfold energy;apply sum_le_sum;intro x _;apply sum_le_sum;intro y _
    split_ifs;exact mul_le_mul_of_nonneg_left (hg y) (hf x);rfl
  have count {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](S T:Finset V):
      energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) :=by
    have one (x:V):(∑y:V,if G.Adj x y then mark T y else 0)=(#(T.filter (G.Adj x)):ℚ):=by
      calc _ = ∑y:V,if y∈T then (if G.Adj x y then (1:ℚ) else 0) else 0 := by
            apply sum_congr rfl;intro y _;by_cases e:G.Adj x y <;> by_cases k:y∈T <;> simp[e,k,mark]
           _ = _ := by rw[sum_guard,←sum_filter];simp
    unfold energy
    calc _ = ∑x:V,if x∈S then (#(T.filter (G.Adj x)):ℚ) else 0 :=by
            apply sum_congr rfl;intro x _
            by_cases h:x∈S
            · simp only[h,mark,↓reduceIte,one_mul];simpa [mark] using one x
            · simp [mark,h]
         _ = _ :=by rw[sum_guard,Nat.cast_sum]
  have internal {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](S:Finset V):
      energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ):=by
    rw[count,←OMA.R_Erdos128_erdos_128_R1.two_mul_induce];push_cast;rfl
  have no_edges {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](S T:Finset V)
      (h:∀x∈S,∀y∈T,¬G.Adj x y): energy G (mark S) (mark T)=0:=by
    rw[count];have hh:(∑x∈S,#(T.filter (G.Adj x)))=0:=by
      apply sum_eq_zero;intro x hx
      apply card_eq_zero.mpr;exact filter_eq_empty_iff.mpr (h x hx)
    rw[hh];simp
  have maxbound {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](A B C:Finset V)
      (hd:∀x∈C,G.degree x≤ A.card) (hBC:Disjoint B C):
      energy G (mark B) (mark C)+energy G (mark C) (mark C)≤(A.card:ℚ)*(C.card:ℚ):=by
    have eq:(fun (_:V)=>(1:ℚ))=mark (univ:Finset V):=by funext x;simp[mark]
    have z:=monoR G (mark C) (fun x=>mark B x+1*mark C x) (fun _=>1)
      (fun x=>by simp[mark];split_ifs <;> norm_num) (fun x=>by
        by_cases xb:x∈B
        · have xc:x∉C:=fun h=>Finset.disjoint_left.mp hBC xb h;simp[mark,xb,xc]
        · simp[mark,xb];split_ifs <;> norm_num)
    rw[linR,one_mul,eq,count G C univ]at z
    have bd:(∑x∈C,#((univ:Finset V).filter (G.Adj x)))≤ C.card*A.card:=by
      calc _ ≤ ∑_x∈C,A.card:=by
            apply sum_le_sum;intro x hx;rw[←G.neighborFinset_eq_filter,G.card_neighborFinset_eq_degree];exact hd x hx
           _ = _ :=by simp
    rw[symmetric G (mark B)];exact z.trans (by exact_mod_cast (mul_comm C.card A.card ▸ bd))
  let rootedPentagon {V:Type} (G:SimpleGraph V)(a:V):Prop:=
    ∃b c d e:V,[a,b,c,d,e].Nodup ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a
  have genuine {V:Type} (G:SimpleGraph V)(tri:G.CliqueFree 3){a b c d e:V}
      (ab:G.Adj a b)(bc:G.Adj b c)(cd:G.Adj c d)(de:G.Adj d e)(ea:G.Adj e a):rootedPentagon G a:=by
    classical
    have tr {u v w:V} (uv:G.Adj u v)(uw:G.Adj u w)(vw:G.Adj v w):False:=
      tri {u,v,w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨uv,uw,vw⟩)
    have ac:a≠c:=by rintro rfl;exact tr cd ea.symm de
    have ad:a≠d:=by rintro rfl;exact tr ab cd.symm bc
    have bd:b≠d:=by rintro rfl;exact tr ab ea.symm de
    have be:b≠e:=by rintro rfl;exact tr bc de.symm cd
    have ce:c≠e:=by rintro rfl;exact tr ab ea.symm bc
    refine ⟨b,c,d,e,?_,ab,bc,cd,de,ea⟩
    simp [ab.ne,bc.ne,cd.ne,de.ne,ea.symm.ne,ac,ad,bd,be,ce]
  let two {V:Type} (G:SimpleGraph V)(v:V):Set V:={y|∃x,G.Adj v x ∧ G.Adj x y}

  let extend {V:Type} [DecidableEq V] (C:Finset V)(f:(↥C)→ℚ)(x:V):ℚ:=if h:x∈C then f ⟨x,h⟩ else 0
  have sum_extend {V:Type} [Fintype V] [DecidableEq V] (C:Finset V)(f:(↥C)→ℚ): (∑x:V,extend C f x)=∑x:↥C,f x:=by
    calc _ = ∑x:V,if x∈C then extend C f x else 0:=by
            apply sum_congr rfl;intro x _;by_cases hx:x∈C <;> simp[extend,hx]
         _ = ∑x∈C,extend C f x:=sum_guard C _
         _ = ∑x:↥C,f x:=by rw[←sum_coe_sort C (extend C f)];simp[extend]
  have energy_extend {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](C:Finset V)(f g:(↥C)→ℚ):
      energy G (extend C f) (extend C g)=energy (G.induce (C:Set V)) f g:=by
    have inner (x:↥C):
      (∑y:V,if G.Adj x.val y then f x*extend C g y else 0)=
      ∑y:↥C,if (G.induce (C:Set V)).Adj x y then f x*g y else 0:=by
      let h:(↥C)→ℚ:=fun y=>if (G.induce (C:Set V)).Adj x y then f x*g y else 0
      rw[←sum_extend C h]
      apply sum_congr rfl;intro y _
      by_cases yc:y∈C <;> by_cases adj:G.Adj x.val y <;> simp[extend,h,yc,adj]
    unfold energy
    let row:(↥C)→ℚ:=fun x=>∑y:↥C,if (G.induce (C:Set V)).Adj x y then f x*g y else 0
    change _ = ∑x:↥C, row x
    rw[←sum_extend C row]
    apply sum_congr rfl;intro x _
    by_cases xc:x∈C
    · rw[show extend C f x=f ⟨x,xc⟩ by simp[extend,xc],show extend C row x=row ⟨x,xc⟩ by simp[extend,xc]]
      exact inner ⟨x,xc⟩
    · simp[extend,xc]
  have all_budget {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f:V→ℚ)(a:ℚ)(nf:∀v,0≤ f v)(deg:∀v,(G.degree v:ℚ)≤ a):
      energy G f (fun _=>1)≤ a*∑x:V,f x:=by
    have row (x:V):(∑y:V,if G.Adj x y then f x*(1:ℚ) else 0)=f x*(G.degree x:ℚ):=by
      simp only[mul_one];rw[←sum_filter,sum_const,nsmul_eq_mul,←G.neighborFinset_eq_filter,G.card_neighborFinset_eq_degree,mul_comm]
    unfold energy;rw[mul_sum]
    apply sum_le_sum;intro x _;rw[row,mul_comm (f x)];exact mul_le_mul_of_nonneg_right (deg x) (nf x)
  have away {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](A C:Finset V)(f:V→ℚ)
      (support:∀x,x∉C→ f x=0)(ac:∀x∈A,∀y∈C,¬G.Adj x y):energy G (mark A) f=0:=by
    unfold energy;apply sum_eq_zero;intro x _;apply sum_eq_zero;intro y _
    by_cases a:x∈A
    · by_cases c:y∈C
      · simp[ac x a y c]
      · simp[support y c]
    · simp[mark,a]
  have scaleR {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ)(s:ℚ):
      energy G f (fun x=>s*g x)=s*energy G f g:=by
    unfold energy;rw[mul_sum];apply sum_congr rfl;intro x _;rw[mul_sum];apply sum_congr rfl;intro y _
    by_cases adj:G.Adj x y
    · simp[adj];ring
    · simp[adj]
  have mixCost {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ)(s t:ℚ):
    energy G (fun x=>s*f x+t*g x) (fun x=>s*f x+t*g x)=
      s^2*energy G f f+2*s*t*energy G f g+t^2*energy G g g:=by
    have left (h:V→ℚ):energy G (fun x=>s*f x+t*g x) h=s*energy G f h+t*energy G g h:=by
      calc _ = energy G h (fun x=>s*f x+t*g x):=symmetric G _ _
           _ = _ :=by rw[linR,scaleR,symmetric G h f,symmetric G h g]
    rw[linR,scaleR,left f,left g,symmetric G g f];ring

  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L
  have mono_plan {V:Type} [Fintype V] {G:SimpleGraph V}[DecidableRel G.Adj]{n l m:ℚ}(h:halfPlan G n l)(hm:l≤ m):halfPlan G n m:=by
    obtain ⟨p,hb,hs,hq⟩:=h;exact ⟨p,hb,hs,hq.trans hm⟩
  have add_shore {V:Type} [DecidableEq V] (S C:Finset V)(disj:Disjoint S C)(f:V→ℚ)
      (floor:∀x,0≤ f x)(cap:∀x,f x≤ mark C x):
      ∀x,0≤ mark S x+f x ∧ mark S x+f x≤1:=by
    intro x;have flo:=floor x;have top:=cap x
    by_cases xs:x∈S
    · have xc:x∉C:=fun h=>Finset.disjoint_left.mp disj xs h
      simp[mark,xc] at top;have hx:f x=0:=le_antisymm top flo;simp[mark,xs,hx]
    · by_cases xc:x∈C <;> simp[mark,xc] at top <;> simp[mark,xs,flo] <;> linarith
  have nzmark {V:Type} [DecidableEq V] (S:Finset V)(x:V):0≤ mark S x:=by by_cases h:x∈S <;> simp[mark,h]
  have shore_plan {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](A C:Finset V)(disj:Disjoint A C)(f:V→ℚ)
      (lo:∀x,0≤ f x)(hi:∀x,f x≤ mark C x)(n:ℚ)(mass:(A.card:ℚ)+(∑x:V,f x)=n/2):
      halfPlan G n (energy G (mark A) (mark A)/2+energy G (mark A) f+energy G f f/2):=by
    refine ⟨fun x=>mark A x+f x,add_shore A C disj f lo hi,?_,?_⟩
    · rwa[sum_add_distrib,sum_mark]
    · have q:=quadratic G (mark A) f 1
      simp only[one_mul,one_pow,mul_one]at q;linarith
  have least_plan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj]{n l₁ l₂ l₃ u k:ℚ}
      (p₁:halfPlan G n l₁)(p₂:halfPlan G n l₂)(p₃:halfPlan G n l₃)
      (k₀:0≤ k)(k₁:0≤1-k)(bd:k*l₁+(1-k)*((l₂+l₃)/2)≤ u):halfPlan G n u:=by
    by_cases h:l₁≤ u
    · exact mono_plan p₁ h
    by_cases h₂:l₂≤ u
    · exact mono_plan p₂ h₂
    by_cases h₃:l₃≤ u
    · exact mono_plan p₃ h₃
    have t:min l₁ ((l₂+l₃)/2)>u:=lt_min (by linarith) (by linarith)
    have x:=mul_le_mul_of_nonneg_left (min_le_left l₁ ((l₂+l₃)/2)) k₀
    have y:=mul_le_mul_of_nonneg_left (min_le_right l₁ ((l₂+l₃)/2)) k₁
    exfalso;linarith only[t,x,y,bd]
  have both_plans {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](A B C:Finset V)
      (dA:Disjoint A C)(dB:Disjoint B C)(Ia:energy G (mark A) (mark A)=0)
      (Ib:energy G (mark B) (mark B)=0)(ac:∀x∈A,∀y∈C,¬G.Adj x y)
      (z w:V→ℚ)(nz:∀x,0≤ z x)(nw:∀x,0≤ w x)(tot:∀x,z x+w x=mark C x)
      (mz:(∑x:V,z x)=(C.card:ℚ)/2)(mw:(∑x:V,w x)=(C.card:ℚ)/2)
      (n k:ℚ)(k0:0≤ k)(s0:0≤1-2*k)
      (ma:(A.card:ℚ)+(C.card:ℚ)/2+(1-2*k)*(C.card:ℚ)/2=n/2)
      (mb:(B.card:ℚ)+k*(C.card:ℚ)=n/2)
      (degree:energy G (mark B) (mark C)+energy G (mark C) (mark C)≤(A.card:ℚ)*(C.card:ℚ))
      (cheap:energy G z z≤ energy G w w):
    halfPlan G n (4*k^2*(energy G z z/2)+(1-2*k)*k*(A.card:ℚ)*(C.card:ℚ)):=by
    let s:=1-2*k
    let v:V→ℚ:=fun x=>z x+s*w x
    have s1:s≤1:=by dsimp[s];linarith
    have v0 (x:V):0≤ v x:=add_nonneg (nz x) (mul_nonneg s0 (nw x))
    have v1 (x:V):v x≤ mark C x:=by dsimp[v];nlinarith only[tot x,mul_le_mul_of_nonneg_right s1 (nw x)]
    have av:=away G A C v (by
      intro x h;have h₁:=v0 x;have h₂:=v1 x;simp[mark,h]at h₂;linarith) ac
    have pm:=shore_plan G A C dA v v0 v1 n (by
      dsimp[v];rw[sum_add_distrib,←mul_sum,mz,mw];dsimp[s];linarith)
    rw[Ia,av]at pm
    have make (y y':V→ℚ)(fy:∀x,0≤ y x)(fy':∀x,0≤ y' x)(si:∀x,y x+y' x=mark C x)
        (mass:(∑x:V,y x)=(C.card:ℚ)/2):
        halfPlan G n (2*k*energy G (mark B) y+(2*k)^2*(energy G y y)/2):=by
      let j:V→ℚ:=fun x=>2*k*y x
      have hu:=shore_plan G B C dB j (fun x=>mul_nonneg (by linarith : 0≤2*k) (fy x)) (fun x=>by
        have mul:=mul_le_mul_of_nonneg_right (show 2*k≤1 by linarith) (fy x)
        dsimp[j];linarith only[si x,fy' x,mul]) n (by
          dsimp[j];rw[←mul_sum,mass];linarith)
      dsimp[j]at hu
      have sq:energy G j j=(2*k)^2*energy G y y:=by
        dsimp[j];rw[scaleR,symmetric G (fun x=>2*k*y x) y,scaleR];ring
      change halfPlan G n (energy G (mark B) (mark B)/2+energy G (mark B) (fun x=>2*k*y x)+energy G j j/2) at hu
      rw[Ib,sq,scaleR]at hu
      apply mono_plan hu; ring_nf; rfl
    have pz:=make z w nz nw tot mz
    have pw:=make w z nw nz (fun x=>by rw[add_comm];exact tot x) mw
    have total:(fun x=>z x+1*w x)=mark C:=by funext x;simpa only[one_mul] using tot x
    have q:=linR G (mark B) z w 1
    have r:=quadratic G z w 1
    rw[total]at q r
    have vg:=quadratic G z w s
    change energy G v v=_ at vg
    apply least_plan G pm pz pw (k:=2*k) (by linarith) s0
    have h:=policies (e:=energy G z z/2) (f:=energy G w w/2)
      (r:=energy G (mark C) (mark C)/2) (q:=energy G (mark B) (mark C))
      (a:=A.card) (c:=C.card) k0 s0 (by linarith) (by linarith)
    rw[vg];dsimp[s]
    simp only [one_mul,one_pow,mul_one] at q r
    rw[q,r]at h
    ring_nf at h ⊢;exact h

  have small_plan {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](A C:Finset V)(d:Disjoint A C)
      (Ia:energy G (mark A) (mark A)=0)(ac:∀x∈A,∀y∈C,¬G.Adj x y)
      (z:V→ℚ)(nz:∀x,0≤ z x)(cap:∀x,z x≤ mark C x)(mass:(∑x:V,z x)=(C.card:ℚ)/2)
      (n k:ℚ)(k0:0≤ k)(k1:k≤1)(ma:(A.card:ℚ)+k*(C.card:ℚ)/2=n/2):
      halfPlan G n (k^2*(energy G z z/2)):=by
    let v:V→ℚ:=fun x=>k*z x
    have v0 (x:V):0≤ v x:=mul_nonneg k0 (nz x)
    have v1 (x:V):v x≤ mark C x:=(show k*z x≤ z x by simpa only[one_mul] using mul_le_mul_of_nonneg_right k1 (nz x)).trans (cap x)
    have av:=away G A C v (by
      intro x h;have h₁:=v0 x;have h₂:=v1 x;simp[mark,h]at h₂;linarith) ac
    have pp:=shore_plan G A C d v v0 v1 n (by dsimp[v];rw[←mul_sum,mass];linarith)
    have vv:energy G v v=k^2*energy G z z:=by
      dsimp[v];rw[scaleR,symmetric G (fun x=>k*z x) z,scaleR];ring
    rw[Ia,av,vv]at pp;apply mono_plan pp;ring_nf;rfl
  have large_plan {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](S:Finset V)
      (Is:energy G (mark S) (mark S)=0)(n:ℚ)(npos:0<n)(big:n/2≤ S.card):halfPlan G n 0:=by
    let k:ℚ:=(n/2)/(S.card:ℚ)
    have sc:0<(S.card:ℚ):=by linarith
    have k0:0≤ k:=div_nonneg (by linarith) sc.le
    have k1:k≤1:=(div_le_one sc).2 big
    refine ⟨fun x=>k*mark S x,fun x=>by by_cases hx:x∈S <;> simp[mark,hx,k0,k1],?_,?_⟩
    · rw[←mul_sum,sum_mark];exact div_mul_cancel₀ _ sc.ne'
    · rw[scaleR,symmetric G (fun x=>k*mark S x) (mark S),scaleR,Is];ring_nf;rfl
  have complementary {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](C:Finset V)(f:(↥C)→ℚ)
      (box:∀x,0≤ f x ∧ f x≤1)(mass:(∑x:↥C,f x)=(C.card:ℚ)/2):
      ∃ z w:V→ℚ,(∀x,0≤ z x) ∧ (∀x,0≤ w x) ∧ (∀x,z x+w x=mark C x) ∧
         (∑x:V,z x)=(C.card:ℚ)/2 ∧ (∑x:V,w x)=(C.card:ℚ)/2 ∧
         energy G z z≤ energy G w w ∧ energy G z z≤ energy (G.induce (C:Set V)) f f:=by
    let z:=extend C f
    let w:=extend C (fun x=>1-f x)
    have nz(x:V):0≤ z x:=by dsimp[z,extend];split <;> rename_i h;exact (box _).1;rfl
    have nw(x:V):0≤ w x:=by dsimp[w,extend];split <;> rename_i h;linarith [(box ⟨x,h⟩).2];rfl
    have total(x:V): z x+w x=mark C x:=by by_cases h:x∈C <;> simp[z,w,extend,mark,h]
    have mz:(∑x:V,z x)=(C.card:ℚ)/2:=by dsimp[z];rwa[sum_extend]
    have mw:(∑x:V,w x)=(C.card:ℚ)/2:=by
      dsimp[w];rw[sum_extend C (fun y=>1-f y),sum_sub_distrib,mass];simp;ring
    have eg:energy G z z=energy (G.induce (C:Set V)) f f:=energy_extend G C f f
    by_cases ch:energy G z z≤ energy G w w
    · exact ⟨z,w,nz,nw,total,mz,mw,ch,eg.le⟩
    · have c₂:energy G w w≤ energy G z z:=by linarith
      exact ⟨w,z,nw,nz,fun x=>by rw[add_comm];exact total x,mw,mz,c₂,c₂.trans eg.le⟩

  let realHalf {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](γ:ℝ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=(Fintype.card V:ℚ)/2 ∧
     ((energy G p p/2:ℚ):ℝ)≤γ*(Fintype.card V:ℝ)^2
  have upgrade {V:Type} [Fintype V] {G:SimpleGraph V}[DecidableRel G.Adj]{γ:ℝ}{L:ℚ}
      (h:halfPlan G (Fintype.card V) L)(b:(L:ℝ)≤γ*(Fintype.card V:ℝ)^2):realHalf G γ:=by
    obtain ⟨p,hb,hm,he⟩:=h;exact ⟨p,hb,hm,(by exact_mod_cast he:((energy G p p/2:ℚ):ℝ)≤(L:ℝ)).trans b⟩
  have glue {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](A B C:Finset V)(γ:ℝ)(hγ:0≤γ)
   (sc:∀n a δ t:ℝ,0≤ a→0≤δ→0≤ t→ n=2*(a+δ)+2*t→ a*δ*t≤γ*(n^2-4*t^2)*(2*t+δ))
   (dA:Disjoint A C)(dB:Disjoint B C)(Ia:energy G (mark A) (mark A)=0)(Ib:energy G (mark B) (mark B)=0)
   (ac:∀x∈A,∀y∈C,¬G.Adj x y)(sz:A.card+B.card+C.card=Fintype.card V)
   (dg:∀x∈C,G.degree x≤ A.card)(nn:0<Fintype.card V)(rec:realHalf (G.induce (C:Set V)) γ):
   realHalf G γ:=by
    let n:ℚ:=Fintype.card V
    have n0:0<n:=by dsimp[n];exact_mod_cast nn
    have posG:0≤γ*(Fintype.card V:ℝ)^2:=by positivity
    by_cases ba:n/2≤ A.card
    · exact upgrade (large_plan G A Ia n n0 ba) (by simpa using posG)
    by_cases bb:n/2≤ B.card
    · exact upgrade (large_plan G B Ib n n0 bb) (by simpa using posG)
    obtain ⟨f,box,mf,cf⟩:=rec
    have cv:Fintype.card ((C:Set V))=C.card:=by exact Fintype.card_coe C
    rw[cv]at mf cf
    obtain ⟨z,w,nz,nw,total,mz,mw,cheap,cmp⟩:=complementary G C f box mf
    let e:=energy G z z/2
    have eb:(e:ℝ)≤γ*(C.card:ℝ)^2:=by
      apply le_trans _ cf;exact_mod_cast (show e≤ energy (G.induce (C:Set V)) f f/2 by exact div_le_div_of_nonneg_right cmp (by norm_num))
    let u:=n/2-(A.card:ℚ)
    let t:=n/2-(B.card:ℚ)
    have hu:0<u:=sub_pos.mpr (lt_of_not_ge ba)
    have ht:0<t:=sub_pos.mpr (lt_of_not_ge bb)
    have eq:(A.card:ℚ)+B.card+C.card=n:=by dsimp[n];exact_mod_cast sz
    have cs:(C.card:ℚ)=u+t:=by dsimp[u,t];linarith
    have cp:(0:ℚ)<C.card:=by linarith
    by_cases a:u≤ t
    · let k:=2*u/(C.card:ℚ)
      have k0:0≤ k:=div_nonneg (by positivity) cp.le
      have k1:k≤1:=(div_le_one cp).2 (by linarith)
      have kc:k*(C.card:ℚ)=2*u:=div_mul_cancel₀ _ cp.ne'
      have p:=small_plan G A C dA Ia ac z nz (fun x=>by linarith only[total x,nw x]) mz n k k0 k1
        (by dsimp[u]at kc;linarith)
      apply upgrade p
      change ((k^2*e:ℚ):ℝ)≤_
      push_cast
      have kcR:(k:ℝ)*(C.card:ℝ)=2*(u:ℝ):=by exact_mod_cast kc
      have nu:2*u≤ n:=by
        have ha:(0:ℚ)≤ A.card:=by positivity
        dsimp[u];linarith
      have nuR:2*(u:ℝ)≤(Fintype.card V:ℝ):=by dsimp[n]at nu;exact_mod_cast nu
      have uR:(0:ℝ)≤(u:ℝ):=by exact_mod_cast hu.le
      calc _ ≤ (k:ℝ)^2*(γ*(C.card:ℝ)^2):=mul_le_mul_of_nonneg_left eb (sq_nonneg _)
           _ = γ*(2*(u:ℝ))^2:=by rw[←kcR];ring
           _ ≤ _:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) nuR 2) hγ
    · let δ:=u-t
      let k:=t/(C.card:ℚ)
      have kp:k*(C.card:ℚ)=t:=div_mul_cancel₀ _ cp.ne'
      have k0:0≤ k:=div_nonneg ht.le cp.le
      have s0:0≤1-2*k:=by
        have bd:2*t≤ C.card:=by linarith
        have kk:t/(C.card:ℚ)≤1/2:=(div_le_iff₀ cp).2 (by linarith)
        dsimp[k];linarith
      have ma:(A.card:ℚ)+(C.card:ℚ)/2+(1-2*k)*(C.card:ℚ)/2=n/2:=by dsimp[u,t]at cs kp;nlinarith only[cs,kp]
      have mb:(B.card:ℚ)+k*(C.card:ℚ)=n/2:=by dsimp[t]at kp;linarith
      have p:=both_plans G A B C dA dB Ia Ib ac z w nz nw total mz mw n k k0 s0 ma mb (maxbound G A B C dg dB) cheap
      apply upgrade p
      change ((4*k^2*e+(1-2*k)*k*(A.card:ℚ)*(C.card:ℚ):ℚ):ℝ)≤_
      push_cast
      have kcR:(k:ℝ)*(C.card:ℝ)=(t:ℝ):=by exact_mod_cast kp
      have skR:(1-2*(k:ℝ))*(C.card:ℝ)=(δ:ℝ):=by
        exact_mod_cast (show (1-2*k)*(C.card:ℚ)=δ by dsimp[δ];nlinarith only[kp,cs])
      have coR:(C.card:ℝ)=2*(t:ℝ)+(δ:ℝ):=by exact_mod_cast (show (C.card:ℚ)=2*t+δ by dsimp[δ];linarith)
      have nR:(Fintype.card V:ℝ)=2*((A.card:ℝ)+(δ:ℝ))+2*(t:ℝ):=by
        exact_mod_cast (show n=2*((A.card:ℚ)+δ)+2*t by dsimp[δ,u];ring)
      have de:(0:ℝ)≤(δ:ℝ):=by exact_mod_cast (show (0:ℚ)≤δ by dsimp[δ];linarith)
      have tt:(0:ℝ)≤(t:ℝ):=by exact_mod_cast ht.le
      have bound:=sc _ _ _ _ (by positivity:0≤(A.card:ℝ)) de tt nR
      rw[←coR]at bound
      have cz:(0:ℝ)<C.card:=by exact_mod_cast cp
      have m:(1-2*(k:ℝ))*(k:ℝ)*(A.card:ℝ)*(C.card:ℝ)≤γ*((Fintype.card V:ℝ)^2-4*(t:ℝ)^2):=by
        apply (le_of_mul_le_mul_right _ cz)
        calc _ = (A.card:ℝ)*((1-2*(k:ℝ))*(C.card:ℝ))*((k:ℝ)*(C.card:ℝ)):=by ring
             _ = _:=by rw[skR,kcR]
             _ ≤ _:=bound
      calc _ ≤ 4*(k:ℝ)^2*(γ*(C.card:ℝ)^2)+(1-2*(k:ℝ))*(k:ℝ)*(A.card:ℝ)*(C.card:ℝ):=by
               exact add_le_add_left (mul_le_mul_of_nonneg_left eb (by positivity)) _
           _ = 4*γ*(t:ℝ)^2+(1-2*(k:ℝ))*(k:ℝ)*(A.card:ℝ)*(C.card:ℝ):=by rw[←kcR];ring
           _ ≤ _:=by linarith only[m]

  let noShort  {V:Type}(G:SimpleGraph V):Prop:=
   (∀v x y,G.Adj v x→ G.Adj v y→¬G.Adj x y) ∧
   (∀a b c d e,G.Adj a b→ G.Adj b c→ G.Adj c d→ G.Adj d e→¬G.Adj e a)
  let γ :ℝ:=(44+20*Real.sqrt 5)⁻¹
  have gamma_pos :0<γ:=by dsimp[γ];positivity
  have gamma_scalar  (n a δ t:ℝ)(a0:0≤ a)(d0:0≤δ)(t0:0≤ t)(hn:n=2*(a+δ)+2*t):
      a*δ*t≤γ*(n^2-4*t^2)*(2*t+δ):=by
    let D:ℝ:=44+20*Real.sqrt 5
    have p:0<D:=by dsimp[D];positivity
    have z:=golden_endgame a0 d0 t0 hn
    change D*a*δ*t≤_ at z
    have h:a*δ*t≤((n^2-4*t^2)*(2*t+δ))/D:=(le_div_iff₀ p).2 (by linarith only[z])
    simpa only[div_eq_mul_inv,γ,D,mul_assoc,mul_comm,mul_left_comm] using h
  have fractionAll  (N:ℕ) : ∀ (V:Type) [Fintype V] [DecidableEq V]
      (G:SimpleGraph V)[DecidableRel G.Adj],Fintype.card V=N→ noShort G→ realHalf G γ:=by
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro V _ _ G _ n short
      classical
      by_cases edge:∃x y,G.Adj x y
      swap
      · have zero (x y:V):¬G.Adj x y:=fun h=>edge ⟨x,y,h⟩
        refine ⟨fun _=>1/2,fun _=>by norm_num,?_,?_⟩
        · simp;ring
        · simp[energy,zero];exact mul_nonneg gamma_pos.le (sq_nonneg _)
      obtain ⟨x,y,xy⟩:=edge
      obtain ⟨v,_,hd⟩:=Finset.exists_max_image (univ:Finset V) (fun u=>G.degree u) ⟨x,mem_univ x⟩
      have maxd(w:V):G.degree w≤ G.degree v:=hd w (mem_univ w)
      let A:=G.neighborFinset v
      let B:Finset V:=(two G v).toFinset
      let C:Finset V:=(A∪B)ᶜ
      have Ba:A.card=G.degree v:=G.card_neighborFinset_eq_degree _
      have Ia:∀x∈A,∀y∈A,¬G.Adj x y:=fun x hx y hy => short.1 v x y ((G.mem_neighborFinset v x).mp hx) ((G.mem_neighborFinset v y).mp hy)
      have Ib:∀x∈B,∀y∈B,¬G.Adj x y:=by
        intro i hi j hj ij
        obtain ⟨a,va,ai⟩:i∈two G v:=by simpa only[B,Set.mem_toFinset] using hi
        obtain ⟨b,vb,bj⟩:j∈two G v:=by simpa only[B,Set.mem_toFinset] using hj
        exact short.2 v a i j b va ai ij bj.symm vb.symm
      have Dab:Disjoint A B:=by
        apply Finset.disjoint_left.mpr
        intro i hi hB
        obtain ⟨j,vj,ji⟩:i∈two G v:=by simpa only[B,Set.mem_toFinset] using hB
        exact short.1 v j i vj ((G.mem_neighborFinset v i).mp hi) ji
      have Dac:Disjoint A C:=by
        apply Finset.disjoint_left.mpr;intro i hi hc;exact (Finset.mem_compl.mp hc) (mem_union_left _ hi)
      have Dbc:Disjoint B C:=by
        apply Finset.disjoint_left.mpr;intro i hi hc;exact (Finset.mem_compl.mp hc) (mem_union_right _ hi)
      have size:A.card+B.card+C.card=Fintype.card V:=by
        rw[←card_union_of_disjoint Dab];exact Finset.card_add_card_compl _
      have ac:∀i∈A,∀j∈C,¬G.Adj i j:=by
        intro i hi j hj e
        have mem:j∈two G v:=⟨i,(G.mem_neighborFinset v i).mp hi,e⟩
        exact (Finset.disjoint_left.mp Dbc (by simpa only[B,Set.mem_toFinset] using mem)) hj
      have xp:0<(G.neighborFinset x).card:=Finset.card_pos.mpr ⟨y,(G.mem_neighborFinset x y).mpr xy⟩
      rw[G.card_neighborFinset_eq_degree]at xp
      have ap:0<A.card:=by rw[Ba];exact lt_of_lt_of_le xp (maxd x)
      have cv:Fintype.card ((C:Set V))=C.card:=Fintype.card_coe C
      have smaller:Fintype.card ((C:Set V))<N:=by omega
      have child:noShort (G.induce (C:Set V)):=⟨fun a b c=>short.1 a.val b.val c.val,fun a b c d e=>short.2 a.val b.val c.val d.val e.val⟩
      exact glue G A B C γ gamma_pos.le gamma_scalar Dac Dbc (no_edges G A A Ia) (no_edges G B B Ib) ac size
        (fun i _=>Ba.symm ▸ maxd i) (by omega) (ih _ smaller _ (G.induce (C:Set V)) rfl child)
  have finite  {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)(no5:∀v,¬rootedPentagon G v):
      ∃S:Finset V,S.card=Fintype.card V/2 ∧ ((G.induce (S:Set V)).edgeSet.ncard:ℝ)≤γ*(Fintype.card V:ℝ)^2:=by
    classical
    have sh:noShort G:=⟨fun v x y vx vy xy=>tri {v,x,y} (SimpleGraph.is3Clique_triple_iff.mpr ⟨vx,vy,xy⟩),
      fun a b c d e ab bc cd de ea=>no5 a (genuine G tri ab bc cd de ea)⟩
    obtain ⟨p,box,mass,cost⟩:=fractionAll _ V G rfl sh
    have pos:0≤ energy G p p:=by
      unfold energy;apply sum_nonneg;intro x _;apply sum_nonneg;intro y _;split_ifs
      · exact mul_nonneg (box x).1 (box y).1
      · rfl
    obtain ⟨S,hs,bd⟩:=round_to G p (energy G p p/2) (by linarith) box mass.ge (show energy G p p≤2*(energy G p p/2) by linarith)
    refine ⟨S,hs,?_⟩
    exact (by exact_mod_cast bd :((G.induce (S:Set V)).edgeSet.ncard:ℝ)≤((energy G p p/2:ℚ):ℝ)).trans cost

  have gamma88 :γ≤1/88:=by
    unfold γ
    have sq:(Real.sqrt 5)^2=5:=Real.sq_sqrt (by norm_num)
    have rt:=Real.sqrt_nonneg 5
    have ge:44≤20*Real.sqrt 5:=by
      by_contra! h
      have r:=mul_pos (sub_pos.mpr h) (show 0<44+20*Real.sqrt 5 by positivity)
      nlinarith only[sq,r]
    rw[inv_eq_one_div];exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have finite88  {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)(no5:∀v,¬rootedPentagon G v):
      ∃S:Finset V,S.card=Fintype.card V/2 ∧ 88*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
    obtain ⟨S,hs,bd⟩:=finite G tri no5
    have h:=bd.trans (mul_le_mul_of_nonneg_right gamma88 (sq_nonneg _))
    exact ⟨S,hs,by exact_mod_cast (show (88:ℝ)*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V:ℝ)^2 by linarith only[h])⟩
  let plan (R x y z:ℝ) : ℝ := (1/R)*y^2*(1-x)^2*z^2 + x*(1-x)*y*z*(1-z)/(4*(1+z))
  have bothD {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](A B C:Finset V)
      (dA:Disjoint A C)(dB:Disjoint B C)(Ia:energy G (mark A) (mark A)=0)
      (Ib:energy G (mark B) (mark B)=0)(ac:∀x∈A,∀y∈C,¬G.Adj x y)
      (z w:V→ℚ)(nz:∀x,0≤ z x)(nw:∀x,0≤ w x)(tot:∀x,z x+w x=mark C x)
      (mz:(∑x:V,z x)=(C.card:ℚ)/2)(mw:(∑x:V,w x)=(C.card:ℚ)/2)
      (n k D:ℚ)(k0:0≤ k)(s0:0≤1-2*k)
      (ma:(A.card:ℚ)+(C.card:ℚ)/2+(1-2*k)*(C.card:ℚ)/2=n/2)
      (mb:(B.card:ℚ)+k*(C.card:ℚ)=n/2)
      (degree:energy G (mark B) (mark C)+energy G (mark C) (mark C)≤ D*(C.card:ℚ))
      (cheap:energy G z z≤ energy G w w) : halfPlan G n (4*k^2*(energy G z z/2)+(1-2*k)*k*D*(C.card:ℚ)) := by
    let s:=1-2*k
    let v:V→ℚ:=fun x=>z x+s*w x
    have s1:s≤1:=by dsimp[s];linarith
    have v0 (x:V):0≤ v x:=add_nonneg (nz x) (mul_nonneg s0 (nw x))
    have v1 (x:V):v x≤ mark C x:=by dsimp[v];nlinarith only[tot x,mul_le_mul_of_nonneg_right s1 (nw x)]
    have av:=away G A C v (by
      intro x h;have h₁:=v0 x;have h₂:=v1 x;simp[mark,h]at h₂;linarith) ac
    have pm:=shore_plan G A C dA v v0 v1 n (by
      dsimp[v];rw[sum_add_distrib,←mul_sum,mz,mw];dsimp[s];linarith)
    rw[Ia,av]at pm
    have make (y y':V→ℚ)(fy:∀x,0≤ y x)(fy':∀x,0≤ y' x)(si:∀x,y x+y' x=mark C x)
        (mass:(∑x:V,y x)=(C.card:ℚ)/2):
        halfPlan G n (2*k*energy G (mark B) y+(2*k)^2*(energy G y y)/2):=by
      let j:V→ℚ:=fun x=>2*k*y x
      have hu:=shore_plan G B C dB j (fun x=>mul_nonneg (by linarith : 0≤2*k) (fy x)) (fun x=>by
        have mul:=mul_le_mul_of_nonneg_right (show 2*k≤1 by linarith) (fy x)
        dsimp[j];linarith only[si x,fy' x,mul]) n (by
          dsimp[j];rw[←mul_sum,mass];linarith)
      dsimp[j]at hu
      have sq:energy G j j=(2*k)^2*energy G y y:=by
        dsimp[j];rw[scaleR,symmetric G (fun x=>2*k*y x) y,scaleR];ring
      change halfPlan G n (energy G (mark B) (mark B)/2+energy G (mark B) (fun x=>2*k*y x)+energy G j j/2) at hu
      rw[Ib,sq,scaleR]at hu
      apply mono_plan hu; ring_nf; rfl
    have pz:=make z w nz nw tot mz
    have pw:=make w z nw nz (fun x=>by rw[add_comm];exact tot x) mw
    have total:(fun x=>z x+1*w x)=mark C:=by funext x;simpa only[one_mul] using tot x
    have q:=linR G (mark B) z w 1
    have r:=quadratic G z w 1
    rw[total]at q r
    have vg:=quadratic G z w s
    change energy G v v=_ at vg
    apply least_plan G pm pz pw (k:=2*k) (by linarith) s0
    have h:=policies (e:=energy G z z/2) (f:=energy G w w/2)
      (r:=energy G (mark C) (mark C)/2) (q:=energy G (mark B) (mark C))
      (a:=D) (c:=C.card) k0 s0 (by linarith) (by linarith)
    rw[vg];dsimp[s]
    simp only [one_mul,one_pow,mul_one] at q r
    rw[q,r]at h
    ring_nf at h ⊢;exact h
  let shore (n a b D ρ:ℝ) : ℝ := if b≤ a then ρ*(n-2*a)^2 else ρ*(n-2*b)^2 + D*(b-a)*(n/2-b)/(n-a-b)
  have fails {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](A B C DD:Finset V)(ρ τ:ℝ)(τ0:0≤τ)
   (dA:Disjoint A C)(dB:Disjoint B C)(Ia:energy G (mark A) (mark A)=0)(Ib:energy G (mark B) (mark B)=0)
   (ac:∀x∈A,∀y∈C,¬G.Adj x y)(sz:A.card+B.card+C.card=Fintype.card V)
   (dg:∀x∈C,G.degree x≤ DD.card)(nn:0<Fintype.card V)(rec:realHalf (G.induce (C:Set V)) ρ)
   (h:¬realHalf G τ) : (A.card:ℝ)<(Fintype.card V:ℝ)/2 ∧ (B.card:ℝ)<(Fintype.card V:ℝ)/2 ∧
     τ*(Fintype.card V:ℝ)^2 < shore (Fintype.card V) A.card B.card DD.card ρ := by
    let n:ℚ:=Fintype.card V
    have n0:0<n:=by dsimp[n];exact_mod_cast nn
    have posG:0≤τ*(Fintype.card V:ℝ)^2:=by positivity
    have ba:(A.card:ℚ)<n/2:=by
      by_contra! ba
      exact h (upgrade (large_plan G A Ia n n0 ba) (by simpa using posG))
    have bb:(B.card:ℚ)<n/2:=by
      by_contra! bb
      exact h (upgrade (large_plan G B Ib n n0 bb) (by simpa using posG))
    have baR:(A.card:ℝ)<(Fintype.card V:ℝ)/2:=by
      have hx:((A.card:ℚ):ℝ)<((n/2:ℚ):ℝ):=by exact_mod_cast ba
      simpa[n] using hx
    have bbR:(B.card:ℝ)<(Fintype.card V:ℝ)/2:=by
      have hx:((B.card:ℚ):ℝ)<((n/2:ℚ):ℝ):=by exact_mod_cast bb
      simpa[n] using hx
    refine ⟨baR,bbR,?_⟩
    by_contra! bound
    apply h
    obtain ⟨f,box,mf,cf⟩:=rec
    have cv:Fintype.card ((C:Set V))=C.card:=by exact Fintype.card_coe C
    rw[cv]at mf cf
    obtain ⟨z,w,nz,nw,total,mz,mw,cheap,cmp⟩:=complementary G C f box mf
    let e:=energy G z z/2
    have eb:(e:ℝ)≤ρ*(C.card:ℝ)^2:=by
      apply le_trans _ cf;exact_mod_cast (show e≤ energy (G.induce (C:Set V)) f f/2 by exact div_le_div_of_nonneg_right cmp (by norm_num))
    let u:=n/2-(A.card:ℚ)
    let t:=n/2-(B.card:ℚ)
    have hu:0<u:=sub_pos.mpr ba
    have ht:0<t:=sub_pos.mpr bb
    have eq:(A.card:ℚ)+B.card+C.card=n:=by dsimp[n];exact_mod_cast sz
    have cs:(C.card:ℚ)=u+t:=by dsimp[u,t];linarith
    have cp:(0:ℚ)<C.card:=by linarith
    have csR:(C.card:ℝ)=(Fintype.card V:ℝ)-A.card-B.card:=by
      have : (A.card:ℝ)+B.card+C.card=Fintype.card V :=by exact_mod_cast sz
      linarith
    have tR:(t:ℝ)=(Fintype.card V:ℝ)/2-B.card:=by dsimp[t,n];push_cast;rfl
    have uR:(u:ℝ)=(Fintype.card V:ℝ)/2-A.card:=by dsimp[u,n];push_cast;rfl
    by_cases a:u≤ t
    · have cmpR:(B.card:ℝ)≤ A.card:=by exact_mod_cast (show (B.card:ℚ)≤ A.card by dsimp[u,t]at a;linarith)
      simp only[shore,if_pos cmpR]at bound
      let k:=2*u/(C.card:ℚ)
      have k0:0≤ k:=div_nonneg (by positivity) cp.le
      have k1:k≤1:=(div_le_one cp).2 (by linarith)
      have kc:k*(C.card:ℚ)=2*u:=div_mul_cancel₀ _ cp.ne'
      have p:=small_plan G A C dA Ia ac z nz (fun x=>by linarith only[total x,nw x]) mz n k k0 k1
        (by dsimp[u]at kc;linarith)
      apply upgrade p
      change ((k^2*e:ℚ):ℝ)≤_
      push_cast
      have kcR:(k:ℝ)*(C.card:ℝ)=2*(u:ℝ):=by exact_mod_cast kc
      calc _ ≤ (k:ℝ)^2*(ρ*(C.card:ℝ)^2):=mul_le_mul_of_nonneg_left eb (sq_nonneg _)
           _ = ρ*(2*(u:ℝ))^2:=by rw[←kcR];ring
           _ = _ := by rw[uR];ring
           _ ≤ _ :=bound
    · have cmR:¬(B.card:ℝ)≤ A.card:=by
        intro c
        have sq:(B.card:ℚ)≤ A.card:=by exact_mod_cast c
        exact a (by dsimp[u,t];linarith)
      simp only[shore,if_neg cmR]at bound
      let k:=t/(C.card:ℚ)
      have kp:k*(C.card:ℚ)=t:=div_mul_cancel₀ _ cp.ne'
      have k0:0≤ k:=div_nonneg ht.le cp.le
      have s0:0≤1-2*k:=by
        have bd:2*t≤ C.card:=by linarith
        have kk:t/(C.card:ℚ)≤1/2:=(div_le_iff₀ cp).2 (by linarith)
        dsimp[k];linarith
      have ma:(A.card:ℚ)+(C.card:ℚ)/2+(1-2*k)*(C.card:ℚ)/2=n/2:=by dsimp[u,t]at cs kp;nlinarith only[cs,kp]
      have mb:(B.card:ℚ)+k*(C.card:ℚ)=n/2:=by dsimp[t]at kp;linarith
      have p:=bothD G A B C dA dB Ia Ib ac z w nz nw total mz mw n k DD.card k0 s0 ma mb (maxbound G DD B C dg dB) cheap
      apply upgrade p
      change ((4*k^2*e+(1-2*k)*k*(DD.card:ℚ)*(C.card:ℚ):ℚ):ℝ)≤_
      push_cast
      have kcR:(k:ℝ)*(C.card:ℝ)=(t:ℝ):=by exact_mod_cast kp
      have skR:(1-2*(k:ℝ))*(C.card:ℝ)=(B.card:ℝ)-A.card:=by
        exact_mod_cast (show (1-2*k)*(C.card:ℚ)=(B.card:ℚ)-A.card by dsimp[u,t]at cs kp;nlinarith only[kp,cs])
      have cz:(0:ℝ)<C.card:=by exact_mod_cast cp
      have id:(1-2*(k:ℝ))*(k:ℝ)*(DD.card:ℝ)*(C.card:ℝ)=(DD.card:ℝ)*((B.card:ℝ)-A.card)*(t:ℝ)/(C.card:ℝ):=by
        apply (eq_div_iff cz.ne').2
        calc _ = (DD.card:ℝ)*((1-2*(k:ℝ))*(C.card:ℝ))*((k:ℝ)*(C.card:ℝ)):=by ring
             _ = _ :=by rw[skR,kcR]
      calc _ ≤ 4*(k:ℝ)^2*(ρ*(C.card:ℝ)^2)+(1-2*(k:ℝ))*(k:ℝ)*(DD.card:ℝ)*(C.card:ℝ):=
                 add_le_add_left (mul_le_mul_of_nonneg_left eb (by positivity)) _
           _ = 4*ρ*(t:ℝ)^2+(DD.card:ℝ)*((B.card:ℝ)-A.card)*(t:ℝ)/(C.card:ℝ):=by rw[id,←kcR];ring
           _ = _ :=by rw[tR,csR];ring
           _ ≤ _ :=bound
  let rootedHeptagon {V:Type} (G:SimpleGraph V)(a:V) : Prop := ∃b c d e f g:V,[a,b,c,d,e,f,g].Nodup ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e f ∧ G.Adj f g ∧ G.Adj g a
  let noSevenWalk {V:Type} (G:SimpleGraph V)(a:V) : Prop := ∀ b c d e f g:V,G.Adj a b→ G.Adj b c→ G.Adj c d→ G.Adj d e→ G.Adj e f→ G.Adj f g→¬G.Adj g a
  have sevenWalk {V:Type} (G:SimpleGraph V)(sh:noShort G)(v:V)(nh:¬rootedHeptagon G v) : noSevenWalk G v := by
    intro b c d e f g vb bc cd de ef fg gv
    apply nh
    have n01:v≠b:=vb.ne
    have n02:v≠c:=by intro he;subst c;exact sh.2 _ _ _ _ _ cd de ef fg gv
    have n03:v≠d:=by intro he;subst d;exact sh.1 _ _ _ vb cd.symm bc
    have n04:v≠e:=by intro he;subst e;exact sh.1 _ _ _ ef gv.symm fg
    have n05:v≠f:=by intro he;subst f;exact sh.2 _ _ _ _ _ vb bc cd de ef
    have n06:v≠g:=gv.symm.ne
    have n12:b≠c:=bc.ne
    have n13:b≠d:=by intro he;subst d;exact sh.2 _ _ _ _ _ de ef fg gv vb
    have n14:b≠e:=by intro he;subst e;exact sh.1 _ _ _ bc de.symm cd
    have n15:b≠f:=by intro he;subst f;exact sh.1 _ _ _ fg vb.symm gv
    have n16:b≠g:=by intro he;subst g;exact sh.2 _ _ _ _ _ bc cd de ef fg
    have n23:c≠d:=cd.ne
    have n24:c≠e:=by intro he;subst e;exact sh.2 _ _ _ _ _ ef fg gv vb bc
    have n25:c≠f:=by intro he;subst f;exact sh.1 _ _ _ cd ef.symm de
    have n26:c≠g:=by intro he;subst g;exact sh.1 _ _ _ gv bc.symm vb
    have n34:d≠e:=de.ne
    have n35:d≠f:=by intro he;subst f;exact sh.2 _ _ _ _ _ fg gv vb bc cd
    have n36:d≠g:=by intro he;subst g;exact sh.1 _ _ _ de fg.symm ef
    have n45:e≠f:=ef.ne
    have n46:e≠g:=by intro he;subst g;exact sh.2 _ _ _ _ _ gv vb bc cd de
    have n56:f≠g:=fg.ne
    refine ⟨b,c,d,e,f,g,?_,vb,bc,cd,de,ef,fg,gv⟩
    simp[n01,n02,n03,n04,n05,n06,n12,n13,n14,n15,n16,n23,n24,n25,n26,n34,n35,n36,n45,n46,n56]
  let three {V:Type} (G:SimpleGraph V)(v z:V) : Prop := ∃x y:V,G.Adj v x ∧ G.Adj x y ∧ G.Adj y z
  have uniform_bound {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](DD:Finset V)(md:∀x,G.degree x≤ DD.card)(τ:ℝ)
      (bound:(DD.card:ℝ)*(Fintype.card V:ℝ)/8 ≤ τ*(Fintype.card V:ℝ)^2) : realHalf G τ := by
    let p:V→ℚ:= fun _=>1/2
    have pmark:p=fun x=>(1/2:ℚ)*mark (univ:Finset V) x:=by funext x;simp[p,mark]
    have db:=maxbound G DD ∅ (univ:Finset V) (fun x _=>md x) (by simp)
    have empty:energy G (mark (∅:Finset V)) (mark univ)=0:=no_edges G _ _ (by simp)
    rw[empty,zero_add,card_univ]at db
    have en:energy G p p=(1/2:ℚ)^2*energy G (mark univ) (mark univ):=by
      rw[pmark,scaleR,symmetric G (fun x=>(1/2:ℚ)*mark univ x) (mark univ),scaleR];ring
    refine ⟨p,fun _=>by dsimp[p];norm_num,by simp[p];ring,?_⟩
    have c:((energy G p p/2:ℚ):ℝ) ≤ (((DD.card:ℚ)*(Fintype.card V:ℚ)/8:ℚ):ℝ):=by
      exact_mod_cast (show energy G p p/2≤(DD.card:ℚ)*(Fintype.card V:ℚ)/8 by rw[en];linarith only[db])
    push_cast at c ⊢;exact c.trans bound
  have neighbor_fails {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](A B DD:Finset V)(ρ τ:ℝ)(τ0:0≤τ)
      (ia:∀x∈A,∀y∈A,¬G.Adj x y)(ib:∀x∈B,∀y∈B,¬G.Adj x y)(dis:Disjoint A B)
      (cl:∀x∈A,∀y,G.Adj x y→ y∈B)(hd:∀x,G.degree x≤ DD.card)(ap:0<A.card)
      (rec:∀C:Finset V,C.card<Fintype.card V→ realHalf (G.induce (C:Set V)) ρ)(h:¬realHalf G τ) : (A.card:ℝ)<(Fintype.card V:ℝ)/2 ∧ (B.card:ℝ)<(Fintype.card V:ℝ)/2 ∧
     τ*(Fintype.card V:ℝ)^2<shore (Fintype.card V) A.card B.card DD.card ρ := by
    let C:Finset V:=(A∪B)ᶜ
    have da:Disjoint A C:=by apply Finset.disjoint_left.mpr;intro x hx h;exact (Finset.mem_compl.mp h) (mem_union_left _ hx)
    have db:Disjoint B C:=by apply Finset.disjoint_left.mpr;intro x hx h;exact (Finset.mem_compl.mp h) (mem_union_right _ hx)
    have sz:A.card+B.card+C.card=Fintype.card V:=by rw[←card_union_of_disjoint dis];exact Finset.card_add_card_compl _
    exact fails G A B C DD ρ τ τ0 da db (no_edges G _ _ ia) (no_edges G _ _ ib)
      (fun x hx y hy xy=>Finset.disjoint_left.mp db (cl x hx y xy) hy) sz (fun x _=>hd x) (by omega) (rec C (by omega)) h
  have counter_data {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](v:V)(hd:∀x,G.degree x≤ G.degree v)(sh:noShort G)(local7:noSevenWalk G v)
      (ρ τ:ℝ)(τ0:0≤τ)(rec:∀C:Finset V,C.card<Fintype.card V→ realHalf (G.induce (C:Set V)) ρ)(h:¬realHalf G τ) : ∃D A B:ℝ,0<D ∧ 0≤ A ∧ 0≤ B ∧ τ*(Fintype.card V:ℝ)^2 < D*(Fintype.card V:ℝ)/8 ∧
      D<(Fintype.card V:ℝ)/2 ∧ A<(Fintype.card V:ℝ)/2 ∧ B<(Fintype.card V:ℝ)/2 ∧
      τ*(Fintype.card V:ℝ)^2<shore (Fintype.card V) D A D ρ ∧ τ*(Fintype.card V:ℝ)^2<shore (Fintype.card V) A B D ρ := by
    classical
    let D:=G.neighborFinset v
    have dD:D.card=G.degree v:=G.card_neighborFinset_eq_degree _
    have mD:∀x,G.degree x≤ D.card:=by intro x;rw[dD];exact hd x
    have uni:τ*(Fintype.card V:ℝ)^2 < (D.card:ℝ)*(Fintype.card V:ℝ)/8:=by
      by_contra! p;exact h (uniform_bound G D mD τ p)
    have dp:0<D.card:=by
      by_contra! k
      have ze :D.card=0:=by omega
      rw[ze]at uni;simp only[Nat.cast_zero,zero_mul,zero_div]at uni
      exact (not_lt_of_ge (mul_nonneg τ0 (sq_nonneg _))) uni
    let A:Finset V:=(two G v).toFinset
    let B:Finset V:=univ.filter (three G v)
    have ai (x:V): x∈A ↔ x∈two G v:=by simp[A]
    have bi (x:V): x∈B ↔ three G v x:=by simp[B]
    have dne(x:V): x∈D ↔ G.Adj v x:=G.mem_neighborFinset v x
    have iD:∀x∈D,∀y∈D,¬G.Adj x y:=fun x hx y hy=>sh.1 v x y ((dne x).1 hx) ((dne y).1 hy)
    have iA:∀x∈A,∀y∈A,¬G.Adj x y:=by
      intro x hx y hy xy;obtain ⟨i,vi,ix⟩:x∈two G v:=(ai _).1 hx;obtain ⟨j,vj,jy⟩:y∈two G v:=(ai _).1 hy
      exact sh.2 v i x y j vi ix xy jy.symm vj.symm
    have iB:∀x∈B,∀y∈B,¬G.Adj x y:=by
      intro x hx y hy xy;obtain ⟨i,j,vi,ij,jx⟩:three G v x:=(bi _).1 hx;obtain ⟨l,k,vl,lk,ky⟩:three G v y:=(bi _).1 hy
      exact local7 i j x y k l vi ij jx xy ky.symm lk.symm vl.symm
    have da:Disjoint D A:=by
      apply Finset.disjoint_left.mpr;intro x hx ha;obtain ⟨j,vj,jx⟩:x∈two G v:=(ai _).1 ha
      exact sh.1 v j x vj ((dne x).1 hx) jx
    have ab:Disjoint A B:=by
      apply Finset.disjoint_left.mpr;intro x hx hb;obtain ⟨i,vi,ix⟩:x∈two G v:=(ai _).1 hx
      obtain ⟨j,k,vj,jk,kx⟩:three G v x:=(bi _).1 hb;exact sh.2 v i x k j vi ix kx.symm jk.symm vj.symm
    have ca:∀x∈D,∀y,G.Adj x y→ y∈A:=fun x hx y xy=>(ai _).2 ⟨x,(dne x).1 hx,xy⟩
    have cb:∀x∈A,∀y,G.Adj x y→ y∈B:=by
      intro x hx y xy;obtain ⟨i,vi,ix⟩:x∈two G v:=(ai _).1 hx;exact (bi _).2 ⟨i,x,vi,ix,xy⟩
    have ap:0<A.card:=by
      obtain ⟨u,hu⟩:=Finset.card_pos.mp dp
      exact Finset.card_pos.mpr ⟨v,ca u hu v ((dne u).1 hu).symm⟩
    have f:=neighbor_fails G D A D ρ τ τ0 iD iA da ca mD dp rec h
    have g:=neighbor_fails G A B D ρ τ τ0 iA iB ab cb mD ap rec h
    exact ⟨D.card,A.card,B.card,by exact_mod_cast dp,by positivity,by positivity,uni,f.1,f.2.1,g.2.1,f.2.2,g.2.2⟩
  have scaled {n D a b R:ℝ}(nr:0<n)(dD:2*D<n)(ha:2*a<n)(hb:2*b<n)(ab:a<b)(rp:0<R) : shore n a b D (1/R) = n^2 * plan R (2*D/n) ((n-2*a)/(n-2*D)) ((n-2*b)/(n-2*a)) := by
    have p:0<n-2*D:=by linarith
    have s:0<n-2*a:=by linarith
    have t:0<n-2*b:=by linarith
    have c:0<n-a-b:=by linarith
    have e:0<1+(n-2*b)/(n-2*a):=by positivity
    simp only [shore,if_neg (not_le_of_gt ab)]
    dsimp only [plan]
    field_simp [rp.ne',nr.ne',p.ne',s.ne',c.ne',e.ne']
    ring
  have numeric {n D a b K R h:ℝ}(nr:0<n)(rp:0<R)
      (_dD:D<n/2)(ha:a<n/2)(hb:b<n/2)(lo:h*n≤2*D)
      (dc:(1/R)*(n-2*D)^2≤(1/K)*n^2)
      (cover:∀x y z:ℝ,h≤ x→ x≤1→0≤ y→ y≤1→0≤ z→ z≤1→
         plan R x 1 y≤1/K ∨ plan R x y z≤1/K)
      (one:(1/K)*n^2<shore n D a D (1/R))(two:(1/K)*n^2<shore n a b D (1/R)) : False := by
    have da:D<a:=by
      by_contra! hda
      simp only [shore,if_pos hda]at one
      exact (not_lt_of_ge dc) one
    have ab:a<b:=by
      by_contra! hba
      simp only [shore,if_pos hba]at two
      have e:(n-2*a)^2≤(n-2*D)^2:=pow_le_pow_left₀ (by linarith) (by linarith) 2
      exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left e (by positivity)).trans dc)) two
    let x:=2*D/n
    let y:=(n-2*a)/(n-2*D)
    let z:=(n-2*b)/(n-2*a)
    have dp:0<n-2*D:=by linarith
    have ap:0<n-2*a:=by linarith
    have bp:0<n-2*b:=by linarith
    have hx:h≤ x:=(le_div_iff₀ nr).2 lo
    have x1:x≤1:=(div_le_one nr).2 (by linarith)
    have y0:0≤ y:=div_nonneg ap.le dp.le
    have z0:0≤ z:=div_nonneg bp.le ap.le
    have y1:y≤1:=(div_le_one dp).2 (by linarith)
    have z1:z≤1:=(div_le_one ap).2 (by linarith)
    have o:=scaled nr (show 2*D<n by linarith) (show 2*D<n by linarith) (show 2*a<n by linarith) da rp
    rw[div_self dp.ne']at o
    have t:=scaled nr (show 2*D<n by linarith) (show 2*a<n by linarith) (show 2*b<n by linarith) ab rp
    rcases cover x y z hx x1 y0 y1 z0 z1 with l|r
    · change plan R (2*D/n) 1 ((n-2*a)/(n-2*D))≤1/K at l
      rw[o]at one
      have m:=mul_le_mul_of_nonneg_left l (sq_nonneg n)
      linarith only[one,m]
    · change plan R (2*D/n) ((n-2*a)/(n-2*D)) ((n-2*b)/(n-2*a))≤1/K at r
      rw[t]at two
      have m:=mul_le_mul_of_nonneg_left r (sq_nonneg n)
      linarith only[two,m]
  have increase {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj]{s t:ℝ}(p:realHalf G s)(h:s≤ t) : realHalf G t := by
    obtain ⟨x,hx,m,e⟩:=p
    exact ⟨x,hx,m,e.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))⟩
  have shortOf {V:Type} (G:SimpleGraph V)(tri:G.CliqueFree 3)(no5:∀v,¬rootedPentagon G v) : noShort G := by
    classical
    exact ⟨fun v x y vx vy xy=>tri {v,x,y} (SimpleGraph.is3Clique_triple_iff.mpr ⟨vx,vy,xy⟩),
      fun a b c d e ab bc cd de ea=>no5 a (genuine G tri ab bc cd de ea)⟩
  have inheritShort {V:Type} (G:SimpleGraph V)(C:Set V)(s:noShort G) : noShort (G.induce C) := ⟨fun a b c=>s.1 a.val b.val c.val,fun a b c d e=>s.2 a.val b.val c.val d.val e.val⟩
  have inheritSeven {V:Type} (G:SimpleGraph V)(C:Set V)(s:∀v,noSevenWalk G v) : ∀w,noSevenWalk (G.induce C) w := fun a b c d e f g=>s a.val b.val c.val d.val e.val f.val g.val
  have frac117 {V:Type} [Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](v:V)(hd:∀x,G.degree x≤ G.degree v)(short:noShort G)(no7:noSevenWalk G v) : realHalf G (1/117) := by
    classical
    by_contra f
    have rc (C:Finset V)(_lt:C.card<Fintype.card V):realHalf (G.induce (C:Set V)) (1/88):=
      increase _ (fractionAll _ _ _ rfl (inheritShort G (C:Set V) short)) gamma88
    obtain ⟨D,a,b,dp,_,_,uni,dD,da,db,one,two⟩:=counter_data G v hd short no7 (1/88) (1/117) (by norm_num) rc f
    let n:ℝ:=Fintype.card V
    change (1/117)*n^2<D*n/8 at uni
    change D<n/2 at dD
    have np:0<n:=by linarith
    have low: (16/117)*n≤2*D:=by
      apply le_of_mul_le_mul_right _ np
      nlinarith only[uni]
    have t:0≤ n-2*D:=by linarith
    have s:n-2*D ≤ (101/117)*n:=by linarith only[low]
    have sq:=pow_le_pow_left₀ t s 2
    have dec:(1/88)*(n-2*D)^2≤(1/117)*n^2:=by nlinarith only[sq,sq_nonneg n]
    exact numeric np (by norm_num) dD da db low dec either117 one two
  have frac122all (N:ℕ) : ∀ (V:Type)[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj],
      Fintype.card V=N→ noShort G→ (∀v,noSevenWalk G v)→ realHalf G (1/122) := by
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro V _ _ G _ nv short all7
      classical
      by_cases ne:Nonempty V
      swap
      · exact uniform_bound G ∅ (fun x=>False.elim (ne ⟨x⟩)) _ (by simp)
      let x:=Classical.choice ne
      obtain ⟨v,_,hv⟩:=Finset.exists_max_image (univ:Finset V) (fun u=>G.degree u) ⟨x,mem_univ x⟩
      have hd(w:V):G.degree w≤ G.degree v:=hv w (mem_univ w)
      have rc (C:Finset V)(lt:C.card<Fintype.card V):realHalf (G.induce (C:Set V)) (1/122):=by
        have size:Fintype.card ((C:Set V))=C.card:=Fintype.card_coe C
        exact ih _ (by omega) _ _ size (inheritShort _ _ short) (inheritSeven _ _ all7)
      by_contra f
      obtain ⟨D,a,b,dp,_,_,_,dD,da,db,one,two⟩:=counter_data G v hd short (all7 v) (1/122) (1/122) (by norm_num) rc f
      let n:ℝ:=Fintype.card V
      change D<n/2 at dD
      have np:0<n:=by linarith
      have low:0*n≤2*D:=by linarith
      have dec:(1/122)*(n-2*D)^2≤(1/122)*n^2:=by
        have t:=pow_le_pow_left₀ (show 0≤ n-2*D by linarith) (show n-2*D≤ n by linarith) 2
        linarith only[t]
      exact numeric np (by norm_num) dD da db low dec either122 one two
  have actual {V:Type} [Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](K:ℕ)(kp:0<K)(p:realHalf G (1/(K:ℝ))) : ∃S:Finset V,S.card=Fintype.card V/2 ∧ K*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
    obtain ⟨x,hx,m,bd⟩:=p
    have pos:0≤ energy G x x:=by
      unfold energy;apply sum_nonneg;intro u _;apply sum_nonneg;intro v _;split_ifs
      · exact mul_nonneg (hx u).1 (hx v).1
      · rfl
    obtain ⟨S,hs,qe⟩:=round_to G x (energy G x x/2) (by linarith) hx m.ge (show energy G x x≤2*(energy G x x/2) by linarith)
    have er:((G.induce (S:Set V)).edgeSet.ncard:ℝ)≤((energy G x x/2:ℚ):ℝ):=by exact_mod_cast qe
    have de:((G.induce (S:Set V)).edgeSet.ncard:ℝ)≤(Fintype.card V:ℝ)^2/K:=by
      rw[div_eq_mul_inv,mul_comm];simpa only[one_div] using er.trans bd
    have r:=(le_div_iff₀ (by exact_mod_cast kp : (0:ℝ)<K)).1 de
    exact ⟨S,hs,by exact_mod_cast (mul_comm (K:ℝ) _ ▸ r)⟩
  have finite117 {V:Type} [Fintype V](G:SimpleGraph V)(v:V)(tri:G.CliqueFree 3)(no5:∀u,¬rootedPentagon G u)
      (hd:∀u,(G.neighborSet u).ncard≤(G.neighborSet v).ncard)(no7:¬rootedHeptagon G v) : ∃S:Finset V,S.card=Fintype.card V/2 ∧ 117*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
    classical
    have dg (u:V):(G.neighborSet u).ncard=G.degree u:=by
      calc _ = ((G.neighborFinset u:Finset V):Set V).ncard:=congrArg (fun S:Set V=>S.ncard) (G.coe_neighborFinset u).symm
           _ = _ :=by rw[Set.ncard_coe_finset,G.card_neighborFinset_eq_degree]
    have d(u:V):G.degree u≤ G.degree v:=by simpa only[dg] using hd u
    have sh:=shortOf G tri no5
    exact actual _ 117 (by norm_num) (frac117 G v d sh (sevenWalk G sh v no7))
  have finite122 {V:Type} [Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)(no5:∀u,¬rootedPentagon G u)(no7:∀u,¬rootedHeptagon G u) : ∃S:Finset V,S.card=Fintype.card V/2 ∧ 122*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
    classical
    have sh:=shortOf G tri no5
    exact actual _ 122 (by norm_num) (frac122all _ _ G rfl sh (fun v=>sevenWalk G sh v (no7 v)))
  have oneFails {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](v:V)(hd:∀x,G.degree x≤ G.degree v)(sh:noShort G)(bad:¬realHalf G (1/98)) : ∃A:ℝ,0≤ A ∧ (G.degree v:ℝ)*(Fintype.card V:ℝ)/8 >(1/98)*(Fintype.card V:ℝ)^2 ∧
        (G.degree v:ℝ)<(Fintype.card V:ℝ)/2 ∧ A<(Fintype.card V:ℝ)/2 ∧
        (1/98)*(Fintype.card V:ℝ)^2<shore (Fintype.card V) (G.degree v) A (G.degree v) (1/88) := by
    classical
    let D:=G.neighborFinset v
    have dD:D.card=G.degree v:=G.card_neighborFinset_eq_degree _
    have mD:∀x,G.degree x≤ D.card:=by intro x;rw[dD];exact hd x
    have uni:(1/98)*(Fintype.card V:ℝ)^2 < (D.card:ℝ)*(Fintype.card V:ℝ)/8:=by
      by_contra! p;exact bad (uniform_bound G D mD (1/98) p)
    have dp:0<D.card:=by
      by_contra! k
      have ze :D.card=0:=by omega
      rw[ze]at uni;simp only[Nat.cast_zero,zero_mul,zero_div]at uni
      exact (not_lt_of_ge (by positivity)) uni
    let A:Finset V:=(two G v).toFinset
    have ai (x:V): x∈A ↔ x∈two G v:=by simp[A]
    have dne(x:V): x∈D ↔ G.Adj v x:=G.mem_neighborFinset v x
    have iD:∀x∈D,∀y∈D,¬G.Adj x y:=fun x hx y hy=>sh.1 v x y ((dne x).1 hx) ((dne y).1 hy)
    have iA:∀x∈A,∀y∈A,¬G.Adj x y:=by
      intro x hx y hy xy;obtain ⟨i,vi,ix⟩:x∈two G v:=(ai _).1 hx;obtain ⟨j,vj,jy⟩:y∈two G v:=(ai _).1 hy
      exact sh.2 v i x y j vi ix xy jy.symm vj.symm
    have da:Disjoint D A:=by
      apply Finset.disjoint_left.mpr;intro x hx ha;obtain ⟨j,vj,jx⟩:x∈two G v:=(ai _).1 ha
      exact sh.1 v j x vj ((dne x).1 hx) jx
    have ca:∀x∈D,∀y,G.Adj x y→ y∈A:=fun x hx y xy=>(ai _).2 ⟨x,(dne x).1 hx,xy⟩
    have rc (C:Finset V)(_lt:C.card<Fintype.card V):realHalf (G.induce (C:Set V)) (1/88):=
      increase _ (fractionAll _ _ _ rfl (inheritShort G (C:Set V) sh)) gamma88
    have f:=neighbor_fails G D A D (1/88) (1/98) (by norm_num) iD iA da ca mD dp rc bad
    rw[dD]at uni f
    exact ⟨A.card,by positivity,uni,f.1,f.2.1,f.2.2⟩
  have fracDegree98 {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](v:V)(hd:∀x,G.degree x≤ G.degree v)(sh:noShort G)
      (range:20*G.degree v≤3*Fintype.card V ∨ 8*Fintype.card V≤25*G.degree v) : realHalf G (1/98) := by
    by_contra bad
    obtain ⟨A,A0,uni,dD,dA,one⟩:=oneFails G v hd sh bad
    let n:ℝ:=Fintype.card V
    let D:ℝ:=G.degree v
    change (1/98)*n^2<D*n/8 at uni;change D<n/2 at dD;change A<n/2 at dA;change (1/98)*n^2<shore n D A D (1/88) at one
    have dp:0≤ D:=by dsimp[D];positivity
    have np:0<n:=by linarith
    have low: (16/98)*n≤2*D:=by apply le_of_mul_le_mul_right _ np;nlinarith only[uni]
    have ht:0<n-2*D:=by linarith
    have hA:D<A:=by
      by_contra! le
      simp only [shore,if_pos le]at one
      have sq:=pow_le_pow_left₀ ht.le (show n-2*D≤(82/98)*n by linarith only[low]) 2
      nlinarith only[one,sq,sq_nonneg n]
    let x:=2*D/n
    let y:=(n-2*A)/(n-2*D)
    have ye:0≤ y:=div_nonneg (by linarith) ht.le
    have yb:y≤1:=(div_le_one ht).2 (by linarith)
    have norm:=scaled np (show 2*D<n by linarith) (show 2*D<n by linarith) (show 2*A<n by linarith) hA (by norm_num: (0:ℝ)<88)
    rw[div_self ht.ne']at norm
    have l:plan 88 x 1 y≤1/98:=by
      rcases range with sm|bg
      · have h:20*D≤3*n:=by dsimp[D,n];exact_mod_cast sm
        exact bandlow x y ((le_div_iff₀ np).2 (by linarith)) ((div_le_iff₀ np).2 (by linarith)) ye yb
      · have h:8*n≤25*D:=by dsimp[D,n];exact_mod_cast bg
        exact bandhigh x y ((le_div_iff₀ np).2 (by linarith)) ((div_le_one np).2 (by linarith)) ye yb
    rw[norm]at one
    have m:=mul_le_mul_of_nonneg_left l (sq_nonneg n)
    dsimp[x,y]at m;linarith only[one,m]
  have finiteDegree98 {V:Type} [Fintype V] (G:SimpleGraph V)(tri:G.CliqueFree 3)(no5:∀u,¬rootedPentagon G u)
      (range:(∀u,20*(G.neighborSet u).ncard≤3*Fintype.card V) ∨ (∃u,8*Fintype.card V≤25*(G.neighborSet u).ncard)) : ∃S:Finset V,S.card=Fintype.card V/2 ∧ 98*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
    classical
    by_cases ne:Nonempty V
    swap
    · exact actual _ 98 (by norm_num) (uniform_bound G ∅ (fun x=>False.elim (ne ⟨x⟩)) _ (by simp))
    let x:=Classical.choice ne
    obtain ⟨v,_,hv⟩:=Finset.exists_max_image (univ:Finset V) (fun u=>G.degree u) ⟨x,mem_univ x⟩
    have md(w:V):G.degree w≤ G.degree v:=hv w (mem_univ w)
    have dg (u:V):(G.neighborSet u).ncard=G.degree u:=by
      calc _ = ((G.neighborFinset u:Finset V):Set V).ncard:=congrArg (fun S:Set V=>S.ncard) (G.coe_neighborFinset u).symm
           _ = _ :=by rw[Set.ncard_coe_finset,G.card_neighborFinset_eq_degree]
    have r:20*G.degree v≤3*Fintype.card V ∨ 8*Fintype.card V≤25*G.degree v:=by
      rcases range with s|⟨u,t⟩
      · exact Or.inl (by simpa only[dg] using s v)
      · rw[dg]at t;exact Or.inr (t.trans (Nat.mul_le_mul_left 25 (md u)))
    exact actual _ 98 (by norm_num) (fracDegree98 _ v md (shortOf G tri no5) r)
  exact ⟨finite88 H tri no5, finiteDegree98 H tri no5, fun v md no7 => finite117 H v tri no5 md no7, finite122 H tri no5⟩
end OddMob

open Finset SimpleGraph
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    Fintype.card V ^ 2 < 12 * G.edgeSet.ncard →
    20 * G.edgeSet.ncard ≤ 3 * Fintype.card V ^ 2 →
    (∀ v : V, (∀ x : V, (G.neighborSet x).ncard ≤ (G.neighborSet v).ncard) → 7 * (Fintype.card V)^2 < 512 * (G.induce ({y : V | ∃ x : V, G.Adj v x ∧ G.Adj x y} : Set V)).edgeSet.ncard) →
    (¬ (∃ (H : SimpleGraph V) (v : V), H.CliqueFree 3 ∧ (∀ x : V, (H.neighborSet x).ncard ≤ (H.neighborSet v).ncard) ∧ ¬ (∃ b c d e : V, [v,b,c,d,e].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e v) ∧ 1600 * (G.edgeSet \ H.edgeSet).ncard ≤ 7 * (Fintype.card V)^2)) →
    Fintype.card V^2 < 8 * G.edgeSet.ncard →
    ∀ H:SimpleGraph V,H.CliqueFree 3 → (∀v:V,¬ ∃ b c d e : V, [v,b,c,d,e].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e v) →
    let c7 : V → Prop := fun v : V => ∃ b c d e f g : V, [v,b,c,d,e,f,g].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e f ∧ H.Adj f g ∧ H.Adj g v
    let q := (G.edgeSet\H.edgeSet).ncard
    let N := (Fintype.card V)^2
    1525*q ≤ 18*N → 19*N < 2200*q →
    (1225*q ≤ 12*N → ¬ ((∀u:V,20*(H.neighborSet u).ncard≤3*Fintype.card V) ∨ (∃u:V,8*Fintype.card V≤25*(H.neighborSet u).ncard))) →
    (5850*q ≤ 67*N → ∀v:V,(∀u:V,(H.neighborSet u).ncard≤(H.neighborSet v).ncard) → c7 v) → (∃v:V,c7 v) →
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    Fintype.card V ^ 2 < 12 * G.edgeSet.ncard →
    20 * G.edgeSet.ncard ≤ 3 * Fintype.card V ^ 2 →
    (∀ v : V, (∀ x : V, (G.neighborSet x).ncard ≤ (G.neighborSet v).ncard) → 7 * (Fintype.card V)^2 < 512 * (G.induce ({y : V | ∃ x : V, G.Adj v x ∧ G.Adj x y} : Set V)).edgeSet.ncard) →
    (¬ (∃ (H : SimpleGraph V) (v : V), H.CliqueFree 3 ∧ (∀ x : V, (H.neighborSet x).ncard ≤ (H.neighborSet v).ncard) ∧ ¬ (∃ b c d e : V, [v,b,c,d,e].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e v) ∧ 1600 * (G.edgeSet \ H.edgeSet).ncard ≤ 7 * (Fintype.card V)^2)) →
    Fintype.card V^2 < 8 * G.edgeSet.ncard →
    (¬ (∃H:SimpleGraph V,H.CliqueFree 3 ∧ (∀v:V,¬ ∃ b c d e : V, [v,b,c,d,e].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e v) ∧ 1525*(G.edgeSet\H.edgeSet).ncard ≤ 18*(Fintype.card V)^2)) →
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3.H2 :=by
  intro inner outer V _ G tri lo hi localCost pentFar density
  classical
  by_contra absent
  by_cases near : (∃H:SimpleGraph V,H.CliqueFree 3 ∧ (∀v:V,¬ ∃ b c d e : V, [v,b,c,d,e].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e v) ∧ 1525*(G.edgeSet\H.edgeSet).ncard ≤ 18*(Fintype.card V)^2)
  swap
  · exact absent (outer V G tri lo hi localCost pentFar density near)
  obtain ⟨H,short,nopent,close⟩:=near
  let c7 : V → Prop := fun v : V => ∃ b c d e f g : V, [v,b,c,d,e,f,g].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e f ∧ H.Adj f g ∧ H.Adj g v
  let N := (Fintype.card V)^2
  let q := (G.edgeSet\H.edgeSet).ncard
  let halfAt := fun K : ℕ => ∃S:Finset V,S.card=Fintype.card V/2 ∧ K*(H.induce (S:Set V)).edgeSet.ncard≤ N
  obtain ⟨e88,e98,e117,e122⟩:=OddMob.oddCycleFacts H short nopent
  have transfer (K:ℕ)(hm:halfAt K)(sufficient:∀ e:ℕ,K*e≤ N → 50*(e+q)≤ N):False:=by
    obtain ⟨S,hS,bS⟩:=hm
    have add:=( OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3.HexSides.induced_diff G H S )
    have count:=OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3.HexSides.both_le (G\H) S
    rw[SimpleGraph.edgeSet_sdiff]at count
    have bd: (G.induce (S:Set V)).edgeSet.ncard ≤ (H.induce (S:Set V)).edgeSet.ncard+q:=by dsimp[q];omega
    have good:=sufficient _ bS
    exact absent ⟨(S:Set V),by rw[Set.ncard_coe_finset,hS];omega, (Nat.mul_le_mul_left 50 bd).trans good⟩
  have low:19*N<2200*q:=by
    by_contra! h
    exact transfer 88 e88 (by intro e be;omega)
  have middle:1225*q≤12*N → ¬ ((∀u:V,20*(H.neighborSet u).ncard≤3*Fintype.card V) ∨ (∃u:V,8*Fintype.card V≤25*(H.neighborSet u).ncard)):=by
    intro budget special
    exact transfer 98 (e98 special) (by intro e be;omega)
  have max7:5850*q≤67*N → ∀v:V,(∀u:V,(H.neighborSet u).ncard≤(H.neighborSet v).ncard) → c7 v:=by
    intro budget v hv
    by_contra hm
    exact transfer 117 (e117 v hv hm) (by intro e be;omega)
  have exists7:∃v:V,c7 v:=by
    change 1525*q≤18*N at close
    by_contra! none
    exact transfer 122 (e122 none) (by intro e be;omega)
  exact absent (inner V G tri lo hi localCost pentFar density H short nopent close low middle max7 exists7)
end OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H2_R1
