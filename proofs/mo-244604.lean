import OMAStatements.S_mo_244604
import Mathlib

/-!
# A faithful mirror-symmetric Heawood drawing of coordinate degree at most 18

For the below-21 question of Moritz Firsching (MathOverflow 244604), take
seven point vertices and reflect them in a vertical axis to get the seven
line vertices of the Fano incidence graph. In coordinates with edge length
two, the first four points are (1,s), (1,-s), (-1,t), (d,0), and the last
three are (u,v), (r,j), (w,k). Requiring w = u + 2 and k - t = v - s
makes two edges equal as directed vectors. The resulting coordinates are
polynomials in one isolated real root s of degree at most eighteen.

Eight circle identities give all twenty-one edges. Rational enclosures
certify that all other distances differ from the edge length. To exclude
vertices on edge interiors, separate points using rational linear forms.
-/

noncomputable section

namespace Heawood18

open OMA.S_mo_244604
open scoped Matrix IntermediateField

/-- A rational center and an absolute error bound. -/
structure Ball where
  c : ℚ
  r : ℚ

namespace Ball
def fits (b : Ball) (z : ℝ) : Prop := |z - (b.c : ℝ)| ≤ (b.r : ℝ)
def atom (q : ℚ) : Ball := ⟨q, 0⟩
def plus (a b : Ball) : Ball := ⟨a.c+b.c, a.r+b.r⟩
def minus (a b : Ball) : Ball := ⟨a.c-b.c, a.r+b.r⟩
def times (a b : Ball) : Ball :=
  ⟨a.c*b.c, |a.c| * b.r+|b.c| * a.r+a.r*b.r⟩
theorem exactVal (q : ℚ) : (atom q).fits q := by simp [fits,atom]
theorem addVal {a b : Ball} {x y : ℝ} (ha : a.fits x) (hb : b.fits y) :
    (plus a b).fits (x+y) := by
  unfold fits at *
  simp only [plus, Rat.cast_add]
  rw [show x+y-((a.c:ℝ)+b.c) = (x-a.c)+(y-b.c) by ring]
  exact (abs_add_le ..).trans (add_le_add ha hb)
theorem subVal {a b : Ball} {x y : ℝ} (ha : a.fits x) (hb : b.fits y) :
    (minus a b).fits (x-y) := by
  unfold fits at *
  simp only [minus, Rat.cast_sub, Rat.cast_add]
  rw [show x-y-((a.c:ℝ)-b.c) = (x-a.c)-(y-b.c) by ring]
  exact (abs_sub _ _).trans (add_le_add ha hb)
theorem mulVal {a b : Ball} {x y : ℝ} (ha : a.fits x) (hb : b.fits y) :
    (times a b).fits (x*y) := by
  unfold fits at *
  have hA : 0 ≤ (a.r:ℝ) := (abs_nonneg _).trans ha
  simp only [times, Rat.cast_mul, Rat.cast_add, Rat.cast_abs]
  rw [show x*y-(a.c:ℝ)*b.c =
    (a.c:ℝ)*(y-b.c) + (b.c:ℝ)*(x-a.c) + (x-a.c)*(y-b.c) by ring]
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans ?_) ?_)
  · simp only [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
      (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
  · rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) hA
theorem widen {a b : Ball} {x : ℝ} (ha : a.fits x) (h : |a.c-b.c|+a.r ≤ b.r) :
    b.fits x := by
  unfold fits at *
  have h' : |(a.c:ℝ)-b.c|+a.r ≤ b.r := by exact_mod_cast h
  rw [show x-(b.c:ℝ) = ((a.c:ℝ)-b.c)+(x-a.c) by ring]
  exact (abs_add_le ..).trans ((add_le_add (le_refl _) ha).trans h')
theorem ltVal {a b : Ball} {x y : ℝ} (ha : a.fits x) (hb : b.fits y)
    (h : a.c+a.r < b.c-b.r) : x < y := by
  have h' : (a.c:ℝ)+a.r < (b.c:ℝ)-b.r := by exact_mod_cast h
  unfold fits at ha hb
  linarith [(abs_le.mp ha).2, (abs_le.mp hb).1]
theorem excludes {a : Ball} {x : ℝ} {q : ℚ} (ha : a.fits x) (h : a.r < |q-a.c|) :
    x ≠ (q:ℝ) := by
  rintro rfl
  unfold fits at ha
  exact (not_lt_of_ge ha) (by exact_mod_cast h)
end Ball

/-- Evaluate a coefficient list, constant term first. -/
def ev (x : ℝ) : List ℚ → ℝ
  | [] => 0
  | c :: p => (c : ℝ) + x * ev x p

def eb (x : Ball) : List ℚ → Ball
  | [] => .atom 0
  | c :: p => .plus (.atom c) (.times x (eb x p))

theorem evFits {x : ℝ} {b : Ball} (h : b.fits x) (cs : List ℚ) : (eb b cs).fits (ev x cs) := by
  induction cs with
  | nil => simpa [eb, ev] using Ball.exactVal 0
  | cons c cs ih => exact Ball.addVal (Ball.exactVal c) (Ball.mulVal h ih)

theorem evIn (x : ℝ) (cs : List ℚ) : ev x cs ∈ ℚ⟮x⟯ := by
  induction cs with
  | nil => exact zero_mem _
  | cons c cs ih =>
    exact add_mem ((ℚ⟮x⟯).algebraMap_mem c)
      (mul_mem (IntermediateField.mem_adjoin_simple_self ℚ x) ih)

open scoped IntermediateField
open OMA.S_mo_244604

/-- The chosen root has positive second coordinate in the twice-unit normalization. -/
def relation (x : ℝ) : ℝ := (-6912) + (-59904) * x ^ 2 + 147552 * x ^ 4 + (-98704) * x ^ 6 + 117981 * x ^ 8 + (-67023) * x ^ 10 + 35128 * x ^ 12 + (-12192) * x ^ 14 + 5760 * x ^ 16 + 576 * x ^ 18
def seed : Ball := ⟨(61701205463879 / 80000000000000), (1 / 400000000000000)⟩

theorem seedExists : ∃ x : ℝ, seed.fits x ∧ relation x = 0 := by
  obtain ⟨x, hx, hzero⟩ := @intermediate_value_Icc ℝ _ _ _ _ ℝ _ _ _ (154253013659697 / 200000000000000) (77126506829849 / 100000000000000) (by norm_num) relation (by unfold relation; fun_prop) 0 (by norm_num [relation])
  refine ⟨x, ?_, hzero⟩
  rcases hx with ⟨hl,hu⟩
  unfold Ball.fits seed
  push_cast
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def coeffD : List ℚ := [(-49653021601 / 21182509536), 0, (1715306040289 / 254190114432), 0, (-16721776391671 / 3050281373184), 0, (262655783951147 / 36603376478208), 0, (-160535504104693 / 36603376478208), 0, (11554838552749 / 4575422059776), 0, (-388732755701 / 381285171648), 0, (12346410485 / 31773764304), 0, (2558034395 / 63547528608)]
def bD : Ball := ⟨(169061 / 200000), (1 / 500000)⟩
theorem approxD {x : ℝ} (hx : seed.fits x) : (bD).fits (ev x coeffD) :=
  Ball.widen (evFits hx _) (by decide +kernel)

def coeffS : List ℚ := [0, 1]
def bS : Ball := ⟨(154253 / 200000), (1 / 500000)⟩
theorem approxS {x : ℝ} (hx : seed.fits x) : (bS).fits (ev x coeffS) :=
  Ball.widen (evFits hx _) (by decide +kernel)

def coeffT : List ℚ := [0, (-145313807718482837 / 16022534943068544), 0, (4640344609411726613 / 192270419316822528), 0, (-37368875926716855971 / 2307245031801870336), 0, (528755393736698509255 / 27686940381622444032), 0, (-302103413916708665177 / 27686940381622444032), 0, (20250643662681716081 / 3460867547702805504), 0, (-551185806606572377 / 288405628975233792), 0, (21179152498456729 / 24033802414602816), 0, (4264818022750135 / 48067604829205632)]
def bT : Ball := ⟨(249251 / 125000), (1 / 500000)⟩
theorem approxT {x : ℝ} (hx : seed.fits x) : (bT).fits (ev x coeffT) :=
  Ball.widen (evFits hx _) (by decide +kernel)

def coeffU : List ℚ := [(86341289837323031 / 96135209658411264), 0, (-2851599675079886579 / 1153622515900935168), 0, (25983428996615685209 / 13843470190811222016), 0, (-297157047383940991561 / 166121642289734664192), 0, (122269845100646608391 / 166121642289734664192), 0, (-5289592635239910575 / 20765205286216833024), 0, (156993448079087431 / 1730433773851402752), 0, (-6349974445036735 / 144202814487616896), 0, (-1266956299291753 / 288405628975233792)]
def bU : Ball := ⟨(-13041 / 62500), (1 / 500000)⟩
theorem approxU {x : ℝ} (hx : seed.fits x) : (bU).fits (ev x coeffU) :=
  Ball.widen (evFits hx _) (by decide +kernel)

def coeffV : List ℚ := [0, (-185528250917084893 / 128180279544548352), 0, (1328803623798822661 / 1538163354534580224), 0, (-36147072265107540811 / 18457960254414962688), 0, (326163377374928814695 / 221495523052979552256), 0, (-141202670508225337177 / 221495523052979552256), 0, (8250277602068423665 / 27686940381622444032), 0, (-428409615512933081 / 2307245031801870336), 0, (5756764405760873 / 192270419316822528), 0, (1497270506912951 / 384540838633645056)]
def bV : Ball := ⟨(-1065519 / 1000000), (1 / 500000)⟩
theorem approxV {x : ℝ} (hx : seed.fits x) : (bV).fits (ev x coeffV) :=
  Ball.widen (evFits hx _) (by decide +kernel)

def coeffR : List ℚ := [(-407822964402231119 / 96135209658411264), 0, (10636385775672451115 / 1153622515900935168), 0, (-101873940295208751713 / 13843470190811222016), 0, (1489200361006641363889 / 166121642289734664192), 0, (-850848029781483832223 / 166121642289734664192), 0, (57730349239161238151 / 20765205286216833024), 0, (-1921227516138642655 / 1730433773851402752), 0, (62383220104012375 / 144202814487616896), 0, (12876400990385233 / 288405628975233792)]
def bR : Ball := ⟨(53961 / 1000000), (1 / 500000)⟩
theorem approxR {x : ℝ} (hx : seed.fits x) : (bR).fits (ev x coeffR) :=
  Ball.widen (evFits hx _) (by decide +kernel)

def coeffJ : List ℚ := [0, (-122548973878631599 / 11652752685868032), 0, (3495596409008421415 / 139833032230416384), 0, (-30463461788985671689 / 1677996386764996608), 0, (414200593388046989885 / 20135956641179959296), 0, (-232548180167444968963 / 20135956641179959296), 0, (15477766082138377483 / 2516994580147494912), 0, (-439808733487773827 / 209749548345624576), 0, (15926362217583155 / 17479129028802048), 0, (3237801335355821 / 34958258057604096)]
def bJ : Ball := ⟨(928489 / 1000000), (1 / 500000)⟩
theorem approxJ {x : ℝ} (hx : seed.fits x) : (bJ).fits (ev x coeffJ) :=
  Ball.widen (evFits hx _) (by decide +kernel)

def coeffW : List ℚ := [(278611709154145559 / 96135209658411264), 0, (-2851599675079886579 / 1153622515900935168), 0, (25983428996615685209 / 13843470190811222016), 0, (-297157047383940991561 / 166121642289734664192), 0, (122269845100646608391 / 166121642289734664192), 0, (-5289592635239910575 / 20765205286216833024), 0, (156993448079087431 / 1730433773851402752), 0, (-6349974445036735 / 144202814487616896), 0, (-1266956299291753 / 288405628975233792)]
def bW : Ball := ⟨(111959 / 62500), (1 / 500000)⟩
theorem approxW {x : ℝ} (hx : seed.fits x) : (bW).fits (ev x coeffW) :=
  Ball.widen (evFits hx _) (by decide +kernel)

def coeffK : List ℚ := [0, (-134201726564499631 / 11652752685868032), 0, (3495596409008421415 / 139833032230416384), 0, (-30463461788985671689 / 1677996386764996608), 0, (414200593388046989885 / 20135956641179959296), 0, (-232548180167444968963 / 20135956641179959296), 0, (15477766082138377483 / 2516994580147494912), 0, (-439808733487773827 / 209749548345624576), 0, (15926362217583155 / 17479129028802048), 0, (3237801335355821 / 34958258057604096)]
def bK : Ball := ⟨(19653 / 125000), (1 / 500000)⟩
theorem approxK {x : ℝ} (hx : seed.fits x) : (bK).fits (ev x coeffK) :=
  Ball.widen (evFits hx _) (by decide +kernel)

structure Frame where
  d : ℝ
  s : ℝ
  t : ℝ
  u : ℝ
  v : ℝ
  r : ℝ
  j : ℝ
  w : ℝ
  k : ℝ

def realization (x : ℝ) : Frame := ⟨ev x coeffD, ev x coeffS, ev x coeffT, ev x coeffU, ev x coeffV, ev x coeffR, ev x coeffJ, ev x coeffW, ev x coeffK⟩

/-- The eight circle equations. The other edges follow by reflection. -/
structure Circles (f : Frame) : Prop where
  c0 : (f.d + 1)^2 + f.s^2 = 4
  c1 : (f.d - 1)^2 + f.t^2 = 4
  c2 : (f.u + 1)^2 + (f.v - f.s)^2 = 4
  c3 : (f.r + 1)^2 + (f.j + f.s)^2 = 4
  c4 : (f.w - 1)^2 + (f.k - f.t)^2 = 4
  c5 : (f.u + f.r)^2 + (f.v - f.j)^2 = 4
  c6 : (f.u + f.w)^2 + (f.v - f.k)^2 = 4
  c7 : (f.r + f.w)^2 + (f.j - f.k)^2 = 4

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem circles (x : ℝ) (hx : relation x = 0) : Circles (realization x) := by
  unfold relation at hx
  constructor
  · simp only [realization, coeffD, coeffS, ev, Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_div, Rat.cast_neg, Rat.cast_natCast, Rat.cast_one, Rat.cast_zero]
    linear_combination ((984224783727613176959 / 3101405485197756224765952) + (-5036239700076920226859 / 18608432911186537348595712) * x ^ 2 + (178614957928151079933887 / 446602389868476896366297088) * x ^ 4 + (-375917658506585453562679 / 1339807169605430689098891264) * x ^ 6 + (31175827109569240204655 / 167475896200678836137361408) * x ^ 8 + (-1153027761170029154215 / 13956324683389903011446784) * x ^ 10 + (3383042835646909225 / 129225228549906509365248) * x ^ 12 + (6543539966003016025 / 2326054113898317168574464) * x ^ 14) * hx
  · simp only [realization, coeffD, coeffT, ev, Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_div, Rat.cast_neg, Rat.cast_natCast, Rat.cast_one, Rat.cast_zero]
    linear_combination ((-3222877630489972771585 / 3101405485197756224765952) + (19353897754362332629710093591275197 / 5323379636774413658127596867756752896) * x ^ 2 + (-71878971349399424074869231020644331 / 31940277820646481948765581206540517376) * x ^ 4 + (2168356774920853308147072797489117861 / 766566667695515566770373948956972417024) * x ^ 6 + (-135570606622055838436134140640382855 / 85174074188390618530041549884108046336) * x ^ 8 + (84953708111228498992829087443395191 / 95820833461939445846296743619621552128) * x ^ 10 + (-2181904148971608476911550348504431 / 7985069455161620487191395301635129344) * x ^ 12 + (91579032145272298013629291593905 / 665422454596801707265949608469594112) * x ^ 14 + (18188672767174371018428642518225 / 1330844909193603414531899216939188224) * x ^ 16) * hx
  · simp only [realization, coeffS, coeffU, coeffV, ev, Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_div, Rat.cast_neg, Rat.cast_natCast, Rat.cast_one, Rat.cast_zero]
    linear_combination ((3670241276050043097356077009163759 / 63880555641292963897531162413081034752) + (-21173093741541693002573260457119979 / 3066266670782062267081495795827889668096) * x ^ 2 + (-307917980370572943718571892223734347 / 18397600024692373602488974774967338008576) * x ^ 4 + (3226238146157497626214996629867020045 / 441542400592616966459735394599216112205824) * x ^ 6 + (-1025500498122179353982129974043782583 / 441542400592616966459735394599216112205824) * x ^ 8 + (65667378981178785639579087119387237 / 18397600024692373602488974774967338008576) * x ^ 10 + (-754343455708102030196162772617839 / 511044445130343711180249299304648278016) * x ^ 12 + (67109376505165274002599781518041 / 383283333847757783385186974478486208512) * x ^ 14 + (2241818970871365248279891528401 / 85174074188390618530041549884108046336) * x ^ 16) * hx
  · simp only [realization, coeffS, coeffR, coeffJ, ev, Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_div, Rat.cast_neg, Rat.cast_natCast, Rat.cast_one, Rat.cast_zero]
    linear_combination ((-60181342312976835009604338443910241 / 63880555641292963897531162413081034752) + (11379813895182156257969496506202848293 / 3066266670782062267081495795827889668096) * x ^ 2 + (-48574629478237265356960364261099680379 / 18397600024692373602488974774967338008576) * x ^ 4 + (1413291003127028902315247772786161770781 / 441542400592616966459735394599216112205824) * x ^ 6 + (-783330665109517882537743052801569298151 / 441542400592616966459735394599216112205824) * x ^ 8 + (17918992710499608583164900062961422837 / 18397600024692373602488974774967338008576) * x ^ 10 + (-166725744842921429093086099667748127 / 511044445130343711180249299304648278016) * x ^ 12 + (56556144452916437363154140037676457 / 383283333847757783385186974478486208512) * x ^ 14 + (10483357487231937642768678584041 / 703917968499096020909434296562876416) * x ^ 16) * hx
  · simp only [realization, coeffT, coeffW, coeffK, ev, Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_div, Rat.cast_neg, Rat.cast_natCast, Rat.cast_one, Rat.cast_zero]
    linear_combination ((3670241276050043097356077009163759 / 63880555641292963897531162413081034752) + (-21173093741541693002573260457119979 / 3066266670782062267081495795827889668096) * x ^ 2 + (-307917980370572943718571892223734347 / 18397600024692373602488974774967338008576) * x ^ 4 + (3226238146157497626214996629867020045 / 441542400592616966459735394599216112205824) * x ^ 6 + (-1025500498122179353982129974043782583 / 441542400592616966459735394599216112205824) * x ^ 8 + (65667378981178785639579087119387237 / 18397600024692373602488974774967338008576) * x ^ 10 + (-754343455708102030196162772617839 / 511044445130343711180249299304648278016) * x ^ 12 + (67109376505165274002599781518041 / 383283333847757783385186974478486208512) * x ^ 14 + (2241818970871365248279891528401 / 85174074188390618530041549884108046336) * x ^ 16) * hx
  · simp only [realization, coeffU, coeffV, coeffR, coeffJ, ev, Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_div, Rat.cast_neg, Rat.cast_natCast, Rat.cast_one, Rat.cast_zero]
    linear_combination ((-3222877630489972771585 / 3101405485197756224765952) + (19353897754362332629710093591275197 / 5323379636774413658127596867756752896) * x ^ 2 + (-71878971349399424074869231020644331 / 31940277820646481948765581206540517376) * x ^ 4 + (2168356774920853308147072797489117861 / 766566667695515566770373948956972417024) * x ^ 6 + (-135570606622055838436134140640382855 / 85174074188390618530041549884108046336) * x ^ 8 + (84953708111228498992829087443395191 / 95820833461939445846296743619621552128) * x ^ 10 + (-2181904148971608476911550348504431 / 7985069455161620487191395301635129344) * x ^ 12 + (91579032145272298013629291593905 / 665422454596801707265949608469594112) * x ^ 14 + (18188672767174371018428642518225 / 1330844909193603414531899216939188224) * x ^ 16) * hx
  · simp only [realization, coeffU, coeffV, coeffW, coeffK, ev, Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_div, Rat.cast_neg, Rat.cast_natCast, Rat.cast_one, Rat.cast_zero]
    linear_combination ((-24055694332150028038725156677069329 / 15970138910323240974382790603270258688) + (365657596919654156778022690165745219 / 95820833461939445846296743619621552128) * x ^ 2 + (-5908590337735389676167386827627380001 / 2299700003086546700311121846870917251072) * x ^ 4 + (10624321565834449440374150843973745183 / 3449550004629820050466682770306375876608) * x ^ 6 + (-12214636675819477894834994861086378367 / 6899100009259640100933365540612751753216) * x ^ 8 + (277834596293783076514252531440264041 / 287462500385818337538890230858864656384) * x ^ 10 + (-216381472536853002193577359227401 / 725915405014692771562854118330466304) * x ^ 12 + (1616332955370326771433507137875699 / 11977604182742430730787092952452694016) * x ^ 14 + (18188672767174371018428642518225 / 1330844909193603414531899216939188224) * x ^ 16) * hx
  · simp only [realization, coeffR, coeffJ, coeffW, coeffK, ev, Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_div, Rat.cast_neg, Rat.cast_natCast, Rat.cast_one, Rat.cast_zero]
    linear_combination ((984224783727613176959 / 3101405485197756224765952) + (-5036239700076920226859 / 18608432911186537348595712) * x ^ 2 + (178614957928151079933887 / 446602389868476896366297088) * x ^ 4 + (-375917658506585453562679 / 1339807169605430689098891264) * x ^ 6 + (31175827109569240204655 / 167475896200678836137361408) * x ^ 8 + (-1153027761170029154215 / 13956324683389903011446784) * x ^ 10 + (3383042835646909225 / 129225228549906509365248) * x ^ 12 + (6543539966003016025 / 2326054113898317168574464) * x ^ 14) * hx

theorem degreeSeed {x : ℝ} (hx : relation x = 0) :
    IsIntegral ℚ x ∧ (minpoly ℚ x).natDegree ≤ 18 := by
  let p : Polynomial ℚ := Polynomial.C ((-6912) : ℚ)+ Polynomial.C ((-59904) : ℚ) * Polynomial.X ^ 2 + Polynomial.C (147552 : ℚ) * Polynomial.X ^ 4 + Polynomial.C ((-98704) : ℚ) * Polynomial.X ^ 6 + Polynomial.C (117981 : ℚ) * Polynomial.X ^ 8 + Polynomial.C ((-67023) : ℚ) * Polynomial.X ^ 10 + Polynomial.C (35128 : ℚ) * Polynomial.X ^ 12 + Polynomial.C ((-12192) : ℚ) * Polynomial.X ^ 14 + Polynomial.C (5760 : ℚ) * Polynomial.X ^ 16 + Polynomial.C (576 : ℚ) * Polynomial.X ^ 18
  have hd : p.natDegree = 18 := by dsimp [p]; compute_degree <;> norm_num
  have hn : p ≠ 0 := by intro h; simpa [h] using hd
  have he : Polynomial.aeval x p = 0 := by
    norm_num [p, relation, map_add, map_mul, map_pow, Polynomial.aeval_C] at hx ⊢
    exact hx
  exact ⟨(show IsAlgebraic ℚ x from ⟨p, hn, he⟩).isIntegral,
    hd ▸ (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ x he) hn)⟩

theorem degreeOfMem {x y : ℝ} (hx : relation x = 0) (hy : y ∈ ℚ⟮x⟯) :
    IsAlgebraic ℚ y ∧ (minpoly ℚ y).natDegree ≤ 18 := by
  have ⟨hint,hdeg⟩ := degreeSeed hx
  letI := IntermediateField.adjoin.finiteDimensional hint
  let a : ℚ⟮x⟯ := ⟨y,hy⟩
  have heq : minpoly ℚ y = minpoly ℚ a := minpoly.algHom_eq _ (ℚ⟮x⟯).val.injective a
  have halg := (Algebra.IsIntegral.isIntegral (R := ℚ) a).isAlgebraic
  refine ⟨?_, heq ▸ (minpoly.natDegree_le a).trans ((IntermediateField.adjoin.finrank hint) ▸ hdeg)⟩
  exact ⟨minpoly ℚ a, minpoly.ne_zero halg.isIntegral, minpoly.dvd_iff.mp (heq ▸ dvd_refl _)⟩


def Frame.xx (f : Frame) : Fin 14 → ℝ := ![1, -(f.u), f.w, -(f.r), 1, -(f.d), (-1), -((-1)), f.d, -(1), f.r, -(f.w), f.u, -(1)]
def Frame.yy (f : Frame) : Fin 14 → ℝ := ![f.s, f.v, f.k, f.j, -f.s, 0, f.t, f.t, 0, -f.s, f.j, f.k, f.v, f.s]

def bx : Fin 14 → Ball := ![⟨1, 0⟩, ⟨(13041 / 62500), (1 / 500000)⟩, ⟨(111959 / 62500), (1 / 500000)⟩, ⟨(-53961 / 1000000), (1 / 500000)⟩, ⟨1, 0⟩, ⟨(-169061 / 200000), (1 / 500000)⟩, ⟨(-1), 0⟩, ⟨1, 0⟩, ⟨(169061 / 200000), (1 / 500000)⟩, ⟨(-1), 0⟩, ⟨(53961 / 1000000), (1 / 500000)⟩, ⟨(-111959 / 62500), (1 / 500000)⟩, ⟨(-13041 / 62500), (1 / 500000)⟩, ⟨(-1), 0⟩]
def byy : Fin 14 → Ball := ![⟨(154253 / 200000), (1 / 500000)⟩, ⟨(-1065519 / 1000000), (1 / 500000)⟩, ⟨(19653 / 125000), (1 / 500000)⟩, ⟨(928489 / 1000000), (1 / 500000)⟩, ⟨(-154253 / 200000), (1 / 500000)⟩, ⟨0, 0⟩, ⟨(249251 / 125000), (1 / 500000)⟩, ⟨(249251 / 125000), (1 / 500000)⟩, ⟨0, 0⟩, ⟨(-154253 / 200000), (1 / 500000)⟩, ⟨(928489 / 1000000), (1 / 500000)⟩, ⟨(19653 / 125000), (1 / 500000)⟩, ⟨(-1065519 / 1000000), (1 / 500000)⟩, ⟨(154253 / 200000), (1 / 500000)⟩]

def edge (i j : Fin 14) : Prop :=
  (i-j = 1 ∨ j-i = 1) ∨ (Even i.val ∧ j = i+5) ∨ (Even j.val ∧ i = j+5)
instance : DecidableRel edge := fun i j => by unfold edge; infer_instance

theorem adjIff (i j : Fin 14) : heawoodGraph.Adj i j ↔ edge i j := by
  change ((i-j = 1 ∨ j-i = 1) ∨
    ((∃ k : {v : Fin 14 // Even v.val}, s(k.val,k.val+5) = s(i,j)) ∧ i ≠ j)) ↔ edge i j
  revert i j
  decide +kernel

noncomputable def framePt (f : Frame) (i : Fin 14) : Plane := !₂[f.xx i / 2, f.yy i / 2]

theorem distEq (f : Frame) (i j : Fin 14) : dist (framePt f i) (framePt f j) = 1 ↔
    (f.xx i-f.xx j)^2+(f.yy i-f.yy j)^2=4 := by
  have h : ∀ x y z w : ℝ, dist !₂[x,y] !₂[z,w] = 1 ↔ (x-z)^2+(y-w)^2=1 := by
    intro x y z w
    simp [dist_eq_norm_sub, PiLp.norm_eq_of_L2]
  rw [framePt,framePt,h]
  constructor <;> intro hh <;> linarith

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem edgeLengths (f : Frame) (hc : Circles f) : ∀ i j : Fin 14,
    edge i j → (f.xx i-f.xx j)^2+(f.yy i-f.yy j)^2=4 := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim ((by decide : ¬ edge 0 0) hij)
  · change (1 - -(f.u))^2+(f.s - f.v)^2=4
    linear_combination hc.c2
  · exact False.elim ((by decide : ¬ edge 0 2) hij)
  · exact False.elim ((by decide : ¬ edge 0 3) hij)
  · exact False.elim ((by decide : ¬ edge 0 4) hij)
  · change (1 - -(f.d))^2+(f.s - 0)^2=4
    linear_combination hc.c0
  · exact False.elim ((by decide : ¬ edge 0 6) hij)
  · exact False.elim ((by decide : ¬ edge 0 7) hij)
  · exact False.elim ((by decide : ¬ edge 0 8) hij)
  · exact False.elim ((by decide : ¬ edge 0 9) hij)
  · exact False.elim ((by decide : ¬ edge 0 10) hij)
  · exact False.elim ((by decide : ¬ edge 0 11) hij)
  · exact False.elim ((by decide : ¬ edge 0 12) hij)
  · change (1 - -(1))^2+(f.s - f.s)^2=4
    ring
  · change (-(f.u) - 1)^2+(f.v - f.s)^2=4
    linear_combination hc.c2
  · exact False.elim ((by decide : ¬ edge 1 1) hij)
  · change (-(f.u) - f.w)^2+(f.v - f.k)^2=4
    linear_combination hc.c6
  · exact False.elim ((by decide : ¬ edge 1 3) hij)
  · exact False.elim ((by decide : ¬ edge 1 4) hij)
  · exact False.elim ((by decide : ¬ edge 1 5) hij)
  · exact False.elim ((by decide : ¬ edge 1 6) hij)
  · exact False.elim ((by decide : ¬ edge 1 7) hij)
  · exact False.elim ((by decide : ¬ edge 1 8) hij)
  · exact False.elim ((by decide : ¬ edge 1 9) hij)
  · change (-(f.u) - f.r)^2+(f.v - f.j)^2=4
    linear_combination hc.c5
  · exact False.elim ((by decide : ¬ edge 1 11) hij)
  · exact False.elim ((by decide : ¬ edge 1 12) hij)
  · exact False.elim ((by decide : ¬ edge 1 13) hij)
  · exact False.elim ((by decide : ¬ edge 2 0) hij)
  · change (f.w - -(f.u))^2+(f.k - f.v)^2=4
    linear_combination hc.c6
  · exact False.elim ((by decide : ¬ edge 2 2) hij)
  · change (f.w - -(f.r))^2+(f.k - f.j)^2=4
    linear_combination hc.c7
  · exact False.elim ((by decide : ¬ edge 2 4) hij)
  · exact False.elim ((by decide : ¬ edge 2 5) hij)
  · exact False.elim ((by decide : ¬ edge 2 6) hij)
  · change (f.w - -((-1)))^2+(f.k - f.t)^2=4
    linear_combination hc.c4
  · exact False.elim ((by decide : ¬ edge 2 8) hij)
  · exact False.elim ((by decide : ¬ edge 2 9) hij)
  · exact False.elim ((by decide : ¬ edge 2 10) hij)
  · exact False.elim ((by decide : ¬ edge 2 11) hij)
  · exact False.elim ((by decide : ¬ edge 2 12) hij)
  · exact False.elim ((by decide : ¬ edge 2 13) hij)
  · exact False.elim ((by decide : ¬ edge 3 0) hij)
  · exact False.elim ((by decide : ¬ edge 3 1) hij)
  · change (-(f.r) - f.w)^2+(f.j - f.k)^2=4
    linear_combination hc.c7
  · exact False.elim ((by decide : ¬ edge 3 3) hij)
  · change (-(f.r) - 1)^2+(f.j - -f.s)^2=4
    linear_combination hc.c3
  · exact False.elim ((by decide : ¬ edge 3 5) hij)
  · exact False.elim ((by decide : ¬ edge 3 6) hij)
  · exact False.elim ((by decide : ¬ edge 3 7) hij)
  · exact False.elim ((by decide : ¬ edge 3 8) hij)
  · exact False.elim ((by decide : ¬ edge 3 9) hij)
  · exact False.elim ((by decide : ¬ edge 3 10) hij)
  · exact False.elim ((by decide : ¬ edge 3 11) hij)
  · change (-(f.r) - f.u)^2+(f.j - f.v)^2=4
    linear_combination hc.c5
  · exact False.elim ((by decide : ¬ edge 3 13) hij)
  · exact False.elim ((by decide : ¬ edge 4 0) hij)
  · exact False.elim ((by decide : ¬ edge 4 1) hij)
  · exact False.elim ((by decide : ¬ edge 4 2) hij)
  · change (1 - -(f.r))^2+(-f.s - f.j)^2=4
    linear_combination hc.c3
  · exact False.elim ((by decide : ¬ edge 4 4) hij)
  · change (1 - -(f.d))^2+(-f.s - 0)^2=4
    linear_combination hc.c0
  · exact False.elim ((by decide : ¬ edge 4 6) hij)
  · exact False.elim ((by decide : ¬ edge 4 7) hij)
  · exact False.elim ((by decide : ¬ edge 4 8) hij)
  · change (1 - -(1))^2+(-f.s - -f.s)^2=4
    ring
  · exact False.elim ((by decide : ¬ edge 4 10) hij)
  · exact False.elim ((by decide : ¬ edge 4 11) hij)
  · exact False.elim ((by decide : ¬ edge 4 12) hij)
  · exact False.elim ((by decide : ¬ edge 4 13) hij)
  · change (-(f.d) - 1)^2+(0 - f.s)^2=4
    linear_combination hc.c0
  · exact False.elim ((by decide : ¬ edge 5 1) hij)
  · exact False.elim ((by decide : ¬ edge 5 2) hij)
  · exact False.elim ((by decide : ¬ edge 5 3) hij)
  · change (-(f.d) - 1)^2+(0 - -f.s)^2=4
    linear_combination hc.c0
  · exact False.elim ((by decide : ¬ edge 5 5) hij)
  · change (-(f.d) - (-1))^2+(0 - f.t)^2=4
    linear_combination hc.c1
  · exact False.elim ((by decide : ¬ edge 5 7) hij)
  · exact False.elim ((by decide : ¬ edge 5 8) hij)
  · exact False.elim ((by decide : ¬ edge 5 9) hij)
  · exact False.elim ((by decide : ¬ edge 5 10) hij)
  · exact False.elim ((by decide : ¬ edge 5 11) hij)
  · exact False.elim ((by decide : ¬ edge 5 12) hij)
  · exact False.elim ((by decide : ¬ edge 5 13) hij)
  · exact False.elim ((by decide : ¬ edge 6 0) hij)
  · exact False.elim ((by decide : ¬ edge 6 1) hij)
  · exact False.elim ((by decide : ¬ edge 6 2) hij)
  · exact False.elim ((by decide : ¬ edge 6 3) hij)
  · exact False.elim ((by decide : ¬ edge 6 4) hij)
  · change ((-1) - -(f.d))^2+(f.t - 0)^2=4
    linear_combination hc.c1
  · exact False.elim ((by decide : ¬ edge 6 6) hij)
  · change ((-1) - -((-1)))^2+(f.t - f.t)^2=4
    ring
  · exact False.elim ((by decide : ¬ edge 6 8) hij)
  · exact False.elim ((by decide : ¬ edge 6 9) hij)
  · exact False.elim ((by decide : ¬ edge 6 10) hij)
  · change ((-1) - -(f.w))^2+(f.t - f.k)^2=4
    linear_combination hc.c4
  · exact False.elim ((by decide : ¬ edge 6 12) hij)
  · exact False.elim ((by decide : ¬ edge 6 13) hij)
  · exact False.elim ((by decide : ¬ edge 7 0) hij)
  · exact False.elim ((by decide : ¬ edge 7 1) hij)
  · change (-((-1)) - f.w)^2+(f.t - f.k)^2=4
    linear_combination hc.c4
  · exact False.elim ((by decide : ¬ edge 7 3) hij)
  · exact False.elim ((by decide : ¬ edge 7 4) hij)
  · exact False.elim ((by decide : ¬ edge 7 5) hij)
  · change (-((-1)) - (-1))^2+(f.t - f.t)^2=4
    ring
  · exact False.elim ((by decide : ¬ edge 7 7) hij)
  · change (-((-1)) - f.d)^2+(f.t - 0)^2=4
    linear_combination hc.c1
  · exact False.elim ((by decide : ¬ edge 7 9) hij)
  · exact False.elim ((by decide : ¬ edge 7 10) hij)
  · exact False.elim ((by decide : ¬ edge 7 11) hij)
  · exact False.elim ((by decide : ¬ edge 7 12) hij)
  · exact False.elim ((by decide : ¬ edge 7 13) hij)
  · exact False.elim ((by decide : ¬ edge 8 0) hij)
  · exact False.elim ((by decide : ¬ edge 8 1) hij)
  · exact False.elim ((by decide : ¬ edge 8 2) hij)
  · exact False.elim ((by decide : ¬ edge 8 3) hij)
  · exact False.elim ((by decide : ¬ edge 8 4) hij)
  · exact False.elim ((by decide : ¬ edge 8 5) hij)
  · exact False.elim ((by decide : ¬ edge 8 6) hij)
  · change (f.d - -((-1)))^2+(0 - f.t)^2=4
    linear_combination hc.c1
  · exact False.elim ((by decide : ¬ edge 8 8) hij)
  · change (f.d - -(1))^2+(0 - -f.s)^2=4
    linear_combination hc.c0
  · exact False.elim ((by decide : ¬ edge 8 10) hij)
  · exact False.elim ((by decide : ¬ edge 8 11) hij)
  · exact False.elim ((by decide : ¬ edge 8 12) hij)
  · change (f.d - -(1))^2+(0 - f.s)^2=4
    linear_combination hc.c0
  · exact False.elim ((by decide : ¬ edge 9 0) hij)
  · exact False.elim ((by decide : ¬ edge 9 1) hij)
  · exact False.elim ((by decide : ¬ edge 9 2) hij)
  · exact False.elim ((by decide : ¬ edge 9 3) hij)
  · change (-(1) - 1)^2+(-f.s - -f.s)^2=4
    ring
  · exact False.elim ((by decide : ¬ edge 9 5) hij)
  · exact False.elim ((by decide : ¬ edge 9 6) hij)
  · exact False.elim ((by decide : ¬ edge 9 7) hij)
  · change (-(1) - f.d)^2+(-f.s - 0)^2=4
    linear_combination hc.c0
  · exact False.elim ((by decide : ¬ edge 9 9) hij)
  · change (-(1) - f.r)^2+(-f.s - f.j)^2=4
    linear_combination hc.c3
  · exact False.elim ((by decide : ¬ edge 9 11) hij)
  · exact False.elim ((by decide : ¬ edge 9 12) hij)
  · exact False.elim ((by decide : ¬ edge 9 13) hij)
  · exact False.elim ((by decide : ¬ edge 10 0) hij)
  · change (f.r - -(f.u))^2+(f.j - f.v)^2=4
    linear_combination hc.c5
  · exact False.elim ((by decide : ¬ edge 10 2) hij)
  · exact False.elim ((by decide : ¬ edge 10 3) hij)
  · exact False.elim ((by decide : ¬ edge 10 4) hij)
  · exact False.elim ((by decide : ¬ edge 10 5) hij)
  · exact False.elim ((by decide : ¬ edge 10 6) hij)
  · exact False.elim ((by decide : ¬ edge 10 7) hij)
  · exact False.elim ((by decide : ¬ edge 10 8) hij)
  · change (f.r - -(1))^2+(f.j - -f.s)^2=4
    linear_combination hc.c3
  · exact False.elim ((by decide : ¬ edge 10 10) hij)
  · change (f.r - -(f.w))^2+(f.j - f.k)^2=4
    linear_combination hc.c7
  · exact False.elim ((by decide : ¬ edge 10 12) hij)
  · exact False.elim ((by decide : ¬ edge 10 13) hij)
  · exact False.elim ((by decide : ¬ edge 11 0) hij)
  · exact False.elim ((by decide : ¬ edge 11 1) hij)
  · exact False.elim ((by decide : ¬ edge 11 2) hij)
  · exact False.elim ((by decide : ¬ edge 11 3) hij)
  · exact False.elim ((by decide : ¬ edge 11 4) hij)
  · exact False.elim ((by decide : ¬ edge 11 5) hij)
  · change (-(f.w) - (-1))^2+(f.k - f.t)^2=4
    linear_combination hc.c4
  · exact False.elim ((by decide : ¬ edge 11 7) hij)
  · exact False.elim ((by decide : ¬ edge 11 8) hij)
  · exact False.elim ((by decide : ¬ edge 11 9) hij)
  · change (-(f.w) - f.r)^2+(f.k - f.j)^2=4
    linear_combination hc.c7
  · exact False.elim ((by decide : ¬ edge 11 11) hij)
  · change (-(f.w) - f.u)^2+(f.k - f.v)^2=4
    linear_combination hc.c6
  · exact False.elim ((by decide : ¬ edge 11 13) hij)
  · exact False.elim ((by decide : ¬ edge 12 0) hij)
  · exact False.elim ((by decide : ¬ edge 12 1) hij)
  · exact False.elim ((by decide : ¬ edge 12 2) hij)
  · change (f.u - -(f.r))^2+(f.v - f.j)^2=4
    linear_combination hc.c5
  · exact False.elim ((by decide : ¬ edge 12 4) hij)
  · exact False.elim ((by decide : ¬ edge 12 5) hij)
  · exact False.elim ((by decide : ¬ edge 12 6) hij)
  · exact False.elim ((by decide : ¬ edge 12 7) hij)
  · exact False.elim ((by decide : ¬ edge 12 8) hij)
  · exact False.elim ((by decide : ¬ edge 12 9) hij)
  · exact False.elim ((by decide : ¬ edge 12 10) hij)
  · change (f.u - -(f.w))^2+(f.v - f.k)^2=4
    linear_combination hc.c6
  · exact False.elim ((by decide : ¬ edge 12 12) hij)
  · change (f.u - -(1))^2+(f.v - f.s)^2=4
    linear_combination hc.c2
  · change (-(1) - 1)^2+(f.s - f.s)^2=4
    ring
  · exact False.elim ((by decide : ¬ edge 13 1) hij)
  · exact False.elim ((by decide : ¬ edge 13 2) hij)
  · exact False.elim ((by decide : ¬ edge 13 3) hij)
  · exact False.elim ((by decide : ¬ edge 13 4) hij)
  · exact False.elim ((by decide : ¬ edge 13 5) hij)
  · exact False.elim ((by decide : ¬ edge 13 6) hij)
  · exact False.elim ((by decide : ¬ edge 13 7) hij)
  · change (-(1) - f.d)^2+(f.s - 0)^2=4
    linear_combination hc.c0
  · exact False.elim ((by decide : ¬ edge 13 9) hij)
  · exact False.elim ((by decide : ¬ edge 13 10) hij)
  · exact False.elim ((by decide : ¬ edge 13 11) hij)
  · change (-(1) - f.u)^2+(f.s - f.v)^2=4
    linear_combination hc.c2
  · exact False.elim ((by decide : ¬ edge 13 13) hij)

def distanceBox (i j : Fin 14) : Ball :=
  let x := Ball.minus (bx i) (bx j)
  let y := Ball.minus (byy i) (byy j)
  Ball.plus (Ball.times x x) (Ball.times y y)

def BoxesFit (f : Frame) := ∀ i, (bx i).fits (f.xx i) ∧ (byy i).fits (f.yy i)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem separatesCoord : ∀ i j : Fin 14, i ≠ j →
    (bx i).c+(bx i).r < (bx j).c-(bx j).r ∨ (bx j).c+(bx j).r < (bx i).c-(bx i).r ∨
    (byy i).c+(byy i).r < (byy j).c-(byy j).r ∨ (byy j).c+(byy j).r < (byy i).c-(byy i).r := by
  decide +kernel

theorem pointsInjective (f : Frame) (hf : BoxesFit f) : Function.Injective (framePt f) := by
  intro i j hh
  by_contra hn
  have h0 := congrArg (fun p : Plane => p 0) hh
  have h1 := congrArg (fun p : Plane => p 1) hh
  change f.xx i / 2 = f.xx j / 2 at h0
  change f.yy i / 2 = f.yy j / 2 at h1
  rcases separatesCoord i j hn with q|q|q|q
  · linarith [Ball.ltVal (hf i).1 (hf j).1 q]
  · linarith [Ball.ltVal (hf j).1 (hf i).1 q]
  · linarith [Ball.ltVal (hf i).2 (hf j).2 q]
  · linarith [Ball.ltVal (hf j).2 (hf i).2 q]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem distanceData : ∀ i j : Fin 14, ¬edge i j →
    (distanceBox i j).r < |4-(distanceBox i j).c| := by
  decide +kernel

theorem noExtra (f : Frame) (hf : BoxesFit f) (i j : Fin 14)
    (h : dist (framePt f i) (framePt f j) = 1) : heawoodGraph.Adj i j := by
  apply (adjIff i j).2
  by_contra hn
  have ax := Ball.subVal (hf i).1 (hf j).1
  have ay := Ball.subVal (hf i).2 (hf j).2
  have b := Ball.addVal (Ball.mulVal ax ax) (Ball.mulVal ay ay)
  have he := Ball.excludes (a := distanceBox i j) (q := 4) b (distanceData i j hn)
  apply he
  simpa [pow_two] using (distEq f i j).1 h

def scoreBox (q : ℚ × ℚ) (i : Fin 14) : Ball :=
  Ball.plus (Ball.times (Ball.atom q.1) (bx i)) (Ball.times (Ball.atom q.2) (byy i))
def score (q : ℚ × ℚ) (f : Frame) (i : Fin 14) : ℝ :=
  (q.1 : ℝ)*f.xx i+(q.2 : ℝ)*f.yy i
def below (q : ℚ × ℚ) (i w : Fin 14) : Prop :=
  (scoreBox q i).c+(scoreBox q i).r < (scoreBox q w).c-(scoreBox q w).r
instance (q : ℚ × ℚ) (i w : Fin 14) : Decidable (below q i w) := by unfold below; infer_instance

theorem scoreFits {f : Frame} (hf : BoxesFit f) (q : ℚ × ℚ) (i : Fin 14) :
    (scoreBox q i).fits (score q f i) :=
  Ball.addVal (Ball.mulVal (Ball.exactVal _) (hf i).1) (Ball.mulVal (Ball.exactVal _) (hf i).2)

def dirs : Fin 13 → ℚ × ℚ := ![((-8), (-5)), (8, 5), (1, (-1)), ((-1), 3), (1, 7), (0, (-1)), ((-2), (-1)), ((-1), (-1)), ((-2), 1), (1, 2), (2, (-1)), ((-5), (-1)), (5, (-1))]
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem sepData : ∀ i j w : Fin 14, edge i j → ∃ q : Fin 13,
    (i = w ∨ below (dirs q) i w) ∧ (j = w ∨ below (dirs q) j w) := by
  intro i; fin_cases i <;> decide +kernel

theorem noInterior (f : Frame) (hf : BoxesFit f) {i j : Fin 14} (hij : heawoodGraph.Adj i j)
    (w : Fin 14) : framePt f w ∉ openSegment ℝ (framePt f i) (framePt f j) := by
  rintro ⟨a,b,ha,hb,hab,hh⟩
  obtain ⟨q,hi,hj⟩ := sepData i j w ((adjIff ..).1 hij)
  let L := score (dirs q) f
  have strict (n : Fin 14) (hn : below (dirs q) n w) : L n < L w :=
    Ball.ltVal (scoreFits hf _ n) (scoreFits hf _ w) hn
  have h0 := congrArg (fun p : Plane => p 0) hh
  have h1 := congrArg (fun p : Plane => p 1) hh
  change a * (f.xx i / 2) + b * (f.xx j / 2) = f.xx w / 2 at h0
  change a * (f.yy i / 2) + b * (f.yy j / 2) = f.yy w / 2 at h1
  have he : a*L i+b*L j=L w := by
    dsimp [L,score]
    linear_combination (2*((dirs q).1:ℝ))*h0+(2*((dirs q).2:ℝ))*h1
  have hz : a*(L w-L i)+b*(L w-L j)=0 := by linear_combination (L w)*hab - he
  rcases hi with hi|hi <;> rcases hj with hj|hj
  · exact hij.ne (hi.trans hj.symm)
  · rw [hi,sub_self,mul_zero,zero_add] at hz
    exact (mul_pos hb (sub_pos.mpr (strict j hj))).ne' hz
  · rw [hj,sub_self,mul_zero,add_zero] at hz
    exact (mul_pos ha (sub_pos.mpr (strict i hi))).ne' hz
  · exact (add_pos (mul_pos ha (sub_pos.mpr (strict i hi)))
      (mul_pos hb (sub_pos.mpr (strict j hj)))).ne' hz

def flip (p : Plane) : Plane := !₂[-p 0, p 1]
theorem flipTwice (p : Plane) : flip (flip p) = p := by
  ext i
  fin_cases i <;> simp [flip]
noncomputable def mirror : Plane ≃ᵢ Plane where
  toFun := flip
  invFun := flip
  left_inv := flipTwice
  right_inv := flipTwice
  isometry_toFun := Isometry.of_dist_eq (by
    intro p q
    simp [EuclideanSpace.dist_eq, Fin.sum_univ_two,flip])
def reversal : heawoodGraph ≃g heawoodGraph where
  toEquiv := Fin.revPerm
  map_rel_iff' := by
    intro i j
    rw [adjIff, adjIff]
    revert i j
    decide +kernel

theorem positionSym (f : Frame) (i : Fin 14) : mirror (framePt f i) = framePt f (reversal i) := by
  change flip (framePt f i) = framePt f i.rev
  fin_cases i <;> ext n <;> fin_cases n <;> simp [flip,framePt,Frame.xx,Frame.yy] <;> ring



theorem negApprox {a : Ball} {x : ℝ} (h : a.fits x) : (⟨-a.c,a.r⟩ : Ball).fits (-x) := by
  unfold Ball.fits at *
  push_cast
  rwa [show -x- -(a.c:ℝ) = -(x-a.c) by ring, abs_neg]

theorem realizedBoxes {x : ℝ} (hx : seed.fits x) : BoxesFit (realization x) := by
  have hD := approxD hx
  have nD := negApprox hD
  have hS := approxS hx
  have nS := negApprox hS
  have hT := approxT hx
  have nT := negApprox hT
  have hU := approxU hx
  have nU := negApprox hU
  have hV := approxV hx
  have nV := negApprox hV
  have hR := approxR hx
  have nR := negApprox hR
  have hJ := approxJ hx
  have nJ := negApprox hJ
  have hW := approxW hx
  have nW := negApprox hW
  have hK := approxK hx
  have nK := negApprox hK
  intro i
  fin_cases i
  · exact ⟨by norm_num [bx, Frame.xx, Ball.fits], hS⟩
  · exact ⟨Ball.widen nU (by decide +kernel), hV⟩
  · exact ⟨hW, hK⟩
  · exact ⟨Ball.widen nR (by decide +kernel), hJ⟩
  · exact ⟨by norm_num [bx, Frame.xx, Ball.fits], Ball.widen nS (by decide +kernel)⟩
  · exact ⟨Ball.widen nD (by decide +kernel), by norm_num [byy, Frame.yy, Ball.fits]⟩
  · exact ⟨by norm_num [bx, Frame.xx, Ball.fits], hT⟩
  · exact ⟨by norm_num [bx, Frame.xx, Ball.fits], hT⟩
  · exact ⟨hD, by norm_num [byy, Frame.yy, Ball.fits]⟩
  · exact ⟨by norm_num [bx, Frame.xx, Ball.fits], Ball.widen nS (by decide +kernel)⟩
  · exact ⟨hR, hJ⟩
  · exact ⟨Ball.widen nW (by decide +kernel), hK⟩
  · exact ⟨hU, hV⟩
  · exact ⟨by norm_num [bx, Frame.xx, Ball.fits], hS⟩

theorem coordsIn (x : ℝ) (i : Fin 14) (j : Fin 2) : framePt (realization x) i j ∈ ℚ⟮x⟯ := by
  have two : (2:ℝ) ∈ ℚ⟮x⟯ := natCast_mem _ 2
  fin_cases i <;> fin_cases j
  · exact div_mem (one_mem _) two
  · exact div_mem (evIn x coeffS) two
  · exact div_mem (neg_mem (evIn x coeffU)) two
  · exact div_mem (evIn x coeffV) two
  · exact div_mem (evIn x coeffW) two
  · exact div_mem (evIn x coeffK) two
  · exact div_mem (neg_mem (evIn x coeffR)) two
  · exact div_mem (evIn x coeffJ) two
  · exact div_mem (one_mem _) two
  · exact div_mem (neg_mem (evIn x coeffS)) two
  · exact div_mem (neg_mem (evIn x coeffD)) two
  · exact div_mem (zero_mem _) two
  · exact div_mem (neg_mem (one_mem _)) two
  · exact div_mem (evIn x coeffT) two
  · exact div_mem (neg_mem (neg_mem (one_mem _))) two
  · exact div_mem (evIn x coeffT) two
  · exact div_mem (evIn x coeffD) two
  · exact div_mem (zero_mem _) two
  · exact div_mem (neg_mem (one_mem _)) two
  · exact div_mem (neg_mem (evIn x coeffS)) two
  · exact div_mem (evIn x coeffR) two
  · exact div_mem (evIn x coeffJ) two
  · exact div_mem (neg_mem (evIn x coeffW)) two
  · exact div_mem (evIn x coeffK) two
  · exact div_mem (evIn x coeffU) two
  · exact div_mem (evIn x coeffV) two
  · exact div_mem (neg_mem (one_mem _)) two
  · exact div_mem (evIn x coeffS) two

end Heawood18

open Heawood18 OMA.S_mo_244604

theorem OMA.solution : type_of% @OMA.S_mo_244604.main := by
  obtain ⟨x,hbox,hroot⟩ := seedExists
  let f := realization x
  have hb : BoxesFit f := realizedBoxes hbox
  let drawing : Drawing := ⟨⟨framePt f, pointsInjective f hb⟩, fun {i j} e =>
    (distEq f i j).2 (edgeLengths f (circles x hroot) i j ((adjIff i j).1 e))⟩
  refine ⟨drawing,18,by decide,?_,?_,?_,?_⟩
  · intro i j h w; exact noInterior f hb h w
  · intro i j h; exact noExtra f hb i j h
  · exact ⟨reversal,mirror,⟨0,by decide⟩,positionSym f⟩
  · intro i j; exact degreeOfMem hroot (coordsIn x i j)
