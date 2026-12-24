import OMAStatements.S_oeis_a159825

-- Reduction oeis-a159825.R3. Credit: @Chirsted
/-!
Reduce A159825 to two families of integer certificates, with no real numbers
or continued fractions in either open problem. For x = exp (exp (exp 1)),
the certificates give two small errors in simultaneous approximation of x
and x squared. Their signs put them on different lines. An integral relation
would put both on a single line as soon as the precision exceeds its height.

We compute bounds by enclosing exp (t/n) between 1 + t/n and 1/(1 - t/n)
and squaring k times for n = 2^k. Use scale D = n^2 throughout. Each certificate
is checked using only natural number arithmetic and k iterations of squaring
with rounding. The lemma exclude_1000 proves the exclusion unconditionally
for 0 < |a| + |b| ≤ 2 * 10^1000 and every constant coefficient c. The two
hypotheses ask for witnesses only above this bound.
-/
namespace OMA.R_oeis_a159825_R3

-- At scale D, enclose the exponential by rounding outwards after each squaring.
lemma square_bounds (D i L U : ℕ) (hD : 0 < D) (t : ℝ)
    (ht : 0 ≤ t) (hl : (L : ℝ) ≤ D * t) (hu : (D : ℝ) * t ≤ U) :
    (((fun z : ℕ => z^2 / D)^[i] L : ℕ) : ℝ) ≤ D * t^(2^i) ∧
    (D : ℝ) * t^(2^i) ≤ (((fun z : ℕ => z^2 / D + 1)^[i] U : ℕ) : ℝ) := by
  have d : (0 : ℝ) < D := by exact_mod_cast hD
  induction i with
  | zero => simpa only [pow_zero, pow_one, Function.iterate_zero_apply] using And.intro hl hu
  | succ i ih =>
    rw [pow_succ 2 i, pow_mul, Function.iterate_succ_apply', Function.iterate_succ_apply']
    let l := (fun z : ℕ => z^2 / D)^[i] L
    let u := (fun z : ℕ => z^2 / D + 1)^[i] U
    have hl' : (l : ℝ)^2 ≤ ((D : ℝ) * t^(2^i))^2 := pow_le_pow_left₀ (by positivity) ih.1 2
    have hu' : ((D : ℝ) * t^(2^i))^2 ≤ (u : ℝ)^2 := pow_le_pow_left₀ (by positivity) ih.2 2
    constructor
    · have hb : ((l^2 / D : ℕ) : ℝ) * D ≤ (l : ℝ)^2 := by exact_mod_cast Nat.div_mul_le_self (l^2) D
      apply (mul_le_mul_iff_left₀ d).mp
      exact (hb.trans hl').trans_eq (by ring)
    · have hb : (u : ℝ)^2 < (D : ℝ) * ((u^2 / D + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_mul_div_succ (u^2) hD
      apply (mul_le_mul_iff_right₀ d).mp
      exact le_trans (le_of_eq (by ring)) (hu'.trans hb.le)

lemma exp_bounds (k D L U : ℕ) (hD : 0 < D) (x : ℝ) (hx : 0 ≤ x)
    (hl : (L : ℝ) ≤ D * x) (hu : (D : ℝ) * x ≤ U) (hU : U < D * 2^k) :
    let n := 2^k
    (((fun z : ℕ => z^2 / D)^[k] (D + L/n) : ℕ) : ℝ) ≤ D * Real.exp x ∧
    (D : ℝ) * Real.exp x ≤
      (((fun z : ℕ => z^2 / D + 1)^[k] (D*D*n / (D*n-U) + 1) : ℕ) : ℝ) := by
  let n : ℕ := 2^k
  have dn : 0 < n := by unfold n; positivity
  have dn' : (0 : ℝ) < n := by exact_mod_cast dn
  have d : (0 : ℝ) < D := by exact_mod_cast hD
  have hh : (U : ℝ) < D * (n : ℝ) := by exact_mod_cast hU
  have hy : x / n < 1 := (div_lt_iff₀ dn').mpr (by nlinarith)
  have low : ((D + L/n : ℕ) : ℝ) ≤ D * Real.exp (x / n) := by
    have h : ((L/n : ℕ) : ℝ) * n ≤ L := by exact_mod_cast Nat.div_mul_le_self L n
    have h' : ((L/n : ℕ) : ℝ) ≤ D * (x / n) := by
      rw [← mul_div_assoc]
      exact (le_div_iff₀ dn').mpr (h.trans hl)
    rw [Nat.cast_add]
    linarith only [h', mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x / n)) d.le]
  have high : D * Real.exp (x / n) ≤ ((D*D*n / (D*n-U) + 1 : ℕ) : ℝ) := by
    let A := D*D*n / (D*n-U) + 1
    have h : ((D*D*n : ℕ) : ℝ) < ((D*n-U : ℕ) : ℝ) * (A : ℝ) := by
      exact_mod_cast Nat.lt_mul_div_succ (D*D*n) (Nat.sub_pos_of_lt hU)
    rw [Nat.cast_sub (show U ≤ D*n from hU.le)] at h
    simp only [Nat.cast_mul] at h
    have ha : 0 ≤ (A : ℝ) := Nat.cast_nonneg _
    refine (mul_le_mul_of_nonneg_left (Real.exp_bound_div_one_sub_of_interval
      (div_nonneg hx dn'.le) hy) d.le).trans ?_
    change (D : ℝ) * (1 / (1 - x / n)) ≤ (A : ℝ)
    rw [← mul_div_assoc, div_le_iff₀ (sub_pos.mpr hy)]
    apply (mul_le_mul_iff_left₀ (mul_pos d dn')).mp
    have he : x / n * (n : ℝ) = x := div_mul_cancel₀ _ dn'.ne'
    linarith only [h, mul_le_mul_of_nonneg_right hu ha,
      congrArg (fun y : ℝ => y * D * A) he]
  have step := square_bounds D k _ _ hD _ (Real.exp_pos _).le low high
  rw [← Real.exp_nat_mul, show ((2^k : ℕ) : ℝ) * (x / n) = x from mul_div_cancel₀ _ dn'.ne'] at step
  exact step

lemma tower_bounds (k D : ℕ) (d : 0 < D) :
    let n := 2^k
    let lo := fun L : ℕ => (fun z : ℕ => z^2 / D)^[k] (D + L/n)
    let hi := fun U : ℕ => (fun z : ℕ => z^2 / D + 1)^[k] (D*D*n / (D*n-U) + 1)
    let x := Real.exp (Real.exp (Real.exp 1))
    D < D*n → hi D < D*n → hi (hi D) < D*n →
    (lo (lo (lo D)) : ℝ) ≤ D*x ∧ (D : ℝ)*x ≤ hi (hi (hi D)) := by
  intro n lo hi x h0 h1 h2
  have e := exp_bounds k D D D d 1 zero_le_one (by simp) (by simp) h0
  have ee := exp_bounds k D (lo D) (hi D) d _ (Real.exp_pos _).le e.1 e.2 h1
  exact exp_bounds k D (lo (lo D)) (hi (hi D)) d _ (Real.exp_pos _).le ee.1 ee.2 h2

-- Each hypothesis below is purely about natural numbers. At height B find
-- two scaled errors of magnitude below 1/B, with the indicated signs.
-- The number of squarings k and the triple q,p,r may depend on B and the signs.
def H1 : Prop :=
  ∀ B : ℕ, 2*10^1000 < B → ∃ k q p r : ℕ,
    let n := 2^k
    let D := n^2
    let lo := fun L : ℕ => (fun z : ℕ => z^2 / D)^[k] (D + L/n)
    let hi := fun U : ℕ => (fun z : ℕ => z^2 / D + 1)^[k] (D*D*n / (D*n-U) + 1)
    let L := lo (lo (lo D))
    let U := hi (hi (hi D))
    D < D*n ∧ hi D < D*n ∧ hi (hi D) < D*n ∧
    p*D < q*L ∧ B*q*U < (B*p+1)*D ∧
    r*D^2 < q*L^2 ∧ B*q*U^2 < (B*r+1)*D^2

def H2 : Prop :=
  ∀ B : ℕ, 2*10^1000 < B → ∃ k q p r : ℕ,
    let n := 2^k
    let D := n^2
    let lo := fun L : ℕ => (fun z : ℕ => z^2 / D)^[k] (D + L/n)
    let hi := fun U : ℕ => (fun z : ℕ => z^2 / D + 1)^[k] (D*D*n / (D*n-U) + 1)
    let L := lo (lo (lo D))
    let U := hi (hi (hi D))
    D < D*n ∧ hi D < D*n ∧ hi (hi D) < D*n ∧
    p*D < q*L ∧ B*q*U < (B*p+1)*D ∧
    q*U^2 < r*D^2 ∧ B*r*D^2 < B*q*L^2+D^2

lemma signed_error (pos : Bool) (B D q p L U : ℕ) (x : ℝ)
    (hB : 0 < B) (hD : 0 < D) (hl : (L : ℝ) ≤ D*x) (hu : (D : ℝ)*x ≤ U)
    (h : if pos then p*D < q*L ∧ B*q*U < (B*p+1)*D
         else q*U < p*D ∧ B*p*D < B*q*L+D) :
    (if pos then 0 < (q : ℝ)*x-p else (q : ℝ)*x-p < 0) ∧
    |(q : ℝ)*x-p| < 1/(B : ℝ) := by
  have bd : (0 : ℝ) < B := by exact_mod_cast hB
  have dd : (0 : ℝ) < D := by exact_mod_cast hD
  have lb := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) q)
  have ub := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) q)
  cases pos with
  | true =>
    change p*D < q*L ∧ B*q*U < (B*p+1)*D at h
    have h1 : (p : ℝ)*D < q*(L : ℝ) := by exact_mod_cast h.1
    have h2 : (B : ℝ)*q*U < (B*p+1)*D := by exact_mod_cast h.2
    have he : 0 < (q : ℝ)*x-p := by
      apply (mul_lt_mul_iff_left₀ dd).mp
      linarith only [h1,lb]
    refine ⟨he, ?_⟩
    rw [abs_of_pos he, lt_div_iff₀ bd]
    apply (mul_lt_mul_iff_left₀ dd).mp
    linarith only [h2, mul_le_mul_of_nonneg_left ub bd.le]
  | false =>
    change q*U < p*D ∧ B*p*D < B*q*L+D at h
    have h1 : (q : ℝ)*U < p*(D : ℝ) := by exact_mod_cast h.1
    have h2 : (B : ℝ)*p*D < B*q*(L : ℝ)+D := by exact_mod_cast h.2
    have he : (q : ℝ)*x-p < 0 := by
      apply (mul_lt_mul_iff_left₀ dd).mp
      linarith only [h1,ub]
    refine ⟨he, ?_⟩
    rw [abs_of_neg he, lt_div_iff₀ bd]
    apply (mul_lt_mul_iff_left₀ dd).mp
    linarith only [h2, mul_le_mul_of_nonneg_left lb bd.le]

lemma signed_return (pos : Bool) (B : ℕ) (hB : 0 < B)
    (cert : ∃ k q p r : ℕ,
      let n := 2^k
      let D := n^2
      let lo := fun L : ℕ => (fun z : ℕ => z^2 / D)^[k] (D + L/n)
      let hi := fun U : ℕ => (fun z : ℕ => z^2 / D + 1)^[k] (D*D*n / (D*n-U) + 1)
      let L := lo (lo (lo D))
      let U := hi (hi (hi D))
      D < D*n ∧ hi D < D*n ∧ hi (hi D) < D*n ∧
      p*D < q*L ∧ B*q*U < (B*p+1)*D ∧
      (if pos then r*D^2 < q*L^2 ∧ B*q*U^2 < (B*r+1)*D^2
       else q*U^2 < r*D^2 ∧ B*r*D^2 < B*q*L^2+D^2)) :
    let x := Real.exp (Real.exp (Real.exp 1))
    ∃ q p r : ℕ, (0 < (q : ℝ)*x-p ∧ |(q : ℝ)*x-p| < 1/B) ∧
      (if pos then 0 < (q : ℝ)*x^2-r else (q : ℝ)*x^2-r < 0) ∧
      |(q : ℝ)*x^2-r| < 1/B := by
  intro x
  obtain ⟨k,q,p,r,h0,h1,h2,h3,h4,h5⟩ := cert
  let n : ℕ := 2^k
  let D := n^2
  let lo := fun L : ℕ => (fun z : ℕ => z^2 / D)^[k] (D + L/n)
  let hi := fun U : ℕ => (fun z : ℕ => z^2 / D + 1)^[k] (D*D*n / (D*n-U) + 1)
  let L := lo (lo (lo D))
  let U := hi (hi (hi D))
  have d : 0 < D := by unfold D n; positivity
  have h := tower_bounds k D d h0 h1 h2
  have l : (L : ℝ) ≤ D*x := h.1
  have u : (D : ℝ)*x ≤ U := h.2
  refine ⟨q,p,r,signed_error true B D q p L U x hB d l u (And.intro h3 h4), ?_⟩
  apply signed_error pos B (D^2) q r (L^2) (U^2) (x^2) hB (by positivity) _ _ h5
  · rw [Nat.cast_pow, Nat.cast_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) l 2
  · rw [Nat.cast_pow D 2, Nat.cast_pow U 2, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) u 2

-- A relation forces every sufficiently accurate error vector onto one line.
lemma error_line (x : ℝ) (a b c : ℤ) (B : ℕ) (hB : 0 < B)
    (hh : 0 < |(a : ℝ)| + |(b : ℝ)|) (hb : |(a : ℝ)| + |(b : ℝ)| ≤ B)
    (h : (a : ℝ)*x^2 + b*x + c = 0) (q p r : ℕ)
    (hu : |(q : ℝ)*x-p| < 1/B) (hv : |(q : ℝ)*x^2-r| < 1/B) :
    (a : ℝ)*(q*x^2-r) + b*(q*x-p) = 0 := by
  let z : ℤ := -(a*r+b*p+c*q)
  have hz : (a : ℝ)*(q*x^2-r) + b*(q*x-p) = z := by
    unfold z
    push_cast
    linear_combination q * h
  let m := max |(q : ℝ)*x^2-r| |(q : ℝ)*x-p|
  have d : (0 : ℝ) < B := by exact_mod_cast hB
  have small : |(z : ℝ)| < 1 := by
    rw [← hz]
    refine lt_of_le_of_lt (abs_add_le _ _) ?_
    rw [abs_mul, abs_mul]
    calc
      _ ≤ |(a : ℝ)| * m + |(b : ℝ)| * m := add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
      _ = (|(a : ℝ)| + |(b : ℝ)|)*m := (add_mul _ _ _).symm
      _ < (|(a : ℝ)| + |(b : ℝ)|)*(1/B) := mul_lt_mul_of_pos_left (max_lt hv hu) hh
      _ ≤ (B : ℝ)*(1/B) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = 1 := mul_div_cancel₀ _ d.ne'
  have hsmall : |z| < (1 : ℤ) := by exact_mod_cast small
  have hzero : z = 0 := by
    obtain ⟨hl,hu'⟩ := abs_lt.mp hsmall
    omega
  exact hz.trans (by rw [hzero, Int.cast_zero])

-- Two certificates at just ONE scale already exclude a whole coefficient region.
lemma exclude_at_height (x : ℝ) (B : ℕ) (hB : 0 < B)
    (same : ∃ q p r : ℕ, (0 < (q : ℝ)*x-p ∧ |(q : ℝ)*x-p| < 1/B) ∧
      0 < (q : ℝ)*x^2-r ∧ |(q : ℝ)*x^2-r| < 1/B)
    (opp : ∃ q p r : ℕ, (0 < (q : ℝ)*x-p ∧ |(q : ℝ)*x-p| < 1/B) ∧
      (q : ℝ)*x^2-r < 0 ∧ |(q : ℝ)*x^2-r| < 1/B)
    (a b c : ℤ) (hh : 0 < |(a : ℝ)| + |(b : ℝ)|) (hb : |(a : ℝ)| + |(b : ℝ)| ≤ B) :
    (a : ℝ)*x^2 + b*x + c ≠ 0 := by
  intro h
  obtain ⟨q,p,r,⟨u,hu⟩,v,hv⟩ := same
  obtain ⟨s,t,w,⟨y,hy⟩,z,hz⟩ := opp
  have h₁ := error_line x a b c B hB hh hb h q p r hu hv
  have h₂ := error_line x a b c B hB hh hb h s t w hy hz
  have hd := sub_pos.mpr (lt_trans (mul_neg_of_neg_of_pos z u) (mul_pos v y))
  have ha : (a : ℝ) = 0 := by
    apply (mul_eq_zero.mp _).resolve_right hd.ne'
    linear_combination (s*x-t)*h₁ - (q*x-p)*h₂
  rw [ha, zero_mul, zero_add] at h₁
  have hb' := (mul_eq_zero.mp h₁).resolve_right u.ne'
  simp only [ha,hb',abs_zero,add_zero,lt_self_iff_false] at hh

-- A concrete unconditional result for A159825. The kernel checks all witnesses.
set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem exclude_1000 (a b c : ℤ) (hh : 0 < |(a : ℝ)| + |(b : ℝ)|)
    (hb : |(a : ℝ)| + |(b : ℝ)| ≤ ((2*10^1000 : ℕ) : ℝ)) :
    let x := Real.exp (Real.exp (Real.exp 1))
    (a : ℝ)*x^2 + b*x + c ≠ 0 := by
  intro x
  have d : 0 < (2*10^1000 : ℕ) := by positivity
  refine exclude_at_height x (2*10^1000) d (signed_return true _ d ?_) (signed_return false _ d ?_) a b c hh hb
  · refine ⟨10081,
      1156750087471572110877742390954231963622945573691695376729007533431188151111503948750683745307861117251009971753173815832272244147952702889744248154984246678413479019860467914911167360307624174089972563355705372684010511770068856010837084273063557972040993970916371142209378496072270323981324304370303827807367123284859748243022177497735404056545866722806677964366442292396679278528925098024086999946566739998497000685847186341388048567529122002066124580577437120990185871716440207965762331193620029530627888091810497352076916354720679876008706332990084227587048842460568348023259468684441810615178783346785805945407854072996690066768682765615758167266150871215975668613799754306828896394365776191563764522496980047129995591116249665570840586110912730693646516036030226891321529023000649009087035797445303663815903276197818717838650638856930694151773909871257200288678819292467995125865596274594242788190987011737066589741978112398430891280001908216106210905484734782796187313120451492125830717841358663066856668878375425957661203921985845623370099677191188220794408026698155643556831786605357822687122416579723007981642922337805526188651110698741284807333612019593585577157905067862829046632354684409716602048727717137688327923949233082566573685071406960545743444277969473849464475001339759142482724268558844152350171612419011300372076832355877051708256277100689766829356493381294440510141616961547735739794087431518509004404428178123622176206220182758614270762044048993740223150731016177520456307960359145534768030772730498307126796302477192282352397117089737865618723602100081278069190546947601510894326903600492171117578063826080623978280604597138554403246569076155986829335938951779200872556801098697859748422868733966035576885796697509461923031915215647162802107811324648893221850192046137118903731543854683198575959430474096577345797568113888741218667380146353005828263600070259303992103583374019350326104939107722479300136896704401496087988932172735800077383796377955741441733821606150370805216341,
      4412167688072374933085849017587756352242139311270832217616758259965533338077751286461586069948064521962364557851285534729656108539516998858613504533898520135477706777482282648286116687935599870877437901920439615768259053208290450563362409722070285696130530455970950408011956097709472819779626593362281039445976655277975931095471897363179756788832224383424722817131513440194638006698343765783296096241357340253149443105312941075645212393256784535161298161493752687329771439204573016109895745666383089555450424616431320122040169507019271864075918094001859428484752409019079144994150919139137492789869385203369100704830465508635750819840136290420527271394170220518351649276970176531734125914618055918874785595809578164116581769900022107999021049928961139510006777150076317166722578400702411625655318826496620661390179660985106260869249052399751584396383005364696312970328173011690391055934365999767438701587556791112299665331712591565353584992312565687178790123441621623039783741916239409489708792498729690839856710115432489047265153632888239409481035418237025460749190196290168708656617539747867592814334523557634313815072754350609016949046805658109939014265769589728651032086914631258583130558861537323180770744965649013829448194206548123231224182709483005725568397521777772837425739481875354985592155394797089400175720610297474359969003782343094508345144775231489467700082446826371571402803495240923449855117551383430978205067565042948612863348738447726278380118573901550613065201899518879079529432262075851923740232768921930712029098720603485075466049554064762933352534371870798348689268552051512038895148719855631612684353728792530349726346102138528227834387402980482501520291594829631721898784084386388056823261188572007775790205724025631097332023219808704305267452622730441244072464030116420463142049820416017413275981558295915510468650413532339272232595452598991884451357345831581239578380545426103269481617088045896068584097538384255179087179048846067276310511999745018621627424907031637018343351572668102,
      16829239019312670479675516289152103616614787553149914550499482734636143290028602711592765923284034926487020252293291008313706383851605234437608994787513437513521246905645736753205906922371141321797448580978471518648826960702340922723000947255088528655792737960485020609656638464305943721383781422372430760425041540877347060338964484086806128504148348197033476540856245948560001025602238248710798241435098002969069524296972030678180017734391922438032511383185499326182216744559656129500544920904553642821194173234831978185468556435438626055441513742148587488775713395267055419119131646926585881728685520009206626364999359364726047522035419990454540606578575996173686402950836681817274121764865777161437179759566432335623212135424523387090504650466546292556340921097331273294551663395696537680150908751728475039929290941862692508094423743575069692359273615759755444188094469162656080513317509664340433064617358186195462026669478532412945219902746551776718343489759023443382866025248172548320670704288289447733996567415590708488167136751316848152180793362984207246535418101954380419933780077127497593343873262321666583180239444971707542188403105237672728477036904575292561926033727805251463775272542837044948443688240010204281176113917283994455950568072477562302917878497645862863213912207796448679092090405746252354633735919128138533870739922113452107289369319453977703845526086802602143910230661936548738643661956931347044445711583128011687848982835051533378519765536562680366495776377101609889514175074118248220955865352891782164048889926620022157810675826508261894162251913129373170789950997518434452351051163620290555364089241646604679899175904536058735506657179018015814451847108964699641906799609827460088994521082722771993170787676323630167544301475887283074351058205098890561187539736863891907201847395019835099464438129461132631005697764158653970942419571847536637062113622128822076270621427192482383725931678378381519381196830139507938049551062131641703067774212202741110500210616210653745042937324340345676760, ?_⟩
    decide +kernel
  · refine ⟨10081,
      169866678013880584790947739355842807266104469989842943080335263273768359001685684095972421285187493796598739358579636072292058175468784871897285219734185552529242027349173388937144777585710810605795379985126244388972950896197604696607484127400414544210124078403451137969891902392032116851595127180486851686827492648562759692168588911651272385998649941522178697920554911499770679956531089594044689981530028338513068116810504548328864370212271559609931938059140905921838641627328192157992143982974983055509795033906407490235367031602753319103279386552470414347540604895614762739736808740054548701613966850929734969189658460185474114455175520876875681533152149965227062221617513237970806929704938871265479622347633606182377816963896792403774382682856297465760441086011101601824401134018570272752928444369782750039441564912276036340382904462148512205970329004907622659806440222567114775432501481872652052735263976423933383942524397225485639812780472780014428436389727552749488668257182899863530268468622289735700141810151297068514715649970524691026428897708918888158572871520122667096813441176220853828938232479551737515526905216620424305712984320129241185863745414930232140582750349386234401604186202454248801733611558514734187112618606542370330036994987131117750421795849675263516725050281143375908721570337402923744556650830201400551354090833650296744537545648740123295335161483768378158312324944170989371269778028089424550259206746565685675707840395060541619750742282362208872449924667473745221092649821261450351538291910434942058825169116253437628732901021676075868956564274944199033743361778637945788624231101221959780147505401704479576504987605102826375619916780369594414764862109844007196646419554238532288049984899742881109737026584661848907212210576326214562484279590518198459476808647299467986188079122510322701766458528746582118286164044656451771935803592596961429135723374975504102874908257460825800300657057027539290475215339525275493748146734800403279910933089629816727732036746572161151991231848,
      647918920543377083075737290392984463411343786218014211793917779404181512835934487607807791995864912931054081620053829562345996699630833891300881537775053142310003893665073054850933562380964521827523705393493426770378572656184976767586172084793326807630585743358055133403783674782490639184718380162339517007300633400936117537415273343377885144700628563401489632565333848459305178691970222071371936539055303492364979619789447104866460356578161640679773462481046741914720461007448179750824382300500894206740742603324894731817639837013517599554089787291309894101867597184289739244328496635236353020961888708967158138853291333565003319387189383381250013577495376129961877701810138289189399340485002572094067935377154964897590873782129557078578683689668142064289378352058748307814405409459519580710016958352839415186491920878143307992039723432872081520368439255182189926485145404422308818660096594526966352894531436620933596194018271071466190211807366742238886768370532093164534302866213708418465589984301530971922697825752824869714337695045483853796863468316000894965347969146418168525974885520925407819530535050596002126285212399171678417310589409069609306792848724782973327378805264598860973594087771375843626659067222072680493108006058617273392598023564094729959356372469060710604240932158981709202144827407564642067630192730559737021768786389635623864804374099580852986398539627923090629828065239472691391356003535917297118162994647608638030571559279615655119567475458408855330380827178840413747505076629111619152008426944078091933350551245736499558732896306563497331509173821400697565771595205681437978679976646114177807317206929092960436498299413326287945000966210230057240457938412440892716572105000609238957404482858768036769328815332060298089669127962215186757491138347153659782990063202382219253251413490369908858853065725597497529593532546159865251950852258752275344190265808259513162550406910013584253385554236497093287178864801933789893280143195927919753085181696068427382903674903202702141314535056559936,
      2471343600207400839047301217479242335166918165246481381950450813661396145453831614202258854414377464643613487026464368491083544588352341685009009825498529812191494653835244756761768598866420892331107111002664939522514282294440687802579859330245046010041348537122321368703699606114877599872753719275449777608995981061538160880200402923618646267979546459091849143172473816816050633093870486309265664030095174843054995861910014984241109020711082003298568357184989114347671409360844047509904421426615243750425072393181667765578911893617979222520465610780764885531397128188482101123432552614283813693710617591491553897886749665521287944809117855069489451647522029463803855423029534381110769810354772299782971176067196977907351727486923896255930922454946416182610860010534404624372335544103148958475260150037593329522068462152725794781970393188850050931070354574478149358106275393736795787580545619162408339395823244108669468317012991919332582131644227409062912874205961413809376425281370253564737000765208592355501543706214462356369860879857872980974276488707118349188234876490938637677038919941317437641276161941101036741961846061296784697181478925233531094278600174753733757550445291032197775122893881771766514747784321618137995486989971430663716384777093085441245045895588739161064704535969766061798051211276414248756269953486820245907047094983351311559193468505102452354521237704317572952644793339876708099393487175884135136196280488954904972054777814526671229088935364504475000893281576823422385769000196557936648215610325867026791979180175601859055514748054210772737571754432713139235093475514800605549666636135955993296123500811868881594356666106003394967837332019525342358430150024545380958070163284819538643285048311670567517406772926662848351369097653149729862082312462582450764456416769739429534579289725981611034622050883744035524129713316609976281231101185130745575121395788545498297222972198491420089236761592852432041079060295777977231300791266563782714509042296380014499778934833349505416474564776511918312251, ?_⟩
    decide +kernel

-- The continued fraction lemmas from cf_chain through quadratic_of_periodic
-- are adapted from @teamwong111, note #2404709 and PR #263119 (R2).
-- Source: https://github.com/teamwong111/open-math-agents/blob/d71503a7800894704a1baa972279142de726dff6/reductions/oeis-a159825.R2.lean#L17-L176
-- We only need the integral equation here, without the discriminant conclusion.
lemma cf_chain (x : ℝ) (hx : Irrational x) :
    ∃ u : ℕ → ℝ, u 0 = x ∧ (∀ n : ℕ, 1 < u (n + 1)) ∧
      (∀ n : ℕ, u n = (⌊u n⌋ : ℝ) + (u (n + 1))⁻¹) ∧ (∀ n : ℕ, Irrational (u n)) ∧
      (∀ n : ℕ, (GenContFract.of x).partDens.get? n = some (⌊u (n + 1)⌋ : ℝ)) := by
  let g : ℝ → ℝ := fun y => (Int.fract y)⁻¹
  let u : ℕ → ℝ := fun n => g^[n] x
  have hs (n : ℕ) : u (n + 1) = (Int.fract (u n))⁻¹ := Function.iterate_succ_apply' g n x
  have hi (n : ℕ) : Irrational (u n) := by
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [hs]
      exact (ih.sub_intCast ⌊u n⌋).inv
  have hf (n : ℕ) : 0 < Int.fract (u n) := Int.fract_pos.mpr ((hi n).ne_int _)
  have ht (n : ℕ) : GenContFract.IntFractPair.stream x n =
      some (GenContFract.IntFractPair.of (u n)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hs]
      exact GenContFract.IntFractPair.stream_succ_of_some ih (hf n).ne'
  refine ⟨u, rfl, ?_, ?_, hi, ?_⟩
  · intro n
    rw [hs]
    exact (one_lt_inv₀ (hf n)).mpr (Int.fract_lt_one _)
  · intro n
    rw [hs, inv_inv, Int.floor_add_fract]
  · intro n
    exact GenContFract.partDen_eq_s_b
      (GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream (ht (n + 1)))

-- Equal digits give a two-step expansion of the distance between complete quotients.
lemma return_of_digits (u : ℕ → ℝ) (hu : ∀ n : ℕ, 1 < u (n+1))
    (hs : ∀ n : ℕ, u n = (⌊u n⌋ : ℝ) + (u (n+1))⁻¹)
    (N p : ℕ) (hd : ∀ n, N ≤ n → ⌊u (n+1+p)⌋ = ⌊u (n+1)⌋) :
    u (N+1+p) = u (N+1) := by
  let d : ℕ → ℝ := fun n => |u (n+1+p) - u (n+1)|
  have pos (n : ℕ) : 0 < u (n+1) := lt_trans zero_lt_one (hu n)
  have bdd (n : ℕ) (hn : N ≤ n) : d n ≤ 1 := by
    have h := Int.floor_le (u (n+1+p))
    have k := Int.lt_floor_add_one (u (n+1+p))
    rw [hd n hn] at h k
    exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (u (n+1))],
      by linarith [Int.floor_le (u (n+1))]⟩
  have step (n : ℕ) (hn : N ≤ n) :
      d (n+1) = d n * (u (n+2+p) * u (n+2)) := by
    have h₁ := pos (n+1+p)
    rw [show n+1+p+1 = n+2+p by omega] at h₁
    have h₂ := pos (n+1)
    have h₃ := hs (n+1+p)
    rw [hd n hn, show n+1+p+1 = n+2+p by omega] at h₃
    change |u (n+2+p) - u (n+2)| = |u (n+1+p) - u (n+1)| * _
    rw [← abs_of_pos (mul_pos h₁ h₂), ← abs_mul, abs_sub_comm (u (n+2+p))]
    congr 1
    rw [hs (n+1), h₃, add_sub_add_left_eq_sub]
    field_simp
  have pair (n : ℕ) : 2 ≤ u (n+1) * u (n+2) := by
    have h : (1 : ℤ) ≤ ⌊u (n+1)⌋ := Int.le_floor.mpr (by simpa using (hu n).le)
    have ha : (1 : ℝ) ≤ ⌊u (n+1)⌋ := by exact_mod_cast h
    rw [hs (n+1), add_mul, inv_mul_cancel₀ (pos (n+1)).ne']
    nlinarith [hu (n+1)]
  have grow (n : ℕ) (hn : N ≤ n) : 2 * d n ≤ d (n+2) := by
    have hp := pair (n+1+p)
    rw [show n+1+p+1 = n+2+p by omega, show n+1+p+2 = n+3+p by omega] at hp
    rw [step (n+1) (by omega), step n hn]
    calc
      _ ≤ d n * (u (n+2+p) * u (n+3+p)) * (u (n+2) * u (n+3)) := by
        have h : 0 ≤ d n := abs_nonneg _
        have h' : 2 ≤ (u (n+2+p) * u (n+3+p)) * (u (n+2) * u (n+3)) := by
          nlinarith [pair (n+1)]
        rw [mul_assoc (d n), mul_comm 2]
        exact mul_le_mul_of_nonneg_left h' h
      _ = _ := by ring
  by_contra hne
  have hd0 : 0 < d N := abs_pos.mpr (sub_ne_zero.mpr hne)
  have lb (k : ℕ) : ((k : ℝ) + 1) * d N ≤ d (N + 2*k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, show N + 2 * (k + 1) = N + 2*k + 2 by omega]
      apply le_trans _ (grow (N+2*k) (by omega))
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hd0.le]
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / d N)
  have := (div_lt_iff₀ hd0).mp hk
  linarith [(lb k).trans (bdd _ (by omega))]

-- The map from the end of a block to its start is fractional linear.
-- Its lower left entry is positive as soon as the block is nonempty.
lemma cf_block (u : ℕ → ℝ) (hu : ∀ n : ℕ, 1 < u (n + 1))
    (hs : ∀ n : ℕ, u n = (⌊u n⌋ : ℝ) + (u (n + 1))⁻¹) (N p : ℕ) :
    ∃ a b c d : ℤ, 0 < a ∧ 0 ≤ c ∧ (0 < p → 0 < c) ∧
      u (N + 1) * (c * u (N + 1 + p) + d) = a * u (N + 1 + p) + b := by
  induction p generalizing N with
  | zero => exact ⟨1, 0, 0, 1, by norm_num, le_rfl, by omega, by simp⟩
  | succ p ih =>
    obtain ⟨a, b, c, d, ha, hc, _, h⟩ := ih (N + 1)
    rw [show N + 1 + 1 + p = N + 1 + p.succ by omega] at h
    let k := ⌊u (N + 1)⌋
    have hk : 0 < k := Int.floor_pos.mpr (hu N).le
    refine ⟨k * a + c, k * b + d, a, b, by positivity, ha.le, fun _ => ha, ?_⟩
    have hstep : u (N + 1) * u (N + 1 + 1) = k * u (N + 1 + 1) + 1 := by
      rw [hs (N + 1), add_mul, inv_mul_cancel₀ (lt_trans zero_lt_one (hu (N + 1))).ne']
    push_cast
    linear_combination (k - u (N + 1)) * h + (c * u (N + 1 + p.succ) + d) * hstep

-- Clearing the denominator in a single step preserves quadraticity.
lemma cf_pullback (u : ℕ → ℝ)
    (hs : ∀ n : ℕ, u n = (⌊u n⌋ : ℝ) + (u (n + 1))⁻¹)
    (hi : ∀ n : ℕ, Irrational (u n)) (n : ℕ)
    (hq : ∃ a b c : ℤ, a ≠ 0 ∧ (a : ℝ) * u n ^ 2 + (b : ℝ) * u n + (c : ℝ) = 0) :
    ∃ a b c : ℤ, a ≠ 0 ∧ (a : ℝ) * u 0 ^ 2 + (b : ℝ) * u 0 + (c : ℝ) = 0 := by
  induction n with
  | zero => exact hq
  | succ n ih =>
    obtain ⟨a, b, c, ha, h⟩ := hq
    have hn := (hi (n + 1)).ne_zero
    have hc : c ≠ 0 := by
      rintro rfl
      apply mul_ne_zero (((hi (n + 1)).intCast_mul ha).add_intCast b).ne_zero hn
      rw [Int.cast_zero] at h
      linear_combination h
    let k := ⌊u n⌋
    apply ih
    refine ⟨c, b - 2 * c * k, a - b * k + c * k ^ 2, hc, ?_⟩
    have ht : u n - k = (u (n + 1))⁻¹ := sub_eq_iff_eq_add'.mpr (hs n)
    push_cast
    calc
      _ = a + b * (u n - k) + c * (u n - k) ^ 2 := by ring
      _ = 0 := by
        rw [ht]
        field_simp
        linear_combination h

lemma quad_of_return (u : ℕ → ℝ) (hu : ∀ n : ℕ, 1 < u (n + 1))
    (hs : ∀ n : ℕ, u n = (⌊u n⌋ : ℝ) + (u (n + 1))⁻¹)
    (hi : ∀ n : ℕ, Irrational (u n)) (N p : ℕ) (hp : 0 < p)
    (he : u (N + 1 + p) = u (N + 1)) :
    ∃ a b c : ℤ, a ≠ 0 ∧ (a : ℝ) * u 0 ^ 2 + (b : ℝ) * u 0 + (c : ℝ) = 0 := by
  obtain ⟨a, b, c, d, _, _, hc, h⟩ := cf_block u hu hs N p
  rw [he] at h
  apply cf_pullback u hs hi (N + 1)
  refine ⟨c, d - a, -b, (hc hp).ne', ?_⟩
  push_cast
  linear_combination h

-- A repeated block gives a genuine quadratic equation for the initial value.
lemma quadratic_of_periodic (x : ℝ) (hx : Irrational x)
    (N p : ℕ) (hp : 0 < p)
    (hd : ∀ n, N ≤ n →
      (GenContFract.of x).partDens.get? (n+p) = (GenContFract.of x).partDens.get? n) :
    ∃ a b c : ℤ, a ≠ 0 ∧
      (a : ℝ) * x ^ 2 + (b : ℝ) * x + (c : ℝ) = 0 := by
  obtain ⟨u, h0, hu, hs, hi, ht⟩ := cf_chain x hx
  have he := return_of_digits u hu hs N p (by
    intro n hn
    have h := hd n hn
    rw [ht, ht, show n+p+1 = n+1+p by omega] at h
    exact Int.cast_injective (α := ℝ) (Option.some.inj h))
  obtain ⟨a,b,c,ha,h⟩ := quad_of_return u hu hs hi N p hp he
  rw [h0] at h
  exact ⟨a,b,c,ha,h⟩

lemma no_relation (h₁ : H1) (h₂ : H2) (a b c : ℤ)
    (hh : 0 < |(a : ℝ)| + |(b : ℝ)|) :
    let x := Real.exp (Real.exp (Real.exp 1))
    (a : ℝ)*x^2 + b*x + c ≠ 0 := by
  by_cases h : |(a : ℝ)| + |(b : ℝ)| ≤ ((2*10^1000 : ℕ) : ℝ)
  · exact exclude_1000 a b c hh h
  obtain ⟨B,hB⟩ := exists_nat_gt (|(a : ℝ)| + |(b : ℝ)|)
  have d : 0 < B := by exact_mod_cast hh.trans hB
  have hbig : 2*10^1000 < B := by exact_mod_cast (lt_of_not_ge h).trans hB
  exact exclude_at_height _ B d (signed_return true B d (h₁ B hbig))
    (signed_return false B d (h₂ B hbig)) a b c hh hB.le

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a159825.main := by
  intro h₁ h₂
  let x := Real.exp (Real.exp (Real.exp 1))
  have hx : Irrational x := by
    apply (irrational_iff_ne_rational x).mpr
    intro a b hb h
    have d : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    have e : x * b = a := (eq_div_iff d).mp h
    apply no_relation h₁ h₂ 0 b (-a) (by simpa using (abs_pos.mpr d))
    change ((0 : ℤ) : ℝ)*x^2 + b*x + ((-a : ℤ) : ℝ) = 0
    rw [Int.cast_zero, zero_mul, zero_add, Int.cast_neg, mul_comm, e, add_neg_cancel]
  constructor
  · change ¬ (GenContFract.of x).Terminates
    rw [GenContFract.terminates_iff_rat]
    rintro ⟨q,hq⟩
    exact hx.ne_rat q hq
  · rintro ⟨N,p,hp,hd⟩
    obtain ⟨a,b,c,ha,h⟩ := quadratic_of_periodic x hx N p hp hd
    have d : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    exact no_relation h₁ h₂ a b c (add_pos_of_pos_of_nonneg (abs_pos.mpr d) (abs_nonneg _)) h

end OMA.R_oeis_a159825_R3
