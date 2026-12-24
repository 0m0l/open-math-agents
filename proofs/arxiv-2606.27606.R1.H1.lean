import OMAReductions.R_arxiv_2606_27606_R1

open Finset

private theorem seg0 (t : ℝ) (lo : 0 ≤ 1000*t) (hi : 1000*t ≤ 13) :
    let U := (10-7*t^2)*(10*(1+t)^2+7*t^2)
    let V := 20*t^3*(10*(1+t)^2+7)
    let K := 100*(1+t)*(1+t+t^2)^2
    0 ≤ -(K - (1007/1000)^2*(U+V)) := by
  intro U V K
  have hl := sub_nonneg.mpr lo
  have hr := sub_nonneg.mpr hi
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 5000000000000000000 by norm_num)
  rw [show 5000000000000000000 * -(K - (1007/1000)^2*(U+V)) =
          367057356619152045 +
          512110972567757535 * (13-1000*t) +
          2012305582135195 * (13-1000*t) * (1000*t-0)^1 +
          1486929395015 * (13-1000*t) * (1000*t-0)^2 +
          75261155 * (13-1000*t) * (1000*t-0)^3 +
          514049 * (1000*t-0)^5 by unfold U V K; ring]
  positivity

private theorem seg13 (t : ℝ) (lo : 13 ≤ 1000*t) (hi : 1000*t ≤ 32) :
    let U := (10-7*t^2)*(10*(1+t)^2+7*t^2)
    let V := 20*t^3*(10*(1+t)^2+7)
    let K := 100*(1+t)*(1+t+t^2)^2
    0 ≤ (4*(1007/1000)^4*U*V - (K - (1007/1000)^2*(U+V))^2) := by
  intro U V K
  have hl := sub_nonneg.mpr lo
  have hr := sub_nonneg.mpr hi
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 25000000000000000000000000000000000000 by norm_num)
  rw [show 25000000000000000000000000000000000000 * (4*(1007/1000)^4*U*V - (K - (1007/1000)^2*(U+V))^2) =
          200293789211108025463945034747918871 +
          403602852585659968158257863214442515 * (32-1000*t) +
          140583505242408603834184702082293025 * (32-1000*t) * (1000*t-13)^1 +
          1889202567526568582755747679372120 * (1000*t-13)^3 +
          6198805908662819262829311999940 * (1000*t-13)^4 +
          7856871688118618573650075624 * (1000*t-13)^5 +
          614144005715695920136909 * (1000*t-13)^6 +
          6826686525669428407519 * (32-1000*t) * (1000*t-13)^6 +
          6576947228035944701 * (32-1000*t) * (1000*t-13)^7 +
          2409339857926939 * (32-1000*t) * (1000*t-13)^8 +
          264246374401 * (32-1000*t) * (1000*t-13)^9 by unfold U V K; ring]
  positivity

private theorem seg32 (t : ℝ) (lo : 32 ≤ 1000*t) (hi : 1000*t ≤ 44) :
    let U := (10-7*t^2)*(10*(1+t)^2+7*t^2)
    let V := 20*t^3*(10*(1+t)^2+7)
    let K := 100*(1+t)*(1+t+t^2)^2
    0 ≤ (4*(1007/1000)^4*U*V - (K - (1007/1000)^2*(U+V))^2) := by
  intro U V K
  have hl := sub_nonneg.mpr lo
  have hr := sub_nonneg.mpr hi
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 25000000000000000000000000000000000000 by norm_num)
  rw [show 25000000000000000000000000000000000000 * (4*(1007/1000)^4*U*V - (K - (1007/1000)^2*(U+V))^2) =
          1017583207784391968241599614891851776 +
          1080672405165848818564740403911720960 * (44-1000*t) +
          18932345532735469567019785744547840 * (44-1000*t) * (1000*t-32)^1 +
          2388745681573623180188192079872000 * (1000*t-32)^3 +
          6947567489838509704403362938880 * (1000*t-32)^4 +
          7884613398284383381335374144 * (1000*t-32)^5 +
          308603545052439262922896 * (44-1000*t) * (1000*t-32)^5 +
          7809639482164094286988 * (44-1000*t) * (1000*t-32)^6 +
          6976093395655862689 * (44-1000*t) * (1000*t-32)^7 +
          2457696944442322 * (44-1000*t) * (1000*t-32)^8 +
          264246374401 * (44-1000*t) * (1000*t-32)^9 by unfold U V K; ring]
  positivity

private theorem seg44 (t : ℝ) (lo : 44 ≤ 1000*t) (hi : 1000*t ≤ 67) :
    let U := (10-7*t^2)*(10*(1+t)^2+7*t^2)
    let V := 20*t^3*(10*(1+t)^2+7)
    let K := 100*(1+t)*(1+t+t^2)^2
    0 ≤ (4*(1007/1000)^4*U*V - (K - (1007/1000)^2*(U+V))^2) := by
  intro U V K
  have hl := sub_nonneg.mpr lo
  have hr := sub_nonneg.mpr hi
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 25000000000000000000000000000000000000 by norm_num)
  rw [show 25000000000000000000000000000000000000 * (4*(1007/1000)^4*U*V - (K - (1007/1000)^2*(U+V))^2) =
          68443000857524668338312605840113664 +
          227083454272891364877588500034355200 * (67-1000*t) +
          73201399632393915433390751213240320 * (1000*t-44)^2 +
          2733574965940674522818311063592960 * (1000*t-44)^3 +
          7419924906207367614531359111680 * (1000*t-44)^4 +
          7823746528568039218199759364 * (1000*t-44)^5 +
          1089406344435352913131876 * (67-1000*t) * (1000*t-44)^5 +
          8572805800639150921212 * (67-1000*t) * (1000*t-44)^6 +
          7270725359575464004 * (67-1000*t) * (1000*t-44)^7 +
          2492313219488853 * (67-1000*t) * (1000*t-44)^8 +
          264246374401 * (67-1000*t) * (1000*t-44)^9 by unfold U V K; ring]
  positivity

private theorem seg67 (t : ℝ) (lo : 67 ≤ 1000*t) (hi : 1000*t ≤ 125) :
    let U := (10-7*t^2)*(10*(1+t)^2+7*t^2)
    let V := 20*t^3*(10*(1+t)^2+7)
    let K := 100*(1+t)*(1+t+t^2)^2
    0 ≤ (4*(1007/1000)^4*U*V - (K - (1007/1000)^2*(U+V))^2) := by
  intro U V K
  have hl := sub_nonneg.mpr lo
  have hr := sub_nonneg.mpr hi
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 25000000000000000000000000000000000000 by norm_num)
  rw [show 25000000000000000000000000000000000000 * (4*(1007/1000)^4*U*V - (K - (1007/1000)^2*(U+V))^2) =
          74178145538874992011596266267335595996 +
          7850416024534855164764876743718636820 * (1000*t-67)^1 +
          286318966204446299885418000247299535 * (1000*t-67)^2 +
          3457426149942161090722869003366200 * (1000*t-67)^3 +
          8311734576616823151848303623180 * (1000*t-67)^4 +
          7456268393458541125749015668 * (1000*t-67)^5 +
          2948723336769629512860566 * (125-1000*t) * (1000*t-67)^5 +
          10237790412269789163472 * (125-1000*t) * (1000*t-67)^6 +
          7882958933420402444 * (125-1000*t) * (1000*t-67)^7 +
          2562338508705118 * (125-1000*t) * (1000*t-67)^8 +
          264246374401 * (125-1000*t) * (1000*t-67)^9 by unfold U V K; ring]
  positivity

private theorem seg125 (t : ℝ) (lo : 125 ≤ 1000*t) (hi : 1000*t ≤ 1000) :
    let U := (10-7*t^2)*(10*(1+t)^2+7*t^2)
    let V := 20*t^3*(10*(1+t)^2+7)
    let K := 100*(1+t)*(1+t+t^2)^2
    0 ≤ (4*1^4*U*V - (K - 1^2*(U+V))^2) := by
  intro U V K
  have hl := sub_nonneg.mpr lo
  have hr := sub_nonneg.mpr hi
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 100000000000000000000000000 by norm_num)
  rw [show 100000000000000000000000000 * (4*1^4*U*V - (K - 1^2*(U+V))^2) =
          1384113655984401702880859375 +
          213875850892066955566406250 * (1000*t-125)^1 +
          1477713654613494873046875 * (1000*t-125)^2 +
          2490048809814453125000 * (1000-1000*t) * (1000*t-125)^2 +
          26493620703125000000 * (1000-1000*t) * (1000*t-125)^3 +
          74199047753906250 * (1000-1000*t) * (1000*t-125)^4 +
          109737782031250 * (1000-1000*t) * (1000*t-125)^5 +
          92854500000 * (1000-1000*t) * (1000*t-125)^6 +
          45118600 * (1000-1000*t) * (1000*t-125)^7 +
          11265 * (1000-1000*t) * (1000*t-125)^8 +
          1 * (1000-1000*t) * (1000*t-125)^9 by unfold U V K; ring]
  positivity

private theorem rootBound (U V K r : ℝ) (u : 0 ≤ U) (v : 0 ≤ V)
    (test : 0 ≤ -(K - r^2*(U+V)) ∨ 0 ≤ 4*r^4*U*V - (K - r^2*(U+V))^2) :
    K ≤ (r*(Real.sqrt U + Real.sqrt V))^2 := by
  have h : K - r^2*(U+V) ≤ 2*r^2*Real.sqrt U*Real.sqrt V := by
    rcases test with h|h
    · exact le_trans (neg_nonneg.mp h) (by positivity)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt u,Real.sq_sqrt v]
    linarith
  nlinarith only [h, congrArg (fun z => r^2*z) (Real.sq_sqrt u),
    congrArg (fun z => r^2*z) (Real.sq_sqrt v)]

private theorem unitBound (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1+t)*(1+t+t^2) ≤ (if 1 ≤ 8*t then (1:ℝ) else 1007/1000) *
      (Real.sqrt ((1 - 7/10*t^2)*((1+t)^3 + 7/10*t^2*(1+t))) +
       Real.sqrt (2*t^3*((1+t)^3 + 7/10*(1+t)))) := by
  let U := (10-7*t^2)*(10*(1+t)^2+7*t^2)
  let V := 20*t^3*(10*(1+t)^2+7)
  let K := 100*(1+t)*(1+t+t^2)^2
  let r : ℝ := if 1 ≤ 8*t then 1 else 1007/1000
  have u : 0 ≤ U := mul_nonneg (by nlinarith) (by positivity)
  have v : 0 ≤ V := by unfold V; positivity
  have b : K ≤ (r*(Real.sqrt U + Real.sqrt V))^2 := by
    apply rootBound U V K r u v
    unfold r
    split
    · exact Or.inr (seg125 t (by linarith) (by linarith))
    by_cases q : 1000*t ≤ 13
    · exact Or.inl (seg0 t (by linarith) q)
    right
    by_cases f : 1000*t ≤ 32
    · exact seg13 t (by linarith) f
    by_cases g : 1000*t ≤ 44
    · exact seg32 t (by linarith) g
    by_cases j : 1000*t ≤ 67
    · exact seg44 t (by linarith) j
    exact seg67 t (by linarith) (by linarith)
  have hr : 0 ≤ r := by unfold r; split <;> norm_num
  have ht2 : 0 ≤ (1+t)/100 := by positivity
  rw [show (1 - 7/10*t^2)*((1+t)^3 + 7/10*t^2*(1+t)) = (1+t)/100*U by unfold U; ring,
    show 2*t^3*((1+t)^3 + 7/10*(1+t)) = (1+t)/100*V by unfold V; ring,
    Real.sqrt_mul ht2, Real.sqrt_mul ht2, ← mul_add]
  change _ ≤ r * _
  rw [mul_left_comm r]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (Real.sqrt _),Real.sq_sqrt ht2]
  exact le_trans (by unfold K; exact le_of_eq (by ring)) (mul_le_mul_of_nonneg_left b ht2)

theorem OMA.solution : OMA.R_arxiv_2606_27606_R1.H1 := by
  intro a b ha hab
  rcases (ha.trans hab).eq_or_lt with h|hb
  · have : a = 0 := by linarith
    simp [this, ← h]
  let t := a / b
  have p := unitBound t (by unfold t; positivity) ((div_le_iff₀ hb).mpr (by linarith))
  have eq : a = b*t := by unfold t; field_simp
  have e : b ≤ 8*a ↔ 1 ≤ 8*t := by
    rw [eq,show 8*(b*t) = b*(8*t) by ring]
    exact (le_mul_iff_one_le_right hb)
  rw [if_congr e rfl rfl,eq,
    show (b*t+b)*( (b*t)^2+b*t*b+b^2) = b^3*((1+t)*(1+t+t^2)) by ring,
    show (b^3 - 7/10*(b*t)^2*b)*((b*t+b)^3 + 7/10*(b*t)^2*(b*t+b)) =
      (b^3)^2*((1 - 7/10*t^2)*((1+t)^3 + 7/10*t^2*(1+t))) by ring,
    show 2*(b*t)^3*((b*t+b)^3 + 7/10*b^2*(b*t+b)) =
      (b^3)^2*(2*t^3*((1+t)^3 + 7/10*(1+t))) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity : 0 ≤ b^3),
    ← mul_add,mul_left_comm _ (b^3)]
  exact mul_le_mul_of_nonneg_left p (by positivity)
