import OMAReductions.R_oeis_a320044_R1_H2_R1

-- Credit: @vavo
open Real Finset


-- Integrating the cosine expansion of cos(t)^47 gives these odd sine coefficients.
-- The normalization makes the approximation equal to one at pi/2.
private noncomputable def weights : Fin 24 → ℝ := ![194982739369178378479801875/154742504910672534362390528,
  59794706739881369400472575/154742504910672534362390528,
  30357312652555156772547615/154742504910672534362390528,
  16865173695863975984748675/154742504910672534362390528,
  9369540942146653324860375/154742504910672534362390528,
  5022543890617798490755875/154742504910672534362390528,
  2549906898313651541460675/154742504910672534362390528,
  1211891235542617184221095/154742504910672534362390528,
  1069315796067015162548025/309485009821345068724781056,
  434889199357398511084125/309485009821345068724781056,
  162017544858638660992125/309485009821345068724781056,
  54945080430320937206025/309485009821345068724781056,
  16849824665298420743181/309485009821345068724781056,
  4638340123080145850225/309485009821345068724781056,
  1136435420355389636625/309485009821345068724781056,
  245334693724364512125/309485009821345068724781056,
  46093184881547271975/309485009821345068724781056,
  7419878541907609635/309485009821345068724781056,
  1002686289446974275/309485009821345068724781056,
  110612381364156375/309485009821345068724781056,
  9565150494904875/309485009821345068724781056,
  608017318280775/309485009821345068724781056,
  25260622885095/309485009821345068724781056,
  514589420475/309485009821345068724781056]

private noncomputable def approx (t : ℝ) : ℝ := ∑ i, weights i * sin ((2*(i.val:ℝ)+1)*t)

private theorem sineStep (u t : ℝ) : sin ((u+4)*t) =
    2*(1-2*sin t^2)*sin ((u+2)*t)-sin (u*t) := by
  have h := Real.sin_add_sin ((u+4)*t) (u*t)
  rw [show ((u+4)*t+u*t)/2 = (u+2)*t by ring,
    show ((u+4)*t-u*t)/2 = 2*t by ring, Real.cos_two_mul',
    show cos t^2 = 1-sin t^2 by linarith only [sin_sq_add_cos_sq t]] at h
  linarith only [h]

private noncomputable def sinePoly (s : ℝ) : ℝ := s * (24185702762325 + (s^2) * (-185423721177825 + (s^2) * (1223796559773645 + (s^2) * (-6118982798868225 + (s^2) * (23796044217820875 + (s^2) * (-73984064749952175 + (s^2) * (187805702826801675 + (s^2) * (-395286288806887335 + (s^2) * (697564039070977650 + (s^2) * (-1040227075807598250 + (s^2) * (1317620962689624450 + (s^2) * (-1421780722586037450 + (s^2) * (1308038264779154454 + (s^2) * (-1024816304314152350 + (s^2) * (681528084149805750 + (s^2) * (-382535118200213550 + (s^2) * (179675585821312425 + (s^2) * (-69756403907097765 + (s^2) * (21995262493229025 + (s^2) * (-5491394819497125 + (s^2) * (1044704380294575 + (s^2) * (-142301925555075 + (s^2) * (12361581411855 + (s^2) * -514589420475))))))))))))))))))))))) / 4398046511104

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem approx_poly (t : ℝ) : approx t = sinePoly (sin t) := by
  have h1 : sin (3*t) = sin t * (3 + sin t^2 * (-4)) := by rw [Real.sin_three_mul]; ring
  have h2 : sin (5*t) = sin t * (5 + (sin t^2) * (-20 + (sin t^2) * 16)) := by
    have h := sineStep (1:ℝ) t
    norm_num at h
    rw [h, h1]
    ring
  have h3 : sin (7*t) = sin t * (7 + (sin t^2) * (-56 + (sin t^2) * (112 + (sin t^2) * -64))) := by
    have h := sineStep (3:ℝ) t
    norm_num at h
    rw [h, h2, h1]
    ring
  have h4 : sin (9*t) = sin t * (9 + (sin t^2) * (-120 + (sin t^2) * (432 + (sin t^2) * (-576 + (sin t^2) * 256)))) := by
    have h := sineStep (5:ℝ) t
    norm_num at h
    rw [h, h3, h2]
    ring
  have h5 : sin (11*t) = sin t * (11 + (sin t^2) * (-220 + (sin t^2) * (1232 + (sin t^2) * (-2816 + (sin t^2) * (2816 + (sin t^2) * -1024))))) := by
    have h := sineStep (7:ℝ) t
    norm_num at h
    rw [h, h4, h3]
    ring
  have h6 : sin (13*t) = sin t * (13 + (sin t^2) * (-364 + (sin t^2) * (2912 + (sin t^2) * (-9984 + (sin t^2) * (16640 + (sin t^2) * (-13312 + (sin t^2) * 4096)))))) := by
    have h := sineStep (9:ℝ) t
    norm_num at h
    rw [h, h5, h4]
    ring
  have h7 : sin (15*t) = sin t * (15 + (sin t^2) * (-560 + (sin t^2) * (6048 + (sin t^2) * (-28800 + (sin t^2) * (70400 + (sin t^2) * (-92160 + (sin t^2) * (61440 + (sin t^2) * -16384))))))) := by
    have h := sineStep (11:ℝ) t
    norm_num at h
    rw [h, h6, h5]
    ring
  have h8 : sin (17*t) = sin t * (17 + (sin t^2) * (-816 + (sin t^2) * (11424 + (sin t^2) * (-71808 + (sin t^2) * (239360 + (sin t^2) * (-452608 + (sin t^2) * (487424 + (sin t^2) * (-278528 + (sin t^2) * 65536)))))))) := by
    have h := sineStep (13:ℝ) t
    norm_num at h
    rw [h, h7, h6]
    ring
  have h9 : sin (19*t) = sin t * (19 + (sin t^2) * (-1140 + (sin t^2) * (20064 + (sin t^2) * (-160512 + (sin t^2) * (695552 + (sin t^2) * (-1770496 + (sin t^2) * (2723840 + (sin t^2) * (-2490368 + (sin t^2) * (1245184 + (sin t^2) * -262144))))))))) := by
    have h := sineStep (15:ℝ) t
    norm_num at h
    rw [h, h8, h7]
    ring
  have h10 : sin (21*t) = sin t * (21 + (sin t^2) * (-1540 + (sin t^2) * (33264 + (sin t^2) * (-329472 + (sin t^2) * (1793792 + (sin t^2) * (-5870592 + (sin t^2) * (12042240 + (sin t^2) * (-15597568 + (sin t^2) * (12386304 + (sin t^2) * (-5505024 + (sin t^2) * 1048576)))))))))) := by
    have h := sineStep (17:ℝ) t
    norm_num at h
    rw [h, h9, h8]
    ring
  have h11 : sin (23*t) = sin t * (23 + (sin t^2) * (-2024 + (sin t^2) * (52624 + (sin t^2) * (-631488 + (sin t^2) * (4209920 + (sin t^2) * (-17145856 + (sin t^2) * (44843008 + (sin t^2) * (-76873728 + (sin t^2) * (85917696 + (sin t^2) * (-60293120 + (sin t^2) * (24117248 + (sin t^2) * -4194304))))))))))) := by
    have h := sineStep (19:ℝ) t
    norm_num at h
    rw [h, h10, h9]
    ring
  have h12 : sin (25*t) = sin t * (25 + (sin t^2) * (-2600 + (sin t^2) * (80080 + (sin t^2) * (-1144000 + (sin t^2) * (9152000 + (sin t^2) * (-45260800 + (sin t^2) * (146227200 + (sin t^2) * (-317521920 + (sin t^2) * (466944000 + (sin t^2) * (-458752000 + (sin t^2) * (288358400 + (sin t^2) * (-104857600 + (sin t^2) * 16777216)))))))))))) := by
    have h := sineStep (21:ℝ) t
    norm_num at h
    rw [h, h11, h10]
    ring
  have h13 : sin (27*t) = sin t * (27 + (sin t^2) * (-3276 + (sin t^2) * (117936 + (sin t^2) * (-1976832 + (sin t^2) * (18670080 + (sin t^2) * (-109983744 + (sin t^2) * (428654592 + (sin t^2) * (-1143078912 + (sin t^2) * (2118057984 + (sin t^2) * (-2724986880 + (sin t^2) * (2387607552 + (sin t^2) * (-1358954496 + (sin t^2) * (452984832 + (sin t^2) * -67108864))))))))))))) := by
    have h := sineStep (23:ℝ) t
    norm_num at h
    rw [h, h12, h11]
    ring
  have h14 : sin (29*t) = sin t * (29 + (sin t^2) * (-4060 + (sin t^2) * (168896 + (sin t^2) * (-3281408 + (sin t^2) * (36095488 + (sin t^2) * (-249387008 + (sin t^2) * (1151016960 + (sin t^2) * (-3683254272 + (sin t^2) * (8341487616 + (sin t^2) * (-13463453696 + (sin t^2) * (15386804224 + (sin t^2) * (-12163481600 + (sin t^2) * (6325010432 + (sin t^2) * (-1946157056 + (sin t^2) * 268435456)))))))))))))) := by
    have h := sineStep (25:ℝ) t
    norm_num at h
    rw [h, h13, h12]
    ring
  have h15 : sin (31*t) = sin t * (31 + (sin t^2) * (-4960 + (sin t^2) * (236096 + (sin t^2) * (-5261568 + (sin t^2) * (66646528 + (sin t^2) * (-533172224 + (sin t^2) * (2870927360 + (sin t^2) * (-10827497472 + (sin t^2) * (29297934336 + (sin t^2) * (-57567870976 + (sin t^2) * (82239815680 + (sin t^2) * (-84515225600 + (sin t^2) * (60850962432 + (sin t^2) * (-29125246976 + (sin t^2) * (8321499136 + (sin t^2) * -1073741824))))))))))))))) := by
    have h := sineStep (27:ℝ) t
    norm_num at h
    rw [h, h14, h13]
    ring
  have h16 : sin (33*t) = sin t * (33 + (sin t^2) * (-5984 + (sin t^2) * (323136 + (sin t^2) * (-8186112 + (sin t^2) * (118243840 + (sin t^2) * (-1083543552 + (sin t^2) * (6723526656 + (sin t^2) * (-29455450112 + (sin t^2) * (93564370944 + (sin t^2) * (-218864025600 + (sin t^2) * (379364311040 + (sin t^2) * (-485826232320 + (sin t^2) * (453437816832 + (sin t^2) * (-299708186624 + (sin t^2) * (132875550720 + (sin t^2) * (-35433480192 + (sin t^2) * 4294967296)))))))))))))))) := by
    have h := sineStep (29:ℝ) t
    norm_num at h
    rw [h, h15, h14]
    ring
  have h17 : sin (35*t) = sin t * (35 + (sin t^2) * (-7140 + (sin t^2) * (434112 + (sin t^2) * (-12403200 + (sin t^2) * (202585600 + (sin t^2) * (-2106890240 + (sin t^2) * (14910300160 + (sin t^2) * (-74977509376 + (sin t^2) * (275652608000 + (sin t^2) * (-754417664000 + (sin t^2) * (1551944908800 + (sin t^2) * (-2404594483200 + (sin t^2) * (2789329600512 + (sin t^2) * (-2384042393600 + (sin t^2) * (1456262348800 + (sin t^2) * (-601295421440 + (sin t^2) * (150323855360 + (sin t^2) * -17179869184))))))))))))))))) := by
    have h := sineStep (31:ℝ) t
    norm_num at h
    rw [h, h16, h15]
    ring
  have h18 : sin (37*t) = sin t * (37 + (sin t^2) * (-8436 + (sin t^2) * (573648 + (sin t^2) * (-18356736 + (sin t^2) * (336540160 + (sin t^2) * (-3940579328 + (sin t^2) * (31524634624 + (sin t^2) * (-180140769280 + (sin t^2) * (757650882560 + (sin t^2) * (-2392581734400 + (sin t^2) * (5742196162560 + (sin t^2) * (-10531142369280 + (sin t^2) * (14743599316992 + (sin t^2) * (-15625695002624 + (sin t^2) * (12315818721280 + (sin t^2) * (-6992206757888 + (sin t^2) * (2701534429184 + (sin t^2) * (-635655159808 + (sin t^2) * 68719476736)))))))))))))))))) := by
    have h := sineStep (33:ℝ) t
    norm_num at h
    rw [h, h17, h16]
    ring
  have h19 : sin (39*t) = sin t * (39 + (sin t^2) * (-9880 + (sin t^2) * (746928 + (sin t^2) * (-26604864 + (sin t^2) * (543921664 + (sin t^2) * (-7120429056 + (sin t^2) * (63901286400 + (sin t^2) * (-411402567680 + (sin t^2) * (1960212234240 + (sin t^2) * (-7061349335040 + (sin t^2) * (19502774353920 + (sin t^2) * (-41626474905600 + (sin t^2) * (68822438510592 + (sin t^2) * (-87841744879616 + (sin t^2) * (85678155104256 + (sin t^2) * (-62646392979456 + (sin t^2) * (33221572034560 + (sin t^2) * (-12060268167168 + (sin t^2) * (2680059592704 + (sin t^2) * -274877906944))))))))))))))))))) := by
    have h := sineStep (35:ℝ) t
    norm_num at h
    rw [h, h18, h17]
    ring
  have h20 : sin (41*t) = sin t * (41 + (sin t^2) * (-11480 + (sin t^2) * (959728 + (sin t^2) * (-37840704 + (sin t^2) * (857722624 + (sin t^2) * (-12475965440 + (sin t^2) * (124759654400 + (sin t^2) * (-898269511680 + (sin t^2) * (4808383856640 + (sin t^2) * (-19570965872640 + (sin t^2) * (61508749885440 + (sin t^2) * (-150732904857600 + (sin t^2) * (289407177326592 + (sin t^2) * (-435347548798976 + (sin t^2) * (510407471005696 + (sin t^2) * (-461013199618048 + (sin t^2) * (314327181557760 + (sin t^2) * (-156371169312768 + (sin t^2) * (53532472377344 + (sin t^2) * (-11269994184704 + (sin t^2) * 1099511627776)))))))))))))))))))) := by
    have h := sineStep (37:ℝ) t
    norm_num at h
    rw [h, h19, h18]
    ring
  have h21 : sin (43*t) = sin t * (43 + (sin t^2) * (-13244 + (sin t^2) * (1218448 + (sin t^2) * (-52915456 + (sin t^2) * (1322886400 + (sin t^2) * (-21262392320 + (sin t^2) * (235521884160 + (sin t^2) * (-1884175073280 + (sin t^2) * (11249633525760 + (sin t^2) * (-51314117836800 + (sin t^2) * (181798588907520 + (sin t^2) * (-505874334351360 + (sin t^2) * (1112923535572992 + (sin t^2) * (-1940482062024704 + (sin t^2) * (2676526982103040 + (sin t^2) * (-2901009890279424 + (sin t^2) * (2439485589553152 + (sin t^2) * (-1557990796689408 + (sin t^2) * (729869562413056 + (sin t^2) * (-236394999971840 + (sin t^2) * (47278999994368 + (sin t^2) * -4398046511104))))))))))))))))))))) := by
    have h := sineStep (39:ℝ) t
    norm_num at h
    rw [h, h20, h19]
    ring
  have h22 : sin (45*t) = sin t * (45 + (sin t^2) * (-15180 + (sin t^2) * (1530144 + (sin t^2) * (-72864000 + (sin t^2) * (1999712000 + (sin t^2) * (-35340364800 + (sin t^2) * (431333683200 + (sin t^2) * (-3812168171520 + (sin t^2) * (25227583488000 + (sin t^2) * (-128055803904000 + (sin t^2) * (507344899276800 + (sin t^2) * (-1588210119475200 + (sin t^2) * (3959937231224832 + (sin t^2) * (-7897310717542400 + (sin t^2) * (12604574741299200 + (sin t^2) * (-16047114509352960 + (sin t^2) * (16168683558666240 + (sin t^2) * (-12717552782278656 + (sin t^2) * (7638169839206400 + (sin t^2) * (-3380998255411200 + (sin t^2) * (1039038488248320 + (sin t^2) * (-197912092999680 + (sin t^2) * 17592186044416)))))))))))))))))))))) := by
    have h := sineStep (41:ℝ) t
    norm_num at h
    rw [h, h21, h20]
    ring
  have h23 : sin (47*t) = sin t * (47 + (sin t^2) * (-17296 + (sin t^2) * (1902560 + (sin t^2) * (-98933120 + (sin t^2) * (2967993600 + (sin t^2) * (-57417185280 + (sin t^2) * (768506941440 + (sin t^2) * (-7465496002560 + (sin t^2) * (54454206136320 + (sin t^2) * (-305707823923200 + (sin t^2) * (1345114425262080 + (sin t^2) * (-4699925501706240 + (sin t^2) * (13159791404777472 + (sin t^2) * (-29693888297959424 + (sin t^2) * (54121865370664960 + (sin t^2) * (-79611518093623296 + (sin t^2) * (94086339565191168 + (sin t^2) * (-88551849002532864 + (sin t^2) * (65416681245114368 + (sin t^2) * (-37078280867676160 + (sin t^2) * (15554790998147072 + (sin t^2) * (-4547580092481536 + (sin t^2) * (826832744087552 + (sin t^2) * -70368744177664))))))))))))))))))))))) := by
    have h := sineStep (43:ℝ) t
    norm_num at h
    rw [h, h22, h21]
    ring
  norm_num [approx, weights, Fin.sum_univ_succ, sinePoly, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23]; ring

-- The complementary binomial tail is nonnegative for -1 ≤ sin(t) ≤ 1.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem approx_upper (t : ℝ) : approx t ≤ 1 := by
  rw [approx_poly]
  set s := sin t with hs
  have h : 1-sinePoly s = 2*(1-(1+s)/2)^24 * (1 + ((1+s)/2) * (24 + ((1+s)/2) * (300 + ((1+s)/2) * (2600 + ((1+s)/2) * (17550 + ((1+s)/2) * (98280 + ((1+s)/2) * (475020 + ((1+s)/2) * (2035800 + ((1+s)/2) * (7888725 + ((1+s)/2) * (28048800 + ((1+s)/2) * (92561040 + ((1+s)/2) * (286097760 + ((1+s)/2) * (834451800 + ((1+s)/2) * (2310789600 + ((1+s)/2) * (6107086800 + ((1+s)/2) * (15471286560 + ((1+s)/2) * (37711260990 + ((1+s)/2) * (88732378800 + ((1+s)/2) * (202112640600 + ((1+s)/2) * (446775310800 + ((1+s)/2) * (960566918220 + ((1+s)/2) * (2012616400080 + ((1+s)/2) * (4116715363800 + ((1+s)/2) * 8233430727600))))))))))))))))))))))) := by unfold sinePoly; ring
  have hz : 0 ≤ (1+s)/2 := by linarith only [Real.neg_one_le_sin t, hs]
  have hpos : 0 ≤ 2*(1-(1+s)/2)^24 * (1 + ((1+s)/2) * (24 + ((1+s)/2) * (300 + ((1+s)/2) * (2600 + ((1+s)/2) * (17550 + ((1+s)/2) * (98280 + ((1+s)/2) * (475020 + ((1+s)/2) * (2035800 + ((1+s)/2) * (7888725 + ((1+s)/2) * (28048800 + ((1+s)/2) * (92561040 + ((1+s)/2) * (286097760 + ((1+s)/2) * (834451800 + ((1+s)/2) * (2310789600 + ((1+s)/2) * (6107086800 + ((1+s)/2) * (15471286560 + ((1+s)/2) * (37711260990 + ((1+s)/2) * (88732378800 + ((1+s)/2) * (202112640600 + ((1+s)/2) * (446775310800 + ((1+s)/2) * (960566918220 + ((1+s)/2) * (2012616400080 + ((1+s)/2) * (4116715363800 + ((1+s)/2) * 8233430727600))))))))))))))))))))))) := by positivity
  linarith only [h,hpos]

private theorem approx_bounded (t : ℝ) : |approx t| ≤ 1 := by
  apply abs_le.mpr
  have h := approx_upper (-t)
  have hodd : approx (-t) = -approx t := by simp [approx, mul_neg, Finset.sum_neg_distrib]
  rw [hodd] at h
  exact ⟨by linarith, approx_upper t⟩

private theorem sinePrefix (n : ℕ) (d : ℝ) :
    2 * sin d * (∑ x ∈ range n, sin (2*d*x)) = cos d - cos ((2*n-1)*d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    have h := Real.cos_sub_cos ((2*(n:ℝ)-1)*d) ((2*((n:ℝ)+1)-1)*d)
    rw [show (((2*(n:ℝ)-1)*d + (2*((n:ℝ)+1)-1)*d)/2) = 2*d*n by ring,
      show (((2*(n:ℝ)-1)*d - (2*((n:ℝ)+1)-1)*d)/2) = -d by ring, Real.sin_neg] at h
    linarith only [h]

-- Subtract the full-grid sum from twice the positive half-grid sum.
private theorem signedSineMoment (h i : ℕ) (d : ℝ)
    (hd : (2*(h:ℝ)+1)*d = (2*(i:ℝ)+1)*π) :
    sin d * (∑ x ∈ range (2*h+1),
      (if 2*x < 2*h+1 then (1:ℝ) else -1) * sin (2*d*x)) = 1 + cos d := by
  let f := fun x : ℕ => sin (2*d*x)
  have hcut : ∑ x ∈ range (2*h+1), (if 2*x < 2*h+1 then (1:ℝ) else -1) * f x =
      2 * (∑ x ∈ range (h+1), f x) - ∑ x ∈ range (2*h+1), f x := by
    rw [show 2*h+1=h+1+h by omega, sum_range_add _ (h+1) h, sum_range_add f (h+1) h]
    have hl : (∑ x ∈ range (h+1), (if 2*x < h+1+h then (1:ℝ) else -1)*f x) = ∑ x ∈ range (h+1), f x := by
      apply sum_congr rfl
      intro x hx
      have := mem_range.mp hx
      simp [show 2*x < h+1+h by omega]
    have hr : (∑ x ∈ range h, (if 2*(h+1+x) < h+1+h then (1:ℝ) else -1)*f (h+1+x)) = -(∑ x ∈ range h, f (h+1+x)) := by
      simp [show ∀ x : ℕ, ¬2*(h+1+x) < h+1+h by omega]
    rw [hl, hr]
    ring
  change sin d * (∑ x ∈ range (2*h+1), (if 2*x < 2*h+1 then (1:ℝ) else -1)*f x) = _
  rw [hcut]
  have hp := sinePrefix (h+1) d
  have ht := sinePrefix (2*h+1) d
  push_cast at hp ht
  have oddcos : cos ((2*(i:ℝ)+1)*π) = -1 := by
    rw [show (2*(i:ℝ)+1)*π = π + i*(2*π) by ring, cos_add_nat_mul_two_pi, cos_pi]
  rw [show (2*((h:ℝ)+1)-1)*d = (2*(i:ℝ)+1)*π by linarith only [hd], oddcos] at hp
  rw [show (2*(2*(h:ℝ)+1)-1)*d = -d+(2*i+1:ℕ)*(2*π) by push_cast; linarith only [hd],
    cos_add_nat_mul_two_pi, cos_neg] at ht
  dsimp [f]
  linarith only [hp,ht]

private theorem sineMomentLower {p k d S : ℝ} (hp : 400000 ≤ p)
    (hk : 1 ≤ k) (hk' : k ≤ 47) (hd : p*d = π*k)
    (hS : sin d * S = 1 + cos d) : p * (6363/10000) ≤ k*S := by
  have hp0 : 0 < p := by linarith
  have hk0 : 0 < k := by linarith
  have hd0 : 0 < d := pos_of_mul_pos_right (hd.symm ▸ mul_pos pi_pos hk0) hp0.le
  have hpi : π < 22/7 := by linarith only [pi_lt_d4]
  have hdk : p*d ≤ 22/7*k := hd.trans_le (mul_le_mul_of_nonneg_right hpi.le hk0.le)
  have hdsmall : d ≤ 1/1000 := by
    apply le_of_mul_le_mul_left (a := p) _ hp0
    linarith only [hdk,hk',hp]
  have hcos : 1999999/1000000 ≤ 1+cos d := by
    nlinarith only [one_sub_sq_div_two_le_cos (x := d),
      mul_nonneg (sub_nonneg.mpr hdsmall) (show 0 ≤ 1/1000+d by linarith)]
  have hsin : 0 < sin d := sin_pos_of_pos_of_lt_pi hd0 (by linarith only [hdsmall,pi_gt_three])
  have hs0 : 0 ≤ S := by by_contra! hh; linarith only [mul_neg_of_pos_of_neg hsin hh,hS,hcos]
  have hl : 1999999/1000000 ≤ d*S := hcos.trans (hS.symm.le.trans (mul_le_mul_of_nonneg_right (sin_le hd0.le) hs0))
  have hbig := (mul_le_mul_of_nonneg_left hl hp0.le).trans_eq (mul_assoc p d S).symm
  have hprod := mul_le_mul_of_nonneg_right hdk hs0
  linarith only [hbig,hprod,hp]



private theorem weight_nonneg (i : Fin 24) : 0 ≤ weights i := by
  fin_cases i <;> norm_num [weights]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem weight_budget : ∑ i, weights i ≤ 52/25 := by
  norm_num [weights, Fin.sum_univ_succ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem weight_moment : (37/40:ℝ) ≤ ∑ i : Fin 24,
    weights i * (6363/10000/(2*(i.val:ℝ)+1)) := by
  norm_num [weights, Fin.sum_univ_succ]

private theorem gridMoment (h : ℕ) (hp : 400000 ≤ 2*h+1) (i : Fin 24) :
    (2*(h:ℝ)+1) * (6363/10000/(2*(i.val:ℝ)+1)) ≤
    ∑ x : Fin (2*h+1), (if 2*x.val < 2*h+1 then (1:ℝ) else -1) *
      sin ((2*(i.val:ℝ)+1) * (2*π*x.val/(2*(h:ℝ)+1))) := by
  let p : ℝ := 2*h+1
  let k : ℝ := 2*i.val+1
  let d := π*k/p
  have hp0 : 0 < p := by dsimp [p]; positivity
  have hk0 : 0 < k := by dsimp [k]; positivity
  have hd : p*d = π*k := by dsimp [d]; field_simp
  have hpd : (2*(h:ℝ)+1)*d = (2*(i.val:ℝ)+1)*π := hd.trans (mul_comm ..)
  have hm := signedSineMoment h i.val d hpd
  have hsize : (400000:ℝ) ≤ 2*(h:ℝ)+1 := by exact_mod_cast hp
  have hi : (i.val:ℝ) ≤ 23 := by exact_mod_cast (show i.val ≤ 23 by omega)
  have hmin : 1 ≤ k := by dsimp [k]; linarith [Nat.cast_nonneg (α := ℝ) i.val]
  have hmax : k ≤ 47 := by dsimp [k]; linarith only [hi]
  have lower := sineMomentLower (p := p) (k := k) hsize hmin hmax hd hm
  rw [Fin.sum_univ_eq_sum_range (fun x : ℕ => (if 2*x < 2*h+1 then (1:ℝ) else -1) *
    sin ((2*(i.val:ℝ)+1)*(2*π*x/(2*(h:ℝ)+1))))]
  change p*(6363/10000/k) ≤ ∑ x ∈ range (2*h+1), (if 2*x < 2*h+1 then (1:ℝ) else -1) * sin (k*(2*π*x/p))
  simp_rw [show ∀ x : ℕ, k*(2*π*x/p) = 2*d*x from fun x => by dsimp [d]; ring]
  rw [← mul_div_assoc, div_le_iff₀ hk0]
  simpa only [mul_comm k] using lower

-- The registered approximation uses the two halves of the odd cyclic grid.
theorem OMA.solution : OMA.R_oeis_a320044_R1_H2_R1.H2 := by
  intro p hp ho
  obtain ⟨h, rfl⟩ : ∃ h, p = 2*h+1 := ⟨p/2, by omega⟩
  let P : ℝ := 2*h+1
  let angle (x : Fin (2*h+1)) : ℝ := 2*π*x.val/P
  let sign (x : Fin (2*h+1)) : ℝ := if 2*x.val < 2*h+1 then 1 else -1
  have hb (x : Fin (2*h+1)) :
      (∑ i : Fin 24, weights i * Real.sin (2*π*(2*(i.val:ℝ)+1)*x.val/((2*h+1:ℕ):ℝ))) = approx (angle x) := by
    unfold approx
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    dsimp [angle,P]
    push_cast
    ring
  refine ⟨weights, weight_nonneg, weight_budget, ?_, ?_⟩
  · intro x
    exact (congrArg abs (hb x)).trans_le (approx_bounded (angle x))
  · have identity (x : Fin (2*h+1)) : |sign x - approx (angle x)| = 1-sign x*approx (angle x) := by
      have hb := abs_le.mp (approx_bounded (angle x))
      dsimp [sign]
      split
      · rw [one_mul, abs_of_nonneg (by linarith)]
      · rw [neg_one_mul, abs_of_nonpos (by linarith)]; ring
    have moment : P*(37/40) ≤ ∑ x, sign x*approx (angle x) := by
      calc
        _ ≤ P * ∑ i : Fin 24, weights i * (6363/10000/(2*(i.val:ℝ)+1)) := mul_le_mul_of_nonneg_left weight_moment (by dsimp [P]; positivity)
        _ = ∑ i : Fin 24, weights i * (P*(6363/10000/(2*(i.val:ℝ)+1))) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
        _ ≤ ∑ i : Fin 24, weights i * ∑ x, sign x * sin ((2*(i.val:ℝ)+1)*angle x) := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (gridMoment h hp i) (weight_nonneg i)
        _ = _ := by simp only [approx,Finset.mul_sum]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intros; ring
    have loss : ∑ x, |sign x-approx (angle x)| ≤ 3*P/40 := by
      simp_rw [identity]; rw [Finset.sum_sub_distrib]; simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]; dsimp [P] at *; push_cast; linarith only [moment]
    simp_rw [hb]
    simpa only [sign,P,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using loss
