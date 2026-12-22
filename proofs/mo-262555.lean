/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @sebastianbachmaier (upstream commit e9fd5e04c1ed0ad3fb8973fc5c0837f7b15e93a4).
Proof from @s1dny (PR #199737, commit 90f06615f9871097129579aa9d1bf25370b9ebae).
Source: https://github.com/s1dny/open-math-agents/blob/90f06615f9871097129579aa9d1bf25370b9ebae/proofs/mo-262555.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_262555

-- Credit: Aiden Sidny (@s1dny). The six-vector projection construction is
-- adapted from pi-swarm-v2, PR 171660. These coordinates additionally make
-- ten point evaluations linearly independent on ternary cubics.
open OMA.S_mo_262555
open MvPolynomial

private abbrev V := Fin 6 → ZMod 2
private def label : Fin 27 → V := ![![0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0],
  ![1, 0, 1, 1, 0, 0],
  ![0, 1, 1, 1, 0, 0],
  ![1, 1, 1, 1, 0, 0],
  ![0, 0, 0, 0, 1, 0],
  ![0, 0, 1, 0, 1, 0],
  ![0, 0, 0, 1, 1, 0],
  ![1, 0, 1, 1, 1, 0],
  ![0, 1, 1, 1, 1, 0],
  ![1, 1, 1, 1, 1, 0],
  ![0, 0, 0, 0, 0, 1],
  ![0, 0, 1, 0, 0, 1],
  ![0, 0, 0, 1, 0, 1],
  ![1, 0, 1, 1, 0, 1],
  ![0, 1, 1, 1, 0, 1],
  ![1, 1, 1, 1, 0, 1],
  ![1, 0, 0, 0, 1, 1],
  ![0, 1, 0, 0, 1, 1],
  ![1, 1, 0, 0, 1, 1],
  ![1, 0, 1, 0, 1, 1],
  ![0, 1, 1, 0, 1, 1],
  ![1, 1, 1, 0, 1, 1],
  ![1, 0, 0, 1, 1, 1],
  ![0, 1, 0, 1, 1, 1],
  ![1, 1, 0, 1, 1, 1],
  ![0, 0, 1, 1, 1, 1]]
private def coords : Fin 27 → Fin 3 → ℤ := ![![5, -11, 29],
  ![27, 26, 25],
  ![30, 17, -4],
  ![-28, -9, -20],
  ![62, -29, 80],
  ![-23, 11, -44],
  ![8, 22, -43],
  ![-58, -89, -31],
  ![-67, -62, 56],
  ![107, 16, 104],
  ![-13, 6, -12],
  ![-59, -31, -41],
  ![22, 32, -23],
  ![-22, -47, -34],
  ![-31, -20, 53],
  ![143, 58, 101],
  ![-1, 20, -13],
  ![-104, -76, -65],
  ![70, 2, -17],
  ![-76, 4, -157],
  ![89, 109, -22],
  ![-85, 31, -70],
  ![61, 29, 70],
  ![23, -2, -10],
  ![-151, -80, -58],
  ![-5, -82, 82],
  ![14, 25, 77]]
private def normal : Fin 45 → Fin 3 → ℤ := ![![55, -149, -66],
  ![225, -251, -134],
  ![973, -897, -508],
  ![43, 705, 260],
  ![537, -473, -272],
  ![-1419, 613, 895],
  ![-291, -368, 697],
  ![210, -845, 652],
  ![-492, 2209, -1766],
  ![-4182, 2339, 2084],
  ![-704, 1412, 721],
  ![-821, 1466, 73],
  ![-1409, 2366, -512],
  ![-1066, 2440, 2375],
  ![1306, -2344, -167],
  ![616, -772, -515],
  ![-251, 32, 337],
  ![193, -1876, 574],
  ![2378, -2396, -2251],
  ![-50, 740, -263],
  ![132, 296, 5],
  ![1223, -726, -1211],
  ![1411, 1218, -652],
  ![-2694, 2828, 3113],
  ![-150, -820, -181],
  ![-923, 406, 36],
  ![34, 101, 58],
  ![524, -773, -298],
  ![82, 21, 26],
  ![1013, -672, 34],
  ![-1779, 1345, -533],
  ![-2397, 475, 3121],
  ![1777, -723, -1249],
  ![-122, -103, -260],
  ![316, -234, 119],
  ![-634, 985, 332],
  ![-314, -927, -1402],
  ![-1232, 1583, 1024],
  ![1448, 450, -1559],
  ![976, -2965, -548],
  ![-208, 117, 196],
  ![246, -563, -548],
  ![-768, -178, 743],
  ![78, 1061, 446],
  ![42, -13, -52]]
private def block : Fin 45 → Fin 3 → Fin 27 := ![![0, 5, 6],
  ![0, 11, 12],
  ![0, 17, 20],
  ![0, 18, 21],
  ![0, 19, 22],
  ![1, 5, 7],
  ![1, 11, 13],
  ![1, 17, 23],
  ![1, 18, 24],
  ![1, 19, 25],
  ![2, 5, 8],
  ![2, 11, 14],
  ![2, 17, 26],
  ![2, 21, 25],
  ![2, 22, 24],
  ![3, 5, 9],
  ![3, 11, 15],
  ![3, 18, 26],
  ![3, 20, 25],
  ![3, 22, 23],
  ![4, 5, 10],
  ![4, 11, 16],
  ![4, 19, 26],
  ![4, 20, 24],
  ![4, 21, 23],
  ![6, 13, 26],
  ![6, 14, 23],
  ![6, 15, 24],
  ![6, 16, 25],
  ![7, 12, 26],
  ![7, 14, 20],
  ![7, 15, 21],
  ![7, 16, 22],
  ![8, 12, 23],
  ![8, 13, 20],
  ![8, 15, 19],
  ![8, 16, 18],
  ![9, 12, 24],
  ![9, 13, 21],
  ![9, 14, 19],
  ![9, 16, 17],
  ![10, 12, 25],
  ![10, 13, 22],
  ![10, 14, 18],
  ![10, 15, 17]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem labels : ∀ v : V, v ≠ 0 → Q v = 0 → ∃ i, label i = v := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem distinct : ∀ i j, label i = label j → i = j := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem valid : ∀ i, label i ≠ 0 ∧ Q (label i) = 0 := by decide +kernel
private def vertex (i : Fin 27) : Pt := ⟨label i, valid i⟩
private noncomputable def idx (x : Pt) := (labels x.val x.property.1 x.property.2).choose
private theorem idx_spec (x : Pt) : label (idx x) = x.val :=
  (labels x.val x.property.1 x.property.2).choose_spec
private theorem idx_vertex (i : Fin 27) : idx (vertex i) = i :=
  distinct _ _ (idx_spec _)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem findBlock : ∀ i j : Fin 27, i ≠ j → Q (label i + label j) = 0 →
    ∃ t : Fin 45, (∃ k, block t k = i) ∧ (∃ k, block t k = j) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem third : ∀ (t : Fin 45) (a b k : Fin 3), a ≠ b →
    label (block t k) = label (block t a) ∨ label (block t k) = label (block t b) ∨
    label (block t k) = label (block t a) + label (block t b) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem completeBlock : ∀ (t : Fin 45) (a b : Fin 3), a ≠ b →
    ∃ k, label (block t k) = label (block t a) + label (block t b) := by decide +kernel

private theorem lineIndex (L : Ln) :
    ∃ t : Fin 45, ∀ x : Pt, x ∈ L.val ↔ ∃ k, block t k = idx x := by
  obtain ⟨a,b,c,hab,hc,hL⟩ := L.property
  have hij : idx a ≠ idx b := fun h => hab (Subtype.ext ((idx_spec a).symm.trans ((congrArg label h).trans (idx_spec b))))
  obtain ⟨t, ⟨u,hu⟩, ⟨v,hv⟩⟩ := findBlock _ _ hij (by rw [idx_spec, idx_spec, ← hc]; exact c.property.2)
  have huv : u ≠ v := fun h => hij (hu.symm.trans ((congrArg (block t) h).trans hv))
  have hc' : label (idx c) = label (block t u) + label (block t v) := by
    rw [hu,hv,idx_spec,idx_spec,idx_spec,hc]
  refine ⟨t, fun x => ?_⟩
  rw [hL]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl|rfl|rfl)
    · exact ⟨u,hu⟩
    · exact ⟨v,hv⟩
    · obtain ⟨k,hk⟩ := completeBlock t u v huv
      exact ⟨k,distinct _ _ (hk.trans hc'.symm)⟩
  · rintro ⟨k,hk⟩
    rcases third t u v k huv with h|h|h
    · exact Or.inl (Subtype.ext (by simpa only [hk,hu,idx_spec] using h))
    · exact Or.inr (Or.inl (Subtype.ext (by simpa only [hk,hv,idx_spec] using h)))
    · exact Or.inr (Or.inr (Subtype.ext (by simpa only [hk,idx_spec] using h.trans hc'.symm)))

private noncomputable def pt (x : Pt) (i : Fin 3) : ℝ := coords (idx x) i
private noncomputable def ln (L : Ln) (i : Fin 3) : ℝ := normal (lineIndex L).choose i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem incident : ∀ (i : Fin 27) (t : Fin 45),
    (∑ j, coords i j * normal t j) = 0 ↔ ∃ k, block t k = i := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem realization : IsRealization pt ln := by
  have hp : ∀ i : Fin 27, ∃ j, coords i j ≠ 0 := by decide +kernel
  have hl : ∀ t : Fin 45, ∃ j, normal t j ≠ 0 := by decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨j,hj⟩ := hp (idx x)
    have he := congrFun hx j
    change (coords (idx x) j : ℝ) = 0 at he
    exact hj (by exact_mod_cast he)
  · intro L hL
    obtain ⟨j,hj⟩ := hl (lineIndex L).choose
    have he := congrFun hL j
    change (normal (lineIndex L).choose j : ℝ) = 0 at he
    exact hj (by exact_mod_cast he)
  · intro x L
    rw [(lineIndex L).choose_spec x, ← incident]
    unfold pt ln
    norm_cast

private def expo : Fin 10 → Fin 3 → ℕ := ![![0, 0, 3],
  ![0, 1, 2],
  ![0, 2, 1],
  ![0, 3, 0],
  ![1, 0, 2],
  ![1, 1, 1],
  ![1, 2, 0],
  ![2, 0, 1],
  ![2, 1, 0],
  ![3, 0, 0]]
private noncomputable def degreeVector (j : Fin 10) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (expo j)

private theorem cubicSupport (f : MvPolynomial (Fin 3) ℝ) (hf : f.IsHomogeneous 3)
    {d : Fin 3 →₀ ℕ} (hd : d ∈ f.support) : ∃ j, degreeVector j = d := by
  have h := hf.degree_eq_sum_deg_support hd
  rw [← Finsupp.degree_apply, Finsupp.degree_eq_sum, Fin.sum_univ_three] at h
  have cover : ∀ a b c : Fin 4, a.val + b.val + c.val = 3 →
      ∃ j, expo j = ![a.val,b.val,c.val] := by decide +kernel
  obtain ⟨j,hj⟩ := cover ⟨d 0,by omega⟩ ⟨d 1,by omega⟩ ⟨d 2,by omega⟩ h.symm
  refine ⟨j, Finsupp.ext fun i => ?_⟩
  change expo j i = d i
  rw [hj]
  fin_cases i <;> rfl

private theorem evaluation (f : MvPolynomial (Fin 3) ℝ) (hf : f.IsHomogeneous 3)
    (X : Fin 3 → ℝ) :
    eval X f = ∑ j, f.coeff (degreeVector j) * ∏ i, X i ^ expo j i := by
  classical
  have inj : Function.Injective degreeVector := by
    have he : ∀ i j, expo i = expo j → i = j := by decide +kernel
    exact fun i j h => he i j (congrArg Finsupp.equivFunOnFinite h)
  rw [eval_eq']
  have sub : f.support ⊆ Finset.univ.image degreeVector := by
    intro d hd
    obtain ⟨j,rfl⟩ := cubicSupport f hf hd
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  rw [Finset.sum_subset sub (fun i _ hi => by simp [notMem_support_iff.mp hi])]
  rw [Finset.sum_image (fun _ _ _ _ h => inj h)]
  rfl

private def sample : Fin 10 → Fin 27 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
private def values : Matrix (Fin 10) (Fin 10) ℤ := fun i j =>
  ∏ k, coords (sample i) k ^ expo j k

-- Integer multiple of the inverse of the evaluation matrix.
private def dual : Matrix (Fin 10) (Fin 10) ℤ := ![![-570324251256621084265810866696000, 23942960585792132556306669232608, 56296276753145192580911884335000, 63464488717674532683694391501868, -2877791429615118687861391804876, -137620258821961339599809683563080, -68589224171038866075843237211400, 772676741704068970279174466320, 74828521887619396129545921700, -1066894266671183871306494053540],
  ![-2825801735027222347653819706784640, 115856737647396901061357015120304, 374324275903978048805164427442660, 189613125275336846774818824137490, -15818976784857815752441509325074, -754789797292426800168193148689260, -267287273632287877310258429942520, 3626289378125754203875927457640, 6048139351881857139334658663430, -8670335037169503508255549533030],
  ![-4027789283832637043787483022167120, 154919708826655262898507180037200, 676381136170194014061441019339350, 164676491176452940839626988691896, -25724794062451670698370708639426, -1185585670363273059696564457208920, -309697139665955924059374754495120, 4407917122158347377839847106960, 16219890115170795343588094685980, -15991487785231243350645674127740],
  ![-1440109763868709195637801099244480, 35299259578532115042094323419328, 263706645390025243089804945191640, 127679604586140699005350316956776, -10712800075152334472325631144344, -428177226376837613938300393316640, -105818515553869406419948983216960, 383045358502889656940126107200, 6588462065641957900378926077040, -4390073659677242726680937690160],
  ![2424000258581973499523303879411520, -78883831480876604628704781913512, -254714654723337236605917389336505, -34004911377877615723129170637545, 12646386979182613783815869591502, 631554549901725310898442804060690, 252184224899121314596903237764360, -2659025863649077757057721785280, -2988970976614342540931630521365, 8574171129553683332958292536285],
  ![7604696407071148646301492262878600, -249847917548998427833602405509064, -1021547887412281799029275102225120, -53976744182429141412681391497084, 45750063915510462998353237270988, 2161204226694146970374931894994720, 664610961961162527097658441566360, -8180189813292600160041367045208, -19980661320559137071925154206740, 30864335314983462898344959335388],
  ![5236973391589867014007862776629600, -160293042811285196397209113293792, -880313799613435961596644215082780, -180404480346381075876288030730260, 37424882679395804743227818889512, 1569448864276720285257053935680400, 394502165542010027504801663606560, -4790995830307824333106504219808, -21582589837801598048083439140160, 20290501037561430658505639877488],
  ![-3101530917060873978684155850175920, 88621136089035956058119430921840, 309205595937405954240591702745635, -157287242733996175839813475597869, -17741483747904937874032024719146, -864451397569119087818678334746230, -294844526860781956201763835670000, 3126871920518541527203998774704, 5036664265346397737655108791375, -14017103096805582776550756505199],
  ![-4709374827190200068044776716154240, 140160343335052638226150885654656, 616136527543834836322073056657800, -221205558838169860836360052939848, -32204321103835403379847799948048, -1407940435719578867489521058744320, -389511099840763642119847816896640, 4839898928801642297941463451008, 13336454740522097747381069849780, -22825362470616034537490705101868],
  ![1221654702719851268510252750705280, -34511879877384642620076547814016, -104034397413893909936402346077160, 140892248295750824661183625930392, 8098355965574489050579262783664, 365097971371599587325125301026640, 108988614504006897357092944348800, -1273714248336506657064949901952, -1977028938512574853981083489480, 6928436831998453641514957220832]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem inverseCert : dual * values = (446101405998369677579712050823956040 : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ) := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_262555.main) := by
  intro claim
  obtain ⟨f,hn,hf,hp⟩ := claim pt ln realization
  let c : Fin 10 → ℝ := fun j => f.coeff (degreeVector j)
  let co := Int.castRingHom ℝ
  have hv : (values.map co).mulVec c = 0 := by
    funext i
    have h := hp (vertex (sample i))
    rw [evaluation f hf] at h
    simpa [Matrix.mulVec, dotProduct, Matrix.map_apply, values, pt, idx_vertex, co, c, mul_comm] using h
  have hc := congrArg (fun v => (dual.map co).mulVec v) hv
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, inverseCert] at hc
  have entry (i j : Fin 10) : co (((446101405998369677579712050823956040 : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ)) i j) =
      if i = j then (446101405998369677579712050823956040 : ℝ) else 0 := by
    change (((446101405998369677579712050823956040 : ℤ) * ((1 : Matrix (Fin 10) (Fin 10) ℤ) i j) : ℤ) : ℝ) = _
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hc0 : ∀ i, c i = 0 := by
    intro i
    have hh := congrFun hc i
    change (∑ j, co (((446101405998369677579712050823956040 : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ)) i j) * c j) = _ at hh
    simp only [entry, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Matrix.mulVec_zero, Pi.zero_apply] at hh
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  apply hn
  ext d
  by_cases hd : d ∈ f.support
  · obtain ⟨j,rfl⟩ := cubicSupport f hf hd
    simpa [c] using hc0 j
  · simpa using notMem_support_iff.mp hd
