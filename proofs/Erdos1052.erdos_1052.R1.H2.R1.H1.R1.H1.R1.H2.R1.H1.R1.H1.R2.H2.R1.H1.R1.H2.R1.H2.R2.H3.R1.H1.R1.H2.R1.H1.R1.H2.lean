import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R1.H2.R1.H2.R2.H3.R1.H1.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R1.H2.R1.H2.R2.H3.R1.H1.R1.H2.R1.H1.R1
-- Credit: @para1lel
-- H2 := ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →     ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →     (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →     ∀ st ∈ ([     (172260993648473003822143242240,107575418076803615553060727765,[5503, 3061, 991, 127, 73, 23],5503,4)] : List (Nat × Nat × List Nat × Nat × Nat)), SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →       False

-- The rational weight of the known primes is stored as a numerator and a
-- denominator, followed by the free prime factors, cutoff and ternary cost.
-- The admissible-successor tree has 99609 states. Each certificate below
-- checks the upper bounds until reaching previously certified states. The
-- empty frontier requires all continuations to be excluded locally.
-- The 5503 state count agrees with @survexman, desk note 2543636.
-- The bounded-frontier method also appears in the proof for arm 1471, PR 276293.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/385f48c79da9941970640ee8a9b8c921094c8423/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R1.H2.R1.H2.R2.H3.R1.H1.R1.H2.R1.lean#L321-L327 (via LTS Wiki)
open private Profile267Arm991.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1

private abbrev ProfileState := ℕ × ℕ × List ℕ × ℕ × ℕ

private theorem finished : ∀ st ∈ ([] : List ProfileState), Profile267Arm991.Covers st := by
  simp

private theorem prepend {st : ProfileState} {tail : List ProfileState}
    (h : Profile267Arm991.Covers st) (hs : ∀ y ∈ tail, Profile267Arm991.Covers y) :
    ∀ y ∈ st :: tail, Profile267Arm991.Covers y := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hmem
  · exact h
  · exact hs y hmem

private def profile000 : ProfileState :=
  (103238485541258319414980276307531170515349667840, 64451654026080809891502935255254994505787698235,
    [131071, 94207, 7927, 6121, 5503, 127, 73], 131071, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed000 : Profile267Arm991.Covers profile000 :=
  Profile267Arm991.of_check (st := profile000)
    finished (by decide +kernel)

private def profile001 : ProfileState :=
  (620098217319538981562258200572315429765120, 387128364460231223156013207151821055863085,
    [74167, 7927, 6121, 5503, 23], 74167, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed001 : Profile267Arm991.Covers profile001 :=
  Profile267Arm991.of_check (st := profile001)
    finished (by decide +kernel)

private def profile002 : ProfileState :=
  (1095856886265055190800996479147537051156480, 684149309776139882296463482068795254129605,
    [131071, 7927, 6121, 5503, 127, 73, 23], 131071, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed002 : Profile267Arm991.Covers profile002 :=
  Profile267Arm991.of_check (st := profile002)
    finished (by decide +kernel)

private def profile003 : ProfileState :=
  (12030079658118961696390113355042036841102030633366607472141271040, 7510321538172321959200343458861553394999485151581586127572404855,
    [1048573, 262111, 131071, 73727, 6121, 5503, 991, 127, 73, 23], 1048573, 6)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed003 : Profile267Arm991.Covers profile003 :=
  Profile267Arm991.of_check (st := profile003)
    finished (by decide +kernel)

private def profile004 : ProfileState :=
  (21882629159733761286367713126952724721708925106257920, 13661260437049164967997439218678894559970656259572605,
    [262111, 131071, 73727, 6121, 5503, 991, 127, 73, 23], 262111, 6)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed004 : Profile267Arm991.Covers profile004 :=
  Profile267Arm991.of_check (st := profile004)
    (prepend closed003 finished) (by decide +kernel)

private def profile005 : ProfileState :=
  (12972051727558954666944079036108446482777355421421571465113757128221527978337685923248451092480, 8098388042996446291524731355197149055515553013825028358389055787277194974132396301589406507335,
    [607576063, 33554167, 12535807, 1048573, 262111, 5503, 991, 23], 607576063, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed005 : Profile267Arm991.Covers profile005 :=
  Profile267Arm991.of_check (st := profile005)
    finished (by decide +kernel)

private def profile006 : ProfileState :=
  (636299440054231584078697293505532503551201594360257127117044190957659215626240, 397238620950520721855569273443965025508669860919787621799503528289029265757135,
    [12535807, 4194271, 1048573, 262111, 74167, 5503, 991, 23], 12535807, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed006 : Profile267Arm991.Covers profile006 :=
  Profile267Arm991.of_check (st := profile006)
    (prepend closed005 finished) (by decide +kernel)

private def profile007 : ProfileState :=
  (9042445133320298322130706495178667818192959677432370417243258880, 5645154140630333457472624705460389145707003192473196198896004645,
    [783487, 524287, 262111, 131071, 74167, 5503, 991, 23], 783487, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed007 : Profile267Arm991.Covers profile007 :=
  Profile267Arm991.of_check (st := profile007)
    finished (by decide +kernel)

private def profile008 : ProfileState :=
  (12101873753300878242972302616600989968951489366530145168643850240, 7555142858405015838810908802926808776254653183194101188488105455,
    [1048573, 262111, 131071, 74167, 6121, 5503, 991, 23], 1048573, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed008 : Profile267Arm991.Covers profile008 :=
  Profile267Arm991.of_check (st := profile008)
    (prepend closed006 finished) (by decide +kernel)

private def profile009 : ProfileState :=
  (11541268192136061205954279446754344442024587073997777141760, 7205166314987145233389481517192230561205231474770093439835,
    [524287, 262111, 131071, 74167, 6121, 5503, 991, 23], 524287, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed009 : Profile267Arm991.Covers profile009 :=
  Profile267Arm991.of_check (st := profile009)
    (prepend closed007 (prepend closed008 finished)) (by decide +kernel)

private def profile010 : ProfileState :=
  (34498401955348470585592061771985516947690146492462651146240, 21537265283144673277629037718601619717245759210690112963195,
    [783487, 524287, 131071, 74167, 8191, 5503, 991, 23], 783487, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed010 : Profile267Arm991.Covers profile010 :=
  Profile267Arm991.of_check (st := profile010)
    finished (by decide +kernel)

private def profile011 : ProfileState :=
  (30627967982496188137481028532707887419129816657428480, 19120971565256442010670835548863335396052311888818485,
    [364687, 131071, 74167, 8191, 6121, 5503], 364687, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed011 : Profile267Arm991.Covers profile011 :=
  Profile267Arm991.of_check (st := profile011)
    finished (by decide +kernel)

private def profile012 : ProfileState :=
  (44031819192314969196199637737891986791999553908244480, 27488988691764730337107109267418118893160651307156485,
    [524287, 131071, 74167, 8191, 6121, 5503, 991, 23], 524287, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed012 : Profile267Arm991.Covers profile012 :=
  Profile267Arm991.of_check (st := profile012)
    (prepend closed010 finished) (by decide +kernel)

private def profile013 : ProfileState :=
  (22013222107193109905155714887150467762040304325099520, 13742790332369761663725176319825268528888245321303205,
    [262111, 131071, 74167, 6121, 5503, 991, 23], 262111, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed013 : Profile267Arm991.Covers profile013 :=
  Profile267Arm991.of_check (st := profile013)
    (prepend closed009 finished) (by decide +kernel)

private def profile014 : ProfileState :=
  (37373061378895847172255003342890567601038714386513920, 23331929757602223142559324818487451196721229006891155,
    [445001, 131071, 8191, 6121, 5503, 991, 23], 445001, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed014 : Profile267Arm991.Covers profile014 :=
  Profile267Arm991.of_check (st := profile014)
    finished (by decide +kernel)

private def profile015 : ProfileState :=
  (83984030136709154503249431110176061233519656960, 52431185003184763950101965655105159756317916155,
    [131071, 74167, 8191, 6121, 5503, 991, 23], 131071, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed015 : Profile267Arm991.Covers profile015 :=
  Profile267Arm991.of_check (st := profile015)
    (prepend closed013 (prepend closed011 (prepend closed014 (prepend closed012 finished)))) (by decide +kernel)

private def profile016 : ProfileState :=
  (60363521660759704799210528610439044011592253440, 37684801715063034976823674790537127092670704635,
    [94207, 74167, 8191, 6121, 5503, 991], 94207, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed016 : Profile267Arm991.Covers profile016 :=
  Profile267Arm991.of_check (st := profile016)
    finished (by decide +kernel)

private def profile017 : ProfileState :=
  (36770043528980756366783016852284789929171080900842714118517026843525120, 22955359611119063687584780984006513159748961578140526356537672962668035,
    [4194271, 1048447, 524287, 149503, 94207, 6121, 5503, 991, 127], 4194271, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed017 : Profile267Arm991.Covers profile017 :=
  Profile267Arm991.of_check (st := profile017)
    finished (by decide +kernel)

private def profile018 : ProfileState :=
  (6551232405990740090814401421939324130989340867047652664813813760, 4089902232631338975997592067517040406372113039343045606577192285,
    [783487, 524287, 149503, 131071, 94207, 8191, 5503, 991, 127], 783487, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed018 : Profile267Arm991.Covers profile018 :=
  Profile267Arm991.of_check (st := profile018)
    finished (by decide +kernel)

private def profile019 : ProfileState :=
  (16970485383007543682397181660883829998524258909966930346885775360, 10594599022797938895601975450383167999519367066614183825135646685,
    [2029567, 524287, 149503, 131071, 94207, 8191, 6121, 5503, 127], 2029567, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed019 : Profile267Arm991.Covers profile019 :=
  Profile267Arm991.of_check (st := profile019)
    finished (by decide +kernel)

private def profile020 : ProfileState :=
  (11687560894694531187225483173108909869685206498384482064914186240, 7296490987833892583322212475618211808812515196787151248323128355,
    [1397761, 524287, 149503, 131071, 94207, 8191, 6121, 991], 1397761, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed020 : Profile267Arm991.Covers profile020 :=
  Profile267Arm991.of_check (st := profile020)
    finished (by decide +kernel)

private def profile021 : ProfileState :=
  (8767781981190949063655882612890822656285759463225506128178708480, 5473685018101054649379917097555601573517908639202763237712261015,
    [1048573, 149503, 131071, 94207, 8191, 6121, 5503, 991, 127], 1048573, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed021 : Profile267Arm991.Covers profile021 :=
  Profile267Arm991.of_check (st := profile021)
    finished (by decide +kernel)

private def profile022 : ProfileState :=
  (8361624435844250442654388353030708997443918562948829675520, 5220127752765953967325038025540998646272513825172652011555,
    [524287, 149503, 131071, 94207, 8191, 6121, 5503, 991, 127], 524287, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed022 : Profile267Arm991.Covers profile022 :=
  Profile267Arm991.of_check (st := profile022)
    (prepend closed018 (prepend closed017 (prepend closed021 (prepend closed020 (prepend closed019 finished))))) (by decide +kernel)

private def profile023 : ProfileState :=
  (12495484172803383046749880641821525823572808965773873643520, 7800884310752200561901386201673969422038145213104741499555,
    [783487, 149503, 131071, 94207, 8191, 5503, 991, 127], 783487, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed023 : Profile267Arm991.Covers profile023 :=
  Profile267Arm991.of_check (st := profile023)
    finished (by decide +kernel)

private def profile024 : ProfileState :=
  (16721207459472718597603050537029916356949008044217251921920, 10438991014471474858579431003943228437265235076324210753955,
    [1048447, 149503, 131071, 94207, 6121, 5503, 991, 127], 1048447, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed024 : Profile267Arm991.Covers profile024 :=
  Profile267Arm991.of_check (st := profile024)
    finished (by decide +kernel)

private def profile025 : ProfileState :=
  (11699268507626901075021647091262854217354179593656536922134015608094720, 7303801758314362965239621159805668116660697976993660542342232772662185,
    [1048573, 1048447, 190271, 131071, 94207, 6121, 5503, 127, 73], 1048573, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed025 : Profile267Arm991.Covers profile025 :=
  Profile267Arm991.of_check (st := profile025)
    finished (by decide +kernel)

private def profile026 : ProfileState :=
  (10641742058118560173806291341421360380736630945054311055360, 6643605329970173356500553902983293669190032828969490049635,
    [524287, 190271, 131071, 94207, 8191, 6121, 5503, 127, 73], 524287, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed026 : Profile267Arm991.Covers profile026 :=
  Profile267Arm991.of_check (st := profile026)
    (prepend closed025 finished) (by decide +kernel)

private def profile027 : ProfileState :=
  (8614267653703470475791004181363174864661872491757382755376168960, 5377853625662137280981215369649454219686889879220978404966884885,
    [783487, 524287, 196583, 131071, 94207, 5503, 991, 127, 73], 783487, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed027 : Profile267Arm991.Covers profile027 :=
  Profile267Arm991.of_check (st := profile027)
    finished (by decide +kernel)

private def profile028 : ProfileState :=
  (11528826339030671625707191965248618639389446023642998827468718080, 7197403543162074514485008613798872424813355143511480074374356415,
    [1048573, 196583, 131071, 94207, 6121, 5503, 991, 127, 73], 1048573, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed028 : Profile267Arm991.Covers profile028 :=
  Profile267Arm991.of_check (st := profile028)
    finished (by decide +kernel)

private def profile029 : ProfileState :=
  (347350115207247343234134346393559792664334248396889957042575188710015619148200017920, 216848970606219649201042142735127715586766154944368291266266832630080236269221118195,
    [55016887, 1048573, 783487, 524221, 131071, 5503, 991, 127], 55016887, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed029 : Profile267Arm991.Covers profile029 :=
  Profile267Arm991.of_check (st := profile029)
    finished (by decide +kernel)

private def profile030 : ProfileState :=
  (6313518045718022859347012618990005262826466091591548344984092679142731939840, 3941498373148950597678166391623134104020937334101951120321781067512602744485,
    [1048573, 783487, 524221, 131071, 94207, 5503, 991, 127, 73], 1048573, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed030 : Profile267Arm991.Covers profile030 :=
  Profile267Arm991.of_check (st := profile030)
    (prepend closed029 finished) (by decide +kernel)

private def profile031 : ProfileState :=
  (11263472587479214828978362211475744026939591796064758870310273228669620060160, 7031734677858152510968569400285574040629148140366945845804835340863962164955,
    [1397761, 1048573, 524221, 131071, 94207, 6121, 991, 73], 1397761, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed031 : Profile267Arm991.Covers profile031 :=
  Profile267Arm991.of_check (st := profile031)
    finished (by decide +kernel)

private def profile032 : ProfileState :=
  (6043675928496356120312830553200676809666973041381494045620960483082240, 3773040878160536381282570717975755895376352874720051004997961684403785,
    [786431, 524287, 524221, 131071, 94207, 6121, 5503, 991, 127, 73], 786431, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed032 : Profile267Arm991.Covers profile032 :=
  Profile267Arm991.of_check (st := profile032)
    finished (by decide +kernel)

private def profile033 : ProfileState :=
  (10741705008401137954000730717599086022483479273818308360030167855267840, 6706003948087689184223291464004484228212197091062754663533044757841335,
    [1397761, 524287, 524221, 131071, 94207, 6121, 991, 73], 1397761, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed033 : Profile267Arm991.Covers profile033 :=
  Profile267Arm991.of_check (st := profile033)
    finished (by decide +kernel)

private def profile034 : ProfileState :=
  (8058219201465782321295300781875415147170685564541573508444408439111680, 5030713174754591458030785950019763064378780163681019749302516911592155,
    [1048573, 524221, 131071, 94207, 6121, 5503, 991, 127, 73], 1048573, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed034 : Profile267Arm991.Covers profile034 :=
  Profile267Arm991.of_check (st := profile034)
    (prepend closed031 finished) (by decide +kernel)

private def profile035 : ProfileState :=
  (6021051490612987599680149058616755005203701495165384937051741392732160, 3758916520975602650152317856384948023667343460209209201764475212991945,
    [783487, 524287, 524221, 131071, 94207, 5503, 991, 127, 73], 783487, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed035 : Profile267Arm991.Covers profile035 :=
  Profile267Arm991.of_check (st := profile035)
    (prepend closed030 finished) (by decide +kernel)

private def profile036 : ProfileState :=
  (7684931346252894236644529410299525972578650209276191769435832320, 4797675674230207585004368746877673814201567428954416859200567735,
    [524287, 524221, 131071, 94207, 6121, 5503, 991, 127, 73], 524287, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed036 : Profile267Arm991.Covers profile036 :=
  Profile267Arm991.of_check (st := profile036)
    (prepend closed035 (prepend closed032 (prepend closed034 (prepend closed033 finished)))) (by decide +kernel)

private def profile037 : ProfileState :=
  (11157313177350288177106858544330542448462559241080302317370081280, 6965475602604332905870272263901843173450182937731663294904978045,
    [761087, 524287, 262111, 131071, 94207, 6121, 5503, 127, 73], 761087, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed037 : Profile267Arm991.Covers profile037 :=
  Profile267Arm991.of_check (st := profile037)
    finished (by decide +kernel)

private def profile038 : ProfileState :=
  (11485690204937960634388005575150899819549163322343177007168225280, 7170480619768385185164878660688808772764432291360340775673762045,
    [783487, 524287, 262111, 131071, 94207, 5503, 991, 127, 73], 783487, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed038 : Profile267Arm991.Covers profile038 :=
  Profile267Arm991.of_check (st := profile038)
    finished (by decide +kernel)

private def profile039 : ProfileState :=
  (14659688731592520414336921018765954066366253627806905794560, 9152009694823762468509214142275249969386131858423101820035,
    [524287, 262111, 131071, 94207, 6121, 5503, 991, 127, 73], 524287, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed039 : Profile267Arm991.Covers profile039 :=
  Profile267Arm991.of_check (st := profile039)
    (prepend closed037 (prepend closed038 finished)) (by decide +kernel)

private def profile040 : ProfileState :=
  (20809558385409129277655993177496897867451843970334720, 12991366810048505711749075080145041636086369681712605,
    [195071, 131071, 94207, 8191, 6121, 5503, 991, 73], 195071, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed040 : Profile267Arm991.Covers profile040 :=
  Profile267Arm991.of_check (st := profile040)
    finished (by decide +kernel)

private def profile041 : ProfileState :=
  (15948532935799122700985695558606546397102200628183040, 9956622523095087170433442037550041573169874181836765,
    [149503, 131071, 94207, 8191, 6121, 5503, 991, 127], 149503, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed041 : Profile267Arm991.Covers profile041 :=
  Profile267Arm991.of_check (st := profile041)
    (prepend closed022 (prepend closed023 (prepend closed024 finished))) (by decide +kernel)

private def profile042 : ProfileState :=
  (20970852944744854566102391746663027858304386560163840, 13092063205805913735679667538896877136769518847702165,
    [196583, 131071, 94207, 6121, 5503, 991, 127, 73], 196583, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed042 : Profile267Arm991.Covers profile042 :=
  Profile267Arm991.of_check (st := profile042)
    (prepend closed027 (prepend closed028 finished)) (by decide +kernel)

private def profile043 : ProfileState :=
  (14088951746420575592389386128908148248595902727454720, 8795683653489838047974389298818562440955154432147605,
    [132071, 131071, 94207, 8191, 6121, 991, 127, 73], 132071, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed043 : Profile267Arm991.Covers profile043 :=
  Profile267Arm991.of_check (st := profile043)
    finished (by decide +kernel)

private def profile044 : ProfileState :=
  (27961137259659806088136522328884037144405848746885120, 17456106473789665714597566108401028385952983496487805,
    [262111, 131071, 94207, 6121, 5503, 991, 127, 73], 262111, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed044 : Profile267Arm991.Covers profile044 :=
  Profile267Arm991.of_check (st := profile044)
    (prepend closed036 (prepend closed039 finished)) (by decide +kernel)

private def profile045 : ProfileState :=
  (121677649961846334083447994679310198952500920320, 75963580983551564956652822039581917992308551715,
    [149503, 94207, 8191, 6121, 5503, 991, 127], 149503, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed045 : Profile267Arm991.Covers profile045 :=
  Profile267Arm991.of_check (st := profile045)
    finished (by decide +kernel)

private def profile046 : ProfileState :=
  (106676295856961169607406461088710311410411765760, 66598145342201074028169615576610780875098654755,
    [131071, 94207, 8191, 6121, 5503, 991, 127, 73], 131071, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed046 : Profile267Arm991.Covers profile046 :=
  Profile267Arm991.of_check (st := profile046)
    (prepend closed043 (prepend closed041 (prepend closed026 (prepend closed040 (prepend closed042 (prepend closed044 finished)))))) (by decide +kernel)

private def profile047 : ProfileState :=
  (22358553858450043874878808421962930916250019545743360, 13958422338549059599459860979983138626748738979793045,
    [149503, 132071, 131071, 8191, 6121, 991, 127, 23], 149503, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed047 : Profile267Arm991.Covers profile047 :=
  Profile267Arm991.of_check (st := profile047)
    finished (by decide +kernel)

private def profile048 : ProfileState :=
  (33023864394236226897149728303418990093999665431183360, 20616815228196224796709607265987921913656315629678045,
    [195071, 149503, 131071, 8191, 6121, 5503, 991, 23], 195071, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed048 : Profile267Arm991.Covers profile048 :=
  Profile267Arm991.of_check (st := profile048)
    finished (by decide +kernel)

private def profile049 : ProfileState :=
  (44373109129460127052912307174098580685687542576578560, 27702190772989017730417908710650789716105267036158845,
    [262111, 149503, 131071, 6121, 5503, 991, 127, 23], 262111, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed049 : Profile267Arm991.Covers profile049 :=
  Profile267Arm991.of_check (st := profile049)
    finished (by decide +kernel)

private def profile050 : ProfileState :=
  (169290643425177508290014601292953320281740410880, 105688776026145479321424544222298147411231375395,
    [149503, 131071, 8191, 6121, 5503, 991, 127, 23], 149503, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed050 : Profile267Arm991.Covers profile050 :=
  Profile267Arm991.of_check (st := profile050)
    (prepend closed048 (prepend closed049 finished)) (by decide +kernel)

private def profile051 : ProfileState :=
  (149551542824606992955899564038172429608906915840, 93365499946817519377269091456245952434056433515,
    [132071, 131071, 8191, 6121, 991, 127, 73, 23], 132071, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed051 : Profile267Arm991.Covers profile051 :=
  Profile267Arm991.of_check (st := profile051)
    (prepend closed047 finished) (by decide +kernel)

private def profile052 : ProfileState :=
  (421313293306746748431059191276701933895680, 263025822854679131021294337008271920083805,
    [48767, 8191, 6121, 5503, 991, 73, 23], 48767, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed052 : Profile267Arm991.Covers profile052 :=
  Profile267Arm991.of_check (st := profile052)
    finished (by decide +kernel)

private def profile053 : ProfileState :=
  (636946081219648627549317832481313159905280, 397648098952302341599995234166728809482205,
    [73727, 8191, 6121, 5503, 991, 127, 73, 23], 73727, 6)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed053 : Profile267Arm991.Covers profile053 :=
  Profile267Arm991.of_check (st := profile053)
    (prepend closed004 finished) (by decide +kernel)

private def profile054 : ProfileState :=
  (1132348588834930893421009479966778950942720, 706934148653508486929523449176927201535965,
    [131071, 8191, 6121, 5503, 991, 127, 73, 23], 131071, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed054 : Profile267Arm991.Covers profile054 :=
  Profile267Arm991.of_check (st := profile054)
    (prepend closed051 (prepend closed050 finished)) (by decide +kernel)

private def profile055 : ProfileState :=
  (640747300237344013238902520066650857799680, 400021248050177109735196692289714427724805,
    [74167, 8191, 6121, 5503, 991, 23], 74167, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed055 : Profile267Arm991.Covers profile055 :=
  Profile267Arm991.of_check (st := profile055)
    (prepend closed016 (prepend closed015 finished)) (by decide +kernel)

private def profile056 : ProfileState :=
  (855740792224542577491185554722818925527040, 534244403617703200218431889672941917691495,
    [99053, 8191, 6121, 991, 127, 73, 23], 99053, 6)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed056 : Profile267Arm991.Covers profile056 :=
  Profile267Arm991.of_check (st := profile056)
    finished (by decide +kernel)

private def profile057 : ProfileState :=
  (813875548225106579646350563726122370990080, 508107402417018822074826739527513949501405,
    [94207, 8191, 6121, 5503, 991, 127, 73], 94207, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed057 : Profile267Arm991.Covers profile057 :=
  Profile267Arm991.of_check (st := profile057)
    (prepend closed046 (prepend closed045 finished)) (by decide +kernel)

private def profile058 : ProfileState :=
  (5293352226602400848116510301782825626628330655092072965069057892024320, 3304614645185649220589681278537373701320549902016004366505148006196015,
    [1048573, 783421, 131071, 18541, 5503, 991, 23], 1048573, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed058 : Profile267Arm991.Covers profile058 :=
  Profile267Arm991.of_check (st := profile058)
    finished (by decide +kernel)

private def profile059 : ProfileState :=
  (5048143694772520440251723103741677389128788864774515642261831680, 3151535129347836746311111652252512415750310090013765723993606555,
    [783421, 524287, 131071, 18541, 5503, 991, 23], 783421, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed059 : Profile267Arm991.Covers profile059 :=
  Profile267Arm991.of_check (st := profile059)
    (prepend closed058 finished) (by decide +kernel)

private def profile060 : ProfileState :=
  (6443709386221628241550177431501384169871140796115651133440, 4022786125656367069954866734811183789750734394423644150455,
    [524287, 391711, 131071, 18541, 5503, 991, 23], 524287, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed060 : Profile267Arm991.Covers profile060 :=
  Profile267Arm991.of_check (st := profile060)
    (prepend closed059 finished) (by decide +kernel)

private def profile061 : ProfileState :=
  (31376113798022261640282578602623759204734730240, 19588089820572692367263845949655662809164497815,
    [131071, 18541, 12241, 5503, 991, 23], 131071, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed061 : Profile267Arm991.Covers profile061 :=
  Profile267Arm991.of_check (st := profile061)
    (prepend closed060 finished) (by decide +kernel)

private def profile062 : ProfileState :=
  (620874165303101996926516843872700260056668412965222995496531415531520, 387608819605247362188458360958511065862739080155830476465086964677235,
    [2029567, 524287, 149503, 131071, 94207, 24481, 5503, 127], 2029567, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed062 : Profile267Arm991.Covers profile062 :=
  Profile267Arm991.of_check (st := profile062)
    finished (by decide +kernel)

private def profile063 : ProfileState :=
  (29776066521399328581699917847044888084411842560, 18589368985060196985022651053153062825220733555,
    [94207, 24481, 5503, 991, 127, 73], 94207, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed063 : Profile267Arm991.Covers profile063 :=
  Profile267Arm991.of_check (st := profile063)
    (prepend closed062 finished) (by decide +kernel)

private def profile064 : ProfileState :=
  (23442078186132232955242861613447109156808949760, 14634981790259318625878915161922184238518858955,
    [74167, 24481, 5503, 991, 23], 74167, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed064 : Profile267Arm991.Covers profile064 :=
  Profile267Arm991.of_check (st := profile064)
    finished (by decide +kernel)

private def profile065 : ProfileState :=
  (239380751022508710024128559895505975377920, 149446405540300237026221253745341553884265,
    [18541, 12241, 5503, 991, 23], 18541, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed065 : Profile267Arm991.Covers profile065 :=
  Profile267Arm991.of_check (st := profile065)
    (prepend closed061 finished) (by decide +kernel)

private def profile066 : ProfileState :=
  (260114516859103952624643632012439563796480, 162391280536132294664110867763734226099255,
    [20147, 12241, 5503, 991, 127], 20147, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed066 : Profile267Arm991.Covers profile066 :=
  Profile267Arm991.of_check (st := profile066)
    finished (by decide +kernel)

private def profile067 : ProfileState :=
  (361898458238753325390808531495568088760320, 225938848697489668522841700217661889700115,
    [28031, 12241, 5503, 991, 127, 23], 28031, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed067 : Profile267Arm991.Covers profile067 :=
  Profile267Arm991.of_check (st := profile067)
    finished (by decide +kernel)

private def profile068 : ProfileState :=
  (316067282198956867587677456766356233912320, 197324710319405107741703387785971985364365,
    [24481, 5503, 991, 127, 73, 23], 24481, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed068 : Profile267Arm991.Covers profile068 :=
  Profile267Arm991.of_check (st := profile068)
    (prepend closed064 (prepend closed063 finished)) (by decide +kernel)

private def profile069 : ProfileState :=
  (12910190433745481071304528092735733760, 8060320669882974867926285192025325165,
    [12241, 5503, 991, 127, 73, 23], 12241, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed069 : Profile267Arm991.Covers profile069 :=
  Profile267Arm991.of_check (st := profile069)
    (prepend closed065 (prepend closed066 (prepend closed068 (prepend closed067 finished)))) (by decide +kernel)

private def profile070 : ProfileState :=
  (8360724535103265310676547845058723840, 5219684825599407056453856933027101755,
    [7927, 6121, 5503, 127, 73, 23], 7927, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed070 : Profile267Arm991.Covers profile070 :=
  Profile267Arm991.of_check (st := profile070)
    (prepend closed001 (prepend closed000 (prepend closed002 finished))) (by decide +kernel)

private def profile071 : ProfileState :=
  (8639134131125876567237926330312949760, 5393520676988109398185132097694586915,
    [8191, 6121, 5503, 991, 127, 73, 23], 8191, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed071 : Profile267Arm991.Covers profile071 :=
  Profile267Arm991.of_check (st := profile071)
    (prepend closed052 (prepend closed053 (prepend closed055 (prepend closed057 (prepend closed056 (prepend closed054 finished)))))) (by decide +kernel)

private def profile072 : ProfileState :=
  (22092328753118991711414033366000077414239730443223040, 13792184448904990344758006556557200551047294724516515,
    [262111, 131071, 74167, 6143, 5503, 3061, 991, 23], 262111, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed072 : Profile267Arm991.Covers profile072 :=
  Profile267Arm991.of_check (st := profile072)
    finished (by decide +kernel)

private def profile073 : ProfileState :=
  (84285834884015198508324812927298549529360465920, 52619632327162882689997774059681587384914386365,
    [131071, 74167, 8191, 6143, 5503, 3061, 991, 23], 131071, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed073 : Profile267Arm991.Covers profile073 :=
  Profile267Arm991.of_check (st := profile073)
    (prepend closed072 finished) (by decide +kernel)

private def profile074 : ProfileState :=
  (8799289855020776061271111201176284612907498553096620328573992960, 5493358448978071999859635799752337929442985259046328143974255745,
    [1048573, 149503, 131071, 94207, 8191, 6143, 5503, 3061, 991, 127], 1048573, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed074 : Profile267Arm991.Covers profile074 :=
  Profile267Arm991.of_check (st := profile074)
    finished (by decide +kernel)

private def profile075 : ProfileState :=
  (11729561276870826464278563968569281646413902111413632441495060480, 7322715918683810184503896624362469390873269213178152282053418965,
    [1397761, 524287, 149503, 131071, 94207, 8191, 6143, 3061, 991], 1397761, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed075 : Profile267Arm991.Covers profile075 :=
  Profile267Arm991.of_check (st := profile075)
    finished (by decide +kernel)

private def profile076 : ProfileState :=
  (7712547891437076476632471201711905843764003084905737051848048640, 4814919403168790262160077963089291004842383387692694456145905505,
    [524287, 524221, 131071, 94207, 6143, 5503, 3061, 991, 127, 73], 524287, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed076 : Profile267Arm991.Covers profile076 :=
  Profile267Arm991.of_check (st := profile076)
    finished (by decide +kernel)

private def profile077 : ProfileState :=
  (16005845533738943135389760456072953457006847543214080, 9992408456032203967974617617492224372485302581117995,
    [149503, 131071, 94207, 8191, 6143, 5503, 3061, 991, 127], 149503, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed077 : Profile267Arm991.Covers profile077 :=
  Profile267Arm991.of_check (st := profile077)
    (prepend closed074 (prepend closed075 finished)) (by decide +kernel)

private def profile078 : ProfileState :=
  (816800288842707420017507001557219184476160, 509933633891152854763218536336794345987115,
    [94207, 8191, 6143, 5503, 3061, 991, 127, 73], 94207, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed078 : Profile267Arm991.Covers profile078 :=
  Profile267Arm991.of_check (st := profile078)
    (prepend closed077 (prepend closed076 finished)) (by decide +kernel)

private def profile079 : ProfileState :=
  (1136417793172462497415661915210044082749440, 709475000029162332169263608608701813271595,
    [131071, 8191, 6143, 5503, 3061, 991, 127, 73, 23], 131071, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed079 : Profile267Arm991.Covers profile079 :=
  Profile267Arm991.of_check (st := profile079)
    finished (by decide +kernel)

private def profile080 : ProfileState :=
  (8670179696445178965878768274002411520, 5412905982476385563315024746959295445,
    [8191, 6143, 5503, 3061, 991, 127, 73, 23], 8191, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed080 : Profile267Arm991.Covers profile080 :=
  Profile267Arm991.of_check (st := profile080)
    (prepend closed073 (prepend closed078 (prepend closed079 finished))) (by decide +kernel)

private def profile081 : ProfileState :=
  (100757285175400097583704869381893852926467666775900160, 62902368289118951120200222022884043260030162776089755,
    [1048573, 16381, 7927, 5503, 3061, 127, 73, 23], 1048573, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed081 : Profile267Arm991.Covers profile081 :=
  Profile267Arm991.of_check (st := profile081)
    finished (by decide +kernel)

private def profile082 : ProfileState :=
  (35470472433270785074216797846919041814310164677129509201793515520, 22144052614291078477691596895399281213691184813801207269097015865,
    [2373247, 1048447, 524287, 131071, 7927, 5503, 3061, 23], 2373247, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed082 : Profile267Arm991.Covers profile082 :=
  Profile267Arm991.of_check (st := profile082)
    finished (by decide +kernel)

private def profile083 : ProfileState :=
  (31340096282601274539118860778316238870179643446654039134631362560, 19565476715461417383998448407934144647405242521223477756052635435,
    [2096893, 524287, 131071, 18541, 7927, 5503, 3061, 23], 2096893, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed083 : Profile267Arm991.Covers profile083 :=
  Profile267Arm991.of_check (st := profile083)
    finished (by decide +kernel)

private def profile084 : ProfileState :=
  (22750247493948920824260602484249443680253089336889370159957934080, 14202871410051659143581024616767518118042880094711882918459323115,
    [1521983, 1048573, 131071, 18541, 8191, 5503, 3061, 23], 1521983, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed084 : Profile267Arm991.Covers profile084 :=
  Profile267Arm991.of_check (st := profile084)
    finished (by decide +kernel)

private def profile085 : ProfileState :=
  (14947757331186741006646983466481542302844898065215777669120, 9331820007221932928016294936781500265142830172683849240405,
    [1048573, 131071, 18541, 8191, 7927, 5503, 3061, 23], 1048573, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed085 : Profile267Arm991.Covers profile085 :=
  Profile267Arm991.of_check (st := profile085)
    (prepend closed084 finished) (by decide +kernel)

private def profile086 : ProfileState :=
  (14945961160936735256583718956855348372487900412063766282240, 9330698664863403799811649143725571427538382989128905364295,
    [1048447, 524287, 131071, 18541, 7927, 5503, 3061, 23], 1048447, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed086 : Profile267Arm991.Covers profile086 :=
  Profile267Arm991.of_check (st := profile086)
    (prepend closed083 (prepend closed082 finished)) (by decide +kernel)

private def profile087 : ProfileState :=
  (27189864052753600820882125524398718288931061760, 16974562649863441216595760935748804316392435655,
    [131071, 18541, 8191, 7927, 5503, 3061, 23], 131071, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed087 : Profile267Arm991.Covers profile087 :=
  Profile267Arm991.of_check (st := profile087)
    (prepend closed086 (prepend closed085 finished)) (by decide +kernel)

private def profile088 : ProfileState :=
  (183276783636823486357623369828027523399680, 114419286968898313731349981011197479002505,
    [16381, 7927, 5503, 3061, 127, 73, 23], 16381, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed088 : Profile267Arm991.Covers profile088 :=
  Profile267Arm991.of_check (st := profile088)
    (prepend closed081 finished) (by decide +kernel)

private def profile089 : ProfileState :=
  (225409634764663631005579029135337476587520, 140724337620560059016269340542860363192935,
    [20147, 8191, 7927, 5503, 3061, 127], 20147, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed089 : Profile267Arm991.Covers profile089 :=
  Profile267Arm991.of_check (st := profile089)
    finished (by decide +kernel)

private def profile090 : ProfileState :=
  (1064336964320903021141849949344827963067973635542452883591004160, 664461630740241294281161665083707664231821699852349103273405185,
    [761087, 524287, 131071, 94207, 16381, 9343, 5503, 3061, 127], 761087, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed090 : Profile267Arm991.Covers profile090 :=
  Profile267Arm991.of_check (st := profile090)
    finished (by decide +kernel)

private def profile091 : ProfileState :=
  (1466369287159732599240553219580789128912868665535775087714631680, 915449252884607192959911981996563594709348570241348566283098115,
    [1048573, 131071, 94207, 16381, 9343, 5503, 3061, 991, 127], 1048573, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed091 : Profile267Arm991.Covers profile091 :=
  Profile267Arm991.of_check (st := profile091)
    finished (by decide +kernel)

private def profile092 : ProfileState :=
  (1398441394846460621034426964220731325507659607748976312320, 873042938245222023607237628659677098980565559328104544255,
    [524287, 131071, 94207, 16381, 9343, 5503, 3061, 991, 127], 524287, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed092 : Profile267Arm991.Covers profile092 :=
  Profile267Arm991.of_check (st := profile092)
    (prepend closed090 (prepend closed091 finished)) (by decide +kernel)

private def profile093 : ProfileState :=
  (20350000629644791785313674543005346284301189120, 12704567988085824291119340812143526339057186815,
    [94207, 16381, 9343, 5503, 3061, 991, 127], 94207, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed093 : Profile267Arm991.Covers profile093 :=
  Profile267Arm991.of_check (st := profile093)
    (prepend closed092 finished) (by decide +kernel)

private def profile094 : ProfileState :=
  (13185898288343709677273960083378667520, 8232586780771100491299410094553263445,
    [9343, 8191, 5503, 3061, 991, 127, 23], 9343, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed094 : Profile267Arm991.Covers profile094 :=
  Profile267Arm991.of_check (st := profile094)
    (prepend closed093 finished) (by decide +kernel)

private def profile095 : ProfileState :=
  (1365685157645093974301951624478720, 852750339094822260489112388993155,
    [7927, 5503, 3061, 127, 73, 23], 7927, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed095 : Profile267Arm991.Covers profile095 :=
  Profile267Arm991.of_check (st := profile095)
    (prepend closed088 (prepend closed087 (prepend closed089 finished))) (by decide +kernel)

private def profile096 : ProfileState :=
  (1058371544976218135483248080322560, 660835793245804610342452050660395,
    [6143, 5503, 3061, 991, 127, 73, 23], 6143, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed096 : Profile267Arm991.Covers profile096 :=
  Profile267Arm991.of_check (st := profile096)
    (prepend closed080 finished) (by decide +kernel)

private def profile097 : ProfileState :=
  (1054581803115951729399160928993280, 658469134048114930800284714649565,
    [6121, 5503, 991, 127, 73, 23], 6121, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed097 : Profile267Arm991.Covers profile097 :=
  Profile267Arm991.of_check (st := profile097)
    (prepend closed070 (prepend closed071 (prepend closed069 finished))) (by decide +kernel)

private def profile098 : ProfileState :=
  (172260993648473003822143242240, 107575418076803615553060727765,
    [5503, 3061, 991, 127, 73, 23], 5503, 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed098 : Profile267Arm991.Covers profile098 :=
  Profile267Arm991.of_check (st := profile098)
    (prepend closed097 (prepend closed096 (prepend closed095 (prepend closed094 finished)))) (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro p hp h400 hmod hlarge T hT hbalance st hst hinv
  obtain rfl := List.mem_singleton.mp hst
  exact closed098 p hp h400 hmod hlarge T hT hbalance hinv

