import OMAReductions.R_oeis_a257230_R1_H2_R1_H2_R1_H2_R1

-- Bracket the product of consecutive integers by a short prime interval.
private abbrev Row (i : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < i*(i+1) ∧ i*(i+1) < q ∧ q-p < i

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases461 (i : ℕ) (lo : 461 ≤ i) (hi : i ≤ 475) : Row i := by
  interval_cases i
  · exact ⟨212981, 212987, by norm_num⟩
  · exact ⟨213901, 213919, by norm_num⟩
  · exact ⟨214831, 214849, by norm_num⟩
  · exact ⟨215753, 215767, by norm_num⟩
  · exact ⟨216679, 216703, by norm_num⟩
  · exact ⟨217619, 217643, by norm_num⟩
  · exact ⟨218551, 218579, by norm_num⟩
  · exact ⟨219491, 219503, by norm_num⟩
  · exact ⟨220421, 220447, by norm_num⟩
  · exact ⟨221327, 221393, by norm_num⟩
  · exact ⟨222311, 222317, by norm_num⟩
  · exact ⟨223253, 223259, by norm_num⟩
  · exact ⟨224201, 224209, by norm_num⟩
  · exact ⟨225149, 225157, by norm_num⟩
  · exact ⟨226099, 226103, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases476 (i : ℕ) (lo : 476 ≤ i) (hi : i ≤ 490) : Row i := by
  interval_cases i
  · exact ⟨227027, 227053, by norm_num⟩
  · exact ⟨227993, 228013, by norm_num⟩
  · exact ⟨228961, 228983, by norm_num⟩
  · exact ⟨229903, 229937, by norm_num⟩
  · exact ⟨230873, 230891, by norm_num⟩
  · exact ⟨231841, 231859, by norm_num⟩
  · exact ⟨232801, 232811, by norm_num⟩
  · exact ⟨233759, 233777, by norm_num⟩
  · exact ⟨234733, 234743, by norm_num⟩
  · exact ⟨235699, 235723, by norm_num⟩
  · exact ⟨236681, 236699, by norm_num⟩
  · exact ⟨237631, 237673, by norm_num⟩
  · exact ⟨238627, 238639, by norm_num⟩
  · exact ⟨239597, 239611, by norm_num⟩
  · exact ⟨240589, 240599, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases491 (i : ℕ) (lo : 491 ≤ i) (hi : i ≤ 505) : Row i := by
  interval_cases i
  · exact ⟨241567, 241589, by norm_num⟩
  · exact ⟨242551, 242591, by norm_num⟩
  · exact ⟨243539, 243553, by norm_num⟩
  · exact ⟨244529, 244547, by norm_num⟩
  · exact ⟨245519, 245521, by norm_num⟩
  · exact ⟨246511, 246523, by norm_num⟩
  · exact ⟨247501, 247519, by norm_num⟩
  · exact ⟨248483, 248509, by norm_num⟩
  · exact ⟨249499, 249503, by norm_num⟩
  · exact ⟨250499, 250501, by norm_num⟩
  · exact ⟨251501, 251513, by norm_num⟩
  · exact ⟨252481, 252509, by norm_num⟩
  · exact ⟨253507, 253531, by norm_num⟩
  · exact ⟨254519, 254537, by norm_num⟩
  · exact ⟨255523, 255551, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases506 (i : ℕ) (lo : 506 ≤ i) (hi : i ≤ 520) : Row i := by
  interval_cases i
  · exact ⟨256541, 256561, by norm_num⟩
  · exact ⟨257539, 257561, by norm_num⟩
  · exact ⟨258569, 258581, by norm_num⟩
  · exact ⟨259583, 259603, by norm_num⟩
  · exact ⟨260609, 260629, by norm_num⟩
  · exact ⟨261631, 261637, by norm_num⟩
  · exact ⟨262651, 262657, by norm_num⟩
  · exact ⟨263677, 263723, by norm_num⟩
  · exact ⟨264697, 264731, by norm_num⟩
  · exact ⟨265739, 265747, by norm_num⟩
  · exact ⟨266767, 266797, by norm_num⟩
  · exact ⟨267803, 267811, by norm_num⟩
  · exact ⟨268841, 268843, by norm_num⟩
  · exact ⟨269879, 269887, by norm_num⟩
  · exact ⟨270913, 270923, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases521 (i : ℕ) (lo : 521 ≤ i) (hi : i ≤ 535) : Row i := by
  interval_cases i
  · exact ⟨271939, 271967, by norm_num⟩
  · exact ⟨273001, 273029, by norm_num⟩
  · exact ⟨274033, 274061, by norm_num⟩
  · exact ⟨275087, 275129, by norm_num⟩
  · exact ⟨276137, 276151, by norm_num⟩
  · exact ⟨277183, 277213, by norm_num⟩
  · exact ⟨278237, 278261, by norm_num⟩
  · exact ⟨279311, 279317, by norm_num⟩
  · exact ⟨280351, 280373, by norm_num⟩
  · exact ⟨281429, 281431, by norm_num⟩
  · exact ⟨282487, 282493, by norm_num⟩
  · exact ⟨283553, 283571, by norm_num⟩
  · exact ⟨284593, 284623, by norm_num⟩
  · exact ⟨285673, 285697, by norm_num⟩
  · exact ⟨286753, 286763, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases536 (i : ℕ) (lo : 536 ≤ i) (hi : i ≤ 550) : Row i := by
  interval_cases i
  · exact ⟨287821, 287849, by norm_num⟩
  · exact ⟨288877, 288907, by norm_num⟩
  · exact ⟨289973, 289987, by norm_num⟩
  · exact ⟨291043, 291077, by norm_num⟩
  · exact ⟨292133, 292141, by norm_num⟩
  · exact ⟨293221, 293257, by norm_num⟩
  · exact ⟨294293, 294311, by norm_num⟩
  · exact ⟨295387, 295411, by norm_num⟩
  · exact ⟨296479, 296489, by norm_num⟩
  · exact ⟨297533, 297581, by norm_num⟩
  · exact ⟨298651, 298667, by norm_num⟩
  · exact ⟨299749, 299771, by norm_num⟩
  · exact ⟨300851, 300857, by norm_num⟩
  · exact ⟨301949, 301979, by norm_num⟩
  · exact ⟨303049, 303053, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases551 (i : ℕ) (lo : 551 ≤ i) (hi : i ≤ 565) : Row i := by
  interval_cases i
  · exact ⟨304151, 304153, by norm_num⟩
  · exact ⟨305243, 305267, by norm_num⟩
  · exact ⟨306359, 306367, by norm_num⟩
  · exact ⟨307451, 307471, by norm_num⟩
  · exact ⟨308573, 308587, by norm_num⟩
  · exact ⟨309677, 309707, by norm_num⟩
  · exact ⟨310801, 310819, by norm_num⟩
  · exact ⟨311897, 311951, by norm_num⟩
  · exact ⟨313037, 313081, by norm_num⟩
  · exact ⟨314159, 314161, by norm_num⟩
  · exact ⟨315281, 315313, by norm_num⟩
  · exact ⟨316403, 316423, by norm_num⟩
  · exact ⟨317503, 317539, by norm_num⟩
  · exact ⟨318653, 318671, by norm_num⟩
  · exact ⟨319763, 319811, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases566 (i : ℕ) (lo : 566 ≤ i) (hi : i ≤ 580) : Row i := by
  interval_cases i
  · exact ⟨320911, 320923, by norm_num⟩
  · exact ⟨322051, 322057, by norm_num⟩
  · exact ⟨323149, 323201, by norm_num⟩
  · exact ⟨324329, 324341, by norm_num⟩
  · exact ⟨325463, 325477, by norm_num⟩
  · exact ⟨326611, 326617, by norm_num⟩
  · exact ⟨327739, 327757, by norm_num⟩
  · exact ⟨328901, 328919, by norm_num⟩
  · exact ⟨330047, 330053, by norm_num⟩
  · exact ⟨331183, 331207, by norm_num⟩
  · exact ⟨332317, 332393, by norm_num⟩
  · exact ⟨333503, 333517, by norm_num⟩
  · exact ⟨334661, 334667, by norm_num⟩
  · exact ⟨335813, 335821, by norm_num⟩
  · exact ⟨336977, 336983, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases581 (i : ℕ) (lo : 581 ≤ i) (hi : i ≤ 595) : Row i := by
  interval_cases i
  · exact ⟨338141, 338153, by norm_num⟩
  · exact ⟨339289, 339307, by norm_num⟩
  · exact ⟨340453, 340477, by norm_num⟩
  · exact ⟨341629, 341641, by norm_num⟩
  · exact ⟨342803, 342821, by norm_num⟩
  · exact ⟨343963, 343997, by norm_num⟩
  · exact ⟨345143, 345181, by norm_num⟩
  · exact ⟨346331, 346337, by norm_num⟩
  · exact ⟨347509, 347513, by norm_num⟩
  · exact ⟨348671, 348709, by norm_num⟩
  · exact ⟨349871, 349903, by norm_num⟩
  · exact ⟨351053, 351059, by norm_num⟩
  · exact ⟨352237, 352249, by norm_num⟩
  · exact ⟨353429, 353443, by norm_num⟩
  · exact ⟨354619, 354643, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases596 (i : ℕ) (lo : 596 ≤ i) (hi : i ≤ 610) : Row i := by
  interval_cases i
  · exact ⟨355811, 355819, by norm_num⟩
  · exact ⟨356999, 357031, by norm_num⟩
  · exact ⟨358201, 358213, by norm_num⟩
  · exact ⟨359389, 359407, by norm_num⟩
  · exact ⟨360593, 360611, by norm_num⟩
  · exact ⟨361799, 361807, by norm_num⟩
  · exact ⟨362987, 363017, by norm_num⟩
  · exact ⟨364193, 364213, by norm_num⟩
  · exact ⟨365419, 365423, by norm_num⟩
  · exact ⟨366607, 366631, by norm_num⟩
  · exact ⟨367841, 367849, by norm_num⟩
  · exact ⟨369029, 369067, by norm_num⟩
  · exact ⟨370261, 370373, by norm_num⟩
  · exact ⟨371479, 371491, by norm_num⟩
  · exact ⟨372709, 372719, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases611 (i : ℕ) (lo : 611 ≤ i) (hi : i ≤ 625) : Row i := by
  interval_cases i
  · exact ⟨373909, 373937, by norm_num⟩
  · exact ⟨375149, 375157, by norm_num⟩
  · exact ⟨376373, 376393, by norm_num⟩
  · exact ⟨377599, 377617, by norm_num⟩
  · exact ⟨378823, 378869, by norm_num⟩
  · exact ⟨380071, 380117, by norm_num⟩
  · exact ⟨381301, 381319, by norm_num⟩
  · exact ⟨382541, 382549, by norm_num⟩
  · exact ⟨383777, 383791, by norm_num⟩
  · exact ⟨385013, 385027, by norm_num⟩
  · exact ⟨386249, 386263, by norm_num⟩
  · exact ⟨387503, 387509, by norm_num⟩
  · exact ⟨388727, 388757, by norm_num⟩
  · exact ⟨389999, 390001, by norm_num⟩
  · exact ⟨391249, 391273, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases626 (i : ℕ) (lo : 626 ≤ i) (hi : i ≤ 640) : Row i := by
  interval_cases i
  · exact ⟨392489, 392503, by norm_num⟩
  · exact ⟨393749, 393761, by norm_num⟩
  · exact ⟨394993, 395023, by norm_num⟩
  · exact ⟨396269, 396293, by norm_num⟩
  · exact ⟨397519, 397541, by norm_num⟩
  · exact ⟨398771, 398813, by norm_num⟩
  · exact ⟨400051, 400067, by norm_num⟩
  · exact ⟨401321, 401329, by norm_num⟩
  · exact ⟨402587, 402593, by norm_num⟩
  · exact ⟨403849, 403861, by norm_num⟩
  · exact ⟨405091, 405143, by norm_num⟩
  · exact ⟨406403, 406423, by norm_num⟩
  · exact ⟨407669, 407699, by norm_num⟩
  · exact ⟨408959, 408971, by norm_num⟩
  · exact ⟨410239, 410243, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases641 (i : ℕ) (lo : 641 ≤ i) (hi : i ≤ 655) : Row i := by
  interval_cases i
  · exact ⟨411503, 411527, by norm_num⟩
  · exact ⟨412793, 412807, by norm_num⟩
  · exact ⟨414083, 414097, by norm_num⟩
  · exact ⟨415379, 415381, by norm_num⟩
  · exact ⟨416659, 416677, by norm_num⟩
  · exact ⟨417961, 417983, by norm_num⟩
  · exact ⟨419249, 419261, by norm_num⟩
  · exact ⟨420551, 420557, by norm_num⟩
  · exact ⟨421847, 421891, by norm_num⟩
  · exact ⟨423133, 423173, by norm_num⟩
  · exact ⟨424451, 424471, by norm_num⟩
  · exact ⟨425713, 425779, by norm_num⟩
  · exact ⟨427043, 427067, by norm_num⟩
  · exact ⟨428369, 428401, by norm_num⟩
  · exact ⟨429679, 429683, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases656 (i : ℕ) (lo : 656 ≤ i) (hi : i ≤ 670) : Row i := by
  interval_cases i
  · exact ⟨430987, 430999, by norm_num⟩
  · exact ⟨432301, 432317, by norm_num⟩
  · exact ⟨433607, 433627, by norm_num⟩
  · exact ⟨434939, 434947, by norm_num⟩
  · exact ⟨436253, 436273, by norm_num⟩
  · exact ⟨437557, 437587, by norm_num⟩
  · exact ⟨438899, 438913, by norm_num⟩
  · exact ⟨440227, 440239, by norm_num⟩
  · exact ⟨441557, 441563, by norm_num⟩
  · exact ⟨442879, 442903, by norm_num⟩
  · exact ⟨444209, 444253, by norm_num⟩
  · exact ⟨445541, 445567, by norm_num⟩
  · exact ⟨446891, 446893, by norm_num⟩
  · exact ⟨448207, 448241, by norm_num⟩
  · exact ⟨449569, 449591, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases671 (i : ℕ) (lo : 671 ≤ i) (hi : i ≤ 685) : Row i := by
  interval_cases i
  · exact ⟨450899, 450913, by norm_num⟩
  · exact ⟨452239, 452269, by norm_num⟩
  · exact ⟨453601, 453617, by norm_num⟩
  · exact ⟨454943, 454967, by norm_num⟩
  · exact ⟨456293, 456329, by norm_num⟩
  · exact ⟨457651, 457661, by norm_num⟩
  · exact ⟨458993, 459007, by norm_num⟩
  · exact ⟨460349, 460373, by norm_num⟩
  · exact ⟨461717, 461801, by norm_num⟩
  · exact ⟨463033, 463093, by norm_num⟩
  · exact ⟨464437, 464447, by norm_num⟩
  · exact ⟨465799, 465809, by norm_num⟩
  · exact ⟨467171, 467183, by norm_num⟩
  · exact ⟨468527, 468551, by norm_num⟩
  · exact ⟨469907, 469919, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases686 (i : ℕ) (lo : 686 ≤ i) (hi : i ≤ 700) : Row i := by
  interval_cases i
  · exact ⟨471281, 471283, by norm_num⟩
  · exact ⟨472643, 472669, by norm_num⟩
  · exact ⟨474029, 474037, by norm_num⟩
  · exact ⟨475403, 475417, by norm_num⟩
  · exact ⟨476783, 476803, by norm_num⟩
  · exact ⟨478171, 478189, by norm_num⟩
  · exact ⟨479543, 479561, by norm_num⟩
  · exact ⟨480941, 480959, by norm_num⟩
  · exact ⟨482323, 482347, by norm_num⟩
  · exact ⟨483719, 483727, by norm_num⟩
  · exact ⟨485101, 485113, by norm_num⟩
  · exact ⟨486503, 486509, by norm_num⟩
  · exact ⟨487897, 487933, by norm_num⟩
  · exact ⟨489299, 489329, by norm_num⟩
  · exact ⟨490697, 490733, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases701 (i : ℕ) (lo : 701 ≤ i) (hi : i ≤ 715) : Row i := by
  interval_cases i
  · exact ⟨492083, 492103, by norm_num⟩
  · exact ⟨493481, 493523, by norm_num⟩
  · exact ⟨494903, 494917, by norm_num⟩
  · exact ⟨496313, 496333, by norm_num⟩
  · exact ⟨497729, 497737, by norm_num⟩
  · exact ⟨499141, 499151, by norm_num⟩
  · exact ⟨500527, 500567, by norm_num⟩
  · exact ⟨501971, 501997, by norm_num⟩
  · exact ⟨503389, 503407, by norm_num⟩
  · exact ⟨504799, 504817, by norm_num⟩
  · exact ⟨506213, 506251, by norm_num⟩
  · exact ⟨507641, 507667, by norm_num⟩
  · exact ⟨509071, 509087, by norm_num⟩
  · exact ⟨510481, 510529, by norm_num⟩
  · exact ⟨511939, 511961, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases716 (i : ℕ) (lo : 716 ≤ i) (hi : i ≤ 730) : Row i := by
  interval_cases i
  · exact ⟨513371, 513397, by norm_num⟩
  · exact ⟨514793, 514819, by norm_num⟩
  · exact ⟨516233, 516247, by norm_num⟩
  · exact ⟨517639, 517711, by norm_num⟩
  · exact ⟨519119, 519121, by norm_num⟩
  · exact ⟨520549, 520567, by norm_num⟩
  · exact ⟨521999, 522017, by norm_num⟩
  · exact ⟨523433, 523459, by norm_num⟩
  · exact ⟨524899, 524921, by norm_num⟩
  · exact ⟨526307, 526367, by norm_num⟩
  · exact ⟨527789, 527803, by norm_num⟩
  · exact ⟨529241, 529259, by norm_num⟩
  · exact ⟨530711, 530713, by norm_num⟩
  · exact ⟨532163, 532183, by norm_num⟩
  · exact ⟨533593, 533633, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases731 (i : ℕ) (lo : 731 ≤ i) (hi : i ≤ 745) : Row i := by
  interval_cases i
  · exact ⟨535061, 535099, by norm_num⟩
  · exact ⟨536533, 536561, by norm_num⟩
  · exact ⟨538019, 538049, by norm_num⟩
  · exact ⟨539479, 539501, by norm_num⟩
  · exact ⟨540907, 540961, by norm_num⟩
  · exact ⟨542401, 542441, by norm_num⟩
  · exact ⟨543901, 543911, by norm_num⟩
  · exact ⟨545371, 545387, by norm_num⟩
  · exact ⟨546859, 546863, by norm_num⟩
  · exact ⟨548323, 548347, by norm_num⟩
  · exact ⟨549817, 549833, by norm_num⟩
  · exact ⟨551297, 551311, by norm_num⟩
  · exact ⟨552791, 552793, by norm_num⟩
  · exact ⟨554269, 554293, by norm_num⟩
  · exact ⟨555767, 555823, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases746 (i : ℕ) (lo : 746 ≤ i) (hi : i ≤ 760) : Row i := by
  interval_cases i
  · exact ⟨557261, 557269, by norm_num⟩
  · exact ⟨558731, 558757, by norm_num⟩
  · exact ⟨560249, 560281, by norm_num⟩
  · exact ⟨561733, 561761, by norm_num⟩
  · exact ⟨563249, 563263, by norm_num⟩
  · exact ⟨564713, 564761, by norm_num⟩
  · exact ⟨566233, 566273, by norm_num⟩
  · exact ⟨567761, 567767, by norm_num⟩
  · exact ⟨569269, 569321, by norm_num⟩
  · exact ⟨570743, 570781, by norm_num⟩
  · exact ⟨572281, 572303, by norm_num⟩
  · exact ⟨573791, 573809, by norm_num⟩
  · exact ⟨575317, 575359, by norm_num⟩
  · exact ⟨576791, 576881, by norm_num⟩
  · exact ⟨578353, 578363, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 461 ≤ i) (hi : i ≤ 760) : Row i := by
  by_cases hb461 : i ≤ 475
  · exact cases461 i (by omega) hb461
  by_cases hb476 : i ≤ 490
  · exact cases476 i (by omega) hb476
  by_cases hb491 : i ≤ 505
  · exact cases491 i (by omega) hb491
  by_cases hb506 : i ≤ 520
  · exact cases506 i (by omega) hb506
  by_cases hb521 : i ≤ 535
  · exact cases521 i (by omega) hb521
  by_cases hb536 : i ≤ 550
  · exact cases536 i (by omega) hb536
  by_cases hb551 : i ≤ 565
  · exact cases551 i (by omega) hb551
  by_cases hb566 : i ≤ 580
  · exact cases566 i (by omega) hb566
  by_cases hb581 : i ≤ 595
  · exact cases581 i (by omega) hb581
  by_cases hb596 : i ≤ 610
  · exact cases596 i (by omega) hb596
  by_cases hb611 : i ≤ 625
  · exact cases611 i (by omega) hb611
  by_cases hb626 : i ≤ 640
  · exact cases626 i (by omega) hb626
  by_cases hb641 : i ≤ 655
  · exact cases641 i (by omega) hb641
  by_cases hb656 : i ≤ 670
  · exact cases656 i (by omega) hb656
  by_cases hb671 : i ≤ 685
  · exact cases671 i (by omega) hb671
  by_cases hb686 : i ≤ 700
  · exact cases686 i (by omega) hb686
  by_cases hb701 : i ≤ 715
  · exact cases701 i (by omega) hb701
  by_cases hb716 : i ≤ 730
  · exact cases716 i (by omega) hb716
  by_cases hb731 : i ≤ 745
  · exact cases731 i (by omega) hb731
  exact cases746 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a257230_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  exact allCases n (by omega) hhi
