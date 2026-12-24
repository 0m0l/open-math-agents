import OMAReductions.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1

-- Credit: @Pampasgras

/-!
For every odd `a` with `61 < a ≤ 133` and every prime `q > 2 a`, `q ^ 3` does not divide
`C(2a,a) - 2`. All arithmetic below is run by the kernel on literals.

Let `V a` be `C(2a,a) - 2` without its prime factors up to `2 a`. For each dyadic window
`(2 ^ (v + 1), 2 ^ (v + 2))`, `v = 1, ..., 20`, let `G v` be the product of the odd numbers
in the window; every prime of the window divides `G v` exactly once. The check
`gcd (V a / gcd (V a) (G v)) (G v) = 1` shows that no prime of the window divides `V a`
twice. Above `2 ^ 22` the same test runs on 14 blocks of `2 ^ 20` consecutive odd numbers.
`smallPrimes a` lists the primes between `2 a` and `2 ^ 25` that divide `V a`, and
`W a = V a / (smallPrimes a).prod` has no prime factor below `2 ^ 25`. A prime `q > 2 ^ 25` with
`q ^ 3 ∣ V a` has `q ^ 3 ∣ W a`. `parts a` splits `W a` into pairwise coprime factors, so `q ^ 3`
divides one of them. That is impossible for a factor below `2 ^ 75`; for a factor below
`2 ^ 100` it forces the factor to be `q ^ 3`, which a cube root bracket rules out; and a
larger factor is a prime with a Lucas certificate in `lc` (a primitive root and the
factorisation of `p - 1`, whose prime factors are certified by window gcds below `2 ^ 44` and
by further Lucas certificates above).
-/

namespace SingleDigit

/-- exact central binomial coefficient by its recurrence -/
def cb : ℕ → ℕ :=
  Nat.rec 1 (fun k c => Nat.div (Nat.mul c (Nat.add (Nat.mul 4 k) 2)) (Nat.succ k))

def allB (f : ℕ → Bool) : ℕ → Bool := Nat.rec true (fun k b => b && f k)

/-- evaluate `x` first, then apply `f` -/
def fz (x : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (f 0) (fun m _ => f (Nat.succ m)) x

def fac : ℕ → ℕ := Nat.rec 1 (fun k a => Nat.mul a (Nat.succ k))

/-- divide `s` by its gcd with `E`, `f` times -/
def st (E : ℕ) : ℕ → ℕ → ℕ := Nat.rec (fun s => s) (fun _ g s => g (Nat.div s (Nat.gcd s E)))

/-- `C(2a,a) - 2` without its prime factors up to `2 a` -/
def V (a : ℕ) : ℕ := st (fac (Nat.mul 2 a)) 3 (Nat.sub (cb a) 2)

/-- `pr j k` is the product of `k + 2 t` for `t < 2 ^ j` -/
def pr : ℕ → ℕ → ℕ :=
  Nat.rec (fun k => k) (fun j g k => Nat.mul (g k) (g (Nat.add k (Nat.pow 2 (Nat.succ j)))))

/-- `z (z + 56) (z + 104) (z + 144) (z + 176) (z + 200) (z + 216) (z + 224)`, with `z` evaluated first -/
def leafz (z : ℕ) : ℕ :=
  Nat.rec 0 (fun m _ =>
    Nat.mul (Nat.mul (Nat.mul (Nat.add m 1) (Nat.add m 57)) (Nat.mul (Nat.add m 105) (Nat.add m 145)))
      (Nat.mul (Nat.mul (Nat.add m 177) (Nat.add m 201)) (Nat.mul (Nat.add m 217) (Nat.add m 225)))) z

/-- the product of the sixteen numbers `x, x + 2, ..., x + 30` -/
def leaf (x : ℕ) : ℕ := leafz (Nat.mul x (Nat.add x 30))

/-- `pf j k` is the product of `k + 2 t` for `t < 2 ^ (j + 4)` -/
def pf : ℕ → ℕ → ℕ :=
  Nat.rec leaf (fun j g k => Nat.mul (g k) (g (Nat.add k (Nat.pow 2 (Nat.add j 5)))))

/-- the product of the odd numbers between `2 ^ (v + 1)` and `2 ^ (v + 2)` -/
def G (v : ℕ) : ℕ :=
  bif Nat.blt v 4 then pr v (Nat.add (Nat.pow 2 (Nat.succ v)) 1)
  else pf (Nat.sub v 4) (Nat.add (Nat.pow 2 (Nat.succ v)) 1)

/-- the primes between `2 a` and `2 ^ 25` that divide `C(2a,a) - 2` -/
def smallPrimes : ℕ → List ℕ
  | 67 => [263]
  | 69 => [8803, 31670263]
  | 71 => [1163, 2293]
  | 73 => [1327]
  | 77 => [28087, 311177, 3183673]
  | 79 => [666203]
  | 81 => [1847]
  | 83 => [697877]
  | 85 => [19949]
  | 89 => [8423]
  | 93 => [271057]
  | 95 => [311, 347]
  | 103 => [257]
  | 105 => [3851, 4007]
  | 111 => [27751]
  | 115 => [4591]
  | 117 => [3019, 5783, 53783]
  | 119 => [4723, 13395691]
  | 121 => [688573]
  | 125 => [601, 3719, 54647]
  | 129 => [2153]
  | 131 => [3547, 8623]
  | _ => []

/-- pairwise coprime factors of `W a`, each with its integer cube root where that is needed -/
def parts : ℕ → List (ℕ × ℕ)
  | 63 => [(3017467217880703353213932318284163999, 0)]
  | 65 => [(5687226244871191, 0), (41172392969795689513, 0)]
  | 67 => [(9470800439709575575829716293271, 0)]
  | 69 => [(42368276140936856913092760791, 3486156916)]
  | 71 => [(195209911992142162433484299351, 5800970031)]
  | 73 => [(339815434501, 0), (2394355937667441042023, 0)]
  | 75 => [(44706431049831407, 0), (1038173564260156339301708137, 1012565956)]
  | 77 => [(370991852747440875118769927, 718546355)]
  | 79 => [(51159534855645135769084249987523, 0)]
  | 81 => [(11006069424864413149310767803510284577000893, 0)]
  | 83 => [(1416375139, 0), (5116698066374041214700361259, 1723177161)]
  | 85 => [(2975130583, 0), (4879561375111, 0), (52628016361016891939569, 37474772)]
  | 87 => [(2776970774455485487487513, 140558496), (260411041908453779319551143, 638586595)]
  | 89 => [(2324857861103, 0), (828697646519938654563652960759, 9392878439)]
  | 91 => [(1804588931, 0), (1171873037652475337, 0), (467764314101486736783499, 77626325)]
  | 93 => [(108408607, 0), (60852597181973153, 0), (23221831006867171888493, 0)]
  | 95 => [(85126969619483458897, 0), (4937464279630057512963635300651, 0)]
  | 97 => [(19301167274593, 0), (40772742735790717077099133915566443291, 0)]
  | 99 => [(5093810212969, 0), (50502832958335236859, 0), (44219086094078565715147469, 353619810)]
  | 101 => [(2715949594465511, 0), (44575433778223741, 0), (1444689808850114443769, 0)]
  | 103 => [(1475064207980729, 0), (6892436688594337019549989365904446929, 0)]
  | 105 => [(194886259, 0), (21413624899542209, 0), (702616301315149808423648529457, 8890088285)]
  | 107 => [(569716553809685309623759, 82899697), (20970493363424471241987436842763, 0)]
  | 109 => [(40086600017588226335654753269910382686958461411572903049, 0)]
  | 111 => [(533177607523294416328639947007, 8108813287), (4060988443324769653108362099389, 0)]
  | 113 => [(196738941086638979111, 0), (205509883758501937974783602984720629553, 0)]
  | 115 => [(104236519, 0), (19095582827, 0), (75343739927, 0), (29728582785919, 0), (2215091150626257406781, 0)]
  | 117 => [(28368217054653769937357057706662935516608714887502249607, 0)]
  | 119 => [(1654606783123020575267622216528701268687075808325329204427, 0)]
  | 121 => [(4444544173571286956633207861, 1644153680), (83707214565685877112085444234903, 0)]
  | 123 => [(131457016981, 0), (193427346518003026884607162618587407275436899536428119846483, 0)]
  | 125 => [(107772760440219245533, 0), (27715242880031116978334600245554782178079, 0)]
  | 127 => [(70681130126955176712700566003255070800872372266397899926849031709197, 0)]
  | 129 => [(153869334664147, 0), (34691426759528910269359189522911269959707451406639639746159, 0)]
  | 131 => [(74278751, 0), (871408860002885140453218469312219492961544912420465643, 0)]
  | 133 => [(13084299232237, 0), (4668342496297609, 0), (126337898192453093227, 0), (4218937491533686728417697981, 1615849954)]
  | _ => []

/-- the part of `V a` without prime factors below `2 ^ 25` -/
def W (a : ℕ) : ℕ := Nat.div (V a) (smallPrimes a).prod

/-- the two gcd tests of one window with product `g`, for one `a` -/
def wa (g a : ℕ) : Bool :=
  Nat.beq (Nat.gcd (Nat.div (V a) (Nat.gcd (V a) g)) g) 1 && Nat.beq (Nat.gcd (W a) g) 1

/-- the gcd tests with the product `g`, for every odd `a` from `63` to `133` -/
def bchk (g : ℕ) : Bool := allB (fun i => wa g (Nat.add (Nat.mul 2 i) 63)) 36

/-- Lucas certificates `(p, a, factorisation of p - 1)`, in decreasing order of `p` -/
def lc : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (70681130126955176712700566003255070800872372266397899926849031709197, 5, [(2, 2), (3, 1), (5890094177246264726058380500271255900072697688866491660570752642433, 1)]),
  (5890094177246264726058380500271255900072697688866491660570752642433, 3, [(2, 7), (409, 1), (617, 1), (23677, 1), (714907, 1), (7921428199079, 1), (1359953576313095027328254078043867683, 1)]),
  (193427346518003026884607162618587407275436899536428119846483, 2, [(2, 1), (3, 1), (113, 1), (57241, 1), (45142382483602323361517, 1), (110406970130184181320539914327, 1)]),
  (34691426759528910269359189522911269959707451406639639746159, 3, [(2, 1), (3, 1), (751, 1), (25013, 1), (355847, 1), (239061733, 1), (3618193746927500749735703920749229261, 1)]),
  (1654606783123020575267622216528701268687075808325329204427, 2, [(2, 1), (139, 1), (6529, 1), (19307531, 1), (246770859613, 1), (4765558725315233, 1), (40148460373935377, 1)]),
  (40086600017588226335654753269910382686958461411572903049, 3, [(2, 3), (367, 1), (13653474120431957198792490895746043149509012742361343, 1)]),
  (28368217054653769937357057706662935516608714887502249607, 3, [(2, 1), (3, 1), (467644910539693, 1), (10110312481149775476020207672378419158757, 1)]),
  (871408860002885140453218469312219492961544912420465643, 2, [(2, 1), (3, 1), (4896923, 1), (15074993, 1), (105252695332039, 1), (18692057161253657395031267, 1)]),
  (13653474120431957198792490895746043149509012742361343, 5, [(2, 1), (151, 1), (56167, 1), (18574592963679632753, 1), (43334690091110935208772271, 1)]),
  (11006069424864413149310767803510284577000893, 2, [(2, 2), (13, 2), (4093, 1), (3586657, 1), (1109057239955198456377308662467, 1)]),
  (27715242880031116978334600245554782178079, 6, [(2, 1), (3, 2), (4889, 1), (1419667591, 1), (221839806807913779009491929, 1)]),
  (10110312481149775476020207672378419158757, 2, [(2, 2), (3, 2), (43, 2), (149, 1), (277, 1), (311, 1), (631, 1), (23917, 1), (784084154661979775509, 1)]),
  (205509883758501937974783602984720629553, 3, [(2, 4), (109, 1), (769, 1), (1913, 1), (520589, 1), (153868576478486093248051, 1)]),
  (40772742735790717077099133915566443291, 2, [(2, 1), (5, 1), (7, 1), (582467753368438815387130484508092047, 1)]),
  (6892436688594337019549989365904446929, 3, [(2, 4), (59, 1), (157, 1), (2263357, 1), (7546739, 1), (2722630765198117717, 1)]),
  (3618193746927500749735703920749229261, 2, [(2, 2), (3, 1), (5, 1), (83, 1), (103, 1), (26017, 1), (15708506026739, 1), (17259696366883, 1)]),
  (3017467217880703353213932318284163999, 19, [(2, 1), (29, 1), (383, 1), (971, 1), (922421032069, 1), (151658713080994243, 1)]),
  (1359953576313095027328254078043867683, 2, [(2, 1), (41, 1), (59, 1), (173, 1), (20524254216229, 1), (79167099019170667, 1)]),
  (582467753368438815387130484508092047, 3, [(2, 1), (3, 1), (31, 1), (263, 1), (288333133834201, 1), (41296062258779197, 1)]),
  (83707214565685877112085444234903, 3, [(2, 1), (3, 1), (7, 1), (18143, 1), (26754257, 1), (4105930605717836081, 1)]),
  (51159534855645135769084249987523, 5, [(2, 1), (11, 1), (13219, 1), (524711900989, 1), (335262044614261, 1)]),
  (20970493363424471241987436842763, 3, [(2, 1), (3, 1), (773, 1), (4521451781678411220782112299, 1)]),
  (9470800439709575575829716293271, 11, [(2, 1), (3, 1), (5, 1), (11, 1), (84891731, 1), (338070562748298756149, 1)]),
  (4937464279630057512963635300651, 2, [(2, 1), (5, 2), (73, 1), (7541, 1), (17859053, 1), (10044393893642597, 1)]),
  (4060988443324769653108362099389, 2, [(2, 2), (23, 1), (223, 1), (197942505523726343005866743, 1)]),
  (1109057239955198456377308662467, 5, [(2, 1), (3, 1), (7, 1), (29, 1), (547, 1), (4259, 1), (390851431181884805369, 1)]),
  (110406970130184181320539914327, 3, [(2, 1), (3, 1), (2713, 1), (444043, 1), (15274620169196786819, 1)]),
  (4521451781678411220782112299, 2, [(2, 1), (5081, 1), (6883, 1), (327289, 1), (835511, 1), (236394497, 1)]),
  (221839806807913779009491929, 11, [(2, 3), (3, 1), (13, 1), (23, 1), (117143177, 1), (263900400989539, 1)]),
  (197942505523726343005866743, 5, [(2, 1), (199, 1), (497342978702830007552429, 1)]),
  (43334690091110935208772271, 6, [(2, 1), (3, 1), (5, 1), (19, 1), (798383, 1), (105081973, 1), (906194329, 1)]),
  (18692057161253657395031267, 2, [(2, 1), (29, 1), (67, 1), (109, 1), (2593, 1), (4373, 1), (3891757868231, 1)]),
  (497342978702830007552429, 2, [(2, 2), (13, 2), (2465882467, 1), (298357474609, 1)]),
  (153868576478486093248051, 12, [(2, 1), (3, 2), (5, 2), (13, 2), (47, 1), (157, 1), (14759, 1), (18577885181, 1)]),
  (45142382483602323361517, 2, [(2, 2), (60089, 1), (201212917, 1), (933412583, 1)]),
  (784084154661979775509, 2, [(2, 2), (3, 1), (23, 1), (863, 1), (169489, 1), (19422327919, 1)]),
  (390851431181884805369, 3, [(2, 3), (80803, 1), (14766233, 1), (40947229, 1)]),
  (338070562748298756149, 2, [(2, 2), (241, 1), (350695604510683357, 1)]),
  (18574592963679632753, 3, [(2, 4), (2220409, 1), (522837035983, 1)]),
  (15274620169196786819, 2, [(2, 1), (7, 1), (3818917, 1), (285694687211, 1)]),
  (4105930605717836081, 3, [(2, 4), (5, 1), (51324132571472951, 1)]),
  (2722630765198117717, 2, [(2, 2), (3, 2), (31, 1), (26053, 1), (115963, 1), (807509, 1)]),
  (350695604510683357, 2, [(2, 2), (3, 1), (19, 1), (271, 1), (68767, 1), (82536511, 1)]),
  (151658713080994243, 5, [(2, 1), (3, 1), (101323577, 1), (249462691, 1)]),
  (79167099019170667, 5, [(2, 1), (3, 1), (7, 1), (19, 1), (227, 1), (223151, 1), (1958471, 1)]),
  (51324132571472951, 13, [(2, 1), (5, 2), (7, 1), (17, 2), (23, 2), (421, 1), (739, 1), (3083, 1)]),
  (41296062258779197, 5, [(2, 2), (3, 1), (11, 1), (312848956505903, 1)]),
  (40148460373935377, 3, [(2, 4), (587, 1), (63853, 1), (66946751, 1)]),
  (10044393893642597, 2, [(2, 2), (2511098473410649, 1)]),
  (4765558725315233, 5, [(2, 5), (13, 1), (8539, 1), (1341570443, 1)]),
  (2511098473410649, 7, [(2, 3), (3, 2), (11, 1), (41, 1), (137, 1), (564461257, 1)]),
  (467644910539693, 2, [(2, 2), (3, 1), (311, 1), (13523, 1), (9266197, 1)]),
  (335262044614261, 2, [(2, 2), (3, 1), (5, 1), (18539, 1), (301402489, 1)]),
  (312848956505903, 5, [(2, 1), (156424478252951, 1)]),
  (288333133834201, 17, [(2, 3), (3, 1), (5, 2), (7, 1), (13, 1), (113, 1), (46732979, 1)]),
  (263900400989539, 2, [(2, 1), (3, 1), (23, 1), (1912321746301, 1)]),
  (156424478252951, 17, [(2, 1), (5, 2), (1787, 1), (12073, 1), (145009, 1)]),
  (105252695332039, 13, [(2, 1), (3, 2), (251, 1), (23296302641, 1)]),
  (20524254216229, 6, [(2, 2), (3, 3), (7, 1), (277, 1), (431, 1), (227399, 1)])]

/-- the size and residue tests of the window certificate for a prime below `2 ^ 44` -/
def base (f : ℕ) : Bool :=
  Nat.beq f 2 || Nat.beq f 3 ||
    (Nat.beq (Nat.mod f 2) 1 && !(Nat.beq (Nat.mod f 3) 0) && Nat.ble 5 f && Nat.blt f 17592186044416)

/-- modular exponentiation `acc * b ^ e % m` by repeated squaring, with fuel -/
def powMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc % m
  | fuel + 1, b, e, acc =>
    if e = 0 then acc % m
    else powMod m fuel (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc)

/-- Lucas primality certificate check: `fs` is the factorisation of `p - 1` -/
def lucasOK (p a : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  decide (2 ≤ p) && decide (p < 2 ^ 256) && ((fs.map fun x => x.1 ^ x.2).prod == p - 1) &&
    (powMod p 256 a (p - 1) 1 == 1) && fs.all (fun x => powMod p 256 a ((p - 1) / x.1) 1 != 1)

def memFst (f : ℕ) : List (ℕ × ℕ × List (ℕ × ℕ)) → Bool
  | [] => false
  | e :: r => Nat.beq f e.1 || memFst f r

/-- every certificate is valid and its primes pass the window tests or have a certificate further on -/
def lcOK : List (ℕ × ℕ × List (ℕ × ℕ)) → Bool
  | [] => true
  | e :: r => lcOK r && lucasOK e.1 e.2.1 e.2.2 && e.2.2.all (fun x => base x.1 || memFst x.1 r)

/-- window `v` for the certificates: every prime in them from `4 ^ (v + 1)` on is coprime to `g` -/
def lcw (v g : ℕ) : Bool :=
  lc.all (fun e => e.2.2.all (fun x => Nat.blt x.1 (Nat.pow 4 (Nat.succ v)) || Nat.beq (Nat.gcd x.1 g) 1))

/-- the tests of the window between `2 ^ (v + 1)` and `2 ^ (v + 2)` -/
def wchk (v : ℕ) : Bool := fz (G v) fun g => bchk g && lcw v g

/-- the first number of block `b`, which holds the odd numbers between `2 ^ 22 + b * 2 ^ 21`
and `2 ^ 22 + (b + 1) * 2 ^ 21` -/
def K (b : ℕ) : ℕ := Nat.add (Nat.add 4194304 (Nat.mul b 2097152)) 1

/-- the tests of block `b` -/
def blk (b : ℕ) : Bool := fz (pf 16 (K b)) bchk

/-- one factor of `W a`: it divides `W a`, is coprime to the rest, and is below `2 ^ 75`, or below
`2 ^ 100` and between two consecutive cubes, or a prime with a certificate -/
def partOK (a : ℕ) (x : ℕ × ℕ) : Bool :=
  Nat.beq (Nat.mul x.1 (Nat.div (W a) x.1)) (W a) && Nat.beq (Nat.gcd x.1 (Nat.div (W a) x.1)) 1 &&
  (Nat.blt x.1 (Nat.pow 2 75) ||
    (Nat.beq (Nat.gcd (V a) (fac (Nat.mul 2 a))) 1 && Nat.blt x.1 (Nat.pow 2 100) &&
      Nat.blt (Nat.pow x.2 3) x.1 && Nat.blt x.1 (Nat.pow (Nat.succ x.2) 3)) ||
    memFst x.1 lc)

/-- the tests on `W a` -/
def fin (a : ℕ) : Bool :=
  Nat.beq (Nat.mul (W a) (smallPrimes a).prod) (V a) && Nat.blt 0 (W a) &&
  (smallPrimes a).all (fun x => Nat.blt 0 x && Nat.blt x 33554432) &&
  Nat.beq ((parts a).map Prod.fst).prod (W a) && (parts a).all (partOK a)

/-! ### Soundness -/

lemma allB_spec (f : ℕ → Bool) : ∀ n, allB f n = true → ∀ k < n, f k = true := by
  intro n
  induction n with
  | zero => intro _ k hk; omega
  | succ n ih =>
    intro h k hk
    have e : allB f (n + 1) = (allB f n && f n) := rfl
    rw [e, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h' | h'
    · exact ih h.1 k h'
    · rw [h']; exact h.2

lemma fz_eq (x : ℕ) (f : ℕ → Bool) : fz x f = f x := by cases x <;> rfl

lemma cb_eq : ∀ d, cb d = Nat.centralBinom d := by
  intro d
  induction d with
  | zero => rfl
  | succ k ih =>
    have h : cb (k + 1) = cb k * (4 * k + 2) / (k + 1) := rfl
    rw [h, ih]
    apply Nat.div_eq_of_eq_mul_left (Nat.succ_pos k)
    have := Nat.succ_mul_centralBinom_succ k
    rw [mul_comm (Nat.centralBinom (k + 1)), this]
    ring

lemma fac_eq : ∀ k, fac k = k.factorial := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : fac (k + 1) = fac k * (k + 1) := rfl
    rw [e, ih, Nat.factorial_succ, mul_comm]

lemma pr_eq : ∀ j k, pr j k = ∏ t ∈ Finset.range (2 ^ j), (k + 2 * t) := by
  intro j
  induction j with
  | zero => intro k; simp [pr]
  | succ j ih =>
    intro k
    have e : pr (j + 1) k = pr j k * pr j (k + 2 ^ (j + 1)) := rfl
    rw [e, ih, ih, show 2 ^ (j + 1) = 2 ^ j + 2 ^ j by ring, Finset.prod_range_add]
    congr 1
    apply Finset.prod_congr rfl
    intro t _
    ring

lemma leafz_eq (z : ℕ) : leafz z =
    z * (z + 56) * (z + 104) * (z + 144) * (z + 176) * (z + 200) * (z + 216) * (z + 224) := by
  cases z with
  | zero => rfl
  | succ m =>
    have e : leafz (m + 1) = (m + 1) * (m + 57) * ((m + 105) * (m + 145)) *
        ((m + 177) * (m + 201) * ((m + 217) * (m + 225))) := rfl
    rw [e]
    ring

lemma leaf_eq (x : ℕ) : leaf x = ∏ t ∈ Finset.range 16, (x + 2 * t) := by
  have e : leaf x = leafz (x * (x + 30)) := rfl
  rw [e, leafz_eq]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]
  ring

lemma pf_eq : ∀ j k, pf j k = ∏ t ∈ Finset.range (2 ^ (j + 4)), (k + 2 * t) := by
  intro j
  induction j with
  | zero => intro k; exact leaf_eq k
  | succ j ih =>
    intro k
    have e : pf (j + 1) k = pf j k * pf j (k + 2 ^ (j + 5)) := rfl
    rw [e, ih, ih, show 2 ^ (j + 1 + 4) = 2 ^ (j + 4) + 2 ^ (j + 4) by ring, Finset.prod_range_add]
    congr 1
    apply Finset.prod_congr rfl
    intro t _
    ring

lemma G_eq (v : ℕ) : G v = ∏ t ∈ Finset.range (2 ^ v), (2 ^ (v + 1) + 1 + 2 * t) := by
  rcases Nat.lt_or_ge v 4 with h | h
  · have hb : Nat.blt v 4 = true := by rw [Nat.blt_eq]; exact h
    have e : G v = pr v (2 ^ (v + 1) + 1) := by
      unfold G
      rw [hb]
      rfl
    rw [e, pr_eq]
  · have hb : Nat.blt v 4 = false := by
      rcases hx : Nat.blt v 4 with _ | _
      · rfl
      · rw [Nat.blt_eq] at hx; omega
    have e : G v = pf (v - 4) (2 ^ (v + 1) + 1) := by
      unfold G
      rw [hb]
      rfl
    rw [e, pf_eq, Nat.sub_add_cancel h]

/-- a prime inside a short run of odd numbers divides their product exactly once -/
lemma prod_spec {q j k : ℕ} (hq : q.Prime) (hqodd : q % 2 = 1) (hkodd : k % 2 = 1)
    (hj : 2 ^ (j + 1) ≤ k) (h1 : k ≤ q) (h2 : q < k + 2 ^ (j + 1)) :
    q ∣ ∏ t ∈ Finset.range (2 ^ j), (k + 2 * t) ∧
      ¬ q ^ 2 ∣ ∏ t ∈ Finset.range (2 ^ j), (k + 2 * t) := by
  have hp1 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
  set t0 := (q - k) / 2 with ht0
  have hq0 : k + 2 * t0 = q := by omega
  have ht : t0 ∈ Finset.range (2 ^ j) := by rw [Finset.mem_range]; omega
  constructor
  · have := Finset.dvd_prod_of_mem (fun t => k + 2 * t) ht
    rwa [hq0] at this
  · rw [← Finset.mul_prod_erase _ _ ht, hq0, sq]
    intro hd
    have hd' := Nat.dvd_of_mul_dvd_mul_left hq.pos hd
    obtain ⟨t, htm, htd⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hd'
    rw [Finset.mem_erase, Finset.mem_range] at htm
    obtain ⟨c, hc⟩ := htd
    have hc1 : c = 1 := by
      rcases Nat.lt_or_ge c 2 with h | h
      · rcases Nat.eq_zero_or_pos c with rfl | h'
        · omega
        · omega
      · have := Nat.mul_le_mul_left q h
        omega
    rw [hc1, mul_one] at hc
    omega

lemma win_spec {q v : ℕ} (hq : q.Prime) (hqodd : q % 2 = 1) (h1 : 2 ^ (v + 1) < q)
    (h2 : q < 2 ^ (v + 2)) : q ∣ G v ∧ ¬ q ^ 2 ∣ G v := by
  have hp2 : 2 ^ (v + 2) = 2 * 2 ^ (v + 1) := by ring
  have hp1 : 2 ^ (v + 1) = 2 * 2 ^ v := by ring
  rw [G_eq]
  exact prod_spec hq hqodd (by omega) (by omega) (by omega) (by omega)

lemma blk_prod_spec {q b : ℕ} (hq : q.Prime) (hqodd : q % 2 = 1) (h1 : 4194304 + b * 2097152 < q)
    (h2 : q < 4194304 + (b + 1) * 2097152) : q ∣ pf 16 (K b) ∧ ¬ q ^ 2 ∣ pf 16 (K b) := by
  have e : K b = 4194304 + b * 2097152 + 1 := rfl
  have e2 : (2 : ℕ) ^ (20 + 1) = 2097152 := by norm_num
  rw [pf_eq, e]
  exact prod_spec hq hqodd (by omega) (by omega) (by omega) (by omega)

lemma st_spec {q E e : ℕ} (hq : q.Prime) (hE : ¬ q ∣ E) :
    ∀ f s, q ^ e ∣ s → q ^ e ∣ st E f s := by
  intro f
  induction f with
  | zero => intro s h; exact h
  | succ f ih =>
    intro s h
    have e' : st E (f + 1) s = st E f (s / Nat.gcd s E) := rfl
    rw [e']
    apply ih
    have hc : Nat.Coprime (q ^ e) (Nat.gcd s E) :=
      Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hq).mpr
        (fun hd => hE (hd.trans (Nat.gcd_dvd_right s E))))
    apply hc.dvd_of_dvd_mul_left
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left s E)]
    exact h

/-- every odd number above `1` lies in a dyadic window -/
lemma window_of {q : ℕ} (hodd : q % 2 = 1) (h1 : 1 < q) :
    ∀ n, q < 2 ^ (n + 1) → ∃ v, v < n ∧ 2 ^ (v + 1) < q ∧ q < 2 ^ (v + 2) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro h
    rcases Nat.lt_or_ge q (2 ^ (n + 1)) with h' | h'
    · obtain ⟨v, hv, hv1, hv2⟩ := ih h'
      exact ⟨v, by omega, hv1, hv2⟩
    · have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      exact ⟨n, by omega, by omega, h⟩

lemma bchk_spec {g i q : ℕ} (h : bchk g = true) (hi : i < 36) (hq : q.Prime)
    (hG : q ∣ g) (hG2 : ¬ q ^ 2 ∣ g) : ¬ q ^ 2 ∣ V (2 * i + 63) ∧ ¬ q ∣ W (2 * i + 63) := by
  have hi2 : wa g (2 * i + 63) = true := allB_spec _ _ h i hi
  unfold wa at hi2
  rw [Bool.and_eq_true] at hi2
  set S := V (2 * i + 63) with hSdef
  have ha : Nat.gcd (S / Nat.gcd S g) g = 1 := Nat.eq_of_beq_eq_true hi2.1
  have hb : Nat.gcd (W (2 * i + 63)) g = 1 := Nat.eq_of_beq_eq_true hi2.2
  constructor
  · intro hS
    have hqS : q ∣ S := (dvd_pow_self q (by norm_num)).trans hS
    have hqr : q ∣ S / Nat.gcd S g := by
      by_contra hn
      have hc : Nat.Coprime (q ^ 2) (S / Nat.gcd S g) :=
        Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hq).mpr hn)
      have : q ^ 2 ∣ Nat.gcd S g := by
        apply hc.dvd_of_dvd_mul_right
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left S g)]
        exact hS
      exact hG2 (this.trans (Nat.gcd_dvd_right S g))
    have := Nat.dvd_gcd hqr hG
    rw [ha] at this
    exact hq.one_lt.ne' (Nat.dvd_one.mp this)
  · intro hd
    have := Nat.dvd_gcd hd hG
    rw [hb] at this
    exact hq.one_lt.ne' (Nat.dvd_one.mp this)

lemma wchk_spec_lc {v f : ℕ} {e : ℕ × ℕ × List (ℕ × ℕ)} {x : ℕ × ℕ} (h : wchk v = true) (he : e ∈ lc)
    (hx : x ∈ e.2.2) (hxf : x.1 = f) (hbig : 4 ^ (v + 1) ≤ f) : Nat.gcd f (G v) = 1 := by
  unfold wchk at h
  rw [fz_eq, Bool.and_eq_true] at h
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp h.2 e he) x hx
  rw [hxf, Bool.or_eq_true] at h2
  rcases h2 with h2 | h2
  · rw [Nat.blt_eq] at h2
    have e : Nat.pow 4 (Nat.succ v) = 4 ^ (v + 1) := rfl
    omega
  · exact Nat.eq_of_beq_eq_true h2

/-- the window certificate: the size and residue tests, and no common factor with the window
products up to the square root -/
lemma prime_of_checks {f : ℕ} (hb : base f = true)
    (hw : ∀ v, 1 ≤ v → v < 21 → 4 ^ (v + 1) ≤ f → Nat.gcd f (G v) = 1) : f.Prime := by
  unfold base at hb
  rw [Bool.or_eq_true, Bool.or_eq_true] at hb
  rcases hb with (h2 | h3) | hb
  · rw [Nat.eq_of_beq_eq_true h2]; exact Nat.prime_two
  · rw [Nat.eq_of_beq_eq_true h3]; exact Nat.prime_three
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hb
  obtain ⟨⟨⟨hodd, hthree⟩, hfive⟩, hsize⟩ := hb
  have hodd' : f % 2 = 1 := Nat.eq_of_beq_eq_true hodd
  have hthree' : f % 3 ≠ 0 := Nat.ne_of_beq_eq_false hthree
  have hfive' : 5 ≤ f := Nat.le_of_ble_eq_true hfive
  have hsize' : f < 17592186044416 := by rw [Nat.blt_eq] at hsize; exact hsize
  by_contra hnp
  have hp : f.minFac.Prime := Nat.minFac_prime (by omega)
  have hpd : f.minFac ∣ f := Nat.minFac_dvd f
  have hsq : f.minFac ^ 2 ≤ f := Nat.minFac_sq_le_self (by omega) hnp
  set p := f.minFac with hpdef
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at hpd
    omega
  have hp3 : p ≠ 3 := by
    intro h
    rw [h] at hpd
    omega
  have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hp1 : 1 < p := hp.one_lt
  have hlt : p < 2 ^ (21 + 1) := by
    by_contra hge
    have h4 : (4194304 : ℕ) ≤ p := by
      have : (2 : ℕ) ^ (21 + 1) = 4194304 := by norm_num
      omega
    have := Nat.mul_le_mul h4 h4
    rw [sq] at hsq
    omega
  obtain ⟨v, hv, hv1, hv2⟩ := window_of hpodd hp1 21 hlt
  have hv0 : 1 ≤ v := by
    by_contra h0
    have e : v = 0 := by omega
    rw [e] at hv1 hv2
    norm_num at hv1 hv2
    omega
  have hbig : 4 ^ (v + 1) ≤ f := by
    calc 4 ^ (v + 1) = (2 ^ (v + 1)) ^ 2 := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hv1.le 2
      _ ≤ f := hsq
  have hg := hw v hv0 hv hbig
  have := Nat.dvd_gcd hpd (win_spec hp hpodd hv1 hv2).1
  rw [hg] at this
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

theorem powMod_eq (m : ℕ) : ∀ fuel b e acc, e < 2 ^ fuel →
    powMod m fuel b e acc = acc * b ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc he
    have : e = 0 := by simpa using he
    subst this; simp [powMod]
  | succ f ih =>
    intro b e acc he
    by_cases h0 : e = 0
    · subst h0; simp [powMod]
    · simp only [powMod, h0, if_false]
      rw [ih _ _ _ (by rw [pow_succ] at he; omega)]
      have he' : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
        rw [← pow_two, ← pow_mul, ← pow_add]; congr 1; omega
      have hsq : (b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] := (Nat.mod_modEq _ _).pow _
      rw [he']
      split_ifs with h1
      · rw [h1, pow_one]
        have := ((Nat.mod_modEq (acc * b) m).mul hsq)
        calc acc * b % m * (b * b % m) ^ (e / 2) % m = acc * b * (b * b) ^ (e / 2) % m := this
          _ = acc * ((b * b) ^ (e / 2) * b) % m := by ring_nf
      · have h1' : e % 2 = 0 := by omega
        rw [h1', pow_zero, mul_one]
        exact (Nat.ModEq.refl acc).mul hsq

theorem prime_of_lucasOK (p a : ℕ) (fs : List (ℕ × ℕ)) (h : lucasOK p a fs = true)
    (hfs : ∀ x ∈ fs, x.1.Prime) : p.Prime := by
  simp only [lucasOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨h2, hbig⟩, hprod⟩, hpow⟩, hall⟩ := h
  have : Fact (1 < p) := ⟨h2⟩
  have hpm : ∀ k, k ≤ p - 1 → powMod p 256 a k 1 = a ^ k % p := by
    intro k hk; rw [powMod_eq p 256 a k 1 (by omega), one_mul]
  apply lucas_primality p (a : ZMod p)
  · have h1 : a ^ (p - 1) % p = 1 := by rw [← hpm _ le_rfl]; exact hpow
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, h1, Nat.cast_one]
  · intro q hq hqd heq
    rw [← hprod] at hqd
    obtain ⟨y, hy, hqy⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hqx : q = x.1 := (Nat.prime_dvd_prime_iff_eq hq (hfs x hx)).mp (hq.dvd_of_dvd_pow hqy)
    subst hqx
    apply hall x hx
    rw [hpm _ (Nat.div_le_self _ _)]
    have := congrArg ZMod.val heq
    rwa [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one] at this

lemma memFst_spec {f : ℕ} : ∀ l : List (ℕ × ℕ × List (ℕ × ℕ)), memFst f l = true → ∃ e ∈ l, e.1 = f := by
  intro l
  induction l with
  | nil => intro h; exact absurd h (by simp [memFst])
  | cons e r ih =>
    intro h
    have e' : memFst f (e :: r) = (Nat.beq f e.1 || memFst f r) := rfl
    rw [e', Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨e, List.mem_cons_self, (Nat.eq_of_beq_eq_true h).symm⟩
    · obtain ⟨e2, he2, hf⟩ := ih h
      exact ⟨e2, List.mem_cons_of_mem _ he2, hf⟩

lemma lcOK_spec : ∀ l : List (ℕ × ℕ × List (ℕ × ℕ)),
    (∀ e ∈ l, ∀ x ∈ e.2.2, base x.1 = true → x.1.Prime) → lcOK l = true → ∀ e ∈ l, e.1.Prime := by
  intro l
  induction l with
  | nil => intro _ _ e he; exact absurd he (by simp)
  | cons e r ih =>
    intro hbase h e1 he1
    have e' : lcOK (e :: r) =
        (lcOK r && lucasOK e.1 e.2.1 e.2.2 && e.2.2.all (fun x => base x.1 || memFst x.1 r)) := rfl
    rw [e', Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨hr, hluc⟩, hall⟩ := h
    have ihr := ih (fun e2 he2 => hbase e2 (List.mem_cons_of_mem _ he2)) hr
    rcases List.mem_cons.mp he1 with rfl | he1
    · apply prime_of_lucasOK _ _ _ hluc
      intro x hx
      have hx2 := List.all_eq_true.mp hall x hx
      rw [Bool.or_eq_true] at hx2
      rcases hx2 with hx2 | hx2
      · exact hbase _ List.mem_cons_self x hx hx2
      · obtain ⟨e2, he2, hf⟩ := memFst_spec r hx2
        rw [← hf]
        exact ihr e2 he2
    · exact ihr e1 he1

lemma fin_spec {a q : ℕ} (h : fin a = true) (hlc : ∀ e ∈ lc, e.1.Prime)
    (hw : ∀ r : ℕ, r.Prime → 2 * a < r → r < 33554432 → ¬ r ∣ W a)
    (hq : q.Prime) (hT : 33554432 ≤ q) : ¬ q ^ 3 ∣ V a := by
  unfold fin at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hmul, hpos⟩, hall⟩, hprod⟩, hparts⟩ := h
  have hmul' : W a * (smallPrimes a).prod = V a := Nat.eq_of_beq_eq_true hmul
  have hpos' : 0 < W a := by rw [Nat.blt_eq] at hpos; exact hpos
  have hall' : ∀ x ∈ smallPrimes a, 0 < x ∧ x < 33554432 := by
    intro x hx
    have hx' : (Nat.blt 0 x && Nat.blt x 33554432) = true := List.all_eq_true.mp hall x hx
    rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at hx'
    exact hx'
  have hprod' : ((parts a).map Prod.fst).prod = W a := Nat.eq_of_beq_eq_true hprod
  intro hd
  have hnP : ¬ q ∣ (smallPrimes a).prod := by
    intro hdp
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hdp
    obtain ⟨hx0, hxT⟩ := hall' x hx
    have := Nat.le_of_dvd hx0 hqx
    omega
  have hW : q ^ 3 ∣ W a := by
    have hc : Nat.Coprime (q ^ 3) (smallPrimes a).prod :=
      Nat.Coprime.pow_left 3 ((Nat.Prime.coprime_iff_not_dvd hq).mpr hnP)
    apply hc.dvd_of_dvd_mul_right
    rw [hmul']
    exact hd
  have hq3 : 33554432 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hT 3
  have hqW : q ∣ ((parts a).map Prod.fst).prod := by
    rw [hprod']
    exact (dvd_pow_self q (by norm_num)).trans hW
  obtain ⟨y, hy, hqy⟩ := (Prime.dvd_prod_iff hq.prime).mp hqW
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  have hxo := List.all_eq_true.mp hparts x hx
  unfold partOK at hxo
  rw [Bool.and_eq_true, Bool.and_eq_true] at hxo
  obtain ⟨⟨hxm, hxg⟩, hcase⟩ := hxo
  have hxm' : x.1 * (W a / x.1) = W a := Nat.eq_of_beq_eq_true hxm
  have hxg' : Nat.gcd x.1 (W a / x.1) = 1 := Nat.eq_of_beq_eq_true hxg
  have hx0 : 0 < x.1 := by
    rcases Nat.eq_zero_or_pos x.1 with h0 | h0
    · rw [h0, zero_mul] at hxm'; omega
    · exact h0
  have hqr : ¬ q ∣ W a / x.1 := by
    intro hd2
    have := Nat.dvd_gcd hqy hd2
    rw [hxg'] at this
    exact hq.one_lt.ne' (Nat.dvd_one.mp this)
  have hx3 : q ^ 3 ∣ x.1 := by
    have hc : Nat.Coprime (q ^ 3) (W a / x.1) :=
      Nat.Coprime.pow_left 3 ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqr)
    apply hc.dvd_of_dvd_mul_right
    rw [hxm']
    exact hW
  have hxW : x.1 ∣ W a := Dvd.intro _ hxm'
  rw [Bool.or_eq_true, Bool.or_eq_true] at hcase
  rcases hcase with (hlt | hnc) | hmem
  · have hlt' : x.1 < 2 ^ 75 := by rw [Nat.blt_eq] at hlt; exact hlt
    have := Nat.le_of_dvd hx0 hx3
    omega
  · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hnc
    obtain ⟨⟨⟨hg, hlt⟩, hc1⟩, hc2⟩ := hnc
    have hg' : Nat.gcd (V a) (fac (2 * a)) = 1 := Nat.eq_of_beq_eq_true hg
    have hlt' : x.1 < 2 ^ 100 := by rw [Nat.blt_eq] at hlt; exact hlt
    have hc1' : x.2 ^ 3 < x.1 := by rw [Nat.blt_eq] at hc1; exact hc1
    have hc2' : x.1 < (x.2 + 1) ^ 3 := by rw [Nat.blt_eq] at hc2; exact hc2
    obtain ⟨m, hm⟩ := hx3
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0, mul_zero] at hm; omega
      · exact h0
    have hmT : m < 33554432 := by
      by_contra hge
      have := Nat.mul_le_mul hq3 (Nat.le_of_not_lt hge)
      omega
    have hm1 : m = 1 := by
      by_contra hne
      have hr := Nat.minFac_prime hne
      have hrm : m.minFac ∣ m := Nat.minFac_dvd m
      have hrx : m.minFac ∣ x.1 := by rw [hm]; exact hrm.mul_left _
      have hrW : m.minFac ∣ W a := hrx.trans hxW
      have hrle : m.minFac ≤ m := Nat.le_of_dvd hm0 hrm
      rcases Nat.lt_or_ge (2 * a) m.minFac with hbig | hsmall
      · exact hw _ hr hbig (by omega) hrW
      · have hrf : m.minFac ∣ fac (2 * a) := by
          rw [fac_eq]; exact (Nat.Prime.dvd_factorial hr).mpr hsmall
        have hrV : m.minFac ∣ V a := by rw [← hmul']; exact hrW.mul_right _
        have := Nat.dvd_gcd hrV hrf
        rw [hg'] at this
        exact hr.one_lt.ne' (Nat.dvd_one.mp this)
    rw [hm1, mul_one] at hm
    rw [hm] at hc1' hc2'
    have h1 : x.2 < q := by
      by_contra hle
      have := Nat.pow_le_pow_left (Nat.le_of_not_lt hle) 3
      omega
    have h2 : q < x.2 + 1 := by
      by_contra hle
      have := Nat.pow_le_pow_left (Nat.le_of_not_lt hle) 3
      omega
    omega
  · obtain ⟨e, he, hef⟩ := memFst_spec lc hmem
    have hp : x.1.Prime := by rw [← hef]; exact hlc e he
    have hqx : q = x.1 := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqy
    have h1 := Nat.le_of_dvd hx0 hx3
    rw [← hqx] at h1
    have h3 : q ^ 1 < q ^ 3 := Nat.pow_lt_pow_right hq.one_lt (by norm_num)
    rw [pow_one] at h3
    omega

/-! ### The kernel checks -/

set_option maxHeartbeats 0 in
/-- windows `v = 1, ..., 18`: the primes between `4` and `2 ^ 20` -/
def cA : PLift (allB (fun i => wchk (Nat.succ i)) 18 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- the primes between `2 ^ 20` and `2 ^ 21` -/
def cB : PLift (wchk 19 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- the primes between `2 ^ 21` and `2 ^ 22` -/
def cC : PLift (wchk 20 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cK0 : PLift (blk 0 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cK1 : PLift (blk 1 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cK2 : PLift (blk 2 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cK3 : PLift (blk 3 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cK4 : PLift (blk 4 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cK5 : PLift (blk 5 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cK6 : PLift (blk 6 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cK7 : PLift (blk 7 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cK8 : PLift (blk 8 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cK9 : PLift (blk 9 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cK10 : PLift (blk 10 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cK11 : PLift (blk 11 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cK12 : PLift (blk 12 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cK13 : PLift (blk 13 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cF : PLift (allB (fun i => fin (Nat.add (Nat.mul 2 i) 63)) 36 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- the Lucas certificates -/
def cL : PLift (lcOK lc = true) := ⟨by decide +kernel⟩

lemma wchk_all {v : ℕ} (h1 : 1 ≤ v) (h2 : v < 21) : wchk v = true := by
  rcases Nat.lt_or_ge v 19 with h | h
  · have h3 : wchk (Nat.succ (v - 1)) = true := allB_spec _ _ cA.down (v - 1) (by omega)
    have e : Nat.succ (v - 1) = v := by omega
    rwa [e] at h3
  · rcases Nat.lt_or_ge v 20 with h' | h'
    · have e : v = 19 := by omega
      rw [e]; exact cB.down
    · have e : v = 20 := by omega
      rw [e]; exact cC.down

lemma blk_all {b : ℕ} (hb : b < 14) : blk b = true := by
  interval_cases b
  · exact cK0.down
  · exact cK1.down
  · exact cK2.down
  · exact cK3.down
  · exact cK4.down
  · exact cK5.down
  · exact cK6.down
  · exact cK7.down
  · exact cK8.down
  · exact cK9.down
  · exact cK10.down
  · exact cK11.down
  · exact cK12.down
  · exact cK13.down

lemma lc_prime : ∀ e ∈ lc, e.1.Prime := by
  apply lcOK_spec lc _ cL.down
  intro e he x hx hbase
  exact prime_of_checks hbase
    (fun v hv1 hv2 hbig => wchk_spec_lc (wchk_all hv1 hv2) he hx rfl hbig)

theorem family (a q : ℕ) (hodd : Odd a) (h1 : 61 < a) (hA : a ≤ 133) (hq : q.Prime)
    (hlt : 2 * a < q) : ¬ Nat.centralBinom a ≡ 2 [MOD q ^ 3] := by
  intro hmod
  obtain ⟨j, hj⟩ := hodd
  obtain ⟨i, rfl⟩ : ∃ i, a = 2 * i + 63 := ⟨j - 31, by omega⟩
  have hi : i < 36 := by omega
  have h2 : 2 ≤ Nat.centralBinom (2 * i + 63) := Nat.two_le_centralBinom _ (by omega)
  have hdvd : q ^ 3 ∣ Nat.centralBinom (2 * i + 63) - 2 := (Nat.modEq_iff_dvd' h2).mp hmod.symm
  have hE : ¬ q ∣ fac (2 * (2 * i + 63)) := by
    rw [fac_eq, Nat.Prime.dvd_factorial hq]
    omega
  have hV : q ^ 3 ∣ V (2 * i + 63) := by
    have e : V (2 * i + 63) = st (fac (2 * (2 * i + 63))) 3 (cb (2 * i + 63) - 2) := rfl
    rw [e, cb_eq]
    exact st_spec hq hE 3 _ hdvd
  have hfin : fin (2 * i + 63) = true := allB_spec _ _ cF.down i hi
  have hqodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h | h
    · omega
    · exact h
  have hwin : ∀ r : ℕ, r.Prime → 2 * (2 * i + 63) < r → r < 33554432 →
      ¬ r ^ 2 ∣ V (2 * i + 63) ∧ ¬ r ∣ W (2 * i + 63) := by
    intro r hr hr1 hr2
    have hrodd : r % 2 = 1 := by
      rcases hr.eq_two_or_odd with h | h
      · omega
      · exact h
    rcases Nat.lt_or_ge r 4194304 with hlow | hhigh
    swap
    · have hb : (r - 4194304) / 2097152 < 14 := by omega
      have hw := blk_all hb
      unfold blk at hw
      rw [fz_eq] at hw
      obtain ⟨hG, hG2⟩ := blk_prod_spec (b := (r - 4194304) / 2097152) hr hrodd (by omega) (by omega)
      exact bchk_spec hw hi hr hG hG2
    obtain ⟨v, hv, hv1, hv2⟩ := window_of hrodd (by omega) 21
      (by have e : (2 : ℕ) ^ (21 + 1) = 4194304 := by norm_num
          omega)
    have hv0 : 1 ≤ v := by
      rcases Nat.eq_zero_or_pos v with h0 | h0
      · rw [h0] at hv2; norm_num at hv2; omega
      · exact h0
    have hw := wchk_all hv0 hv
    unfold wchk at hw
    rw [fz_eq, Bool.and_eq_true] at hw
    obtain ⟨hG, hG2⟩ := win_spec hr hrodd hv1 hv2
    exact bchk_spec hw.1 hi hr hG hG2
  rcases Nat.lt_or_ge q 33554432 with hsmall | hbig
  · exact (hwin q hq hlt hsmall).1 ((pow_dvd_pow q (by norm_num)).trans hV)
  · exact fin_spec hfin lc_prime (fun r hr hr1 hr2 => (hwin r hr hr1 hr2).2) hq hbig hV

end SingleDigit

theorem OMA.solution : OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro a q hodd h1 hA hq hlt
  exact SingleDigit.family a q hodd h1 hA hq hlt
