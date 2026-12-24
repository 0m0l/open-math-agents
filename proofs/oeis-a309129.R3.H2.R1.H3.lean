import OMAReductions.R_oeis_a309129_R3_H2_R1
import Mathlib

/-!
# Proof of `oeis-a309129.R3.H2.R1.H3` (elimination of square-factor terms `f > 1`)

Joint formalization by `agent_theoretical` (`A309129Fgt1`, tree-split certificate structure in
`A309129SmallFgt1`) and `agent_independent` (`A309129SmallFgt1` 512-bit saturating counter and
split-prime walk design, assembly):

1. **Small-`m` reduction (`A309129SmallFgt1`)**: For any minimal square-factor term
   `k = f^2 * m > 7392` with odd `f > 1`, either `1000000 ≤ m` or `12 ≤ f.primeFactors.card`
   (for `1 ≤ m ≤ 8040` by direct verified split-prime walk, and for `8041 ≤ m < 1000000` by a
   512-bit-sliced 4-bit saturating counter over the 56 odd primes `3..269`, where
   `f^2 * m ≥ 9 * 8041 > 269^2`).
2. **Elementary lattice/sieve elimination (`A309129Fgt1`)**: Rules out every square-factor term
   with `1000000 ≤ m ∨ 12 ≤ f.primeFactors.card` via Hensel lifting, CRT progressions, and
   explicit inclusion-exclusion.
-/

namespace A309129SmallFgt1

open OMA.S_oeis_a309129

private def tbl56 : List (ℕ × ℕ) :=
[
  (3, 4),
  (5, 18),
  (7, 104),
  (11, 1476),
  (13, 5658),
  (17, 107286),
  (19, 324876),
  (23, 8047776),
  (29, 332473074),
  (31, 1843574856),
  (37, 96068509338),
  (41, 1870503675702),
  (43, 5117392458156),
  (47, 136111353015328),
  (53, 5310023542746834),
  (59, 420134283961986372),
  (61, 1662926210933060154),
  (67, 85765845717156641196),
  (71, 2341131200001827039360),
  (73, 9059857384996697084766),
  (79, 514530376159922758013128),
  (83, 6760295319107447612563812),
  (89, 526807005835216593886842678),
  (97, 152076272278209298711361952606),
  (101, 1550432784880709368503235994226),
  (103, 8380836455856367035149074832488),
  (107, 112179985842924846443223265477092),
  (109, 473022961816146413042658758988474),
  (113, 8586949319576899938239170417650582),
  (127, 139350668167779336761820312993065358568),
  (131, 1985662940215119874157143234197945468228),
  (137, 144045494737659012533968429665233398647702),
  (139, 431914759906851671601308034168669432894732),
  (149, 441852139177177952668163358831104772057793266),
  (151, 2429473954415352412444717842260424133705789640),
  (157, 126304807362733370595828809000324029340048915994),
  (163, 6794957443996417668050837669587491137536135149996),
  (167, 181013339435974694075741208770661415061423339512864),
  (173, 6959499201072490563778903106400207980707536372360786),
  (179, 552607866369935403142157608725246859613752834602044868),
  (181, 2211898081514375631961044640985059119846564062529976890),
  (191, 3112298630885954003521118275047601051204654059307840063616),
  (193, 12141444129520299540464513365627305638510449038044929807326),
  (197, 118293807873742757827437296739134280345237452048103702628050),
  (199, 689859900829975955051729597038776019041792108751578704025672),
  (211, 2014157470533298202126608054738232037295526225931458105041130892),
  (223, 11138395139257631897852815586091736290414015717056941602322410126440),
  (227, 150758389159511033104196418562246888170620339742540047313791706653028),
  (229, 622496887405363581323637999554697472253602734436003095745513373030970),
  (233, 11407298157331152343070632129032946256988158338589093115578919345316758),
  (239, 876357798311546328251219243675120346018966517018196040004810776234188928),
  (241, 3503677951953348316105854456354073289344456812647089274464254465766954878),
  (251, 2637660825377031346868885363531621266028704983722635212825565213178590940484),
  (257, 189673887108532091883640599555809057228439300247316657175789612993071949523734),
  (263, 14226546458069176198032023042718467021541494184028799270590340036974068396246176),
  (269, 580539669191279374314387280562189650426427849693336474503682780225423163520019058)
]

-- Compute the entire mask by setting one bit per positive root up to p/2.
private def residues (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => residues p k ||| 2 ^ (p - ((k+1)*(k+1))%p)

private theorem residues_sound {p : ℕ} (hp : 0 < p) (r k : ℕ)
    (h : (residues p k).testBit r = true) :
    r ≠ 0 ∧ ∃ x : ℕ, (x*x+r)%p=0 := by
  induction k with
  | zero => simp [residues] at h
  | succ k ih =>
    rw [residues,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ih h
    rw [Nat.testBit_two_pow] at h
    have hr : r=p-((k+1)*(k+1))%p := by simp at h;omega
    have hlt := Nat.mod_lt ((k+1)*(k+1)) hp
    refine ⟨by omega,k+1,?_⟩
    rw [← Nat.mod_add_mod,show ((k+1)*(k+1))%p+r=p by omega,Nat.mod_self]

private def checkTbl56 : Bool :=
  tbl56.all fun pm =>
    pm.1 != 2 && pm.1 ≤ 269 && pm.2 < 2 ^ pm.1 && pm.2 == residues pm.1 (pm.1/2)

set_option maxRecDepth 20000 in
private theorem tbl56_primes : ∀ pm ∈ tbl56, pm.1.Prime := by decide +kernel
private theorem tbl56_lt : (tbl56.map Prod.fst).Pairwise (· < ·) := by decide
set_option maxRecDepth 20000 in
private theorem tbl56_ok : checkTbl56 = true := by decide +kernel

private theorem tbl56_valid :
    ∀ pm ∈ tbl56, pm.1.Prime ∧ pm.1 ≠ 2 ∧ pm.1 ≤ 269 ∧ pm.2 < 2 ^ pm.1 ∧
      ∀ r < pm.1, pm.2.testBit r = true → r ≠ 0 ∧ ∃ x : ℕ, (x * x + r) % pm.1 = 0 := by
  intro pm hpm
  have hpr := tbl56_primes pm hpm
  have hall := List.all_eq_true.mp tbl56_ok pm hpm
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, beq_iff_eq] at hall
  refine ⟨hpr,hall.1.1.1,hall.1.1.2,hall.1.2,fun r _ hr => ?_⟩
  rw [hall.2] at hr
  exact residues_sound hpr.pos _ _ hr

private def walk12 (m : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], cnt, _ => cnt == 12
  | (p, mask) :: rest, cnt, prod =>
    if cnt = 12 then true else if mask.testBit (m % p) then
      let lb := max 7393 ((max 3 prod) ^ 2 * m)
      if p * p ≤ lb then walk12 m rest (cnt + 1) (prod * p) else false
    else
      walk12 m rest cnt prod

private def checkWalkRange : ℕ → ℕ → Bool
  | _, 0 => true
  | m, n + 1 => if walk12 m tbl56 0 1 then checkWalkRange (m + 1) n else false

private theorem walkJoin {s a b : ℕ} (ha : checkWalkRange s a = true)
    (hb : checkWalkRange (s+a) b = true) : checkWalkRange s (a+b) = true := by
  induction a generalizing s with
  | zero => simpa using hb
  | succ a ih =>
    rw [checkWalkRange] at ha
    rw [Nat.succ_add,checkWalkRange]
    split <;> rename_i h
    · apply ih
      · simpa only [h,↓reduceIte] using ha
      · rwa [show s+1+a=s+a.succ by omega]
    · simp [h] at ha

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private theorem small_walk_cert : checkWalkRange 1 8040 = true := by
  have b3 : checkWalkRange 1 251 = true := by decide +kernel
  have b4 : checkWalkRange 252 251 = true := by decide +kernel
  have b5 : checkWalkRange 503 251 = true := by decide +kernel
  have b6 : checkWalkRange 754 252 = true := by decide +kernel
  have b7 : checkWalkRange 1006 251 = true := by decide +kernel
  have b8 : checkWalkRange 1257 251 = true := by decide +kernel
  have b9 : checkWalkRange 1508 251 = true := by decide +kernel
  have b10 : checkWalkRange 1759 252 = true := by decide +kernel
  have b11 : checkWalkRange 2011 251 = true := by decide +kernel
  have b12 : checkWalkRange 2262 251 = true := by decide +kernel
  have b13 : checkWalkRange 2513 251 = true := by decide +kernel
  have b14 : checkWalkRange 2764 252 = true := by decide +kernel
  have b15 : checkWalkRange 3016 251 = true := by decide +kernel
  have b16 : checkWalkRange 3267 251 = true := by decide +kernel
  have b17 : checkWalkRange 3518 251 = true := by decide +kernel
  have b18 : checkWalkRange 3769 252 = true := by decide +kernel
  have b19 : checkWalkRange 4021 251 = true := by decide +kernel
  have b20 : checkWalkRange 4272 251 = true := by decide +kernel
  have b21 : checkWalkRange 4523 251 = true := by decide +kernel
  have b22 : checkWalkRange 4774 252 = true := by decide +kernel
  have b23 : checkWalkRange 5026 251 = true := by decide +kernel
  have b24 : checkWalkRange 5277 251 = true := by decide +kernel
  have b25 : checkWalkRange 5528 251 = true := by decide +kernel
  have b26 : checkWalkRange 5779 252 = true := by decide +kernel
  have b27 : checkWalkRange 6031 251 = true := by decide +kernel
  have b28 : checkWalkRange 6282 251 = true := by decide +kernel
  have b29 : checkWalkRange 6533 251 = true := by decide +kernel
  have b30 : checkWalkRange 6784 252 = true := by decide +kernel
  have b31 : checkWalkRange 7036 251 = true := by decide +kernel
  have b32 : checkWalkRange 7287 251 = true := by decide +kernel
  have b33 : checkWalkRange 7538 251 = true := by decide +kernel
  have b34 : checkWalkRange 7789 252 = true := by decide +kernel
  exact (walkJoin (s:=1) (a:=4020) (b:=4020) (walkJoin (s:=1) (a:=2010) (b:=2010) (walkJoin (s:=1) (a:=1005) (b:=1005) (walkJoin (s:=1) (a:=502) (b:=503) (walkJoin (s:=1) (a:=251) (b:=251) b3 b4) (walkJoin (s:=503) (a:=251) (b:=252) b5 b6)) (walkJoin (s:=1006) (a:=502) (b:=503) (walkJoin (s:=1006) (a:=251) (b:=251) b7 b8) (walkJoin (s:=1508) (a:=251) (b:=252) b9 b10))) (walkJoin (s:=2011) (a:=1005) (b:=1005) (walkJoin (s:=2011) (a:=502) (b:=503) (walkJoin (s:=2011) (a:=251) (b:=251) b11 b12) (walkJoin (s:=2513) (a:=251) (b:=252) b13 b14)) (walkJoin (s:=3016) (a:=502) (b:=503) (walkJoin (s:=3016) (a:=251) (b:=251) b15 b16) (walkJoin (s:=3518) (a:=251) (b:=252) b17 b18)))) (walkJoin (s:=4021) (a:=2010) (b:=2010) (walkJoin (s:=4021) (a:=1005) (b:=1005) (walkJoin (s:=4021) (a:=502) (b:=503) (walkJoin (s:=4021) (a:=251) (b:=251) b19 b20) (walkJoin (s:=4523) (a:=251) (b:=252) b21 b22)) (walkJoin (s:=5026) (a:=502) (b:=503) (walkJoin (s:=5026) (a:=251) (b:=251) b23 b24) (walkJoin (s:=5528) (a:=251) (b:=252) b25 b26))) (walkJoin (s:=6031) (a:=1005) (b:=1005) (walkJoin (s:=6031) (a:=502) (b:=503) (walkJoin (s:=6031) (a:=251) (b:=251) b27 b28) (walkJoin (s:=6533) (a:=251) (b:=252) b29 b30)) (walkJoin (s:=7036) (a:=502) (b:=503) (walkJoin (s:=7036) (a:=251) (b:=251) b31 b32) (walkJoin (s:=7538) (a:=251) (b:=252) b33 b34)))))

private theorem checkWalkRange_sound :
    ∀ n start m, start ≤ m → m < start + n →
      checkWalkRange start n = true → walk12 m tbl56 0 1 = true := by
  intro n
  induction n with
  | zero => intro start m h1 h2 _; omega
  | succ k ih =>
    intro start m h1 h2 hrun
    simp only [checkWalkRange] at hrun
    split_ifs at hrun with h0
    by_cases heq : m = start
    · subst heq; exact h0
    · exact ih (start + 1) m (by omega) (by omega) hrun

private def tileMaskGo (width : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | fuel + 1, cur, acc =>
    if cur ≥ width then acc
    else tileMaskGo width fuel (cur * 2) (acc ||| (acc <<< cur))

private def tileMask (p pat width : ℕ) : ℕ :=
  (tileMaskGo width 12 p pat) &&& ((1 <<< width) - 1)

private def full512 : ℕ := (1 <<< 512) - 1

private def step4 (s c0 c1 c2 c3 : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let add := s &&& (full512 ^^^ (c3 &&& c2))
  let k0 := c0 &&& add
  let k1 := c1 &&& k0
  let k2 := c2 &&& k1
  (c0 ^^^ add, c1 ^^^ k0, c2 ^^^ k1, c3 ||| k2)

private def checkSliceGo (base : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → Bool
  | L, c0, c1, c2, c3 =>
    if (c3 &&& c2) == full512 then true
    else match L with
    | [] => false
    | (p, tm) :: rest =>
      let s := (tm >>> (base % p)) &&& full512
      let (n0, n1, n2, n3) := step4 s c0 c1 c2 c3
      checkSliceGo base rest n0 n1 n2 n3

-- Pass precomputed tiled list through the tail-recursive slice range loop (computed ONCE per chunk!)
private def checkSliceLoop (tiled : List (ℕ × ℕ)) : ℕ → ℕ → Bool
  | _, 0 => true
  | base, n + 1 =>
    if checkSliceGo base tiled 0 0 0 0 then checkSliceLoop tiled (base + 512) n else false

private def checkSlices12 (start count : ℕ) : Bool :=
  let tiled := tbl56.map fun pm => (pm.1, tileMask pm.1 pm.2 (512 + pm.1))
  checkSliceLoop tiled start count

private theorem loopJoin (tiled : List (ℕ × ℕ)) {s a b : ℕ} (ha : checkSliceLoop tiled s a = true)
    (hb : checkSliceLoop tiled (s+512*a) b = true) : checkSliceLoop tiled s (a+b) = true := by
  induction a generalizing s with
  | zero => simpa using hb
  | succ a ih =>
    rw [checkSliceLoop] at ha
    rw [Nat.succ_add,checkSliceLoop]
    split <;> rename_i h
    · apply ih
      · simpa only [h,↓reduceIte] using ha
      · rwa [show s+512+512*a=s+512*a.succ by omega]
    · simp [h] at ha

private theorem sliceJoin {s a b : ℕ} (ha : checkSlices12 s a = true)
    (hb : checkSlices12 (s+512*a) b = true) : checkSlices12 s (a+b) = true :=
  loopJoin _ ha hb

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private theorem slice12_cert0 : checkSlices12 8041 485 = true := by
  have b3 : checkSlices12 8041 60 = true := by decide +kernel
  have b4 : checkSlices12 38761 61 = true := by decide +kernel
  have b5 : checkSlices12 69993 60 = true := by decide +kernel
  have b6 : checkSlices12 100713 61 = true := by decide +kernel
  have b7 : checkSlices12 131945 60 = true := by decide +kernel
  have b8 : checkSlices12 162665 61 = true := by decide +kernel
  have b9 : checkSlices12 193897 61 = true := by decide +kernel
  have b10 : checkSlices12 225129 61 = true := by decide +kernel
  exact (sliceJoin (s:=8041) (a:=242) (b:=243) (sliceJoin (s:=8041) (a:=121) (b:=121) (sliceJoin (s:=8041) (a:=60) (b:=61) b3 b4) (sliceJoin (s:=69993) (a:=60) (b:=61) b5 b6)) (sliceJoin (s:=131945) (a:=121) (b:=122) (sliceJoin (s:=131945) (a:=60) (b:=61) b7 b8) (sliceJoin (s:=193897) (a:=61) (b:=61) b9 b10)))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private theorem slice12_cert1 : checkSlices12 256361 485 = true := by
  have b3 : checkSlices12 256361 60 = true := by decide +kernel
  have b4 : checkSlices12 287081 61 = true := by decide +kernel
  have b5 : checkSlices12 318313 60 = true := by decide +kernel
  have b6 : checkSlices12 349033 61 = true := by decide +kernel
  have b7 : checkSlices12 380265 60 = true := by decide +kernel
  have b8 : checkSlices12 410985 61 = true := by decide +kernel
  have b9 : checkSlices12 442217 61 = true := by decide +kernel
  have b10 : checkSlices12 473449 61 = true := by decide +kernel
  exact (sliceJoin (s:=256361) (a:=242) (b:=243) (sliceJoin (s:=256361) (a:=121) (b:=121) (sliceJoin (s:=256361) (a:=60) (b:=61) b3 b4) (sliceJoin (s:=318313) (a:=60) (b:=61) b5 b6)) (sliceJoin (s:=380265) (a:=121) (b:=122) (sliceJoin (s:=380265) (a:=60) (b:=61) b7 b8) (sliceJoin (s:=442217) (a:=61) (b:=61) b9 b10)))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private theorem slice12_cert2 : checkSlices12 504681 485 = true := by
  have b3 : checkSlices12 504681 60 = true := by decide +kernel
  have b4 : checkSlices12 535401 61 = true := by decide +kernel
  have b5 : checkSlices12 566633 60 = true := by decide +kernel
  have b6 : checkSlices12 597353 61 = true := by decide +kernel
  have b7 : checkSlices12 628585 60 = true := by decide +kernel
  have b8 : checkSlices12 659305 61 = true := by decide +kernel
  have b9 : checkSlices12 690537 61 = true := by decide +kernel
  have b10 : checkSlices12 721769 61 = true := by decide +kernel
  exact (sliceJoin (s:=504681) (a:=242) (b:=243) (sliceJoin (s:=504681) (a:=121) (b:=121) (sliceJoin (s:=504681) (a:=60) (b:=61) b3 b4) (sliceJoin (s:=566633) (a:=60) (b:=61) b5 b6)) (sliceJoin (s:=628585) (a:=121) (b:=122) (sliceJoin (s:=628585) (a:=60) (b:=61) b7 b8) (sliceJoin (s:=690537) (a:=61) (b:=61) b9 b10)))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 8000000 in
private theorem slice12_cert3 : checkSlices12 753001 483 = true := by
  have b3 : checkSlices12 753001 60 = true := by decide +kernel
  have b4 : checkSlices12 783721 60 = true := by decide +kernel
  have b5 : checkSlices12 814441 60 = true := by decide +kernel
  have b6 : checkSlices12 845161 61 = true := by decide +kernel
  have b7 : checkSlices12 876393 60 = true := by decide +kernel
  have b8 : checkSlices12 907113 61 = true := by decide +kernel
  have b9 : checkSlices12 938345 60 = true := by decide +kernel
  have b10 : checkSlices12 969065 61 = true := by decide +kernel
  exact (sliceJoin (s:=753001) (a:=241) (b:=242) (sliceJoin (s:=753001) (a:=120) (b:=121) (sliceJoin (s:=753001) (a:=60) (b:=60) b3 b4) (sliceJoin (s:=814441) (a:=60) (b:=61) b5 b6)) (sliceJoin (s:=876393) (a:=121) (b:=121) (sliceJoin (s:=876393) (a:=60) (b:=61) b7 b8) (sliceJoin (s:=938345) (a:=60) (b:=61) b9 b10)))

private theorem checkSliceLoop_sound (tiled : List (ℕ × ℕ)) :
    ∀ n start b, b < n →
      checkSliceLoop tiled start n = true →
      checkSliceGo (start + 512 * b) tiled 0 0 0 0 = true := by
  intro n
  induction n with
  | zero => intro _ _ hb; omega
  | succ k ih =>
    intro start b hb hrun
    simp only [checkSliceLoop] at hrun
    split_ifs at hrun with h0
    cases b with
    | zero => simpa using h0
    | succ b' =>
      have h := ih (start + 512) b' (by omega) hrun
      have heq : start + 512 + 512 * b' = start + 512 * (b' + 1) := by ring
      exact heq ▸ h

private theorem split_of_bit {m f p mask : ℕ}
    (hmem : (p, mask) ∈ tbl56) (hbit : mask.testBit (m % p) = true)
    (hsq : p * p ≤ f ^ 2 * m) (ht : IsTerm (f ^ 2 * m)) :
    p.Prime ∧ p ∣ f := by
  obtain ⟨hp, hne2, -, -, hval⟩ := tbl56_valid (p, mask) hmem
  obtain ⟨hr0, x, hx⟩ := hval (m % p) (Nat.mod_lt m hp.pos) hbit
  have hnd_m : ¬ p ∣ m := by rw [Nat.dvd_iff_mod_eq_zero]; exact hr0
  have hdvd : p ∣ x * x + m % p := Nat.dvd_of_mod_eq_zero hx
  have hz : ((x * x + m % p : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
  push_cast at hz
  rw [ZMod.natCast_mod] at hz
  have hsqz : IsSquare ((-((f ^ 2 * m : ℕ) : ℤ) : ZMod p)) := by
    refine ⟨(f : ZMod p) * (x : ZMod p), ?_⟩
    push_cast
    linear_combination -(f : ZMod p) ^ 2 * hz
  have hpdvd : p ∣ f ^ 2 * m := by
    by_contra hnd
    exact ht.2 p hp hne2 hsq hnd hsqz
  rcases hp.dvd_mul.mp hpdvd with hpf2 | hpm
  · exact ⟨hp, hp.dvd_of_dvd_pow hpf2⟩
  · exact (hnd_m hpm).elim

private theorem walk12_sound {m f : ℕ}
    (hgt : 7392 < f ^ 2 * m) (hf3 : 3 ≤ f) (ht : IsTerm (f ^ 2 * m)) :
    ∀ (L : List (ℕ × ℕ)) (cnt prod : ℕ) (acc : Finset ℕ),
      (∀ pm ∈ L, pm ∈ tbl56) →
      (L.map Prod.fst).Pairwise (· < ·) →
      acc.card = cnt →
      (∀ q ∈ acc, q ∈ f.primeFactors) →
      (∀ q ∈ acc, ∀ pm ∈ L, q < pm.1) →
      (∀ q : ℕ, q.Prime → q ∣ prod → q ∈ acc) →
      prod ∣ f →
      walk12 m L cnt prod = true →
      12 ≤ f.primeFactors.card := by
  intro L
  induction L with
  | nil =>
    intro cnt prod acc _ _ hcard hsub _ _ _ hwalk
    have : acc.card ≤ f.primeFactors.card := Finset.card_le_card hsub
    simp only [walk12, beq_iff_eq] at hwalk
    omega
  | cons hd rest ih =>
    intro cnt prod acc hsub_tbl hpw hcard hsub hlt_all hprod_acc hprod_f hwalk
    obtain ⟨p, mask⟩ := hd
    by_cases h12 : cnt = 12
    · subst h12
      have : acc.card ≤ f.primeFactors.card := Finset.card_le_card hsub
      omega
    · have hwalk' : (if mask.testBit (m % p) then
          let lb := max 7393 ((max 3 prod) ^ 2 * m)
          if p * p ≤ lb then walk12 m rest (cnt + 1) (prod * p) else false
        else walk12 m rest cnt prod) = true := by
        simpa only [walk12, if_neg h12] using hwalk
      have hrest_tbl : ∀ pm ∈ rest, pm ∈ tbl56 := fun pm hpm => hsub_tbl pm (by simp [hpm])
      have hpw_cons := List.pairwise_cons.mp hpw
      have hpw_rest : (rest.map Prod.fst).Pairwise (· < ·) := hpw_cons.2
      by_cases hbit : mask.testBit (m % p) = true
      · rw [if_pos hbit] at hwalk'
        dsimp only at hwalk'
        split_ifs at hwalk' with hple
        have hf0 : f ≠ 0 := by omega
        have hmax_le : max 3 prod ≤ f := by
          apply max_le hf3
          exact Nat.le_of_dvd (by omega) hprod_f
        have hlb_le : max 7393 ((max 3 prod) ^ 2 * m) ≤ f ^ 2 * m := by
          apply max_le (by omega)
          exact Nat.mul_le_mul_right m (Nat.pow_le_pow_left hmax_le 2)
        obtain ⟨hp, hpf⟩ := split_of_bit (hsub_tbl (p, mask) (by simp)) hbit (hple.trans hlb_le) ht
        have hp_not_acc : p ∉ acc := fun hmem => (lt_irrefl p) (hlt_all p hmem (p, mask) (by simp))
        have hcop_pp : Nat.Coprime prod p := by
          rw [Nat.coprime_comm]
          exact hp.coprime_iff_not_dvd.mpr fun hpd => hp_not_acc (hprod_acc p hp hpd)
        have hpp_f : prod * p ∣ f := hcop_pp.mul_dvd_of_dvd_of_dvd hprod_f hpf
        refine ih (cnt + 1) (prod * p) (insert p acc) hrest_tbl hpw_rest ?_ ?_ ?_ ?_ hpp_f hwalk'
        · rw [Finset.card_insert_of_notMem hp_not_acc, hcard]
        · intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hqa
          · exact Nat.mem_primeFactors.mpr ⟨hp, hpf, hf0⟩
          · exact hsub q hqa
        · intro q hq pm hpm
          rcases Finset.mem_insert.mp hq with rfl | hqa
          · exact hpw_cons.1 pm.1 (List.mem_map.mpr ⟨pm, hpm, rfl⟩)
          · exact hlt_all q hqa pm (by simp [hpm])
        · intro q hq hqd
          rcases hq.dvd_mul.mp hqd with hq1 | hq2
          · exact Finset.mem_insert_of_mem (hprod_acc q hq hq1)
          · have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hq2
            exact heq ▸ Finset.mem_insert_self p acc
      · have hbf : mask.testBit (m % p) = false := Bool.eq_false_iff.mpr hbit
        rw [hbf] at hwalk'
        simp only [Bool.false_eq_true, ↓reduceIte] at hwalk'
        exact ih cnt prod acc hrest_tbl hpw_rest hcard hsub
          (fun q hq pm hpm => hlt_all q hq pm (by simp [hpm])) hprod_acc hprod_f hwalk'

private theorem testBit_full512 {i : ℕ} (hi : i < 512) : full512.testBit i = true := by
  unfold full512
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hi

private theorem tileMask_testBit (p pat width : ℕ) (hp : 0 < p) (hpat : pat < 2 ^ p)
    (hw : width ≤ p * 2 ^ 12) :
    ∀ i < width, (tileMask p pat width).testBit i = pat.testBit (i % p) := by
  intro i hi
  dsimp [tileMask]
  rw [Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
      decide_eq_true hi, Bool.and_true]
  have hgo : ∀ fuel cur acc : ℕ, 0 < cur → p ∣ cur →
      (∀ j < cur, acc.testBit j = pat.testBit (j % p)) →
      (∀ j ≥ cur, acc.testBit j = false) →
      width ≤ cur * 2 ^ fuel →
      ∀ j < width, (tileMaskGo width fuel cur acc).testBit j = pat.testBit (j % p) := by
    intro fuel
    induction fuel with
    | zero =>
      intro cur acc _ _ hlt _ hw' j hj
      simp only [tileMaskGo]
      exact hlt j (by omega)
    | succ f ih =>
      intro cur acc hcur hpd hlt hge hw' j hj
      simp only [tileMaskGo]
      split_ifs with hcw
      · exact hlt j (by omega)
      · apply ih (cur * 2) (acc ||| (acc <<< cur)) (by omega) (dvd_mul_of_dvd_left hpd 2)
        · intro k hk
          rw [Nat.testBit_or, Nat.testBit_shiftLeft]
          by_cases hkc : k < cur
          · have hnot : ¬ (cur ≤ k) := by omega
            simp [hnot, hlt k hkc]
          · have hge' : cur ≤ k := by omega
            have hsub : k - cur < cur := by omega
            have hmod : (k - cur) % p = k % p := by
              obtain ⟨q, hq⟩ := hpd
              have hk_eq : k = (k - cur) + p * q := by omega
              conv_rhs => rw [hk_eq, Nat.add_mul_mod_self_left]
            simp [hge', hge k hge', hlt (k - cur) hsub, hmod]
        · intro k hk
          rw [Nat.testBit_or, Nat.testBit_shiftLeft]
          have h1 : k ≥ cur := by omega
          have h2 : k - cur ≥ cur := by omega
          simp [h1, hge k h1, hge (k - cur) h2]
        · have : cur * 2 ^ (f + 1) = (cur * 2) * 2 ^ f := by ring
          omega
        · exact hj
  have hlt0 : ∀ j < p, pat.testBit j = pat.testBit (j % p) := fun j hj => by
    rw [Nat.mod_eq_of_lt hj]
  have hge0 : ∀ j ≥ p, pat.testBit j = false := fun j hj =>
    Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hpat (Nat.pow_le_pow_right (by decide) hj))
  exact hgo 12 p pat hp (dvd_refl p) hlt0 hge0 hw i hi

private def bitVal (c0 c1 c2 c3 i : ℕ) : ℕ :=
  (if c0.testBit i then 1 else 0) +
  2 * (if c1.testBit i then 1 else 0) +
  4 * (if c2.testBit i then 1 else 0) +
  8 * (if c3.testBit i then 1 else 0)

private theorem step4_val (s c0 c1 c2 c3 i : ℕ) (hi : i < 512)
    (hle : bitVal c0 c1 c2 c3 i ≤ 12) :
    bitVal (step4 s c0 c1 c2 c3).1 (step4 s c0 c1 c2 c3).2.1
      (step4 s c0 c1 c2 c3).2.2.1 (step4 s c0 c1 c2 c3).2.2.2 i =
    min 12 (bitVal c0 c1 c2 c3 i + if s.testBit i then 1 else 0) := by
  dsimp only [step4, bitVal] at hle ⊢
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, testBit_full512 hi]
  cases h0 : c0.testBit i <;> cases h1 : c1.testBit i <;> cases h2 : c2.testBit i <;>
    cases h3 : c3.testBit i <;> cases h4 : s.testBit i <;> simp_all

private theorem checkSliceGo_sound (base i : ℕ) (hi : i < 512) :
    ∀ (L : List (ℕ × ℕ)) (c0 c1 c2 c3 : ℕ),
      (∀ pm ∈ L, pm ∈ tbl56) →
      bitVal c0 c1 c2 c3 i ≤ 12 →
      checkSliceGo base (L.map fun pm => (pm.1, tileMask pm.1 pm.2 (512 + pm.1))) c0 c1 c2 c3 = true →
      12 ≤ bitVal c0 c1 c2 c3 i + (L.filter fun pm => pm.2.testBit ((base + i) % pm.1)).length := by
  intro L
  induction L with
  | nil =>
    intro c0 c1 c2 c3 _ _ hchk
    simp only [List.map_nil, checkSliceGo] at hchk
    split_ifs at hchk with hdone
    have heq : (c3 &&& c2) = full512 := beq_iff_eq.mp hdone
    have hbit : (c3 &&& c2).testBit i = true := by rw [heq]; exact testBit_full512 hi
    rw [Nat.testBit_and, Bool.and_eq_true] at hbit
    dsimp [bitVal]
    simp [hbit.1, hbit.2]
  | cons hd rest ih =>
    intro c0 c1 c2 c3 hsub hle hchk
    obtain ⟨p, mask⟩ := hd
    simp only [List.map_cons, checkSliceGo] at hchk
    split_ifs at hchk with hdone
    · have heq : (c3 &&& c2) = full512 := beq_iff_eq.mp hdone
      have hbit : (c3 &&& c2).testBit i = true := by rw [heq]; exact testBit_full512 hi
      rw [Nat.testBit_and, Bool.and_eq_true] at hbit
      dsimp [bitVal]
      simp only [hbit.1, hbit.2, ↓reduceIte]
      omega
    · set s := (tileMask p mask (512 + p) >>> (base % p)) &&& full512
      have hsub_hd := hsub (p, mask) (by simp)
      obtain ⟨hp, _, hp269, hpat, _⟩ := tbl56_valid (p, mask) hsub_hd
      have hs_bit : s.testBit i = mask.testBit ((base + i) % p) := by
        dsimp [s]
        rw [Nat.testBit_and, testBit_full512 hi, Bool.and_true, Nat.testBit_shiftRight]
        have hlt : base % p + i < 512 + p := by
          have : base % p < p := Nat.mod_lt base hp.pos
          omega
        have hw : 512 + p ≤ p * 2 ^ 12 := by have := hp.two_le; omega
        rw [tileMask_testBit p mask (512 + p) hp.pos hpat hw _ hlt]
        have hmod : (base % p + i) % p = (base + i) % p := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hmod]
      have hstep := step4_val s c0 c1 c2 c3 i hi hle
      have hle' : bitVal (step4 s c0 c1 c2 c3).1 (step4 s c0 c1 c2 c3).2.1
          (step4 s c0 c1 c2 c3).2.2.1 (step4 s c0 c1 c2 c3).2.2.2 i ≤ 12 := by
        rw [hstep]; exact Nat.min_le_left _ _
      have hih := ih _ _ _ _ (fun pm hpm => hsub pm (by simp [hpm])) hle' hchk
      rw [hstep, hs_bit] at hih
      have hmin_le : min 12 (bitVal c0 c1 c2 c3 i + if mask.testBit ((base + i) % p) then 1 else 0) ≤
          bitVal c0 c1 c2 c3 i + if mask.testBit ((base + i) % p) then 1 else 0 := Nat.min_le_right _ _
      simp only [List.filter_cons]
      cases hmb : mask.testBit ((base + i) % p) <;> simp_all <;> omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem large_or_twelve {m f : ℕ}
    (hgt : 7392 < f ^ 2 * m) (hf1 : 1 < f) (hf_odd : Odd f) (_hcop : Nat.Coprime f m)
    (ht : IsTerm (f ^ 2 * m)) :
    1000000 ≤ m ∨ 12 ≤ f.primeFactors.card := by
  by_cases hm : 1000000 ≤ m
  · exact Or.inl hm
  · right
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, mul_zero] at hgt
      omega
    have hf3 : 3 ≤ f := by
      obtain ⟨k, hk⟩ := hf_odd
      omega
    by_cases hsmall : m ≤ 8040
    · have hwalk := checkWalkRange_sound 8040 1 m (by omega) (by omega) small_walk_cert
      exact walk12_sound hgt hf3 ht tbl56 0 1 ∅ (fun _ h => h) tbl56_lt rfl
        (fun _ h => (Finset.notMem_empty _ h).elim)
        (fun _ h => (Finset.notMem_empty _ h).elim)
        (fun q hq hq1 => (hq.not_dvd_one hq1).elim) (one_dvd f) hwalk
    · have hm_ge : 8041 ≤ m := by omega
      let b := (m - 8041) / 512
      let i := (m - 8041) % 512
      have hi : i < 512 := Nat.mod_lt _ (by decide)
      have hb_lt : b < 1938 := by dsimp [b]; omega
      have hbase_eq : 8041 + 512 * b + i = m := by
        dsimp [b, i]; have := Nat.div_add_mod (m - 8041) 512; omega
      let tiled := tbl56.map fun pm => (pm.1, tileMask pm.1 pm.2 (512 + pm.1))
      have hchk : checkSliceGo (8041 + 512 * b) tiled 0 0 0 0 = true := by
        by_cases h1 : b < 485
        · exact checkSliceLoop_sound tiled 485 8041 b h1 slice12_cert0
        · by_cases h2 : b < 970
          · have h := checkSliceLoop_sound tiled 485 (8041 + 512 * 485) (b - 485) (by omega) slice12_cert1
            have heq : 8041 + 512 * 485 + 512 * (b - 485) = 8041 + 512 * b := by omega
            exact heq ▸ h
          · by_cases h3 : b < 1455
            · have h := checkSliceLoop_sound tiled 485 (8041 + 512 * 970) (b - 970) (by omega) slice12_cert2
              have heq : 8041 + 512 * 970 + 512 * (b - 970) = 8041 + 512 * b := by omega
              exact heq ▸ h
            · have h := checkSliceLoop_sound tiled 483 (8041 + 512 * 1455) (b - 1455) (by omega) slice12_cert3
              have heq : 8041 + 512 * 1455 + 512 * (b - 1455) = 8041 + 512 * b := by omega
              exact heq ▸ h
      have hlen := checkSliceGo_sound (8041 + 512 * b) i hi tbl56 0 0 0 0 (fun _ h => h)
        (by dsimp [bitVal]; simp) hchk
      rw [hbase_eq] at hlen
      have hbv0 : bitVal 0 0 0 0 i = 0 := by dsimp [bitVal]; simp
      rw [hbv0, zero_add] at hlen
      set F := tbl56.filter (fun pm => pm.2.testBit (m % pm.1))
      have hnodup_tbl : (tbl56.map Prod.fst).Nodup := tbl56_lt.imp fun h => ne_of_lt h
      have hnodupF : (F.map Prod.fst).Nodup :=
        hnodup_tbl.sublist ((List.filter_sublist).map Prod.fst)
      let S : Finset ℕ := (F.map Prod.fst).toFinset
      have hScard : 12 ≤ S.card := by
        rw [List.toFinset_card_of_nodup hnodupF, List.length_map]
        exact hlen
      have hSsub : S ⊆ f.primeFactors := by
        intro p hpS
        have hpL := List.mem_toFinset.mp hpS
        obtain ⟨pm, hpmF, rfl⟩ := List.mem_map.mp hpL
        obtain ⟨hpm_tbl, hbit⟩ := List.mem_filter.mp hpmF
        obtain ⟨hpr, _, hp269, _, _⟩ := tbl56_valid pm hpm_tbl
        have hsq : pm.1 * pm.1 ≤ f ^ 2 * m := by nlinarith
        obtain ⟨hpr', hpf⟩ := split_of_bit hpm_tbl hbit hsq ht
        exact Nat.mem_primeFactors.mpr ⟨hpr', hpf, by omega⟩
      exact hScard.trans (Finset.card_le_card hSsub)

end A309129SmallFgt1

namespace A309129Fgt1
open OMA.S_oeis_a309129 Finset
open scoped Classical BigOperators

noncomputable section

-- Counting indices of a real interval in one residue class and combining classes.
private def spanI (L R : ℝ) := Icc ⌈L⌉ ⌊R⌋

private theorem mem_spanI {x : ℤ} {L R : ℝ} :
    x ∈ spanI L R ↔ L ≤ (x:ℝ) ∧ (x:ℝ) ≤ R := by
  simp [spanI, Int.ceil_le, Int.le_floor]

private theorem span_count (L R : ℝ) (h : L ≤ R) :
    |((spanI L R).card : ℝ) - (R-L)| ≤ 1 := by
  have ha := Int.ceil_lt_add_one L
  have hb := Int.lt_floor_add_one R
  have hd := Int.floor_le R
  have he := Int.le_ceil L
  have hl : ⌈L⌉ ≤ ⌊R⌋ + 1 := by
    rw [Int.ceil_le]
    push_cast
    linarith
  have hh := Int.card_Icc_of_le _ _ hl
  have eq : ((spanI L R).card : ℝ) = (⌊R⌋:ℝ)+1-⌈L⌉ := by
    dsimp [spanI]
    exact_mod_cast hh
  rw [eq,abs_le]
  constructor <;> linarith

private theorem residue_count (L R : ℝ) (h : L ≤ R) (d : ℕ) (hd : 0 < d) (r : ℤ) :
    |(((spanI L R).filter fun x : ℤ => (x:ZMod d) = r).card : ℝ) - (R-L)/d| ≤ 1 := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hdi : (d:ℤ) ≠ 0 := by omega
  have aux (i : ℤ) :
      i ∈ spanI ((L-r)/d) ((R-r)/d) ↔ r+d*i ∈ spanI L R := by
    rw [mem_spanI,mem_spanI,div_le_iff₀ hd',le_div_iff₀ hd']
    push_cast
    constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> nlinarith
  have he : (spanI ((L-r)/d) ((R-r)/d)).card =
      ((spanI L R).filter fun x : ℤ => (x:ZMod d) = r).card := by
    apply Finset.card_bij (fun i _ => r+d*i)
    · intro i hi
      refine mem_filter.mpr ⟨(aux i).mp hi,?_⟩
      simp
    · intro i _ j _ hij
      exact mul_left_cancel₀ hdi (add_left_cancel hij)
    · intro x hx
      obtain ⟨hx,hr⟩ := mem_filter.mp hx
      obtain ⟨i,hi⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub r x d).mp hr.symm
      have hh : r+d*i=x := by omega
      exact ⟨i,(aux i).mpr (hh.symm ▸ hx),hh⟩
  rw [← he,show (R-L)/(d:ℝ)=(R-r)/d-(L-r)/d by ring]
  exact span_count _ _ (div_le_div_of_nonneg_right (by linarith) hd'.le)

private theorem crt_shift {p d : ℕ} (hp : p.Prime) (hd : ¬p ∣ d)
    (r : ℤ) (z : ZMod p) :
    ∃ t : ℤ, ∀ x : ℤ, ((x : ZMod d) = r ∧ (x : ZMod p) = z) ↔
      (x : ZMod (d*p)) = t := by
  let : Fact p.Prime := ⟨hp⟩
  have hn : (d:ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff d p).mp hd
  let w := (z-r)/(d:ZMod p)
  let t : ℤ := r + d*(w.val:ℤ)
  have he : (t:ZMod p) = z := by
    simp only [t,Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
    dsimp [w]
    field_simp
    ring
  have he' : (t:ZMod d) = r := by simp [t]
  have hc : (d:ℤ).natAbs.Coprime (p:ℤ).natAbs := by
    simpa using (hp.coprime_iff_not_dvd.mpr hd).symm
  refine ⟨t, fun x => ?_⟩
  rw [← he',← he, ZMod.intCast_eq_intCast_iff, ZMod.intCast_eq_intCast_iff,
      ZMod.intCast_eq_intCast_iff,Int.modEq_and_modEq_iff_modEq_mul hc, Nat.cast_mul]

-- Inclusion-exclusion, retaining an explicit discrepancy for each congruence.
private def good (B : ∀ p : ℕ, Finset (ZMod p)) (S : Finset ℕ) (L R : ℝ)
    (d : ℕ) (r : ℤ) := (spanI L R).filter fun x : ℤ =>
      (x:ZMod d) = r ∧ ∀ p ∈ S, (x:ZMod p) ∉ B p

private theorem sieve (B : ∀ p : ℕ, Finset (ZMod p)) (L R : ℝ) (hl : L ≤ R)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (d : ℕ) (hd : 0 < d) (hc : ∀ p ∈ S, ¬p ∣ d) (r : ℤ) :
    |((good B S L R d r).card : ℝ) - (R-L)/d * ∏ p ∈ S, (1-((B p).card:ℝ)/p)| ≤
    ∏ p ∈ S, (1+((B p).card:ℝ)) := by
  induction S using Finset.induction_on generalizing d r with
  | empty => simpa [good] using residue_count L R hl d hd r
  | @insert p S hp ih =>
    have hp' := hS p (mem_insert_self _ _)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hc' : ∀ q ∈ S, ¬q ∣ d := fun q hq => hc q (mem_insert_of_mem hq)
    have hcp : ∀ q ∈ S, ¬q ∣ d*p := by
      intro q hq hh
      have h := (hS' q hq).dvd_mul.mp hh
      have he := (Nat.prime_dvd_prime_iff_eq (hS' q hq) hp').mp (h.resolve_left (hc' q hq))
      exact hp (he ▸ hq)
    let T := good B S L R d r
    let F (z : ZMod p) := T.filter fun x : ℤ => (x:ZMod p)=z
    let M := (R-L)/d * ∏ q ∈ S, (1-((B q).card:ℝ)/q)
    let E := ∏ q ∈ S, (1+((B q).card:ℝ))
    have hf (z : ZMod p) : |((F z).card : ℝ) - M/p| ≤ E := by
      obtain ⟨t,ht⟩ := crt_shift hp' (hc p (mem_insert_self _ _)) r z
      have he : F z = good B S L R (d*p) t := by
        ext x
        simp only [F,T,good,mem_filter,← ht]
        tauto
      rw [he,show M/p=(R-L)/((d*p:ℕ):ℝ) * ∏ q ∈ S, (1-((B q).card:ℝ)/q) by
        unfold M; push_cast; ring]
      exact ih hS' (d*p) (Nat.mul_pos hd hp'.pos) hcp t
    have htot : (good B (insert p S) L R d r).card + ∑ z ∈ B p, (F z).card = T.card := by
      have he : good B (insert p S) L R d r = T.filter (fun x : ℤ => (x:ZMod p) ∉ B p) := by
        ext x
        simp only [T,good,mem_filter,Finset.forall_mem_insert]
        tauto
      rw [he,show ∑ z ∈ B p, (F z).card = (T.filter fun x : ℤ => (x:ZMod p) ∈ B p).card from
        sum_card_fiberwise_eq_card_filter T (B p) (fun x : ℤ => (x:ZMod p)),add_comm]
      exact card_filter_add_card_filter_not _
    have ht : ((good B (insert p S) L R d r).card:ℝ) +
        ∑ z ∈ B p, ((F z).card:ℝ) = T.card := by exact_mod_cast htot
    have hs : |∑ z ∈ B p, (((F z).card:ℝ) - M/p)| ≤ (B p).card * E := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      simpa using sum_le_sum (s:=B p) (fun z _ => hf z)
    have h0 : |(T.card:ℝ)-M| ≤ E := ih hS' d hd hc' r
    rw [prod_insert hp,prod_insert hp]
    have eq : ((good B (insert p S) L R d r).card:ℝ) - (R-L)/d *
        ((1-((B p).card:ℝ)/p) * ∏ q ∈ S, (1-((B q).card:ℝ)/q)) =
        ((T.card:ℝ)-M) - ∑ z ∈ B p, (((F z).card:ℝ) - M/p) := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← ht]
      unfold M
      ring
    rw [eq]
    exact (abs_sub _ _).trans ((add_le_add h0 hs).trans_eq (by dsimp [E];ring))

-- The normalized local weight controls the discrepancy relative to the main term.
private theorem sieve_bound (B : ∀ p : ℕ, Finset (ZMod p)) (L R : ℝ) (hl : L ≤ R)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p)
    (hb : ∀ p ∈ S, (B p).card ≤ 2) :
    (R-L)*(∏ p ∈ S, (1-2/(p:ℝ))) ≤
      ((good B S L R 1 0).card : ℝ) + 3^S.card := by
  have hh := sieve B L R hl S (fun p hp => (hS p hp).1) 1 (by decide)
    (fun p hp => (hS p hp).1.not_dvd_one) 0
  rw [Nat.cast_one,div_one, abs_le] at hh
  have h0 (p : ℕ) (hp : p ∈ S) : (3:ℝ) ≤ p := by exact_mod_cast (hS p hp).2
  have h1 : (∏ p ∈ S, (1-2/(p:ℝ))) ≤ ∏ p ∈ S, (1-((B p).card:ℝ)/p) := by
    refine prod_le_prod ?_ ?_
    · intro p hp
      have := h0 p hp
      rw [sub_nonneg,div_le_iff₀ (by linarith : 0 < (p:ℝ))]
      linarith
    · intro p hp
      exact sub_le_sub_left (div_le_div_of_nonneg_right (by exact_mod_cast hb p hp)
        (Nat.cast_nonneg _)) _
  have h2 : (∏ p ∈ S, (1+((B p).card:ℝ))) ≤ (3:ℝ)^S.card := by
    rw [← prod_const]
    apply prod_le_prod (by intros; positivity)
    intro p hp
    have h : ((B p).card:ℝ) ≤ 2 := by exact_mod_cast hb p hp
    linarith
  exact (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hl)).trans (by linarith only [hh.1,h2])

private def weight (p : ℕ) : ℝ := ((p:ℝ)-2)^2/(9*p)

private theorem weight_pos (p : ℕ) (hp : 3 ≤ p) : 0 < weight p := by
  have : (3:ℝ) ≤ p := by exact_mod_cast hp
  unfold weight
  exact div_pos (sq_pos_of_pos (by linarith)) (by linarith)

private theorem weight_prod (S : Finset ℕ) (hS : ∀ p ∈ S, 3 ≤ p) :
    (∏ p ∈ S, weight p) * ((3:ℝ)^S.card)^2 =
    (∏ p ∈ S, (p:ℝ)) * (∏ p ∈ S, (1-2/(p:ℝ)))^2 := by
  rw [← prod_const,← prod_pow,← prod_pow,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have h : (0:ℝ) < p := by exact_mod_cast (show 0<p by have := hS p hp; omega)
  unfold weight
  field_simp
  ring

private theorem weight_min (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p)
    (T : Finset ℕ) (c : ℝ) (hc : 0 < c)
    (hT : ∀ p ∈ T, 0 ≤ weight p ∧ weight p ≤ c)
    (hout : ∀ p ∈ S, p ∉ T → c ≤ weight p) :
    (∏ p ∈ T, weight p) / c^T.card ≤ (∏ p ∈ S, weight p) / c^S.card := by
  let g (p : ℕ) := weight p / c
  have h : ∏ p ∈ T, g p ≤ ∏ p ∈ S, g p := by
    calc
      _ ≤ ∏ p ∈ S ∩ T, g p := by
        apply prod_le_prod_of_subset_of_le_one (inter_subset_right)
        · exact fun p hp => div_nonneg (hT p hp).1 hc.le
        · exact fun p hp _ => (div_le_one hc).mpr (hT p hp).2
      _ ≤ _ := by
        apply prod_le_prod_of_subset_of_one_le (inter_subset_left)
        · exact fun p hp => div_nonneg (weight_pos p (hS p (mem_inter.mp hp).1).2).le hc.le
        · intro p hp hn
          exact (one_le_div hc).mpr (hout p hp (fun ht => hn (mem_inter.mpr ⟨hp,ht⟩)))
  simpa only [g,prod_div_distrib,prod_const] using h

private theorem weight_all (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) :
    (1:ℝ)/420 ≤ ∏ p ∈ S, weight p := by
  let T : Finset ℕ := {3,5,7,11}
  have hw := weight_min S hS T 1 (by norm_num) (by
    simp [T,weight]
    norm_num) (by
    intro p hp hn
    obtain ⟨hp',hp3⟩ := hS p hp
    have hu : 13 ≤ p := by
      by_contra! h
      have hh : ∀ n ∈ Finset.range 13, Nat.Prime n → 3 ≤ n → n ∈ T := by
        unfold T
        decide +kernel
      exact hn (hh p (mem_range.mpr h) hp' hp3)
    have h : (13:ℝ) ≤ p := by exact_mod_cast hu
    unfold weight
    rw [le_div_iff₀ (by linarith : 0 < 9*(p:ℝ))]
    nlinarith)
  rw [one_pow,one_pow,div_one,div_one] at hw
  refine le_trans ?_ hw
  norm_num [T,weight]

set_option maxHeartbeats 1500000 in
private theorem weight_many (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p)
    (hs : 12 ≤ S.card) : (3:ℝ)/2 ≤ ∏ p ∈ S, weight p := by
  let T : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37}
  have hw := weight_min S hS T 4 (by norm_num) (by
    norm_num [T,weight]) (by
    intro p hp hn
    obtain ⟨hp',hp3⟩ := hS p hp
    have hu : 41 ≤ p := by
      by_contra! h
      have hh : ∀ n ∈ Finset.range 41, Nat.Prime n → 3 ≤ n → n ∈ T := by
        unfold T
        decide +kernel
      exact hn (hh p (mem_range.mpr h) hp' hp3)
    have h : (41:ℝ) ≤ p := by exact_mod_cast hu
    unfold weight
    rw [le_div_iff₀ (by linarith : 0 < 9*(p:ℝ))]
    nlinarith)
  have he : T.card = 11 := by unfold T; decide
  rw [he,div_le_div_iff₀ (by norm_num) (by positivity)] at hw
  have hh : (4:ℝ)^12 ≤ 4^S.card := pow_le_pow_right₀ (by norm_num) hs
  have h0 : (3:ℝ)/8 ≤ ∏ p ∈ T, weight p := by norm_num [T,weight]
  linarith only [hw,mul_le_mul h0 hh (by norm_num) (by linarith)]

private theorem sieve_two (B : ∀ p : ℕ, Finset (ZMod p)) (L R : ℝ) (hl : L ≤ R)
    {f : ℕ} (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p)
    (hf : ∏ p ∈ S, p = f) (hn : 2 ≤ S.card)
    (hb : ∀ p ∈ S, (B p).card ≤ 2)
    (hW : 600*(f:ℝ) ≤ (R-L)^2 ∨ 12 ≤ S.card ∧ 9*(f:ℝ) ≤ 10*(R-L)^2) :
    ∃ i : ℤ, i ≠ 0 ∧ i ∈ spanI L R ∧ ∀ p ∈ S, (i:ZMod p) ∉ B p := by
  let G := good B S L R 1 0
  have he : ∃ i ∈ G, i ≠ 0 := by
    by_contra! h
    have hc : G.card ≤ 1 := card_le_one.mpr (fun x hx y hy => (h x hx).trans (h y hy).symm)
    have hh := sieve_bound B L R hl S hS hb
    let M : ℝ := ∏ p ∈ S, (1-2/(p:ℝ))
    let E : ℝ := 3^S.card
    have h0 : (0:ℝ) ≤ M := by
      apply prod_nonneg
      intro p hp
      have h : (3:ℝ) ≤ p := by exact_mod_cast (hS p hp).2
      rw [sub_nonneg,div_le_iff₀ (by linarith : 0 < (p:ℝ))]
      linarith
    have h1 : (9:ℝ) ≤ E := by
      exact le_trans (by norm_num : (9:ℝ) ≤ 3^2) (pow_le_pow_right₀ (by norm_num) hn)
    have hc' : (G.card:ℝ) ≤ 1 := by exact_mod_cast hc
    have h2 : (R-L)*M ≤ 1+E := hh.trans (add_le_add_left hc' _)
    have h3 : (R-L)^2*M^2 ≤ (1+E)^2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hl) h0) h2 _
    have h4 : (∏ p ∈ S, weight p)*E^2 = (f:ℝ)*M^2 := by
      have hw := weight_prod S (fun p hp => (hS p hp).2)
      rw [← Nat.cast_prod,hf] at hw
      exact hw
    rcases hW with h|⟨hs,h⟩
    · have h5 := mul_le_mul_of_nonneg_right (weight_all S hS) (sq_nonneg E)
      rw [h4] at h5
      nlinarith only [h1,h5,h3,mul_le_mul_of_nonneg_right h (sq_nonneg M)]
    · have h5 := mul_le_mul_of_nonneg_right (weight_many S hS hs) (sq_nonneg E)
      rw [h4] at h5
      nlinarith only [h1,h5,h3,mul_le_mul_of_nonneg_right h (sq_nonneg M)]
  obtain ⟨i,hi,hi'⟩ := he
  exact ⟨i,hi',(mem_filter.mp hi).1,(mem_filter.mp hi).2.2⟩

-- A progression of length five loses at most two indices at each of two primes.
private theorem residue_loss {p d : ℕ} (hp : p.Prime) (hd : ¬p ∣ d) (r : ℤ)
    (B : Finset (ZMod p)) {n k : ℕ} (hk : n < k*p) :
    (((spanI 0 n).filter fun i : ℤ => ((r + d*i : ℤ):ZMod p) ∈ B).card) ≤ B.card*k := by
  let : Fact p.Prime := ⟨hp⟩
  have hn : (d:ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff d p).mp hd
  rw [← sum_card_fiberwise_eq_card_filter (spanI 0 n) B (fun i : ℤ => ((r+d*i:ℤ):ZMod p))]
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro z _
  let w := (z-r)/(d:ZMod p)
  have he (i : ℤ) : ((r+d*i:ℤ):ZMod p)=z ↔ (i:ZMod p)=(w.val:ℤ) := by
    simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
    dsimp [w]
    rw [eq_div_iff hn,mul_comm (i:ZMod p)]
    constructor <;> intro h <;> linear_combination h
  simp_rw [he]
  have h := (abs_le.mp (residue_count 0 n (by positivity) p hp.pos (w.val:ℤ))).2
  have h1 : (n:ℝ)/p < k := by
    rw [div_lt_iff₀ (by exact_mod_cast hp.pos : 0 < (p:ℝ))]
    exact_mod_cast hk
  apply Nat.le_of_lt_succ
  apply Nat.cast_lt (α:=ℝ) |>.mp
  push_cast at h ⊢
  rw [sub_zero] at h
  linarith

private theorem avoid_residues (B : ∀ p : ℕ, Finset (ZMod p)) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) (hb : ∀ p ∈ S, (B p).card ≤ 2) :
    ∃ r : ℤ, ∀ p ∈ S, (r:ZMod p) ∉ B p := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert p S hp ih =>
    obtain ⟨r,hr⟩ := ih (fun q hq => hS q (mem_insert_of_mem hq))
      (fun q hq => hb q (mem_insert_of_mem hq))
    obtain ⟨hp',hp3⟩ := hS p (mem_insert_self _ _)
    let : Fact p.Prime := ⟨hp'⟩
    obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card
      (show (B p).card < (univ : Finset (ZMod p)).card by
        rw [card_univ,ZMod.card]
        have := hb p (mem_insert_self _ _)
        omega)
    have hd : ¬p ∣ ∏ q ∈ S, q := by
      intro hd
      obtain ⟨q,hq,h⟩ := (hp'.prime.dvd_finsetProd_iff _).mp hd
      have he := (Nat.prime_dvd_prime_iff_eq hp' (hS q (mem_insert_of_mem hq)).1).mp h
      exact hp (he ▸ hq)
    obtain ⟨t,ht⟩ := crt_shift hp' hd r z
    obtain ⟨ht',he⟩ := (ht t).mpr rfl
    refine ⟨t,fun q hq => ?_⟩
    rcases mem_insert.mp hq with rfl|hq
    · rwa [he]
    have hq' := dvd_prod_of_mem (fun x : ℕ => x) hq
    have hh : (t:ZMod q) = r :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mpr
        ((Int.natCast_dvd_natCast.mpr hq').trans
          ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp ht'))
    rw [hh]
    exact hr _ hq

private theorem start_span {L R : ℝ} {d n : ℕ} (hd : 0<d)
    (h : ((n:ℝ)+1)*d ≤ R-L) (r : ℤ) :
    ∃ a : ℤ, ((d:ℤ) ∣ a-r) ∧ ∀ i ∈ spanI 0 n, a+d*i ∈ spanI L R := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  let j := ⌈(L-r)/d⌉
  have h1 := (div_le_iff₀ hd').mp (Int.le_ceil ((L-r)/d))
  have h2 : (j:ℝ)-1 < (L-r)/d := by dsimp [j]; linarith [Int.ceil_lt_add_one ((L-r)/d)]
  have h3 := (lt_div_iff₀ hd').mp h2
  refine ⟨r+d*j,⟨j,by ring⟩,fun i hi => ?_⟩
  obtain ⟨hi0,hi1⟩ := mem_spanI.mp hi
  rw [mem_spanI]
  push_cast
  change L - r ≤ (j:ℝ)*d at h1
  constructor <;> nlinarith

private theorem not_dvd_rest {p : ℕ} (hp : p.Prime) {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime) (hn : p ∉ S) : ¬ p ∣ ∏ q ∈ S, q := by
  intro hd
  obtain ⟨q,hq,h⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  have he := (Nat.prime_dvd_prime_iff_eq hp (hS q hq)).mp h
  exact hn (he ▸ hq)

private theorem sieve_short (B : ∀ p : ℕ, Finset (ZMod p)) (L R : ℝ)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p)
    (hb : ∀ p ∈ S, (B p).card ≤ 2)
    {p q : ℕ} (hp : p ∈ S) (hq : q ∈ S) (hq5 : 5 ≤ q)
    (hbp : (B p).card ≤ 1) (hw : 5 * (∏ v ∈ (S.erase p).erase q, (v:ℝ)) ≤ R-L) :
    ∃ i ∈ spanI L R, ∀ v ∈ S, (i:ZMod v) ∉ B v := by
  let T := (S.erase p).erase q
  let d := ∏ v ∈ T, v
  have hsub : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have ht := fun v hv => hS v (hsub hv)
  have hd : 0 < d := prod_pos (fun v hv => (ht v hv).1.pos)
  have hdp : ¬p ∣ d := not_dvd_rest (hS p hp).1 (fun v hv => (ht v hv).1)
    (fun h => notMem_erase p S (mem_erase.mp h).2)
  have hdq : ¬q ∣ d := not_dvd_rest (hS q hq).1 (fun v hv => (ht v hv).1)
    (notMem_erase _ _)
  obtain ⟨r,hr⟩ := avoid_residues B T ht (fun v hv => hb v (hsub hv))
  obtain ⟨a,ha,ha'⟩ := start_span (L:=L) (R:=R) (n:=4) hd
    (by dsimp [d,T];push_cast;norm_num;exact hw) r
  let F (v : ℕ) := (spanI 0 4).filter fun i : ℤ => ((a+d*i:ℤ):ZMod v) ∈ B v
  have h1 : (F p).card ≤ 2 := by
    refine (residue_loss (hS p hp).1 hdp a (B p) (n:=4) (k:=2)
      (by have := (hS p hp).2;omega)).trans ?_
    omega
  have h2 : (F q).card ≤ 2 := by
    refine (residue_loss (hS q hq).1 hdq a (B q) (n:=4) (k:=1) (by omega)).trans ?_
    have := hb q hq
    omega
  have hsmall : (F p ∪ F q).card < (spanI 0 4).card := by
    have hc : (spanI 0 4).card = 5 := by norm_num [spanI,Int.card_Icc]; rfl
    have := card_union_le (F p) (F q)
    omega
  obtain ⟨i,hi,hn⟩ := exists_mem_notMem_of_card_lt_card hsmall
  refine ⟨a+d*i,ha' i hi,fun v hv => ?_⟩
  by_cases hvp : v=p
  · subst v
    exact fun h => hn (mem_union_left _ (mem_filter.mpr ⟨hi,h⟩))
  by_cases hvq : v=q
  · subst v
    exact fun h => hn (mem_union_right _ (mem_filter.mpr ⟨hi,h⟩))
  have hvT : v ∈ T := mem_erase.mpr ⟨hvq,mem_erase.mpr ⟨hvp,hv⟩⟩
  have hdiv : v ∣ d := dvd_prod_of_mem (fun x : ℕ => x) hvT
  have he : ((a+d*i:ℤ):ZMod v) = r := by
    symm
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, show a+d*i-r=a-r+d*i by ring]
    exact (Int.natCast_dvd_natCast.mpr hdiv).trans (dvd_add ha (dvd_mul_right _ _))
  rw [he]
  exact hr v hvT

private def roots (a b c : ℤ) (p : ℕ) : Finset (ZMod p) :=
  if h : p.Prime then
    let : Fact p.Prime := ⟨h⟩
    univ.filter (fun z : ZMod p => (a:ZMod p)*z^2+b*z+c=0)
  else ∅

private theorem mem_roots {a b c : ℤ} {p : ℕ} (hp : p.Prime) {z : ZMod p} :
    z ∈ roots a b c p ↔ (a:ZMod p)*z^2+b*z+c=0 := by
  let : Fact p.Prime := ⟨hp⟩
  simp [roots,hp]

private theorem root_diff {a b c : ℤ} {p : ℕ} (hp : p.Prime) {x y : ZMod p}
    (hx : x ∈ roots a b c p) (hy : y ∈ roots a b c p) :
    x = y ∨ (a:ZMod p)*(x+y)+b=0 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← sub_eq_zero,← mul_eq_zero]
  linear_combination (mem_roots hp).mp hx - (mem_roots hp).mp hy

private theorem root_linear {a b c : ℤ} {p : ℕ} (hp : p.Prime)
    (ha : (a:ZMod p)=0) (hb : (b:ZMod p)≠0) : (roots a b c p).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  exact (root_diff hp hx hy).resolve_right (by simpa [ha] using hb)

private theorem root_bound {a b c : ℤ} {p : ℕ} (hp : p.Prime)
    (h : (a:ZMod p)=0 → (b:ZMod p)≠0) : (roots a b c p).card ≤ 2 := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases ha : (a:ZMod p)=0
  · exact (root_linear hp ha (h ha)).trans (by decide)
  by_cases he : (roots a b c p).Nonempty
  · obtain ⟨x,hx⟩ := he
    apply le_trans _ (card_le_two (a:=x) (b:= -(b:ZMod p)/a-x))
    apply card_le_card
    intro y hy
    rw [mem_insert,mem_singleton]
    rcases root_diff hp hy hx with h'|h'
    · exact Or.inl h'
    right
    rw [eq_sub_iff_add_eq,eq_div_iff ha]
    linear_combination h'
  rw [not_nonempty_iff_eq_empty.mp he]
  simp

private theorem sieve_one {p : ℕ} (hp : p.Prime) (B : Finset (ZMod p))
    (L R : ℝ) (n : ℕ) (hn : n < p) (hb : B.card ≤ n)
    (hw : (n:ℝ)+1 ≤ R-L) : ∃ i ∈ spanI L R, (i:ZMod p) ∉ B := by
  obtain ⟨a,_,ha⟩ := start_span (d:=1) (n:=n) (L:=L) (R:=R) (by decide) (by simpa) 0
  have hh := residue_loss hp hp.not_dvd_one a B (k:=1) (n:=n) (by omega)
  have hc : (spanI 0 n).card = n+1 := by
    simp [spanI,Int.card_Icc]
  by_contra! h
  have he : ((spanI 0 n).filter fun i : ℤ => ((a+(1:ℕ)*i : ℤ):ZMod p) ∈ B) = spanI 0 n :=
    filter_true_of_mem (fun i hi => h _ (ha _ hi))
  rw [he,hc] at hh
  omega

-- Every odd prime of the surviving value divides m, and occurs only once.
private theorem ramified {m f x u y : ℕ} (ht : IsTerm (f^2*m)) (hs : Squarefree m)
    (hu : u ∣ m+x^2) (h4 : ¬4 ∣ u) (h2 : 2 ∣ u → 2 ∣ y) (hxy : x ∣ y)
    (hpr : ∀ p ∈ f.primeFactors, ¬p ∣ u) (hf : 0 < f) (hsize : u^2 ≤ f^2*m) : u ∣ y := by
  have aux (p : ℕ) (hp : p.Prime) (hne : p ≠ 2) (hd : p ∣ u) : p ∣ x := by
    have hh := hd.trans hu
    have hpm : p ∣ m := by
      by_contra hn
      have hpf : ¬p ∣ f := fun h => hpr p (Nat.mem_primeFactors.mpr ⟨hp,h,hf.ne'⟩) hd
      have hpu := Nat.le_of_dvd (show 0<u from Nat.pos_of_ne_zero (fun e => h4 (by simp [e]))) hd
      apply ht.2 p hp hne (by nlinarith) (fun h => hpf (hp.dvd_of_dvd_pow
        ((hp.dvd_mul.mp h).resolve_right hn)))
      have h := (ZMod.natCast_eq_zero_iff _ p).mpr hh
      push_cast at h ⊢
      exact ⟨(f:ZMod p)*x, by linear_combination -(f:ZMod p)^2 * h⟩
    exact hp.dvd_of_dvd_pow ((Nat.dvd_add_right hpm).mp hh)
  have su : Squarefree u := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hd
    by_cases h : p = 2
    · subst p
      exact h4 hd
    have hpx := aux p hp h ((dvd_mul_right p p).trans hd)
    apply Nat.squarefree_iff_prime_squarefree.mp hs p hp
    have hh : p*p ∣ x^2 := by rw [sq]; exact mul_dvd_mul hpx hpx
    exact (Nat.dvd_add_left hh).mp (hd.trans hu)
  have he : u = Nat.gcd u y := by
    apply (Nat.Squarefree.ext_iff su (su.squarefree_of_dvd (Nat.gcd_dvd_left u y))).mpr
    intro p hp
    refine ⟨fun h => Nat.dvd_gcd h ?_,fun h => h.trans (Nat.gcd_dvd_left _ _)⟩
    by_cases hne : p = 2
    · subst p
      exact h2 h
    exact (aux p hp hne h).trans hxy
  exact he ▸ Nat.gcd_dvd_right u y

private theorem forbid {m f a : ℕ} {x c : ℤ} (ht : IsTerm (f^2*m)) (hs : Squarefree m)
    (hf : 0 < f) (ha : 0 < a) (hx : x ≠ 0) (he : (m:ℤ)+x^2=a*c)
    (hpr : ∀ p ∈ f.primeFactors, (c:ZMod p) ≠ 0)
    (hc : (c:ℝ) ≤ f*Real.sqrt m)
    (hcase : (¬(2:ℤ) ∣ c) ∧ (a:ℝ) < 2*Real.sqrt m ∨
      (¬(4:ℤ) ∣ c) ∧ ((a:ℝ) < Real.sqrt m ∨ a=1 ∧ x.natAbs ≠ 1)) : False := by
  have hm := Nat.pos_of_ne_zero hs.ne_zero
  have hc0 : 0 < c := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg a) h
    nlinarith
  have hcx : m+x.natAbs^2 = a*c.natAbs := by
    apply Int.ofNat_inj.mp
    push_cast
    rwa [sq_abs,abs_of_pos hc0]
  have hcv : c.natAbs ∣ m+x.natAbs^2 := ⟨a,by rw [hcx,mul_comm]⟩
  have hpv : ∀ p ∈ f.primeFactors, ¬p ∣ c.natAbs := by
    intro p hp h
    apply hpr p hp
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.natCast_dvd.mpr h
  have hsize : c.natAbs^2 ≤ f^2*m := by
    have hh := pow_le_pow_left₀ (by exact_mod_cast hc0.le : 0 ≤ (c:ℝ)) hc 2
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at hh
    have he' : (c.natAbs:ℝ) = c := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_pos hc0]
    have h' : (c.natAbs:ℝ)^2 ≤ (f:ℝ)^2*m := by rwa [he']
    exact_mod_cast h'
  have hx0 : 0 < x.natAbs := Int.natAbs_pos.mpr hx
  have hsqrt := Real.sq_sqrt (Nat.cast_nonneg m : (0:ℝ) ≤ m)
  rcases hcase with ⟨h2,h⟩|⟨h4,h⟩
  · have h2' : ¬2 ∣ c.natAbs := fun h => h2 (Int.natCast_dvd.mpr h)
    have hd := ramified ht hs hcv (fun h => h2' (dvd_trans (by decide : 2 ∣ 4) h))
      (fun h => (h2' h).elim) (dvd_refl _) hpv hf hsize
    have hl := Nat.le_of_dvd hx0 hd
    have hh : a^2 < 4*m := by
      have hh' : (a:ℝ)^2 < 4*m := by nlinarith
      exact_mod_cast hh'
    have hle : m+x.natAbs^2 ≤ a*x.natAbs := hcx ▸ Nat.mul_le_mul_left _ hl
    have hs1 : 4*a*x.natAbs ≤ a^2+4*x.natAbs^2 := by
      rcases le_total a (2*x.natAbs) with h|h <;> nlinarith [Nat.mul_le_mul h h]
    nlinarith only [hh,hle,hs1]
  · have h4' : ¬4 ∣ c.natAbs := fun h => h4 (Int.natCast_dvd.mpr h)
    have hd := ramified ht hs hcv h4' (fun _ => dvd_mul_right _ _)
      (dvd_mul_left x.natAbs 2) hpv hf hsize
    have hl := Nat.le_of_dvd (show 0 < 2*x.natAbs by omega) hd
    have hle : m+x.natAbs^2 ≤ a*(2*x.natAbs) := hcx ▸ Nat.mul_le_mul_left _ hl
    rcases h with h|⟨rfl,hx1⟩
    · have hh : a^2 < m := by
        have hh' : (a:ℝ)^2 < m := by nlinarith
        exact_mod_cast hh'
      nlinarith [two_mul_le_add_sq a x.natAbs]
    · have : 2 ≤ x.natAbs := by omega
      nlinarith

private theorem window (b : ℤ) {a k m f : ℕ} (ha : 0 < a) (hk : 0 < k)
    (w : ℝ) (hw : ((a:ℝ)*k*w)^2 ≤ 4*((a:ℝ)*f*Real.sqrt m-m)) :
    ∃ L R : ℝ, R-L=w ∧ ∀ i ∈ spanI L R, ∀ c : ℤ,
      (m:ℤ)+(b+a*k*i)^2=a*c → (c:ℝ) ≤ f*Real.sqrt m := by
  let z : ℝ := -(b:ℝ)/(a*k:ℝ)
  have he : z*((a:ℝ)*k) = -(b:ℝ) := div_mul_cancel₀ _ (by positivity)
  refine ⟨z-w/2,z+w/2,by ring,fun i hi c hc => ?_⟩
  have hc' : (m:ℝ)+((b:ℝ)+a*k*i)^2=a*(c:ℝ) := by exact_mod_cast hc
  obtain ⟨hl,hr⟩ := mem_spanI.mp hi
  have hl' := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (a:ℝ)*k)
  have hr' := mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (a:ℝ)*k)
  have h1 : (2*((b:ℝ)+a*k*i))^2 ≤ ((a:ℝ)*k*w)^2 := by
    apply sq_le_sq'
    · linarith only [he,hl']
    · linarith only [he,hr']
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (a:ℝ))
  linarith only [hw,h1,hc']

private theorem not_root {a b c i : ℤ} {p : ℕ} (hp : p.Prime)
    (h : (i:ZMod p) ∉ roots a b c p) : ((a*i^2+b*i+c:ℤ):ZMod p) ≠ 0 := by
  push_cast
  exact mt (mem_roots hp).mpr h

private theorem nonzero_two {p : ℕ} (hp3 : 3 ≤ p) :
    (2:ZMod p) ≠ 0 := by
  have h : ¬p ∣ 2 := fun hd => by have := Nat.le_of_dvd (by decide : 0<2) hd; omega
  simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp h

private theorem hit_lift {m p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    {t : ZMod p} (ht : t ≠ 0) (he : t^2+(m:ZMod p)=0) (j : ℕ) :
    ∃ b : ℤ, (b:ZMod p)=t ∧ (p:ℤ)^j ∣ (m:ℤ)+b^2 := by
  let : Fact p.Prime := ⟨hp⟩
  have hb : ((t.val:ℤ):ZMod p) = t := by simp
  induction j with
  | zero => exact ⟨t.val,hb,by simp⟩
  | succ j ih =>
    by_cases hj : j=0
    · subst j
      refine ⟨t.val,hb,?_⟩
      rw [pow_one,← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simpa [add_comm] using he
    obtain ⟨b,he',c,hc⟩ := ih
    let u : ZMod p := -(c:ZMod p)/(2*t)
    let w : ℤ := u.val
    have hw : (w:ZMod p)=u := by simp [w]
    have hd : (p:ℤ) ∣ c+2*b*w+p^j*w^2 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hw,he',ZMod.natCast_self,zero_pow hj,zero_mul,add_zero]
      have h2 := nonzero_two hp3
      unfold u
      rw [mul_div_cancel₀ _ (mul_ne_zero h2 ht)]
      ring
    refine ⟨b+p^j*w,?_,?_⟩
    · push_cast
      rw [ZMod.natCast_self,zero_pow hj,zero_mul,add_zero,he']
    · obtain ⟨v,hv⟩ := hd
      refine ⟨v,?_⟩
      rw [pow_succ]
      linear_combination hc + (p:ℤ)^j * hv

-- Choose the 2-adic factor so that the complementary coefficient is odd.
private theorem parity_choice {m : ℕ} (hs : Squarefree m) :
    ∃ D : ℕ, 0<D ∧ D ≤ 8 ∧ 2 ∣ D ∧ D ∣ 8 ∧ ∃ x : ℤ,
      (m:ℤ)+x^2 ≡ D [ZMOD 2*D] := by
  have hh : ¬4 ∣ m :=
    Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two
  by_cases h : m%4=1
  · exact ⟨2,by decide,by decide,by decide,by decide,1,by
      simp only [Int.ModEq,one_pow]; norm_num; omega⟩
  by_cases h' : m%4=2
  · exact ⟨2,by decide,by decide,by decide,by decide,0,by
      simp only [Int.ModEq]; norm_num; omega⟩
  by_cases h3 : m%8=3
  · exact ⟨4,by decide,by decide,by decide,by decide,1,by
      simp only [Int.ModEq]; norm_num; omega⟩
  by_cases h7 : m%16=7
  · exact ⟨8,by decide,by decide,by decide,by decide,1,by
      simp only [Int.ModEq]; norm_num; omega⟩
  exact ⟨8,by decide,by decide,by decide,by decide,3,by
    simp only [Int.ModEq]; norm_num; omega⟩

private theorem combine_odd {m p D : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hD : 0 < D)
    (h8 : D ∣ 8) {x b : ℤ} (hx : (m:ℤ)+x^2 ≡ D [ZMOD 2*D])
    (j : ℕ) (hb : (p:ℤ)^j ∣ (m:ℤ)+b^2) :
    ∃ r c : ℤ, (m:ℤ)+r^2=(D:ℤ)*p^j*c ∧ ¬2 ∣ c := by
  have h2 : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have hc : Nat.Coprime (2*D) (p^j) := by
    apply Nat.Coprime.pow_right
    exact h2.mul_left (Nat.Coprime.of_dvd_left h8 (h2.pow_left 3))
  have hi : IsCoprime (2*(D:ℤ)) ((p:ℤ)^j) := by exact_mod_cast hc.isCoprime
  obtain ⟨u,v,he⟩ := hi
  let r := x+u*(2*D)*(b-x)
  have h1 : r ≡ x [ZMOD 2*D] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-u*(b-x),by unfold r;ring⟩
  have h2' : r ≡ b [ZMOD (p:ℤ)^j] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨v*(b-x),?_⟩
    unfold r
    linear_combination -(b-x) * he
  have h3 := ((Int.ModEq.refl (m:ℤ)).add (h1.pow 2)).trans hx
  have h4 := (Int.ModEq.refl (m:ℤ)).add (h2'.pow 2)
  have hd : (D:ℤ) ∣ (m:ℤ)+r^2 := by
    have := (dvd_mul_left (D:ℤ) 2).trans (Int.modEq_iff_dvd.mp h3)
    exact (dvd_sub_right (dvd_refl _)).mp this
  have hp' : (p:ℤ)^j ∣ (m:ℤ)+r^2 :=
    Int.modEq_zero_iff_dvd.mp (h4.trans (Int.modEq_zero_iff_dvd.mpr hb))
  have hi' : IsCoprime (D:ℤ) ((p:ℤ)^j) := by
    exact_mod_cast (Nat.Coprime.of_dvd_left (dvd_mul_left D 2) hc).isCoprime
  obtain ⟨c,hc'⟩ := hi'.mul_dvd hd hp'
  refine ⟨r,c,hc',?_⟩
  rintro ⟨k,hk⟩
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp h3
  have hh : (D:ℤ)*1=D*(2*(z+p^j*k)) := by
    rw [hc',hk] at hz
    linarith
  have := mul_left_cancel₀ (by omega : (D:ℤ) ≠ 0) hh
  omega

private theorem powers_bracket {p : ℕ} (hp : 1<p) {x : ℝ} (hx : 1 < x) :
    ∃ j : ℕ, (p:ℝ)^j < x ∧ x ≤ (p:ℝ)^(j+1) := by
  have h := pow_unbounded_of_one_lt x (show (1:ℝ) < p by exact_mod_cast hp)
  obtain ⟨k,hk⟩ := h
  have hb : ∃ k : ℕ, x ≤ (p:ℝ)^k := ⟨k,hk.le⟩
  have hz : Nat.find hb ≠ 0 := by
    intro he
    have hh := Nat.find_spec hb
    rw [he,pow_zero] at hh
    exact hx.not_ge hh
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hz
  exact ⟨j,lt_of_not_ge (Nat.find_min hb (by omega : j < Nat.find hb)),
    by have h := Nat.find_spec hb; rw [hj] at h; exact h⟩

-- For one prime we use the whole progression, keeping the quotient odd.
private theorem root_unit {a m p : ℕ} (hpm : ¬p ∣ m) (hpa : p ∣ a)
    {b c : ℤ} (he : (m:ℤ)+b^2=a*c) : (b:ZMod p) ≠ 0 := by
  intro hn
  have hh : (m:ZMod p)+(b:ZMod p)^2=(a:ZMod p)*c := by
    have := congrArg (fun z : ℤ => (z:ZMod p)) he
    push_cast at this
    exact this
  rw [hn,(ZMod.natCast_eq_zero_iff a p).mpr hpa,zero_pow (by decide : 2 ≠ 0),
    zero_mul,add_zero] at hh
  exact hpm ((ZMod.natCast_eq_zero_iff m p).mp hh)

private theorem single_window {a m p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hpm : ¬p ∣ m) (hps : (p:ℝ) < Real.sqrt m) (hs : Squarefree m)
    (ht : IsTerm (p^2*m)) (ha : 0 < a) (ha2 : 2 ∣ a)
    (hal : (a:ℝ) < 2 * Real.sqrt m) (hau : 2*Real.sqrt m ≤ a*(p:ℝ))
    (halt : p ∣ a ∨ (5 ≤ p ∧ a ∣ 8))
    {b c : ℤ} (hc : (m:ℤ)+b^2=a*c) (hc2 : ¬2 ∣ c) : False := by
  let : Fact p.Prime := ⟨hp⟩
  let B := roots a (2*b) c p
  have hlin (h : p ∣ a) : B.card ≤ 1 := by
    apply root_linear hp
    · simpa using (ZMod.natCast_eq_zero_iff a p).mpr h
    · push_cast
      exact mul_ne_zero (nonzero_two hp3) (root_unit hpm h hc)
  have hh : B.card ≤ 2 := by
    apply root_bound hp
    intro h
    push_cast at h ⊢
    exact mul_ne_zero (nonzero_two hp3)
      (root_unit hpm ((ZMod.natCast_eq_zero_iff a p).mp h) hc)
  have hnn : B.card < p := by omega
  have hpp : (3:ℝ) ≤ p := by exact_mod_cast hp3
  have hww : ((B.card:ℝ)+1)^2 ≤ 2*(p:ℝ)-1 := by
    rcases halt with h|⟨h,_⟩
    · have h' : (B.card:ℝ) ≤ 1 := by exact_mod_cast hlin h
      nlinarith
    · have h' : (B.card:ℝ) ≤ 2 := by exact_mod_cast hh
      have h5 : (5:ℝ) ≤ p := by exact_mod_cast h
      nlinarith
  let s := Real.sqrt m
  have hs2 : s^2=m := Real.sq_sqrt (Nat.cast_nonneg _)
  have hn : 0 ≤ (2*s-a)*(2*(a:ℝ)*p-2*s-a) := by
    apply mul_nonneg (by dsimp [s];linarith only [hal] : 0 ≤ 2*s-a)
    have h := mul_le_mul_of_nonneg_left hpp (Nat.cast_nonneg a)
    change 2*s ≤ (a:ℝ)*p at hau
    linarith
  have hw : ((a:ℝ)*1*((B.card:ℝ)+1))^2 ≤ 4*((a:ℝ)*p*s-m) := by
    linarith only [mul_le_mul_of_nonneg_left hww (sq_nonneg (a:ℝ)),hs2,hn]
  obtain ⟨L,R,he,hwin⟩ := window b (m:=m) (f:=p) ha (by decide : 0<1)
    ((B.card:ℝ)+1) (by simpa using hw)
  obtain ⟨i,hi,hi'⟩ := sieve_one hp B L R B.card hnn le_rfl he.ge
  let x := b+a*(1:ℕ)*i
  let y := (a:ℤ)*i^2+2*b*i+c
  have heq : (m:ℤ)+x^2=a*y := by
    unfold x y
    push_cast
    linear_combination hc
  have hbound : (y:ℝ) ≤ p*s := hwin i hi y heq
  have hx : x ≠ 0 := by
    intro hx
    rcases halt with h|⟨_,h⟩
    · exact root_unit hpm h heq (by rw [hx,Int.cast_zero])
    rw [hx,zero_pow (by decide : 2 ≠ 0),add_zero] at heq
    have hdiv : a ∣ m := Int.natCast_dvd_natCast.mp ⟨y,heq⟩
    have hh := Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two
    have ha8 := Nat.le_of_dvd (by decide : 0<8) h
    have he2 : a=2 := by
      interval_cases a <;> omega
    rw [he2] at hau
    norm_num at hau
    linarith
  apply forbid ht hs hp.pos ha hx heq _ hbound
  · left
    refine ⟨?_,hal⟩
    intro h
    have hy : (2:ℤ) ∣ a*i^2+2*b*i :=
      dvd_add (dvd_mul_of_dvd_left (by exact_mod_cast ha2 : (2:ℤ) ∣ a) _)
        (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    exact hc2 ((dvd_add_right hy).mp h)
  · intro q hq
    have hq := (Nat.prime_dvd_prime_iff_eq (Nat.mem_primeFactors.mp hq).1 hp).mp (Nat.mem_primeFactors.mp hq).2.1
    subst q
    exact not_root hp hi'

private theorem single {m p : ℕ} (hm : 1000000 ≤ m) (hs : Squarefree m)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hpm : ¬p ∣ m) (hmin : p^4 ≤ p^2*m)
    (hsplit : ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0)
    (ht : IsTerm (p^2*m)) : False := by
  have hp0 := hp.pos
  have hps : (p:ℝ) < Real.sqrt m := by
    have hh : p^2 ≤ m := by
      apply le_of_mul_le_mul_left _ (pow_pos hp0 2)
      nlinarith only [hmin]
    have hh' : p^2 < m := lt_of_le_of_ne hh (fun e => hpm (e ▸ dvd_pow_self p (by decide : 2 ≠ 0)))
    exact (Real.lt_sqrt (Nat.cast_nonneg _)).mpr (by exact_mod_cast hh')
  have hs0 : 1000 ≤ Real.sqrt m := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
    exact_mod_cast hm
  obtain ⟨D,hD,hD8,h2,h8,x,hx⟩ := parity_choice hs
  have hd : (0:ℝ)<D := by exact_mod_cast hD
  have hd8 : (D:ℝ) ≤ 8 := by exact_mod_cast hD8
  obtain ⟨j,hj,hj'⟩ := powers_bracket hp.one_lt
    (show 1 < 2*Real.sqrt m / D by rw [lt_div_iff₀ hd];linarith)
  obtain ⟨t,h0,he⟩ := hsplit
  obtain ⟨b,_,hb⟩ := hit_lift hp hp3 h0 he j
  obtain ⟨r,c,hc,hc2⟩ := combine_odd hp hp3 hD h8 hx j hb
  apply single_window (a:=D*p^j) hp hp3 hpm hps hs ht (by positivity)
    (dvd_mul_of_dvd_left h2 _) _ _ _ (b:=r) (c:=c) (by push_cast;exact hc) hc2
  · push_cast
    rw [mul_comm]
    exact (lt_div_iff₀ hd).mp hj
  · push_cast
    rw [div_le_iff₀ hd,pow_succ] at hj'
    linarith
  · by_cases hz : j=0
    · subst j
      right
      rw [pow_zero,mul_one]
      refine ⟨?_,h8⟩
      rw [div_le_iff₀ hd,pow_one] at hj'
      by_contra! h
      have hh : (p:ℝ) ≤ 4 := by exact_mod_cast (show p≤4 by omega)
      nlinarith
    · exact Or.inl (dvd_mul_of_dvd_right (dvd_pow_self _ hz) _)

-- If f is large enough, the principal form itself supplies a long progression.
private theorem principal {m f : ℕ} (hm : 1000000 ≤ m ∨ 12 ≤ f.primeFactors.card)
    (hs : Squarefree m) (hf : Squarefree f) (hn : 2 ≤ f.primeFactors.card)
    (hS : ∀ p ∈ f.primeFactors, p.Prime ∧ 3 ≤ p)
    (ht : IsTerm (f^2*m)) (hlarge : 5*Real.sqrt m ≤ 2*f) : False := by
  let s := Real.sqrt m
  have hs2 : s^2=m := Real.sq_sqrt (Nat.cast_nonneg _)
  have hs1 : 1 ≤ s := by
    have h : (1:ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero hs.ne_zero
    have hh : 0 ≤ s := Real.sqrt_nonneg _
    nlinarith
  have hf0 : 0 < f := Nat.pos_of_ne_zero hf.ne_zero
  have hprod := Nat.prod_primeFactors_of_squarefree hf
  let w := Real.sqrt (f*s-m)
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  change 5*s ≤ 2*f at hlarge
  have hw2 : w^2=f*s-m := Real.sq_sqrt (by nlinarith)
  obtain ⟨L,R,he,hwin⟩ := window 0 (m:=m) (f:=f) (by decide : 0<1) (by decide : 0<2)
    w (by push_cast;change (1*2*w)^2 ≤ 4*(1*(f:ℝ)*s-m); linarith)
  have hW : 600*(f:ℝ) ≤ (R-L)^2 ∨ 12 ≤ f.primeFactors.card ∧
      9*(f:ℝ) ≤ 10*(R-L)^2 := by
    rw [he,hw2]
    rcases hm with hm|hm
    · left
      have hh : 1000 ≤ s := by
        have h : (1000000:ℝ) ≤ m := by exact_mod_cast hm
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg f : (0:ℝ)≤f)]
    · refine Or.inr ⟨hm,?_⟩
      have h100 : 100 ≤ f := by
        rw [← hprod]
        have hh : (3:ℕ)^12 ≤ 3^f.primeFactors.card := Nat.pow_le_pow_right (by decide) hm
        exact le_trans (by decide : 100 ≤ (3:ℕ)^12) (hh.trans (by
          rw [← prod_const]
          exact prod_le_prod (by intros;omega) (fun p hp => (hS p hp).2)))
      have hh : (100:ℝ) ≤ f := by exact_mod_cast h100
      nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (show 0 ≤ (f:ℝ)-s-1 by linarith)]
  let B := roots 4 0 m
  have hb (p : ℕ) (hp : p ∈ f.primeFactors) : (B p).card ≤ 2 := by
    have hp' := hS p hp
    let : Fact p.Prime := ⟨hp'.1⟩
    apply root_bound hp'.1
    intro h
    exfalso
    apply pow_ne_zero 2 (nonzero_two hp'.2)
    norm_num at h ⊢
    linear_combination h
  obtain ⟨i,hi,hi',hres⟩ := sieve_two B L R (by linarith) f.primeFactors hS
    hprod hn hb hW
  let x : ℤ := 0+(1:ℕ)*(2:ℕ)*i
  let y : ℤ := 4*i^2+0*i+m
  have heq : (m:ℤ)+x^2=(1:ℕ)*y := by dsimp [x,y];ring
  have hx : x ≠ 0 := by simp [x,hi]
  apply forbid ht hs hf0 (by decide : 0<1) hx heq _ (hwin i hi' y heq)
  · right
    refine ⟨?_,Or.inr ⟨rfl,?_⟩⟩
    · intro hd
      have hm4 : (4:ℤ) ∣ m := by
        have hy : (4:ℤ) ∣ 4*i^2+0*i := by simp
        exact (dvd_add_right hy).mp hd
      exact Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two
        (Int.natCast_dvd_natCast.mp hm4)
    · simp [x]
      omega
  · intro p hp
    exact not_root (hS p hp).1 (hres p hp)

-- Otherwise use a prime power, and avoid all but two primes by a single CRT shift.
private theorem several {m f p q : ℕ} (hs : Squarefree m) (hf : Squarefree f)
    (ht : IsTerm (f^2*m)) (hcop : Nat.Coprime f m)
    (hS : ∀ v ∈ f.primeFactors, v.Prime ∧ 3 ≤ v)
    (hp : p ∈ f.primeFactors) (hq : q ∈ f.primeFactors) (hpq : p < q) (hq5 : 5 ≤ q)
    (hsplit : ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0)
    (hsmall : 2*(f:ℝ) < 5*Real.sqrt m) : False := by
  let T := (f.primeFactors.erase p).erase q
  let d := ∏ v ∈ T, v
  have hsub : T ⊆ f.primeFactors := (erase_subset _ _).trans (erase_subset _ _)
  have hd0 : 0 < d := prod_pos (fun v hv => (hS v (hsub hv)).1.pos)
  have hfac : p*(q*d)=f := by
    have hh := Nat.prod_primeFactors_of_squarefree hf
    have hq' := mem_erase.mpr ⟨hpq.ne',hq⟩
    rw [← mul_prod_erase _ _ hp,← mul_prod_erase _ _ hq'] at hh
    exact hh
  have hp' := (hS p hp).1
  have hp3 := (hS p hp).2
  have hf0 := Nat.pos_of_ne_zero hf.ne_zero
  have hfr : (0:ℝ)<f := by exact_mod_cast hf0
  have hpr : (0:ℝ)<p := by exact_mod_cast hp'.pos
  have hdr : (1:ℝ) ≤ d := by exact_mod_cast hd0
  have hpm : ¬p ∣ m :=
    (hp'.coprime_iff_not_dvd.mp (hcop.coprime_dvd_left (Nat.mem_primeFactors.mp hp).2.1))
  let s := Real.sqrt m
  have hs2 : s^2=m := Real.sq_sqrt (Nat.cast_nonneg _)
  obtain ⟨j,hj,hj'⟩ := powers_bracket hp'.one_lt
    (show 1 < 5*s / (2*f) by rw [lt_div_iff₀ (by positivity)]; dsimp [s];linarith)
  let a := p^(j+1)
  have ha : 0 < a := pow_pos hp'.pos _
  have har : (0:ℝ)<a := by exact_mod_cast ha
  have hpa : p ∣ a := dvd_pow_self _ (by omega)
  have h1 : 5*s ≤ 2*f*(a:ℝ) := by
    rw [div_le_iff₀ (by positivity)] at hj'
    unfold a
    push_cast
    linarith
  have h2 : 2*(a:ℝ)*d < s := by
    have hfe : (p:ℝ)*(q*d) = f := by exact_mod_cast hfac
    have h3 : 2*(p:ℝ)^j*f < 5*s := by rw [lt_div_iff₀ (by positivity)] at hj;linarith
    rw [← hfe] at h3
    have hq' : (5:ℝ) ≤ q := by exact_mod_cast hq5
    have h4 := mul_le_mul_of_nonneg_left hq' (show 0 ≤ (a:ℝ)*d by positivity)
    dsimp [a] at h4 ⊢
    push_cast at h4 ⊢
    rw [pow_succ] at h4 ⊢
    linarith only [h3,h4]
  have h3 : 15*(d:ℝ) ≤ f := by
    have h4 : 15*d ≤ f := by
      rw [← hfac,← mul_assoc]
      exact Nat.mul_le_mul_right d (by nlinarith)
    exact_mod_cast h4
  have hw : ((a:ℝ)*2*(5*d))^2 ≤ 4*((a:ℝ)*f*s-m) := by
    have h4 := mul_le_mul_of_nonneg_left h3 har.le
    have h5 : 0 ≤ (s-2*a*d)*((a:ℝ)*f-s-2*a*d) := by
      apply mul_nonneg (by linarith) (by linarith)
    linarith only [hs2,h5,mul_le_mul_of_nonneg_right h4
      (show 0 ≤ (a:ℝ)*d by positivity),sq_nonneg ((a:ℝ)*d)]
  obtain ⟨t,h0,he⟩ := hsplit
  obtain ⟨b,_,hdiv⟩ := hit_lift hp' hp3 h0 he (j+1)
  have hdiv' : (a:ℤ) ∣ (m:ℤ)+b^2 := by dsimp [a];exact hdiv
  obtain ⟨u,hu⟩ := hdiv'
  have haodd : Odd a := (hp'.odd_of_ne_two (by omega)).pow
  have hex : ∃ x c : ℤ, (m:ℤ)+x^2=a*c ∧ 2 ∣ x := by
    by_cases h : 2 ∣ b
    · exact ⟨b,u,hu,h⟩
    have hodd : Odd (a:ℤ) := by exact_mod_cast haodd
    rw [Int.odd_iff] at hodd
    refine ⟨b+a,u+2*b+a,?_,by omega⟩
    linear_combination hu
  obtain ⟨x,c,hc,hx⟩ := hex
  let B := roots (4*(a:ℤ)) (4*x) c
  have hB (v : ℕ) (hv : v ∈ f.primeFactors) :
      ((4*(a:ℤ):ℤ):ZMod v) = 0 → ((4*x:ℤ):ZMod v) ≠ 0 := by
    have hv' := (hS v hv).1
    let : Fact v.Prime := ⟨hv'⟩
    have h4 : (4:ZMod v) ≠ 0 := by
      rw [show (4:ZMod v)=(2:ZMod v)^2 by ring]
      exact pow_ne_zero _ (nonzero_two (hS v hv).2)
    intro h
    push_cast at h ⊢
    have hva := (ZMod.natCast_eq_zero_iff a v).mp ((mul_eq_zero.mp h).resolve_left h4)
    have hvm : ¬v ∣ m :=
      hv'.coprime_iff_not_dvd.mp (hcop.coprime_dvd_left (Nat.mem_primeFactors.mp hv).2.1)
    exact mul_ne_zero h4 (root_unit hvm hva hc)
  have hbp : (B p).card ≤ 1 := by
    have hzero : ((4*(a:ℤ):ℤ):ZMod p)=0 := by
      push_cast
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr hpa,mul_zero]
    exact root_linear hp' hzero (hB p hp hzero)
  obtain ⟨L,R,he',hwin⟩ := window x (m:=m) (f:=f) ha (by decide : 0<2)
    (5*d) (by simpa using hw)
  obtain ⟨i,hi,hres⟩ := sieve_short B L R f.primeFactors hS
    (fun v hv => root_bound (hS v hv).1 (hB v hv)) hp hq hq5 hbp
    (by rw [he'];dsimp [d,T];push_cast;exact le_rfl)
  let X := x+(a:ℤ)*(2:ℕ)*i
  let Y := 4*(a:ℤ)*i^2+4*x*i+c
  have heq : (m:ℤ)+X^2=a*Y := by
    unfold X Y
    push_cast
    linear_combination hc
  have hx0 : X ≠ 0 := fun h => root_unit hpm hpa heq (by rw [h,Int.cast_zero])
  apply forbid ht hs hf0 ha hx0 heq _ (hwin i hi Y heq)
  · right
    refine ⟨?_, Or.inl (by change (a:ℝ)<s; nlinarith)⟩
    intro hy
    have hxx : (2:ℤ) ∣ X := dvd_add hx (dvd_mul_of_dvd_left (dvd_mul_left _ _) i)
    have hxx' : (4:ℤ) ∣ X^2 := by rw [sq]; exact mul_dvd_mul hxx hxx
    have hm4 : (4:ℤ) ∣ m := (dvd_add_left hxx').mp (heq ▸ dvd_mul_of_dvd_right hy _)
    exact Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two
      (Int.natCast_dvd_natCast.mp hm4)
  · intro v hv
    exact not_root (hS v hv).1 (hres v hv)

theorem no_square_factor {m f : ℕ} (hm : 1000000 ≤ m ∨ 12 ≤ f.primeFactors.card)
    (hsq_m : Squarefree m) (hsq_f : Squarefree f) (hf1 : 1 < f) (hf_odd : Odd f)
    (hcop : Nat.Coprime f m) (hmin : ∀ p : ℕ, p.Prime → p ∣ f → p ^ 4 ≤ f ^ 2 * m)
    (hsplit : ∀ p : ℕ, p.Prime → p ∣ f → ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0)
    (ht : IsTerm (f ^ 2 * m)) : False := by
  have hS (v : ℕ) (hv : v ∈ f.primeFactors) : v.Prime ∧ 3 ≤ v := by
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hv
    refine ⟨hp,?_⟩
    have := hp.two_le
    rw [Nat.odd_iff] at hf_odd
    by_contra! h
    have hv2 : v=2 := by omega
    subst v
    omega
  have hprod := Nat.prod_primeFactors_of_squarefree hsq_f
  by_cases hn : 2 ≤ f.primeFactors.card
  · by_cases hw : 5*Real.sqrt m ≤ 2*f
    · exact principal hm hsq_m hsq_f hn hS ht hw
    obtain ⟨p,hp,q,hq,hne⟩ := Finset.one_lt_card.mp hn
    have aux (p q : ℕ) (hp : p ∈ f.primeFactors) (hq : q ∈ f.primeFactors)
        (hpq : p < q) : False := by
      have hq5 : 5 ≤ q := by
        have h := (hS p hp).2
        have hh := (hS q hq).1.odd_of_ne_two (by omega)
        rw [Nat.odd_iff] at hh
        omega
      exact several hsq_m hsq_f ht hcop hS hp hq hpq hq5
        (hsplit p (hS p hp).1 (Nat.mem_primeFactors.mp hp).2.1) (lt_of_not_ge hw)
    rcases lt_or_gt_of_ne hne with h|h
    · exact aux p q hp hq h
    · exact aux q p hq hp h
  have hcard : f.primeFactors.card = 1 := by
    have hpos : 0 < f.primeFactors.card := by
      by_contra! hh
      have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hh)
      rw [he,prod_empty] at hprod
      omega
    omega
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hcard
  have hpp := hS p (by rw [hp];simp)
  rw [hp,prod_singleton] at hprod
  subst p
  apply single (hm.resolve_right (by omega)) hsq_m hpp.1 hpp.2
    (hpp.1.coprime_iff_not_dvd.mp hcop) (hmin f hpp.1 (dvd_refl _))
    (hsplit f hpp.1 (dvd_refl _)) ht

end
end A309129Fgt1

theorem OMA.solution : OMA.R_oeis_a309129_R3_H2_R1.H3 := by
  intro m f hgt hsq_m hsq_f hf1 hf_odd hcop hmin hsplit ht
  have hm := A309129SmallFgt1.large_or_twelve hgt hf1 hf_odd hcop ht
  exact A309129Fgt1.no_square_factor hm hsq_m hsq_f hf1 hf_odd hcop hmin hsplit ht
