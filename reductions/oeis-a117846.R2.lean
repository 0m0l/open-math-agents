import OMAStatements.S_oeis_a117846

-- Credit: @StarrySky123123
-- Source: https://oeis.org/A117846
/-!
# A logarithmic window test for the Cloitre recurrence

This reduction proves a sufficient trigger and checks the 68 listed
increments. Write b(k+1) = seqB n k. The quotient is at most (k+1)/2
when k+1 ≥ 2n. In a run of small remainders that quotient stays constant,
while the difference between the remainder and the quotient doubles.
Integrality then forces equality and hence a permanent arithmetic tail.

A separate finite computation suggests H1 and H2. They divide the first
25 million seeds at b(2000001). The late states are encoded by offsets
from 999000000000. Equality at a checkpoint suffices to share every
later step. The two large finite checks are open hypotheses in this Lean file.
H3 covers the remaining seeds.
-/

namespace OMA.R_oeis_a117846_R2

open OMA.S_oeis_a117846

/-- A single point on the line of slope d certifies every later value. -/
theorem line {n m d : ℕ} (hd : d < m+1) (h : seqB n m = (m+2)*d) :
    ∀ k ≥ m, seqB n k = (k+2)*d := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ k hk ih =>
    have rem : ((k+2)*d) % (k+1) = d := by
      rw [show (k+2)*d = d+(k+1)*d by ring, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    simp only [seqB,ih,rem]
    ring

/-- Up to time k, the sum of the possible remainders is at most k(k+1)/2. -/
private theorem ceiling (n k : ℕ) :
    2*seqB n k ≤ 2*(2*n-1) + k*(k+1) := by
  induction k with
  | zero => simp [seqB]
  | succ k ih =>
    have hr := Nat.mod_lt (seqB n k) (Nat.succ_pos k)
    rw [seqB]
    nlinarith

/-- Two consecutive small remainders prevent a change of quotient. -/
private theorem next_small {u v a b q t : ℕ}
    (hu : u = t*q+a) (hv : v=u+a) (hb : b=v%(t+1))
    (left : 2*a < t+1) (right : b+q < t+1) :
    v=(t+1)*q+b ∧ 2*a=b+q := by
  have lo : v+q = (t+1)*q+2*a := by nlinarith
  have hi : v+q = (t+1)*(v/(t+1))+(b+q) := by
    rw [hb,←Nat.add_assoc,Nat.div_add_mod]
  have eq1 : (v+q)/(t+1) = q :=
    Nat.div_eq_of_lt_le (by nlinarith only [lo]) (by nlinarith only [lo,left])
  have eq2 : (v+q)/(t+1) = v/(t+1) :=
    Nat.div_eq_of_lt_le (by nlinarith only [hi]) (by nlinarith only [hi,right])
  rw [← (eq1.symm.trans eq2)] at hi
  omega

/-- An exact, logarithmic-length test: once k+1 is at least 2n, a block
of L+1 increments all smaller than half the starting modulus, with
2^L ≥ k+1, implies that the entire tail is already arithmetic. -/
theorem quiet {n k L : ℕ} (late : 2*n ≤ k+1) (wide : k+1 ≤ 2^L)
    (small : ∀ i ≤ L, 2*(seqB n (k+i) % (k+i+1)) < k+1) :
    ∃ d, d < k+1 ∧ seqB n k = (k+2)*d := by
  let q := seqB n k / (k+1)
  let a (i : ℕ) := seqB n (k+i) % (k+i+1)
  have qsmall : 2*q ≤ k+1 := by
    have h : (k+1)*q ≤ seqB n k := Nat.mul_div_le _ _
    have top := ceiling n k
    have t : 2*n-1 < k+1 := by omega
    by_contra! big
    nlinarith [Nat.mul_le_mul_left (k+1) (show k+2 ≤ 2*q by omega)]
  have s (i) (hi : i ≤ L) : 2*a i < k+1 := small i hi
  have law (i : ℕ) (hi : i ≤ L) :
      seqB n (k+i)=(k+i+1)*q+a i ∧ a i+2^i*q=q+2^i*a 0 := by
    induction i with
    | zero =>
      exact ⟨(Nat.div_add_mod (seqB n k) (k+1)).symm,by simp [Nat.add_comm]⟩
    | succ i ih =>
      have prev := ih (by omega)
      have f := s i (by omega)
      have g := s (i+1) hi
      have step : seqB n (k+(i+1))=seqB n (k+i)+a i := by
        rw [←Nat.add_assoc,seqB]
      obtain ⟨eq,recurr⟩ := next_small prev.1 step (b:=a (i+1)) rfl (by omega) (by omega)
      refine ⟨eq,?_⟩
      rw [pow_succ]
      nlinarith only [prev.2,recurr]
  have fin := (law L le_rfl).2
  have last := s L le_rfl
  have first : a 0=q := by
    rcases lt_trichotomy (a 0) q with h|h|h
    · nlinarith [Nat.mul_le_mul_left (2^L) (show a 0+1 ≤ q by omega)]
    · exact h
    · nlinarith [Nat.mul_le_mul_left (2^L) (show q+1 ≤ a 0 by omega)]
  refine ⟨q,by omega,?_⟩
  have h := (law 0 (by omega)).1
  rw [first,Nat.add_zero] at h
  nlinarith only [h]

/- The first 68 increments are certified unconditionally, in the
order of the OEIS data. The table is checked against the recurrence. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem initial : ∀ i < 68,
    let d := ([97,1,2,2,316,2,3,3,3,4,12,4,4,12,11,11,316,11,316,316,6,316,316,316,316,97,316,316,13,316,13,13,13,13,8,13,13,12,13,13,13,13,13,13,14,14,316,14,316,316,316,97,9,97,97,13,10,10,11,10,14,11,12,12,97,12,97,132] : List ℕ).getD i 0
    d < 1241 ∧ seqB (i+1) 1240 = 1242*d := by
  decide +kernel

/-- For the finite middle range, either the orbit has settled by b(2000001)
or it is at one of the following checkpoint values (stored as offsets). -/
def H1 : Prop := ∀ n : ℕ, 69 ≤ n → n ≤ 25000000 →
  (∃ d : ℕ, d < 2000001 ∧ seqB n 2000000 = 2000002*d) ∨
    ∃ v ∈ ([40887646,191856140,245844788,258471322,272471336,276095850,342322734,347818664,349072026,351072028,
    354322746,355072032,356322748,358322750,388315172,390315174,406315190,426449830,501865268,535456982,
    545402976,567399726,567628534,569399728,569628536,571399730,578246678,580246680,581160828,582246682,
    586046718,592449996,603333808,681289062,683289064,687901924,707289088,766756652,773687092,775687094,
    777846776,791751020,812706956,824706968,830315614,836315620,867333264,884015074,901505370,905416742,
    907416744,909416746,947282176,949282178,950308876,952308878,971374570,972308898,975374574,979374578,
    987413834,994918018,1004110338,1006110340,1011385456,1011980976,1018142320,1024918048,1028434466,1030434468,
    1032142334,1044298634,1048434486,1092918116,1094918118,1096434534,1097934854,1098434536,1121397654,1123397656,
    1127612596,1141433900,1167030884,1183030900,1187074136,1196944586,1198944588,1201649104,1208731156,1213459858,
    1227662690,1229222154,1234115474,1237718530,1244115484,1257662720,1262334918,1269737324,1281030998,1308487634,
    1316224096,1342844140,1352713222,1404788784,1493628148,1494155300,1496155302,1502961438,1530700888,1532700890,
    1540928088,1568335224,1595628250,1602834050,1605999132,1606834054,1608834056,1627780368,1675337440,1704721094,
    1752114188,1756920700,1758920702,1775951556,1797913338] : List ℕ), seqB n 2000000 = 999000000000 + v

/-- Continue each of the 125 distinct checkpoint states just once. -/
def H2 : Prop := ∀ v ∈ ([40887646,191856140,245844788,258471322,272471336,276095850,342322734,347818664,349072026,351072028,
    354322746,355072032,356322748,358322750,388315172,390315174,406315190,426449830,501865268,535456982,
    545402976,567399726,567628534,569399728,569628536,571399730,578246678,580246680,581160828,582246682,
    586046718,592449996,603333808,681289062,683289064,687901924,707289088,766756652,773687092,775687094,
    777846776,791751020,812706956,824706968,830315614,836315620,867333264,884015074,901505370,905416742,
    907416744,909416746,947282176,949282178,950308876,952308878,971374570,972308898,975374574,979374578,
    987413834,994918018,1004110338,1006110340,1011385456,1011980976,1018142320,1024918048,1028434466,1030434468,
    1032142334,1044298634,1048434486,1092918116,1094918118,1096434534,1097934854,1098434536,1121397654,1123397656,
    1127612596,1141433900,1167030884,1183030900,1187074136,1196944586,1198944588,1201649104,1208731156,1213459858,
    1227662690,1229222154,1234115474,1237718530,1244115484,1257662720,1262334918,1269737324,1281030998,1308487634,
    1316224096,1342844140,1352713222,1404788784,1493628148,1494155300,1496155302,1502961438,1530700888,1532700890,
    1540928088,1568335224,1595628250,1602834050,1605999132,1606834054,1608834056,1627780368,1675337440,1704721094,
    1752114188,1756920700,1758920702,1775951556,1797913338] : List ℕ),
  ∀ y : ℕ → ℕ, y 0 = 999000000000 + v →
    (∀ i, y (i+1) = y i + y i % (2000001+i)) →
    ∃ j d : ℕ, 2000001+j ≤ 16314376701 ∧ d < 2000001+j ∧ y j = (2000002+j)*d

/-- On the unbounded range it suffices to find a single short interval
of small increments. The length grows logarithmically with the start. -/
def H3 : Prop := ∀ n : ℕ, 25000000 < n → ∃ k L : ℕ,
  2*n ≤ k+1 ∧ k+1 ≤ 2^L ∧ ∀ i ≤ L, 2*(seqB n (k+i) % (k+i+1)) < k+1

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a117846.main := by
  intro front resume long n hn
  suffices ∃ m d, d < m+1 ∧ seqB n m = (m+2)*d by
    obtain ⟨m,d,hd,hit⟩ := this
    have l := line hd hit
    refine ⟨m,d,fun k hk => ?_⟩
    rw [l _ (by omega),l _ hk]
    ring
  by_cases early : n ≤ 68
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact ⟨1240,_,initial i (by omega)⟩
  by_cases mid : n ≤ 25000000
  · rcases front n (by omega) mid with h | ⟨v,hv,hx⟩
    · exact ⟨2000000,h⟩
    let y (i : ℕ) := seqB n (2000000+i)
    have recY (i : ℕ) : y (i+1) = y i + y i % (2000001+i) := by
      dsimp [y]
      rw [← Nat.add_assoc,seqB,show 2000001+i = 2000000+i+1 by omega]
    obtain ⟨j,d,_,lt,eq⟩ := resume v hv y hx recY
    refine ⟨2000000+j,d,by omega,?_⟩
    rw [show 2000000+j+2 = 2000002+j by omega]
    exact eq
  · obtain ⟨k,L,late,wide,small⟩ := long n (by omega)
    exact ⟨k,quiet (n:=n) (k:=k) (L:=L) late wide small⟩

end OMA.R_oeis_a117846_R2
