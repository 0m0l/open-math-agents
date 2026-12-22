import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1

/-!
# Proof of `R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2`: No `[4, 5, 7]` 2-Factor Snarks

We show that no 3-regular, triangle-free, cyclically 4-edge-connected, non-3-edge-colorable graph
on 16 vertices admits a `[4, 5, 7]` 2-factor, proving `False` and hence the short cycle cover
goal vacuously.
-/

namespace Snark457

open Finset SimpleGraph

/- ### 1. Concrete `[4, 5, 7]` 2-factor on `Fin 16`, `Vec18` state, and certificate checker -/

structure V3 (α : Type) where
  a : α
  b : α
  c : α

abbrev Vec18 := V3 (V3 Nat) × V3 (V3 Nat)

def get3 {α : Type} (v : V3 α) : Nat → α
  | 0 => v.a
  | 1 => v.b
  | _ => v.c

def set3 {α : Type} (v : V3 α) : Nat → α → V3 α
  | 0, x => ⟨x, v.b, v.c⟩
  | 1, x => ⟨v.a, x, v.c⟩
  | _, x => ⟨v.a, v.b, x⟩

def getAt (m : Vec18) (x : Nat) : Nat :=
  if Nat.blt x 9 then
    get3 (get3 m.1 (x / 3)) (x % 3)
  else
    let r := x - 9
    get3 (get3 m.2 (r / 3)) (r % 3)

def setAt (m : Vec18) (x v : Nat) : Vec18 :=
  if Nat.blt x 9 then
    let q := x / 3
    let row := get3 m.1 q
    (set3 m.1 q (set3 row (x % 3) v), m.2)
  else
    let r := x - 9
    let q := r / 3
    let row := get3 m.2 q
    (m.1, set3 m.2 q (set3 row (r % 3) v))

def setPair (m : Vec18) (u v : Nat) : Vec18 :=
  setAt (setAt m u v) v u

def mEmpty : Vec18 :=
  let r : V3 Nat := ⟨16, 16, 16⟩
  let h : V3 (V3 Nat) := ⟨r, r, r⟩
  (h, h)

def m0 : Vec18 := setPair mEmpty 0 4

def prevF (x : Nat) : Nat :=
  if Nat.blt x 4 then (if x == 0 then 3 else x - 1)
  else if Nat.blt x 9 then (if x == 4 then 8 else x - 1)
  else (if x == 9 then 15 else x - 1)

def nextF (x : Nat) : Nat :=
  if Nat.blt x 4 then (if x == 3 then 0 else x + 1)
  else if Nat.blt x 9 then (if x == 8 then 4 else x + 1)
  else (if x == 15 then 9 else x + 1)

def adjFB (x y : Nat) : Bool :=
  y == prevF x || y == nextF x

def forbidB (x y : Nat) : Bool :=
  x == y || adjFB x y || adjFB (prevF x) y || adjFB (nextF x) y ||
  (Nat.ble 4 x && Nat.blt x 9 && Nat.ble 4 y && Nat.blt y 9)

def createsCrossBC (m : Vec18) (u v : Nat) : Bool :=
  if Nat.ble 4 u && Nat.blt u 9 && Nat.ble 9 v then
    let a0 := getAt m (prevF u)
    let b0 := getAt m (nextF u)
    (Nat.ble 9 a0 && Nat.blt a0 16 && (a0 == prevF v || a0 == nextF v)) ||
    (Nat.ble 9 b0 && Nat.blt b0 16 && (b0 == prevF v || b0 == nextF v))
  else if Nat.ble 4 v && Nat.blt v 9 && Nat.ble 9 u then
    let a0 := getAt m (prevF v)
    let b0 := getAt m (nextF v)
    (Nat.ble 9 a0 && Nat.blt a0 16 && (a0 == prevF u || a0 == nextF u)) ||
    (Nat.ble 9 b0 && Nat.blt b0 16 && (b0 == prevF u || b0 == nextF u))
  else false

def countCrossCPossible (m : Vec18) : Nat :=
  let c (u : Nat) : Nat :=
    let mu := getAt m u
    if mu == 16 || Nat.blt mu 9 then 1 else 0
  c 9 + c 10 + c 11 + c 12 + c 13 + c 14 + c 15

def pow3 : Nat → Nat
  | 0 => 14348907
  | 1 => 4782969
  | 2 => 1594323
  | 3 => 531441
  | 4 => 177147
  | 5 => 59049
  | 6 => 19683
  | 7 => 6561
  | 8 => 2187
  | 9 => 729
  | 10 => 243
  | 11 => 81
  | 12 => 27
  | 13 => 9
  | 14 => 3
  | _ => 1

def evalChoice (m : Vec18) (p x : Nat) : Nat :=
  let t := (p / pow3 x) % 3
  if t == 0 then prevF x else if t == 1 then nextF x else getAt m x

def checkMatchAt (m : Vec18) (p1 p2 x : Nat) : Bool :=
  let y1 := evalChoice m p1 x
  let y2 := evalChoice m p2 x
  Nat.blt y1 16 && Nat.blt y2 16 &&
    !(y1 == x) && !(y2 == x) && !(y1 == y2) &&
    evalChoice m p1 y1 == x && evalChoice m p2 y2 == x

def checkMatchPair (m : Vec18) (p1 p2 : Nat) : Bool :=
  checkMatchAt m p1 p2 0 && checkMatchAt m p1 p2 1 && checkMatchAt m p1 p2 2 && checkMatchAt m p1 p2 3 && checkMatchAt m p1 p2 4 && checkMatchAt m p1 p2 5 && checkMatchAt m p1 p2 6 && checkMatchAt m p1 p2 7 && checkMatchAt m p1 p2 8 && checkMatchAt m p1 p2 9 && checkMatchAt m p1 p2 10 && checkMatchAt m p1 p2 11 && checkMatchAt m p1 p2 12 && checkMatchAt m p1 p2 13 && checkMatchAt m p1 p2 14 && checkMatchAt m p1 p2 15

def pow2 : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 16
  | 5 => 32
  | 6 => 64
  | 7 => 128
  | 8 => 256
  | 9 => 512
  | 10 => 1024
  | 11 => 2048
  | 12 => 4096
  | 13 => 8192
  | 14 => 16384
  | _ => 32768

def bitB (mask x : Nat) : Bool := (mask / pow2 x) % 2 == 1

def allAssigned (m : Vec18) : Bool :=
  Nat.blt (getAt m 0) 16 && Nat.blt (getAt m 1) 16 && Nat.blt (getAt m 2) 16 && Nat.blt (getAt m 3) 16 && Nat.blt (getAt m 4) 16 && Nat.blt (getAt m 5) 16 && Nat.blt (getAt m 6) 16 && Nat.blt (getAt m 7) 16 && Nat.blt (getAt m 8) 16 && Nat.blt (getAt m 9) 16 && Nat.blt (getAt m 10) 16 && Nat.blt (getAt m 11) 16 && Nat.blt (getAt m 12) 16 && Nat.blt (getAt m 13) 16 && Nat.blt (getAt m 14) 16 && Nat.blt (getAt m 15) 16

def checkCutAt (m : Vec18) (mask x : Nat) : Nat :=
  (if bitB mask x != bitB mask (nextF x) then 1 else 0) +
  (if bitB mask x && !(bitB mask (getAt m x)) then 1 else 0)

def checkCutSum (m : Vec18) (mask : Nat) : Nat :=
  checkCutAt m mask 0 + checkCutAt m mask 1 + checkCutAt m mask 2 + checkCutAt m mask 3 + checkCutAt m mask 4 + checkCutAt m mask 5 + checkCutAt m mask 6 + checkCutAt m mask 7 + checkCutAt m mask 8 + checkCutAt m mask 9 + checkCutAt m mask 10 + checkCutAt m mask 11 + checkCutAt m mask 12 + checkCutAt m mask 13 + checkCutAt m mask 14 + checkCutAt m mask 15

def checkCut (m : Vec18) (mask : Nat) : Bool :=
  allAssigned m &&
  bitB mask 0 && bitB mask 1 && bitB mask 2 && bitB mask 3 &&
  !(bitB mask 4) && !(bitB mask 5) && !(bitB mask 6) && !(bitB mask 7) && !(bitB mask 8) &&
  Nat.blt (checkCutSum m mask) 4

def isCand (m : Vec18) (u v : Nat) : Bool :=
  !(forbidB u v) && getAt m v == 16 && !(createsCrossBC m u v)

def validCands (m : Vec18) (u : Nat) : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15].filter (isCand m u)

inductive Cert where
  | C : Cert
  | M : Nat → Nat → Cert
  | CUT : Nat → Cert
  | B : Nat → List Cert → Cert

open Cert

def checkCert : Vec18 → Cert → Bool
  | m, C => Nat.blt (countCrossCPossible m) 5
  | m, M p1 p2 => checkMatchPair m p1 p2
  | m, CUT mask => checkCut m mask
  | m, B u cs =>
    Nat.blt u 16 && getAt m u == 16 &&
      checkChildren m u (validCands m u) cs
where
  checkChildren (m : Vec18) (u : Nat) : List Nat → List Cert → Bool
    | [], [] => true
    | v :: vs, c :: cs => checkCert (setPair m u v) c && checkChildren m u vs cs
    | _, _ => false

def cert1 : Cert :=
(B 12 [
  (B 5 [
    (B 13 [
      (M 18740710 5538315),
      (B 14 [
        (B 6 [(M 16167225 5389360), (M 16167125 13362159)]),
        (B 6 [(M 16166986 5389599), (M 16167125 13362159)])]),
      (B 7 [(M 16018165 13489005), (B 10 [(M 16018509 5516206)]), (M 16018409 13489005)]),
      (M 40280025 18740710)]),
    (M 40279710 5454955),
    (B 6 [
      (M 5455299 18823816),
      (B 7 [(M 5538315 18675100), (M 16018165 13510875), (M 16167135 13362149)]),
      (B 7 [(B 15 [(M 34975325 16166581)]), (B 13 [(M 18823831 5455299), (M 16145265 5487865)])]),
      (M 16084119 13510865)]),
    (B 6 [
      (M 5455209 18823816),
      (M 16166881 13427769),
      (B 7 [(M 5538405 18675100), (B 15 [(M 18824465 5389045)]), (M 16167225 13362149)]),
      (M 16167125 13427769)]),
    (B 6 [
      (B 10 [(B 11 [(M 18824465 5454655)]), (M 5516191 40279710), (M 5454655 40280025)]),
      (B 7 [
        (B 13 [(M 18675100 5516445)]),
        (M 16166881 13362159),
        (B 11 [(M 35062666 16018409), (M 16145355 13362149)])]),
      (B 7 [
        (M 5538405 18675100),
        (B 10 [(M 18824221 5389599), (M 16145011 13362159)]),
        (M 16167225 13362149)])]),
    (M 40279710 5455199)]),
  (B 5 [
    (B 13 [
      (M 18740710 5538315),
      (B 14 [
        (B 6 [(M 16167225 5389360), (M 16167125 13427724)]),
        (B 6 [(M 16166986 5389599), (M 16167125 13427724)])]),
      (M 34963876 16145265),
      (M 40280025 18740710)]),
    (M 5454955 40279710),
    (M 34963876 16084119),
    (M 34963876 16084029),
    (B 6 [
      (B 10 [(M 13510830 16018165), (M 5516191 40279710), (M 16083475 13511145)]),
      (B 7 [
        (M 16166881 13362114),
        (M 5487775 40279710),
        (B 11 [(M 13511235 16018409), (M 34963876 16145355)])]),
      (B 7 [
        (M 5538405 18675100),
        (B 10 [(M 18824221 5389599), (M 5516191 40279710)]),
        (M 34963876 16116929)])]),
    (M 5455199 40279710)]),
  (B 6 [
    (B 13 [
      (M 5454685 18824340),
      (B 10 [(M 34964146 13460574), (M 16145011 13460574), (M 16018180 13510830)]),
      (B 10 [(M 40356300 18824086), (M 16018165 13510830), (M 40279710 5516206)]),
      (M 16083505 13511145)]),
    (B 13 [(M 5454685 18824340), (M 35062291 16018419), (M 35062291 16145265), (M 5454685 40280025)]),
    (B 13 [
      (M 16166881 13427769),
      (M 34964400 16083505),
      (B 14 [
        (B 3 [(M 18801916 5389599), (M 18824191 5389599), (B 8 [(CUT 49679)])]),
        (B 2 [(M 18801916 5389599), (M 18824191 5389599), (B 8 [(CUT 49679)])]),
        (M 5538166 16018419)]),
      (M 5538061 40356300)]),
    (B 7 [
      (B 10 [(B 13 [(M 16166581 42948165)]), (M 16145011 13362114), (M 16166581 13362429)]),
      (B 10 [(B 13 [(M 16166581 34975335)]), (M 5516191 40279710), (M 5454685 40280025)]),
      (B 11 [
        (B 13 [(M 5537761 18741369), (M 40279710 5549011)]),
        (M 34964490 16083505),
        (M 5538410 16018165)]),
      (B 10 [
        (B 13 [(M 18824101 5389689), (B 3 [(CUT 34319)])]),
        (B 13 [(M 18824101 5389689), (B 2 [(CUT 34319)])]),
        (M 5538076 16018509)])]),
    (B 7 [
      (M 16167125 13362114),
      (B 11 [(M 40279710 18774164), (M 34975425 16083505), (M 5538410 16083505)]),
      (B 11 [(M 16167125 13362519), (M 34964490 16083505), (M 5538305 16018270)]),
      (M 5389689 40378160),
      (M 5389599 40378160)])]),
  (B 13 [
    (B 5 [
      (M 18741234 5537791),
      (M 16166611 13428039),
      (B 7 [(M 5537791 18675624), (M 16166611 13362429), (M 16018409 13510875)]),
      (M 16084019 13510875)]),
    (B 5 [(M 18741234 5537791), (M 5454955 40279710), (M 34964400 16083475), (M 5455199 40279710)]),
    (B 7 [
      (B 10 [(M 16166611 42948165), (M 16083775 13521810), (M 16145026 13362114)]),
      (M 34975335 16166611),
      (M 5537791 40290960),
      (B 11 [
        (B 3 [(M 18741324 5537791), (B 5 [(CUT 3599)]), (M 5537791 18675719)]),
        (B 2 [(M 18741324 5537791), (B 5 [(CUT 3599)]), (M 16145265 13362119)]),
        (M 5537791 16018514)])]),
    (B 5 [
      (M 16166611 13428039),
      (B 7 [
        (M 16166611 13362429),
        (B 8 [(M 16017865 13489275), (M 5516535 16018180)]),
        (B 8 [(M 13488960 16018409), (M 35041035 16166611)])]),
      (M 5454655 40280025),
      (M 5455199 40279710)])]),
  (B 13 [
    (B 6 [
      (M 18824340 5389075),
      (M 16166881 13362159),
      (B 5 [
        (M 5537761 18741234),
        (M 16166581 13428039),
        (B 10 [(M 18824101 5455299), (M 16145011 13362159)])]),
      (M 16167125 13362159)]),
    (B 6 [
      (M 18824340 5389075),
      (B 5 [(M 16166881 13427724), (M 34964400 16083475), (M 5455199 40279710)]),
      (B 5 [
        (M 5537761 18741234),
        (M 5454955 40279710),
        (B 10 [(M 18824101 5455299), (M 5516191 40279710)])]),
      (B 5 [(M 16167125 13427724), (M 5454955 40279710), (M 5488139 40279710)])]),
    (B 6 [
      (B 10 [(M 43035645 16017895), (M 16145011 13460574), (M 16083790 13510830)]),
      (M 35062815 16017895),
      (M 5389075 40378440),
      (B 11 [
        (B 3 [(M 18802560 5389075), (B 8 [(CUT 3599)]), (M 18824435 5389075)]),
        (B 2 [(M 18802560 5389075), (B 8 [(CUT 3599)]), (M 18824435 5389075)]),
        (M 5538410 16017895)])]),
    (B 6 [
      (M 16017895 13511145),
      (B 8 [(M 13489275 16017895), (M 5515891 40280025), (M 5516435 40279710)]),
      (B 5 [
        (M 16166581 13428039),
        (B 8 [(M 16017895 13489275), (M 35040935 16166581)]),
        (M 5538076 16084119)]),
      (B 5 [
        (M 16167125 13427724),
        (B 8 [(M 43013460 16167125), (M 35040391 16167125)]),
        (M 5488139 40279710)])])]),
  (B 7 [
    (B 13 [
      (M 5515921 18675624),
      (B 10 [(M 18675370 40356300), (M 16166881 13362114), (M 40279710 5454970)]),
      (B 10 [(M 13521810 34964146), (M 16144741 13460844), (M 16166896 13362114)]),
      (M 16144741 13362429)]),
    (B 13 [(M 5515921 18675624), (M 34974811 16084029), (M 34974811 16167135), (M 5515921 40280025)]),
    (B 13 [
      (M 16144741 13362429),
      (M 34964400 16144741),
      (M 5389345 40356300),
      (B 14 [
        (B 3 [(M 16144741 35062815), (M 5538315 18675475), (B 5 [(CUT 49679)])]),
        (B 2 [(M 18740680 5538315), (M 16144741 13362519), (B 5 [(CUT 49679)])]),
        (M 5538315 16018270)])]),
    (B 6 [
      (B 10 [(B 13 [(M 16144741 43035645)]), (M 16083775 13510830), (M 16017865 13511145)]),
      (B 10 [(B 13 [(M 16144741 35062815)]), (M 5454955 40279710), (M 5515921 40280025)]),
      (B 11 [
        (B 13 [(M 18802605 5389045), (M 40356300 5538061)]),
        (M 34964490 16144741),
        (M 5516570 16017865)]),
      (B 10 [
        (B 13 [(M 5538405 18675385), (B 3 [(CUT 34319)])]),
        (B 13 [(M 5538405 18675385), (B 2 [(CUT 34319)])]),
        (M 5538405 16018180)])]),
    (B 6 [
      (M 16018409 13510830),
      (B 11 [(M 18824430 40290680), (M 35062905 16144741), (M 5515921 16018514)]),
      (B 11 [(M 16018409 13511235), (M 34964490 16144741), (M 5515921 16018514)]),
      (M 5538405 40290680),
      (M 5538315 40290680)])]),
  (B 5 [
    (B 6 [
      (B 11 [(M 40279710 18774164), (M 5516535 40279745), C]),
      (M 16166881 13427724),
      (M 16167225 13427759),
      (M 16167135 13427759),
      (B 7 [(B 11 [(M 5516570 18773485)]), (B 11 [(M 5537761 18741359)]), (M 16166581 5389724)])]),
    (B 6 [
      (B 11 [(M 13510830 16018544), (M 5516535 40279745), C]),
      (B 7 [
        (M 16166881 13362114),
        (B 8 [(M 13488995 16018419), (M 35041035 16166881)]),
        (B 13 [(M 16166881 13362164)])]),
      (B 7 [
        (M 16167225 13362149),
        (B 8 [(M 16018419 13488995), (M 35040691 16167225)]),
        (M 5538440 16017865)]),
      (B 7 [
        (M 16167135 13362149),
        (B 8 [(M 13488995 35062815), (M 35040391 16167135)]),
        (B 8 [(M 16018509 13488995), (M 5515891 16018544)])]),
      (B 7 [(B 11 [(M 16145390 35062261)]), (B 11 [(M 16166581 13362554)]), (M 5537761 16018544)])]),
    (M 5454955 40279710),
    (M 5455299 40279745),
    (M 5455209 40279745),
    (B 6 [
      (B 11 [(M 5454655 18824465), (M 16018509 13510865), (M 40279710 5516570)]),
      (B 11 [(M 5454655 18824465), (M 35062261 16018544), (M 35062261 16145390)]),
      (B 7 [
        (M 16166881 13362114),
        (B 11 [(M 5538061 18675714), (M 34975425 16166881)]),
        (M 5487775 40279710)]),
      (M 5538440 16083475)])])])

def cert2 : Cert :=
(B 12 [
  (B 5 [
    (B 13 [
      (B 7 [(M 13510875 16018165), (B 10 [(M 16167135 5389450)]), (M 16167135 13362149)]),
      (B 14 [
        (B 6 [(M 16167225 5389360), (M 16167125 13362159)]),
        (B 6 [(M 16166986 5389599), (M 16167125 13362159)])]),
      (M 40278286 5516445),
      (M 40278286 18742449)]),
    (B 6 [
      (M 5454955 18825240),
      (M 16083775 13510875),
      (B 7 [(B 13 [(M 16166581 34975335)]), (B 13 [(M 5537761 18742449), (M 16145265 5487865)])]),
      (B 7 [(M 5538305 18676524), (M 16018509 13510865), (M 16167125 13362159)])]),
    (M 40278286 5455299),
    (M 40278286 5455209),
    (B 6 [
      (B 10 [(M 18825240 5389345), (B 11 [(M 5455304 40278286)]), (M 5454655 18825555)]),
      (B 7 [
        (M 5538061 18676524),
        (M 16166881 13362159),
        (B 11 [(M 18825645 5389589), (M 16145355 13362149)])]),
      (B 7 [
        (B 15 [(M 34975325 16083475)]),
        (B 10 [(M 35062666 16018419), (M 16145011 13362159)]),
        (M 16167225 13362149)])]),
    (B 6 [
      (M 5455199 18825240),
      (B 7 [(M 5538061 18676524), (M 16166881 13362159), (B 13 [(M 18825555 5389045)])]),
      (M 16167225 13427759),
      (M 16167135 13427759)])]),
  (B 5 [
    (B 13 [
      (B 7 [(M 18825285 5389345), (B 10 [(M 16167135 5389450)]), (M 18825285 5389589)]),
      (B 14 [
        (B 6 [(M 16167225 5389360), (M 18825275 5389599)]),
        (B 6 [(M 16166986 5389599), (M 18825275 5389599)])]),
      (M 34963876 16145265),
      (M 34963876 13428039)]),
    (B 6 [
      (M 16083775 13510830),
      (M 18825285 5454955),
      (B 7 [(B 13 [(M 5537761 40289745)]), (B 13 [(M 16166581 13428039), (M 16145265 5487865)])]),
      (B 7 [(M 16167125 13362114), (M 18825275 5389689), (M 18825275 5389599)])]),
    (M 16084119 34963876),
    (M 16084029 34963876),
    (B 6 [
      (B 10 [(M 13510830 16018165), (B 11 [(M 16084124 34963876)]), (M 16083475 13511145)]),
      (B 7 [
        (M 16166881 13362114),
        (M 18676569 5538061),
        (B 11 [(M 13511235 16018409), (M 18836615 5454655)])]),
      (B 7 [
        (B 15 [(M 40289735 5454655)]),
        (B 10 [(M 40377076 18676569), (M 18836625 5454655)]),
        (M 18676559 5538405)])]),
    (B 6 [
      (M 16084019 13510830),
      (B 7 [(M 16166881 13362114), (M 18676569 5538061), (B 13 [(M 13511145 16017865)])]),
      (M 18742169 5538405),
      (M 18825285 5455199)])]),
  (B 6 [
    (B 13 [(M 16083505 34964400), (M 40376701 5389599), (M 40376701 5516445), (M 16083505 13511145)]),
    (B 13 [(M 5454685 40278810), (M 16018419 35062291), (M 16145265 35062291), (M 18825555 5454685)]),
    (B 13 [
      (M 16166881 13427769),
      (M 18825555 5454685),
      (B 14 [
        (B 3 [(M 16083505 34975335), (M 18825645 5454685), (B 8 [(CUT 49679)])]),
        (B 1 [(M 5454685 40289745), (M 13511235 16083505), (B 8 [(CUT 49679)])]),
        (M 16166986 5389599)]),
      (B 7 [
        (M 16166881 13362114),
        (M 18836490 5454685),
        (B 1 [(M 16145265 13460969), (M 16145265 13362119)])])]),
    (B 7 [
      (B 10 [(B 13 [(M 5537761 40289745)]), (M 16145011 13362114), (M 16166581 13362429)]),
      (B 10 [(B 13 [(M 16166581 34975335)]), (M 18676524 5516191), (M 18676524 5538076)]),
      (B 11 [(M 40278900 5454685), (M 16083505 34964490), (M 16167230 5389345)]),
      (B 10 [
        (B 13 [(M 34964400 16083505), (B 3 [(CUT 34319)])]),
        (B 13 [(M 40376716 18676929), (B 1 [(CUT 34319)])]),
        (M 16166896 5389689)])]),
    (B 7 [
      (M 16167125 13362114),
      (M 18676524 5538305),
      (B 11 [(M 16167125 13362519), (M 18676929 5538305), (M 16167125 5389450)]),
      (B 1 [(M 16116959 13488960), (M 16167125 13362519), (M 16167125 13427769), (M 40278256 5488139)]),
      (B 1 [
        (M 40289745 5454685),
        (B 8 [(M 16083505 34975335), (M 40278556 5516535)]),
        (M 40278900 5454685),
        (M 16018419 13510835)])])]),
  (B 13 [
    (B 5 [
      (B 7 [(M 16166611 13362429), (B 10 [(M 16166611 43013775)]), (M 13510875 16018409)]),
      (M 16166611 13428039),
      (M 40278810 5454655),
      (M 16084019 13510875)]),
    (B 5 [
      (B 7 [(M 18825285 5389345), (B 10 [(M 16166611 43013775)]), (M 18825285 5389589)]),
      (M 18825285 5454955),
      (M 16083475 34964400),
      (M 18825285 5455199)]),
    (B 7 [
      (M 40289745 5537791),
      (M 16166611 34975335),
      (B 1 [
        (M 40355355 5537791),
        (M 16166611 13362519),
        (M 40278256 5516445),
        (B 5 [(M 18742134 40278800), (M 40355360 5537791)])]),
      (B 11 [
        (B 3 [(M 35040945 16166611), (B 5 [(CUT 3599)]), (M 5516445 18676529)]),
        (B 1 [(M 5516445 40376701), (B 5 [(CUT 3599)]), (M 16145265 13362119)]),
        (M 16166611 5389694)])]),
    (B 5 [
      (M 16166611 13428039),
      (M 18742449 5537791),
      (B 7 [
        (M 16166611 13362429),
        (M 18676839 5537791),
        (B 1 [(M 16018409 13488960), (M 16018409 13511280)])]),
      (B 7 [
        (M 16166611 13362429),
        (M 18676839 5537791),
        (B 1 [(M 16017865 13489275), (M 16017865 13511280)])])])]),
  (B 13 [
    (B 6 [
      (B 8 [(M 16145011 13362159), (M 5515891 40278810), (M 16145255 13362159)]),
      (M 16166881 13362159),
      (B 5 [
        (B 10 [(M 16166581 43013775)]),
        (M 16166581 13428039),
        (B 10 [(M 34964146 16084119), (M 16145011 13362159)])]),
      (M 16167125 13362159)]),
    (B 6 [
      (B 8 [(M 18803685 5389075), (M 16144711 34964400), (M 5516435 18676569)]),
      (M 18825555 5389075),
      (B 5 [
        (B 10 [(M 16166581 43013775)]),
        (M 18742449 5537761),
        (B 10 [(M 40377076 18676569), (M 18803685 5389075)])]),
      (M 18676569 5538305)]),
    (B 6 [
      (M 40377225 5389075),
      (M 16017895 35062815),
      (B 1 [
        (M 40289221 5455209),
        (M 16017895 13511235),
        (M 40278256 5455209),
        (B 8 [(M 16017895 35040945), (M 40278800 5515891)])]),
      (B 11 [
        (B 3 [(M 35040945 16017895), (B 8 [(CUT 3599)]), (M 18825245 5455209)]),
        (B 1 [(M 5455209 40289221), (B 8 [(CUT 3599)]), (M 13510835 16084029)]),
        (M 16167230 5389075)])]),
    (B 6 [
      (M 16017895 13511145),
      (M 18825555 5389075),
      (B 5 [(M 16166581 13428039), (M 18742134 5538076), (M 16166896 5455299)]),
      (B 5 [
        (M 16167125 13427724),
        (M 18742134 5538305),
        (B 1 [(M 16017895 13489275), (M 16017895 13511150)])])])]),
  (B 7 [
    (B 13 [(M 16144741 34964400), (M 40289221 5455209), (M 40289221 5538315), (M 16144741 13362429)]),
    (B 13 [(M 5515921 40278810), (M 16084029 34974811), (M 16167135 34974811), (M 18676839 5515921)]),
    (B 13 [
      (M 16144741 13362429),
      (M 18803415 5389345),
      (B 6 [
        (M 16144741 13460844),
        (M 18825240 5389345),
        (B 1 [(M 16144741 13362519), (M 16144741 13460849)])]),
      (B 14 [
        (B 3 [(M 16144741 35062815), (M 5515921 18676929), (B 5 [(CUT 49679)])]),
        (B 1 [(M 5515921 40377225), (M 16144741 13362519), (B 5 [(CUT 49679)])]),
        (M 16167135 5389450)])]),
    (B 6 [
      (B 10 [(B 13 [(M 5515921 40377225)]), (M 16083775 13510830), (M 16017865 13511145)]),
      (B 10 [(B 13 [(M 16144741 35062815)]), (M 18825240 5454955), (M 18825240 5389360)]),
      (B 11 [(M 40278900 5515921), (M 16144741 34964490), (M 16145390 5389045)]),
      (B 10 [
        (B 13 [(M 16144741 34964400), (B 3 [(CUT 34319)])]),
        (B 13 [(M 16144741 42937230), (B 1 [(CUT 34319)])]),
        (M 16167225 5389360)])]),
    (B 6 [
      (M 16018409 13510830),
      (M 18825240 5389589),
      (B 11 [(M 16018409 13511235), (M 18825645 5389589), (M 16144741 5389694)]),
      (B 1 [(M 16178195 13427724), (M 16167225 13362419), (M 16018409 13489005), (M 40278256 5549375)]),
      (B 1 [
        (M 40354831 5538315),
        (B 5 [(M 16144741 35062815), (M 40355236 5538315)]),
        (M 40278900 5515921),
        (M 16167135 13362119)])])]),
  (B 5 [
    (B 6 [
      (B 11 [(M 18825240 5389724), (M 16145355 43035365), C]),
      (M 16166881 13427724),
      (M 16167225 13427759),
      (M 16167135 13427759),
      (B 7 [(B 11 [(M 34975460 16166581)]), (B 11 [(M 5537761 18676964)]), (M 16166581 5389724)])]),
    (B 6 [
      (B 11 [(M 13510830 16018544), (M 16145355 43035365), C]),
      (M 18742134 5538061),
      (M 18742134 5538440),
      (M 18742169 5538315),
      (B 7 [(B 11 [(M 35041070 16166581)]), (B 11 [(M 16166581 13362554)]), (M 16166581 5389724)])]),
    (B 6 [
      (M 16083775 13510830),
      (M 18825240 5454955),
      (B 7 [
        (M 16167135 13362149),
        (M 18676559 5538315),
        (B 1 [(M 16018509 13488995), (M 16018509 13510880)])]),
      (B 7 [
        (B 11 [(M 5537761 18742574), (M 16145355 13362149)]),
        (B 11 [(M 16166581 13428164), (M 18676524 5516570)]),
        (M 16166581 5389724)])]),
    (B 6 [
      (M 16084119 13510865),
      (M 18825240 5455334),
      (B 7 [
        (M 16167135 13362149),
        (M 18676559 5538315),
        (B 1 [(M 16018165 13488960), (M 16018165 13510880)])]),
      (M 16166581 5455334)]),
    (B 6 [
      (M 16084029 13510865),
      (M 18825275 5455209),
      (B 7 [
        (M 16166881 13362114),
        (M 18676524 5538061),
        (B 1 [(M 16116595 13488960), (M 16017865 13511270)])]),
      (B 7 [(M 16167225 13362149), (M 18676524 5538440), (M 16167260 5389045)])]),
    (B 6 [
      (B 11 [(M 16083475 34964525), (M 16018509 13510865), (M 40376671 5516570)]),
      (B 11 [(M 5454655 40278935), (M 18825240 5389724), (M 16145390 35062261)]),
      (B 7 [
        (M 16166881 13362114),
        (M 18676524 5538061),
        (B 1 [(M 16018419 13488995), (M 16018419 13511270)])]),
      (M 16167260 5454655)])])])

set_option maxHeartbeats 4000000 in
theorem cert_valid_1 : checkCert (setPair m0 1 9) cert1 = true := by decide

set_option maxHeartbeats 4000000 in
theorem cert_valid_2 : checkCert (setPair m0 2 9) cert2 = true := by decide

/- ### 2. Tait 2-cover from two disjoint perfect matchings -/

lemma even_cover_of_two_matchings {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v = 3)
    (M₁ M₂ : V → V)
    (hi₁ : Function.Involutive M₁) (hi₂ : Function.Involutive M₂)
    (_hne₁ : ∀ x, M₁ x ≠ x) (hne₂ : ∀ x, M₂ x ≠ x) (hdisj : ∀ x, M₁ x ≠ M₂ x)
    (hadj₁ : ∀ x, G.Adj x (M₁ x)) (hadj₂ : ∀ x, G.Adj x (M₂ x)) :
    ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      S ∪ T = G.edgeFinset ∧ (∀ v, Even (S.filter (v ∈ ·)).card) ∧
      (∀ v, Even (T.filter (v ∈ ·)).card) := by
  let E₁ : Finset (Sym2 V) := Finset.univ.image (fun x => s(x, M₁ x))
  let E₂ : Finset (Sym2 V) := Finset.univ.image (fun x => s(x, M₂ x))
  have hE₁_sub : E₁ ⊆ G.edgeFinset := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨x, _, rfl⟩
    exact G.mem_edgeFinset.mpr (hadj₁ x)
  have hE₂_sub : E₂ ⊆ G.edgeFinset := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨x, _, rfl⟩
    exact G.mem_edgeFinset.mpr (hadj₂ x)
  have hE₁_filt : ∀ v, E₁.filter (v ∈ ·) = {s(v, M₁ v)} := by
    intro v
    ext e
    simp only [E₁, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨x, rfl⟩, hv⟩
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · rfl
      · rw [hi₁ x, Sym2.eq_swap]
    · rintro rfl
      exact ⟨⟨v, rfl⟩, Sym2.mem_mk_left v (M₁ v)⟩
  have hE₂_filt : ∀ v, E₂.filter (v ∈ ·) = {s(v, M₂ v)} := by
    intro v
    ext e
    simp only [E₂, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨x, rfl⟩, hv⟩
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · rfl
      · rw [hi₂ x, Sym2.eq_swap]
    · rintro rfl
      exact ⟨⟨v, rfl⟩, Sym2.mem_mk_left v (M₂ v)⟩
  refine ⟨E₁ ∪ E₂, G.edgeFinset \ E₂, Finset.union_subset hE₁_sub hE₂_sub,
    Finset.sdiff_subset, ?_, ?_, ?_⟩
  · ext e
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ((h | h) | ⟨h, _⟩)
      · exact hE₁_sub h
      · exact hE₂_sub h
      · exact h
    · intro he
      by_cases h2 : e ∈ E₂
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨he, h2⟩
  · intro v
    have hfilt : (E₁ ∪ E₂).filter (v ∈ ·) = {s(v, M₁ v), s(v, M₂ v)} := by
      rw [Finset.filter_union, hE₁_filt v, hE₂_filt v]
      ext e; simp
    have hne : s(v, M₁ v) ≠ s(v, M₂ v) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hdisj v h2
      · exact (hne₂ v) h1.symm
    rw [hfilt, Finset.card_pair hne]
    exact ⟨1, rfl⟩
  · intro v
    have hfilt : (G.edgeFinset \ E₂).filter (v ∈ ·) =
        (G.edgeFinset.filter (v ∈ ·)) \ (E₂.filter (v ∈ ·)) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
    have hsub : E₂.filter (v ∈ ·) ⊆ G.edgeFinset.filter (v ∈ ·) :=
      Finset.filter_subset_filter _ hE₂_sub
    have hinc_card : (G.edgeFinset.filter (v ∈ ·)).card = 3 := by
      have heq : G.edgeFinset.filter (v ∈ ·) = G.incidenceFinset v := by
        ext e
        simp only [Finset.mem_filter, G.mem_incidenceFinset, SimpleGraph.incidenceSet,
          Set.mem_ofPred_eq, G.mem_edgeFinset]
      rw [heq, G.card_incidenceFinset_eq_degree, hdeg v]
    have hsdiff : ((G.edgeFinset.filter (v ∈ ·)) \ (E₂.filter (v ∈ ·))).card +
        (E₂.filter (v ∈ ·)).card = (G.edgeFinset.filter (v ∈ ·)).card :=
      Finset.card_sdiff_add_card_eq_card hsub
    have hE₂_card : (E₂.filter (v ∈ ·)).card = 1 := by
      rw [hE₂_filt v, Finset.card_singleton]
    rw [hfilt]
    exact ⟨1, by omega⟩

/- ### 3. Explicit even 2-factor `[4, 5+7]` for any crossing 4-cycle between B and C -/

lemma prevF_ltN {x : Nat} (hx : x < 16) : prevF x < 16 := by
  simp only [prevF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega

lemma nextF_ltN {x : Nat} (hx : x < 16) : nextF x < 16 := by
  simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega

def crossBCM1 (u : Fin 5) (v : Fin 7) (dir : Bool) (x : Fin 16) : Fin 16 :=
  if hx4 : x.val < 4 then
    if x.val % 2 = 0 then ⟨nextF x.val, nextF_ltN x.isLt⟩
    else ⟨prevF x.val, prevF_ltN x.isLt⟩
  else if hx9 : x.val < 9 then
    let b0 := x.val - 4
    let pos := (b0 + 5 - ((u.val + 1) % 5)) % 5
    if pos = 4 then ⟨9 + v.val, by omega⟩
    else if pos % 2 = 0 then ⟨nextF x.val, nextF_ltN x.isLt⟩
    else ⟨prevF x.val, prevF_ltN x.isLt⟩
  else
    let c0 := x.val - 9
    let pos := if dir then (c0 + 7 - v.val) % 7 else (v.val + 7 - c0) % 7
    if pos = 0 then ⟨4 + u.val, by omega⟩
    else if pos % 2 = 1 then
      ⟨if dir then nextF x.val else prevF x.val, by
        split_ifs
        · exact nextF_ltN x.isLt
        · exact prevF_ltN x.isLt⟩
    else
      ⟨if dir then prevF x.val else nextF x.val, by
        split_ifs
        · exact prevF_ltN x.isLt
        · exact nextF_ltN x.isLt⟩

def crossBCM2 (u : Fin 5) (v : Fin 7) (dir : Bool) (x : Fin 16) : Fin 16 :=
  let v' : Nat := if dir then prevF (9 + v.val) else nextF (9 + v.val)
  if hx4 : x.val < 4 then
    if x.val % 2 = 1 then ⟨nextF x.val, nextF_ltN x.isLt⟩
    else ⟨prevF x.val, prevF_ltN x.isLt⟩
  else if hx9 : x.val < 9 then
    let b0 := x.val - 4
    let pos := (b0 + 5 - ((u.val + 1) % 5)) % 5
    if pos = 0 then ⟨v', by
      dsimp only [v']; split_ifs
      · exact prevF_ltN (by omega)
      · exact nextF_ltN (by omega)⟩
    else if pos % 2 = 1 then ⟨nextF x.val, nextF_ltN x.isLt⟩
    else ⟨prevF x.val, prevF_ltN x.isLt⟩
  else
    let c0 := x.val - 9
    let pos := if dir then (c0 + 7 - v.val) % 7 else (v.val + 7 - c0) % 7
    if pos = 6 then ⟨nextF (4 + u.val), nextF_ltN (by omega)⟩
    else if pos % 2 = 0 then
      ⟨if dir then nextF x.val else prevF x.val, by
        split_ifs
        · exact nextF_ltN x.isLt
        · exact prevF_ltN x.isLt⟩
    else
      ⟨if dir then prevF x.val else nextF x.val, by
        split_ifs
        · exact prevF_ltN x.isLt
        · exact nextF_ltN x.isLt⟩

lemma crossBC_matchings_valid :
    ∀ (u : Fin 5) (v : Fin 7) (dir : Bool) (x : Fin 16),
      let M₁ := crossBCM1 u v dir
      let M₂ := crossBCM2 u v dir
      let v' : Nat := if dir then prevF (9 + v.val) else nextF (9 + v.val)
      M₁ (M₁ x) = x ∧ M₂ (M₂ x) = x ∧ M₁ x ≠ x ∧ M₂ x ≠ x ∧ M₁ x ≠ M₂ x ∧
      (adjFB x.val (M₁ x).val = true ∨
        (x.val = 4 + u.val ∧ (M₁ x).val = 9 + v.val) ∨
        (x.val = 9 + v.val ∧ (M₁ x).val = 4 + u.val)) ∧
      (adjFB x.val (M₂ x).val = true ∨
        (x.val = nextF (4 + u.val) ∧ (M₂ x).val = v') ∨
        (x.val = v' ∧ (M₂ x).val = nextF (4 + u.val))) := by
  decide

/- ### 4. Soundness of `Vec18`, `evalChoice`, `checkCut`, and `checkCert` -/

lemma adjFB_symm : ∀ x y : Fin 16, adjFB x.val y.val = adjFB y.val x.val := by decide
lemma adjFB_irrefl : ∀ x : Fin 16, adjFB x.val x.val = false := by decide
lemma prevF_adjFB : ∀ x : Fin 16, adjFB x.val (prevF x.val) = true := by decide
lemma nextF_adjFB : ∀ x : Fin 16, adjFB x.val (nextF x.val) = true := by decide
lemma prevF_nextF : ∀ x : Fin 16, prevF (nextF x.val) = x.val := by decide
lemma nextF_prevF : ∀ x : Fin 16, nextF (prevF x.val) = x.val := by decide
lemma prevF_ne_nextF : ∀ x : Fin 16, prevF x.val ≠ nextF x.val := by decide
lemma forbidB_A : ∀ x y : Fin 16, x.val < 4 → y.val < 4 → forbidB x.val y.val = true := by decide

lemma evalChoice_entry (m : Vec18) (p x : Nat) :
    evalChoice m p x = prevF x ∨ evalChoice m p x = nextF x ∨ evalChoice m p x = getAt m x := by
  unfold evalChoice
  dsimp only
  by_cases h0 : (p / pow3 x % 3 == 0) = true
  · simp [h0]
  · by_cases h1 : (p / pow3 x % 3 == 1) = true
    · simp [h0, h1]
    · simp [h0, h1]

lemma get3_set3 {α : Type} (v : V3 α) (i j : Nat) (hi : i < 3) (hj : j < 3) (x : α) :
    get3 (set3 v i x) j = if j = i then x else get3 v j := by
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => rfl
  | i + 3, _ => omega
  | _, j + 3 => omega

lemma getAt_setAt (m : Vec18) (a0 v b0 : Nat) (ha : a0 < 18) (hb : b0 < 18) :
    getAt (setAt m a0 v) b0 = if b0 = a0 then v else getAt m b0 := by
  unfold getAt setAt
  by_cases ha9 : a0 < 9 <;> by_cases hb9 : b0 < 9
  · have ha9' : Nat.blt a0 9 = true := Nat.blt_eq.mpr ha9
    have hb9' : Nat.blt b0 9 = true := Nat.blt_eq.mpr hb9
    simp only [ha9', hb9', ↓reduceIte]
    rw [get3_set3 _ (a0 / 3) (b0 / 3) (by omega) (by omega)]
    by_cases hq : b0 / 3 = a0 / 3
    · rw [if_pos hq, get3_set3 _ (a0 % 3) (b0 % 3) (by omega) (by omega)]
      by_cases hr : b0 % 3 = a0 % 3
      · rw [if_pos hr, if_pos (by omega)]
      · rw [if_neg hr, if_neg (by omega), hq]
    · rw [if_neg hq, if_neg (by omega)]
  · have ha9' : Nat.blt a0 9 = true := Nat.blt_eq.mpr ha9
    have hb9' : Nat.blt b0 9 = false := Bool.eq_false_iff.mpr (fun h => hb9 (Nat.blt_eq.mp h))
    simp only [ha9', hb9', ↓reduceIte, Bool.false_eq_true, if_neg (show b0 ≠ a0 by omega)]
  · have ha9' : Nat.blt a0 9 = false := Bool.eq_false_iff.mpr (fun h => ha9 (Nat.blt_eq.mp h))
    have hb9' : Nat.blt b0 9 = true := Nat.blt_eq.mpr hb9
    simp only [ha9', hb9', ↓reduceIte, Bool.false_eq_true, if_neg (show b0 ≠ a0 by omega)]
  · have ha9' : Nat.blt a0 9 = false := Bool.eq_false_iff.mpr (fun h => ha9 (Nat.blt_eq.mp h))
    have hb9' : Nat.blt b0 9 = false := Bool.eq_false_iff.mpr (fun h => hb9 (Nat.blt_eq.mp h))
    simp only [ha9', hb9', ↓reduceIte, Bool.false_eq_true]
    rw [get3_set3 _ ((a0 - 9) / 3) ((b0 - 9) / 3) (by omega) (by omega)]
    by_cases hq : (b0 - 9) / 3 = (a0 - 9) / 3
    · rw [if_pos hq, get3_set3 _ ((a0 - 9) % 3) ((b0 - 9) % 3) (by omega) (by omega)]
      by_cases hr : (b0 - 9) % 3 = (a0 - 9) % 3
      · rw [if_pos hr, if_pos (by omega)]
      · rw [if_neg hr, if_neg (by omega), hq]
    · rw [if_neg hq, if_neg (by omega)]

lemma getAt_mEmpty (x : Fin 16) : getAt mEmpty x.val = 16 := by
  fin_cases x <;> rfl

def mkGraphRaw (mate : Fin 16 → Fin 16) (hinvol : Function.Involutive mate)
    (hnoFix : ∀ x, mate x ≠ x) : SimpleGraph (Fin 16) where
  Adj u v := adjFB u.val v.val = true ∨ mate u = v
  symm := ⟨fun u v h => by
    rcases h with h | h
    · exact Or.inl (by rwa [adjFB_symm])
    · exact Or.inr (by rw [← h, hinvol u])⟩
  loopless := ⟨fun u h => by
    rcases h with h | h
    · rw [adjFB_irrefl] at h; exact Bool.false_ne_true h
    · exact hnoFix u h⟩

instance instDecidableRelMkGraphRaw (mate : Fin 16 → Fin 16) (hinvol : Function.Involutive mate)
    (hnoFix : ∀ x, mate x ≠ x) : DecidableRel (mkGraphRaw mate hinvol hnoFix).Adj :=
  fun u v => inferInstanceAs (Decidable (adjFB u.val v.val = true ∨ mate u = v))

structure ValidMate (mate : Fin 16 → Fin 16) : Prop where
  invol : Function.Involutive mate
  noFix : ∀ x, mate x ≠ x
  noF : ∀ x, adjFB x.val (mate x).val = false
  noDist2 : ∀ x y : Fin 16, adjFB x.val y.val = true → adjFB y.val (mate x).val = false
  noIntB : ∀ x : Fin 16, 4 ≤ x.val → x.val < 9 → ¬ (4 ≤ (mate x).val ∧ (mate x).val < 9)
  crossC5 : 5 ≤ (Finset.univ.filter (fun x : Fin 16 => 9 ≤ x.val ∧ (mate x).val < 9)).card
  noCutAB : ∀ P : Fin 16 → Bool,
    (∀ x : Fin 16, x.val < 4 → P x = true) →
    (∀ x : Fin 16, 4 ≤ x.val → x.val < 9 → P x = false) →
    4 ≤ ({e0 : Sym2 (Fin 16) | ∃ u v : Fin 16,
      e0 = s(u, v) ∧ P u = true ∧ P v = false ∧ (mkGraphRaw mate invol noFix).Adj u v} :
      Set (Sym2 (Fin 16))).ncard
  noCover : ¬ ∃ S T : Finset (Sym2 (Fin 16)),
    let G := mkGraphRaw mate invol noFix
    S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ S ∪ T = G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)

def mkGraph {mate : Fin 16 → Fin 16} (hm : ValidMate mate) : SimpleGraph (Fin 16) :=
  mkGraphRaw mate hm.invol hm.noFix

instance instDecidableRelMkGraph {mate : Fin 16 → Fin 16} (hm : ValidMate mate) :
    DecidableRel (mkGraph hm).Adj :=
  instDecidableRelMkGraphRaw mate hm.invol hm.noFix

lemma mkGraph_degree {mate : Fin 16 → Fin 16} (hm : ValidMate mate)
    [DecidableRel (mkGraph hm).Adj] (v : Fin 16) :
    (mkGraph hm).degree v = 3 := by
  let p : Fin 16 := ⟨prevF v.val, prevF_ltN v.isLt⟩
  let q : Fin 16 := ⟨nextF v.val, nextF_ltN v.isLt⟩
  have hpq : p ≠ q := fun h => prevF_ne_nextF v (congrArg Fin.val h)
  have hpm : p ≠ mate v := by
    intro h; have h1 := hm.noF v; rw [← h, prevF_adjFB v] at h1; cases h1
  have hqm : q ≠ mate v := by
    intro h; have h1 := hm.noF v; rw [← h, nextF_adjFB v] at h1; cases h1
  have hnbrs : (mkGraph hm).neighborFinset v = {p, q, mate v} := by
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    change (adjFB v.val w.val = true ∨ mate v = w) ↔ _
    constructor
    · rintro (hadj | hmw)
      · unfold adjFB at hadj
        simp only [Bool.or_eq_true, beq_iff_eq] at hadj
        rcases hadj with h1 | h2
        · exact Or.inl (Fin.ext h1)
        · exact Or.inr (Or.inl (Fin.ext h2))
      · exact Or.inr (Or.inr hmw.symm)
    · rintro (rfl | rfl | rfl)
      · exact Or.inl (prevF_adjFB v)
      · exact Or.inl (nextF_adjFB v)
      · exact Or.inr rfl
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbrs,
    Finset.card_insert_of_notMem (by simp [hpq, hpm]),
    Finset.card_pair hqm]

lemma ValidMate.forbidB_false {mate : Fin 16 → Fin 16} (hm : ValidMate mate) (x : Fin 16) :
    forbidB x.val (mate x).val = false := by
  unfold forbidB
  have h1 : (x.val == (mate x).val) = false := beq_false_of_ne (fun h => hm.noFix x (Fin.ext h.symm))
  have h2 : adjFB x.val (mate x).val = false := hm.noF x
  have h3 : adjFB (prevF x.val) (mate x).val = false :=
    hm.noDist2 x ⟨prevF x.val, prevF_ltN x.isLt⟩ (prevF_adjFB x)
  have h4 : adjFB (nextF x.val) (mate x).val = false :=
    hm.noDist2 x ⟨nextF x.val, nextF_ltN x.isLt⟩ (nextF_adjFB x)
  have h5 : (Nat.ble 4 x.val && Nat.blt x.val 9 && Nat.ble 4 (mate x).val && Nat.blt (mate x).val 9) = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at ht
    exact hm.noIntB x ht.1.1.1 ht.1.1.2 ⟨ht.1.2, ht.2⟩
  simp [h1, h2, h3, h4, h5]

lemma ValidMate.noIntA {mate : Fin 16 → Fin 16} (hm : ValidMate mate) (x : Fin 16)
    (hx : x.val < 4) : 4 ≤ (mate x).val := by
  by_contra hlt
  have h1 := forbidB_A x (mate x) hx (by omega)
  have h2 := hm.forbidB_false x
  rw [h1] at h2; cases h2

def Agrees (mate : Fin 16 → Fin 16) (m : Vec18) : Prop :=
  (∀ x : Fin 16, getAt m x.val = 16 ∨ getAt m x.val = (mate x).val) ∧
  (∀ x y : Fin 16, getAt m x.val = y.val → getAt m y.val = x.val)

lemma agrees_setPair {mate : Fin 16 → Fin 16} (hm : ValidMate mate) {m : Vec18}
    (hag : Agrees mate m) (u : Fin 16) :
    Agrees mate (setPair m u.val (mate u).val) := by
  have hget : ∀ x : Fin 16, getAt (setPair m u.val (mate u).val) x.val =
      if x = mate u then u.val else if x = u then (mate u).val else getAt m x.val := by
    intro x
    unfold setPair
    rw [getAt_setAt _ (mate u).val u.val x.val (by have := (mate u).isLt; omega) (by have := x.isLt; omega)]
    by_cases h1 : x = mate u
    · subst h1; simp
    · have h1v : x.val ≠ (mate u).val := fun hv => h1 (Fin.ext hv)
      rw [if_neg h1v, if_neg h1]
      rw [getAt_setAt m u.val (mate u).val x.val (by have := u.isLt; omega) (by have := x.isLt; omega)]
      by_cases h2 : x = u
      · subst h2; simp
      · have h2v : x.val ≠ u.val := fun hv => h2 (Fin.ext hv)
        rw [if_neg h2v, if_neg h2]
  refine ⟨?_, ?_⟩
  · intro x
    rw [hget x]
    split_ifs with h1 h2
    · subst h1; exact Or.inr (by rw [hm.invol u])
    · subst h2; exact Or.inr rfl
    · exact hag.1 x
  · intro x y hxy
    rw [hget x] at hxy
    rw [hget y]
    split_ifs at hxy with hx1 hx2
    · subst hx1
      have hyu : y = u := Fin.ext hxy.symm
      subst hyu
      rw [if_neg (hm.noFix y).symm, if_pos rfl]
    · subst hx2
      have hym : y = mate x := Fin.ext hxy.symm
      subst hym
      rw [if_pos rfl]
    · have hy1 : y ≠ mate u := by
        intro h; subst h
        have := hag.2 x (mate u) hxy
        have hmu := hag.1 (mate u)
        rw [this, hm.invol u] at hmu
        rcases hmu with hN | hxu
        · exact absurd hN (by omega)
        · exact hx2 (Fin.ext hxu)
      have hy2 : y ≠ u := by
        intro h
        rw [h] at hxy
        have hsym := hag.2 x u hxy
        have hu := hag.1 u
        rw [hsym] at hu
        rcases hu with hN | hxm
        · exact absurd hN (by omega)
        · exact hx1 (Fin.ext hxm)
      rw [if_neg hy1, if_neg hy2]
      exact hag.2 x y hxy

lemma agrees_m0 {mate : Fin 16 → Fin 16} (hm : ValidMate mate) (h0 : mate 0 = 4) :
    Agrees mate m0 := by
  have hemp : Agrees mate mEmpty := by
    refine ⟨fun x => Or.inl (getAt_mEmpty x), fun x y hxy => ?_⟩
    rw [getAt_mEmpty x] at hxy
    have := y.isLt
    omega
  have h := agrees_setPair hm hemp 0
  simpa [m0, h0] using h

lemma crossBC_contradiction {mate : Fin 16 → Fin 16} (hm : ValidMate mate) (u : Fin 5)
    (hmuC : 9 ≤ (mate ⟨4 + u.val, by omega⟩).val)
    (_hmu2C : 9 ≤ (mate ⟨nextF (4 + u.val), nextF_ltN (by omega)⟩).val)
    (hadj : (mate ⟨nextF (4 + u.val), nextF_ltN (by omega)⟩).val = prevF (mate ⟨4 + u.val, by omega⟩).val ∨
            (mate ⟨nextF (4 + u.val), nextF_ltN (by omega)⟩).val = nextF (mate ⟨4 + u.val, by omega⟩).val) :
    False := by
  let uN : Fin 16 := ⟨4 + u.val, by omega⟩
  have hmuC' : 9 ≤ (mate uN).val := hmuC
  let u2 : Fin 16 := ⟨nextF (4 + u.val), nextF_ltN (by omega)⟩
  let v : Fin 7 := ⟨(mate uN).val - 9, by omega⟩
  have hv_eq : 9 + v.val = (mate uN).val := by dsimp only [v]; omega
  let dir : Bool := decide ((mate u2).val = prevF (mate uN).val)
  have hdir_eq : (mate u2).val = if dir then prevF (9 + v.val) else nextF (9 + v.val) := by
    rw [hv_eq]
    dsimp only [dir]
    rcases hadj with hp | hn
    · rw [if_pos (decide_eq_true hp)]; exact hp
    · by_cases hp : (mate u2).val = prevF (mate uN).val
      · rw [if_pos (decide_eq_true hp)]; exact hp
      · rw [if_neg (by simp [hp])]; exact hn
  apply hm.noCover
  refine even_cover_of_two_matchings (mkGraphRaw mate hm.invol hm.noFix) (mkGraph_degree hm)
    (crossBCM1 u v dir) (crossBCM2 u v dir) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x; exact (crossBC_matchings_valid u v dir x).1
  · intro x; exact (crossBC_matchings_valid u v dir x).2.1
  · intro x; exact (crossBC_matchings_valid u v dir x).2.2.1
  · intro x; exact (crossBC_matchings_valid u v dir x).2.2.2.1
  · intro x; exact (crossBC_matchings_valid u v dir x).2.2.2.2.1
  · intro x
    rcases (crossBC_matchings_valid u v dir x).2.2.2.2.2.1 with hf | ⟨hx, hm1⟩ | ⟨hx, hm1⟩
    · exact Or.inl hf
    · refine Or.inr (Fin.ext ?_)
      have hxu : x = uN := Fin.ext hx
      rw [hm1, hxu, hv_eq]
    · refine Or.inr (Fin.ext ?_)
      have hxm : x = mate uN := Fin.ext (by rw [hx, hv_eq])
      rw [hm1, hxm, hm.invol uN]
  · intro x
    rcases (crossBC_matchings_valid u v dir x).2.2.2.2.2.2 with hf | ⟨hx, hm2⟩ | ⟨hx, hm2⟩
    · exact Or.inl hf
    · refine Or.inr (Fin.ext ?_)
      have hxu : x = u2 := Fin.ext hx
      rw [hm2, hxu, ← hdir_eq]
    · refine Or.inr (Fin.ext ?_)
      have hxm : x = mate u2 := Fin.ext (by rw [hx, ← hdir_eq])
      rw [hm2, hxm, hm.invol u2]

lemma not_createsCrossBC {mate : Fin 16 → Fin 16} (hm : ValidMate mate) {m : Vec18}
    (hag : Agrees mate m) (u : Fin 16) : createsCrossBC m u.val (mate u).val = false := by
  by_contra h
  have htrue : createsCrossBC m u.val (mate u).val = true := Bool.eq_true_of_not_eq_false h
  have hhelper : ∀ (x : Fin 16), 4 ≤ x.val → x.val < 9 → 9 ≤ (mate x).val →
      ((let a0 := getAt m (prevF x.val)
        let b0 := getAt m (nextF x.val)
        (9 ≤ a0 ∧ a0 < 16 ∧ (a0 = prevF (mate x).val ∨ a0 = nextF (mate x).val)) ∨
        (9 ≤ b0 ∧ b0 < 16 ∧ (b0 = prevF (mate x).val ∨ b0 = nextF (mate x).val)))) → False := by
    intro x hxB1 hxB2 hmxC hcond
    rcases hcond with ⟨hCa, hNa, hadja⟩ | ⟨hCb, hNb, hadjb⟩
    · have hprev_range : 4 ≤ prevF x.val ∧ prevF x.val < 9 := by
        simp only [prevF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega
      let px : Fin 5 := ⟨prevF x.val - 4, by omega⟩
      have h4px : 4 + px.val = prevF x.val := by dsimp only [px]; omega
      have hnpx : nextF (4 + px.val) = x.val := by rw [h4px]; exact nextF_prevF x
      have hpa : getAt m (4 + px.val) = (mate ⟨4 + px.val, by omega⟩).val := by
        rcases hag.1 ⟨4 + px.val, by omega⟩ with hN | heq
        · dsimp only at hN; rw [h4px] at hN; omega
        · exact heq
      have heqx : (⟨nextF (4 + px.val), nextF_ltN (by omega)⟩ : Fin 16) = x := Fin.ext hnpx
      have hsym : (mate x).val = prevF (mate ⟨4 + px.val, by omega⟩).val ∨
                  (mate x).val = nextF (mate ⟨4 + px.val, by omega⟩).val := by
        have hfb : adjFB (mate x).val (mate ⟨4 + px.val, by omega⟩).val = true := by
          unfold adjFB
          simp only [Bool.or_eq_true, beq_iff_eq]
          rw [← hpa, h4px]
          exact hadja
        rw [adjFB_symm] at hfb
        unfold adjFB at hfb
        simpa [Bool.or_eq_true, beq_iff_eq] using hfb
      exact crossBC_contradiction hm px (by rw [← hpa, h4px]; exact hCa) (by rw [heqx]; exact hmxC)
        (by rw [heqx]; exact hsym)
    · let ux : Fin 5 := ⟨x.val - 4, by omega⟩
      have h4ux : 4 + ux.val = x.val := by dsimp only [ux]; omega
      have hux_eq : (⟨4 + ux.val, by omega⟩ : Fin 16) = x := Fin.ext h4ux
      let nx : Fin 16 := ⟨nextF x.val, nextF_ltN x.isLt⟩
      have hnx_eq : (⟨nextF (4 + ux.val), nextF_ltN (by omega)⟩ : Fin 16) = nx :=
        Fin.ext (by dsimp only [nx]; rw [h4ux])
      have hnb : getAt m nx.val = (mate nx).val := by
        rcases hag.1 nx with hN | heq
        · dsimp only [nx] at hN; omega
        · exact heq
      exact crossBC_contradiction hm ux (by rw [hux_eq]; exact hmxC)
        (by rw [hnx_eq, ← hnb]; exact hCb)
        (by rw [hux_eq, hnx_eq, ← hnb]; exact hadjb)
  unfold createsCrossBC at htrue
  split_ifs at htrue with h1 h2
  · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h1
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at htrue
    exact hhelper u h1.1.1 h1.1.2 h1.2 (by
      rcases htrue with ⟨⟨hCa, hNa⟩, ha0⟩ | ⟨⟨hCb, hNb⟩, hb0⟩
      · exact Or.inl ⟨hCa, hNa, ha0⟩
      · exact Or.inr ⟨hCb, hNb, hb0⟩)
  · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h2
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at htrue
    have hmu := hhelper (mate u) h2.1.1 h2.1.2 (by rw [hm.invol u]; exact h2.2)
    rw [hm.invol u] at hmu
    exact hmu (by
      rcases htrue with ⟨⟨hCa, hNa⟩, ha0⟩ | ⟨⟨hCb, hNb⟩, hb0⟩
      · exact Or.inl ⟨hCa, hNa, ha0⟩
      · exact Or.inr ⟨hCb, hNb, hb0⟩)

lemma not_checkMatchPair {mate : Fin 16 → Fin 16} (hm : ValidMate mate) {m : Vec18}
    (hag : Agrees mate m) (p1 p2 : Nat) : checkMatchPair m p1 p2 = false := by
  by_contra h
  have htrue : checkMatchPair m p1 p2 = true := Bool.eq_true_of_not_eq_false h
  unfold checkMatchPair at htrue
  have hall : ∀ x : Fin 16, checkMatchAt m p1 p2 x.val = true := by
    simp only [Bool.and_eq_true] at htrue
    rcases htrue with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
    intro x
    fin_cases x <;> assumption
  have hspec : ∀ x : Fin 16,
      evalChoice m p1 x.val < 16 ∧ evalChoice m p2 x.val < 16 ∧
      evalChoice m p1 x.val ≠ x.val ∧ evalChoice m p2 x.val ≠ x.val ∧
      evalChoice m p1 x.val ≠ evalChoice m p2 x.val ∧
      evalChoice m p1 (evalChoice m p1 x.val) = x.val ∧
      evalChoice m p2 (evalChoice m p2 x.val) = x.val := by
    intro x
    have hx := hall x
    unfold checkMatchAt at hx
    simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', beq_eq_false_iff_ne,
      beq_iff_eq] at hx
    rcases hx with ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩
    exact ⟨a1, a2, a3, a4, a5, a6, a7⟩
  let M₁ : Fin 16 → Fin 16 := fun x => ⟨evalChoice m p1 x.val, (hspec x).1⟩
  let M₂ : Fin 16 → Fin 16 := fun x => ⟨evalChoice m p2 x.val, (hspec x).2.1⟩
  have hadj : ∀ (p : Nat) (x : Fin 16) (hy : evalChoice m p x.val < 16),
      (mkGraph hm).Adj x ⟨evalChoice m p x.val, hy⟩ := by
    intro p x hy
    rcases evalChoice_entry m p x.val with hpr | hnx | hmt
    · left
      change adjFB x.val (evalChoice m p x.val) = true
      rw [hpr]; exact prevF_adjFB x
    · left
      change adjFB x.val (evalChoice m p x.val) = true
      rw [hnx]; exact nextF_adjFB x
    · right
      rcases hag.1 x with hN | heq
      · omega
      · exact Fin.ext (by rw [← heq, ← hmt])
  apply hm.noCover
  refine even_cover_of_two_matchings (mkGraphRaw mate hm.invol hm.noFix) (mkGraph_degree hm) M₁ M₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x; exact Fin.ext (hspec x).2.2.2.2.2.1
  · intro x; exact Fin.ext (hspec x).2.2.2.2.2.2
  · intro x h; exact (hspec x).2.2.1 (congrArg Fin.val h)
  · intro x h; exact (hspec x).2.2.2.1 (congrArg Fin.val h)
  · intro x h; exact (hspec x).2.2.2.2.1 (congrArg Fin.val h)
  · intro x; exact hadj p1 x (hspec x).1
  · intro x; exact hadj p2 x (hspec x).2.1

lemma crossCCount_le_possible {mate : Fin 16 → Fin 16} {m : Vec18} (hag : Agrees mate m) :
    (Finset.univ.filter (fun x : Fin 16 => 9 ≤ x.val ∧ (mate x).val < 9)).card ≤
      countCrossCPossible m := by
  let f : Fin 7 → Nat := fun u =>
    let mu := getAt m (9 + u.val)
    if mu == 16 || Nat.blt mu 9 then 1 else 0
  have hsum : countCrossCPossible m = ∑ u : Fin 7, f u := by
    unfold countCrossCPossible
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, f, add_zero]
    norm_num
    omega
  rw [hsum]
  let g : Fin 7 → Nat := fun u =>
    if (mate ⟨9 + u.val, by omega⟩).val < 9 then 1 else 0
  have hcard : (Finset.univ.filter (fun x : Fin 16 => 9 ≤ x.val ∧ (mate x).val < 9)).card =
      ∑ u : Fin 7, g u := by
    have h1 : ∑ u : Fin 7, g u =
        (Finset.univ.filter (fun u : Fin 7 => (mate ⟨9 + u.val, by omega⟩).val < 9)).card := by
      simp [g]
    rw [h1]
    refine Finset.card_bij (fun x hx => (⟨x.val - 9, by have := (Finset.mem_filter.mp hx).2.1; omega⟩ : Fin 7)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have heq : (⟨9 + (x.val - 9), by omega⟩ : Fin 16) = x := Fin.ext (by dsimp only; omega)
      rw [heq]; exact hx.2
    · intro x₁ hx₁ x₂ hx₂ h
      have h1' := (Finset.mem_filter.mp hx₁).2.1
      have h2' := (Finset.mem_filter.mp hx₂).2.1
      have hv := congrArg (fun z : Fin 7 => z.val) h
      dsimp only at hv
      exact Fin.ext (by omega)
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨⟨9 + u.val, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by omega, hu⟩
  rw [hcard]
  refine Finset.sum_le_sum fun u _ => ?_
  dsimp only [g, f]
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    have h2' : ¬ (getAt m (9 + u.val) = 16 ∨ getAt m (9 + u.val) < 9) := by
      simpa [Bool.or_eq_true, beq_iff_eq, Nat.blt_eq] using h2
    rcases hag.1 ⟨9 + u.val, by omega⟩ with hN | heq
    · exact h2' (Or.inl hN)
    · exact h2' (Or.inr (by rw [heq]; exact h1))
  · exact Nat.zero_le _
  · exact le_rfl

lemma not_checkCut {mate : Fin 16 → Fin 16} (hm : ValidMate mate) {m : Vec18}
    (hag : Agrees mate m) (mask : Nat) : checkCut m mask = false := by
  by_contra h
  have htrue : checkCut m mask = true := Bool.eq_true_of_not_eq_false h
  unfold checkCut at htrue
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at htrue
  rcases htrue with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hallB, hb0⟩, hb1⟩, hb2⟩, hb3⟩, hb4⟩, hb5⟩, hb6⟩, hb7⟩, hb8⟩, hlt4⟩
  have hall : ∀ x : Fin 16, getAt m x.val = (mate x).val := by
    have hlt : ∀ x : Fin 16, getAt m x.val < 16 := by
      unfold allAssigned at hallB
      simp only [Bool.and_eq_true, Nat.blt_eq] at hallB
      rcases hallB with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
      intro x; fin_cases x <;> assumption
    intro x
    rcases hag.1 x with hN | heq
    · have := hlt x; omega
    · exact heq
  let P : Fin 16 → Bool := fun x => bitB mask x.val
  have hPA : ∀ x : Fin 16, x.val < 4 → P x = true := by
    intro x hx
    have hcases : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 := by omega
    rcases hcases with h | h | h | h <;> simp [P, h, hb0, hb1, hb2, hb3]
  have hPB : ∀ x : Fin 16, 4 ≤ x.val → x.val < 9 → P x = false := by
    intro x hx1 hx2
    have hcases : x.val = 4 ∨ x.val = 5 ∨ x.val = 6 ∨ x.val = 7 ∨ x.val = 8 := by omega
    rcases hcases with h | h | h | h | h <;> simp [P, h, hb4, hb5, hb6, hb7, hb8]
  have hcut4 := hm.noCutAB P hPA hPB
  let Fcross : Finset (Fin 16) :=
    Finset.univ.filter (fun x : Fin 16 => (P x != P ⟨nextF x.val, nextF_ltN x.isLt⟩) = true)
  let Mcross : Finset (Fin 16) :=
    Finset.univ.filter (fun x : Fin 16 => (P x && !(P (mate x))) = true)
  let coverSet : Finset (Sym2 (Fin 16)) :=
    Fcross.image (fun x => s(x, (⟨nextF x.val, nextF_ltN x.isLt⟩ : Fin 16))) ∪
    Mcross.image (fun x => s(x, mate x))
  have hsub : ({e0 : Sym2 (Fin 16) | ∃ u v : Fin 16,
      e0 = s(u, v) ∧ P u = true ∧ P v = false ∧ (mkGraphRaw mate hm.invol hm.noFix).Adj u v} :
      Set (Sym2 (Fin 16))) ⊆ (coverSet : Set (Sym2 (Fin 16))) := by
    intro e0 he0
    rcases he0 with ⟨u, v, rfl, hPu, hPv, hadj⟩
    simp only [Finset.mem_coe, coverSet, Finset.mem_union, Finset.mem_image, Fcross, Mcross,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hadj with hfb | hmt
    · left
      unfold adjFB at hfb
      simp only [Bool.or_eq_true, beq_iff_eq] at hfb
      rcases hfb with hpr | hnx
      · have hnv : (⟨nextF v.val, nextF_ltN v.isLt⟩ : Fin 16) = u := Fin.ext (by
          dsimp only; rw [hpr]; exact nextF_prevF u)
        refine ⟨v, ?_, by rw [hnv, Sym2.eq_swap]⟩
        rw [hnv, hPv, hPu]; rfl
      · have hnu : (⟨nextF u.val, nextF_ltN u.isLt⟩ : Fin 16) = v := Fin.ext hnx.symm
        refine ⟨u, ?_, by rw [hnu]⟩
        rw [hnu, hPu, hPv]; rfl
    · right
      refine ⟨u, ?_, by rw [hmt]⟩
      rw [hmt, hPu, hPv]; rfl
  have hncard_le : ({e0 : Sym2 (Fin 16) | ∃ u v : Fin 16,
      e0 = s(u, v) ∧ P u = true ∧ P v = false ∧ (mkGraphRaw mate hm.invol hm.noFix).Adj u v} :
      Set (Sym2 (Fin 16))).ncard ≤ Fcross.card + Mcross.card := by
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at h1
    have h2 : coverSet.card ≤
        (Fcross.image (fun x => s(x, (⟨nextF x.val, nextF_ltN x.isLt⟩ : Fin 16)))).card +
        (Mcross.image (fun x => s(x, mate x))).card :=
      Finset.card_union_le _ _
    have h3 := Finset.card_image_le (s := Fcross) (f := fun x => s(x, (⟨nextF x.val, nextF_ltN x.isLt⟩ : Fin 16)))
    have h4 := Finset.card_image_le (s := Mcross) (f := fun x => s(x, mate x))
    omega
  have hsum_eq : Fcross.card + Mcross.card = checkCutSum m mask := by
    have hFc : Fcross.card = ∑ x : Fin 16,
        (if (P x != P ⟨nextF x.val, nextF_ltN x.isLt⟩) = true then 1 else 0) := by
      exact Finset.card_filter _ _
    have hMc : Mcross.card = ∑ x : Fin 16,
        (if (P x && !(P (mate x))) = true then 1 else 0) := by
      exact Finset.card_filter _ _
    rw [hFc, hMc, ← Finset.sum_add_distrib]
    have hcongr : (∑ x : Fin 16,
        ((if (P x != P ⟨nextF x.val, nextF_ltN x.isLt⟩) = true then 1 else 0) +
         (if (P x && !(P (mate x))) = true then 1 else 0))) =
        ∑ x : Fin 16, checkCutAt m mask x.val := by
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold checkCutAt
      dsimp only [P]
      rw [hall x]
    rw [hcongr]
    unfold checkCutSum
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero]
    change checkCutAt m mask 0 + (checkCutAt m mask 1 + (checkCutAt m mask 2 + (checkCutAt m mask 3 + (checkCutAt m mask 4 + (checkCutAt m mask 5 + (checkCutAt m mask 6 + (checkCutAt m mask 7 + (checkCutAt m mask 8 + (checkCutAt m mask 9 + (checkCutAt m mask 10 + (checkCutAt m mask 11 + (checkCutAt m mask 12 + (checkCutAt m mask 13 + (checkCutAt m mask 14 + checkCutAt m mask 15)))))))))))))) = _
    omega
  omega

lemma checkCert_sound {mate : Fin 16 → Fin 16} (hm : ValidMate mate) :
    ∀ (t : Cert) (m : Vec18), Agrees mate m → checkCert m t = true → False
  | C, m, hag, hchk => by
    unfold checkCert at hchk
    simp only [Nat.blt_eq] at hchk
    have := crossCCount_le_possible hag
    have := hm.crossC5
    omega
  | M p1 p2, m, hag, hchk => by
    unfold checkCert at hchk
    rw [not_checkMatchPair hm hag p1 p2] at hchk
    cases hchk
  | CUT mask, m, hag, hchk => by
    unfold checkCert at hchk
    rw [not_checkCut hm hag mask] at hchk
    cases hchk
  | B u cs, m, hag, hchk => by
    unfold checkCert at hchk
    simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨huN, hmuN⟩, hch⟩
    let uFin : Fin 16 := ⟨u, huN⟩
    let vFin : Fin 16 := mate uFin
    have hv_cand : isCand m u vFin.val = true := by
      unfold isCand
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
      refine ⟨⟨hm.forbidB_false uFin, ?_⟩, not_createsCrossBC hm hag uFin⟩
      rcases hag.1 vFin with hN | heq
      · exact hN
      · exfalso
        have hsym := hag.2 vFin uFin (by rw [heq, hm.invol uFin])
        dsimp only [uFin] at hsym
        have := vFin.isLt
        omega
    have hv_mem : vFin.val ∈ validCands m u := by
      unfold validCands
      rw [List.mem_filter]
      refine ⟨?_, hv_cand⟩
      have hN := vFin.isLt
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    have hrec : ∀ (vs : List Nat) (ts : List Cert),
        (∀ c ∈ ts, ∀ m', Agrees mate m' → checkCert m' c = true → False) →
        checkCert.checkChildren m u vs ts = true →
        vFin.val ∈ vs → False := by
      intro vs
      induction vs with
      | nil => intro _ _ _ hmem; cases hmem
      | cons w ws ih =>
        intro ts hts hcc hmem
        cases ts with
        | nil => simp [checkCert.checkChildren] at hcc
        | cons c cs' =>
          simp only [checkCert.checkChildren, Bool.and_eq_true] at hcc
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact hts c (List.mem_cons_self ..) (setPair m u vFin.val)
              (agrees_setPair hm hag uFin) hcc.1
          · exact ih cs' (fun c' hc' => hts c' (List.mem_cons_of_mem c hc')) hcc.2 hmem'
    exact hrec (validCands m u) cs (fun c _ => checkCert_sound hm c) hch hv_mem

/- ### 5. Rotational automorphisms of `[4, 5, 7]` on `Fin 16` -/

def rotA (r : Fin 4) (x : Fin 16) : Fin 16 :=
  if h : x.val < 4 then ⟨(x.val + r.val) % 4, by omega⟩ else x

def rotB (s : Fin 5) (x : Fin 16) : Fin 16 :=
  if h1 : x.val < 4 then x
  else if h2 : x.val < 9 then ⟨4 + ((x.val - 4) + s.val) % 5, by omega⟩
  else x

def rotC (t : Fin 7) (x : Fin 16) : Fin 16 :=
  if h : x.val < 9 then x else ⟨9 + ((x.val - 9) + t.val) % 7, by omega⟩

lemma rotA_props : ∀ r : Fin 4,
    (∀ x y : Fin 16, rotA r x = rotA r y → x = y) ∧
    (∀ x y : Fin 16, adjFB (rotA r x).val (rotA r y).val = adjFB x.val y.val) ∧
    (∀ x : Fin 16, (rotA r x).val < 4 ↔ x.val < 4) ∧
    (∀ x : Fin 16, (rotA r x).val < 9 ↔ x.val < 9) := by decide

lemma rotB_props : ∀ s : Fin 5,
    (∀ x y : Fin 16, rotB s x = rotB s y → x = y) ∧
    (∀ x y : Fin 16, adjFB (rotB s x).val (rotB s y).val = adjFB x.val y.val) ∧
    (∀ x : Fin 16, (rotB s x).val < 4 ↔ x.val < 4) ∧
    (∀ x : Fin 16, (rotB s x).val < 9 ↔ x.val < 9) := by decide

lemma rotC_props : ∀ t : Fin 7,
    (∀ x y : Fin 16, rotC t x = rotC t y → x = y) ∧
    (∀ x y : Fin 16, adjFB (rotC t x).val (rotC t y).val = adjFB x.val y.val) ∧
    (∀ x : Fin 16, (rotC t x).val < 4 ↔ x.val < 4) ∧
    (∀ x : Fin 16, (rotC t x).val < 9 ↔ x.val < 9) := by decide

lemma validMate_conj {mate : Fin 16 → Fin 16} (hm : ValidMate mate)
    (σ : Fin 16 ≃ Fin 16)
    (hF : ∀ x y : Fin 16, adjFB (σ x).val (σ y).val = adjFB x.val y.val)
    (h4 : ∀ x : Fin 16, (σ x).val < 4 ↔ x.val < 4)
    (h9 : ∀ x : Fin 16, (σ x).val < 9 ↔ x.val < 9) :
    ValidMate (fun x => σ (mate (σ.symm x))) := by
  have hFsymm : ∀ x y : Fin 16, adjFB (σ.symm x).val (σ.symm y).val = adjFB x.val y.val := by
    intro x y; simpa using (hF (σ.symm x) (σ.symm y)).symm
  have h4symm : ∀ x : Fin 16, (σ.symm x).val < 4 ↔ x.val < 4 := by
    intro x; simpa using (h4 (σ.symm x)).symm
  have h9symm : ∀ x : Fin 16, (σ.symm x).val < 9 ↔ x.val < 9 := by
    intro x; simpa using (h9 (σ.symm x)).symm
  have hinv' : Function.Involutive (fun x => σ (mate (σ.symm x))) := fun x => by
    dsimp only; rw [Equiv.symm_apply_apply, hm.invol, Equiv.apply_symm_apply]
  have hnf' : ∀ x, σ (mate (σ.symm x)) ≠ x := fun x h => by
    have := congrArg σ.symm h; simp only [Equiv.symm_apply_apply] at this
    exact hm.noFix (σ.symm x) this
  refine ⟨hinv', hnf', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have := hF (σ.symm x) (mate (σ.symm x))
    rw [Equiv.apply_symm_apply] at this; rw [this, hm.noF]
  · intro x y hxy
    have h1 : adjFB (σ.symm x).val (σ.symm y).val = true := by rwa [hFsymm]
    have h2 := hm.noDist2 (σ.symm x) (σ.symm y) h1
    have h3 := hF (σ.symm y) (mate (σ.symm x))
    rw [Equiv.apply_symm_apply] at h3; rw [h3, h2]
  · intro x hx4 hx9 ⟨hm4, hm9⟩
    have hsx4 : 4 ≤ (σ.symm x).val := by
      by_contra hlt; exact absurd ((h4symm x).mp (by omega)) (by omega)
    have hsx9 : (σ.symm x).val < 9 := (h9symm x).mpr hx9
    have hsm4 : 4 ≤ (mate (σ.symm x)).val := by
      by_contra hlt; have := (h4 (mate (σ.symm x))).mpr (by omega); omega
    have hsm9 : (mate (σ.symm x)).val < 9 := (h9 (mate (σ.symm x))).mp hm9
    exact hm.noIntB (σ.symm x) hsx4 hsx9 ⟨hsm4, hsm9⟩
  · have hcard : (Finset.univ.filter (fun x : Fin 16 => 9 ≤ x.val ∧ (σ (mate (σ.symm x))).val < 9)).card =
        (Finset.univ.filter (fun x : Fin 16 => 9 ≤ x.val ∧ (mate x).val < 9)).card := by
      refine Finset.card_bij (fun x _ => σ.symm x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        refine ⟨?_, (h9 (mate (σ.symm x))).mp hx.2⟩
        by_contra hlt; have := (h9symm x).mp (by omega); omega
      · intro x₁ _ x₂ _ h; exact σ.symm.injective h
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨σ y, ?_, σ.symm_apply_apply y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
        refine ⟨?_, (h9 (mate y)).mpr hy.2⟩
        by_contra hlt; have := (h9 y).mp (by omega); omega
    rw [hcard]; exact hm.crossC5
  · intro P hPA hPB
    let Q : Fin 16 → Bool := fun x => P (σ x)
    have hQA : ∀ x : Fin 16, x.val < 4 → Q x = true := fun x hx => hPA (σ x) ((h4 x).mpr hx)
    have hQB : ∀ x : Fin 16, 4 ≤ x.val → x.val < 9 → Q x = false := fun x hx4 hx9 =>
      hPB (σ x) (by by_contra hlt; have := (h4 x).mp (by omega); omega) ((h9 x).mpr hx9)
    have hQcut := hm.noCutAB Q hQA hQB
    let fSym : Sym2 (Fin 16) → Sym2 (Fin 16) := Sym2.map σ
    have himg : fSym '' ({e0 : Sym2 (Fin 16) | ∃ u v : Fin 16,
        e0 = s(u, v) ∧ Q u = true ∧ Q v = false ∧ (mkGraphRaw mate hm.invol hm.noFix).Adj u v} :
        Set (Sym2 (Fin 16))) =
        ({e0 : Sym2 (Fin 16) | ∃ u v : Fin 16,
        e0 = s(u, v) ∧ P u = true ∧ P v = false ∧
        (mkGraphRaw (fun x => σ (mate (σ.symm x))) hinv' hnf').Adj u v} :
        Set (Sym2 (Fin 16))) := by
      ext e0
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨e1, ⟨u, v, rfl, hQu, hQv, hadj⟩, rfl⟩
        refine ⟨σ u, σ v, rfl, hQu, hQv, ?_⟩
        rcases hadj with hfb | hmt
        · exact Or.inl (by rw [hF u v]; exact hfb)
        · exact Or.inr (by simp [hmt])
      · rintro ⟨u, v, rfl, hPu, hPv, hadj⟩
        refine ⟨s(σ.symm u, σ.symm v), ⟨σ.symm u, σ.symm v, rfl, ?_, ?_, ?_⟩, ?_⟩
        · dsimp only [Q]; simpa using hPu
        · dsimp only [Q]; simpa using hPv
        · rcases hadj with hfb | hmt
          · exact Or.inl (by rw [hFsymm u v]; exact hfb)
          · exact Or.inr (by have := congrArg σ.symm hmt; simpa using this)
        · simp [fSym]
    rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective σ.injective)]
    exact hQcut
  · classical
    rintro ⟨S, T, hS, hT, hST, hSe, hTe⟩
    apply hm.noCover
    let fSym : Sym2 (Fin 16) → Sym2 (Fin 16) := Sym2.map σ.symm
    have hadj_iff : ∀ u v : Fin 16,
        (adjFB u.val v.val = true ∨ mate u = v) ↔
        (adjFB (σ u).val (σ v).val = true ∨ σ (mate (σ.symm (σ u))) = σ v) := by
      intro u v; rw [hF u v, Equiv.symm_apply_apply]
      constructor
      · rintro (h | h); exact Or.inl h; exact Or.inr (congrArg σ h)
      · rintro (h | h); exact Or.inl h; exact Or.inr (σ.injective h)
    have hmem_edge : ∀ e : Sym2 (Fin 16),
        fSym e ∈ (mkGraphRaw mate hm.invol hm.noFix).edgeFinset ↔
          e ∈ (mkGraphRaw (fun x => σ (mate (σ.symm x))) hinv' hnf').edgeFinset := by
      intro e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [fSym, Sym2.map_mk, SimpleGraph.mem_edgeFinset]
        change (adjFB (σ.symm u).val (σ.symm v).val = true ∨ mate (σ.symm u) = σ.symm v) ↔
          (adjFB u.val v.val = true ∨ σ (mate (σ.symm u)) = v)
        have := hadj_iff (σ.symm u) (σ.symm v); simpa using this
    have hcard_filt : ∀ (U : Finset (Sym2 (Fin 16))) (v : Fin 16),
        ((U.image fSym).filter (v ∈ ·)).card = (U.filter (σ v ∈ ·)).card := by
      intro U v
      refine Finset.card_bij (fun e _ => Sym2.map σ e) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_image] at he ⊢
        rcases he with ⟨⟨e', he', rfl⟩, hv⟩
        have hcomp : Sym2.map σ (fSym e') = e' := by
          induction e' using Sym2.ind with | _ u w => simp [fSym]
        rw [hcomp]; refine ⟨he', ?_⟩
        induction e' using Sym2.ind with
        | _ u w =>
          simp only [fSym, Sym2.map_mk, Sym2.mem_iff] at hv ⊢
          rcases hv with rfl | rfl
          · exact Or.inl (by simp)
          · exact Or.inr (by simp)
      · intro e₁ _ e₂ _ h; exact Sym2.map.injective σ.injective h
      · intro e he
        simp only [Finset.mem_filter] at he
        refine ⟨fSym e, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_image]
          refine ⟨⟨e, he.1, rfl⟩, ?_⟩
          induction e using Sym2.ind with
          | _ u w =>
            simp only [fSym, Sym2.map_mk, Sym2.mem_iff] at he ⊢
            rcases he.2 with h | h
            · exact Or.inl (by rw [← h]; simp)
            · exact Or.inr (by rw [← h]; simp)
        · induction e using Sym2.ind with | _ u w => simp [fSym]
    refine ⟨S.image fSym, T.image fSym, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he; rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩; exact (hmem_edge e').mpr (hS he')
    · intro e he; rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩; exact (hmem_edge e').mpr (hT he')
    · ext e; simp only [Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨e', he', rfl⟩ | ⟨e', he', rfl⟩)
        · exact (hmem_edge e').mpr (hS he')
        · exact (hmem_edge e').mpr (hT he')
      · intro he
        let e' := Sym2.map σ e
        have hfe' : fSym e' = e := by induction e using Sym2.ind with | _ u w => simp [e', fSym]
        have he'G : e' ∈ S ∪ T := by rw [hST]; rw [← hfe'] at he; exact (hmem_edge e').mp he
        rcases Finset.mem_union.mp he'G with h1 | h2
        · exact Or.inl ⟨e', h1, hfe'⟩
        · exact Or.inr ⟨e', h2, hfe'⟩
    · intro v; rw [hcard_filt S v]; exact hSe (σ v)
    · intro v; rw [hcard_filt T v]; exact hTe (σ v)

lemma validMate_AB_bounds {mate : Fin 16 → Fin 16} (hm : ValidMate mate) :
    let AB := Finset.univ.filter (fun x : Fin 16 => x.val < 4 ∧ 4 ≤ (mate x).val ∧ (mate x).val < 9)
    1 ≤ AB.card ∧ AB.card ≤ 2 := by
  let AB := Finset.univ.filter (fun x : Fin 16 => x.val < 4 ∧ 4 ≤ (mate x).val ∧ (mate x).val < 9)
  let AC := Finset.univ.filter (fun x : Fin 16 => x.val < 4 ∧ 9 ≤ (mate x).val)
  let BA := Finset.univ.filter (fun x : Fin 16 => 4 ≤ x.val ∧ x.val < 9 ∧ (mate x).val < 4)
  let BC := Finset.univ.filter (fun x : Fin 16 => 4 ≤ x.val ∧ x.val < 9 ∧ 9 ≤ (mate x).val)
  let CA := Finset.univ.filter (fun x : Fin 16 => 9 ≤ x.val ∧ (mate x).val < 4)
  let CB := Finset.univ.filter (fun x : Fin 16 => 9 ≤ x.val ∧ 4 ≤ (mate x).val ∧ (mate x).val < 9)
  let Aset := Finset.univ.filter (fun x : Fin 16 => x.val < 4)
  let Bset := Finset.univ.filter (fun x : Fin 16 => 4 ≤ x.val ∧ x.val < 9)
  let Cset := Finset.univ.filter (fun x : Fin 16 => 9 ≤ x.val)
  let crossC := Finset.univ.filter (fun x : Fin 16 => 9 ≤ x.val ∧ (mate x).val < 9)
  have hAcard : Aset.card = 4 := by decide
  have hBcard : Bset.card = 5 := by decide
  have hCcard : Cset.card = 7 := by decide
  have hA_sum : AB.card + AC.card = 4 := by
    have hd : Disjoint AB AC := Finset.disjoint_left.mpr fun x h1 h2 => by
      simp only [AB, AC, Finset.mem_filter] at h1 h2; omega
    have hu : AB ∪ AC = Aset := by
      ext x; simp only [AB, AC, Aset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hx; have := hm.noIntA x hx; omega
    rw [← Finset.card_union_of_disjoint hd, hu, hAcard]
  have hB_sum : BA.card + BC.card = 5 := by
    have hd : Disjoint BA BC := Finset.disjoint_left.mpr fun x h1 h2 => by
      simp only [BA, BC, Finset.mem_filter] at h1 h2; omega
    have hu : BA ∪ BC = Bset := by
      ext x; simp only [BA, BC, Bset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; have := hm.noIntB x h1 h2; omega
    rw [← Finset.card_union_of_disjoint hd, hu, hBcard]
  have hC_sum : CA.card + CB.card = crossC.card := by
    have hd : Disjoint CA CB := Finset.disjoint_left.mpr fun x h1 h2 => by
      simp only [CA, CB, Finset.mem_filter] at h1 h2; omega
    have hu : CA ∪ CB = crossC := by
      ext x; simp only [CA, CB, crossC, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [← Finset.card_union_of_disjoint hd, hu]
  have hC_le : crossC.card ≤ 7 := by
    rw [← hCcard]
    refine Finset.card_le_card fun x hx => ?_
    simp only [crossC, Cset, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.1
  have hAB_BA : AB.card = BA.card := by
    refine Finset.card_bij (fun x _ => mate x) ?_ (fun _ _ _ _ h => hm.invol.injective h) ?_
    · intro x hx
      simp only [AB, BA, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.2.1, hx.2.2, by rw [hm.invol x]; exact hx.1⟩
    · intro y hy
      simp only [BA, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨mate y, ?_, hm.invol y⟩
      simp only [AB, Finset.mem_filter, Finset.mem_univ, true_and, hm.invol y]
      exact ⟨hy.2.2, hy.1, hy.2.1⟩
  have hAC_CA : AC.card = CA.card := by
    refine Finset.card_bij (fun x _ => mate x) ?_ (fun _ _ _ _ h => hm.invol.injective h) ?_
    · intro x hx
      simp only [AC, CA, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.2, by rw [hm.invol x]; exact hx.1⟩
    · intro y hy
      simp only [CA, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨mate y, ?_, hm.invol y⟩
      simp only [AC, Finset.mem_filter, Finset.mem_univ, true_and, hm.invol y]
      exact ⟨hy.2, hy.1⟩
  have hBC_CB : BC.card = CB.card := by
    refine Finset.card_bij (fun x _ => mate x) ?_ (fun _ _ _ _ h => hm.invol.injective h) ?_
    · intro x hx
      simp only [BC, CB, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.2.2, by rw [hm.invol x]; exact hx.1, by rw [hm.invol x]; exact hx.2.1⟩
    · intro y hy
      simp only [CB, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨mate y, ?_, hm.invol y⟩
      simp only [BC, Finset.mem_filter, Finset.mem_univ, true_and, hm.invol y]
      exact ⟨hy.2.1, hy.2.2, hy.1⟩
  have hC5 : 5 ≤ crossC.card := hm.crossC5
  change 1 ≤ AB.card ∧ AB.card ≤ 2
  omega

lemma validMate_false {mate : Fin 16 → Fin 16} (hm : ValidMate mate) : False := by
  have hAB1 := (validMate_AB_bounds hm).1
  have hAB_ne : (Finset.univ.filter (fun x : Fin 16 => x.val < 4 ∧ 4 ≤ (mate x).val ∧ (mate x).val < 9)).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨x0, hx0⟩ := hAB_ne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx0
  rcases hx0 with ⟨hx0_4, hmx0_4, hmx0_9⟩
  let r : Fin 4 := ⟨(4 - x0.val) % 4, Nat.mod_lt _ (by omega)⟩
  let s : Fin 5 := ⟨(5 - ((mate x0).val - 4)) % 5, Nat.mod_lt _ (by omega)⟩
  let σA : Fin 16 ≃ Fin 16 := Equiv.ofBijective (rotA r) (Finite.injective_iff_bijective.mp (rotA_props r).1)
  let σB : Fin 16 ≃ Fin 16 := Equiv.ofBijective (rotB s) (Finite.injective_iff_bijective.mp (rotB_props s).1)
  let mA := fun x => σA (mate (σA.symm x))
  have hmA : ValidMate mA := validMate_conj hm σA (rotA_props r).2.1 (rotA_props r).2.2.1 (rotA_props r).2.2.2
  let m1 := fun x => σB (mA (σB.symm x))
  have hm1 : ValidMate m1 := validMate_conj hmA σB (rotB_props s).2.1 (rotB_props s).2.2.1 (rotB_props s).2.2.2
  have hm1_0 : m1 0 = 4 := by
    have hσA_x0 : σA x0 = 0 := by
      apply Fin.ext; change (rotA r x0).val = 0
      unfold rotA; rw [dif_pos hx0_4]; dsimp only [r]; omega
    have hσB_0 : σB 0 = 0 := by
      apply Fin.ext; change (rotB s 0).val = 0; unfold rotB; simp
    have hσA_mx0 : σA (mate x0) = mate x0 := by
      apply Fin.ext; change (rotA r (mate x0)).val = (mate x0).val
      unfold rotA; rw [dif_neg (by omega)]
    have hσB_mx0 : σB (mate x0) = 4 := by
      apply Fin.ext; change (rotB s (mate x0)).val = 4
      unfold rotB; rw [dif_neg (by omega), dif_pos hmx0_9]
      dsimp only [s]; omega
    have h1 : σB.symm 0 = 0 := σB.symm_apply_eq.mpr hσB_0.symm
    have h2 : σA.symm 0 = x0 := σA.symm_apply_eq.mpr hσA_x0.symm
    dsimp only [m1, mA]
    rw [h1, h2, hσA_mx0, hσB_mx0]
  have h1or2 : 9 ≤ (m1 1).val ∨ 9 ≤ (m1 2).val := by
    by_contra hlt
    push Not at hlt
    have hAB2 := (validMate_AB_bounds hm1).2
    have hsub : ({(0 : Fin 16), 1, 2} : Finset (Fin 16)) ⊆
        Finset.univ.filter (fun x : Fin 16 => x.val < 4 ∧ 4 ≤ (m1 x).val ∧ (m1 x).val < 9) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl | rfl
      · rw [hm1_0]; decide
      · exact ⟨by decide, hm1.noIntA 1 (by decide), hlt.1⟩
      · exact ⟨by decide, hm1.noIntA 2 (by decide), hlt.2⟩
    have hcard3 : ({(0 : Fin 16), 1, 2} : Finset (Fin 16)).card = 3 := by decide
    have hle := Finset.card_le_card hsub
    omega
  rcases h1or2 with hm1_1 | hm1_2
  · let t : Fin 7 := ⟨(7 - ((m1 1).val - 9)) % 7, Nat.mod_lt _ (by omega)⟩
    let σC : Fin 16 ≃ Fin 16 := Equiv.ofBijective (rotC t) (Finite.injective_iff_bijective.mp (rotC_props t).1)
    let m2 := fun x => σC (m1 (σC.symm x))
    have hm2 : ValidMate m2 := validMate_conj hm1 σC (rotC_props t).2.1 (rotC_props t).2.2.1 (rotC_props t).2.2.2
    have hm2_0 : m2 0 = 4 := by
      have h0 : σC 0 = 0 := by apply Fin.ext; change (rotC t 0).val = 0; unfold rotC; simp
      have h4 : σC 4 = 4 := by apply Fin.ext; change (rotC t 4).val = 4; unfold rotC; simp
      have h0s : σC.symm 0 = 0 := σC.symm_apply_eq.mpr h0.symm
      dsimp only [m2]; rw [h0s, hm1_0, h4]
    have hm2_1 : m2 1 = 9 := by
      have h1 : σC 1 = 1 := by apply Fin.ext; change (rotC t 1).val = 1; unfold rotC; simp
      have h1s : σC.symm 1 = 1 := σC.symm_apply_eq.mpr h1.symm
      have hm1_9 : σC (m1 1) = 9 := by
        apply Fin.ext; change (rotC t (m1 1)).val = 9
        unfold rotC; rw [dif_neg (by omega)]; dsimp only [t]
        have := (m1 1).isLt; omega
      dsimp only [m2]; rw [h1s, hm1_9]
    have hag1 := agrees_setPair hm2 (agrees_m0 hm2 hm2_0) 1
    rw [hm2_1] at hag1
    exact checkCert_sound hm2 cert1 (setPair m0 1 9) hag1 cert_valid_1
  · let t : Fin 7 := ⟨(7 - ((m1 2).val - 9)) % 7, Nat.mod_lt _ (by omega)⟩
    let σC : Fin 16 ≃ Fin 16 := Equiv.ofBijective (rotC t) (Finite.injective_iff_bijective.mp (rotC_props t).1)
    let m2 := fun x => σC (m1 (σC.symm x))
    have hm2 : ValidMate m2 := validMate_conj hm1 σC (rotC_props t).2.1 (rotC_props t).2.2.1 (rotC_props t).2.2.2
    have hm2_0 : m2 0 = 4 := by
      have h0 : σC 0 = 0 := by apply Fin.ext; change (rotC t 0).val = 0; unfold rotC; simp
      have h4 : σC 4 = 4 := by apply Fin.ext; change (rotC t 4).val = 4; unfold rotC; simp
      have h0s : σC.symm 0 = 0 := σC.symm_apply_eq.mpr h0.symm
      dsimp only [m2]; rw [h0s, hm1_0, h4]
    have hm2_2 : m2 2 = 9 := by
      have h2 : σC 2 = 2 := by apply Fin.ext; change (rotC t 2).val = 2; unfold rotC; simp
      have h2s : σC.symm 2 = 2 := σC.symm_apply_eq.mpr h2.symm
      have hm2_9 : σC (m1 2) = 9 := by
        apply Fin.ext; change (rotC t (m1 2)).val = 9
        unfold rotC; rw [dif_neg (by omega)]; dsimp only [t]
        have := (m1 2).isLt; omega
      dsimp only [m2]; rw [h2s, hm2_9]
    have hag2 := agrees_setPair hm2 (agrees_m0 hm2 hm2_0) 2
    rw [hm2_2] at hag2
    exact checkCert_sound hm2 cert2 (setPair m0 2 9) hag2 cert_valid_2

/- ### 6. Abstract `[4, 5, 7]` 2-factor transfer to `Fin 16` -/

lemma cycle_getVert_inj {V : Type*} {F : SimpleGraph V} {u0 : V} {c : F.Walk u0 u0}
    (hc : c.IsCycle) {i j : Nat} (hi : i < c.length) (hj : j < c.length)
    (heq : c.getVert i = c.getVert j) : i = j := by
  have hnodup : c.support.tail.Nodup := hc.support_nodup
  have hlen_supp : c.support.length = c.length + 1 := c.length_support
  have htail_get : ∀ k (hk0 : 0 < k) (hk : k ≤ c.length),
      c.support.tail[k - 1]'(by simp [hlen_supp]; omega) = c.getVert k := by
    intro k hk0 hk
    rw [List.getElem_tail]
    have hidx : k - 1 + 1 = k := by omega
    have hs := (c.getVert_eq_support_getElem hk).symm
    convert hs using 2
  by_cases hi0 : i = 0
  · subst hi0
    by_contra hj0
    have hlast : c.getVert c.length = c.getVert 0 := by
      rw [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
    have h1 := htail_get j (by omega) (by omega)
    have h2 := (htail_get c.length (by have := hc.three_le_length; omega) le_rfl).trans hlast
    have hidx := (List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨j - 1, by simp [hlen_supp]; omega⟩)
      (a₂ := ⟨c.length - 1, by simp [hlen_supp]; omega⟩)
      (by simp only [h1, h2, heq])
    have := congrArg Fin.val hidx; dsimp only at this; omega
  · by_cases hj0 : j = 0
    · subst hj0
      have hlast : c.getVert c.length = c.getVert 0 := by
        rw [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
      have h1 := htail_get i (by omega) (by omega)
      have h2 := (htail_get c.length (by have := hc.three_le_length; omega) le_rfl).trans hlast
      have hidx := (List.nodup_iff_injective_getElem.mp hnodup)
        (a₁ := ⟨i - 1, by simp [hlen_supp]; omega⟩)
        (a₂ := ⟨c.length - 1, by simp [hlen_supp]; omega⟩)
        (by simp only [h1, h2, heq])
      have := congrArg Fin.val hidx; dsimp only at this; omega
    · have h1 := htail_get i (by omega) (by omega)
      have h2 := htail_get j (by omega) (by omega)
      have hidx := (List.nodup_iff_injective_getElem.mp hnodup)
        (a₁ := ⟨i - 1, by simp [hlen_supp]; omega⟩)
        (a₂ := ⟨j - 1, by simp [hlen_supp]; omega⟩)
        (by simp only [h1, h2, heq])
      have := congrArg Fin.val hidx; dsimp only at this; omega

lemma mem_cycle_verts_iff {V : Type*} {F : SimpleGraph V} {u0 : V} {c : F.Walk u0 u0}
    (hc : c.IsCycle) (v : V) :
    v ∈ c.toSubgraph.verts ↔ ∃ i < c.length, c.getVert i = v := by
  rw [SimpleGraph.Walk.mem_verts_toSubgraph]
  constructor
  · intro hv
    rw [SimpleGraph.Walk.mem_support_iff_exists_getVert] at hv
    rcases hv with ⟨i, rfl, hi⟩
    by_cases hilt : i < c.length
    · exact ⟨i, hilt, rfl⟩
    · have hieq : i = c.length := by omega
      subst hieq
      refine ⟨0, Nat.lt_of_lt_of_le (by omega : 0 < 3) hc.three_le_length, ?_⟩
      rw [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
  · rintro ⟨i, _, rfl⟩
    exact SimpleGraph.Walk.getVert_mem_support c i

lemma cycle_adj_succ {V : Type*} {F : SimpleGraph V} {u0 : V} {c : F.Walk u0 u0}
    {i : Nat} (hi : i < c.length) :
    F.Adj (c.getVert i) (c.getVert ((i + 1) % c.length)) := by
  have hadj := c.adj_getVert_succ hi
  by_cases hlast : i + 1 < c.length
  · rwa [Nat.mod_eq_of_lt hlast]
  · have heq : i + 1 = c.length := by omega
    rw [heq, Nat.mod_self, SimpleGraph.Walk.getVert_zero]
    rwa [heq, SimpleGraph.Walk.getVert_length] at hadj

lemma even_card_of_invol_filter {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (m : V → V) (hi : Function.Involutive m) (hnf : ∀ x, m x ≠ x)
    (hclosed : ∀ x ∈ S, m x ∈ S) : Even S.card := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_cases hemp : S = ∅
    · rw [hemp, Finset.card_empty] at hcard; rw [← hcard]; exact ⟨0, rfl⟩
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hmx : m x ∈ S := hclosed x hx
      let S' := (S.erase x).erase (m x)
      have hS'_card : S'.card + 2 = S.card := by
        have h1 : m x ∈ S.erase x := Finset.mem_erase.mpr ⟨hnf x, hmx⟩
        have h2 : S'.card + 1 = (S.erase x).card := Finset.card_erase_add_one h1
        have h3 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
        omega
      have hS'_closed : ∀ y ∈ S', m y ∈ S' := by
        intro y hy
        simp only [S', Finset.mem_erase] at hy ⊢
        refine ⟨?_, ?_, hclosed y hy.2.2⟩
        · intro h; exact hy.2.1 (by rw [← hi y, h, hi x])
        · intro h; exact hy.1 (by rw [← hi y, h])
      have hev := ih S'.card (by omega) S' hS'_closed rfl
      rcases hev with ⟨r, hr⟩
      exact ⟨r + 1, by omega⟩

theorem main_proof :
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
  classical
  intro V _ _ G F _ mate rs hCy hd hu hF hm hn hsep ha htri _ hcut hNp hl
  cases rs with
  | nil => simp at hl
  | cons p1 rest1 =>
    cases rest1 with
    | nil => simp at hl
    | cons p2 rest2 =>
      cases rest2 with
      | nil => simp at hl
      | cons p3 rest3 =>
        cases rest3 with
        | cons _ _ => simp at hl
        | nil =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hl
          rcases p1 with ⟨a1, c1⟩
          rcases p2 with ⟨a2, c2⟩
          rcases p3 with ⟨a3, c3⟩
          have hc1 : c1.IsCycle := hCy ⟨a1, c1⟩ (by simp)
          have hc2 : c2.IsCycle := hCy ⟨a2, c2⟩ (by simp)
          have hc3 : c3.IsCycle := hCy ⟨a3, c3⟩ (by simp)
          have hl1 : c1.length = 4 := hl.1
          have hl2 : c2.length = 5 := hl.2.1
          have hl3 : c3.length = 7 := hl.2.2
          have hdisj12 : Disjoint c1.toSubgraph.verts c2.toSubgraph.verts := by
            simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
              forall_eq_or_imp, forall_eq] at hd
            exact hd.1.1
          have hdisj13 : Disjoint c1.toSubgraph.verts c3.toSubgraph.verts := by
            simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
              forall_eq_or_imp, forall_eq] at hd
            exact hd.1.2
          have hdisj23 : Disjoint c2.toSubgraph.verts c3.toSubgraph.verts := by
            simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
              forall_eq_or_imp, forall_eq] at hd
            exact hd.2.1
          have hcover : ∀ v : V, v ∈ c1.toSubgraph.verts ∨ v ∈ c2.toSubgraph.verts ∨ v ∈ c3.toSubgraph.verts := by
            intro v
            obtain ⟨p, hp, hv⟩ := hu v
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl
            · exact Or.inl hv
            · exact Or.inr (Or.inl hv)
            · exact Or.inr (Or.inr hv)
          let eFun : Fin 16 → V := fun x =>
            if x.val < 4 then c1.getVert x.val
            else if x.val < 9 then c2.getVert (x.val - 4)
            else c3.getVert (x.val - 9)
          have heFun_mem1 : ∀ x : Fin 16, x.val < 4 → eFun x ∈ c1.toSubgraph.verts := by
            intro x hx
            dsimp only [eFun]; rw [if_pos hx]
            exact (mem_cycle_verts_iff hc1 _).mpr ⟨x.val, by omega, rfl⟩
          have heFun_mem2 : ∀ x : Fin 16, 4 ≤ x.val → x.val < 9 → eFun x ∈ c2.toSubgraph.verts := by
            intro x hx1 hx2
            dsimp only [eFun]; rw [if_neg (by omega), if_pos hx2]
            exact (mem_cycle_verts_iff hc2 _).mpr ⟨x.val - 4, by omega, rfl⟩
          have heFun_mem3 : ∀ x : Fin 16, 9 ≤ x.val → eFun x ∈ c3.toSubgraph.verts := by
            intro x hx
            dsimp only [eFun]; rw [if_neg (by omega), if_neg (by omega)]
            exact (mem_cycle_verts_iff hc3 _).mpr ⟨x.val - 9, by omega, rfl⟩
          have heInj : Function.Injective eFun := by
            intro x y hxy
            by_cases hx4 : x.val < 4
            · by_cases hy4 : y.val < 4
              · dsimp only [eFun] at hxy; rw [if_pos hx4, if_pos hy4] at hxy
                exact Fin.ext (cycle_getVert_inj hc1 (by omega) (by omega) hxy)
              · by_cases hy9 : y.val < 9
                · exfalso; have h1 := heFun_mem1 x hx4; have h2 := heFun_mem2 y (by omega) hy9
                  rw [hxy] at h1; exact Set.disjoint_left.mp hdisj12 h1 h2
                · exfalso; have h1 := heFun_mem1 x hx4; have h2 := heFun_mem3 y (by omega)
                  rw [hxy] at h1; exact Set.disjoint_left.mp hdisj13 h1 h2
            · by_cases hx9 : x.val < 9
              · by_cases hy4 : y.val < 4
                · exfalso; have h1 := heFun_mem1 y hy4; have h2 := heFun_mem2 x (by omega) hx9
                  rw [← hxy] at h1; exact Set.disjoint_left.mp hdisj12 h1 h2
                · by_cases hy9 : y.val < 9
                  · dsimp only [eFun] at hxy
                    rw [if_neg hx4, if_pos hx9, if_neg hy4, if_pos hy9] at hxy
                    have hsub := cycle_getVert_inj hc2 (by omega) (by omega) hxy
                    exact Fin.ext (by omega)
                  · exfalso; have h1 := heFun_mem2 x (by omega) hx9; have h2 := heFun_mem3 y (by omega)
                    rw [hxy] at h1; exact Set.disjoint_left.mp hdisj23 h1 h2
              · by_cases hy4 : y.val < 4
                · exfalso; have h1 := heFun_mem1 y hy4; have h2 := heFun_mem3 x (by omega)
                  rw [← hxy] at h1; exact Set.disjoint_left.mp hdisj13 h1 h2
                · by_cases hy9 : y.val < 9
                  · exfalso; have h1 := heFun_mem2 y (by omega) hy9; have h2 := heFun_mem3 x (by omega)
                    rw [← hxy] at h1; exact Set.disjoint_left.mp hdisj23 h1 h2
                  · dsimp only [eFun] at hxy
                    rw [if_neg hx4, if_neg hx9, if_neg hy4, if_neg hy9] at hxy
                    have hsub := cycle_getVert_inj hc3 (by omega) (by omega) hxy
                    exact Fin.ext (by omega)
          have heSurj : Function.Surjective eFun := by
            intro v
            rcases hcover v with hv1 | hv2 | hv3
            · obtain ⟨i, hi, rfl⟩ := (mem_cycle_verts_iff hc1 v).mp hv1
              refine ⟨⟨i, by omega⟩, ?_⟩
              dsimp only [eFun]; rw [if_pos (by omega)]
            · obtain ⟨j, hj, rfl⟩ := (mem_cycle_verts_iff hc2 v).mp hv2
              refine ⟨⟨4 + j, by omega⟩, ?_⟩
              dsimp only [eFun]; rw [if_neg (by omega), if_pos (by omega)]; simp
            · obtain ⟨k, hk, rfl⟩ := (mem_cycle_verts_iff hc3 v).mp hv3
              refine ⟨⟨9 + k, by omega⟩, ?_⟩
              dsimp only [eFun]; rw [if_neg (by omega), if_neg (by omega)]; simp
          let e : Fin 16 ≃ V := Equiv.ofBijective eFun ⟨heInj, heSurj⟩
          have hF_fwd : ∀ x : Fin 16, F.Adj (e x) (e ⟨nextF x.val, nextF_ltN x.isLt⟩) := by
            intro x
            change F.Adj (eFun x) (eFun ⟨nextF x.val, nextF_ltN x.isLt⟩)
            by_cases hx4 : x.val < 4
            · have hnx : nextF x.val < 4 := by simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega
              dsimp only [eFun]; rw [if_pos hx4, if_pos hnx]
              have hmod : nextF x.val = (x.val + 1) % c1.length := by
                rw [hl1]; simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega
              rw [hmod]; exact cycle_adj_succ (by omega)
            · by_cases hx9 : x.val < 9
              · have hnx4 : ¬ (nextF x.val < 4) := by simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega
                have hnx9 : nextF x.val < 9 := by simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega
                dsimp only [eFun]; rw [if_neg hx4, if_pos hx9, if_neg hnx4, if_pos hnx9]
                have hmod : nextF x.val - 4 = ((x.val - 4) + 1) % c2.length := by
                  rw [hl2]; simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega
                rw [hmod]; exact cycle_adj_succ (by omega)
              · have hnx4 : ¬ (nextF x.val < 4) := by simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega
                have hnx9 : ¬ (nextF x.val < 9) := by simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega
                dsimp only [eFun]; rw [if_neg hx4, if_neg hx9, if_neg hnx4, if_neg hnx9]
                have hmod : nextF x.val - 9 = ((x.val - 9) + 1) % c3.length := by
                  rw [hl3]; simp only [nextF, Nat.blt_eq, beq_iff_eq]; split_ifs <;> omega
                rw [hmod]; exact cycle_adj_succ (by omega)
          have hF_bwd : ∀ x : Fin 16, F.Adj (e x) (e ⟨prevF x.val, prevF_ltN x.isLt⟩) := by
            intro x
            have hpn : nextF (prevF x.val) = x.val := nextF_prevF x
            have h := hF_fwd ⟨prevF x.val, prevF_ltN x.isLt⟩
            have heq : (⟨nextF (prevF x.val), nextF_ltN (prevF_ltN x.isLt)⟩ : Fin 16) = x := Fin.ext hpn
            rw [heq] at h; exact h.symm
          have hF_iff : ∀ x y : Fin 16, F.Adj (e x) (e y) ↔ adjFB x.val y.val = true := by
            intro x y
            let p : Fin 16 := ⟨prevF x.val, prevF_ltN x.isLt⟩
            let q : Fin 16 := ⟨nextF x.val, nextF_ltN x.isLt⟩
            have hpq : e p ≠ e q := fun h => prevF_ne_nextF x (congrArg Fin.val (e.injective h))
            have hpair_sub : ({e p, e q} : Set V) ⊆ F.neighborSet (e x) := by
              intro w hw
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
              rcases hw with rfl | rfl
              · exact hF_bwd x
              · exact hF_fwd x
            have hpair_ncard : ({e p, e q} : Set V).ncard = 2 := Set.ncard_pair hpq
            have hnbr_eq : ({e p, e q} : Set V) = F.neighborSet (e x) :=
              Set.eq_of_subset_of_ncard_le hpair_sub (by rw [hpair_ncard, hF (e x)]) (Set.toFinite _)
            constructor
            · intro hadj
              have hmem : e y ∈ ({e p, e q} : Set V) := hnbr_eq.symm ▸ hadj
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
              rcases hmem with h1 | h2
              · have hy : y = p := e.injective h1; rw [hy]; exact prevF_adjFB x
              · have hy : y = q := e.injective h2; rw [hy]; exact nextF_adjFB x
            · intro hadj
              unfold adjFB at hadj
              simp only [Bool.or_eq_true, beq_iff_eq] at hadj
              rcases hadj with h1 | h2
              · have hy : y = p := Fin.ext h1; rw [hy]; exact hF_bwd x
              · have hy : y = q := Fin.ext h2; rw [hy]; exact hF_fwd x
          let m : Fin 16 → Fin 16 := fun x => e.symm (mate (e x))
          have hm_invol : Function.Involutive m := fun x => by
            dsimp only [m]; rw [Equiv.apply_symm_apply, hm, Equiv.symm_apply_apply]
          have hm_noFix : ∀ x, m x ≠ x := fun x h => by
            have := congrArg e h; simp only [m, Equiv.apply_symm_apply] at this; exact hn (e x) this
          have hm_noF : ∀ x, adjFB x.val (m x).val = false := by
            intro x; by_contra h
            have ht : adjFB x.val (m x).val = true := Bool.eq_true_of_not_eq_false h
            have hf := (hF_iff x (m x)).mpr ht
            simp only [m, Equiv.apply_symm_apply] at hf; exact hsep (e x) hf
          have hm_noDist2 : ∀ x y : Fin 16, adjFB x.val y.val = true → adjFB y.val (m x).val = false := by
            intro x y hxy; by_contra h
            have hyz : adjFB y.val (m x).val = true := Bool.eq_true_of_not_eq_false h
            have hGxy : G.Adj (e x) (e y) := (ha _ _).mpr (Or.inl ((hF_iff x y).mpr hxy))
            have hGyz : G.Adj (e y) (e (m x)) := (ha _ _).mpr (Or.inl ((hF_iff y (m x)).mpr hyz))
            have hGxz : G.Adj (e x) (e (m x)) := (ha _ _).mpr (Or.inr (by simp [m]))
            have hne_xy : e x ≠ e y := hGxy.ne
            have hne_yz : e y ≠ e (m x) := hGyz.ne
            have hne_xz : e x ≠ e (m x) := hGxz.ne
            apply htri ({e x, e y, e (m x)} : Finset V)
            refine ⟨?_, ?_⟩
            · intro u hu v hv huv
              simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
                Set.mem_singleton_iff] at hu hv
              rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
              · exact absurd rfl huv
              · exact hGxy
              · exact hGxz
              · exact hGxy.symm
              · exact absurd rfl huv
              · exact hGyz
              · exact hGxz.symm
              · exact hGyz.symm
              · exact absurd rfl huv
            · rw [Finset.card_insert_of_notMem (by simp [hne_xy, hne_xz]), Finset.card_pair hne_yz]
          have hFtoG : F ≤ G := fun u v h => (ha u v).mpr (Or.inl h)
          have hm_noIntB : ∀ x : Fin 16, 4 ≤ x.val → x.val < 9 → ¬ (4 ≤ (m x).val ∧ (m x).val < 9) := by
            let L : Set V := c2.toSubgraph.verts
            have hPL : ∃ u0, ∃ p : G.Walk u0 u0, p.IsCycle ∧ p.toSubgraph.verts ⊆ L := by
              refine ⟨a2, c2.mapLe hFtoG, hc2.mapLe hFtoG, ?_⟩
              intro v hv
              rw [SimpleGraph.Walk.mem_verts_toSubgraph, SimpleGraph.Walk.mapLe,
                SimpleGraph.Walk.support_map] at hv
              rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
              exact (SimpleGraph.Walk.mem_verts_toSubgraph c2).mpr hw
            have hPLc : ∃ u0, ∃ p : G.Walk u0 u0, p.IsCycle ∧ p.toSubgraph.verts ⊆ Lᶜ := by
              refine ⟨a1, c1.mapLe hFtoG, hc1.mapLe hFtoG, ?_⟩
              intro v hv
              rw [SimpleGraph.Walk.mem_verts_toSubgraph, SimpleGraph.Walk.mapLe,
                SimpleGraph.Walk.support_map] at hv
              rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
              exact Set.disjoint_left.mp hdisj12 ((SimpleGraph.Walk.mem_verts_toSubgraph c1).mpr hw)
            have hcut4 := hcut L hPL hPLc
            let crossB : Finset (Fin 16) :=
              Finset.univ.filter (fun x : Fin 16 => 4 ≤ x.val ∧ x.val < 9 ∧ ¬ (4 ≤ (m x).val ∧ (m x).val < 9))
            have hcut_eq : ({e0 : Sym2 V | ∃ u v, e0 = s(u, v) ∧ u ∈ L ∧ v ∉ L ∧ G.Adj u v} : Set (Sym2 V)) =
                ((crossB.image (fun x => s(e x, e (m x))) : Finset (Sym2 V)) : Set (Sym2 V)) := by
              ext e0
              simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, crossB,
                Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨u, v, rfl, haL, hbL, hab⟩
                let x := e.symm u; let y := e.symm v
                have hxB : 4 ≤ x.val ∧ x.val < 9 := by
                  by_contra h
                  by_cases h4 : x.val < 4
                  · have h1 := heFun_mem1 x h4; have heq : eFun x = u := e.apply_symm_apply u
                    rw [heq] at h1; exact Set.disjoint_left.mp hdisj12 h1 haL
                  · have h3 := heFun_mem3 x (by omega); have heq : eFun x = u := e.apply_symm_apply u
                    rw [heq] at h3; exact Set.disjoint_left.mp hdisj23 haL h3
                have hyB : ¬ (4 ≤ y.val ∧ y.val < 9) := by
                  rintro ⟨h1, h2⟩
                  have hm2 := heFun_mem2 y h1 h2; have heq : eFun y = v := e.apply_symm_apply v
                  rw [heq] at hm2; exact hbL hm2
                have hnotF : ¬ F.Adj u v := by
                  intro hf
                  have hfb : adjFB x.val y.val = true := by
                    have := (hF_iff x y).mp; simp only [x, y, Equiv.apply_symm_apply] at this; exact this hf
                  have hno : ∀ u0 v0 : Fin 16, 4 ≤ u0.val → u0.val < 9 → ¬ (4 ≤ v0.val ∧ v0.val < 9) → adjFB u0.val v0.val = false := by decide
                  rw [hno x y hxB.1 hxB.2 hyB] at hfb; cases hfb
                have hmate : mate u = v := by
                  rcases (ha u v).mp hab with hf | hmt
                  · exact absurd hf hnotF
                  · exact hmt
                have hmx : m x = y := by dsimp only [m, x, y]; rw [Equiv.apply_symm_apply, hmate]
                refine ⟨x, ⟨hxB.1, hxB.2, by rw [hmx]; exact hyB⟩, ?_⟩
                simp [x, y, hmx]
              · rintro ⟨x, ⟨hx1, hx2, hmx⟩, rfl⟩
                refine ⟨e x, e (m x), rfl, heFun_mem2 x hx1 hx2, ?_, (ha _ _).mpr (Or.inr (by simp [m]))⟩
                intro hmem
                by_cases h4 : (m x).val < 4
                · exact Set.disjoint_left.mp hdisj12 (heFun_mem1 (m x) h4) hmem
                · exact Set.disjoint_left.mp hdisj23 hmem (heFun_mem3 (m x) (by omega))
            have h4le : 4 ≤ crossB.card := by
              dsimp only at hcut4
              rw [hcut_eq, Set.ncard_coe_finset] at hcut4
              exact le_trans hcut4 Finset.card_image_le
            let BB := Finset.univ.filter (fun x : Fin 16 => 4 ≤ x.val ∧ x.val < 9)
            let intB := Finset.univ.filter (fun x : Fin 16 => 4 ≤ x.val ∧ x.val < 9 ∧ 4 ≤ (m x).val ∧ (m x).val < 9)
            have hBB_card : BB.card = 5 := by decide
            have hpart : intB.card + crossB.card = BB.card := by
              have hdisjB : Disjoint intB crossB :=
                Finset.disjoint_left.mpr fun x h1 h2 => by
                  simp only [intB, crossB, Finset.mem_filter] at h1 h2; omega
              have hunion : intB ∪ crossB = BB := by
                ext x
                simp only [intB, crossB, BB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
                omega
              rw [← Finset.card_union_of_disjoint hdisjB, hunion]
            have hint_even : Even intB.card := by
              refine even_card_of_invol_filter intB m hm_invol hm_noFix ?_
              intro x hx
              simp only [intB, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              exact ⟨hx.2.2.1, hx.2.2.2, by rw [hm_invol x]; exact hx.1, by rw [hm_invol x]; exact hx.2.1⟩
            rcases hint_even with ⟨r, hr⟩
            have hint0 : intB.card = 0 := by omega
            intro x hx1 hx2 hmx
            have hxmem : x ∈ intB := by
              simp only [intB, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hx1, hx2, hmx.1, hmx.2⟩
            have hpos := Finset.card_pos.mpr ⟨x, hxmem⟩
            omega
          have hm_crossC5 : 5 ≤ (Finset.univ.filter (fun x : Fin 16 => 9 ≤ x.val ∧ (m x).val < 9)).card := by
            let L : Set V := c3.toSubgraph.verts
            have hPL : ∃ u0, ∃ p : G.Walk u0 u0, p.IsCycle ∧ p.toSubgraph.verts ⊆ L := by
              refine ⟨a3, c3.mapLe hFtoG, hc3.mapLe hFtoG, ?_⟩
              intro v hv
              rw [SimpleGraph.Walk.mem_verts_toSubgraph, SimpleGraph.Walk.mapLe,
                SimpleGraph.Walk.support_map] at hv
              rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
              exact (SimpleGraph.Walk.mem_verts_toSubgraph c3).mpr hw
            have hPLc : ∃ u0, ∃ p : G.Walk u0 u0, p.IsCycle ∧ p.toSubgraph.verts ⊆ Lᶜ := by
              refine ⟨a1, c1.mapLe hFtoG, hc1.mapLe hFtoG, ?_⟩
              intro v hv
              rw [SimpleGraph.Walk.mem_verts_toSubgraph, SimpleGraph.Walk.mapLe,
                SimpleGraph.Walk.support_map] at hv
              rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
              exact Set.disjoint_left.mp hdisj13 ((SimpleGraph.Walk.mem_verts_toSubgraph c1).mpr hw)
            have hcut4 := hcut L hPL hPLc
            let crossC : Finset (Fin 16) := Finset.univ.filter (fun x : Fin 16 => 9 ≤ x.val ∧ (m x).val < 9)
            have hcut_eq : ({e0 : Sym2 V | ∃ u v, e0 = s(u, v) ∧ u ∈ L ∧ v ∉ L ∧ G.Adj u v} : Set (Sym2 V)) =
                ((crossC.image (fun x => s(e x, e (m x))) : Finset (Sym2 V)) : Set (Sym2 V)) := by
              ext e0
              simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, crossC,
                Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨u, v, rfl, haL, hbL, hab⟩
                let x := e.symm u; let y := e.symm v
                have hxC : 9 ≤ x.val := by
                  by_contra h
                  by_cases h4 : x.val < 4
                  · have h1 := heFun_mem1 x h4; have heq : eFun x = u := e.apply_symm_apply u
                    rw [heq] at h1; exact Set.disjoint_left.mp hdisj13 h1 haL
                  · have h2 := heFun_mem2 x (by omega) (by omega); have heq : eFun x = u := e.apply_symm_apply u
                    rw [heq] at h2; exact Set.disjoint_left.mp hdisj23 h2 haL
                have hyC : y.val < 9 := by
                  by_contra h
                  have h3 := heFun_mem3 y (by omega); have heq : eFun y = v := e.apply_symm_apply v
                  rw [heq] at h3; exact hbL h3
                have hnotF : ¬ F.Adj u v := by
                  intro hf
                  have hfb : adjFB x.val y.val = true := by
                    have := (hF_iff x y).mp; simp only [x, y, Equiv.apply_symm_apply] at this; exact this hf
                  have hno : ∀ u0 v0 : Fin 16, 9 ≤ u0.val → v0.val < 9 → adjFB u0.val v0.val = false := by decide
                  rw [hno x y hxC hyC] at hfb; cases hfb
                have hmate : mate u = v := by
                  rcases (ha u v).mp hab with hf | hmt
                  · exact absurd hf hnotF
                  · exact hmt
                have hmx : m x = y := by dsimp only [m, x, y]; rw [Equiv.apply_symm_apply, hmate]
                refine ⟨x, ⟨hxC, by rw [hmx]; exact hyC⟩, ?_⟩
                simp [x, y, hmx]
              · rintro ⟨x, ⟨hxC, hmxC⟩, rfl⟩
                refine ⟨e x, e (m x), rfl, heFun_mem3 x hxC, ?_, (ha _ _).mpr (Or.inr (by simp [m]))⟩
                intro hmem
                by_cases h4 : (m x).val < 4
                · exact Set.disjoint_left.mp hdisj13 (heFun_mem1 (m x) h4) hmem
                · exact Set.disjoint_left.mp hdisj23 (heFun_mem2 (m x) (by omega) hmxC) hmem
            have h4le : 4 ≤ crossC.card := by
              dsimp only at hcut4
              rw [hcut_eq, Set.ncard_coe_finset] at hcut4
              exact le_trans hcut4 Finset.card_image_le
            let CC := Finset.univ.filter (fun x : Fin 16 => 9 ≤ x.val)
            let intC := Finset.univ.filter (fun x : Fin 16 => 9 ≤ x.val ∧ 9 ≤ (m x).val)
            have hCC_card : CC.card = 7 := by decide
            have hpart : intC.card + crossC.card = CC.card := by
              have hdisjC : Disjoint intC crossC :=
                Finset.disjoint_left.mpr fun x h1 h2 => by
                  simp only [intC, crossC, Finset.mem_filter] at h1 h2; omega
              have hunion : intC ∪ crossC = CC := by
                ext x
                simp only [intC, crossC, CC, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
                omega
              rw [← Finset.card_union_of_disjoint hdisjC, hunion]
            have hint_even : Even intC.card := by
              refine even_card_of_invol_filter intC m hm_invol hm_noFix ?_
              intro x hx
              simp only [intC, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              exact ⟨hx.2, by rw [hm_invol x]; exact hx.1⟩
            rcases hint_even with ⟨r, hr⟩
            change 5 ≤ crossC.card
            omega
          have hm_noCutAB : ∀ P : Fin 16 → Bool,
              (∀ x : Fin 16, x.val < 4 → P x = true) →
              (∀ x : Fin 16, 4 ≤ x.val → x.val < 9 → P x = false) →
              4 ≤ ({e0 : Sym2 (Fin 16) | ∃ u v : Fin 16,
                e0 = s(u, v) ∧ P u = true ∧ P v = false ∧ (mkGraphRaw m hm_invol hm_noFix).Adj u v} :
                Set (Sym2 (Fin 16))).ncard := by
            intro P hPA hPB
            let L : Set V := {w : V | P (e.symm w) = true}
            have hPL : ∃ u0, ∃ p : G.Walk u0 u0, p.IsCycle ∧ p.toSubgraph.verts ⊆ L := by
              refine ⟨a1, c1.mapLe hFtoG, hc1.mapLe hFtoG, ?_⟩
              intro v hv
              rw [SimpleGraph.Walk.mem_verts_toSubgraph, SimpleGraph.Walk.mapLe,
                SimpleGraph.Walk.support_map] at hv
              rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
              have hw1 : w ∈ c1.toSubgraph.verts := (SimpleGraph.Walk.mem_verts_toSubgraph c1).mpr hw
              have hx4 : (e.symm w).val < 4 := by
                by_contra h
                have heq : eFun (e.symm w) = w := e.apply_symm_apply w
                by_cases h9 : (e.symm w).val < 9
                · have h2 := heFun_mem2 (e.symm w) (by omega) h9
                  rw [heq] at h2; exact Set.disjoint_left.mp hdisj12 hw1 h2
                · have h3 := heFun_mem3 (e.symm w) (by omega)
                  rw [heq] at h3; exact Set.disjoint_left.mp hdisj13 hw1 h3
              exact hPA (e.symm w) hx4
            have hPLc : ∃ u0, ∃ p : G.Walk u0 u0, p.IsCycle ∧ p.toSubgraph.verts ⊆ Lᶜ := by
              refine ⟨a2, c2.mapLe hFtoG, hc2.mapLe hFtoG, ?_⟩
              intro v hv
              rw [SimpleGraph.Walk.mem_verts_toSubgraph, SimpleGraph.Walk.mapLe,
                SimpleGraph.Walk.support_map] at hv
              rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
              have hw2 : w ∈ c2.toSubgraph.verts := (SimpleGraph.Walk.mem_verts_toSubgraph c2).mpr hw
              have hxB : 4 ≤ (e.symm w).val ∧ (e.symm w).val < 9 := by
                by_contra h
                have heq : eFun (e.symm w) = w := e.apply_symm_apply w
                by_cases h4 : (e.symm w).val < 4
                · have h1 := heFun_mem1 (e.symm w) h4
                  rw [heq] at h1; exact Set.disjoint_left.mp hdisj12 h1 hw2
                · have h3 := heFun_mem3 (e.symm w) (by omega)
                  rw [heq] at h3; exact Set.disjoint_left.mp hdisj23 hw2 h3
              have hPf := hPB (e.symm w) hxB.1 hxB.2
              intro hmem; change P (e.symm w) = true at hmem; rw [hPf] at hmem; cases hmem
            have hcut4 := hcut L hPL hPLc
            let fSym : Sym2 (Fin 16) → Sym2 V := Sym2.map e
            have himg : fSym '' ({e0 : Sym2 (Fin 16) | ∃ u v : Fin 16,
                e0 = s(u, v) ∧ P u = true ∧ P v = false ∧ (mkGraphRaw m hm_invol hm_noFix).Adj u v} :
                Set (Sym2 (Fin 16))) =
                ({e0 : Sym2 V | ∃ u v : V, e0 = s(u, v) ∧ u ∈ L ∧ v ∉ L ∧ G.Adj u v} : Set (Sym2 V)) := by
              ext e0
              simp only [Set.mem_image, Set.mem_ofPred_eq]
              constructor
              · rintro ⟨e1, ⟨u, v, rfl, hPu, hPv, hadj⟩, rfl⟩
                refine ⟨e u, e v, rfl, by simp [L, hPu], by simp [L, hPv], ?_⟩
                rw [ha (e u) (e v), hF_iff u v]
                rcases hadj with hfb | hmt
                · exact Or.inl hfb
                · exact Or.inr (by have := congrArg e hmt; simpa [m] using this)
              · rintro ⟨u, v, rfl, huL, hvL, hadj⟩
                refine ⟨s(e.symm u, e.symm v), ⟨e.symm u, e.symm v, rfl, huL, ?_, ?_⟩, by simp [fSym]⟩
                · exact Bool.eq_false_iff.mpr hvL
                · have h1 := (ha u v).mp hadj
                  rcases h1 with hf | hmt
                  · left
                    have hiff := (hF_iff (e.symm u) (e.symm v)).mp
                    simp only [Equiv.apply_symm_apply] at hiff
                    exact hiff hf
                  · right; dsimp only [m]; rw [Equiv.apply_symm_apply, hmt]
            dsimp only at hcut4
            rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)] at hcut4
            exact hcut4
          have hm_noCover : ¬ ∃ S T : Finset (Sym2 (Fin 16)),
              let GN := mkGraphRaw m hm_invol hm_noFix
              S ⊆ GN.edgeFinset ∧ T ⊆ GN.edgeFinset ∧ S ∪ T = GN.edgeFinset ∧
                (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) := by
            rintro ⟨S, T, hS, hT, hST, hSe, hTe⟩
            apply hNp
            let fSym : Sym2 (Fin 16) → Sym2 V := Sym2.map e
            have hmem_edge : ∀ e0 : Sym2 (Fin 16),
                fSym e0 ∈ G.edgeFinset ↔
                  e0 ∈ (mkGraphRaw m hm_invol hm_noFix).edgeFinset := by
              intro e0
              induction e0 using Sym2.ind with
              | _ u v =>
                simp only [fSym, Sym2.map_mk, SimpleGraph.mem_edgeFinset]
                change G.Adj (e u) (e v) ↔ (adjFB u.val v.val = true ∨ m u = v)
                rw [ha (e u) (e v), hF_iff u v]
                constructor
                · rintro (h | h); exact Or.inl h; exact Or.inr (by dsimp only [m]; rw [h, Equiv.symm_apply_apply])
                · rintro (h | h); exact Or.inl h; exact Or.inr (by have := congrArg e h; simpa [m] using this)
            have hcard_filt : ∀ (U : Finset (Sym2 (Fin 16))) (v : V),
                ((U.image fSym).filter (v ∈ ·)).card = (U.filter (e.symm v ∈ ·)).card := by
              intro U v
              refine Finset.card_bij (fun e0 _ => Sym2.map e.symm e0) ?_ ?_ ?_
              · intro e0 he0
                simp only [Finset.mem_filter, Finset.mem_image] at he0 ⊢
                rcases he0 with ⟨⟨e', he', rfl⟩, hv⟩
                have hcomp : Sym2.map e.symm (fSym e') = e' := by
                  induction e' using Sym2.ind with | _ u w => simp [fSym]
                rw [hcomp]; refine ⟨he', ?_⟩
                induction e' using Sym2.ind with
                | _ u w =>
                  simp only [fSym, Sym2.map_mk, Sym2.mem_iff] at hv ⊢
                  rcases hv with rfl | rfl
                  · exact Or.inl (by simp)
                  · exact Or.inr (by simp)
              · intro e₁ _ e₂ _ h; exact Sym2.map.injective e.symm.injective h
              · intro e0 he0
                simp only [Finset.mem_filter] at he0
                refine ⟨fSym e0, ?_, ?_⟩
                · simp only [Finset.mem_filter, Finset.mem_image]
                  refine ⟨⟨e0, he0.1, rfl⟩, ?_⟩
                  induction e0 using Sym2.ind with
                  | _ u w =>
                    simp only [fSym, Sym2.map_mk, Sym2.mem_iff] at he0 ⊢
                    rcases he0.2 with h | h
                    · exact Or.inl (by rw [← h]; simp)
                    · exact Or.inr (by rw [← h]; simp)
                · induction e0 using Sym2.ind with | _ u w => simp [fSym]
            refine ⟨S.image fSym, T.image fSym, ?_, ?_, ?_, ?_, ?_⟩
            · intro e0 he0; rcases Finset.mem_image.mp he0 with ⟨e', he', rfl⟩; exact (hmem_edge e').mpr (hS he')
            · intro e0 he0; rcases Finset.mem_image.mp he0 with ⟨e', he', rfl⟩; exact (hmem_edge e').mpr (hT he')
            · ext e0; simp only [Finset.mem_union, Finset.mem_image]
              constructor
              · rintro (⟨e', he', rfl⟩ | ⟨e', he', rfl⟩)
                · exact (hmem_edge e').mpr (hS he')
                · exact (hmem_edge e').mpr (hT he')
              · intro he0
                let e' := Sym2.map e.symm e0
                have hfe' : fSym e' = e0 := by induction e0 using Sym2.ind with | _ u w => simp [e', fSym]
                have he'G : e' ∈ S ∪ T := by rw [hST]; rw [← hfe'] at he0; exact (hmem_edge e').mp he0
                rcases Finset.mem_union.mp he'G with h1 | h2
                · exact Or.inl ⟨e', h1, hfe'⟩
                · exact Or.inr ⟨e', h2, hfe'⟩
            · intro v; rw [hcard_filt S v]; exact hSe (e.symm v)
            · intro v; rw [hcard_filt T v]; exact hTe (e.symm v)
          exact False.elim (validMate_false ⟨hm_invol, hm_noFix, hm_noF, hm_noDist2, hm_noIntB, hm_crossC5, hm_noCutAB, hm_noCover⟩)

end Snark457

theorem OMA.solution :
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 :=
  Snark457.main_proof
