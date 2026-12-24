import OMAReductions.R_mo_507347_R1_H2_R1_H2_R2
import Mathlib
/-! # Finite-index Hermite-moment Euler transport
The procedural tables supply independently checked root enclosures, gain/loss
geometry and rational transport budgets for every degree from 15 through 76.
For degrees below 31 the side-lobe losses are kept separate; the higher
degrees permit coarser estimates. The local moment identity is adapted
from @longvvy; the large-degree geometry was informed by @yuka30240.
-/
namespace HermiteContract
def strict {α : Type} (x : Int) (f : Int → α) : α :=
  match x with
  | .ofNat n => match n with
    | 0 => f 0
    | v+1 => f (.ofNat (v+1))
  | .negSucc n => match n with
    | 0 => f (.negSucc 0)
    | v+1 => f (.negSucc (v+1))
theorem se {α : Type} (x : Int) (f : Int → α) : strict x f = f x := by
  cases x with
  | ofNat n => cases n <;> rfl
  | negSucc n => cases n <;> rfl

def scale : Int := 139984046386112763159840142535527767382602843577165595931249318810236991948760059086304843329475444736
def width : Int := 34359738368
def A (b : Int) (j : Nat) : Int := (2*b-(4*(j:Int)+1)*65536)*512
def C (j : Nat) : Int := (j:Int)*(2*(j:Int)-1)*65536
def go (b : Int) : Nat → Nat → Int → Int → Int
 | 0,_,_,y => y
 | i+1,j,x,y => strict ((A b j*y-C j*x)/width) (fun z => go b i (j+1) y z)
def value (k : Nat) (b : Int) : Int :=
 match k with
 | 0 => scale
 | j+1 => strict b (fun t => strict (((2*t-65536)*scale)/67108864) (fun v =>
   go t j 1 scale v))
def flip (k : Nat) (b : Int) : Bool :=
 strict (value k b) (fun u =>
  if u < -3 then decide (3<value k (b+1))
  else decide (3<u ∧ value k (b+1) < -3))
end HermiteContract

namespace GaussianMidpointTest
open HermiteContract
def midpointTick (k : ℕ) (b x y : Int) : Bool :=
  let j : Int := k
  let L : Int := (j*(1024*y+(2*j-1)*x)).natAbs
  let R : Int := y.natAbs
  decide (491*(R+3)*1024*(2*b+1) < 489*(L-3*j*(1024+(2*j-1))))
def walk (k : ℕ) (b : Int) : ℕ → ℕ → Int → Int → Bool
  | 0,_,x,y => midpointTick k b x y
  | i+1,j,x,y => strict ((((2*b+1-(4*(j:Int)+1)*65536)*512)*y-C j*x)/width)
      (fun z => walk k b i (j+1) y z)
def first (k : ℕ) (b : Int) : Bool :=
  match k with
  | 0 => false
  | j+1 => strict b (fun t => strict (((2*t+1-65536)*scale)/67108864) (fun v =>
      walk k t j 1 scale v))
def flip (k : ℕ) (b : Int) : Bool := (decide (256≤b) && first k b) || HermiteContract.flip k b
end GaussianMidpointTest

namespace Wick
/-- Starting with the first root-window index and its first three forward
differences, reconstruct the complete row by four exact integer additions.
The table contains the fourth differences, not estimates of roots. Every
reconstructed window is still checked against the true Hermite polynomial. -/
def rootWindows (a b c d : Int) : List Int → List Int
  | [] => [a, a+b, a+2*b+c, a+3*b+3*c+d]
  | e::es => a :: HermiteContract.strict (a+b) (fun aa =>
      HermiteContract.strict (b+c) (fun bb =>
      HermiteContract.strict (c+d) (fun cc =>
      HermiteContract.strict (d+e) (fun dd => rootWindows aa bb cc dd es))))
end Wick

namespace Wick
def bFlip (k:ℕ)(b:ℤ):Bool:= decide (k≤76 ∧ 0≤b ∧ b+1≤19000000) && GaussianMidpointTest.flip k b
abbrev bPage (k:ℕ):= {l:List ℤ // l.all (bFlip k)=true}
def bk15:bPage 15:=⟨rootWindows 2651 21251 21480 471 [273,321,405,525,734,1063,1672,2841,5449,12556,41056],by decide +kernel⟩
def bk16:bPage 16:=⟨rootWindows 2487 19939 20127 387 [220,258,306,398,527,727,1081,1688,2885,5534,12779,41806],by decide +kernel⟩
def bk17:bPage 17:=⟨rootWindows 2343 18779 18936 322 [182,204,246,305,390,526,736,1088,1710,2926,5623,12988,42530],by decide +kernel⟩
def bk18:bPage 18:=⟨rootWindows 2215 17746 17881 268 [156,164,200,240,299,389,528,744,1095,1735,2966,5707,13192,43232],by decide +kernel⟩
def bk19:bPage 19:=⟨rootWindows 2100 16822 16936 229 [128,140,161,192,237,298,389,532,745,1114,1753,3006,5790,13391,43906],by decide +kernel⟩
def bk20:bPage 20:=⟨rootWindows 1996 15990 16086 198 [106,118,136,153,193,231,299,391,533,757,1121,1776,3048,5865,13588,44557],by decide +kernel⟩
def bk21:bPage 21:=⟨rootWindows 1902 15235 15320 170 [91,102,111,132,153,184,237,295,396,536,762,1136,1797,3085,5945,13771,45197],by decide +kernel⟩
def bk22:bPage 22:=⟨rootWindows 1816 14550 14622 148 [79,88,92,111,127,152,184,234,299,397,539,773,1146,1816,3126,6019,13954,45813],by decide +kernel⟩
def bk23:bPage 23:=⟨rootWindows 1738 13923 13986 129 [71,72,82,94,104,127,149,187,232,301,398,547,777,1160,1838,3159,6096,14129,46413],by decide +kernel⟩
def bk24:bPage 24:=⟨rootWindows 1667 13347 13404 114 [59,67,70,78,90,106,122,152,185,232,304,402,548,788,1170,1859,3196,6167,14300,47001],by decide +kernel⟩
def bk25:bPage 25:=⟨rootWindows 1601 12817 12869 99 [56,55,62,68,78,86,106,122,150,186,233,307,403,555,794,1183,1877,3232,6238,14469,47567],by decide +kernel⟩
def bk26:bPage 26:=⟨rootWindows 1540 12328 12375 87 [50,51,51,61,67,72,92,99,124,152,183,237,307,408,559,800,1197,1896,3265,6308,14634,48119],by decide +kernel⟩
def bk27:bPage 27:=⟨rootWindows 1483 11876 11915 81 [41,42,52,48,60,63,75,88,100,125,148,190,233,313,407,567,808,1206,1915,3302,6373,14793,48664],by decide +kernel⟩
def bk28:bPage 28:=⟨rootWindows 1431 11455 11490 73 [35,41,42,44,53,54,66,71,88,103,121,152,186,240,311,414,568,817,1218,1934,3332,6442,14949,49193],by decide +kernel⟩
def bk29:bPage 29:=⟨rootWindows 1382 11063 11094 67 [29,38,36,43,42,49,57,63,72,86,104,121,152,189,241,310,420,574,822,1229,1954,3363,6507,15102,49713],by decide +kernel⟩
def bk30:bPage 30:=⟨rootWindows 1336 10697 10725 60 [27,34,33,35,40,45,44,59,62,70,90,99,125,151,190,243,314,420,580,830,1240,1969,3400,6566,15253,50220],by decide +kernel⟩
def bk31:bPage 31:=⟨rootWindows 1293 10354 10381 52 [28,30,27,36,32,40,41,49,54,62,74,84,104,122,155,190,242,318,425,584,835,1251,1990,3427,6631,15399,50716],by decide +kernel⟩
def bk32:bPage 32:=⟨rootWindows 1253 10033 10056 49 [24,25,29,26,35,30,42,38,50,52,64,72,84,107,120,156,191,245,321,424,593,838,1267,2002,3462,6687,15547,51201],by decide +kernel⟩
def bk33:bPage 33:=⟨rootWindows 1215 9731 9752 45 [21,23,26,27,24,35,31,38,39,52,48,67,69,89,101,126,154,192,249,319,434,589,854,1268,2028,3484,6754,15683,51680],by decide +kernel⟩
def bk34:bPage 34:=⟨rootWindows 1180 9446 9467 39 [23,18,27,18,31,24,30,33,38,40,46,56,60,73,88,101,128,153,195,249,323,435,596,858,1282,2039,3520,6809,15822,52148],by decide +kernel⟩
def bk35:bPage 35:=⟨rootWindows 1146 9179 9195 39 [16,20,21,20,24,25,27,27,35,35,42,46,53,63,72,89,100,129,156,194,251,325,439,600,864,1293,2057,3546,6867,15960,52606],by decide +kernel⟩
def bk36:bPage 36:=⟨rootWindows 1115 8925 8941 35 [16,17,20,19,21,23,23,27,27,35,36,37,52,49,65,72,87,104,127,158,195,253,327,441,607,868,1304,2072,3578,6919,16097,53056],by decide +kernel⟩
def bk37:bPage 37:=⟨rootWindows 1085 8685 8701 30 [18,15,18,18,16,25,19,23,28,27,33,37,37,51,50,64,74,85,107,126,160,194,258,326,446,611,874,1314,2089,3603,6979,16225,53501],by decide +kernel⟩
def bk38:bPage 38:=⟨rootWindows 1056 8458 8472 29 [15,13,18,16,16,21,17,22,25,24,30,30,38,37,51,50,65,72,88,107,125,162,195,260,328,449,615,881,1323,2106,3628,7036,16354,53936],by decide +kernel⟩
def bk39:bPage 39:=⟨rootWindows 1029 8243 8254 29 [10,16,12,18,13,20,16,19,23,21,26,31,27,40,38,47,55,61,75,87,108,126,162,198,258,335,448,621,888,1331,2121,3658,7087,16482,54365],by decide +kernel⟩
def bk40:bPage 40:=⟨rootWindows 1004 8037 8050 24 [14,11,16,10,19,13,16,19,18,23,20,28,25,36,31,43,47,54,61,76,88,105,132,158,203,257,339,451,622,897,1341,2135,3684,7142,16604,54791],by decide +kernel⟩
def bk41:bPage 41:=⟨rootWindows 980 7842 7854 23 [11,13,11,15,11,15,17,13,19,20,19,22,28,26,32,36,39,50,52,62,76,89,106,132,158,205,261,336,457,627,903,1347,2152,3713,7190,16730,55204],by decide +kernel⟩
def bk42:bPage 42:=⟨rootWindows 956 7657 7667 22 [9,13,11,11,13,13,14,14,18,15,20,18,27,21,31,29,38,39,47,56,61,75,92,105,130,164,204,261,340,460,631,906,1360,2167,3736,7241,16856,55608],by decide +kernel⟩
def bk43:bPage 43:=⟨rootWindows 934 7480 7489 20 [11,7,16,5,17,7,16,14,12,18,15,20,21,19,30,25,31,38,39,47,55,65,72,91,110,128,166,203,265,342,460,638,912,1367,2183,3761,7292,16974,56014],by decide +kernel⟩
def bk44:bPage 44:=⟨rootWindows 913 7311 7319 19 [9,10,10,8,13,11,10,16,9,18,13,18,19,19,23,25,28,32,36,38,51,53,63,76,91,106,137,158,212,259,350,462,638,922,1375,2195,3790,7339,17093,56409],by decide +kernel⟩
def bk45:bPage 45:=⟨rootWindows 893 7149 7157 18 [8,9,9,10,10,10,11,11,14,11,15,16,17,17,21,22,25,29,30,37,41,46,56,64,75,92,107,135,162,212,261,352,462,648,921,1389,2206,3816,7389,17207,56803],by decide +kernel⟩
def bk46:bPage 46:=⟨rootWindows 874 6994 7002 17 [7,8,11,6,12,6,14,9,10,14,14,10,19,15,20,17,25,24,29,29,40,36,53,50,68,74,92,109,133,168,206,270,347,471,647,931,1393,2224,3837,7442,17318,57188],by decide +kernel⟩
def bk47:bPage 47:=⟨rootWindows 855 6846 6854 14 [11,4,10,9,7,10,9,9,14,6,16,11,14,17,15,17,22,23,22,32,28,38,41,46,59,61,77,92,111,133,168,208,269,354,470,652,934,1407,2234,3861,7491,17432,57565],by decide +kernel⟩
def bk48:bPage 48:=⟨rootWindows 837 6704 6712 13 [9,7,7,8,10,5,10,10,10,9,11,14,9,18,13,16,19,20,22,26,27,33,34,43,47,57,62,80,89,113,132,172,207,272,354,472,660,937,1413,2252,3883,7538,17542,57944],by decide +kernel⟩
def bk49:bPage 49:=⟨rootWindows 820 6568 6575 13 [6,11,2,10,7,8,8,9,7,13,7,13,10,15,11,18,15,17,21,24,23,28,34,33,45,44,60,62,78,93,109,139,165,216,268,357,477,661,945,1419,2267,3905,7586,17653,58311],by decide +kernel⟩
def bk50:bPage 50:=⟨rootWindows 804 6437 6444 12 [7,6,9,3,11,3,12,5,10,7,12,8,13,8,17,10,17,17,17,19,25,23,29,32,36,41,50,55,63,82,89,113,137,169,212,274,359,477,666,949,1431,2276,3931,7631,17761,58679],by decide +kernel⟩
def bk51:bPage 51:=⟨rootWindows 788 6312 6317 12 [7,4,8,5,8,6,7,8,7,10,7,11,7,14,10,13,13,17,13,21,20,20,28,26,33,37,40,50,56,64,81,88,118,134,170,215,275,359,482,667,959,1433,2294,3952,7677,17867,59040],by decide +kernel⟩
def bk52:bPage 52:=⟨rootWindows 773 6191 6196 11 [7,5,4,8,6,7,5,8,8,6,10,7,10,10,11,11,13,12,18,14,17,25,17,28,29,29,40,39,51,54,68,77,94,113,136,173,216,273,365,482,672,962,1444,2306,3974,7722,17973,59398],by decide +kernel⟩
def bk53:bPage 53:=⟨rootWindows 759 6074 6080 11 [3,10,1,8,7,2,11,4,6,9,8,5,13,5,13,8,14,10,16,14,14,23,17,21,29,26,33,37,40,50,59,61,84,90,114,142,166,221,277,360,490,676,964,1453,2319,3999,7760,18085,59744],by decide +kernel⟩
def bk54:bPage 54:=⟨rootWindows 745 5962 5968 9 [7,4,4,9,3,5,7,7,6,4,11,5,10,6,11,9,12,8,17,10,16,17,19,17,25,26,26,34,35,45,47,57,67,78,95,114,138,175,216,278,366,491,676,974,1460,2329,4022,7808,18182,60096],by decide +kernel⟩
def bk55:bPage 55:=⟨rootWindows 731 5855 5858 12 [0,8,5,3,7,5,4,8,5,6,8,5,9,7,8,12,6,13,9,16,11,15,17,18,21,21,27,28,31,39,41,49,58,67,77,98,111,143,170,223,276,370,490,684,975,1471,2338,4049,7846,18287,60440],by decide +kernel⟩
def bk56:bPage 56:=⟨rootWindows 718 5751 5754 10 [3,6,3,6,5,4,6,4,9,3,7,6,8,7,7,10,8,10,10,12,11,17,11,18,19,20,22,25,29,33,37,43,47,59,67,80,95,113,143,172,223,278,371,494,685,984,1473,2356,4068,7888,18391,60775],by decide +kernel⟩
def bk57:bPage 57:=⟨rootWindows 706 5649 5655 8 [4,6,3,6,3,6,5,3,9,2,8,6,5,8,7,9,7,8,12,10,9,16,11,16,16,19,19,24,24,30,33,35,45,48,58,68,78,97,116,140,175,223,278,377,492,691,987,1485,2363,4091,7932,18490,61110],by decide +kernel⟩
def bk58:bPage 58:=⟨rootWindows 694 5552 5558 7 [5,4,6,1,7,5,1,9,3,4,9,3,6,8,6,7,7,12,4,12,12,8,15,13,14,18,18,18,25,26,28,31,40,42,49,57,70,79,95,118,139,179,220,285,371,502,690,993,1491,2379,4110,7972,18591,61443],by decide +kernel⟩
def bk59:bPage 59:=⟨rootWindows 682 5459 5463 8 [3,4,6,2,4,6,2,8,1,8,3,5,10,0,10,7,5,10,7,9,9,12,11,12,13,16,16,19,18,27,21,33,30,38,44,48,60,67,81,95,118,142,176,224,285,374,502,696,997,1498,2391,4130,8018,18683,61773],by decide +kernel⟩
def bk60:bPage 60:=⟨rootWindows 670 5369 5372 7 [4,5,1,7,1,6,3,6,2,7,4,4,7,5,5,8,5,10,4,10,11,5,14,11,12,12,18,13,22,18,24,25,29,33,39,40,53,57,68,81,97,118,141,179,223,288,374,506,699,1001,1507,2400,4155,8054,18783,62098],by decide +kernel⟩
def bk61:bPage 61:=⟨rootWindows 660 5280 5285 7 [2,5,6,-1,6,5,3,3,6,3,5,5,6,2,10,3,7,6,9,6,8,11,8,10,12,13,13,15,17,18,20,25,22,33,31,38,43,51,58,68,82,97,117,144,179,224,289,375,512,696,1011,1512,2415,4169,8102,18873,62421],by decide +kernel⟩
def bk62:bPage 62:=⟨rootWindows 649 5196 5199 7 [3,3,5,0,8,0,6,3,5,1,9,0,9,1,8,5,4,9,4,10,6,7,12,6,14,9,13,14,14,19,15,23,23,25,29,33,39,43,49,61,67,83,96,119,143,182,223,291,377,514,699,1018,1516,2426,4195,8136,18971,62737],by decide +kernel⟩
def bk63:bPage 63:=⟨rootWindows 639 5113 5118 5 [5,2,5,1,6,2,3,6,0,7,4,2,8,1,7,4,8,3,7,8,5,10,5,12,8,12,8,16,13,13,19,16,24,20,28,27,36,35,46,50,58,70,81,100,116,146,180,226,293,377,517,703,1021,1524,2438,4215,8174,19067,63052],by decide +kernel⟩
def bk64:bPage 64:=⟨rootWindows 629 5034 5037 7 [1,4,4,2,4,2,6,0,7,1,5,5,2,7,3,4,8,2,10,1,12,3,10,7,9,10,10,12,12,14,15,17,17,22,24,23,33,31,38,46,48,61,68,83,99,118,146,180,228,293,382,513,714,1018,1538,2445,4235,8216,19158,63362],by decide +kernel⟩
def bk65:bPage 65:=⟨rootWindows 619 4957 4960 5 [5,1,3,4,3,2,5,1,6,2,4,3,5,4,5,3,7,2,8,5,7,5,9,5,11,7,11,9,11,16,9,19,14,21,18,25,26,29,34,37,45,51,59,69,84,98,119,147,181,228,295,383,516,717,1023,1543,2460,4251,8256,19252,63668],by decide +kernel⟩
def bk66:bPage 66:=⟨rootWindows 610 4882 4885 5 [5,-2,9,-2,5,3,3,2,5,2,4,4,4,2,6,4,4,5,6,4,7,6,5,9,6,10,8,9,11,12,12,13,16,16,21,18,23,30,24,39,34,48,47,64,65,87,98,119,147,182,232,292,385,523,714,1030,1553,2465,4277,8290,19345,63972],by decide +kernel⟩
def bk67:bPage 67:=⟨rootWindows 601 4809 4813 4 [4,4,-1,7,0,4,2,4,3,2,5,2,5,3,2,8,1,7,2,7,6,3,10,3,9,7,8,10,8,12,10,15,9,21,13,20,19,27,23,31,33,39,44,53,56,75,78,104,119,145,187,227,298,387,521,720,1036,1555,2482,4292,8330,19434,64275],by decide +kernel⟩
def bk68:bPage 68:=⟨rootWindows 592 4739 4742 4 [4,3,1,3,3,3,3,2,3,4,2,4,2,7,-1,7,4,3,5,5,4,8,2,10,3,10,6,8,10,8,13,10,11,17,13,16,23,15,29,22,32,33,39,45,51,59,71,84,101,119,147,188,227,299,390,521,726,1038,1564,2490,4313,8369,19521,64576],by decide +kernel⟩
def bk69:bPage 69:=⟨rootWindows 583 4671 4673 4 [4,3,-1,6,0,6,-2,7,0,4,3,4,1,5,2,6,3,2,6,5,4,5,5,7,4,9,5,10,5,11,10,9,12,14,12,15,19,16,25,18,31,29,31,42,43,54,55,77,80,101,122,147,187,230,301,387,528,728,1040,1573,2502,4328,8411,19606,64873],by decide +kernel⟩
def bk70:bPage 70:=⟨rootWindows 575 4604 4607 3 [6,-2,7,-1,3,3,3,3,0,5,3,3,0,8,0,4,4,3,7,0,8,2,6,6,6,5,6,9,7,7,9,12,8,13,11,15,16,15,21,19,25,26,29,35,40,43,51,64,68,84,103,120,150,184,235,298,394,526,730,1050,1574,2516,4346,8447,19695,65167],by decide +kernel⟩
def bk71:bPage 71:=⟨rootWindows 567 4539 4543 2 [6,1,1,5,0,3,2,5,-1,5,2,3,1,7,-1,6,3,2,6,2,6,3,5,6,4,7,5,7,8,6,8,11,8,11,11,15,10,18,16,21,17,27,25,32,30,44,42,51,65,67,86,101,123,149,185,237,297,398,526,735,1053,1582,2523,4370,8480,19784,65455],by decide +kernel⟩
def bk72:bPage 72:=⟨rootWindows 559 4477 4478 5 [2,1,2,4,0,5,-1,5,1,4,1,4,1,4,4,2,2,5,4,3,4,4,4,6,4,6,6,4,9,6,7,10,8,8,13,11,11,16,15,16,20,20,25,25,32,33,40,44,53,60,74,82,102,124,148,190,233,301,398,529,740,1052,1593,2534,4386,8516,19873,65741],by decide +kernel⟩
def bk73:bPage 73:=⟨rootWindows 551 4416 4417 5 [0,4,2,0,4,2,1,5,-2,7,0,2,5,0,5,1,5,3,1,7,2,3,6,3,6,4,5,8,3,9,5,10,6,10,9,12,10,14,13,16,17,17,26,18,31,27,39,33,51,50,59,76,81,106,119,154,186,236,303,398,534,737,1064,1593,2547,4406,8550,19958,66029],by decide +kernel⟩
def bk74:bPage 74:=⟨rootWindows 544 4356 4358 4 [2,1,4,0,3,3,0,4,1,3,3,0,6,0,3,3,4,2,4,2,5,2,6,3,5,3,7,5,5,6,8,5,8,11,5,12,11,10,13,14,18,13,22,20,24,27,30,35,40,43,55,60,72,88,97,129,149,187,239,303,399,537,740,1067,1602,2555,4424,8589,20037,66319],by decide +kernel⟩
def bk75:bPage 75:=⟨rootWindows 537 4298 4300 4 [1,3,2,1,1,5,1,-1,7,-1,2,6,-3,7,0,4,2,4,2,2,7,-1,8,1,6,2,8,1,10,1,9,7,4,11,6,10,10,10,10,17,10,17,18,18,21,24,29,27,38,36,49,51,62,71,87,103,123,152,190,236,307,400,537,747,1066,1613,2562,4446,8619,20126,66596],by decide +kernel⟩
def bk76:bPage 76:=⟨rootWindows 530 4241 4245 1 [6,0,2,2,1,4,0,3,2,2,1,3,5,-3,7,1,2,3,3,5,0,4,6,1,5,4,4,5,6,4,6,5,9,6,7,8,11,7,13,11,12,14,17,16,19,22,24,26,33,31,43,43,56,59,74,85,104,123,155,188,238,308,401,540,748,1075,1612,2579,4459,8659,20204,66877],by decide +kernel⟩
end Wick
/-! ### Early certified quadrature of the original positive-ray convex majorants -/
namespace Wick
def FBand:=ℕ×ℕ

def divBand(n d:ℕ):FBand:=(n/d,n/d+1)

def fixedMul(d:ℕ)(a b:FBand):FBand:=((divBand (a.1*b.1) d).1,(divBand (a.2*b.2) d).2)

def fixedPow(d:ℕ)(A:FBand):List Bool→FBand
 | []=>(d,d)
 | b::bs=>let v:=fixedPow d A bs
          let q:=fixedMul d v v
          if b then fixedMul d q A else q

def sD:ℕ:=13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096
def sBase:FBand:=(sD*8193^2/8192^2,(sD*8192^2+8191^2-1)/8191^2)
def negBase:FBand:=(sD*8191^2/8192^2,(sD*8192^2+8193^2-1)/8193^2)
def shelfCell(a b c d:ℕ):FBand:=(a <<< b,c <<< d)
def plusShelf:List FBand:=[shelfCell 4399120318464 470 4399120449569 470,shelfCell 4400194388000 470 4400194650275 470,shelfCell 4402343313856 470 4402343838663 470,shelfCell 4406644314497 470 4406645365138 470,shelfCell 4415258925857 470 4415261031248 470,shelfCell 4432538703977 470 4432542931240 470,shelfCell 4467301405896 470 4467309926733 470,shelfCell 4537646839508 470 4537664149550 470,shelfCell 4681678283326 470 4681714002371 470,shelfCell 4983601581572 470 4983677627024 470,shelfCell 5647117342015 470 5647289683589 470,shelfCell 7250931565633 470 7251374147557 470,shelfCell 5977200154290 471 5977929848525 471,shelfCell 8123361495664 472 8125345010260 472,shelfCell 7502080960561 475 7505745035787 475,shelfCell 6398433781534 481 6404685398393 481,shelfCell 4654334004121 493 4663433520863 493,shelfCell 4925556145716 516 4944834518826 516,shelfCell 5516336237769 562 5559602054422 562,shelfCell 6918973096645 654 7027932725472 654,shelfCell 5442437749490 839 5615201916244 839,shelfCell 6734837519860 1208 7169203981946 1208]
def minusShelf:List FBand:=[shelfCell 8793945669632 469 8793945931713 469,shelfCell 8791798841280 469 8791799365315 469,shelfCell 8787506756736 469 8787507804295 469,shelfCell 8778928872707 469 8778930965781 469,shelfCell 8761798216261 469 8761802394241 469,shelfCell 8727637121236 469 8727645444620 469,shelfCell 8659713980702 469 8659730497925 469,shelfCell 8525449428312 469 8525481950607 469,shelfCell 8263133162780 469 8263196206159 469,shelfCell 7762465618933 469 7762584066482 469,shelfCell 6850299596989 469 6850508656180 469,shelfCell 5334937278406 469 5335262909330 469,shelfCell 6471408543012 468 6472198563568 468,shelfCell 4761105689177 467 4762268218457 467,shelfCell 5154135438604 464 5156652738271 464,shelfCell 6040207181166 458 6046108743049 458,shelfCell 8295524546931 446 8311742688596 446,shelfCell 7823442445980 423 7854062746609 423,shelfCell 6958345205198 377 7012920562792 377,shelfCell 5504553882326 285 5591238598303 285,shelfCell 6889448159979 100 7108144260009 100,shelfCell 0 0 1 0]
def shelfOK(d:ℕ)(v:FBand):List FBand→Bool
 | []=>true
 | q::qs=>decide (q.1≤v.1 ∧ v.2≤q.2) && shelfOK d (fixedMul d q q) qs
def shelfPow(d:ℕ)(v:FBand):List FBand→List Bool→FBand
 | _,[]=>(d,d)
 | [],b::bs=>fixedPow d v (b::bs)
 | q::qs,b::bs=>let u:=shelfPow d (fixedMul d q q) qs bs
                  if b then fixedMul d u q else u
def sExp(n:ℕ):FBand:=shelfPow sD sBase plusShelf n.bits
def nExp(n:ℕ):FBand:=shelfPow sD negBase minusShelf n.bits

abbrev slopeTable:=List (ℕ×ℕ)
def ceilNat(n d:ℕ):ℕ:=(n+(d-1))/d
def lowerAt(h:ℕ)(P:slopeTable):ℕ:=(P.map (fun t=>t.2*(sExp (16*t.1*h)).1)).sum
def upperAt(h:ℕ)(M:slopeTable):ℕ:=(M.map (fun t=>t.2*(sExp (16*t.1*h)).2)).sum
def highOK(k h:ℕ)(P M:slopeTable):Bool:=
 let B:=M.foldl (fun m x=> max m x.1) 0
 let good:=P.filter (fun x=>decide (B≤x.1))
 decide (sD^2+2*k*upperAt h M≤2*k*lowerAt h good)
def upperRat(p q:ℕ)(M:slopeTable):ℕ:=
 (M.map (fun t=>t.2*(sExp (ceilNat (1024*t.1*p) q)).2)).sum
def trapValue(k h p q:ℕ)(M:slopeTable):ℕ:=
 ceilNat (h^k*q^(k+1)*upperRat p q M) (64^k*p^(k+1)*sD)
def trapStart(k h R:ℕ):ℕ:=
 let S:=ceilNat (6*R*(nExp (4096*k-2048)).2) 16384
 ceilNat (h^k*S) (64^k)

def chordExtra(k:ℕ):List ℕ:=
 if k ∈ ([15,16,17,19,23,24,25,28]:List ℕ) then [23,23,13,9,7,5,4,4]
 else if k ∈ ([20,26,30,31,32,33,34,35,41,44,46,49,50,53,57,61]:List ℕ) then [57,18,8,5,3]
 else [75,14,4]
def chordStep(k i:ℕ):ℕ:=(chordExtra k)[i]?.getD 0 + 1
def chordSlot(k:ℕ):ℕ→ℕ
| 0=>0
| i+1=>chordSlot k i+chordStep k i
def chordNumerator(k h n i:ℕ):ℕ:=64*chordSlot k n+(h-64)*chordSlot k i
def chordSum(w f:ℕ→ℕ):ℕ→ℕ
| 0=>0
| n+1=>w 0*f 0+((List.range n).map (fun i=>(w i+w (i+1))*f (i+1))).sum+w n*f (n+1)
def trapOK(k h R n:ℕ)(M:slopeTable):Bool:=
 let q:=64*chordSlot k n
 let v:=fun i=>trapValue k h (chordNumerator k h n i) q M
 decide (q*trapStart k h R+k^2*(h-64)*chordSum (chordStep k) v n<q*sD)
def dyadic(m shift:ℕ):ℕ:=m*2^shift
structure CompactRecord where
 H:ℕ
 n:ℕ
 root:ℕ
 B:ℕ
 anchor:ℚ
 gainMass:ℕ
 Q:slopeTable
 gDense:slopeTable
 mDense:slopeTable
deriving Repr

structure AWholeLow where
 k:ℕ
 roots:Array ℤ
 ng:ℕ
 nc:ℕ
 ne:ℕ
 nw:ℕ
 arm:ℕ
 pr:CompactRecord

def eBaseBudget(r:AWholeLow):Bool:=decide (0<r.pr.n ∧ 64<r.pr.H ∧ r.k*16384^2 ≤ r.pr.root^2 ∧
 highOK r.k r.pr.H [(r.pr.B,r.pr.gainMass)] r.pr.Q=true ∧ trapOK r.k r.pr.H r.pr.root r.pr.n r.pr.Q=true)
section
open MeasureTheory ProbabilityTheory Set Filter Topology Finset Complex Real
open scoped Interval BigOperators
noncomputable section
def piQL:ℚ:=3141592/1000000
def piQU:ℚ:=3141593/1000000
structure AxisStamp where
  left:ℚ
  right:ℚ
  lower:ℚ
  upper:ℚ
deriving Repr
structure WindStamp where
  left:ℚ
  right:ℚ
  lower:ℚ
  upper:ℚ
  thetaLo:ℚ
  thetaHi:ℚ
deriving Repr
def signedExp:ℤ→FBand
 | .ofNat n=> sExp n
 | .negSucc n=>nExp (n+1)
def upperExpo(q:ℚ):ℕ:=(signedExp ⌈4096*q⌉).2
def lowerExpo(q:ℚ):ℕ:=(signedExp ⌊4096*q⌋).1
def floorMass(a:ℚ):ℕ:=(⌊a*sD⌋:ℤ).toNat
def ceilMass(a:ℚ):ℕ:=(⌈a*sD⌉:ℤ).toNat
def pricePos(q v:ℚ):ℕ:=floorMass (q*((lowerExpo (-v):ℚ)/sD))
def priceNeg(q v:ℚ):ℕ:=ceilMass (q*((upperExpo (-v):ℚ)/sD))
def upperSlope(p:ℚ):ℕ:=(⌈4*p⌉:ℤ).toNat
def lowerSlope(p:ℚ):ℕ:=(⌊4*p⌋:ℤ).toNat
def upperEntry(w h p:ℚ):ℕ×ℕ:=
 if p≤0 then (0,priceNeg w (h-p)) else (upperSlope p,priceNeg w h)
def lowerEntry(w h p:ℚ):ℕ×ℕ:=(lowerSlope p,pricePos w h)
def qPiL(x:ℚ):ℚ:=if 0≤x then x*piQL else x*piQU
def qPiH(x:ℚ):ℚ:=if 0≤x then x*piQU else x*piQL
def lowerCount{k:ℕ}(l:Fin k→ℚ)(a:ℚ):ℕ:=(Finset.univ.filter (fun i=>a<l i)).card
def upperCount{k:ℕ}(h:Fin k→ℚ)(b:ℚ):ℕ:=(Finset.univ.filter (fun i=>b≤h i)).card
def joins{α:Type*}(l r:α→ℚ)(a b:ℚ):List α→Prop
 | []=>a=b
 | t::m=>l t=a ∧ a≤r t ∧ joins l r (r t) b m
instance joinsDec{α:Type*}(l r:α→ℚ)(a b:ℚ)(M:List α):Decidable (joins l r a b M):=by
  induction M generalizing a with
  | nil=>unfold joins;infer_instance
  | cons t m ih=>letI:=ih (r t);unfold joins;infer_instance
def extremalQ(l h a:ℚ):ℚ:=(if a<0 then l else h)*a
abbrev sampleTable:=List (ℕ×ℚ)
def massRat(w:ℕ):ℚ:=(w:ℚ)/sD
def slopeRat(s:ℕ):ℚ:=(s:ℚ)/4
def splitMass(A:ℚ)(s w l h:ℕ):sampleTable:=
 if l=h then [(s,massRat w)] else
 let d:ℚ:=(h:ℚ)-l
 let x:ℚ:=((h:ℚ)-s)/d
 let y:ℚ:=((s:ℚ)-l)/d
 [(l,massRat w*x*massRat (upperExpo ((slopeRat s-slopeRat l)*A))),
  (h,massRat w*y*massRat (upperExpo ((slopeRat s-slopeRat h)*A)))]
def massAtQ(b:ℕ)(xs:sampleTable):ℚ:=(xs.map (fun p=> if p.1=b then p.2 else 0)).sum
def pricedG (s:ℕ)(H:ℚ)(xs:slopeTable):ℚ:=
 ((xs.filter (fun a=> decide (s≤ a.1))).map (fun a=> massRat a.2*massRat (lowerExpo ((slopeRat a.1-slopeRat s)*H)))).sum
def qArm(k j:ℕ):ℚ:=(2*(j:ℚ)+1)/k
def qFold(k j:ℕ):ℚ:=min (qArm k j) (2-qArm k j)
def lowWordBox(l h u v:ℤ):ℤ:=max 0 (max (l-v) (u-h))
def highWordBox(l h u v:ℤ):ℤ:=max (h-u) (v-l)
def scaleInt(i d:ℤ):ℚ:=(i:ℚ)/(d:ℚ)
def tSinN(z:ℤ):ℤ:=let w:=z*z;z*(((((((((((-1*w+(132644864))*w+(-14604263195934720))*w+(1309319630162408043970560))*w+(-93358637555168048043784226734080))*w+(5139415403485014285141852189925520179200))*w+(-210173638198863391223219209274230347649567948800))*w+(6060533403320312931170153403558222427967317440724992000))*w+(-114388737730560008138064145955210399531308641349061685805056000))*w+(1259425493072876756480476874045872348938885644067953915674585202688000))*w+(-6603016729121924089016362593397623220804704765570994225411969267468861440000))*w+(10385647304633626010346632134101759249567771156395056261358371629908143279964160000))
def tSinD:ℤ:=5317451419972416517297475652660100735778698832074268805815486274512969359341649920000
def fastSin(z:ℤ):ℚ:=(tSinN z:ℚ)/(tSinD:ℚ)
def tCosN(z:ℤ):ℤ:=let w:=z*z;(((((((((((-1*w+(121110528))*w+(-12064391335772160))*w+(967757987511345075978240))*w+(-60886067970761770463337539174400))*w+(2904886967187181987254090368218772275200))*w+(-100517826964673795802409187044197122788923801600))*w+(2371513070864470277414407853566260950074167694196736000))*w+(-34813963657126958998541261812455338987789586497540513071104000))*w+(273788150668016686191408016096928771508453400884337807755344609280000))*w+(-861263051624598794219525555660559550539744099857086203314604687061155840000))*w+(451549882810157652623766614526163445633381354625872011363407462169919273041920000))
def tCosD:ℤ:=451549882810157652623766614526163445633381354625872011363407462169919273041920000
def fastCos(z:ℤ):ℚ:=(tCosN z:ℚ)/(tCosD:ℚ)
def thinGainEntry(k:ℕ)(t:AxisStamp×ℚ):ℕ×ℕ:=
 lowerEntry ((t.1.right-t.1.left)/((k:ℚ)*t.2)) t.1.right t.1.lower
def thinCommon(k:ℕ)(cap:ℚ)(x:AxisStamp×ℚ):slopeTable:=
 let w:=2*(x.1.right-x.1.left)/((k:ℚ)*x.2)
 [upperEntry w x.1.left (x.1.upper*cap),upperEntry w x.1.left 0]
def complexWordLo(l h c y:ℤ):ℤ:=(lowWordBox l h c c)^2+y^2
def complexWordHi(l h c y:ℤ):ℤ:=(highWordBox l h c c)^2+y^2
def ifloor(a b:ℤ):ℤ:=if b<0 then (-a)/(-b) else a/b
def iceil(a b:ℤ):ℤ:=-ifloor (-a) b
def trigZ(l h:ℚ):ℤ:=max (-2560) (min 2560 ⌊512*((l+h)/2)⌋)
def trigCenter(l h:ℚ):ℚ:=(trigZ l h:ℚ)/512
def trigErr(l h:ℚ):ℚ:=max (trigCenter l h-l) (h-trigCenter l h)+1/10000
def dUpper(v:ℚ):ℚ:=(⌈262144*v⌉:ℤ)/(262144:ℚ)
def dLower(v:ℚ):ℚ:=(⌊262144*v⌋:ℤ)/(262144:ℚ)
def proposedSL(l h:ℚ):ℚ:=max (-1) (dLower (fastSin (trigZ l h)-trigErr l h))
def proposedCU(l h:ℚ):ℚ:=min 1 (dUpper (fastCos (trigZ l h)+trigErr l h))
def proposedCL(l h:ℚ):ℚ:=max (-1) (dLower (fastCos (trigZ l h)-trigErr l h))
def tailFuse(k j:ℕ):ℚ×ℚ:=
 let l:=qArm k j*piQL;let h:=qArm k j*piQU
 (proposedSL l h,max (-(proposedCL l h)) (proposedCU l h))
def slotTree:ℕ→ℕ→slopeTable→slopeTable
 | 0,b,xs=>if xs.isEmpty then [] else [(b,(xs.map Prod.snd).sum)]
 | d+1,b,xs=>if xs.isEmpty then [] else
   let m:=b+2^d
   slotTree d b (xs.filter (fun a=>a.1 < m))++slotTree d m (xs.filter (fun a=> m ≤ a.1))
def lowNode(ns:List ℕ)(s:ℕ):ℕ:=min s ((ns.filter (· ≤ s)).getLastD s)
def highNode(ns:List ℕ)(s:ℕ):ℕ:=max s ((ns.filter (s ≤ ·)).headD s)
def splitNodes(ns:List ℕ)(A:ℚ)(x:ℕ×ℕ):sampleTable:=splitMass A x.1 x.2 (lowNode ns x.1) (highNode ns x.1)
def withoutColumn(s:ℕ)(p:sampleTable):sampleTable:=p.filter (fun a=>a.1!=s)
def columnsOK:slopeTable→sampleTable→Bool
 | [],p=>p.isEmpty
 | q::qs,p=>decide (massAtQ q.1 p ≤ massRat q.2) && columnsOK qs (withoutColumn q.1 p)
def allLossNodes(k:ℕ)(C E W:slopeTable):slopeTable:=C++E++W++[upperEntry 3 (2*(k:ℚ)) 0]
structure AxisWord where
 l:ℤ
 h:ℤ
 den:ℤ
deriving Repr
structure AirWord where
 l:ℤ
 h:ℤ
 tlo:ℚ
 thi:ℚ
deriving Repr
structure LowData where
 k:ℕ
 rs:Array ℤ
 g:List AxisWord
 c:List AxisWord
 e:List AxisWord
 w:List AirWord
 wd:ℤ
 prices:CompactRecord
deriving Repr
def rLo(z:LowData)(i:Fin z.k):ℚ:=scaleInt (z.rs.getD i 0) 65536
def rHi(z:LowData)(i:Fin z.k):ℚ:=scaleInt (z.rs.getD i 0+1) 65536
def leftV(z:LowData):ℤ:=z.rs.getD (z.k-3) 0
def leftA(z:LowData):ℤ:=z.rs.getD (z.k-2) 0
def leftB(z:LowData):ℤ:=z.rs.getD (z.k-1) 0
def cutI(z:LowData):ℤ:=2*(z.k:ℤ)*65536
def gridI (a b:ℤ)(n i:ℕ):ℤ:=a*(n:ℤ)+(b-a)*(i:ℤ)
def axisFrom(a b:ℤ)(n i:ℕ)(t:AxisWord):AxisStamp×ℚ:=
 let d:=65536*(n:ℤ)
 (⟨scaleInt (gridI a b n i) d,scaleInt (gridI a b n (i+1)) d,scaleInt t.l 16384,scaleInt t.h 16384⟩,scaleInt t.den 16384)
def panelList(a b:ℤ)(xs:List AxisWord):List (AxisStamp×ℚ):=xs.zipIdx.map (fun v=>axisFrom a b xs.length v.2 v.1)
def gRows(z:LowData):List (AxisStamp×ℚ):=panelList (leftA z+1) (leftB z) z.g
def cRows(z:LowData):List (AxisStamp×ℚ):=panelList (leftV z) (leftA z+1) z.c
def eRows(z:LowData):List (AxisStamp×ℚ):=panelList (cutI z) (leftV z+1) z.e
def capQ(k:ℕ):ℚ:=proposedCU (piQL/k) (piQU/k)
def rawGainTape(z:LowData):slopeTable:=(gRows z).map (thinGainEntry z.k)
def rawCommonTape(z:LowData):slopeTable:=(cRows z).flatMap (thinCommon z.k (capQ z.k))
def joinAxis(a b:ℤ)(xs:List AxisWord):Bool:=decide (joins (fun t:AxisStamp×ℚ=>t.1.left) (fun t=>t.1.right) (scaleInt a 65536) (scaleInt b 65536) (panelList a b xs))
def looseEntry(w h p:ℚ):ℕ×ℕ:=(upperSlope (max 0 p),priceNeg w h)
def zeroTailTicket(k j:ℕ)(d:ℚ):ℕ×ℕ:=
 let q:=tailFuse k j
 looseEntry (1/((k:ℚ)*d*q.1)) (2*(k:ℚ)) ((k:ℚ)*(1321/1000*q.2-8*q.1))
def wCuts(k:ℕ):ℕ:=(#[0x13224280c14203860a101820200,0x13224280c12203860a101820200,0x264485018243860a101820200,0x13224280c14203860a101820200,0x991214068b14244070c142020200,0x99121406090c101820200,0x13224280c12182020200,0x2646890a02c4870a101820200,0x1322c3850603c5690d982440589100c080,0x2646890a03058a12203860a101820200,0x991a24280c121c2830200,0x4c8d1214068a12203860a101820200,0x4c8b1214178a941b2828080,0x991a24280d14203860a101820200,0x4c8b1214178ad41b2824080,0x991624282f151b2824180,0x4c8d0e14178ad2192828080,0x991a1c178ad41b2824080,0x13234382f15a83650480,0x991a1c178a941b2824080,0x13234382f15a83650480,0x4c8d0e14178ad41b2824080,0x2646870a0c05eb0f9c2430180,0x13234382f15a83650480,0x4c8d0e14178ad51b302c080,0x2646870a0bc52a0d981628080,0x1323c6870a0bd78ad41b2828080,0x991a1c282f15a83650480,0x991a1c178a5419302c080,0x26478d0e14178a8d981628080,0x26478d0e14178ad51b302c080,0x26478d0e14178ad51b302c080,0x26478d0e14178ad41a302c080,0x4c8f1a1c282f14a83260580,0x991e24282f15a83450480,0x1323c6870a0bc56a0d981628080,0x26478d0e14178ad41b302c080,0x4c8f1a1c282f149b302c080,0x991e3438505e2a3660580,0x4c8f1a1c282f14a83260580,0x991e3438505e2a3460580,0x991e24282f151b302c080,0x0,0x26478d0e14178ad41b302c080,0x0,0x1323c48505e2a3660500]:Array ℕ).getD (k-15) 0
def gridY(k _n i:ℕ):ℤ:=
 let j:ℤ:=((wCuts k >>> (7*i))%128:ℕ)
 if j≤64 then 2048*k*j else 131072*k+32768*k*(j-64)
def gridWindFrom(k n i:ℕ)(t:AirWord):WindStamp:=
 ⟨scaleInt (gridY k n i) 65536,scaleInt (gridY k n (i+1)) 65536,scaleInt t.l 16384,scaleInt t.h 16384,t.tlo,t.thi⟩
def gridWRows(z:LowData):List WindStamp:=z.w.zipIdx.map (fun v=>gridWindFrom z.k z.w.length v.2 v.1)
structure AWord where
 n:ℤ
 d:ℤ
deriving Repr
def aMinus(x y:AWord):AWord:=⟨x.n*y.d-y.n*x.d,x.d*y.d⟩
def aNeg(x:AWord):AWord:=⟨-x.n,x.d⟩
def rawSmallA(n d:ℤ):AWord×AWord:=
 let s:=n*n;let j:=d*d;let h:=((21*s-35*j)*s+105*j*j)*n*j;let den:=105*j*j*j*d
 (⟨h-15*s*s*s*n,den⟩,⟨h,den⟩)
def rawRotate(t:ℤ)(v:AWord×AWord):AWord×AWord:=(aMinus ⟨3141592,t⟩ v.2,aMinus ⟨3141593,t⟩ v.1)
def rawUnitA(n d:ℤ):AWord×AWord:=if 2*n≤d then rawSmallA n d else rawRotate 4000000 (rawSmallA (d-n) (d+n))
def rawPosA(n d:ℤ):AWord×AWord:=if n≤d then rawUnitA n d else rawRotate 2000000 (rawUnitA d n)
def rawAL(n d:ℤ):AWord:=if n<0 then aNeg (rawPosA (-n) d).2 else (rawPosA n d).1
def aDyad(x:AWord):ℤ:=ifloor (262144*x.n) x.d
def rawCornerTicks(l a b:ℤ):ℤ:=if 0≤l then 15625*aDyad (rawAL l b) else if 0<a then 15625*aDyad (rawAL l a) else -3141593*2048
def capCenter(l h d:ℤ):ℤ:=max (-2560) (min 2560 (ifloor (256*(l+h)) d))
def capErrNum(l h d z:ℤ):ℤ:=10000*max (z*d-512*l) (512*h-z*d)+512*d
def integerSUC(l h d:ℤ):ℤ:=
 let z:=capCenter l h d;let ds:=512*d*10000
 min 262144 (iceil (262144*(tSinN z*ds+tSinD*capErrNum l h d z)) (tSinD*ds))
def ratSUC(l h:ℚ):ℤ:=integerSUC (l.num*(h.den:ℤ)) (h.num*(l.den:ℤ)) ((l.den:ℤ)*h.den)
def windAngleWord(k j:ℕ)(s:WindStamp):ℤ:=ratSUC (s.thetaLo-qArm k j*piQU) (s.thetaHi-qArm k j*piQL)
def wordSlope(k j:ℕ)(s:WindStamp):ℕ:=upperSlope (max 0 (extremalQ s.lower s.upper (scaleInt (windAngleWord k j s) 262144)))
def wordMass(k:ℕ)(d:ℚ)(s:WindStamp):ℕ:=priceNeg ((s.right-s.left)/((k:ℚ)*d)) (2*(k:ℚ))
def twiceRow(a:ℕ×ℕ):ℕ×ℕ:=(a.1,2*a.2)
def integerCUC(l h d:ℤ):ℤ:=
 let z:=capCenter l h d;let ds:=512*d*10000
 min 262144 (iceil (262144*(tCosN z*ds+tCosD*capErrNum l h d z)) (tCosD*ds))
def ratCUC(l h:ℚ):ℤ:=integerCUC (l.num*(h.den:ℤ)) (h.num*(l.den:ℤ)) ((l.den:ℤ)*h.den)
def intGapCap(k m n:ℕ)(φ:ℚ):ℚ:=
 let z:=φ+m/(k:ℚ);let t:=φ+n/(k:ℚ);let w:ℤ:=⌊(z+t+2)/4⌋
 let l:=qPiL (z-2*w);let h:=qPiH (t-2*w)
 scaleInt (ratCUC l h) 262144
def fastGapSide(z:LowData)(t:AxisStamp×ℚ):slopeTable:=
 let s:=t.1;let w:=(s.right-s.left)/((z.k:ℚ)*t.2);let mass:=priceNeg w s.left
 let m:=lowerCount (rLo z) s.right;let n:=upperCount (rHi z) s.left
 (List.range z.k).map fun j=>(upperSlope (max 0 (extremalQ s.lower s.upper (intGapCap z.k m n (qFold z.k j)))),mass)
def fastRawGap(z:LowData):slopeTable:=(eRows z).flatMap (fastGapSide z)
def oneGapTicket(z:LowData)(p:AxisStamp×ℚ):ℕ×ℕ:=
 (upperSlope p.1.upper,z.k*priceNeg ((p.1.right-p.1.left)/((z.k:ℚ)*p.2)) p.1.left)
def oneRawGap(z:LowData):slopeTable:=(eRows z).map (oneGapTicket z)
def angleCoef(k:ℕ):ℚ:=47/40*(1+1/(2*(k:ℚ)))
def harmonicTicket(k j:ℕ)(d:ℚ):ℕ×ℕ:=
 let z:=tailFuse k j
 looseEntry (1/((k:ℚ)*d*z.1)) (2*(k:ℚ)) (angleCoef k*(k:ℚ)*z.2)
def harmonicWings(k:ℕ)(d:ℚ):slopeTable:=(List.range (k/2)).flatMap (fun j=>[harmonicTicket k j d,harmonicTicket k j d])
def isDirectArm(k T j:ℕ):Bool:=decide (min (2*j+1) (k-(2*j+1))<2*T)
def mixedArmTape(k T j:ℕ)(ws:List WindStamp)(d:ℚ):slopeTable:=
 if isDirectArm k T j then ws.map (fun s=>(wordSlope k j s,wordMass k d s))++[zeroTailTicket k j d] else [harmonicTicket k j d]
def mixedWingTape(k T:ℕ)(ws:List WindStamp)(d:ℚ):slopeTable:=
 (List.range (k/2)).flatMap (fun j=>(mixedArmTape k T j ws d).map twiceRow)
def mixedRawLoss(T:ℕ)(z:LowData):slopeTable:=allLossNodes z.k (rawCommonTape z) (fastRawGap z) (mixedWingTape z.k T (gridWRows z) (scaleInt z.wd 16384))
def flatMixedLoss(T:ℕ)(z:LowData):slopeTable:=allLossNodes z.k (rawCommonTape z) (oneRawGap z) (mixedWingTape z.k T (gridWRows z) (scaleInt z.wd 16384))
def flatHarmonicLoss(z:LowData):slopeTable:=allLossNodes z.k (rawCommonTape z) (oneRawGap z) (harmonicWings z.k (scaleInt z.wd 16384))
def autoDigits(k x:ℕ):ℕ→ℕ→ℕ
 | 0,q=>q
 | i+1,q=>let bit:=2^i;let v:=q+bit;autoDigits k x i (if v^k≤x then v else q)
def smallLog(v:ℕ):ℕ→ℕ→ℕ
 | 0,a=>a
 | n+1,a=>smallLog v n (268435456/(2*n+1)+v*a/268435456)
def smallExp(u:ℕ):ℕ→ℕ→ℕ
 | 0,a=>a
 | n+1,a=>smallExp u n (268435456+u*a/((n+1)*268435456))
def rootHint(k x:ℕ):ℕ:=
 if x=0 then 0 else
 let n:=x.log2
 let d:=268435456
 let m:=if 28 ≤ n then x >>> (n-28) else x <<< (28-n)
 let z:=(m-d)*d/(m+d)
 let b:=2*z*(smallLog (z*z/d) 9 0)/d
 let u:=(186065280*(n%k)+b)/k
 ((smallExp u 11 d+2) <<< (n/k))/d
def checkedRoot(k x:ℕ):ℕ:=
 let q:=rootHint k x
 if q^k≤x then if x<(q+1)^k then q else autoDigits k x (x.log2/k+1) 0
 else if (q-1)^k≤x then q-1 else autoDigits k x (x.log2/k+1) 0
def autoRoot(A:ℤ)(d k:ℕ)(upper:Bool):ℤ:=
 let a:=A.toNat
 let x:=a/d^k
 let q:=checkedRoot k x
 ((if upper && decide ((q*d)^k<a) then q+1 else q:ℕ):ℤ)
def autoSqrt(num den:ℤ)(hi:Bool):ℤ:=
 let a:=num.toNat;let b:=den.toNat;let q:=Nat.sqrt (a/b)
 ((if hi && decide (q^2*b<a) then q+1 else q:ℕ):ℤ)
def autoAxisWord(k:ℕ)(rs:Array ℤ)(a b:ℤ)(n i:ℕ)(gain:Bool):AxisWord:=
 let u:=gridI a b n i;let v:=gridI a b n (i+1)
 let L:ℤ:=(rs.toList.map (fun t=>lowWordBox (t*n) ((t+1)*n) u v)).prod
 let H:ℤ:=(rs.toList.map (fun t=>highWordBox (t*n) ((t+1)*n) u v)).prod
 let num:ℤ:=(if gain then 3141593*v else 3141592*u)*4096
 ⟨autoRoot L (4*n) k false,autoRoot H (4*n) k true,autoSqrt num (n*1000000) gain⟩
def autoWingWord(k:ℕ)(rs:Array ℤ)(n i:ℕ):AirWord:=
 let c:ℤ:=131072*k;let a:=gridY k n i;let b:=gridY k n (i+1)
 let L:ℤ:=(rs.toList.map (fun t=>complexWordLo t (t+1) c a)).prod
 let H:ℤ:=(rs.toList.map (fun t=>complexWordHi t (t+1) c b)).prod
 let v:ℤ:=(rs.toList.map (fun t=>rawCornerTicks (c-t-1) a b)).sum
 let h:ℤ:=(rs.toList.map (fun t=>rawCornerTicks (t-c) a b)).sum
 ⟨autoRoot L 4 (2*k) false,autoRoot H 4 (2*k) true,scaleInt v (4096000000*k),scaleInt (-h) (4096000000*k)⟩
def autoLow(k:ℕ)(rs:Array ℤ)(ng nc ne nw:ℕ)(pr:CompactRecord):LowData:=
 let cut:ℤ:=131072*k;let v:=rs.getD (k-3) 0;let a:=rs.getD (k-2) 0;let b:=rs.getD (k-1) 0
 let axis:=fun (aa bb:ℤ) (n:ℕ) (g:Bool)=>(List.range n).map (fun i=>autoAxisWord k rs aa bb n i g)
 ⟨k,rs,axis (a+1) b ng true,axis v (a+1) nc false,axis cut (v+1) ne false,
 (List.range nw).map (autoWingWord k rs nw),autoSqrt (3141592*2*k*16384^2) 1000000 false,pr⟩
def AWholeLow.raw(r:AWholeLow):LowData:=autoLow r.k r.roots r.ng r.nc r.ne r.nw r.pr
def AWholeLow.loss(r:AWholeLow):slopeTable:=
 if r.arm=0 then flatHarmonicLoss r.raw else flatMixedLoss r.arm r.raw
def eAutoAxisShort(k:ℕ)(rs:Array ℤ)(a b:ℤ)(n:ℕ)(g:Bool):Bool:=
 (List.range n).all (fun i=>
  let t:=autoAxisWord k rs a b n i g
  let e:=axisFrom a b n i t
  decide (0<n ∧ 0<e.1.left ∧ e.1.left≤e.1.right ∧ 0<e.2 ∧
   (if g then piQU*e.1.right≤e.2^2 else e.2^2≤piQL*e.1.left)))
def eWindShort(k n:ℕ):Bool:=(List.range n).all (fun i=>
 let u:=gridY k n i;let v:=gridY k n (i+1)
 decide (scaleInt u 65536 ≤ scaleInt v 65536 ∧ 0 ≤ u ∧ 0 < v))
def AWholeLow.eShape(r:AWholeLow):Prop:=
 let z:=r.raw
 10 ≤ z.k ∧ z.rs.size=z.k ∧ cutI z ≤ leftV z ∧ leftA z+1 ≤ leftB z ∧ leftV z ≤ leftA z+1 ∧
 joinAxis (leftA z+1) (leftB z) z.g=true ∧ joinAxis (leftV z) (leftA z+1) z.c=true ∧ joinAxis (cutI z) (leftV z+1) z.e=true ∧
 eAutoAxisShort z.k z.rs (leftA z+1) (leftB z) r.ng true=true ∧ eAutoAxisShort z.k z.rs (leftV z) (leftA z+1) r.nc false=true ∧
 eAutoAxisShort z.k z.rs (cutI z) (leftV z+1) r.ne false=true ∧ 0 < scaleInt z.wd 16384 ∧ (scaleInt z.wd 16384)^2 ≤ piQL*(2*(z.k:ℚ)) ∧ ∀j:Fin (z.k/2),0 < (tailFuse z.k j).1
instance(r:AWholeLow):Decidable r.eShape:=by unfold AWholeLow.eShape;infer_instance
def AWholeLow.eAir(r:AWholeLow):Prop:=
 eWindShort r.k r.nw=true ∧ joins WindStamp.left WindStamp.right 0 (8*(r.k:ℚ)) (gridWRows r.raw)
instance(r:AWholeLow):Decidable r.eAir:=by unfold AWholeLow.eAir;infer_instance
def eOpenBins : ℕ→ℕ→slopeTable→slopeTable
 | 0,_,v=>v
 | d+1,b,v=>if v.isEmpty then [] else
   let mid:=b+2^d
   slotTree d b (v.filter (fun x=>x.1 < mid))++eOpenBins d mid (v.filter (fun x=> mid≤x.1))
def eOpenPack(v:slopeTable):slopeTable:=eOpenBins 10 0 v
def AWholeLow.eOpenCost(r:AWholeLow)(fine:Bool):slopeTable:=if fine then mixedRawLoss r.arm r.raw else r.loss
def AWholeLow.eOpenZ(r:AWholeLow)(fine:Bool):LowData:=
 {r.raw with prices:={r.pr with gDense:=eOpenPack (rawGainTape r.raw),mDense:=eOpenPack (r.eOpenCost fine)}}
def eRemaining (r:AWholeLow)(f:Bool):Prop:=
 let z:=(r.eOpenZ f).prices
 r.eShape ∧ (if f || decide (r.arm≠0) then r.eAir else True) ∧ massRat z.gainMass ≤ pricedG z.B ((z.H:ℚ)/64) z.gDense ∧
 columnsOK z.Q (z.mDense.flatMap (splitNodes (z.Q.map Prod.fst) z.anchor))=true
instance(r:AWholeLow)(f:Bool):Decidable (eRemaining r f):=by unfold eRemaining;infer_instance
end
end
abbrev eCosted:={r:AWholeLow // eBaseBudget r=true ∧ eRemaining r (decide (r.k<31))}
def eFinite15:eCosted:=⟨⟨15,bk15.1.toArray,32,14,1,14,2,⟨119,8,63455,74,(119/64),(dyadic 350590307 430),[(0,(dyadic 174690769 444)),(6,(dyadic 210113759 438)),(12,(dyadic 661032195 436)),(18,(dyadic 214401705 438)),(24,(dyadic 564821883 440)),(30,(dyadic 871313815 436)),(37,(dyadic 112937257 436)),(43,(dyadic 953340419 439)),(49,(dyadic 789692829 437)),(55,(dyadic 896925525 432)),(61,(dyadic 708262445 432)),(67,(dyadic 387743741 432)),(74,(dyadic 693772597 427))],[],[]⟩⟩,by decide +kernel⟩
def eFinite16:eCosted:=⟨⟨16,bk16.1.toArray,35,15,2,14,1,⟨118,8,65536,82,(59/32),(dyadic 348066993 425),[(0,(dyadic 577683865 439)),(8,(dyadic 274832171 432)),(16,(dyadic 205586333 433)),(24,(dyadic 13267023 437)),(32,(dyadic 581735289 437)),(41,(dyadic 75037929 437)),(49,(dyadic 670903153 437)),(57,(dyadic 239230913 433)),(65,(dyadic 188044115 434)),(73,(dyadic 356487183 428)),(82,(dyadic 587649929 422))],[],[]⟩⟩,by decide +kernel⟩
def eFinite17:eCosted:=⟨⟨17,bk17.1.toArray,29,16,3,13,2,⟨117,8,67553,89,(117/64),(dyadic 238193287 421),[(0,(dyadic 556026579 457)),(44,(dyadic 659664837 444)),(89,(dyadic 1063840929 417))],[],[]⟩⟩,by decide +kernel⟩
def eFinite18:eCosted:=⟨⟨18,bk18.1.toArray,32,16,5,14,2,⟨116,3,69512,97,(29/16),(dyadic 7682065 421),[(0,(dyadic 627736903 454)),(48,(dyadic 375031355 442)),(97,(dyadic 438971495 413))],[],[]⟩⟩,by decide +kernel⟩
def eFinite19:eCosted:=⟨⟨19,bk19.1.toArray,36,8,5,15,2,⟨116,8,71417,107,(29/16),(dyadic 30656583 413),[(0,(dyadic 74481875 444)),(35,(dyadic 91758303 447)),(71,(dyadic 85912187 431)),(107,(dyadic 48512227 411))],[],[]⟩⟩,by decide +kernel⟩
def eFinite20:eCosted:=⟨⟨20,bk20.1.toArray,33,9,5,11,2,⟨115,5,73272,114,(115/64),(dyadic 771589879 404),[(0,(dyadic 909456503 453)),(57,(dyadic 48632265 440)),(114,(dyadic 825191927 402))],[],[]⟩⟩,by decide +kernel⟩
def eFinite21:eCosted:=⟨⟨21,bk21.1.toArray,42,9,9,10,2,⟨114,3,75081,122,(57/32),(dyadic 465484305 400),[(0,(dyadic 462306337 450)),(61,(dyadic 302202435 435)),(122,(dyadic 918064431 397))],[],[]⟩⟩,by decide +kernel⟩
def eFinite22:eCosted:=⟨⟨22,bk22.1.toArray,27,9,8,13,2,⟨114,3,76848,130,(57/32),(dyadic 817732479 394),[(0,(dyadic 357128427 450)),(65,(dyadic 437092645 432)),(130,(dyadic 398829635 393))],[],[]⟩⟩,by decide +kernel⟩
def eFinite23:eCosted:=⟨⟨23,bk23.1.toArray,12,9,11,18,2,⟨116,8,78575,139,(29/16),(dyadic 286018789 389),[(0,(dyadic 712716209 419)),(13,(dyadic 100542243 420)),(27,(dyadic 651479973 417)),(41,(dyadic 696391743 417)),(55,(dyadic 839671349 418)),(69,(dyadic 574470045 419)),(83,(dyadic 599149677 417)),(97,(dyadic 633845063 409)),(111,(dyadic 657244221 398)),(125,(dyadic 367310891 395)),(139,(dyadic 752170969 386))],[],[]⟩⟩,by decide +kernel⟩
def eFinite24:eCosted:=⟨⟨24,bk24.1.toArray,12,9,10,17,2,⟨115,8,80265,147,(115/64),(dyadic 156611883 385),[(0,(dyadic 709319513 435)),(49,(dyadic 1038802233 434)),(98,(dyadic 942823031 411)),(147,(dyadic 949645989 381))],[],[]⟩⟩,by decide +kernel⟩
def eFinite25:eCosted:=⟨⟨25,bk25.1.toArray,11,10,10,11,2,⟨115,8,81920,155,(115/64),(dyadic 578780343 378),[(0,(dyadic 720826159 420)),(31,(dyadic 336884917 422)),(62,(dyadic 1047824343 421)),(93,(dyadic 100952073 417)),(124,(dyadic 916039443 394)),(155,(dyadic 355637673 377))],[],[]⟩⟩,by decide +kernel⟩
def eFinite26:eCosted:=⟨⟨26,bk26.1.toArray,12,10,10,16,2,⟨114,5,83543,163,(57/32),(dyadic 780236027 373),[(0,(dyadic 64497087 436)),(54,(dyadic 176246071 433)),(108,(dyadic 602857221 406)),(163,(dyadic 395115473 372))],[],[]⟩⟩,by decide +kernel⟩
def eFinite27:eCosted:=⟨⟨27,bk27.1.toArray,13,10,11,12,2,⟨113,3,85134,172,(113/64),(dyadic 665177959 368),[(0,(dyadic 356289093 449)),(86,(dyadic 572437815 419)),(172,(dyadic 642716993 366))],[],[]⟩⟩,by decide +kernel⟩
def eFinite28:eCosted:=⟨⟨28,bk28.1.toArray,13,10,10,15,2,⟨113,8,86696,180,(113/64),(dyadic 935016521 363),[(0,(dyadic 340587189 431)),(60,(dyadic 614811691 428)),(120,(dyadic 410525767 400)),(180,(dyadic 39689813 365))],[],[]⟩⟩,by decide +kernel⟩
def eFinite29:eCosted:=⟨⟨29,bk29.1.toArray,13,10,9,12,2,⟨112,3,88231,189,(7/4),(dyadic 641065205 358),[(0,(dyadic 742114995 447)),(94,(dyadic 298443475 415)),(189,(dyadic 458659825 356))],[],[]⟩⟩,by decide +kernel⟩
def eFinite30:eCosted:=⟨⟨30,bk30.1.toArray,12,10,12,11,2,⟨112,5,89739,198,(7/4),(dyadic 454569163 353),[(0,(dyadic 1010225993 447)),(99,(dyadic 862245457 411)),(198,(dyadic 375376003 351))],[],[]⟩⟩,by decide +kernel⟩
def eFinite31:eCosted:=⟨⟨31,bk31.1.toArray,12,10,23,12,2,⟨112,5,91223,206,(7/4),(dyadic 571650169 348),[(0,(dyadic 359125567 407)),(41,(dyadic 640871893 409)),(82,(dyadic 642447593 410)),(123,(dyadic 556454921 397)),(164,(dyadic 45184927 376)),(206,(dyadic 850919991 345))],[],[]⟩⟩,by decide +kernel⟩
def eFinite32:eCosted:=⟨⟨32,bk32.1.toArray,10,11,24,11,2,⟨112,5,92682,215,(7/4),(dyadic 650645879 342),[(0,(dyadic 659605485 410)),(53,(dyadic 463048353 412)),(107,(dyadic 3690387 413)),(161,(dyadic 624856577 374)),(215,(dyadic 520459211 340))],[],[]⟩⟩,by decide +kernel⟩
def eFinite33:eCosted:=⟨⟨33,bk33.1.toArray,14,6,26,10,2,⟨111,5,94119,227,(111/64),(dyadic 137185335 338),[(0,(dyadic 1064255735 409)),(56,(dyadic 866129667 412)),(113,(dyadic 436446603 403)),(170,(dyadic 15719819 374)),(227,(dyadic 173147809 336))],[],[]⟩⟩,by decide +kernel⟩
def eFinite34:eCosted:=⟨⟨34,bk34.1.toArray,13,6,27,11,2,⟨111,5,95535,235,(111/64),(dyadic 331379005 332),[(0,(dyadic 550900343 409)),(58,(dyadic 1032983529 409)),(117,(dyadic 1046938749 399)),(176,(dyadic 1073091017 364)),(235,(dyadic 814076693 329))],[],[]⟩⟩,by decide +kernel⟩
def eFinite35:eCosted:=⟨⟨35,bk35.1.toArray,17,6,15,10,2,⟨110,5,96930,245,(55/32),(dyadic 578615351 326),[(0,(dyadic 730927243 395)),(49,(dyadic 48932083 406)),(98,(dyadic 372660197 405)),(147,(dyadic 191232845 385)),(196,(dyadic 621196705 354)),(245,(dyadic 128585123 326))],[],[]⟩⟩,by decide +kernel⟩
def eFinite36:eCosted:=⟨⟨36,bk36.1.toArray,13,11,15,12,2,⟨110,3,98304,250,(55/32),(dyadic 893214251 322),[(0,(dyadic 700611757 403)),(62,(dyadic 347444025 409)),(125,(dyadic 698014403 395)),(187,(dyadic 851218869 359)),(250,(dyadic 605345391 320))],[],[]⟩⟩,by decide +kernel⟩
def eFinite37:eCosted:=⟨⟨37,bk37.1.toArray,12,11,16,13,2,⟨110,3,99660,259,(55/32),(dyadic 162329597 319),[(0,(dyadic 13542397 408)),(64,(dyadic 898198455 406)),(129,(dyadic 38083527 397)),(194,(dyadic 621059299 355)),(259,(dyadic 729697371 314))],[],[]⟩⟩,by decide +kernel⟩
def eFinite38:eCosted:=⟨⟨38,bk38.1.toArray,11,10,17,10,2,⟨110,3,100998,268,(55/32),(dyadic 237237463 313),[(0,(dyadic 1064544021 399)),(67,(dyadic 325855597 403)),(134,(dyadic 953881945 389)),(201,(dyadic 464469411 351)),(268,(dyadic 620753305 309))],[],[]⟩⟩,by decide +kernel⟩
def eFinite39:eCosted:=⟨⟨39,bk39.1.toArray,14,6,18,12,2,⟨109,3,102319,280,(109/64),(dyadic 182702927 307),[(0,(dyadic 70231097 405)),(70,(dyadic 356457215 404)),(140,(dyadic 714430997 387)),(210,(dyadic 399821615 346)),(280,(dyadic 1067395259 302))],[],[]⟩⟩,by decide +kernel⟩
def eFinite40:eCosted:=⟨⟨40,bk40.1.toArray,13,6,19,13,2,⟨109,3,103622,290,(109/64),(dyadic 716196315 299),[(0,(dyadic 1013783461 400)),(72,(dyadic 531413301 402)),(145,(dyadic 209959119 386)),(217,(dyadic 680034909 341)),(290,(dyadic 638420797 297))],[],[]⟩⟩,by decide +kernel⟩
def eFinite41:eCosted:=⟨⟨41,bk41.1.toArray,8,12,19,14,2,⟨110,5,104909,295,(55/32),(dyadic 1066957823 294),[(0,(dyadic 613153197 399)),(73,(dyadic 511652579 403)),(147,(dyadic 385366389 383)),(221,(dyadic 47753867 342)),(295,(dyadic 810526305 292))],[],[]⟩⟩,by decide +kernel⟩
def eFinite42:eCosted:=⟨⟨42,bk42.1.toArray,7,11,20,11,2,⟨110,3,106181,304,(55/32),(dyadic 312987489 290),[(0,(dyadic 582943211 391)),(76,(dyadic 444510579 399)),(152,(dyadic 783246731 378)),(228,(dyadic 904659835 333)),(304,(dyadic 9226163 293))],[],[]⟩⟩,by decide +kernel⟩
def eFinite43:eCosted:=⟨⟨43,bk43.1.toArray,15,6,20,11,2,⟨108,3,107438,317,(27/16),(dyadic 168008229 286),[(0,(dyadic 629671595 389)),(79,(dyadic 69483843 399)),(158,(dyadic 256301449 379)),(237,(dyadic 559407207 330)),(317,(dyadic 343868069 282))],[],[]⟩⟩,by decide +kernel⟩
def eFinite44:eCosted:=⟨⟨44,bk44.1.toArray,14,6,22,13,1,⟨108,5,108680,326,(27/16),(dyadic 571264417 279),[(0,(dyadic 80427017 377)),(65,(dyadic 80204831 388)),(130,(dyadic 565781107 387)),(195,(dyadic 1057673283 356)),(260,(dyadic 723782507 315)),(326,(dyadic 244069335 277))],[],[]⟩⟩,by decide +kernel⟩
def eFinite45:eCosted:=⟨⟨45,bk45.1.toArray,8,12,23,13,2,⟨109,3,109908,332,(109/64),(dyadic 195790923 275),[(0,(dyadic 414981425 391)),(83,(dyadic 82561607 397)),(166,(dyadic 284727831 373)),(249,(dyadic 797414059 321)),(332,(dyadic 762631911 270))],[],[]⟩⟩,by decide +kernel⟩
def eFinite46:eCosted:=⟨⟨46,bk46.1.toArray,27,6,12,13,1,⟨107,5,111122,345,(107/64),(dyadic 759813675 269),[(0,(dyadic 227362775 377)),(69,(dyadic 743509363 381)),(138,(dyadic 368944211 385)),(207,(dyadic 544279331 350)),(276,(dyadic 437285481 309)),(345,(dyadic 965995743 266))],[],[]⟩⟩,by decide +kernel⟩
def eFinite47:eCosted:=⟨⟨47,bk47.1.toArray,7,12,24,13,2,⟨109,3,112324,350,(109/64),(dyadic 116600767 265),[(0,(dyadic 936220483 389)),(87,(dyadic 640019079 391)),(175,(dyadic 722159545 366)),(262,(dyadic 386592353 314)),(350,(dyadic 894696063 259))],[],[]⟩⟩,by decide +kernel⟩
def eFinite48:eCosted:=⟨⟨48,bk48.1.toArray,16,6,19,12,1,⟨107,3,113512,364,(107/64),(dyadic 420102137 258),[(0,(dyadic 35765623 383)),(91,(dyadic 584461399 388)),(182,(dyadic 195394763 366)),(273,(dyadic 797991131 309)),(364,(dyadic 144415203 256))],[],[]⟩⟩,by decide +kernel⟩
def eFinite49:eCosted:=⟨⟨49,bk49.1.toArray,15,13,43,11,1,⟨107,5,114688,369,(107/64),(dyadic 978209925 254),[(0,(dyadic 329846415 354)),(46,(dyadic 272704303 353)),(92,(dyadic 534895187 355)),(138,(dyadic 739958957 356)),(184,(dyadic 52870667 362)),(230,(dyadic 83481385 340)),(276,(dyadic 3668021 312)),(322,(dyadic 891381515 274)),(369,(dyadic 942995745 247))],[],[]⟩⟩,by decide +kernel⟩
def eFinite50:eCosted:=⟨⟨50,bk50.1.toArray,14,7,14,14,1,⟨107,5,115853,381,(107/64),(dyadic 438607013 248),[(0,(dyadic 43023651 384)),(95,(dyadic 19229781 390)),(190,(dyadic 690826299 359)),(285,(dyadic 614262311 303)),(381,(dyadic 657223389 245))],[],[]⟩⟩,by decide +kernel⟩
def eFinite51:eCosted:=⟨⟨51,bk51.1.toArray,31,4,14,13,1,⟨106,3,117006,395,(53/32),(dyadic 678601973 241),[(0,(dyadic 496569563 379)),(98,(dyadic 707520223 383)),(197,(dyadic 291829803 357)),(296,(dyadic 365167663 298)),(395,(dyadic 1007662671 238))],[],[]⟩⟩,by decide +kernel⟩
def eFinite52:eCosted:=⟨⟨52,bk52.1.toArray,25,4,14,12,1,⟨106,3,118147,405,(53/32),(dyadic 333253203 236),[(0,(dyadic 185392611 369)),(101,(dyadic 168417181 383)),(202,(dyadic 471309931 353)),(303,(dyadic 573189247 293)),(405,(dyadic 178914937 235))],[],[]⟩⟩,by decide +kernel⟩
def eFinite53:eCosted:=⟨⟨53,bk53.1.toArray,22,4,15,11,1,⟨106,5,119278,414,(53/32),(dyadic 572920671 230),[(0,(dyadic 686906111 374)),(103,(dyadic 577624409 380)),(207,(dyadic 176365785 352)),(310,(dyadic 569084185 289)),(414,(dyadic 1032770077 227))],[],[]⟩⟩,by decide +kernel⟩
def eFinite54:eCosted:=⟨⟨54,bk54.1.toArray,16,7,15,12,1,⟨106,3,120398,419,(53/32),(dyadic 418587863 227),[(0,(dyadic 747432817 369)),(104,(dyadic 951013751 378)),(209,(dyadic 1052832789 348)),(314,(dyadic 755415107 286)),(419,(dyadic 377269691 224))],[],[]⟩⟩,by decide +kernel⟩
def eFinite55:eCosted:=⟨⟨55,bk55.1.toArray,15,7,16,11,1,⟨106,3,121507,428,(53/32),(dyadic 677589495 221),[(0,(dyadic 272952563 370)),(107,(dyadic 226444833 378)),(214,(dyadic 687724499 346)),(321,(dyadic 343539247 283)),(428,(dyadic 836657607 217))],[],[]⟩⟩,by decide +kernel⟩
def eFinite56:eCosted:=⟨⟨56,bk56.1.toArray,15,4,16,11,1,⟨106,3,122607,443,(53/32),(dyadic 114263263 215),[(0,(dyadic 848334585 370)),(110,(dyadic 97650051 376)),(221,(dyadic 89695827 343)),(332,(dyadic 645396443 275)),(443,(dyadic 665486325 211))],[],[]⟩⟩,by decide +kernel⟩
def eFinite57:eCosted:=⟨⟨57,bk57.1.toArray,13,13,16,0,0,⟨106,5,123697,443,(53/32),(dyadic 414048737 213),[(0,(dyadic 296060993 321)),(18,(dyadic 746902587 312)),(36,(dyadic 722612807 316)),(55,(dyadic 144717867 317)),(73,(dyadic 387882467 314)),(92,(dyadic 143370093 313)),(110,(dyadic 453384791 316)),(129,(dyadic 298823825 314)),(147,(dyadic 79472541 319)),(166,(dyadic 486604753 313)),(184,(dyadic 511425191 315)),(203,(dyadic 183845055 317)),(221,(dyadic 165320725 317)),(239,(dyadic 592514011 321)),(258,(dyadic 253964901 321)),(276,(dyadic 1054385465 309)),(295,(dyadic 698384043 286)),(313,(dyadic 202748047 278)),(332,(dyadic 317597319 267)),(350,(dyadic 261244773 258)),(369,(dyadic 569819259 248)),(387,(dyadic 651932619 240)),(406,(dyadic 260788887 232)),(424,(dyadic 551087409 217)),(443,(dyadic 643867815 204))],[],[]⟩⟩,by decide +kernel⟩
def eFinite58:eCosted:=⟨⟨58,bk58.1.toArray,11,7,17,13,1,⟨106,3,124777,457,(53/32),(dyadic 1024993669 203),[(0,(dyadic 344444537 359)),(114,(dyadic 567135491 372)),(228,(dyadic 491181597 338)),(342,(dyadic 55494027 273)),(457,(dyadic 30074269 205))],[],[]⟩⟩,by decide +kernel⟩
def eFinite59:eCosted:=⟨⟨59,bk59.1.toArray,26,4,14,0,0,⟨105,3,125848,471,(105/64),(dyadic 622014727 198),[(0,(dyadic 702076089 364)),(117,(dyadic 596155967 367)),(235,(dyadic 694800363 334)),(353,(dyadic 482136667 265)),(471,(dyadic 13855583 201))],[],[]⟩⟩,by decide +kernel⟩
def eFinite60:eCosted:=⟨⟨60,bk60.1.toArray,9,7,18,10,1,⟨106,3,126910,476,(53/32),(dyadic 691548165 192),[(0,(dyadic 309988919 361)),(119,(dyadic 867358753 364)),(238,(dyadic 1015274813 330)),(357,(dyadic 283527627 261)),(476,(dyadic 406303395 190))],[],[]⟩⟩,by decide +kernel⟩
def eFinite61:eCosted:=⟨⟨61,bk61.1.toArray,9,13,18,0,0,⟨106,5,127964,481,(53/32),(dyadic 913267329 189),[(0,(dyadic 278879413 345)),(96,(dyadic 521494105 348)),(192,(dyadic 1054221527 351)),(288,(dyadic 156049483 305)),(384,(dyadic 747950301 243)),(481,(dyadic 272552363 187))],[],[]⟩⟩,by decide +kernel⟩
def eFinite62:eCosted:=⟨⟨62,bk62.1.toArray,17,4,17,0,0,⟨105,3,129008,500,(105/64),(dyadic 558919249 181),[(0,(dyadic 559487499 361)),(125,(dyadic 203815679 359)),(250,(dyadic 459808263 326)),(375,(dyadic 379139455 252)),(500,(dyadic 481093947 179))],[],[]⟩⟩,by decide +kernel⟩
def eFinite63:eCosted:=⟨⟨63,bk63.1.toArray,16,4,16,0,0,⟨105,3,130044,510,(105/64),(dyadic 20521641 180),[(0,(dyadic 8839975 366)),(127,(dyadic 988650143 359)),(255,(dyadic 164153273 324)),(382,(dyadic 351423867 248)),(510,(dyadic 668216445 173))],[],[]⟩⟩,by decide +kernel⟩
def eFinite64:eCosted:=⟨⟨64,bk64.1.toArray,14,4,17,0,0,⟨105,3,131072,519,(105/64),(dyadic 962659735 169),[(0,(dyadic 112833427 351)),(129,(dyadic 528740671 356)),(259,(dyadic 326991223 321)),(389,(dyadic 158929415 245)),(519,(dyadic 119323579 170))],[],[]⟩⟩,by decide +kernel⟩
def eFinite65:eCosted:=⟨⟨65,bk65.1.toArray,13,4,17,0,0,⟨105,3,132093,529,(105/64),(dyadic 70017373 167),[(0,(dyadic 800058747 355)),(132,(dyadic 613055579 357)),(264,(dyadic 790100631 316)),(396,(dyadic 118384489 241)),(529,(dyadic 666770507 162))],[],[]⟩⟩,by decide +kernel⟩
def eFinite66:eCosted:=⟨⟨66,bk66.1.toArray,12,4,19,0,0,⟨105,3,133105,538,(105/64),(dyadic 813623625 158),[(0,(dyadic 392960631 351)),(134,(dyadic 99799921 356)),(269,(dyadic 311313799 315)),(403,(dyadic 810390623 234)),(538,(dyadic 14380965 162))],[],[]⟩⟩,by decide +kernel⟩
def eFinite67:eCosted:=⟨⟨67,bk67.1.toArray,12,4,18,0,0,⟨105,3,134109,548,(105/64),(dyadic 609617941 153),[(0,(dyadic 696421879 350)),(137,(dyadic 418510253 355)),(274,(dyadic 42720607 314)),(411,(dyadic 227436967 231)),(548,(dyadic 85703577 154))],[],[]⟩⟩,by decide +kernel⟩
def eFinite68:eCosted:=⟨⟨68,bk68.1.toArray,10,7,17,0,0,⟨105,3,135106,553,(105/64),(dyadic 206980761 151),[(0,(dyadic 871173451 351)),(138,(dyadic 695526231 351)),(276,(dyadic 857688049 309)),(414,(dyadic 776904415 228)),(553,(dyadic 504526119 147))],[],[]⟩⟩,by decide +kernel⟩
def eFinite69:eCosted:=⟨⟨69,bk69.1.toArray,9,7,18,0,0,⟨105,3,136096,562,(105/64),(dyadic 537518809 144),[(0,(dyadic 148429557 352)),(140,(dyadic 757538909 351)),(281,(dyadic 608894479 306)),(421,(dyadic 252776229 225)),(562,(dyadic 664357149 141))],[],[]⟩⟩,by decide +kernel⟩
def eFinite70:eCosted:=⟨⟨70,bk70.1.toArray,9,7,18,0,0,⟨105,3,137079,572,(105/64),(dyadic 712847145 138),[(0,(dyadic 702915307 339)),(143,(dyadic 506477293 349)),(286,(dyadic 1001912691 303)),(429,(dyadic 770186301 219)),(572,(dyadic 392478551 136))],[],[]⟩⟩,by decide +kernel⟩
def eFinite71:eCosted:=⟨⟨71,bk71.1.toArray,9,7,17,0,0,⟨105,3,138055,582,(105/64),(dyadic 253413077 134),[(0,(dyadic 552960591 346)),(145,(dyadic 137050839 349)),(291,(dyadic 657097651 300)),(436,(dyadic 128456117 218)),(582,(dyadic 799688691 130))],[],[]⟩⟩,by decide +kernel⟩
def eFinite72:eCosted:=⟨⟨72,bk72.1.toArray,8,7,18,0,0,⟨105,3,139023,591,(105/64),(dyadic 640069049 127),[(0,(dyadic 291883139 342)),(147,(dyadic 827152295 346)),(295,(dyadic 573994531 298)),(443,(dyadic 785436759 211)),(591,(dyadic 266942313 126))],[],[]⟩⟩,by decide +kernel⟩
def eFinite73:eCosted:=⟨⟨73,bk73.1.toArray,8,8,18,0,0,⟨105,3,139985,599,(105/64),(dyadic 959435599 122),[(0,(dyadic 40263817 345)),(149,(dyadic 430941347 345)),(299,(dyadic 297955823 296)),(449,(dyadic 260379897 209)),(599,(dyadic 164598527 122))],[],[]⟩⟩,by decide +kernel⟩
def eFinite74:eCosted:=⟨⟨74,bk74.1.toArray,7,8,19,0,0,⟨105,3,140941,610,(105/64),(dyadic 463727995 116),[(0,(dyadic 787828473 342)),(152,(dyadic 579836623 344)),(305,(dyadic 667093275 292)),(457,(dyadic 299512977 204)),(610,(dyadic 812986941 113))],[],[]⟩⟩,by decide +kernel⟩
def eFinite75:eCosted:=⟨⟨75,bk75.1.toArray,7,8,19,0,0,⟨105,3,141890,619,(105/64),(dyadic 920012495 110),[(0,(dyadic 936540827 340)),(154,(dyadic 570974461 342)),(309,(dyadic 278020181 290)),(464,(dyadic 653900163 199)),(619,(dyadic 942527621 108))],[],[]⟩⟩,by decide +kernel⟩
def eFinite76:eCosted:=⟨⟨76,bk76.1.toArray,7,8,20,0,0,⟨105,3,142833,629,(105/64),(dyadic 302478523 106),[(0,(dyadic 21390439 335)),(157,(dyadic 636948545 341)),(314,(dyadic 195792485 288)),(471,(dyadic 980702959 194)),(629,(dyadic 813762739 102))],[],[]⟩⟩,by decide +kernel⟩
end Wick
section
open Set Finset Complex Real
noncomputable section
namespace Wick
variable {ι : Type*} [Fintype ι] [Nonempty ι]
def L (r : ι → ℝ) (z : ℂ) : ℂ := ∑ i, Complex.log (z - r i)
def dL (r : ι → ℝ) (z : ℂ) : ℂ := ∑ i, (z - r i)⁻¹
theorem slit (r : ℝ) (z : ℂ) (h : 0 < z.im) : z-r ∈ Complex.slitPlane := by
  right;simpa using h.ne'
theorem Ld (r : ι → ℝ) (z : ℂ) (h : 0 < z.im) : HasDerivAt (L r) (dL r z) z := by
  apply HasDerivAt.fun_sum;intro i _
  simpa [Function.comp_def] using (Complex.hasDerivAt_log (slit (r i) z h)).comp z ((hasDerivAt_id z).sub_const (r i : ℂ))
open Filter Topology
def U := {z : ℂ | 0 < z.im}
def P (r : ι → ℝ) (z : ℂ) := ∏ i, (z-r i)
end Wick
end
end

section
open Complex Real Set Finset Filter Topology
noncomputable section
namespace Wick
variable {ι : Type*} [Fintype ι] [Nonempty ι]
def wind (r : ι → ℝ) (z : ℂ) := Complex.exp (L r z / (Fintype.card ι))
end Wick
end
end

section
open Complex Real Set MeasureTheory Metric Filter Topology
open scoped Interval
noncomputable section
namespace Wick
def bankSet := {z : ℂ | 0<z.re ∧ 0≤z.im}
def bankOpen := {z : ℂ | 0<z.re ∧ 0<z.im}
def horiz (f : ℂ → ℂ) (x y h : ℝ) := ∫ t:ℝ in x..y, f (t+h*I)
def vert (f : ℂ → ℂ) (x l u : ℝ) := I * ∫ t:ℝ in l..u, f (x+t*I)
theorem bank_rect {f : ℂ → ℂ} (fc : ContinuousOn f bankSet) (fd : DifferentiableOn ℂ f bankOpen)
    {x y h : ℝ} (xp : 0<x) (yp : 0<y) (hp : 0≤h) :
    horiz f x y 0 - horiz f x y h + vert f y 0 h - vert f x 0 h=0 := by
  let z : ℂ := x
  let w : ℂ := y+h*I
  have zw : z.re=x ∧ z.im=0 ∧ w.re=y ∧ w.im=h := by simp [z,w]
  have c := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f z w
  simp only [zw.1,zw.2.1,zw.2.2.1,zw.2.2.2,min_eq_left hp,max_eq_right hp] at c
  apply c
  · apply fc.mono;rintro t ⟨hr,hi⟩;exact ⟨(lt_min xp yp).trans_le hr.1,(by simpa [hp] using hi.1)⟩
  · apply fd.mono;rintro t ⟨hr,hi⟩;exact ⟨(lt_min xp yp).trans hr.1,hi.1⟩
end Wick
end
end

section
open Complex Real Set Finset Filter Topology
noncomputable section
namespace Wick
variable {ι : Type*} [Fintype ι] [Nonempty ι]
def closedU := {z : ℂ | 0≤z.im}
theorem upper_cpow {p : ℝ} (hp : 0<p) : ContinuousOn (fun z:ℂ => z^(p:ℂ)) closedU := by
  intro z hz
  by_cases h : 0≤z.re ∨ z.im ≠ 0
  · exact (Complex.continuousAt_cpow_const_of_re_pos h (by simpa using hp)).continuousWithinAt
  push Not at h
  have zn : z≠0 := by intro e;subst z;simp at h
  have hc := ((Complex.continuousWithinAt_log_of_re_neg_of_im_zero h.1 h.2).mul_const (p:ℂ)).cexp
  apply hc.congr_of_eventuallyEq ?_ (Complex.cpow_def_of_ne_zero zn _)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (isOpen_ne.mem_nhds zn)] with w hw
  exact Complex.cpow_def_of_ne_zero hw _
def windB (r : ι → ℝ) (z : ℂ) := ∏ i, (z-r i) ^ ((((Fintype.card ι):ℝ)⁻¹:ℝ):ℂ)
theorem windB_cont (r : ι → ℝ) : ContinuousOn (windB r) closedU := by
  apply continuousOn_finsetProd;intro i _
  refine (upper_cpow (by positivity : 0<((Fintype.card ι):ℝ)⁻¹)).comp ((continuous_id.sub continuous_const).continuousOn) ?_
  intro z hz;simpa [closedU] using hz
theorem windB_eq (r : ι → ℝ) (z : ℂ) (hz : z∈U) : windB r z=wind r z := by
  rw [wind,windB,L,div_eq_mul_inv,Finset.sum_mul,Complex.exp_sum]
  apply Finset.prod_congr rfl;intro i _
  simpa using Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero (slit (r i) z hz)) (((Fintype.card ι):ℂ)⁻¹)
theorem windB_diff (r : ι → ℝ) : DifferentiableOn ℂ (windB r) U := by
  intro z hz
  apply DifferentiableWithinAt.congr ?_ (fun x h => windB_eq r x h) (windB_eq r z hz)
  exact (((Ld r z hz).div_const ((Fintype.card ι):ℂ)).cexp).differentiableAt.differentiableWithinAt
theorem windB_le (r : ι → ℝ) (z : ℂ) : ‖windB r z‖≤ ‖z‖+∑ i, |r i| := by
  let M:=‖z‖+∑ i, |r i|
  have mp : 0≤M := by dsimp [M];positivity
  have kn : ((Fintype.card ι):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have dd (i : ι) : ‖z-(r i:ℂ)‖≤M := (norm_sub_le _ _).trans (add_le_add_right
    (by simpa [Complex.norm_real,Real.norm_eq_abs] using (Finset.single_le_sum (fun j _ => abs_nonneg (r j)) (Finset.mem_univ i))) _)
  rw [windB,norm_prod];simp_rw [Complex.norm_cpow_real]
  calc ∏ i, ‖z-(r i:ℂ)‖^((Fintype.card ι):ℝ)⁻¹ ≤ ∏ _:ι,M^((Fintype.card ι):ℝ)⁻¹ := Finset.prod_le_prod
         (fun i _ => Real.rpow_nonneg (norm_nonneg _) _) fun i _ => Real.rpow_le_rpow (norm_nonneg _) (dd i) (by positivity)
       _ = M := by simp only [Finset.prod_const,Finset.card_univ,← Real.rpow_mul_natCast mp,inv_mul_cancel₀ kn,Real.rpow_one]
def rho (z : ℂ) := Complex.exp (-z)*((π:ℂ)/z)^((1/2:ℝ):ℂ)
theorem rho_diff (z : ℂ) (h : 0<z.re) : DifferentiableAt ℂ rho z := by
  have zn : z≠0 := by intro e;subst z;simp at h
  have p : (π:ℂ)/z∈slitPlane := by
    left;rw [Complex.div_re];simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,zero_div,add_zero];
    exact div_pos (mul_pos Real.pi_pos h) (Complex.normSq_pos.mpr zn)
  exact (differentiableAt_id.neg.cexp).mul (((differentiableAt_const (π:ℂ)).div differentiableAt_id zn).cpow_const p)
theorem rho_bound {c : ℝ} (cp : 0<c) (z : ℂ) (zc : c≤z.re) :
    ‖rho z‖ ≤ Real.exp (-z.re)*Real.sqrt (π/c) := by
  have hn : c≤‖z‖ := zc.trans (Complex.re_le_norm _)
  rw [rho,norm_mul,Complex.norm_exp,Complex.neg_re,Complex.norm_cpow_real,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,Real.sqrt_eq_rpow]
  gcongr
def integrand (r : ι → ℝ) (b : ℂ) (z : ℂ) := Complex.exp (b*windB r z)*rho z
theorem integrand_cont (r : ι → ℝ) (b : ℂ) : ContinuousOn (integrand r b) bankSet :=
  (continuousOn_const.mul ((windB_cont r).mono (fun _ h => h.2))).cexp.mul (fun z hz => (rho_diff z hz.1).continuousAt.continuousWithinAt)
theorem integrand_diff (r : ι → ℝ) (b : ℂ) : DifferentiableOn ℂ (integrand r b) bankOpen :=
  ((differentiableOn_const b).mul ((windB_diff r).mono (fun _ h => h.2))).cexp.mul (fun z hz => (rho_diff z hz.1).differentiableWithinAt)
end Wick
end
end

section
open Real MeasureTheory Set Topology Filter
noncomputable section
namespace Wick
theorem compactD (F D : ℝ → ℝ → ℝ)
    (fc : Continuous (Function.uncurry F)) (dc : Continuous (Function.uncurry D))
    (d : ∀ x t, HasDerivAt (fun x => F x t) (D x t) x) (x : ℝ) :
    HasDerivAt (fun x => ∫ t : ℝ in 0..1,F x t) (∫ t : ℝ in 0..1,D x t) x := by
  let s := Set.Icc (x-1) (x+1)
  have hc : IsCompact (s ×ˢ Set.Icc (0:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn dc.continuousOn
  have nh : s ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have f1 (u : ℝ) : Continuous (F u) := fc.comp (continuous_const.prodMk continuous_id)
  have d1 (u : ℝ) : Continuous (D u) := dc.comp (continuous_const.prodMk continuous_id)
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=D) (bound:=fun _ => C) nh
    (Eventually.of_forall (fun u => (f1 u).aestronglyMeasurable)) ((f1 x).intervalIntegrable 0 1)
    (d1 x).aestronglyMeasurable _ (intervalIntegrable_const) (ae_of_all _ (fun t _ u _ => d u t))).2
  filter_upwards with t ht;intro u hu
  rw [Set.uIoc_of_le zero_le_one] at ht
  exact hC (u,t) ⟨hu,⟨ht.1.le,ht.2⟩⟩
def K (n : ℕ) (x t : ℝ) := Real.exp (x^2*t^2/2)*(1-t^2)^(n+1)/(1+t^2)^(n+2)
theorem Kcont (n : ℕ) : Continuous (Function.uncurry (K n)) := by
  unfold Function.uncurry K
  exact Continuous.div₀ (by fun_prop) (by fun_prop) (fun p => by positivity)
theorem Kx (n : ℕ) (x t : ℝ) : HasDerivAt (fun x => K n x t) (x*t^2*K n x t) x := by
  have h := ((((hasDerivAt_pow 2 x).mul_const (t^2)).div_const 2).exp.mul_const ((1-t^2)^(n+1))).div_const ((1+t^2)^(n+2))
  apply h.congr_deriv;dsimp [K];ring
def J (n j : ℕ) (x : ℝ) := ∫ t : ℝ in 0..1,t^(2*j)*K n x t
theorem Jd (n j : ℕ) (x : ℝ) : HasDerivAt (J n j) (x*J n (j+1) x) x := by
  let F := fun (x t : ℝ) => t^(2*j)*K n x t
  let D := fun (x t : ℝ) => x*(t^(2*(j+1))*K n x t)
  have k := Kcont n
  have fc : Continuous (Function.uncurry F) := by change Continuous (fun p:ℝ×ℝ => p.2^(2*j)*Function.uncurry (K n) p);exact (by fun_prop : Continuous (fun p:ℝ×ℝ => p.2^(2*j))).mul k
  have dc : Continuous (Function.uncurry D) := by change Continuous (fun p:ℝ×ℝ => p.1*(p.2^(2*(j+1))*Function.uncurry (K n) p));exact continuous_fst.mul ((by fun_prop : Continuous (fun p:ℝ×ℝ => p.2^(2*(j+1)))).mul k)
  have h (u t : ℝ) : HasDerivAt (fun x => F x t) (D u t) u := by
    apply ((Kx n u t).const_mul (t^(2*j))).congr_deriv
    dsimp [D];rw [show 2*(j+1)=2*j+2 by omega,pow_add];ring
  have := compactD F D fc dc h x
  change HasDerivAt (fun x => ∫ t : ℝ in 0..1,F x t) _ x
  simpa only [D,J,intervalIntegral.integral_const_mul] using this
theorem Jpos (n j : ℕ) (x : ℝ) : 0<J n j x := by
  have kc : Continuous (K n x) := (Kcont n).comp (continuous_const.prodMk continuous_id)
  apply intervalIntegral.intervalIntegral_pos_of_pos_on (((show Continuous (fun t : ℝ => t^(2*j)) by fun_prop).mul kc).intervalIntegrable 0 1) _ zero_lt_one
  intro t ht;dsimp [K]
  have h1 : 0<1-t^2 := by nlinarith only [mul_pos (sub_pos.mpr ht.2) (show 0<1+t by linarith only [ht.1])]
  exact mul_pos (pow_pos ht.1 _) (div_pos (mul_pos (Real.exp_pos _) (pow_pos h1 _)) (by positivity))
def q (n : ℕ) (x : ℝ) := (n:ℝ)+1+1/2-x^2/4
def S (n : ℕ) (x : ℝ) := J n 0 x
def S1 (n : ℕ) (x : ℝ) := x*J n 1 x
def S2 (n : ℕ) (x : ℝ) := J n 1 x+x^2*J n 2 x
def S3 (n : ℕ) (x : ℝ) := 3*x*J n 2 x+x^3*J n 3 x
theorem Sd (n : ℕ) (x : ℝ) : HasDerivAt (S n) (S1 n x) x := Jd n 0 x
theorem S1d (n : ℕ) (x : ℝ) : HasDerivAt (S1 n) (S2 n x) x := by
  apply ((hasDerivAt_id x).mul (Jd n 1 x)).congr_deriv;dsimp [S2];ring
theorem S2d (n : ℕ) (x : ℝ) : HasDerivAt (S2 n) (S3 n x) x := by
  apply ((Jd n 1 x).add ((hasDerivAt_pow 2 x).mul (Jd n 2 x))).congr_deriv;dsimp [S3];ring
theorem Ktel (n : ℕ) (x t : ℝ) :
    HasDerivAt (fun s => s*(s^4-1)*K n x s)
      ((-1+(4*((n:ℝ)+1)+2)*t^2+3*t^4+x^2*(t^6-t^2))*K n x t) t := by
  have p := hasDerivAt_pow 2 t
  have den : 1+t^2 ≠ 0 := by positivity
  have a := (((p.const_mul (x^2)).div_const 2).exp).mul ((p.const_sub 1).pow (n+1))
  have b := a.div ((p.const_add 1).pow (n+2)) (pow_ne_zero _ den)
  have h := (((hasDerivAt_id t).mul ((hasDerivAt_pow 4 t).sub_const 1)).mul b)
  apply h.congr_deriv
  simp only [K,Pi.mul_apply,Pi.div_apply,Pi.pow_apply,id_eq,Nat.cast_succ,Nat.add_sub_cancel,Nat.reduceSub,
    show n+2-1=n+1 by omega]
  simp only [pow_succ (n:=n+1),pow_succ (n:=n)]
  field_simp [den];ring
theorem Jrel (n : ℕ) (x : ℝ) :
    -J n 0 x + (4*((n:ℝ)+1)+2-x^2)*J n 1 x + 3*J n 2 x + x^2*J n 3 x=0 := by
  let a := 4*((n:ℝ)+1)+2-x^2
  let K0 := K n x
  have kc : Continuous K0 := (Kcont n).comp (continuous_const.prodMk continuous_id)
  let g := fun t : ℝ => -K0 t + a*(t^2*K0 t) + 3*(t^4*K0 t) + x^2*(t^6*K0 t)
  have gc : Continuous g := by dsimp [g];fun_prop
  have L : (∫ t:ℝ in 0..1,g t)=0 := by
    have d (t : ℝ) : HasDerivAt (fun t => t*(t^4-1)*K0 t) (g t) t := by
      apply (Ktel n x t).congr_deriv;dsimp [g,K0,a];ring
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t) (gc.intervalIntegrable 0 1)
    simpa using h
  have I (f : ℝ → ℝ) (cf : Continuous f) : IntervalIntegrable f volume 0 1 := cf.intervalIntegrable 0 1
  dsimp only [g] at L
  simp (disch := (apply I; fun_prop)) only [intervalIntegral.integral_add,intervalIntegral.integral_neg,intervalIntegral.integral_const_mul] at L
  simpa only [J,Nat.mul_zero,pow_zero,one_mul,Nat.reduceMul,a,K0] using L
theorem symmetric_square (n : ℕ) (x : ℝ) :
    S3 n x + 4*q n x*S1 n x - x*S n x=0 := by
  have h := congrArg (fun y : ℝ => x*y) (Jrel n x)
  dsimp [S3,S1,q,S];linear_combination h
def invsq (n : ℕ) (x : ℝ) := q n x*(S n x)^2+S n x*S2 n x/2-(S1 n x)^2/4
theorem invsq_d (n : ℕ) (x : ℝ) : HasDerivAt (invsq n) 0 x := by
  have d := Sd n x
  have d1 := S1d n x
  have d2 := S2d n x
  have dq : HasDerivAt (q n) (-x/2) x := by
    apply (((hasDerivAt_pow 2 x).div_const 4).const_sub ((n:ℝ)+1+1/2)).congr_deriv;norm_num;ring
  have e := ((dq.mul (d.pow 2)).add ((d.mul d2).div_const 2)).sub ((d1.pow 2).div_const 4)
  apply e.congr_deriv
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  linear_combination S n x/2 * symmetric_square n x
theorem invsq_const (n : ℕ) (x : ℝ) : invsq n x = invsq n 0 := by
  apply is_const_of_deriv_eq_zero (fun t => (invsq_d n t).differentiableAt) (fun t => (invsq_d n t).deriv)
theorem invsq_pos (n : ℕ) : 0 < invsq n 0 := by
  have p := Jpos n 0 0
  have p' := Jpos n 1 0
  simp only [invsq,q,S,S1,S2,zero_pow (by decide : 2≠0),zero_div,sub_zero,zero_mul,add_zero]
  positivity
def W0 (n : ℕ) := Real.sqrt (invsq n 0)
def amp (n : ℕ) (x : ℝ) := Real.sqrt (S n x)
def vel (n : ℕ) (x : ℝ) := W0 n/S n x
def logvel (n : ℕ) (x : ℝ) := S1 n x/(2*S n x)
def phase (n : ℕ) (x : ℝ) := ∫ t : ℝ in 0..x,vel n t
theorem W0pos (n : ℕ) : 0 < W0 n := Real.sqrt_pos.mpr (invsq_pos n)
theorem W0sq (n : ℕ) (x : ℝ) : (W0 n)^2 = invsq n x :=
  (Real.sq_sqrt (invsq_pos n).le).trans (invsq_const n x).symm
theorem Spos (n : ℕ) (x : ℝ) : 0 < S n x := Jpos n 0 x
theorem amp_pos (n : ℕ) (x : ℝ) : 0 < amp n x := Real.sqrt_pos.mpr (Spos n x)
theorem amp_sq (n : ℕ) (x : ℝ) : (amp n x)^2 = S n x := Real.sq_sqrt (Spos n x).le
theorem amp_d (n : ℕ) (x : ℝ) : HasDerivAt (amp n) (logvel n x * amp n x) x := by
  apply ((Sd n x).sqrt (Spos n x).ne').congr_deriv
  change _ /(2*amp n x) = _
  dsimp only [logvel];field_simp [(amp_pos n x).ne',(Spos n x).ne']
  linear_combination -(S1 n x) * amp_sq n x
theorem phase_d (n : ℕ) (x : ℝ) : HasDerivAt (phase n) (vel n x) x := by
  have hc : Continuous (vel n) := continuous_const.div₀ (continuous_iff_continuousAt.mpr (fun x => (Sd n x).continuousAt)) (fun x => (Spos n x).ne')
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
theorem oscillator (n : ℕ) (u v : ℝ → ℝ)
    (du : ∀ x,HasDerivAt u (v x) x) (dv : ∀ x,HasDerivAt v (-q n x*u x) x)
    (vz : v 0=0) (x : ℝ) :
    u x = u 0/amp n 0 * amp n x * Real.cos (phase n x) := by
  let X := fun t => 2*W0 n*u t
  let Y := fun t => u t*S1 n t-2*S n t*v t
  have Xd (t : ℝ) : HasDerivAt X (logvel n t*X t-vel n t*Y t) t := by
    apply ((du t).const_mul (2*W0 n)).congr_deriv
    dsimp [X,Y,logvel,vel];field_simp [(Spos n t).ne'];ring
  have Yd (t : ℝ) : HasDerivAt Y (vel n t*X t+logvel n t*Y t) t := by
    have d := (((du t).mul (S1d n t)).sub (((Sd n t).const_mul 2).mul (dv t)))
    apply d.congr_deriv
    simp only [X,Y,logvel,vel]
    have w := W0sq n t
    dsimp [invsq] at w
    field_simp [(Spos n t).ne']
    linear_combination -4*u t*w
  let A := fun t => (X t*Real.cos (phase n t)+Y t*Real.sin (phase n t))/amp n t
  let B := fun t => (Y t*Real.cos (phase n t)-X t*Real.sin (phase n t))/amp n t
  have Ad (t : ℝ) : HasDerivAt A 0 t := by
    have d := phase_d n t
    apply ((((Xd t).mul d.cos).add ((Yd t).mul d.sin)).div (amp_d n t) (amp_pos n t).ne').congr_deriv
    simp only [Pi.add_apply,Pi.mul_apply];ring
  have Bd (t : ℝ) : HasDerivAt B 0 t := by
    have d := phase_d n t
    apply ((((Yd t).mul d.cos).sub ((Xd t).mul d.sin)).div (amp_d n t) (amp_pos n t).ne').congr_deriv
    simp only [Pi.sub_apply,Pi.mul_apply];ring
  have AA : A x=A 0 := is_const_of_deriv_eq_zero (fun t => (Ad t).differentiableAt) (fun t => (Ad t).deriv) x 0
  have BB : B x=B 0 := is_const_of_deriv_eq_zero (fun t => (Bd t).differentiableAt) (fun t => (Bd t).deriv) x 0
  have pz : phase n 0=0 := by simp [phase]
  have yz : Y 0=0 := by simp [Y,S1,vz]
  simp only [A,B,pz,Real.cos_zero,Real.sin_zero,mul_zero,add_zero,sub_zero,mul_one,yz,zero_div] at AA BB
  have am := (amp_pos n x).ne'
  have am0 := (amp_pos n 0).ne'
  have Wn := (W0pos n).ne'
  have ts := Real.cos_sq_add_sin_sq (phase n x)
  dsimp [X] at AA BB
  field_simp [am,am0] at AA BB
  field_simp [am0]
  have g : (2*W0 n)*(u x*amp n 0-u 0*amp n x*Real.cos (phase n x))=0 := by
    linear_combination (Real.cos (phase n x))*AA-amp n 0*(Real.sin (phase n x))*BB-2*W0 n*u x*amp n 0*ts
  rcases mul_eq_zero.mp g with hh|hh
  · exact False.elim ((mul_ne_zero (by norm_num) Wn) hh)
  · linarith
theorem S_mono (n : ℕ) : MonotoneOn (S n) (Set.Ici 0) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) (fun x _ => (Sd n x).continuousAt.continuousWithinAt) (fun x _ => (Sd n x).hasDerivWithinAt)
  intro x hx;exact mul_nonneg (interior_subset hx : x∈Set.Ici 0) (Jpos n 1 x).le
theorem phase_inc (n : ℕ) : StrictMono (phase n) :=
  strictMono_of_hasDerivAt_pos (phase_d n) (fun x => div_pos (W0pos n) (Spos n x))
def weight (n : ℕ) (α β x : ℝ) := (S n x)^α*Real.exp (β*x^2)
open Polynomial
def P0 (d : ℕ) : ℝ[X] := (hermite d).map (Int.castRingHom ℝ)
theorem P_rec (d : ℕ) : P0 (d+1)=X*P0 d-derivative (P0 d) := by
  simp [P0,hermite_succ,Polynomial.map_mul,Polynomial.map_sub,derivative_map]
theorem P_der (d : ℕ) : derivative (P0 (d+1)) = ((d:ℝ[X])+1)*P0 d := by
  induction d with
  | zero => simp [P0,hermite_zero]
  | succ d ih =>
    rw [P_rec (d+1),derivative_sub,derivative_mul,derivative_X,one_mul,ih]
    simp only [derivative_mul,derivative_add,derivative_natCast,derivative_one,add_zero,zero_mul,zero_add]
    rw [P_rec d];push_cast;ring
theorem P_equation (d : ℕ) (x : ℝ) :
    (derivative (derivative (P0 d))).eval x = x*(derivative (P0 d)).eval x-(d:ℝ)*(P0 d).eval x := by
  have h := P_der d
  rw [P_rec d,derivative_sub,derivative_mul,derivative_X,one_mul] at h
  have he := congrArg (fun p : ℝ[X] => p.eval x) h
  simp only [eval_sub,eval_add,eval_mul,eval_X,eval_natCast,eval_one] at he
  linarith
def hermU (d : ℕ) (x : ℝ) := Real.exp (-x^2/4)*(P0 d).eval x
def hermV (d : ℕ) (x : ℝ) := Real.exp (-x^2/4)*((derivative (P0 d)).eval x-(x/2)*(P0 d).eval x)
theorem gauss_d (x : ℝ) : HasDerivAt (fun x : ℝ => Real.exp (-x^2/4)) ((-x/2)*Real.exp (-x^2/4)) x := by
  apply ((((hasDerivAt_pow 2 x).neg).div_const 4).exp).congr_deriv;norm_num;ring
theorem hermUd (d : ℕ) (x : ℝ) : HasDerivAt (hermU d) (hermV d x) x := by
  apply ((gauss_d x).mul (Polynomial.hasDerivAt (P0 d) x)).congr_deriv;dsimp [hermV];ring
theorem hermVd (n : ℕ) (x : ℝ) : HasDerivAt (hermV (n+1)) (-(q n x)*hermU (n+1) x) x := by
  have d0 := Polynomial.hasDerivAt (P0 (n+1)) x
  have d1 := Polynomial.hasDerivAt (derivative (P0 (n+1))) x
  have d := (gauss_d x).mul (d1.sub (((hasDerivAt_id x).div_const 2).mul d0))
  apply d.congr_deriv;rw [P_equation]
  simp only [q,hermU,Pi.sub_apply,Pi.mul_apply,id_eq,Nat.cast_succ];ring
theorem hermVzero (k : ℕ) : hermV (2*k) 0=0 := by
  have h : Odd (2*k+1) := ⟨k,by omega⟩
  have h1 := Polynomial.coeff_hermite_of_odd_add h
  have eq : (derivative (P0 (2*k))).eval 0=0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_derivative,P0,Polynomial.coeff_map];simp [h1]
  simp [hermV,eq]
theorem hermite_phase (k : ℕ) (hk : 0<k) (x : ℝ) :
    Real.exp (-x^2/4)*(P0 (2*k)).eval x =
      (P0 (2*k)).eval 0 / amp (2*k-1) 0 * amp (2*k-1) x * Real.cos (phase (2*k-1) x) := by
  have he : 2*k-1+1=2*k := by omega
  have hv (t : ℝ) := hermVd (2*k-1) t
  simp only [he] at hv
  simpa [hermU] using oscillator (2*k-1) (hermU (2*k)) (hermV (2*k)) (hermUd (2*k)) hv (hermVzero k) x
end Wick
end
end

section
open Set Filter Topology Real Polynomial Finset
noncomputable section
namespace Wick
theorem rolle_tail_count (s t : Finset ℝ) (f g : ℝ → ℝ)
    (sf : ∀ a∈s,f a=0) (tg : ∀ b,g b = 0 → b∈t)
    (d : ∀ x,HasDerivAt f (g x) x) (lo : Tendsto f atBot (𝓝 0))
    (hi : Tendsto f atTop (𝓝 0)) : s.card+1 ≤ t.card := by
  classical
  let b := π/2
  let u := s.image arctan
  let S := insert (-b) (insert b u)
  have bp : 0<b := Real.pi_div_two_pos
  have bound {a : ℝ} (ha : a∈S) : -b≤a ∧ a≤b := by
    rcases Finset.mem_insert.mp ha with rfl|hc
    · exact ⟨le_rfl,by linarith⟩
    rcases Finset.mem_insert.mp hc with rfl|hu
    · exact ⟨by linarith,le_rfl⟩
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hu
    exact ⟨(neg_pi_div_two_lt_arctan _).le,(arctan_lt_pi_div_two _).le⟩
  have inter {a : ℝ} (h : a∈u) : -b<a ∧ a<b := by
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨neg_pi_div_two_lt_arctan _,arctan_lt_pi_div_two _⟩
  have lim {a : ℝ} (h : a∈u) : ContinuousAt (f ∘ Real.tan) a ∧ (f ∘ Real.tan) a=0 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    constructor
    · apply (d _).continuousAt.comp
      exact (Real.hasDerivAt_tan (Real.cos_pos_of_mem_Ioo ⟨neg_pi_div_two_lt_arctan _,arctan_lt_pi_div_two _⟩).ne').continuousAt
    · simpa [Function.comp_def] using sf x hx
  have N : S.card ≤ (t.image arctan).card+1 := by
    apply Finset.card_le_of_interleaved
    intro a ha c hc ac _
    have hbnd := bound ha
    have cbnd := bound hc
    have la : Tendsto (f ∘ Real.tan) (𝓝[>] a) (𝓝 0) := by
      rcases Finset.mem_insert.mp ha with rfl|h'
      · exact lo.comp Real.tendsto_tan_neg_pi_div_two
      rcases Finset.mem_insert.mp h' with rfl|au
      · linarith
      · rw [← (lim au).2];exact (lim au).1.continuousWithinAt
    have lc : Tendsto (f ∘ Real.tan) (𝓝[<] c) (𝓝 0) := by
      rcases Finset.mem_insert.mp hc with rfl|h'
      · linarith
      rcases Finset.mem_insert.mp h' with rfl|au
      · exact hi.comp Real.tendsto_tan_pi_div_two
      · rw [← (lim au).2];exact (lim au).1.continuousWithinAt
    have dd (x : ℝ) (hx:x∈Ioo a c) : HasDerivAt (f ∘ Real.tan) (g (Real.tan x)*(1/(Real.cos x)^2)) x := by
      exact (d _).comp _ (Real.hasDerivAt_tan (Real.cos_pos_of_mem_Ioo ⟨hbnd.1.trans_lt hx.1,hx.2.trans_le cbnd.2⟩).ne')
    obtain ⟨y,hay,hy⟩ := exists_hasDerivAt_eq_zero' ac la lc dd
    have yb : y∈Ioo (-b) b := ⟨hbnd.1.trans_lt hay.1,hay.2.trans_le cbnd.2⟩
    have cg := (Real.cos_pos_of_mem_Ioo yb).ne'
    have h0 := (mul_eq_zero.mp hy).resolve_right (one_div_ne_zero (pow_ne_zero 2 cg))
    exact ⟨y,Finset.mem_image.mpr ⟨_,tg _ h0,Real.arctan_tan yb.1 yb.2⟩,hay⟩
  have ub : b∉u := fun h => (lt_irrefl b) (inter h).2
  have ua : -b∉insert b u := by
    intro h;rcases Finset.mem_insert.mp h with e|e
    · linarith
    · exact (lt_irrefl (-b)) (inter e).1
  simp only [S,Finset.card_insert_of_notMem ua,Finset.card_insert_of_notMem ub,u,Finset.card_image_of_injective _ Real.arctan_injective] at N
  omega
theorem Gauss_poly_top (p : ℝ[X]) : Tendsto (fun x : ℝ => p.eval x * Real.exp (-(1/2:ℝ)*x^2)) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [eval_add,add_mul,add_zero] using hp.add hq
  | monomial n a =>
    have E : Tendsto (fun x : ℝ => Real.exp (-(1/2:ℝ)*x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1/2:ℝ)<0))
    have g := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (b:=1/2) (by norm_num) (n:ℝ)).tendsto_zero_of_tendsto E
    simpa [eval_monomial,Real.rpow_natCast,mul_assoc] using g.const_mul a
theorem Gauss_poly_bot (p : ℝ[X]) : Tendsto (fun x : ℝ => p.eval x * Real.exp (-(1/2:ℝ)*x^2)) atBot (𝓝 0) := by
  simpa [Function.comp_def,eval_comp,eval_neg] using (Gauss_poly_top (p.comp (-X))).comp tendsto_neg_atBot_atTop
def gaussianPoly (n : ℕ) (x : ℝ) := (P0 n).eval x * Real.exp (-(1/2:ℝ)*x^2)
theorem gaussianPoly_d (n : ℕ) (x : ℝ) : HasDerivAt (gaussianPoly n) (-gaussianPoly (n+1) x) x := by
  have e := ((hasDerivAt_pow 2 x).const_mul (-(1/2:ℝ))).exp
  apply ((Polynomial.hasDerivAt (P0 n) x).mul e).congr_deriv
  simp only [gaussianPoly,P_rec,eval_sub,eval_mul,eval_X,Nat.cast_ofNat,Nat.reduceSub];ring
theorem Pmonic (n : ℕ) : (P0 n).Monic := (hermite_monic n).map _
theorem Pdegree (n : ℕ) : (P0 n).natDegree=n := by
  rw [P0,(hermite_monic n).natDegree_map,natDegree_hermite]
theorem hermite_roots_count (n : ℕ) : (P0 n).roots.toFinset.card=n := by
  classical
  apply le_antisymm
  · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq (Pdegree n))
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have t := rolle_tail_count (P0 n).roots.toFinset (P0 (n+1)).roots.toFinset (gaussianPoly n) (fun t => -gaussianPoly (n+1) t)
      (fun a ha => by rw [gaussianPoly,(Polynomial.mem_roots (Pmonic n).ne_zero).mp (Multiset.mem_toFinset.mp ha),zero_mul])
      (fun b hb => by
        rw [Multiset.mem_toFinset,Polynomial.mem_roots (Pmonic _).ne_zero]
        exact (mul_eq_zero.mp (neg_eq_zero.mp hb)).resolve_right (Real.exp_ne_zero _))
      (gaussianPoly_d n) (Gauss_poly_bot _) (Gauss_poly_top _)
    omega
theorem hermite_prod_roots (n : ℕ) : P0 n = ∏ x ∈ (P0 n).roots.toFinset,(X-C x) := by
  classical
  have hs := hermite_roots_count n
  have hc : (P0 n).roots.card = (P0 n).natDegree := by
    have h := Multiset.toFinset_card_le (P0 n).roots
    have H := Polynomial.card_roots' (P0 n)
    rw [Pdegree,hs] at *;omega
  have nd : (P0 n).roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp (hs.trans ((Pdegree n).symm.trans hc.symm))
  have h := (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Pmonic n) hc).symm
  simpa only [Finset.prod_eq_multiset_prod,Multiset.toFinset_val,Multiset.dedup_eq_self.mpr nd] using h
theorem parity (n : ℕ) (x : ℝ) : (P0 n).eval (-x)=(-1:ℝ)^n*(P0 n).eval x := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [P0]
    | 1 => simp [P0]
    | n+2 =>
      rw [P_rec (n+1),P_der n]
      simp only [eval_sub,eval_mul,eval_X,eval_add,eval_natCast,eval_one]
      rw [ih (n+1) (by omega),ih n (by omega)];ring
theorem hermite_even (k : ℕ) (x : ℝ) : (P0 (2*k)).eval (-x)=(P0 (2*k)).eval x := by
  rw [parity,pow_mul];norm_num
theorem hermite_nonzero_zero (k : ℕ) : (P0 (2*k)).eval 0 ≠ 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero,P0,Polynomial.coeff_map]
  have e := Polynomial.coeff_hermite_explicit k 0
  simp only [add_zero,Nat.choose_zero_right,Nat.cast_one,mul_one] at e
  rw [e];simp only [map_mul, map_pow,map_neg,map_one,map_natCast]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne')
def pr (k : ℕ) := (P0 (2*k)).roots.toFinset.filter (fun x => 0<x)
theorem pr_mem (k : ℕ) (x : ℝ) : x∈pr k ↔ x∈(P0 (2*k)).roots.toFinset ∧ 0<x := Finset.mem_filter
theorem pr_disjoint (k : ℕ) : Disjoint (pr k) ((pr k).image Neg.neg) := by
  rw [Finset.disjoint_left];intro x hx hy
  obtain ⟨y,hp,e⟩ := Finset.mem_image.mp hy
  have a := (pr_mem k x).mp hx; have b := (pr_mem k y).mp hp
  linarith only [a.2,b.2,e]
theorem pr_union (k : ℕ) : (P0 (2*k)).roots.toFinset=pr k ∪ (pr k).image Neg.neg := by
  ext x
  have negroot (z : ℝ) : -z∈(P0 (2*k)).roots.toFinset ↔ z∈(P0 (2*k)).roots.toFinset := by
    simp only [Multiset.mem_toFinset,Polynomial.mem_roots (Pmonic _).ne_zero,Polynomial.IsRoot,hermite_even]
  constructor
  · intro hx
    rcases lt_trichotomy x 0 with h|rfl|h
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨-x,(pr_mem k _).mpr ⟨(negroot x).mpr hx,neg_pos.mpr h⟩,neg_neg x⟩)
    · exact False.elim (hermite_nonzero_zero k ((Polynomial.mem_roots (Pmonic _).ne_zero).mp (Multiset.mem_toFinset.mp hx)))
    · exact Finset.mem_union_left _ ((pr_mem k _).mpr ⟨hx,h⟩)
  · intro hx
    rcases Finset.mem_union.mp hx with h|h
    · exact ((pr_mem k x).mp h).1
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      exact (negroot _).mpr ((pr_mem k _).mp hy).1
theorem pr_card (k : ℕ) : (pr k).card=k := by
  have h := hermite_roots_count (2*k)
  rw [pr_union,Finset.card_union_of_disjoint (pr_disjoint k),Finset.card_image_of_injective _ neg_injective] at h
  omega
def posroot (k : ℕ) : Fin k ↪o ℝ := (pr k).orderEmbOfFin (pr_card k)
theorem posroot_pos {k : ℕ} (i : Fin k) : 0<posroot k i := ((pr_mem k _).mp ((pr k).orderEmbOfFin_mem _ i)).2
def gammaRoot (k : ℕ) (i : Fin k) := (posroot k i)^2/2
theorem gammaRoot_pos {k : ℕ} (i : Fin k) : 0<gammaRoot k i := by dsimp [gammaRoot];have := posroot_pos i;positivity
theorem gammaRoot_inc (k : ℕ) : StrictMono (gammaRoot k) := by
  intro i j ij
  have h := (posroot k).strictMono ij
  have p := posroot_pos i;have q := posroot_pos j
  dsimp [gammaRoot];nlinarith only [mul_pos (sub_pos.mpr h) (add_pos p q)]
theorem pairprod (k : ℕ) (x : ℝ) : (P0 (2*k)).eval x = ∏ z∈pr k,(x^2-z^2) := by
  classical
  calc (P0 (2*k)).eval x = ∏ z∈(P0 (2*k)).roots.toFinset,(x-z) := by
         conv_lhs => rw [hermite_prod_roots]
         simp [Polynomial.eval_prod]
       _ = _ := by
         rw [pr_union,Finset.prod_union (pr_disjoint k),Finset.prod_image (fun a _ b _ h => neg_injective h),← Finset.prod_mul_distrib]
         apply Finset.prod_congr rfl;intro z _;ring
theorem gammaProd (k : ℕ) (x : ℝ) :
    (P0 (2*k)).eval x / 2^k = ∏ i:Fin k,(x^2/2-gammaRoot k i) := by
  classical
  let rew := (pr k).orderIsoOfFin (pr_card k)
  rw [pairprod,← Finset.prod_coe_sort (pr k) (fun z => x^2-z^2),← Equiv.prod_comp (rew.toEquiv) (fun z : pr k => x^2-(z:ℝ)^2)]
  change (∏ i:Fin k,(x^2-(posroot k i)^2))/2^k = _
  rw [show (2:ℝ)^k=∏ _:Fin k,(2:ℝ) by simp,← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl;intro i _;dsimp [gammaRoot];ring
end Wick
end
end

section
open Real Polynomial Set Filter Topology
noncomputable section
namespace Wick
def beforeLast (m : ℕ) := posroot (m+2) ⟨m,by omega⟩
def lastRoot (m : ℕ) := posroot (m+2) (Fin.last (m+1))
theorem boundPair (m : ℕ) : 0 < beforeLast m ∧ beforeLast m < lastRoot m := by
  constructor
  · exact posroot_pos _
  · exact (posroot _).strictMono (show (⟨m,by omega⟩:Fin (m+2))<Fin.last (m+1) from Nat.lt_succ_self _)
end Wick
end
end

section
open Complex Real Set Finset Filter Topology
noncomputable section
namespace Wick
variable {ι : Type*} [Fintype ι] [Nonempty ι]
def cis (α : ℝ) := Complex.exp ((α:ℂ)*I)
theorem cis_add (x y : ℝ) : cis (x+y)=cis x*cis y := by simp [cis,add_mul,Complex.exp_add]
theorem cis_re (x : ℝ) : (cis x).re=Real.cos x := by simp [cis,Complex.exp_re]
theorem cis_norm (x : ℝ) : ‖cis x‖=1 := by simp [cis,Complex.norm_exp]
def ampP (r : ι → ℝ) (x : ℝ) := (∏ i, |x-r i|)^(((Fintype.card ι):ℝ)⁻¹)
def above (r : ι → ℝ) (x : ℝ) := (Finset.univ.filter (fun i => x<r i)).card
def shellPhase (r : ι → ℝ) (x : ℝ) := (above r x:ℝ)*π/(Fintype.card ι)
theorem factor_cis (v p : ℝ) : (v:ℂ)^(p:ℂ)=(|v|^p:ℝ)*cis ((if v<0 then π else 0)*p) := by
  rw [Complex.cpow_ofReal,Complex.norm_real,Real.norm_eq_abs]
  by_cases h : v<0
  · rw [if_pos h,Complex.arg_ofReal_of_neg h];simp [cis,Complex.exp_mul_I]
  · rw [if_neg h,Complex.arg_ofReal_of_nonneg (le_of_not_gt h)];simp [cis]
theorem windB_real (r : ι → ℝ) (x : ℝ) : windB r (x:ℂ)=(ampP r x:ℂ)*cis (shellPhase r x) := by
  classical
  let p:ℝ:=((Fintype.card ι):ℝ)⁻¹
  have h (i : ι) : ((x:ℂ)-(r i:ℂ))^(p:ℂ) = (|x-r i|^p:ℝ)*cis ((if x<r i then π else 0)*p) := by
    simpa [sub_neg] using factor_cis (x-r i) p
  change (∏ i, ((x:ℂ)-(r i:ℂ))^(p:ℂ))=_
  simp_rw [h];rw [Finset.prod_mul_distrib]
  congr 1
  · unfold ampP;rw [← Real.finsetProd_rpow Finset.univ (fun i => |x-r i|) (fun i _ => abs_nonneg _)];push_cast;rfl
  · have sumangle : (∑ i, (if x<r i then π else 0)*p)=shellPhase r x := by
      rw [←Finset.sum_mul,← Finset.sum_filter];simp [shellPhase,above,p,div_eq_mul_inv]
    rw [←sumangle,cis,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
    rfl
theorem windB_real_pow (r : ι → ℝ) (x : ℝ) : windB r (x:ℂ)^(Fintype.card ι)=P r (x:ℂ) := by
  rw [windB,←Finset.prod_pow,P];apply Finset.prod_congr rfl;intro i _
  rw [← Complex.cpow_mul_nat];simp [Fintype.card_ne_zero]
theorem ampP_cont (r : ι → ℝ) : Continuous (ampP r) := by
  apply Continuous.rpow_const (by fun_prop)
  intro x;right;positivity
end Wick
end
end

section
open Real Complex MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wick
def hsq (x : ℝ) := x^2/2
def pdf (x : ℝ) := (Real.sqrt (2*π))⁻¹*Real.exp (-x^2/2)
def gammaPDF (h : ℝ) := Real.exp (-h)/Real.sqrt (π*h)
theorem hsq_deriv (x : ℝ) : HasDerivAt hsq x x := by
  apply ((hasDerivAt_pow 2 x).div_const 2).congr_deriv;norm_num
theorem hsq_image : hsq '' Set.Ioi 0=Set.Ioi 0 := by
  ext h;constructor
  · rintro ⟨x,hx,rfl⟩;change 0<x at hx;change 0<x^2/2;positivity
  · intro hh;change 0<h at hh;refine ⟨Real.sqrt (2*h),Real.sqrt_pos.mpr (mul_pos two_pos hh),?_⟩
    dsimp [hsq];rw [Real.sq_sqrt (mul_nonneg two_pos.le (le_of_lt hh))];ring
theorem hsq_inj : Set.InjOn hsq (Set.Ioi 0) := by
  intro x hx y hy e;dsimp [hsq] at e
  change 0<x at hx;change 0<y at hy
  exact (sq_eq_sq₀ hx.le hy.le).mp (by linarith)
theorem density_jacobian {x : ℝ} (xp : 0<x) : x*gammaPDF (hsq x)=2*pdf x := by
  dsimp [gammaPDF,hsq,pdf]
  have s : Real.sqrt (π*(x^2/2))=x*Real.sqrt (2*π)/2 := by
    have := Real.sq_sqrt (mul_nonneg Real.pi_pos.le (div_nonneg (sq_nonneg x) two_pos.le))
    have r := Real.sq_sqrt (mul_nonneg two_pos.le Real.pi_pos.le)
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    nlinarith only [this,congrArg (fun u : ℝ => x^2*u/4) r]
  rw [s];field_simp [xp.ne',(Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)).ne']
theorem square_law {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (hi : Integrable (fun x => pdf x • f (hsq x))) :
    (∫ x, f (hsq x) ∂(gaussianReal 0 1)) = ∫ h : ℝ in Set.Ioi 0,gammaPDF h • f h := by
  have p (x : ℝ) : gaussianPDFReal 0 1 x = pdf x := by simp [pdf,gaussianPDFReal,div_eq_mul_inv]
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal)≠0)];simp_rw [p]
  let g := fun x => pdf x • f (hsq x)
  have ev (x : ℝ) : g (-x)=g x := by simp [g,pdf,hsq]
  have left : (∫ x : ℝ in Set.Iic 0,g x) = ∫ x : ℝ in Set.Ioi 0,g x := by
    have h := integral_comp_neg_Ioi (0:ℝ) g
    simp only [neg_zero,ev] at h;exact h.symm
  have jac := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x _ => (hsq_deriv x).hasDerivWithinAt) hsq_inj (fun h => gammaPDF h • f h)
  rw [hsq_image] at jac
  change (∫ x : ℝ,g x)=_
  rw [← integral_add_compl measurableSet_Ioi hi,compl_Ioi,left,jac]
  rw [← two_smul ℝ,← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioi;intro t ht
  dsimp [g];rw [abs_of_pos ht,smul_smul,smul_smul,density_jacobian ht]
def gammaP (k : ℕ) (h : ℝ) := ∏ i : Fin k, (h - gammaRoot k i)
end Wick
end
end

section
open Complex Real Set Finset Filter Topology
noncomputable section
namespace Wick
def gLeft (m : ℕ) := (beforeLast m)^2/2
def gRight (m : ℕ) := (lastRoot m)^2/2
theorem gLeft_pos (m : ℕ) : 0<gLeft m := by dsimp [gLeft];have h:=(boundPair m).1;positivity
theorem gRight_pos (m : ℕ) : 0<gRight m := by dsimp [gRight];have h:=(boundPair m).1.trans (boundPair m).2;positivity
theorem gmax (m : ℕ) (i : Fin (m+2)) : gammaRoot (m+2) i ≤ gRight m := (gammaRoot_inc _).monotone (Fin.le_last i)
theorem gcount (m : ℕ) {h : ℝ} (mem : h∈Set.Ioo (gLeft m) (gRight m)) :
    above (gammaRoot (m+2)) h=1 := by
  classical
  have q : Finset.univ.filter (fun i : Fin (m+2) => h<gammaRoot (m+2) i)={Fin.last (m+1)} := by
    ext i;simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · intro hh;by_contra ne
      have l : (i:ℕ)≤ m := by by_contra! n;exact ne (Fin.ext (by change i.val=m+1;omega))
      have q := (gammaRoot_inc (m+2)).monotone (show i≤(⟨m,by omega⟩:Fin (m+2)) from l)
      change gammaRoot (m+2) i≤gLeft m at q
      linarith only [hh,q,mem.1]
    · rintro rfl;exact mem.2
  unfold above;rw [q];simp
def modeAngle {k : ℕ} (j : Fin k) := π*(2*(j.val:ℝ)+1)/(k:ℝ)
def mode (r : Fin k → ℝ) (α L h : ℝ) := Complex.exp (cis α*(L:ℂ)*windB r (h:ℂ))
theorem mode_eval {k : ℕ} [NeZero k] (r : Fin k → ℝ) (α L h : ℝ) :
    mode r α L h=Complex.exp ((L*ampP r h:ℝ)*cis (α+(above r h:ℝ)*π/k)) := by
  rw [mode,windB_real,cis_add];simp [shellPhase,Complex.ofReal_mul];ring_nf
theorem mode_norm {k : ℕ} [NeZero k] (r : Fin k → ℝ) (α L h : ℝ) :
    ‖mode r α L h‖=Real.exp (L*ampP r h*Real.cos (α+(above r h:ℝ)*π/k)) := by
  rw [mode_eval,Complex.norm_exp,Complex.re_ofReal_mul,cis_re]
end Wick
end
end

section
open Complex Real Set Finset Filter Topology
noncomputable section
namespace Wick
theorem arm_lower {k : ℕ} [NeZero k] (j : Fin k) : π/(k:ℝ)≤ modeAngle j := by
  dsimp [modeAngle];gcongr;exact (le_mul_iff_one_le_right Real.pi_pos).mpr (by linarith only [Nat.cast_nonneg (α:=ℝ) j.val])
theorem arm_rev {k : ℕ} [NeZero k] (j : Fin k) : modeAngle j.rev=2*π-modeAngle j := by
  have a : j.rev.val+j.val+1=k := by rw [Fin.val_rev];omega
  have e : (j.rev.val:ℝ)+(j.val:ℝ)+1=k := by exact_mod_cast a
  unfold modeAngle
  rw [show 2*(j.rev.val:ℝ)+1=2*k-(2*(j.val:ℝ)+1) by linarith only [e]]
  field_simp [(Nat.cast_ne_zero.mpr (NeZero.ne k): (k:ℝ)≠0)] <;> ring
def positiveArm {k : ℕ} (j : Fin k) : Fin k := if modeAngle j≤π then j else j.rev
theorem positive_le {k : ℕ} [NeZero k] (j : Fin k) : modeAngle (positiveArm j)≤π := by
  unfold positiveArm;split_ifs with h
  · exact h
  · rw [arm_rev];linarith
theorem amp_nonneg {k : ℕ} (r : Fin k → ℝ) (x : ℝ) : 0≤ampP r x := by unfold ampP;positivity
end Wick
end
end

section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
theorem gamma_nonneg (x : ℝ) : 0≤gammaPDF x := by unfold gammaPDF;positivity
theorem gamma_cont : ContinuousOn gammaPDF (Set.Ioi 0) := by
  intro x hx
  refine (continuous_neg.rexp.continuousAt.div (Real.continuous_sqrt.continuousAt.comp (continuous_const.mul continuous_id).continuousAt) ?_).continuousWithinAt
  exact (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hx)).ne'
theorem gamma_int : IntegrableOn gammaPDF (Set.Ioi (0:ℝ)) := by
  have b:=integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=-(1/2:ℝ)) (b:=1) (by norm_num) one_pos one_pos
  apply IntegrableOn.congr_fun (b.const_mul ((Real.sqrt π)⁻¹)) _ measurableSet_Ioi
  intro x hx;change 0<x at hx;unfold gammaPDF;dsimp only
  rw [Real.rpow_neg hx.le,← Real.sqrt_eq_rpow,Real.rpow_one,neg_one_mul,Real.sqrt_mul Real.pi_pos.le];ring
theorem rho_real {x : ℝ} (xp : 0<x) :
    rho (x:ℂ) = ((π*gammaPDF x:ℝ):ℂ) := by
  have q : 0≤π/x := div_nonneg Real.pi_pos.le xp.le
  rw [rho,←Complex.ofReal_neg,←Complex.ofReal_exp,←Complex.ofReal_div,←Complex.ofReal_cpow q,←Real.sqrt_eq_rpow,←Complex.ofReal_mul]
  congr 1;unfold gammaPDF;rw [Real.sqrt_div Real.pi_pos.le,Real.sqrt_mul Real.pi_pos.le]
  field_simp [(Real.sqrt_pos.mpr xp).ne',(Real.sqrt_pos.mpr Real.pi_pos).ne']
  nlinarith only [Real.sq_sqrt Real.pi_pos.le]
def mass (s : Set ℝ) := ∫ x:ℝ in s,gammaPDF x
def massMode {k : ℕ} (r : Fin k→ℝ) (α : ℝ) (s : Set ℝ) (z : ℂ) :=
  ∫ x:ℝ in s,(gammaPDF x:ℂ)*Complex.exp (z*(cis α*windB r (x:ℂ)))
theorem massMode_diff {k : ℕ} [NeZero k] (r : Fin k→ℝ) (α : ℝ) {s : Set ℝ} (hs : MeasurableSet s) {R : ℝ}
    (inc : s⊆Set.Ioc 0 R) : Differentiable ℂ (massMode r α s) := by
  let w:=fun x:ℝ => cis α*windB r (x:ℂ)
  let M:=R+∑ i, |r i|
  have cw : ContinuousOn w s := continuousOn_const.mul ((windB_cont r).comp Complex.continuous_ofReal.continuousOn (fun (x:ℝ) _ => (show 0≤(x:ℂ).im by simp)))
  have cb (x : ℝ) (hx : x∈s) : ‖w x‖≤M := by
    have q:=inc hx
    dsimp [w];rw [norm_mul,cis_norm,one_mul]
    exact (windB_le r _).trans (by simpa [M,Complex.norm_real,Real.norm_eq_abs,abs_of_pos q.1] using add_le_add_left q.2 (∑ i,|r i|))
  have gc := gamma_cont.mono (fun _ h => (inc h).1)
  have gi := gamma_int.mono_set (fun _ h => (inc h).1)
  intro z
  let F:=fun (b:ℂ) (x:ℝ) => (gammaPDF x:ℂ)*Complex.exp (b*w x)
  let D:=fun (b:ℂ) (x:ℝ) => w x*F b x
  let T:=max M 0
  let B:=Real.exp ((‖z‖+1)*T)
  have tp : 0≤T := le_max_right _ _
  have wp (x:ℝ) (hx:x∈s) := (cb x hx).trans (le_max_left M 0)
  have cf(b:ℂ) : ContinuousOn (F b) s :=
    (Complex.continuous_ofReal.continuousOn.comp gc (Set.mapsTo_univ _ _)).mul (continuousOn_const.mul cw).cexp
  have bd (b:ℂ) (hb : ‖b‖≤‖z‖+1) (x:ℝ) (hx:x∈s) : ‖F b x‖≤gammaPDF x*B := by
    dsimp [F,B];rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (gamma_nonneg _),Complex.norm_exp]
    apply mul_le_mul_of_nonneg_left _ (gamma_nonneg _)
    apply Real.exp_le_exp.mpr
    exact (Complex.re_le_norm _).trans (by rw [norm_mul];exact mul_le_mul hb (wp x hx) (norm_nonneg _) (by positivity))
  have fi : IntegrableOn (F z) s := by
    refine (gi.mul_const B).mono' ((cf z).aestronglyMeasurable hs) ?_
    filter_upwards [ae_restrict_mem hs] with x hx;exact bd z (by linarith) x hx
  have n : {b:ℂ|‖b‖<‖z‖+1}∈𝓝 z := IsOpen.mem_nhds (isOpen_lt continuous_norm continuous_const) (by simp)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=D) (bound:=fun x => T*(gammaPDF x*B)) n
    (Eventually.of_forall (fun b => (cf b).aestronglyMeasurable hs)) fi ((cw.mul (cf z)).aestronglyMeasurable hs) _
    ((gi.mul_const B).const_mul T) (ae_of_all _ (fun x b _ => ?_))).2.differentiableAt
  · filter_upwards [ae_restrict_mem hs] with x hx
    intro b hb;rw [show D b x=w x*F b x from rfl,norm_mul]
    exact mul_le_mul (wp x hx) (bd b (le_of_lt hb) x hx) (norm_nonneg _) tp
  · have d:=(((hasDerivAt_id b).mul_const (w x)).cexp).const_mul (gammaPDF x:ℂ)
    simpa [F,D,mul_comm,mul_left_comm,mul_assoc] using d
end Wick
end
end

/-! ### WickUpstream.Continuation -/
section
namespace OMA.P_mo_507347_R1_H1
open MeasureTheory ProbabilityTheory Complex Filter Topology Set
open scoped BigOperators NNReal Real
lemma aeval_int_poly_continuous (p : Polynomial ℤ) :
    Continuous (fun x : ℝ => (Polynomial.aeval x p : ℝ)) := by
  have h : (fun x : ℝ => (Polynomial.aeval x p : ℝ)) =
      fun x => (Polynomial.map (Int.castRingHom ℝ) p).eval x := by
    funext x; simp [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  rw [h]
  exact (Polynomial.map (Int.castRingHom ℝ) p).continuous
lemma integrable_gaussianReal_iff_mul_pdf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    Integrable f (gaussianReal 0 1) ↔
      Integrable (fun y : ℝ => gaussianPDFReal 0 1 y • f y) volume := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  have hmeas : Measurable (gaussianPDF 0 1) := measurable_gaussianPDF 0 1
  have htop : ∀ᵐ x ∂volume, gaussianPDF 0 1 x < ⊤ := ae_of_all _ (fun _ => gaussianPDF_lt_top)
  rw [integrable_withDensity_iff_integrable_smul' hmeas htop]
  simp only [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 _)]
theorem dGaussPoly(p:Polynomial ℤ):
 Integrable (fun x:ℝ=>(Polynomial.aeval x p:ℝ)) (gaussianReal 0 1):=by
 induction p using Polynomial.induction_on' with
 | add p q ip iq =>
   apply (ip.add iq).congr;filter_upwards with x;exact (map_add (Polynomial.aeval x) p q).symm
 | monomial n a =>
   have idp:MemLp (id:ℝ→ℝ) n (gaussianReal 0 1):=memLp_id_gaussianReal' _ (by simp)
   have ii:Integrable (fun x:ℝ=>x^n) (gaussianReal 0 1):=by
     apply idp.integrable_norm_pow'.mono' ((continuous_id.pow n).aestronglyMeasurable)
     exact ae_of_all _ (fun x=>by simp [norm_pow])
   simp only [Polynomial.aeval_monomial];exact ii.const_mul _
lemma integrable_H_abs_pow(k m:ℕ):
 Integrable (fun x:ℝ=>|OMA.S_mo_507347.H (2*k) x|^m) (gaussianReal 0 1):=by
 have i:=((dGaussPoly ((Polynomial.hermite (2*k))^m)).abs).div_const (Real.sqrt ((2*k).factorial:ℝ)^m)
 simpa only [OMA.S_mo_507347.H,abs_div,abs_of_nonneg (Real.sqrt_nonneg _),div_pow,map_pow,abs_pow] using i
noncomputable def E_k (k : ℕ) (z : ℂ) : ℂ :=
  ∑' m : ℕ, z ^ m / ((k * m).factorial : ℂ)
noncomputable def alpha (k : ℕ) (j : Fin k) : ℂ :=
  Complex.exp (Complex.I * ((Real.pi * (2 * (j.val : ℝ) + 1) / (k : ℝ) : ℝ) : ℂ))
lemma E_k_neg_pow {k : ℕ} (hk : 1 ≤ k) (w : ℂ) :
    E_k k (-(w ^ k)) = ((k : ℂ)⁻¹) * ∑ j : Fin k, Complex.exp (alpha k j * w) := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : ∀ j : Fin k, Complex.exp (alpha k j * w) =
      ∑' r : ℕ, (alpha k j * w) ^ r / (r.factorial : ℂ) := by
    intro j
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  simp_rw [hexp]
  have hsum : ∀ j ∈ (Finset.univ : Finset (Fin k)),
      Summable (fun r : ℕ => (alpha k j * w) ^ r / (r.factorial : ℂ)) := fun j _ =>
    Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖alpha k j * w‖)
      (fun r => by rw [norm_div, norm_pow, Complex.norm_natCast])
  rw [← Summable.tsum_finsetSum hsum]
  rw [← tsum_mul_left]
  let α₀ : ℂ := Complex.exp (Complex.I * ((Real.pi / (k : ℝ) : ℝ) : ℂ))
  let ω : ℂ := Complex.exp (Complex.I * ((2 * Real.pi / (k : ℝ) : ℝ) : ℂ))
  have hαj : ∀ j : Fin k, alpha k j = α₀ * ω ^ j.val := by
    intro j
    dsimp [alpha, α₀, ω]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hα0k : α₀ ^ k = -1 := by
    dsimp [α₀]
    rw [← Complex.exp_nat_mul]
    have harg : (k : ℂ) * (Complex.I * ((Real.pi / (k : ℝ) : ℝ) : ℂ)) = Real.pi * Complex.I := by
      push_cast
      field_simp [hk0]
    rw [harg, Complex.exp_pi_mul_I]
  have hωk : ω ^ k = 1 := by
    dsimp [ω]
    rw [← Complex.exp_nat_mul]
    have harg : (k : ℂ) * (Complex.I * ((2 * Real.pi / (k : ℝ) : ℝ) : ℂ)) = 2 * Real.pi * Complex.I := by
      push_cast
      field_simp [hk0]
    rw [harg, Complex.exp_two_pi_mul_I]
  have hinner : ∀ r : ℕ, (k : ℂ)⁻¹ * ∑ j : Fin k, (alpha k j * w) ^ r / (r.factorial : ℂ) =
      if k ∣ r then (-1 : ℂ) ^ (r / k) * w ^ r / (r.factorial : ℂ) else 0 := by
    intro r
    have hfactor : ∑ j : Fin k, (alpha k j * w) ^ r / (r.factorial : ℂ) =
        (α₀ ^ r * w ^ r / (r.factorial : ℂ)) * ∑ j ∈ Finset.range k, (ω ^ r) ^ j := by
      calc ∑ j : Fin k, (alpha k j * w) ^ r / (r.factorial : ℂ)
          = ∑ j : Fin k, (α₀ ^ r * w ^ r / (r.factorial : ℂ)) * (ω ^ r) ^ j.val := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hαj j, mul_pow, mul_pow, ← pow_mul, mul_comm j.val r, pow_mul]
            ring
        _ = (α₀ ^ r * w ^ r / (r.factorial : ℂ)) * ∑ j : Fin k, (ω ^ r) ^ j.val := by
            rw [← Finset.mul_sum]
        _ = (α₀ ^ r * w ^ r / (r.factorial : ℂ)) * ∑ j ∈ Finset.range k, (ω ^ r) ^ j := by
            rw [Fin.sum_univ_eq_sum_range]
    rw [hfactor]
    split_ifs with hdvd
    · obtain ⟨m, rfl⟩ := hdvd
      have hωr : ω ^ (k * m) = 1 := by rw [pow_mul, hωk, one_pow]
      have hαr : α₀ ^ (k * m) = (-1 : ℂ) ^ m := by rw [pow_mul, hα0k]
      rw [hωr, hαr, Nat.mul_div_cancel_left m hk]
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      field_simp [hk0]
    · have hωne : ω ^ r ≠ 1 := by
        intro h1
        dsimp [ω] at h1
        rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
        obtain ⟨n, hn⟩ := h1
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
        have hEqC : ((r : ℂ) / (k : ℂ)) = (n : ℂ) := by
          have h2 : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
            mul_ne_zero (mul_ne_zero two_ne_zero hpi) hI
          have : ((r : ℂ) / (k : ℂ)) * (2 * Real.pi * Complex.I) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
            calc ((r : ℂ) / (k : ℂ)) * (2 * Real.pi * Complex.I)
                = (r : ℂ) * (Complex.I * ((2 * Real.pi / (k : ℝ) : ℝ) : ℂ)) := by
                  push_cast; ring
              _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
          exact mul_right_cancel₀ h2 this
        have hEqZ : (r : ℤ) = (k : ℤ) * n := by
          have hC : (r : ℂ) = (k : ℂ) * (n : ℂ) := by
            rwa [div_eq_iff hk0, mul_comm] at hEqC
          exact_mod_cast hC
        have hn0 : 0 ≤ n := by nlinarith
        lift n to ℕ using hn0
        exact hdvd ⟨n, by exact_mod_cast hEqZ⟩
      have hgeom : ∑ j ∈ Finset.range k, (ω ^ r) ^ j = 0 := by
        have hmul := geom_sum_mul (ω ^ r) k
        have hpow : (ω ^ r) ^ k = 1 := by rw [← pow_mul, mul_comm r k, pow_mul, hωk, one_pow]
        rw [hpow, sub_self] at hmul
        exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hωne)
      rw [hgeom, mul_zero, mul_zero]
  simp_rw [hinner]
  dsimp [E_k]
  symm
  refine tsum_eq_tsum_of_ne_zero_bij (fun m => k * m.1) ?_ ?_ ?_
  · intro m₁ m₂ h
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_left hk h)
  · intro r hr
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hr
    obtain ⟨hdvd, hne⟩ := hr
    obtain ⟨m, rfl⟩ := hdvd
    refine ⟨⟨m, ?_⟩, rfl⟩
    simp only [Function.mem_support, ne_eq]
    intro hzero
    apply hne
    rw [Nat.mul_div_cancel_left m hk]
    rw [show (-w ^ k) ^ m = (-1 : ℂ) ^ m * (w ^ k) ^ m by rw [← mul_pow, neg_one_mul],
      ← pow_mul] at hzero
    exact hzero
  · intro m
    rw [if_pos (dvd_mul_right k m.1), Nat.mul_div_cancel_left m.1 hk]
    rw [show (-w ^ k) ^ m.1 = (-1 : ℂ) ^ m.1 * (w ^ k) ^ m.1 by rw [← mul_pow, neg_one_mul],
      pow_mul]
noncomputable def He_C (k : ℕ) (z : ℂ) : ℂ :=
  Polynomial.aeval z (Polynomial.hermite (2 * k))
noncomputable def H_C (k : ℕ) (z : ℂ) : ℂ :=
  He_C k z / (Real.sqrt ((2 * k).factorial : ℝ) : ℂ)
lemma H_C_ofReal (k : ℕ) (x : ℝ) :
    H_C k (x : ℂ) = (OMA.S_mo_507347.H (2 * k) x : ℂ) := by
  simp only [H_C, He_C, OMA.S_mo_507347.H, Complex.ofReal_div]
  congr 1
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
  simp only [zsmul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast,
    Complex.ofReal_pow]
lemma H_C_continuous (k : ℕ) : Continuous (H_C k) := by
  have hdef : H_C k = fun z : ℂ =>
      Polynomial.aeval z (Polynomial.hermite (2 * k)) / (Real.sqrt ((2 * k).factorial : ℝ) : ℂ) := rfl
  rw [hdef]
  have h : Continuous (fun z : ℂ => Polynomial.aeval z (Polynomial.hermite (2 * k))) := by
    have heq : (fun z : ℂ => Polynomial.aeval z (Polynomial.hermite (2 * k))) =
        fun z : ℂ => ∑ j ∈ Finset.range (2 * k + 1),
          (((Polynomial.hermite (2 * k)).coeff j : ℤ) : ℂ) * z ^ j := by
      ext z
      rw [Polynomial.aeval_eq_sum_range'
        (lt_of_le_of_lt (Polynomial.natDegree_hermite (n := 2 * k)).le (Nat.lt_succ_self _))]
      congr 1; ext j
      simp [zsmul_eq_mul]
    rw [heq]
    exact continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_pow j))
  exact h.div_const _
noncomputable def R_conv (k : ℕ) : ℝ :=
  Real.sqrt ((2 * k).factorial : ℝ) / (2 : ℝ) ^ k
lemma R_conv_pos (k : ℕ) : 0 < R_conv k := by
  dsimp [R_conv]
  exact div_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))) (by positivity)
noncomputable def momentC (k m : ℕ) : ℂ :=
  ((∫ x : ℝ, (OMA.S_mo_507347.H (2 * k) x) ^ m ∂(gaussianReal 0 1) : ℝ) : ℂ)
noncomputable def A_series (k : ℕ) (z : ℂ) : ℂ :=
  ∑' m : ℕ, ((-1 : ℂ) ^ m * momentC k m / ((k * m).factorial : ℂ)) * z ^ m
end OMA.P_mo_507347_R1_H1
end

section
open Complex Real Set Finset Filter Topology MeasureTheory ProbabilityTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
def fullMode (k : ℕ) (r : Fin k→ℝ) (L x : ℝ) :=
  ((k:ℂ)⁻¹)* ∑ j:Fin k, mode r (modeAngle j) L x
theorem rc_factor (k : ℕ) (x : ℝ) : R_conv k*OMA.S_mo_507347.H (2*k) x=gammaP k (hsq x) := by
  have p : (P0 (2*k)).eval x=Polynomial.aeval x (Polynomial.hermite (2*k)) := by rw [P0,Polynomial.eval_map,Polynomial.aeval_def];rfl
  have q:=gammaProd k x
  change _=∏ i:Fin k,(x^2/2-gammaRoot k i)
  rw [←q,p,R_conv,OMA.S_mo_507347.H]
  field_simp [(Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne']
theorem root_P_real (r : Fin k→ℝ) (h:ℝ) : P r (h:ℂ) = ((∏ i,(h-r i)):ℝ) := by unfold P;push_cast;rfl
theorem E_real_filter {k : ℕ} [NeZero k] (L x : ℝ) :
    E_k k (-((R_conv k*L^k:ℝ):ℂ)*H_C k (x:ℂ))=fullMode k (gammaRoot k) L (hsq x) := by
  let r:=gammaRoot k
  let v:=windB r ((hsq x:ℝ):ℂ)
  have id : -((R_conv k*L^k:ℝ):ℂ)*H_C k (x:ℂ) = -(((L:ℂ)*v)^k) := by
    rw [H_C_ofReal,mul_pow,show v^k=P r (hsq x:ℂ) by simpa [v] using windB_real_pow r (hsq x),root_P_real,←Complex.ofReal_pow]
    norm_cast
    change -(R_conv k*L^k)*OMA.S_mo_507347.H (2*k) x= -(L^k*gammaP k (hsq x))
    rw [←rc_factor];ring
  rw [id,E_k_neg_pow (Nat.one_le_iff_ne_zero.mpr (NeZero.ne k))]
  congr 1;apply Finset.sum_congr rfl;intro i _
  have a : alpha k i=cis (modeAngle i) := by unfold alpha cis modeAngle;rw [mul_comm I]
  rw [a];unfold mode;congr 1;dsimp only [v,r];ring
theorem norm_fullMode {k : ℕ} [NeZero k] (r : Fin k→ℝ) {L x : ℝ} (lp:0≤L) (xp:0≤x) :
    ‖fullMode k r L x‖≤Real.exp (L*(x+∑ i,|r i|)) := by
  let B:=Real.exp (L*(x+∑ i,|r i|))
  have ub(i : Fin k) : ‖mode r (modeAngle i) L x‖≤B := by
    rw [mode,Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    apply (Complex.re_le_norm _).trans
    rw [norm_mul,norm_mul,cis_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg lp]
    apply mul_le_mul_of_nonneg_left _ lp
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg xp] using windB_le r (x:ℂ)
  have ss: ‖∑ i:Fin k,mode r (modeAngle i) L x‖≤k*B :=
    (norm_sum_le ..).trans (by simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _=>ub i))
  rw [fullMode,norm_mul,norm_inv,Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left ss (by positivity)).trans_eq (by rw [←mul_assoc,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne k)),one_mul])
theorem fullMode_cont {k : ℕ} [NeZero k] (r:Fin k→ℝ) (L:ℝ) : Continuous (fullMode k r L) := by
  have w : Continuous (fun x:ℝ=>windB r (x:ℂ)) :=
    continuousOn_univ.mp ((windB_cont r).comp Complex.continuous_ofReal.continuousOn (fun x _ => (show 0≤(x:ℂ).im by simp)))
  apply continuous_const.mul;apply continuous_finsetSum;intro i _
  exact (continuous_const.mul w).cexp
theorem small_full_integrable {k : ℕ} [NeZero k] (r:Fin k→ℝ) {L:ℝ} (lp:0≤L) (ls:L≤1/2) :
    Integrable (fun x:ℝ => pdf x • fullMode k r L (hsq x)) := by
  let M:=∑ i, |r i|
  let C:=(Real.sqrt (2*π))⁻¹*Real.exp (L*M)
  have cc : Continuous fun x:ℝ => pdf x • fullMode k r L (hsq x) :=
    (show Continuous pdf by unfold pdf;fun_prop).smul ((fullMode_cont r L).comp (by unfold hsq;fun_prop))
  apply ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/4)).const_mul C).mono' cc.aestronglyMeasurable
  filter_upwards with x
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by dsimp [pdf];positivity)]
  have sm:=mul_le_mul_of_nonneg_left (norm_fullMode r lp (x:=hsq x) (by dsimp [hsq];positivity)) (show 0≤pdf x by dsimp [pdf];positivity)
  apply sm.trans;dsimp [pdf,hsq,C]
  rw [mul_assoc,←Real.exp_add,mul_assoc,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity);apply Real.exp_le_exp.mpr
  dsimp [M];nlinarith only [mul_le_mul_of_nonneg_right ls (sq_nonneg x)]
end Wick
end
end

section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
theorem mode_cont {k : ℕ} [NeZero k] (r : Fin k→ℝ) (α L : ℝ) : Continuous (mode r α L) := by
  have w : Continuous (fun x:ℝ=>windB r (x:ℂ)) :=
    continuousOn_univ.mp ((windB_cont r).comp Complex.continuous_ofReal.continuousOn (fun x _ => (show 0≤(x:ℂ).im by simp)))
  exact (continuous_const.mul w).cexp
theorem gamma_mode_Ioi {k : ℕ} [NeZero k] (r : Fin k→ℝ) (α : ℝ) {L : ℝ} (lp:0≤L) (lb:L<1) :
    IntegrableOn (fun x:ℝ => (gammaPDF x:ℂ)*mode r α L x) (Set.Ioi 0) := by
  let M:=∑ i, |r i|
  let C:=Real.exp (L*M)/(Real.sqrt π)
  have cp : 0≤C := by unfold C;positivity
  have d:=integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=-(1/2:ℝ)) (b:=1-L) (by norm_num) one_pos (sub_pos.mpr lb)
  have co : ContinuousOn (fun x:ℝ => (gammaPDF x:ℂ)*mode r α L x) (Set.Ioi 0) :=
    (Complex.continuous_ofReal.comp_continuousOn gamma_cont).mul (mode_cont r α L).continuousOn
  apply (d.const_mul C).mono' (co.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change 0<x at hx
  have nbd : ‖mode r α L x‖≤Real.exp (L*(x+M)) := by
    rw [mode,Complex.norm_exp];apply Real.exp_le_exp.mpr;apply (Complex.re_le_norm _).trans
    rw [norm_mul,norm_mul,cis_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg lp]
    exact mul_le_mul_of_nonneg_left (by simpa [M,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx] using windB_le r (x:ℂ)) lp
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (gamma_nonneg _)]
  apply (mul_le_mul_of_nonneg_left nbd (gamma_nonneg x)).trans_eq
  dsimp only [gammaPDF,C];rw [Real.sqrt_mul Real.pi_pos.le,Real.rpow_neg hx.le,←Real.sqrt_eq_rpow,Real.rpow_one]
  field_simp [(Real.sqrt_pos.mpr hx).ne',(Real.sqrt_pos.mpr Real.pi_pos).ne']
  rw [←Real.exp_add,←Real.exp_add];congr 1;ring
theorem massMode_int {k : ℕ} [NeZero k] (r : Fin k→ℝ) (α L : ℝ) {s : Set ℝ} (hs : MeasurableSet s)
    {R : ℝ} (inc : s⊆Set.Ioc 0 R) :
    IntegrableOn (fun h:ℝ => (gammaPDF h:ℂ)*mode r α L h) s := by
  let B:=Real.exp (|L| *(R+∑ i, |r i|))
  have gs : s⊆Set.Ioi 0 := fun x hx => (inc hx).1
  have co := (Complex.continuous_ofReal.comp_continuousOn (gamma_cont.mono gs)).mul (mode_cont r α L).continuousOn
  apply ((gamma_int.mono_set gs).mul_const B).mono' (co.aestronglyMeasurable hs)
  filter_upwards [ae_restrict_mem hs] with h hh
  change ‖(gammaPDF h:ℂ)*mode r α L h‖≤gammaPDF h*B
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (gamma_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (gamma_nonneg _)
  rw [mode,Complex.norm_exp]
  apply Real.exp_le_exp.mpr;apply (Complex.re_le_norm _).trans
  rw [norm_mul,norm_mul,cis_norm,one_mul,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (windB_le r _).trans (by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inc hh).1] using add_le_add_left (inc hh).2 (∑ i,|r i|))
theorem massMode_as_integral {k : ℕ} (r : Fin k→ℝ) (α L : ℝ) (s : Set ℝ) :
    massMode r α s (L:ℂ) = ∫ x:ℝ in s, (gammaPDF x:ℂ)*mode r α L x := by
  unfold massMode mode;congr 1;ext x;congr 2;ring
theorem gamma_tail_eq {k : ℕ} [NeZero k] (r : Fin k→ℝ) (α L a : ℝ) (ap:0<a) :
    (∫ x:ℝ in Set.Ioi a,integrand r ((L:ℂ)*cis α) (x:ℂ)) =
      (π:ℂ)*(∫ x:ℝ in Set.Ioi a,(gammaPDF x:ℂ)*mode r α L x) := by
  rw [←integral_const_mul];apply setIntegral_congr_fun measurableSet_Ioi;intro x hx
  dsimp only;rw [integrand,rho_real (ap.trans hx),mode,Complex.ofReal_mul];ring_nf
theorem mode_fold_re {k : ℕ} [NeZero k] (r : Fin k→ℝ) (j : Fin k) (L h : ℝ) (hr : ∀ i,r i≤h) :
    (mode r (modeAngle j) L h).re=(mode r (modeAngle (positiveArm j)) L h).re := by
  have z : above r h=0 := by simp [above,Finset.filter_eq_empty_iff.mpr (fun i _ => not_lt.mpr (hr i))]
  unfold positiveArm
  split_ifs with hj
  · rfl
  · rw [arm_rev,mode_eval,mode_eval,z];simp only [Nat.cast_zero,zero_mul,zero_div,add_zero,Complex.exp_re,Complex.re_ofReal_mul,Complex.im_ofReal_mul,cis_re]
    have im(θ:ℝ) : (cis θ).im=Real.sin θ := by simp [cis,Complex.exp_im]
    simp [im,Real.cos_two_pi_sub,Real.sin_two_pi_sub]
end Wick
end
end

section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
theorem integral_compact_sum {k : ℕ} [NeZero k] (r:Fin k→ℝ) (L R : ℝ) :
    (∑ j:Fin k,massMode r (modeAngle j) (Set.Ioc 0 R) (L:ℂ)).re =
      ∫ x:ℝ in Set.Ioc 0 R,gammaPDF x*∑ j:Fin k,(mode r (modeAngle j) L x).re := by
  let s:=Set.Ioc (0:ℝ) R
  let f:=fun (j:Fin k) (x:ℝ) => (gammaPDF x:ℂ)*mode r (modeAngle j) L x
  have h(j:Fin k):IntegrableOn (f j) s := massMode_int r _ _ measurableSet_Ioc (fun _ h => h)
  simp_rw [massMode_as_integral];rw [←integral_finsetSum Finset.univ (fun j _ => h j)]
  change RCLike.re (∫ x in s,∑ j:Fin k,f j x) = _
  rw [←integral_re (integrable_finsetSum _ (fun j _ => h j))]
  apply setIntegral_congr_fun measurableSet_Ioc;intro x _
  change (∑ j:Fin k,f j x).re=_
  simp [f,Complex.re_sum,Finset.mul_sum]
end Wick
end
end

section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem int_split {a b : ℝ} (ab : a≤b) {f:ℝ→ℂ} (h : IntegrableOn f (Set.Ioi a)) :
    (∫ x:ℝ in Set.Ioi a,f x)=(∫ x:ℝ in Set.Ioc a b,f x)+(∫ x:ℝ in Set.Ioi b,f x) := by
  have e:=setIntegral_union (f:=f) (s:=Set.Ioc a b) (t:=Set.Ioi b) Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    (h.mono_set (fun _ hc => hc.1)) (h.mono_set (Set.Ioi_subset_Ioi ab))
  rwa [Set.Ioc_union_Ioi_eq_Ioi ab] at e
theorem normed_full {k : ℕ} [NeZero k] (r : Fin k→ℝ) {L : ℝ} (lp:0≤L) (ls:L<1) :
    (∫ x:ℝ in Set.Ioi 0,gammaPDF x • fullMode k r L x) =
      (k:ℂ)⁻¹*∑ j:Fin k, ∫ x:ℝ in Set.Ioi 0,(gammaPDF x:ℂ)*mode r (modeAngle j) L x := by
  rw [←integral_finsetSum Finset.univ (fun j _=>gamma_mode_Ioi r (modeAngle j) lp ls),←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi;intro x _
  simp only [fullMode,Complex.real_smul,←Finset.mul_sum];ring
end Wick
end
end

section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem re_analytic_real {f:ℂ→ℂ} {x:ℝ} (h:AnalyticAt ℂ f (x:ℂ)) :
    AnalyticAt ℝ (fun x:ℝ => (f (x:ℂ)).re) x :=
  (Complex.reCLM.analyticAt _).comp (h.restrictScalars.comp (Complex.ofRealCLM.analyticAt _))
end Wick
end
end

section
open Real Set Finset
noncomputable section
namespace Wick
theorem gapless_rank {k : ℕ} (g : Fin k → ℕ) (hg : StrictMono g)
    (down : ∀ i j,j<g i → ∃ e,g e=j) (i : Fin k) : g i=i.val := by
  have gen (j : ℕ) : ∀ hj:j<k,g ⟨j,hj⟩=j := by
    induction j with
    | zero =>
      intro hj
      by_contra h
      obtain ⟨e,he⟩ := down ⟨0,hj⟩ 0 (Nat.pos_of_ne_zero h)
      have le := hg.monotone (show (⟨0,hj⟩:Fin k)≤e from Nat.zero_le _)
      omega
    | succ j ih =>
      intro hj
      let a : Fin k := ⟨j,by omega⟩
      let b : Fin k := ⟨j+1,hj⟩
      have ha : g a=j := ih a.isLt
      have ab := hg (show a<b from Nat.lt_succ_self _)
      have ge : j+1 ≤ g b := by omega
      by_contra hn
      have ne : g b ≠ j+1 := hn
      obtain ⟨e,he⟩ := down b (j+1) (by omega)
      have ae := hg.lt_iff_lt.mp (show g a<g e by omega)
      have eb := hg.lt_iff_lt.mp (show g e<g b by omega)
      change j<e.val at ae;change e.val<j+1 at eb;omega
  exact gen i.val i.isLt
def halfPhase (j : ℕ) := (2*(j:ℝ)+1)*π/2
theorem halfPhase_inc : StrictMono halfPhase := by
  intro i j ij;have h : (i:ℝ)<j := by exact_mod_cast ij
  dsimp [halfPhase];nlinarith only [mul_pos (sub_pos.mpr h) Real.pi_pos]
theorem halfPhase_pos (j : ℕ) : 0<halfPhase j := by dsimp [halfPhase];positivity
theorem cos_halfPhase (j : ℕ) : Real.cos (halfPhase j)=0 := by
  apply Real.cos_eq_zero_iff.mpr;exact ⟨j,by simp [halfPhase]⟩
theorem halfPhase_exists {y : ℝ} (hy : 0<y) (hc : Real.cos y=0) : ∃ j : ℕ,y=halfPhase j := by
  obtain ⟨m,hm⟩ := Real.cos_eq_zero_iff.mp hc
  have mp : 0≤ m := by
    by_contra! hn
    have m1 : (m:ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    nlinarith only [hm,hy,mul_nonpos_of_nonpos_of_nonneg (show 2*(m:ℝ)+1≤0 by linarith) Real.pi_pos.le]
  lift m to ℕ using mp with n
  exact ⟨n,by simpa [halfPhase] using hm⟩
theorem positive_cos_zero_iff {k : ℕ} (hk : 0<k) (x : ℝ) (hx : 0<x) :
    Real.cos (phase (2*k-1) x)=0 ↔ ∃ i : Fin k,posroot k i=x := by
  have h := hermite_phase k hk x
  have z : (P0 (2*k)).eval x=0 ↔ Real.cos (phase (2*k-1) x)=0 := by
    have a := (amp_pos (2*k-1) x).ne'
    have b := (amp_pos (2*k-1) 0).ne'
    have c := hermite_nonzero_zero k
    constructor
    · intro he;rw [he,mul_zero] at h
      simpa [a,b,c] using h.symm
    · intro he;rw [he,mul_zero] at h;exact (mul_eq_zero.mp h).resolve_left (Real.exp_ne_zero _)
  rw [← z]
  constructor
  · intro h
    have mem := (pr_mem k x).mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (Pmonic _).ne_zero).mpr h),hx⟩
    obtain ⟨i,hi⟩ := ((pr k).orderIsoOfFin (pr_card k)).surjective ⟨x,mem⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  · rintro ⟨i,rfl⟩
    exact (Polynomial.mem_roots (Pmonic _).ne_zero).mp (Multiset.mem_toFinset.mp ((pr_mem k _).mp ((pr k).orderEmbOfFin_mem _ i)).1)
theorem hermite_phase_rank {k : ℕ} (i : Fin k) : phase (2*k-1) (posroot k i) = halfPhase i.val := by
  have hk : 0<k := Nat.zero_lt_of_lt i.isLt
  let T := phase (2*k-1)
  have T0 : T 0=0 := by simp [T,phase]
  have ti : StrictMono T := phase_inc _
  have tc : Continuous T := continuous_iff_continuousAt.mpr (fun x => (phase_d _ x).continuousAt)
  have rz (j : Fin k) : Real.cos (T (posroot k j))=0 := (positive_cos_zero_iff hk _ (posroot_pos _)).mpr ⟨j,rfl⟩
  have ex (j : Fin k) := halfPhase_exists (T0 ▸ ti (posroot_pos j) : 0 < T (posroot k j)) (rz j)
  choose g hg using ex
  have gm : StrictMono g := by
    intro a b ab;apply halfPhase_inc.lt_iff_lt.mp;rw [← hg,← hg];exact ti ((posroot k).strictMono ab)
  have down (j : Fin k) (m : ℕ) (mj : m<g j) : ∃ e,g e=m := by
    have less := halfPhase_inc mj
    rw [← hg] at less
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc (posroot_pos j).le tc.continuousOn
      (show halfPhase m∈Set.Icc (T 0) (T (posroot k j)) from ⟨by rw [T0];exact (halfPhase_pos m).le,less.le⟩)
    have xp := ti.lt_iff_lt.mp (show T 0<T x by rw [T0,hx];exact halfPhase_pos m)
    have z := (positive_cos_zero_iff hk x xp).mp (by change Real.cos (T x)=0;rw [hx];exact cos_halfPhase m)
    obtain ⟨e,he⟩ := z
    exact ⟨e,halfPhase_inc.injective (by rw [← hg,he,hx])⟩
  exact (hg i).trans (congrArg halfPhase (gapless_rank g gm down i))
end Wick
end
end

section
open Real Set Filter Topology
noncomputable section
namespace Wick
def coord (n : ℕ) := Function.invFun (phase n)
theorem coord_of_phase (n : ℕ) (x : ℝ) : coord n (phase n x)=x := Function.leftInverse_invFun (phase_inc n).injective x
theorem vel_cont (n : ℕ) : Continuous (vel n) := continuous_const.div₀ (continuous_iff_continuousAt.mpr fun x => (Sd n x).continuousAt) fun x => (Spos n x).ne'
theorem coord_d (n : ℕ) (x : ℝ) : HasStrictDerivAt (coord n) (vel n x)⁻¹ (phase n x) := by
  have h : HasStrictDerivAt (phase n) (vel n x) x :=
    intervalIntegral.integral_hasStrictDerivAt_right ((vel_cont n).intervalIntegrable 0 x)
      ((vel_cont n).stronglyMeasurableAtFilter _ _) (vel_cont n).continuousAt
  exact h.to_local_left_inverse (div_pos (W0pos n) (Spos n x)).ne' (Eventually.of_forall (coord_of_phase n))
def density (k : ℕ) (p x : ℝ) := Real.exp (-x^2/2)*|(P0 (2*k)).eval x|^p
def fac (k : ℕ) (p : ℝ) := (|(P0 (2*k)).eval 0|/amp (2*k-1) 0)^p / W0 (2*k-1)
def envelopeMass (n : ℕ) (p s : ℝ) := |Real.cos s|^p * weight n (p/2+1) ((p-2)/4) (coord n s)
theorem fac_pos (k : ℕ) (p : ℝ) : 0 < fac k p := div_pos
  (Real.rpow_pos_of_pos (div_pos (abs_pos.mpr (hermite_nonzero_zero k)) (amp_pos _ _)) _) (W0pos _)
theorem weight_ct (n : ℕ) (p x : ℝ) : ContinuousAt (weight n (p/2+1) ((p-2)/4)) x := by
  have h := (Sd n x).continuousAt
  exact (h.rpow_const (Or.inl (Spos n x).ne')).mul (by fun_prop)
theorem mass_ct (n : ℕ) (p : ℝ) (hp : 0≤p) (x : ℝ) : ContinuousAt (envelopeMass n p) (phase n x) := by
  have C := (coord_d n x).hasDerivAt.continuousAt
  exact (Real.continuous_cos.continuousAt.abs.rpow_const (Or.inr hp)).mul ((weight_ct n p _).comp C)
theorem density_chain (k : ℕ) (hk : 0<k) (p x : ℝ) :
    density k p x = fac k p * (envelopeMass (2*k-1) p (phase (2*k-1) x)*vel (2*k-1) x) := by
  let n := 2*k-1
  have hr := congrArg abs (hermite_phase k hk x)
  simp only [abs_mul,abs_div,abs_of_pos (Real.exp_pos _),abs_of_pos (amp_pos _ _)] at hr
  have he : |(P0 (2*k)).eval x| = (Real.exp (x^2/4) * (|(P0 (2*k)).eval 0|/amp n 0)) * (amp n x * |Real.cos (phase n x)|) := by
    have m := congrArg (fun z : ℝ => Real.exp (x^2/4)*z) hr
    rw [← mul_assoc,← Real.exp_add,show x^2/4 + -x^2/4=0 by ring,Real.exp_zero,one_mul] at m
    dsimp [n] at *;linarith only [m]
  have hc : 0≤|(P0 (2*k)).eval 0| / amp n 0 := div_nonneg (abs_nonneg _) (amp_pos _ _).le
  have sc := Spos n x
  have ac := (amp_pos n x).le
  have apow : (amp n x)^p=(S n x)^(p/2) := by
    rw [amp,Real.sqrt_eq_rpow,← Real.rpow_mul sc.le,show (1/2:ℝ)*p=p/2 by ring]
  have ex : Real.exp (-x^2/2)*(Real.exp (x^2/4))^p=Real.exp ((p-2)/4*x^2) := by
    rw [← Real.exp_mul,← Real.exp_add];congr 1;ring
  change Real.exp (-x^2/2)*|(P0 (2*k)).eval x|^p = _;rw [he]
  rw [Real.mul_rpow (mul_nonneg (Real.exp_pos _).le hc) (mul_nonneg ac (abs_nonneg _)),
      Real.mul_rpow (Real.exp_pos _).le hc,Real.mul_rpow ac (abs_nonneg _),apow]
  simp only [envelopeMass,coord_of_phase,weight,fac,vel,← show n=2*k-1 from rfl,Real.rpow_add sc,Real.rpow_one]
  rw [← ex];field_simp [(W0pos n).ne',sc.ne']
theorem lobe_integral (k : ℕ) (hk : 0<k) (p a b : ℝ) (hp : 0≤p) :
    (∫ x:ℝ in a..b,density k p x)=fac k p * ∫ s:ℝ in phase (2*k-1) a..phase (2*k-1) b,envelopeMass (2*k-1) p s := by
  let n:=2*k-1
  have ct : ContinuousOn (envelopeMass n p) (phase n '' Set.uIcc a b) := by
    rintro _ ⟨x,_,rfl⟩;exact (mass_ct n p hp x).continuousWithinAt
  have c := intervalIntegral.integral_comp_mul_deriv' (fun x (_:x∈Set.uIcc a b) => phase_d n x) (vel_cont n).continuousOn ct
  calc _ = ∫ x:ℝ in a..b,fac k p*(envelopeMass n p (phase n x)*vel n x) :=
         intervalIntegral.integral_congr (fun x _ => density_chain k hk p x)
       _ = _ := by rw [intervalIntegral.integral_const_mul];exact congrArg (fun v => fac k p*v) c
theorem weight_mono (n : ℕ) {α β x y : ℝ} (ha : 0≤α) (hb : 0≤β) (hx : 0≤x) (xy : x≤y) :
    weight n α β x ≤ weight n α β y := by
  apply mul_le_mul (Real.rpow_le_rpow (Spos n x).le (S_mono n hx (hx.trans xy) xy) ha)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx xy _) hb))
    (Real.exp_pos _).le (Real.rpow_nonneg (Spos n y).le _)
def Wphase (n : ℕ) (p s : ℝ) := weight n (p/2+1) ((p-2)/4) (coord n |s|)
def window (k j : ℕ) (p t : ℝ) := |Real.cos t|^p * Wphase (2*k-1) p (t+j*π)
def lobe (k j : ℕ) (p : ℝ) := ∫ t : ℝ in -(π/2)..π/2,window k j p t
theorem window_in_range {k j : ℕ} (jk:j<k) {t:ℝ} (ht:t∈Set.Icc (-(π/2)) (π/2)) :
    |t+j*π| ∈ Set.range (phase (2*k-1)) := by
  let i : Fin k := ⟨j,jk⟩
  have e := hermite_phase_rank i
  have T0 : phase (2*k-1) 0=0 := by simp [phase]
  have b : |t+(j:ℝ)*π|≤halfPhase j := by
    rw [abs_le];dsimp [halfPhase]
    have g:=mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) Real.pi_pos.le
    constructor <;> linarith only [ht.1,ht.2,g]
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (posroot_pos i).le
    (fun x _ => (phase_d (2*k-1) x).continuousAt.continuousWithinAt)
    (show |t+(j:ℝ)*π|∈Set.Icc (phase (2*k-1) 0) (phase (2*k-1) (posroot k i)) from
      ⟨by rw [T0];exact abs_nonneg _,by rw [e];exact b⟩)
  exact ⟨x,hx⟩
theorem coord_pos_of_range (n : ℕ) {s : ℝ} (hs : s ∈ Set.range (phase n)) (sp : 0≤ s) : 0≤coord n s := by
  have e := Function.invFun_eq hs
  apply (phase_inc n).le_iff_le.mp
  simpa [phase,coord] using (show phase n 0≤phase n (Function.invFun (phase n) s) by rw [e];simpa [phase])
theorem window_integrable {k j : ℕ} (jk : j<k) (p : ℝ) (hp : 0≤p) :
    IntervalIntegrable (window k j p) MeasureTheory.volume (-(π/2)) (π/2) := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : -(π/2)≤π/2)]
  intro t ht
  obtain ⟨x,hx⟩ := window_in_range jk ht
  have C : ContinuousAt (coord (2*k-1)) |t+j*π| := hx ▸ (coord_d (2*k-1) x).hasDerivAt.continuousAt
  have D : ContinuousAt (fun u : ℝ => |u+(j:ℝ)*π|) t := by fun_prop
  have E := (weight_ct (2*k-1) p _).comp (f:=fun u : ℝ => coord (2*k-1) |u+j*π|) (C.comp (f:=fun u : ℝ => |u+j*π|) D)
  exact ((Real.continuous_cos.continuousAt.abs.rpow_const (Or.inr hp)).mul E).continuousWithinAt
theorem lobe_le_succ {k j : ℕ} (jk : j+1<k) (p : ℝ) (hp : 2≤p) : lobe k j p ≤ lobe k (j+1) p := by
  have p0 : 0≤p := by linarith
  apply intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) (window_integrable (by omega : j<k) p p0) (window_integrable jk p p0)
  intro t ht
  let S := fun i : ℕ => |t+(i:ℝ)*π|
  let n:=2*k-1
  have E (i : ℕ) (ik : i<k) : phase n (coord n (S i))=S i := Function.invFun_eq (window_in_range ik ht)
  have Z : 0≤coord n (S j) := coord_pos_of_range n (window_in_range (by omega:j<k) ht) (abs_nonneg _)
  have q := mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) Real.pi_pos.le
  have z : 0≤t+((j:ℝ)+1)*π := by nlinarith only [ht.1,q,Real.pi_pos]
  have sm : S j≤S (j+1) := by
    dsimp [S];push_cast;rw [abs_of_nonneg z,abs_le];constructor <;> linarith only [ht.1,q,Real.pi_pos]
  have co := (phase_inc n).le_iff_le.mp (show phase n (coord n (S j))≤phase n (coord n (S (j+1))) by rw [E _ (by omega),E _ jk];exact sm)
  exact mul_le_mul_of_nonneg_left (weight_mono n (by linarith : 0≤p/2+1) (by linarith : 0≤(p-2)/4) Z co) (Real.rpow_nonneg (abs_nonneg _) _)
theorem bounded_lobe_eq {k j : ℕ} (jk : j+1<k) (p : ℝ) (hp : 0≤p) :
    (∫ x:ℝ in (posroot k ⟨j,by omega⟩)..(posroot k ⟨j+1,jk⟩),density k p x)=fac k p*lobe k (j+1) p := by
  let n:=2*k-1
  rw [lobe_integral k (by omega) _ _ _ hp,hermite_phase_rank,hermite_phase_rank]
  congr 1
  have tr := intervalIntegral.integral_comp_add_right (f:=envelopeMass n p) (a:= -(π/2)) (b:=π/2) (((j+1:ℕ):ℝ)*π)
  have lo : -(π/2)+((j+1:ℕ):ℝ)*π=halfPhase j := by dsimp [halfPhase];push_cast;ring
  have hi : π/2+((j+1:ℕ):ℝ)*π=halfPhase (j+1) := by dsimp [halfPhase];ring
  change (∫ s:ℝ in halfPhase j..halfPhase (j+1),envelopeMass n p s) = _
  rw [← lo,← hi,← tr]
  apply intervalIntegral.integral_congr;intro t ht
  rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
  have H : 0≤t+((j+1:ℕ):ℝ)*π := by push_cast;nlinarith only [ht.1,Real.pi_pos,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) Real.pi_pos.le]
  simp only [envelopeMass,window,Wphase,abs_of_nonneg H,Real.cos_add_nat_mul_pi,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,n]
theorem center_lobe_eq {k : ℕ} (hk : 0<k) (p : ℝ) (hp : 0≤p) :
    2*(∫ x:ℝ in 0..(posroot k ⟨0,hk⟩),density k p x)=fac k p*lobe k 0 p := by
  let n:=2*k-1
  rw [lobe_integral k hk _ _ _ hp,hermite_phase_rank]
  have z : halfPhase 0=π/2 := by simp [halfPhase]
  have t0 : phase n 0=0 := by simp [phase]
  change 2*(fac k p*∫ s:ℝ in phase n 0..halfPhase 0,envelopeMass n p s)=_
  rw [z,t0]
  have w := window_integrable (j:=0) hk p hp
  have e (t:ℝ) : window k 0 p (-t)=window k 0 p t := by simp [window,Wphase]
  have lo : -(π/2) ≤ (0:ℝ) := by linarith [Real.pi_pos]
  have hi : (0:ℝ) ≤ π/2 := by linarith [Real.pi_pos]
  have w1 := (w.mono_set (show Set.uIcc (-(π/2)) (0:ℝ) ⊆ Set.uIcc (-(π/2)) (π/2) by rw [Set.uIcc_of_le lo,Set.uIcc_of_le (lo.trans hi)];exact Set.Icc_subset_Icc_right hi))
  have w2 := (w.mono_set (show Set.uIcc 0 (π/2) ⊆ Set.uIcc (-(π/2)) (π/2) by rw [Set.uIcc_of_le hi,Set.uIcc_of_le (lo.trans hi)];exact Set.Icc_subset_Icc_left lo))
  have c := intervalIntegral.integral_add_adjacent_intervals w1 w2
  have even := intervalIntegral.integral_comp_neg (f:=window k 0 p) (a:=0) (b:=π/2)
  simp only [e,neg_zero] at even
  rw [← even] at c
  have r : (∫ s:ℝ in 0..π/2,window k 0 p s)=∫ s:ℝ in 0..π/2,envelopeMass n p s := by
    apply intervalIntegral.integral_congr;intro s hs;rw [Set.uIcc_of_le hi] at hs
    simp [n,window,Wphase,envelopeMass,abs_of_nonneg hs.1]
  rw [r] at c;dsimp [lobe];rw [← c];ring
end Wick
end
end

section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
theorem hsq_window {a b:ℝ} (a0:0≤a) (ab:a≤b) : hsq '' Ioc a b=Ioc (hsq a) (hsq b) := by
  ext h;constructor
  · rintro ⟨x,⟨ax,bx⟩,rfl⟩;dsimp [hsq];constructor
    · nlinarith only [mul_pos (sub_pos.mpr ax) (show 0<x+a by linarith only [ax,a0])]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr bx) (show 0≤b+x by linarith only [a0,ax,bx])]
  · rintro ⟨ha,hb⟩
    have hp:0<h:=lt_of_le_of_lt (by dsimp [hsq];positivity) ha
    let x:=Real.sqrt (2*h)
    have xp:0≤x:=Real.sqrt_nonneg _
    have sq:x^2=2*h:=Real.sq_sqrt (by positivity)
    refine ⟨x,⟨?_,?_⟩,?_⟩
    · dsimp [hsq] at ha;exact (sq_lt_sq₀ a0 xp).mp (by linarith)
    · dsimp [hsq] at hb;exact (sq_le_sq₀ xp (a0.trans ab)).mp (by linarith)
    · dsimp [hsq];linarith
def scaleMoment (k n:ℕ):ℝ:=2*(Real.sqrt (2*π))⁻¹/(2^k:ℝ)^n
theorem scaleMoment_pos (k n:ℕ):0< scaleMoment k n:=by unfold scaleMoment;positivity
theorem gamma_moment_window (k n:ℕ) {a b:ℝ} (a0:0≤a) (ab:a≤b) :
    (∫ h:ℝ in Ioc (hsq a) (hsq b),gammaPDF h*|gammaP k h|^n)=
      scaleMoment k n*(∫ x:ℝ in a..b,density k (n:ℝ) x) := by
  let S:=Ioc a b
  have inj:InjOn hsq S:=hsq_inj.mono fun _ h => a0.trans_lt h.1
  have jac:=integral_image_eq_integral_abs_deriv_smul (s:=S) measurableSet_Ioc
    (fun x _ => (hsq_deriv x).hasDerivWithinAt) inj (fun h:ℝ=>gammaPDF h*|gammaP k h|^n)
  rw [show hsq '' S=Ioc (hsq a) (hsq b) from hsq_window a0 ab] at jac
  rw [jac,intervalIntegral.integral_of_le ab,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc;intro x hx
  have xp:=a0.trans_lt hx.1
  have eq:gammaP k (hsq x)=(P0 (2*k)).eval x/2^k:=(gammaProd k x).symm
  change |x| • (gammaPDF (hsq x)*|gammaP k (hsq x)|^n)=scaleMoment k n*density k (n:ℝ) x
  rw [abs_of_pos xp,smul_eq_mul,←mul_assoc,density_jacobian xp,eq,abs_div,abs_of_pos (by positivity : 0<(2:ℝ)^k)]
  simp only [density,Real.rpow_natCast,pdf,scaleMoment,div_pow];ring
theorem gamma_lobe_step (k n j:ℕ) (jk:j+1<k) :
    (∫ h:ℝ in Ioc (gammaRoot k ⟨j,by omega⟩) (gammaRoot k ⟨j+1,jk⟩),gammaPDF h*|gammaP k h|^n)=
      scaleMoment k n*fac k n*lobe k (j+1) n := by
  rw [show gammaRoot k ⟨j,by omega⟩=hsq (posroot k ⟨j,by omega⟩) from rfl,
     show gammaRoot k ⟨j+1,jk⟩=hsq (posroot k ⟨j+1,jk⟩) from rfl,
     gamma_moment_window _ _ (posroot_pos _).le ((posroot k).monotone (by exact Nat.le_succ _)),
     bounded_lobe_eq jk _ (Nat.cast_nonneg n)];ring
end Wick
end
end

section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
theorem int_gamma_cont {f:ℝ→ℝ} (fc:Continuous f) {a b:ℝ} (a0:0≤a) :
    IntegrableOn (fun x=>gammaPDF x*f x) (Ioc a b) := by
  obtain ⟨C,hC⟩:=isCompact_Icc.exists_bound_of_continuousOn (s:=Icc a b) fc.continuousOn
  have gs:Ioc a b⊆Ioi 0:=fun x hx=>a0.trans_lt hx.1
  apply ((gamma_int.mono_set gs).mul_const C).mono' (((gamma_cont.mono gs).mul fc.continuousOn).aestronglyMeasurable measurableSet_Ioc)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs,abs_of_nonneg (gamma_nonneg x)]
  exact mul_le_mul_of_nonneg_left (hC x ⟨hx.1.le,hx.2⟩) (gamma_nonneg _)
end Wick
end
end

section
open Complex Real Set Finset Filter Topology MeasureTheory ProbabilityTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem normal_moment (k n:ℕ):
    R_conv k^n*(momentC k n).re=∫ x:ℝ in Set.Ioi 0,gammaPDF x*(gammaP k x)^n := by
  let g:=fun x:ℝ=>(OMA.S_mo_507347.H (2*k) x)^n
  have gi:Integrable g (gaussianReal 0 1):=by
    have co : Continuous g:=((aeval_int_poly_continuous _).div_const _).pow n
    exact (integrable_H_abs_pow k n).mono' co.aestronglyMeasurable
      (ae_of_all _ fun x=>by rw [Real.norm_eq_abs,abs_pow])
  have fe(x:ℝ):(gammaP k (hsq x))^n=R_conv k^n*g x:=by rw [←rc_factor,mul_pow]
  let f:=fun h:ℝ=>(gammaP k h)^n
  have hi:Integrable (fun x=>f (hsq x)) (gaussianReal 0 1):=by
    exact (gi.const_mul (R_conv k^n)).congr (ae_of_all _ fun x=>(fe x).symm)
  have hi':= (integrable_gaussianReal_iff_mul_pdf _).mp hi
  have pe(x:ℝ):pdf x=gaussianPDFReal 0 1 x:=by simp [pdf,gaussianPDFReal,div_eq_mul_inv]
  have eq:=square_law f (by simpa only [pe] using hi')
  change (∫ x:ℝ,(gammaP k (hsq x))^n ∂gaussianReal 0 1)=_ at eq
  simp_rw [fe] at eq;rw [integral_const_mul] at eq
  exact eq
end Wick
end
end

section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem tail_fold_at {k : ℕ} [NeZero k] (r : Fin k→ℝ) (W:ℂ→ℂ) {a R L : ℝ}
    (ap : 0<a) (ar : a≤R) (mx : ∀ i,r i ≤ R) (lp:0<L) (ls:L<1) (j : Fin k)
    (rot : (∫ x:ℝ in Set.Ioi a,integrand r ((L:ℂ)*cis (modeAngle (positiveArm j))) (x:ℂ)) =
      W ((L:ℂ)*cis (modeAngle (positiveArm j)))) :
    (∫ x:ℝ in Set.Ioi R,(gammaPDF x:ℂ)*mode r (modeAngle j) L x).re =
       (W ((L:ℂ)*cis (modeAngle (positiveArm j)))/(π:ℂ)-massMode r (modeAngle (positiveArm j)) (Set.Ioc a R) (L:ℂ)).re := by
  let g:=fun (i:Fin k) (x:ℝ) => (gammaPDF x:ℂ)*mode r (modeAngle i) L x
  let p:=positiveArm j
  have it(i:Fin k) (a':ℝ) (pa:0≤a') : IntegrableOn (g i) (Set.Ioi a') :=
    (gamma_mode_Ioi r (modeAngle i) lp.le ls).mono_set (Set.Ioi_subset_Ioi pa)
  have eq : (∫ x:ℝ in Set.Ioi R,g j x).re=(∫ x:ℝ in Set.Ioi R,g p x).re := by
    have rp:0≤R:=ap.le.trans ar
    change RCLike.re (∫ x:ℝ in Set.Ioi R,g j x)=RCLike.re (∫ x:ℝ in Set.Ioi R,g p x)
    rw [←integral_re (it j R rp),←integral_re (it p R rp)]
    apply setIntegral_congr_fun measurableSet_Ioi;intro x hx
    change ((gammaPDF x:ℂ)*_).re=((gammaPDF x:ℂ)*_).re
    rw [Complex.re_ofReal_mul,Complex.re_ofReal_mul,mode_fold_re r j L x (fun i=>(mx i).trans (le_of_lt hx))]
  change (∫ x in Set.Ioi R,g j x).re=_
  rw [eq]
  apply congrArg Complex.re
  have ss:=int_split ar (it p a ap.le)
  rw [gamma_tail_eq r _ L a ap] at rot
  rw [massMode_as_integral,←rot]
  change (∫ x in Set.Ioi R,g p x)=(π:ℂ)*(∫ x in Set.Ioi a,g p x)/(π:ℂ)-(∫ x in Set.Ioc a R,g p x)
  rw [mul_div_cancel_left₀ _ (show (π:ℂ)≠0 by exact_mod_cast Real.pi_ne_zero),ss]
  abel
end Wick
end
end

section
open Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
def hcut(k j:ℕ):ℝ:=if h:0<j ∧ j≤k then gammaRoot k ⟨j-1,by omega⟩ else 0
theorem hcut_zero(k:ℕ):hcut k 0=0:=by simp [hcut]
theorem hcut_succ {k j:ℕ}(hj:j<k):hcut k (j+1)=gammaRoot k ⟨j,hj⟩:=by simp [hcut,hj]
theorem hcut_nn(k j:ℕ):0≤hcut k j:=by unfold hcut;split_ifs;exact (gammaRoot_pos _).le;exact le_rfl
theorem hcut_step {k j:ℕ}(jk:j<k):hcut k j≤hcut k (j+1):=by
  rw [hcut_succ jk]
  cases j with
  | zero=>rw [hcut_zero];exact (gammaRoot_pos _).le
  | succ i=>rw [hcut_succ (by omega)];exact (gammaRoot_inc _).monotone (by exact Nat.le_succ i)
def lobeAbs (k n j:ℕ):ℝ:=∫ h:ℝ in Set.Ioc (hcut k j) (hcut k (j+1)),gammaPDF h*|gammaP k h|^n
def lobeSign (k n j:ℕ):ℝ:=∫ h:ℝ in Set.Ioc (hcut k j) (hcut k (j+1)),gammaPDF h*(-gammaP k h)^n
theorem lobeAbs_nn (k n j:ℕ):0≤lobeAbs k n j:=by
  apply setIntegral_nonneg measurableSet_Ioc;exact fun x _=> mul_nonneg (gamma_nonneg x) (pow_nonneg (abs_nonneg _) n)
theorem lobeAbs_middle {k j:ℕ}(hj:j+1<k)(n:ℕ):lobeAbs k n (j+1)=scaleMoment k n*fac k n*lobe k (j+1) n:=by
  rw [lobeAbs,hcut_succ hj,hcut_succ (by omega)];exact gamma_lobe_step _ _ _ hj
theorem lobeAbs_zero {k:ℕ}(hk:0<k)(n:ℕ):2*lobeAbs k n 0=scaleMoment k n*fac k n*lobe k 0 n:=by
  rw [lobeAbs,hcut_zero,hcut_succ hk]
  have e:=gamma_moment_window k n (a:=0) (b:=posroot k ⟨0,hk⟩) le_rfl (posroot_pos _).le
  rw [show hsq 0=0 by norm_num [hsq]] at e
  change (∫ h:ℝ in Set.Ioc 0 (gammaRoot k ⟨0,hk⟩),gammaPDF h*|gammaP k h|^n)=_ at e
  rw [e];linear_combination scaleMoment k n * center_lobe_eq hk (n:ℝ) (Nat.cast_nonneg _)
theorem lobeAbs_monotone {k j n:ℕ}(jk:j+1<k)(hn:2≤n):lobeAbs k n j≤lobeAbs k n (j+1):=by
  have l:=lobe_le_succ jk (n:ℝ) (by exact_mod_cast hn)
  have pair:=mul_le_mul_of_nonneg_left l (mul_nonneg (scaleMoment_pos k n).le (fac_pos k n).le)
  rw [lobeAbs_middle jk]
  cases j with
  | zero=>have e:=lobeAbs_zero (k:=k) (by omega) n;linarith only [pair,e,lobeAbs_nn k n 0]
  | succ i=>rw [lobeAbs_middle (by omega)];exact pair
theorem poly_lobe_sign {k j:ℕ}(jk:j<k){x:ℝ}(hx:x∈Set.Ioc (hcut k j) (hcut k (j+1))):
    gammaP k x=(-1:ℝ)^(k-j)*|gammaP k x|:=by
  let j':Fin k:=⟨j,jk⟩
  have lo(i:Fin k)(ih:i.val<j):gammaRoot k i≤x:=by
    cases j with
    | zero=>omega
    | succ q=>
      have cut:gammaRoot k ⟨q,by omega⟩≤x:=by simpa only [hcut_succ (by omega:q<k)] using hx.1.le
      exact ((gammaRoot_inc k).monotone (show i≤(⟨q,by omega⟩:Fin k) by change i.val≤q;omega)).trans cut
  have hi(i:Fin k)(ih:j≤ i.val):x≤gammaRoot k i:=(by simpa only [hcut_succ jk] using hx.2 : x≤gammaRoot k j').trans
    ((gammaRoot_inc k).monotone ih)
  have eq(i:Fin k):x-gammaRoot k i=(if i<j' then (1:ℝ) else -1)*|x-gammaRoot k i|:=by
    split_ifs with h
    · rw [one_mul,abs_of_nonneg (sub_nonneg.mpr (lo i h))]
    · rw [abs_of_nonpos (sub_nonpos.mpr (hi i (le_of_not_gt h)))];ring
  have ss:(Finset.univ.filter (fun i:Fin k=>¬i<j'))=Finset.Ici j':=by ext i;simp
  have sg:(∏ i:Fin k,(if i<j' then (1:ℝ) else -1))=(-1:ℝ)^(k-j):=by
    rw [Finset.prod_ite,ss];simp [Fin.card_Ici,j']
  unfold gammaP
  calc (∏ i:Fin k,(x-gammaRoot k i))=∏ i:Fin k,((if i<j' then (1:ℝ) else -1)*|x-gammaRoot k i|):=Finset.prod_congr rfl (fun i _=>eq i)
       _ = _:=by rw [Finset.prod_mul_distrib,sg,Finset.abs_prod]
theorem lobeSign_lower {k j:ℕ}(hj:j<k) (n:ℕ):
    (if (k-j)%2=1 then lobeAbs k n j else -lobeAbs k n j)≤lobeSign k n j:=by
  split_ifs with hp
  · apply le_of_eq;apply setIntegral_congr_fun measurableSet_Ioc;intro x hx
    have odd:Odd (k-j):=Nat.odd_iff.mpr hp
    have p:=poly_lobe_sign hj hx
    rw [odd.neg_one_pow] at p
    dsimp only;rw [show -(gammaP k x)=|gammaP k x| by linarith only [p]]
  · unfold lobeAbs lobeSign;rw [←integral_neg]
    let f:=gammaP k
    have c:Continuous f:=by unfold f gammaP;fun_prop
    apply setIntegral_mono_on (int_gamma_cont (c.abs.pow n) (hcut_nn k j)).neg (int_gamma_cont (c.neg.pow n) (hcut_nn k j)) measurableSet_Ioc
    intro x _;change -(gammaPDF x*|gammaP k x|^n)≤gammaPDF x*(-gammaP k x)^n;rw [←mul_neg]
    exact mul_le_mul_of_nonneg_left (by simpa [abs_pow] using neg_abs_le ((-gammaP k x)^n)) (gamma_nonneg x)
theorem alternating_sum_nn (a:ℕ→ℝ) (q:ℕ) (nn:∀ j:ℕ,0≤a j)(inc:∀ j:ℕ,j+1<q → a j≤a (j+1)):
    0≤∑ j∈Finset.range q,if (q-j)%2=1 then a j else -a j:=by
  induction q using Nat.twoStepInduction with
  | zero=> simp
  | one=> simpa using nn 0
  | more n ih _=>
    have prev:=ih (fun j hj=>inc j (by omega))
    have eq: (∑ j∈Finset.range n,if (n+2-j)%2=1 then a j else -a j)=∑ j∈Finset.range n,if (n-j)%2=1 then a j else -a j:=by
      apply Finset.sum_congr rfl;intro j hj
      have h:=Finset.mem_range.mp hj
      rw [show (n+2-j)%2=(n-j)%2 by omega]
    rw [Finset.sum_range_succ,Finset.sum_range_succ,eq]
    simp only [show n+2-n=2 by omega,show n+2-(n+1)=1 by omega]
    norm_num;linarith only [prev,inc n (by omega)]
end Wick
end
end

section
open Complex Real Set Finset Filter Topology MeasureTheory ProbabilityTheory Polynomial
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem aligned_compact_moments {k q n:ℕ}(qk:q≤k)(ev:(k-q)%2=0)(hn:2≤n):
  0≤∫ x:ℝ in Set.Ioc 0 (hcut k q),gammaPDF x*(-gammaP k x)^n:=by
  let f:=fun x:ℝ=>gammaPDF x*(-gammaP k x)^n
  have ii(j:ℕ):IntegrableOn f (Set.Ioc 0 (hcut k j)):=int_gamma_cont ((show Continuous (gammaP k) by unfold gammaP;fun_prop).neg.pow n) le_rfl
  have ip(j:ℕ):IntegrableOn f (Set.Ioc (hcut k j) (hcut k (j+1))):=int_gamma_cont ((show Continuous (gammaP k) by unfold gammaP;fun_prop).neg.pow n) (hcut_nn k j)
  have sum(j:ℕ)(jk:j≤k):(∫ x:ℝ in Set.Ioc 0 (hcut k j),f x)=∑ i∈Finset.range j,lobeSign k n i:=by
    induction j with
    | zero=> simp [hcut_zero]
    | succ i ih=>
      have ik:i<k:=by omega
      rw [←Set.Ioc_union_Ioc_eq_Ioc (hcut_nn k i) (hcut_step ik),setIntegral_union
        (Set.Ioc_disjoint_Ioi_same.mono_right (fun _ hx=>hx.1)) measurableSet_Ioc (ii i) (ip i),ih ik.le,Finset.sum_range_succ]
      rfl
  change 0≤∫ x:ℝ in Set.Ioc 0 (hcut k q),f x
  rw [sum q qk]
  apply (alternating_sum_nn (lobeAbs k n) q (lobeAbs_nn _ _) (fun _ hj=>lobeAbs_monotone (lt_of_lt_of_le hj qk) hn)).trans
  apply Finset.sum_le_sum;intro j hj
  have jq:=Finset.mem_range.mp hj
  rw [show (q-j)%2=(k-j)%2 by omega]
  exact lobeSign_lower (jq.trans_le qk) n
end Wick
end
end

section
open Complex Real Set Finset Filter Topology MeasureTheory ProbabilityTheory Polynomial
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
def outerPair(m n:ℕ):ℝ:=∫ x:ℝ in Set.Ioc (hcut (m+3) (m+1)) (gRight (m+1)),gammaPDF x*(-gammaP (m+3) x)^n
end Wick
end
end

section
open Real Finset Polynomial Set
noncomputable section
namespace Wick
def rootCenter(k:ℕ):ℝ:=(k:ℝ)-1/2
theorem hermite_subleading {k:ℕ}(hk:0< k):(P0 (2*k)).coeff (2*(k-1))= -(k:ℝ)*(2*k-1):=by
  have n:2*1+(2*(k-1))=2*k:=by omega
  have m:2*(k-1)=2*k-2:=by omega
  have e:=Polynomial.coeff_hermite_explicit 1 (2*(k-1))
  rw [n,m,Nat.choose_symm (by omega : 2≤2*k),Nat.choose_two_right] at e
  have d:(2*k)*(2*k-1)/2=k*(2*k-1):=by rw [Nat.mul_assoc];omega
  rw [d] at e
  unfold P0;rw [Polynomial.coeff_map,Int.coe_castRingHom]
  rw [m,e];norm_num;push_cast [Nat.cast_sub (by omega : 1≤2*k)];ring <;> simp
theorem root_sum {k:ℕ}(hk:0< k):∑ i:Fin k,gammaRoot k i=(k:ℝ)*rootCenter k:=by
  classical
  let p:ℝ[X]:=∏ i:Fin k,(X-C ((posroot k i)^2))
  have eq:P0 (2*k)=Polynomial.expand ℝ 2 p:=by
    apply Polynomial.funext;intro x
    have e:=pairprod k x
    let rew := (pr k).orderIsoOfFin (pr_card k)
    rw [←Finset.prod_coe_sort (pr k) (fun z=>x^2-z^2),←Equiv.prod_comp (rew.toEquiv) (fun z:pr k=>x^2-(z:ℝ)^2)] at e
    change (P0 (2*k)).eval x=∏ i:Fin k,(x^2-(posroot k i)^2) at e
    rw [e];simp [p,map_prod,Polynomial.eval_prod]
  have sub:=hermite_subleading hk
  rw [eq,Polynomial.coeff_expand_mul' (by decide:0<2)] at sub
  have cf:=Polynomial.prod_X_sub_C_coeff_card_pred (Finset.univ:Finset (Fin k)) (fun i=>(posroot k i)^2) (by simpa using hk)
  simp only [Finset.card_univ,Fintype.card_fin] at cf
  change p.coeff (k-1)=_ at cf
  rw [cf] at sub
  simp only [gammaRoot,←Finset.sum_div];unfold rootCenter;linarith only [sub]
end Wick
end
end

section
section
open Complex Real Set Finset Filter Topology MeasureTheory ProbabilityTheory Polynomial
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick.Sector
variable {m:ℕ}
set_option maxHeartbeats 650000 in
def pFull(n:ℕ):ℝ:=∫ x:ℝ in Set.Ioc 0 (gRight (m+1)),gammaPDF x*(-gammaP (m+3:ℕ) x)^n
set_option maxHeartbeats 650000 in
def pFTerm (u:ℝ)(n:ℕ):ℝ:=u^n/(((m+3:ℕ)*n).factorial:ℝ)*pFull (m:=m) n
set_option maxHeartbeats 650000 in
theorem uniform_E_real (L h:ℝ) : ((m+3:ℕ):ℝ)⁻¹*(∑ j:Fin (m+3:ℕ),(mode (gammaRoot (m+3:ℕ)) (modeAngle j) L h).re)=
    ∑' n:ℕ,(L^(m+3:ℕ)*(-gammaP (m+3:ℕ) h))^n/(((m+3:ℕ)*n).factorial:ℝ) := by
  let r:=gammaRoot (m+3:ℕ)
  let w:=windB r (h:ℂ)
  have eq:(E_k (m+3:ℕ) ((L^(m+3:ℕ)*(-gammaP (m+3:ℕ) h):ℝ):ℂ))=fullMode (m+3:ℕ) r L h:=by
    have rw4:w^(m+3:ℕ)=((gammaP (m+3:ℕ) h:ℝ):ℂ):=by rw [show w^(m+3:ℕ)=P r (h:ℂ) from by simpa only [w,Fintype.card_fin] using windB_real_pow r h,root_P_real];rfl
    have z:((L^(m+3:ℕ)*(-gammaP (m+3:ℕ) h):ℝ):ℂ)= -(((L:ℂ)*w)^(m+3:ℕ)):=by rw [mul_pow,rw4];push_cast;ring
    rw [z,E_k_neg_pow (by omega:1≤ (m+3:ℕ))]
    congr 1;apply Finset.sum_congr rfl;intro i _
    have a:alpha (m+3:ℕ) i=cis (modeAngle i):=by unfold alpha cis modeAngle;rw [mul_comm I]
    rw [a];unfold mode;congr 1;dsimp only [r,w];ring
  have zz:E_k (m+3:ℕ) ((L^(m+3:ℕ)*(-gammaP (m+3:ℕ) h):ℝ):ℂ)=((∑' n:ℕ,(L^(m+3:ℕ)*(-gammaP (m+3:ℕ) h))^n/(((m+3:ℕ)*n).factorial:ℝ):ℝ):ℂ):=by
    rw [E_k,Complex.ofReal_tsum];congr 1;ext n;push_cast;rfl
  have e:=congrArg Complex.re (zz.symm.trans eq)
  rw [Complex.ofReal_re] at e
  have g:(↑((m+3:ℕ):ℕ):ℂ)⁻¹=((((m+3:ℕ):ℝ)⁻¹:ℝ):ℂ):=by simp
  simpa only [fullMode,g,Complex.re_ofReal_mul,Complex.re_sum,r] using e.symm
set_option maxHeartbeats 650000 in
theorem uniform_compact_series {L:ℝ} (lp:0≤ L) :
    HasSum (pFTerm (m:=m) (L^(m+3:ℕ))) (((m+3:ℕ):ℝ)⁻¹*(∑ j:Fin (m+3:ℕ),massMode (gammaRoot (m+3:ℕ)) (modeAngle j) (Set.Ioc 0 (gRight (m+1))) (L:ℂ)).re) := by
  let u:=L^(m+3:ℕ)
  let s:=Set.Ioc (0:ℝ) (gRight (m+1))
  let f:=fun (n:ℕ)(x:ℝ)=> gammaPDF x*(u*(-gammaP (m+3:ℕ) x))^n/(((m+3:ℕ)*n).factorial:ℝ)
  have ci(n:ℕ):Continuous (fun x:ℝ=>(u*(-gammaP (m+3:ℕ) x))^n/(((m+3:ℕ)*n).factorial:ℝ)):=by unfold gammaP;fun_prop
  have fi(n:ℕ):IntegrableOn (f n) s:=by
    exact (int_gamma_cont (ci n) le_rfl).congr (ae_of_all _ fun x=> by dsimp [f];ring)
  have gp:Continuous (gammaP (m+3:ℕ)):=by unfold gammaP;fun_prop
  obtain ⟨M,hM⟩:=isCompact_Icc.exists_bound_of_continuousOn (s:=Set.Icc (0:ℝ) (gRight (m+1))) gp.continuousOn
  have h0:0≤ M:= (norm_nonneg _).trans (hM 0 ⟨le_rfl,(gRight_pos _).le⟩)
  have up:0≤ u:=pow_nonneg lp _
  let B:=fun n:ℕ=>(u*M)^n/(n.factorial:ℝ)
  have gi:IntegrableOn gammaPDF s:=gamma_int.mono_set (fun _ hx=> hx.1)
  have dom(n:ℕ)(x:ℝ)(hx:x∈s):‖f n x‖≤ gammaPDF x*B n:=by
    rw [show ‖f n x‖=gammaPDF x*(u*‖gammaP (m+3:ℕ) x‖)^n/(((m+3:ℕ)*n).factorial:ℝ) by
        simp [f,norm_div,norm_mul,norm_pow,Real.norm_of_nonneg (gamma_nonneg x),Real.norm_of_nonneg up]]
    have hv:=pow_le_pow_left₀ (mul_nonneg up (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (hM x ⟨hx.1.le,hx.2⟩) up) n
    have hle:n.factorial≤((m+3:ℕ)*n).factorial:=Nat.factorial_le (by nlinarith only [Nat.zero_le (m*n),Nat.zero_le n])
    have dh:=div_le_div_of_nonneg_left (pow_nonneg (mul_nonneg up h0) n) (show 0<(n.factorial:ℝ) by positivity) (show (n.factorial:ℝ)≤(((m+3:ℕ)*n).factorial:ℝ) by exact_mod_cast hle)
    rw [mul_div_assoc];apply mul_le_mul_of_nonneg_left _ (gamma_nonneg x)
    exact (div_le_div_of_nonneg_right hv (by positivity)).trans dh
  have fs:Summable (fun n=>∫ x:ℝ in s, ‖f n x‖):=by
    apply Summable.of_nonneg_of_le (fun n=> integral_nonneg (fun x=> norm_nonneg _)) _ ((Real.summable_pow_div_factorial (u*M)).mul_left (∫ x:ℝ in s,gammaPDF x))
    intro n;rw [←integral_mul_const]
    exact setIntegral_mono_on (fi n).norm (gi.mul_const _) measurableSet_Ioc (dom n)
  have it(n:ℕ):(∫ x:ℝ in s,f n x)=pFTerm (m:=m) u n:=by
    rw [pFTerm,pFull,←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc;intro x _
    dsimp [f];rw [mul_pow];ring
  have res:=hasSum_integral_of_summable_integral_norm fi fs
  simp_rw [it] at res
  suffices q:((m+3:ℕ):ℝ)⁻¹*(∑ j:Fin (m+3:ℕ),massMode (gammaRoot (m+3:ℕ)) (modeAngle j) (Set.Ioc 0 (gRight (m+1))) (L:ℂ)).re=(∫ x:ℝ in s,∑' n:ℕ,f n x) by rw [q];exact res
  rw [integral_compact_sum,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc;intro h _
  dsimp only
  rw [show ((m+3:ℕ):ℝ)⁻¹*(gammaPDF h*∑ j:Fin (m+3:ℕ),(mode (gammaRoot (m+3:ℕ)) (modeAngle j) L h).re)=gammaPDF h*(((m+3:ℕ):ℝ)⁻¹*∑ j:Fin (m+3:ℕ),(mode (gammaRoot (m+3:ℕ)) (modeAngle j) L h).re) by ring,
    uniform_E_real (m:=m),←tsum_mul_left]
  congr 1;ext n;dsimp [f,u];ring
set_option maxHeartbeats 650000 in
def pInner (n:ℕ):ℝ:=∫ x:ℝ in Set.Ioc 0 (hcut (m+3:ℕ) (m+1)),gammaPDF x*(-gammaP (m+3:ℕ) x)^n
set_option maxHeartbeats 650000 in
theorem pFull_split(n:ℕ):pFull (m:=m) n=pInner (m:=m) n+outerPair m n:=by
  let f:=fun x:ℝ=> gammaPDF x*(-gammaP (m+3:ℕ) x)^n
  have integ {a b:ℝ}(ha:0≤ a):IntegrableOn f (Set.Ioc a b):=int_gamma_cont ((show Continuous (gammaP (m+3:ℕ)) by unfold gammaP;fun_prop).neg.pow n) ha
  unfold pFull pInner outerPair
  rw [←Set.Ioc_union_Ioc_eq_Ioc (hcut_nn (m+3:ℕ) (m+1)) (by rw [hcut_succ (by omega:m< (m+3:ℕ))];apply gmax),setIntegral_union (Set.Ioc_disjoint_Ioi_same.mono_right (fun _ hx=> hx.1)) measurableSet_Ioc (integ le_rfl) (integ (hcut_nn (m+3:ℕ) (m+1)))]
end Wick.Sector
end
end
section
open Polynomial Real Set Filter Topology
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
theorem lower_cut (m:ℕ):hcut (m+3) (m+1)≤ gLeft (m+1):=by
  rw [hcut_succ (by omega:m< m+3)]
  exact (gammaRoot_inc (m+3)).monotone (show (⟨m,by omega⟩:Fin (m+3))≤⟨m+1,by omega⟩ from Nat.le_succ m)
end Wick
end
end
end

section
open Complex Real Set Finset Filter Topology Polynomial
noncomputable section
namespace Wick
def gammaPoly(k:ℕ):ℝ[X]:=∏ i:Fin k,(X-C (gammaRoot k i))
theorem gamma_poly_id(k:ℕ):P0 (2*k)=C ((2:ℝ)^k)*(gammaPoly k).comp (C (1/2:ℝ)*X^2):=by
  apply Polynomial.funext;intro y
  have h:=gammaProd k y
  rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  simp only [gammaPoly,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  rw [show (1/2:ℝ)*y^2=y^2/2 by ring,←h];field_simp
theorem gamma_residue(k:ℕ)(i:Fin k):
    2*gammaRoot k i*(∑ j∈Finset.univ.erase i,(gammaRoot k i-gammaRoot k j)⁻¹)=gammaRoot k i-1/2:=by
  classical
  let q:=gammaPoly k
  let v:ℝ[X]:=C (1/2:ℝ)*X^2
  let x:=posroot k i
  let r:=gammaRoot k
  let a:=r i
  let s:=Finset.univ.erase i
  let p:ℝ[X]:=∏ j∈s,(X-C (r j))
  have fac:q=(X-C a)*p:=(Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
  have vn:derivative v=X:=by rw [show v=C (1/2:ℝ)*X^2 from rfl,Polynomial.derivative_C_mul_X_sq];norm_num
  have ve:v.eval x=a:=by simp [v,x,a,r,gammaRoot];ring
  have eq:P0 (2*k)=C ((2:ℝ)^k)*q.comp v:=gamma_poly_id k
  have ev0:q.eval a=0:=by rw [fac];simp
  have de1:(derivative q).eval a=p.eval a:=by rw [fac];simp [derivative_mul,derivative_sub]
  have de2:(derivative (derivative q)).eval a=2*(derivative p).eval a:=by
    rw [fac];simp [derivative_mul,derivative_sub];ring
  have ode:=P_equation (2*k) x
  rw [eq] at ode
  simp only [derivative_C_mul,derivative_comp,vn,derivative_mul,derivative_add,derivative_C,derivative_zero,zero_mul,zero_add,derivative_X,one_mul,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_comp,ve,Polynomial.eval_add,ev0,de1,de2,mul_zero,sub_zero] at ode
  let A:=(2:ℝ)^k
  have Ap:A≠0:=by dsimp [A];positivity
  have rx:x^2=2*a:=by dsimp [x,a,r,gammaRoot];ring
  have rad:2*a*(derivative p).eval a=(a-1/2)*p.eval a:=by
    apply mul_left_cancel₀ Ap
    change A*(2*a*(derivative p).eval a)=A*((a-1/2)*p.eval a)
    dsimp [A]
    linear_combination ode/2 + ((2:ℝ)^k)*((p.eval a)/2-(derivative p).eval a)*rx
  have pv:p.eval a=∏ j∈s,(a-r j) :=by simp [p,Polynomial.eval_prod]
  have nz(j:Fin k)(hj:j∈s):a-r j≠0:=sub_ne_zero.mpr (fun h=>Finset.ne_of_mem_erase hj (((gammaRoot_inc k).injective h).symm))
  have non:p.eval a≠0:=pv ▸ Finset.prod_ne_zero_iff.mpr (fun j hj=>nz j hj)
  have dp:(derivative p).eval a=p.eval a*∑ j∈s,(a-r j)⁻¹:=by
    rw [show p=∏ j∈s,(X-C (r j)) from rfl,derivative_prod_finset]
    simp only [Polynomial.eval_finsetSum,derivative_sub,derivative_X,derivative_C,sub_zero,mul_one,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro j hj
    rw [←Finset.mul_prod_erase s (fun l=>a-r l) hj];field_simp [nz j hj]
  rw [dp] at rad
  change 2*a*(∑ j∈s,(a-r j)⁻¹)=a-1/2
  apply mul_right_cancel₀ non;linear_combination rad
end Wick
end
end

section
open Real Set Finset Filter Topology
noncomputable section
namespace Wick
def rPow (k n:ℕ):ℝ:=∑ i:Fin k,(gammaRoot k i)^n
theorem rPow_recur (k n:ℕ):
  rPow k (n+1)=(1/2-(n+1:ℕ):ℝ)*rPow k n+
    ∑ a∈Finset.range (n+1),rPow k a*rPow k (n-a):=by
  classical
  let r:=gammaRoot k
  let B:=fun i j:Fin k=>(r i)^(n+1)/(r i-r j)
  let G:=fun i j:Fin k=>∑ a∈Finset.range (n+1),(r i)^a*(r j)^(n-a)
  have row(i:Fin k):2*(∑ j:Fin k,B i j)=(r i)^(n+1)-(1/2)*(r i)^n:=by
    have z:=gamma_residue k i
    change 2*r i*(∑ j∈Finset.univ.erase i,(r i-r j)⁻¹)=r i-1/2 at z
    have s:(∑ j∈Finset.univ.erase i,(r i-r j)⁻¹)=∑ j:Fin k,(r i-r j)⁻¹:=by
      simpa only [sub_self,inv_zero,add_zero] using Finset.sum_erase_add Finset.univ (fun j=> (r i-r j)⁻¹) (Finset.mem_univ i)
    rw [s] at z
    unfold B; simp_rw [div_eq_mul_inv,←Finset.mul_sum];rw [pow_succ]
    linear_combination (r i)^n*z
  have rows:2*(∑ i:Fin k,∑ j:Fin k,B i j)=rPow k (n+1)-(1/2)*rPow k n:=by
    rw [Finset.mul_sum];simp_rw [row];rw [Finset.sum_sub_distrib,←Finset.mul_sum];rfl
  have pair(i j:Fin k):B i j+B j i=G i j-(if i=j then (n+1:ℕ)*(r i)^n else 0):=by
    by_cases h:i=j
    · subst j
      have eq(a:ℕ)(ah:a∈Finset.range (n+1)):(r i)^a*(r i)^(n-a)=(r i)^n:=by rw [←pow_add,show a+(n-a)=n by have :=Finset.mem_range.mp ah;omega]
      dsimp only [B,G];rw [Finset.sum_congr rfl eq];simp
    · have ne:r i-r j≠0:=sub_ne_zero.mpr (fun z=>h ((gammaRoot_inc k).injective z))
      have e:=geom_sum₂_mul (r i) (r j) (n+1)
      simp only [Nat.add_sub_cancel] at e
      rw [if_neg h,sub_zero]
      dsimp only [B,G]
      rw [show r j-r i= -(r i-r j) by ring,div_neg,←sub_eq_add_neg,←sub_div]
      exact (div_eq_iff ne).mpr e.symm
  have double:(∑ i:Fin k,∑ j:Fin k,(B i j+B j i))=2*(∑ i:Fin k,∑ j:Fin k,B i j):=by
    simp only [Finset.sum_add_distrib];rw [Finset.sum_comm (f:=fun i j:Fin k=>B j i)];ring
  have diag:(∑ i:Fin k,∑ j:Fin k,if i=j then ((n+1:ℕ):ℝ)*(r i)^n else 0)=((n+1:ℕ):ℝ)*rPow k n:=by
    simp [rPow,Finset.mul_sum,r]
  have across:(∑ i:Fin k,∑ j:Fin k,G i j)=∑ a∈Finset.range (n+1),rPow k a*rPow k (n-a):=by
    dsimp only [G]
    calc
      _=∑ i:Fin k,∑ a∈Finset.range (n+1),∑ j:Fin k,(r i)^a*(r j)^(n-a):=by apply Finset.sum_congr rfl;intro i _;rw [Finset.sum_comm]
      _=∑ a∈Finset.range (n+1),∑ i:Fin k,∑ j:Fin k,(r i)^a*(r j)^(n-a):=Finset.sum_comm
      _=_:=by apply Finset.sum_congr rfl;intro a _;simp_rw [←Finset.mul_sum];rw [←Finset.sum_mul];rfl
  simp_rw [pair,Finset.sum_sub_distrib] at double
  rw [across,diag,rows] at double
  linear_combination -double
end Wick
end
end

section
section
open Complex Real Finset Set
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
theorem modeAngle_le_pi_iff {k:ℕ}[NeZero k](j:Fin k):modeAngle j≤π ↔ 2*j.val+1≤ k:=by
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  rw [modeAngle,div_le_iff₀ kp,mul_le_mul_iff_right₀ Real.pi_pos]
  exact_mod_cast Iff.rfl
set_option maxHeartbeats 650000 in
theorem arm_diff_telescope {k:ℕ}[NeZero k](f:ℕ→ℝ)(fs:∀ i:Fin k,f (k-i.val)=f i.val):
  (∑ j:Fin k,f (j.val+1))-(∑ j:Fin k,f ((positiveArm j).val+1))=f 0-f (k/2):=by
  rw [←Finset.sum_sub_distrib]
  let g:=fun j:Fin k=> f (j.val+1)-f ((positiveArm j).val+1)
  change (∑ j:Fin k,g j)=_
  let e:=Fin.revPerm (n:=k)
  rw [←Equiv.sum_comp e g]
  have id(i:Fin k):g (e i)=(if i.val< k/2 then f i.val-f (i.val+1) else 0):=by
    change f (i.rev.val+1)-f ((positiveArm i.rev).val+1)=_
    by_cases less:i.val< k/2
    · rw [if_pos less,positiveArm,if_neg (fun h=> by have p:2*i.rev.val+1≤ k:=(modeAngle_le_pi_iff _).mp h;rw [Fin.val_rev] at p;omega),Fin.rev_rev]
      have ix:i.rev.val+1=k-i.val:=by rw [Fin.val_rev];omega
      rw [ix,fs]
    · rw [if_neg less,positiveArm,if_pos ((modeAngle_le_pi_iff _).mpr (by rw [Fin.val_rev];omega)),sub_self]
  simp_rw [id]
  rw [Fin.sum_univ_eq_sum_range (f:=fun i:ℕ=>if i< k/2 then f i-f (i+1) else 0)]
  have eq:(∑ i∈Finset.range k,if i< k/2 then f i-f (i+1) else 0)=∑ i∈Finset.range (k/2),(f i-f (i+1)):=by
    rw [←Finset.sum_filter];congr 1;ext i;simp;omega
  rw [eq,Finset.sum_range_sub']
set_option maxHeartbeats 650000 in
theorem real_fold_fun (X θ:ℝ):
  (Complex.exp ((X:ℂ)*cis (2*π-θ))).re=(Complex.exp ((X:ℂ)*cis θ)).re:=by
  have im(t:ℝ):(cis t).im=Real.sin t:=by simp [cis,Complex.exp_im]
  simp [Complex.exp_re,Complex.re_ofReal_mul,Complex.im_ofReal_mul,cis_re,im,Real.cos_two_pi_sub,Real.sin_two_pi_sub]
set_option maxHeartbeats 650000 in
def foldedValue(k:ℕ)(X:ℝ)(n:ℕ):ℝ:=(Complex.exp ((X:ℂ)*cis (2*π*(n:ℝ)/k))).re
set_option maxHeartbeats 650000 in
theorem last_fold_diff {k:ℕ}[NeZero k](r:Fin k→ℝ)(L h:ℝ)(last:above r h=1):
  ((∑ j:Fin k,(mode r (modeAngle j) L h).re)-
   (∑ j:Fin k,(mode r (modeAngle (positiveArm j)) L h).re))=
   Real.exp (L*ampP r h)-foldedValue k (L*ampP r h) (k/2):=by
  let X:=L*ampP r h
  let f:=foldedValue k X
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have fs(i:Fin k):f (k-i.val)=f i.val:=by
    dsimp [f,foldedValue];rw [Nat.cast_sub i.isLt.le]
    rw [show 2*π*((k:ℝ)-i.val)/k=2*π-2*π*(i.val:ℝ)/k by field_simp [kp.ne'] <;> ring,real_fold_fun]
  have val(j:Fin k):(mode r (modeAngle j) L h).re=f (j.val+1):=by
    rw [mode_eval,last];dsimp only [f,foldedValue,X]
    have eq:modeAngle j+(1:ℕ)*π/k=2*π*((j.val+1:ℕ):ℝ)/k:=by unfold modeAngle;push_cast;ring
    rw [eq]
  simp_rw [val]
  rw [arm_diff_telescope f fs]
  congr 1;simp [f,foldedValue,X,cis,←Complex.ofReal_mul,←Complex.ofReal_exp]
end Wick
end
end
end

section
open Complex Real Set Finset Filter Topology
noncomputable section
namespace Wick
def vAvg {k:ℕ}(v:Fin k→ℝ):ℝ:=∑ i:Fin k,(k:ℝ)⁻¹*v i
theorem vWeights(k:ℕ)[NeZero k]:(∑ _:Fin k,(k:ℝ)⁻¹)=1:=by
  have kp:(k:ℝ)≠0:=Nat.cast_ne_zero.mpr (NeZero.ne k)
  simp [kp]
theorem vGeom {k:ℕ}[NeZero k](f:Fin k→ℝ)(fp:∀ i,0≤f i):
    (∏ i:Fin k,(f i)^(k:ℝ)⁻¹)≤vAvg f:=
  Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _=>(k:ℝ)⁻¹) f (fun _ _=>by positivity) (vWeights k) (fun i _=>fp i)
theorem wind_arg_form {k:ℕ}[NeZero k](r:Fin k→ℝ){z:ℂ}(zp:0<z.im):
   (windB r z).im=‖windB r z‖*Real.sin (vAvg (fun i=>(z-(r i:ℂ)).arg)) ∧
   (windB r z).re=‖windB r z‖*Real.cos (vAvg (fun i=>(z-(r i:ℂ)).arg)):=by
  rw [windB_eq r z zp,wind,Complex.exp_im,Complex.exp_re,Complex.norm_exp]
  have eq:(L r z/(Fintype.card (Fin k):ℂ)).im=vAvg (fun i=>(z-(r i:ℂ)).arg):=by
    rw [Fintype.card_fin,show (k:ℂ)=((k:ℝ):ℂ) by simp,Complex.div_ofReal_im]
    unfold L vAvg;simp only [Complex.im_sum,Complex.log_im,←Finset.mul_sum];ring
  rw [eq];exact ⟨rfl,rfl⟩
theorem wind_im_ge {k:ℕ}[NeZero k](r:Fin k→ℝ){z:ℂ}(zp:0<z.im):
   z.im≤(windB r z).im:=by
  let w:=(k:ℝ)⁻¹
  let p:=fun i:Fin k=>z-(r i:ℂ)
  let θ:=fun i:Fin k=>(p i).arg
  have hi(i:Fin k):(p i).im=z.im:=by simp [p]
  have mem(i:Fin k):θ i∈Set.Icc 0 π:=⟨Complex.arg_nonneg_iff.mpr ((hi i).symm ▸ zp.le),Complex.arg_le_pi _⟩
  have sn(i:Fin k):0≤Real.sin (θ i):=Real.sin_nonneg_of_mem_Icc (mem i)
  have j:=strictConcaveOn_sin_Icc.concaveOn.le_map_sum (t:=Finset.univ) (w:=fun _:Fin k=>w) (fun _ _=>by dsimp [w];positivity) (vWeights k) (fun i _=> mem i)
  simp only [smul_eq_mul] at j
  have g:= (vGeom (fun i=>Real.sin (θ i)) sn).trans j
  have kn:(k:ℝ)≠0:=Nat.cast_ne_zero.mpr (NeZero.ne k)
  have key:‖windB r z‖*(∏ i:Fin k,(Real.sin (θ i))^w)=z.im:=by
    rw [windB,norm_prod];simp_rw [Complex.norm_cpow_real];rw [←Finset.prod_mul_distrib]
    have eq(i:Fin k):‖z-(r i:ℂ)‖^(Fintype.card (Fin k):ℝ)⁻¹*Real.sin (θ i)^w=z.im^w:=by
      rw [Fintype.card_fin,←Real.mul_rpow (norm_nonneg _) (sn i),show ‖z-(r i:ℂ)‖*Real.sin (θ i)=z.im from (Complex.norm_mul_sin_arg (p i)).trans (hi i)]
    simp_rw [eq];rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,←Real.rpow_mul_natCast zp.le]
    dsimp [w];rw [inv_mul_cancel₀ kn,Real.rpow_one]
  rw [(wind_arg_form r zp).1,←key]
  exact mul_le_mul_of_nonneg_left g (norm_nonneg _)
theorem wind_norm_sq_avg {k:ℕ}[NeZero k](r:Fin k→ℝ)(z:ℂ):
   ‖windB r z‖^2≤vAvg (fun i=>(z.re-r i)^2+z.im^2):=by
  let p:=fun i:Fin k=>z-(r i:ℂ)
  have g:=vGeom (fun i=>(‖p i‖)^2) (fun i=> sq_nonneg _)
  have eq(i:Fin k):‖p i‖^2=(z.re-r i)^2+z.im^2:=by rw [Complex.sq_norm,Complex.normSq_apply];simp only [p,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero];ring
  calc ‖windB r z‖^2=(∏ i:Fin k,(‖p i‖^2)^(k:ℝ)⁻¹):=by
         rw [windB,norm_prod,←Finset.prod_pow];apply Finset.prod_congr rfl;intro i _
         rw [Complex.norm_cpow_real,Fintype.card_fin,←Real.rpow_mul_natCast (norm_nonneg _),←Real.rpow_natCast_mul (norm_nonneg _)];congr 1;ring
       _≤ _:=by simpa only [eq] using g
end Wick
end
end

section
section
open Complex Real Set Finset Filter Topology
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
theorem vAvg_mono {k:ℕ}{f g:Fin k→ℝ}(h:∀i,f i≤g i):vAvg f≤vAvg g:=
  Finset.sum_le_sum (fun i _=> mul_le_mul_of_nonneg_left (h i) (by positivity))
set_option maxHeartbeats 650000 in
theorem vAvg_const(k:ℕ)[NeZero k](c:ℝ):vAvg (fun _:Fin k=>c)=c:=by unfold vAvg;rw [←Finset.sum_mul,vWeights,one_mul]
set_option maxHeartbeats 650000 in
theorem vAvg_lin {k:ℕ}[NeZero k](f g:Fin k→ℝ)(a b c:ℝ):
  vAvg (fun i=>a*f i+b*g i+c)=a*vAvg f+b*vAvg g+c:=by
  conv_rhs=>rw [←vAvg_const k c]
  unfold vAvg;rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro i _;ring
end Wick
end
end
section
open Complex Real Set Finset Filter Topology
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
theorem vArctan_concave:ConcaveOn ℝ (Set.Ici (0:ℝ)) Real.arctan:=by
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici _) Real.continuous_arctan.continuousOn Real.differentiable_arctan.differentiableOn
  intro x hx y hy xy
  change x∈interior (Set.Ici (0:ℝ)) at hx
  have xp:0≤x:=interior_subset hx
  rw [Real.deriv_arctan];dsimp only
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith only [sq_le_sq₀ xp (xp.trans xy) |>.mpr xy])
set_option maxHeartbeats 650000 in
theorem vAvg_max {k:ℕ}[NeZero k](X:Fin k→ℝ)
  (m1:|vAvg X|≤27/25)(m2:vAvg (fun i=>(X i)^2)≤2):
  vAvg (fun i=> max (X i) 0)≤5/4 ∧ vAvg (fun i=> max (-(X i)) 0)≤5/4:=by
  let Y:=fun i:Fin k=>|X i|
  have p(i:Fin k):0≤(X i)^2-(71/25)*Y i+(71/50)^2:=by dsimp [Y];nlinarith only [sq_nonneg (|X i|-71/50),sq_abs (X i)]
  have l:=vAvg_mono p
  rw [vAvg_const] at l
  have e:vAvg (fun i=>(X i)^2-71/25*Y i+(71/50)^2)=vAvg (fun i=>(X i)^2)-71/25*vAvg Y+(71/50)^2:=by
    simpa only [one_mul,sub_eq_add_neg,neg_mul] using vAvg_lin (fun i=>(X i)^2) Y 1 (-(71/25)) ((71/50)^2)
  rw [e] at l
  have ab:vAvg Y≤71/50:=by linarith only [l,m2]
  have plus(i:Fin k):max (X i) 0=(1/2)*Y i+(1/2)*X i+0:=by
    by_cases h:0≤X i
    · rw [max_eq_left h];dsimp [Y];rw [abs_of_nonneg h];ring
    · rw [max_eq_right (le_of_not_ge h)];dsimp [Y];rw [abs_of_nonpos (le_of_not_ge h)];ring
  have neg(i:Fin k):max (-(X i)) 0=(1/2)*Y i+(-(1/2))*X i+0:=by
    by_cases h:0≤X i
    · rw [max_eq_right (neg_nonpos.mpr h)];dsimp [Y];rw [abs_of_nonneg h];ring
    · rw [max_eq_left (neg_nonneg.mpr (le_of_not_ge h))];dsimp [Y];rw [abs_of_nonpos (le_of_not_ge h)];ring
  simp_rw [plus,neg];rw [vAvg_lin,vAvg_lin];constructor <;> linarith only [ab,(abs_le.mp m1).1,(abs_le.mp m1).2]
set_option maxHeartbeats 650000 in
theorem vArctan_one {k:ℕ}[NeZero k](X:Fin k→ℝ){y h:ℝ}(yp:0<y)
    (mx:vAvg (fun i=> max (X i) 0)≤h):
  vAvg (fun i=>Real.arctan (X i/y))≤Real.arctan (h/y):=by
  let P:=fun i:Fin k=> max (X i) 0
  have first:=vAvg_mono (fun i:Fin k=>Real.arctan_le_arctan_iff.mpr (div_le_div_of_nonneg_right (le_max_left (X i) 0) yp.le))
  have mid:=vArctan_concave.le_map_sum (t:=Finset.univ) (w:=fun _:Fin k=>(k:ℝ)⁻¹) (fun _ _=>by positivity) (vWeights k)
    (fun (i:Fin k) _=>(show P i/y∈Set.Ici (0:ℝ) from div_nonneg (le_max_right _ _) yp.le))
  simp only [smul_eq_mul] at mid
  have e:vAvg (fun i=>P i/y)= vAvg P/y:=by unfold vAvg;rw [Finset.sum_div];apply Finset.sum_congr rfl;intro i _;ring
  apply first.trans (mid.trans _);apply Real.arctan_le_arctan_iff.mpr
  exact e.trans_le (div_le_div_of_nonneg_right mx yp.le)
set_option maxHeartbeats 650000 in
theorem vAngle_bound {k:ℕ}[NeZero k](X:Fin k→ℝ){y:ℝ}(yp:0<y)
    (m1:|vAvg X|≤27/25)(m2:vAvg (fun i=>(X i)^2)≤2):
    |Real.sin (vAvg (fun i=>Real.arctan (X i/y)))|^2*(y^2+25/16)≤25/16:=by
  let T:=vAvg (fun i=>Real.arctan (X i/y))
  let h:ℝ:=5/4
  let A:=Real.arctan (h/y)
  have hp:0<h:=by norm_num [h]
  have ap:0≤A:=Real.arctan_nonneg.mpr (div_nonneg hp.le yp.le)
  have am:A<π/2:=Real.arctan_lt_pi_div_two _
  have mm:=vAvg_max X m1 m2
  have pos:T≤A:=vArctan_one X yp mm.1
  have neg:-T≤A:=by
    have q:=vArctan_one (fun i=> -(X i)) yp mm.2
    simpa only [T,neg_div,Real.arctan_neg,vAvg,mul_neg,Finset.sum_neg_distrib] using q
  have ss:|Real.sin T|≤Real.sin A:=by
    apply abs_le.mpr;constructor
    · have w:=Real.sin_le_sin_of_le_of_le_pi_div_two (x:=-T) (by linarith only [pos,am]) am.le neg
      rw [Real.sin_neg] at w;linarith only [w]
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [neg,am]) am.le pos
  have sq:= (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans ss)).mpr ss
  have d:Real.sin A^2=h^2/(y^2+h^2):=by
    rw [show A=Real.arctan (h/y) from rfl,Real.sin_arctan,div_pow,Real.sq_sqrt (by positivity)]
    field_simp [yp.ne'] <;> ring
  rw [d] at sq
  have e:= (le_div_iff₀ (by positivity :0<y^2+h^2)).mp sq
  change |Real.sin T|^2*(y^2+25/16)≤25/16
  have one:|Real.sin T|^2≤1:=by nlinarith only [sq_le_sq₀ (abs_nonneg _) zero_le_one |>.mpr (Real.abs_sin_le_one T)]
  dsimp [h] at e
  linarith only [e,one]
set_option maxHeartbeats 650000 in
theorem arg_cot {z:ℂ}(hp:0<z.im):π/2-z.arg=Real.arctan (z.re/z.im):=by
  have nz:z≠0:=by rintro rfl;simp at hp
  have al:0<z.arg:=lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hp.le) (by intro h;have w:=Complex.norm_mul_sin_arg z;rw [←h,Real.sin_zero,mul_zero] at w;linarith)
  have ah:z.arg<π:=Complex.arg_lt_pi_iff.mpr (Or.inr hp.ne')
  rw [←Real.arctan_tan (x:=π/2-z.arg) (by linarith) (by linarith),Real.tan_pi_div_two_sub,Real.tan_eq_sin_div_cos,Complex.sin_arg,Complex.cos_arg nz,inv_div]
  congr 1;field_simp [hp.ne',(norm_ne_zero_iff.mpr nz)]
end Wick
end
end
section
open Complex Real Set Finset Filter Topology Polynomial
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
theorem herm_growth (d:ℕ){x:ℝ}(xp:0<x)(xd:4*(d:ℝ)≤x^2):
  0<(P0 d).eval x ∧ x/2*(P0 d).eval x≤(P0 (d+1)).eval x:=by
  induction d with
  | zero=>norm_num [P0,Polynomial.hermite_zero,Polynomial.hermite_one];linarith
  | succ d ih=>
    have l:4*(d:ℝ)≤x^2:=by push_cast at xd;linarith
    obtain ⟨dp,last⟩:=ih l
    have pos:= (mul_pos (by positivity:0<x/2) dp).trans_le last
    have recu: (P0 ((d+1)+1)).eval x=x*(P0 (d+1)).eval x-((d:ℝ)+1)*(P0 d).eval x:=by rw [P_rec (d+1),P_der d];simp
    refine ⟨pos,?_⟩;rw [recu]
    push_cast at xd
    nlinarith only [mul_le_mul_of_nonneg_left last (by positivity:0≤x/2),mul_le_mul_of_nonneg_right xd dp.le]
set_option maxHeartbeats 650000 in
theorem gammaRoot_lt_four(k:ℕ)(i:Fin k):gammaRoot k i<4*(k:ℝ):=by
  let x:=posroot k i
  have xp:0<x:=posroot_pos i
  have e:(P0 (2*k)).eval x=0:=Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp (((pr_mem k x).mp ((pr k).orderEmbOfFin_mem _ i)).1))
  by_contra! bad
  have sq:4*((2*k:ℕ):ℝ)≤x^2:=by change 4*(k:ℝ)≤x^2/2 at bad;push_cast;linarith only [bad]
  exact (herm_growth (2*k) xp sq).1.ne' e
end Wick
end
end
section
open Complex Real Set Finset Filter Topology Polynomial
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
theorem firstFour(k:ℕ):
   rPow k 0=k ∧ rPow k 1=(k:ℝ)*(2*k-1)/2 ∧
   rPow k 2=(k:ℝ)*(2*k-1)*(4*k-3)/4 ∧
   rPow k 3=(k:ℝ)*(2*k-1)*(20*(k:ℝ)^2-34*k+15)/8 ∧
   rPow k 4=(k:ℝ)*(2*k-1)*(112*(k:ℝ)^3-316*(k:ℝ)^2+310*k-105)/16:=by
  have e0:rPow k 0=k:=by simp [rPow]
  have e1:=rPow_recur k 0
  have e2:=rPow_recur k 1
  have e3:=rPow_recur k 2
  have e4:=rPow_recur k 3
  norm_num [Finset.sum_range_succ,e0] at e1 e2 e3 e4
  refine ⟨e0,?_,?_,?_,?_⟩ <;> simp only [e4,e3,e2,e1] <;> ring
set_option maxHeartbeats 650000 in
theorem root_vertical_three(k:ℕ)(hk:7≤k):
   let X:=fun i:Fin k=>2-gammaRoot k i/(k:ℝ)
   |vAvg X|≤27/25 ∧ vAvg (fun i=>(X i)^2)≤2 ∧
       39/20≤vAvg (fun i=>((X i)^2-2)^2):=by
  let K:ℝ:=k
  have K7:7≤K:=by dsimp [K];exact_mod_cast hk
  have kp:0<K:=by linarith
  let r:=gammaRoot k
  let X:=fun i:Fin k=>2-r i/K
  obtain ⟨e0,e1,e2,e3,e4⟩:=firstFour k
  have l1:vAvg X=2- rPow k 1/K^2:=by
    have f(i:Fin k):((k:ℝ)⁻¹)*X i=2/K-(1/K^2)*(r i):=by change K⁻¹*(2-r i/K)=_;field_simp [kp.ne'] <;> ring
    unfold vAvg;simp_rw [f];rw [Finset.sum_sub_distrib,←Finset.mul_sum]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,rPow,pow_one]
    dsimp only [K,r] at *;field_simp [kp.ne'] <;> ring
  have l2: vAvg (fun i=>(X i)^2)=4-4*rPow k 1/K^2+rPow k 2/K^3:=by
    have f(i:Fin k):((k:ℝ)⁻¹)*(X i)^2=4/K-4/K^2*(r i)+1/K^3*(r i)^2:=by change K⁻¹*(2-r i/K)^2=_;field_simp [kp.ne'] <;> ring
    unfold vAvg;simp_rw [f];rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    simp only [rPow,pow_one];dsimp only [r,K] at *;field_simp [kp.ne'] <;> ring
  have l4:vAvg (fun i=>((X i)^2-2)^2)=4-16*rPow k 1/K^2+20*rPow k 2/K^3-8*rPow k 3/K^4+rPow k 4/K^5:=by
    have f(i:Fin k):((k:ℝ)⁻¹)*((X i)^2-2)^2=4/K-16/K^2*(r i)+20/K^3*(r i)^2-8/K^4*(r i)^3+1/K^5*(r i)^4:=by change K⁻¹*((2-r i/K)^2-2)^2=_;field_simp [kp.ne'] <;> ring
    unfold vAvg;simp_rw [f];simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    simp only [rPow,pow_one];dsimp only [r,K] at *;field_simp [kp.ne'] <;> ring
  have l1':vAvg X=1+1/(2*K):=by rw [l1,e1];change 2-K*(2*K-1)/2/K^2=_;field_simp [kp.ne'] <;> ring
  have l2':vAvg (fun i=>(X i)^2)=(8*K^2-2*K+3)/(4*K^2):=by rw [l2,e1,e2];dsimp [K] at *;field_simp [kp.ne'] <;> ring
  have l4':vAvg (fun i=>((X i)^2-2)^2)=(32*K^4-8*K^3+152*K^2-280*K+105)/(16*K^4):=by rw [l4,e1,e2,e3,e4];dsimp [K] at *;field_simp [kp.ne'] <;> ring
  change |vAvg X|≤27/25 ∧ _ ∧ _
  change |vAvg X|≤27/25 ∧ vAvg (fun i=>(X i)^2)≤2 ∧ 39/20≤vAvg (fun i=>((X i)^2-2)^2)
  rw [l1',l2',l4',abs_of_pos (by positivity:0<1+1/(2*K))]
  constructor
  · apply (le_sub_iff_add_le').mp;apply (div_le_iff₀ (by positivity:0<2*K)).mpr;linarith only [K7]
  constructor
  · apply (div_le_iff₀ (by positivity)).mpr;linarith only [K7]
  · apply (le_div_iff₀ (by positivity)).mpr
    let t:=K-7
    have tp:0≤t:=by dsimp [t];linarith
    rw [show K=t+7 by dsimp [t] <;> ring]
    nlinarith only [pow_nonneg tp 4,pow_nonneg tp 3,sq_nonneg t,tp]
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
theorem windB_scale {k:ℕ}[NeZero k](r:Fin k→ℝ){z:ℂ}(zp:0<z.im){c:ℝ}(cp:0<c):
   windB (fun i=>c*r i) ((c:ℂ)*z)=(c:ℂ)*windB r z:=by
  have zp':0<((c:ℂ)*z).im:=by rw [Complex.im_ofReal_mul];exact mul_pos cp zp
  rw [windB_eq _ _ zp',windB_eq _ _ zp,wind,wind]
  have kn:(k:ℂ)≠0:=Nat.cast_ne_zero.mpr (NeZero.ne k)
  have p(i:Fin k):Complex.log ((c:ℂ)*z-(↑(c*r i):ℂ))=(Real.log c:ℂ)+Complex.log (z-(r i:ℂ)):=by
    rw [Complex.ofReal_mul,←mul_sub,Complex.log_ofReal_mul cp]
    intro eq;have h:=congrArg Complex.im eq;simp only [Complex.sub_im,Complex.ofReal_im,sub_zero,Complex.zero_im] at h;linarith only [h,zp]
  simp only [L,Fintype.card_fin,p,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,add_div,mul_div_cancel_left₀ _ kn,Complex.exp_add,←Complex.ofReal_exp,Real.exp_log cp]
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
def wingZ(k:ℕ)(t:ℝ):ℂ:=((2*(k:ℝ):ℝ):ℂ)+(t:ℂ)*Complex.I
set_option maxHeartbeats 650000 in
def vWing(k:ℕ)(L α:ℝ):ℂ:=Complex.I*(∫ y:ℝ in Set.Ioi 0, integrand (gammaRoot k) ((L:ℂ)*cis α) (wingZ k y))
end Wick
end
end
end

/-! ### Wick: Gaussian radial moments and the local continuation identity
A finite, degree-dependent multiplier suffices for the local convergence
argument. Computing Gamma moments avoids the stronger sharp uniform bound.
The remaining power-series interchange is adapted from @longvvy's merged proof.
-/
section
open Complex Real MeasureTheory ProbabilityTheory Set Finset Filter Topology
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
def dGQ:ℕ→ℚ
 | 0=>1
 | n+1=>((n:ℚ)+1/2)*dGQ n
theorem dGammaQ(n:ℕ):Real.Gamma ((n:ℝ)+1/2)=Real.sqrt π*(dGQ n:ℝ):=by
 induction n with
 | zero=>simp only [Nat.cast_zero,zero_add,dGQ,Rat.cast_one,mul_one];exact Real.Gamma_one_half_eq
 | succ n h=>
   rw [Nat.cast_succ,show (n:ℝ)+1+1/2=(n+1/2)+1 by ring,Real.Gamma_add_one (by positivity),h]
   simp only [dGQ,Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat];ring
theorem dGammaMO(n:ℕ):
 IntegrableOn (fun x:ℝ=>gammaPDF x*x^n) (Ioi 0) ∧ (∫x:ℝ in Ioi 0,gammaPDF x*x^n)=(dGQ n:ℝ):=by
 let s:ℝ:=(n:ℝ)+1/2
 have sp:0<s:=by dsimp only [s];positivity
 have pp:0<Real.sqrt π:=Real.sqrt_pos.mpr Real.pi_pos
 let f:=fun x:ℝ=>Real.exp (-x)*x^(s-1)
 have e(x:ℝ)(hx:x∈Ioi (0:ℝ)):f x/Real.sqrt π=gammaPDF x*x^n:=by
  have pos:0<x:=hx
  rw [gammaPDF,Real.sqrt_mul Real.pi_pos.le,Real.sqrt_eq_rpow]
  dsimp only [f]
  rw [show s-1=(n:ℝ)-(1/2:ℝ) by dsimp only [s];ring,Real.rpow_sub pos,Real.rpow_natCast,Real.sqrt_eq_rpow x]
  ring
 have inte:IntegrableOn f (Ioi 0):=Real.GammaIntegral_convergent sp
 have eq:(∫x:ℝ in Ioi 0,gammaPDF x*x^n)=∫x:ℝ in Ioi 0,f x/Real.sqrt π:=setIntegral_congr_fun measurableSet_Ioi (fun x hx=>(e x hx).symm)
 refine ⟨(inte.div_const _).congr (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx;exact e x hx),?_⟩
 rw [eq,integral_div,show (∫x:ℝ in Ioi 0,f x)=Real.Gamma s from (Real.Gamma_eq_integral sp).symm,dGammaQ]
 field_simp [pp.ne']

theorem dGQFactor(n:ℕ):(dGQ n:ℝ)≤(n.factorial:ℝ):=by
 induction n with
 | zero=>norm_num [dGQ]
 | succ n ih=>
   rw [dGQ,Nat.factorial_succ,Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Nat.cast_mul,Nat.cast_succ]
   exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
theorem dShiftedGamma(C:ℝ)(cn:0≤C)(n:ℕ):
 IntegrableOn (fun h:ℝ=>gammaPDF h*(C+h)^n) (Ioi 0) ∧
 (∫h:ℝ in Ioi 0,gammaPDF h*(C+h)^n)≤(n.factorial:ℝ)*Real.exp C:=by
 let t:=fun (i:ℕ)(h:ℝ)=>((C^i)*(n.choose i:ℝ))*(gammaPDF h*h^(n-i))
 have e(h:ℝ):gammaPDF h*(C+h)^n=∑i∈range (n+1),t i h:=by
  rw [add_pow,Finset.mul_sum];apply Finset.sum_congr rfl;intro i _
  dsimp only [t];ring
 have it(i:ℕ):IntegrableOn (t i) (Ioi 0):=(dGammaMO _).1.const_mul _
 have eq:(∫h:ℝ in Ioi 0,gammaPDF h*(C+h)^n)=∑i∈range (n+1),(C^i*(n.choose i:ℝ))*(dGQ (n-i):ℝ):=by
  simp_rw [e];rw [integral_finset_sum _ (fun i _=>it i)]
  apply Finset.sum_congr rfl;intro i _;rw [show (∫h:ℝ in Ioi 0,t i h)=_ from integral_const_mul _ _,(dGammaMO _).2]
 refine ⟨?_,?_⟩
 · simp_rw [e];exact integrable_finset_sum _ (fun i _=>it i)
 rw [eq]
 apply le_trans _ (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg cn (n+1)) (Nat.cast_nonneg n.factorial))
 rw [Finset.mul_sum];apply Finset.sum_le_sum;intro i hi
 have cap:=dGQFactor (n-i)
 have ci:0≤C^i*(n.choose i:ℝ):=mul_nonneg (pow_nonneg cn _) (Nat.cast_nonneg _)
 have nu:i≤n:=Nat.le_of_lt_succ (Finset.mem_range.mp hi)
 have b:(n.choose i:ℝ)*(i.factorial:ℝ)*((n-i).factorial:ℝ)=(n.factorial:ℝ):=by exact_mod_cast Nat.choose_mul_factorial_mul_factorial nu
 apply (mul_le_mul_of_nonneg_left cap ci).trans_eq
 rw [←b];field_simp [(show 0<(i.factorial:ℝ) by positivity).ne'] <;>ring
theorem dCoarseMomentBound(k n:ℕ):
 ∫x:ℝ,|OMA.S_mo_507347.H (2*k) x|^n ∂(gaussianReal 0 1) ≤
 (Real.exp (4*(k:ℝ))*((k*n).factorial:ℝ))/(R_conv k)^n:=by
 let C:ℝ:=4*(k:ℝ);let r:=gammaRoot k;let f:=fun h:ℝ=>|gammaP k h|^n
 have cn:0≤C:=by dsimp [C];positivity
 have cap(h:ℝ)(hp:0≤h):|gammaP k h|^n≤(C+h)^(k*n):=by
  have box(i:Fin k):|h-r i|≤C+h:=by
   have p:=gammaRoot_pos i;have u:=gammaRoot_lt_four k i
   change |h-gammaRoot k i|≤4*(k:ℝ)+h
   apply abs_le.mpr;constructor <;>linarith only [hp,p,u,cn]
  have b:|gammaP k h|≤(C+h)^k:=by
   rw [gammaP,Finset.abs_prod]
   apply le_trans (Finset.prod_le_prod (fun _ _=>abs_nonneg _) (fun j _=>box j)) _
   simp
  rw [pow_mul];exact pow_le_pow_left₀ (abs_nonneg _) b n
 have ef(x:ℝ):f (hsq x)=R_conv k^n*|OMA.S_mo_507347.H (2*k) x|^n:=by
  dsimp only [f];rw [←rc_factor,abs_mul,abs_of_pos (R_conv_pos k),mul_pow]
 have it:=integrable_H_abs_pow k n
 have fi:Integrable (fun x:ℝ=>f (hsq x)) (gaussianReal 0 1):=(it.const_mul _).congr (ae_of_all _ fun x=>(ef x).symm)
 have pdf_eq(x:ℝ):pdf x=gaussianPDFReal 0 1 x:=by simp [pdf,gaussianPDFReal,div_eq_mul_inv]
 have law:=square_law f (by simpa only [pdf_eq] using (integrable_gaussianReal_iff_mul_pdf _).mp fi)
 change (∫x:ℝ,f (hsq x) ∂(gaussianReal 0 1))=∫h:ℝ in Ioi 0,gammaPDF h*f h at law
 simp_rw [ef] at law
 rw [integral_const_mul] at law
 have co:Continuous f:=by dsimp [f,gammaP];fun_prop
 have dom:=dShiftedGamma C cn (k*n)
 have hf:IntegrableOn (fun h:ℝ=>gammaPDF h*f h) (Ioi 0):=dom.1.mono' ((gamma_cont.mul co.continuousOn).aestronglyMeasurable measurableSet_Ioi) (by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hp
  rw [Real.norm_of_nonneg (mul_nonneg (gamma_nonneg _) (pow_nonneg (abs_nonneg _) _))]
  exact mul_le_mul_of_nonneg_left (cap h hp.le) (gamma_nonneg _))
 apply (le_div_iff₀ (pow_pos (R_conv_pos k) n)).mpr
 rw [mul_comm,law]
 exact (setIntegral_mono_on hf dom.1 measurableSet_Ioi (fun h hp=>mul_le_mul_of_nonneg_left (cap h hp.le) (gamma_nonneg _))).trans (dom.2.trans_eq (mul_comm _ _))

lemma dAGammaIntegral {k : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht : t < R_conv k / 2) :
    A_series k (t : ℂ) =
      ∫ x : ℝ, E_k k (-(t : ℂ) * H_C k (x : ℂ)) ∂(gaussianReal 0 1) := by
  have htR : t < R_conv k := by linarith [R_conv_pos k]
  let f : ℕ → ℝ → ℂ := fun m x =>
    (-(t : ℂ) * H_C k (x : ℂ)) ^ m / ((k * m).factorial : ℂ)
  have hmeas : ∀ m, AEStronglyMeasurable (f m) (gaussianReal 0 1) := fun m => by
    have hcont : Continuous (f m) := by
      dsimp [f]
      refine ((continuous_const.mul ((H_C_continuous k).comp Complex.continuous_ofReal)).pow m).div_const _
    exact hcont.aestronglyMeasurable
  have hnorm_f : ∀ m x, ‖f m x‖ = t ^ m / ((k * m).factorial : ℝ) * |OMA.S_mo_507347.H (2 * k) x| ^ m := by
    intro m x
    dsimp [f]
    rw [H_C_ofReal, norm_div, norm_pow, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg ht0, Real.norm_eq_abs, mul_pow, Complex.norm_natCast]
    ring
  have hint_norm : ∀ m, Integrable (fun x => ‖f m x‖) (gaussianReal 0 1) := fun m => by
    simp_rw [hnorm_f]
    exact (integrable_H_abs_pow k m).const_mul _
  have hlint_le : ∀ m, ∫⁻ x, ‖f m x‖ₑ ∂(gaussianReal 0 1) ≤ ENNReal.ofReal (Real.exp (4*(k:ℝ))*(t / R_conv k) ^ m) := by
    intro m
    have hfm_int : Integrable (f m) (gaussianReal 0 1) :=
      (hint_norm m).mono' (hmeas m) (Filter.Eventually.of_forall (fun _ => le_rfl))
    have h1 : ∫⁻ x, ‖f m x‖ₑ ∂(gaussianReal 0 1) = ENNReal.ofReal (∫ x, ‖f m x‖ ∂(gaussianReal 0 1)) :=
      (ofReal_integral_norm_eq_lintegral_enorm hfm_int).symm
    rw [h1]
    apply ENNReal.ofReal_le_ofReal
    simp_rw [hnorm_f]
    rw [integral_const_mul]
    have hmb := dCoarseMomentBound k m
    have hfact_pos : (0 : ℝ) < ((k * m).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    calc t ^ m / ((k * m).factorial : ℝ) * ∫ x, |OMA.S_mo_507347.H (2 * k) x| ^ m ∂(gaussianReal 0 1)
        ≤ t ^ m / ((k * m).factorial : ℝ) *
            ((Real.exp (4*(k:ℝ))*((k*m).factorial:ℝ))/(R_conv k)^m) := by
          exact mul_le_mul_of_nonneg_left hmb (by positivity)
      _ = Real.exp (4*(k:ℝ))*(t/R_conv k)^m:=by
          rw [div_pow];field_simp [hfact_pos.ne',(R_conv_pos k).ne'] <;>ring
  have htsum_ne_top : ∑' m : ℕ, ∫⁻ x, ‖f m x‖ₑ ∂(gaussianReal 0 1) ≠ ⊤ := by
    have hq_nonneg : 0 ≤ t / R_conv k := div_nonneg ht0 (R_conv_pos k).le
    have hq_lt : t / R_conv k < 1 := (div_lt_one (R_conv_pos k)).mpr htR
    have hsum_q : Summable (fun m : ℕ => Real.exp (4*(k:ℝ))*(t / R_conv k) ^ m) :=
      (summable_geometric_of_lt_one hq_nonneg hq_lt).mul_left _
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (∑' m : ℕ, Real.exp (4*(k:ℝ))*(t / R_conv k) ^ m))
      ENNReal.ofReal_ne_top ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg (Real.exp_pos _).le (pow_nonneg hq_nonneg m)) hsum_q]
    exact ENNReal.tsum_le_tsum hlint_le
  have hswap := MeasureTheory.integral_tsum hmeas htsum_ne_top
  have hEk : ∀ x : ℝ, E_k k (-(t : ℂ) * H_C k (x : ℂ)) = ∑' m : ℕ, f m x := fun _ => rfl
  simp_rw [hEk]
  rw [hswap]
  dsimp [A_series]
  congr 1; ext m
  have hfm : (fun x : ℝ => f m x) = fun x : ℝ =>
      ((-1 : ℂ) ^ m * (t : ℂ) ^ m / ((k * m).factorial : ℂ)) *
        (((OMA.S_mo_507347.H (2 * k) x) ^ m : ℝ) : ℂ) := by
    ext x
    dsimp [f]
    rw [H_C_ofReal]
    push_cast
    rw [show (-(t : ℂ) * (OMA.S_mo_507347.H (2 * k) x : ℂ)) ^ m =
        (-1 : ℂ) ^ m * (t : ℂ) ^ m * (OMA.S_mo_507347.H (2 * k) x : ℂ) ^ m by
      rw [← mul_pow, ← mul_pow]; congr 1; ring]
    ring
  have hHm_int : Integrable (fun x : ℝ => (OMA.S_mo_507347.H (2 * k) x) ^ m) (gaussianReal 0 1) := by
    have hcont : Continuous (fun x : ℝ => (OMA.S_mo_507347.H (2 * k) x) ^ m) :=
      ((aeval_int_poly_continuous _).div_const _).pow m
    refine (integrable_H_abs_pow k m).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs, abs_pow]))
  have hofReal : ∫ x : ℝ, (((OMA.S_mo_507347.H (2 * k) x) ^ m : ℝ) : ℂ) ∂(gaussianReal 0 1) =
      momentC k m := Complex.ofRealCLM.integral_comp_comm hHm_int
  rw [hfm, integral_const_mul, hofReal]
  ring
theorem project_series_small {k:ℕ} (hk:3≤k) {L:ℝ} (lp:0<L) (ls:L<1/2) :
    A_series k ((R_conv k*L^k:ℝ):ℂ)=∫ h:ℝ in Set.Ioi 0,gammaPDF h • fullMode k (gammaRoot k) L h := by
  letI : NeZero k:=⟨by omega⟩
  have lpow:L^k≤L:=by simpa using pow_le_pow_of_le_one lp.le (show L≤1 by linarith) (show 1≤k by omega)
  have rp:=R_conv_pos k
  have tl:R_conv k*L^k<R_conv k/2 := by nlinarith only [mul_lt_mul_of_pos_left (lpow.trans_lt ls) rp]
  rw [dAGammaIntegral (by positivity) tl]
  simp_rw [E_real_filter L];exact square_law _ (small_full_integrable _ lp.le ls.le)

end Wick
end
end

section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
theorem rect_rotate {f:ℂ→ℂ}(fc:ContinuousOn f bankSet)(fd:DifferentiableOn ℂ f bankOpen)
   {a C p q:ℝ}(ap:0<a)(cp:0≤C)(pp:0<p)(qp:0<q)
   (bound:∀ x y:ℝ,a≤x→0≤y→ ‖f ((x:ℂ)+(y:ℂ)*I)‖≤C*Real.exp ((-p)*x+(-q)*y)):
   (∫ x:ℝ in Set.Ioi a, f (x:ℂ))=I*(∫ y:ℝ in Set.Ioi 0,f ((a:ℂ)+(y:ℂ)*I)):=by
  let Z:=fun x y:ℝ=>(x:ℂ)+(y:ℂ)*I
  let B:=fun t:ℝ=>f (t:ℂ)
  let V:=fun t:ℝ=>f (Z a t)
  have bx(x y:ℝ)(hx:a≤x)(hy:0≤y):‖f (Z x y)‖≤C*Real.exp ((-p)*x):=
    (bound x y hx hy).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr qp.le) hy])) cp)
  have byy(x y:ℝ)(hx:a≤x)(hy:0≤y):‖f (Z x y)‖≤C*Real.exp ((-q)*y):=
    (bound x y hx hy).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pp.le) (ap.le.trans hx)])) cp)
  have bc:ContinuousOn B (Set.Ioi a):=fc.comp Complex.continuous_ofReal.continuousOn (fun x hx=>⟨ap.trans hx,le_rfl⟩)
  have vc:ContinuousOn V (Set.Ioi 0):=fc.comp (show Continuous (Z a) by unfold Z;fun_prop).continuousOn (fun y hy=>by simpa [bankSet,Z] using And.intro ap hy.le)
  have bi:IntegrableOn B (Set.Ioi a):=by
    apply ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr pp) a).const_mul C).mono' (bc.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx;simpa [Z,B] using bx x 0 hx.le le_rfl
  have vi:IntegrableOn V (Set.Ioi 0):=by
    apply ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr qp) 0).const_mul C).mono' (vc.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy;exact byy a y le_rfl hy.le
  let X:=fun n:ℕ=>a+n
  have npos(n:ℕ):0≤(n:ℝ):=by positivity
  have ax(n:ℕ):a≤X n:=by dsimp [X];linarith only [npos n]
  have xn:Tendsto X atTop atTop:=tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have bottom:Tendsto (fun n:ℕ=>horiz f a (X n) 0) atTop (𝓝 (∫ x:ℝ in Set.Ioi a,B x)):=by
    simpa [horiz,B] using intervalIntegral_tendsto_integral_Ioi a bi xn
  have left:Tendsto (fun n:ℕ=>vert f a 0 (n:ℝ)) atTop (𝓝 (I*(∫ y:ℝ in Set.Ioi 0,V y))):=
    (intervalIntegral_tendsto_integral_Ioi 0 vi tendsto_natCast_atTop_atTop).const_mul I
  have dec(c:ℝ)(cp':0<c):Tendsto (fun n:ℕ=>C*Real.exp ((-c)*(n:ℝ))*(n:ℝ)) atTop (𝓝 0):=by
    have h:=((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c cp').comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C
    simpa only [Function.comp_def,Real.rpow_one,mul_zero,mul_assoc,mul_left_comm,mul_comm] using h
  have top:Tendsto (fun n:ℕ=>horiz f a (X n) (n:ℝ)) atTop (𝓝 0):=by
    apply squeeze_zero_norm (a:=fun n:ℕ=>C*Real.exp ((-q)*(n:ℝ))*(n:ℝ)) _ (dec q qp)
    intro n
    have h:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=X n) (C:=C*Real.exp ((-q)*(n:ℝ))) (f:=fun x:ℝ=>f (Z x (n:ℝ))) (fun x hx=>by rw [Set.uIoc_of_le (ax n)] at hx;exact byy x n hx.1.le (npos n))
    simpa only [horiz,Z,X,add_sub_cancel_left,abs_of_nonneg (npos n)] using h
  have right:Tendsto (fun n:ℕ=>vert f (X n) 0 (n:ℝ)) atTop (𝓝 0):=by
    apply squeeze_zero_norm (a:=fun n:ℕ=>C*Real.exp ((-p)*(n:ℝ))*(n:ℝ)) _ (dec p pp)
    intro n
    rw [vert,norm_mul,Complex.norm_I,one_mul]
    have xle:(n:ℝ)≤X n:=by dsimp [X];linarith only [ap]
    have h:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=(n:ℝ)) (C:=C*Real.exp ((-p)*(n:ℝ))) (f:=fun y:ℝ=>f (Z (X n) y)) (fun y hy=>by
      rw [Set.uIoc_of_le (npos n)] at hy
      exact (bx (X n) y (ax n) hy.1.le).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left xle (neg_nonpos.mpr pp.le))) cp))
    simpa only [Z,sub_zero,abs_of_nonneg (npos n)] using h
  have eq(n:ℕ):horiz f a (X n) 0-horiz f a (X n) (n:ℝ)+vert f (X n) 0 (n:ℝ)-vert f a 0 (n:ℝ)=0:=
    bank_rect fc fd ap (ap.trans_le (ax n)) (npos n)
  have e:=tendsto_nhds_unique (((bottom.sub top).add right).sub left) (tendsto_const_nhds.congr (fun n=>(eq n).symm))
  simpa only [sub_zero,add_zero,sub_eq_zero] using e
end Wick
end
end

section
section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
theorem quadrant_wind(k:ℕ)[NeZero k]{x y:ℝ}(hx:2*(k:ℝ)≤x)(hy:0≤y):
   let z:ℂ:=(x:ℂ)+(y:ℂ)*I
   |(windB (gammaRoot k) z).re|≤x ∧ y≤(windB (gammaRoot k) z).im:=by
  let r:=gammaRoot k
  let z:ℂ:=(x:ℂ)+(y:ℂ)*I
  let V:=windB r z
  have zx:z.re=x:=by simp [z]
  have zy:z.im=y:=by simp [z]
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have xp:0≤x:=by linarith only [kp,hx]
  have yi:y≤V.im:=by
    rcases hy.eq_or_lt with yy|yy
    · have z0:z=(x:ℂ):=by simp [z,←yy]
      change y≤(windB r z).im
      rw [z0,←yy,windB_real,Complex.im_ofReal_mul]
      apply mul_nonneg (show 0≤ampP r x by unfold ampP;positivity)
      rw [show (cis (shellPhase r x)).im=Real.sin (shellPhase r x) by simp [cis,Complex.exp_im]]
      apply Real.sin_nonneg_of_mem_Icc;rw [shellPhase,Fintype.card_fin];constructor
      · positivity
      · have hh:above r x≤k:=by simpa [above] using Finset.card_filter_le Finset.univ (fun i:Fin k=>x<r i)
        have h:((above r x:ℕ):ℝ)≤(k:ℝ):=by exact_mod_cast hh
        apply (div_le_iff₀ kp).mpr;nlinarith only [mul_le_mul_of_nonneg_right h Real.pi_pos.le]
    · exact zy ▸ wind_im_ge r (show 0<z.im by rw [zy];exact yy)
  have cap(i:Fin k): (x-r i)^2+y^2≤x^2+y^2:=by
    have n:=gammaRoot_lt_four k i;have p:=gammaRoot_pos i
    have l:0≤2*x-r i:=by linarith only [hx,n,show gammaRoot k i=r i from rfl]
    nlinarith only [mul_nonneg p.le l,show gammaRoot k i=r i from rfl]
  have norm:=wind_norm_sq_avg r z
  simp only [zx,zy] at norm
  have b:= (vAvg_mono cap).trans_eq (vAvg_const k (x^2+y^2))
  change ‖V‖^2≤_ at norm
  rw [Complex.sq_norm,Complex.normSq_apply] at norm
  have re:V.re^2≤x^2:=by linarith only [norm,b,(sq_le_sq₀ hy (hy.trans yi)).mpr yi]
  exact ⟨(sq_le_sq₀ (abs_nonneg _) xp).mp (by simpa only [sq_abs] using re),yi⟩
set_option maxHeartbeats 650000 in
theorem quadrant_integrand(k:ℕ)[NeZero k]{x y L α:ℝ}(hx:2*(k:ℝ)≤x)(hy:0≤y)(lp:0≤L)(sp:0≤Real.sin α):
   ‖integrand (gammaRoot k) ((L:ℂ)*cis α) ((x:ℂ)+(y:ℂ)*I)‖≤
      Real.sqrt (π/(2*(k:ℝ)))*Real.exp (-(1-L)*x+(-(L*Real.sin α))*y):=by
  let z:ℂ:=(x:ℂ)+(y:ℂ)*I
  let V:=windB (gammaRoot k) z
  have h:=quadrant_wind k hx hy
  change |V.re|≤x ∧ y≤V.im at h
  have c:Real.cos α*V.re≤x:=calc
    _≤|Real.cos α| * |V.re|:=(le_abs_self _).trans_eq (abs_mul _ _)
    _≤1*|V.re|:=mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
    _≤x:=by simpa only [one_mul] using h.1
  have s:=mul_le_mul_of_nonneg_left h.2 sp
  have re:(((L:ℂ)*cis α)*V).re≤L*x-L*Real.sin α*y:=by
    rw [mul_assoc,Complex.re_ofReal_mul,Complex.mul_re,cis_re,show (cis α).im=Real.sin α by simp [cis,Complex.exp_im]]
    nlinarith only [mul_le_mul_of_nonneg_left c lp,mul_le_mul_of_nonneg_left s lp]
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have zx:z.re=x:=by simp [z]
  have rho:=rho_bound (show 0<2*(k:ℝ) by positivity) z (zx.symm ▸ hx)
  rw [integrand,norm_mul,Complex.norm_exp]
  apply (mul_le_mul (Real.exp_le_exp.mpr re) rho (norm_nonneg _) (Real.exp_pos _).le).trans_eq
  rw [zx,←mul_assoc,←Real.exp_add,mul_comm];congr 2;ring
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
theorem movingLaplace_analytic (v w:ℝ→ℂ) (vc:ContinuousOn v (Set.Ioi 0)) (wc:ContinuousOn w (Set.Ioi 0))
   {C M l a:ℝ}(c0:0≤C)(m0:0≤M)(ap:0<a)(vb:∀ t:ℝ,0<t → ‖v t*Complex.exp ((l:ℂ)*w t)‖≤C*Real.exp (-a*t))
   (wb:∀ t:ℝ,0<t → ‖w t‖≤M+2*t):
   AnalyticAt ℂ (fun z:ℂ=>∫ t:ℝ in Set.Ioi 0,v t*Complex.exp (z*w t)) (l:ℂ):=by
  let U:=Metric.ball (l:ℂ) (a/4)
  let f:=fun (z:ℂ)(t:ℝ)=>v t*Complex.exp (z*w t)
  let df:=fun (z:ℂ)(t:ℝ)=>w t*f z t
  let K:=C*Real.exp ((a/4*M))
  let b:=fun t:ℝ=>K*Real.exp (-(a/2)*t)
  have kp:0≤K:=mul_nonneg c0 (Real.exp_pos _).le
  have bi:IntegrableOn b (Set.Ioi 0):=(integrableOn_exp_mul_Ioi (by linarith:-(a/2)<0) 0).const_mul K
  have xi:IntegrableOn (fun t:ℝ=>t*Real.exp (-(a/2)*t)) (Set.Ioi 0):=by
    have h:=integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=1) (b:=a/2) (by norm_num) one_pos (by positivity)
    simpa using h
  have wi:IntegrableOn (fun t:ℝ=>(M+2*t)*b t) (Set.Ioi 0):=by
    apply ((bi.const_mul M).add (xi.const_mul (2*K))).congr
    exact ae_of_all _ (fun t=>by dsimp [b];ring)
  have fc(z:ℂ):ContinuousOn (f z) (Set.Ioi 0):=vc.mul (continuousOn_const.mul wc).cexp
  have bound(z:ℂ)(zu:z∈U)(t:ℝ)(tp:0<t):‖f z t‖≤b t:=by
    have dz:‖z-(l:ℂ)‖<a/4:=by simpa [U,Metric.mem_ball,dist_eq_norm] using zu
    have diff: ((z-(l:ℂ))*w t).re ≤ a/4*(M+2*t):=(Complex.re_le_norm _).trans (by rw [norm_mul];exact mul_le_mul dz.le (wb t tp) (norm_nonneg _) (by positivity))
    have eq:f z t=(v t*Complex.exp ((l:ℂ)*w t))*Complex.exp ((z-(l:ℂ))*w t):=by
      dsimp only [f];rw [mul_assoc,←Complex.exp_add];congr 2;ring
    rw [eq,norm_mul,Complex.norm_exp]
    calc _ ≤ (C*Real.exp (-a*t))*Real.exp (a/4*(M+2*t)):=mul_le_mul (vb t tp) (Real.exp_le_exp.mpr diff) (Real.exp_pos _).le (mul_nonneg c0 (Real.exp_pos _).le)
         _=b t:=by dsimp [b,K];rw [mul_assoc,←Real.exp_add,mul_assoc,←Real.exp_add];congr 2;ring
  have D:DifferentiableOn ℂ (fun z:ℂ=>∫ t:ℝ in Set.Ioi 0,f z t) U:=by
    intro z zu
    have fi:IntegrableOn (f z) (Set.Ioi 0):=bi.mono' ((fc z).aestronglyMeasurable measurableSet_Ioi) (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht;exact bound z zu t ht)
    apply DifferentiableAt.differentiableWithinAt
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=f) (F':=df) (bound:=fun t=>(M+2*t)*b t) (Metric.isOpen_ball.mem_nhds zu)
      (Eventually.of_forall fun z=>(fc z).aestronglyMeasurable measurableSet_Ioi) fi ((wc.mul (fc z)).aestronglyMeasurable measurableSet_Ioi) _ wi
      (ae_of_all _ fun t z _=>?_)).2.differentiableAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht;intro x hx
      dsimp only [df];rw [norm_mul];exact mul_le_mul (wb t ht) (bound x hx t ht) (norm_nonneg _) (by linarith only [m0,show 0<t from ht])
    · simpa [f,df,mul_left_comm,mul_comm,mul_assoc] using (((hasDerivAt_id z).mul_const (w t)).cexp).const_mul (v t)
  exact D.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
def vWingC(k:ℕ)(α:ℝ)(z:ℂ):ℂ:=I*(∫ t:ℝ in Set.Ioi 0, integrand (gammaRoot k) (z*cis α) (wingZ k t))
set_option maxHeartbeats 650000 in
theorem vertical_deformation(k:ℕ)[NeZero k]{L α:ℝ}(lp:0<L)(ls:L<1)(sp:0<Real.sin α):
    (∫ x:ℝ in Set.Ioi (2*(k:ℝ)), integrand (gammaRoot k) ((L:ℂ)*cis α) (x:ℂ))=vWingC k α (L:ℂ):=by
  let r:=gammaRoot k
  let b:=(L:ℂ)*cis α
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  exact rect_rotate (integrand_cont r b) (integrand_diff r b) (show 0<2*(k:ℝ) by positivity)
    (Real.sqrt_nonneg (π/(2*(k:ℝ)))) (sub_pos.mpr ls) (mul_pos lp sp)
    (fun _ _ hx hy=>quadrant_integrand k hx hy lp.le sp.le)
set_option maxHeartbeats 650000 in
theorem vWing_analytic(k:ℕ)[NeZero k]{l α:ℝ}(lp:0<l)(sp:0<Real.sin α):
    AnalyticAt ℂ (vWingC k α) (l:ℂ):=by
  let r:=gammaRoot k
  let x:=2*(k:ℝ)
  let v:=fun t:ℝ=>rho (wingZ k t)
  let w:=fun t:ℝ=>cis α*windB r (wingZ k t)
  let C:=Real.sqrt (π/x)*Real.exp (-(1-l)*x)
  let a:=l*Real.sin α
  let M:=x+∑ i:Fin k,|r i|
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have xp:0<x:=by dsimp [x];positivity
  have zc:Continuous (wingZ k):=by unfold wingZ;fun_prop
  have zr(t:ℝ):(wingZ k t).re=x:=by simp [wingZ,x]
  have zi(t:ℝ):(wingZ k t).im=t:=by simp [wingZ]
  have vc:ContinuousOn v (Set.Ioi 0):=fun t _=>((rho_diff _ ((zr t).symm ▸ xp)).continuousAt.comp zc.continuousAt).continuousWithinAt
  have wc:ContinuousOn w (Set.Ioi 0):=continuousOn_const.mul ((windB_cont r).comp zc.continuousOn (fun t ht=>by simpa only [closedU,Set.mem_setOf_eq,zi] using ht.le))
  have eq(z:ℂ)(t:ℝ):v t*Complex.exp (z*w t)=integrand r (z*cis α) (wingZ k t):=by dsimp only [v,w,integrand];rw [mul_assoc z];ring
  have vb(t:ℝ)(tp:0<t):‖v t*Complex.exp ((l:ℂ)*w t)‖≤C*Real.exp (-a*t):=by
    rw [eq];apply (quadrant_integrand k (show 2*(k:ℝ)≤x from le_rfl) tp.le lp.le sp.le).trans_eq
    dsimp [C,a,x];rw [Real.exp_add,mul_assoc]
  have wb(t:ℝ)(tp:0<t):‖w t‖≤M+2*t:=by
    dsimp only [w];rw [norm_mul,cis_norm,one_mul]
    have z:‖wingZ k t‖≤x+t:=by
      apply (norm_add_le _ _).trans_eq
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos xp,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos tp,Complex.norm_I,mul_one]
    apply (windB_le r _).trans;dsimp [M];linarith only [z,tp]
  have A:=movingLaplace_analytic v w vc wc (show 0≤C by dsimp [C];positivity) (show 0≤M by dsimp [M];positivity) (mul_pos lp sp) vb wb
  have E(z:ℂ):vWingC k α z=I*(∫ t:ℝ in Set.Ioi 0,v t*Complex.exp (z*w t)):=by unfold vWingC;simp_rw [eq];rfl
  simp_rw [show vWingC k α = fun z:ℂ=>I*(∫ t:ℝ in Set.Ioi 0,v t*Complex.exp (z*w t)) from funext E]
  exact analyticAt_const.mul A
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
theorem movingLaplace_on {T:ℝ} (T0:0≤T) (v w:ℝ→ℂ) (vc:ContinuousOn v (Set.Ioi T)) (wc:ContinuousOn w (Set.Ioi T))
   {C M l a:ℝ}(c0:0≤C)(m0:0≤M)(ap:0<a)(vb:∀ t:ℝ,T<t → ‖v t*Complex.exp ((l:ℂ)*w t)‖≤C*Real.exp (-a*t))
   (wb:∀ t:ℝ,T<t → ‖w t‖≤M+2*t):
   AnalyticAt ℂ (fun z:ℂ=>∫ t:ℝ in Set.Ioi T,v t*Complex.exp (z*w t)) (l:ℂ):=by
  let U:=Metric.ball (l:ℂ) (a/4)
  let f:=fun (z:ℂ)(t:ℝ)=>v t*Complex.exp (z*w t)
  let df:=fun (z:ℂ)(t:ℝ)=>w t*f z t
  let K:=C*Real.exp ((a/4*M))
  let b:=fun t:ℝ=>K*Real.exp (-(a/2)*t)
  have kp:0≤K:=mul_nonneg c0 (Real.exp_pos _).le
  have bi:IntegrableOn b (Set.Ioi T):=(integrableOn_exp_mul_Ioi (by linarith:-(a/2)<0) T).const_mul K
  have xi:IntegrableOn (fun t:ℝ=>t*Real.exp (-(a/2)*t)) (Set.Ioi T):=by
    have h:=integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=1) (b:=a/2) (by norm_num) one_pos (by positivity)
    exact (show IntegrableOn (fun t:ℝ=>t*Real.exp (-(a/2)*t)) (Set.Ioi 0) by simpa using h).mono_set (Set.Ioi_subset_Ioi T0)
  have wi:IntegrableOn (fun t:ℝ=>(M+2*t)*b t) (Set.Ioi T):=by
    apply ((bi.const_mul M).add (xi.const_mul (2*K))).congr
    exact ae_of_all _ (fun t=>by dsimp [b];ring)
  have fc(z:ℂ):ContinuousOn (f z) (Set.Ioi T):=vc.mul (continuousOn_const.mul wc).cexp
  have bound(z:ℂ)(zu:z∈U)(t:ℝ)(tp:T<t):‖f z t‖≤b t:=by
    have dz:‖z-(l:ℂ)‖<a/4:=by simpa [U,Metric.mem_ball,dist_eq_norm] using zu
    have diff: ((z-(l:ℂ))*w t).re ≤ a/4*(M+2*t):=(Complex.re_le_norm _).trans (by rw [norm_mul];exact mul_le_mul dz.le (wb t tp) (norm_nonneg _) (by positivity))
    have eq:f z t=(v t*Complex.exp ((l:ℂ)*w t))*Complex.exp ((z-(l:ℂ))*w t):=by
      dsimp only [f];rw [mul_assoc,←Complex.exp_add];congr 2;ring
    rw [eq,norm_mul,Complex.norm_exp]
    calc _ ≤ (C*Real.exp (-a*t))*Real.exp (a/4*(M+2*t)):=mul_le_mul (vb t tp) (Real.exp_le_exp.mpr diff) (Real.exp_pos _).le (mul_nonneg c0 (Real.exp_pos _).le)
         _=b t:=by dsimp [b,K];rw [mul_assoc,←Real.exp_add,mul_assoc,←Real.exp_add];congr 2;ring
  have D:DifferentiableOn ℂ (fun z:ℂ=>∫ t:ℝ in Set.Ioi T,f z t) U:=by
    intro z zu
    have fi:IntegrableOn (f z) (Set.Ioi T):=bi.mono' ((fc z).aestronglyMeasurable measurableSet_Ioi) (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht;exact bound z zu t ht)
    apply DifferentiableAt.differentiableWithinAt
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=f) (F':=df) (bound:=fun t=>(M+2*t)*b t) (Metric.isOpen_ball.mem_nhds zu)
      (Eventually.of_forall fun z=>(fc z).aestronglyMeasurable measurableSet_Ioi) fi ((wc.mul (fc z)).aestronglyMeasurable measurableSet_Ioi) _ wi
      (ae_of_all _ fun t z _=>?_)).2.differentiableAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht;intro x hx
      dsimp only [df];rw [norm_mul];exact mul_le_mul (wb t ht) (bound x hx t ht) (norm_nonneg _) (by linarith only [m0,show 0<t from T0.trans_lt ht])
    · simpa [f,df,mul_left_comm,mul_comm,mul_assoc] using (((hasDerivAt_id z).mul_const (w t)).cexp).const_mul (v t)
  exact D.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))
end Wick
end
end
end

section
section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
theorem positive_real_wind(k:ℕ)[NeZero k]{h:ℝ}(hh:2*(k:ℝ)≤h):
   0≤(windB (gammaRoot k) (h:ℂ)).re:=by
  classical
  let r:=gammaRoot k
  let s:=Finset.univ.filter (fun i:Fin k=>h<r i)
  have kn:0<k:=Nat.pos_of_ne_zero (NeZero.ne k)
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr kn
  have ub:(∑ i∈s,r i)≤∑ i:Fin k,r i:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _=>(gammaRoot_pos i).le)
  have low:=Finset.sum_le_sum (s:=s) (fun i hi=>hh.trans ((Finset.mem_filter.mp hi).2.le))
  simp only [Finset.sum_const,nsmul_eq_mul] at low
  have all:∑ i:Fin k,r i=(k:ℝ)*((k:ℝ)-1/2):=root_sum kn
  have count:2*(s.card:ℝ)≤(k:ℝ):=by
    apply le_of_mul_le_mul_left (a:=(k:ℝ)) _ kp
    linarith only [low,ub,all,kp]
  have ph:shellPhase r h≤π/2:=by
    rw [shellPhase,Fintype.card_fin];apply (div_le_iff₀ kp).mpr
    change (s.card:ℝ)*π≤π/2*(k:ℝ)
    linarith only [mul_le_mul_of_nonneg_right count Real.pi_pos.le]
  have po:0≤ shellPhase r h:=by unfold shellPhase;positivity
  rw [windB_real,Complex.re_ofReal_mul,cis_re]
  exact mul_nonneg (by unfold ampP;positivity) (Real.cos_nonneg_of_mem_Icc ⟨by linarith only [po,Real.pi_pos],ph⟩)
set_option maxHeartbeats 650000 in
def rWingC(k:ℕ)(z:ℂ):ℂ:=∫ t:ℝ in Set.Ioi (2*(k:ℝ)),integrand (gammaRoot k) (z*cis π) (t:ℂ)
set_option maxHeartbeats 650000 in
theorem pi_point(k:ℕ)[NeZero k]{l h:ℝ}(lp:0≤l)(hh:2*(k:ℝ)≤h):
     ‖integrand (gammaRoot k) ((l:ℂ)*cis π) (h:ℂ)‖≤Real.sqrt (π/(2*(k:ℝ)))*Real.exp (-h):=by
  have c:cis π=-1:=by simp [cis,Complex.exp_pi_mul_I]
  have z:=positive_real_wind k hh
  have re:(((l:ℂ)*cis π)*windB (gammaRoot k) (h:ℂ)).re≤0:=by rw [c,mul_neg_one,neg_mul,Complex.neg_re,Complex.re_ofReal_mul];exact neg_nonpos.mpr (mul_nonneg lp z)
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have b:=rho_bound (show 0<2*(k:ℝ) by positivity) (h:ℂ) hh
  rw [integrand,norm_mul,Complex.norm_exp]
  calc _≤1*‖rho (h:ℂ)‖:=mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr re) (norm_nonneg _)
       _≤_:=by rw [one_mul,mul_comm];exact b
set_option maxHeartbeats 650000 in
theorem pi_bound(k:ℕ)[NeZero k]{l:ℝ}(lp:0≤l):
    ‖rWingC k (l:ℂ)‖≤Real.sqrt (π/(2*(k:ℝ)))*Real.exp (-2*(k:ℝ)):=by
  let a:=2*(k:ℝ)
  let d:=fun t:ℝ=>Real.exp (-(1:ℝ)*t)
  let C:=Real.sqrt (π/a)
  have it:IntegrableOn d (Set.Ioi a):=integrableOn_exp_mul_Ioi (by norm_num) a
  have w:=norm_integral_le_of_norm_le (it.const_mul C) (f:=fun t:ℝ=>integrand (gammaRoot k) ((l:ℂ)*cis π) (t:ℂ)) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy;simpa [d,C,a] using pi_point k lp hy.le)
  apply w.trans_eq
  change (∫ x:ℝ in Set.Ioi a,C*Real.exp ((-1)*x))=_
  rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num)];simp [C,a]
set_option maxHeartbeats 650000 in
theorem rWing_analytic(k:ℕ)[NeZero k]{l:ℝ}(lp:0≤l):AnalyticAt ℂ (rWingC k) (l:ℂ):=by
  let a:=2*(k:ℝ)
  let v:=fun t:ℝ=>rho (t:ℂ)
  let w:=fun t:ℝ=>cis π*windB (gammaRoot k) (t:ℂ)
  let M:=∑ i:Fin k,|gammaRoot k i|
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have ap:0<a:=by dsimp [a];positivity
  have vc:ContinuousOn v (Set.Ioi a):=fun t ht=>((rho_diff (t:ℂ) (ap.trans ht)).continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have wc:ContinuousOn w (Set.Ioi a):=continuousOn_const.mul ((windB_cont _).comp Complex.continuous_ofReal.continuousOn (fun _ _=>by simp [closedU]))
  have eq(z:ℂ)(t:ℝ):v t*Complex.exp (z*w t)=integrand (gammaRoot k) (z*cis π) (t:ℂ):=by dsimp only [v,w,integrand];rw [mul_assoc z];ring
  have A:=movingLaplace_on ap.le v w vc wc (Real.sqrt_nonneg (π/a)) (show 0≤M by dsimp [M];positivity) (show 0<(1:ℝ) by norm_num) (l:=l)
     (fun t ht=>by rw [eq];simpa only [neg_one_mul] using pi_point k lp ht.le) (fun t ht=>by
       dsimp only [w];rw [norm_mul,cis_norm,one_mul]
       have p:=windB_le (gammaRoot k) (t:ℂ);rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (ap.trans ht)] at p
       dsimp only [M];linarith only [p,ap.trans ht])
  change AnalyticAt ℂ (fun z:ℂ=>∫ t:ℝ in Set.Ioi a,integrand (gammaRoot k) (z*cis π) (t:ℂ)) (l:ℂ)
  simpa only [eq] using A
end Wick
end
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
theorem largest_above_two(m:ℕ)(hk:5≤ m+2):2*((m+2:ℕ):ℝ)<gRight m:=by
  let k:=m+2
  let K:ℝ:=k
  have K5:5≤K:=by dsimp [K,k];exact_mod_cast hk
  have kp:0<K:=by linarith
  have p:0<4*K^2-22*K+15:=by nlinarith only [mul_nonneg (sub_nonneg.mpr K5) (show 0≤4*K-2 by linarith only [K5])]
  by_contra! bad
  have e(i:Fin k):(gammaRoot k i)^3≤2*K*(gammaRoot k i)^2:=by
    have h:gammaRoot k i≤2*K:=(gmax m i).trans bad
    have t:=mul_le_mul_of_nonneg_right h (sq_nonneg (gammaRoot k i))
    linarith only [t]
  have s:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:Fin k) _=>e i)
  rw [←Finset.mul_sum] at s
  change rPow k 3≤2*K*rPow k 2 at s
  obtain ⟨_,_,h2,h3,_⟩:=firstFour k
  rw [h2,h3] at s
  change K*(2*K-1)*(20*K^2-34*K+15)/8≤2*K*(K*(2*K-1)*(4*K-3)/4) at s
  nlinarith only [s,mul_pos (mul_pos kp (show 0<2*K-1 by linarith)) p]
set_option maxHeartbeats 650000 in
def mixedWing(k:ℕ)(α:ℝ)(z:ℂ):ℂ:=if α=π then rWingC k z else vWingC k α z
set_option maxHeartbeats 650000 in
def verticalRep(m:ℕ)(z:ℂ):ℂ:=
   let k:=m+2
   let r:=gammaRoot k
   let a:=2*(k:ℝ)
   let b:=gRight m
   (k:ℂ)⁻¹*∑ j:Fin k, (massMode r (modeAngle j) (Set.Ioc 0 b) z+
      (mixedWing k (modeAngle (positiveArm j)) z/(π:ℂ)-massMode r (modeAngle (positiveArm j)) (Set.Ioc a b) z))
set_option maxHeartbeats 650000 in
theorem arm_dichotomy {k:ℕ}[NeZero k](j:Fin k):
  modeAngle (positiveArm j)=π ∨ 0<Real.sin (modeAngle (positiveArm j)):=by
  rcases (positive_le j).eq_or_lt with h|h
  · exact Or.inl h
  · apply Or.inr;apply Real.sin_pos_of_pos_of_lt_pi _ h
    have h:=arm_lower (positiveArm j)
    have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
    exact (div_pos Real.pi_pos kp).trans_le h
set_option maxHeartbeats 650000 in
theorem mix_analytic(k:ℕ)[NeZero k](j:Fin k){L:ℝ}(lp:0<L):
   AnalyticAt ℂ (mixedWing k (modeAngle (positiveArm j))) (L:ℂ):=by
  by_cases h:modeAngle (positiveArm j)=π
  · have eq:mixedWing k (modeAngle (positiveArm j))=rWingC k:=by funext z;simp [mixedWing,h]
    rw [eq];exact rWing_analytic k lp.le
  · have a:0<Real.sin (modeAngle (positiveArm j)):=(arm_dichotomy j).resolve_left h
    have eq:mixedWing k (modeAngle (positiveArm j))=vWingC k (modeAngle (positiveArm j)):=by funext z;simp [mixedWing,h]
    rw [eq];exact vWing_analytic k lp a
set_option maxHeartbeats 650000 in
theorem mixed_rep_analytic(m:ℕ){L:ℝ}(lp:0<L):AnalyticAt ℂ (verticalRep m) (L:ℂ):=by
  let k:=m+2
  let r:=gammaRoot k
  let a:=2*(k:ℝ)
  let b:=gRight m
  have ap:0≤a:=by dsimp [a];positivity
  have d(j:Fin k):AnalyticAt ℂ (massMode r (modeAngle j) (Set.Ioc 0 b)) (L:ℂ):=(massMode_diff r _ measurableSet_Ioc (R:=b) (fun _ h=>h)).analyticAt _
  have e(j:Fin k):AnalyticAt ℂ (massMode r (modeAngle (positiveArm j)) (Set.Ioc a b)) (L:ℂ):=(massMode_diff r _ measurableSet_Ioc (R:=b) (fun _ h=>⟨ap.trans_lt h.1,h.2⟩)).analyticAt _
  apply analyticAt_const.mul
  apply Finset.analyticAt_fun_sum
  intro j _
  simpa only [div_eq_mul_inv,Pi.mul_def,Pi.sub_def,Pi.add_def] using (d j).add (((mix_analytic k j lp).mul (analyticAt_const (v:=((π:ℂ)⁻¹)))).sub (e j))
set_option maxHeartbeats 650000 in
theorem vertical_split(m:ℕ)(hk:5≤ m+2){L:ℝ}(lp:0<L)(ls:L<1):
  (∫ x:ℝ in Set.Ioi 0,gammaPDF x • fullMode (m+2) (gammaRoot (m+2)) L x).re=(verticalRep m (L:ℂ)).re:=by
  let k:=m+2
  let r:=gammaRoot k
  let a:=2*(k:ℝ)
  let b:=gRight m
  have ap:0<a:=by dsimp [a,k];positivity
  have ab:a≤b:=(largest_above_two m hk).le
  have rot(j:Fin k): (∫ x:ℝ in Set.Ioi a,integrand r ((L:ℂ)*cis (modeAngle (positiveArm j))) (x:ℂ))=mixedWing k (modeAngle (positiveArm j)) (L:ℂ):=by
    by_cases h:modeAngle (positiveArm j)=π
    · simp only [h,mixedWing,if_true,rWingC];rfl
    · rw [mixedWing,if_neg h];exact vertical_deformation k lp ls ((arm_dichotomy j).resolve_left h)
  rw [normed_full r lp.le ls,verticalRep]
  have c:(k:ℂ)⁻¹=(((k:ℝ)⁻¹:ℝ):ℂ):=by simp
  change ((k:ℂ)⁻¹*_).re=((k:ℂ)⁻¹*_).re
  rw [c,Complex.re_ofReal_mul,Complex.re_ofReal_mul,Complex.re_sum,Complex.re_sum]
  congr 1;apply Finset.sum_congr rfl;intro j _
  have tail:=tail_fold_at r (fun _=> mixedWing k (modeAngle (positiveArm j)) (L:ℂ)) ap ab (gmax m) lp ls j (rot j)
  rw [int_split (ap.le.trans ab) (gamma_mode_Ioi r (modeAngle j) lp.le ls),Complex.add_re,Complex.add_re,massMode_as_integral,tail]
set_option maxHeartbeats 650000 in
theorem full_vertical_rep(m:ℕ)(hk:5≤ m+2)(G0:ℝ→ℝ)(ga0:AnalyticOnNhd ℝ G0 (Ici 0))
 (sm0:∀ t:ℝ,0<t → t<R_conv (m+2)/2 → G0 t=(A_series (m+2) (t:ℂ)).re):
 ∀ L:ℝ,0<L → G0 (R_conv (m+2)*L^(m+2))=(verticalRep m (L:ℂ)).re:=by
  let k:=m+2
  let F:=fun L:ℝ=>G0 (R_conv k*L^k)
  let G:=fun L:ℝ=>(verticalRep m (L:ℂ)).re
  have af(L:ℝ):AnalyticAt ℝ (fun x:ℝ=>R_conv k*x^k) L:=by fun_prop
  have fa:AnalyticOnNhd ℝ F (Set.Ioi 0):=fun L hl=>(ga0 _ (show 0≤R_conv k*L^k from mul_nonneg (R_conv_pos k).le (pow_nonneg hl.le _))).comp (f:=fun x:ℝ=>R_conv k*x^k) (x:=L) (af L)
  have ga:AnalyticOnNhd ℝ G (Set.Ioi 0):=fun L hl=>re_analytic_real (mixed_rep_analytic m hl)
  have same(L:ℝ)(lp:0<L)(ls:L<1/2):F L=G L:=by
    have pw:L^k≤L:=by simpa using pow_le_pow_of_le_one lp.le (show L≤1 by linarith) (show 1≤k by dsimp [k];omega)
    have rp:=R_conv_pos k
    have ir:R_conv k*L^k<R_conv k/2:=by nlinarith only [mul_lt_mul_of_pos_left (pw.trans_lt ls) rp]
    change G0 (R_conv k*L^k)=_
    rw [sm0 _ (by positivity) ir,project_series_small (show 3≤k by dsimp [k];omega) lp ls]
    exact vertical_split m hk lp (by linarith)
  apply fa.eqOn_of_preconnected_of_eventuallyEq ga isPreconnected_Ioi (show (1/4:ℝ)∈Set.Ioi 0 by norm_num)
  filter_upwards [Ioo_mem_nhds (by norm_num: (0:ℝ)<1/4) (by norm_num:(1/4:ℝ)<1/2)] with x hx
  exact same x hx.1 hx.2
end Wick
end
end
end

section
section
open Real Set Finset Filter Topology Polynomial
noncomputable section
namespace Wick
set_option maxHeartbeats 650000 in
theorem gamma_ode_eval(k:ℕ){a:ℝ}(ap:0≤a):
    a*(derivative (derivative (gammaPoly k))).eval a+
      (1/2-a)*(derivative (gammaPoly k)).eval a+(k:ℝ)*(gammaPoly k).eval a=0:=by
  let q:=gammaPoly k
  let v:ℝ[X]:=C (1/2:ℝ)*X^2
  let x:=Real.sqrt (2*a)
  have rx:x^2=2*a:=Real.sq_sqrt (by positivity)
  have vn:derivative v=X:=by rw [show v=C (1/2:ℝ)*X^2 from rfl,Polynomial.derivative_C_mul_X_sq];norm_num
  have ve:v.eval x=a:=by simp [v,rx] <;> ring
  have eq:P0 (2*k)=C ((2:ℝ)^k)*q.comp v:=gamma_poly_id k
  have h:=P_equation (2*k) x
  rw [eq] at h
  simp only [derivative_C_mul,derivative_comp,vn,derivative_mul,derivative_add,derivative_C,derivative_zero,zero_mul,zero_add,derivative_X,one_mul,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_comp,ve,Polynomial.eval_add] at h
  change a*(derivative (derivative q)).eval a+(1/2-a)*(derivative q).eval a+(k:ℝ)*q.eval a=0
  apply mul_left_cancel₀ (show (2:ℝ)^k≠0 by positivity)
  push_cast at h
  linear_combination h/2 + ((2:ℝ)^k)/2*( (derivative q).eval a-(derivative (derivative q)).eval a)*rx
end Wick
end
end
end

section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
def lobeExp(m:ℕ)(L:ℝ):ℝ:=∫ h:ℝ in Set.Ioc (gLeft m) (gRight m), gammaPDF h*Real.exp (L*ampP (gammaRoot (m+2)) h)
theorem last_grid_unit(k:ℕ)(kh:2≤k){X:ℝ}(xp:0≤X):|foldedValue k X (k/2)|≤1:=by
  let T:ℝ:=2*π*((k/2:ℕ):ℝ)/k
  have kp:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have left:π/2≤T:=by
    have n:(k:ℝ)≤4*((k/2:ℕ):ℝ):=by exact_mod_cast (show k≤4*(k/2) by omega)
    dsimp only [T];apply (le_div_iff₀ kp).mpr;linarith only [mul_le_mul_of_nonneg_left n Real.pi_pos.le]
  have right:T≤π:=by
    have n:2*((k/2:ℕ):ℝ)≤(k:ℝ):=by exact_mod_cast (show 2*(k/2)≤k by omega)
    dsimp only [T];apply (div_le_iff₀ kp).mpr;linarith only [mul_le_mul_of_nonneg_left n Real.pi_pos.le]
  change |(Complex.exp ((X:ℂ)*cis T)).re|≤1
  apply (Complex.abs_re_le_norm _).trans
  rw [Complex.norm_exp,Complex.re_ofReal_mul,cis_re];apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonneg_of_nonpos xp (Real.cos_nonpos_of_pi_div_two_le_of_le left (by linarith only [right,Real.pi_pos]))
end Wick
end
end

section
open Complex Real Set Finset Filter Topology MeasureTheory ProbabilityTheory Polynomial
noncomputable section
namespace Wick
theorem interval_modes_sum {k : ℕ} [NeZero k] (r:Fin k→ℝ) (α:Fin k→ℝ)(L a R : ℝ)(ap:0≤a) :
    (∑ j:Fin k,massMode r (α j) (Set.Ioc a R) (L:ℂ)).re =
      ∫ x:ℝ in Set.Ioc a R,gammaPDF x*∑ j:Fin k,(mode r (α j) L x).re := by
  let s:=Set.Ioc a R
  let f:=fun (j:Fin k) (x:ℝ) => (gammaPDF x:ℂ)*mode r (α j) L x
  have h(j:Fin k):IntegrableOn (f j) s := massMode_int r _ _ measurableSet_Ioc (fun _ h => ⟨ap.trans_lt h.1,h.2⟩)
  simp_rw [massMode_as_integral];rw [←integral_finsetSum Finset.univ (fun j _ => h j)]
  change RCLike.re (∫ x in s,∑ j:Fin k,f j x) = _
  rw [←integral_re (integrable_finsetSum _ (fun j _ => h j))]
  apply setIntegral_congr_fun measurableSet_Ioc;intro x _
  change (∑ j:Fin k,f j x).re=_
  simp [f,Complex.re_sum,Finset.mul_sum]
namespace Sector
variable {m:ℕ}
def otTerm(m:ℕ)(u:ℝ)(n:ℕ):ℝ:=u^n/(((m+3)*n).factorial:ℝ)*outerPair m n
theorem pair_compact_series {L:ℝ} (lp:0≤ L) :
    HasSum (otTerm m (L^(m+3:ℕ))) (((m+3:ℕ):ℝ)⁻¹*(∑ j:Fin (m+3:ℕ),massMode (gammaRoot (m+3:ℕ)) (modeAngle j) (Set.Ioc (hcut (m+3:ℕ) (m+1)) (gRight (m+1))) (L:ℂ)).re) := by
  let u:=L^(m+3:ℕ)
  let s:=Set.Ioc (hcut (m+3:ℕ) (m+1)) (gRight (m+1))
  let f:=fun (n:ℕ)(x:ℝ)=> gammaPDF x*(u*(-gammaP (m+3:ℕ) x))^n/(((m+3:ℕ)*n).factorial:ℝ)
  have ci(n:ℕ):Continuous (fun x:ℝ=>(u*(-gammaP (m+3:ℕ) x))^n/(((m+3:ℕ)*n).factorial:ℝ)):=by unfold gammaP;fun_prop
  have fi(n:ℕ):IntegrableOn (f n) s:=by
    exact (int_gamma_cont (ci n) (hcut_nn _ _)).congr (ae_of_all _ fun x=> by dsimp [f];ring)
  have gp:Continuous (gammaP (m+3:ℕ)):=by unfold gammaP;fun_prop
  obtain ⟨M,hM⟩:=isCompact_Icc.exists_bound_of_continuousOn (s:=Set.Icc (0:ℝ) (gRight (m+1))) gp.continuousOn
  have h0:0≤ M:= (norm_nonneg _).trans (hM 0 ⟨le_rfl,(gRight_pos _).le⟩)
  have up:0≤ u:=pow_nonneg lp _
  let B:=fun n:ℕ=>(u*M)^n/(n.factorial:ℝ)
  have gi:IntegrableOn gammaPDF s:=gamma_int.mono_set (fun _ hx=> (hcut_nn (m+3:ℕ) (m+1)).trans_lt hx.1)
  have dom(n:ℕ)(x:ℝ)(hx:x∈s):‖f n x‖≤ gammaPDF x*B n:=by
    rw [show ‖f n x‖=gammaPDF x*(u*‖gammaP (m+3:ℕ) x‖)^n/(((m+3:ℕ)*n).factorial:ℝ) by
        simp [f,norm_div,norm_mul,norm_pow,Real.norm_of_nonneg (gamma_nonneg x),Real.norm_of_nonneg up]]
    have hv:=pow_le_pow_left₀ (mul_nonneg up (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (hM x ⟨(hcut_nn (m+3:ℕ) (m+1)).trans hx.1.le,hx.2⟩) up) n
    have hle:n.factorial≤((m+3:ℕ)*n).factorial:=Nat.factorial_le (by nlinarith only [Nat.zero_le (m*n),Nat.zero_le n])
    have dh:=div_le_div_of_nonneg_left (pow_nonneg (mul_nonneg up h0) n) (show 0<(n.factorial:ℝ) by positivity) (show (n.factorial:ℝ)≤(((m+3:ℕ)*n).factorial:ℝ) by exact_mod_cast hle)
    rw [mul_div_assoc];apply mul_le_mul_of_nonneg_left _ (gamma_nonneg x)
    exact (div_le_div_of_nonneg_right hv (by positivity)).trans dh
  have fs:Summable (fun n=>∫ x:ℝ in s, ‖f n x‖):=by
    apply Summable.of_nonneg_of_le (fun n=> integral_nonneg (fun x=> norm_nonneg _)) _ ((Real.summable_pow_div_factorial (u*M)).mul_left (∫ x:ℝ in s,gammaPDF x))
    intro n;rw [←integral_mul_const]
    exact setIntegral_mono_on (fi n).norm (gi.mul_const _) measurableSet_Ioc (dom n)
  have it(n:ℕ):(∫ x:ℝ in s,f n x)=otTerm m u n:=by
    rw [otTerm,outerPair,←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc;intro x _
    dsimp [f];rw [mul_pow];ring
  have res:=hasSum_integral_of_summable_integral_norm fi fs
  simp_rw [it] at res
  suffices q:((m+3:ℕ):ℝ)⁻¹*(∑ j:Fin (m+3:ℕ),massMode (gammaRoot (m+3:ℕ)) (modeAngle j) (Set.Ioc (hcut (m+3:ℕ) (m+1)) (gRight (m+1))) (L:ℂ)).re=(∫ x:ℝ in s,∑' n:ℕ,f n x) by rw [q];exact res
  rw [interval_modes_sum _ _ _ _ _ (hcut_nn _ _),←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc;intro h _
  dsimp only
  rw [show ((m+3:ℕ):ℝ)⁻¹*(gammaPDF h*∑ j:Fin (m+3:ℕ),(mode (gammaRoot (m+3:ℕ)) (modeAngle j) L h).re)=gammaPDF h*(((m+3:ℕ):ℝ)⁻¹*∑ j:Fin (m+3:ℕ),(mode (gammaRoot (m+3:ℕ)) (modeAngle j) L h).re) by ring,
    uniform_E_real (m:=m),←tsum_mul_left]
  congr 1;ext n;dsimp [f,u];ring
end Sector
end Wick
end
end

section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
def modeBlock {k:ℕ}(r:Fin k→ℝ)(α:Fin k→ℝ)(L a b:ℝ):ℝ:=(∑ j:Fin k,massMode r (α j) (Set.Ioc a b) (L:ℂ)).re
def modeDensity {k:ℕ}(r:Fin k→ℝ)(α:Fin k→ℝ)(L h:ℝ):ℝ:=gammaPDF h*∑ j:Fin k,(mode r (α j) L h).re
theorem modeBlock_int {k:ℕ}[NeZero k](r:Fin k→ℝ)(α:Fin k→ℝ)(L a b:ℝ)(ap:0≤ a):
   IntegrableOn (modeDensity r α L) (Set.Ioc a b):=by
  apply int_gamma_cont _ ap
  apply continuous_finsetSum;intro j hj;exact Complex.continuous_re.comp (mode_cont r (α j) L)
theorem modeBlock_split {k:ℕ}[NeZero k](r:Fin k→ℝ)(α:Fin k→ℝ)(L:ℝ){a b c:ℝ}(ap:0≤ a)(ab:a≤ b)(bc:b≤ c):
  modeBlock r α L a c=modeBlock r α L a b+modeBlock r α L b c:=by
  unfold modeBlock;simp only [interval_modes_sum r α L a c ap,interval_modes_sum r α L a b ap,interval_modes_sum r α L b c (ap.trans ab)]
  change (∫ x:ℝ in Set.Ioc a c,modeDensity r α L x)=(∫ x:ℝ in Set.Ioc a b,modeDensity r α L x)+(∫ x:ℝ in Set.Ioc b c,modeDensity r α L x)
  rw [←Set.Ioc_union_Ioc_eq_Ioc ab bc,setIntegral_union (Set.Ioc_disjoint_Ioi_same.mono_right (fun _ hx=>hx.1)) measurableSet_Ioc (modeBlock_int r α L _ _ ap) (modeBlock_int r α L _ _ (ap.trans ab))]
theorem final_lobe_gain(m:ℕ){L:ℝ}(lp:0≤ L):
  let k:=m+2
  let r:=gammaRoot k
  let a:=gLeft m
  let b:=gRight m
  lobeExp m L-mass (Set.Ioc a b)≤ modeBlock r modeAngle L a b-modeBlock r (fun j=> modeAngle (positiveArm j)) L a b:=by
  let k:=m+2
  let r:=gammaRoot k
  let a:=gLeft m
  let b:=gRight m
  let ap:0≤ a:=(gLeft_pos m).le
  let S:=Set.Ioc a b
  let u:=modeDensity r modeAngle L
  let v:=modeDensity r (fun j=> modeAngle (positiveArm j)) L
  let w:=fun h:ℝ=>gammaPDF h*Real.exp (L*ampP r h)
  have iu:IntegrableOn u S:=modeBlock_int _ _ _ _ _ ap
  have iv:IntegrableOn v S:=modeBlock_int _ _ _ _ _ ap
  have iw:IntegrableOn w S:=int_gamma_cont ((continuous_const.mul (ampP_cont _)).rexp) ap
  have ip:IntegrableOn gammaPDF S:=gamma_int.mono_set (fun _ hh=>ap.trans_lt hh.1)
  have h:∀ᵐ x:ℝ ∂volume.restrict S,w x-gammaPDF x≤ u x-v x:=by
    rw [show volume.restrict S=volume.restrict (Set.Ioo a b) from (Measure.restrict_congr_set Ioo_ae_eq_Ioc).symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have e:=last_fold_diff r L x (gcount m hx)
    have f:=last_grid_unit k (by dsimp [k];omega) (mul_nonneg lp (amp_nonneg r x))
    have c:Real.exp (L*ampP r x)-1≤ (∑ j:Fin k,(mode r (modeAngle j) L x).re)-(∑ j:Fin k,(mode r (modeAngle (positiveArm j)) L x).re):=by linarith only [e,f,le_abs_self (foldedValue k (L*ampP r x) (k/2))]
    have p:=mul_le_mul_of_nonneg_left c (gamma_nonneg x)
    dsimp only [u,v,w,modeDensity];linarith only [p]
  have lo:=integral_mono_ae (iw.sub ip) (iu.sub iv) h
  simp only [Pi.sub_apply] at lo
  rw [integral_sub iw ip,integral_sub iu iv] at lo
  dsimp only
  unfold modeBlock
  rw [interval_modes_sum _ _ _ _ _ ap,interval_modes_sum _ _ _ _ _ ap]
  exact lo
end Wick
end
end

section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
def wingTotal(k:ℕ)(L:ℝ):ℝ:=∑ j:Fin k,(mixedWing k (modeAngle (positiveArm j)) (L:ℂ)/(π:ℂ)).re
end Wick
end
end

section
open Real Set
namespace Wick
def qArcUp (r:ℚ):ℚ:=r-r^3/3+r^5/5
def qArcLow(r:ℚ):ℚ:=qArcUp r-r^7/7
theorem atan_first_tile {x:ℝ}(xp:0≤x):
 x-x^3/3+x^5/5-x^7/7≤Real.arctan x ∧ Real.arctan x≤x-x^3/3+x^5/5:=by
  let U:=fun t:ℝ=>t-t^3/3+t^5/5
  let V:=fun t:ℝ=>U t-t^7/7
  have ud(t:ℝ):HasDerivAt U (1-t^2+t^4) t:=by
    apply ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3) |>.add ((hasDerivAt_pow 5 t).div_const 5)).congr_deriv
    norm_num <;> ring
  have vd(t:ℝ):HasDerivAt V (1-t^2+t^4-t^6) t:=by
    apply ((ud t).sub ((hasDerivAt_pow 7 t).div_const 7)).congr_deriv
    norm_num <;> ring
  have h(t:ℝ):0<1+t^2:=by positivity
  have up(t:ℝ):HasDerivAt (fun y=>U y-Real.arctan y) (t^6/(1+t^2)) t:=by
    apply ((ud t).sub (Real.hasDerivAt_arctan t)).congr_deriv;field_simp [(h t).ne'];ring
  have lo(t:ℝ):HasDerivAt (fun y=>Real.arctan y-V y) (t^8/(1+t^2)) t:=by
    apply ((Real.hasDerivAt_arctan t).sub (vd t)).congr_deriv;field_simp [(h t).ne'];ring
  have A:=monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
    (fun y _=>(up y).continuousAt.continuousWithinAt) (fun y _=>(up y).hasDerivWithinAt)
    (fun y hy=> show 0≤y^6/(1+y^2) by positivity)
  have B:=monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
    (fun y _=>(lo y).continuousAt.continuousWithinAt) (fun y _=>(lo y).hasDerivWithinAt)
    (fun y hy=> show 0≤y^8/(1+y^2) by positivity)
  have a:=A (left_mem_Icc.mpr xp) (right_mem_Icc.mpr xp) xp
  have b:=B (left_mem_Icc.mpr xp) (right_mem_Icc.mpr xp) xp
  dsimp only [U,V] at a b;norm_num at a b;exact ⟨by linarith only [b],by linarith only [a]⟩
theorem arcPi:(piQL:ℝ)≤π ∧ π≤(piQU:ℝ):=by
 constructor
 · norm_num [piQL];linarith only [Real.pi_gt_d6]
 · norm_num [piQU];linarith only [Real.pi_lt_d6]
def arcSmall(r:ℚ):ℚ×ℚ:=(qArcLow r,qArcUp r)
def arcUnit(r:ℚ):ℚ×ℚ:=if r≤1/2 then arcSmall r else
 let z:=arcSmall ((1-r)/(1+r));(piQL/4-z.2,piQU/4-z.1)
def arcPos(r:ℚ):ℚ×ℚ:=if r≤1 then arcUnit r else
 let z:=arcUnit r⁻¹;(piQL/2-z.2,piQU/2-z.1)
def arcRat(r:ℚ):ℚ×ℚ:=if r<0 then (-(arcPos (-r)).2,-(arcPos (-r)).1) else arcPos r
theorem arcSmall_ok(r:ℚ)(h:0≤r):((arcSmall r).1:ℝ)≤Real.arctan r ∧ Real.arctan r≤((arcSmall r).2:ℝ):=by
  simpa [arcSmall,qArcLow,qArcUp] using atan_first_tile (x:=(r:ℝ)) (by exact_mod_cast h)
theorem arcUnit_ok(r:ℚ)(h:0≤r)(u:r≤1):((arcUnit r).1:ℝ)≤Real.arctan r ∧ Real.arctan r≤((arcUnit r).2:ℝ):=by
 unfold arcUnit;split_ifs with rr
 · exact arcSmall_ok r h
 · let t:=(1-r)/(1+r)
   have tp:0≤t:=div_nonneg (sub_nonneg.mpr u) (by linarith only [h])
   have z:=arcSmall_ok t tp
   have wr:0≤(r:ℝ):=by exact_mod_cast h
   have a:=Real.arctan_add (x:=1) (y:=-(r:ℝ)) (by linarith only [wr])
   rw [Real.arctan_one,Real.arctan_neg] at a
   have e:Real.arctan (t:ℝ)=π/4-Real.arctan (r:ℝ):=by
     dsimp [t];push_cast;convert a.symm using 2 <;> ring
   dsimp only;push_cast;rw [e] at z;constructor <;> linarith only [z.1,z.2,arcPi.1,arcPi.2]
theorem arcPos_ok(r:ℚ)(h:0≤r):((arcPos r).1:ℝ)≤Real.arctan r ∧ Real.arctan r≤((arcPos r).2:ℝ):=by
 unfold arcPos;split_ifs with rr
 · exact arcUnit_ok r h rr
 · have rp:0<r:=by linarith only [lt_of_not_ge rr]
   have z:=arcUnit_ok r⁻¹ (inv_nonneg.mpr rp.le) (inv_le_one_of_one_le₀ (le_of_not_ge rr))
   have e:=Real.arctan_inv_of_pos (by exact_mod_cast rp:0<(r:ℝ))
   push_cast at z;rw [e] at z;dsimp only;push_cast;constructor <;> linarith only [z.1,z.2,arcPi.1,arcPi.2]
theorem arcRat_ok(r:ℚ):((arcRat r).1:ℝ)≤Real.arctan r ∧ Real.arctan r≤((arcRat r).2:ℝ):=by
 unfold arcRat;split_ifs with h
 · have z:=arcPos_ok (-r) (by linarith only [h]);push_cast at z;rw [Real.arctan_neg] at z;dsimp only;push_cast;constructor <;> linarith only [z.1,z.2]
 · exact arcPos_ok r (le_of_not_gt h)
end Wick
end

section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem pdf_unit_tail {h:ℝ}(hp:1≤ h):gammaPDF h≤ Real.exp (-h):=by
  have sq:1≤ Real.sqrt (π*h):=by
    apply (Real.le_sqrt (by norm_num) (mul_nonneg Real.pi_pos.le (zero_le_one.trans hp))).mpr
    have v:=mul_le_mul Real.pi_gt_three.le hp (by norm_num:0≤ (1:ℝ)) Real.pi_pos.le;linarith only [v]
  exact div_le_self (Real.exp_pos _).le sq
theorem pdf_tail_mass {a:ℝ}(ha:1≤ a):mass (Set.Ioi a)≤ Real.exp (-a):=by
  have ap:0≤ a:=zero_le_one.trans ha
  unfold mass
  calc _≤ ∫ x:ℝ in Set.Ioi a,Real.exp ((-1)*x):=by
          apply setIntegral_mono_on (gamma_int.mono_set (Set.Ioi_subset_Ioi ap)) (integrableOn_exp_mul_Ioi (by norm_num:-(1:ℝ)<0) a) measurableSet_Ioi
          intro x hx;simpa only [neg_one_mul] using pdf_unit_tail (ha.trans hx.le)
       _ = _ :=by rw [integral_exp_mul_Ioi (by norm_num:-(1:ℝ)<0)];ring_nf
end Wick
end
end

section
open Complex Real Set Finset Filter Topology MeasureTheory Polynomial
noncomputable section
namespace Wick
theorem gamma_eval_eq(k:ℕ)(x:ℝ):(gammaPoly k).eval x=gammaP k x:=by simp [gammaPoly,gammaP,Polynomial.eval_prod]
theorem third_deriv_pos(m:ℕ):
   0<(derivative (gammaPoly (m+3))).eval (hcut (m+3) (m+1)):=by
  let k:=m+3
  let r:=gammaRoot k
  let i:Fin k:=(Fin.last m).castSucc.castSucc
  let j:Fin k:=(Fin.last (m+1)).castSucc
  let l:Fin k:=Fin.last (m+2)
  let a:=r i
  let p:ℝ[X]:=∏ t:Fin m,(X-C (r t.castSucc.castSucc.castSucc))
  have eq:gammaPoly k=((p*(X-C (r i)))*(X-C (r j)))*(X-C (r l)):=by
    unfold gammaPoly;rw [Fin.prod_univ_castSucc,Fin.prod_univ_castSucc,Fin.prod_univ_castSucc]
  have q:hcut k (m+1)=a:=by rw [hcut_succ (by dsimp [k];omega:m<k)];rfl
  have ij:i<j:=by change m< m+1;omega
  have il:i<l:=by change m< m+2;omega
  have xj:a-r j<0:=sub_neg.mpr ((gammaRoot_inc k) ij)
  have xl:a-r l<0:=sub_neg.mpr ((gammaRoot_inc k) il)
  have pp:0<p.eval a:=by
    dsimp only [p];simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
    exact Finset.prod_pos (fun t _=> sub_pos.mpr ((gammaRoot_inc k) (show t.castSucc.castSucc.castSucc< i by exact t.isLt)))
  change 0<(derivative (gammaPoly k)).eval (hcut k (m+1));rw [q,eq]
  have d:(derivative (((p*(X-C (r i)))*(X-C (r j)))*(X-C (r l)))).eval a=p.eval a*((a-r j)*(a-r l)):=by
    simp [derivative_mul,derivative_sub,a];ring
  rw [d];exact mul_pos pp (mul_pos_of_neg_of_neg xj xl)
def gammaPrim(k:ℕ)(x:ℝ):ℝ:=Real.sqrt x*Real.exp (-x)*(derivative (gammaPoly k)).eval x/((k:ℝ)*Real.sqrt π)
theorem gammaPrim_der(k:ℕ)(hk:0<k){x:ℝ}(xp:0<x):
  HasDerivAt (gammaPrim k) (gammaPDF x*(-gammaP k x)) x:=by
  let q:=gammaPoly k
  let D:=(k:ℝ)*Real.sqrt π
  let p:=(derivative q).eval x
  let t:=(derivative (derivative q)).eval x
  let E:=Real.exp (-x)
  let Z:=Real.sqrt x
  have kp:0<(k:ℝ):=by exact_mod_cast hk
  have zp:0<Z:=Real.sqrt_pos.mpr xp
  have pp:0<Real.sqrt π:=Real.sqrt_pos.mpr Real.pi_pos
  have sz:Z^2=x:=Real.sq_sqrt xp.le
  have da:=(((Real.hasDerivAt_sqrt xp.ne').mul ((hasDerivAt_id x).neg.exp)).mul (Polynomial.hasDerivAt (derivative q) x)).div_const D
  apply da.congr_deriv
  have ode:=gamma_ode_eval k xp.le
  change x*t+(1/2-x)*p+(k:ℝ)*q.eval x=0 at ode
  change ((1/(2*Z)*E+Z*(E*(-1)))*p+Z*E*t)/D=gammaPDF x*(-gammaP k x)
  calc _ = E/(Z*D)*(x*t+(1/2-x)*p) :=by rw [←sz];field_simp [zp.ne',show D≠0 from (mul_pos kp pp).ne'];ring
       _ = E/(Z*D)*(-(k:ℝ)*q.eval x) :=by congr 1;linarith only [ode]
       _ = _ :=by rw [gammaPDF,Real.sqrt_mul Real.pi_pos.le,←gamma_eval_eq];change E/(Z*((k:ℝ)*Real.sqrt π))*(-(k:ℝ)*q.eval x)=E/(Real.sqrt π*Z)*(-q.eval x);field_simp [zp.ne',kp.ne',pp.ne'] <;> ring
theorem integral_gammaP_first(k:ℕ)(hk:0<k){b:ℝ}(bp:0≤b):
 (∫ x:ℝ in Set.Ioc 0 b,gammaPDF x*(-gammaP k x))=gammaPrim k b:=by
  have ci:Continuous (gammaPrim k):=by unfold gammaPrim;fun_prop
  have it:IntegrableOn (fun x=>gammaPDF x*(-gammaP k x)) (Set.Ioc 0 b):=int_gamma_cont ((show Continuous (gammaP k) by unfold gammaP;fun_prop).neg) le_rfl
  have q:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le bp ci.continuousOn (fun x hx=>gammaPrim_der k hk hx.1) ((intervalIntegrable_iff_integrableOn_Ioc_of_le bp).mpr it)
  rw [intervalIntegral.integral_of_le bp] at q
  simpa [gammaPrim] using q
theorem positive_inner_linear(m:ℕ):0≤ Sector.pInner (m:=m) 1:=by
  let k:=m+3
  let b:=hcut k (m+1)
  have b0:0≤b:=hcut_nn _ _
  have q:=integral_gammaP_first k (by dsimp [k];omega) b0
  unfold Sector.pInner;simp only [pow_one];rw [q,gammaPrim]
  have d:0≤(derivative (gammaPoly k)).eval b:=(third_deriv_pos m).le
  exact div_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) d) (by positivity)
end Wick
end
end

section
open Complex Real Set Finset Filter Topology Polynomial MeasureTheory
noncomputable section
namespace Wick
def shellValue(X θ:ℝ):ℝ:=(Complex.exp ((X:ℂ)*cis θ)).re
def shellGrid(k n:ℕ)(X:ℝ)(i:ℕ):ℝ:=shellValue X (π*(2*(i:ℝ)+1-(n:ℝ))/(k:ℝ))
theorem sum_shift_edges(g:ℕ→ℝ)(p n:ℕ):
 (∑i∈Finset.range p,(g i-g (i+n)))=(∑i∈Finset.range n,g i)-∑i∈Finset.range n,g (p+i):=by
  have a:=Finset.sum_range_add g p n
  have b:=Finset.sum_range_add g n p
  rw [Nat.add_comm n p] at b
  rw [Finset.sum_sub_distrib]
  simp only [Nat.add_comm n] at b
  linarith only [a,b]
theorem any_shell_fold{k:ℕ}[NeZero k](r:Fin k→ℝ)(L h:ℝ):
 let n:=above r h
 let X:=L*ampP r h
 (∑j:Fin k,(mode r (modeAngle j) L h).re)-(∑j:Fin k,(mode r (modeAngle (positiveArm j)) L h).re)=
  (∑i∈Finset.range n,shellGrid k n X i)-∑i∈Finset.range n,shellGrid k n X (k/2+i):=by
  let n:=above r h
  let X:=L*ampP r h
  let f:=fun j:Fin k=> shellValue X (modeAngle j+(n:ℝ)*π/k)
  let g:=shellGrid k n X
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have val(j:Fin k):(mode r (modeAngle j) L h).re=f j:=by rw [mode_eval];rfl
  have id(i:Fin k):f i.rev-f (positiveArm i.rev)=(if i.val<k/2 then g i.val-g (i.val+n) else 0):=by
    by_cases low:i.val<k/2
    · rw [if_pos low,positiveArm,if_neg (fun h=>by have v:2*i.rev.val+1≤k:=(modeAngle_le_pi_iff _).mp h;rw [Fin.val_rev] at v;omega),Fin.rev_rev]
      dsimp only [f,g,shellGrid]
      rw [arm_rev]
      have e:2*π-modeAngle i+(n:ℝ)*π/k=2*π-(π*(2*(i.val:ℝ)+1-(n:ℝ))/k):=by unfold modeAngle;ring
      have j:modeAngle i+(n:ℝ)*π/k=π*(2*((i.val+n:ℕ):ℝ)+1-(n:ℝ))/k:=by unfold modeAngle;push_cast;ring
      rw [e,j];dsimp [shellValue];rw [real_fold_fun]
    · rw [if_neg low,positiveArm,if_pos ((modeAngle_le_pi_iff _).mpr (by rw [Fin.val_rev];omega)),sub_self]
  dsimp only;simp_rw [val]
  rw [←Finset.sum_sub_distrib,←Equiv.sum_comp Fin.revPerm (fun j:Fin k=>f j-f (positiveArm j))]
  change (∑i:Fin k,(f i.rev-f (positiveArm i.rev)))=_
  simp_rw [id]
  rw [Fin.sum_univ_eq_sum_range (f:=fun i:ℕ=>if i<k/2 then g i-g (i+n) else 0)]
  have eq:(∑ i∈Finset.range k,if i<k/2 then g i-g (i+n) else 0)=∑i∈Finset.range (k/2),(g i-g (i+n)):=by
    rw [←Finset.sum_filter];congr 1;ext i;simp;omega
  rw [eq,sum_shift_edges]
theorem shell_far_unit{k n i:ℕ}[NeZero k](hk:2*n≤k)(hi:i<n){X:ℝ}(xp:0≤X):
 |shellGrid k n X (k/2+i)|≤1:=by
  let j:=k/2+i
  let θ:=π*(2*(j:ℝ)+1-(n:ℝ))/(k:ℝ)
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have l:k+2*n≤2*(2*j+1):=by dsimp [j];omega
  have u:2*(2*j+1)≤3*k+2*n:=by dsimp [j];omega
  have lr:(k:ℝ)+2*(n:ℝ)≤2*(2*(j:ℝ)+1):=by exact_mod_cast l
  have ur:2*(2*(j:ℝ)+1)≤3*(k:ℝ)+2*(n:ℝ):=by exact_mod_cast u
  have th1:π/2≤θ:=(le_div_iff₀ kp).mpr (by linarith only [mul_le_mul_of_nonneg_left lr Real.pi_pos.le])
  have th2:θ≤π+π/2:=(div_le_iff₀ kp).mpr (by linarith only [mul_le_mul_of_nonneg_left ur Real.pi_pos.le])
  have ang:=Real.cos_nonpos_of_pi_div_two_le_of_le th1 th2
  have h:=Complex.abs_re_le_norm (Complex.exp ((X:ℂ)*cis θ))
  rw [Complex.norm_exp,Complex.re_ofReal_mul,cis_re] at h
  exact h.trans (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos xp ang))
end Wick
end
end

section
open Real Set Finset Filter Topology Polynomial
noncomputable section
namespace Wick
def boxTape(b c:ℤ):ℕ→ℤ×ℤ
 | 0=>(1,1)
 | k+1=>let (u,v):=boxTape b c k
        let w:=2*b*v-(2*(k:ℤ)+1)*c*u
        (w,w-(2*(k:ℤ)+2)*c*v)
theorem he_two_term(n:ℕ)(x:ℝ):
 (P0 (n+2)).eval x=x*(P0 (n+1)).eval x-((n:ℝ)+1)*(P0 n).eval x:=by
  rw [P_rec (n+1),P_der n];simp
theorem boxTape_hermite(b c:ℤ)(x:ℝ)(xx:(c:ℝ)*x^2=2*b)(k:ℕ):
 (c:ℝ)^k*(P0 (2*k)).eval x=((boxTape b c k).1:ℝ) ∧
 (c:ℝ)^k*(P0 (2*k+1)).eval x=x*((boxTape b c k).2:ℝ):=by
  induction k with
  | zero=> simp [boxTape,P0,Polynomial.hermite_zero,Polynomial.hermite_one]
  | succ k ih=>
    have e:=he_two_term (2*k) x
    have o:=he_two_term (2*k+1) x
    have even:(c:ℝ)^(k+1)*(P0 (2*k+2)).eval x=
        2*(b:ℝ)*((boxTape b c k).2:ℝ)-(2*(k:ℝ)+1)*(c:ℝ)*((boxTape b c k).1:ℝ):=by
      rw [e];push_cast
      calc _ = (c:ℝ)*x*((c:ℝ)^k*(P0 (2*k+1)).eval x)-
            (2*(k:ℝ)+1)*(c:ℝ)*((c:ℝ)^k*(P0 (2*k)).eval x):=by ring
           _ = _:=by rw [ih.1,ih.2];linear_combination ((boxTape b c k).2:ℝ)*xx
    have odd:(c:ℝ)^(k+1)*(P0 (2*k+1+2)).eval x=x*(2*(b:ℝ)*((boxTape b c k).2:ℝ)
        -(2*(k:ℝ)+1)*(c:ℝ)*((boxTape b c k).1:ℝ)-(2*(k:ℝ)+2)*(c:ℝ)*((boxTape b c k).2:ℝ)):=by
      rw [o];push_cast
      calc _=x*((c:ℝ)^(k+1)*(P0 (2*k+2)).eval x)-(2*(k:ℝ)+2)*(c:ℝ)*((c:ℝ)^k*(P0 (2*k+1)).eval x):=by ring
           _=_:=by rw [even,ih.2];ring
    rw [show 2*(k+1)=2*k+2 by omega,show 2*k+2+1=2*k+1+2 by omega]
    simp only [boxTape];push_cast;exact ⟨even,odd⟩
theorem boxTape_eval(k:ℕ)(b c:ℤ)(bp:0≤b)(cp:0<c):
 (2*(c:ℝ))^k*gammaP k ((b:ℝ)/c)=((boxTape b c k).1:ℝ):=by
  let y:ℝ:=(b:ℝ)/c
  let x:=Real.sqrt (2*y)
  have cr:0<(c:ℝ):=by exact_mod_cast cp
  have yr:0≤y:=div_nonneg (by exact_mod_cast bp) cr.le
  have xx:x^2=2*y:=Real.sq_sqrt (mul_nonneg (by norm_num) yr)
  have eq:(c:ℝ)*x^2=2*b:=by rw [xx];dsimp [y];field_simp [cr.ne']
  have h:=(boxTape_hermite b c x eq k).1
  have gp:=gammaProd k x
  rw [xx,show 2*y/2=y by ring] at gp
  change (P0 (2*k)).eval x/2^k=gammaP k y at gp
  change _*gammaP k y=_
  rw [←gp];calc _=(c:ℝ)^k*(P0 (2*k)).eval x:=by rw [mul_pow];field_simp
                _=_:=h
theorem geometric_root_boxes(k:ℕ)(a b:Fin k→ℝ)(width:∀i,a i≤b i)
    (sep:∀i j,i<j→b i<a j)(sign:∀i,gammaP k (a i)*gammaP k (b i)<0):
    ∀i,gammaRoot k i∈Icc (a i) (b i):=by
  classical
  have co:Continuous (gammaP k):=by unfold gammaP;fun_prop
  have ex(i:Fin k):∃j:Fin k,gammaRoot k j∈Icc (a i) (b i):=by
    have hv:∃x∈Icc (a i) (b i),gammaP k x=0:=by
      rcases mul_neg_iff.mp (sign i) with v|v
      · exact intermediate_value_Icc' (width i) co.continuousOn ⟨v.2.le,v.1.le⟩
      · exact intermediate_value_Icc (width i) co.continuousOn ⟨v.1.le,v.2.le⟩
    obtain ⟨x,hx,e⟩:=hv;unfold gammaP at e
    obtain ⟨j,_,hj⟩:=Finset.prod_eq_zero_iff.mp e
    exact ⟨j,sub_eq_zero.mp hj ▸ hx⟩
  choose J hJ using ex
  have mo:StrictMono J:=by
    intro i j h;apply (gammaRoot_inc k).lt_iff_lt.mp
    exact (hJ i).2.trans_lt ((sep i j h).trans_le (hJ j).1)
  intro i
  have id:J i=i:=le_antisymm (mo.le_id i) (mo.id_le i)
  simpa only [id] using hJ i
end Wick
end
end

section
open Real Set Finset Filter Topology Polynomial
noncomputable section
namespace Wick
def rootTableOK(k:ℕ)(c:ℤ)(A:Fin k→ℤ):Prop:=
  0<c ∧ (∀i,0≤A i ∧ (boxTape (A i) c k).1*(boxTape (A i+1) c k).1<0) ∧
    ∀i j:Fin k,i<j→A i+1<A j
theorem rootTable_sound(k:ℕ)(c:ℤ)(A:Fin k→ℤ)(ok:rootTableOK k c A):
 ∀i,gammaRoot k i∈Icc ((A i:ℝ)/c) (((A i+1:ℤ):ℝ)/c):=by
  have cp:0<(c:ℝ):=by exact_mod_cast ok.1
  apply geometric_root_boxes k
  · intro i;push_cast;exact div_le_div_of_nonneg_right (by linarith) cp.le
  · intro i j h
    exact (div_lt_div_iff_of_pos_right cp).mpr (by exact_mod_cast ok.2.2 i j h)
  · intro i
    have p:=boxTape_eval k (A i) c (ok.2.1 i).1 ok.1
    have q:=boxTape_eval k (A i+1) c (by have h:0≤A i:=(ok.2.1 i).1;omega) ok.1
    have z:((boxTape (A i) c k).1:ℝ)*((boxTape (A i+1) c k).1:ℝ)<0:=by exact_mod_cast (ok.2.1 i).2
    rw [←p,←q] at z
    have mp:0<(2*(c:ℝ))^k*(2*(c:ℝ))^k:=by positivity
    have zz:(2*(c:ℝ))^k*(2*(c:ℝ))^k*(gammaP k ((A i:ℝ)/c)*gammaP k (((A i+1:ℤ):ℝ)/c))<0:=by convert z using 1 <;> ring
    rcases mul_neg_iff.mp zz with h|h
    · exact h.2
    · linarith only [mp,h.1]
end Wick
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
def boxNormLo (l h a b:ℝ):ℝ:=max 0 (max (l-b) (a-h))
def boxNormHi (l h a b:ℝ):ℝ:=max (h-a) (b-l)
theorem norm_in_rectangle {r x l h a b:ℝ}(rr:r∈Icc l h)(xx:x∈Icc a b):
 boxNormLo l h a b≤|x-r| ∧ |x-r|≤boxNormHi l h a b:=by
  have ar:=le_abs_self (x-r)
  have ra:=neg_le_abs (x-r)
  constructor
  · exact max_le (abs_nonneg _) (max_le (by linarith only [rr.1,xx.2,ra]) (by linarith only [rr.2,xx.1,ar]))
  · unfold boxNormHi;apply abs_le.mpr;constructor
    · linarith only [le_max_left (h-a) (b-l),rr.2,xx.1]
    · linarith only [le_max_right (h-a) (b-l),rr.1,xx.2]
theorem amp_box{k:ℕ}[NeZero k](r l h:Fin k→ℝ){a b x A B:ℝ}(rr:∀i,r i∈Icc (l i) (h i))(xx:x∈Icc a b)
    (ap:0≤A)(bp:0≤B)(lo:A^k≤∏i,boxNormLo (l i) (h i) a b)(hi:(∏i,boxNormHi (l i) (h i) a b)≤B^k):
    A≤ampP r x ∧ ampP r x≤B:=by
  have kz:k≠0:=NeZero.ne k
  have v:(ampP r x)^k=∏i,|x-r i|:=by
    rw [ampP,Fintype.card_fin,Real.rpow_inv_natCast_pow (Finset.prod_nonneg (fun _ _=>abs_nonneg _)) kz]
  have m:=Finset.prod_le_prod (s:=Finset.univ) (fun (i:Fin k) _=>le_max_left 0 (max (l i-b) (a-h i)))
      (fun i _=>(norm_in_rectangle (rr i) xx).1)
  have n:=Finset.prod_le_prod (s:=Finset.univ) (fun (i:Fin k) _=>abs_nonneg (x-r i))
      (fun i _=>(norm_in_rectangle (rr i) xx).2)
  have am:=amp_nonneg r x
  constructor
  · apply (pow_le_pow_iff_left₀ ap am kz).mp;rw [v];exact lo.trans m
  · apply (pow_le_pow_iff_left₀ am bp kz).mp;rw [v];exact n.trans hi
theorem second_fold_floor{k:ℕ}[NeZero k](k4:4≤k)(r:Fin k→ℝ){L h:ℝ}(lp:0≤L)(n2:above r h=2):
 -(2*Real.exp (L*ampP r h*Real.cos (π/k))+2)≤
  (∑j:Fin k,(mode r (modeAngle j) L h).re)-(∑j:Fin k,(mode r (modeAngle (positiveArm j)) L h).re):=by
  let X:=L*ampP r h
  let g:=shellGrid k 2 X
  have xp:0≤X:=mul_nonneg lp (amp_nonneg r h)
  have bound(θ:ℝ):|shellValue X θ|≤Real.exp (X*Real.cos θ):=by
    have p:=Complex.abs_re_le_norm (Complex.exp ((X:ℂ)*cis θ))
    rwa [Complex.norm_exp,Complex.re_ofReal_mul,cis_re] at p
  have g0:g 0=shellValue X (-(π/k)):=by dsimp [g,shellGrid];congr 1;push_cast;ring
  have g1:g 1=shellValue X (π/k):=by dsimp [g,shellGrid];congr 1;push_cast;ring
  have h0:= (abs_le.mp (bound (-(π/k)))).1
  rw [Real.cos_neg,←g0] at h0
  have h1:= (abs_le.mp (bound (π/k))).1
  rw [←g1] at h1
  have z0:= (abs_le.mp (shell_far_unit (n:=2) (i:=0) k4 (by decide) xp)).2
  have z1:= (abs_le.mp (shell_far_unit (n:=2) (i:=1) k4 (by decide) xp)).2
  rw [any_shell_fold,n2]
  change -(2*Real.exp (X*Real.cos (π/k))+2)≤(∑i∈Finset.range 2,g i)-∑i∈Finset.range 2,g (k/2+i)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.add_zero]
  change g (k/2+0)≤1 at z0
  change g (k/2+1)≤1 at z1
  simp only [Nat.add_zero] at z0
  linarith only [h0,h1,z0,z1]
end Wick
end
end
end

section
open Real Complex Finset Filter Topology
namespace Wick
def iPowQ(x:ℚ):ℕ→ℚ×ℚ
 | 0=>(1,0)
 | n+1=>let p:=iPowQ x n
       (-p.2*x,p.1*x)
theorem iPowQ_eq(x:ℚ)(n:ℕ):((((x:ℝ):ℂ)*I)^n).re=((iPowQ x n).1:ℝ) ∧
    ((((x:ℝ):ℂ)*I)^n).im=((iPowQ x n).2:ℝ):=by
  induction n with
  | zero=> simp [iPowQ]
  | succ n ih=>
    have z:(((x:ℝ):ℂ)*I).re=0:=by simp [Complex.mul_re]
    have w:(((x:ℝ):ℂ)*I).im=(x:ℝ):=by simp [Complex.mul_im]
    constructor
    · rw [pow_succ,Complex.mul_re,ih.1,ih.2,z,w];simp [iPowQ]
    · rw [pow_succ,Complex.mul_im,ih.1,ih.2,z,w];simp [iPowQ]
def cosTile(n:ℕ)(x:ℚ):ℚ:=∑j∈Finset.range n,(iPowQ x j).1/(j.factorial:ℚ)
def sinTile(n:ℕ)(x:ℚ):ℚ:=∑j∈Finset.range n,(iPowQ x j).2/(j.factorial:ℚ)
theorem quadrant_tile(x:ℚ)(xx:|(x:ℝ)|≤5):
 |Real.sin (x:ℝ)-(sinTile 24 x:ℝ)|≤1/10000 ∧
 |Real.cos (x:ℝ)-(cosTile 24 x:ℝ)|≤1/10000:=by
  let z:ℂ:=((x:ℝ):ℂ)*I
  let P:ℂ:=∑j∈Finset.range 24,z^j/(j.factorial:ℂ)
  have nz:‖z‖=|(x:ℝ)|:=by simp [z,norm_mul,Real.norm_eq_abs]
  have rem:=Complex.exp_bound' (x:=z) (n:=24) (by rw [nz];norm_num;linarith only [xx])
  change ‖Complex.exp z-P‖≤_ at rem
  have er:‖Complex.exp z-P‖≤1/10000:=by
    apply rem.trans
    rw [nz];have pow:=pow_le_pow_left₀ (abs_nonneg (x:ℝ)) xx 24
    norm_num [Nat.factorial] at pow ⊢;linarith only [pow]
  have eq(j:ℕ):z^j/(j.factorial:ℂ)=z^j/((j.factorial:ℝ):ℂ):=by norm_cast
  have pr:P.re=(cosTile 24 x:ℝ):=by
    dsimp only [P,cosTile];rw [Complex.re_sum];push_cast;apply Finset.sum_congr rfl;intro i hi
    rw [eq,Complex.div_ofReal_re,(iPowQ_eq x i).1]
  have pi:P.im=(sinTile 24 x:ℝ):=by
    dsimp only [P,sinTile];rw [Complex.im_sum];push_cast;apply Finset.sum_congr rfl;intro i hi
    rw [eq,Complex.div_ofReal_im,(iPowQ_eq x i).2]
  have ri:=(Complex.abs_im_le_norm (Complex.exp z-P)).trans er
  have rr:=(Complex.abs_re_le_norm (Complex.exp z-P)).trans er
  rw [Complex.sub_im,pi,Complex.exp_im] at ri
  rw [Complex.sub_re,pr,Complex.exp_re] at rr
  simpa [z,Complex.mul_im,Complex.mul_re] using And.intro ri rr
theorem quadrant_cell(x:ℝ)(q:ℚ){ε:ℝ}(qq:|(q:ℝ)|≤5)(xx:|x-q|≤ε):
 |Real.sin x-(sinTile 24 q:ℝ)|≤ε+1/10000 ∧ |Real.cos x-(cosTile 24 q:ℝ)|≤ε+1/10000:=by
  have h:=quadrant_tile q qq
  constructor
  · exact (abs_sub_le _ _ _).trans (add_le_add ((Real.abs_sin_sub_sin_le x q).trans xx) h.1)
  · exact (abs_sub_le _ _ _).trans (add_le_add ((Real.abs_cos_sub_cos_le x q).trans xx) h.2)
end Wick
end

section
open Complex Real Set Finset Filter Topology MeasureTheory Polynomial
noncomputable section
namespace Wick
theorem log_quadratic_cap {x:ℝ}(xm:-1<x)(xp:x≤1):
 Real.log (1+x)≤x-(3/10)*x^2:=by
  let G:=fun y:ℝ=>y-(3/10)*y^2-Real.log (1+y)
  let D:=fun y:ℝ=>(y*(2-3*y))/(5*(1+y))
  have gd(y:ℝ)(hyp:-1<y):HasDerivAt G (D y) y:=by
    have ad:HasDerivAt (fun t:ℝ=>1+t) 1 y:=by simpa using (hasDerivAt_id y).const_add 1
    have nz:1+y≠0:=by linarith
    apply (((hasDerivAt_id y).sub ((hasDerivAt_pow 2 y).const_mul (3/10:ℝ))).sub (ad.log nz)).congr_deriv
    dsimp [D];field_simp [nz];ring
  have inc {a b:ℝ}(am:-1<a)(ab:a≤b)(pos:∀t∈Set.Icc a b,0≤D t):G a≤G b:=by
    have dd(t:ℝ)(ht:t∈Set.Icc a b):HasDerivAt G (D t) t:=gd t (am.trans_le ht.1)
    exact (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun t ht=>(dd t ht).continuousAt.continuousWithinAt)
      (fun t ht=>(dd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht=>pos t (interior_subset ht))) (Set.left_mem_Icc.mpr ab) (Set.right_mem_Icc.mpr ab) ab
  have dec {a b:ℝ}(am:-1<a)(ab:a≤b)(neg:∀t∈Set.Icc a b,D t≤0):G b≤G a:=by
    have dd(t:ℝ)(ht:t∈Set.Icc a b):HasDerivAt G (D t) t:=gd t (am.trans_le ht.1)
    exact (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (fun t ht=>(dd t ht).continuousAt.continuousWithinAt)
      (fun t ht=>(dd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht=>neg t (interior_subset ht))) (Set.left_mem_Icc.mpr ab) (Set.right_mem_Icc.mpr ab) ab
  have z:G 0=0:=by norm_num [G]
  have one:0≤G 1:=by
    have v:=Real.sum_le_exp_of_nonneg (by norm_num:0≤(7/10:ℝ)) 4
    norm_num [Finset.sum_range_succ,Nat.factorial] at v
    have l:=Real.log_le_log (by norm_num:0<(2:ℝ)) (show 2≤Real.exp (7/10) by linarith only [v])
    rw [Real.log_exp] at l
    norm_num [G];linarith only [l]
  have res:0≤G x:=by
    rcases le_total x 0 with h|h
    · rw [←z];apply dec xm h
      intro t ht;exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ht.2 (by linarith only [ht.2])) (by linarith only [xm,ht.1])
    rcases le_total x (2/3) with v|v
    · rw [←z];apply inc (by norm_num) h
      intro t ht;exact div_nonneg (mul_nonneg ht.1 (by linarith only [v,ht.2])) (by linarith only [ht.1])
    · apply one.trans (dec xm xp ?_)
      intro t ht;exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith only [v,ht.1]) (by linarith only [v,ht.1])) (by linarith only [v,ht.1])
  exact sub_nonneg.mp res
theorem wind_eq_sq_log {k:ℕ}[NeZero k](r:Fin k→ℝ){z:ℂ}(zp:0<z.im):
 ‖windB r z‖^2=Real.exp (vAvg (fun i=>Real.log ((z.re-r i)^2+z.im^2))):=by
  have pos(i:Fin k):0<‖z-(r i:ℂ)‖:=norm_pos_iff.mpr (by intro e;have v:=congrArg Complex.im e;simp at v;linarith only [zp,v])
  have h(i:Fin k):Real.log ((z.re-r i)^2+z.im^2)=2*Real.log ‖z-(r i:ℂ)‖:=by
    rw [show (z.re-r i)^2+z.im^2=‖z-(r i:ℂ)‖^2 by rw [Complex.sq_norm,Complex.normSq_apply];simp [sq],Real.log_pow];norm_num
  have eq:(L r z/(Fintype.card (Fin k):ℂ)).re=vAvg (fun i=>Real.log ‖z-(r i:ℂ)‖):=by
    rw [Fintype.card_fin,show (k:ℂ)=((k:ℝ):ℂ) by simp,Complex.div_ofReal_re]
    unfold L vAvg;simp only [Complex.re_sum,Complex.log_re,←Finset.mul_sum];ring
  rw [windB_eq r z zp,wind,Complex.norm_exp,←Real.exp_nat_mul,eq];congr 1
  simp_rw [h];unfold vAvg;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;push_cast;ring
theorem log_wing_mass {k:ℕ}[NeZero k](r:Fin k→ℝ){z:ℂ}(zp:0<z.im)
    (xs:∀i,(z.re-r i)^2≤4)(m2:vAvg (fun i=>(z.re-r i)^2)≤2)
    (m4:39/20≤vAvg (fun i=>((z.re-r i)^2-2)^2)):
 ‖windB r z‖^2*((z.im^2+2)^2+117/200)≤(z.im^2+2)^3:=by
  let q:=z.im^2
  let B:=q+2
  let X:=fun i:Fin k=>(z.re-r i)^2
  let V:=fun i:Fin k=>(X i-2)^2
  have qp:0<q:=sq_pos_of_pos zp
  have bp:0<B:=by dsimp only [B];linarith only [qp]
  have hold(i:Fin k):Real.log (X i+q)≤(B⁻¹)*X i+(-(3/10)/B^2)*V i+(Real.log B-2/B):=by
    let t:=(X i-2)/B
    have p:-1<t:=by apply (lt_div_iff₀ bp).mpr;dsimp [B,X];nlinarith only [sq_nonneg (z.re-r i),qp]
    have u:t≤1:=by apply (div_le_iff₀ bp).mpr;dsimp only [B,X];linarith only [xs i,qp]
    have e: X i+q=B*(1+t):=by dsimp only [t];field_simp [bp.ne'];dsimp only [B];ring
    rw [e,Real.log_mul bp.ne' (by linarith only [p])]
    apply (add_le_add (le_refl (Real.log B)) (log_quadratic_cap p u)).trans_eq
    dsimp only [t,V];field_simp [bp.ne'];ring
  have a:=vAvg_mono hold
  rw [vAvg_lin] at a
  let c:ℝ:=117/200/B^2
  have cp:0≤c:=by dsimp [c];positivity
  have bound:vAvg (fun i=>Real.log (X i+q))≤Real.log B-c:=by
    have u:=mul_le_mul_of_nonneg_left m2 (inv_pos.mpr bp).le
    have v:=mul_le_mul_of_nonpos_left m4 (show -(3/10)/B^2≤0 from div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg B))
    change _*vAvg X≤_ at u
    change _*vAvg V≤_ at v
    have id: B⁻¹*2+(-(3/10)/B^2)*(39/20)+(Real.log B-2/B)=Real.log B-c:=by dsimp only [c];ring
    linarith only [a,u,v,id]
  have h:=Real.exp_le_exp.mpr bound
  rw [Real.exp_sub,Real.exp_log bp] at h
  have w:‖windB r z‖^2*Real.exp c≤B:=(le_div_iff₀ (Real.exp_pos _)).mp ((wind_eq_sq_log r zp).le.trans h)
  have v:‖windB r z‖^2*(c+1)≤B:=(mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (sq_nonneg _)).trans w
  have b:=mul_le_mul_of_nonneg_right v (sq_nonneg B)
  change ‖windB r z‖^2*(B^2+117/200)≤B^3
  have e:(c+1)*B^2=B^2+117/200:=by dsimp only [c];field_simp [bp.ne'] <;> ring
  rw [mul_assoc,e] at b;nlinarith only [b]
theorem log_wing_scalar {q A b:ℝ}(qp:0≤q)(ap:0≤A)(bp:0≤b)
   (mass:A^2*((q+2)^2+117/200)≤(q+2)^3)(angle:b^2*(q+25/16)≤25/16):
   A*b≤1321/1000:=by
  have h:=mul_le_mul mass angle (mul_nonneg (sq_nonneg b) (by linarith only [qp])) (pow_nonneg (by linarith only [qp]) 3)
  have bound:(25/16:ℝ)*(q+2)^3≤(1321/1000:ℝ)^2*(q+25/16)*((q+2)^2+117/200):=by
    nlinarith only [pow_nonneg qp 3,sq_nonneg q,qp]
  have e:(A*b)^2*((q+25/16)*((q+2)^2+117/200))≤(1321/1000:ℝ)^2*((q+25/16)*((q+2)^2+117/200)):=by
    calc _=(A^2*((q+2)^2+117/200))*(b^2*(q+25/16)):=by ring
         _≤_:=h
         _≤_:=by linarith only [bound]
  exact (sq_le_sq₀ (mul_nonneg ap bp) (by norm_num)).mp (le_of_mul_le_mul_right e (by positivity))
theorem log_vertical_moment_bound {k:ℕ}[NeZero k](r:Fin k→ℝ){z:ℂ}(zp:0<z.im)
    (xs:∀i,(z.re-r i)^2≤4)
    (m1:|vAvg (fun i=>z.re-r i)|≤27/25)
    (m2:vAvg (fun i=>(z.re-r i)^2)≤2)
    (m4:39/20≤vAvg (fun i=>((z.re-r i)^2-2)^2)):
    |(windB r z).re|≤1321/1000:=by
  let X:=fun i:Fin k=>z.re-r i
  let S:=fun i:Fin k=>‖z-(r i:ℂ)‖
  let y:=z.im
  let T:=vAvg (fun i=>Real.arctan (X i/y))
  have eq(i:Fin k):(S i)^2=(X i)^2+y^2:=by rw [show S i=‖z-(r i:ℂ)‖ from rfl,Complex.sq_norm,Complex.normSq_apply];simp [X,y,pow_two]
  have s0(i:Fin k):0≤S i:=norm_nonneg _
  have ss:=log_wing_mass r zp xs m2 m4
  have ab:=vAngle_bound X zp m1 m2
  have ok:=log_wing_scalar (sq_nonneg y) (norm_nonneg (windB r z)) (abs_nonneg _) ss ab
  have ang(i:Fin k):(z-(r i:ℂ)).arg=π/2-Real.arctan (X i/y):=by
    have a:=arg_cot (z:=z-(r i:ℂ)) (by simpa using zp)
    simp [X,y] at a ⊢;linarith only [a]
  have avg:vAvg (fun i:Fin k=>(z-(r i:ℂ)).arg)=π/2-T:=by
    simp_rw [ang]; dsimp only [T];unfold vAvg; simp_rw [mul_sub];rw [Finset.sum_sub_distrib]
    congr 1;rw [←Finset.sum_mul,vWeights,one_mul]
  rw [(wind_arg_form r zp).2,avg,Real.cos_pi_div_two_sub,abs_mul,abs_of_nonneg (norm_nonneg _)]
  exact ok
theorem log_hermite_vertical(k:ℕ)(hk:7≤k){y:ℝ}(yp:0<y):
  |(windB (gammaRoot k) ((2*(k:ℝ):ℝ)+(y:ℂ)*Complex.I)).re|≤1321/1000*(k:ℝ) ∧
  y≤(windB (gammaRoot k) ((2*(k:ℝ):ℝ)+(y:ℂ)*Complex.I)).im:=by
  have kn:k≠0:=by omega
  letI:NeZero k:=⟨kn⟩
  let K:ℝ:=k
  have kp:0<K:=Nat.cast_pos.mpr (by omega)
  let r:=fun i:Fin k=>gammaRoot k i/K
  let z:ℂ:=(2:ℂ)+(y/K:ℝ)*Complex.I
  let Z:ℂ:=((2*K:ℝ):ℂ)+(y:ℂ)*Complex.I
  have zr:z.re=2:=by simp [z]
  have zi:z.im=y/K:=by simp [z]
  have Zm:Z.im=y:=by simp [Z]
  have eq:Z=(K:ℂ)*z:=by dsimp [Z,z];push_cast;field_simp [Complex.ofReal_ne_zero.mpr kp.ne'] <;> ring
  have rr(i:Fin k):K*r i=gammaRoot k i:=by dsimp only [r];field_simp
  have ws:=windB_scale r (z:=z) (zi ▸ div_pos yp kp) kp
  simp_rw [rr] at ws;rw [←eq] at ws
  have h:=root_vertical_three k hk
  have xs(i:Fin k):(z.re-r i)^2≤4:=by
    have l:=gammaRoot_pos i
    have u:=gammaRoot_lt_four k i
    have rp:0≤r i:=div_nonneg l.le kp.le
    have ru:r i≤4:=(div_le_iff₀ kp).mpr u.le
    rw [zr];nlinarith only [mul_nonneg rp (sub_nonneg.mpr ru)]
  have ab:=log_vertical_moment_bound r (z:=z) (zi ▸ div_pos yp kp) xs (by simpa only [zr,r,K] using h.1)
    (by simpa only [zr,r,K] using h.2.1) (by simpa only [zr,r,K] using h.2.2)
  change |(windB (gammaRoot k) Z).re|≤1321/1000*K ∧ y≤(windB (gammaRoot k) Z).im
  refine ⟨?_,Zm ▸ wind_im_ge _ (Zm ▸ yp)⟩
  rw [ws,Complex.re_ofReal_mul,abs_mul,abs_of_pos kp,mul_comm (1321/1000:ℝ)]
  exact mul_le_mul_of_nonneg_left ab kp.le
end Wick
end
end

section
open Complex Real Set Finset Filter Topology Polynomial MeasureTheory
noncomputable section
namespace Wick
theorem wind_product_square{k:ℕ}[NeZero k](r:Fin k→ℝ){z:ℂ}(zp:0<z.im):
 ‖windB r z‖^(2*k)=∏i:Fin k,((z.re-r i)^2+z.im^2):=by
  let f:=fun i:Fin k=>(z.re-r i)^2+z.im^2
  have fp(i:Fin k):0<f i:=add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos zp)
  have k0:(k:ℝ)≠0:=Nat.cast_ne_zero.mpr (NeZero.ne k)
  have a:(k:ℝ)*vAvg (fun i=>Real.log (f i))=∑i:Fin k,Real.log (f i):=by
    unfold vAvg;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;field_simp [k0]
  rw [pow_mul,wind_eq_sq_log r zp,←Real.exp_nat_mul]
  change Real.exp ((k:ℝ)*vAvg (fun i=>Real.log (f i)))=∏i,f i
  rw [a,Real.exp_sum];apply Finset.prod_congr rfl;intro i _;exact Real.exp_log (fp i)
theorem wind_projected{k:ℕ}[NeZero k](r:Fin k→ℝ){z:ℂ}(zp:0<z.im)(α:ℝ):
 (cis α*windB r z).re=‖windB r z‖*Real.sin (vAvg (fun i=>Real.arctan ((z.re-r i)/z.im))-α):=by
  let T:=vAvg (fun i=>Real.arctan ((z.re-r i)/z.im))
  have ang(i:Fin k):(z-(r i:ℂ)).arg=π/2-Real.arctan ((z.re-r i)/z.im):=by
    have a:=arg_cot (z:=z-(r i:ℂ)) (by simpa using zp)
    simp at a ⊢;linarith only [a]
  have avg:vAvg (fun i:Fin k=>(z-(r i:ℂ)).arg)=π/2-T:=by
    simp_rw [ang];dsimp only [T];unfold vAvg;simp_rw [mul_sub];rw [Finset.sum_sub_distrib]
    congr 1;rw [←Finset.sum_mul,vWeights,one_mul]
  have im:(cis α).im=Real.sin α:=by simp [cis,Complex.exp_im,Complex.mul_im,Complex.mul_re]
  rw [Complex.mul_re,cis_re,im,(wind_arg_form r zp).1,(wind_arg_form r zp).2,avg,Real.cos_pi_div_two_sub,Real.sin_pi_div_two_sub,Real.sin_sub]
  dsimp only [T];ring
theorem wind_slab_norm{k:ℕ}[NeZero k](r l h:Fin k→ℝ){z:ℂ}{c a b A B:ℝ}
 (zr:z.re=c)(zp:0<z.im)(ab:0≤a)(ys:z.im∈Icc a b)(rr:∀i,r i∈Icc (l i) (h i))
 (ap:0≤A)(bp:0≤B)
 (lo:A^(2*k)≤∏i,((boxNormLo (l i) (h i) c c)^2+a^2))
 (hi:(∏i,((boxNormHi (l i) (h i) c c)^2+b^2))≤B^(2*k)):
 A≤‖windB r z‖ ∧ ‖windB r z‖≤B:=by
  have d(i:Fin k):=norm_in_rectangle (rr i) (show c∈Set.Icc c c from ⟨le_rfl,le_rfl⟩)
  have bl(i:Fin k):(boxNormLo (l i) (h i) c c)^2+a^2≤(z.re-r i)^2+z.im^2:=by
    rw [zr,←sq_abs (c-r i)]
    exact add_le_add (pow_le_pow_left₀ (le_max_left _ _) (d i).1 2) (pow_le_pow_left₀ ab ys.1 2)
  have bh(i:Fin k):(z.re-r i)^2+z.im^2≤(boxNormHi (l i) (h i) c c)^2+b^2:=by
    rw [zr,←sq_abs (c-r i)]
    exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) (d i).2 2) (pow_le_pow_left₀ zp.le ys.2 2)
  have v:=wind_product_square r zp
  have kz:2*k≠0:=mul_ne_zero (by decide) (NeZero.ne k)
  constructor
  · apply (pow_le_pow_iff_left₀ ap (norm_nonneg _) kz).mp;rw [v]
    exact lo.trans (Finset.prod_le_prod (fun i _=>add_nonneg (sq_nonneg _) (sq_nonneg _)) (fun i _=>bl i))
  · apply (pow_le_pow_iff_left₀ (norm_nonneg _) bp kz).mp;rw [v]
    exact (Finset.prod_le_prod (fun i _=>add_nonneg (sq_nonneg _) (sq_nonneg _)) (fun i _=>bh i)).trans hi
end Wick
end
end

section
open Real Set Finset
noncomputable section
namespace Wick
def atanCorner(l a b:ℚ):ℚ:=
 if 0≤l then (arcRat (l/b)).1 else if 0<a then (arcRat (l/a)).1 else -piQU/2
theorem atanCorner_le(l a b:ℚ){x y:ℝ}(xl:(l:ℝ)≤x)(yp:0<y)(yl:(a:ℝ)≤y)(yh:y≤(b:ℝ)):
 (atanCorner l a b:ℝ)≤Real.arctan (x/y):=by
  have bp:0<(b:ℝ):=yp.trans_le yh
  have xx:(l:ℝ)/y≤x/y:=div_le_div_of_nonneg_right xl yp.le
  unfold atanCorner;split_ifs with lp ap
  · apply (arcRat_ok _).1.trans;apply Real.arctan_mono;push_cast
    apply le_trans _ xx
    exact div_le_div_of_nonneg_left (by exact_mod_cast lp) yp yh
  · apply (arcRat_ok _).1.trans;apply Real.arctan_mono;push_cast
    apply le_trans _ xx
    have ar:0<(a:ℝ):=by exact_mod_cast ap
    apply (div_le_div_iff₀ ar yp).mpr;exact mul_le_mul_of_nonpos_left yl (by exact_mod_cast (le_of_not_ge lp))
  · push_cast;linarith only [arcPi.2,Real.neg_pi_div_two_lt_arctan (x/y)]
theorem atanCorners(l h a b:ℚ){x y:ℝ}(xl:(l:ℝ)≤x)(xh:x≤(h:ℝ))(yp:0<y)(yl:(a:ℝ)≤y)(yh:y≤(b:ℝ)):
 (atanCorner l a b:ℝ)≤Real.arctan (x/y) ∧ Real.arctan (x/y)≤-(atanCorner (-h) a b:ℝ):=by
  have gl:((-h:ℚ):ℝ)≤-x:=by push_cast;linarith only [xh]
  have u:=atanCorner_le (-h) a b gl yp yl yh
  rw [neg_div,Real.arctan_neg] at u
  exact ⟨atanCorner_le l a b xl yp yl yh,by linarith only [u]⟩
end Wick
end
open Real Set Finset MeasureTheory
noncomputable section
namespace Wick
theorem gaussian_exp_slab {v u x L A B Y:ℝ}(up:0<u)(ux:u≤x)(xv:x≤v)(lp:0≤L)(lo:A≤Y)(hi:Y≤B):
 Real.exp (L*A-v)/Real.sqrt (π*v)≤gammaPDF x*Real.exp (L*Y) ∧
 gammaPDF x*Real.exp (L*Y)≤Real.exp (L*B-u)/Real.sqrt (π*u):=by
  have xp:0<x:=up.trans_le ux
  have du:=Real.sqrt_pos.mpr (mul_pos Real.pi_pos up)
  have dx:=Real.sqrt_pos.mpr (mul_pos Real.pi_pos xp)
  have xu:Real.sqrt (π*u)≤Real.sqrt (π*x):=Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ux Real.pi_pos.le)
  have vx:Real.sqrt (π*x)≤Real.sqrt (π*v):=Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left xv Real.pi_pos.le)
  have id:gammaPDF x*Real.exp (L*Y)=Real.exp (L*Y-x)/Real.sqrt (π*x):=by
    rw [gammaPDF,show L*Y-x=(-x)+(L*Y) by ring,Real.exp_add];ring
  rw [id]
  constructor
  · exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (sub_le_sub (mul_le_mul_of_nonneg_left lo lp) xv)) dx vx
  · exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (sub_le_sub (mul_le_mul_of_nonneg_left hi lp) ux)) du xu
end Wick
end
open Real Set Finset
open Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
open Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem second_overlap{k:ℕ}[NeZero k](k4:4≤k)(r:Fin k→ℝ){a b L:ℝ}(ap:0≤a)(lp:0≤L)
 (two:∀x∈Ioo a b,above r x=2):
 -(∫x:ℝ in Ioc a b,gammaPDF x*(2*Real.exp (L*ampP r x*Real.cos (π/k))+2))≤
 modeBlock r modeAngle L a b-modeBlock r (fun j=> modeAngle (positiveArm j)) L a b:=by
  let u:=modeDensity r modeAngle L
  let v:=modeDensity r (fun j=> modeAngle (positiveArm j)) L
  let loss:=fun x=>gammaPDF x*(2*Real.exp (L*ampP r x*Real.cos (π/k))+2)
  have c:Continuous (fun x=>2*Real.exp (L*ampP r x*Real.cos (π/k))+2):=by exact (continuous_const.mul ((continuous_const.mul (ampP_cont r)).mul continuous_const).rexp).add continuous_const
  have iw:IntegrableOn loss (Ioc a b):=int_gamma_cont c ap
  have iu:IntegrableOn u (Ioc a b):=modeBlock_int r _ L _ _ ap
  have iv:IntegrableOn v (Ioc a b):=modeBlock_int r _ L _ _ ap
  have hh:∀ᵐ x:ℝ ∂volume.restrict (Ioc a b),-loss x≤u x-v x:=by
    rw [show volume.restrict (Ioc a b)=volume.restrict (Ioo a b) from (Measure.restrict_congr_set Ioo_ae_eq_Ioc).symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have e:=mul_le_mul_of_nonneg_left (second_fold_floor k4 r lp (two x hx)) (gamma_nonneg x)
    dsimp only [u,v,loss,modeDensity];rw [mul_neg,mul_sub] at e;exact e
  have z:=integral_mono_ae iw.neg (iu.sub iv) hh
  simp only [Pi.neg_apply,Pi.sub_apply] at z
  rw [integral_neg,integral_sub iu iv] at z
  unfold modeBlock
  rw [interval_modes_sum _ _ _ _ _ ap,interval_modes_sum _ _ _ _ _ ap]
  exact z
end Wick
end
end

section
section
open Real Set Filter Topology
noncomputable section
namespace Wick
theorem euler_loss_convex(n:ℕ)(s:ℝ):
 ConvexOn ℝ (Ioi 0) (fun x:ℝ=>Real.exp (s*x)/x^n):=by
  constructor
  · exact convex_Ioi 0
  · intro x hx y hy a b ha hb hab
    have l:=strictConcaveOn_log_Ioi.concaveOn.2 hx hy ha hb hab
    have e:=convexOn_exp.2 (show s*x-(n:ℝ)*Real.log x∈(Set.univ:Set ℝ) by trivial)
      (show s*y-(n:ℝ)*Real.log y∈(Set.univ:Set ℝ) by trivial) ha hb hab
    simp only [smul_eq_mul] at l e ⊢
    have p:0<a*x+b*y:=by
      change 0<x at hx;change 0<y at hy
      rcases eq_or_lt_of_le ha with z|z
      · subst a;simp only [zero_add] at hab;subst b;simpa using hy
      · exact add_pos_of_pos_of_nonneg (mul_pos z hx) (mul_nonneg hb hy.le)
    have id(t:ℝ)(tp:0<t):Real.exp (s*t-(n:ℝ)*Real.log t)=Real.exp (s*t)/t^n:=by
      rw [Real.exp_sub,Real.exp_nat_mul,Real.exp_log tp]
    rw [←id _ p,←id _ hx,←id _ hy]
    apply (Real.exp_le_exp.mpr _).trans e
    nlinarith only [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg n:0≤(n:ℝ))]
theorem cap_chord{g:ℝ→ℝ}(cv:ConvexOn ℝ (Ioi 0) g){u v a b x:ℝ}
    (up:0<u)(uv:u<v)(hx:x∈Icc u v)(lu:g u≤a)(rv:g v≤b):
 g x≤((v-x)*a+(x-u)*b)/(v-u):=by
  let A:=(v-x)/(v-u);let B:=(x-u)/(v-u)
  have d:0<v-u:=sub_pos.mpr uv
  have an:0≤A:=div_nonneg (sub_nonneg.mpr hx.2) d.le
  have bn:0≤B:=div_nonneg (sub_nonneg.mpr hx.1) d.le
  have z:A+B=1:=by dsimp [A,B];field_simp [d.ne'] <;> ring
  have xx:A*u+B*v=x:=by dsimp [A,B];field_simp [d.ne'] <;> ring
  have h:=cv.2 (show u∈Set.Ioi 0 from up) (show v∈Set.Ioi 0 from up.trans uv) an bn z
  simp only [smul_eq_mul,xx] at h
  apply h.trans ((add_le_add (mul_le_mul_of_nonneg_left lu an) (mul_le_mul_of_nonneg_left rv bn)).trans_eq _)
  dsimp [A,B];ring
theorem trap_recovery {F g dF:ℝ→ℝ}(cv:ConvexOn ℝ (Ioi 0) g){a b U V:ℝ}
    (ap:0<a)(ab:a<b)(l:g a≤U)(r:g b≤V)
    (der:∀x∈Icc a b,HasDerivAt F (dF x) x)
    (bound:∀x∈Icc a b,-g x≤dF x):
 F a-(b-a)*(U+V)/2≤F b:=by
  let c:=(V-U)/(b-a)
  let Q:=fun x:ℝ=>F x+U*(x-a)+c/2*(x-a)^2
  have h(x:ℝ)(hx:x∈Icc a b):HasDerivAt Q (dF x+U+c*(x-a)) x:=by
    have w:HasDerivAt (fun t:ℝ=>t-a) 1 x:=(hasDerivAt_id x).sub_const a
    apply (((der x hx).add (w.const_mul U)).add ((w.pow 2).const_mul (c/2))).congr_deriv
    ring
  have nn(x:ℝ)(hx:x∈interior (Icc a b)):0≤dF x+U+c*(x-a):=by
    have cl:=cap_chord cv ap ab (interior_subset hx) l r
    have e:((b-x)*U+(x-a)*V)/(b-a)=U+c*(x-a):=by dsimp only [c];field_simp [(sub_pos.mpr ab).ne'] <;> ring
    rw [e] at cl;linarith only [cl,bound x (interior_subset hx)]
  have mon:=monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun x hx=>(h x hx).continuousAt.continuousWithinAt)
    (fun x hx=>(h x (interior_subset hx)).hasDerivWithinAt) nn
  have q:=mon (left_mem_Icc.mpr ab.le) (right_mem_Icc.mpr ab.le) ab.le
  dsimp only [Q] at q
  have e:c/2*(b-a)^2=(V-U)*(b-a)/2:=by dsimp only [c];field_simp [(sub_pos.mpr ab).ne'] <;> ring
  rw [e] at q;nlinarith only [q]
end Wick
end
section
open Real Set Filter Topology
noncomputable section
namespace Wick
theorem slope_cover {l h s t A w:ℝ}(lx:l≤ s)(xh:s≤h)(lh:l<h)(wp:0≤w):
 w*Real.exp (s*t)≤
 (w*((h-s)/(h-l))*Real.exp ((s-l)*A))*Real.exp (l*t)+
 (w*((s-l)/(h-l))*Real.exp ((s-h)*A))*Real.exp (h*t):=by
  let p:=(h-s)/(h-l);let q:=(s-l)/(h-l)
  have d:0<h-l:=sub_pos.mpr lh
  have pp:0≤p:=div_nonneg (sub_nonneg.mpr xh) d.le
  have qp:0≤q:=div_nonneg (sub_nonneg.mpr lx) d.le
  have z:p+q=1:=by dsimp only [p,q];field_simp [d.ne'] <;> ring
  have x:p*l+q*h=s:=by dsimp only [p,q];field_simp [d.ne'] <;> ring
  have c:=convexOn_exp.2 (show l*(t-A)∈(Set.univ:Set ℝ) by trivial)
    (show h*(t-A)∈(Set.univ:Set ℝ) by trivial) pp qp z
  simp only [smul_eq_mul] at c
  rw [show p*(l*(t-A))+q*(h*(t-A))=(p*l+q*h)*(t-A) by ring,x] at c
  have cc:=mul_le_mul_of_nonneg_left c (mul_nonneg wp (Real.exp_pos (s*A)).le)
  have l1:(Real.exp (s*A))*Real.exp (s*(t-A))=Real.exp (s*t):=by rw [←Real.exp_add];congr 1;ring
  have l2(v:ℝ):Real.exp (s*A)*Real.exp (v*(t-A))=Real.exp ((s-v)*A)*Real.exp (v*t):=by
    rw [←Real.exp_add,←Real.exp_add];congr 1;ring
  rw [mul_assoc,l1] at cc
  apply cc.trans_eq;dsimp only [p,q]
  rw [mul_add];congr 1 <;> first
  | linear_combination w*((h-s)/(h-l))*l2 l
  | linear_combination w*((s-l)/(h-l))*l2 h
theorem single_gain_price {B s t H w:ℝ}(sb:B≤ s)(ht:H≤t)(wp:0≤w):
 (w*Real.exp ((s-B)*H))*Real.exp (B*t)≤w*Real.exp (s*t):=by
  rw [mul_assoc,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ wp;apply Real.exp_le_exp.mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr sb) (sub_nonneg.mpr ht)]
end Wick
end
section
open Real Set Filter Topology Finset
noncomputable section
namespace Wick
theorem partial_trap {F g dF:ℝ→ℝ}(cv:ConvexOn ℝ (Ioi 0) g){a b U V x:ℝ}
 (ap:0<a)(ab:a<b)(ax:a≤x)(xb:x≤b)(up:0≤U)(vp:0≤V)(l:g a≤U)(r:g b≤V)
 (der:∀t∈Icc a b,HasDerivAt F (dF t) t)(bound:∀t∈Icc a b,-g t≤dF t):
 F a-(b-a)*(U+V)/2≤F x:=by
  have nn:0≤(b-a)*(U+V)/2:=by positivity
  rcases eq_or_lt_of_le ax with zz|ax
  · subst x;linarith only [nn]
  let P:=((b-x)*U+(x-a)*V)/(b-a)
  have fx:g x≤P:=cap_chord cv ap ab ⟨ax.le,xb⟩ l r
  have c:=trap_recovery cv ap ax l fx
    (fun t ht=>der t ⟨ht.1,ht.2.trans xb⟩) (fun t ht=>bound t ⟨ht.1,ht.2.trans xb⟩)
  have z:(b-a)*(U+V)/2-(x-a)*(U+P)/2=
    (b-x)*((b-x)*U+((b-a)+(x-a))*V)/(2*(b-a)):=by
    dsimp [P];field_simp [(sub_pos.mpr ab).ne'] <;> ring
  have h:0≤(b-x)*((b-x)*U+((b-a)+(x-a))*V)/(2*(b-a)):=
    div_nonneg (mul_nonneg (sub_nonneg.mpr xb)
    (add_nonneg (mul_nonneg (sub_nonneg.mpr xb) up)
    (mul_nonneg (add_nonneg (sub_nonneg.mpr ab.le) (sub_nonneg.mpr ax.le)) vp)))
    (mul_nonneg (by norm_num) (sub_nonneg.mpr ab.le))
  linarith only [z,h,c]
def trapArea(z v:ℕ→ℝ)(i:ℕ):ℝ:=(z (i+1)-z i)*(v i+v (i+1))/2
theorem trap_path {F g dF:ℝ→ℝ}(cv:ConvexOn ℝ (Ioi 0) g)(z v:ℕ→ℝ)(n:ℕ)
 (zp:∀i,0<z i)(inc:StrictMono z)(vp:∀i,0≤v i)(endpts:∀i≤n,g (z i)≤v i)
 (der:∀x∈Icc (z 0) (z n),HasDerivAt F (dF x) x)
 (low:∀x∈Icc (z 0) (z n),-g x≤dF x)
 {x:ℝ}(hx:x∈Icc (z 0) (z n)):
 F (z 0)-(∑i∈Finset.range n,trapArea z v i)≤F x:=by
  induction n generalizing x with
  | zero=>have xx:=le_antisymm hx.2 hx.1;simpa [xx]
  | succ n ih=>
    have ab:=inc (Nat.lt_succ_self n)
    have extend(t:ℝ)(ht:t∈Icc (z 0) (z n)):t∈Icc (z 0) (z (n+1)):=⟨ht.1,ht.2.trans ab.le⟩
    have loc(t:ℝ)(ht:t∈Icc (z n) (z (n+1))):t∈Icc (z 0) (z (n+1)):=⟨(inc.monotone (Nat.zero_le _)).trans ht.1,ht.2⟩
    have pre(t:ℝ)(ht:t∈Icc (z 0) (z n)):=ih (fun i h=>endpts i (by omega))
      (fun s hs=>der s (extend s hs)) (fun s hs=>low s (extend s hs)) ht
    rw [Finset.sum_range_succ]
    by_cases le:x≤z n
    · have w:0≤trapArea z v n:=div_nonneg (mul_nonneg (sub_nonneg.mpr ab.le) (add_nonneg (vp n) (vp _))) (by norm_num)
      linarith only [w,pre x ⟨hx.1,le⟩]
    · have last:=partial_trap cv (zp n) ab (le_of_not_ge le) hx.2 (vp _) (vp _) (endpts n (by omega)) (endpts _ le_rfl) (fun s hs=>der s (loc s hs)) (fun s hs=>low s (loc s hs))
      change F (z n)-trapArea z v n≤F x at last
      linarith only [last,pre (z n) ⟨inc.monotone (Nat.zero_le _),le_rfl⟩]
theorem weighted_euler_der {f:ℝ→ℝ}{k:ℕ}(kp:0<k){x t:ℝ}(xp:0<x)
 (df:HasDerivAt (fun u=>f u/u) ((2*(k:ℝ)*(t-1)-1)/(x^k)^2) (x^k)):
 HasDerivAt (fun L=>(f (L^k)-1)/(L^k)) (2*(k:ℝ)^2*(t-1)/x^(k+1)) x:=by
  obtain ⟨n,eq⟩:=Nat.exists_eq_succ_of_ne_zero kp.ne'
  subst k
  have p:=pow_pos xp (n+1)
  have w:=((hasDerivAt_const (x^(n+1)) (1:ℝ)).div (hasDerivAt_id _) p.ne')
  have pd:HasDerivAt (fun y:ℝ=>y^(n+1)) (((n+1:ℕ):ℝ)*x^n) x:=by
    simpa only [Nat.add_sub_cancel] using hasDerivAt_pow (n+1) x
  have d:=(HasDerivAt.comp (h:=fun y:ℝ=>y^(n+1)) x (df.sub w) pd)
  apply (d.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun y=>by
    change (f (y^(n+1))-1)/(y^(n+1))=f (y^(n+1))/(y^(n+1))-1/(y^(n+1))
    rw [sub_div]))).congr_deriv
  simp only [id_eq,zero_mul,one_mul,zero_sub,sub_neg_eq_add,pow_succ]
  field_simp [xp.ne'] <;> ring
end Wick
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
def wingIntegrand(k:ℕ)(L α y:ℝ):ℂ:=integrand (gammaRoot k) ((L:ℂ)*cis α) (wingZ k y)
theorem wing_slab_point {k:ℕ}(kp:0<k){y L α B:ℝ}(lp:0≤L)
 (cap:(cis α*windB (gammaRoot k) (wingZ k y)).re≤B):
 ‖wingIntegrand k L α y‖≤Real.exp (L*B-2*(k:ℝ))*Real.sqrt (π/(2*(k:ℝ))):=by
  have re:(wingZ k y).re=2*(k:ℝ):=by simp [wingZ]
  have hp:0<2*(k:ℝ):=mul_pos (by norm_num) (Nat.cast_pos.mpr kp)
  have rho:=rho_bound hp (wingZ k y) re.ge
  rw [re] at rho
  rw [wingIntegrand,integrand,norm_mul,Complex.norm_exp,mul_assoc,Complex.re_ofReal_mul]
  apply (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left cap lp)) rho (norm_nonneg _) (Real.exp_pos _).le).trans_eq
  rw [←mul_assoc,←Real.exp_add];congr 2 <;> ring
theorem wing_slab_integral {k:ℕ}(kp:0<k){L α u v B:ℝ}(lp:0≤L)(uv:u≤v)
 (cap:∀y∈Ioc u v,(cis α*windB (gammaRoot k) (wingZ k y)).re≤B):
 ‖∫y:ℝ in Ioc u v,wingIntegrand k L α y‖≤
 (v-u)*(Real.exp (L*B-2*(k:ℝ))*Real.sqrt (π/(2*(k:ℝ)))):=by
  let C:=Real.exp (L*B-2*(k:ℝ))*Real.sqrt (π/(2*(k:ℝ)))
  have it:IntegrableOn (fun _:ℝ=>C) (Ioc u v):=integrableOn_const (hs:=by
    rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top)
  have eq:=norm_integral_le_of_norm_le (f:=wingIntegrand k L α) it
     (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy;exact wing_slab_point kp lp (cap y hy))
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le uv] at eq;exact eq
theorem wing_tail_project {k:ℕ}(hk:7≤k){α y:ℝ}(yp:0<y)(sp:0≤Real.sin α):
 (cis α*windB (gammaRoot k) (wingZ k y)).re≤1321/1000*(k:ℝ)*|Real.cos α|-y*Real.sin α:=by
  let V:=windB (gammaRoot k) (wingZ k y)
  have h:=log_hermite_vertical k hk yp
  change |V.re|≤1321/1000*(k:ℝ) ∧ y≤V.im at h
  have c:Real.cos α*V.re≤1321/1000*(k:ℝ)*|Real.cos α|:=by
    calc _≤|Real.cos α| * |V.re|:=(le_abs_self _).trans_eq (abs_mul _ _)
         _≤|Real.cos α| * (1321/1000*(k:ℝ)):=mul_le_mul_of_nonneg_left h.1 (abs_nonneg _)
         _=_:=mul_comm _ _
  change (cis α*V).re≤_
  rw [Complex.mul_re,cis_re,show (cis α).im=Real.sin α by simp [cis,Complex.exp_im]]
  linarith only [c,mul_le_mul_of_nonneg_left h.2 sp]
theorem wing_tail_integral {k:ℕ}(hk:7≤k){L α u:ℝ}(lp:0<L)(sp:0<Real.sin α)(up:0≤u):
 ‖∫y:ℝ in Ioi u,wingIntegrand k L α y‖≤
 Real.exp (L*(1321/1000*(k:ℝ)*|Real.cos α|-u*Real.sin α)-2*(k:ℝ))*Real.sqrt (π/(2*(k:ℝ)))/(L*Real.sin α):=by
  let b:=1321/1000*(k:ℝ)*|Real.cos α|
  let a:=L*Real.sin α
  let C:=Real.exp (L*b-2*(k:ℝ))*Real.sqrt (π/(2*(k:ℝ)))
  have ap:0<a:=mul_pos lp sp
  let d:=fun y:ℝ=>Real.exp ((-a)*y)
  have it:IntegrableOn d (Ioi u):=integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ap) u
  have dom(y:ℝ)(hy:y∈Ioi u):‖wingIntegrand k L α y‖≤C*d y:=by
    have h:=wing_slab_point (by omega:0<k) lp.le (wing_tail_project hk (up.trans_lt hy) sp.le)
    apply h.trans_eq;dsimp only [C,d,a,b];rw [mul_right_comm (Real.exp _) (Real.sqrt _),←Real.exp_add];congr 2 <;> ring
  have ub:=norm_integral_le_of_norm_le (f:=wingIntegrand k L α) (it.const_mul C)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy;exact dom y hy)
  apply ub.trans_eq
  change (∫y:ℝ in Ioi u,C*Real.exp ((-a)*y))=_
  rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr ap)]
  dsimp only [C,a,b];field_simp [lp.ne',sp.ne']
  rw [←Real.exp_add];congr 1 <;> ring
theorem inner_mass_floor_at(m:ℕ){V:ℝ}(he:V=hcut (m+3) (m+1))(hV:1≤V):
 1-Real.exp (-V)≤Sector.pInner (m:=m) 0:=by
  have vp:0≤V:=zero_le_one.trans hV
  have tail:=pdf_tail_mass hV
  have tot:=normal_moment (m+3) 0
  simp [momentC] at tot;change 1=mass (Ioi 0) at tot
  have split:mass (Ioc 0 V)+mass (Ioi V)=mass (Ioi 0):=by
    unfold mass;rw [←setIntegral_union (f:=gammaPDF) Set.Ioc_disjoint_Ioi_same measurableSet_Ioi (gamma_int.mono_set (fun _ h=>h.1)) (gamma_int.mono_set (Set.Ioi_subset_Ioi vp)),Set.Ioc_union_Ioi_eq_Ioi vp]
  have eq:Sector.pInner (m:=m) 0=mass (Ioc 0 V):=by simp [Sector.pInner,mass,he]
  rw [eq];linarith only [tot,split,tail]
theorem mass_interval_cap {a b:ℝ}(ha:1≤a):mass (Ioc a b)≤Real.exp (-a):=by
  apply le_trans _ (pdf_tail_mass ha)
  unfold mass
  exact setIntegral_mono_set (gamma_int.mono_set (Set.Ioi_subset_Ioi (zero_le_one.trans ha)))
    (Filter.Eventually.of_forall (fun _=>gamma_nonneg _)) (Filter.Eventually.of_forall (fun _ hx=>hx.1))
end Wick
end
section
open Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem above_count_box{k:ℕ}(r l h:Fin k→ℝ){x a b:ℝ}(xx:x∈Icc a b)(rr:∀i,r i∈Icc (l i) (h i)):
 (Finset.univ.filter (fun i:Fin k=>b<l i)).card≤above r x ∧
 above r x≤(Finset.univ.filter (fun i:Fin k=>a≤h i)).card:=by
  unfold above;constructor
  · apply Finset.card_le_card;intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,xx.2.trans_lt ((Finset.mem_filter.mp hi).2.trans_le (rr i).1)⟩
  · apply Finset.card_le_card;intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,xx.1.trans ((Finset.mem_filter.mp hi).2.le.trans (rr i).2)⟩
theorem two_count_generic(m:ℕ){x:ℝ}(xx:x∈Ioo (hcut (m+3) (m+1)) (gLeft (m+1))):
    above (gammaRoot (m+3)) x=2:=by
  let i:Fin (m+3):=⟨m+1,by omega⟩
  let j:Fin (m+3):=⟨m,by omega⟩
  have v:hcut (m+3) (m+1)=gammaRoot (m+3) j:=by simp [hcut,j]
  have lo:gammaRoot (m+3) j<x:=v ▸ xx.1
  have hi:x<gammaRoot (m+3) i:=xx.2
  have e:Finset.univ.filter (fun z:Fin (m+3)=>x<gammaRoot (m+3) z)=Finset.Ici i:=by
    ext z;simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Ici]
    constructor
    · intro h;by_contra! n
      have q:z≤j:=by change z.val≤ m;change z.val< m+1 at n;omega
      exact (not_lt_of_ge ((gammaRoot_inc _).monotone q |>.trans lo.le)) h
    · intro h;exact hi.trans_le ((gammaRoot_inc _).monotone h)
  rw [above,e,Fin.card_Ici];dsimp [i];omega
end Wick
end
section
open Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
def boxLQ(l h a b:ℚ):ℚ:=max 0 (max (l-b) (a-h))
def boxUQ(l h a b:ℚ):ℚ:=max (h-a) (b-l)
def axisOK{k:ℕ}(l h:Fin k→ℚ)(s:AxisStamp):Prop:=
 0≤ s.lower ∧ 0≤ s.upper ∧ s.lower^k≤∏i,boxLQ (l i) (h i) s.left s.right ∧
 (∏i,boxUQ (l i) (h i) s.left s.right)≤ s.upper^k
theorem axisStamp_sound{k:ℕ}[NeZero k](r:Fin k→ℝ)(l h:Fin k→ℚ)(s:AxisStamp)
    (rb:∀i,r i∈Icc (l i:ℝ) (h i:ℝ))(q:axisOK l h s){x:ℝ}(xx:x∈Icc (s.left:ℝ) (s.right:ℝ)):
 (s.lower:ℝ)≤ampP r x ∧ ampP r x≤(s.upper:ℝ):=by
  have z(t u v w:ℚ):(boxLQ t u v w:ℝ)=boxNormLo t u v w:=by simp [boxLQ,boxNormLo,Rat.cast_max]
  have v(t u v w:ℚ):(boxUQ t u v w:ℝ)=boxNormHi t u v w:=by simp [boxUQ,boxNormHi,Rat.cast_max]
  apply amp_box r (fun i=>(l i:ℝ)) (fun i=>(h i:ℝ)) rb xx
    (by exact_mod_cast q.1) (by exact_mod_cast q.2.1)
  · simp_rw [←z];exact_mod_cast q.2.2.1
  · simp_rw [←v];exact_mod_cast q.2.2.2
theorem price_axis_lower{k:ℕ}[NeZero k](r:Fin k→ℝ){u v L p w:ℝ}
 (up:0<u)(uv:u≤v)(lp:0≤L)
 (ga:∀x∈Ioc u v,p≤ampP r x)
 (wc:w≤(v-u)/(k:ℝ)*(Real.exp (-v)/Real.sqrt (π*v))):
 w*Real.exp (p*L)≤(k:ℝ)⁻¹*(∫x:ℝ in Ioc u v,gammaPDF x*Real.exp (L*ampP r x)):=by
  let D:=Real.exp (L*p-v)/Real.sqrt (π*v)
  have dp:IntegrableOn (fun _:ℝ=>D) (Ioc u v):=integrableOn_const (hs:=by rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top)
  have cc:Continuous (fun x:ℝ=>Real.exp (L*ampP r x)):=(continuous_const.mul (ampP_cont r)).rexp
  have it:=int_gamma_cont cc up.le (b:=v)
  have zz:=setIntegral_mono_on dp it measurableSet_Ioc (fun x hx=>
    (gaussian_exp_slab up hx.1.le hx.2 lp (ga x hx) (show ampP r x≤ampP r x from le_rfl)).1)
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le uv] at zz
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  apply le_trans _ (mul_le_mul_of_nonneg_left zz (inv_pos.mpr kp).le)
  apply (mul_le_mul_of_nonneg_right wc (Real.exp_pos _).le).trans_eq
  dsimp only [D];rw [show L*p-v=(-v)+p*L by ring,Real.exp_add];ring
theorem price_axis_upper {k:ℕ}[NeZero k]{u v L p w:ℝ}{f:ℝ→ℝ}
 (up:0<u)(uv:u≤v)(lp:0≤L)(cc:IntegrableOn (fun x=>gammaPDF x*Real.exp (L*f x)) (Ioc u v))
 (ub:∀x∈Ioc u v,f x≤p)
 (wc:(v-u)/(k:ℝ)*(Real.exp (-u)/Real.sqrt (π*u))≤w):
 (k:ℝ)⁻¹*(∫x:ℝ in Ioc u v,gammaPDF x*Real.exp (L*f x))≤w*Real.exp (p*L):=by
  let D:=Real.exp (L*p-u)/Real.sqrt (π*u)
  have dp:IntegrableOn (fun _:ℝ=>D) (Ioc u v):=integrableOn_const (hs:=by rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top)
  have zz:=setIntegral_mono_on cc dp measurableSet_Ioc (fun x hx=>
    (gaussian_exp_slab up hx.1.le hx.2 lp (show f x≤f x from le_rfl) (ub x hx)).2)
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le uv] at zz
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  apply (mul_le_mul_of_nonneg_left zz (inv_pos.mpr kp).le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right wc (Real.exp_pos _).le)
  dsimp only [D];rw [show L*p-u=(-u)+p*L by ring,Real.exp_add];apply le_of_eq;ring
end Wick
end
end
end
end
end
end
end
end

section
section
open Complex Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
def windOK{k:ℕ}(l h:Fin k→ℚ)(c:ℚ)(s:WindStamp):Prop:=
 0≤ s.left ∧ 0≤ s.lower ∧ 0≤ s.upper ∧
 s.lower^(2*k)≤∏i,((boxLQ (l i) (h i) c c)^2+s.left^2) ∧
 (∏i,((boxUQ (l i) (h i) c c)^2+s.right^2))≤ s.upper^(2*k) ∧
 s.thetaLo*k≤∑i,atanCorner (c-h i) s.left s.right ∧
 -(∑i,atanCorner (l i-c) s.left s.right)≤ s.thetaHi*k
theorem windStamp_sound{k:ℕ}[NeZero k](r:Fin k→ℝ)(l h:Fin k→ℚ)(c:ℚ)(s:WindStamp){z:ℂ}
 (rr:∀i,r i∈Icc (l i:ℝ) (h i:ℝ))(q:windOK l h c s)(zr:z.re=c)(zp:0<z.im)
 (yy:z.im∈Icc (s.left:ℝ) (s.right:ℝ)):
 ((s.lower:ℝ)≤‖windB r z‖ ∧ ‖windB r z‖≤(s.upper:ℝ)) ∧
 vAvg (fun i=>Real.arctan ((z.re-r i)/z.im))∈Icc (s.thetaLo:ℝ) (s.thetaHi:ℝ):=by
  have lo(t u v w:ℚ):(boxLQ t u v w:ℝ)=boxNormLo t u v w:=by simp [boxLQ,boxNormLo,Rat.cast_max]
  have hi(t u v w:ℚ):(boxUQ t u v w:ℝ)=boxNormHi t u v w:=by simp [boxUQ,boxNormHi,Rat.cast_max]
  rcases q with ⟨yl,ap,bp,c1,c2,v1,v2⟩
  refine ⟨wind_slab_norm r (fun i=>(l i:ℝ)) (fun i=>(h i:ℝ)) zr zp (by exact_mod_cast yl) yy rr
    (by exact_mod_cast ap) (by exact_mod_cast bp) ?_ ?_,?_⟩
  · simp_rw [←lo];exact_mod_cast c1
  · simp_rw [←hi];exact_mod_cast c2
  · let A:=fun i=>Real.arctan ((z.re-r i)/z.im)
    have t(i:Fin k):((atanCorner (c-h i) s.left s.right:ℚ):ℝ)≤A i ∧ A i≤-((atanCorner (l i-c) s.left s.right:ℚ):ℝ):=by
      have h1:((c-h i:ℚ):ℝ)≤z.re-r i:=by push_cast;rw [zr];linarith only [(rr i).2]
      have h2:z.re-r i≤((c-l i:ℚ):ℝ):=by push_cast;rw [zr];linarith only [(rr i).1]
      simpa only [neg_sub] using atanCorners (c-h i) (c-l i) s.left s.right h1 h2 zp yy.1 yy.2
    have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
    have p:((s.thetaLo:ℚ):ℝ)*(k:ℝ)≤∑i,((atanCorner (c-h i) s.left s.right:ℚ):ℝ):=by exact_mod_cast v1
    have u:-(∑i,((atanCorner (l i-c) s.left s.right:ℚ):ℝ))≤(s.thetaHi:ℝ)*(k:ℝ):=by exact_mod_cast v2
    have a:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>(t i).1)
    have b:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>(t i).2)
    rw [Finset.sum_neg_distrib] at b
    change (s.thetaLo:ℝ)≤vAvg A ∧ vAvg A≤(s.thetaHi:ℝ)
    unfold vAvg;rw [←Finset.mul_sum,inv_mul_eq_div]
    exact ⟨(le_div_iff₀ kp).mpr (p.trans a),(div_le_iff₀ kp).mpr (b.trans u)⟩
theorem sine_box_cap(l h q b:ℚ){x:ℝ}(lo:(l:ℝ)≤x)(hi:x≤(h:ℝ))
 (qc:|q|≤5)(sum:sinTile 24 q+max (q-l) (h-q)+1/10000≤b):
 Real.sin x≤(b:ℝ):=by
  let d:ℚ:=max (q-l) (h-q)
  have dl:q-l≤d:=le_max_left _ _
  have dr:h-q≤d:=le_max_right _ _
  have a:|x-(q:ℝ)|≤(d:ℝ):=by
    have aa:(q:ℝ)-(l:ℝ)≤d:=by exact_mod_cast dl
    have bb:(h:ℝ)-(q:ℝ)≤d:=by exact_mod_cast dr
    exact abs_le.mpr ⟨by linarith only [lo,aa],by linarith only [hi,bb]⟩
  have c:|(q:ℝ)|≤5:=by exact_mod_cast qc
  have sc:((sinTile 24 q:ℚ):ℝ)+(d:ℝ)+1/10000≤(b:ℝ):=by
    have v:((sinTile 24 q+d+1/10000:ℚ):ℝ)≤(b:ℝ):=Rat.cast_le.mpr sum
    push_cast at v;exact v
  have t:=(abs_le.mp (quadrant_cell x q c a).1).2
  linarith only [t,sc]
end Wick
end
section
open Real Set Finset
noncomputable section
namespace Wick
def foldQ{k:ℕ}(i:Fin k):ℚ:=min ((2*(i.val:ℚ)+1)/k) (2-(2*(i.val:ℚ)+1)/k)
theorem folded_angle_q{k:ℕ}[NeZero k](j:Fin k):modeAngle (positiveArm j)=(foldQ j:ℝ)*π:=by
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have p:=Real.pi_pos
  unfold positiveArm foldQ
  let q:ℝ:=(2*(j.val:ℝ)+1)/(k:ℝ)
  have e:modeAngle j=q*π:=by dsimp [modeAngle,q];ring
  have r:modeAngle j.rev=(2-q)*π:=by
    rw [modeAngle];simp only [Fin.val_rev]
    have h:j.val+1≤k:=j.isLt;dsimp [q];push_cast [Nat.cast_sub h];field_simp [kp.ne'] <;> ring
  rw [apply_ite modeAngle];push_cast;change (if modeAngle j≤π then modeAngle j else modeAngle j.rev)=min q (2-q)*π
  rw [e,r];by_cases h:q≤1
  · rw [if_pos (by simpa using mul_le_mul_of_nonneg_right h p.le),min_eq_left (by linarith)]
  · have lt:π<q*π:=by simpa using mul_lt_mul_of_pos_right (lt_of_not_ge h) p
    rw [if_neg (not_le.mpr lt),min_eq_right (by linarith)]
def sineValid(l h center upper:ℚ):Prop:=
 |center|≤5 ∧ (1≤upper ∨ sinTile 24 center+max (center-l) (h-center)+1/10000≤upper)
theorem phase_project{k:ℕ}[NeZero k](r:Fin k→ℝ)(l h:Fin k→ℚ)(c:ℚ)(s:WindStamp){z:ℂ}
 (rr:∀i,r i∈Icc (l i:ℝ) (h i:ℝ))(ok:windOK l h c s)(zr:z.re=c)(zp:0<z.im)
 (yy:z.im∈Icc (s.left:ℝ) (s.right:ℝ))(φ q u:ℚ)(qp:0≤φ)
 (chk:sineValid (s.thetaLo-φ*piQU) (s.thetaHi-φ*piQL) q u):
 (cis ((φ:ℝ)*π)*windB r z).re≤(((if 0≤u then s.upper else s.lower)*u:ℚ):ℝ):=by
  obtain ⟨ab,tr⟩:=windStamp_sound r l h c s rr ok zr zp yy
  let T:=vAvg (fun i=>Real.arctan ((z.re-r i)/z.im))
  have nq:0≤(φ:ℝ):=by exact_mod_cast qp
  have x:T-(φ:ℝ)*π∈Icc ((s.thetaLo-φ*piQU:ℚ):ℝ) ((s.thetaHi-φ*piQL:ℚ):ℝ):=by
    push_cast;constructor
    · exact sub_le_sub tr.1 (mul_le_mul_of_nonneg_left arcPi.2 nq)
    · exact sub_le_sub tr.2 (mul_le_mul_of_nonneg_left arcPi.1 nq)
  have si:Real.sin (T-(φ:ℝ)*π)≤(u:ℝ):=by
    rcases chk.2 with v|v
    · exact (Real.sin_le_one _).trans (by exact_mod_cast v)
    · exact sine_box_cap _ _ q u x.1 x.2 chk.1 v
  rw [wind_projected r zp]
  change ‖windB r z‖*Real.sin (T-(φ:ℝ)*π)≤_
  apply (mul_le_mul_of_nonneg_left si (norm_nonneg _)).trans
  split_ifs with v
  · push_cast;exact mul_le_mul_of_nonneg_right ab.2 (by exact_mod_cast v)
  · push_cast;exact mul_le_mul_of_nonpos_right ab.1 (by exact_mod_cast le_of_not_ge v)
end Wick
end
section
open Complex Real Set Filter Topology Finset MeasureTheory
noncomputable section
namespace Wick
theorem wing_integrable{k:ℕ}(hk:7≤k){L α:ℝ}(lp:0<L)(sp:0<Real.sin α):
 IntegrableOn (wingIntegrand k L α) (Ioi 0):=by
  letI:NeZero k:=⟨by omega⟩
  let C:=Real.exp (L*(1321/1000*(k:ℝ)*|Real.cos α|)-2*(k:ℝ))*Real.sqrt (π/(2*(k:ℝ)))
  let a:=L*Real.sin α
  have ap:0<a:=mul_pos lp sp
  have zc:Continuous (wingZ k):=by unfold wingZ;fun_prop
  have ki:0<(k:ℝ):=Nat.cast_pos.mpr (by omega)
  have ms:MapsTo (wingZ k) (Ioi 0) bankSet:=by
    intro t ht;change 0<(wingZ k t).re ∧ 0≤(wingZ k t).im
    simp [wingZ];exact ⟨by omega,ht.le⟩
  have co:ContinuousOn (wingIntegrand k L α) (Ioi 0):=(integrand_cont _ _).comp zc.continuousOn ms
  have it:=integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ap) 0
  apply (it.const_mul C).mono' (co.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have w:=wing_slab_point (by omega:0<k) lp.le (wing_tail_project hk hy sp.le)
  apply w.trans_eq;dsimp only [C,a];rw [mul_right_comm (Real.exp _) (Real.sqrt _),←Real.exp_add];congr 2 <;> ring
theorem gaussian_scale {K:ℝ}(kp:0<K):
 Real.sqrt (π/(2*K))/π=1/Real.sqrt (π*(2*K)):=by
  have sp:0<Real.sqrt (π*(2*K)):=Real.sqrt_pos.mpr (mul_pos Real.pi_pos (mul_pos (by norm_num) kp))
  have a:=Real.sqrt_mul (div_nonneg Real.pi_pos.le (by positivity:0≤2*K)) (π*(2*K))
  have d:π/(2*K)*(π*(2*K))=π^2:=by field_simp [kp.ne'] <;> ring
  rw [d,Real.sqrt_sq Real.pi_pos.le] at a
  apply (div_eq_div_iff Real.pi_pos.ne' sp.ne').mpr;simpa only [one_mul] using a.symm
end Wick
end
section
open Complex Real Set Finset MeasureTheory Filter Topology
noncomputable section
namespace Wick
theorem mode_norm_budget {k:ℕ}[NeZero k](r:Fin k→ℝ)(α L:ℝ)(s:Set ℝ){a b:ℝ}(ap:0≤a)
 (sub:s⊆Ioc a b):
 ‖massMode r α s (L:ℂ)‖≤∫x:ℝ in Ioc a b,gammaPDF x*‖mode r α L x‖:=by
  let F:=fun x:ℝ=>(gammaPDF x:ℂ)*mode r α L x
  have it:IntegrableOn F (Ioc a b):=massMode_int r α L measurableSet_Ioc (R:=b) (fun x hx=>⟨ap.trans_lt hx.1,hx.2⟩)
  have itb:IntegrableOn (fun x=>‖F x‖) (Ioc a b):=it.norm
  rw [massMode_as_integral]
  apply (norm_integral_le_integral_norm _).trans
  have o:=setIntegral_mono_set itb (ae_of_all _ (fun x=>norm_nonneg (F x))) sub.eventuallyLE
  apply o.trans_eq
  apply setIntegral_congr_fun measurableSet_Ioc;intro x hx
  dsimp only [F];rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (gamma_nonneg _)]
theorem mode_density_price {k:ℕ}[NeZero k](r:Fin k→ℝ){α L u v B w:ℝ}
 (up:0<u)(uv:u≤v)(lp:0≤L)
 (ub:∀x∈Ioc u v,ampP r x*Real.cos (α+(above r x:ℝ)*π/k)≤B)
 (co:(v-u)/(k:ℝ)*(Real.exp (-u)/Real.sqrt (π*u))≤w):
 (k:ℝ)⁻¹*(∫x:ℝ in Ioc u v,gammaPDF x*‖mode r α L x‖)≤w*Real.exp (B*L):=by
  have p(x:ℝ):gammaPDF x*‖mode r α L x‖=gammaPDF x*Real.exp (L*(ampP r x*Real.cos (α+(above r x:ℝ)*π/k))):=by rw [mode_norm,mul_assoc]
  have ii:=massMode_int r α L (s:=Ioc u v) measurableSet_Ioc (R:=v) (fun x hx=>⟨up.trans hx.1,hx.2⟩)
  have eq(x:ℝ):‖(gammaPDF x:ℂ)*mode r α L x‖=gammaPDF x*Real.exp (L*(ampP r x*Real.cos (α+(above r x:ℝ)*π/k))):=by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (gamma_nonneg _)];exact p x
  simp_rw [p]
  apply price_axis_upper up uv lp _ ub co
  apply ii.norm.congr;exact ae_of_all _ eq
theorem cos_tile_cap(l h q b:ℚ){x:ℝ}(lo:(l:ℝ)≤x)(hi:x≤(h:ℝ))
 (qc:|q|≤5)(cap:1≤b ∨ cosTile 24 q+max (q-l) (h-q)+1/10000≤b):
 Real.cos x≤(b:ℝ):=by
  rcases cap with cap|cap
  · exact (Real.cos_le_one _).trans (by exact_mod_cast cap)
  let d:=max (q-l) (h-q)
  have dl:q-l≤d:=le_max_left _ _;have dr:h-q≤d:=le_max_right _ _
  have xq:|x-(q:ℝ)|≤(d:ℝ):=by
    have a:(q:ℝ)-(l:ℝ)≤d:=by exact_mod_cast dl
    have b:(h:ℝ)-(q:ℝ)≤d:=by exact_mod_cast dr
    exact abs_le.mpr ⟨by linarith only [lo,a],by linarith only [hi,b]⟩
  have z:|(q:ℝ)|≤5:=by exact_mod_cast qc
  have c:(cosTile 24 q:ℝ)+(d:ℝ)+1/10000≤(b:ℝ):=by
    have v:((cosTile 24 q+d+1/10000:ℚ):ℝ)≤(b:ℝ):=Rat.cast_le.mpr cap
    push_cast at v;exact v
  have t:=(abs_le.mp (quadrant_cell x q z xq).2).2
  linarith only [t,c]
theorem secant_momentum {X a b C z:ℝ}(xp:0≤X)(span:a≤X ∧ X≤b)(cos:Real.cos z≤C):
 X*Real.cos z≤(if 0≤C then b else a)*C:=by
  apply (mul_le_mul_of_nonneg_left cos xp).trans
  split_ifs with h
  · exact mul_le_mul_of_nonneg_right span.2 h
  · exact mul_le_mul_of_nonpos_right span.1 (le_of_not_ge h)
end Wick
end
section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem mixed_wing_price(k:ℕ)[NeZero k](L:ℝ)(V:Fin k→ℝ)
 (b:∀j,‖mixedWing k (modeAngle (positiveArm j)) (L:ℂ)‖≤V j):
 -(∑j:Fin k,V j/((k:ℝ)*π))≤(k:ℝ)⁻¹*wingTotal k L:=by
  have p:0<π:=Real.pi_pos
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have each(j:Fin k):-(V j/((k:ℝ)*π))≤(k:ℝ)⁻¹*(mixedWing k (modeAngle (positiveArm j)) (L:ℂ)/(π:ℂ)).re:=by
    let Z:=mixedWing k (modeAngle (positiveArm j)) (L:ℂ)/(π:ℂ)
    have ub:‖Z‖≤V j/π:=by dsimp [Z];rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p];exact div_le_div_of_nonneg_right (b j) p.le
    have low:-(V j/π)≤Z.re:=by linarith only [ub,Complex.abs_re_le_norm Z,neg_abs_le Z.re]
    apply le_trans _ (mul_le_mul_of_nonneg_left low (inv_pos.mpr kp).le)
    apply le_of_eq;ring
  have t:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>each j)
  rw [Finset.sum_neg_distrib,←Finset.mul_sum] at t;exact t
end Wick
end
end
end
end
end
end
end

section
open Real
namespace Wick
noncomputable def fixedVal(d n:ℕ):ℝ:=(n:ℝ)/(d:ℝ)
def fixedContains(d:ℕ)(B:FBand)(x:ℝ):Prop:=fixedVal d B.1≤x ∧ x≤fixedVal d B.2
theorem divBand_bounds(n d:ℕ)(dp:0<d):
 ((divBand n d).1:ℝ)*(d:ℝ)≤n ∧ (n:ℝ)≤((divBand n d).2:ℝ)*(d:ℝ):=by
  have l:=Nat.div_mul_le_self n d
  have h:n≤(n/d+1)*d:=by
    calc n=n%d+d*(n/d):=(Nat.mod_add_div n d).symm
         _≤d+d*(n/d):=Nat.add_le_add_right (Nat.le_of_lt (Nat.mod_lt n dp)) _
         _=_:=by ring
  constructor <;> dsimp [divBand] <;> exact_mod_cast (by first | exact l | exact h)
theorem fixedMul_sound {d:ℕ}(dp:0<d){A B:FBand}{x y:ℝ}(ax:fixedContains d A x)(by':fixedContains d B y):
 fixedContains d (fixedMul d A B) (x*y):=by
  have D:0<(d:ℝ):=Nat.cast_pos.mpr dp
  have vl:(fixedVal d (fixedMul d A B).1)≤fixedVal d A.1*fixedVal d B.1:=by
    have h:=(divBand_bounds (A.1*B.1) d dp).1
    dsimp [fixedVal,fixedMul] at ⊢;push_cast at h
    apply (div_le_iff₀ D).mpr
    calc _≤(A.1:ℝ)*B.1/(d:ℝ):=(le_div_iff₀ D).mpr h
         _=_:=by field_simp
  have vr:fixedVal d A.2*fixedVal d B.2≤fixedVal d (fixedMul d A B).2:=by
    have h:=(divBand_bounds (A.2*B.2) d dp).2
    dsimp [fixedVal,fixedMul] at ⊢;push_cast at h
    apply (le_div_iff₀ D).2
    calc _=(A.2:ℝ)*B.2/(d:ℝ):=by field_simp
         _≤_:=(div_le_iff₀ D).mpr h
  exact ⟨vl.trans (mul_le_mul ax.1 by'.1 (by unfold fixedVal;positivity) ((show 0≤fixedVal d A.1 by unfold fixedVal;positivity).trans ax.1)),
    (mul_le_mul ax.2 by'.2 ((show 0≤fixedVal d B.1 by unfold fixedVal;positivity).trans by'.1) (by unfold fixedVal;positivity)).trans vr⟩
def bitCount:List Bool→ℕ
 | []=>0
 | b::bs=>2*bitCount bs+(if b then 1 else 0)
theorem fixedPow_sound {d:ℕ}(dp:0<d){A:FBand}{x:ℝ}(ax:fixedContains d A x)(bs:List Bool):
 fixedContains d (fixedPow d A bs) (x^(bitCount bs)):=by
  induction bs with
  | nil=> simp [fixedContains,fixedVal,fixedPow,bitCount,(Nat.cast_pos.mpr dp:0<(d:ℝ)).ne']
  | cons b bs ih=>
    have sq:=fixedMul_sound dp ih ih
    cases b with
    | false=> simpa [fixedPow,bitCount,two_mul,pow_add] using sq
    | true=> simpa [fixedPow,bitCount,two_mul,pow_add] using fixedMul_sound dp sq ax
theorem bitCount_bits(n:ℕ):bitCount n.bits=n:=by
  induction n using Nat.binaryRec' with
  | zero=>rfl
  | bit b n hb ih=>
    rw [Nat.bits_append_bit n b hb]
    cases b <;> simp [bitCount,ih,Nat.bit]
theorem exp_bits_sound {d:ℕ}(dp:0<d)(A:FBand){t:ℝ}(h:fixedContains d A (Real.exp t))(n:ℕ):
 fixedContains d (fixedPow d A n.bits) (Real.exp ((n:ℝ)*t)):=by
  rw [Real.exp_nat_mul]
  simpa only [bitCount_bits] using fixedPow_sound dp h n.bits
theorem exp_cell_base {t:ℝ}(p:t<1):
 1+t≤Real.exp t ∧ Real.exp t≤1/(1-t):=by
  constructor
  · linarith only [Real.add_one_le_exp t]
  · have z:=Real.add_one_le_exp (-t)
    rw [Real.exp_neg,←one_div] at z
    apply (le_div_iff₀ (sub_pos.mpr p)).mpr
    have s:1-t≤1/Real.exp t:=by linarith only [z]
    simpa only [mul_comm] using (le_div_iff₀ (Real.exp_pos t)).mp s
end Wick
end

section
section
open Real Set Finset
noncomputable section
namespace Wick
theorem scale_pos:0< sD:=by decide +kernel
theorem scale_pos_real:0<(sD:ℝ):=Nat.cast_pos.mpr scale_pos
theorem squared_exp_cell(t:ℝ)(ht:t<1)(hn:0≤1+t):
 (1+t)^2≤Real.exp (t+t) ∧ Real.exp (t+t)≤(1/(1-t))^2:=by
  obtain ⟨hl,hu⟩:=exp_cell_base ht
  rw [Real.exp_add]
  constructor
  · simpa only [pow_two] using (mul_le_mul hl hl hn (Real.exp_pos _).le)
  · simpa only [pow_two] using (mul_le_mul hu hu (Real.exp_pos _).le (by exact one_div_nonneg.mpr (sub_nonneg.mpr ht.le):0≤1/(1-t)))
theorem initExp_pos:fixedContains sD sBase (Real.exp (1/4096)):=by
  have c:=squared_exp_cell (1/8192) (by norm_num) (by norm_num)
  rw [show (1:ℝ)/8192+1/8192=1/4096 by norm_num] at c
  constructor
  · apply le_trans _ c.1;norm_num [sBase,fixedVal,sD]
  · apply c.2.trans;norm_num [sBase,fixedVal,sD]
theorem initExp_neg:fixedContains sD negBase (Real.exp (-1/4096)):=by
  have c:=squared_exp_cell (-1/8192) (by norm_num) (by norm_num)
  rw [show -(1:ℝ)/8192 + -1/8192= -1/4096 by norm_num] at c
  constructor
  · apply le_trans _ c.1;norm_num [negBase,fixedVal,sD]
  · apply c.2.trans;norm_num [negBase,fixedVal,sD]
theorem shelf_sound {d:ℕ}(dp:0<d)(bs:List Bool)(qs:List FBand)(A:FBand)(x:ℝ)
 (ax:fixedContains d A x)(ok:shelfOK d A qs=true):
 fixedContains d (shelfPow d A qs bs) (x^bitCount bs):=by
 induction bs generalizing qs A x with
 | nil=>simp [fixedContains,fixedVal,shelfPow,bitCount,(Nat.cast_pos.mpr dp:0<(d:ℝ)).ne']
 | cons b bs ih=>
   cases qs with
   | nil=> exact fixedPow_sound dp ax (b::bs)
   | cons q qs=>
     simp only [shelfOK,Bool.and_eq_true,decide_eq_true_eq] at ok
     obtain ⟨⟨hl,hu⟩,rest⟩:=ok
     have mono (u v:ℕ)(hle:u≤v):fixedVal d u≤fixedVal d v:=by
       exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (by positivity)
     have qx:fixedContains d q x:=⟨(mono _ _ hl).trans ax.1,ax.2.trans (mono _ _ hu)⟩
     have h:=ih qs (fixedMul d q q) (x*x) (fixedMul_sound dp qx qx) rest
     cases b with
     | false=>simpa [shelfPow,bitCount,mul_pow,two_mul,pow_add] using h
     | true=>simpa [shelfPow,bitCount,mul_pow,two_mul,pow_add] using fixedMul_sound dp h qx
theorem posShelfOK:shelfOK sD sBase plusShelf=true:=by decide +kernel
theorem negShelfOK:shelfOK sD negBase minusShelf=true:=by decide +kernel
theorem price_exp(n:ℕ):fixedContains sD (sExp n) (Real.exp ((n:ℝ)/4096)):=by
  have h:=shelf_sound scale_pos n.bits plusShelf sBase _ initExp_pos posShelfOK
  simpa only [sExp,bitCount_bits,←Real.exp_nat_mul,mul_one_div] using h
theorem neg_exp(n:ℕ):fixedContains sD (nExp n) (Real.exp (-((n:ℝ)/4096))):=by
  have h:=shelf_sound scale_pos n.bits minusShelf negBase _ initExp_neg negShelfOK
  rw [nExp,show -((n:ℝ)/4096)=(n:ℝ)*(-1/4096) by ring,Real.exp_nat_mul]
  simpa only [bitCount_bits] using h

def sEnv(P:slopeTable)(t:ℝ):ℝ:= (P.map (fun pair=>fixedVal sD pair.2*Real.exp ((pair.1:ℝ)/4*t))).sum
theorem four_exp(j h:ℕ):fixedContains sD (sExp (16*j*h)) (Real.exp ((j:ℝ)/4*((h:ℝ)/64))):=by
  have q:=price_exp (16*j*h)
  convert q using 2 <;> push_cast <;> ring
theorem ceilNat_up (n d:ℕ)(dp:0<d):n≤ceilNat n d*d:=by
  let v:=n+(d-1)
  have h:=Nat.mod_add_div v d
  have m:=Nat.mod_lt v dp
  change n≤(v/d)*d
  rw [Nat.mul_comm];dsimp only [v] at h m ⊢;omega
theorem tab_bounds(P:slopeTable)(h:ℕ):
 (lowerAt h P:ℝ)/(sD:ℝ)^2≤ sEnv P ((h:ℝ)/64) ∧ sEnv P ((h:ℝ)/64)≤(upperAt h P:ℝ)/(sD:ℝ)^2:=by
  induction P with
  | nil=> simp [lowerAt,upperAt,sEnv]
  | cons a P ih=>
    have v:=four_exp a.1 h
    have p0:0≤fixedVal sD a.2:=div_nonneg (Nat.cast_nonneg _) scale_pos_real.le
    have low:=mul_le_mul_of_nonneg_left v.1 p0
    have hi:=mul_le_mul_of_nonneg_left v.2 p0
    have eql(n:ℕ):((a.2:ℝ)*n)/(sD:ℝ)^2=fixedVal sD a.2*fixedVal sD n:=by dsimp [fixedVal];ring
    simp only [lowerAt,upperAt,sEnv,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,add_div] at ih ⊢
    rw [eql,eql];exact ⟨add_le_add low ih.1,add_le_add hi ih.2⟩
theorem scalar_high_bound(k h:ℕ)(P M:slopeTable)(kp:0<k)
 (ok:sD^2+2*k*upperAt h M≤2*k*lowerAt h P):
 1/(2*(k:ℝ))≤ sEnv P ((h:ℝ)/64)-sEnv M ((h:ℝ)/64):=by
  have up:=(tab_bounds M h).2
  have lo:=(tab_bounds P h).1
  have e:(sD:ℝ)^2+2*(k:ℝ)*(upperAt h M:ℝ)≤2*(k:ℝ)*(lowerAt h P:ℝ):=by exact_mod_cast ok
  have ks:0<2*(k:ℝ):=mul_pos (by norm_num) (Nat.cast_pos.mpr kp)
  have d:0<(sD:ℝ)^2:=sq_pos_of_pos scale_pos_real
  apply (div_le_iff₀ ks).mpr
  have u:=((le_div_iff₀ d).mp up)
  have l:=((div_le_iff₀ d).mp lo)
  apply (mul_le_mul_iff_of_pos_right d).mp
  nlinarith only [e,mul_le_mul_of_nonneg_left u ks.le,mul_le_mul_of_nonneg_left l ks.le]
end Wick
end
section
open Real Set Finset
noncomputable section
namespace Wick
theorem upperRat_sound(M:slopeTable)(p q:ℕ)(qp:0<q):
 sEnv M ((p:ℝ)/q)≤(upperRat p q M:ℝ)/(sD:ℝ)^2:=by
 induction M with
 | nil=> simp [sEnv,upperRat]
 | cons a m ih=>
   let n:=ceilNat (1024*a.1*p) q
   have e:1024*a.1*p≤n*q:=ceilNat_up _ _ qp
   have er:1024*(a.1:ℝ)*(p:ℝ)≤(n:ℝ)*(q:ℝ):=by exact_mod_cast e
   have qr:0<(q:ℝ):=Nat.cast_pos.mpr qp
   have cap:(a.1:ℝ)/4*((p:ℝ)/q)≤(n:ℝ)/4096:=by
     field_simp [qr.ne'];linarith only [er]
   have v:Real.exp ((a.1:ℝ)/4*((p:ℝ)/q))≤fixedVal sD (sExp n).2:=
     (Real.exp_le_exp.mpr cap).trans (price_exp n).2
   have z:=mul_le_mul_of_nonneg_left v (show 0≤fixedVal sD a.2 by unfold fixedVal;positivity)
   simp only [sEnv,upperRat,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,add_div] at ih ⊢
   apply add_le_add (z.trans_eq _) ih
   dsimp only [fixedVal,n];ring
theorem trap_vertex_bound(k h p q:ℕ)(M:slopeTable)(pp:0<p)(qp:0<q):
 (((h:ℝ)/64)/((p:ℝ)/q))^k/((p:ℝ)/q)*sEnv M ((p:ℝ)/q)≤fixedVal sD (trapValue k h p q M):=by
  have pr:0<(p:ℝ):=Nat.cast_pos.mpr pp
  have qr:0<(q:ℝ):=Nat.cast_pos.mpr qp
  have dp:0<64^k*p^(k+1)*sD:=mul_pos (mul_pos (pow_pos (by decide) _) (pow_pos pp _)) scale_pos
  have n:=ceilNat_up (h^k*q^(k+1)*upperRat p q M) (64^k*p^(k+1)*sD) dp
  have c:(h:ℝ)^k*(q:ℝ)^(k+1)*(upperRat p q M:ℝ)≤(trapValue k h p q M:ℝ)*(64^k*(p:ℝ)^(k+1)*(sD:ℝ)):=by exact_mod_cast n
  have a:=upperRat_sound M p q qp
  apply (mul_le_mul_of_nonneg_left a (show 0≤(((h:ℝ)/64)/((p:ℝ)/q))^k/((p:ℝ)/q) by positivity)).trans
  have sr:=scale_pos_real
  unfold fixedVal
  rw [div_pow,div_pow,div_pow]
  simp only [pow_succ] at c
  field_simp [pr.ne',qr.ne',sr.ne'] <;> nlinarith only [c]
theorem start_cap(k R:ℕ)(kp:1≤k)(sq:k*16384^2≤R^2):
 6*Real.sqrt (k:ℝ)*Real.exp (-rootCenter k)≤fixedVal sD (ceilNat (6*R*(nExp (4096*k-2048)).2) 16384):=by
  have n:2048≤4096*k:=by omega
  have sqr:(k:ℝ)*(16384:ℝ)^2≤(R:ℝ)^2:=by exact_mod_cast sq
  have rt:Real.sqrt (k:ℝ)≤(R:ℝ)/16384:=by
    apply (Real.sqrt_le_iff).mpr;refine ⟨by positivity,?_⟩
    nlinarith only [sqr]
  have ex:= (neg_exp (4096*k-2048)).2
  rw [show -((↑(4096*k-2048):ℝ)/4096) = -rootCenter k by
    rw [Nat.cast_sub n];unfold rootCenter;push_cast;ring] at ex
  have h:=mul_le_mul rt ex (Real.exp_pos _).le (div_nonneg (Nat.cast_nonneg R) (by norm_num):0≤(R:ℝ)/16384)
  have nn:0<(16384:ℕ):=by decide
  have u:=ceilNat_up (6*R*(nExp (4096*k-2048)).2) 16384 nn
  have ur:6*(R:ℝ)*((nExp (4096*k-2048)).2:ℝ)≤(ceilNat (6*R*(nExp (4096*k-2048)).2) 16384:ℝ)*16384:=by exact_mod_cast u
  apply le_trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (by norm_num:0≤(6:ℝ)))
  change 6*((R:ℝ)/16384*fixedVal sD (nExp (4096*k-2048)).2)≤_
  let V:ℝ:=((nExp (4096*k-2048)).2:ℝ)
  let U:ℝ:=(ceilNat (6*R*(nExp (4096*k-2048)).2) 16384:ℝ)
  have r:6*(R:ℝ)*V/16384≤U:=(div_le_iff₀ (by norm_num:0<(16384:ℝ))).mpr ur
  calc _=(6*(R:ℝ)*V/16384)/(sD:ℝ):=by dsimp only [fixedVal,V];ring
       _≤U/(sD:ℝ):=div_le_div_of_nonneg_right r scale_pos_real.le
theorem trap_initial_bound(k h R:ℕ)(kp:1≤k)(sq:k*16384^2≤R^2):
 ((h:ℝ)/64)^k*(6*Real.sqrt (k:ℝ)*Real.exp (-rootCenter k))≤fixedVal sD (trapStart k h R):=by
  let A:=ceilNat (6*R*(nExp (4096*k-2048)).2) 16384
  have u:=start_cap k R kp sq
  have c:=ceilNat_up (h^k*A) (64^k) (pow_pos (by decide) _)
  have cr:(h:ℝ)^k*(A:ℝ)≤(trapStart k h R:ℝ)*64^k:=by exact_mod_cast c
  apply (mul_le_mul_of_nonneg_left u (by positivity:0≤((h:ℝ)/64)^k)).trans
  change ((h:ℝ)/64)^k*fixedVal sD A≤_
  have r:(h:ℝ)^k*(A:ℝ)/64^k≤(trapStart k h R:ℝ):=(div_le_iff₀ (pow_pos (by norm_num:0<(64:ℝ)) k)).mpr cr
  calc _=((h:ℝ)^k*(A:ℝ)/64^k)/(sD:ℝ):=by unfold fixedVal;rw [div_pow];ring
       _≤_:=(div_le_div_of_nonneg_right r scale_pos_real.le)
end Wick
end
section
open Real Set Finset Filter Topology
noncomputable section
namespace Wick
theorem sEnv_weight_convex (M:slopeTable)(n:ℕ):
 ConvexOn ℝ (Ioi 0) (fun x:ℝ=> sEnv M x/x^n):=by
 induction M with
 | nil=> simpa [sEnv] using (convexOn_const (0:ℝ) (convex_Ioi (0:ℝ)))
 | cons p M ih=>
   have hp:0≤fixedVal sD p.2:=by unfold fixedVal;positivity
   have a:ConvexOn ℝ (Ioi 0) (fun x:ℝ=>fixedVal sD p.2*(Real.exp ((p.1:ℝ)/4*x)/x^n)):=
     (euler_loss_convex n ((p.1:ℝ)/4)).smul hp
   apply (a.add ih).congr;intro x hx
   change fixedVal sD p.2*(Real.exp ((p.1:ℝ)/4*x)/x^n)+sEnv M x/x^n=(fixedVal sD p.2*Real.exp ((p.1:ℝ)/4*x)+sEnv M x)/x^n
   ring
theorem trap_positive_at {f S:ℝ→ℝ}{k n:ℕ}(kp:0<k)(M:slopeTable)(z v:ℕ→ℝ)
 {D x:ℝ}(dp:0≤D)(zero:z 0=1)(inc:StrictMono z)(vp:∀i,0≤v i)
 (start:1-D≤f 1)(endpts:∀i≤n,2*(k:ℝ)^2*sEnv M (z i)/(z i)^(k+1)≤v i)
 (dy:∀t∈Icc 1 (z n),HasDerivAt (fun u=>f u/u) ((2*(k:ℝ)*(S (t^k)-1)-1)/(t^k)^2) (t^k))
 (low:∀t∈Icc 1 (z n),1-sEnv M t≤S (t^k))
 (budget:(z n)^k*(D+∑i∈Finset.range n,trapArea z v i)<1)
 (hx:x∈Icc 1 (z n)):0<f (x^k):=by
  let F:=fun t:ℝ=>(f (t^k)-1)/t^k
  let d:=fun t:ℝ=>2*(k:ℝ)^2*(S (t^k)-1)/t^(k+1)
  let g:=fun t:ℝ=>2*(k:ℝ)^2*sEnv M t/t^(k+1)
  let K:=2*(k:ℝ)^2
  have Kn:0≤K:=by dsimp [K];positivity
  have cv:ConvexOn ℝ (Ioi 0) g:=by
    apply ((sEnv_weight_convex M (k+1)).smul Kn).congr;intro t ht
    dsimp [g,K];ring
  have pos(i:ℕ):0<z i:=by have a:=inc.monotone (Nat.zero_le i);rw [zero] at a;exact zero_lt_one.trans_le a
  have h1(y:ℝ)(hy:y∈Icc (z 0) (z n)):y∈Icc 1 (z n):=by simpa only [zero] using hy
  have der(y:ℝ)(hy:y∈Icc (z 0) (z n)):HasDerivAt F (d y) y:=
    weighted_euler_der kp ((pos 0).trans_le hy.1) (dy y (h1 y hy))
  have lb(y:ℝ)(hy:y∈Icc (z 0) (z n)):-g y≤d y:=by
    dsimp only [g,d];rw [←neg_div]
    apply div_le_div_of_nonneg_right _ (pow_nonneg ((pos 0).le.trans hy.1) _)
    have l:=mul_le_mul_of_nonneg_left (low y (h1 y hy)) Kn
    dsimp only [K] at l;linarith only [l]
  have r:=trap_path cv z v n pos inc vp endpts der lb (x:=x) (by simpa only [zero] using hx)
  have h0:-D≤F (z 0):=by dsimp only [F];rw [zero,one_pow,div_one];linarith only [start]
  let T:=D+∑i∈Finset.range n,trapArea z v i
  have Tn:0≤T:=add_nonneg dp (Finset.sum_nonneg (fun i _=>div_nonneg (mul_nonneg (sub_nonneg.mpr (inc.monotone (Nat.le_succ i))) (add_nonneg (vp i) (vp _))) (by norm_num)))
  have fx:-T≤(f (x^k)-1)/x^k:=by change -T≤F x;dsimp only [T];linarith only [r,h0]
  have xp:0<x:=zero_lt_one.trans_le hx.1
  have p:-T*x^k≤f (x^k)-1:=(le_div_iff₀ (pow_pos xp k)).mp fx
  have m:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ xp.le hx.2 k) Tn
  change (z n)^k*T<1 at budget
  nlinarith only [m,p,budget]
end Wick
end
section
open Real Set Finset
noncomputable section
namespace Wick
theorem signedExp_ok(z:ℤ):fixedContains sD (signedExp z) (Real.exp ((z:ℝ)/4096)):=by
 cases z with
 | ofNat n=> simpa only [signedExp,Int.ofNat_eq_natCast,Int.cast_natCast] using price_exp n
 | negSucc n=>
   have e:=neg_exp (n+1)
   have eq:((Int.negSucc n:ℤ):ℝ)/4096=-(((n+1:ℕ):ℝ)/4096):=by push_cast;ring
   rw [eq];exact e
theorem lowerExpo_ok(q:ℚ):fixedVal sD (lowerExpo q)≤Real.exp (q:ℝ):=by
  have v:((⌊4096*q⌋:ℤ):ℝ)≤4096*(q:ℝ):=by exact_mod_cast Int.floor_le (4096*q)
  have u:((⌊4096*q⌋:ℤ):ℝ)/4096≤(q:ℝ):=by linarith only [v]
  exact (signedExp_ok _).1.trans (Real.exp_le_exp.mpr u)
theorem upperExpo_ok(q:ℚ):Real.exp (q:ℝ)≤fixedVal sD (upperExpo q):=by
  have v:4096*(q:ℝ)≤((⌈4096*q⌉:ℤ):ℝ):=by exact_mod_cast Int.le_ceil (4096*q)
  have u:(q:ℝ)≤((⌈4096*q⌉:ℤ):ℝ)/4096:=by linarith only [v]
  exact (Real.exp_le_exp.mpr u).trans (signedExp_ok _).2
theorem floorMass_le {a:ℚ}(an:0≤a):fixedVal sD (floorMass a)≤(a:ℝ):=by
  have x:0≤a*(sD:ℚ):=mul_nonneg an (Nat.cast_nonneg _)
  have f:0≤⌊a*(sD:ℚ)⌋:=Int.floor_nonneg.mpr x
  have n:(floorMass a:ℤ)=⌊a*(sD:ℚ)⌋:=Int.toNat_of_nonneg f
  have nz:(floorMass a:ℚ)=(⌊a*(sD:ℚ)⌋:ℤ):=by exact_mod_cast n
  have e:(floorMass a:ℚ)≤a*sD:=by rw [nz];exact Int.floor_le _
  apply (div_le_iff₀ scale_pos_real).mpr;exact_mod_cast e
theorem ceilMass_ge(a:ℚ):(a:ℝ)≤fixedVal sD (ceilMass a):=by
  have n:⌈a*(sD:ℚ)⌉≤(ceilMass a:ℤ):=Int.self_le_toNat _
  have e:a*(sD:ℚ)≤(ceilMass a:ℚ):=(Int.le_ceil _).trans (by exact_mod_cast n)
  apply (le_div_iff₀ scale_pos_real).mpr;exact_mod_cast e
theorem pricePos_ok {q:ℚ}(qp:0≤q)(v:ℚ):
 fixedVal sD (pricePos q v)≤(q:ℝ)*Real.exp (-v):=by
  have a:=floorMass_le (mul_nonneg qp (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)):0≤q*((lowerExpo (-v):ℚ)/sD))
  have b:=mul_le_mul_of_nonneg_left (lowerExpo_ok (-v)) (show 0≤(q:ℝ) by exact_mod_cast qp)
  dsimp only [fixedVal] at b;push_cast at a b;exact a.trans b
theorem priceNeg_ok {q:ℚ}(qp:0≤q)(v:ℚ):
 (q:ℝ)*Real.exp (-v)≤fixedVal sD (priceNeg q v):=by
  have a:=ceilMass_ge (q*((upperExpo (-v):ℚ)/sD))
  have b:=mul_le_mul_of_nonneg_left (upperExpo_ok (-v)) (show 0≤(q:ℝ) by exact_mod_cast qp)
  dsimp only [fixedVal] at b;push_cast at a b;exact b.trans a
end Wick
end
section
open Real Set Finset
noncomputable section
namespace Wick
theorem chordSlot_pos(k n:ℕ)(hp:0<n):0<chordSlot k n:=by
 cases n with
 | zero=>omega
 | succ i=>simp [chordSlot,chordStep]
theorem chordSum_eq(w f:ℕ→ℕ)(n:ℕ):
 chordSum w f n=∑i∈Finset.range n,w i*(f i+f (i+1)):=by
 have cv (g:ℕ→ℕ)(t:ℕ) : ((List.range t).map g).sum=∑i∈Finset.range t,g i:=by
   induction t with
   | zero=>simp
   | succ t ih=>simp [List.range_succ,Finset.sum_range_succ,ih]
 cases n with
 | zero=>simp [chordSum]
 | succ n=>
   change _+((List.range n).map _).sum+_=_
   rw [cv]
   induction n with
   | zero=>simp;ring
   | succ n ih=>
     rw [Finset.sum_range_succ _ (n+1),←ih,Finset.sum_range_succ _ n]
     ring
theorem trap_scalar_criterion(k h R n:ℕ)(M:slopeTable)(np:0<n)(hn:64≤h)(ok:trapOK k h R n M=true):
 let q:=64*chordSlot k n
 let f:=fun i=>trapValue k h (chordNumerator k h n i) q M
 fixedVal sD (trapStart k h R)+(k:ℝ)^2*((h:ℝ)-64)/(q:ℝ)*
    (∑i∈Finset.range n,(chordStep k i:ℝ)*(fixedVal sD (f i)+fixedVal sD (f (i+1))))<1:=by
  let q:=64*chordSlot k n
  let f:=fun i=>trapValue k h (chordNumerator k h n i) q M
  let Z:=chordSum (chordStep k) f n
  have qo:0<q:=Nat.mul_pos (by decide) (chordSlot_pos k n np)
  have nn:q*trapStart k h R+k^2*(h-64)*Z<q*sD:=of_decide_eq_true ok
  have r:(q:ℝ)*(trapStart k h R:ℝ)+(k:ℝ)^2*((h:ℝ)-64)*(Z:ℝ)<(q:ℝ)*(sD:ℝ):=by exact_mod_cast nn
  have zs:∑i∈Finset.range n,(chordStep k i:ℝ)*(fixedVal sD (f i)+fixedVal sD (f (i+1)))=(Z:ℝ)/(sD:ℝ):=by
    dsimp only [Z];rw [chordSum_eq,Nat.cast_sum,Finset.sum_div]
    apply Finset.sum_congr rfl;intro i _;simp [fixedVal,add_div,mul_div_assoc,mul_add]
  dsimp only;change fixedVal sD (trapStart k h R)+(k:ℝ)^2*((h:ℝ)-64)/(q:ℝ)*(∑i∈Finset.range n,(chordStep k i:ℝ)*(fixedVal sD (f i)+fixedVal sD (f (i+1))))<1
  rw [zs];unfold fixedVal
  calc _=((q:ℝ)*(trapStart k h R:ℝ)+(k:ℝ)^2*((h:ℝ)-64)*(Z:ℝ))/((q:ℝ)*(sD:ℝ)):=by field_simp [(Nat.cast_pos.mpr qo:0<(q:ℝ)).ne',scale_pos_real.ne'] <;> ring
       _<1:=(div_lt_one (mul_pos (Nat.cast_pos.mpr qo) scale_pos_real)).mpr r
def meshZ(k h n i:ℕ):ℝ:=(chordNumerator k h n i:ℝ)/(64*chordSlot k n:ℕ)
theorem mesh_succ(k h n i:ℕ):meshZ k h n (i+1)-meshZ k h n i=((h-64:ℕ):ℝ)*(chordStep k i:ℝ)/(64*chordSlot k n:ℕ):=by
  unfold meshZ chordNumerator;rw [chordSlot];push_cast;ring
theorem mesh_zero(k h n:ℕ)(np:0<n):meshZ k h n 0=1:=by
  simp [meshZ,chordNumerator,chordSlot,(chordSlot_pos k n np).ne']
theorem mesh_last(k h n:ℕ)(np:0<n)(hn:64≤h):meshZ k h n n=(h:ℝ)/64:=by
  unfold meshZ chordNumerator;push_cast [Nat.cast_sub hn]
  field_simp [(Nat.cast_pos.mpr (chordSlot_pos k n np):0<(chordSlot k n:ℝ)).ne'] <;> ring
theorem mesh_inc(k h n:ℕ)(np:0<n)(hn:64<h):StrictMono (meshZ k h n):=by
  apply strictMono_nat_of_lt_succ;intro i
  have hp:0<((h-64:ℕ):ℝ):=Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn)
  have qp:0<((64*chordSlot k n:ℕ):ℝ):=Nat.cast_pos.mpr (Nat.mul_pos (by decide) (chordSlot_pos k n np))
  have wp:0<(chordStep k i:ℝ):=Nat.cast_pos.mpr (Nat.succ_pos _)
  linarith only [mesh_succ k h n i,div_pos (mul_pos hp wp) qp]

end Wick
end
end
end
end
end
end
end

section
section
open Real Set Finset
noncomputable section
namespace Wick
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
def evalEntry(a:ℕ×ℕ)(L:ℝ):ℝ:=fixedVal sD a.2*Real.exp ((a.1:ℝ)/4*L)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem upperSlope_valid(p:ℚ):(p:ℝ)≤(upperSlope p:ℝ)/4:=by
 have T:(⌈4*p⌉:ℤ)≤(upperSlope p:ℤ):=Int.self_le_toNat _
 have r:4*p≤(upperSlope p:ℚ):=(Int.le_ceil _).trans (by exact_mod_cast T)
 have z:4*(p:ℝ)≤(upperSlope p:ℝ):=by exact_mod_cast r
 linarith only [z]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem lowerSlope_valid(p:ℚ)(pp:0≤p):(lowerSlope p:ℝ)/4≤(p:ℝ):=by
 have T:(lowerSlope p:ℤ)=⌊4*p⌋:=Int.toNat_of_nonneg (Int.floor_nonneg.mpr (mul_nonneg (by norm_num) pp))
 have er:(lowerSlope p:ℚ)=((⌊4*p⌋:ℤ):ℚ):=by exact_mod_cast T
 have r:(lowerSlope p:ℚ)≤4*p:=er.trans_le (Int.floor_le _)
 have z:(lowerSlope p:ℝ)≤4*(p:ℝ):=by exact_mod_cast r
 linarith only [z]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem upperEntry_ok {w:ℚ}(wp:0≤w)(h p:ℚ){L:ℝ}(lp:1≤L):
 (w:ℝ)*Real.exp ((p:ℝ)*L-h)≤evalEntry (upperEntry w h p) L:=by
 have wn:0≤(w:ℝ):=by exact_mod_cast wp
 dsimp only [upperEntry];split_ifs with p0
 · have b:((p:ℝ)*L-h)≤-((h-p:ℚ):ℝ):=by
     have pr:(p:ℝ)≤0:=by exact_mod_cast p0
     push_cast;linarith only [mul_le_mul_of_nonpos_left lp pr]
   have u:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr b) wn
   apply u.trans;simpa [evalEntry] using priceNeg_ok wp (h-p)
 · have h0:=priceNeg_ok wp h
   have e:=Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (upperSlope_valid p) (zero_le_one.trans lp))
   have q:=mul_le_mul h0 e (Real.exp_pos _).le (show 0≤fixedVal sD (priceNeg w h) by dsimp [fixedVal];positivity)
   rw [mul_assoc,←Real.exp_add] at q
   dsimp only [evalEntry];rw [show (p:ℝ)*L-(h:ℝ)= -(h:ℝ)+(p:ℝ)*L by ring];exact q
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem lowerEntry_ok {w p:ℚ}(wp:0≤w)(pp:0≤p)(h:ℚ){L:ℝ}(lp:0≤L):
 evalEntry (lowerEntry w h p) L≤(w:ℝ)*Real.exp ((p:ℝ)*L-h):=by
 have h0:=pricePos_ok wp h
 have e:=Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (lowerSlope_valid p pp) lp)
 have wn:0≤(w:ℝ):=by exact_mod_cast wp
 have q:=mul_le_mul h0 e (Real.exp_pos _).le (mul_nonneg wn (Real.exp_pos _).le)
 rw [mul_assoc,←Real.exp_add] at q
 dsimp only [evalEntry,lowerEntry];rw [show (p:ℝ)*L-(h:ℝ)= -(h:ℝ)+(p:ℝ)*L by ring];exact q
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem den_gauss_interval {u v dU dV:ℚ}(up:0<u)(vp:0<v)(du:0≤dU)(dv:0≤dV)
 (lo:dU^2≤piQL*u)(hi:piQU*v≤dV^2):
 (dU:ℝ)≤Real.sqrt (π*(u:ℝ)) ∧ Real.sqrt (π*(v:ℝ))≤(dV:ℝ):=by
  have ur:0<(u:ℝ):=by exact_mod_cast up
  have vr:0<(v:ℝ):=by exact_mod_cast vp
  have r:(dU:ℝ)^2≤(piQL:ℝ)*u:=by exact_mod_cast lo
  have t:(piQU:ℝ)*(v:ℝ)≤(dV:ℝ)^2:=by exact_mod_cast hi
  constructor
  · exact (Real.le_sqrt (by exact_mod_cast du) (mul_nonneg Real.pi_pos.le ur.le)).mpr (r.trans (mul_le_mul_of_nonneg_right arcPi.1 ur.le))
  · exact (Real.sqrt_le_iff).mpr ⟨by exact_mod_cast dv,(mul_le_mul_of_nonneg_right arcPi.2 vr.le).trans t⟩
end Wick
end
section
open Real Set Finset
noncomputable section
namespace Wick
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem qPi_bounds(x:ℚ):(qPiL x:ℝ)≤(x:ℝ)*π ∧ (x:ℝ)*π≤(qPiH x:ℝ):=by
  unfold qPiL qPiH;split_ifs with h
  · have hr:0≤(x:ℝ):=by exact_mod_cast h
    push_cast;exact ⟨mul_le_mul_of_nonneg_left arcPi.1 hr,mul_le_mul_of_nonneg_left arcPi.2 hr⟩
  · have hr:(x:ℝ)≤0:=by exact_mod_cast (le_of_not_ge h)
    push_cast;exact ⟨mul_le_mul_of_nonpos_left arcPi.2 hr,mul_le_mul_of_nonpos_left arcPi.1 hr⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem above_count_rat{k:ℕ}(r:Fin k→ℝ)(l h:Fin k→ℚ){a b:ℚ}{x:ℝ}(xx:x∈Icc (a:ℝ) (b:ℝ))
 (rb:∀i,r i∈Icc (l i:ℝ) (h i:ℝ)):
 lowerCount l b≤above r x ∧ above r x≤upperCount h a:=by
  simpa only [lowerCount,upperCount,Rat.cast_lt,Rat.cast_le] using above_count_box r (fun i=>(l i:ℝ)) (fun i=>(h i:ℝ)) xx rb
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem gap_cos_cap {k:ℕ}[NeZero k](φ:ℚ)(m n N:ℕ)(b:ℤ)(q u:ℚ)
 (lo:m≤N)(hi:N≤n)(qc:|q|≤5)
 (cap:let l:=qPiL (φ+(m:ℚ)/k-2*b);let h:=qPiH (φ+(n:ℚ)/k-2*b)
      1≤u ∨ cosTile 24 q+max (q-l) (h-q)+1/10000≤u):
 Real.cos ((φ:ℝ)*π+(N:ℝ)*π/k)≤(u:ℝ):=by
  let a:=φ+(m:ℚ)/k-2*b
  let c:=φ+(n:ℚ)/k-2*b
  let v:ℝ:=(φ:ℝ)+(N:ℝ)/k-2*b
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have p:(a:ℝ)≤v:=by
    dsimp only [a,v];push_cast;linarith only [div_le_div_of_nonneg_right (Nat.cast_le.mpr lo: (m:ℝ)≤N) kp.le]
  have e:v≤(c:ℝ):=by
    dsimp only [c,v];push_cast;linarith only [div_le_div_of_nonneg_right (Nat.cast_le.mpr hi: (N:ℝ)≤n) kp.le]
  have lb:((qPiL a):ℝ)≤v*π:=(qPi_bounds a).1.trans (mul_le_mul_of_nonneg_right p Real.pi_pos.le)
  have ub:v*π≤((qPiH c):ℝ):=(mul_le_mul_of_nonneg_right e Real.pi_pos.le).trans (qPi_bounds c).2
  rw [←Real.cos_sub_int_mul_two_pi ((φ:ℝ)*π+(N:ℝ)*π/k) b]
  rw [show (φ:ℝ)*π+(N:ℝ)*π/k-(b:ℝ)*(2*π)=v*π by dsimp only [v];ring]
  exact cos_tile_cap (qPiL a) (qPiH c) q u lb ub qc cap
end Wick
end
section
open Real Set Finset Filter Topology MeasureTheory
noncomputable section
namespace Wick
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem joins_le{α:Type*}(l r:α→ℚ)(a b:ℚ)(M:List α)(co:joins l r a b M):a≤b:=by
 induction M generalizing a with
 | nil=>exact co.le
 | cons t m ih=>exact co.2.1.trans (ih _ co.2.2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem price_chain{α:Type*}(l r:α→ℚ)(a b:ℚ)(M:List α)(co:joins l r a b M)(f:ℝ→ℝ)(C:ℝ)(u v:α→ℝ)
 (fi:IntegrableOn f (Ioc (a:ℝ) (b:ℝ)))
 (each:∀t∈M,u t≤C*(∫x:ℝ in Ioc (l t:ℝ) (r t:ℝ),f x) ∧ C*(∫x:ℝ in Ioc (l t:ℝ) (r t:ℝ),f x)≤v t):
 (M.map u).sum≤C*(∫x:ℝ in Ioc (a:ℝ) (b:ℝ),f x) ∧ C*(∫x:ℝ in Ioc (a:ℝ) (b:ℝ),f x)≤(M.map v).sum:=by
 induction M generalizing a with
 | nil=>have eq:a=b:=co;subst a;simp
 | cons t m ih=>
  obtain ⟨e,lr,cc⟩:=co
  have ab:(a:ℝ)≤(r t:ℝ):=by exact_mod_cast lr
  have bc:(r t:ℝ)≤(b:ℝ):=by exact_mod_cast joins_le l r _ _ m cc
  have i1:=fi.mono_set (show Ioc (a:ℝ) (r t:ℝ)⊆Ioc (a:ℝ) (b:ℝ) from fun _ h=>⟨h.1,h.2.trans bc⟩)
  have i2:=fi.mono_set (show Ioc (r t:ℝ) (b:ℝ)⊆Ioc (a:ℝ) (b:ℝ) from fun _ h=>⟨ab.trans_lt h.1,h.2⟩)
  have h:=each t (List.mem_cons_self ..)
  rw [e] at h
  have tail:=ih (r t) cc i2 (fun x hx=>each x (List.mem_cons_of_mem t hx))
  rw [←Ioc_union_Ioc_eq_Ioc ab bc,setIntegral_union (Ioc_disjoint_Ioi_same.mono_right (fun _ h=>h.1)) measurableSet_Ioc i1 i2,mul_add]
  exact ⟨add_le_add h.1 tail.1,add_le_add h.2 tail.2⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem positive_subinterval (f:ℝ→ℝ){a b u v:ℝ}
 (fu:IntegrableOn f (Ioc a b))(nn:∀x,0≤f x)(left:a≤u)(right:v≤b):
 (∫x:ℝ in Ioc u v,f x)≤(∫x:ℝ in Ioc a b,f x):=by
 apply setIntegral_mono_set fu (ae_of_all _ nn)
 exact Filter.Eventually.of_forall (fun x hx=>⟨left.trans_lt hx.1,hx.2.trans right⟩)
end Wick
end
section
open Real Set Finset
noncomputable section
namespace Wick
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
def capSlope(M:slopeTable)(i:ℕ):ℕ:=M.foldl (fun m a=> max m a.1) i
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem capSlope_ge(M:slopeTable)(i:ℕ):i≤capSlope M i:=by
 induction M generalizing i with
 | nil=>rfl
 | cons a m ih=>exact (le_max_left i a.1).trans (ih _)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem capSlope_member(M:slopeTable)(i:ℕ){a:ℕ×ℕ}(am:a∈M):a.1≤capSlope M i:=by
 induction M generalizing i with
 | nil=> simp at am
 | cons b m ih=>rcases List.mem_cons.mp am with e|e
                · subst b;exact (le_max_right i a.1).trans (capSlope_ge m _)
                · exact ih _ e
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem sEnv_reprice (P:slopeTable)(B:ℕ){H L:ℝ}(ht:H≤L):
  ((∀a∈P,B≤a.1)→Real.exp ((B:ℝ)/4*(L-H))*sEnv P H≤ sEnv P L) ∧
  ((∀a∈P,a.1≤B)→sEnv P L≤Real.exp ((B:ℝ)/4*(L-H))*sEnv P H):=by
  let Q:=Real.exp ((B:ℝ)/4*(L-H))
  induction P with
  | nil=> simp [sEnv]
  | cons a p ih=>
    let x:ℝ:=(a.1:ℝ)/4
    let w:=fixedVal sD a.2
    have wn:0≤w:=by dsimp [w,fixedVal];positivity
    have ev:w*Real.exp (x*L)=(w*Real.exp (x*H))*Real.exp (x*(L-H)):=by
      rw [mul_assoc,←Real.exp_add];congr 2;ring
    constructor
    · intro u
      have a1:B≤a.1:=u a (List.mem_cons_self ..)
      have d:=ih.1 (fun z hz=>u z (List.mem_cons_of_mem a hz))
      have line:Q*(w*Real.exp (x*H))≤w*Real.exp (x*L):=by
        rw [ev,mul_comm Q];apply mul_le_mul_of_nonneg_left _ (mul_nonneg wn (Real.exp_pos _).le)
        apply Real.exp_le_exp.mpr;apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr ht)
        dsimp only [x];exact div_le_div_of_nonneg_right (Nat.cast_le.mpr a1) (by norm_num)
      change Q*(w*Real.exp (x*H)+sEnv p H)≤w*Real.exp (x*L)+sEnv p L
      rw [mul_add];exact add_le_add line d
    · intro u
      have a1:a.1≤B:=u a (List.mem_cons_self ..)
      have d:=ih.2 (fun z hz=>u z (List.mem_cons_of_mem a hz))
      have line:w*Real.exp (x*L)≤Q*(w*Real.exp (x*H)):=by
        rw [ev,mul_comm Q];apply mul_le_mul_of_nonneg_left _ (mul_nonneg wn (Real.exp_pos _).le)
        apply Real.exp_le_exp.mpr;apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr ht)
        dsimp only [x];exact div_le_div_of_nonneg_right (Nat.cast_le.mpr a1) (by norm_num)
      change w*Real.exp (x*L)+sEnv p L≤Q*(w*Real.exp (x*H)+sEnv p H)
      rw [mul_add];exact add_le_add line d
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem sEnv_filter(P:slopeTable)(b:ℕ×ℕ→Bool)(x:ℝ):sEnv (P.filter b) x≤ sEnv P x:=by
 induction P with
 | nil=> simp
 | cons a p ih=>
  cases eq:b a
  · simp only [List.filter_cons,eq,Bool.false_eq_true,if_false];change sEnv (p.filter b) x≤fixedVal sD a.2*Real.exp ((a.1:ℝ)/4*x)+sEnv p x
    apply ih.trans;linarith only [mul_nonneg (show 0≤fixedVal sD a.2 by unfold fixedVal;positivity) (Real.exp_pos ((a.1:ℝ)/4*x)).le]
  · simp only [List.filter_cons,eq,if_true];exact add_le_add le_rfl ih
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem high_scalar_all {k h:ℕ}(kp:0<k)(P M:slopeTable)(ok:highOK k h P M=true){L:ℝ}(lt:(h:ℝ)/64≤L):
 1/(2*(k:ℝ))≤ sEnv P L-sEnv M L:=by
 let B:=capSlope M 0
 let G:=P.filter (fun a=>decide (B≤a.1))
 let H:ℝ:=(h:ℝ)/64
 let Q:=Real.exp ((B:ℝ)/4*(L-H))
 have a:sD^2+2*k*upperAt h M≤2*k*lowerAt h G:=of_decide_eq_true ok
 have hi:=scalar_high_bound k h G M kp a
 have g:= (sEnv_reprice G B lt).1 (fun a mem=>of_decide_eq_true ((List.mem_filter.mp mem).2))
 have d:= (sEnv_reprice M B lt).2 (fun a mem=>capSlope_member M 0 mem)
 have y:1≤Q:=Real.one_le_exp (mul_nonneg (by positivity) (sub_nonneg.mpr lt))
 have n:0≤1/(2*(k:ℝ)):=by positivity
 have v:=mul_le_mul_of_nonneg_left hi (zero_le_one.trans y)
 have u:=mul_le_mul_of_nonneg_right y n
 have keep:=sEnv_filter P (fun a=>decide (B≤a.1)) L
 change Q*sEnv G H≤ sEnv G L at g
 change sEnv M L≤Q*sEnv M H at d
 change Q*(1/(2*(k:ℝ)))≤Q*(sEnv G H-sEnv M H) at v
 change sEnv G L≤ sEnv P L at keep
 linarith only [g,d,v,u,keep]
end Wick
end
end
end
end
end
end

section
section
open Real Set Finset
namespace Wick
set_option maxRecDepth 30000 in
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 1600000 in
structure GapInfo where
 winding:ℤ
 center:ℚ
 cap:ℚ
set_option maxRecDepth 30000 in
set_option maxHeartbeats 1600000 in
def tLowerValid(l h center lower:ℚ):Prop:=|center|≤5 ∧ (lower≤ -1 ∨ lower≤ sinTile 24 center-max (center-l) (h-center)-1/10000)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 1600000 in
def cUpperValid(l h center u:ℚ):Prop:=|center|≤5 ∧ (1≤u ∨ cosTile 24 center+max (center-l) (h-center)+1/10000≤u)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 1600000 in
def cLowerValid(l h center u:ℚ):Prop:=|center|≤5 ∧ (u≤ -1 ∨ u≤cosTile 24 center-max (center-l) (h-center)-1/10000)
end Wick
end
end

section
section
open Real Set Finset Filter Topology
noncomputable section
namespace Wick
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem trap_budget_flow {f S:ℝ→ℝ}(k h R n:ℕ)(M:slopeTable)
 (kp:0< k)(np:0< n)(hn:64< h)(sq:k*16384^2≤ R^2)(ok:trapOK k h R n M=true)
 (start:1-6*Real.sqrt (k:ℝ)*Real.exp (-rootCenter k)≤ f 1)
 (dy:∀t∈Icc 1 ((h:ℝ)/64),HasDerivAt (fun u=> f u/u) ((2*(k:ℝ)*(S (t^k)-1)-1)/(t^k)^2) (t^k))
 (low:∀t∈Icc 1 ((h:ℝ)/64),1-sEnv M t≤ S (t^k))
 {x:ℝ}(hx:x∈Icc 1 ((h:ℝ)/64)):0< f (x^k):=by
  let H:ℝ:=(h:ℝ)/64
  let q:ℕ:=64*chordSlot k n
  let z:=meshZ k h n
  let u(i:ℕ):=fixedVal sD (trapValue k h (chordNumerator k h n i) q M)
  let v(i:ℕ):=2*(k:ℝ)^2/H^k*u i
  let D:=6*Real.sqrt (k:ℝ)*Real.exp (-rootCenter k)
  have qp:0< q:=Nat.mul_pos (by decide) (chordSlot_pos k n np)
  have hp:0< H:=div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num)
  have zz:z 0=1:=mesh_zero k h n np
  have zn:z n=H:=mesh_last k h n np hn.le
  have zm:StrictMono z:=mesh_inc k h n np hn
  have zp(i:ℕ):0< z i:=by have t:=zm.monotone (Nat.zero_le i);rw [zz] at t;exact zero_lt_one.trans_le t
  have un(i:ℕ):0≤ u i:=by dsimp only [u,fixedVal];positivity
  have vn(i:ℕ):0≤ v i:=mul_nonneg (div_nonneg (by positivity) (pow_nonneg hp.le _)) (un i)
  have ep(i:ℕ)(_hi:i≤ n):2*(k:ℝ)^2*sEnv M (z i)/(z i)^(k+1)≤ v i:=by
    have pi:0< chordNumerator k h n i:=Nat.add_pos_left qp _
    have g:=trap_vertex_bound k h (chordNumerator k h n i) q M pi qp
    change (H/(z i))^k/(z i)*sEnv M (z i)≤ u i at g
    have eq (H X C E:ℝ)(h0:H≠0)(x0:X≠0):C*E/X^(k+1)=C/H^k*((H/X)^k/X*E):=by
      rw [div_pow H X k,pow_succ X k];field_simp [h0,x0] <;> ring
    rw [eq H (z i) (2*(k:ℝ)^2) (sEnv M (z i)) hp.ne' (zp i).ne']
    exact mul_le_mul_of_nonneg_left g (div_nonneg (by positivity) (pow_nonneg hp.le _))
  have ar(i:ℕ):H^k*trapArea z v i=(k:ℝ)^2*((h:ℝ)-64)/(q:ℝ)*((chordStep k i:ℝ)*(u i+u (i+1))):=by
    dsimp only [trapArea,v]
    change H^k*((meshZ k h n (i+1)-meshZ k h n i)*(_+_)/2)=_
    rw [mesh_succ,Nat.cast_sub hn.le]
    change H^k*((((h:ℝ)-64)*(chordStep k i:ℝ)/(q:ℝ))*(_+_)/2)=_
    field_simp [hp.ne',(Nat.cast_pos.mpr qp:0<(q:ℝ)).ne'] <;> ring
  have su:H^k*(∑i∈Finset.range n,trapArea z v i)=(k:ℝ)^2*((h:ℝ)-64)/(q:ℝ)*(∑i∈Finset.range n,(chordStep k i:ℝ)*(u i+u (i+1))):=by
    rw [Finset.mul_sum,Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;exact ar i
  have init:H^k*D≤ fixedVal sD (trapStart k h R):=trap_initial_bound k h R kp sq
  have budget:(z n)^k*(D+∑i∈Finset.range n,trapArea z v i)<1:=by
    rw [zn,mul_add,su]
    exact (add_le_add init le_rfl).trans_lt (trap_scalar_criterion k h R n M np hn.le ok)
  exact trap_positive_at (S:=S) kp M z v (D:=D) (by dsimp only [D];positivity) zz zm vn start ep (by simpa only [zn] using dy) (by simpa only [zn] using low) budget (by simpa only [zn] using hx)
end Wick
end
section
open Real Set Finset Filter Topology
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem high_transport {f S:ℝ→ℝ}{K H x:ℝ}(kp:0< K)(hp:0< H)(hx:H≤ x)(first:0< f H)
 (dy:∀y,H≤ y→HasDerivAt (fun t=> f t/t) ((2*K*(S y-1)-1)/y^2) y)
 (high:∀y,H≤ y→1+1/(2*K)≤ S y):0< f x:=by
  have k20:0<2*K:=by positivity
  have sg(y:ℝ)(hy:y∈interior (Icc H x)):0≤(2*K*(S y-1)-1)/y^2:=by
    have h:=mul_le_mul_of_nonneg_left (high y (interior_subset hy).1) k20.le
    have id:2*K*(1+1/(2*K))=2*K+1:=by field_simp [k20.ne'] <;> ring
    rw [id] at h;apply div_nonneg _ (sq_nonneg _);linarith only [h]
  have m:=monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc H x)
    (fun y hy=>(dy y hy.1).continuousAt.continuousWithinAt)
    (fun y hy=>(dy y (interior_subset hy).1).hasDerivWithinAt) sg
  have z:=m (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  exact (div_pos_iff_of_pos_right (hp.trans_le hx)).mp ((div_pos first hp).trans_le z)
end Wick
end
section
open Real Set Finset
noncomputable section
namespace Wick
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
def sampleValue(a:ℕ×ℚ)(L:ℝ):ℝ:=(a.2:ℝ)*Real.exp ((slopeRat a.1:ℝ)*L)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
def sampleEnv(xs:sampleTable)(L:ℝ):ℝ:=(xs.map (fun a=> sampleValue a L)).sum
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem mass_cast(w:ℕ):(massRat w:ℝ)=fixedVal sD w:=by simp [massRat,fixedVal]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem slope_cast(s:ℕ):(slopeRat s:ℝ)=(s:ℝ)/4:=by simp [slopeRat]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem mass_nonneg(w:ℕ):0≤ massRat w:=by unfold massRat;positivity
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem sample_append(x y:sampleTable)(L:ℝ):sampleEnv (x++y) L=sampleEnv x L+sampleEnv y L:=by simp [sampleEnv]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem splitMass_sound(A:ℚ)(s w l h:ℕ)(ls:l≤ s)(sh:s≤ h)(L:ℝ):
 evalEntry (s,w) L≤ sampleEnv (splitMass A s w l h) L:=by
  by_cases eq:l=h
  · simp [splitMass,eq,sampleEnv,sampleValue,evalEntry,mass_cast,slope_cast]
  have lh:l< h:=lt_of_le_of_ne (ls.trans sh) eq
  let d:ℚ:=(h:ℚ)-l
  let x:ℚ:=((h:ℚ)-s)/d
  let y:ℚ:=((s:ℚ)-l)/d
  have dpos:0< d:=sub_pos.mpr (Nat.cast_lt.mpr lh)
  have xn:0≤ x:=div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr sh)) dpos.le
  have yn:0≤ y:=div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr ls)) dpos.le
  have j(v:ℕ)(c:ℚ)(cp:0≤ c):
    ((massRat w:ℝ)*(c:ℝ)*Real.exp (((slopeRat s:ℝ)-(slopeRat v:ℝ))*(A:ℝ)))*Real.exp ((slopeRat v:ℝ)*L)
    ≤ sampleValue (v,massRat w*c*massRat (upperExpo ((slopeRat s-slopeRat v)*A))) L:=by
    have pr:0≤(massRat w:ℝ):=by exact_mod_cast mass_nonneg w
    have cr:0≤(c:ℝ):=by exact_mod_cast cp
    have f:=upperExpo_ok ((slopeRat s-slopeRat v)*A)
    push_cast at f
    dsimp only [sampleValue,Prod.fst,Prod.snd];push_cast;rw [mass_cast (upperExpo _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left f (mul_nonneg pr cr)) (Real.exp_pos _).le
  have l0:(l:ℝ)/4≤(s:ℝ)/4:=by exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ls) (by norm_num)
  have h0:(s:ℝ)/4≤(h:ℝ)/4:=by exact div_le_div_of_nonneg_right (Nat.cast_le.mpr sh) (by norm_num)
  have e0:(l:ℝ)/4<(h:ℝ)/4:=by exact div_lt_div_of_pos_right (Nat.cast_lt.mpr lh) (by norm_num)
  have w0:0≤(massRat w:ℝ):=by exact_mod_cast mass_nonneg w
  have g:=slope_cover (t:=L) (A:=(A:ℝ)) l0 h0 e0 w0
  have xr:(x:ℝ)=((h:ℝ)/4-(s:ℝ)/4)/((h:ℝ)/4-(l:ℝ)/4):=by dsimp [x,d];push_cast;field_simp [show (h:ℝ)-(l:ℝ)≠0 from sub_ne_zero.mpr (by exact_mod_cast (Ne.symm eq))] <;> ring
  have yr:(y:ℝ)=((s:ℝ)/4-(l:ℝ)/4)/((h:ℝ)/4-(l:ℝ)/4):=by dsimp [y,d];push_cast;field_simp [show (h:ℝ)-(l:ℝ)≠0 from sub_ne_zero.mpr (by exact_mod_cast (Ne.symm eq))] <;> ring
  have p:=add_le_add (j l x xn) (j h y yn)
  rw [xr,yr,slope_cast,slope_cast,slope_cast] at p
  rw [mass_cast] at g p
  simpa [evalEntry,splitMass,eq,sampleEnv,x,y,d,List.map,add_zero] using g.trans p
end Wick
end
end
end
end
end

section
namespace Wick
end Wick
end

section
open Real Set Finset
noncomputable section
namespace Wick
theorem sEnv_nonneg(P:slopeTable)(L:ℝ):0≤ sEnv P L:=by
 induction P with
 | nil=> simp [sEnv]
 | cons a P ih=> exact add_nonneg (mul_nonneg (by dsimp [fixedVal];positivity) (Real.exp_pos _).le) ih
theorem sample_coeff_mono(b:ℕ){x y:ℚ}(xy:x≤ y)(L:ℝ):sampleValue (b,x) L≤ sampleValue (b,y) L:=by
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast xy) (Real.exp_pos _).le
theorem sample_mass_eq(a:ℕ×ℕ)(L:ℝ):sampleValue (a.1,massRat a.2) L=evalEntry a L:=by
  simp [evalEntry,sampleValue,mass_cast,slope_cast]
theorem singleMass_sound(s:ℕ)(H:ℚ)(P:slopeTable){L:ℝ}(hl:(H:ℝ)≤ L):
 (pricedG s H P:ℝ)*Real.exp ((slopeRat s:ℝ)*L)≤ sEnv P L:=by
  induction P with
  | nil=> simp [pricedG,sEnv]
  | cons a p ih=>
    have wn:0≤(massRat a.2:ℝ):=by exact_mod_cast mass_nonneg a.2
    by_cases v:s≤ a.1
    · have b:=single_gain_price (t:=L) (H:=(H:ℝ)) (w:=(massRat a.2:ℝ)) (show (slopeRat s:ℝ)≤(slopeRat a.1:ℝ) by simp only [slope_cast];gcongr) hl wn
      have lo:=lowerExpo_ok ((slopeRat a.1-slopeRat s)*H)
      push_cast at lo
      have e:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lo wn) (Real.exp_pos ((slopeRat s:ℝ)*L)).le
      have z:pricedG s H (a::p)=massRat a.2*massRat (lowerExpo ((slopeRat a.1-slopeRat s)*H))+pricedG s H p:=by simp [pricedG,v]
      rw [z,Rat.cast_add,Rat.cast_mul,mass_cast (lowerExpo _),add_mul]
      change _≤ evalEntry a L+sEnv p L
      apply add_le_add _ ih
      simpa only [evalEntry,←mass_cast,←slope_cast] using e.trans b
    · have z:pricedG s H (a::p)=pricedG s H p:=by simp [pricedG,v]
      rw [z];apply ih.trans;exact le_add_of_nonneg_left (mul_nonneg (by dsimp [fixedVal];positivity) (Real.exp_pos _).le)
end Wick
end
end

section
open Finset
namespace Wick
def qFloorScale (N:ℕ)(p:ℚ):ℚ:=(⌊p*N⌋:ℤ)/(N:ℚ)
end Wick
end

section
open Finset
namespace Wick
def cornerProposal(l a b:ℚ):ℚ:=
 if l<0 ∧ a=0 then -piQU/2 else qFloorScale 262144 (atanCorner l a b)
end Wick
end

section
open Finset Real Set
noncomputable section
namespace Wick
def indexFold(n j:ℕ):ℕ:=min j (n-1-j)
def foldedSum(k:ℕ)(f:ℕ→ℝ):ℝ:=∑j:Fin k,f (indexFold k j)
theorem foldedSum_succ2(k:ℕ)(f:ℕ→ℝ):foldedSum (k+2) f=2*f 0+foldedSum k (fun i=> f (i+1)):=by
  unfold foldedSum
  rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc]
  have mid(i:Fin k):indexFold (k+2) i.castSucc.succ=indexFold k i+1:=by
    dsimp [indexFold];have h:=i.isLt;omega
  have last:indexFold (k+2) (Fin.last k).succ=0:=by dsimp [indexFold];omega
  have first:indexFold (k+2) (0:Fin (k+2))=0:=by simp [indexFold]
  simp_rw [mid];rw [last,first];ring
theorem foldedSum_all(k:ℕ)(f:ℕ→ℝ):
 foldedSum k f=2*(∑j∈range (k/2),f j)+(if k%2=1 then f (k/2) else 0):=by
 induction k using Nat.twoStepInduction generalizing f with
 | zero=> simp [foldedSum]
 | one=> simp [foldedSum,indexFold]
 | more k ih _=>
    rw [foldedSum_succ2, ih (fun i=> f (i+1)),show (k+2)/2=k/2+1 by omega,show (k+2)%2=k%2 by omega,Finset.sum_range_succ']
    split <;> ring
theorem indexFold_q {k:ℕ}[NeZero k](j:Fin k):foldQ j=qArm k (indexFold k j):=by
  have h:=j.isLt
  have kp:0<(k:ℚ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  unfold foldQ qArm indexFold
  have d:((k-1-j.val:ℕ):ℚ)=(k:ℚ)-1-j.val:=by push_cast [Nat.cast_sub (by omega : j.val≤ k-1),Nat.cast_sub (by omega : 1≤ k)];ring
  by_cases t:j.val≤ k-1-j.val
  · rw [min_eq_left t,min_eq_left];field_simp;ring
    field_simp;push_cast;nlinarith only [show (j.val:ℚ)≤((k-1-j.val:ℕ):ℚ) by exact_mod_cast t,d]
  · rw [min_eq_right (le_of_not_ge t),d,min_eq_right];field_simp;ring
    field_simp;push_cast;nlinarith only [show ((k-1-j.val:ℕ):ℚ)≤(j.val:ℚ) by exact_mod_cast (le_of_not_ge t),d]
theorem horizontal_arm_price {k:ℕ}[NeZero k]{L h:ℝ}(lp:0≤ L)(hc:h≤2*(k:ℝ)):
 ‖rWingC k (L:ℂ)‖/((k:ℝ)*π)≤ Real.exp (-h):=by
 let K:ℝ:=k
 have kp:1≤ K:=by dsimp [K];exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne k))
 have pp:=Real.pi_gt_three
 have one:1≤(2:ℝ)*K:=by linarith
 have sqv:Real.sqrt (π/(2*K))≤ K*π:=by
   apply Real.sqrt_le_iff.mpr
   constructor
   · positivity
   · have h0:π/(2*K)≤π:=div_le_self Real.pi_pos.le one
     have h1:π≤ K*π:=by nlinarith only [mul_le_mul_of_nonneg_right kp Real.pi_pos.le]
     exact h0.trans (h1.trans (by nlinarith only [h1,pp,mul_nonneg (show 0≤ K*π by positivity) (show 0≤ K*π-1 by linarith)]))
 have vp:=pi_bound k lp
 change ‖rWingC k (L:ℂ)‖/(K*π)≤_
 apply (div_le_iff₀ (mul_pos (zero_lt_one.trans_le kp) Real.pi_pos)).mpr
 exact vp.trans (by simpa only [mul_comm (K*π),neg_mul] using mul_le_mul sqv (Real.exp_le_exp.mpr (neg_le_neg hc)) (Real.exp_pos _).le (by positivity))
theorem mixed_wing_from_half{k:ℕ}[NeZero k]{L h:ℝ}(lp:0≤ L)(hc:h≤2*(k:ℝ))(F:ℕ→ℝ)
 (each:∀j< k/2,‖vWing k L ((qArm k j:ℝ)*π)‖/((k:ℝ)*π)≤ F j):
 -(2*(∑j∈range (k/2),F j)+Real.exp (-h))≤(k:ℝ)⁻¹*wingTotal k L:=by
 let A:=fun j:ℕ=> if j< k/2 then F j else Real.exp (-h)
 let V:=fun i:Fin k=>‖mixedWing k (modeAngle (positiveArm i)) (L:ℂ)‖
 have v(i:Fin k):V i/((k:ℝ)*π)≤ A (indexFold k i):=by
   let n:=indexFold k i
   have pos:0<(k:ℚ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
   have ang:modeAngle (positiveArm i)=(qArm k n:ℝ)*π:=by rw [folded_angle_q,indexFold_q]
   by_cases lo:n< k/2
   · have frac:qArm k n<1:=by
       apply (div_lt_one pos).mpr
       exact_mod_cast (show 2*n+1< k by omega)
     have a:modeAngle (positiveArm i)<π:=by rw [ang];simpa using mul_lt_mul_of_pos_right (show (qArm k n:ℝ)<1 by exact_mod_cast frac) Real.pi_pos
     dsimp only [V];rw [mixedWing,if_neg a.ne,ang]
     change ‖vWing k L ((qArm k n:ℝ)*π)‖/((k:ℝ)*π)≤(if n<k/2 then F n else Real.exp (-h))
     rw [if_pos lo];exact each n lo
   · have hn:2*n+1=k:=by dsimp [n,indexFold] at *;have p:=i.isLt;omega
     have a:modeAngle (positiveArm i)=π:=by
       rw [ang,show qArm k n=1 from (div_eq_one_iff_eq pos.ne').mpr (by exact_mod_cast hn)];simp
     dsimp only [V];rw [mixedWing,if_pos a]
     simpa [A,n,lo] using horizontal_arm_price (k:=k) lp hc
 have t:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=> v i)
 change _≤ foldedSum k A at t
 rw [foldedSum_all] at t
 have aa:(∑j∈range (k/2),A j)=∑j∈range (k/2),F j:=Finset.sum_congr rfl (fun j hj=> if_pos (Finset.mem_range.mp hj))
 rw [aa] at t
 have p:(if k%2=1 then A (k/2) else 0)≤ Real.exp (-h):=by split <;> simp [A,(Real.exp_pos _).le]
 apply le_trans _ (mixed_wing_price k L V (fun i=> le_rfl))
 linarith only [t,p]
end Wick
end
end

section
section
open Real Set Finset MeasureTheory
noncomputable section
namespace Wick
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem lift_joins{α β:Type*}(j:β→α)(l r:α→ℚ)(a b:ℚ)(xs:List β):
 joins l r a b (xs.map j) ↔ joins (fun t=> l (j t)) (fun t=> r (j t)) a b xs:=by
 induction xs generalizing a with
 | nil=> rfl
 | cons x xs ih=> simp only [List.map_cons,joins,ih]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem gauss_denom_gains {k:ℕ}[NeZero k]{u v d:ℚ}(up:0< u)(uv:u≤ v)(dp:0< d)(sd:piQU*v≤ d^2):
 ((v-u)/((k:ℚ)*d):ℚ)*Real.exp (-(v:ℝ))≤((v:ℝ)-(u:ℝ))/(k:ℝ)*(Real.exp (-(v:ℝ))/Real.sqrt (π*(v:ℝ))):=by
  have vp:=up.trans_le uv
  have sp:0< Real.sqrt (π*(v:ℝ)):=Real.sqrt_pos.mpr (mul_pos Real.pi_pos (by exact_mod_cast vp))
  have e:=((den_gauss_interval (dU:=0) up vp (by norm_num) dp.le (by norm_num only [zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true];exact mul_nonneg (by norm_num [piQL]) up.le) sd).2)
  have vz:0≤(v:ℝ)-(u:ℝ):=sub_nonneg.mpr (by exact_mod_cast uv)
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have c:=one_div_le_one_div_of_le sp e
  push_cast;calc
   _=(((v:ℝ)-(u:ℝ))/(k:ℝ)*Real.exp (-(v:ℝ)))*(1/(d:ℝ)):=by ring
   _≤(((v:ℝ)-(u:ℝ))/(k:ℝ)*Real.exp (-(v:ℝ)))*(1/Real.sqrt (π*(v:ℝ))):=mul_le_mul_of_nonneg_left c (mul_nonneg (div_nonneg vz kp.le) (Real.exp_pos _).le)
   _=_:=by ring
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem gauss_denom_loss {k:ℕ}[NeZero k]{u v d:ℚ}(up:0< u)(uv:u≤ v)(dp:0< d)(sd:d^2≤ piQL*u):
 ((v:ℝ)-(u:ℝ))/(k:ℝ)*(Real.exp (-(u:ℝ))/Real.sqrt (π*(u:ℝ)))≤((v-u)/((k:ℚ)*d):ℚ)*Real.exp (-(u:ℝ)):=by
  have pr:0<(d:ℝ):=by exact_mod_cast dp
  have sr:(d:ℝ)^2≤(piQL:ℝ)*u:=by exact_mod_cast sd
  have de:(d:ℝ)≤ Real.sqrt (π*(u:ℝ)):=(Real.le_sqrt pr.le (mul_nonneg Real.pi_pos.le (by exact_mod_cast up.le))).mpr (sr.trans (mul_le_mul_of_nonneg_right arcPi.1 (by exact_mod_cast up.le)))
  have c:=one_div_le_one_div_of_le pr de
  have vz:0≤(v:ℝ)-(u:ℝ):=sub_nonneg.mpr (by exact_mod_cast uv)
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  push_cast;calc
   _=(((v:ℝ)-(u:ℝ))/(k:ℝ)*Real.exp (-(u:ℝ)))*(1/Real.sqrt (π*(u:ℝ))):=by ring
   _≤(((v:ℝ)-(u:ℝ))/(k:ℝ)*Real.exp (-(u:ℝ)))*(1/(d:ℝ)):=mul_le_mul_of_nonneg_left c (mul_nonneg (div_nonneg vz kp.le) (Real.exp_pos _).le)
   _=_:=by ring
end Wick
end
end
end

section
section
open Complex Real Set Finset MeasureTheory
noncomputable section
namespace Wick
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem nth_evaluate{A:Type*}(d:A)(g:A→ℝ)(n:ℕ)(v:List A)(sz:v.length=n):
 ∑j:Fin n,g (v.getD j d)=(v.map g).sum:=by
  induction n generalizing v with
  | zero=> cases v with
          | nil=> simp
          | cons a t=> simp at sz
  | succ n ih=> cases v with
    | nil=> simp at sz
    | cons a t=>
      simp only [List.length_cons,Nat.succ.injEq] at sz
      rw [Fin.sum_univ_succ]
      change g a+(∑j:Fin n,g (t.getD j d))=g a+(t.map g).sum
      rw [ih t sz]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem evalEntry_flat {A:Type*}(v:List A)(f:A→slopeTable)(L:ℝ):
 sEnv (v.flatMap f) L=(v.map (fun a=> sEnv (f a) L)).sum:=by
 induction v with
 | nil=> simp [sEnv]
 | cons a t ih=> simp only [List.flatMap_cons,List.map_cons,List.sum_cons];simpa [sEnv,List.sum_append] using congrArg (fun z=> sEnv (f a) L+z) ih
end Wick
end
end
end

section
section
open Complex Real Set Finset MeasureTheory
noncomputable section
namespace Wick
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem trig_lower_at {x:ℝ}{a b q v:ℚ}(l:(a:ℝ)≤ x)(h:x≤(b:ℝ))(ok:tLowerValid a b q v):
 (v:ℝ)≤ Real.sin x:=by
 rcases ok.2 with c|c
 · exact (by exact_mod_cast c:(v:ℝ)≤ -1).trans (Real.neg_one_le_sin _)
 · let d:=max (q-a) (b-q)
   have u:(q:ℝ)-(a:ℝ)≤(d:ℝ):=by exact_mod_cast (le_max_left (q-a) (b-q))
   have w:(b:ℝ)-(q:ℝ)≤(d:ℝ):=by exact_mod_cast (le_max_right (q-a) (b-q))
   have z:= (abs_le.mp (quadrant_cell (ε:=(d:ℝ)) x q (by exact_mod_cast ok.1) (abs_le.mpr ⟨by linarith only [l,u],by linarith only [h,w]⟩)).1).1
   have v':(v:ℝ)≤(sinTile 24 q:ℝ)-(d:ℝ)-1/10000:=by have a:((v:ℚ):ℝ)≤((sinTile 24 q-d-1/10000:ℚ):ℝ):=Rat.cast_le.mpr c;push_cast at a;exact a
   linarith only [z,v']
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem cos_lower_at {x:ℝ}{a b q v:ℚ}(l:(a:ℝ)≤ x)(h:x≤(b:ℝ))(ok:cLowerValid a b q v):
 (v:ℝ)≤ Real.cos x:=by
 rcases ok.2 with c|c
 · exact (by exact_mod_cast c:(v:ℝ)≤ -1).trans (Real.neg_one_le_cos _)
 · let d:=max (q-a) (b-q)
   have u:(q:ℝ)-(a:ℝ)≤(d:ℝ):=by exact_mod_cast (le_max_left (q-a) (b-q))
   have w:(b:ℝ)-(q:ℝ)≤(d:ℝ):=by exact_mod_cast (le_max_right (q-a) (b-q))
   have z:= (abs_le.mp (quadrant_cell (ε:=(d:ℝ)) x q (by exact_mod_cast ok.1) (abs_le.mpr ⟨by linarith only [l,u],by linarith only [h,w]⟩)).2).1
   have v':(v:ℝ)≤(cosTile 24 q:ℝ)-(d:ℝ)-1/10000:=by have a:((v:ℚ):ℝ)≤((cosTile 24 q-d-1/10000:ℚ):ℝ):=Rat.cast_le.mpr c;push_cast at a;exact a
   linarith only [z,v']
end Wick
end
section
open Complex Real Set Finset MeasureTheory
noncomputable section
namespace Wick
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem panel_chain_ineq {A:Type*}(l r:A→ℚ)(a b:ℚ)(M:List A)(j:joins l r a b M)(f:ℝ→ℂ)(D:ℝ)(dp:0< D)(g:A→ℝ)
 (fi:IntegrableOn f (Ioc (a:ℝ) (b:ℝ)))(cells:∀t∈M,‖∫x:ℝ in Ioc (l t:ℝ) (r t:ℝ),f x‖/D≤ g t):
 ‖∫x:ℝ in Ioc (a:ℝ) (b:ℝ),f x‖/D≤(M.map g).sum:=by
  induction M generalizing a with
  | nil=> have e:a=b:=j;subst a;simp
  | cons t M ih=>
    obtain ⟨e,ab,keep⟩:=j
    have ar:(a:ℝ)≤(r t:ℝ):=by exact_mod_cast ab
    have rb:(r t:ℝ)≤(b:ℝ):=by exact_mod_cast joins_le l r _ _ M keep
    have f1:=fi.mono_set (show Ioc (a:ℝ) (r t:ℝ)⊆Ioc (a:ℝ) (b:ℝ) from fun _ h=>⟨h.1,h.2.trans rb⟩)
    have f2:=fi.mono_set (show Ioc (r t:ℝ) (b:ℝ)⊆Ioc (a:ℝ) (b:ℝ) from fun _ h=>⟨ar.trans_lt h.1,h.2⟩)
    have c:=cells t (List.mem_cons_self ..)
    have tail:=ih (r t) keep f2 (fun x hx=> cells _ (List.mem_cons_of_mem _ hx))
    rw [e] at c
    rw [←Ioc_union_Ioc_eq_Ioc ar rb,setIntegral_union (Ioc_disjoint_Ioi_same.mono_right (fun _ h=> h.1)) measurableSet_Ioc f1 f2]
    apply (div_le_div_of_nonneg_right (norm_add_le _ _) dp.le).trans
    rw [add_div];exact add_le_add c tail
end Wick
end
end
end
end

section
section
open Finset
namespace Wick
theorem intScale_max(a b d:ℤ)(dp:0<d):max (scaleInt a d) (scaleInt b d)=scaleInt (max a b) d:=by
 have der:0<(d:ℚ):=by exact_mod_cast dp
 rcases le_total a b with h|h
 · rw [max_eq_right h,max_eq_right];exact (div_le_div_iff_of_pos_right der).mpr (by exact_mod_cast h)
 · rw [max_eq_left h,max_eq_left];exact (div_le_div_iff_of_pos_right der).mpr (by exact_mod_cast h)
theorem intScale_sub(a b d:ℤ):scaleInt a d-scaleInt b d=scaleInt (a-b) d:=by unfold scaleInt;rw [←sub_div,Int.cast_sub]
theorem axis_words(l h u v d:ℤ)(dp:0<d):
 boxLQ (scaleInt l d) (scaleInt h d) (scaleInt u d) (scaleInt v d)=scaleInt (lowWordBox l h u v) d ∧
 boxUQ (scaleInt l d) (scaleInt h d) (scaleInt u d) (scaleInt v d)=scaleInt (highWordBox l h u v) d:=by
 have z:scaleInt 0 d=0:=by simp [scaleInt]
 constructor
 · unfold boxLQ lowWordBox;rw [intScale_sub,intScale_sub,intScale_max _ _ _ dp,←z,intScale_max _ _ _ dp]
 · unfold boxUQ highWordBox;rw [intScale_sub,intScale_sub,intScale_max _ _ _ dp]
theorem prodScale_word{k:ℕ}(f:Fin k→ℤ)(d:ℤ):
 (∏i,scaleInt (f i) d)=((∏i,f i:ℤ):ℚ)/(d:ℚ)^k:=by
 simp [scaleInt,Finset.prod_div_distrib]
def quickAxis(k:ℕ)(l h:Fin k→ℤ)(u v d U x y:ℤ):Prop:=0<d ∧ 0<U ∧ 0 ≤ x ∧ 0 ≤ y ∧
 (x*d)^k ≤ (∏i,lowWordBox (l i) (h i) u v)*U^k ∧ (∏i,highWordBox (l i) (h i) u v)*U^k ≤ (y*d)^k
instance (k:ℕ)(l h:Fin k→ℤ)(u v d U x y:ℤ):Decidable (quickAxis k l h u v d U x y):=by unfold quickAxis;infer_instance
theorem quickAxis_sound(k:ℕ)(l h:Fin k→ℤ)(u v d U x y:ℤ)(ok:quickAxis k l h u v d U x y):
 axisOK (fun i=> scaleInt (l i) d) (fun i=> scaleInt (h i) d) ⟨scaleInt u d,scaleInt v d,scaleInt x U,scaleInt y U⟩:=by
 obtain ⟨dp,up,xp,yp,low,high⟩:=ok
 have D:0<(d:ℚ):=by exact_mod_cast dp
 have P:0<(U:ℚ):=by exact_mod_cast up
 have gl:∀i,boxLQ (scaleInt (l i) d) (scaleInt (h i) d) (scaleInt u d) (scaleInt v d)=scaleInt (lowWordBox (l i) (h i) u v) d:=fun i=>(axis_words _ _ _ _ _ dp).1
 have gh:∀i,boxUQ (scaleInt (l i) d) (scaleInt (h i) d) (scaleInt u d) (scaleInt v d)=scaleInt (highWordBox (l i) (h i) u v) d:=fun i=>(axis_words _ _ _ _ _ dp).2
 refine ⟨div_nonneg (by exact_mod_cast xp) P.le,div_nonneg (by exact_mod_cast yp) P.le,?_,?_⟩
 · change scaleInt x U^k ≤ ∏i,boxLQ _ _ _ _
   simp_rw [gl];rw [prodScale_word];simp only [scaleInt,div_pow]
   apply (div_le_div_iff₀ (pow_pos P _) (pow_pos D _)).mpr
   rw [mul_pow] at low;exact_mod_cast low
 · change (∏i,boxUQ _ _ _ _) ≤ scaleInt y U^k
   simp_rw [gh];rw [prodScale_word];simp only [scaleInt,div_pow]
   apply (div_le_div_iff₀ (pow_pos D _) (pow_pos P _)).mpr
   rw [mul_pow] at high;exact_mod_cast high
end Wick
end
section
open Finset
namespace Wick
set_option maxHeartbeats 5000000 in
set_option maxHeartbeats 5000000 in
set_option maxHeartbeats 5000000 in
set_option maxHeartbeats 5000000 in
theorem quickSin(z:ℤ):sinTile 24 ((z:ℚ)/512)=fastSin z:=by
 norm_num [sinTile,Finset.sum_range_succ,iPowQ,fastSin,tSinN,tSinD,Nat.factorial] <;>ring
set_option maxHeartbeats 5000000 in
set_option maxHeartbeats 5000000 in
set_option maxHeartbeats 5000000 in
set_option maxHeartbeats 5000000 in
theorem quickCos(z:ℤ):cosTile 24 ((z:ℚ)/512)=fastCos z:=by
 norm_num [cosTile,Finset.sum_range_succ,iPowQ,fastCos,tCosN,tCosD,Nat.factorial] <;>ring
end Wick
end
section
open Real Set Finset MeasureTheory
noncomputable section
namespace Wick
theorem certifiedGain(m:ℕ)(lo hi:Fin (m+2)→ℚ)(roots:∀i,gammaRoot (m+2) i∈Set.Icc (lo i:ℝ) (hi i:ℝ))
 (A B:ℚ)(Ap:0 ≤ A)(left:gLeft m ≤ (A:ℝ))(right:(B:ℝ) ≤ gRight m)(z:List (AxisStamp×ℚ))
 (join:joins (fun t:AxisStamp×ℚ=>t.1.left) (fun t=>t.1.right) A B z)
 (check:∀t∈z,0<t.1.left ∧ t.1.left ≤ t.1.right ∧ 0<t.2 ∧ piQU*t.1.right ≤ t.2^2 ∧ axisOK lo hi t.1)
 {L:ℝ}(Lp:0 ≤ L):sEnv (z.map (thinGainEntry (m+2))) L ≤ ((m+2:ℕ):ℝ)⁻¹*lobeExp m L:=by
 let k:=m+2
 haveI:NeZero k:=⟨by dsimp [k];omega⟩
 let r:=gammaRoot k
 let F:=fun x:ℝ=> gammaPDF x*Real.exp (L*ampP r x)
 let G:=fun t:AxisStamp×ℚ=>evalEntry (thinGainEntry k t) L
 let V:=fun t:AxisStamp×ℚ=>(k:ℝ)⁻¹*(∫x:ℝ in Ioc (t.1.left:ℝ) (t.1.right:ℝ),F x)
 have fi(x y:ℝ)(xn:0 ≤ x):IntegrableOn F (Ioc x y):=int_gamma_cont ((continuous_const.mul (ampP_cont _)).rexp) xn
 have each(t:AxisStamp×ℚ)(mem:t∈z):G t ≤ V t:=by
   obtain ⟨u,v,d,sd,ax⟩:=check t mem
   let w:ℚ:=(t.1.right-t.1.left)/((k:ℚ)*t.2)
   have wn:0 ≤ w:=div_nonneg (sub_nonneg.mpr v) (mul_nonneg (Nat.cast_nonneg _) d.le)
   have pe:=lowerEntry_ok wn ax.1 t.1.right Lp
   have price:=price_axis_lower (k:=k) r (L:=L) (p:=(t.1.lower:ℝ))
     (by exact_mod_cast u) (by exact_mod_cast v) Lp
     (fun x hx=>(axisStamp_sound r lo hi _ roots ax ⟨hx.1.le,hx.2⟩).1) (gauss_denom_gains (k:=k) u v d sd)
   rw [sub_eq_add_neg,Real.exp_add] at pe
   change evalEntry (lowerEntry w t.1.right t.1.lower) L ≤ V t
   apply pe.trans
   calc _=((w:ℝ)*Real.exp (-(t.1.right:ℝ)))*Real.exp ((t.1.lower:ℝ)*L):=by ring
        _ ≤ V t:=price
 have ch:=(price_chain (fun t:AxisStamp×ℚ=>t.1.left) (fun t=>t.1.right) A B z join F (k:ℝ)⁻¹ G V (fi _ _ (by exact_mod_cast Ap)) (fun t mem=>⟨each t mem,le_rfl⟩)).1
 have si:=positive_subinterval F (fi _ _ (gLeft_pos m).le) (fun x=> mul_nonneg (gamma_nonneg x) (Real.exp_pos _).le) left right
 apply le_trans _ (ch.trans (mul_le_mul_of_nonneg_left si (by positivity)))
 simp [sEnv,G,k,evalEntry,List.map_map,Function.comp_def]
end Wick
end
section
open Real Set Finset MeasureTheory
noncomputable section
namespace Wick
theorem certifiedCommon(m:ℕ)(h4:4 ≤ m+3)(lo hi:Fin (m+3)→ℚ)(roots:∀i,gammaRoot (m+3) i∈Set.Icc (lo i:ℝ) (hi i:ℝ))
 (cap A V:ℚ)(cosCap:Real.cos (π/((m+3:ℕ):ℝ)) ≤ (cap:ℝ))(A0:0 ≤ A)(U:ℝ)(start:(A:ℝ) ≤ U)
 (upper:gLeft (m+1) ≤ (V:ℝ))(cut:hcut (m+3) (m+1) ≤ U)(z:List (AxisStamp×ℚ))
 (jf:joins (fun t:AxisStamp×ℚ=>t.1.left) (fun t=>t.1.right) A V z)
 (check:∀t∈z,0<t.1.left ∧ t.1.left ≤ t.1.right ∧ 0<t.2 ∧ t.2^2 ≤ piQL*t.1.left ∧ axisOK lo hi t.1)
 {L:ℝ}(lp:1 ≤ L):
 -(sEnv (z.flatMap (thinCommon (m+3) cap)) L) ≤ ((m+3:ℕ):ℝ)⁻¹*(modeBlock (gammaRoot (m+3)) modeAngle L U (gLeft (m+1))-modeBlock (gammaRoot (m+3)) (fun j=> modeAngle (positiveArm j)) L U (gLeft (m+1))):=by
  let k:=m+3;haveI:NeZero k:=⟨by dsimp [k];omega⟩
  have kp:0<(k:ℝ):=Nat.cast_pos.mpr (by dsimp [k];omega)
  let r:=gammaRoot k
  let C:=Real.cos (π/(k:ℝ))
  let F:=fun x:ℝ=> gammaPDF x*(2*Real.exp (L*ampP r x*C)+2)
  let G:=fun t:AxisStamp×ℚ=> sEnv (thinCommon k cap t) L
  let val:=fun t:AxisStamp×ℚ=>(k:ℝ)⁻¹*(∫x:ℝ in Ioc (t.1.left:ℝ) (t.1.right:ℝ),F x)
  have pos:0 ≤ C:=Real.cos_nonneg_of_mem_Icc ⟨by
    have g:0 ≤ π/(k:ℝ):=div_nonneg Real.pi_pos.le (Nat.cast_nonneg _)
    linarith only [g,Real.pi_pos],by
    apply (div_le_div_iff_of_pos_left Real.pi_pos kp (by norm_num)).mpr
    exact_mod_cast (show 2 ≤ k by dsimp [k];omega)⟩
  have cn:0 ≤ (cap:ℝ):=pos.trans cosCap
  have fi(u v:ℝ)(up:0≤ u):IntegrableOn F (Ioc u v):=by
    apply int_gamma_cont _ up
    exact (continuous_const.mul (((continuous_const.mul (ampP_cont r)).mul continuous_const).rexp)).add continuous_const
  have each(t:AxisStamp×ℚ)(mem:t∈z):val t≤ G t:=by
    obtain ⟨up,uv,dp,sq,ax⟩:=check t mem
    let w:ℚ:=(t.1.right-t.1.left)/((k:ℚ)*t.2)
    have wn:0≤ w:=div_nonneg (sub_nonneg.mpr uv) (mul_nonneg (Nat.cast_nonneg _) dp.le)
    have ep:(2:ℚ)*(t.1.right-t.1.left)/((k:ℚ)*t.2)=2*w:=by dsimp only [w];ring
    let f₁:=fun x:ℝ=> gammaPDF x*Real.exp (L*(ampP r x*C))
    let f₂:=fun x:ℝ=> gammaPDF x*Real.exp (L*0)
    let S:=Ioc (t.1.left:ℝ) (t.1.right:ℝ)
    have ur:0<(t.1.left:ℝ):=by exact_mod_cast up
    have wr:(t.1.left:ℝ)≤(t.1.right:ℝ):=by exact_mod_cast uv
    have int1:IntegrableOn f₁ S:=int_gamma_cont ((continuous_const.mul ((ampP_cont _).mul continuous_const)).rexp) ur.le
    have int2:IntegrableOn f₂ S:=int_gamma_cont continuous_const ur.le
    have B:(t.1.upper*cap:ℚ)=(t.1.upper*cap:ℚ):=rfl
    have p1:∀x∈S,ampP r x*C≤((t.1.upper*cap:ℚ):ℝ):=by
      intro x hx;push_cast
      apply (mul_le_mul_of_nonneg_left cosCap (amp_nonneg r x)).trans
      exact mul_le_mul_of_nonneg_right (axisStamp_sound _ _ _ _ roots ax ⟨hx.1.le,hx.2⟩).2 cn
    have m1:=price_axis_upper (k:=k) ur wr (zero_le_one.trans lp) int1 p1 (gauss_denom_loss (k:=k) up uv dp sq)
    have m2:=price_axis_upper (k:=k) (p:=0) (f:=fun _=>0) ur wr (zero_le_one.trans lp) int2 (fun _ _=> le_rfl) (gauss_denom_loss (k:=k) up uv dp sq)
    have eq:∀x,F x=2*f₁ x+2*f₂ x:=by intro x;dsimp only [F,f₁,f₂];rw [mul_zero,Real.exp_zero,mul_one,←mul_assoc];ring
    have ib:(∫x:ℝ in S,F x)=2*(∫x:ℝ in S,f₁ x)+2*(∫x:ℝ in S,f₂ x):=by
      simp_rw [eq];rw [integral_add (int1.const_mul _) (int2.const_mul _),integral_const_mul,integral_const_mul]
    have w2:0≤2*w:=mul_nonneg (by norm_num) wn
    have E(p:ℚ):2*((w:ℝ)*Real.exp (-(t.1.left:ℝ))*Real.exp ((p:ℝ)*L))≤ evalEntry (upperEntry (2*w) t.1.left p) L:=by
      have e:=upperEntry_ok w2 t.1.left p lp
      rw [sub_eq_add_neg,Real.exp_add] at e
      push_cast at e;apply le_trans _ e;apply le_of_eq;ring
    have e1:=E (t.1.upper*cap)
    have e2:=E 0
    dsimp only [val];rw [ib];dsimp only [G,thinCommon];rw [ep]
    change _≤ evalEntry (upperEntry (2*w) t.1.left (t.1.upper*cap)) L+(evalEntry (upperEntry (2*w) t.1.left 0) L+0)
    simp only [add_zero];change _≤(w:ℝ)*Real.exp (-(t.1.left:ℝ))*Real.exp (((t.1.upper*cap:ℚ):ℝ)*L) at m1
    change _≤(w:ℝ)*Real.exp (-(t.1.left:ℝ))*Real.exp ((0:ℝ)*L) at m2
    norm_num only [Nat.cast_ofNat,Rat.cast_zero] at m1 m2 e2
    try simp only [one_div] at m1 m2
    change (k:ℝ)⁻¹*(∫x:ℝ in S,f₁ x)≤_ at m1
    change (k:ℝ)⁻¹*(∫x:ℝ in S,f₂ x)≤_ at m2
    linarith only [e1,e2,m1,m2]
  have av:0 ≤ (A:ℝ):=by exact_mod_cast A0
  have ch:=(price_chain (fun t:AxisStamp×ℚ=>t.1.left) (fun t=>t.1.right) A V z jf F (k:ℝ)⁻¹ val G (fi _ _ av) (fun t mem=>⟨le_rfl,each t mem⟩)).2
  have si:=positive_subinterval F (fi A V av) (fun x=> mul_nonneg (gamma_nonneg x) (by positivity)) start upper
  have overlap:=second_overlap (k:=k) h4 r (L:=L) (a:=U) (b:=gLeft (m+1)) (av.trans start) (zero_le_one.trans lp)
    (fun x hx=>two_count_generic m ⟨cut.trans_lt hx.1,hx.2⟩)
  have e:=mul_le_mul_of_nonneg_left overlap (show 0 ≤ (k:ℝ)⁻¹ by positivity)
  have flat(M:List (AxisStamp×ℚ)):sEnv (M.flatMap (fun z=> thinCommon k cap z)) L=(M.map G).sum:=by
    induction M with
    | nil=> simp [sEnv]
    | cons a M ih=> simpa [sEnv,G, List.sum_append] using congrArg (fun v=> sEnv (thinCommon k cap a) L+v) ih
  rw [flat]
  have u:=mul_le_mul_of_nonneg_left si (by positivity:0≤(k:ℝ)⁻¹)
  dsimp only [F,C] at u ch;linarith only [e,u,ch]
end Wick
end
section
open Complex Real Set Finset MeasureTheory
noncomputable section
namespace Wick
def thinGapOK(k nlo nhi:ℕ)(φ:ℚ)(g:GapInfo):Prop:=
 |g.center| ≤ 5 ∧ (1 ≤ g.cap ∨ cosTile 24 g.center+max (g.center-qPiL (φ+(nlo:ℚ)/k-2*g.winding)) (qPiH (φ+(nhi:ℚ)/k-2*g.winding)-g.center)+1/10000 ≤ g.cap)
end Wick
end
section
open Real Complex Set Finset MeasureTheory
noncomputable section
namespace Wick
theorem thinWingDen(k:ℕ)(d:ℚ)(dp:0<d)(sq:d^2 ≤ piQL*(2*(k:ℚ))):
 (d:ℝ) ≤ Real.sqrt (π*(2*(k:ℝ))):=by
 have d0:0<(d:ℝ):=by exact_mod_cast dp
 have sr:(d:ℝ)^2 ≤ (piQL:ℝ)*(2*(k:ℝ)):=by exact_mod_cast sq
 exact (Real.le_sqrt d0.le (by positivity)).mpr (sr.trans (mul_le_mul_of_nonneg_right arcPi.1 (by positivity)))
end Wick
end
section
open Finset
namespace Wick
def quickWindNorm(k:ℕ)(l h:Fin k→ℤ)(c a b d U x y:ℤ):Prop:=0<d ∧ 0<U ∧ 0 ≤ a ∧ 0 ≤ x ∧ 0 ≤ y ∧
 (x*d)^(2*k) ≤ (∏i,complexWordLo (l i) (h i) c a)*U^(2*k) ∧
 (∏i,complexWordHi (l i) (h i) c b)*U^(2*k) ≤ (y*d)^(2*k)
instance (k:ℕ)(l h:Fin k→ℤ)(c a b d U x y:ℤ):Decidable (quickWindNorm k l h c a b d U x y):=by unfold quickWindNorm;infer_instance
theorem complexWord(k:ℕ)(l h:Fin k→ℤ)(c a b d U x y:ℤ)(ok:quickWindNorm k l h c a b d U x y):
 0 ≤ scaleInt a d ∧ 0 ≤ scaleInt x U ∧ 0 ≤ scaleInt y U ∧
 (scaleInt x U)^(2*k) ≤ ∏i,((boxLQ (scaleInt (l i) d) (scaleInt (h i) d) (scaleInt c d) (scaleInt c d))^2+(scaleInt a d)^2) ∧
 (∏i,((boxUQ (scaleInt (l i) d) (scaleInt (h i) d) (scaleInt c d) (scaleInt c d))^2+(scaleInt b d)^2)) ≤ (scaleInt y U)^(2*k):=by
 obtain ⟨dp,up,ap,xp,yp,low,high⟩:=ok
 have D:0<(d:ℚ):=by exact_mod_cast dp
 have P:0<(U:ℚ):=by exact_mod_cast up
 have S(u v:ℤ):scaleInt u d^2+scaleInt v d^2=scaleInt (u^2+v^2) (d^2):=by
   unfold scaleInt;push_cast;rw [div_pow,div_pow,←add_div]
 have gl(i:Fin k):(boxLQ (scaleInt (l i) d) (scaleInt (h i) d) (scaleInt c d) (scaleInt c d))^2+(scaleInt a d)^2=scaleInt (complexWordLo (l i) (h i) c a) (d^2):=by
   rw [(axis_words _ _ _ _ _ dp).1];exact S _ _
 have gh(i:Fin k):(boxUQ (scaleInt (l i) d) (scaleInt (h i) d) (scaleInt c d) (scaleInt c d))^2+(scaleInt b d)^2=scaleInt (complexWordHi (l i) (h i) c b) (d^2):=by
   rw [(axis_words _ _ _ _ _ dp).2];exact S _ _
 refine ⟨div_nonneg (by exact_mod_cast ap) D.le,div_nonneg (by exact_mod_cast xp) P.le,div_nonneg (by exact_mod_cast yp) P.le,?_,?_⟩
 · simp_rw [gl];rw [prodScale_word];simp only [scaleInt,div_pow,Int.cast_pow,←pow_mul]
   apply (div_le_div_iff₀ (pow_pos P _) (pow_pos D _)).mpr
   rw [mul_pow] at low;exact_mod_cast low
 · simp_rw [gh];rw [prodScale_word];simp only [scaleInt,div_pow,Int.cast_pow,←pow_mul]
   apply (div_le_div_iff₀ (pow_pos D _) (pow_pos P _)).mpr
   rw [mul_pow] at high;exact_mod_cast high
theorem roundCorner_le(l a b:ℚ):cornerProposal l a b ≤ atanCorner l a b:=by
 unfold cornerProposal;split
 · rename_i h;obtain ⟨hn,az⟩:=h;simp [atanCorner,not_le.mpr hn,az]
 · unfold qFloorScale;apply (div_le_iff₀ (by norm_num:0<(262144:ℚ))).mpr
   exact_mod_cast Int.floor_le (atanCorner l a b*262144)
theorem quickWindSound(k:ℕ)(l h:Fin k→ℤ)(c a b d U x y:ℤ)(thetaLo thetaHi:ℚ)(ok:quickWindNorm k l h c a b d U x y)
 (lo:thetaLo*k ≤ ∑i,cornerProposal (scaleInt c d-scaleInt (h i) d) (scaleInt a d) (scaleInt b d))
 (hi:-(∑i,cornerProposal (scaleInt (l i) d-scaleInt c d) (scaleInt a d) (scaleInt b d)) ≤ thetaHi*k):
 windOK (fun i=> scaleInt (l i) d) (fun i=> scaleInt (h i) d) (scaleInt c d) ⟨scaleInt a d,scaleInt b d,scaleInt x U,scaleInt y U,thetaLo,thetaHi⟩:=by
 obtain ⟨a0,x0,y0,L,H⟩:=complexWord k l h c a b d U x y ok
 exact ⟨a0,x0,y0,L,H,lo.trans (Finset.sum_le_sum (fun _ _=>roundCorner_le _ _ _)),(neg_le_neg (Finset.sum_le_sum (fun _ _=>roundCorner_le _ _ _))).trans hi⟩
end Wick
end
end
end
end
end
end

section
section
open Real Finset Filter Topology Set Polynomial
noncomputable section
namespace Wick
def radauX(k:ℕ)(i:Fin k):ℝ:=2-gammaRoot k i/(k:ℝ)
def radauT(k:ℕ)(i:Fin k):ℝ:=(radauX k i)^2
def radauC0(t:ℝ):ℝ:=10-5*t
def radauC1(t:ℝ):ℝ:=5*t^2-50*t+70
def radauC2(t:ℝ):ℝ:=-5*t^3+50*t^2-175*t+150
def radauC3(t:ℝ):ℝ:=5*t^4-50*t^3+175*t^2-250*t+100
end Wick
end
end
section
open Complex Real Set Finset Filter Topology
noncomputable section
namespace Wick
theorem atan_wide_tangent {x y c:ℝ}(yp:0< y)(cp:0< c)(low: -2*c≤ x):
 Real.arctan (x/y)≤ Real.arctan (c/y)+y/(y^2+c^2)*(x-c):=by
  let D:=y^2+c^2
  let p:=y/D
  let r:=y/D^2
  have Dp:0< D:=by dsimp [D];positivity
  have pp:0< p:=div_pos yp Dp
  have rp:0< r:=div_pos yp (sq_pos_of_pos Dp)
  have da(z:ℝ):HasDerivAt (fun t:ℝ=> Real.arctan (t/y)) (y/(y^2+z^2)) z:=by
    have den:0< y^2+z^2:=(sq_pos_of_pos yp).trans_le (le_add_of_nonneg_right (sq_nonneg z))
    apply ((Real.hasDerivAt_arctan _).comp z ((hasDerivAt_id z).div_const y)).congr_deriv
    simp only [id_eq];field_simp [yp.ne',den.ne'] <;> ring
  rcases le_total x c with xc|cx
  · let G:=fun z:ℝ=> Real.arctan (z/y)-p*z-r*(c^2*z-z^3/3)
    let Gd:=fun z:ℝ=> y*(z^2-c^2)^2/((y^2+z^2)*D^2)
    have der(z:ℝ):HasDerivAt G (Gd z) z:=by
      have den:0< y^2+z^2:=(sq_pos_of_pos yp).trans_le (le_add_of_nonneg_right (sq_nonneg z))
      apply (((da z).sub ((hasDerivAt_id z).const_mul p)).sub ((((hasDerivAt_id z).const_mul (c^2)).sub ((hasDerivAt_pow 3 z).div_const 3)).const_mul r)).congr_deriv
      dsimp only [Gd,p,r];field_simp [den.ne',Dp.ne'];dsimp [D];ring
    have inc:=monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x c)
      (fun z _=>(der z).continuousAt.continuousWithinAt) (fun z _=>(der z).hasDerivWithinAt)
      (fun z _=> show 0≤ Gd z by dsimp [Gd];positivity)
    have v:=inc (left_mem_Icc.mpr xc) (right_mem_Icc.mpr xc) xc
    have n:0≤ r*((c-x)^2*(2*c+x)/3):=mul_nonneg rp.le (div_nonneg (mul_nonneg (sq_nonneg _) (by linarith only [low])) (by norm_num))
    change Real.arctan (x/y)≤ Real.arctan (c/y)+p*(x-c)
    dsimp only [G] at v;nlinarith only [v,n]
  · let H:=fun z:ℝ=> p*z-Real.arctan (z/y)
    let Hd:=fun z:ℝ=> p-y/(y^2+z^2)
    have der(z:ℝ):HasDerivAt H (Hd z) z:=by
      have v:=(((hasDerivAt_id z).const_mul p).sub (da z))
      apply (v.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t=> show H t=(((fun x:ℝ=>p*id x)-(fun s:ℝ=>Real.arctan (s/y))) t) from rfl))).congr_deriv
      dsimp [Hd];ring
    have nn(z:ℝ)(hz:z∈Icc c x):0≤ Hd z:=by
      dsimp only [Hd,p];apply sub_nonneg.mpr;apply div_le_div_of_nonneg_left yp.le Dp
      dsimp [D];linarith only [pow_le_pow_left₀ cp.le hz.1 2]
    have inc:=monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc c x) (fun z _=>(der z).continuousAt.continuousWithinAt)
      (fun z _=>(der z).hasDerivWithinAt) (fun z hz=> nn z (interior_subset hz))
    have v:=inc (left_mem_Icc.mpr cx) (right_mem_Icc.mpr cx) cx
    change Real.arctan (x/y)≤ Real.arctan (c/y)+p*(x-c)
    dsimp only [H] at v;linarith only [v]
theorem vAtan_precise {k:ℕ}[NeZero k](X:Fin k→ℝ){y c:ℝ}(yp:0< y)(cp:0< c)
   (sp:∀i,-2*c≤ X i)(avg:vAvg X≤ c):vAvg (fun i=> Real.arctan (X i/y))≤ Real.arctan (c/y):=by
  let p:=y/(y^2+c^2)
  have pp:0< p:=div_pos yp (by positivity)
  have z:=vAvg_mono (fun i:Fin k=> atan_wide_tangent yp cp (sp i))
  have eq(i:Fin k):Real.arctan (c/y)+p*(X i-c)=p*X i+0*X i+(Real.arctan (c/y)-p*c):=by ring
  change _≤ vAvg (fun i=> Real.arctan (c/y)+p*(X i-c)) at z
  simp_rw [eq] at z
  rw [vAvg_lin] at z;linarith only [z,mul_le_mul_of_nonneg_left avg pp.le]
theorem precise_angle_bound{k:ℕ}[NeZero k](X:Fin k→ℝ){y c:ℝ}(yp:0< y)(cp:0< c)
   (support:∀i,|X i|≤2*c)(mean:|vAvg X|≤ c):
   |Real.sin (vAvg (fun i=> Real.arctan (X i/y)))|^2*(y^2+c^2)≤ c^2:=by
  let T:=vAvg (fun i=> Real.arctan (X i/y))
  let A:=Real.arctan (c/y)
  have ap:0≤ A:=Real.arctan_nonneg.mpr (div_nonneg cp.le yp.le)
  have am:A<π/2:=Real.arctan_lt_pi_div_two _
  have pos:T≤ A:=vAtan_precise X yp cp (fun i=>by simpa only [neg_mul] using (abs_le.mp (support i)).1) (abs_le.mp mean).2
  have neg:-T≤ A:=by
    have mx:vAvg (fun i=> -(X i))≤ c:=by
      simp only [vAvg,mul_neg,Finset.sum_neg_distrib]
      change -(vAvg X)≤ c;linarith only [(abs_le.mp mean).1]
    have q:=vAtan_precise (fun i=> -(X i)) yp cp (fun i=> by linarith only [(abs_le.mp (support i)).2]) mx
    simpa only [T,neg_div,Real.arctan_neg,vAvg,mul_neg,Finset.sum_neg_distrib] using q
  have ss:|Real.sin T|≤ Real.sin A:=by
    apply abs_le.mpr;constructor
    · have w:=Real.sin_le_sin_of_le_of_le_pi_div_two (x:=-T) (by linarith only [pos,am]) am.le neg
      rw [Real.sin_neg] at w;linarith only [w]
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [neg,am]) am.le pos
  have sq:=(sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans ss)).mpr ss
  have d:Real.sin A^2=c^2/(y^2+c^2):=by
    rw [show A=Real.arctan (c/y) from rfl,Real.sin_arctan,div_pow,Real.sq_sqrt (by positivity)]
    field_simp [yp.ne'] <;> ring
  rw [d] at sq;exact (le_div_iff₀ (by positivity)).mp sq
end Wick
end
end
section
open Real Finset Filter Topology Set
noncomputable section
namespace Wick
theorem rad_avg_add {k:ℕ}(f g:Fin k→ℝ):vAvg (fun i=> f i+g i)=vAvg f+vAvg g:=by
  unfold vAvg;simp only [mul_add,Finset.sum_add_distrib]
theorem rad_avg_mul {k:ℕ}(c:ℝ)(f:Fin k→ℝ):vAvg (fun i=> c*f i)=c*vAvg f:=by
  unfold vAvg;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
theorem radau_support(k:ℕ)(hk:0< k)(i:Fin k):0≤ radauT k i ∧ radauT k i≤4:=by
  let K:ℝ:=k
  have kp:0< K:=Nat.cast_pos.mpr hk
  have cr:gammaRoot k i/K≤4:=(div_le_iff₀ kp).mpr (gammaRoot_lt_four k i).le
  have cl:0≤ gammaRoot k i/K:=div_nonneg (gammaRoot_pos i).le kp.le
  refine ⟨sq_nonneg _,?_⟩;change (2-gammaRoot k i/K)^2≤4
  nlinarith only [mul_nonneg cl (sub_nonneg.mpr cr)]
def radA(q:ℝ):ℝ:=q^2+3*q+1
def radD(q:ℝ):ℝ:=(radA q)^2*(q+4)
def radD1(q:ℝ):ℝ:=2*(radA q)*(2*q+3)*(q+4)+(radA q)^2
end Wick
end
end
section
open Complex Real Set Finset Filter Topology Polynomial MeasureTheory
noncomputable section
namespace Wick
theorem radau_mean(k:ℕ)(hk:0< k):vAvg (radauX k)=1+1/(2*(k:ℝ)):=by
  let K:ℝ:=k
  have kp:0< K:=Nat.cast_pos.mpr hk
  let r:=gammaRoot k
  let X:=radauX k
  have e1: rPow k 1=K*(2*K-1)/2:=(firstFour k).2.1
  have l1:vAvg X=2- rPow k 1/K^2:=by
    have f(i:Fin k):((k:ℝ)⁻¹)*X i=2/K-(1/K^2)*(r i):=by change K⁻¹*(2-r i/K)=_;field_simp [kp.ne'] <;> ring
    unfold vAvg;simp_rw [f];rw [Finset.sum_sub_distrib,←Finset.mul_sum]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,rPow,pow_one]
    dsimp only [K,r] at *;field_simp [kp.ne'] <;> ring
  change vAvg X=1+1/(2*K);rw [l1,e1];field_simp [kp.ne'] <;> ring
end Wick
end
end
end

section
namespace Wick
theorem ifloor_sound(a b:ℤ):ifloor a b=⌊(a:ℚ)/b⌋:=by
  unfold ifloor;split_ifs with bh
  · have hn:0 ≤ -b:=by omega
    obtain ⟨n,hn⟩:=Int.eq_ofNat_of_zero_le hn
    have id:(a:ℚ)/b=((-a:ℤ):ℚ)/(n:ℚ):=by rw [←Int.cast_natCast (R:=ℚ),←hn];push_cast;ring
    rw [id,Rat.floor_intCast_div_natCast];rw [←hn]
  · obtain ⟨n,hn⟩:=Int.eq_ofNat_of_zero_le (not_lt.mp bh)
    subst b;exact (Rat.floor_intCast_div_natCast a n).symm
theorem iceil_sound(a b:ℤ):iceil a b=⌈(a:ℚ)/b⌉:=by
  rw [iceil,ifloor_sound,Int.cast_neg,neg_div,Int.floor_neg,neg_neg]
end Wick
end

section
section
open Real
namespace Wick
def proposedSU(l h:ℚ):ℚ:=min 1 (dUpper (fastSin (trigZ l h)+trigErr l h))
theorem dUpper_ok(v:ℚ):v ≤ dUpper v:=by
 apply (le_div_iff₀ (by norm_num:0<(262144:ℚ))).mpr
 simpa only [mul_comm] using Int.le_ceil (262144*v)
theorem dLower_ok(v:ℚ):dLower v ≤ v:=by
 apply (div_le_iff₀ (by norm_num:0<(262144:ℚ))).mpr
 simpa only [mul_comm] using Int.floor_le (262144*v)
theorem range_center(l h:ℚ):|trigCenter l h| ≤ 5:=by
 let z:=trigZ l h
 have lo:(-2560:ℤ) ≤ z:=le_max_left ..
 have hi:z ≤ (2560:ℤ):=max_le (by decide) (min_le_left ..)
 have a:(-2560:ℚ) ≤ (z:ℚ):=by exact_mod_cast lo
 have b:(z:ℚ) ≤ 2560:=by exact_mod_cast hi
 change |(z:ℚ)/512| ≤ 5;exact abs_le.mpr ⟨by linarith,by linarith⟩
theorem dUofMin(v:ℚ):1 ≤ min 1 (dUpper v) ∨ v ≤ min 1 (dUpper v):=by
 rcases le_total 1 (dUpper v) with h|h
 · exact Or.inl (by rw [min_eq_left h])
 · exact Or.inr ((dUpper_ok v).trans_eq (min_eq_right h).symm)
theorem dLofMax(v:ℚ):max (-1) (dLower v) ≤ -1 ∨ max (-1) (dLower v) ≤ v:=by
 rcases le_total (dLower v) (-1) with h|h
 · exact Or.inl (by rw [max_eq_left h])
 · exact Or.inr ((max_eq_right h).trans_le (dLower_ok v))
theorem proposedSU_ok(l h:ℚ):sineValid l h (trigCenter l h) (proposedSU l h):=by
 refine ⟨range_center l h,?_⟩
 simpa only [trigCenter,proposedSU,trigErr,quickSin,add_assoc] using dUofMin (fastSin (trigZ l h)+trigErr l h)
theorem proposedCU_ok(l h:ℚ):cUpperValid l h (trigCenter l h) (proposedCU l h):=by
 refine ⟨range_center l h,?_⟩
 simpa only [trigCenter,proposedCU,trigErr,quickCos,add_assoc] using dUofMin (fastCos (trigZ l h)+trigErr l h)
theorem proposedSL_ok(l h:ℚ):tLowerValid l h (trigCenter l h) (proposedSL l h):=by
 refine ⟨range_center l h,?_⟩
 simpa only [trigCenter,proposedSL,trigErr,quickSin,sub_add_eq_sub_sub] using dLofMax (fastSin (trigZ l h)-trigErr l h)
theorem proposedCL_ok(l h:ℚ):cLowerValid l h (trigCenter l h) (proposedCL l h):=by
 refine ⟨range_center l h,?_⟩
 simpa only [trigCenter,proposedCL,trigErr,quickCos,sub_add_eq_sub_sub] using dLofMax (fastCos (trigZ l h)-trigErr l h)
def gFuse(k m n:ℕ)(φ:ℚ):GapInfo:=
 let z:=φ+m/(k:ℚ);let t:=φ+n/(k:ℚ);let w:ℤ:=⌊(z+t+2)/4⌋
 let l:=qPiL (z-2*w);let h:=qPiH (t-2*w)
 ⟨w,trigCenter l h,proposedCU l h⟩
theorem gFuse_ok(k m n:ℕ)(φ:ℚ):thinGapOK k m n φ (gFuse k m n φ):=by
 exact proposedCU_ok _ _
def wingFuse(k j:ℕ)(s:WindStamp):ℚ×ℚ:=
 let tr:=qArm k j
 let l:=s.thetaLo-tr*piQU;let h:=s.thetaHi-tr*piQL
 (trigCenter l h,proposedSU l h)
theorem wingFuse_ok(k j:ℕ)(s:WindStamp):sineValid (s.thetaLo-qArm k j*piQU) (s.thetaHi-qArm k j*piQL) (wingFuse k j s).1 (wingFuse k j s).2:=proposedSU_ok _ _
theorem tailFuse_sound(k j:ℕ)(φ:ℚ)(eq:qArm k j=φ)(p:0 ≤ φ):
 ((tailFuse k j).1:ℝ) ≤ Real.sin ((φ:ℝ)*π) ∧ |Real.cos ((φ:ℝ)*π)| ≤ ((tailFuse k j).2:ℝ):=by
 let l:=qArm k j*piQL;let h:=qArm k j*piQU
 have pp:0 ≤ (φ:ℝ):=by exact_mod_cast p
 have lo:(l:ℝ) ≤ (φ:ℝ)*π:=by dsimp only [l];push_cast;rw [eq];exact mul_le_mul_of_nonneg_left arcPi.1 pp
 have hi:(φ:ℝ)*π ≤ (h:ℝ):=by dsimp only [h];push_cast;rw [eq];exact mul_le_mul_of_nonneg_left arcPi.2 pp
 have s:=trig_lower_at lo hi (proposedSL_ok l h)
 have c:=cos_lower_at lo hi (proposedCL_ok l h)
 have u:=cos_tile_cap l h _ _ lo hi (proposedCU_ok l h).1 (proposedCU_ok l h).2
 refine ⟨s,?_⟩
 change |Real.cos _| ≤ ((max (-(proposedCL l h)) (proposedCU l h):ℚ):ℝ)
 rw [Rat.cast_max,Rat.cast_neg,abs_le];constructor
 · exact (neg_le_neg (le_max_left _ _)).trans (by simpa using c)
 · exact u.trans (le_max_right _ _)
end Wick
end
section
open Real Complex Set Finset MeasureTheory
noncomputable section
namespace Wick
theorem range_sEnv(n:ℕ)(t:ℕ→slopeTable)(L:ℝ):
 sEnv ((List.range n).flatMap t) L=∑j∈Finset.range n,sEnv (t j) L:=by
 induction n with
 | zero=> simp [sEnv]
 | succ n ih=>
   simp only [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,Finset.sum_range_succ]
   rw [show ∀ x y:slopeTable,sEnv (x++y) L=sEnv x L+sEnv y L from fun x y=>by simp [sEnv],ih]
end Wick
end
section
open Real
namespace Wick
theorem sEnv_partition(b:ℕ)(xs:slopeTable)(L:ℝ):sEnv (xs.filter (fun a=>a.1 < b)) L+sEnv (xs.filter (fun a=>b ≤ a.1)) L=sEnv xs L:=by
 induction xs with
 | nil=> simp [sEnv]
 | cons a t ih=>
   by_cases h:a.1 < b
   · simp only [List.filter_cons,decide_eq_true_eq,h,not_le.mpr h,decide_true,decide_false,ite_true,ite_false]
     change evalEntry a L+sEnv (t.filter (fun x=>x.1 < b)) L+sEnv (t.filter (fun x=>b ≤ x.1)) L=evalEntry a L+sEnv t L
     linarith only [ih]
   · have g:=le_of_not_gt h
     simp only [List.filter_cons,h,g,decide_true,decide_false,ite_true,ite_false]
     change sEnv (t.filter (fun x=>x.1 < b)) L+(evalEntry a L+sEnv (t.filter (fun x=>b ≤ x.1)) L)=evalEntry a L+sEnv t L
     linarith only [ih]
theorem singleSlot(b:ℕ)(xs:slopeTable)(all:∀a∈xs,a.1=b)(L:ℝ):
 evalEntry (b,(xs.map Prod.snd).sum) L=sEnv xs L:=by
 induction xs with
 | nil=> simp [evalEntry,fixedVal,sEnv]
 | cons a t ih=>
   have ab:=all a (List.mem_cons_self ..)
   have e:=ih (fun z hz=>all z (List.mem_cons_of_mem _ hz))
   change fixedVal sD (a.2+(t.map Prod.snd).sum)*Real.exp ((b:ℝ)/4*L)=evalEntry a L+sEnv t L
   rw [←e]
   unfold evalEntry fixedVal;push_cast;rw [ab];ring
theorem slotTree_sound(d b:ℕ)(xs:slopeTable)(bd:∀a∈xs,b ≤ a.1 ∧ a.1 < b+2^d)(L:ℝ):
 sEnv (slotTree d b xs) L=sEnv xs L:=by
 induction d generalizing b xs with
 | zero=>
   cases xs with
   | nil=> simp [slotTree,sEnv]
   | cons a t=>
     simp only [slotTree,List.isEmpty_cons,Bool.false_eq_true,ite_false]
     change evalEntry (b,((a::t).map Prod.snd).sum) L+0=sEnv (a::t) L
     rw [add_zero];apply singleSlot;intro x hx;have z:=bd x hx;simp only [pow_zero] at z;omega
 | succ d ih=>
   cases xs with
   | nil=> simp [slotTree,sEnv]
   | cons a t=>
     let xs:=a::t;let m:=b+2^d
     have left:∀z∈xs.filter (fun z=>z.1 < m),b ≤ z.1 ∧ z.1 < b+2^d:=by
       intro z hz;obtain ⟨mem,mv⟩:=List.mem_filter.mp hz;exact ⟨(bd z mem).1,of_decide_eq_true mv⟩
     have right:∀z∈xs.filter (fun z=> m ≤ z.1),m ≤ z.1 ∧ z.1 < m+2^d:=by
       intro z hz;obtain ⟨mem,mv⟩:=List.mem_filter.mp hz
       refine ⟨of_decide_eq_true mv,?_⟩
       have u:=(bd z mem).2;rw [pow_succ] at u;dsimp only [m];omega
     simp only [slotTree,List.isEmpty_cons,Bool.false_eq_true,ite_false]
     rw [show ∀x y:slopeTable,sEnv (x++y) L=sEnv x L+sEnv y L from fun x y=>by simp [sEnv]]
     exact ((congrArg₂ (·+·) (ih b _ left) (ih m _ right))).trans (sEnv_partition m xs L)
end Wick
end
section
open Real
noncomputable section
open OMA.P_mo_507347_R1_H1
namespace Wick
theorem splitNodes_sound(ns:List ℕ)(A:ℚ)(M:slopeTable)(L:ℝ):sEnv M L ≤ sampleEnv (M.flatMap (splitNodes ns A)) L:=by
 induction M with
 | nil=> simp [sampleEnv,sEnv]
 | cons a M ih=>
   change evalEntry a L+sEnv M L ≤ sampleEnv (splitNodes ns A a++M.flatMap (splitNodes ns A)) L
   rw [sample_append];exact add_le_add (splitMass_sound A _ _ _ _ (min_le_left ..) (le_max_left ..) L) ih
theorem splitColumn(s:ℕ)(p:sampleTable)(L:ℝ):sampleEnv p L=sampleValue (s,massAtQ s p) L+sampleEnv (withoutColumn s p) L:=by
 induction p with
 | nil=> simp [sampleEnv,sampleValue,massAtQ,withoutColumn]
 | cons q p ih=>
   rcases q with ⟨b,v⟩;by_cases eq:b=s
   · subst b
     have rem:withoutColumn s ((s,v)::p)=withoutColumn s p:=by simp [withoutColumn]
     rw [rem]
     change sampleValue (s,v) L+sampleEnv p L=sampleValue (s,massAtQ s ((s,v)::p)) L+sampleEnv (withoutColumn s p) L
     rw [ih];simp only [massAtQ,List.map_cons,List.sum_cons,Prod.fst,Prod.snd,if_true,sampleValue,Rat.cast_add]
     ring
   · have rem:withoutColumn s ((b,v)::p)=(b,v)::withoutColumn s p:=by simp [withoutColumn,eq]
     rw [rem]
     change sampleValue (b,v) L+sampleEnv p L=sampleValue (s,massAtQ s ((b,v)::p)) L+(sampleValue (b,v) L+sampleEnv (withoutColumn s p) L)
     rw [ih];simp only [massAtQ,List.map_cons,List.sum_cons,Prod.fst,eq,if_false,zero_add];ring
theorem columns_sound(q:slopeTable)(p:sampleTable)(ok:columnsOK q p=true)(L:ℝ):sampleEnv p L ≤ sEnv q L:=by
 induction q generalizing p with
 | nil=> simp only [columnsOK,List.isEmpty_iff] at ok;subst p;simp [sEnv,sampleEnv]
 | cons a q ih=>
   simp only [columnsOK,Bool.and_eq_true,decide_eq_true_eq] at ok
   rw [splitColumn a.1 p]
   change _ ≤ evalEntry a L+sEnv q L
   apply add_le_add _ (ih _ ok.2)
   exact (sample_coeff_mono _ ok.1 L).trans_eq (sample_mass_eq a L)
def compressOK(k:ℕ)(r:CompactRecord):Prop:=
 0<r.n ∧ 64<r.H ∧ k*16384^2 ≤ r.root^2 ∧
 highOK k r.H [(r.B,r.gainMass)] r.Q=true ∧ trapOK k r.H r.root r.n r.Q=true ∧
 massRat r.gainMass ≤ pricedG r.B ((r.H:ℚ)/64) r.gDense ∧
 columnsOK r.Q (r.mDense.flatMap (splitNodes (r.Q.map Prod.fst) r.anchor))=true
instance(k:ℕ)(r:CompactRecord):Decidable (compressOK k r):=by unfold compressOK;infer_instance
end Wick
end
section
open Real Set Finset OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
end Wick
end
section
open Real
namespace Wick
def ePacket(z:LowData)(t:AxisStamp×ℚ):((AxisStamp×ℚ)×List GapInfo):=
 let m:=lowerCount (rLo z) t.1.right;let n:=upperCount (rHi z) t.1.left
 (t,(List.range z.k).map (fun i=>gFuse z.k m n (qFold z.k i)))
def packetsE(z:LowData):List ((AxisStamp×ℚ)×List GapInfo):=(eRows z).map (ePacket z)
def geometryAxisOK(z:LowData)(a b:ℤ)(xs:List AxisWord)(gain:Bool):Bool:=
 let n:=xs.length;let D:=65536*(n:ℤ)
 xs.zipIdx.all (fun it=> let i:=it.2;let t:=it.1;let e:=axisFrom a b n i t
   decide (0<n ∧ 0<e.1.left ∧ e.1.left ≤ e.1.right ∧ 0<e.2 ∧ (if gain then piQU*e.1.right ≤ e.2^2 else e.2^2 ≤ piQL*e.1.left) ∧
   quickAxis z.k (fun j=>z.rs.getD j 0*n) (fun j=>(z.rs.getD j 0+1)*n) (gridI a b n i) (gridI a b n (i+1)) D 16384 t.l t.h))
end Wick
end
section
open Real Set Finset
noncomputable section
namespace Wick
theorem scaleRoot_same(x:ℤ)(n:ℕ)(np:0<n):scaleInt (x*(n:ℤ)) (65536*(n:ℤ))=scaleInt x 65536:=by
 have h:(n:ℚ)≠0:=(Nat.cast_pos.mpr np).ne'
 unfold scaleInt;push_cast;field_simp
theorem cutIval(z:LowData):scaleInt (cutI z) 65536=2*(z.k:ℚ):=by unfold scaleInt cutI;push_cast;ring
theorem axisRows_sound(z:LowData)(a b:ℤ)(xs:List AxisWord)(gain:Bool)(ok:geometryAxisOK z a b xs gain=true):
 ∀t∈panelList a b xs,0<t.1.left ∧ t.1.left ≤ t.1.right ∧ 0<t.2 ∧ (if gain then piQU*t.1.right ≤ t.2^2 else t.2^2 ≤ piQL*t.1.left) ∧ axisOK (rLo z) (rHi z) t.1:=by
 intro t ht
 obtain ⟨it,mem,rfl⟩:=List.mem_map.mp ht
 have H:=List.all_eq_true.mp ok it mem
 simp only [decide_eq_true_eq] at H
 obtain ⟨np,l,r,p,den,c⟩:=H
 refine ⟨l,r,p,den,?_⟩
 have A:=quickAxis_sound _ _ _ _ _ _ _ _ _ c
 simp only [scaleRoot_same _ _ np] at A
 exact A
theorem gapPacketIndex(z:LowData)(t:AxisStamp×ℚ)(j:Fin z.k):
 (ePacket z t).2.getD j ⟨0,0,0⟩=gFuse z.k (lowerCount (rLo z) t.1.right) (upperCount (rHi z) t.1.left) (qFold z.k j):=by
 simp [ePacket,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,j.isLt]
theorem gapPacketJoined(z:LowData)(u v:ℚ)(jc:joins (fun t:AxisStamp×ℚ=>t.1.left) (fun t=>t.1.right) u v (eRows z)):
 joins (fun x:(AxisStamp×ℚ)×List GapInfo=>x.1.1.left) (fun x=>x.1.1.right) u v (packetsE z):=by
 apply (lift_joins (fun p:(AxisStamp×ℚ)×List GapInfo=>p.1) (fun t=>t.1.left) (fun t=>t.1.right) ..).mp
 simpa only [packetsE,List.map_map,ePacket,Function.comp_def,List.map_id_fun',id_eq] using jc
theorem capQ_sound(k:ℕ)(kp:0<k):Real.cos (π/(k:ℝ)) ≤ (capQ k:ℝ):=by
 have cp:0<(k:ℝ):=Nat.cast_pos.mpr kp
 have l:((piQL/(k:ℚ):ℚ):ℝ) ≤ π/(k:ℝ):=by push_cast;exact div_le_div_of_nonneg_right arcPi.1 cp.le
 have h:π/(k:ℝ) ≤ ((piQU/(k:ℚ):ℚ):ℝ):=by push_cast;exact div_le_div_of_nonneg_right arcPi.2 cp.le
 exact cos_tile_cap _ _ _ _ l h (proposedCU_ok _ _).1 (proposedCU_ok _ _).2
end Wick
end
end
end
end
end
end

noncomputable section
namespace HermiteContract
open Wick
def mass (b:ℤ)(j:ℕ):ℝ:=(scale:ℝ)*((boxTape b 65536 j).1:ℝ)/(67108864:ℝ)^j

theorem twoStep (b:ℤ)(j:ℕ):
 (boxTape b 65536 (j+2)).1=(2*b-(4*((j:ℤ)+1)+1)*65536)*(boxTape b 65536 (j+1)).1
 -2*((j:ℤ)+1)*(2*((j:ℤ)+1)-1)*65536^2*(boxTape b 65536 j).1 :=by
  simp only [boxTape]
  obtain ⟨u,v⟩:=boxTape b 65536 j
  push_cast;ring

theorem mass_rec (b:ℤ)(j:ℕ):
 mass b (j+2)=((A b (j+1):ℝ)*mass b (j+1) -(C (j+1):ℝ)*mass b j)/34359738368:=by
  unfold mass
  rw [twoStep]
  simp only [pow_succ]
  unfold A C
  push_cast
  field_simp
  ring

theorem norm_cap {b:ℤ}{j:ℕ}(bn:0≤b)(bu:b≤19000000)(jl:1≤j)(ju:j≤76):
 3*(|(A b j:ℝ)|+|(C j:ℝ)|)≤2*34359738368:=by
  have jz:1≤(j:ℤ):=by exact_mod_cast jl
  have jh:(j:ℤ)≤76:=by exact_mod_cast ju
  have amax:|A b j|≤20000000000:=by
    simp only [A,abs_le];constructor <;> omega
  have cm:0≤(j:ℤ)*(2*(j:ℤ)-1):=mul_nonneg (by omega) (by omega)
  have ch: (j:ℤ)*(2*(j:ℤ)-1)≤76*151:=
    mul_le_mul jh (by omega) (by omega) (by norm_num)
  have cb:|C j|≤800000000:=by dsimp [C];rw [abs_of_nonneg (by omega)];omega
  exact_mod_cast (show 3*(|A b j|+|C j|)≤2*34359738368 by omega)

theorem roundUnit (z d:ℤ)(dp:0<d):
 |((z/d:ℤ):ℝ)-(z:ℝ)/(d:ℝ)|≤1:=by
  have m:=Int.ediv_mul_le z (ne_of_gt dp)
  have rem:=Int.emod_lt_of_pos z dp
  have id:=Int.emod_add_mul_ediv z d
  have h:z<(z/d+1)*d:=by nlinarith only [rem,id]
  have dr:0<(d:ℝ):=by exact_mod_cast dp
  rw [abs_le]
  constructor
  · have hb:(z:ℝ)<(((z/d:ℤ):ℝ)+1)*(d:ℝ):=by exact_mod_cast h
    linarith only [(div_lt_iff₀ dr).mpr hb]
  · have hb:((z/d:ℤ):ℝ)*(d:ℝ)≤(z:ℝ):=by exact_mod_cast m
    linarith only [(le_div_iff₀ dr).mpr hb]

theorem errorStep {a c x y:ℤ}{s t:ℝ}(hc:3*(|(a:ℝ)|+|(c:ℝ)|)≤2*34359738368)
   (ex:|(x:ℝ)-s|≤3)(ey:|(y:ℝ)-t|≤3):
 |(((a*y-c*x)/34359738368:ℤ):ℝ)-((a:ℝ)*t-(c:ℝ)*s)/34359738368|≤3:=by
  let z:=a*y-c*x
  have q:=roundUnit z 34359738368 (by norm_num)
  change |((z/34359738368:ℤ):ℝ)-((a:ℝ)*t-(c:ℝ)*s)/34359738368|≤3
  have de:(z:ℝ)-((a:ℝ)*t-(c:ℝ)*s)=(a:ℝ)*((y:ℝ)-t)-(c:ℝ)*((x:ℝ)-s):=by dsimp [z];push_cast;ring
  have r:|(z:ℝ)/34359738368-((a:ℝ)*t-(c:ℝ)*s)/34359738368|≤2:=by
    rw [←sub_div,de,abs_div,abs_of_pos (by norm_num:(0:ℝ)<34359738368)]
    apply (div_le_iff₀ (by norm_num:(0:ℝ)<34359738368)).mpr
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    linarith only [mul_le_mul_of_nonneg_left ey (abs_nonneg (a:ℝ)),mul_le_mul_of_nonneg_left ex (abs_nonneg (c:ℝ)),hc]
  have zabs:=abs_sub_le ((z/34359738368:ℤ):ℝ) ((z:ℝ)/34359738368) (((a:ℝ)*t-(c:ℝ)*s)/34359738368)
  norm_num only [Int.cast_ofNat] at q
  linarith only [zabs,q,r]
theorem go_error (b:ℤ)(bn:0≤b)(bu:b≤19000000)(i j:ℕ)(jk:j+i+1≤76)
  (x y:ℤ)(ex:|(x:ℝ)-mass b j|≤3)(ey:|(y:ℝ)-mass b (j+1)|≤3):
 |((go b i (j+1) x y:ℤ):ℝ)-mass b (j+i+1)|≤3:=by
 induction i generalizing j x y with
 | zero=>simpa only [go,Nat.add_zero] using ey
 | succ i ih=>
   simp only [go,se]
   have cap:=norm_cap bn bu (show 1≤j+1 by omega) (show j+1≤76 by omega)
   have step:=errorStep cap ex ey
   rw [←mass_rec] at step
   rw [show j+(i+1)+1=(j+1)+i+1 by omega]
   exact ih (j+1) (by omega) y _ ey step

theorem value_error (b:ℤ)(bn:0≤b)(bu:b≤19000000)(k:ℕ)(ku:k≤76):
 |((value k b:ℤ):ℝ)-mass b k|≤3:=by
 have m0:mass b 0=(scale:ℝ):=by simp [mass,boxTape]
 cases k with
 | zero=>simp [value,m0]
 | succ j=>
   have m1:mass b 1=(((2*b-65536)*scale:ℤ):ℝ)/67108864:=by dsimp [mass,boxTape];push_cast;ring
   have q:=roundUnit ((2*b-65536)*scale) 67108864 (by norm_num)
   have sy:|((((2*b-65536)*scale)/67108864:ℤ):ℝ)-mass b 1|≤3:=by
     rw [m1];norm_num only [Int.cast_ofNat] at q;linarith
   simpa only [value,se,Nat.zero_add] using go_error b bn bu j 0 (by omega) scale _ (by rw [m0,sub_self,abs_zero];norm_num) sy

theorem positive_actual {b:ℤ}{k:ℕ}(bn:0≤b)(bu:b≤19000000)(ku:k≤76)(s:3<value k b):
 0<(boxTape b 65536 k).1:=by
 have e:=(abs_le.mp (value_error b bn bu k ku)).2
 have pos:0 < mass b k:=by
   have z:(3:ℝ)<(value k b:ℝ):=by exact_mod_cast s
   linarith only [e,z]
 have m:0<(scale:ℝ)*((boxTape b 65536 k).1:ℝ):=(div_pos_iff_of_pos_right (by positivity)).mp pos
 have g:0<(scale:ℝ):=by norm_num [scale]
 exact_mod_cast (mul_pos_iff_of_pos_left g).mp m

theorem negative_actual {b:ℤ}{k:ℕ}(bn:0≤b)(bu:b≤19000000)(ku:k≤76)(s:value k b < -3):
 (boxTape b 65536 k).1<0:=by
 have e:=(abs_le.mp (value_error b bn bu k ku)).1
 have neg:mass b k<0:=by
   have z:(value k b:ℝ)<(-3:ℝ):=by exact_mod_cast s
   linarith only [e,z]
 by_contra! h
 have hn:0≤((boxTape b 65536 k).1:ℝ):=by exact_mod_cast h
 have sc:(0:ℝ)≤ scale:=by norm_num [scale]
 exact (not_lt_of_ge (div_nonneg (mul_nonneg sc hn) (by positivity))) neg

theorem flip_actual {k:ℕ}{b:ℤ}(ku:k≤76)(bn:0≤b)(bu:b+1≤19000000)(h:flip k b=true):
 (boxTape b 65536 k).1*(boxTape (b+1) 65536 k).1<0:=by
 simp only [flip,se] at h
 split_ifs at h with hl
 · exact mul_neg_of_neg_of_pos (negative_actual bn (by omega) ku hl)
     (positive_actual (by omega) bu ku (of_decide_eq_true h))
 · obtain ⟨hl,hr⟩:=of_decide_eq_true h
   exact mul_neg_of_pos_of_neg (positive_actual bn (by omega) ku hl)
     (negative_actual (by omega) bu ku hr)
end HermiteContract
end

/-! ### Certified midpoint signs for the physical Hermite windows
The monic Laguerre ODE encloses both endpoint signs from one midpoint recurrence.
Any interval that the sufficient test cannot certify uses the exact previous two-endpoint test. -/
namespace GaussianMiddleTaylor
open Polynomial
open scoped Polynomial
noncomputable section
def h0 : ℝ[X] := C (1/2:ℝ)
def raise (n:ℕ) (p:ℝ[X]) : ℝ[X] :=
  (X-(n:ℝ[X])-h0)*p - X*derivative p
def radial : ℕ → ℝ[X]
 | 0 => 1
 | n+1 => raise n (radial n)
def LaguerreODE (n:ℕ) (p:ℝ[X]) : Prop :=
  X*derivative (derivative p) + (h0-X)*derivative p + (n:ℝ[X])*p = 0

theorem raising (n:ℕ)(p:ℝ[X])(hp:LaguerreODE n p) :
    derivative (raise n p) = ((n:ℝ[X])+1)*(p-derivative p) ∧
    LaguerreODE (n+1) (raise n p) := by
  unfold LaguerreODE at hp ⊢
  have hd : derivative (raise n p) = ((n:ℝ[X])+1)*(p-derivative p) := by
    simp only [raise,derivative_sub,derivative_mul,derivative_X,derivative_natCast,
      h0,derivative_C,sub_zero,one_mul]
    unfold h0 at hp
    linear_combination -hp
  refine ⟨hd,?_⟩
  rw [hd, derivative_mul, derivative_add, derivative_natCast, derivative_one, derivative_sub]
  simp only [zero_add,zero_mul, add_zero, Nat.cast_add,Nat.cast_one,raise]
  linear_combination -((n:ℝ[X])+1)*hp

theorem radial_ode : ∀ n : ℕ, LaguerreODE n (radial n)
 | 0 => by simp [LaguerreODE,radial]
 | n+1 => (raising n _ (radial_ode n)).2

theorem radial_derivative(n:ℕ) :
    X*derivative (radial (n+1)) =
    ((n:ℝ[X])+1)*radial (n+1)+((n:ℝ[X])+1)*((n:ℝ[X])+h0)*radial n := by
  rw [radial, (raising n _ (radial_ode n)).1]
  unfold raise; ring

theorem radial_three_term(n:ℕ) :
    radial (n+2) = (X-2*((n:ℝ[X])+1)-h0)*radial (n+1) -
      ((n:ℝ[X])+1)*((n:ℝ[X])+h0)*radial n := by
  change raise (n+1) (radial (n+1))=_
  unfold raise
  rw [radial_derivative]
  push_cast; ring

end
end GaussianMiddleTaylor

namespace GaussianMiddleTaylor
open Finset
noncomputable section

/-- Sum all absolute Taylor coefficients of order at least 2, using the true
row-wise recurrence rather than assuming a numerically guessed root. -/
theorem contracted_tail (c : ℕ → ℝ) (N : ℕ) (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v ≤ 1/500)
    (h : ∀ i, |c (i+2)| ≤ u*|c (i+1)| + v*|c i|) :
    499*(∑ i ∈ range N, |c (i+2)|) ≤ |c 0|+|c 1| := by
  let S := ∑ i ∈ range (N+2), |c i|
  have hs : S = (∑ i ∈ range N, |c (i+2)|) + |c 1| + |c 0| := by
    unfold S
    rw [sum_range_succ', sum_range_succ']
  have hvb : (∑ i ∈ range N, |c i|) ≤ S := by
    unfold S
    rw [sum_range_succ, sum_range_succ]
    linarith [abs_nonneg (c N),abs_nonneg (c (N+1))]
  have hub : (∑ i ∈ range N, |c (i+1)|) ≤ S := by
    unfold S
    rw [sum_range_succ',sum_range_succ]
    linarith [abs_nonneg (c 0),abs_nonneg (c (N+1))]
  have hs0 : 0 ≤ S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have he : (∑ i ∈ range N, |c (i+2)|) ≤ (u+v)*S := by
    calc
      _ ≤ ∑ i ∈ range N, (u*|c (i+1)| + v*|c i|) :=
        Finset.sum_le_sum (fun i _ => h i)
      _ = u*(∑ i ∈ range N, |c (i+1)|) + v*(∑ i ∈ range N, |c i|) := by
        rw [sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
      _ ≤ u*S+v*S := add_le_add (mul_le_mul_of_nonneg_left hub hu)
        (mul_le_mul_of_nonneg_left hvb hv)
      _ = (u+v)*S := by ring
  linarith [mul_le_mul_of_nonneg_right huv hs0]

theorem opposite_from_first_order (a b l r : ℝ)
    (hl : 499*|l| ≤ |a|+|b|) (hr : 499*|r| ≤ |a|+|b|)
    (h : 491*|a| < 489*|b|) : (a-b+l)*(a+b+r) < 0 := by
  rcases le_or_gt 0 b with hb|hb
  · rw [abs_of_nonneg hb] at hl hr h
    apply mul_neg_of_neg_of_pos
    · linarith [le_abs_self a,le_abs_self l,abs_nonneg a]
    · linarith [neg_abs_le a,neg_abs_le r,abs_nonneg a]
  · rw [abs_of_neg hb] at hl hr h
    apply mul_neg_of_pos_of_neg
    · linarith [neg_abs_le a,neg_abs_le l,abs_nonneg a]
    · linarith [le_abs_self a,le_abs_self r,abs_nonneg a]

end
end GaussianMiddleTaylor

namespace GaussianMiddleTaylor
open Polynomial
open scoped Polynomial
noncomputable section
def affine (m d : ℝ) : ℝ[X] := C m + C d * X
def atCenter (p : ℝ[X]) (m d : ℝ) : ℝ[X] := p.comp (affine m d)
theorem centered_derivative (p : ℝ[X]) (m d : ℝ) :
    derivative (atCenter p m d) = C d * atCenter (derivative p) m d := by
  simp [atCenter,affine,derivative_comp]
theorem centered_second (p : ℝ[X]) (m d : ℝ) :
    derivative (derivative (atCenter p m d)) = C d * (C d * atCenter (derivative (derivative p)) m d) := by
  rw [centered_derivative,derivative_mul,derivative_C,zero_mul,zero_add,centered_derivative]
theorem centered_ode (p : ℝ[X]) (k : ℕ) (hp : LaguerreODE k p) (m d : ℝ) :
    let q := atCenter p m d
    C m * derivative (derivative q) + C d * (X * derivative (derivative q))
    + C (d*(1/2-m)) * derivative q - C (d*d) * (X*derivative q)
    + C ((k:ℝ)*d*d) * q = 0 := by
  dsimp only
  rw [centered_second,centered_derivative]
  unfold LaguerreODE at hp
  have h := congrArg (fun t : ℝ[X] => atCenter t m d) hp
  simp only [atCenter,affine,add_comp,mul_comp,sub_comp,X_comp,h0,C_comp,natCast_comp,zero_comp] at h ⊢
  simp only [map_mul,map_sub,map_natCast]
  linear_combination (C d)^2 * h

theorem coeff_xderiv (q : ℝ[X]) (i : ℕ) :
    (X*derivative q).coeff i = (i:ℝ)*q.coeff i := by
  cases i with
  | zero => simp
  | succ i => rw [coeff_X_mul,coeff_derivative]; push_cast; ring

theorem true_center_coeff (p : ℝ[X]) (k : ℕ) (hp : LaguerreODE k p) (m d : ℝ) (i : ℕ) :
    let c := (atCenter p m d).coeff
    m*((i:ℝ)+2)*(i+1)*c (i+2) =
      d*(m-i-1/2)*(i+1)*c (i+1) - d*d*((k:ℝ)-i)*c i := by
  dsimp only
  have h := congrArg (fun v : ℝ[X] => v.coeff i) (centered_ode p k hp m d)
  simp only [coeff_add,coeff_sub,coeff_C_mul,coeff_xderiv,coeff_derivative,
    coeff_zero,Nat.cast_succ,Nat.cast_add,Nat.cast_one] at h
  linear_combination h

end
end GaussianMiddleTaylor

namespace GaussianMiddleTaylor
noncomputable section
/-- Uniform Taylor contraction at every actual midpoint.
The constants only require m≥1/256 and degree at most 76. -/
theorem derivative_row_abs (m n k x y z : ℝ) (hm : 1/256 ≤ m)
    (hn : 0 ≤ n) (hk0 : 0 ≤ k) (hk : k ≤ 76)
    (he : m*(n+2)*(n+1)*z =
      (1/131072)*(m-n-1/2)*(n+1)*y - (1/131072)*(1/131072)*(k-n)*x) :
    |z| ≤ (1/510)* |y|+(1/800000)* |x| := by
  let d : ℝ := 1/131072
  change m*(n+2)*(n+1)*z = d*(m-n-1/2)*(n+1)*y - d*d*(k-n)*x at he
  have hd : 0 ≤ d := by norm_num [d]
  have hm0 : 0 < m := by linarith
  have hp : 0 < m*(n+2)*(n+1) := by positivity
  have n1 : 0 ≤ n+1 := by linarith
  have n2 : 0 ≤ n+2 := by linarith
  have ha : |m-n-1/2| ≤ (m+1)*(n+2) := by
    apply abs_le.mpr; constructor <;> nlinarith [mul_nonneg hm0.le hn]
  have hb : |k-n| ≤ 76*(n+2)*(n+1) := by
    apply abs_le.mpr; constructor <;> nlinarith [sq_nonneg n]
  have ha' : d*(m+1) ≤ m/510 := by dsimp [d]; linarith
  have hb' : d*d*76 ≤ m/800000 := by dsimp [d]; linarith
  have h := calc
    m*(n+2)*(n+1)* |z| = |m*(n+2)*(n+1)*z| := by
      rw [abs_mul, abs_of_nonneg hp.le]
    _ ≤ |d*(m-n-1/2)*(n+1)*y|+|d*d*(k-n)*x| := he ▸ abs_sub _ _
    _ = d* |m-n-1/2| *(n+1)* |y|+d*d* |k-n| * |x| := by
      simp only [abs_mul,abs_of_nonneg hd,abs_of_nonneg n1]
  have ha1 := mul_le_mul_of_nonneg_right ha (mul_nonneg (mul_nonneg hd n1) (abs_nonneg y))
  have hb1 := mul_le_mul_of_nonneg_right hb (mul_nonneg (mul_nonneg hd hd) (abs_nonneg x))
  have ha2 := mul_le_mul_of_nonneg_right ha' (mul_nonneg (mul_nonneg n2 n1) (abs_nonneg y))
  have hb2 := mul_le_mul_of_nonneg_right hb' (mul_nonneg (mul_nonneg n2 n1) (abs_nonneg x))
  apply le_of_mul_le_mul_left (a := m*(n+2)*(n+1)) _ hp
  calc
    _ ≤ _ := h
    _ = |m-n-1/2| * (d*(n+1)*|y|) + |k-n| * (d*d*|x|) := by ring
    _ ≤ _ := add_le_add ha1 hb1
    _ = (d*(m+1))*((n+2)*(n+1)*|y|)+(d*d*76)*((n+2)*(n+1)*|x|) := by ring
    _ ≤ _ := add_le_add ha2 hb2
    _ = _ := by ring

end
end GaussianMiddleTaylor

namespace GaussianMiddleTaylor
open Finset Polynomial
open scoped Polynomial
noncomputable section
def restAt (q : ℝ[X]) (z : ℝ) :=
  ∑ i ∈ range q.natDegree, q.coeff (i+2)*z^(i+2)
theorem eval_by_first_two (q : ℝ[X]) (z : ℝ) :
    q.eval z = restAt q z + q.coeff 1*z + q.coeff 0 := by
  rw [eval_eq_sum_range' (n:=q.natDegree+2) (by omega) z]
  rw [sum_range_succ',sum_range_succ']
  simp [restAt]
theorem restAt_bound (q : ℝ[X]) (z : ℝ) (hz : |z|≤1) :
    |restAt q z| ≤ ∑ i ∈ range q.natDegree, |q.coeff (i+2)| := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,abs_pow]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    ((pow_le_one₀ (abs_nonneg z) hz : |z|^(i+2) ≤ 1)) (abs_nonneg (q.coeff (i+2)))
theorem flips_polynomial (q : ℝ[X])
    (row : ∀ i, |q.coeff (i+2)| ≤ (1/510)*|q.coeff (i+1)| + (1/800000)*|q.coeff i|)
    (h : 491*|q.coeff 0| < 489*|q.coeff 1|) :
    q.eval (-1) * q.eval 1 < 0 := by
  have hc := contracted_tail q.coeff q.natDegree (1/510) (1/800000)
    (by norm_num) (by norm_num) (by norm_num) row
  have hl := restAt_bound q (-1) (by norm_num)
  have hr := restAt_bound q 1 (by norm_num)
  have hg := opposite_from_first_order (q.coeff 0) (q.coeff 1)
    (restAt q (-1)) (restAt q 1) (by linarith) (by linarith) h
  rw [eval_by_first_two q (-1),eval_by_first_two q 1]
  convert hg using 1 <;> ring

end
end GaussianMiddleTaylor

namespace GaussianMiddleTaylor
open Polynomial
open scoped Polynomial
noncomputable section
/-- Uniform real endpoints: the actual radial Laguerre polynomial, every certified
degree and midpoint, using just the value and first derivative coefficients. -/
theorem midpoint_real_sign (k : ℕ) (hk : k≤76) (m : ℝ) (hm : (1:ℝ)/256 ≤ m) :
    let q := atCenter (radial k) m (1/131072)
    491*|q.coeff 0| < 489*|q.coeff 1| →
    (radial k).eval (m-1/131072) * (radial k).eval (m+1/131072) < 0 := by
  dsimp only
  intro h
  have row (i : ℕ) := derivative_row_abs m i k _ _ _ hm (Nat.cast_nonneg i)
    (Nat.cast_nonneg k) (by exact_mod_cast hk)
    (true_center_coeff (radial k) k (radial_ode k) m (1/131072) i)
  have he := flips_polynomial _ row h
  simpa [atCenter,affine,eval_comp,sub_eq_add_neg] using he

end
end GaussianMiddleTaylor

namespace GaussianMiddleTaylor
open Polynomial
open scoped Polynomial
noncomputable section
theorem center0 (p : ℝ[X]) (m d : ℝ) :
    (atCenter p m d).coeff 0 = p.eval m := by
  simp [atCenter,affine,coeff_zero_eq_eval_zero,eval_comp]
theorem center1 (p : ℝ[X]) (m d : ℝ) :
    (atCenter p m d).coeff 1 = d * (derivative p).eval m := by
  have h := congrArg (fun q : ℝ[X] => q.coeff 0) (centered_derivative p m d)
  simpa only [coeff_derivative,Nat.cast_zero,zero_add,mul_one,coeff_C_mul,center0] using h
def tickPoint (t : ℤ) : ℝ := (t:ℝ)/131072
def scaledValue (s : ℝ) (t : ℤ) (j : ℕ) : ℝ :=
  s*(radial j).eval (tickPoint t)/(512:ℝ)^j
theorem scaled_zero (s : ℝ) (t : ℤ) : scaledValue s t 0 = s := by simp [scaledValue,radial]
theorem scaled_one (s : ℝ) (t : ℤ) :
    scaledValue s t 1 = ((t:ℝ)-65536)*s/67108864 := by
  simp [scaledValue,radial,raise,h0,tickPoint]; ring
theorem scaled_step (s : ℝ) (t : ℤ) (j : ℕ) :
    scaledValue s t (j+2) =
     ((((t:ℝ)-(4*((j:ℝ)+1)+1)*65536)*512)*scaledValue s t (j+1) -
      ((j:ℝ)+1)*(2*((j:ℝ)+1)-1)*65536*scaledValue s t j) / 34359738368 := by
  unfold scaledValue; rw [radial_three_term]
  simp [tickPoint,h0,pow_succ]; ring
theorem scaled_slope (s : ℝ) (t : ℤ) (j : ℕ) :
    1024*(t:ℝ)*(s*((atCenter (radial (j+1)) (tickPoint t) (1/131072)).coeff 1)/(512:ℝ)^(j+1)) =
    ((j:ℝ)+1)*(1024*scaledValue s t (j+1)+(2*((j:ℝ)+1)-1)*scaledValue s t j) := by
  rw [center1]
  have h := congrArg (Polynomial.eval (tickPoint t)) (radial_derivative j)
  simp only [eval_mul,eval_add,eval_X,eval_natCast,eval_one,h0,eval_C] at h
  simp only [scaledValue,pow_succ,tickPoint] at h ⊢
  field_simp
  linear_combination (134217728*s)*h

end
end GaussianMiddleTaylor

namespace GaussianMiddleTaylor
noncomputable section
theorem approximate_grad_separation (n t x y u v s : ℝ) (hn : 1≤n) (ht : 0<t)
    (ey : |y-u|≤3) (ex : |x-v|≤3) (hs : 1024*t*s=n*(1024*u+(2*n-1)*v))
    (h : 491*(|y|+3)*1024*t < 489*(|n*(1024*y+(2*n-1)*x)|-3*n*(1024+(2*n-1)))) :
    491*|u| < 489*|s| := by
  have hn0 : 0 ≤ n := by linarith
  have hn1 : 0 ≤ 2*n-1 := by linarith
  have ht1 : 0 < 1024*t := by positivity
  have hu0 := abs_sub_le u y 0
  rw [sub_zero,sub_zero,abs_sub_comm u y] at hu0
  have hu : |u| ≤ |y|+3 := by linarith
  have d0 : n*(1024*y+(2*n-1)*x) - 1024*t*s =
      n*(1024*(y-u)+(2*n-1)*(x-v)) := by rw [hs]; ring
  have d1 : |n*(1024*y+(2*n-1)*x)-1024*t*s| ≤ 3*n*(1024+(2*n-1)) := by
    rw [d0,abs_mul,abs_of_nonneg hn0]
    calc
      _ ≤ n*(|1024*(y-u)|+|(2*n-1)*(x-v)|) := by
        exact mul_le_mul_of_nonneg_left (abs_add_le ..) hn0
      _ ≤ n*(1024*3+(2*n-1)*3) := by
        simp only [abs_mul,abs_of_nonneg hn1,abs_of_nonneg (by norm_num : (0:ℝ)≤1024)]
        exact mul_le_mul_of_nonneg_left (add_le_add (by linarith) (mul_le_mul_of_nonneg_left ex hn1)) hn0
      _ = _ := by ring
  have d2 := abs_sub_le (n*(1024*y+(2*n-1)*x)) (1024*t*s) 0
  rw [sub_zero,sub_zero,abs_mul (1024*t) s,abs_of_nonneg ht1.le] at d2
  have d3 : |n*(1024*y+(2*n-1)*x)|-3*n*(1024+(2*n-1)) ≤ 1024*t*|s| := by
    linarith only [d1,d2]
  apply (mul_lt_mul_iff_of_pos_right ht1).mp
  calc
    _ ≤ 491*(|y|+3)*(1024*t) := mul_le_mul_of_nonneg_right (by linarith) ht1.le
    _ = 491*(|y|+3)*1024*t := by ring
    _ < _ := h
    _ ≤ 489*(1024*t*|s|) := mul_le_mul_of_nonneg_left d3 (by norm_num)
    _ = _ := by ring

end
end GaussianMiddleTaylor


namespace GaussianMidpointTest
open GaussianMiddleTaylor HermiteContract
noncomputable section
def midA (b : Int) (j : Nat) := (2*b+1-(4*(j:Int)+1)*65536)*512
abbrev M (b : Int) (j : Nat) : ℝ := scaledValue (scale:ℝ) (2*b+1) j
theorem mid_cap {b : ℤ} {j : ℕ} (bn : 0≤b) (bu : b≤19000000)
    (jl : 1≤j) (ju : j≤76) : 3*(|(midA b j:ℝ)|+|(C j:ℝ)|) ≤ 2*34359738368 := by
  have jz : 1≤(j:ℤ) := by exact_mod_cast jl
  have jh : (j:ℤ)≤76 := by exact_mod_cast ju
  have ha : |midA b j|≤20000000000 := by simp only [midA,abs_le];constructor <;> omega
  have cm : 0≤(j:ℤ)*(2*(j:ℤ)-1) := mul_nonneg (by omega) (by omega)
  have ch : (j:ℤ)*(2*(j:ℤ)-1)≤76*151 := mul_le_mul jh (by omega) (by omega) (by norm_num)
  have cb : |C j|≤800000000 := by dsimp [C];rw [abs_of_nonneg (by omega)];omega
  exact_mod_cast (show 3*(|midA b j|+|C j|)≤2*34359738368 by omega)
theorem mid_step (b : ℤ) (j : ℕ) :
    M b (j+2)=((midA b (j+1):ℝ)*M b (j+1)-(C (j+1):ℝ)*M b j)/34359738368 := by
  rw [M,scaled_step]
  unfold M midA C
  push_cast; ring

theorem tracking (k : ℕ) (b : ℤ) (bn : 0≤b) (bu : b≤19000000) (i j : ℕ)
    (limit : j+i+1≤76) (x y : ℤ) (ex : |(x:ℝ)-M b j|≤3) (ey : |(y:ℝ)-M b (j+1)|≤3) :
    ∃ U V : ℤ, walk k b i (j+1) x y = midpointTick k b U V ∧
      |(U:ℝ)-M b (j+i)|≤3 ∧ |(V:ℝ)-M b (j+i+1)|≤3 := by
  induction i generalizing j x y with
  | zero => exact ⟨x,y,rfl,by simpa only [Nat.add_zero] using ex,by simpa only [Nat.add_zero] using ey⟩
  | succ i ih =>
    simp only [walk,se]
    have e := errorStep (mid_cap bn bu (show 1≤j+1 by omega) (show j+1≤76 by omega)) ex ey
    rw [←mid_step] at e
    simpa only [show j+(i+1)=(j+1)+i by omega,midA,width] using
      ih (j+1) (by omega) y _ ey e

theorem tracking_first (j : ℕ) (b : ℤ) (bn : 0≤b) (bu : b≤19000000) (ju : j+1≤76) :
    ∃ U V : ℤ, first (j+1) b = midpointTick (j+1) b U V ∧
      |(U:ℝ)-M b j|≤3 ∧ |(V:ℝ)-M b (j+1)|≤3 := by
  have h0 : M b 0=(scale:ℝ) := scaled_zero _ _
  have h1 : M b 1=(((2*b+1-65536)*scale:ℤ):ℝ)/67108864 := by
    rw [M,scaled_one]; push_cast; ring
  have e := roundUnit ((2*b+1-65536)*scale) 67108864 (by norm_num)
  have e1 : |((((2*b+1-65536)*scale)/67108864:ℤ):ℝ)-M b 1|≤3 := by
    rw [h1]; norm_num only [Int.cast_ofNat] at e;linarith
  simpa only [first,se,Nat.zero_add] using tracking (j+1) b bn bu j 0 (by omega) scale _
    (by rw [h0,sub_self,abs_zero];norm_num) e1

theorem endpoint_mass (b : ℤ) (k : ℕ) : scaledValue (scale:ℝ) (2*b) k = mass b k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [scaled_zero,mass,Wick.boxTape]
  | one => rw [scaled_one]; unfold mass; simp [Wick.boxTape]; push_cast; ring
  | more j h0 h1 =>
    rw [scaled_step,mass_rec,h0,h1]
    unfold A C
    push_cast; ring

end
end GaussianMidpointTest

namespace GaussianMidpointTest
open GaussianMiddleTaylor HermiteContract Polynomial
noncomputable section
theorem pay_real (k : ℕ) (b U V : ℤ) (h : midpointTick k b U V=true) :
    491*(|(V:ℝ)|+3)*1024*(2*(b:ℝ)+1) <
    489*(|(k:ℝ)*(1024*(V:ℝ)+(2*(k:ℝ)-1)*(U:ℝ))| -3*(k:ℝ)*(1024+(2*(k:ℝ)-1))) := by
  unfold midpointTick at h
  have hh := of_decide_eq_true h
  simp only [Int.natCast_natAbs] at hh
  exact_mod_cast hh
theorem midpoint_to_boxes (j : ℕ) (b : ℤ) (blo : 256≤b) (bhi : b+1≤19000000)
    (lim : j+1≤76) (hf : first (j+1) b=true) :
    (Wick.boxTape b 65536 (j+1)).1*(Wick.boxTape (b+1) 65536 (j+1)).1<0 := by
  let t : ℤ := 2*b+1
  let m := tickPoint t
  let q := atCenter (radial (j+1)) m (1/131072)
  let c : ℝ := (scale:ℝ)/(512:ℝ)^(j+1)
  have cp : 0<c := by dsimp [c]; apply div_pos _ (by positivity);norm_num [scale]
  have br : (256:ℝ)≤b := by exact_mod_cast blo
  have tp : 0<(t:ℝ) := by dsimp [t];push_cast;linarith
  have mp : (1:ℝ)/256 ≤ m := by dsimp [m,tickPoint,t];push_cast;linarith
  obtain ⟨U,V,hh,eu,ev⟩ := tracking_first j b (by omega) (by omega) lim
  rw [hh] at hf
  have B : M b (j+1)=c*q.coeff 0 := by rw [show q=atCenter (radial (j+1)) m (1/131072) by rfl,center0];dsimp [M,scaledValue,c,m,t];ring
  have slope : 1024*(t:ℝ)*(c*q.coeff 1)=((j:ℝ)+1)*(1024*M b (j+1)+(2*((j:ℝ)+1)-1)*M b j) := by
    convert scaled_slope (scale:ℝ) t j using 1 <;> dsimp only [c,q,m,M,t] <;> ring
  have pay := pay_real _ _ _ _ hf
  push_cast at pay
  have p := approximate_grad_separation ((j:ℝ)+1) (t:ℝ) U V (M b (j+1)) (M b j)
    (c*q.coeff 1) (by linarith [Nat.cast_nonneg (α := ℝ) j]) tp ev eu slope (by simpa [t] using pay)
  rw [B,abs_mul,abs_mul,abs_of_pos cp] at p
  have straight : 491*|q.coeff 0| < 489*|q.coeff 1| := by
    apply (mul_lt_mul_iff_of_pos_left cp).mp
    calc
      _ = 491*(c*|q.coeff 0|) := by ring
      _ < _ := p
      _ = _ := by ring
  have realSign := midpoint_real_sign (j+1) lim m mp straight
  have el : tickPoint (2*b)=m-1/131072 := by dsimp [tickPoint,m,t];push_cast;ring
  have er : tickPoint (2*(b+1))=m+1/131072 := by dsimp [tickPoint,m,t];push_cast;ring
  have scaledSign : scaledValue (scale:ℝ) (2*b) (j+1) * scaledValue (scale:ℝ) (2*(b+1)) (j+1)<0 := by
    unfold scaledValue;rw [el,er]
    calc
      _ = (c*c)*((radial (j+1)).eval (m-1/131072)*(radial (j+1)).eval (m+1/131072)) := by dsimp [c];ring
      _ < 0 := mul_neg_of_pos_of_neg (mul_pos cp cp) realSign
  rw [endpoint_mass,endpoint_mass] at scaledSign
  let K : ℝ := (scale:ℝ)/(67108864:ℝ)^(j+1)
  have kp : 0<K := by dsimp [K];apply div_pos _ (by positivity);norm_num [scale]
  have z : (K*K)*(((Wick.boxTape b 65536 (j+1)).1:ℝ)*((Wick.boxTape (b+1) 65536 (j+1)).1:ℝ)) < 0 := by
    calc
      _ = mass b (j+1)*mass (b+1) (j+1) := by dsimp [K,mass];ring
      _ < 0 := scaledSign
  exact_mod_cast (neg_of_mul_neg_right z (mul_pos kp kp).le)
theorem flip_box (k : ℕ) (b : ℤ) (h0 : 0≤b) (h1 : b+1≤19000000)
    (ku : k≤76) (h : GaussianMidpointTest.flip k b=true) :
    (Wick.boxTape b 65536 k).1*(Wick.boxTape (b+1) 65536 k).1<0 := by
  simp only [GaussianMidpointTest.flip,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨blo,hf⟩|old
  · cases k with
    | zero => simp [first] at hf
    | succ j => exact midpoint_to_boxes j b blo h1 ku hf
  · exact HermiteContract.flip_actual ku h0 h1 old

end
end GaussianMidpointTest

section
open Real Finset
namespace Wick
open Polynomial
theorem bRootTable (k:ℕ)(p:bPage k)(len:p.1.length=k)
    (ord:(List.range (k-1)).all (fun i=>decide (p.1.toArray.getD i 0+1<p.1.toArray.getD (i+1) 0))=true):
    rootTableOK k 65536 (fun i=>p.1.toArray.getD i 0):=by
 let A:=fun i:ℕ=>p.1.toArray.getD i 0
 have nx(i:ℕ)(hi:i+1<k):A i+1<A (i+1):=of_decide_eq_true (List.all_eq_true.mp ord i (List.mem_range.mpr (by omega)))
 have ch(i j:ℕ)(hi:i<j)(hj:j<k):A i+1<A j:=by
  induction j with
  | zero=>omega
  | succ j ih=>
    by_cases h:i=j
    · subst i;exact nx _ hj
    · exact lt_trans (ih (by omega) (by omega)) (by have a:=nx j hj;omega)
 refine ⟨by decide,?_,fun i j h=>ch i.val j.val h j.isLt⟩
 intro i
 have hi:i.val<p.1.length:=len.symm ▸ i.isLt
 have mem:A i.val∈p.1:=by simpa [A,Array.getD,hi] using (List.getElem_mem hi : p.1[i.val]∈p.1)
 have f:=List.all_eq_true.mp p.2 _ mem
 unfold bFlip at f
 obtain ⟨nn,ff⟩:=Bool.and_eq_true_iff.mp f
 obtain ⟨ku,lo,hi⟩:=of_decide_eq_true nn
 exact ⟨lo,GaussianMidpointTest.flip_box k _ lo hi ku ff⟩
theorem rootsListEq(k:ℕ)(A:Array ℤ)(sz:A.size=k):
 List.ofFn (fun i:Fin k=>A.getD i 0)=A.toList:=by
 apply List.ext_getElem
 · simp [sz]
 · intro i h₁ h₂
   have hi:i<A.size:=by simpa using h₂
   simp [Array.getD,hi]
theorem arrayProduct(k:ℕ)(A:Array ℤ)(sz:A.size=k)(f:ℤ→ℤ):
 (A.toList.map f).prod=∏i:Fin k,f (A.getD i 0):=by
 rw [←rootsListEq k A sz]
 rw [←Fin.prod_ofFn]
 congr 1
 apply List.ext_getElem
 · simp
 · intro i hi hj;simp
theorem arraySum(k:ℕ)(A:Array ℤ)(sz:A.size=k)(f:ℤ→ℤ):
 (A.toList.map f).sum=∑i:Fin k,f (A.getD i 0):=by
 rw [←rootsListEq k A sz]
 rw [←Fin.sum_ofFn]
 congr 1
 apply List.ext_getElem
 · simp
 · intro i hi hj;simp
end Wick
end

section
open Real Finset
namespace Wick
def arrAxisPrc(k:ℕ)(rs:Array ℤ)(n:ℕ)(u v x y:ℤ):Prop:=
 0<n ∧ 0≤x ∧ 0≤y ∧
 (4*x*(n:ℤ))^k ≤ (rs.toList.map (fun t=>lowWordBox (t*n) ((t+1)*n) u v)).prod ∧
 (rs.toList.map (fun t=>highWordBox (t*n) ((t+1)*n) u v)).prod ≤ (4*y*(n:ℤ))^k
instance (k:ℕ)(rs:Array ℤ)(n:ℕ)(u v x y:ℤ):Decidable (arrAxisPrc k rs n u v x y):=by unfold arrAxisPrc;infer_instance
theorem arrayAxisSound(k:ℕ)(rs:Array ℤ)(sz:rs.size=k)(n:ℕ)(u v x y:ℤ)(ok:arrAxisPrc k rs n u v x y):
 quickAxis k (fun j=>rs.getD j 0*n) (fun j=>(rs.getD j 0+1)*n) u v (65536*(n:ℤ)) 16384 x y:=by
 rcases ok with ⟨nn,x0,y0,l,h⟩
 rw [arrayProduct k rs sz] at l h
 have fac(a:ℤ):(a*(65536*(n:ℤ)))^k=(4*a*n)^k*(16384:ℤ)^k:=by rw [←mul_pow];congr 1;ring
 exact ⟨mul_pos (by norm_num) (by exact_mod_cast nn),by norm_num,x0,y0,
   (fac x).trans_le (mul_le_mul_of_nonneg_right l (by positivity)),(mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (fac y).symm⟩
def arrAxisOK(z:LowData)(a b:ℤ)(xs:List AxisWord)(gain:Bool):Bool:=
 let n:=xs.length
 xs.zipIdx.all (fun it=>let i:=it.2;let t:=it.1;let e:=axisFrom a b n i t
  decide (0<n ∧ 0<e.1.left ∧ e.1.left≤e.1.right ∧ 0<e.2 ∧ (if gain then piQU*e.1.right≤e.2^2 else e.2^2≤piQL*e.1.left) ∧
  arrAxisPrc z.k z.rs n (gridI a b n i) (gridI a b n (i+1)) t.l t.h))
theorem arrAxisTo(z:LowData)(sz:z.rs.size=z.k)(a b:ℤ)(xs:List AxisWord)(gain:Bool)(ok:arrAxisOK z a b xs gain=true):
 geometryAxisOK z a b xs gain=true:=by
 apply List.all_eq_true.mpr;intro it mem
 have h:=List.all_eq_true.mp ok it mem
 simp only [decide_eq_true_eq] at h ⊢
 obtain ⟨n,left,order,den,dp,norm⟩:=h
 exact ⟨n,left,order,den,dp,arrayAxisSound _ _ sz _ _ _ _ _ norm⟩
end Wick
end

section
open Real Complex Set Finset MeasureTheory
noncomputable section
namespace Wick
theorem looseEntry_eq(w h p:ℚ):upperEntry w h (max 0 p)=looseEntry w h p:=by
  by_cases e:max 0 p=0
  · simp [upperEntry,looseEntry,e,upperSlope]
  · have hh:0< max 0 p:=lt_of_le_of_ne (le_max_left ..) (Ne.symm e)
    simp [upperEntry,looseEntry,not_le.mpr hh]
theorem looseEntry_ok{w:ℚ}(wn:0≤w)(h p:ℚ){L:ℝ}(lp:1≤L):
 (w:ℝ)*Real.exp ((p:ℝ)*L-h)≤evalEntry (looseEntry w h p) L:=by
  rw [←looseEntry_eq]
  apply le_trans _ (upperEntry_ok wn h (max 0 p) lp)
  apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast wn)
  apply Real.exp_le_exp.mpr
  exact sub_le_sub_right (mul_le_mul_of_nonneg_right (by exact_mod_cast (le_max_right 0 p)) (zero_le_one.trans lp)) _
def looseGapEntries(k:ℕ)(s:AxisStamp)(d:ℚ)(es:List GapInfo):slopeTable:=es.map (fun e=>looseEntry ((s.right-s.left)/((k:ℚ)*d)) s.left (extremalQ s.lower s.upper e.cap))
theorem looseGapCell(k:ℕ)[NeZero k](r:Fin k→ℝ)(lo hi:Fin k→ℚ)(roots:∀i,r i∈Set.Icc (lo i:ℝ) (hi i:ℝ))(φ:ℚ)(θ:ℝ)(eq:θ=(φ:ℝ)*π)
 (s:AxisStamp)(d:ℚ)(e:GapInfo)(up:0< s.left)(uv:s.left ≤ s.right)(dp:0<d)(sq:d^2 ≤ piQL*s.left)(ao:axisOK lo hi s)
 (ok:thinGapOK k (lowerCount lo s.right) (upperCount hi s.left) φ e){L:ℝ}(lp:1 ≤ L):
 (k:ℝ)⁻¹*(∫x:ℝ in Ioc (s.left:ℝ) (s.right:ℝ),gammaPDF x*‖mode r θ L x‖)
 ≤ evalEntry (looseEntry ((s.right-s.left)/((k:ℚ)*d)) s.left (extremalQ s.lower s.upper e.cap)) L:=by
  let w:ℚ:=(s.right-s.left)/((k:ℚ)*d)
  let p:=extremalQ s.lower s.upper e.cap
  have ub (x:ℝ)(xx:x∈Ioc (s.left:ℝ) (s.right:ℝ)):
   ampP r x*Real.cos (θ+(above r x:ℝ)*π/(k:ℝ))≤(p:ℝ):=by
    have am:=axisStamp_sound _ _ _ _ roots ao ⟨xx.1.le,xx.2⟩
    have ⟨al,au⟩:=above_count_rat r lo hi ⟨xx.1.le,xx.2⟩ roots
    have z:=gap_cos_cap (k:=k) φ _ _ _ e.winding e.center e.cap al au ok.1 ok.2
    rw [eq];apply (secant_momentum (amp_nonneg _ _) am z).trans;apply le_of_eq
    dsimp only [p,extremalQ];split_ifs with h h' h' <;> push_cast <;> first | rfl | (exfalso;exact (by exact_mod_cast h':(e.cap:ℝ)<0).not_ge h) | (exfalso;exact h (by exact_mod_cast (le_of_not_gt h')))
  have w0:0≤ w:=div_nonneg (sub_nonneg.mpr uv) (mul_nonneg (Nat.cast_nonneg _) dp.le)
  have v:=mode_density_price r (by exact_mod_cast up) (by exact_mod_cast uv) (zero_le_one.trans lp) ub (gauss_denom_loss (k:=k) up uv dp sq)
  have e0:=looseEntry_ok w0 s.left p lp
  rw [sub_eq_add_neg,Real.exp_add] at e0
  have v1:(k:ℝ)⁻¹*(∫x:ℝ in Ioc (s.left:ℝ) (s.right:ℝ),gammaPDF x*‖mode r (θ) L x‖)≤((w:ℝ)*Real.exp (-(s.left:ℝ)))*Real.exp ((p:ℝ)*L):=by
    simpa only [w] using v
  apply v1.trans;apply le_trans _ e0;apply le_of_eq;ring
theorem looseCoveredGap(k:ℕ)[NeZero k](r:Fin k→ℝ)(θ:Fin k→ℝ)(lo hi:Fin k→ℚ)(roots:∀i,r i∈Set.Icc (lo i:ℝ) (hi i:ℝ))
 (φ:Fin k→ℚ)(ang:∀j,θ j=(φ j:ℝ)*π)(u v:ℚ)(up:0 ≤ u)(A B:ℝ)(a0:(u:ℝ) ≤ A)(b0:B ≤ (v:ℝ))
 (zs:List ((AxisStamp×ℚ)×List GapInfo))
 (jn:joins (fun z:(AxisStamp×ℚ)×List GapInfo=>z.1.1.left) (fun z=>z.1.1.right) u v zs)
 (check:∀z∈zs,0<z.1.1.left ∧ z.1.1.left ≤ z.1.1.right ∧ 0<z.1.2 ∧ z.1.2^2 ≤ piQL*z.1.1.left ∧ axisOK lo hi z.1.1 ∧
 z.2.length=k ∧ ∀j:Fin k,thinGapOK k (lowerCount lo z.1.1.right) (upperCount hi z.1.1.left) (φ j) (z.2.getD j ⟨0,0,0⟩))
 {L:ℝ}(lp:1 ≤ L):(k:ℝ)⁻¹*|modeBlock r θ L A B| ≤ sEnv (zs.flatMap (fun z=>looseGapEntries k z.1.1 z.1.2 z.2)) L:=by
  have UR:0 ≤ (u:ℝ):=by exact_mod_cast up
  let F:=fun x:ℝ=>∑j:Fin k,gammaPDF x*‖mode r (θ j) L x‖
  let f:=fun (j:Fin k) (x:ℝ)=> gammaPDF x*‖mode r (θ j) L x‖
  have fi(j:Fin k){a b:ℝ}(ap:0≤ a):IntegrableOn (f j) (Ioc a b):=by
   have it:=massMode_int r (θ j) L (s:=Ioc a b) measurableSet_Ioc (R:=b) (fun x hx=>⟨ap.trans_lt hx.1,hx.2⟩)
   apply it.norm.congr;filter_upwards with x;dsimp [f];rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (gamma_nonneg _)]
  have fiF{a b:ℝ}(ap:0≤ a):IntegrableOn F (Ioc a b):=integrable_finset_sum _ (fun j _=> fi j ap)
  let val:=fun z:(AxisStamp×ℚ)×List GapInfo=>(k:ℝ)⁻¹*(∫x:ℝ in Ioc (z.1.1.left:ℝ) (z.1.1.right:ℝ),F x)
  let G:=fun z:(AxisStamp×ℚ)×List GapInfo=> sEnv (looseGapEntries k z.1.1 z.1.2 z.2) L
  have cp(z:(AxisStamp×ℚ)×List GapInfo)(me:z∈zs):val z≤ G z:=by
   have up:0≤(z.1.1.left:ℝ):=by exact_mod_cast (check z me).1.le
   dsimp only [val,F];rw [integral_finset_sum _ (fun j _=> fi j up),Finset.mul_sum]
   have c:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=> looseGapCell k r lo hi roots (φ j) (θ j) (ang j) z.1.1 z.1.2 _ (check z me).1 (check z me).2.1 (check z me).2.2.1 (check z me).2.2.2.1 (check z me).2.2.2.2.1 ((check z me).2.2.2.2.2.2 j) lp)
   apply c.trans;apply le_of_eq
   dsimp only [G,sEnv,looseGapEntries];simp only [List.map_map]
   exact nth_evaluate ⟨0,0,0⟩ (fun e:GapInfo=> evalEntry (looseEntry ((z.1.1.right-z.1.1.left)/((k:ℚ)*z.1.2)) z.1.1.left (extremalQ z.1.1.lower z.1.1.upper e.cap)) L) k z.2 (check z me).2.2.2.2.2.1
  have ch:=(price_chain _ _ u v zs jn F (k:ℝ)⁻¹ val G (fiF UR) (fun z me=>⟨le_rfl,cp z me⟩)).2
  have sub:Ioc A B⊆Ioc (u:ℝ) (v:ℝ):=fun x hx=>⟨a0.trans_lt hx.1,hx.2.trans b0⟩
  let a:=fun j:Fin k=> massMode r (θ j) (Ioc A B) (L:ℂ)
  have b:=Finset.sum_le_sum (s:=(Finset.univ:Finset (Fin k))) (fun j _=> mode_norm_budget r (θ j) L _ UR sub)
  have ub:|modeBlock r θ L A B|≤∫x:ℝ in Ioc (u:ℝ) (v:ℝ),F x:=by
    dsimp only [F];rw [integral_finset_sum _ (fun j _=> fi j UR)]
    exact (Complex.abs_re_le_norm _).trans ((norm_sum_le _ a).trans b)
  change _≤ sEnv (zs.flatMap (fun z=> looseGapEntries k z.1.1 z.1.2 z.2)) L
  rw [evalEntry_flat];exact (mul_le_mul_of_nonneg_left ub (by positivity)).trans ch
theorem looseWingCell(k:ℕ)(hk:0<k)(lo hi:Fin k→ℚ)(roots:∀i,gammaRoot k i∈Set.Icc (lo i:ℝ) (hi i:ℝ))
 (d:ℚ)(dp:0<d)(sd:d^2 ≤ piQL*(2*(k:ℚ)))(s:WindStamp)(φ q U:ℚ){L:ℝ}(lp:1 ≤ L)(up:0 ≤ s.left)(uv:s.left ≤ s.right)
 (pp:0 ≤ φ)(ok:windOK lo hi (2*(k:ℚ)) s)(ac:sineValid (s.thetaLo-φ*piQU) (s.thetaHi-φ*piQL) q U):
 ‖∫y:ℝ in Ioc (s.left:ℝ) (s.right:ℝ),wingIntegrand k L ((φ:ℝ)*π) y‖/((k:ℝ)*π) ≤
 evalEntry (looseEntry ((s.right-s.left)/((k:ℚ)*d)) (2*(k:ℚ)) (extremalQ s.lower s.upper U)) L:=by
 have kp:0<(k:ℝ):=Nat.cast_pos.mpr hk
 haveI:NeZero k:=⟨hk.ne'⟩
 have z1:=mul_pos kp Real.pi_pos
 have dr:=thinWingDen k d dp sd
 have dpos:0<(d:ℝ):=by exact_mod_cast dp
 let p:=extremalQ s.lower s.upper U
 have ppb:(if 0 ≤ U then s.upper else s.lower)*U=p:=by dsimp [p,extremalQ];by_cases h:0 ≤ U <;> simp [h,lt_of_not_ge,not_lt.mpr]
 have b:=wing_slab_integral (k:=k) hk (L:=L) (zero_le_one.trans lp) (by exact_mod_cast uv:(s.left:ℝ) ≤ (s.right:ℝ))
   (α:=(φ:ℝ)*π) (B:=(p:ℝ)) (fun x hx=>by
     have bnd:=phase_project (gammaRoot k) lo hi (2*(k:ℚ)) s (z:=wingZ k x) roots ok
       (by simp [wingZ]) (by simpa [wingZ] using (show 0<x from ((by exact_mod_cast up:0 ≤ (s.left:ℝ))).trans_lt hx.1))
       (by simpa [wingZ] using And.intro hx.1.le hx.2) φ q U pp ac
     rwa [ppb] at bnd)
 let w:ℚ:=(s.right-s.left)/((k:ℚ)*d)
 have w0:0 ≤ w:=div_nonneg (sub_nonneg.mpr uv) (mul_nonneg (Nat.cast_nonneg _) dp.le)
 have e:=looseEntry_ok w0 (2*(k:ℚ)) p lp
 have ex:=Real.exp_pos ((p:ℝ)*L-2*(k:ℝ))
 have dx:0 ≤ (s.right:ℝ)-(s.left:ℝ):=sub_nonneg.mpr (by exact_mod_cast uv)
 have rat:((w:ℚ):ℝ)=((s.right:ℝ)-(s.left:ℝ))/(k:ℝ)*(1/(d:ℝ)):=by dsimp [w];push_cast;ring
 apply (div_le_div_of_nonneg_right b z1.le).trans;apply le_trans _ e
 rw [rat];push_cast
 have kron:(Real.sqrt (π/(2*(k:ℝ)))/π) ≤ 1/(d:ℝ):=(gaussian_scale kp).trans_le (one_div_le_one_div_of_le dpos dr)
 have v:=mul_le_mul_of_nonneg_left kron (mul_nonneg (div_nonneg dx kp.le) ex.le)
 convert v using 1 <;>try rw [mul_comm L (p:ℝ)]
 all_goals ring
theorem looseWingTail(k:ℕ)(hk:7 ≤ k)(d:ℚ)(dpos:0<d)(sd:d^2 ≤ piQL*(2*(k:ℚ))){α L:ℝ}{si co:ℚ}(lp:1 ≤ L)(s0:0< si)(s1:(si:ℝ) ≤ Real.sin α)(c1:|Real.cos α| ≤ (co:ℝ)):
 ‖∫y:ℝ in Ioi (8*(k:ℝ)),wingIntegrand k L α y‖/((k:ℝ)*π) ≤
 evalEntry (looseEntry (1/((k:ℚ)*d*si)) (2*(k:ℚ)) ((k:ℚ)*(1321/1000*co-8*si))) L:=by
 have kp:0<(k:ℝ):=Nat.cast_pos.mpr (by omega)
 have sp:0<(si:ℝ):=by exact_mod_cast s0
 have sa:=sp.trans_le s1
 have lz:=zero_lt_one.trans_le lp
 have dr:=thinWingDen k d dpos sd
 have dp:0<(d:ℝ):=by exact_mod_cast dpos
 let w:ℚ:=1/((k:ℚ)*d*si)
 let B:ℚ:=(k:ℚ)*(1321/1000*co-8*si)
 have w0:0 ≤ w:=one_div_nonneg.mpr (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) dpos.le) s0.le)
 have out:=looseEntry_ok w0 (2*(k:ℚ)) B lp
 have sinB:(si:ℝ) ≤ L*Real.sin α:=s1.trans (le_mul_of_one_le_left sa.le lp)
 have sl:=one_div_le_one_div_of_le sp sinB
 have ex:(1321/1000*(k:ℝ)*|Real.cos α|-8*(k:ℝ)*Real.sin α) ≤ (B:ℝ):=by
   have z1:=mul_le_mul_of_nonneg_left c1 (show 0 ≤ 1321/1000*(k:ℝ) by positivity)
   have z2:=mul_le_mul_of_nonneg_left s1 (show 0 ≤ 8*(k:ℝ) by positivity)
   dsimp only [B];push_cast;nlinarith only [z1,z2]
 have ew:=Real.exp_le_exp.mpr (sub_le_sub_right (mul_le_mul_of_nonneg_left ex lz.le) (2*(k:ℝ)))
 have df:Real.sqrt (π/(2*(k:ℝ)))/π ≤ 1/(d:ℝ):=(gaussian_scale kp).trans_le (one_div_le_one_div_of_le dp dr)
 have coef:=mul_le_mul df sl (one_div_nonneg.mpr (mul_nonneg lz.le sa.le)) (one_div_nonneg.mpr dp.le)
 have b:=wing_tail_integral (k:=k) hk (L:=L) (α:=α) lz sa (show 0 ≤ 8*(k:ℝ) by positivity)
 apply (div_le_div_of_nonneg_right b (by positivity:0 ≤ (k:ℝ)*π)).trans
 apply le_trans _ out
 have v:=mul_le_mul ew coef (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) Real.pi_pos.le) (one_div_nonneg.mpr (mul_nonneg lz.le sa.le))) (Real.exp_pos _).le
 dsimp only [w];push_cast
 calc _=Real.exp (L*(1321/1000*(k:ℝ)*|Real.cos α|-8*(k:ℝ)*Real.sin α)-2*(k:ℝ))*(Real.sqrt (π/(2*(k:ℝ)))/π*(1/(L*Real.sin α)))/(k:ℝ):=by ring
      _ ≤ Real.exp (L*(B:ℝ)-2*(k:ℝ))*(1/(d:ℝ)*(1/(si:ℝ)))/(k:ℝ):=div_le_div_of_nonneg_right v kp.le
      _=_:=by rw [mul_comm L (B:ℝ)];ring
end Wick
end
end

section
section
open Real Complex Set Finset MeasureTheory
noncomputable section
namespace Wick
def zeroWindTicket(k j:ℕ)(d:ℚ)(s:WindStamp):ℕ×ℕ:=
 looseEntry ((s.right-s.left)/((k:ℚ)*d)) (2*(k:ℚ)) (extremalQ s.lower s.upper (wingFuse k j s).2)
def zeroArmTickets(k j:ℕ)(ws:List WindStamp)(d:ℚ):slopeTable:=(ws.map (zeroWindTicket k j d))++[zeroTailTicket k j d]
theorem zeroFullArmPrice(k:ℕ)(hk:7 ≤ k)(lo hi:Fin k→ℚ)(roots:∀i,gammaRoot k i∈Set.Icc (lo i:ℝ) (hi i:ℝ))
 (ws:List WindStamp)(d:ℚ)(dp:0<d)(sd:d^2 ≤ piQL*(2*(k:ℚ)))(join:joins WindStamp.left WindStamp.right 0 (8*(k:ℚ)) ws)
 (wok:∀w∈ws,w.left ≤ w.right ∧ windOK lo hi (2*(k:ℚ)) w)(j:ℕ)(sp:0<(tailFuse k j).1)
 {L:ℝ}(Lp:1 ≤ L):‖vWing k L ((qArm k j:ℝ)*π)‖/((k:ℝ)*π) ≤ sEnv (zeroArmTickets k j ws d) L:=by
 let α:ℝ:=(qArm k j:ℝ)*π;let f:=wingIntegrand k L α;let D:ℝ:=(k:ℝ)*π
 let V:=fun s:WindStamp=>evalEntry (zeroWindTicket k j d s) L
 have kp:0<(k:ℝ):=Nat.cast_pos.mpr (by omega)
 have Dp:0<D:=mul_pos kp Real.pi_pos
 have qp:0 ≤ qArm k j:=by unfold qArm;positivity
 obtain ⟨sin,cos⟩:=tailFuse_sound k j _ rfl qp
 have sinp:0<Real.sin α:=((by exact_mod_cast sp:0<((tailFuse k j).1:ℝ))).trans_le sin
 have fi:IntegrableOn f (Ioi 0):=wing_integrable hk (zero_lt_one.trans_le Lp) sinp
 have it:=fi.mono_set (show Set.Ioc 0 (8*(k:ℝ))⊆(Set.Ioi 0:Set ℝ) from fun _ hx=>hx.1)
 have iy:=fi.mono_set (Ioi_subset_Ioi (show 0 ≤ 8*(k:ℝ) by positivity))
 have cell(s:WindStamp)(mem:s∈ws):‖∫y:ℝ in Ioc (s.left:ℝ) (s.right:ℝ),f y‖/D ≤ V s:=by
   obtain ⟨uv,ok⟩:=wok s mem
   exact looseWingCell k (by omega) lo hi roots d dp sd s (qArm k j) (wingFuse k j s).1 (wingFuse k j s).2 Lp ok.1 uv qp ok (wingFuse_ok _ _ _)
 have lower:=panel_chain_ineq _ _ 0 (8*(k:ℚ)) ws join f D Dp V (by simpa using it) cell
 have upper:=looseWingTail k hk d dp sd (α:=α) Lp sp sin cos
 rw [vWing,norm_mul,Complex.norm_I,one_mul]
 change ‖∫x:ℝ in Ioi 0,f x‖/D ≤ _
 rw [←Ioc_union_Ioi_eq_Ioi (show 0 ≤ 8*(k:ℝ) by positivity),setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi it iy]
 apply (div_le_div_of_nonneg_right (norm_add_le _ _) Dp.le).trans;rw [add_div]
 have B:=add_le_add (by simpa using lower :
   ‖∫x:ℝ in Set.Ioc 0 (8*(k:ℝ)),f x‖/D ≤ (ws.map V).sum) upper
 simpa [zeroArmTickets,sEnv,V,evalEntry,f,D,List.map_map,Function.comp_def,zeroTailTicket] using B
end Wick
end
section
noncomputable section
open Real Set Finset OMA.P_mo_507347_R1_H1
namespace Wick
def zeroRawGapTape(z:LowData):slopeTable:=(packetsE z).flatMap (fun z'=>looseGapEntries z.k z'.1.1 z'.1.2 z'.2)
end Wick
end
end
end
end

section
open Real Set Finset OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
def gridWindOK(z:LowData):Bool:=
 z.w.zipIdx.all (fun it=>let i:=it.2;let t:=it.1;let s:=gridWindFrom z.k z.w.length i t
   decide (s.left ≤ s.right ∧ quickWindNorm z.k (fun j=>z.rs.getD j 0) (fun j=>z.rs.getD j 0+1) (cutI z) (gridY z.k z.w.length i) (gridY z.k z.w.length (i+1)) 65536 16384 t.l t.h ∧
   t.tlo*z.k ≤ ∑j,cornerProposal (scaleInt (cutI z) 65536-rHi z j) s.left s.right ∧
   -(∑j,cornerProposal (rLo z j-scaleInt (cutI z) 65536) s.left s.right) ≤ t.thi*z.k))
def gridGeoPrc(z:LowData):Prop:=
 7 ≤ z.k ∧ rootTableOK z.k 65536 (fun i=>z.rs.getD i 0) ∧ cutI z ≤ leftV z ∧
 joinAxis (leftA z+1) (leftB z) z.g=true ∧ joinAxis (leftV z) (leftA z+1) z.c=true ∧ joinAxis (cutI z) (leftV z+1) z.e=true ∧
 geometryAxisOK z (leftA z+1) (leftB z) z.g true=true ∧ geometryAxisOK z (leftV z) (leftA z+1) z.c false=true ∧ geometryAxisOK z (cutI z) (leftV z+1) z.e false=true ∧
 gridWindOK z=true ∧ joins WindStamp.left WindStamp.right 0 (8*(z.k:ℚ)) (gridWRows z) ∧
 0< scaleInt z.wd 16384 ∧ (scaleInt z.wd 16384)^2 ≤ piQL*(2*(z.k:ℚ)) ∧ ∀j:Fin (z.k/2),0<(tailFuse z.k j).1
theorem gridWindSound(z:LowData)(ok:gridWindOK z=true):∀t∈gridWRows z,t.left ≤ t.right ∧ windOK (rLo z) (rHi z) (2*(z.k:ℚ)) t:=by
 intro t ht
 obtain ⟨it,mem,rfl⟩:=List.mem_map.mp ht
 have H:=List.all_eq_true.mp ok it mem
 simp only [decide_eq_true_eq] at H
 obtain ⟨lr,c,lo,hi⟩:=H
 refine ⟨lr,?_⟩
 rw [←cutIval]
 exact quickWindSound z.k _ _ _ _ _ _ _ _ _ _ _ c lo hi
end Wick
end
end

section
namespace Wick
def arcSmallWords(n d:ℤ):ℚ×ℚ:=
 let s:=n*n;let j:=d*d
 let h:=((21*s-35*j)*s+105*j*j)*n*j
 let den:=105*j*j*j*d
 (((h-15*s*s*s*n:ℤ):ℚ)/(den:ℚ),(h:ℚ)/(den:ℚ))
theorem arcSmallWords_eq(n d:ℤ)(dp:d≠0):arcSmallWords n d=arcSmall ((n:ℚ)/d):=by
 have D:(d:ℚ)≠0:=by exact_mod_cast dp
 apply Prod.ext <;> dsimp only [arcSmallWords,arcSmall,qArcLow,qArcUp] <;> push_cast <;> field_simp <;> ring
def arcUnitWords(n d:ℤ):ℚ×ℚ:=if 2*n ≤ d then arcSmallWords n d else
 let v:=arcSmallWords (d-n) (d+n);(piQL/4-v.2,piQU/4-v.1)
theorem arcUnitWords_eq(n d:ℤ)(nn:0≤n)(dp:0<d):arcUnitWords n d=arcUnit ((n:ℚ)/d):=by
 have D:0<(d:ℚ):=by exact_mod_cast dp
 have N:0≤(n:ℚ):=by exact_mod_cast nn
 have hh:((n:ℚ)/d≤1/2) ↔ 2*n≤d:=by
  rw [div_le_iff₀ D];constructor
  · intro h;exact_mod_cast (show 2*(n:ℚ)≤d by linarith)
  · intro h;have H:2*(n:ℚ)≤d:=by exact_mod_cast h
    linarith
 unfold arcUnitWords arcUnit;simp only [hh];split_ifs with h
 · exact arcSmallWords_eq _ _ dp.ne'
 · have T:(1-(n:ℚ)/d)/(1+(n:ℚ)/d)=((d-n:ℤ):ℚ)/((d+n:ℤ):ℚ):=by
    push_cast;field_simp <;> ring
   rw [T,arcSmallWords_eq _ _ (by omega)]
def arcPosWords(n d:ℤ):ℚ×ℚ:=if n≤d then arcUnitWords n d else
 let v:=arcUnitWords d n;(piQL/2-v.2,piQU/2-v.1)
theorem arcPosWords_eq(n d:ℤ)(nn:0≤n)(dp:0<d):arcPosWords n d=arcPos ((n:ℚ)/d):=by
 have D:0<(d:ℚ):=by exact_mod_cast dp
 have h:((n:ℚ)/d≤1) ↔ n≤d:=by rw [div_le_one D];exact_mod_cast Iff.rfl
 unfold arcPosWords arcPos;simp only [h];split_ifs with h
 · exact arcUnitWords_eq _ _ nn dp
 · rw [inv_div,arcUnitWords_eq _ _ dp.le (by omega)]
def arcWords(n d:ℤ):ℚ×ℚ:=if n<0 then (-(arcPosWords (-n) d).2,-(arcPosWords (-n) d).1) else arcPosWords n d
theorem arcWords_eq(n d:ℤ)(dp:0<d):arcWords n d=arcRat ((n:ℚ)/d):=by
 have D:0<(d:ℚ):=by exact_mod_cast dp
 have h:((n:ℚ)/d<0) ↔ n<0:=by rw [div_lt_iff₀ D,zero_mul];exact_mod_cast Iff.rfl
 unfold arcWords arcRat;simp only [h];split_ifs with h
 · rw [arcPosWords_eq _ _ (by omega) dp,Int.cast_neg,neg_div]
 · exact arcPosWords_eq _ _ (by omega) dp
def integerCorner(d a b:ℤ):ℚ:=if 0≤d then qFloorScale 262144 (arcWords d b).1 else if 0<a then qFloorScale 262144 (arcWords d a).1 else -piQU/2
theorem integerCorner_eq(d a b:ℤ)(ap:0≤a)(bp:0<b):integerCorner d a b=cornerProposal (scaleInt d 65536) (scaleInt a 65536) (scaleInt b 65536):=by
 have sp(t:ℤ):0< scaleInt t 65536 ↔ 0<t:=by simp [scaleInt]
 have sn(t:ℤ):0≤ scaleInt t 65536 ↔ 0≤t:=by
  unfold scaleInt;push_cast;rw [le_div_iff₀ (by norm_num:0<(65536:ℚ)),zero_mul];exact_mod_cast Iff.rfl
 have sg(t:ℤ):scaleInt t 65536<0 ↔ t<0:=by
  unfold scaleInt;push_cast;rw [div_lt_iff₀ (by norm_num:0<(65536:ℚ)),zero_mul];exact_mod_cast Iff.rfl
 have sz(t:ℤ):scaleInt t 65536=0 ↔ t=0:=by simp [scaleInt]
 have ratio(x y:ℤ):scaleInt x 65536/scaleInt y 65536=(x:ℚ)/y:=by
  by_cases h:y=0
  · simp [h,scaleInt]
  · have Y:(y:ℚ)≠0:=by exact_mod_cast h
    unfold scaleInt;push_cast;field_simp <;> ring
 unfold integerCorner cornerProposal atanCorner
 simp only [sg,sz,sn,sp]
 by_cases nn:0≤d
 · simp only [nn,if_true,not_lt.mpr nn,false_and,if_false,ratio,arcWords_eq _ _ bp]
 · by_cases ax:0<a
   · simp [nn,ax,ne_of_gt ax,ratio,arcWords_eq _ _ ax]
   · have az:a=0:=by omega
     have dn:d<0:=by omega
     simp [nn,ax,az,dn]
end Wick
end

section
namespace Wick
def aVal(x:AWord):ℚ:=(x.n:ℚ)/x.d
theorem aMinus_ok(x y:AWord)(a:x.d≠0)(b:y.d≠0):aVal (aMinus x y)=aVal x-aVal y:=by
 have X:(x.d:ℚ)≠0:=by exact_mod_cast a
 have Y:(y.d:ℚ)≠0:=by exact_mod_cast b
 unfold aVal aMinus;push_cast;field_simp <;> ring
theorem aNeg_ok(x:AWord):aVal (aNeg x)= -aVal x:=by unfold aNeg aVal;push_cast;exact neg_div _ _
def wordsOk(x:AWord×AWord)(y:ℚ×ℚ):Prop:=0<x.1.d ∧ 0<x.2.d ∧ aVal x.1=y.1 ∧ aVal x.2=y.2
theorem rawSmall_ok(n d:ℤ)(dp:0<d):wordsOk (rawSmallA n d) (arcSmallWords n d):=by
 refine ⟨?_,?_,rfl,rfl⟩ <;> dsimp [rawSmallA] <;> positivity
theorem rawRotate_ok(t:ℤ)(tp:0<t)(v:AWord×AWord)(y:ℚ×ℚ)(h:wordsOk v y):
 wordsOk (rawRotate t v) (3141592/(t:ℚ)-y.2,3141593/(t:ℚ)-y.1):=by
 obtain ⟨p,q,vl,vu⟩:=h
 refine ⟨mul_pos tp q,mul_pos tp p,?_,?_⟩
 · change aVal (aMinus ⟨3141592,t⟩ v.2)=_
   rw [aMinus_ok _ _ tp.ne' q.ne',vu];rfl
 · change aVal (aMinus ⟨3141593,t⟩ v.1)=_
   rw [aMinus_ok _ _ tp.ne' p.ne',vl];rfl
theorem rawUnit_ok(n d:ℤ)(n0:0≤n)(dp:0<d):wordsOk (rawUnitA n d) (arcUnitWords n d):=by
 unfold rawUnitA arcUnitWords;split_ifs with h
 · exact rawSmall_ok _ _ dp
 · have z:=rawRotate_ok 4000000 (by decide) _ _ (rawSmall_ok (d-n) (d+n) (by omega))
   norm_num [piQL,piQU] at z ⊢;exact z
theorem rawPos_ok(n d:ℤ)(nn:0≤n)(dp:0<d):wordsOk (rawPosA n d) (arcPosWords n d):=by
 unfold rawPosA arcPosWords;split_ifs with h
 · exact rawUnit_ok _ _ nn dp
 · have z:=rawRotate_ok 2000000 (by decide) _ _ (rawUnit_ok d n dp.le (by omega))
   norm_num [piQL,piQU] at z ⊢;exact z
theorem rawAL_ok(n d:ℤ)(dp:0<d):0<(rawAL n d).d ∧ aVal (rawAL n d)=(arcWords n d).1:=by
 unfold rawAL arcWords;split_ifs with h
 · obtain ⟨_,b,_,v⟩:=rawPos_ok (-n) d (by omega) dp
   exact ⟨b,(aNeg_ok _).trans (congrArg Neg.neg v)⟩
 · obtain ⟨a,_,v,_⟩:=rawPos_ok n d (by omega) dp;exact ⟨a,v⟩
theorem aDyad_ok(x:AWord):scaleInt (aDyad x) 262144=qFloorScale 262144 (aVal x):=by
 unfold scaleInt aDyad qFloorScale;rw [ifloor_sound]
 congr 2;unfold aVal;push_cast;ring
theorem rawCorner_exact(l a b:ℤ)(ap:0≤a)(bp:0<b):scaleInt (rawCornerTicks l a b) 4096000000=integerCorner l a b:=by
 have res(x:AWord):scaleInt (15625*aDyad x) 4096000000=qFloorScale 262144 (aVal x):=by
   rw [←aDyad_ok];unfold scaleInt;push_cast;ring
 unfold rawCornerTicks integerCorner;split_ifs with h g
 · rw [res,(rawAL_ok l b bp).2]
 · rw [res,(rawAL_ok l a g).2]
 · norm_num [scaleInt,piQU]
end Wick
end

section
open Real Set Finset
noncomputable section
namespace Wick
def wordWindOK(z:LowData):Bool:=
 z.w.zipIdx.all (fun it=>let i:=it.2;let t:=it.1;let s:=gridWindFrom z.k z.w.length i t
   decide (s.left ≤ s.right ∧ quickWindNorm z.k (fun j=>z.rs.getD j 0) (fun j=>z.rs.getD j 0+1) (cutI z) (gridY z.k z.w.length i) (gridY z.k z.w.length (i+1)) 65536 16384 t.l t.h ∧
   0≤gridY z.k z.w.length i ∧ 0<gridY z.k z.w.length (i+1) ∧
   t.tlo*z.k ≤ scaleInt (∑j:Fin z.k,rawCornerTicks (cutI z-(z.rs.getD j 0+1)) (gridY z.k z.w.length i) (gridY z.k z.w.length (i+1))) 4096000000 ∧
   -scaleInt (∑j:Fin z.k,rawCornerTicks (z.rs.getD j 0-cutI z) (gridY z.k z.w.length i) (gridY z.k z.w.length (i+1))) 4096000000 ≤ t.thi*z.k))
def wordGeoPrc(z:LowData):Prop:=
 7 ≤ z.k ∧ rootTableOK z.k 65536 (fun i=>z.rs.getD i 0) ∧ cutI z ≤ leftV z ∧
 joinAxis (leftA z+1) (leftB z) z.g=true ∧ joinAxis (leftV z) (leftA z+1) z.c=true ∧ joinAxis (cutI z) (leftV z+1) z.e=true ∧
 geometryAxisOK z (leftA z+1) (leftB z) z.g true=true ∧ geometryAxisOK z (leftV z) (leftA z+1) z.c false=true ∧ geometryAxisOK z (cutI z) (leftV z+1) z.e false=true ∧
 wordWindOK z=true ∧ joins WindStamp.left WindStamp.right 0 (8*(z.k:ℚ)) (gridWRows z) ∧
 0< scaleInt z.wd 16384 ∧ (scaleInt z.wd 16384)^2 ≤ piQL*(2*(z.k:ℚ)) ∧ ∀j:Fin (z.k/2),0<(tailFuse z.k j).1
theorem wordSumCorners(k:ℕ)(f:Fin k→ℤ)(a b:ℤ)(ap:0≤a)(bp:0<b):
 scaleInt (∑j,rawCornerTicks (f j) a b) 4096000000=∑j,cornerProposal (scaleInt (f j) 65536) (scaleInt a 65536) (scaleInt b 65536):=by
 have q(i:Fin k):scaleInt (rawCornerTicks (f i) a b) 4096000000=cornerProposal (scaleInt (f i) 65536) (scaleInt a 65536) (scaleInt b 65536):=(rawCorner_exact _ _ _ ap bp).trans (integerCorner_eq _ _ _ ap bp)
 simp_rw [←q];simp [scaleInt,Finset.sum_div]
theorem wordToGrid(z:LowData)(ok:wordWindOK z=true):gridWindOK z=true:=by
 apply List.all_eq_true.mpr;intro it mem
 have h:=List.all_eq_true.mp ok it mem
 simp only [decide_eq_true_eq] at h ⊢
 obtain ⟨ord,norm,ap,bp,lo,hi⟩:=h
 refine ⟨ord,norm,?_,?_⟩
 · rw [wordSumCorners _ _ _ _ ap bp] at lo
   simpa only [rHi,intScale_sub,gridWindFrom] using lo
 · rw [wordSumCorners _ _ _ _ ap bp] at hi
   simpa only [rLo,intScale_sub,gridWindFrom] using hi
theorem gridFromWord(z:LowData)(ok:wordGeoPrc z):gridGeoPrc z:=by
 obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n⟩:=ok
 exact ⟨a,b,c,d,e,f,g,h,i,wordToGrid z j,k,l,m,n⟩
end Wick
end
end

section
open Real Finset
namespace Wick
def arrWindPrc(k:ℕ)(rs:Array ℤ)(c a b x y:ℤ):Prop:=
 0≤a ∧ 0≤x ∧ 0≤y ∧
 (4*x)^(2*k) ≤ (rs.toList.map (fun t=>complexWordLo t (t+1) c a)).prod ∧
 (rs.toList.map (fun t=>complexWordHi t (t+1) c b)).prod ≤ (4*y)^(2*k)
instance (k:ℕ)(rs:Array ℤ)(c a b x y:ℤ):Decidable (arrWindPrc k rs c a b x y):=by unfold arrWindPrc;infer_instance
theorem arrayWindSound(k:ℕ)(rs:Array ℤ)(sz:rs.size=k)(c a b x y:ℤ)(ok:arrWindPrc k rs c a b x y):
 quickWindNorm k (fun j=>rs.getD j 0) (fun j=>rs.getD j 0+1) c a b 65536 16384 x y:=by
 rcases ok with ⟨ap,x0,y0,l,h⟩
 rw [arrayProduct k rs sz] at l h
 have fac(t:ℤ):(t*65536)^(2*k)=(4*t)^(2*k)*(16384:ℤ)^(2*k):=by rw [←mul_pow];congr 1;ring
 exact ⟨by norm_num,by norm_num,ap,x0,y0,
   (fac x).trans_le (mul_le_mul_of_nonneg_right l (by positivity)),(mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (fac y).symm⟩
def arrWindOK(z:LowData):Bool:=
 let rs:=z.rs.toList
 z.w.zipIdx.all (fun it=>let i:=it.2;let t:=it.1;let s:=gridWindFrom z.k z.w.length i t
   let u:=gridY z.k z.w.length i;let v:=gridY z.k z.w.length (i+1);let c:=cutI z
   decide (s.left≤ s.right ∧ arrWindPrc z.k z.rs c u v t.l t.h ∧ 0≤u ∧ 0<v ∧
     t.tlo*z.k ≤ scaleInt ((rs.map (fun r=>rawCornerTicks (c-(r+1)) u v)).sum) 4096000000 ∧
     -scaleInt ((rs.map (fun r=>rawCornerTicks (r-c) u v)).sum) 4096000000 ≤ t.thi*z.k))
theorem arrWindTo(z:LowData)(sz:z.rs.size=z.k)(ok:arrWindOK z=true):wordWindOK z=true:=by
 apply List.all_eq_true.mpr;intro it mem
 have h:=List.all_eq_true.mp ok it mem
 simp only [decide_eq_true_eq] at h ⊢
 obtain ⟨ord,norm,ap,bp,l,r⟩:=h
 rw [arraySum z.k z.rs sz] at l r
 exact ⟨ord,arrayWindSound _ _ sz _ _ _ _ _ norm,ap,bp,l,r⟩
end Wick
end

section
namespace Wick
theorem capCenter_eq(l h d:ℤ)(dp:0<d):capCenter l h d=trigZ (scaleInt l d) (scaleInt h d):=by
 unfold capCenter trigZ;rw [ifloor_sound];congr 3
 unfold scaleInt;push_cast;ring
theorem scaledGap(l h d z:ℤ)(dp:0<d):
 scaleInt (capErrNum l h d z) (512*d*10000)=max ((z:ℚ)/512-scaleInt l d) (scaleInt h d-z/512)+1/10000:=by
 have D:0<(d:ℚ):=by exact_mod_cast dp
 have V:0<512*(d:ℚ):=by positivity
 have A:(z:ℚ)/512-scaleInt l d=((z*d-512*l:ℤ):ℚ)/(512*d):=by unfold scaleInt;push_cast;field_simp <;> ring
 have B:scaleInt h d-z/512=((512*h-z*d:ℤ):ℚ)/(512*d):=by unfold scaleInt;push_cast;field_simp <;> ring
 have gd(x y:ℚ):max (x/(512*d)) (y/(512*d))=max x y/(512*d):=by
   rcases le_total x y with h|h
   · rw [max_eq_right h,max_eq_right (div_le_div_of_nonneg_right h V.le)]
   · rw [max_eq_left h,max_eq_left (div_le_div_of_nonneg_right h V.le)]
 rw [A,B,gd]
 unfold scaleInt capErrNum;push_cast
 field_simp <;> ring
theorem integerSUC_eq(l h d:ℤ)(dp:0<d):
 scaleInt (integerSUC l h d) 262144=proposedSU (scaleInt l d) (scaleInt h d):=by
 let z:=capCenter l h d
 let ds:=512*d*10000
 have D:(ds:ℚ)≠0:=by dsimp [ds];push_cast;positivity
 have T:(tSinD:ℚ)≠0:=by norm_num [tSinD]
 have ex:trigErr (scaleInt l d) (scaleInt h d)=scaleInt (capErrNum l h d z) ds:=by
   rw [scaledGap l h d z dp]
   unfold trigErr trigCenter;rw [←capCenter_eq _ _ _ dp]
 have add:fastSin z+scaleInt (capErrNum l h d z) ds=
    ((tSinN z*ds+tSinD*capErrNum l h d z:ℤ):ℚ)/((tSinD*ds:ℤ):ℚ):=by
   unfold fastSin scaleInt;push_cast;field_simp <;> ring
 unfold proposedSU
 rw [←capCenter_eq _ _ _ dp,ex]
 let n:=tSinN z*ds+tSinD*capErrNum l h d z
 let den:=tSinD*ds
 change scaleInt (min 262144 (iceil (262144*n) den)) 262144=min 1 (dUpper (fastSin z+scaleInt (capErrNum l h d z) ds))
 rw [add]
 change scaleInt (min 262144 (iceil (262144*n) den)) 262144=min 1 (dUpper ((n:ℚ)/den))
 have ceilEasy(x y:ℤ):iceil (262144*x) y=⌈262144*((x:ℚ)/y)⌉:=by
   rw [iceil_sound];congr 1;push_cast;ring
 rw [ceilEasy];unfold scaleInt dUpper;push_cast
 have mi(x y:ℚ):min x y /262144=min (x/262144) (y/262144):=by
   rcases le_total x y with h|h
   · rw [min_eq_left h,min_eq_left (div_le_div_of_nonneg_right h (by norm_num:0≤(262144:ℚ)))]
   · rw [min_eq_right h,min_eq_right (div_le_div_of_nonneg_right h (by norm_num:0≤(262144:ℚ)))]
 rw [mi]
 norm_num
end Wick
end

section
namespace Wick
theorem ratSUC_eq(l h:ℚ):scaleInt (ratSUC l h) 262144=proposedSU l h:=by
 have L:0<(l.den:ℤ):=by exact_mod_cast l.den_pos
 have H:0<(h.den:ℤ):=by exact_mod_cast h.den_pos
 unfold ratSUC;rw [integerSUC_eq _ _ _ (mul_pos L H)]
 have rep(x:ℚ):(x.num:ℚ)/x.den=x:=by exact Rat.num_div_den _
 have a:scaleInt (l.num*(h.den:ℤ)) ((l.den:ℤ)*h.den)=l:=by
   conv_rhs=>rw [←rep l]
   unfold scaleInt;push_cast
   have x:(l.den:ℚ)≠0:=by exact_mod_cast l.den_nz
   have y:(h.den:ℚ)≠0:=by exact_mod_cast h.den_nz
   field_simp <;> ring
 have b:scaleInt (h.num*(l.den:ℤ)) ((l.den:ℤ)*h.den)=h:=by
   conv_rhs=>rw [←rep h]
   unfold scaleInt;push_cast
   have x:(l.den:ℚ)≠0:=by exact_mod_cast l.den_nz
   have y:(h.den:ℚ)≠0:=by exact_mod_cast h.den_nz
   field_simp <;> ring
 rw [a,b]
theorem wordTicket(k j:ℕ)(s:WindStamp)(d:ℚ):(wordSlope k j s,wordMass k d s)=zeroWindTicket k j d s:=by
 unfold wordSlope windAngleWord;rw [ratSUC_eq];rfl
theorem env_twice(a:ℕ×ℕ)(L:ℝ):evalEntry (twiceRow a) L=2*evalEntry a L:=by
 unfold evalEntry twiceRow fixedVal;push_cast;ring
theorem envMap {B:Type*}(xs:List B)(f:B→ℕ×ℕ)(L:ℝ):sEnv (xs.map f) L=(xs.map (fun i=>evalEntry (f i) L)).sum:=by simp [sEnv,evalEntry,List.map_map,Function.comp_def]
theorem envFlat {B:Type*}(xs:List B)(f:B→slopeTable)(L:ℝ):sEnv (xs.flatMap f) L=(xs.map (fun i=> sEnv (f i) L)).sum:=by
 induction xs with
 | nil=> simp [sEnv]
 | cons a t ih=> simp only [List.flatMap_cons,List.map_cons,List.sum_cons];rw [show ∀ x y:slopeTable,sEnv (x++y) L=sEnv x L+sEnv y L from fun x y=>by simp [sEnv],ih]
theorem sumTwoList {A:Type*}(xs:List A)(f:A→ℝ):
 (xs.map (fun a=>2*f a)).sum=2*(xs.map f).sum:=by
 induction xs with
 | nil=> simp
 | cons a t ih=> simp only [List.map_cons,List.sum_cons,ih];ring
end Wick
end

section
namespace Wick
theorem integerCUC_eq(l h d:ℤ)(dp:0<d):
 scaleInt (integerCUC l h d) 262144=proposedCU (scaleInt l d) (scaleInt h d):=by
 let z:=capCenter l h d
 let ds:=512*d*10000
 have D:(ds:ℚ)≠0:=by dsimp [ds];push_cast;positivity
 have T:(tCosD:ℚ)≠0:=by norm_num [tCosD]
 have ex:trigErr (scaleInt l d) (scaleInt h d)=scaleInt (capErrNum l h d z) ds:=by
   rw [scaledGap l h d z dp]
   unfold trigErr trigCenter;rw [←capCenter_eq _ _ _ dp]
 have add:fastCos z+scaleInt (capErrNum l h d z) ds=
    ((tCosN z*ds+tCosD*capErrNum l h d z:ℤ):ℚ)/((tCosD*ds:ℤ):ℚ):=by
   unfold fastCos scaleInt;push_cast;field_simp <;> ring
 unfold proposedCU
 rw [←capCenter_eq _ _ _ dp,ex]
 let n:=tCosN z*ds+tCosD*capErrNum l h d z
 let den:=tCosD*ds
 change scaleInt (min 262144 (iceil (262144*n) den)) 262144=min 1 (dUpper (fastCos z+scaleInt (capErrNum l h d z) ds))
 rw [add]
 change scaleInt (min 262144 (iceil (262144*n) den)) 262144=min 1 (dUpper ((n:ℚ)/den))
 have ceilEasy(x y:ℤ):iceil (262144*x) y=⌈262144*((x:ℚ)/y)⌉:=by
   rw [iceil_sound];congr 1;push_cast;ring
 rw [ceilEasy];unfold scaleInt dUpper;push_cast
 have mi(x y:ℚ):min x y /262144=min (x/262144) (y/262144):=by
   rcases le_total x y with h|h
   · rw [min_eq_left h,min_eq_left (div_le_div_of_nonneg_right h (by norm_num:0≤(262144:ℚ)))]
   · rw [min_eq_right h,min_eq_right (div_le_div_of_nonneg_right h (by norm_num:0≤(262144:ℚ)))]
 rw [mi]
 norm_num
theorem ratCUC_eq(l h:ℚ):scaleInt (ratCUC l h) 262144=proposedCU l h:=by
 have L:0<(l.den:ℤ):=by exact_mod_cast l.den_pos
 have H:0<(h.den:ℤ):=by exact_mod_cast h.den_pos
 unfold ratCUC;rw [integerCUC_eq _ _ _ (mul_pos L H)]
 have rep(x:ℚ):(x.num:ℚ)/x.den=x:=by exact Rat.num_div_den _
 have a:scaleInt (l.num*(h.den:ℤ)) ((l.den:ℤ)*h.den)=l:=by
   conv_rhs=>rw [←rep l]
   unfold scaleInt;push_cast
   have x:(l.den:ℚ)≠0:=by exact_mod_cast l.den_nz
   have y:(h.den:ℚ)≠0:=by exact_mod_cast h.den_nz
   field_simp <;> ring
 have b:scaleInt (h.num*(l.den:ℤ)) ((l.den:ℤ)*h.den)=h:=by
   conv_rhs=>rw [←rep h]
   unfold scaleInt;push_cast
   have x:(l.den:ℚ)≠0:=by exact_mod_cast l.den_nz
   have y:(h.den:ℚ)≠0:=by exact_mod_cast h.den_nz
   field_simp <;> ring
 rw [a,b]
theorem intGapCap_eq(k m n:ℕ)(φ:ℚ):intGapCap k m n φ=(gFuse k m n φ).cap:=by unfold intGapCap gFuse;apply ratCUC_eq
theorem fastGapSide_eq(z:LowData)(t:AxisStamp×ℚ):fastGapSide z t=looseGapEntries z.k t.1 t.2 (ePacket z t).2:=by
 simp only [fastGapSide,looseGapEntries,ePacket,List.map_map,Function.comp_def,looseEntry,intGapCap_eq]
theorem fastRawGap_eq(z:LowData):fastRawGap z=zeroRawGapTape z:=by
 unfold fastRawGap zeroRawGapTape packetsE;rw [List.flatMap_map]
 apply congrArg (fun f=>List.flatMap f (eRows z));funext p;exact fastGapSide_eq z p
end Wick
end

section
open Real Finset Set
noncomputable section
namespace Wick
theorem monotoneEval(n m w:ℕ)(h:n≤ m){L:ℝ}(lp:0≤L):evalEntry (n,w) L≤evalEntry (m,w) L:=by
 unfold evalEntry
 apply mul_le_mul_of_nonneg_left _ (by unfold fixedVal;positivity)
 apply Real.exp_le_exp.mpr;apply mul_le_mul_of_nonneg_right _ lp
 exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
theorem tupleListMono {A:Type*}(xs:List A)(f g:A→ℝ)(hh:∀x∈xs,f x≤g x):(xs.map f).sum≤(xs.map g).sum:=by
 induction xs with
 | nil=> simp
 | cons a t ih=> simpa only [List.map_cons,List.sum_cons] using add_le_add (hh a (by simp)) (ih (fun x h=>hh x (by simp [h])))
theorem oneGapSidePrice(z:LowData)(p:AxisStamp×ℚ)(sp:0≤p.1.lower)(hp:0≤p.1.upper){L:ℝ}(lp:0≤L):
 sEnv (fastGapSide z p) L≤evalEntry (oneGapTicket z p) L:=by
 let mass:=priceNeg ((p.1.right-p.1.left)/((z.k:ℚ)*p.2)) p.1.left
 let idx:=fun j=>upperSlope (max 0 (extremalQ p.1.lower p.1.upper (intGapCap z.k (lowerCount (rLo z) p.1.right) (upperCount (rHi z) p.1.left) (qFold z.k j))))
 let n:=upperSlope p.1.upper
 have bound (j:ℕ):idx j≤n:=by
  let a:=intGapCap z.k (lowerCount (rLo z) p.1.right) (upperCount (rHi z) p.1.left) (qFold z.k j)
  have a1:a≤1:=by dsimp only [a];rw [intGapCap_eq];exact min_le_left _ _
  have v:extremalQ p.1.lower p.1.upper a≤p.1.upper:=by
   unfold extremalQ;split_ifs with neg
   · exact (mul_nonpos_of_nonneg_of_nonpos sp neg.le).trans hp
   · exact (mul_le_mul_of_nonneg_left a1 hp).trans_eq (mul_one _)
  change Int.toNat ⌈4*max 0 (extremalQ p.1.lower p.1.upper a)⌉≤Int.toNat ⌈4*p.1.upper⌉
  exact Int.toNat_le_toNat (Int.ceil_le_ceil (mul_le_mul_of_nonneg_left (max_le hp v) (by norm_num)))
 change sEnv ((List.range z.k).map fun j=>(idx j,mass)) L≤_
 rw [envMap]
 have le:=tupleListMono (List.range z.k) (fun j=>evalEntry (idx j,mass) L) (fun _=>evalEntry (n,mass) L) (fun j _=> monotoneEval _ _ _ (bound j) lp)
 apply le.trans_eq
 simp only [List.map_const',List.length_range,List.sum_replicate,nsmul_eq_mul]
 dsimp only [evalEntry,oneGapTicket,mass,n,fixedVal];push_cast;ring
theorem oneGapDominates(z:LowData)(ok:geometryAxisOK z (cutI z) (leftV z+1) z.e false=true){L:ℝ}(lp:0≤L):
 sEnv (zeroRawGapTape z) L≤ sEnv (oneRawGap z) L:=by
 rw [←fastRawGap_eq];unfold fastRawGap oneRawGap;rw [envFlat,envMap]
 apply tupleListMono
 intro p hp
 have v:=(axisRows_sound z _ _ _ _ ok p hp).2.2.2.2
 exact oneGapSidePrice z p v.1 v.2.1 lp
end Wick
end
end

section
open Complex Real Set Finset Filter Topology Polynomial MeasureTheory
noncomputable section
namespace Wick
theorem lowRadauTraces(k:ℕ)(hk:10≤ k):
  0≤ vAvg (fun i:Fin k=> radauC0 (radauT k i)) ∧ 0≤ vAvg (fun i:Fin k=> radauC1 (radauT k i)) ∧ 0≤ vAvg (fun i:Fin k=> radauC2 (radauT k i)) ∧ 0≤ vAvg (fun i:Fin k=> radauC3 (radauT k i)):=by
  let K:ℝ:=k
  have kb:10≤ K:=by dsimp only [K];exact_mod_cast hk
  have kp:0< K:=by linarith only [kb]
  have kt:0≤ K-10:=by linarith only [kb]
  have e1:=rPow_recur k 0
  have e2:=rPow_recur k 1
  have e3:=rPow_recur k 2
  have e4:=rPow_recur k 3
  have e5:=rPow_recur k 4
  have e6:=rPow_recur k 5
  have e7:=rPow_recur k 6
  have e8:=rPow_recur k 7
  have eq0:rPow k 0=K:=by simp [K,rPow]
  norm_num [Finset.sum_range_succ,eq0] at e1 e2 e3 e4 e5 e6 e7 e8
  have eq1:rPow k 1=K^2-K/2:=by rw [e1];ring
  have eq2:rPow k 2=2*K^3-5*K^2/2+3*K/4:=by rw [e2];simp only [eq0,eq1];ring
  have eq3:rPow k 3=5*K^4-11*K^3+8*K^2-15*K/8:=by rw [e3];simp only [eq0,eq1,eq2];ring
  have eq4:rPow k 4=14*K^5-93*K^4/2+117*K^3/2-65*K^2/2+105*K/16:=by rw [e4];simp only [eq0,eq1,eq2,eq3];ring
  have eq5:rPow k 5=42*K^6-193*K^5+725*K^4/2-1375*K^3/4+2589*K^2/16-945*K/32:=by rw [e5];simp only [eq0,eq1,eq2,eq3,eq4];ring
  have eq6:rPow k 6=132*K^7-793*K^6+4089*K^5/2-11475*K^4/4+9125*K^3/4-30669*K^2/32+10395*K/64:=by rw [e6];simp only [eq0,eq1,eq2,eq3,eq4,eq5];ring
  have eq7:rPow k 7=429*K^8-3238*K^7+10850*K^6-83055*K^5/4+48517*K^4/2-136619*K^3/8+52779*K^2/8-135135*K/128:=by rw [e7];simp only [eq0,eq1,eq2,eq3,eq4,eq5,eq6];ring
  have eq8:rPow k 8=1430*K^9-26333*K^8/2+55177*K^7-136570*K^6+1731817*K^5/8-1780945*K^4/8+2290809*K^3/16-414585*K^2/8+2027025*K/256:=by rw [e8];simp only [eq0,eq1,eq2,eq3,eq4,eq5,eq6,eq7];ring
  have m0:K^3*vAvg (fun i:Fin k=> radauC0 (radauT k i))=5*(K-10)^2/2+185*(K-10)/4+425/2:=by
    have unit(j:Fin k):K^3*((k:ℝ)⁻¹*radauC0 (radauT k j))=((-5)*K^0)*((gammaRoot k j)^2)+((20)*K^1)*((gammaRoot k j)^1)+((-10)*K^2)*((gammaRoot k j)^0):=by
      dsimp only [radauC0,radauT,radauX,K];field_simp [(Nat.cast_pos.mpr (show 0< k by omega):0<(k:ℝ)).ne'] <;> ring
    unfold vAvg;rw [Finset.mul_sum];simp_rw [unit]
    simp only [Finset.sum_add_distrib,←Finset.mul_sum]
    change ((-5)*K^0)*(rPow k 2)+((20)*K^1)*(rPow k 1)+((-10)*K^2)*(rPow k 0)=_
    simp only [eq0,eq1,eq2];ring
  have pos0:0≤ vAvg (fun i:Fin k=> radauC0 (radauT k i)):=by
    by_contra! neg
    have w:=mul_neg_of_pos_of_neg (pow_pos kp 3) neg
    have pp:0≤5*(K-10)^2/2+185*(K-10)/4+425/2:=by positivity
    linarith only [m0,pp,w]
  have m1:K^5*vAvg (fun i:Fin k=> radauC1 (radauT k i))=25*(K-10)^4/2+525*(K-10)^3+16325*(K-10)^2/2+892525*(K-10)/16+1132625/8:=by
    have unit(j:Fin k):K^5*((k:ℝ)⁻¹*radauC1 (radauT k j))=((5)*K^0)*((gammaRoot k j)^4)+((-40)*K^1)*((gammaRoot k j)^3)+((70)*K^2)*((gammaRoot k j)^2)+((40)*K^3)*((gammaRoot k j)^1)+((-50)*K^4)*((gammaRoot k j)^0):=by
      dsimp only [radauC1,radauT,radauX,K];field_simp [(Nat.cast_pos.mpr (show 0< k by omega):0<(k:ℝ)).ne'] <;> ring
    unfold vAvg;rw [Finset.mul_sum];simp_rw [unit]
    simp only [Finset.sum_add_distrib,←Finset.mul_sum]
    change ((5)*K^0)*(rPow k 4)+((-40)*K^1)*(rPow k 3)+((70)*K^2)*(rPow k 2)+((40)*K^3)*(rPow k 1)+((-50)*K^4)*(rPow k 0)=_
    simp only [eq0,eq1,eq2,eq3,eq4];ring
  have pos1:0≤ vAvg (fun i:Fin k=> radauC1 (radauT k i)):=by
    by_contra! neg
    have w:=mul_neg_of_pos_of_neg (pow_pos kp 5) neg
    have pp:0≤25*(K-10)^4/2+525*(K-10)^3+16325*(K-10)^2/2+892525*(K-10)/16+1132625/8:=by positivity
    linarith only [m1,pp,w]
  have m2:K^7*vAvg (fun i:Fin k=> radauC2 (radauT k i))=35*(K-10)^6/2+4085*(K-10)^5/4+103625*(K-10)^4/4+2893295*(K-10)^3/8+92692045*(K-10)^2/32+799721825*(K-10)/64+720584625/32:=by
    have unit(j:Fin k):K^7*((k:ℝ)⁻¹*radauC2 (radauT k j))=((-5)*K^0)*((gammaRoot k j)^6)+((60)*K^1)*((gammaRoot k j)^5)+((-250)*K^2)*((gammaRoot k j)^4)+((400)*K^3)*((gammaRoot k j)^3)+((-175)*K^4)*((gammaRoot k j)^2)+((60)*K^5)*((gammaRoot k j)^1)+((-70)*K^6)*((gammaRoot k j)^0):=by
      dsimp only [radauC2,radauT,radauX,K];field_simp [(Nat.cast_pos.mpr (show 0< k by omega):0<(k:ℝ)).ne'] <;> ring
    unfold vAvg;rw [Finset.mul_sum];simp_rw [unit]
    simp only [Finset.sum_add_distrib,←Finset.mul_sum]
    change ((-5)*K^0)*(rPow k 6)+((60)*K^1)*(rPow k 5)+((-250)*K^2)*(rPow k 4)+((400)*K^3)*(rPow k 3)+((-175)*K^4)*(rPow k 2)+((60)*K^5)*(rPow k 1)+((-70)*K^6)*(rPow k 0)=_
    simp only [eq0,eq1,eq2,eq3,eq4,eq5,eq6];ring
  have pos2:0≤ vAvg (fun i:Fin k=> radauC2 (radauT k i)):=by
    by_contra! neg
    have w:=mul_neg_of_pos_of_neg (pow_pos kp 7) neg
    have pp:0≤35*(K-10)^6/2+4085*(K-10)^5/4+103625*(K-10)^4/4+2893295*(K-10)^3/8+92692045*(K-10)^2/32+799721825*(K-10)/64+720584625/32:=by positivity
    linarith only [m2,pp,w]
  have m3:K^9*vAvg (fun i:Fin k=> radauC3 (radauT k i))=5*(K-10)^8+620*(K-10)^7+22575*(K-10)^6+6247705*(K-10)^5/16+58789145*(K-10)^4/16+616391135*(K-10)^3/32+858635525*(K-10)^2/16+18656059125*(K-10)/256+6968815625/128:=by
    have unit(j:Fin k):K^9*((k:ℝ)⁻¹*radauC3 (radauT k j))=((5)*K^0)*((gammaRoot k j)^8)+((-80)*K^1)*((gammaRoot k j)^7)+((510)*K^2)*((gammaRoot k j)^6)+((-1640)*K^3)*((gammaRoot k j)^5)+((2775)*K^4)*((gammaRoot k j)^4)+((-2360)*K^5)*((gammaRoot k j)^3)+((910)*K^6)*((gammaRoot k j)^2)+((-120)*K^7)*((gammaRoot k j)^1)+((-20)*K^8)*((gammaRoot k j)^0):=by
      dsimp only [radauC3,radauT,radauX,K];field_simp [(Nat.cast_pos.mpr (show 0< k by omega):0<(k:ℝ)).ne'] <;> ring
    unfold vAvg;rw [Finset.mul_sum];simp_rw [unit]
    simp only [Finset.sum_add_distrib,←Finset.mul_sum]
    change ((5)*K^0)*(rPow k 8)+((-80)*K^1)*(rPow k 7)+((510)*K^2)*(rPow k 6)+((-1640)*K^3)*(rPow k 5)+((2775)*K^4)*(rPow k 4)+((-2360)*K^5)*(rPow k 3)+((910)*K^6)*(rPow k 2)+((-120)*K^7)*(rPow k 1)+((-20)*K^8)*(rPow k 0)=_
    simp only [eq0,eq1,eq2,eq3,eq4,eq5,eq6,eq7,eq8];ring
  have pos3:0≤ vAvg (fun i:Fin k=> radauC3 (radauT k i)):=by
    by_contra! neg
    have w:=mul_neg_of_pos_of_neg (pow_pos kp 9) neg
    have pp:0≤5*(K-10)^8+620*(K-10)^7+22575*(K-10)^6+6247705*(K-10)^5/16+58789145*(K-10)^4/16+616391135*(K-10)^3/32+858635525*(K-10)^2/16+18656059125*(K-10)/256+6968815625/128:=by positivity
    linarith only [m3,pp,w]
  exact ⟨pos0,pos1,pos2,pos3⟩
end Wick
end
end

section
open Complex Real Set Finset Filter Topology Polynomial MeasureTheory
noncomputable section
namespace Wick
theorem lowRadauResolvent(k:ℕ)(hk:10≤ k){q:ℝ}(qp:0< q):
  radD1 q≤5*(radD q)*vAvg (fun i:Fin k=>(q+radauT k i)⁻¹):=by
  letI:NeZero k:=⟨by omega⟩
  let t:=radauT k
  have loc(i:Fin k):radD1 q+q^3*radauC0 (t i)+q^2*radauC1 (t i)+q*radauC2 (t i)+radauC3 (t i)≤
     (5*radD q)*(q+t i)⁻¹:=by
    have st:=radau_support k (by omega) i
    have tp:0< q+t i:=add_pos_of_pos_of_nonneg qp st.1
    rw [←div_eq_mul_inv];apply (le_div_iff₀ tp).mpr
    have exactId:(5*radD q)-
        (radD1 q+q^3*radauC0 (t i)+q^2*radauC1 (t i)+q*radauC2 (t i)+radauC3 (t i))*(q+t i)=
        5*((t i)^2-3*t i+1)^2*(4-t i):=by dsimp only [radD1,radD,radA,radauC0,radauC1,radauC2,radauC3];ring
    have non:=mul_nonneg (mul_nonneg (by norm_num:0≤(5:ℝ)) (sq_nonneg ((t i)^2-3*t i+1))) (sub_nonneg.mpr st.2)
    linarith only [exactId,non]
  have h:=vAvg_mono loc
  simp only [rad_avg_add,rad_avg_mul,vAvg_const] at h
  obtain ⟨h0,h1,h2,h3⟩:=lowRadauTraces k hk
  change 0≤ vAvg (fun i=> radauC3 (t i)) at h3
  linarith only [h,mul_nonneg (pow_nonneg qp.le 3) h0,mul_nonneg (sq_nonneg q) h1,mul_nonneg qp.le h2,h3]
theorem lowRadauLog(k:ℕ)(hk:10≤ k){q:ℝ}(qp:0< q):
  5*vAvg (fun i:Fin k=> Real.log (q+radauT k i))≤2*Real.log (radA q)+Real.log (q+4):=by
  letI:NeZero k:=⟨by omega⟩
  let t:=radauT k
  let F:=fun z:ℝ=>5*vAvg (fun i=> Real.log (z+t i))-2*Real.log (radA z)-Real.log (z+4)
  let D:=fun z:ℝ=>5*vAvg (fun i=>(z+t i)⁻¹)-2*(2*z+3)/radA z-1/(z+4)
  have ap(z:ℝ)(zp:0< z):0< radA z:=by dsimp [radA];positivity
  have der(z:ℝ)(zp:0< z):HasDerivAt F (D z) z:=by
    have dt(i:Fin k):HasDerivAt (fun u:ℝ=> Real.log (u+t i)) ((z+t i)⁻¹) z:=by
      apply (((hasDerivAt_id z).add_const (t i)).log (ne_of_gt (add_pos_of_pos_of_nonneg zp (sq_nonneg _)))).congr_deriv;dsimp;ring
    have av:HasDerivAt (fun u:ℝ=> vAvg (fun i=> Real.log (u+t i))) (vAvg (fun i=>(z+t i)⁻¹)) z:=
      HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>(dt i).const_mul (k:ℝ)⁻¹)
    have da:HasDerivAt radA (2*z+3) z:=by apply ((((hasDerivAt_pow 2 z).add ((hasDerivAt_id z).const_mul (3:ℝ))).add_const 1)).congr_deriv;ring
    apply (((av.const_mul 5).sub ((da.log (ap z zp).ne').const_mul 2)).sub (((hasDerivAt_id z).add_const 4).log (by positivity))).congr_deriv
    dsimp only [D,id_eq];ring
  have pos(z:ℝ)(zp:0< z):0≤ D z:=by
    have r:=lowRadauResolvent k hk zp
    let A:=radA z
    have az:0< A:=ap z zp
    have pd:0< A^2*(z+4):=by positivity
    have eq:(A^2*(z+4))*D z=5*radD z*vAvg (fun i:Fin k=>(z+radauT k i)⁻¹)-radD1 z:=by
      dsimp only [D,radD,radD1,t];change A^2*(z+4)*(_-2*(2*z+3)/A-1/(z+4))=_;field_simp [az.ne',show z+4≠0 by positivity];ring
    by_contra! bad;linarith only [r,eq,mul_neg_of_pos_of_neg pd bad]
  have inc {z:ℝ}(qz:q≤ z):F q≤ F z:=by
    have zz(x:ℝ)(hx:x∈Icc q z):0< x:=qp.trans_le hx.1
    exact (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc q z) (fun x hx=>(der x (zz x hx)).continuousAt.continuousWithinAt)
      (fun x hx=>(der x (zz x (interior_subset hx))).hasDerivWithinAt) (fun x hx=> pos x (zz x (interior_subset hx))))
      (left_mem_Icc.mpr qz) (right_mem_Icc.mpr qz) qz
  have ceil(z:ℝ)(zp:0< z):F z≤15/(z+1):=by
    have h:=vAvg_mono (fun i:Fin k=> Real.log_le_log (add_pos_of_pos_of_nonneg zp (sq_nonneg (radauX k i))) (show z+radauX k i^2≤z+4 by have s:= (radau_support k (by omega) i).2;dsimp only [radauT] at s;linarith only [s]))
    rw [vAvg_const] at h
    have p:=Real.log_le_log (show 0<(z+1)^2 by positivity) (show (z+1)^2≤ radA z by dsimp [radA];nlinarith only [zp])
    rw [Real.log_pow] at p;norm_num at p
    have l:=Real.log_le_sub_one_of_pos (show 0<(z+4)/(z+1) by positivity)
    rw [Real.log_div (by positivity) (by positivity),show (z+4)/(z+1)-1=3/(z+1) by field_simp [show z+1≠0 by positivity];ring] at l
    change vAvg (fun i=>Real.log (z+t i))≤Real.log (z+4) at h
    calc F z≤4*(Real.log (z+4)-Real.log (z+1)):=by dsimp only [F];linarith only [p,h]
         _≤4*(3/(z+1)):=mul_le_mul_of_nonneg_left l (by norm_num)
         _≤15/(z+1):=by rw [←mul_div_assoc];exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have main:F q≤0:=by
    by_contra! positive
    let M:=max q (16/F q)
    have qM:q≤ M:=le_max_left _ _
    have ub:16/F q≤ M:=le_max_right _ _
    have p:=inc qM
    have c:=ceil M (qp.trans_le qM)
    have iv:=mul_le_mul_of_nonneg_right ub positive.le
    rw [div_mul_cancel₀ _ positive.ne'] at iv
    have k0:0< M+1:=by linarith only [qM,qp]
    have z:=(le_div_iff₀ k0).mp (p.trans c)
    nlinarith only [z,iv,positive]
  dsimp only [F] at main;linarith only [main]
theorem lowRadauScaled(k:ℕ)(hk:10≤ k){y C:ℝ}(yp:0< y)(cp:0≤ C)
    (cost:5*(1+1/(2*(k:ℝ)))^10≤ C^10):
 |(windB (fun i:Fin k=> gammaRoot k i/(k:ℝ)) ((2:ℂ)+(y:ℂ)*I)).re|≤ C:=by
  letI:NeZero k:=⟨by omega⟩
  let K:ℝ:=k
  let c:=1+1/(2*K)
  let r:=fun i:Fin k=> gammaRoot k i/K
  let z:ℂ:=2+(y:ℂ)*I
  let q:=y^2
  let W:=windB r z
  let T:=vAvg (fun i=> Real.arctan (radauX k i/y))
  have k0:0< k:=by omega
  have kp:0< K:=Nat.cast_pos.mpr k0
  have cc:1≤ c:=by dsimp only [c];linarith only [one_div_pos.mpr (show 0<2*K by positivity)]
  have c0:0< c:=zero_lt_one.trans_le cc
  have qp:0< q:=sq_pos_of_pos yp
  have zp:0< z.im:=by simpa [z] using yp
  have sup(i:Fin k):|radauX k i|≤2*c:=by
    have ct:= (radau_support k k0 i).2
    have b:|radauX k i|≤2:=(sq_le_sq₀ (abs_nonneg _) (by norm_num:0≤(2:ℝ))).mp (by rw [sq_abs];change (radauX k i)^2≤4 at ct;linarith only [ct])
    linarith only [b,cc]
  have ag:=precise_angle_bound (radauX k) yp c0 sup (by rw [radau_mean k k0];change |c|≤ c;rw [abs_of_pos c0])
  change |Real.sin T|^2*(q+c^2)≤ c^2 at ag
  have av:|Real.sin T|^2*(q+1)≤ c^2:=by
    have p:=pow_le_pow_left₀ zero_le_one cc 2
    linarith only [ag,mul_le_mul_of_nonneg_left p (sq_nonneg |Real.sin T|)]
  have exactN:‖W‖^2=Real.exp (vAvg (fun i=> Real.log (q+radauT k i))):=by
    have w:=wind_eq_sq_log r zp
    rw [show z.re=2 by simp [z],show z.im=y by simp [z]] at w
    apply w.trans;congr 1;apply congrArg vAvg;funext i
    dsimp only [radauT,radauX,r,K,q];rw [add_comm]
  have pot:=lowRadauLog k hk qp
  have norm:‖W‖^10≤ radD q:=by
    rw [show ‖W‖^10=(‖W‖^2)^5 by ring,exactN,←Real.exp_nat_mul]
    have v:=Real.exp_le_exp.mpr pot
    rw [Real.exp_add,show 2*Real.log (radA q)=(2:ℕ)*Real.log (radA q) by norm_num,Real.exp_nat_mul,
      Real.exp_log (show 0< radA q by dsimp [radA];positivity),Real.exp_log (by positivity)] at v
    simpa only [Nat.cast_ofNat,radD] using v
  have dcap:radD q≤5*(q+1)^5:=by
    dsimp [radD,radA];nlinarith only [pow_nonneg qp.le 5,pow_nonneg qp.le 4,pow_nonneg qp.le 3,sq_nonneg q,qp]
  have nn:=norm.trans dcap
  have q1:0<(q+1)^5:=by positivity
  have high:=pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (by positivity : 0≤ q+1)) av 5
  rw [mul_pow,←pow_mul,←pow_mul] at high
  norm_num only [Nat.reduceMul] at high
  have prod:(‖W‖* |Real.sin T|)^10≤5*c^10:=by
    rw [mul_pow]
    have a:=mul_le_mul_of_nonneg_right nn (pow_nonneg (abs_nonneg (Real.sin T)) 10)
    linarith only [a,high]
  have vec:‖W‖* |Real.sin T|≤ C:=
    (pow_le_pow_iff_left₀ (mul_nonneg (norm_nonneg _) (abs_nonneg _)) cp (by decide:10≠0)).mp (prod.trans cost)
  have arg(i:Fin k):(z-(r i:ℂ)).arg=π/2-Real.arctan (radauX k i/y):=by
    have a:=arg_cot (z:=z-(r i:ℂ)) (by simpa using zp)
    simp [radauX,r,K,z] at a ⊢;linarith only [a]
  have avg:vAvg (fun i:Fin k=>(z-(r i:ℂ)).arg)=π/2-T:=by
    simp_rw [arg];dsimp only [T];unfold vAvg;simp_rw [mul_sub];rw [Finset.sum_sub_distrib]
    congr 1;rw [←Finset.sum_mul,vWeights,one_mul]
  change |W.re|≤ C
  rw [(wind_arg_form r zp).2,avg,Real.cos_pi_div_two_sub,abs_mul,abs_of_nonneg (norm_nonneg _)]
  exact vec
theorem lowRadauVertical(k:ℕ)(hk:10≤ k){y B:ℝ}(cp:0≤B)(cost:5*(1+1/(2*(k:ℝ)))^10≤B^10)(yp:0< y):
 |(windB (gammaRoot k) ((2*(k:ℝ):ℝ)+(y:ℂ)*Complex.I)).re|≤B*(k:ℝ) ∧
 y≤(windB (gammaRoot k) ((2*(k:ℝ):ℝ)+(y:ℂ)*Complex.I)).im:=by
  letI:NeZero k:=⟨by omega⟩
  let K:ℝ:=k
  have kp:0<K:=Nat.cast_pos.mpr (by omega)
  let r:=fun i:Fin k=> gammaRoot k i/K
  let z:ℂ:=(2:ℂ)+(y/K:ℝ)*Complex.I
  let Z:ℂ:=((2*K:ℝ):ℂ)+(y:ℂ)*Complex.I
  have zi:z.im=y/K:=by simp [z]
  have Zm:Z.im=y:=by simp [Z]
  have eq:Z=(K:ℂ)*z:=by dsimp [Z,z];push_cast;field_simp [Complex.ofReal_ne_zero.mpr kp.ne'] <;> ring
  have rr(i:Fin k):K*r i=gammaRoot k i:=by dsimp only [r];field_simp
  have ws:=windB_scale r (z:=z) (zi ▸ div_pos yp kp) kp
  simp_rw [rr] at ws;rw [←eq] at ws
  have s:=lowRadauScaled k hk (div_pos yp kp) cp cost
  change |(windB (gammaRoot k) Z).re|≤B*K ∧ y≤(windB (gammaRoot k) Z).im
  refine ⟨?_,Zm ▸ wind_im_ge _ (Zm ▸ yp)⟩
  rw [ws,Complex.re_ofReal_mul,abs_mul,abs_of_pos kp,mul_comm B]
  exact mul_le_mul_of_nonneg_left s kp.le
theorem angleRadauWing(k:ℕ)(hk:10≤ k){L α B:ℝ}(bp:0≤B)(cost:5*(1+1/(2*(k:ℝ)))^10≤B^10)(lp:0< L)(sp:0< Real.sin α):
  ‖vWing k L α‖≤ Real.exp (((B* |Real.cos α|)*L-2)*(k:ℝ))*Real.sqrt (π/(2*(k:ℝ)))/(L*Real.sin α):=by
  let r:=gammaRoot k
  let K:ℝ:=k
  have kp:0< K:=Nat.cast_pos.mpr (by omega)
  let C:=Real.exp (((B* |Real.cos α|)*L-2)*K)*Real.sqrt (π/(2*K))
  let a:=L*Real.sin α
  have ap:0< a:=mul_pos lp sp
  let d:=fun y:ℝ=> Real.exp ((-a)*y)
  have it:IntegrableOn d (Set.Ioi 0):=integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ap) 0
  have vl:(∫ t:ℝ in Set.Ioi 0,d t)=1/a:=by have v:=integral_exp_mul_Ioi (neg_lt_zero.mpr ap) 0;simpa [d,one_div] using v
  have dom(y:ℝ)(yp:y∈Set.Ioi 0):‖integrand r ((L:ℂ)*cis α) (wingZ k y)‖≤ C*d y:=by
    let V:=windB r (wingZ k y)
    have h:=lowRadauVertical k hk bp cost yp
    change |V.re|≤B*K ∧ y≤ V.im at h
    have c:Real.cos α*V.re≤(B* |Real.cos α|)*K:=by
      calc _≤ |Real.cos α| * |V.re|:=(le_abs_self _).trans_eq (abs_mul _ _)
           _≤ |Real.cos α| * (B*K):=mul_le_mul_of_nonneg_left h.1 (abs_nonneg _)
           _= _:=by ring
    have re:(((L:ℂ)*cis α)*V).re≤((B* |Real.cos α|)*L)*K-a*y:=by
      rw [mul_assoc,Complex.re_ofReal_mul,Complex.mul_re,cis_re,show (cis α).im=Real.sin α by simp [cis,Complex.exp_im]]
      have s:=mul_le_mul_of_nonneg_left h.2 sp.le
      dsimp only [a];nlinarith only [mul_le_mul_of_nonneg_left c lp.le,mul_le_mul_of_nonneg_left s lp.le]
    have rho:=rho_bound (by positivity:0<2*K) (wingZ k y) (by simp [wingZ,K])
    rw [integrand,norm_mul,Complex.norm_exp]
    apply le_trans (mul_le_mul (Real.exp_le_exp.mpr re) rho (norm_nonneg _) (Real.exp_pos _).le)
    apply le_of_eq;dsimp [C,d,wingZ,K];simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero];rw [←mul_assoc,←Real.exp_add,mul_right_comm (Real.exp _) (Real.sqrt _) (Real.exp _),←Real.exp_add];congr 2;ring
  rw [vWing,norm_mul,Complex.norm_I,one_mul]
  apply (norm_integral_le_of_norm_le (it.const_mul C) (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy;exact dom y hy)).trans
  change (∫ t:ℝ in Set.Ioi 0,C*d t)≤_
  rw [integral_const_mul,vl];dsimp only [C,a,K];ring_nf;exact le_rfl
end Wick
end
end

section
open Real Set Finset
noncomputable section
namespace Wick
theorem angleCoefCost(k:ℕ)(kp:0<k):0≤(angleCoef k:ℝ) ∧ 5*(1+1/(2*(k:ℝ)))^10≤(angleCoef k:ℝ)^10:=by
 have h:0<(k:ℝ):=Nat.cast_pos.mpr kp
 have n:0≤(1+1/(2*(k:ℝ)))^10:=by positivity
 unfold angleCoef;push_cast;constructor
 · positivity
 · rw [mul_pow];exact mul_le_mul_of_nonneg_right (by norm_num : (5:ℝ)≤(47/40:ℝ)^10) n
theorem harmonicArmPrice(k:ℕ)(hk:10≤k)(j:ℕ)(d:ℚ)(dp:0<d)(sd:d^2≤piQL*(2*(k:ℚ)))
 (sp:0<(tailFuse k j).1){L:ℝ}(lp:1≤L):
 ‖vWing k L ((qArm k j:ℝ)*π)‖/((k:ℝ)*π)≤evalEntry (harmonicTicket k j d) L:=by
 let α:ℝ:=(qArm k j:ℝ)*π
 let si:ℚ:=(tailFuse k j).1;let co:ℚ:=(tailFuse k j).2
 have kp:0<(k:ℝ):=Nat.cast_pos.mpr (by omega)
 have qp:0≤qArm k j:=by unfold qArm;positivity
 obtain ⟨sin,cos⟩:=tailFuse_sound k j _ rfl qp
 have si0:0<(si:ℝ):=by exact_mod_cast sp
 have sa:0<Real.sin α:=si0.trans_le sin
 have lz:=zero_lt_one.trans_le lp
 obtain ⟨B0,bc⟩:=angleCoefCost k (by omega)
 have w:=angleRadauWing k hk B0 bc lz sa (α:=α)
 have dw:(Real.sqrt (π/(2*(k:ℝ)))/π)≤1/(d:ℝ):=(gaussian_scale kp).trans_le
   (one_div_le_one_div_of_le (by exact_mod_cast dp) (thinWingDen k d dp sd))
 have sinL:(si:ℝ)≤L*Real.sin α:=sin.trans (le_mul_of_one_le_left sa.le lp)
 have sc:=one_div_le_one_div_of_le si0 sinL
 let S:ℚ:=angleCoef k*(k:ℚ)*co
 have ew:Real.exp (((angleCoef k:ℝ)* |Real.cos α| * L-2)*(k:ℝ))≤Real.exp ((S:ℝ)*L-2*(k:ℝ)):=by
   apply Real.exp_le_exp.mpr
   have c:=mul_le_mul_of_nonneg_left cos (mul_nonneg (mul_nonneg B0 lz.le) kp.le)
   dsimp only [S];push_cast;nlinarith only [c]
 let wRat:ℚ:=1/((k:ℚ)*d*si)
 have w0:0≤wRat:=one_div_nonneg.mpr (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) dp.le) sp.le)
 have fee:=looseEntry_ok w0 (2*(k:ℚ)) S lp
 apply (div_le_div_of_nonneg_right w (mul_nonneg kp.le Real.pi_pos.le)).trans
 apply le_trans _ fee
 change Real.exp _*Real.sqrt (π/(2*(k:ℝ)))/(L*Real.sin α)/((k:ℝ)*π) ≤ (wRat:ℝ)*Real.exp ((S:ℝ)*L-↑(2*(k:ℚ)))
 have coeff:=mul_le_mul dw sc (one_div_nonneg.mpr (mul_nonneg lz.le sa.le)) (one_div_nonneg.mpr (show (0:ℝ)≤d by exact_mod_cast dp.le))
 have z:=mul_le_mul ew coeff (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) Real.pi_pos.le) (one_div_nonneg.mpr (mul_nonneg lz.le sa.le))) (Real.exp_pos _).le
 calc _ = (Real.exp (((angleCoef k:ℝ)* |Real.cos α| *L-2)*(k:ℝ))*(Real.sqrt (π/(2*(k:ℝ)))/π*(1/(L*Real.sin α))))/(k:ℝ):=by ring
      _ ≤ (Real.exp ((S:ℝ)*L-2*(k:ℝ))*(1/(d:ℝ)*(1/(si:ℝ))))/(k:ℝ):=div_le_div_of_nonneg_right z kp.le
      _ = _:=by dsimp only [wRat];push_cast;ring
theorem harmonicWingsPrice(k:ℕ)(hk:10≤k)(d:ℚ)(dp:0<d)(sd:d^2≤piQL*(2*(k:ℚ)))(sp:∀j<k/2,0<(tailFuse k j).1)
 {L h:ℝ}(lp:1≤L)(hc:h≤2*(k:ℝ)):-(sEnv (harmonicWings k d) L+Real.exp (-h))≤(k:ℝ)⁻¹*wingTotal k L:=by
 haveI:NeZero k:=⟨by omega⟩
 have out:=mixed_wing_from_half (k:=k) (L:=L) (zero_le_one.trans lp) hc (fun j=>evalEntry (harmonicTicket k j d) L) (fun j hj=>harmonicArmPrice k hk j d dp sd (sp j hj) lp)
 have two(j:ℕ):sEnv [harmonicTicket k j d,harmonicTicket k j d] L=2*evalEntry (harmonicTicket k j d) L:=by
   change _+(_+0)=2*_;rw [add_zero,two_mul];rfl
 simpa only [harmonicWings,range_sEnv,two,←Finset.mul_sum] using out
end Wick
end
end

section
open Real Set Finset
noncomputable section
namespace Wick
theorem mixedArmPrice(k T:ℕ)(hk:10≤k)(lo hi:Fin k→ℚ)(roots:∀i,gammaRoot k i∈Icc (lo i:ℝ) (hi i:ℝ))
 (ws:List WindStamp)(d:ℚ)(dp:0<d)(sd:d^2≤piQL*(2*(k:ℚ)))(join:joins WindStamp.left WindStamp.right 0 (8*(k:ℚ)) ws)
 (wok:∀w∈ws,w.left≤w.right ∧ windOK lo hi (2*(k:ℚ)) w)(j:ℕ)(sp:0<(tailFuse k j).1)
 {L:ℝ}(lp:1≤L):‖vWing k L ((qArm k j:ℝ)*π)‖/((k:ℝ)*π)≤ sEnv (mixedArmTape k T j ws d) L:=by
 unfold mixedArmTape
 split
 · simpa only [wordTicket,zeroArmTickets] using zeroFullArmPrice k (by omega) lo hi roots ws d dp sd join wok j sp lp
 · simpa only [sEnv,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,evalEntry] using harmonicArmPrice k hk j d dp sd sp lp
theorem mixedWingPrice(k T:ℕ)(hk:10≤k)(lo hi:Fin k→ℚ)(roots:∀i,gammaRoot k i∈Icc (lo i:ℝ) (hi i:ℝ))
 (ws:List WindStamp)(d:ℚ)(dp:0<d)(sd:d^2≤piQL*(2*(k:ℚ)))(join:joins WindStamp.left WindStamp.right 0 (8*(k:ℚ)) ws)
 (wok:∀w∈ws,w.left≤w.right ∧ windOK lo hi (2*(k:ℚ)) w)(sp:∀j<k/2,0<(tailFuse k j).1)
 {L h:ℝ}(lp:1≤L)(hc:h≤2*(k:ℝ)):-(sEnv (mixedWingTape k T ws d) L+Real.exp (-h))≤(k:ℝ)⁻¹*wingTotal k L:=by
 letI:NeZero k:=⟨by omega⟩
 have h:=mixed_wing_from_half (k:=k) (L:=L) (zero_le_one.trans lp) hc (fun j=> sEnv (mixedArmTape k T j ws d) L) (fun j hj=> mixedArmPrice k T hk lo hi roots ws d dp sd join wok j (sp j hj) lp)
 have twice(xs:slopeTable):sEnv (xs.map twiceRow) L=2*sEnv xs L:=by
  rw [envMap];simp_rw [env_twice];rw [sumTwoList];rfl
 simpa only [mixedWingTape,range_sEnv,twice,←Finset.mul_sum] using h
end Wick
end
end

section
open Real Set Finset OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
end Wick
end
end

section
open Real Set Finset OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem flatMixedCostMajor(T:ℕ)(z:LowData)(pe:geometryAxisOK z (cutI z) (leftV z+1) z.e false=true)(L:ℝ)(lp:0≤L):sEnv (mixedRawLoss T z) L ≤ sEnv (flatMixedLoss T z) L:=by
 have app(x y:slopeTable):sEnv (x++y) L=sEnv x L+sEnv y L:=by simp [sEnv]
 simp only [mixedRawLoss,flatMixedLoss,allLossNodes,app,fastRawGap_eq]
 have e:=oneGapDominates z pe lp
 linarith only [e]
end Wick
end
end

section
open Real Set Finset OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
def harmonicGeoPrc(z:LowData):Prop:=
 10 ≤ z.k ∧ rootTableOK z.k 65536 (fun i=>z.rs.getD i 0) ∧ cutI z ≤ leftV z ∧
 joinAxis (leftA z+1) (leftB z) z.g=true ∧ joinAxis (leftV z) (leftA z+1) z.c=true ∧ joinAxis (cutI z) (leftV z+1) z.e=true ∧
 geometryAxisOK z (leftA z+1) (leftB z) z.g true=true ∧ geometryAxisOK z (leftV z) (leftA z+1) z.c false=true ∧ geometryAxisOK z (cutI z) (leftV z+1) z.e false=true ∧
 0< scaleInt z.wd 16384 ∧ (scaleInt z.wd 16384)^2 ≤ piQL*(2*(z.k:ℚ)) ∧ ∀j:Fin (z.k/2),0<(tailFuse z.k j).1
def harmonicRawLoss(z:LowData):slopeTable:=allLossNodes z.k (rawCommonTape z) (zeroRawGapTape z) (harmonicWings z.k (scaleInt z.wd 16384))
end Wick
end
end

section
open Real Set Finset OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem flatHarmonicCostMajor(z:LowData)(pe:geometryAxisOK z (cutI z) (leftV z+1) z.e false=true)(L:ℝ)(lp:0≤L):sEnv (harmonicRawLoss z) L ≤ sEnv (flatHarmonicLoss z) L:=by
 have app(x y:slopeTable):sEnv (x++y) L=sEnv x L+sEnv y L:=by simp [sEnv]
 simp only [harmonicRawLoss,flatHarmonicLoss,allLossNodes,app]
 have e:=oneGapDominates z pe lp
 linarith only [e]
end Wick
end
end

section
namespace Wick
end Wick
end

section
open Finset Set
namespace Wick
def restHarmonicGeo(z:LowData):Prop:=
 10 ≤ z.k ∧ z.rs.size=z.k ∧ cutI z ≤ leftV z ∧
 joinAxis (leftA z+1) (leftB z) z.g=true ∧ joinAxis (leftV z) (leftA z+1) z.c=true ∧ joinAxis (cutI z) (leftV z+1) z.e=true ∧
 arrAxisOK z (leftA z+1) (leftB z) z.g true=true ∧ arrAxisOK z (leftV z) (leftA z+1) z.c false=true ∧ arrAxisOK z (cutI z) (leftV z+1) z.e false=true ∧
 0< scaleInt z.wd 16384 ∧ (scaleInt z.wd 16384)^2 ≤ piQL*(2*(z.k:ℚ)) ∧ ∀j:Fin (z.k/2),0<(tailFuse z.k j).1
theorem restHarmonicGeoSound(z:LowData)(rt:rootTableOK z.k 65536 (fun i=>z.rs.getD i 0))(h:restHarmonicGeo z):harmonicGeoPrc z:=by
 obtain ⟨k,sz,cut,jg,jc,je,pg,pc,pe,dp,sd,sp⟩:=h
 exact ⟨k,rt,cut,jg,jc,je,arrAxisTo _ sz _ _ _ _ pg,arrAxisTo _ sz _ _ _ _ pc,arrAxisTo _ sz _ _ _ _ pe,dp,sd,sp⟩
end Wick
end

section
namespace Wick
def restMixedGeo(z:LowData):Prop:=
 7 ≤ z.k ∧ z.rs.size=z.k ∧ cutI z ≤ leftV z ∧
 joinAxis (leftA z+1) (leftB z) z.g=true ∧ joinAxis (leftV z) (leftA z+1) z.c=true ∧ joinAxis (cutI z) (leftV z+1) z.e=true ∧
 arrAxisOK z (leftA z+1) (leftB z) z.g true=true ∧ arrAxisOK z (leftV z) (leftA z+1) z.c false=true ∧ arrAxisOK z (cutI z) (leftV z+1) z.e false=true ∧
 arrWindOK z=true ∧ joins WindStamp.left WindStamp.right 0 (8*(z.k:ℚ)) (gridWRows z) ∧
 0< scaleInt z.wd 16384 ∧ (scaleInt z.wd 16384)^2 ≤ piQL*(2*(z.k:ℚ)) ∧ ∀j:Fin (z.k/2),0<(tailFuse z.k j).1
theorem restMixedGeoSound(z:LowData)(rt:rootTableOK z.k 65536 (fun i=>z.rs.getD i 0))(h:restMixedGeo z):wordGeoPrc z:=by
 obtain ⟨k,sz,cut,jg,jc,je,pg,pc,pe,pw,jw,dp,sd,sp⟩:=h
 exact ⟨k,rt,cut,jg,jc,je,arrAxisTo _ sz _ _ _ _ pg,arrAxisTo _ sz _ _ _ _ pc,arrAxisTo _ sz _ _ _ _ pe,arrWindTo _ sz pw,jw,dp,sd,sp⟩
end Wick
end

section
namespace Wick
end Wick
end

section
namespace Wick
theorem eDigitsBracket(k x i q:ℕ)(lower:q^k≤x)(upper:x<(q+2^i)^k):
 let z:=autoDigits k x i q
 z^k≤x ∧ x<(z+1)^k:=by
 induction i generalizing q with
 | zero=> simpa only [autoDigits,pow_zero] using And.intro lower upper
 | succ i ih=>
   by_cases h:(q+2^i)^k≤x
   · have up:x<((q+2^i)+2^i)^k:=by
       simpa only [pow_succ,Nat.mul_two,Nat.add_assoc] using upper
     simpa only [autoDigits,if_pos h] using ih (q+2^i) h up
   · simpa only [autoDigits,if_neg h] using ih q lower (lt_of_not_ge h)
theorem eDigitsFloor(k x:ℕ)(kp:0<k):
 let z:=autoDigits k x (x.log2/k+1) 0
 z^k≤x ∧ x<(z+1)^k:=by
 apply eDigitsBracket
 · simp [Nat.zero_pow kp]
 · simp only [zero_add,←pow_mul]
   by_cases n:x=0
   · subst x;positivity
   apply (Nat.log_lt_iff_lt_pow (by decide :1<2) n).1
   rw [←Nat.log2_eq_log_two,Nat.mul_comm]
   exact Nat.lt_mul_div_succ _ kp
theorem checkedRoot_ok(k x:ℕ)(kp:0<k):
 (checkedRoot k x)^k≤x ∧ x<(checkedRoot k x+1)^k:=by
 let q:=rootHint k x
 have go:=eDigitsFloor k x kp
 by_cases h:q^k≤x
 · by_cases ht:x<(q+1)^k
   · simpa only [checkedRoot,← show q=rootHint k x from rfl,if_pos h,if_pos ht] using And.intro h ht
   · simpa only [checkedRoot,← show q=rootHint k x from rfl,if_pos h,if_neg ht] using go
 · have z:q≠0:=by
     intro z
     exact h (by simp [z,Nat.zero_pow kp])
   by_cases hm:(q-1)^k≤x
   · have qs:q-1+1=q:=by omega
     simpa only [checkedRoot,← show q=rootHint k x from rfl,if_neg h,if_pos hm,qs] using And.intro hm (lt_of_not_ge h)
   · simpa only [checkedRoot,← show q=rootHint k x from rfl,if_neg h,if_neg hm] using go
theorem eDigitScaledNat(a d k:ℕ)(dp:0<d)(kp:0<k):
 let x:=a/d^k; let q:=checkedRoot k x
 (q*d)^k≤a ∧ a≤((if (q*d)^k<a then q+1 else q)*d)^k:=by
 let x:=a/d^k
 let q:=checkedRoot k x
 change (q*d)^k≤a ∧ a≤((if (q*d)^k<a then q+1 else q)*d)^k
 have h:q^k≤x ∧ x<(q+1)^k:=checkedRoot_ok k x kp
 have dpos:0<d^k:=pow_pos dp _
 have hlo:(q*d)^k≤a:=by
   rw [mul_pow];exact (Nat.le_div_iff_mul_le dpos).1 h.1
 have hhi:a<((q+1)*d)^k:=by
   rw [mul_pow];exact (Nat.div_lt_iff_lt_mul dpos).1 h.2
 refine ⟨hlo,?_⟩
 split_ifs with h
 · exact hhi.le
 · exact le_of_not_gt h
end Wick
end

section
namespace Wick
theorem eAutoRootInt(A:ℤ)(d k:ℕ)(ap:0≤A)(dp:0<d)(kp:0<k):
 0≤autoRoot A d k false ∧ 0≤autoRoot A d k true ∧
 (autoRoot A d k false*(d:ℤ))^k≤A ∧ A≤(autoRoot A d k true*(d:ℤ))^k:=by
 let a:=A.toNat;let x:=a/d^k;let q:=checkedRoot k x
 let q':=if (q*d)^k<a then q+1 else q
 have h:(q*d)^k≤a ∧ a≤(q'*d)^k:=eDigitScaledNat a d k dp kp
 have eql:autoRoot A d k false=(q:ℤ):=by simp [autoRoot,q,x,a]
 have equ:autoRoot A d k true=(q':ℤ):=by simp [autoRoot,q',q,x,a]
 rw [eql,equ]
 have aa:(a:ℤ)=A:=Int.toNat_of_nonneg ap
 rw [←aa]
 exact ⟨Int.natCast_nonneg _,Int.natCast_nonneg _,by exact_mod_cast h.1,by exact_mod_cast h.2⟩
theorem eProductNonnegative(as:List ℤ)(f:ℤ→ℤ)(ok:∀t,0≤f t):0≤(as.map f).prod:=by
 induction as with
 | nil=> simp
 | cons a t h=> simp only [List.map_cons,List.prod_cons];exact mul_nonneg (ok a) h
theorem eAutoAxisPowers(k:ℕ)(kp:0<k)(rs:Array ℤ)(a b:ℤ)(ab:a≤b)(n i:ℕ)(np:0<n)(g:Bool):
 let v:=autoAxisWord k rs a b n i g
 arrAxisPrc k rs n (gridI a b n i) (gridI a b n (i+1)) v.l v.h:=by
 let u:=gridI a b n i;let v:=gridI a b n (i+1)
 let L:=(rs.toList.map (fun t=>lowWordBox (t*n) ((t+1)*n) u v)).prod
 let H:=(rs.toList.map (fun t=>highWordBox (t*n) ((t+1)*n) u v)).prod
 have uv:u≤v:=by dsimp only [u,v,gridI];push_cast;linarith
 have lp:0≤L:=eProductNonnegative rs.toList _ (fun t=>by unfold lowWordBox;exact le_max_left ..)
 have hp:0≤H:=eProductNonnegative rs.toList _ (fun t=>by
   have th:t*(n:ℤ)≤(t+1)*(n:ℤ):=by nlinarith only [Int.natCast_nonneg n]
   unfold highWordBox;omega)
 have d:0<4*n:=by omega
 have lo:=eAutoRootInt L (4*n) k lp d kp;have hi:=eAutoRootInt H (4*n) k hp d kp
 change 0<n ∧ 0≤autoRoot L (4*n) k false ∧ 0≤autoRoot H (4*n) k true ∧
   (4*autoRoot L (4*n) k false*(n:ℤ))^k≤L ∧ H≤(4*autoRoot H (4*n) k true*(n:ℤ))^k
 refine ⟨np,lo.1,hi.2.1,?_,?_⟩
 · convert lo.2.2.1 using 1 <;> push_cast <;> ring
 · convert hi.2.2.2 using 1 <;> push_cast <;> ring
theorem eAutoWingPowers(k:ℕ)(kp:0<k)(rs:Array ℤ)(n i:ℕ)(an:0≤gridY k n i):
 let t:=autoWingWord k rs n i
 arrWindPrc k rs (131072*k) (gridY k n i) (gridY k n (i+1)) t.l t.h:=by
 let c:ℤ:=131072*k;let u:=gridY k n i;let v:=gridY k n (i+1)
 let L:=(rs.toList.map (fun r=>complexWordLo r (r+1) c u)).prod
 let H:=(rs.toList.map (fun r=>complexWordHi r (r+1) c v)).prod
 have lp:0≤L:=eProductNonnegative rs.toList _ (fun r=>by unfold complexWordLo;positivity)
 have hp:0≤H:=eProductNonnegative rs.toList _ (fun r=>by unfold complexWordHi;positivity)
 have dp:0<2*k:=by omega
 have lo:=eAutoRootInt L 4 (2*k) lp (by decide) dp
 have hi:=eAutoRootInt H 4 (2*k) hp (by decide) dp
 change 0≤u ∧ 0≤autoRoot L 4 (2*k) false ∧ 0≤autoRoot H 4 (2*k) true ∧
   (4*autoRoot L 4 (2*k) false)^(2*k)≤L ∧ H≤(4*autoRoot H 4 (2*k) true)^(2*k)
 refine ⟨an,lo.1,hi.2.1,?_,?_⟩
 · simpa only [Nat.cast_ofNat,mul_comm] using lo.2.2.1
 · simpa only [Nat.cast_ofNat,mul_comm] using hi.2.2.2
end Wick
end

section
namespace Wick
def eAutoAxisRows(k:ℕ)(rs:Array ℤ)(a b:ℤ)(n:ℕ)(g:Bool):List AxisWord:=
 (List.range n).map (fun i=>autoAxisWord k rs a b n i g)
theorem eAutoAxisShortSound(z:LowData)(kp:0<z.k)(a b:ℤ)(ab:a≤b)(n:ℕ)(g:Bool)
 (ok:eAutoAxisShort z.k z.rs a b n g=true):
 arrAxisOK z a b (eAutoAxisRows z.k z.rs a b n g) g=true:=by
 let xs:=eAutoAxisRows z.k z.rs a b n g
 have length:xs.length=n:=by simp [xs,eAutoAxisRows]
 have nlen:(eAutoAxisRows z.k z.rs a b n g).length=n:=length
 unfold arrAxisOK
 change xs.zipIdx.all _=true
 apply List.all_eq_true.mpr
 rw [List.forall_mem_zipIdx']
 intro i hi
 have ix:i<n:=length ▸ hi
 have hn:0<n:=Nat.zero_lt_of_lt ix
 have atI:xs[i]=autoAxisWord z.k z.rs a b n i g:=by simp [xs,eAutoAxisRows]
 have shape:=of_decide_eq_true (List.all_eq_true.mp (show (List.range n).all _ =true from ok) i (List.mem_range.mpr ix))
 simp only [decide_eq_true_eq,atI,nlen,Prod.snd,Prod.fst]
 exact ⟨shape.1,shape.2.1,shape.2.2.1,shape.2.2.2.1,shape.2.2.2.2,eAutoAxisPowers z.k kp z.rs a b ab n i hn g⟩
end Wick
end

section
namespace Wick
def eAutoW(k:ℕ)(rs:Array ℤ)(n:ℕ):List AirWord:=(List.range n).map (fun i=>autoWingWord k rs n i)
theorem eScaledAngle(a:ℤ)(k:ℕ)(kp:0 < k):
 scaleInt a (4096000000*k) * (k:ℚ)=scaleInt a 4096000000:=by
 have kne:(k:ℚ)≠0:=by exact_mod_cast kp.ne'
 unfold scaleInt;push_cast;field_simp [kne]
theorem eAutoWindShortSound(z:LowData)(kp:0 < z.k)(n:ℕ)(w:z.w=eAutoW z.k z.rs n)(ok:eWindShort z.k n=true):
 arrWindOK z=true:=by
 have len:z.w.length=n:=by simp [w,eAutoW]
 unfold arrWindOK
 apply List.all_eq_true.mpr
 rw [List.forall_mem_zipIdx']
 intro i hi
 have ix:i < n:=len ▸ hi
 have atI:z.w[i]=autoWingWord z.k z.rs n i:=by simp [w,eAutoW]
 have shape:=of_decide_eq_true (List.all_eq_true.mp (show (List.range n).all _ =true from ok) i (List.mem_range.mpr ix))
 simp only [decide_eq_true_eq,atI,len,Prod.snd,Prod.fst]
 let a:=gridY z.k n i;let b:=gridY z.k n (i+1)
 let c:ℤ:=131072*z.k;let rs:=z.rs.toList
 let lo:ℤ:=(rs.map (fun h=>rawCornerTicks (c-h-1) a b)).sum
 let up:ℤ:=(rs.map (fun h=>rawCornerTicks (h-c) a b)).sum
 have ll:(rs.map (fun h=>rawCornerTicks (c-(h+1)) a b)).sum=lo:=by
   dsimp only [lo];congr 1;apply List.map_congr_left;intro h _;rw [sub_add_eq_sub_sub]
 have cut:cutI z=131072*(z.k:ℤ):=by unfold cutI;ring
 rw [cut]
 refine ⟨shape.1,eAutoWingPowers z.k kp z.rs n i shape.2.1,shape.2.1,shape.2.2,?_,?_⟩
 · change scaleInt lo (4096000000*z.k)*(z.k:ℚ) ≤ scaleInt ((rs.map (fun h=>rawCornerTicks (c-(h+1)) a b)).sum) 4096000000
   rw [ll,eScaledAngle lo z.k kp]
 · change -scaleInt up 4096000000 ≤ scaleInt (-up) (4096000000*z.k)*(z.k:ℚ)
   rw [eScaledAngle (-up) z.k kp]
   simp [scaleInt,neg_div]
end Wick
end

section
namespace Wick
theorem AWholeLow.eCommonSound(r:AWholeLow)(h:r.eShape):restHarmonicGeo r.raw:=by
 obtain ⟨k,sz,cut,ordG,ordC,jg,jc,je,pg,pc,pe,dp,sd,sp⟩:=h
 have kp:0 < r.raw.k:=by omega
 refine ⟨k,sz,cut,jg,jc,je,?_,?_,?_,dp,sd,sp⟩
 · exact eAutoAxisShortSound r.raw kp _ _ ordG r.ng true pg
 · exact eAutoAxisShortSound r.raw kp _ _ ordC r.nc false pc
 · have cutEq:cutI r.raw=131072*(r.k:ℤ):=by change 2*(r.k:ℤ)*65536=131072*(r.k:ℤ);ring
   have rows:r.raw.e=eAutoAxisRows r.raw.k r.raw.rs (cutI r.raw) (leftV r.raw+1) r.ne false:=by rw [cutEq];rfl
   rw [rows]
   exact eAutoAxisShortSound r.raw kp _ _ (by omega:cutI r.raw ≤ leftV r.raw+1) r.ne false pe
theorem AWholeLow.eAirSound(r:AWholeLow)(h:r.eShape)(hs:r.eAir):restMixedGeo r.raw:=by
 obtain ⟨k,sz,cut,jg,jc,je,pg,pc,pe,dp,sd,sp⟩:=r.eCommonSound h
 have air:arrWindOK r.raw=true:=eAutoWindShortSound r.raw (by omega) r.nw rfl hs.1
 exact ⟨(by omega),sz,cut,jg,jc,je,pg,pc,pe,air,hs.2,dp,sd,sp⟩
end Wick
end

section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
structure dEulerData(k:ℕ) where
 G:ℝ→ℝ
 f:ℝ→ℝ
 analytic:AnalyticOnNhd ℝ G (Ici 0)
 small:∀t:ℝ,0<t→t<R_conv k/2→G t=(A_series k (t:ℂ)).re
 initial:1-2*Real.sqrt (k:ℝ)*Real.exp (-rootCenter k)≤f 1
 slope:∀ y:ℝ,0<y→HasDerivAt (fun x:ℝ=>f x/x) ((2*(k:ℝ)*(G (R_conv k*y)-1)-1)/y^2) y
def dEulerPos(k:ℕ):Prop:=∀z:dEulerData k,∀u:ℝ,1≤u→0<z.f u
end Wick
end
end

section
open Complex Real Finset Set Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem eRecordFinish(m h R n:ℕ)(data:dEulerData (m+3))(P M:slopeTable)
 (np:0< n)(hn:64< h)(sq:(m+3)*16384^2≤ R^2)
 (hi:highOK (m+3) h P M=true)(lo:trapOK (m+3) h R n M=true)
 (lower:∀L,1≤ L→1-sEnv M L≤ data.G (R_conv (m+3)*L^(m+3)))
 (upper:∀L,(h:ℝ)/64≤ L→1+sEnv P L-sEnv M L≤ data.G (R_conv (m+3)*L^(m+3)))
 {u:ℝ}(one:1≤u):0<data.f u:=by
  have up:0≤u:=zero_le_one.trans one
  let k:=m+3
  let R0:=R_conv k
  let f:=data.f
  let S:=fun y:ℝ=> data.G (R0*y)
  let H:ℝ:=(h:ℝ)/64
  have h1:1≤ H:=by
    dsimp only [H]
    have v:64≤(h:ℝ):=by exact_mod_cast hn.le
    linarith only [v]
  have hp:0< H:=zero_lt_one.trans_le h1
  have kn:0< k:=by dsimp [k];omega
  have rp:=R_conv_pos k
  have ini:1-6*Real.sqrt (k:ℝ)*Real.exp (-rootCenter k)≤ f 1:=by
    have a:=data.initial
    change 1-2*Real.sqrt (k:ℝ)*Real.exp (-rootCenter k)≤f 1 at a
    have n:0≤Real.sqrt (k:ℝ)*Real.exp (-rootCenter k):=by positivity
    linarith only [a,n]
  have dy(y:ℝ)(yp:0<y):HasDerivAt (fun t=>f t/t) ((2*(k:ℝ)*(S y-1)-1)/y^2) y:=data.slope y yp
  have small(t:ℝ)(hh:t∈Icc 1 H):0< f (t^k):=by
    exact trap_budget_flow (S:=S) k h R n M kn np hn sq lo ini (fun x hx=> dy _ (pow_pos (zero_lt_one.trans_le hx.1) _)) (fun x hx=> lower x hx.1) hh
  let Z(y:ℝ):=y^((k:ℝ)⁻¹)
  have zz(y:ℝ)(yp:0≤ y):(Z y)^k=y:=Real.rpow_inv_natCast_pow yp kn.ne'
  have zp(y:ℝ)(yp:0≤ y):0≤ Z y:=Real.rpow_nonneg yp _
  have zone:1≤ Z u:=(pow_le_pow_iff_left₀ zero_le_one (zp u up) kn.ne').mp (by rw [one_pow,zz u up];exact one)
  by_cases hL:Z u≤ H
  · have v:=small (Z u) ⟨zone,hL⟩;simpa only [zz u up] using v
  have hpow:H^k≤ u:=by rw [←zz u up];exact pow_le_pow_left₀ hp.le (le_of_not_ge hL) _
  apply high_transport (K:=(k:ℝ)) (H:=H^k) (Nat.cast_pos.mpr kn) (pow_pos hp _) hpow (small H ⟨h1,le_refl _⟩) (fun y hy=> dy y ((pow_pos hp _).trans_le hy))
  intro y hy
  have yn:0≤ y:=(pow_nonneg hp.le _).trans hy
  have g:H≤ Z y:=(pow_le_pow_iff_left₀ hp.le (zp y yn) kn.ne').mp (by rw [zz y yn];exact hy)
  have hh:=high_scalar_all kn P M hi g
  have uu:=upper (Z y) g
  change 1+sEnv P (Z y)-sEnv M (Z y)≤ S ((Z y)^k) at uu
  rw [zz y yn] at uu;linarith only [hh,uu]
end Wick
end
end

section
open Complex Real Finset Set Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem eRecordDense(m:ℕ)(data:dEulerData (m+3))(r:CompactRecord)(chk:compressOK (m+3) r)
 (env:∀L:ℝ,1 ≤ L→1+sEnv r.gDense L-sEnv r.mDense L ≤ data.G (R_conv (m+3)*L^(m+3)))
 {u:ℝ}(up:1≤u):0<data.f u:=by
 obtain ⟨nn,hh,rr,hi,lo,g,v⟩:=chk
 have U(L:ℝ):sEnv r.mDense L ≤ sEnv r.Q L:=(splitNodes_sound (r.Q.map Prod.fst) r.anchor r.mDense L).trans (columns_sound _ _ v L)
 apply eRecordFinish m r.H r.root r.n data [(r.B,r.gainMass)] r.Q nn hh rr hi lo _ _ up
 · intro L ll;linarith only [env L ll,U L,sEnv_nonneg r.gDense L]
 · intro L hl
   have h1:(1:ℝ) ≤ (r.H:ℝ)/64:=by
     have v:64 ≤ (r.H:ℝ):=by exact_mod_cast hh.le
     linarith only [v]
   have hcast:(((r.H:ℚ)/64:ℚ):ℝ) ≤ L:=by simpa using hl
   have J:=singleMass_sound r.B ((r.H:ℚ)/64) r.gDense hcast
   have G:((massRat r.gainMass):ℝ) ≤ (pricedG r.B ((r.H:ℚ)/64) r.gDense:ℝ):=by exact_mod_cast g
   have P:=mul_le_mul_of_nonneg_right G (Real.exp_pos ((slopeRat r.B:ℝ)*L)).le
   have fin:sEnv [(r.B,r.gainMass)] L ≤ sEnv r.gDense L:=by
     simpa only [sEnv,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Prod.snd,Prod.fst,add_zero,mass_cast,slope_cast] using P.trans J
   linarith only [env L (h1.trans hl),U L,fin]
end Wick
end
end

section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem denseInnerFloor (m:ℕ){L:ℝ}(lp:0≤ L):
 let k:=m+3;let r:=gammaRoot k;let V:=hcut k (m+1);let b:=gRight (m+1)
 Sector.pInner (m:=m) 0≤ (k:ℝ)⁻¹*modeBlock r modeAngle L 0 b-(k:ℝ)⁻¹*modeBlock r modeAngle L V b:=by
 let k:=m+3;let r:=gammaRoot k;let V:=hcut k (m+1);let b:=gRight (m+1)
 let u:=L^k
 let z:=fun n:ℕ=>u^n/((k*n).factorial:ℝ)*Sector.pInner (m:=m) n
 have h:HasSum z ((k:ℝ)⁻¹*modeBlock r modeAngle L 0 b-(k:ℝ)⁻¹*modeBlock r modeAngle L V b):=by
  apply ((Sector.uniform_compact_series (m:=m) lp).sub (Sector.pair_compact_series (m:=m) lp)).congr_fun
  intro n;change z n=_-_;unfold Sector.pFTerm Sector.otTerm z
  rw [Sector.pFull_split];ring
 change Sector.pInner (m:=m) 0≤ _
 rw [←h.tsum_eq]
 have g:=h.summable.sum_le_tsum ({0}:Finset ℕ) (fun n hn=>by
   have pn:0<n:=by simpa only [Finset.mem_singleton,ne_eq,Nat.pos_iff_ne_zero] using hn
   apply mul_nonneg (div_nonneg (pow_nonneg (pow_nonneg lp _) _) (by positivity))
   by_cases e:n=1
   · simpa only [e] using positive_inner_linear m
   · exact aligned_compact_moments (k:=k) (q:=m+1) (n:=n) (by dsimp [k];omega) (by dsimp [k];omega) (by omega))
 simpa [z] using g
end Wick
end
end

section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem ePeak(m:ℕ)(hk:5≤ m+3)(ca:2*((m+3:ℕ):ℝ)≤ gLeft (m+1))
 (z:dEulerData (m+3))
 {L:ℝ}(lp:0<L):
 let k:=m+3;let r:=gammaRoot k;let a:=gLeft (m+1);let b:=gRight (m+1);let V:=hcut k (m+1)
 Sector.pInner (m:=m) 0+(k:ℝ)⁻¹*(lobeExp (m+1) L-mass (Ioc a b)+modeBlock r modeAngle L V a-modeBlock r (fun j=> modeAngle (positiveArm j)) L (2*(k:ℝ)) a+wingTotal k L)≤ z.G (R_conv k*L^k):=by
 let k:=m+3;let r:=gammaRoot k;let a:=gLeft (m+1);let b:=gRight (m+1);let V:=hcut k (m+1);let c:=2*(k:ℝ)
 let ph:=fun j:Fin k=> modeAngle (positiveArm j)
 have kp:0<(k:ℝ):=by dsimp [k];positivity
 have k3:3≤ k:=by dsimp [k];omega
 have rep:=full_vertical_rep (m+1) hk z.G z.analytic z.small L lp
 rw [verticalRep,show (↑k:ℂ)⁻¹=(((k:ℝ)⁻¹:ℝ):ℂ) by simp,Complex.re_ofReal_mul,Complex.re_sum] at rep
 simp only [Complex.add_re,Complex.sub_re,Finset.sum_add_distrib,Finset.sum_sub_distrib] at rep
 have eq:z.G (R_conv k*L^k)=(k:ℝ)⁻¹*(modeBlock r modeAngle L 0 b+(wingTotal k L-modeBlock r ph L c b)):=by
  simpa only [modeBlock,wingTotal,Complex.re_sum] using rep
 have v:=denseInnerFloor m lp.le
 change Sector.pInner (m:=m) 0≤(k:ℝ)⁻¹*modeBlock r modeAngle L 0 b-(k:ℝ)⁻¹*modeBlock r modeAngle L V b at v
 have va:V≤ a:=lower_cut m
 have ab:a≤ b:=by exact (gammaRoot_inc k).monotone (Fin.le_last (⟨m+1,by dsimp [k];omega⟩:Fin k))
 rw [modeBlock_split r modeAngle L (hcut_nn k (m+1)) va ab] at v
 rw [modeBlock_split r ph L (a:=c) (b:=a) (c:=b) (show 0≤c by dsimp [c];positivity) ca ab] at eq
 have gain:=mul_le_mul_of_nonneg_left (final_lobe_gain (m+1) lp.le) (inv_nonneg.mpr kp.le)
 change (k:ℝ)⁻¹*(lobeExp (m+1) L-mass (Ioc a b))≤(k:ℝ)⁻¹*(modeBlock r modeAngle L a b-modeBlock r ph L a b) at gain
 change Sector.pInner (m:=m) 0+(k:ℝ)⁻¹*(lobeExp (m+1) L-mass (Ioc a b)+modeBlock r modeAngle L V a-modeBlock r ph L c a+wingTotal k L)≤ z.G (R_conv k*L^k)
 rw [eq];linarith only [v,gain]
end Wick
end
end

section
open Complex Real Set Finset Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem eEnvelope(m:ℕ)(hk:5≤ m+3)(z:dEulerData (m+3)){L h P E W:ℝ}(lp:0<L)
 (va:1≤ hcut (m+3) (m+1))(ca:2*((m+3:ℕ):ℝ)≤ gLeft (m+1))
 (hv:h≤ hcut (m+3) (m+1))(ha:h≤ gLeft (m+1))
 (gain:P≤((m+3:ℕ):ℝ)⁻¹*lobeExp (m+1) L)
 (axis:-E≤((m+3:ℕ):ℝ)⁻¹*(modeBlock (gammaRoot (m+3)) modeAngle L (hcut (m+3) (m+1)) (gLeft (m+1))-
 modeBlock (gammaRoot (m+3)) (fun j=> modeAngle (positiveArm j)) L (2*((m+3:ℕ):ℝ)) (gLeft (m+1))))
 (wing:-W≤((m+3:ℕ):ℝ)⁻¹*wingTotal (m+3) L):
 1+P-E-W-2*Real.exp (-h)≤ z.G (R_conv (m+3)*L^(m+3)):=by
  let k:=m+3
  let K:ℝ:=k
  let V:=hcut k (m+1)
  let a:=gLeft (m+1)
  let b:=gRight (m+1)
  have kp:1≤ K:=by dsimp [k,K];exact_mod_cast (show 1≤ m+3 by omega)
  have kin:0≤ K⁻¹:=inv_nonneg.mpr (zero_le_one.trans kp)
  have kiv:K⁻¹≤1:=inv_le_one_of_one_le₀ kp
  have ap:1≤ a:=va.trans (lower_cut m)
  have iy:=inner_mass_floor_at m (V:=V) rfl va
  have ma:=mass_interval_cap (b:=b) ap
  have aa:Real.exp (-a)≤ Real.exp (-h):=Real.exp_le_exp.mpr (neg_le_neg ha)
  have vv:Real.exp (-V)≤ Real.exp (-h):=Real.exp_le_exp.mpr (neg_le_neg hv)
  have mm:K⁻¹*mass (Ioc a b)≤ Real.exp (-h):=by
    calc _≤ K⁻¹*Real.exp (-h):=mul_le_mul_of_nonneg_left (ma.trans aa) kin
         _≤1*Real.exp (-h):=mul_le_mul_of_nonneg_right kiv (Real.exp_pos _).le
         _=_:=one_mul _
  have bnd:=ePeak m hk ca z lp
  dsimp only at bnd
  dsimp only [K,k,V,a,b] at iy vv mm
  linarith only [iy,vv,mm,bnd,gain,axis,wing]
end Wick
end
end

section
open Complex Real Finset Set Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem eSmallEnvelope(m:ℕ)(vdata:dEulerData (m+3))(hk:7 ≤ m+3)(cv:2*((m+3:ℕ):ℝ) ≤ hcut (m+3) (m+1))(G C E W:slopeTable){L:ℝ}(lp:1 ≤ L)
 (g:sEnv G L ≤ ((m+3:ℕ):ℝ)⁻¹*lobeExp (m+1) L)
 (c:-(sEnv C L) ≤ ((m+3:ℕ):ℝ)⁻¹*(modeBlock (gammaRoot (m+3)) modeAngle L (hcut (m+3) (m+1)) (gLeft (m+1))-modeBlock (gammaRoot (m+3)) (fun j=> modeAngle (positiveArm j)) L (hcut (m+3) (m+1)) (gLeft (m+1))))
 (e:((m+3:ℕ):ℝ)⁻¹*|modeBlock (gammaRoot (m+3)) (fun j=> modeAngle (positiveArm j)) L (2*((m+3:ℕ):ℝ)) (hcut (m+3) (m+1))| ≤ sEnv E L)
 (w:-(sEnv W L+Real.exp (-(2*((m+3:ℕ):ℝ)))) ≤ ((m+3:ℕ):ℝ)⁻¹*wingTotal (m+3) L):
 1+sEnv G L-sEnv (allLossNodes (m+3) C E W) L ≤ vdata.G (R_conv (m+3)*L^(m+3)):=by
 let k:=m+3;let K:ℝ:=k;let v:=hcut k (m+1);let a:=gLeft (m+1);let r:=gammaRoot k;let β:=fun j:Fin k=> modeAngle (positiveArm j)
 haveI:NeZero k:=⟨by dsimp [k];omega⟩
 have kp:0<K:=Nat.cast_pos.mpr (by dsimp only [k];omega)
 have K1:1 ≤ K:=by dsimp only [K];exact_mod_cast (show 1 ≤ k by dsimp only [k];omega)
 have va:v ≤ a:=lower_cut m
 have vi:1 ≤ v:=by change 2*K ≤ v at cv;linarith only [cv,K1]
 have ni:0 ≤ K⁻¹:=inv_nonneg.mpr kp.le
 have s:=modeBlock_split r β L (a:=2*K) (b:=v) (c:=a) (by positivity) cv va
 have ge:K⁻¹*modeBlock r β L (2*K) v ≤ sEnv E L:=(mul_le_mul_of_nonneg_left (le_abs_self _) ni).trans e
 have A:-(sEnv C L+sEnv E L) ≤ K⁻¹*(modeBlock r modeAngle L v a-modeBlock r β L (2*K) a):=by
   rw [s];change -(sEnv C L) ≤ K⁻¹*(modeBlock r modeAngle L v a-modeBlock r β L v a) at c
   linarith only [c,ge]
 have sig:=eEnvelope m (by omega) vdata (h:=2*K) (zero_lt_one.trans_le lp) vi (cv.trans va) cv (cv.trans va) g A w
 have fee:=upperEntry_ok (w:=3) (by norm_num) (2*(k:ℚ)) 0 lp
 have f3:3*Real.exp (-(2*K)) ≤ evalEntry (upperEntry 3 (2*(k:ℚ)) 0) L:=by
   push_cast at fee;dsimp only [K];simpa only [zero_mul,zero_sub] using fee
 change 1+sEnv G L-(sEnv C L+sEnv E L)-(sEnv W L+Real.exp (-(2*K)))-2*Real.exp (-(2*K)) ≤ _ at sig
 change _ ≤ vdata.G _
 have add(X Y:slopeTable):sEnv (X++Y) L=sEnv X L+sEnv Y L:=by simp [sEnv]
 simp only [allLossNodes,add];change 1+sEnv G L-(sEnv C L+sEnv E L+sEnv W L+(evalEntry (upperEntry 3 (2*(k:ℚ)) 0) L+0)) ≤ _
 linarith only [sig,f3]
end Wick
end
end

section
open Complex Real Finset Set Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem eMixedGeo(T m:ℕ)(vdata:dEulerData (m+3))(hk10:10≤ m+3)(rs:Array ℤ)(ga co ed:List AxisWord)(ws:List AirWord)(wd:ℤ)(pr:CompactRecord):
 let z:LowData:=⟨m+3,rs,ga,co,ed,ws,wd,pr⟩
 gridGeoPrc z→∀L:ℝ,1 ≤ L→1+sEnv (rawGainTape z) L-sEnv (mixedRawLoss T z) L ≤
 vdata.G (R_conv (m+3)*L^(m+3)):=by
 intro z ok L Lp
 obtain ⟨hk,root,cv,jg,jc,je,pg,pc,pe,pw,jw,dp,sd,sp⟩:=ok
 let k:=m+3
 have kp:0<k:=by dsimp [k];omega
 haveI:NeZero k:=⟨kp.ne'⟩
 have roots(i:Fin z.k):gammaRoot z.k i∈Set.Icc (rLo z i:ℝ) (rHi z i:ℝ):=by
   have f:=rootTable_sound z.k 65536 (fun j=>z.rs.getD j 0) root i
   simpa [rLo,rHi,scaleInt] using f
 let v:=hcut k (m+1);let a:=gLeft (m+1);let b:=gRight (m+1)
 have V:v=gammaRoot k ⟨m,by dsimp [k];omega⟩:=hcut_succ (by dsimp [k];omega)
 have A:a=gammaRoot k ⟨m+1,by dsimp [k];omega⟩:=rfl
 have B:b=gammaRoot k ⟨m+2,by dsimp [k];omega⟩:=rfl
 have rv:=roots ⟨m,by change m < m+3;omega⟩
 have ra:=roots ⟨m+1,by change m+1 < m+3;omega⟩
 have rb:=roots ⟨m+2,by change m+2 < m+3;omega⟩
 change gammaRoot k _∈Set.Icc ((scaleInt (leftV z) 65536:ℚ):ℝ) ((scaleInt (leftV z+1) 65536:ℚ):ℝ) at rv
 change gammaRoot k _∈Set.Icc ((scaleInt (leftA z) 65536:ℚ):ℝ) ((scaleInt (leftA z+1) 65536:ℚ):ℝ) at ra
 change gammaRoot k _∈Set.Icc ((scaleInt (leftB z) 65536:ℚ):ℝ) ((scaleInt (leftB z+1) 65536:ℚ):ℝ) at rb
 rw [←V] at rv;rw [←A] at ra;rw [←B] at rb
 have cvq:2*(k:ℚ) ≤ scaleInt (leftV z) 65536:=by rw [←cutIval z];exact div_le_div_of_nonneg_right (by exact_mod_cast cv) (by norm_num)
 have cvR:2*(k:ℝ) ≤ (scaleInt (leftV z) 65536:ℝ):=by exact_mod_cast cvq
 have vk:=cvR.trans rv.1
 have av:=lower_cut m
 apply eSmallEnvelope m vdata hk vk _ _ _ _ Lp
 · exact certifiedGain (m+1) _ _ roots _ _ (by exact_mod_cast ((by positivity:0 ≤ 2*(k:ℝ)).trans (vk.trans (av.trans ra.2)))) ra.2 rb.1 _ (of_decide_eq_true jg) (axisRows_sound _ _ _ _ _ pg) (zero_le_one.trans Lp)
 · exact certifiedCommon m (show 4 ≤ m+3 from (by have h:7 ≤ m+3:=hk;omega)) _ _ roots _ _ _ (capQ_sound _ kp) ((by positivity:0 ≤ 2*(k:ℚ)).trans cvq) v rv.1 ra.2 le_rfl _ (of_decide_eq_true jc) (axisRows_sound _ _ _ _ _ pc) Lp
 · have je':joins (fun t:AxisStamp×ℚ=>t.1.left) (fun t=>t.1.right) (2*(k:ℚ)) (scaleInt (leftV z+1) 65536) (eRows z):=by simpa only [cutIval,eRows,show z.k=k from rfl] using of_decide_eq_true je
   have Q:2*(k:ℝ)=((2*(k:ℚ):ℚ):ℝ):=by push_cast;rfl
   rw [fastRawGap_eq]
   apply looseCoveredGap k _ _ _ _ roots (fun i=>qFold k i) (fun j=>folded_angle_q j) _ _ (by positivity) (2*(k:ℝ)) v Q.ge rv.2 _ (gapPacketJoined z _ _ je') _ Lp
   intro t ht
   obtain ⟨p,pm,rfl⟩:=List.mem_map.mp ht
   have h:=axisRows_sound _ _ _ _ _ pe p pm
   refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,?_,?_⟩
   · simp [ePacket,show z.k=k from rfl]
   · intro j;rw [gapPacketIndex];exact gFuse_ok ..
 · exact mixedWingPrice k T hk10 _ _ roots _ _ dp sd jw (gridWindSound z pw) (fun j hj=> sp ⟨j,hj⟩) Lp le_rfl
end Wick
end
end

section
open Complex Real Finset Set Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem eHarmonicGeo(m:ℕ)(vdata:dEulerData (m+3))(rs:Array ℤ)(ga co ed:List AxisWord)(ws:List AirWord)(wd:ℤ)(pr:CompactRecord):
 let z:LowData:=⟨m+3,rs,ga,co,ed,ws,wd,pr⟩
 harmonicGeoPrc z→∀L:ℝ,1 ≤ L→1+sEnv (rawGainTape z) L-sEnv (harmonicRawLoss z) L ≤
 vdata.G (R_conv (m+3)*L^(m+3)):=by
 intro z ok L Lp
 obtain ⟨hk,root,cv,jg,jc,je,pg,pc,pe,dp,sd,sp⟩:=ok
 let k:=m+3
 have kp:0<k:=by dsimp [k];omega
 haveI:NeZero k:=⟨kp.ne'⟩
 have roots(i:Fin z.k):gammaRoot z.k i∈Set.Icc (rLo z i:ℝ) (rHi z i:ℝ):=by
   have f:=rootTable_sound z.k 65536 (fun j=>z.rs.getD j 0) root i
   simpa [rLo,rHi,scaleInt] using f
 let v:=hcut k (m+1);let a:=gLeft (m+1);let b:=gRight (m+1)
 have V:v=gammaRoot k ⟨m,by dsimp [k];omega⟩:=hcut_succ (by dsimp [k];omega)
 have A:a=gammaRoot k ⟨m+1,by dsimp [k];omega⟩:=rfl
 have B:b=gammaRoot k ⟨m+2,by dsimp [k];omega⟩:=rfl
 have rv:=roots ⟨m,by change m < m+3;omega⟩
 have ra:=roots ⟨m+1,by change m+1 < m+3;omega⟩
 have rb:=roots ⟨m+2,by change m+2 < m+3;omega⟩
 change gammaRoot k _∈Set.Icc ((scaleInt (leftV z) 65536:ℚ):ℝ) ((scaleInt (leftV z+1) 65536:ℚ):ℝ) at rv
 change gammaRoot k _∈Set.Icc ((scaleInt (leftA z) 65536:ℚ):ℝ) ((scaleInt (leftA z+1) 65536:ℚ):ℝ) at ra
 change gammaRoot k _∈Set.Icc ((scaleInt (leftB z) 65536:ℚ):ℝ) ((scaleInt (leftB z+1) 65536:ℚ):ℝ) at rb
 rw [←V] at rv;rw [←A] at ra;rw [←B] at rb
 have cvq:2*(k:ℚ) ≤ scaleInt (leftV z) 65536:=by rw [←cutIval z];exact div_le_div_of_nonneg_right (by exact_mod_cast cv) (by norm_num)
 have cvR:2*(k:ℝ) ≤ (scaleInt (leftV z) 65536:ℝ):=by exact_mod_cast cvq
 have vk:=cvR.trans rv.1
 have av:=lower_cut m
 apply eSmallEnvelope m vdata (by have q:10 ≤ m+3:=hk;omega) vk _ _ _ _ Lp
 · exact certifiedGain (m+1) _ _ roots _ _ (by exact_mod_cast ((by positivity:0 ≤ 2*(k:ℝ)).trans (vk.trans (av.trans ra.2)))) ra.2 rb.1 _ (of_decide_eq_true jg) (axisRows_sound _ _ _ _ _ pg) (zero_le_one.trans Lp)
 · exact certifiedCommon m (show 4 ≤ m+3 from (by have h:10 ≤ m+3:=hk;omega)) _ _ roots _ _ _ (capQ_sound _ kp) ((by positivity:0 ≤ 2*(k:ℚ)).trans cvq) v rv.1 ra.2 le_rfl _ (of_decide_eq_true jc) (axisRows_sound _ _ _ _ _ pc) Lp
 · have je':joins (fun t:AxisStamp×ℚ=>t.1.left) (fun t=>t.1.right) (2*(k:ℚ)) (scaleInt (leftV z+1) 65536) (eRows z):=by simpa only [cutIval,eRows,show z.k=k from rfl] using of_decide_eq_true je
   have Q:2*(k:ℝ)=((2*(k:ℚ):ℚ):ℝ):=by push_cast;rfl
   apply looseCoveredGap k _ _ _ _ roots (fun i=>qFold k i) (fun j=>folded_angle_q j) _ _ (by positivity) (2*(k:ℝ)) v Q.ge rv.2 _ (gapPacketJoined z _ _ je') _ Lp
   intro t ht
   obtain ⟨p,pm,rfl⟩:=List.mem_map.mp ht
   have h:=axisRows_sound _ _ _ _ _ pe p pm
   refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,?_,?_⟩
   · simp [ePacket,show z.k=k from rfl]
   · intro j;rw [gapPacketIndex];exact gFuse_ok ..
 · exact harmonicWingsPrice k hk _ dp sd (fun j hj=> sp ⟨j,hj⟩) Lp le_rfl
end Wick
end
end

section
open Complex Real Finset Set Filter Topology MeasureTheory
open OMA.P_mo_507347_R1_H1
noncomputable section
namespace Wick
theorem eTrueMixedValues(T:ℕ)(z:LowData)(ten:10≤z.k)(geo:gridGeoPrc z)(num:compressOK z.k z.prices)(pay:∀L:ℝ,sEnv z.prices.gDense L ≤ sEnv (rawGainTape z) L ∧ sEnv (mixedRawLoss T z) L ≤ sEnv z.prices.mDense L):dEulerPos z.k:=by
 intro data u uu
 rcases z with ⟨k,rs,ga,co,ed,ws,wd,pr⟩
 have k7:7 ≤ k:=geo.1
 obtain ⟨m,rfl⟩:∃m:ℕ,k=m+3:=⟨k-3,by omega⟩
 let z:LowData:=⟨m+3,rs,ga,co,ed,ws,wd,pr⟩
 have env:=eMixedGeo T m data ten rs ga co ed ws wd pr geo
 apply eRecordDense m data pr num (fun L hl=>by
   obtain ⟨g,w⟩:=pay L
   have E:=env L hl
   change 1+sEnv (rawGainTape z) L-sEnv (mixedRawLoss T z) L ≤ _ at E
   change sEnv pr.gDense L ≤ _ at g;change _ ≤ sEnv pr.mDense L at w
   linarith only [E,g,w]) uu
theorem eFlatMixedValues(T:ℕ)(z:LowData)(ten:10≤z.k)(geo:gridGeoPrc z)(num:compressOK z.k z.prices)(pay:∀L:ℝ,sEnv z.prices.gDense L ≤ sEnv (rawGainTape z) L ∧ sEnv (flatMixedLoss T z) L ≤ sEnv z.prices.mDense L):dEulerPos z.k:=by
 intro data u uu
 rcases z with ⟨k,rs,ga,co,ed,ws,wd,pr⟩
 have k7:7 ≤ k:=geo.1
 obtain ⟨m,rfl⟩:∃m:ℕ,k=m+3:=⟨k-3,by omega⟩
 let z:LowData:=⟨m+3,rs,ga,co,ed,ws,wd,pr⟩
 have env:=eMixedGeo T m data ten rs ga co ed ws wd pr geo
 apply eRecordDense m data pr num (fun L hl=>by
   obtain ⟨g,w⟩:=pay L
   have E:=env L hl
   change 1+sEnv (rawGainTape z) L-sEnv (mixedRawLoss T z) L ≤ _ at E
   have pe:geometryAxisOK z (cutI z) (leftV z+1) z.e false=true:=by
    obtain ⟨_,_,_,_,_,_,_,_,w,_⟩:=geo
    exact w
   have D:=flatMixedCostMajor T z pe L (zero_le_one.trans hl)
   change sEnv pr.gDense L ≤ _ at g;change _ ≤ sEnv pr.mDense L at w
   linarith only [E,D,g,w]) uu
theorem eFlatHarmonicValues(z:LowData)(geo:harmonicGeoPrc z)(num:compressOK z.k z.prices)(pay:∀L:ℝ,sEnv z.prices.gDense L ≤ sEnv (rawGainTape z) L ∧ sEnv (flatHarmonicLoss z) L ≤ sEnv z.prices.mDense L):dEulerPos z.k:=by
 intro data u uu
 rcases z with ⟨k,rs,ga,co,ed,ws,wd,pr⟩
 have k7:7 ≤ k:=(show 10 ≤ k from geo.1).trans' (by decide)
 obtain ⟨m,rfl⟩:∃m:ℕ,k=m+3:=⟨k-3,by omega⟩
 let z:LowData:=⟨m+3,rs,ga,co,ed,ws,wd,pr⟩
 have env:=eHarmonicGeo m data rs ga co ed ws wd pr geo
 apply eRecordDense m data pr num (fun L hl=>by
   obtain ⟨g,w⟩:=pay L
   have E:=env L hl
   change 1+sEnv (rawGainTape z) L-sEnv (harmonicRawLoss z) L ≤ _ at E
   have pe:geometryAxisOK z (cutI z) (leftV z+1) z.e false=true:=by
    obtain ⟨_,_,_,_,_,_,_,_,w,_⟩:=geo
    exact w
   have D:=flatHarmonicCostMajor z pe L (zero_le_one.trans hl)
   change sEnv pr.gDense L ≤ _ at g;change _ ≤ sEnv pr.mDense L at w
   linarith only [E,D,g,w]) uu
end Wick
end
end

section
namespace Wick
theorem eOpenBinsSound(d b:ℕ)(v:slopeTable)(below:∀a∈v,b≤a.1)(L:ℝ):
 sEnv (eOpenBins d b v) L=sEnv v L:=by
 induction d generalizing b v with
 | zero=>rfl
 | succ d ih=>
   cases v with
   | nil=> simp [eOpenBins,sEnv]
   | cons a t=>
     let v:=a::t;let mid:=b+2^d
     have left:∀z∈v.filter (fun z=>z.1 < mid),b≤z.1 ∧ z.1 < b+2^d:=by
       intro z hz;obtain ⟨mem,lt⟩:=List.mem_filter.mp hz;exact ⟨below z mem,of_decide_eq_true lt⟩
     have right:∀z∈v.filter (fun z=> mid≤z.1),mid≤z.1:=by
       intro z hz;exact of_decide_eq_true (List.mem_filter.mp hz).2
     simp only [eOpenBins,List.isEmpty_cons,Bool.false_eq_true,ite_false]
     rw [show ∀x y:slopeTable,sEnv (x++y) L=sEnv x L+sEnv y L from fun x y=>by simp [sEnv]]
     exact (congrArg₂ (·+·) (slotTree_sound d b _ left L) (ih mid _ right)).trans (sEnv_partition mid v L)
theorem eOpenPackSound(v:slopeTable)(L:ℝ):sEnv (eOpenPack v) L=sEnv v L:=
 eOpenBinsSound _ _ _ (fun x _=>Nat.zero_le x.1) _
end Wick
end

section
namespace Wick
def AWholeLow.eOpenOK(r:AWholeLow)(fine:Bool):Prop:=
 r.eShape ∧ (if fine || decide (r.arm≠0) then r.eAir else True) ∧ compressOK r.k (r.eOpenZ fine).prices
instance(r:AWholeLow)(f:Bool):Decidable (r.eOpenOK f):=by unfold AWholeLow.eOpenOK;infer_instance
theorem AWholeLow.eOpenSound(r:AWholeLow)(fine:Bool)(rt:rootTableOK r.k 65536 (fun i=>r.roots.getD i 0))(h:r.eOpenOK fine):dEulerPos r.k:=by
 obtain ⟨sh,air,num⟩:=h
 have ten:10≤r.k:=sh.1
 let z:=r.eOpenZ fine
 have gain(L:ℝ):sEnv z.prices.gDense L=sEnv (rawGainTape z) L:=Wick.eOpenPackSound _ L
 have loss(L:ℝ):sEnv z.prices.mDense L=sEnv (r.eOpenCost fine) L:=Wick.eOpenPackSound _ L
 cases fine with
 | true=>
   have ar:r.eAir:=by simpa using air
   have geo:restMixedGeo (r.eOpenZ true):=r.eAirSound sh ar
   apply eTrueMixedValues r.arm _ ten (gridFromWord _ (restMixedGeoSound _ rt geo)) num
   exact fun L=>⟨(gain L).le,(loss L).symm.le⟩
 | false=>
   by_cases az:r.arm=0
   · have geo:restHarmonicGeo (r.eOpenZ false):=r.eCommonSound sh
     apply eFlatHarmonicValues _ (restHarmonicGeoSound _ rt geo) num
     have cost:r.eOpenCost false=flatHarmonicLoss (r.eOpenZ false):=by simp only [AWholeLow.eOpenCost,Bool.false_eq_true,if_false,AWholeLow.loss,if_pos az];rfl
     exact fun L=>⟨(gain L).le,by rw [←cost];exact (loss L).symm.le⟩
   · have ar:r.eAir:=by simpa [az] using air
     have geo:restMixedGeo (r.eOpenZ false):=r.eAirSound sh ar
     apply eFlatMixedValues r.arm _ ten (gridFromWord _ (restMixedGeoSound _ rt geo)) num
     have cost:r.eOpenCost false=flatMixedLoss r.arm (r.eOpenZ false):=by simp only [AWholeLow.eOpenCost,Bool.false_eq_true,if_false,AWholeLow.loss,if_neg az];rfl
     exact fun L=>⟨(gain L).le,by rw [←cost];exact (loss L).symm.le⟩
end Wick
end

section
namespace Wick
theorem eChargedSound(p:eCosted)
 (rt:rootTableOK p.1.k 65536 (fun i=>p.1.roots.getD i 0)):dEulerPos p.1.k:=by
 obtain ⟨np,hp,sq,hi,tr⟩:=of_decide_eq_true p.2.1
 obtain ⟨sh,air,gain,cols⟩:=p.2.2
 exact AWholeLow.eOpenSound p.1 (decide (p.1.k<31)) rt ⟨sh,air,np,hp,sq,hi,tr,gain,cols⟩
end Wick
end

section
namespace Wick
theorem eProcMid (positive:∀ k:ℕ,15≤k→k≤76→dEulerPos k):
 OMA.R_mo_507347_R1_H2_R1_H2_R2.H3:=by
 intro k hk ku r S sa sm f st _ dy y hy
 exact (positive k hk ku ⟨S,f,sa,sm,st,dy⟩ y hy).le
end Wick
end

namespace Wick
/- The first range charges each unresolved signed lobe. On the second range the coarse bound suffices. -/
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP15:dEulerPos 15:=eChargedSound eFinite15 (bRootTable 15 bk15 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP16:dEulerPos 16:=eChargedSound eFinite16 (bRootTable 16 bk16 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP17:dEulerPos 17:=eChargedSound eFinite17 (bRootTable 17 bk17 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP18:dEulerPos 18:=eChargedSound eFinite18 (bRootTable 18 bk18 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP19:dEulerPos 19:=eChargedSound eFinite19 (bRootTable 19 bk19 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP20:dEulerPos 20:=eChargedSound eFinite20 (bRootTable 20 bk20 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP21:dEulerPos 21:=eChargedSound eFinite21 (bRootTable 21 bk21 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP22:dEulerPos 22:=eChargedSound eFinite22 (bRootTable 22 bk22 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP23:dEulerPos 23:=eChargedSound eFinite23 (bRootTable 23 bk23 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP24:dEulerPos 24:=eChargedSound eFinite24 (bRootTable 24 bk24 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP25:dEulerPos 25:=eChargedSound eFinite25 (bRootTable 25 bk25 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP26:dEulerPos 26:=eChargedSound eFinite26 (bRootTable 26 bk26 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP27:dEulerPos 27:=eChargedSound eFinite27 (bRootTable 27 bk27 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP28:dEulerPos 28:=eChargedSound eFinite28 (bRootTable 28 bk28 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP29:dEulerPos 29:=eChargedSound eFinite29 (bRootTable 29 bk29 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP30:dEulerPos 30:=eChargedSound eFinite30 (bRootTable 30 bk30 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP31:dEulerPos 31:=eChargedSound eFinite31 (bRootTable 31 bk31 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP32:dEulerPos 32:=eChargedSound eFinite32 (bRootTable 32 bk32 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP33:dEulerPos 33:=eChargedSound eFinite33 (bRootTable 33 bk33 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP34:dEulerPos 34:=eChargedSound eFinite34 (bRootTable 34 bk34 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP35:dEulerPos 35:=eChargedSound eFinite35 (bRootTable 35 bk35 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP36:dEulerPos 36:=eChargedSound eFinite36 (bRootTable 36 bk36 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP37:dEulerPos 37:=eChargedSound eFinite37 (bRootTable 37 bk37 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP38:dEulerPos 38:=eChargedSound eFinite38 (bRootTable 38 bk38 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP39:dEulerPos 39:=eChargedSound eFinite39 (bRootTable 39 bk39 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP40:dEulerPos 40:=eChargedSound eFinite40 (bRootTable 40 bk40 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP41:dEulerPos 41:=eChargedSound eFinite41 (bRootTable 41 bk41 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP42:dEulerPos 42:=eChargedSound eFinite42 (bRootTable 42 bk42 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP43:dEulerPos 43:=eChargedSound eFinite43 (bRootTable 43 bk43 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP44:dEulerPos 44:=eChargedSound eFinite44 (bRootTable 44 bk44 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP45:dEulerPos 45:=eChargedSound eFinite45 (bRootTable 45 bk45 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP46:dEulerPos 46:=eChargedSound eFinite46 (bRootTable 46 bk46 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP47:dEulerPos 47:=eChargedSound eFinite47 (bRootTable 47 bk47 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP48:dEulerPos 48:=eChargedSound eFinite48 (bRootTable 48 bk48 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP49:dEulerPos 49:=eChargedSound eFinite49 (bRootTable 49 bk49 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP50:dEulerPos 50:=eChargedSound eFinite50 (bRootTable 50 bk50 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP51:dEulerPos 51:=eChargedSound eFinite51 (bRootTable 51 bk51 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP52:dEulerPos 52:=eChargedSound eFinite52 (bRootTable 52 bk52 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP53:dEulerPos 53:=eChargedSound eFinite53 (bRootTable 53 bk53 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP54:dEulerPos 54:=eChargedSound eFinite54 (bRootTable 54 bk54 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP55:dEulerPos 55:=eChargedSound eFinite55 (bRootTable 55 bk55 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP56:dEulerPos 56:=eChargedSound eFinite56 (bRootTable 56 bk56 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP57:dEulerPos 57:=eChargedSound eFinite57 (bRootTable 57 bk57 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP58:dEulerPos 58:=eChargedSound eFinite58 (bRootTable 58 bk58 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP59:dEulerPos 59:=eChargedSound eFinite59 (bRootTable 59 bk59 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP60:dEulerPos 60:=eChargedSound eFinite60 (bRootTable 60 bk60 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP61:dEulerPos 61:=eChargedSound eFinite61 (bRootTable 61 bk61 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP62:dEulerPos 62:=eChargedSound eFinite62 (bRootTable 62 bk62 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP63:dEulerPos 63:=eChargedSound eFinite63 (bRootTable 63 bk63 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP64:dEulerPos 64:=eChargedSound eFinite64 (bRootTable 64 bk64 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP65:dEulerPos 65:=eChargedSound eFinite65 (bRootTable 65 bk65 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP66:dEulerPos 66:=eChargedSound eFinite66 (bRootTable 66 bk66 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP67:dEulerPos 67:=eChargedSound eFinite67 (bRootTable 67 bk67 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP68:dEulerPos 68:=eChargedSound eFinite68 (bRootTable 68 bk68 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP69:dEulerPos 69:=eChargedSound eFinite69 (bRootTable 69 bk69 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP70:dEulerPos 70:=eChargedSound eFinite70 (bRootTable 70 bk70 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP71:dEulerPos 71:=eChargedSound eFinite71 (bRootTable 71 bk71 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP72:dEulerPos 72:=eChargedSound eFinite72 (bRootTable 72 bk72 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP73:dEulerPos 73:=eChargedSound eFinite73 (bRootTable 73 bk73 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP74:dEulerPos 74:=eChargedSound eFinite74 (bRootTable 74 bk74 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP75:dEulerPos 75:=eChargedSound eFinite75 (bRootTable 75 bk75 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem MHP76:dEulerPos 76:=eChargedSound eFinite76 (bRootTable 76 bk76 (by decide +kernel) (by decide +kernel))
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem eMixedDegrees(k:ℕ)(lo:15≤k)(hi:k≤30):dEulerPos k:=by
 interval_cases k
 · exact MHP15
 · exact MHP16
 · exact MHP17
 · exact MHP18
 · exact MHP19
 · exact MHP20
 · exact MHP21
 · exact MHP22
 · exact MHP23
 · exact MHP24
 · exact MHP25
 · exact MHP26
 · exact MHP27
 · exact MHP28
 · exact MHP29
 · exact MHP30
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem eCoarseDegrees(k:ℕ)(lo:31≤k)(hi:k≤76):dEulerPos k:=by
 interval_cases k
 · exact MHP31
 · exact MHP32
 · exact MHP33
 · exact MHP34
 · exact MHP35
 · exact MHP36
 · exact MHP37
 · exact MHP38
 · exact MHP39
 · exact MHP40
 · exact MHP41
 · exact MHP42
 · exact MHP43
 · exact MHP44
 · exact MHP45
 · exact MHP46
 · exact MHP47
 · exact MHP48
 · exact MHP49
 · exact MHP50
 · exact MHP51
 · exact MHP52
 · exact MHP53
 · exact MHP54
 · exact MHP55
 · exact MHP56
 · exact MHP57
 · exact MHP58
 · exact MHP59
 · exact MHP60
 · exact MHP61
 · exact MHP62
 · exact MHP63
 · exact MHP64
 · exact MHP65
 · exact MHP66
 · exact MHP67
 · exact MHP68
 · exact MHP69
 · exact MHP70
 · exact MHP71
 · exact MHP72
 · exact MHP73
 · exact MHP74
 · exact MHP75
 · exact MHP76
theorem eAllProc(k:ℕ)(hk:15≤k)(ku:k≤76):dEulerPos k:=by
 by_cases h:k≤30
 · exact eMixedDegrees k hk h
 · exact eCoarseDegrees k (by omega) ku
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 300000 in
theorem eAllProcMiddle:OMA.R_mo_507347_R1_H2_R1_H2_R2.H3:=eProcMid eAllProc
end Wick

theorem OMA.solution : OMA.R_mo_507347_R1_H2_R1_H2_R2.H3 := Wick.eAllProcMiddle
