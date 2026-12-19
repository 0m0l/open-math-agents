import OMAStatements.S_mo_513798

namespace PolygonSweep

abbrev State := Array Nat × Array Nat

def entry (a : Array Nat) (i : Nat) : Nat := a[i]?.getD 7

def step (s : State) (i : Nat) : Option State :=
  let j := i + 1
  let p := entry s.1 i
  let q := entry s.1 j
  if q ≤ p then none else
  let a := entry s.2 i
  let b := entry s.2 j
  if a == j then none else
  let newPerm := s.1.swapIfInBounds i j
  let newMatch :=
    if a == 7 && b == 7 then (s.2.setIfInBounds i j).setIfInBounds j i
    else if a < 7 && b < 7 then
      (((s.2.setIfInBounds a b).setIfInBounds b a).setIfInBounds i 7).setIfInBounds j 7
    else s.2
  some (newPerm, newMatch)

/- Each layer lists the reachable states before a crossing. A state records the
   current line ordering and a matching on the open paths through earlier vertices.
   A matching entry of seven means there is no open path at that height. -/
private def count : Nat → Nat
  | 0 => 1
  | 1 => 6
  | 2 => 20
  | 3 => 44
  | 4 => 74
  | 5 => 101
  | 6 => 130
  | 7 => 171
  | 8 => 234
  | 9 => 300
  | 10 => 339
  | 11 => 338
  | 12 => 301
  | 13 => 258
  | 14 => 225
  | 15 => 200
  | 16 => 161
  | 17 => 94
  | 18 => 38
  | 19 => 10
  | 20 => 0
  | _ => 0

/- A state packs its fourteen entries into three bits each. Each row of successors
   packs six indices into nine bits each, one for each possible adjacent exchange.
   A missing index in the next layer denotes a forbidden transition. -/
private def codesCore (t j : Nat) : Option Nat := match t with
  | 0 => (if j = 0 then some 3680000540671 else none)
  | 1 => (if j < 3 then (if j < 1 then (if j = 0 then some 3198963646463 else none) else (if j < 2 then (if j =
    1 then some 3619870892031 else none) else (if j = 2 then some 3672484329983 else none))) else (if j < 4 then
    (if j = 3 then some 3679061013759 else none) else (if j < 5 then (if j = 4 then some 3679883099735 else
    none) else (if j = 5 then some 3679985860545 else none))))
  | 2 => (if j < 10 then (if j < 5 then (if j < 2 then (if j < 1 then (if j = 0 then some 2657798217727 else
    none) else (if j = 1 then some 3078704562175 else none)) else (if j < 3 then (if j = 2 then some
    3191447435775 else none) else (if j < 4 then (if j = 3 then some 3552225245695 else none) else (if j = 4
    then some 3604838506495 else none)))) else (if j < 7 then (if j < 6 then (if j = 5 then some 3198024119551
    else none) else (if j = 6 then some 3618931365119 else none)) else (if j < 8 then (if j = 7 then some
    3664028628223 else none) else (if j < 9 then (if j = 8 then some 3670605281791 else none) else (if j = 9
    then some 3198846205527 else none))))) else (if j < 15 then (if j < 12 then (if j < 11 then (if j = 10 then
    some 3619753451095 else none) else (if j = 11 then some 3672366889047 else none)) else (if j < 13 then (if j
    = 12 then some 3678004051543 else none) else (if j < 14 then (if j = 13 then some 3678826132735 else none)
    else (if j = 14 then some 3198948966337 else none)))) else (if j < 17 then (if j < 16 then (if j = 15 then
    some 3619856211905 else none) else (if j = 16 then some 3672469649857 else none)) else (if j < 18 then (if j
    = 17 then some 3679046333633 else none) else (if j < 19 then (if j = 18 then some 3679750979521 else none)
    else (if j = 19 then some 3679853739607 else none))))))
  | 3 => (if j < 22 then (if j < 11 then (if j < 5 then (if j < 2 then (if j < 1 then (if j = 0 then some
    2109115677183 else none) else (if j = 1 then some 3011058335231 else none)) else (if j < 3 then (if j = 2
    then some 2642765832191 else none) else (if j < 4 then (if j = 3 then some 3056155965951 else none) else (if
    j = 4 then some 2656858690815 else none)))) else (if j < 8 then (if j < 6 then (if j = 5 then some
    3077765035263 else none) else (if j < 7 then (if j = 6 then some 3182991734015 else none) else (if j = 7
    then some 3483639895295 else none))) else (if j < 9 then (if j = 8 then some 3596382732159 else none) else
    (if j < 10 then (if j = 9 then some 3189568387583 else none) else (if j = 10 then some 3550346197503 else
    none))))) else (if j < 16 then (if j < 13 then (if j < 12 then (if j = 11 then some 3602019931391 else none)
    else (if j = 12 then some 2657680776791 else none)) else (if j < 14 then (if j = 13 then some 3078587121239
    else none) else (if j < 15 then (if j = 14 then some 3191329994839 else none) else (if j = 15 then some
    3552107804759 else none)))) else (if j < 19 then (if j < 17 then (if j = 16 then some 3604721065559 else
    none) else (if j < 18 then (if j = 17 then some 3196967157335 else none) else (if j = 18 then some
    3617874402903 else none))) else (if j < 20 then (if j = 19 then some 3655455455319 else none) else (if j <
    21 then (if j = 20 then some 3669548310503 else none) else (if j = 21 then some 3197789238527 else
    none)))))) else (if j < 33 then (if j < 27 then (if j < 24 then (if j < 23 then (if j = 22 then some
    3618696484095 else none) else (if j = 23 then some 3663793747199 else none)) else (if j < 25 then (if j = 24
    then some 3670252959831 else none) else (if j < 26 then (if j = 25 then some 2657783537601 else none) else
    (if j = 26 then some 3078689882049 else none)))) else (if j < 30 then (if j < 28 then (if j = 27 then some
    3191432755649 else none) else (if j < 29 then (if j = 28 then some 3552210565569 else none) else (if j = 29
    then some 3604823826369 else none))) else (if j < 31 then (if j = 30 then some 3198009439425 else none) else
    (if j < 32 then (if j = 31 then some 3618916684993 else none) else (if j = 32 then some 3664013948097 else
    none))))) else (if j < 38 then (if j < 35 then (if j < 34 then (if j = 33 then some 3670590601665 else none)
    else (if j = 34 then some 3198714085313 else none)) else (if j < 36 then (if j = 35 then some 3619621330881
    else none) else (if j < 37 then (if j = 36 then some 3672234768833 else none) else (if j = 37 then some
    3676932404417 else none)))) else (if j < 41 then (if j < 39 then (if j = 38 then some 3678694011387 else
    none) else (if j < 40 then (if j = 39 then some 3198816845399 else none) else (if j = 40 then some
    3619724090967 else none))) else (if j < 42 then (if j = 41 then some 3672337528919 else none) else (if j <
    43 then (if j = 42 then some 3677974691415 else none) else (if j = 43 then some 3678782092481 else
    none)))))))
  | 4 => (if j < 37 then (if j < 18 then (if j < 9 then (if j < 4 then (if j < 2 then (if j < 1 then (if j = 0
    then some 2048985660927 else none) else (if j = 1 then some 2996025949695 else none)) else (if j < 3 then
    (if j = 2 then some 1559494546687 else none) else (if j = 3 then some 2942473565439 else none))) else (if j
    < 6 then (if j < 5 then (if j = 4 then some 2634310057855 else none) else (if j = 5 then some 3476123647871
    else none)) else (if j < 7 then (if j = 6 then some 3047700264191 else none) else (if j < 8 then (if j = 7
    then some 2107236628991 else none) else (if j = 8 then some 3009179287039 else none))))) else (if j < 13
    then (if j < 11 then (if j < 10 then (if j = 9 then some 2639947257087 else none) else (if j = 10 then some
    3594503683967 else none)) else (if j < 12 then (if j = 11 then some 3052397869567 else none) else (if j = 12
    then some 2108998236247 else none))) else (if j < 15 then (if j < 14 then (if j = 13 then some 3010940894295
    else none) else (if j = 14 then some 2642648391255 else none)) else (if j < 16 then (if j = 15 then some
    3056038525015 else none) else (if j < 17 then (if j = 16 then some 2655801728599 else none) else (if j = 17
    then some 3076708073047 else none)))))) else (if j < 27 then (if j < 22 then (if j < 20 then (if j < 19 then
    (if j = 18 then some 3174418561111 else none) else (if j = 19 then some 3414937286743 else none)) else (if j
    < 21 then (if j = 20 then some 3587809631831 else none) else (if j = 21 then some 3188511416295 else none)))
    else (if j < 24 then (if j < 23 then (if j = 22 then some 3549289226215 else none) else (if j = 23 then some
    3654515924967 else none)) else (if j < 25 then (if j = 24 then some 3600962969175 else none) else (if j < 26
    then (if j = 25 then some 2656623809791 else none) else (if j = 26 then some 3077530154239 else none)))))
    else (if j < 32 then (if j < 29 then (if j < 28 then (if j = 27 then some 3182756852991 else none) else (if
    j = 28 then some 3483405014271 else none)) else (if j < 30 then (if j = 29 then some 3596147851135 else
    none) else (if j < 31 then (if j = 30 then some 3189216065623 else none) else (if j = 31 then some
    3549993875543 else none)))) else (if j < 34 then (if j < 33 then (if j = 32 then some 3669313429479 else
    none) else (if j = 33 then some 3601550169343 else none)) else (if j < 35 then (if j = 34 then some
    2109100997057 else none) else (if j < 36 then (if j = 35 then some 3011043655105 else none) else (if j = 36
    then some 2642751152065 else none))))))) else (if j < 55 then (if j < 46 then (if j < 41 then (if j < 39
    then (if j < 38 then (if j = 37 then some 3056141285825 else none) else (if j = 38 then some 2656844010689
    else none)) else (if j < 40 then (if j = 39 then some 3077750355137 else none) else (if j = 40 then some
    3182977053889 else none))) else (if j < 43 then (if j < 42 then (if j = 41 then some 3483625215169 else
    none) else (if j = 42 then some 3596368052033 else none)) else (if j < 44 then (if j = 43 then some
    3189553707457 else none) else (if j < 45 then (if j = 44 then some 3550331517377 else none) else (if j = 45
    then some 3602005251265 else none))))) else (if j < 50 then (if j < 48 then (if j < 47 then (if j = 46 then
    some 2657548656577 else none) else (if j = 47 then some 3078455001025 else none)) else (if j < 49 then (if j
    = 48 then some 3191197874625 else none) else (if j = 49 then some 3551975684545 else none))) else (if j < 52
    then (if j < 51 then (if j = 50 then some 3604588945345 else none) else (if j = 51 then some 3195895510209
    else none)) else (if j < 53 then (if j = 52 then some 3616802755777 else none) else (if j < 54 then (if j =
    53 then some 3646867633345 else none) else (if j = 54 then some 3668476672449 else none)))))) else (if j <
    64 then (if j < 59 then (if j < 57 then (if j < 56 then (if j = 55 then some 3197657117179 else none) else
    (if j = 56 then some 3618564362747 else none)) else (if j < 58 then (if j = 57 then some 3663661625851 else
    none) else (if j = 58 then some 3676814963195 else none))) else (if j < 61 then (if j < 60 then (if j = 59
    then some 3670120839617 else none) else (if j = 60 then some 2657651416663 else none)) else (if j < 62 then
    (if j = 61 then some 3078557761111 else none) else (if j < 63 then (if j = 62 then some 3191300634711 else
    none) else (if j = 63 then some 3552078444631 else none))))) else (if j < 69 then (if j < 66 then (if j < 65
    then (if j = 64 then some 3604691705431 else none) else (if j = 65 then some 3196937797207 else none)) else
    (if j < 67 then (if j = 66 then some 3617845042775 else none) else (if j < 68 then (if j = 67 then some
    3655426095191 else none) else (if j = 68 then some 3669518950375 else none)))) else (if j < 71 then (if j <
    70 then (if j = 69 then some 3197745198273 else none) else (if j = 70 then some 3618652443841 else none))
    else (if j < 72 then (if j = 71 then some 3663749706945 else none) else (if j < 73 then (if j = 72 then some
    3678664651259 else none) else (if j = 73 then some 3670194239575 else none))))))))
  | 5 => (if j < 50 then (if j < 25 then (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (if j = 0
    then some 2033953275391 else none) else (if j < 2 then (if j = 1 then some 1551978299263 else none) else (if
    j = 2 then some 2393791889279 else none))) else (if j < 4 then (if j = 3 then some 2927441179903 else none)
    else (if j < 5 then (if j = 4 then some 2047106612735 else none) else (if j = 5 then some 2979114515967 else
    none)))) else (if j < 9 then (if j < 7 then (if j = 6 then some 2632431009663 else none) else (if j < 8 then
    (if j = 7 then some 3474244599679 else none) else (if j = 8 then some 2992267853311 else none))) else (if j
    < 10 then (if j = 9 then some 2048868219991 else none) else (if j < 11 then (if j = 10 then some
    2995908508759 else none) else (if j = 11 then some 1009755043927 else none))))) else (if j < 18 then (if j <
    15 then (if j < 13 then (if j = 12 then some 2873770376279 else none) else (if j < 14 then (if j = 13 then
    some 2625736957527 else none) else (if j = 14 then some 3039127091287 else none))) else (if j < 16 then (if
    j = 15 then some 2106179657703 else none) else (if j < 17 then (if j = 16 then some 3008121798647 else none)
    else (if j = 17 then some 3173479030759 else none)))) else (if j < 21 then (if j < 19 then (if j = 18 then
    some 3413997756391 else none) else (if j < 20 then (if j = 19 then some 3519224455143 else none) else (if j
    = 20 then some 2638890294871 else none))) else (if j < 23 then (if j < 22 then (if j = 21 then some
    3585930583639 else none) else (if j = 22 then some 3051340898279 else none)) else (if j < 24 then (if j = 23
    then some 1559259665663 else none) else (if j = 24 then some 2942238684415 else none)))))) else (if j < 37
    then (if j < 31 then (if j < 28 then (if j < 26 then (if j = 25 then some 2634075176831 else none) else (if
    j < 27 then (if j = 26 then some 3475888766847 else none) else (if j = 27 then some 3047465383167 else
    none))) else (if j < 29 then (if j = 28 then some 3592389754751 else none) else (if j < 30 then (if j = 29
    then some 2106884307031 else none) else (if j = 30 then some 3008826965079 else none)))) else (if j < 34
    then (if j < 32 then (if j = 31 then some 3188276535271 else none) else (if j < 33 then (if j = 32 then some
    3549054345191 else none) else (if j = 33 then some 3654281043943 else none))) else (if j < 35 then (if j =
    34 then some 2639477495039 else none) else (if j < 36 then (if j = 35 then some 3594033921919 else none)
    else (if j = 36 then some 3051810666583 else none))))) else (if j < 43 then (if j < 40 then (if j < 38 then
    (if j = 37 then some 2048970980801 else none) else (if j < 39 then (if j = 38 then some 2996011269569 else
    none) else (if j = 39 then some 1559479866561 else none))) else (if j < 41 then (if j = 40 then some
    2942458885313 else none) else (if j < 42 then (if j = 41 then some 2634295377729 else none) else (if j = 42
    then some 3476108967745 else none)))) else (if j < 46 then (if j < 44 then (if j = 43 then some
    3047685584065 else none) else (if j < 45 then (if j = 44 then some 2107221948865 else none) else (if j = 45
    then some 3009164606913 else none))) else (if j < 48 then (if j < 47 then (if j = 46 then some 2639932576961
    else none) else (if j = 47 then some 3594489003841 else none)) else (if j < 49 then (if j = 48 then some
    3052383189441 else none) else (if j = 49 then some 2108866116033 else none))))))) else (if j < 75 then (if j
    < 62 then (if j < 56 then (if j < 53 then (if j < 51 then (if j = 50 then some 3010808774081 else none) else
    (if j < 52 then (if j = 51 then some 2642516271041 else none) else (if j = 52 then some 3055906404801 else
    none))) else (if j < 54 then (if j = 53 then some 2654730081473 else none) else (if j < 55 then (if j = 54
    then some 3075636425921 else none) else (if j = 55 then some 3165830739137 else none)))) else (if j < 59
    then (if j < 57 then (if j = 56 then some 3346219816129 else none) else (if j < 58 then (if j = 57 then some
    3579221737281 else none) else (if j = 58 then some 3187439778241 else none))) else (if j < 60 then (if j =
    59 then some 3548217588161 else none) else (if j < 61 then (if j = 60 then some 3599891322049 else none)
    else (if j = 61 then some 2656491688443 else none))))) else (if j < 68 then (if j < 65 then (if j < 63 then
    (if j = 62 then some 3077398032891 else none) else (if j < 64 then (if j = 63 then some 3182624731643 else
    none) else (if j = 64 then some 3483272892923 else none))) else (if j < 66 then (if j = 65 then some
    3596015665149 else none) else (if j < 67 then (if j = 66 then some 3195778068987 else none) else (if j = 67
    then some 3616685314555 else none)))) else (if j < 71 then (if j < 69 then (if j = 68 then some
    3646750192123 else none) else (if j < 70 then (if j = 69 then some 3659903529467 else none) else (if j = 70
    then some 3189083945409 else none))) else (if j < 73 then (if j < 72 then (if j = 71 then some 3549861755329
    else none) else (if j = 72 then some 3668241791425 else none)) else (if j < 74 then (if j = 73 then some
    3601418047995 else none) else (if j = 74 then some 2108968876119 else none)))))) else (if j < 88 then (if j
    < 81 then (if j < 78 then (if j < 76 then (if j = 75 then some 3010911534167 else none) else (if j < 77 then
    (if j = 76 then some 2642619031127 else none) else (if j = 77 then some 3056009164887 else none))) else (if
    j < 79 then (if j = 78 then some 2655772368471 else none) else (if j < 80 then (if j = 79 then some
    3076678712919 else none) else (if j = 80 then some 3174389200983 else none)))) else (if j < 84 then (if j <
    82 then (if j = 81 then some 3414907926615 else none) else (if j < 83 then (if j = 82 then some
    3587780271703 else none) else (if j = 83 then some 3188482056167 else none))) else (if j < 86 then (if j <
    85 then (if j = 84 then some 3549259866087 else none) else (if j = 85 then some 3654486564839 else none))
    else (if j < 87 then (if j = 86 then some 3600933609047 else none) else (if j = 87 then some 3669049188327
    else none))))) else (if j < 94 then (if j < 91 then (if j < 89 then (if j = 88 then some 2656579769537 else
    none) else (if j < 90 then (if j = 89 then some 3077486113985 else none) else (if j = 90 then some
    3182712812737 else none))) else (if j < 92 then (if j = 91 then some 3483360974017 else none) else (if j <
    93 then (if j = 92 then some 3596103810881 else none) else (if j = 93 then some 3197627757051 else none))))
    else (if j < 97 then (if j < 95 then (if j = 94 then some 3618535002619 else none) else (if j < 96 then (if
    j = 95 then some 3663632265723 else none) else (if j = 96 then some 3676785603067 else none))) else (if j <
    99 then (if j < 98 then (if j = 97 then some 3189157345367 else none) else (if j = 98 then some
    3549935155287 else none)) else (if j < 100 then (if j = 99 then some 3669254709223 else none) else (if j =
    100 then some 3601476768961 else none))))))))
  | 6 => (if j < 65 then (if j < 32 then (if j < 16 then (if j < 8 then (if j < 4 then (if j < 2 then (if j < 1
    then (if j = 0 then some 1973823626751 else none) else (if j = 1 then some 1431719214975 else none)) else
    (if j < 3 then (if j = 2 then some 2386275678591 else none) else (if j = 3 then some 2017041841663 else
    none))) else (if j < 6 then (if j < 5 then (if j = 4 then some 2918984867327 else none) else (if j = 5 then
    some 1550099251071 else none)) else (if j < 7 then (if j = 6 then some 2391912841087 else none) else (if j =
    7 then some 3466728388991 else none)))) else (if j < 12 then (if j < 10 then (if j < 9 then (if j = 8 then
    some 2030195179007 else none) else (if j = 9 then some 2977235467775 else none)) else (if j < 11 then (if j
    = 10 then some 2033835834455 else none) else (if j = 11 then some 949625027671 else none))) else (if j < 14
    then (if j < 13 then (if j = 12 then some 2858737990743 else none) else (if j = 13 then some 2046049124343
    else none)) else (if j < 15 then (if j = 14 then some 1008815513575 else none) else (if j = 15 then some
    2872830328823 else none))))) else (if j < 24 then (if j < 20 then (if j < 18 then (if j < 17 then (if j = 16
    then some 2076114886631 else none) else (if j = 17 then some 3398965370855 else none)) else (if j < 19 then
    (if j = 18 then some 2970540816887 else none) else (if j = 19 then some 2623857909335 else none))) else (if
    j < 22 then (if j < 21 then (if j = 20 then some 3518284928231 else none) else (if j = 21 then some
    2991210364919 else none)) else (if j < 23 then (if j = 22 then some 3036308512743 else none) else (if j = 23
    then some 1551743418239 else none)))) else (if j < 28 then (if j < 26 then (if j < 25 then (if j = 24 then
    some 2393557008255 else none) else (if j = 25 then some 2927206298879 else none)) else (if j < 27 then (if j
    = 26 then some 2630317080447 else none) else (if j = 27 then some 3472130670463 else none))) else (if j < 30
    then (if j < 29 then (if j = 28 then some 3584873544063 else none) else (if j = 29 then some 2046754290775
    else none)) else (if j < 31 then (if j = 30 then some 2978762194007 else none) else (if j = 31 then some
    2105944776679 else none)))))) else (if j < 48 then (if j < 40 then (if j < 36 then (if j < 34 then (if j <
    33 then (if j = 32 then some 3007886917623 else none) else (if j = 33 then some 3173244149735 else none))
    else (if j < 35 then (if j = 34 then some 3413762875367 else none) else (if j = 35 then some 3518989574119
    else none))) else (if j < 38 then (if j < 37 then (if j = 36 then some 3653341517031 else none) else (if j =
    37 then some 2631961247615 else none)) else (if j < 39 then (if j = 38 then some 3473774837631 else none)
    else (if j = 39 then some 3592154873727 else none)))) else (if j < 44 then (if j < 42 then (if j < 41 then
    (if j = 40 then some 2991680650327 else none) else (if j = 41 then some 3050871136231 else none)) else (if j
    < 43 then (if j = 42 then some 2033938595265 else none) else (if j = 43 then some 1551963619137 else none)))
    else (if j < 46 then (if j < 45 then (if j = 44 then some 2393777209153 else none) else (if j = 45 then some
    2927426499777 else none)) else (if j < 47 then (if j = 46 then some 2047091932609 else none) else (if j = 47
    then some 2979099835841 else none))))) else (if j < 56 then (if j < 52 then (if j < 50 then (if j < 49 then
    (if j = 48 then some 2632416329537 else none) else (if j = 49 then some 3474229919553 else none)) else (if j
    < 51 then (if j = 50 then some 2992253173185 else none) else (if j = 51 then some 2048736099777 else none)))
    else (if j < 54 then (if j < 53 then (if j = 52 then some 2995776388545 else none) else (if j = 53 then some
    460001793217 else none)) else (if j < 55 then (if j = 54 then some 2805053486273 else none) else (if j = 55
    then some 2617149062977 else none)))) else (if j < 60 then (if j < 58 then (if j < 57 then (if j = 56 then
    some 3338703568705 else none) else (if j = 57 then some 3030539269313 else none)) else (if j < 59 then (if j
    = 58 then some 2105108019649 else none) else (if j = 59 then some 3007050677697 else none))) else (if j < 62
    then (if j < 61 then (if j = 60 then some 2637818647745 else none) else (if j = 61 then some 3577342689089
    else none)) else (if j < 63 then (if j = 62 then some 3050269260225 else none) else (if j < 64 then (if j =
    63 then some 1559127544315 else none) else (if j = 64 then some 2942106563067 else none)))))))) else (if j <
    97 then (if j < 81 then (if j < 73 then (if j < 69 then (if j < 67 then (if j < 66 then (if j = 65 then some
    2633942990845 else none) else (if j = 66 then some 3475756580861 else none)) else (if j < 68 then (if j = 67
    then some 3047333261819 else none) else (if j = 68 then some 2654612640251 else none))) else (if j < 71 then
    (if j < 70 then (if j = 69 then some 3075518984699 else none) else (if j = 70 then some 3165713297915 else
    none)) else (if j < 72 then (if j = 71 then some 3346102374907 else none) else (if j = 72 then some
    3579104231421 else none)))) else (if j < 77 then (if j < 75 then (if j < 74 then (if j = 73 then some
    3178866635259 else none) else (if j = 74 then some 3479514796539 else none)) else (if j < 76 then (if j = 75
    then some 3644871143931 else none) else (if j = 76 then some 3591318041853 else none))) else (if j < 79 then
    (if j < 78 then (if j = 77 then some 2106752186817 else none) else (if j = 78 then some 3008694844865 else
    none)) else (if j < 80 then (if j = 79 then some 3187204897217 else none) else (if j = 80 then some
    3547982707137 else none))))) else (if j < 89 then (if j < 85 then (if j < 83 then (if j < 82 then (if j = 81
    then some 3659786088531 else none) else (if j = 82 then some 2639345373691 else none)) else (if j < 84 then
    (if j = 83 then some 3593901735933 else none) else (if j = 84 then some 3599538999803 else none))) else (if
    j < 87 then (if j < 86 then (if j = 85 then some 3051678546369 else none) else (if j = 86 then some
    2048838859863 else none)) else (if j < 88 then (if j = 87 then some 2995879148631 else none) else (if j = 88
    then some 1009725683799 else none)))) else (if j < 93 then (if j < 91 then (if j < 90 then (if j = 89 then
    some 2873741016151 else none) else (if j = 90 then some 2625707597399 else none)) else (if j < 92 then (if j
    = 91 then some 3039097731159 else none) else (if j = 92 then some 2106150297575 else none))) else (if j < 95
    then (if j < 94 then (if j = 93 then some 3008092438519 else none) else (if j = 94 then some 3173449670631
    else none)) else (if j < 96 then (if j = 95 then some 3413968396263 else none) else (if j = 96 then some
    3519195095015 else none)))))) else (if j < 113 then (if j < 105 then (if j < 101 then (if j < 99 then (if j
    < 98 then (if j = 97 then some 2638860934743 else none) else (if j = 98 then some 3585901223511 else none))
    else (if j < 100 then (if j = 99 then some 3051311538151 else none) else (if j = 100 then some 3188012294119
    else none))) else (if j < 103 then (if j < 102 then (if j = 101 then some 3548790104039 else none) else (if
    j = 102 then some 3654016802791 else none)) else (if j < 104 then (if j = 103 then some 3668109661415 else
    none) else (if j = 104 then some 1559215625409 else none)))) else (if j < 109 then (if j < 107 then (if j <
    106 then (if j = 105 then some 2942194644161 else none) else (if j = 106 then some 2634031136577 else none))
    else (if j < 108 then (if j = 107 then some 3475844726593 else none) else (if j = 108 then some
    3047421342913 else none))) else (if j < 111 then (if j < 110 then (if j = 109 then some 3592345714497 else
    none) else (if j = 110 then some 2656462328315 else none)) else (if j < 112 then (if j = 111 then some
    3077368672763 else none) else (if j = 112 then some 3182595371515 else none))))) else (if j < 121 then (if j
    < 117 then (if j < 115 then (if j < 114 then (if j = 113 then some 3483243532795 else none) else (if j = 114
    then some 3595986305021 else none)) else (if j < 116 then (if j = 115 then some 3195748708859 else none)
    else (if j = 116 then some 3616655954427 else none))) else (if j < 119 then (if j < 118 then (if j = 117
    then some 3646720831995 else none) else (if j = 118 then some 3659874169339 else none)) else (if j < 120
    then (if j = 119 then some 3676668162131 else none) else (if j = 120 then some 2106825586775 else none))))
    else (if j < 125 then (if j < 123 then (if j < 122 then (if j = 121 then some 3008768244823 else none) else
    (if j = 122 then some 3188217815015 else none)) else (if j < 124 then (if j = 123 then some 3548995624935
    else none) else (if j = 124 then some 3654222323687 else none))) else (if j < 127 then (if j < 126 then (if
    j = 125 then some 3669019828199 else none) else (if j = 126 then some 2639404094657 else none)) else (if j <
    128 then (if j = 127 then some 3593960521537 else none) else (if j < 129 then (if j = 128 then some
    3601359327739 else none) else (if j = 129 then some 3051722586199 else none)))))))))
  | 7 => (if j < 85 then (if j < 42 then (if j < 21 then (if j < 10 then (if j < 5 then (if j < 2 then (if j < 1
    then (if j = 0 then some 1424203004287 else none) else (if j = 1 then some 1475876993535 else none)) else
    (if j < 3 then (if j = 2 then some 1836653108735 else none) else (if j < 4 then (if j = 3 then some
    1429840166783 else none) else (if j = 4 then some 1542583040383 else none)))) else (if j < 7 then (if j < 6
    then (if j = 5 then some 2369364244863 else none) else (if j = 6 then some 1970065530367 else none)) else
    (if j < 8 then (if j = 7 then some 2383457181695 else none) else (if j < 9 then (if j = 8 then some
    2015162793471 else none) else (if j = 9 then some 2917105819135 else none))))) else (if j < 15 then (if j <
    12 then (if j < 11 then (if j = 10 then some 1973706185815 else none) else (if j = 11 then some 934592642135
    else none)) else (if j < 13 then (if j = 12 then some 948684980215 else none) else (if j < 14 then (if j =
    13 then some 993783128039 else none) else (if j = 14 then some 1775466184695 else none)))) else (if j < 18
    then (if j < 16 then (if j = 15 then some 2008468142583 else none) else (if j < 17 then (if j = 16 then some
    2850281732599 else none) else (if j = 17 then some 2075175359719 else none))) else (if j < 19 then (if j =
    18 then some 3398025843943 else none) else (if j < 20 then (if j = 19 then some 2029137690615 else none)
    else (if j = 20 then some 2855918895095 else none)))))) else (if j < 31 then (if j < 26 then (if j < 23 then
    (if j < 22 then (if j = 21 then some 2968661768695 else none) else (if j = 22 then some 1431484333951 else
    none)) else (if j < 24 then (if j = 23 then some 2386040797567 else none) else (if j < 25 then (if j = 24
    then some 1547985321855 else none) else (if j = 25 then some 2389798911871 else none)))) else (if j < 28
    then (if j < 27 then (if j = 26 then some 2622800869759 else none) else (if j = 27 then some 3404485096703
    else none)) else (if j < 29 then (if j = 28 then some 3449582074239 else none) else (if j < 30 then (if j =
    29 then some 2016689519703 else none) else (if j = 30 then some 2918632545367 else none))))) else (if j < 36
    then (if j < 33 then (if j < 32 then (if j = 31 then some 2045814243319 else none) else (if j = 32 then some
    1008580632551 else none)) else (if j < 34 then (if j = 33 then some 2872595447799 else none) else (if j < 35
    then (if j = 34 then some 2075880005607 else none) else (if j = 35 then some 3398730489831 else none))))
    else (if j < 39 then (if j < 37 then (if j = 36 then some 2970305935863 else none) else (if j < 38 then (if
    j = 37 then some 3172304622823 else none) else (if j = 38 then some 3412823348455 else none))) else (if j <
    40 then (if j = 39 then some 3516170999015 else none) else (if j < 41 then (if j = 40 then some
    2974064050167 else none) else (if j = 41 then some 1549629489023 else none))))))) else (if j < 63 then (if j
    < 52 then (if j < 47 then (if j < 44 then (if j < 43 then (if j = 42 then some 2391443079039 else none) else
    (if j = 43 then some 3466258626943 else none)) else (if j < 45 then (if j = 44 then some 3517932616191 else
    none) else (if j < 46 then (if j = 45 then some 2630082199423 else none) else (if j = 46 then some
    3471895789439 else none)))) else (if j < 49 then (if j < 48 then (if j = 47 then some 3584638663039 else
    none) else (if j = 48 then some 2029607976023 else none)) else (if j < 50 then (if j = 49 then some
    2976648264791 else none) else (if j < 51 then (if j = 50 then some 2990740602871 else none) else (if j = 51
    then some 3035838750695 else none))))) else (if j < 57 then (if j < 54 then (if j < 53 then (if j = 52 then
    some 1973808946625 else none) else (if j = 53 then some 1431704534849 else none)) else (if j < 55 then (if j
    = 54 then some 2386260998465 else none) else (if j < 56 then (if j = 55 then some 2017027161537 else none)
    else (if j = 56 then some 2918970187201 else none)))) else (if j < 60 then (if j < 58 then (if j = 57 then
    some 1550084570945 else none) else (if j < 59 then (if j = 58 then some 2391898160961 else none) else (if j
    = 59 then some 3466713708865 else none))) else (if j < 61 then (if j = 60 then some 2030180498881 else none)
    else (if j < 62 then (if j = 61 then some 2977220787649 else none) else (if j = 62 then some 2033703714241
    else none)))))) else (if j < 74 then (if j < 68 then (if j < 65 then (if j < 64 then (if j = 63 then some
    452485545793 else none) else (if j = 64 then some 2256371810113 else none)) else (if j < 66 then (if j = 65
    then some 2790021100737 else none) else (if j < 67 then (if j = 66 then some 2044978003393 else none) else
    (if j = 67 then some 2961953521089 else none)))) else (if j < 71 then (if j < 69 then (if j = 68 then some
    2615270014785 else none) else (if j < 70 then (if j = 69 then some 3336824520513 else none) else (if j = 70
    then some 2990139243969 else none))) else (if j < 72 then (if j = 71 then some 1551611232253 else none) else
    (if j < 73 then (if j = 72 then some 2393424822269 else none) else (if j = 73 then some 2927074177531 else
    none))))) else (if j < 79 then (if j < 76 then (if j < 75 then (if j = 74 then some 459884351995 else none)
    else (if j = 75 then some 2804936045051 else none)) else (if j < 77 then (if j = 76 then some 2617031557117
    else none) else (if j < 78 then (if j = 77 then some 3338586062845 else none) else (if j = 78 then some
    3030421828091 else none)))) else (if j < 82 then (if j < 80 then (if j = 79 then some 1555369447931 else
    none) else (if j < 81 then (if j = 80 then some 2938348466683 else none) else (if j = 81 then some
    3163834249723 else none))) else (if j < 83 then (if j = 82 then some 3344223326715 else none) else (if j <
    84 then (if j = 83 then some 3441933713405 else none) else (if j = 84 then some 2629245367549 else
    none)))))))) else (if j < 128 then (if j < 106 then (if j < 95 then (if j < 90 then (if j < 87 then (if j <
    86 then (if j = 85 then some 3471058957565 else none) else (if j = 86 then some 3576285656317 else none))
    else (if j < 88 then (if j = 87 then some 3041696117243 else none) else (if j < 89 then (if j = 88 then some
    2046622170561 else none) else (if j = 89 then some 2978630073793 else none)))) else (if j < 92 then (if j <
    91 then (if j = 90 then some 2104873138625 else none) else (if j = 91 then some 3006815796673 else none))
    else (if j < 93 then (if j = 92 then some 3178749194323 else none) else (if j < 94 then (if j = 93 then some
    3479397355603 else none) else (if j = 94 then some 3644753702995 else none))))) else (if j < 100 then (if j
    < 97 then (if j < 96 then (if j = 95 then some 2631829061629 else none) else (if j = 96 then some
    3473642651645 else none)) else (if j < 98 then (if j = 97 then some 2637466325499 else none) else (if j < 99
    then (if j = 98 then some 3576990302205 else none) else (if j = 99 then some 3591083160829 else none))))
    else (if j < 103 then (if j < 101 then (if j = 100 then some 2991548530113 else none) else (if j < 102 then
    (if j = 101 then some 3049799498177 else none) else (if j = 102 then some 2033806474327 else none))) else
    (if j < 104 then (if j = 103 then some 949595667543 else none) else (if j < 105 then (if j = 104 then some
    2858708630615 else none) else (if j = 105 then some 2046019764215 else none)))))) else (if j < 117 then (if
    j < 111 then (if j < 108 then (if j < 107 then (if j = 106 then some 1008786153447 else none) else (if j =
    107 then some 2872800968695 else none)) else (if j < 109 then (if j = 108 then some 2076085526503 else none)
    else (if j < 110 then (if j = 109 then some 3398936010727 else none) else (if j = 110 then some
    2970511456759 else none)))) else (if j < 114 then (if j < 112 then (if j = 111 then some 2623828549207 else
    none) else (if j < 113 then (if j = 112 then some 3518255568103 else none) else (if j = 113 then some
    2991181004791 else none))) else (if j < 115 then (if j = 114 then some 3036279152615 else none) else (if j <
    116 then (if j = 115 then some 2105680535527 else none) else (if j = 116 then some 3007622676471 else
    none))))) else (if j < 122 then (if j < 119 then (if j < 118 then (if j = 117 then some 3172979908583 else
    none) else (if j = 118 then some 3413498634215 else none)) else (if j < 120 then (if j = 119 then some
    3518725332967 else none) else (if j < 121 then (if j = 120 then some 3187072767207 else none) else (if j =
    121 then some 3547850577127 else none)))) else (if j < 125 then (if j < 123 then (if j = 122 then some
    3645561110103 else none) else (if j < 124 then (if j = 123 then some 3651198227687 else none) else (if j =
    124 then some 3050606895079 else none))) else (if j < 126 then (if j = 125 then some 1551699377985 else
    none) else (if j < 127 then (if j = 126 then some 2393512968001 else none) else (if j = 127 then some
    2927162258625 else none))))))) else (if j < 149 then (if j < 138 then (if j < 133 then (if j < 130 then (if
    j < 129 then (if j = 128 then some 2630273040193 else none) else (if j = 129 then some 3472086630209 else
    none)) else (if j < 131 then (if j = 130 then some 3584829503809 else none) else (if j < 132 then (if j =
    131 then some 1559098184187 else none) else (if j = 132 then some 2942077202939 else none)))) else (if j <
    135 then (if j < 134 then (if j = 133 then some 2633913630717 else none) else (if j = 134 then some
    3475727220733 else none)) else (if j < 136 then (if j = 135 then some 3047303901691 else none) else (if j <
    137 then (if j = 136 then some 2654583280123 else none) else (if j = 137 then some 3075489624571 else
    none))))) else (if j < 143 then (if j < 140 then (if j < 139 then (if j = 138 then some 3165683937787 else
    none) else (if j = 139 then some 3346073014779 else none)) else (if j < 141 then (if j = 140 then some
    3579074871293 else none) else (if j < 142 then (if j = 141 then some 3178837275131 else none) else (if j =
    142 then some 3479485436411 else none)))) else (if j < 146 then (if j < 144 then (if j = 143 then some
    3644841783803 else none) else (if j < 145 then (if j = 144 then some 3591288681725 else none) else (if j =
    145 then some 3195631267923 else none))) else (if j < 147 then (if j = 146 then some 3616538513491 else
    none) else (if j < 148 then (if j = 147 then some 3646603391059 else none) else (if j = 148 then some
    3659521847379 else none)))))) else (if j < 160 then (if j < 154 then (if j < 151 then (if j < 150 then (if j
    = 149 then some 3591758446589 else none) else (if j = 150 then some 2046695570519 else none)) else (if j <
    152 then (if j = 151 then some 2978703473751 else none) else (if j < 153 then (if j = 152 then some
    2105886056423 else none) else (if j = 153 then some 3007828197367 else none)))) else (if j < 157 then (if j
    < 155 then (if j = 154 then some 3173185429479 else none) else (if j < 156 then (if j = 155 then some
    3413704155111 else none) else (if j = 156 then some 3518930853863 else none))) else (if j < 158 then (if j =
    157 then some 3653282796775 else none) else (if j < 159 then (if j = 158 then some 3659742049535 else none)
    else (if j = 159 then some 3187982933991 else none))))) else (if j < 165 then (if j < 162 then (if j < 161
    then (if j = 160 then some 3548760743911 else none) else (if j = 161 then some 3653987442663 else none))
    else (if j < 163 then (if j = 162 then some 3668080301287 else none) else (if j < 164 then (if j = 163 then
    some 2631887847233 else none) else (if j = 164 then some 3473701437249 else none)))) else (if j < 168 then
    (if j < 166 then (if j = 165 then some 3592081473345 else none) else (if j < 167 then (if j = 166 then some
    2639286653435 else none) else (if j = 167 then some 3593843015677 else none))) else (if j < 169 then (if j =
    168 then some 3599480279547 else none) else (if j < 170 then (if j = 169 then some 2991592569943 else none)
    else (if j = 170 then some 3050783055847 else none)))))))))
  | 8 => (if j < 117 then (if j < 58 then (if j < 29 then (if j < 14 then (if j < 7 then (if j < 3 then (if j <
    1 then (if j = 0 then some 1355617909247 else none) else (if j < 2 then (if j = 1 then some 1362194593023
    else none) else (if j = 2 then some 1407291570559 else none))) else (if j < 5 then (if j < 4 then (if j = 3
    then some 1421384507391 else none) else (if j = 4 then some 1473997945343 else none)) else (if j < 6 then
    (if j = 5 then some 1834774060543 else none) else (if j = 6 then some 1947517550591 else none)))) else (if j
    < 10 then (if j < 8 then (if j = 7 then some 2368424796159 else none) else (if j < 9 then (if j = 8 then
    some 874462993495 else none) else (if j = 9 then some 813393510391 else none))) else (if j < 12 then (if j <
    11 then (if j = 10 then some 926136383991 else none) else (if j = 11 then some 1767949974007 else none))
    else (if j < 13 then (if j = 12 then some 992843601127 else none) else (if j = 13 then some 1774526657783
    else none))))) else (if j < 21 then (if j < 17 then (if j < 15 then (if j = 14 then some 1969008041975 else
    none) else (if j < 16 then (if j = 15 then some 931773546487 else none) else (if j = 16 then some
    2006589094391 else none))) else (if j < 19 then (if j < 18 then (if j = 17 then some 2848402684407 else
    none) else (if j = 18 then some 1423968123263 else none)) else (if j < 20 then (if j = 19 then some
    1427726237567 else none) else (if j = 20 then some 999302853887 else none)))) else (if j < 25 then (if j <
    23 then (if j < 22 then (if j = 21 then some 2322153338111 else none) else (if j = 22 then some
    1525436725631 else none)) else (if j < 24 then (if j = 23 then some 3389452711167 else none) else (if j = 24
    then some 2352217930111 else none))) else (if j < 27 then (if j < 26 then (if j = 25 then some 2381343252479
    else none) else (if j = 26 then some 1475524671575 else none)) else (if j < 28 then (if j = 27 then some
    1836300786775 else none) else (if j = 28 then some 948450099191 else none)))))) else (if j < 43 then (if j <
    36 then (if j < 32 then (if j < 30 then (if j = 29 then some 993548247015 else none) else (if j < 31 then
    (if j = 30 then some 1775231303671 else none) else (if j = 31 then some 2008233261559 else none))) else (if
    j < 34 then (if j < 33 then (if j = 32 then some 2850046851575 else none) else (if j = 33 then some
    1007641105639 else none)) else (if j < 35 then (if j = 34 then some 2871655920887 else none) else (if j = 35
    then some 3390274797143 else none)))) else (if j < 39 then (if j < 37 then (if j = 36 then some
    2073061430503 else none) else (if j < 38 then (if j = 37 then some 3395911914727 else none) else (if j = 38
    then some 2011991375863 else none))) else (if j < 41 then (if j < 40 then (if j = 39 then some 2913934401527
    else none) else (if j = 40 then some 2966547839479 else none)) else (if j < 42 then (if j = 41 then some
    1429370404735 else none) else (if j = 42 then some 1542113278335 else none))))) else (if j < 50 then (if j <
    46 then (if j < 44 then (if j = 43 then some 2368894482815 else none) else (if j < 45 then (if j = 44 then
    some 2074823047679 else none) else (if j = 45 then some 3397673531903 else none))) else (if j < 48 then (if
    j < 47 then (if j = 46 then some 1547750440831 else none) else (if j = 47 then some 2389564030847 else
    none)) else (if j < 49 then (if j = 48 then some 2622565988735 else none) else (if j = 49 then some
    3404250215679 else none)))) else (if j < 54 then (if j < 52 then (if j < 51 then (if j = 50 then some
    3449347193215 else none) else (if j = 51 then some 3463440130047 else none)) else (if j < 53 then (if j = 52
    then some 3516053567999 else none) else (if j = 53 then some 1969478327383 else none))) else (if j < 56 then
    (if j < 55 then (if j = 54 then some 2382869978711 else none) else (if j = 55 then some 2014575590487 else
    none)) else (if j < 57 then (if j = 56 then some 2916518616151 else none) else (if j = 57 then some
    2028667928567 else none))))))) else (if j < 87 then (if j < 72 then (if j < 65 then (if j < 61 then (if j <
    59 then (if j = 58 then some 2855449133047 else none) else (if j < 60 then (if j = 59 then some
    2968192006647 else none) else (if j = 60 then some 3034899223783 else none))) else (if j < 63 then (if j <
    62 then (if j = 61 then some 2973829169143 else none) else (if j = 62 then some 1424188324161 else none))
    else (if j < 64 then (if j = 63 then some 1475862313409 else none) else (if j = 64 then some 1836638428609
    else none)))) else (if j < 68 then (if j < 66 then (if j = 65 then some 1429825486657 else none) else (if j
    < 67 then (if j = 66 then some 1542568360257 else none) else (if j = 67 then some 2369349564737 else none)))
    else (if j < 70 then (if j < 69 then (if j = 68 then some 1970050850241 else none) else (if j = 69 then some
    2383442501569 else none)) else (if j < 71 then (if j = 70 then some 2015148113345 else none) else (if j = 71
    then some 2917091139009 else none))))) else (if j < 79 then (if j < 75 then (if j < 73 then (if j = 72 then
    some 1973574065601 else none) else (if j < 74 then (if j = 73 then some 332226461505 else none) else (if j =
    74 then some 2248855599425 else none))) else (if j < 77 then (if j < 76 then (if j = 75 then some
    1999880846785 else none) else (if j = 76 then some 2781564788161 else none)) else (if j < 78 then (if j = 77
    then some 450606497601 else none) else (if j = 78 then some 2254492761921 else none)))) else (if j < 83 then
    (if j < 81 then (if j < 80 then (if j = 79 then some 3329308309825 else none) else (if j = 80 then some
    2028066569665 else none)) else (if j < 82 then (if j = 81 then some 2960074472897 else none) else (if j = 82
    then some 1431352147965 else none))) else (if j < 85 then (if j < 84 then (if j = 83 then some 2385908611581
    else none) else (if j = 84 then some 452368039933 else none)) else (if j < 86 then (if j = 85 then some
    2256254304253 else none) else (if j = 86 then some 2789903659515 else none)))))) else (if j < 102 then (if j
    < 94 then (if j < 90 then (if j < 88 then (if j = 87 then some 458005303803 else none) else (if j < 89 then
    (if j = 88 then some 2803056996859 else none) else (if j = 89 then some 1517788364797 else none))) else (if
    j < 92 then (if j < 91 then (if j = 90 then some 3321674629117 else none) else (if j = 91 then some
    2893251310075 else none)) else (if j < 93 then (if j = 92 then some 1546913608957 else none) else (if j = 93
    then some 2388727198973 else none)))) else (if j < 98 then (if j < 96 then (if j < 95 then (if j = 94 then
    some 2614212982013 else none) else (if j = 95 then some 3335767487741 else none)) else (if j < 97 then (if j
    = 96 then some 3440994186493 else none) else (if j = 97 then some 2921437032955 else none))) else (if j <
    100 then (if j < 99 then (if j = 98 then some 3026663731707 else none) else (if j = 99 then some
    2016557399489 else none)) else (if j < 101 then (if j = 100 then some 2918500425153 else none) else (if j =
    101 then some 2044743122369 else none))))) else (if j < 109 then (if j < 105 then (if j < 103 then (if j =
    102 then some 2961718640065 else none) else (if j < 104 then (if j = 103 then some 1555252006995 else none)
    else (if j = 104 then some 2938231025747 else none))) else (if j < 107 then (if j < 106 then (if j = 105
    then some 3163716808787 else none) else (if j = 106 then some 3344105885779 else none)) else (if j < 108
    then (if j = 107 then some 3441816272469 else none) else (if j = 108 then some 2972992929217 else none))))
    else (if j < 113 then (if j < 111 then (if j < 110 then (if j = 109 then some 1549497303037 else none) else
    (if j = 110 then some 2391310893053 else none)) else (if j < 112 then (if j = 111 then some 3466126440957
    else none) else (if j = 112 then some 2614917627901 else none))) else (if j < 115 then (if j < 114 then (if
    j = 113 then some 3336472133629 else none) else (if j = 114 then some 2629010486525 else none)) else (if j <
    116 then (if j = 115 then some 3470824076541 else none) else (if j = 116 then some 3576050775293 else
    none)))))))) else (if j < 175 then (if j < 146 then (if j < 131 then (if j < 124 then (if j < 120 then (if j
    < 118 then (if j = 117 then some 2029475855809 else none) else (if j < 119 then (if j = 118 then some
    2976516144577 else none) else (if j = 119 then some 2989669481921 else none))) else (if j < 122 then (if j <
    121 then (if j = 120 then some 3041343795283 else none) else (if j = 121 then some 1973676825687 else none))
    else (if j < 123 then (if j = 122 then some 934563282007 else none) else (if j = 123 then some 948655620087
    else none)))) else (if j < 127 then (if j < 125 then (if j = 124 then some 993753767911 else none) else (if
    j < 126 then (if j = 125 then some 1775436824567 else none) else (if j = 126 then some 2008438782455 else
    none))) else (if j < 129 then (if j < 128 then (if j = 127 then some 2850252372471 else none) else (if j =
    128 then some 2075145999591 else none)) else (if j < 130 then (if j = 129 then some 3397996483815 else none)
    else (if j = 130 then some 2029108330487 else none))))) else (if j < 138 then (if j < 134 then (if j < 132
    then (if j = 131 then some 2855889534967 else none) else (if j < 133 then (if j = 132 then some
    2968632408567 else none) else (if j = 133 then some 2045550002167 else none))) else (if j < 136 then (if j <
    135 then (if j = 134 then some 1008316391399 else none) else (if j = 135 then some 2872331206647 else none))
    else (if j < 137 then (if j = 136 then some 2075615764455 else none) else (if j = 137 then some
    3398466248679 else none)))) else (if j < 142 then (if j < 140 then (if j < 139 then (if j = 138 then some
    2970041694711 else none) else (if j = 139 then some 2104741008615 else none)) else (if j < 141 then (if j =
    140 then some 3006683149559 else none) else (if j = 141 then some 3164524215895 else none))) else (if j <
    144 then (if j < 143 then (if j = 142 then some 3344913292887 else none) else (if j = 143 then some
    3510269640279 else none)) else (if j < 145 then (if j = 144 then some 3170161333479 else none) else (if j =
    145 then some 3410680059111 else none)))))) else (if j < 160 then (if j < 153 then (if j < 149 then (if j <
    147 then (if j = 146 then some 3643682061911 else none) else (if j < 148 then (if j = 147 then some
    3514027709671 else none) else (if j = 148 then some 3517668375039 else none))) else (if j < 151 then (if j <
    150 then (if j = 149 then some 2990476361719 else none) else (if j = 150 then some 3035574509543 else none))
    else (if j < 152 then (if j = 151 then some 3049667368167 else none) else (if j = 152 then some
    1431440293697 else none)))) else (if j < 156 then (if j < 154 then (if j = 153 then some 2385996757313 else
    none) else (if j < 155 then (if j = 154 then some 1547941281601 else none) else (if j = 155 then some
    2389754871617 else none))) else (if j < 158 then (if j < 157 then (if j = 156 then some 2622756829505 else
    none) else (if j = 157 then some 3404441056449 else none)) else (if j < 159 then (if j = 158 then some
    3449538033985 else none) else (if j = 159 then some 1551581872125 else none))))) else (if j < 167 then (if j
    < 163 then (if j < 161 then (if j = 160 then some 2393395462141 else none) else (if j < 162 then (if j = 161
    then some 2927044817403 else none) else (if j = 162 then some 459854991867 else none))) else (if j < 165
    then (if j < 164 then (if j = 163 then some 2804906684923 else none) else (if j = 164 then some
    2617002196989 else none)) else (if j < 166 then (if j = 165 then some 3338556702717 else none) else (if j =
    166 then some 3030392467963 else none)))) else (if j < 171 then (if j < 169 then (if j < 168 then (if j =
    167 then some 1555340087803 else none) else (if j = 168 then some 2938319106555 else none)) else (if j < 170
    then (if j = 169 then some 3163804889595 else none) else (if j = 170 then some 3344193966587 else none)))
    else (if j < 173 then (if j < 172 then (if j = 171 then some 3441904353277 else none) else (if j = 172 then
    some 2629216007421 else none)) else (if j < 174 then (if j = 173 then some 3471029597437 else none) else (if
    j = 174 then some 3576256296189 else none))))))) else (if j < 204 then (if j < 189 then (if j < 182 then (if
    j < 178 then (if j < 176 then (if j = 175 then some 3041666757115 else none) else (if j < 177 then (if j =
    176 then some 2654465839187 else none) else (if j = 177 then some 3075372183635 else none))) else (if j <
    180 then (if j < 179 then (if j = 178 then some 3165566496851 else none) else (if j = 179 then some
    3345955573843 else none)) else (if j < 181 then (if j = 180 then some 3578957430357 else none) else (if j =
    181 then some 3643784822721 else none)))) else (if j < 185 then (if j < 183 then (if j = 182 then some
    3178484953171 else none) else (if j < 184 then (if j = 183 then some 3479133114451 else none) else (if j =
    184 then some 3644489461843 else none))) else (if j < 187 then (if j < 186 then (if j = 185 then some
    2629685772285 else none) else (if j = 186 then some 3471499362301 else none)) else (if j < 188 then (if j =
    187 then some 3584242235901 else none) else (if j = 188 then some 3590818919677 else none))))) else (if j <
    196 then (if j < 192 then (if j < 190 then (if j = 189 then some 2016630799447 else none) else (if j < 191
    then (if j = 190 then some 2918573825111 else none) else (if j = 191 then some 2045755523063 else none)))
    else (if j < 194 then (if j < 193 then (if j = 192 then some 1008521912295 else none) else (if j = 193 then
    some 2872536727543 else none)) else (if j < 195 then (if j = 194 then some 2075821285351 else none) else (if
    j = 195 then some 3398671769575 else none)))) else (if j < 200 then (if j < 198 then (if j < 197 then (if j
    = 196 then some 2970247215607 else none) else (if j = 197 then some 3172245902567 else none)) else (if j <
    199 then (if j = 198 then some 3412764628199 else none) else (if j = 199 then some 3516112278759 else
    none))) else (if j < 202 then (if j < 201 then (if j = 200 then some 2974005329911 else none) else (if j =
    201 then some 3178705155327 else none)) else (if j < 203 then (if j = 202 then some 3479353316607 else none)
    else (if j = 203 then some 3644709663999 else none)))))) else (if j < 219 then (if j < 211 then (if j < 207
    then (if j < 205 then (if j = 204 then some 2105651175399 else none) else (if j < 206 then (if j = 205 then
    some 3007593316343 else none) else (if j = 206 then some 3172950548455 else none))) else (if j < 209 then
    (if j < 208 then (if j = 207 then some 3413469274087 else none) else (if j = 208 then some 3518695972839
    else none)) else (if j < 210 then (if j = 209 then some 3187043407079 else none) else (if j = 210 then some
    3547821216999 else none)))) else (if j < 215 then (if j < 213 then (if j < 212 then (if j = 211 then some
    3645531749975 else none) else (if j = 212 then some 3651168867559 else none)) else (if j < 214 then (if j =
    213 then some 3652930484735 else none) else (if j = 214 then some 3659507168511 else none))) else (if j <
    217 then (if j < 216 then (if j = 215 then some 1549556088641 else none) else (if j = 216 then some
    2391369678657 else none)) else (if j < 218 then (if j = 217 then some 3466185226561 else none) else (if j =
    218 then some 3517859215809 else none))))) else (if j < 226 then (if j < 222 then (if j < 220 then (if j =
    219 then some 2630008799041 else none) else (if j < 221 then (if j = 220 then some 3471822389057 else none)
    else (if j = 221 then some 3584565262657 else none))) else (if j < 224 then (if j < 223 then (if j = 222
    then some 2631770341373 else none) else (if j = 223 then some 3473583931389 else none)) else (if j < 225
    then (if j = 224 then some 2637407605243 else none) else (if j = 225 then some 3576931581949 else none))))
    else (if j < 230 then (if j < 228 then (if j < 227 then (if j = 226 then some 3591024440573 else none) else
    (if j = 227 then some 3599362838611 else none)) else (if j < 229 then (if j = 228 then some 3591729086461
    else none) else (if j = 229 then some 2029519895639 else none))) else (if j < 232 then (if j < 231 then (if
    j = 230 then some 2976560184407 else none) else (if j = 231 then some 2990652522487 else none)) else (if j <
    233 then (if j = 232 then some 3035750670311 else none) else (if j = 233 then some 3050548174823 else
    none)))))))))
  | 9 => (if j < 150 then (if j < 75 then (if j < 37 then (if j < 18 then (if j < 9 then (if j < 4 then (if j <
    2 then (if j < 1 then (if j = 0 then some 1347162207487 else none) else (if j = 1 then some 1353738861055
    else none)) else (if j < 3 then (if j = 2 then some 1406352121855 else none) else (if j = 3 then some
    1827258466303 else none))) else (if j < 6 then (if j < 5 then (if j = 4 then some 805877299703 else none)
    else (if j = 5 then some 812453983479 else none)) else (if j < 7 then (if j = 6 then some 1759494272247 else
    none) else (if j < 8 then (if j = 7 then some 871643897847 else none) else (if j = 8 then some 924257335799
    else none))))) else (if j < 13 then (if j < 11 then (if j < 10 then (if j = 9 then some 1766070925815 else
    none) else (if j = 10 then some 1938943270903 else none)) else (if j < 12 then (if j = 11 then some
    879043769599 else none) else (if j = 12 then some 984270468351 else none))) else (if j < 15 then (if j < 14
    then (if j = 13 then some 1224789193983 else none) else (if j = 14 then some 1390145255807 else none)) else
    (if j < 16 then (if j = 15 then some 2292088567039 else none) else (if j < 17 then (if j = 16 then some
    1419270578175 else none) else (if j = 17 then some 2351278481407 else none)))))) else (if j < 27 then (if j
    < 22 then (if j < 20 then (if j < 19 then (if j = 18 then some 1355265587287 else none) else (if j = 19 then
    some 813158629367 else none)) else (if j < 21 then (if j = 20 then some 925901502967 else none) else (if j =
    21 then some 1767715092983 else none))) else (if j < 24 then (if j < 23 then (if j = 22 then some
    947510572279 else none) else (if j = 23 then some 985092554327 else none)) else (if j < 25 then (if j = 24
    then some 2841591149815 else none) else (if j < 26 then (if j = 25 then some 990729671911 else none) else
    (if j = 26 then some 1772412728567 else none))))) else (if j < 32 then (if j < 29 then (if j < 28 then (if j
    = 27 then some 3388395748951 else none) else (if j = 28 then some 1470827044839 else none)) else (if j < 30
    then (if j = 29 then some 1831602642935 else none) else (if j < 31 then (if j = 30 then some 2004475165175
    else none) else (if j = 31 then some 2846288755191 else none)))) else (if j < 34 then (if j < 33 then (if j
    = 32 then some 2898902015991 else none) else (if j = 33 then some 1361724830975 else none)) else (if j < 35
    then (if j = 34 then some 1406821808511 else none) else (if j < 36 then (if j = 35 then some 992491289087
    else none) else (if j = 36 then some 1774174862847 else none))))))) else (if j < 56 then (if j < 46 then (if
    j < 41 then (if j < 39 then (if j < 38 then (if j = 37 then some 1427491356543 else none) else (if j = 38
    then some 999067972863 else none)) else (if j < 40 then (if j = 39 then some 2321918457087 else none) else
    (if j = 40 then some 1525201844607 else none))) else (if j < 43 then (if j < 42 then (if j = 41 then some
    3389217830143 else none) else (if j = 42 then some 2351983049087 else none)) else (if j < 44 then (if j = 43
    then some 1539294781439 else none) else (if j < 45 then (if j = 44 then some 2072943999487 else none) else
    (if j = 45 then some 3395794483711 else none))))) else (if j < 51 then (if j < 48 then (if j < 47 then (if j
    = 46 then some 3448407744511 else none) else (if j = 47 then some 2364196937727 else none)) else (if j < 49
    then (if j = 48 then some 1420797304407 else none) else (if j < 50 then (if j = 49 then some 1473410742359
    else none) else (if j = 50 then some 1834186857559 else none)))) else (if j < 53 then (if j < 52 then (if j
    = 51 then some 1946930347607 else none) else (if j = 52 then some 2367837593175 else none)) else (if j < 54
    then (if j = 53 then some 1968538279927 else none) else (if j < 55 then (if j = 54 then some 931303784439
    else none) else (if j = 55 then some 2006119332343 else none)))))) else (if j < 65 then (if j < 60 then (if
    j < 58 then (if j < 57 then (if j = 56 then some 2847932922359 else none) else (if j = 57 then some
    2380990930519 else none)) else (if j < 59 then (if j = 58 then some 2854509606135 else none) else (if j = 59
    then some 2011756494839 else none))) else (if j < 62 then (if j < 61 then (if j = 60 then some 2913699520503
    else none) else (if j = 61 then some 2966312958455 else none)) else (if j < 63 then (if j = 62 then some
    1355603229121 else none) else (if j < 64 then (if j = 63 then some 1362179912897 else none) else (if j = 64
    then some 1407276890433 else none))))) else (if j < 70 then (if j < 67 then (if j < 66 then (if j = 65 then
    some 1421369827265 else none) else (if j = 66 then some 1473983265217 else none)) else (if j < 68 then (if j
    = 67 then some 1834759380417 else none) else (if j < 69 then (if j = 68 then some 1947502870465 else none)
    else (if j = 69 then some 2368410116033 else none)))) else (if j < 72 then (if j < 71 then (if j = 70 then
    some 324710250817 else none) else (if j = 71 then some 376384240065 else none)) else (if j < 73 then (if j =
    72 then some 1699233029569 else none) else (if j < 74 then (if j = 73 then some 330347413313 else none) else
    (if j = 74 then some 443090286913 else none)))))))) else (if j < 112 then (if j < 93 then (if j < 84 then
    (if j < 79 then (if j < 77 then (if j < 76 then (if j = 75 then some 2231944165697 else none) else (if j =
    76 then some 1967936921025 else none)) else (if j < 78 then (if j = 77 then some 2246037102529 else none)
    else (if j = 78 then some 1998001798593 else none))) else (if j < 81 then (if j < 80 then (if j = 79 then
    some 2779685739969 else none) else (if j = 80 then some 1423835937277 else none)) else (if j < 82 then (if j
    = 81 then some 332108955645 else none) else (if j < 83 then (if j = 82 then some 2248738093565 else none)
    else (if j = 83 then some 435456606205 else none))))) else (if j < 88 then (if j < 86 then (if j < 85 then
    (if j = 84 then some 1157011111933 else none) else (if j = 85 then some 2772992225787 else none)) else (if j
    < 87 then (if j = 86 then some 1426654524669 else none) else (if j = 87 then some 449549464829 else none)))
    else (if j < 90 then (if j < 89 then (if j = 88 then some 2253435729149 else none) else (if j = 89 then some
    1516848837885 else none)) else (if j < 91 then (if j = 90 then some 3320735102205 else none) else (if j < 92
    then (if j = 91 then some 2343630042365 else none) else (if j = 92 then some 2380271467005 else none))))))
    else (if j < 102 then (if j < 97 then (if j < 95 then (if j < 94 then (if j = 93 then some 2786145563131
    else none) else (if j = 94 then some 2891372261883 else none)) else (if j < 96 then (if j = 95 then some
    1475392551361 else none) else (if j = 96 then some 1836168666561 else none))) else (if j < 99 then (if j <
    98 then (if j = 97 then some 1999645965761 else none) else (if j = 98 then some 2781329907137 else none))
    else (if j < 100 then (if j = 99 then some 457887862867 else none) else (if j < 101 then (if j = 100 then
    some 2802939555923 else none) else (if j = 101 then some 1517670923861 else none))))) else (if j < 107 then
    (if j < 104 then (if j < 103 then (if j = 102 then some 3321557188181 else none) else (if j = 103 then some
    2893133869139 else none)) else (if j < 105 then (if j = 104 then some 3439937224277 else none) else (if j <
    106 then (if j = 105 then some 2010920254913 else none) else (if j = 106 then some 2912863280577 else
    none)))) else (if j < 109 then (if j < 108 then (if j = 107 then some 2957960543681 else none) else (if j =
    108 then some 1429238218749 else none)) else (if j < 110 then (if j = 109 then some 1541981092349 else none)
    else (if j < 111 then (if j = 110 then some 2368762296829 else none) else (if j = 111 then some 450254110717
    else none))))))) else (if j < 131 then (if j < 121 then (if j < 116 then (if j < 114 then (if j < 113 then
    (if j = 112 then some 2254140375037 else none) else (if j = 113 then some 3328955922941 else none)) else (if
    j < 115 then (if j = 114 then some 1546678727933 else none) else (if j = 115 then some 2388492317949 else
    none))) else (if j < 118 then (if j < 117 then (if j = 116 then some 2613978100989 else none) else (if j =
    117 then some 3335532606717 else none)) else (if j < 119 then (if j = 118 then some 3440759305469 else none)
    else (if j < 120 then (if j = 119 then some 3462368344573 else none) else (if j = 120 then some
    1969346207169 else none))))) else (if j < 126 then (if j < 123 then (if j < 122 then (if j = 121 then some
    2382737858497 else none) else (if j = 122 then some 2014443470273 else none)) else (if j < 124 then (if j =
    123 then some 2916386495937 else none) else (if j < 125 then (if j = 124 then some 2027596807617 else none)
    else (if j = 125 then some 2959604710849 else none)))) else (if j < 128 then (if j < 127 then (if j = 126
    then some 2921084710995 else none) else (if j = 127 then some 3026311409747 else none)) else (if j < 129
    then (if j = 128 then some 2972758048193 else none) else (if j < 130 then (if j = 129 then some 874433633367
    else none) else (if j = 130 then some 813364150263 else none)))))) else (if j < 140 then (if j < 135 then
    (if j < 133 then (if j < 132 then (if j = 131 then some 926107023863 else none) else (if j = 132 then some
    1767920613879 else none)) else (if j < 134 then (if j = 133 then some 992814240999 else none) else (if j =
    134 then some 1774497297655 else none))) else (if j < 137 then (if j < 136 then (if j = 135 then some
    1968978681847 else none) else (if j = 136 then some 931744186359 else none)) else (if j < 138 then (if j =
    137 then some 2006559734263 else none) else (if j < 139 then (if j = 138 then some 2848373324279 else none)
    else (if j = 139 then some 948185858039 else none))))) else (if j < 145 then (if j < 142 then (if j < 141
    then (if j = 140 then some 993284005863 else none) else (if j = 141 then some 1774967062519 else none)) else
    (if j < 143 then (if j = 142 then some 2007969020407 else none) else (if j < 144 then (if j = 143 then some
    2849782610423 else none) else (if j = 144 then some 2044610475255 else none)))) else (if j < 147 then (if j
    < 146 then (if j = 145 then some 458695269975 else none) else (if j = 146 then some 2803746963031 else
    none)) else (if j < 148 then (if j = 147 then some 2067160071767 else none) else (if j < 149 then (if j =
    148 then some 3329880907351 else none) else (if j = 149 then some 2961585992951 else none))))))))) else (if
    j < 225 then (if j < 187 then (if j < 168 then (if j < 159 then (if j < 154 then (if j < 152 then (if j <
    151 then (if j = 150 then some 1005497816295 else none) else (if j = 151 then some 2869512631543 else none))
    else (if j < 153 then (if j = 152 then some 3162645167703 else none) else (if j = 153 then some
    3343034244695 else none))) else (if j < 156 then (if j < 155 then (if j = 154 then some 3373099122263 else
    none) else (if j = 155 then some 2070918141159 else none)) else (if j < 157 then (if j = 156 then some
    3393768625383 else none) else (if j < 158 then (if j = 157 then some 3506511543895 else none) else (if j =
    158 then some 2964404550135 else none))))) else (if j < 163 then (if j < 161 then (if j < 160 then (if j =
    159 then some 2074558806527 else none) else (if j = 160 then some 3397409290751 else none)) else (if j < 162
    then (if j = 161 then some 3513910278655 else none) else (if j = 162 then some 2028403687415 else none)))
    else (if j < 165 then (if j < 164 then (if j = 163 then some 2855184891895 else none) else (if j = 164 then
    some 2967927765495 else none)) else (if j < 166 then (if j = 165 then some 2989536834807 else none) else (if
    j < 167 then (if j = 166 then some 3027118816855 else none) else (if j = 167 then some 3032755934439 else
    none)))))) else (if j < 177 then (if j < 172 then (if j < 170 then (if j < 169 then (if j = 168 then some
    1423924083009 else none) else (if j = 169 then some 1427682197313 else none)) else (if j < 171 then (if j =
    170 then some 999258813633 else none) else (if j = 171 then some 2322109297857 else none))) else (if j < 174
    then (if j < 173 then (if j = 172 then some 1525392685377 else none) else (if j = 173 then some
    3389408670913 else none)) else (if j < 175 then (if j = 174 then some 2352173889857 else none) else (if j <
    176 then (if j = 175 then some 2381299212225 else none) else (if j = 176 then some 1431322787837 else
    none))))) else (if j < 182 then (if j < 179 then (if j < 178 then (if j = 177 then some 2385879251453 else
    none) else (if j = 178 then some 452338679805 else none)) else (if j < 180 then (if j = 179 then some
    2256224944125 else none) else (if j < 181 then (if j = 180 then some 2789874299387 else none) else (if j =
    181 then some 457975943675 else none)))) else (if j < 184 then (if j < 183 then (if j = 182 then some
    2803027636731 else none) else (if j = 183 then some 1517759004669 else none)) else (if j < 185 then (if j =
    184 then some 3321645268989 else none) else (if j < 186 then (if j = 185 then some 2893221949947 else none)
    else (if j = 186 then some 1546884248829 else none))))))) else (if j < 206 then (if j < 196 then (if j < 191
    then (if j < 189 then (if j < 188 then (if j = 187 then some 2388697838845 else none) else (if j = 188 then
    some 2614183621885 else none)) else (if j < 190 then (if j = 189 then some 3335738127613 else none) else (if
    j = 190 then some 3440964826365 else none))) else (if j < 193 then (if j < 192 then (if j = 191 then some
    2921407672827 else none) else (if j = 192 then some 3026634371579 else none)) else (if j < 194 then (if j =
    193 then some 459737550931 else none) else (if j < 195 then (if j = 194 then some 2804789243987 else none)
    else (if j = 195 then some 2616884756053 else none))))) else (if j < 201 then (if j < 198 then (if j < 197
    then (if j = 196 then some 3338439261781 else none) else (if j = 197 then some 3030275027027 else none))
    else (if j < 199 then (if j = 198 then some 3162747928513 else none) else (if j < 200 then (if j = 199 then
    some 3343137005505 else none) else (if j = 200 then some 3575199333973 else none)))) else (if j < 203 then
    (if j < 202 then (if j = 201 then some 1554987765843 else none) else (if j = 202 then some 2937966784595
    else none)) else (if j < 204 then (if j = 203 then some 3163452567635 else none) else (if j < 205 then (if j
    = 204 then some 3343841644627 else none) else (if j = 205 then some 3441552031317 else none)))))) else (if j
    < 215 then (if j < 210 then (if j < 208 then (if j < 207 then (if j = 206 then some 3643549941697 else none)
    else (if j = 207 then some 1547354013693 else none)) else (if j < 209 then (if j = 208 then some
    2389167603709 else none) else (if j = 209 then some 2622169561597 else none))) else (if j < 212 then (if j <
    211 then (if j = 210 then some 3403853853179 else none) else (if j = 211 then some 3448950766077 else none))
    else (if j < 213 then (if j = 212 then some 2628746245373 else none) else (if j < 214 then (if j = 213 then
    some 3470559835389 else none) else (if j = 214 then some 3575786534141 else none))))) else (if j < 220 then
    (if j < 217 then (if j < 216 then (if j = 215 then some 3582363187709 else none) else (if j = 216 then some
    3041079554131 else none)) else (if j < 218 then (if j = 217 then some 1475465951319 else none) else (if j <
    219 then (if j = 218 then some 1836242066519 else none) else (if j = 219 then some 948391378935 else
    none)))) else (if j < 222 then (if j < 221 then (if j = 220 then some 993489526759 else none) else (if j =
    221 then some 1775172583415 else none)) else (if j < 223 then (if j = 222 then some 2008174541303 else none)
    else (if j < 224 then (if j = 223 then some 2849988131319 else none) else (if j = 224 then some
    1007582385383 else none)))))))) else (if j < 262 then (if j < 243 then (if j < 234 then (if j < 229 then (if
    j < 227 then (if j < 226 then (if j = 225 then some 2871597200631 else none) else (if j = 226 then some
    3390216076887 else none)) else (if j < 228 then (if j = 227 then some 2073002710247 else none) else (if j =
    228 then some 3395853194471 else none))) else (if j < 231 then (if j < 230 then (if j = 229 then some
    2011932655607 else none) else (if j = 230 then some 2913875681271 else none)) else (if j < 232 then (if j =
    231 then some 2966489119223 else none) else (if j < 233 then (if j = 232 then some 1555207967999 else none)
    else (if j = 233 then some 2938186986751 else none))))) else (if j < 238 then (if j < 236 then (if j < 235
    then (if j = 234 then some 3163672769791 else none) else (if j = 235 then some 3344061846783 else none))
    else (if j < 237 then (if j = 236 then some 3441772298111 else none) else (if j = 237 then some
    2045520642039 else none))) else (if j < 240 then (if j < 239 then (if j = 238 then some 1008287031271 else
    none) else (if j = 239 then some 2872301846519 else none)) else (if j < 241 then (if j = 240 then some
    2075586404327 else none) else (if j < 242 then (if j = 241 then some 3398436888551 else none) else (if j =
    242 then some 2970012334583 else none)))))) else (if j < 252 then (if j < 247 then (if j < 245 then (if j <
    244 then (if j = 243 then some 2104711648487 else none) else (if j = 244 then some 3006653789431 else none))
    else (if j < 246 then (if j = 245 then some 3164494855767 else none) else (if j = 246 then some
    3344883932759 else none))) else (if j < 249 then (if j < 248 then (if j = 247 then some 3510240280151 else
    none) else (if j = 248 then some 3170131973351 else none)) else (if j < 250 then (if j = 249 then some
    3410650698983 else none) else (if j < 251 then (if j = 250 then some 3643652701783 else none) else (if j =
    251 then some 3513998349543 else none))))) else (if j < 257 then (if j < 254 then (if j < 253 then (if j =
    252 then some 3171893590527 else none) else (if j = 253 then some 3412412316159 else none)) else (if j < 255
    then (if j = 254 then some 3178470274303 else none) else (if j < 256 then (if j = 255 then some
    3479118435583 else none) else (if j = 256 then some 3644474782975 else none)))) else (if j < 259 then (if j
    < 258 then (if j = 257 then some 3651051436543 else none) else (if j = 258 then some 3515525085695 else
    none)) else (if j < 260 then (if j = 259 then some 2973300686839 else none) else (if j < 261 then (if j =
    260 then some 1429297004353 else none) else (if j = 261 then some 1542039877953 else none))))))) else (if j
    < 281 then (if j < 271 then (if j < 266 then (if j < 264 then (if j < 263 then (if j = 262 then some
    2368821082433 else none) else (if j = 263 then some 2074749647297 else none)) else (if j < 265 then (if j =
    264 then some 3397600131521 else none) else (if j = 265 then some 1547677040449 else none))) else (if j <
    268 then (if j < 267 then (if j = 266 then some 2389490630465 else none) else (if j = 267 then some
    2622492588353 else none)) else (if j < 269 then (if j = 268 then some 3404176815297 else none) else (if j <
    270 then (if j = 269 then some 3449273792833 else none) else (if j = 270 then some 3463366729665 else
    none))))) else (if j < 276 then (if j < 273 then (if j < 272 then (if j = 271 then some 3515980167617 else
    none) else (if j = 272 then some 1549438582781 else none)) else (if j < 274 then (if j = 273 then some
    2391252172797 else none) else (if j < 275 then (if j = 274 then some 3466067720701 else none) else (if j =
    275 then some 2614858907645 else none)))) else (if j < 278 then (if j < 277 then (if j = 276 then some
    3336413413373 else none) else (if j = 277 then some 2628951766269 else none)) else (if j < 279 then (if j =
    278 then some 3470765356285 else none) else (if j < 280 then (if j = 279 then some 3575992055037 else none)
    else (if j = 280 then some 3517624334785 else none)))))) else (if j < 290 then (if j < 285 then (if j < 283
    then (if j < 282 then (if j = 281 then some 2637290164307 else none) else (if j = 282 then some
    3576814141013 else none)) else (if j < 284 then (if j = 283 then some 2629656412157 else none) else (if j =
    284 then some 3471470002173 else none))) else (if j < 287 then (if j < 286 then (if j = 285 then some
    3584212875773 else none) else (if j = 286 then some 3590789559549 else none)) else (if j < 288 then (if j =
    287 then some 1969390246999 else none) else (if j < 289 then (if j = 288 then some 2382781898327 else none)
    else (if j = 289 then some 2014487510103 else none))))) else (if j < 295 then (if j < 292 then (if j < 291
    then (if j = 290 then some 2916430535767 else none) else (if j = 291 then some 2028579848183 else none))
    else (if j < 293 then (if j = 292 then some 2855361052663 else none) else (if j < 294 then (if j = 293 then
    some 2968103926263 else none) else (if j = 294 then some 3034811143399 else none)))) else (if j < 297 then
    (if j < 296 then (if j = 295 then some 2973741088759 else none) else (if j = 296 then some 3041270396159
    else none)) else (if j < 298 then (if j = 297 then some 2990417641463 else none) else (if j < 299 then (if j
    = 298 then some 3035515789287 else none) else (if j = 299 then some 3049608647911 else none))))))))))
  | 10 => (if j < 169 then (if j < 84 then (if j < 42 then (if j < 21 then (if j < 10 then (if j < 5 then (if j
    < 2 then (if j < 1 then (if j = 0 then some 797421597943 else none) else (if j = 1 then some 803998251511
    else none)) else (if j < 3 then (if j = 2 then some 856611512311 else none) else (if j < 4 then (if j = 3
    then some 743752299775 else none) else (if j = 4 then some 848978998527 else none)))) else (if j < 7 then
    (if j < 6 then (if j = 5 then some 1209756808447 else none) else (if j = 6 then some 1389205807103 else
    none)) else (if j < 8 then (if j = 7 then some 805642418679 else none) else (if j < 9 then (if j = 8 then
    some 744574385751 else none) else (if j = 9 then some 917445801207 else none))))) else (if j < 15 then (if j
    < 12 then (if j < 11 then (if j = 10 then some 810340054263 else none) else (if j = 11 then some
    983213506135 else none)) else (if j < 13 then (if j = 12 then some 1742347957495 else none) else (if j < 14
    then (if j = 13 then some 1350567960551 else none) else (if j = 14 then some 922143406583 else none)))) else
    (if j < 18 then (if j < 16 then (if j = 15 then some 1763956996599 else none) else (if j < 17 then (if j =
    16 then some 1455794659303 else none) else (if j = 17 then some 1801537871863 else none))) else (if j < 19
    then (if j = 18 then some 1346692445439 else none) else (if j < 20 then (if j = 19 then some 812102188543
    else none) else (if j = 20 then some 1759142477311 else none)))))) else (if j < 31 then (if j < 26 then (if
    j < 23 then (if j < 22 then (if j = 21 then some 878808888575 else none) else (if j = 22 then some
    984035587327 else none)) else (if j < 24 then (if j = 23 then some 1224554312959 else none) else (if j < 25
    then (if j = 24 then some 1389910374783 else none) else (if j = 25 then some 2291853686015 else none))))
    else (if j < 28 then (if j < 27 then (if j = 26 then some 990612240895 else none) else (if j = 27 then some
    1772295814655 else none)) else (if j < 29 then (if j = 28 then some 1524262395903 else none) else (if j < 30
    then (if j = 29 then some 1402124263423 else none) else (if j = 30 then some 2349164552191 else none)))))
    else (if j < 36 then (if j < 33 then (if j < 32 then (if j = 31 then some 1353151658071 else none) else (if
    j = 32 then some 1405764918871 else none)) else (if j < 34 then (if j = 33 then some 1826671263319 else
    none) else (if j < 35 then (if j = 34 then some 871174135799 else none) else (if j = 35 then some
    923787573751 else none)))) else (if j < 39 then (if j < 37 then (if j = 36 then some 1765601163767 else
    none) else (if j < 38 then (if j = 37 then some 1938473508855 else none) else (if j = 38 then some
    1418918256215 else none))) else (if j < 40 then (if j = 39 then some 930364257527 else none) else (if j < 41
    then (if j = 40 then some 2839477220599 else none) else (if j = 41 then some 2350926159447 else none)))))))
    else (if j < 63 then (if j < 52 then (if j < 47 then (if j < 44 then (if j < 43 then (if j = 42 then some
    1470592163815 else none) else (if j = 43 then some 1831367761911 else none)) else (if j < 45 then (if j = 44
    then some 2004240284151 else none) else (if j < 46 then (if j = 45 then some 2846053874167 else none) else
    (if j = 46 then some 2898667134967 else none)))) else (if j < 49 then (if j < 48 then (if j = 47 then some
    1943172251223 else none) else (if j = 48 then some 2364079496791 else none)) else (if j < 50 then (if j = 49
    then some 1347147527361 else none) else (if j < 51 then (if j = 50 then some 1353724180929 else none) else
    (if j = 51 then some 1406337441729 else none))))) else (if j < 57 then (if j < 54 then (if j < 53 then (if j
    = 52 then some 1827243786177 else none) else (if j = 53 then some 256125155777 else none)) else (if j < 55
    then (if j = 54 then some 262701839553 else none) else (if j < 56 then (if j = 55 then some 307798817089
    else none) else (if j = 56 then some 321891753921 else none)))) else (if j < 60 then (if j < 58 then (if j =
    57 then some 374505191873 else none) else (if j < 59 then (if j = 58 then some 1697353981377 else none) else
    (if j = 59 then some 1930356555713 else none))) else (if j < 61 then (if j = 60 then some 2231004716993 else
    none) else (if j < 62 then (if j = 61 then some 324592744957 else none) else (if j = 62 then some
    194938437629 else none)))))) else (if j < 73 then (if j < 68 then (if j < 65 then (if j < 64 then (if j = 63
    then some 1149494901245 else none) else (if j = 64 then some 329290380541 else none)) else (if j < 66 then
    (if j = 65 then some 434517079293 else none) else (if j < 67 then (if j = 66 then some 1156071585021 else
    none) else (if j = 67 then some 1381557368061 else none)))) else (if j < 70 then (if j < 69 then (if j = 68
    then some 2223370958077 else none) else (if j = 69 then some 1418198792701 else none)) else (if j < 71 then
    (if j = 70 then some 2244979997181 else none) else (if j < 72 then (if j = 71 then some 2771113177595 else
    none) else (if j = 72 then some 1355133467073 else none))))) else (if j < 78 then (if j < 75 then (if j < 74
    then (if j = 73 then some 376149359041 else none) else (if j = 74 then some 1698998148545 else none)) else
    (if j < 76 then (if j = 75 then some 435339165269 else none) else (if j < 77 then (if j = 76 then some
    1156893670997 else none) else (if j = 77 then some 2772874784851 else none)))) else (if j < 81 then (if j <
    79 then (if j = 78 then some 1515791875669 else none) else (if j < 80 then (if j = 79 then some
    3319678139989 else none) else (if j = 80 then some 1469755406785 else none))) else (if j < 82 then (if j =
    81 then some 1830531521985 else none) else (if j < 83 then (if j = 82 then some 1995887869377 else none)
    else (if j = 83 then some 2777571810753 else none)))))))) else (if j < 126 then (if j < 105 then (if j < 94
    then (if j < 89 then (if j < 86 then (if j < 85 then (if j = 84 then some 2890315300801 else none) else (if
    j = 85 then some 1361592709627 else none)) else (if j < 87 then (if j = 86 then some 1406689622525 else
    none) else (if j < 88 then (if j = 87 then some 329995026429 else none) else (if j = 88 then some
    442737900029 else none)))) else (if j < 91 then (if j < 90 then (if j = 89 then some 2231591778813 else
    none) else (if j = 90 then some 1426419643645 else none)) else (if j < 92 then (if j = 91 then some
    449314583805 else none) else (if j < 93 then (if j = 92 then some 2253200848125 else none) else (if j = 93
    then some 1516613956861 else none))))) else (if j < 99 then (if j < 96 then (if j < 95 then (if j = 94 then
    some 3320500221181 else none) else (if j = 95 then some 2343395161341 else none)) else (if j < 97 then (if j
    = 96 then some 1538222995965 else none) else (if j < 98 then (if j = 97 then some 3327076874749 else none)
    else (if j = 98 then some 2363125152253 else none)))) else (if j < 102 then (if j < 100 then (if j = 99 then
    some 1420665184193 else none) else (if j < 101 then (if j = 100 then some 1473278622145 else none) else (if
    j = 101 then some 1834054737345 else none))) else (if j < 103 then (if j = 102 then some 1946798227393 else
    none) else (if j < 104 then (if j = 103 then some 2367705472961 else none) else (if j = 104 then some
    1967467158977 else none)))))) else (if j < 115 then (if j < 110 then (if j < 107 then (if j < 106 then (if j
    = 105 then some 2245567340481 else none) else (if j = 106 then some 1997532036545 else none)) else (if j <
    108 then (if j = 107 then some 2779215977921 else none) else (if j < 109 then (if j = 108 then some
    2379919283393 else none) else (if j = 109 then some 2379919145045 else none)))) else (if j < 112 then (if j
    < 111 then (if j = 110 then some 2785793241171 else none) else (if j = 111 then some 2891019939923 else
    none)) else (if j < 113 then (if j = 112 then some 2010685373889 else none) else (if j < 114 then (if j =
    113 then some 2912628399553 else none) else (if j = 114 then some 2957725662657 else none))))) else (if j <
    120 then (if j < 117 then (if j < 116 then (if j = 115 then some 805847939575 else none) else (if j = 116
    then some 812424623351 else none)) else (if j < 118 then (if j = 117 then some 1759464912119 else none) else
    (if j < 119 then (if j = 118 then some 871614537719 else none) else (if j = 119 then some 924227975671 else
    none)))) else (if j < 123 then (if j < 121 then (if j = 120 then some 1766041565687 else none) else (if j <
    122 then (if j = 121 then some 1938913910775 else none) else (if j = 122 then some 812894388215 else none)))
    else (if j < 124 then (if j = 123 then some 925637261815 else none) else (if j < 125 then (if j = 124 then
    some 1767450851831 else none) else (if j = 125 then some 443662884439 else none))))))) else (if j < 147 then
    (if j < 136 then (if j < 131 then (if j < 128 then (if j < 127 then (if j = 126 then some 1706382818903 else
    none) else (if j = 127 then some 1999513318647 else none)) else (if j < 129 then (if j = 128 then some
    2781198366807 else none) else (if j < 130 then (if j = 129 then some 2781197260023 else none) else (if j =
    130 then some 945367282935 else none)))) else (if j < 133 then (if j < 132 then (if j = 131 then some
    456816221783 else none) else (if j = 132 then some 2801867914839 else none)) else (if j < 134 then (if j =
    133 then some 967916879447 else none) else (if j < 135 then (if j = 134 then some 3312969473623 else none)
    else (if j = 135 then some 2824415474935 else none))))) else (if j < 141 then (if j < 138 then (if j < 137
    then (if j = 136 then some 988586382567 else none) else (if j = 137 then some 1770269439223 else none)) else
    (if j < 139 then (if j = 138 then some 2063401975383 else none) else (if j < 140 then (if j = 139 then some
    3326122810967 else none) else (if j = 140 then some 3371220074071 else none)))) else (if j < 144 then (if j
    < 142 then (if j = 141 then some 2002331875831 else none) else (if j < 143 then (if j = 142 then some
    2844145465847 else none) else (if j = 143 then some 992227047935 else none))) else (if j < 145 then (if j =
    144 then some 1773910621695 else none) else (if j < 146 then (if j = 145 then some 2070800710143 else none)
    else (if j = 146 then some 3393651194367 else none)))))) else (if j < 158 then (if j < 152 then (if j < 149
    then (if j < 148 then (if j = 147 then some 1968274038775 else none) else (if j = 148 then some 931039543287
    else none)) else (if j < 150 then (if j = 149 then some 2005855091191 else none) else (if j < 151 then (if j
    = 150 then some 2847668681207 else none) else (if j = 151 then some 2027464160503 else none)))) else (if j <
    155 then (if j < 153 then (if j = 152 then some 2786600648279 else none) else (if j < 154 then (if j = 153
    then some 2959472063735 else none) else (if j = 154 then some 2852366316791 else none))) else (if j < 156
    then (if j = 155 then some 3025239768663 else none) else (if j < 157 then (if j = 156 then some
    2964169669111 else none) else (if j = 157 then some 878999729345 else none))))) else (if j < 163 then (if j
    < 160 then (if j < 159 then (if j = 158 then some 984226428097 else none) else (if j = 159 then some
    1224745153729 else none)) else (if j < 161 then (if j = 160 then some 1390101215553 else none) else (if j <
    162 then (if j = 161 then some 2292044526785 else none) else (if j = 162 then some 1419226537921 else
    none)))) else (if j < 166 then (if j < 164 then (if j = 163 then some 2351234441153 else none) else (if j <
    165 then (if j = 164 then some 1423806577149 else none) else (if j = 165 then some 332079595517 else none)))
    else (if j < 167 then (if j = 166 then some 2248708733437 else none) else (if j < 168 then (if j = 167 then
    some 435427246077 else none) else (if j = 168 then some 1156981751805 else none))))))))) else (if j < 254
    then (if j < 211 then (if j < 190 then (if j < 179 then (if j < 174 then (if j < 171 then (if j < 170 then
    (if j = 169 then some 2772962865659 else none) else (if j = 170 then some 1426625164541 else none)) else (if
    j < 172 then (if j = 171 then some 449520104701 else none) else (if j < 173 then (if j = 172 then some
    2253406369021 else none) else (if j = 173 then some 1516819477757 else none)))) else (if j < 176 then (if j
    < 175 then (if j = 174 then some 3320705742077 else none) else (if j = 175 then some 2343600682237 else
    none)) else (if j < 177 then (if j = 176 then some 2380242106877 else none) else (if j < 178 then (if j =
    177 then some 2786116203003 else none) else (if j = 178 then some 2891342901755 else none))))) else (if j <
    184 then (if j < 181 then (if j < 180 then (if j = 179 then some 452221238869 else none) else (if j = 180
    then some 2256107503189 else none)) else (if j < 182 then (if j = 181 then some 2789756858451 else none)
    else (if j < 183 then (if j = 182 then some 456918982593 else none) else (if j = 183 then some 2801970675649
    else none)))) else (if j < 187 then (if j < 185 then (if j = 184 then some 3313072234433 else none) else (if
    j < 186 then (if j = 185 then some 2613126659669 else none) else (if j = 186 then some 3334681165397 else
    none))) else (if j < 188 then (if j = 187 then some 3025577410497 else none) else (if j < 189 then (if j =
    188 then some 457623621715 else none) else (if j = 189 then some 2802675314771 else none)))))) else (if j <
    200 then (if j < 195 then (if j < 192 then (if j < 191 then (if j = 190 then some 1517406682709 else none)
    else (if j = 191 then some 3321292947029 else none)) else (if j < 193 then (if j = 192 then some
    2892869627987 else none) else (if j < 194 then (if j = 193 then some 3162513047489 else none) else (if j =
    194 then some 3342902124481 else none)))) else (if j < 197 then (if j < 196 then (if j = 195 then some
    3437793934933 else none) else (if j = 196 then some 1427094929405 else none)) else (if j < 198 then (if j =
    197 then some 998671610363 else none) else (if j < 199 then (if j = 198 then some 2321522094587 else none)
    else (if j = 199 then some 1524805417469 else none))))) else (if j < 205 then (if j < 202 then (if j < 201
    then (if j = 200 then some 3388821467643 else none) else (if j = 201 then some 2351586621949 else none))
    else (if j < 203 then (if j = 202 then some 1546414486781 else none) else (if j < 204 then (if j = 203 then
    some 2388228076797 else none) else (if j = 204 then some 2613713859837 else none)))) else (if j < 208 then
    (if j < 206 then (if j = 205 then some 3335268365565 else none) else (if j < 207 then (if j = 206 then some
    3440495064317 else none) else (if j = 207 then some 2620290513405 else none))) else (if j < 209 then (if j =
    208 then some 3401974804987 else none) else (if j < 210 then (if j = 209 then some 3445192669693 else none)
    else (if j = 210 then some 2380594569153 else none))))))) else (if j < 232 then (if j < 221 then (if j < 216
    then (if j < 213 then (if j < 212 then (if j = 211 then some 2920820469843 else none) else (if j = 212 then
    some 3026047168595 else none)) else (if j < 214 then (if j = 213 then some 1355206867031 else none) else (if
    j < 215 then (if j = 214 then some 813099909111 else none) else (if j = 215 then some 925842782711 else
    none)))) else (if j < 218 then (if j < 217 then (if j = 216 then some 1767656372727 else none) else (if j =
    217 then some 947451852023 else none)) else (if j < 219 then (if j = 218 then some 985033834071 else none)
    else (if j < 220 then (if j = 219 then some 2841532429559 else none) else (if j = 220 then some 990670951655
    else none))))) else (if j < 226 then (if j < 223 then (if j < 222 then (if j = 221 then some 1772354008311
    else none) else (if j = 222 then some 3388337028695 else none)) else (if j < 224 then (if j = 223 then some
    1470768324583 else none) else (if j < 225 then (if j = 224 then some 1831543922679 else none) else (if j =
    225 then some 2004416444919 else none)))) else (if j < 229 then (if j < 227 then (if j = 226 then some
    2846230034935 else none) else (if j < 228 then (if j = 227 then some 2898843295735 else none) else (if j =
    228 then some 457843823871 else none))) else (if j < 230 then (if j = 229 then some 2802895516927 else none)
    else (if j < 231 then (if j = 230 then some 1517626949503 else none) else (if j = 231 then some
    3321513213823 else none)))))) else (if j < 243 then (if j < 237 then (if j < 234 then (if j < 233 then (if j
    = 232 then some 2893089830143 else none) else (if j = 233 then some 3439893249919 else none)) else (if j <
    235 then (if j = 234 then some 948156497911 else none) else (if j < 236 then (if j = 235 then some
    993254645735 else none) else (if j = 236 then some 1774937702391 else none)))) else (if j < 240 then (if j <
    238 then (if j = 237 then some 2007939660279 else none) else (if j < 239 then (if j = 238 then some
    2849753250295 else none) else (if j = 239 then some 2044581115127 else none))) else (if j < 241 then (if j =
    240 then some 458665909847 else none) else (if j < 242 then (if j = 241 then some 2803717602903 else none)
    else (if j = 242 then some 2067130711639 else none))))) else (if j < 248 then (if j < 245 then (if j < 244
    then (if j = 243 then some 3329851547223 else none) else (if j = 244 then some 2961556632823 else none))
    else (if j < 246 then (if j = 245 then some 1005468456167 else none) else (if j < 247 then (if j = 246 then
    some 2869483271415 else none) else (if j = 247 then some 3162615807575 else none)))) else (if j < 251 then
    (if j < 249 then (if j = 248 then some 3343004884567 else none) else (if j < 250 then (if j = 249 then some
    3373069762135 else none) else (if j = 250 then some 2070888781031 else none))) else (if j < 252 then (if j =
    251 then some 3393739265255 else none) else (if j < 253 then (if j = 252 then some 3506482183767 else none)
    else (if j = 253 then some 2964375190007 else none)))))))) else (if j < 296 then (if j < 275 then (if j <
    264 then (if j < 259 then (if j < 256 then (if j < 255 then (if j = 254 then some 1007230073343 else none)
    else (if j = 255 then some 2871245405695 else none)) else (if j < 257 then (if j = 256 then some
    1554973086975 else none) else (if j < 258 then (if j = 257 then some 2937952105727 else none) else (if j =
    258 then some 3163437888767 else none)))) else (if j < 261 then (if j < 260 then (if j = 259 then some
    3343826965759 else none) else (if j = 260 then some 3441537417087 else none)) else (if j < 262 then (if j =
    261 then some 3170014542335 else none) else (if j < 263 then (if j = 262 then some 3410533267967 else none)
    else (if j = 263 then some 2072415517183 else none))))) else (if j < 269 then (if j < 266 then (if j < 265
    then (if j = 264 then some 3395266001407 else none) else (if j = 265 then some 3513646037503 else none))
    else (if j < 267 then (if j = 266 then some 2011228012535 else none) else (if j < 268 then (if j = 267 then
    some 2913171038199 else none) else (if j = 268 then some 2965784476151 else none)))) else (if j < 272 then
    (if j < 270 then (if j = 269 then some 2972361159927 else none) else (if j < 271 then (if j = 270 then some
    1361651430593 else none) else (if j = 271 then some 1406748408129 else none))) else (if j < 273 then (if j =
    272 then some 992417888705 else none) else (if j < 274 then (if j = 273 then some 1774101462465 else none)
    else (if j = 274 then some 1427417956161 else none)))))) else (if j < 285 then (if j < 280 then (if j < 277
    then (if j < 276 then (if j = 275 then some 998994572481 else none) else (if j = 276 then some 2321845056705
    else none)) else (if j < 278 then (if j = 277 then some 1525128444225 else none) else (if j < 279 then (if j
    = 278 then some 3389144429761 else none) else (if j = 279 then some 2351909648705 else none)))) else (if j <
    282 then (if j < 281 then (if j = 280 then some 1539221381057 else none) else (if j = 281 then some
    2072870599105 else none)) else (if j < 283 then (if j = 282 then some 3395721083329 else none) else (if j <
    284 then (if j = 283 then some 3448334344129 else none) else (if j = 284 then some 2364123537345 else
    none))))) else (if j < 290 then (if j < 287 then (if j < 286 then (if j = 285 then some 1429179498493 else
    none) else (if j = 286 then some 1541922372093 else none)) else (if j < 288 then (if j = 287 then some
    2368703576573 else none) else (if j < 289 then (if j = 288 then some 450195390461 else none) else (if j =
    289 then some 2254081654781 else none)))) else (if j < 293 then (if j < 291 then (if j = 290 then some
    3328897202685 else none) else (if j < 292 then (if j = 291 then some 1546620007677 else none) else (if j =
    292 then some 2388433597693 else none))) else (if j < 294 then (if j = 293 then some 2613919380733 else
    none) else (if j < 295 then (if j = 294 then some 3335473886461 else none) else (if j = 295 then some
    3440700585213 else none))))))) else (if j < 317 then (if j < 306 then (if j < 301 then (if j < 298 then (if
    j < 297 then (if j = 296 then some 3462309624317 else none) else (if j = 297 then some 2074514766273 else
    none)) else (if j < 299 then (if j = 298 then some 3397365250497 else none) else (if j < 300 then (if j =
    299 then some 2614741466709 else none) else (if j = 300 then some 3336295972437 else none)))) else (if j <
    303 then (if j < 302 then (if j = 301 then some 3574935092821 else none) else (if j = 302 then some
    3513866238401 else none)) else (if j < 304 then (if j = 303 then some 1547324653565 else none) else (if j <
    305 then (if j = 304 then some 2389138243581 else none) else (if j = 305 then some 2622140201469 else
    none))))) else (if j < 311 then (if j < 308 then (if j < 307 then (if j = 306 then some 3403824493051 else
    none) else (if j = 307 then some 3448921405949 else none)) else (if j < 309 then (if j = 308 then some
    2628716885245 else none) else (if j < 310 then (if j = 309 then some 3470530475261 else none) else (if j =
    310 then some 3575757174013 else none)))) else (if j < 314 then (if j < 312 then (if j = 311 then some
    3582333827581 else none) else (if j < 313 then (if j = 312 then some 3462896967617 else none) else (if j =
    313 then some 3515510405569 else none))) else (if j < 315 then (if j = 314 then some 1420709224023 else
    none) else (if j < 316 then (if j = 315 then some 1473322661975 else none) else (if j = 316 then some
    1834098777175 else none)))))) else (if j < 328 then (if j < 322 then (if j < 319 then (if j < 318 then (if j
    = 317 then some 1946842267223 else none) else (if j = 318 then some 2367749512791 else none)) else (if j <
    320 then (if j = 319 then some 1968450199543 else none) else (if j < 321 then (if j = 320 then some
    931215704055 else none) else (if j = 321 then some 2006031251959 else none)))) else (if j < 325 then (if j <
    323 then (if j = 322 then some 2847844841975 else none) else (if j < 324 then (if j = 323 then some
    2380902850135 else none) else (if j = 324 then some 2854421525751 else none))) else (if j < 326 then (if j =
    325 then some 2011668414455 else none) else (if j < 327 then (if j = 326 then some 2913611440119 else none)
    else (if j = 327 then some 2966224878071 else none))))) else (if j < 333 then (if j < 330 then (if j < 329
    then (if j = 328 then some 2921011311871 else none) else (if j = 329 then some 3026238010623 else none))
    else (if j < 331 then (if j = 330 then some 2028344967159 else none) else (if j < 332 then (if j = 331 then
    some 2855126171639 else none) else (if j = 332 then some 2967869045239 else none)))) else (if j < 336 then
    (if j < 334 then (if j = 333 then some 2989478114551 else none) else (if j < 335 then (if j = 334 then some
    3027060096599 else none) else (if j = 335 then some 3032697214183 else none))) else (if j < 337 then (if j =
    336 then some 3034458831359 else none) else (if j < 338 then (if j = 337 then some 3041035515135 else none)
    else (if j = 338 then some 2973271326711 else none))))))))))
  | 11 => (if j < 169 then (if j < 84 then (if j < 42 then (if j < 21 then (if j < 10 then (if j < 5 then (if j
    < 2 then (if j < 1 then (if j = 0 then some 728719914239 else none) else (if j = 1 then some 737058175063
    else none)) else (if j < 3 then (if j = 2 then some 737057068279 else none) else (if j < 4 then (if j = 3
    then some 742695337559 else none) else (if j = 4 then some 780275283191 else none)))) else (if j < 7 then
    (if j < 6 then (if j = 5 then some 801884322295 else none) else (if j = 6 then some 1215276490727 else
    none)) else (if j < 8 then (if j = 7 then some 1320503189479 else none) else (if j < 9 then (if j = 8 then
    some 797069803007 else none) else (if j = 9 then some 743517418751 else none))))) else (if j < 15 then (if j
    < 12 then (if j < 11 then (if j = 10 then some 848744117503 else none) else (if j = 11 then some
    1209521927423 else none)) else (if j < 13 then (if j = 12 then some 810223140351 else none) else (if j < 14
    then (if j = 13 then some 1742231043583 else none) else (if j = 14 then some 1755384380927 else none))))
    else (if j < 18 then (if j < 16 then (if j = 15 then some 1387091877887 else none) else (if j < 17 then (if
    j = 16 then some 803528489463 else none) else (if j = 17 then some 856141750263 else none))) else (if j < 19
    then (if j = 18 then some 870234608887 else none) else (if j < 20 then (if j = 19 then some 915331871991
    else none) else (if j = 20 then some 1388853485143 else none)))))) else (if j < 31 then (if j < 26 then (if
    j < 23 then (if j < 22 then (if j = 21 then some 1350333079527 else none) else (if j = 22 then some
    921908525559 else none)) else (if j < 24 then (if j = 23 then some 1763722115575 else none) else (if j < 25
    then (if j = 24 then some 1455559778279 else none) else (if j = 25 then some 1801302990839 else none))))
    else (if j < 28 then (if j < 27 then (if j = 26 then some 1402006822487 else none) else (if j = 27 then some
    1822913166935 else none)) else (if j < 29 then (if j = 28 then some 1935656040535 else none) else (if j < 30
    then (if j = 29 then some 1935654933751 else none) else (if j = 30 then some 2349047111255 else none)))))
    else (if j < 36 then (if j < 33 then (if j < 32 then (if j = 31 then some 247669454017 else none) else (if j
    = 32 then some 254246107585 else none)) else (if j < 34 then (if j = 33 then some 306859368385 else none)
    else (if j < 35 then (if j = 34 then some 1689838387137 else none) else (if j = 35 then some 187422226941
    else none)))) else (if j < 39 then (if j < 37 then (if j = 36 then some 193998910717 else none) else (if j <
    38 then (if j = 37 then some 299225609469 else none) else (if j = 38 then some 1141039199485 else none)))
    else (if j < 40 then (if j = 39 then some 320834648573 else none) else (if j < 41 then (if j = 40 then some
    1147615853053 else none) else (if j = 41 then some 255890274753 else none))))))) else (if j < 63 then (if j
    < 52 then (if j < 47 then (if j < 44 then (if j < 43 then (if j = 42 then some 194820996693 else none) else
    (if j = 43 then some 1149377460309 else none)) else (if j < 45 then (if j = 44 then some 433460117077 else
    none) else (if j < 46 then (if j = 45 then some 1155014622805 else none) else (if j = 46 then some
    1349496322497 else none)))) else (if j < 49 then (if j < 48 then (if j = 47 then some 372391262657 else
    none) else (if j = 48 then some 1695240052161 else none)) else (if j < 50 then (if j = 49 then some
    2770056216513 else none) else (if j < 51 then (if j = 50 then some 1792951156673 else none) else (if j = 51
    then some 1346560324091 else none))))) else (if j < 57 then (if j < 54 then (if j < 53 then (if j = 52 then
    some 262349517307 else none) else (if j = 53 then some 307446430205 else none)) else (if j < 55 then (if j =
    54 then some 329055499517 else none) else (if j < 56 then (if j = 55 then some 434282198269 else none) else
    (if j = 56 then some 1155836703997 else none)))) else (if j < 60 then (if j < 58 then (if j = 57 then some
    1381322487037 else none) else (if j < 59 then (if j = 58 then some 2223136077053 else none) else (if j = 59
    then some 1357834613243 else none))) else (if j < 61 then (if j = 60 then some 440858851837 else none) else
    (if j < 62 then (if j = 61 then some 1401052477949 else none) else (if j = 62 then some 2227833682429 else
    none)))))) else (if j < 73 then (if j < 68 then (if j < 65 then (if j < 64 then (if j = 63 then some
    1353019537857 else none) else (if j = 64 then some 1405632798657 else none)) else (if j < 66 then (if j = 65
    then some 1826539143105 else none) else (if j < 67 then (if j = 66 then some 321421991873 else none) else
    (if j = 67 then some 374035429825 else none)))) else (if j < 70 then (if j < 69 then (if j = 68 then some
    1696884219329 else none) else (if j = 69 then some 1929886793665 else none)) else (if j < 71 then (if j = 70
    then some 2230534954945 else none) else (if j < 72 then (if j = 71 then some 1417846609089 else none) else
    (if j = 72 then some 1417846470741 else none))))) else (if j < 78 then (if j < 75 then (if j < 74 then (if j
    = 73 then some 2244627813569 else none) else (if j = 74 then some 2244627675221 else none)) else (if j < 76
    then (if j = 75 then some 2770760855635 else none) else (if j < 77 then (if j = 76 then some 2342338264897
    else none) else (if j = 77 then some 1469520525761 else none)))) else (if j < 81 then (if j < 79 then (if j
    = 78 then some 1830296640961 else none) else (if j < 80 then (if j = 79 then some 1995652988353 else none)
    else (if j = 80 then some 2777336929729 else none))) else (if j < 82 then (if j = 81 then some 2890080419777
    else none) else (if j < 83 then (if j = 82 then some 1942100604097 else none) else (if j = 83 then some
    2363007849665 else none)))))))) else (if j < 126 then (if j < 105 then (if j < 94 then (if j < 89 then (if j
    < 86 then (if j < 85 then (if j = 84 then some 2363007711317 else none) else (if j = 85 then some
    797392237815 else none)) else (if j < 87 then (if j = 86 then some 803968891383 else none) else (if j < 88
    then (if j = 87 then some 856582152183 else none) else (if j = 88 then some 805378177527 else none)))) else
    (if j < 91 then (if j < 90 then (if j = 89 then some 376017229031 else none) else (if j = 90 then some
    1698866608215 else none)) else (if j < 92 then (if j = 91 then some 1698865501431 else none) else (if j < 93
    then (if j = 92 then some 426751450711 else none) else (if j = 93 then some 607139626583 else none))))) else
    (if j < 99 then (if j < 96 then (if j < 95 then (if j = 94 then some 900270126327 else none) else (if j = 95
    then some 2764286933079 else none)) else (if j < 97 then (if j = 96 then some 2764285826295 else none) else
    (if j < 98 then (if j = 97 then some 808196764919 else none) else (if j = 98 then some 439904788055 else
    none)))) else (if j < 102 then (if j < 100 then (if j = 99 then some 1702624722519 else none) else (if j <
    101 then (if j = 100 then some 966037831255 else none) else (if j = 101 then some 3311090425431 else none)))
    else (if j < 103 then (if j = 102 then some 1725172282615 else none) else (if j < 104 then (if j = 103 then
    some 920000117239 else none) else (if j = 104 then some 1761813707255 else none)))))) else (if j < 115 then
    (if j < 110 then (if j < 107 then (if j < 106 then (if j = 105 then some 2776500740071 else none) else (if j
    = 106 then some 811837947391 else none)) else (if j < 108 then (if j = 107 then some 1758878236159 else
    none) else (if j < 109 then (if j = 108 then some 988468951551 else none) else (if j = 109 then some
    1770152525311 else none)))) else (if j < 112 then (if j < 111 then (if j = 110 then some 870909894647 else
    none) else (if j = 111 then some 923523332599 else none)) else (if j < 113 then (if j = 112 then some
    1765336922615 else none) else (if j < 114 then (if j = 113 then some 1938209267703 else none) else (if j =
    114 then some 1967334511863 else none))))) else (if j < 120 then (if j < 117 then (if j < 116 then (if j =
    115 then some 1997399389431 else none) else (if j = 116 then some 2779084437591 else none)) else (if j < 118
    then (if j = 117 then some 2779083330807 else none) else (if j < 119 then (if j = 118 then some 928220968183
    else none) else (if j = 119 then some 2784721600087 else none)))) else (if j < 123 then (if j < 121 then (if
    j = 120 then some 2822301545719 else none) else (if j < 122 then (if j = 121 then some 2002096994807 else
    none) else (if j = 122 then some 2843910584823 else none))) else (if j < 124 then (if j = 123 then some
    743708259521 else none) else (if j < 125 then (if j = 124 then some 848934958273 else none) else (if j = 125
    then some 1209712768193 else none))))))) else (if j < 147 then (if j < 136 then (if j < 131 then (if j < 128
    then (if j < 127 then (if j = 126 then some 1389161766849 else none) else (if j = 127 then some 324563384829
    else none)) else (if j < 129 then (if j = 128 then some 194909077501 else none) else (if j < 130 then (if j
    = 129 then some 1149465541117 else none) else (if j = 130 then some 329261020413 else none)))) else (if j <
    133 then (if j < 132 then (if j = 131 then some 434487719165 else none) else (if j = 132 then some
    1156042224893 else none)) else (if j < 134 then (if j = 133 then some 1381528007933 else none) else (if j <
    135 then (if j = 134 then some 2223341597949 else none) else (if j = 135 then some 1418169432573 else
    none))))) else (if j < 141 then (if j < 138 then (if j < 137 then (if j = 136 then some 2244950637053 else
    none) else (if j = 137 then some 2771083817467 else none)) else (if j < 139 then (if j = 138 then some
    331962154581 else none) else (if j < 140 then (if j = 139 then some 2248591292501 else none) else (if j =
    140 then some 426854211521 else none)))) else (if j < 144 then (if j < 142 then (if j = 141 then some
    2764389693889 else none) else (if j < 143 then (if j = 142 then some 448463142485 else none) else (if j =
    143 then some 2252349406805 else none))) else (if j < 145 then (if j = 144 then some 3312132707521 else
    none) else (if j < 146 then (if j = 145 then some 3312132569173 else none) else (if j = 146 then some
    2785059241921 else none)))))) else (if j < 158 then (if j < 152 then (if j < 149 then (if j < 148 then (if j
    = 147 then some 435074924117 else none) else (if j = 148 then some 1156629429845 else none)) else (if j <
    150 then (if j = 149 then some 2772610543699 else none) else (if j < 151 then (if j = 150 then some
    456684101569 else none) else (if j = 151 then some 2801735794625 else none)))) else (if j < 155 then (if j <
    153 then (if j = 152 then some 3312837353409 else none) else (if j < 154 then (if j = 153 then some
    1513648586325 else none) else (if j = 154 then some 3317534850645 else none))) else (if j < 156 then (if j =
    155 then some 2888172011457 else none) else (if j < 157 then (if j = 156 then some 878412526075 else none)
    else (if j = 157 then some 983639224827 else none))))) else (if j < 163 then (if j < 160 then (if j < 159
    then (if j = 158 then some 1224157950459 else none) else (if j = 159 then some 1389513947645 else none))
    else (if j < 161 then (if j = 160 then some 2291457323515 else none) else (if j < 162 then (if j = 161 then
    some 1426155402493 else none) else (if j = 162 then some 449050342653 else none)))) else (if j < 166 then
    (if j < 164 then (if j = 163 then some 2252936606973 else none) else (if j < 165 then (if j = 164 then some
    1516349715709 else none) else (if j = 165 then some 3320235980029 else none))) else (if j < 167 then (if j =
    166 then some 2343130920189 else none) else (if j < 168 then (if j = 167 then some 996792562171 else none)
    else (if j = 168 then some 2319643046395 else none))))))))) else (if j < 253 then (if j < 211 then (if j <
    190 then (if j < 179 then (if j < 174 then (if j < 171 then (if j < 170 then (if j = 169 then some
    3371910033915 else none) else (if j = 170 then some 1521047321085 else none)) else (if j < 172 then (if j =
    171 then some 3385063371259 else none) else (if j < 173 then (if j = 172 then some 2345949477373 else none)
    else (if j = 173 then some 1418521894849 else none)))) else (if j < 176 then (if j < 175 then (if j = 174
    then some 2350529798081 else none) else (if j = 175 then some 2379655042241 else none)) else (if j < 177
    then (if j = 176 then some 2379654903893 else none) else (if j < 178 then (if j = 177 then some
    2785529000019 else none) else (if j = 178 then some 2890755698771 else none))))) else (if j < 184 then (if j
    < 181 then (if j < 180 then (if j = 179 then some 3025107648449 else none) else (if j = 180 then some
    805583698423 else none)) else (if j < 182 then (if j = 181 then some 744515665495 else none) else (if j <
    183 then (if j = 182 then some 917387080951 else none) else (if j = 183 then some 810281334007 else none))))
    else (if j < 187 then (if j < 185 then (if j = 184 then some 983154785879 else none) else (if j < 186 then
    (if j = 185 then some 1742289237239 else none) else (if j = 186 then some 1350509240295 else none))) else
    (if j < 188 then (if j = 187 then some 922084686327 else none) else (if j < 189 then (if j = 188 then some
    1763898276343 else none) else (if j = 189 then some 1455735939047 else none)))))) else (if j < 200 then (if
    j < 195 then (if j < 192 then (if j < 191 then (if j = 190 then some 1801479151607 else none) else (if j =
    191 then some 435295190911 else none)) else (if j < 193 then (if j = 192 then some 1156849696639 else none)
    else (if j < 194 then (if j = 193 then some 2772830745855 else none) else (if j = 194 then some
    1515747901311 else none)))) else (if j < 197 then (if j < 196 then (if j = 195 then some 3319634165631 else
    none) else (if j = 196 then some 812865028087 else none)) else (if j < 198 then (if j = 197 then some
    925607901687 else none) else (if j < 199 then (if j = 198 then some 1767421491703 else none) else (if j =
    199 then some 443633524311 else none))))) else (if j < 205 then (if j < 202 then (if j < 201 then (if j =
    200 then some 1706353458775 else none) else (if j = 201 then some 1999483958519 else none)) else (if j < 203
    then (if j = 202 then some 2781169006679 else none) else (if j < 204 then (if j = 203 then some
    2781167899895 else none) else (if j = 204 then some 945337922807 else none)))) else (if j < 208 then (if j <
    206 then (if j = 205 then some 456786861655 else none) else (if j < 207 then (if j = 206 then some
    2801838554711 else none) else (if j = 207 then some 967887519319 else none))) else (if j < 209 then (if j =
    208 then some 3312940113495 else none) else (if j < 210 then (if j = 209 then some 2824386114807 else none)
    else (if j = 210 then some 988557022439 else none))))))) else (if j < 232 then (if j < 221 then (if j < 216
    then (if j < 213 then (if j < 212 then (if j = 211 then some 1770240079095 else none) else (if j = 212 then
    some 2063372615255 else none)) else (if j < 214 then (if j = 213 then some 3326093450839 else none) else (if
    j < 215 then (if j = 214 then some 3371190713943 else none) else (if j = 215 then some 2002302515703 else
    none)))) else (if j < 218 then (if j < 217 then (if j = 216 then some 2844116105719 else none) else (if j =
    217 then some 947100057087 else none)) else (if j < 219 then (if j = 218 then some 2841180634623 else none)
    else (if j < 220 then (if j = 219 then some 457608942847 else none) else (if j = 220 then some 2802660635903
    else none))))) else (if j < 226 then (if j < 223 then (if j < 222 then (if j = 221 then some 1517392068479
    else none) else (if j = 222 then some 3321278332799 else none)) else (if j < 224 then (if j = 223 then some
    2892854949119 else none) else (if j < 225 then (if j = 224 then some 1005351025151 else none) else (if j =
    225 then some 2869366357503 else none)))) else (if j < 229 then (if j < 227 then (if j = 226 then some
    3437779320703 else none) else (if j < 228 then (if j = 227 then some 990083758591 else none) else (if j =
    228 then some 1771767332351 else none))) else (if j < 230 then (if j = 229 then some 3439423487871 else
    none) else (if j < 231 then (if j = 230 then some 2070536468991 else none) else (if j = 231 then some
    3393386953215 else none)))))) else (if j < 242 then (if j < 237 then (if j < 234 then (if j < 233 then (if j
    = 232 then some 1470063681511 else none) else (if j = 233 then some 1830839279607 else none)) else (if j <
    235 then (if j = 234 then some 2003711801847 else none) else (if j < 236 then (if j = 235 then some
    2845525391863 else none) else (if j = 236 then some 2898138652663 else none)))) else (if j < 239 then (if j
    < 238 then (if j = 237 then some 2010288485623 else none) else (if j = 238 then some 2912231511287 else
    none)) else (if j < 240 then (if j = 239 then some 2957328774391 else none) else (if j < 241 then (if j =
    240 then some 2963905427959 else none) else (if j = 241 then some 1346619045057 else none))))) else (if j <
    247 then (if j < 244 then (if j < 243 then (if j = 242 then some 812028788161 else none) else (if j = 243
    then some 1759069076929 else none)) else (if j < 245 then (if j = 244 then some 878735488193 else none) else
    (if j < 246 then (if j = 245 then some 983962186945 else none) else (if j = 246 then some 1224480912577 else
    none)))) else (if j < 250 then (if j < 248 then (if j = 247 then some 1389836974401 else none) else (if j <
    249 then (if j = 248 then some 2291780285633 else none) else (if j = 249 then some 990538840513 else none)))
    else (if j < 251 then (if j = 250 then some 1772222414273 else none) else (if j < 252 then (if j = 251 then
    some 1524188995521 else none) else (if j = 252 then some 1402050863041 else none)))))))) else (if j < 295
    then (if j < 274 then (if j < 263 then (if j < 258 then (if j < 255 then (if j < 254 then (if j = 253 then
    some 2349091151809 else none) else (if j = 254 then some 1361533989371 else none)) else (if j < 256 then (if
    j = 255 then some 1406630902269 else none) else (if j < 257 then (if j = 256 then some 329936306173 else
    none) else (if j = 257 then some 442679179773 else none)))) else (if j < 260 then (if j < 259 then (if j =
    258 then some 2231533058557 else none) else (if j = 259 then some 1426360923389 else none)) else (if j < 261
    then (if j = 260 then some 449255863549 else none) else (if j < 262 then (if j = 261 then some 2253142127869
    else none) else (if j = 262 then some 1516555236605 else none))))) else (if j < 268 then (if j < 265 then
    (if j < 264 then (if j = 263 then some 3320441500925 else none) else (if j = 264 then some 2343336441085
    else none)) else (if j < 266 then (if j = 265 then some 1538164275709 else none) else (if j < 267 then (if j
    = 266 then some 3327018154493 else none) else (if j = 267 then some 2363066431997 else none)))) else (if j <
    271 then (if j < 269 then (if j = 268 then some 992183007681 else none) else (if j < 270 then (if j = 269
    then some 1773866581441 else none) else (if j = 270 then some 450077949525 else none))) else (if j < 272
    then (if j = 271 then some 2253964213845 else none) else (if j < 273 then (if j = 272 then some
    3328779761749 else none) else (if j = 273 then some 2612862418517 else none)))))) else (if j < 284 then (if
    j < 279 then (if j < 276 then (if j < 275 then (if j = 274 then some 3334416924245 else none) else (if j =
    275 then some 2070756669889 else none)) else (if j < 277 then (if j = 276 then some 3393607154113 else none)
    else (if j < 278 then (if j = 277 then some 1427065569277 else none) else (if j = 278 then some 998642250235
    else none)))) else (if j < 281 then (if j < 280 then (if j = 279 then some 2321492734459 else none) else (if
    j = 280 then some 1524776057341 else none)) else (if j < 282 then (if j = 281 then some 3388792107515 else
    none) else (if j < 283 then (if j = 282 then some 2351557261821 else none) else (if j = 283 then some
    1546385126653 else none))))) else (if j < 289 then (if j < 286 then (if j < 285 then (if j = 284 then some
    2388198716669 else none) else (if j = 285 then some 2613684499709 else none)) else (if j < 287 then (if j =
    286 then some 3335239005437 else none) else (if j < 288 then (if j = 287 then some 3440465704189 else none)
    else (if j = 288 then some 2620261153277 else none)))) else (if j < 292 then (if j < 290 then (if j = 289
    then some 3401945444859 else none) else (if j < 291 then (if j = 290 then some 3445163309565 else none) else
    (if j = 291 then some 1538751619009 else none))) else (if j < 293 then (if j = 292 then some 2072400837057
    else none) else (if j < 294 then (if j = 293 then some 3395251321281 else none) else (if j = 294 then some
    3447864582081 else none))))))) else (if j < 316 then (if j < 305 then (if j < 300 then (if j < 297 then (if
    j < 296 then (if j = 295 then some 3461957440705 else none) else (if j = 296 then some 3461957302357 else
    none)) else (if j < 298 then (if j = 297 then some 3513631357377 else none) else (if j < 299 then (if j =
    298 then some 2363418894273 else none) else (if j = 299 then some 1353063577687 else none)))) else (if j <
    302 then (if j < 301 then (if j = 300 then some 1405676838487 else none) else (if j = 301 then some
    1826583182935 else none)) else (if j < 303 then (if j = 302 then some 871086055415 else none) else (if j <
    304 then (if j = 303 then some 923699493367 else none) else (if j = 304 then some 1765513083383 else
    none))))) else (if j < 310 then (if j < 307 then (if j < 306 then (if j = 305 then some 1938385428471 else
    none) else (if j = 306 then some 1418830175831 else none)) else (if j < 308 then (if j = 307 then some
    930276177143 else none) else (if j < 309 then (if j = 308 then some 2839389140215 else none) else (if j =
    309 then some 2350838079063 else none)))) else (if j < 313 then (if j < 311 then (if j = 310 then some
    1470504083431 else none) else (if j < 312 then (if j = 311 then some 1831279681527 else none) else (if j =
    312 then some 2004152203767 else none))) else (if j < 314 then (if j = 313 then some 2845965793783 else
    none) else (if j < 315 then (if j = 314 then some 2898579054583 else none) else (if j = 315 then some
    1943084170839 else none)))))) else (if j < 327 then (if j < 321 then (if j < 318 then (if j < 317 then (if j
    = 316 then some 2363991416407 else none) else (if j = 317 then some 2379845810559 else none)) else (if j <
    319 then (if j = 318 then some 2785719842047 else none) else (if j < 320 then (if j = 319 then some
    2890946540799 else none) else (if j = 320 then some 1968215318519 else none)))) else (if j < 324 then (if j
    < 322 then (if j = 321 then some 930980823031 else none) else (if j < 323 then (if j = 322 then some
    2005796370935 else none) else (if j = 323 then some 2847609960951 else none))) else (if j < 325 then (if j =
    324 then some 2027405440247 else none) else (if j < 326 then (if j = 325 then some 2786541928023 else none)
    else (if j = 326 then some 2959413343479 else none))))) else (if j < 332 then (if j < 329 then (if j < 328
    then (if j = 327 then some 2852307596535 else none) else (if j = 328 then some 3025181048407 else none))
    else (if j < 330 then (if j = 329 then some 2964110948855 else none) else (if j < 331 then (if j = 330 then
    some 2854069730815 else none) else (if j = 331 then some 2920776430847 else none)))) else (if j < 335 then
    (if j < 333 then (if j = 332 then some 3026003129599 else none) else (if j < 334 then (if j = 333 then some
    3032579783167 else none) else (if j = 334 then some 2011198652407 else none))) else (if j < 336 then (if j =
    335 then some 2913141678071 else none) else (if j < 337 then (if j = 336 then some 2965755116023 else none)
    else (if j = 337 then some 2972331799799 else none))))))))))
  | 12 => (if j < 150 then (if j < 75 then (if j < 37 then (if j < 18 then (if j < 9 then (if j < 4 then (if j <
    2 then (if j < 1 then (if j = 0 then some 720146741335 else none) else (if j = 1 then some 720145634551 else
    none)) else (if j < 3 then (if j = 2 then some 734239596519 else none) else (if j = 3 then some
    1200244105191 else none))) else (if j < 6 then (if j < 5 then (if j = 4 then some 728485033215 else none)
    else (if j = 5 then some 780158369279 else none)) else (if j < 7 then (if j = 6 then some 793311706623 else
    none) else (if j < 8 then (if j = 7 then some 1740351995391 else none) else (if j = 8 then some 734943139063
    else none))))) else (if j < 13 then (if j < 11 then (if j < 10 then (if j = 9 then some 847685975927 else
    none) else (if j = 10 then some 801649441271 else none)) else (if j < 12 then (if j = 11 then some
    1215041609703 else none) else (if j = 12 then some 1320268308455 else none))) else (if j < 15 then (if j <
    14 then (if j = 13 then some 853323175159 else none) else (if j = 14 then some 1755266939991 else none))
    else (if j < 16 then (if j = 15 then some 1386974436951 else none) else (if j < 17 then (if j = 16 then some
    1800364570711 else none) else (if j = 17 then some 1800363463927 else none)))))) else (if j < 27 then (if j
    < 22 then (if j < 20 then (if j < 19 then (if j = 18 then some 178966525181 else none) else (if j = 19 then
    some 185543178749 else none)) else (if j < 21 then (if j = 20 then some 187304786005 else none) else (if j =
    21 then some 192941948501 else none))) else (if j < 24 then (if j < 23 then (if j = 22 then some
    1132466026581 else none) else (if j = 23 then some 252132178369 else none)) else (if j < 25 then (if j = 24
    then some 1146558881765 else none) else (if j < 26 then (if j = 25 then some 1672692072385 else none) else
    (if j = 26 then some 247317131771 else none))))) else (if j < 32 then (if j < 29 then (if j < 28 then (if j
    = 27 then some 193764029693 else none) else (if j = 28 then some 298990728445 else none)) else (if j < 30
    then (if j = 29 then some 1140804318461 else none) else (if j < 31 then (if j = 30 then some 260470469115
    else none) else (if j = 31 then some 1312737456635 else none)))) else (if j < 34 then (if j < 33 then (if j
    = 32 then some 1340923179515 else none) else (if j = 33 then some 303688333821 else none)) else (if j < 35
    then (if j = 34 then some 253776345537 else none) else (if j < 36 then (if j = 35 then some 306389606337
    else none) else (if j = 36 then some 1689368625089 else none))))))) else (if j < 56 then (if j < 46 then (if
    j < 41 then (if j < 39 then (if j < 38 then (if j = 37 then some 320482464961 else none) else (if j = 38
    then some 320482326613 else none)) else (if j < 40 then (if j = 39 then some 1147263531093 else none) else
    (if j = 40 then some 1380265590593 else none))) else (if j < 43 then (if j < 42 then (if j = 41 then some
    2222079180609 else none) else (if j = 42 then some 1349261441473 else none)) else (if j < 44 then (if j = 43
    then some 372156381633 else none) else (if j < 45 then (if j = 44 then some 1695005171137 else none) else
    (if j = 45 then some 2769821335489 else none))))) else (if j < 51 then (if j < 48 then (if j < 47 then (if j
    = 46 then some 1792716275649 else none) else (if j = 47 then some 1400935175361 else none)) else (if j < 49
    then (if j = 48 then some 1400935037013 else none) else (if j < 50 then (if j = 49 then some 1821841519809
    else none) else (if j = 50 then some 1927068218561 else none)))) else (if j < 53 then (if j < 52 then (if j
    = 51 then some 2227716379841 else none) else (if j = 52 then some 2227716241493 else none)) else (if j < 54
    then (if j = 53 then some 2340459216705 else none) else (if j < 55 then (if j = 54 then some 255758144743
    else none) else (if j = 55 then some 359105795303 else none)))))) else (if j < 65 then (if j < 60 then (if j
    < 58 then (if j < 57 then (if j = 56 then some 599623415895 else none) else (if j = 57 then some
    599622309111 else none)) else (if j < 59 then (if j = 58 then some 424872402519 else none) else (if j = 59
    then some 605260578391 else none))) else (if j < 62 then (if j < 61 then (if j = 60 then some 763099608311
    else none) else (if j = 61 then some 1665043740759 else none)) else (if j < 63 then (if j = 62 then some
    1665042633975 else none) else (if j < 64 then (if j = 63 then some 799741032951 else none) else (if j = 64
    then some 1694168981479 else none))))) else (if j < 70 then (if j < 67 then (if j < 66 then (if j = 65 then
    some 2761468354535 else none) else (if j = 66 then some 796805561855 else none)) else (if j < 68 then (if j
    = 67 then some 808079851007 else none) else (if j < 69 then (if j = 68 then some 1725055368703 else none)
    else (if j = 69 then some 1753241091583 else none)))) else (if j < 72 then (if j < 71 then (if j = 70 then
    some 803264248311 else none) else (if j = 71 then some 855877509111 else none)) else (if j < 73 then (if j =
    72 then some 373903299815 else none) else (if j < 74 then (if j = 73 then some 1696751572215 else none) else
    (if j = 74 then some 1929753493367 else none)))))))) else (if j < 112 then (if j < 93 then (if j < 84 then
    (if j < 79 then (if j < 77 then (if j < 76 then (if j = 75 then some 868091319543 else none) else (if j = 76
    then some 898156197111 else none)) else (if j < 78 then (if j = 77 then some 2762173003863 else none) else
    (if j = 78 then some 2762171897079 else none))) else (if j < 81 then (if j < 80 then (if j = 79 then some
    919765236215 else none) else (if j = 80 then some 1761578826231 else none)) else (if j < 82 then (if j = 81
    then some 2776265859047 else none) else (if j < 83 then (if j = 82 then some 1933511644407 else none) else
    (if j = 83 then some 728675873985 else none))))) else (if j < 88 then (if j < 86 then (if j < 85 then (if j
    = 84 then some 187392866813 else none) else (if j = 85 then some 193969550589 else none)) else (if j < 87
    then (if j = 86 then some 299196249341 else none) else (if j = 87 then some 1141009839357 else none))) else
    (if j < 90 then (if j < 89 then (if j = 88 then some 320805288445 else none) else (if j = 89 then some
    1147586492925 else none)) else (if j < 91 then (if j = 90 then some 324445943893 else none) else (if j < 92
    then (if j = 91 then some 328204058197 else none) else (if j = 92 then some 425914684609 else none))))))
    else (if j < 102 then (if j < 97 then (if j < 95 then (if j < 94 then (if j = 93 then some 425914546261 else
    none) else (if j = 94 then some 2214768425045 else none)) else (if j < 96 then (if j = 95 then some
    2243893665765 else none) else (if j = 96 then some 2762510645697 else none))) else (if j < 99 then (if j <
    98 then (if j = 97 then some 194556755541 else none) else (if j = 98 then some 1149113219157 else none))
    else (if j < 100 then (if j = 99 then some 426619330497 else none) else (if j < 101 then (if j = 100 then
    some 2764154812865 else none) else (if j = 101 then some 431316827733 else none))))) else (if j < 107 then
    (if j < 104 then (if j < 103 then (if j = 102 then some 1152871333461 else none) else (if j = 103 then some
    3310018778305 else none)) else (if j < 105 then (if j = 104 then some 3310018639957 else none) else (if j <
    106 then (if j = 105 then some 2767912927169 else none) else (if j = 106 then some 743121056251 else
    none)))) else (if j < 109 then (if j < 108 then (if j = 107 then some 848347755003 else none) else (if j =
    108 then some 1209125564923 else none)) else (if j < 110 then (if j = 109 then some 328791258365 else none)
    else (if j < 111 then (if j = 110 then some 434017957117 else none) else (if j = 111 then some 1155572462845
    else none))))))) else (if j < 131 then (if j < 121 then (if j < 116 then (if j < 114 then (if j < 113 then
    (if j = 112 then some 1381058245885 else none) else (if j = 113 then some 2222871835901 else none)) else (if
    j < 115 then (if j = 114 then some 876533477883 else none) else (if j = 115 then some 966727791099 else
    none))) else (if j < 118 then (if j < 117 then (if j = 116 then some 3311780385275 else none) else (if j =
    117 then some 2274545889787 else none)) else (if j < 119 then (if j = 118 then some 979881128443 else none)
    else (if j < 120 then (if j = 119 then some 1220399854075 else none) else (if j = 120 then some
    3370030985723 else none))))) else (if j < 126 then (if j < 123 then (if j < 122 then (if j = 121 then some
    1383876803069 else none) else (if j = 122 then some 2285820178939 else none)) else (if j < 124 then (if j =
    123 then some 1388457123777 else none) else (if j < 125 then (if j = 124 then some 1417582367937 else none)
    else (if j = 125 then some 1417582229589 else none)))) else (if j < 128 then (if j < 127 then (if j = 126
    then some 2244363434069 else none) else (if j = 127 then some 2770496614483 else none)) else (if j < 129
    then (if j = 128 then some 2342074023745 else none) else (if j < 130 then (if j = 129 then some
    2784589479873 else none) else (if j = 130 then some 2887937130433 else none)))))) else (if j < 140 then (if
    j < 135 then (if j < 133 then (if j < 132 then (if j = 131 then some 2345832174785 else none) else (if j =
    132 then some 2345832036437 else none)) else (if j < 134 then (if j = 133 then some 736999454807 else none)
    else (if j = 134 then some 736998348023 else none))) else (if j < 137 then (if j < 136 then (if j = 135 then
    some 742636617303 else none) else (if j = 136 then some 780216562935 else none)) else (if j < 138 then (if j
    = 137 then some 801825602039 else none) else (if j < 139 then (if j = 138 then some 1215217770471 else none)
    else (if j = 139 then some 1320444469223 else none))))) else (if j < 145 then (if j < 142 then (if j < 141
    then (if j = 140 then some 194777022335 else none) else (if j = 141 then some 1149333485951 else none)) else
    (if j < 143 then (if j = 142 then some 433416142719 else none) else (if j < 144 then (if j = 143 then some
    1154970648447 else none) else (if j = 144 then some 805348817399 else none)))) else (if j < 147 then (if j <
    146 then (if j = 145 then some 375987868903 else none) else (if j = 146 then some 1698837248087 else none))
    else (if j < 148 then (if j = 147 then some 1698836141303 else none) else (if j < 149 then (if j = 148 then
    some 426722090583 else none) else (if j = 149 then some 607110266455 else none))))))))) else (if j < 225
    then (if j < 187 then (if j < 168 then (if j < 159 then (if j < 154 then (if j < 152 then (if j < 151 then
    (if j = 150 then some 900240766199 else none) else (if j = 151 then some 2764257572951 else none)) else (if
    j < 153 then (if j = 152 then some 2764256466167 else none) else (if j = 153 then some 808167404791 else
    none))) else (if j < 156 then (if j < 155 then (if j = 154 then some 439875427927 else none) else (if j =
    155 then some 1702595362391 else none)) else (if j < 157 then (if j = 156 then some 966008471127 else none)
    else (if j < 158 then (if j = 157 then some 3311061065303 else none) else (if j = 158 then some
    1725142922487 else none))))) else (if j < 163 then (if j < 161 then (if j < 160 then (if j = 159 then some
    919970757111 else none) else (if j = 160 then some 1761784347127 else none)) else (if j < 162 then (if j =
    161 then some 2776471379943 else none) else (if j = 162 then some 917035286015 else none))) else (if j < 165
    then (if j < 164 then (if j = 163 then some 435060309887 else none) else (if j = 164 then some 1156614815615
    else none)) else (if j < 166 then (if j = 165 then some 2772595864831 else none) else (if j < 167 then (if j
    = 166 then some 945221008895 else none) else (if j = 167 then some 2824269200895 else none)))))) else (if j
    < 177 then (if j < 172 then (if j < 170 then (if j < 169 then (if j = 168 then some 1513633972095 else none)
    else (if j = 169 then some 3317520236415 else none)) else (if j < 171 then (if j = 170 then some
    2835543490047 else none) else (if j = 171 then some 809694658047 else none))) else (if j < 174 then (if j <
    173 then (if j = 172 then some 1741702561279 else none) else (if j = 173 then some 1515278139263 else none))
    else (if j < 175 then (if j = 174 then some 3319164403583 else none) else (if j < 176 then (if j = 175 then
    some 988204710399 else none) else (if j = 176 then some 1769888284159 else none))))) else (if j < 182 then
    (if j < 179 then (if j < 178 then (if j = 177 then some 3437544439679 else none) else (if j = 178 then some
    1349804597223 else none)) else (if j < 180 then (if j = 179 then some 921380043255 else none) else (if j <
    181 then (if j = 180 then some 1763193633271 else none) else (if j = 181 then some 1455031295975 else
    none)))) else (if j < 184 then (if j < 183 then (if j = 182 then some 1800774508535 else none) else (if j =
    183 then some 1469124154599 else none)) else (if j < 185 then (if j = 184 then some 1829899752695 else none)
    else (if j < 186 then (if j = 185 then some 1995256100087 else none) else (if j = 186 then some
    2776940041463 else none))))))) else (if j < 206 then (if j < 196 then (if j < 191 then (if j < 189 then (if
    j < 188 then (if j = 187 then some 2889682878327 else none) else (if j = 188 then some 2001832753655 else
    none)) else (if j < 190 then (if j = 189 then some 2843646343671 else none) else (if j = 190 then some
    2895320077559 else none))) else (if j < 193 then (if j < 192 then (if j = 191 then some 796996402625 else
    none) else (if j = 192 then some 743444018369 else none)) else (if j < 194 then (if j = 193 then some
    848670717121 else none) else (if j < 195 then (if j = 194 then some 1209448527041 else none) else (if j =
    195 then some 810149739969 else none))))) else (if j < 201 then (if j < 198 then (if j < 197 then (if j =
    196 then some 1742157643201 else none) else (if j = 197 then some 1755310980545 else none)) else (if j < 199
    then (if j = 198 then some 1387018477505 else none) else (if j < 200 then (if j = 199 then some
    1346501603835 else none) else (if j = 200 then some 262290797051 else none)))) else (if j < 203 then (if j <
    202 then (if j = 201 then some 307387709949 else none) else (if j = 202 then some 328996779261 else none))
    else (if j < 204 then (if j = 203 then some 434223478013 else none) else (if j < 205 then (if j = 204 then
    some 1155777983741 else none) else (if j = 205 then some 1381263766781 else none)))))) else (if j < 215 then
    (if j < 210 then (if j < 208 then (if j < 207 then (if j = 206 then some 2223077356797 else none) else (if j
    = 207 then some 1357775892987 else none)) else (if j < 209 then (if j = 208 then some 440800131581 else
    none) else (if j = 209 then some 1400993757693 else none))) else (if j < 212 then (if j < 211 then (if j =
    210 then some 2227774962173 else none) else (if j = 211 then some 811793907137 else none)) else (if j < 213
    then (if j = 212 then some 1758834195905 else none) else (if j < 214 then (if j = 213 then some 329818865237
    else none) else (if j = 214 then some 442561738837 else none))))) else (if j < 220 then (if j < 217 then (if
    j < 216 then (if j = 215 then some 2231415617621 else none) else (if j = 216 then some 448198901333 else
    none)) else (if j < 218 then (if j = 217 then some 2252085165653 else none) else (if j < 219 then (if j =
    218 then some 3311868328021 else none) else (if j = 219 then some 988424911297 else none)))) else (if j <
    222 then (if j < 221 then (if j = 220 then some 1770108485057 else none) else (if j = 221 then some
    3325961183205 else none)) else (if j < 223 then (if j = 222 then some 878383165947 else none) else (if j <
    224 then (if j = 223 then some 983609864699 else none) else (if j = 224 then some 1224128590331 else
    none)))))))) else (if j < 263 then (if j < 244 then (if j < 234 then (if j < 229 then (if j < 227 then (if j
    < 226 then (if j = 225 then some 1389484587517 else none) else (if j = 226 then some 2291427963387 else
    none)) else (if j < 228 then (if j = 227 then some 1426126042365 else none) else (if j = 228 then some
    449020982525 else none))) else (if j < 231 then (if j < 230 then (if j = 229 then some 2252907246845 else
    none) else (if j = 230 then some 1516320355581 else none)) else (if j < 232 then (if j = 231 then some
    3320206619901 else none) else (if j < 233 then (if j = 232 then some 2343101560061 else none) else (if j =
    233 then some 996763202043 else none))))) else (if j < 239 then (if j < 236 then (if j < 235 then (if j =
    234 then some 2319613686267 else none) else (if j = 235 then some 3371880673787 else none)) else (if j < 237
    then (if j = 236 then some 1521017960957 else none) else (if j < 238 then (if j = 237 then some
    3385034011131 else none) else (if j = 238 then some 2345920117245 else none)))) else (if j < 241 then (if j
    < 240 then (if j = 239 then some 990069078465 else none) else (if j = 240 then some 1771752652225 else
    none)) else (if j < 242 then (if j = 241 then some 1523719233473 else none) else (if j < 243 then (if j =
    242 then some 1537812092097 else none) else (if j = 243 then some 1537811953749 else none)))))) else (if j <
    253 then (if j < 248 then (if j < 246 then (if j < 245 then (if j = 244 then some 3326665832533 else none)
    else (if j = 245 then some 3439408807745 else none)) else (if j < 247 then (if j = 246 then some
    2070521788865 else none) else (if j = 247 then some 3393372273089 else none))) else (if j < 250 then (if j <
    249 then (if j = 248 then some 3445046006977 else none) else (if j = 249 then some 3445045868629 else none))
    else (if j < 251 then (if j = 250 then some 1401346219969 else none) else (if j < 252 then (if j = 251 then
    some 2348386508737 else none) else (if j = 252 then some 2362479367361 else none))))) else (if j < 258 then
    (if j < 255 then (if j < 254 then (if j = 253 then some 2362479229013 else none) else (if j = 254 then some
    803440409079 else none)) else (if j < 256 then (if j = 255 then some 856053669879 else none) else (if j <
    257 then (if j = 256 then some 870146528503 else none) else (if j = 257 then some 915243791607 else none))))
    else (if j < 260 then (if j < 259 then (if j = 258 then some 1388765404759 else none) else (if j = 259 then
    some 1350244999143 else none)) else (if j < 261 then (if j = 260 then some 921820445175 else none) else (if
    j < 262 then (if j = 261 then some 1763634035191 else none) else (if j = 262 then some 1455471697895 else
    none))))))) else (if j < 282 then (if j < 272 then (if j < 267 then (if j < 265 then (if j < 264 then (if j
    = 263 then some 1801214910455 else none) else (if j = 264 then some 1401918742103 else none)) else (if j <
    266 then (if j = 265 then some 1822825086551 else none) else (if j = 266 then some 1935567960151 else
    none))) else (if j < 269 then (if j < 268 then (if j = 267 then some 1935566853367 else none) else (if j =
    268 then some 2348959030871 else none)) else (if j < 270 then (if j = 269 then some 1417773136255 else none)
    else (if j < 271 then (if j = 270 then some 2244554340735 else none) else (if j = 271 then some
    2770687456511 else none))))) else (if j < 277 then (if j < 274 then (if j < 273 then (if j = 272 then some
    2362934376831 else none) else (if j = 273 then some 870851174391 else none)) else (if j < 275 then (if j =
    274 then some 923464612343 else none) else (if j < 276 then (if j = 275 then some 1765278202359 else none)
    else (if j = 276 then some 1938150547447 else none)))) else (if j < 279 then (if j < 278 then (if j = 277
    then some 1967275791607 else none) else (if j = 278 then some 1997340669175 else none)) else (if j < 280
    then (if j = 279 then some 2779025717335 else none) else (if j < 281 then (if j = 280 then some
    2779024610551 else none) else (if j = 281 then some 928162247927 else none)))))) else (if j < 291 then (if j
    < 286 then (if j < 284 then (if j < 283 then (if j = 282 then some 2784662879831 else none) else (if j = 283
    then some 2822242825463 else none)) else (if j < 285 then (if j = 284 then some 2002038274551 else none)
    else (if j = 285 then some 2843851864567 else none))) else (if j < 288 then (if j < 287 then (if j = 286
    then some 929924382207 else none) else (if j = 287 then some 2839037345279 else none)) else (if j < 289 then
    (if j = 288 then some 2379610929535 else none) else (if j < 290 then (if j = 289 then some 2785484961023
    else none) else (if j = 290 then some 2890711659775 else none))))) else (if j < 296 then (if j < 293 then
    (if j < 292 then (if j = 291 then some 2852190682623 else none) else (if j = 292 then some 1470034321383
    else none)) else (if j < 294 then (if j = 293 then some 1830809919479 else none) else (if j < 295 then (if j
    = 294 then some 2003682441719 else none) else (if j = 295 then some 2845496031735 else none)))) else (if j <
    298 then (if j < 297 then (if j = 296 then some 2898109292535 else none) else (if j = 297 then some
    2010259125495 else none)) else (if j < 299 then (if j = 298 then some 2912202151159 else none) else (if j <
    300 then (if j = 299 then some 2957299414263 else none) else (if j = 300 then some 2963876067831 else
    none))))))))))
  | 13 => (if j < 129 then (if j < 64 then (if j < 32 then (if j < 16 then (if j < 8 then (if j < 4 then (if j <
    2 then (if j < 1 then (if j = 0 then some 719207210983 else none) else (if j = 1 then some 720028720639 else
    none)) else (if j < 3 then (if j = 2 then some 778279321087 else none) else (if j = 3 then some 727426891639
    else none))) else (if j < 6 then (if j < 5 then (if j = 4 then some 734004715495 else none) else (if j = 5
    then some 1200009224167 else none)) else (if j < 7 then (if j = 6 then some 793194265687 else none) else (if
    j = 7 then some 845806927735 else none)))) else (if j < 12 then (if j < 10 then (if j < 9 then (if j = 8
    then some 1319328781543 else none) else (if j = 9 then some 1740234554455 else none)) else (if j < 11 then
    (if j = 10 then some 170393352277 else none) else (if j = 11 then some 184486207461 else none))) else (if j
    < 14 then (if j < 13 then (if j = 12 then some 1131526496229 else none) else (if j = 13 then some
    178731644157 else none)) else (if j < 15 then (if j = 14 then some 230405698043 else none) else (if j = 15
    then some 1132348723707 else none))))) else (if j < 24 then (if j < 20 then (if j < 18 then (if j < 17 then
    (if j = 16 then some 243559035387 else none) else (if j = 17 then some 1310858408443 else none)) else (if j
    < 19 then (if j = 18 then some 185190856789 else none) else (if j = 19 then some 297933832001 else none)))
    else (if j < 22 then (if j < 21 then (if j = 20 then some 1139747422017 else none) else (if j = 21 then some
    251897297345 else none)) else (if j < 23 then (if j = 22 then some 1146324000741 else none) else (if j = 23
    then some 1672457191361 else none)))) else (if j < 28 then (if j < 26 then (if j < 25 then (if j = 24 then
    some 1340805738579 else none) else (if j = 25 then some 303571031233 else none)) else (if j < 27 then (if j
    = 26 then some 303570892885 else none) else (if j = 27 then some 1686550049985 else none))) else (if j < 30
    then (if j < 29 then (if j = 28 then some 1378386542401 else none) else (if j = 29 then some 2220200132417
    else none)) else (if j < 31 then (if j = 30 then some 1791776748737 else none) else (if j = 31 then some
    118587626727 else none)))))) else (if j < 48 then (if j < 40 then (if j < 36 then (if j < 34 then (if j < 33
    then (if j = 32 then some 221935277287 else none) else (if j = 33 then some 582711982167 else none)) else
    (if j < 35 then (if j = 34 then some 582710875383 else none) else (if j = 35 then some 596804837351 else
    none))) else (if j < 38 then (if j < 37 then (if j = 36 then some 1664104210407 else none) else (if j = 37
    then some 762982694399 else none)) else (if j < 39 then (if j = 38 then some 1664925720063 else none) else
    (if j = 39 then some 791168417279 else none)))) else (if j < 44 then (if j < 42 then (if j < 41 then (if j =
    40 then some 1723176320511 else none) else (if j = 41 then some 253644215527 else none)) else (if j < 43
    then (if j = 42 then some 1689235324791 else none) else (if j = 43 then some 356991866087 else none))) else
    (if j < 46 then (if j < 45 then (if j = 44 then some 597508379895 else none) else (if j = 45 then some
    830510301047 else none)) else (if j < 47 then (if j = 46 then some 799506151927 else none) else (if j = 47
    then some 1693934100455 else none))))) else (if j < 56 then (if j < 52 then (if j < 50 then (if j < 49 then
    (if j = 48 then some 2761233473511 else none) else (if j = 49 then some 851179885815 else none)) else (if j
    < 51 then (if j = 50 then some 1753123650647 else none) else (if j = 51 then some 1925995396983 else none)))
    else (if j < 54 then (if j < 53 then (if j = 52 then some 178937165053 else none) else (if j = 53 then some
    185513818621 else none)) else (if j < 55 then (if j = 54 then some 125267079251 else none) else (if j = 55
    then some 290623076437 else none)))) else (if j < 60 then (if j < 58 then (if j < 57 then (if j = 56 then
    some 319748317157 else none) else (if j = 57 then some 2213828894693 else none)) else (if j < 59 then (if j
    = 58 then some 187040544853 else none) else (if j = 59 then some 190798659157 else none))) else (if j < 62
    then (if j < 61 then (if j = 60 then some 423800755393 else none) else (if j = 61 then some 423800617045
    else none)) else (if j < 63 then (if j = 62 then some 1115290351701 else none) else (if j = 63 then some
    1144415592421 else none))))))) else (if j < 96 then (if j < 80 then (if j < 72 then (if j < 68 then (if j <
    66 then (if j < 65 then (if j = 64 then some 2760396716481 else none) else (if j = 65 then some 728088670715
    else none)) else (if j < 67 then (if j = 66 then some 193499788541 else none) else (if j = 67 then some
    298726487293 else none))) else (if j < 70 then (if j < 69 then (if j = 68 then some 1140540077309 else none)
    else (if j = 69 then some 425562362363 else none)) else (if j < 71 then (if j = 70 then some 605950538235
    else none) else (if j = 71 then some 831436321275 else none)))) else (if j < 76 then (if j < 74 then (if j <
    73 then (if j = 72 then some 2214416241147 else none) else (if j = 73 then some 739362959867 else none))
    else (if j < 75 then (if j = 74 then some 964848742907 else none) else (if j = 75 then some 3309901337083
    else none))) else (if j < 78 then (if j < 77 then (if j = 76 then some 1175302697467 else none) else (if j =
    77 then some 842710610427 else none)) else (if j < 79 then (if j = 78 then some 1203488420347 else none)
    else (if j = 79 then some 2270787793403 else none))))) else (if j < 88 then (if j < 84 then (if j < 82 then
    (if j < 81 then (if j = 80 then some 320218085461 else none) else (if j = 81 then some 1146999289941 else
    none)) else (if j < 83 then (if j = 82 then some 1380001349441 else none) else (if j = 83 then some
    2221814939457 else none))) else (if j < 86 then (if j < 85 then (if j = 84 then some 2243423903717 else
    none) else (if j = 85 then some 2762040883649 else none)) else (if j < 87 then (if j = 86 then some
    2767678046145 else none) else (if j = 87 then some 1383759500481 else none)))) else (if j < 92 then (if j <
    90 then (if j < 89 then (if j = 88 then some 1383759362133 else none) else (if j = 89 then some
    2285702738003 else none)) else (if j < 91 then (if j = 90 then some 2338315927361 else none) else (if j = 91
    then some 720088021079 else none))) else (if j < 94 then (if j < 93 then (if j = 92 then some 720086914295
    else none) else (if j = 93 then some 734180876263 else none)) else (if j < 95 then (if j = 94 then some
    1200185384935 else none) else (if j = 95 then some 187260811647 else none)))))) else (if j < 112 then (if j
    < 104 then (if j < 100 then (if j < 98 then (if j < 97 then (if j = 96 then some 192897974143 else none)
    else (if j = 97 then some 1132422052223 else none)) else (if j < 99 then (if j = 98 then some 1146514989055
    else none) else (if j = 99 then some 255728784615 else none))) else (if j < 102 then (if j < 101 then (if j
    = 100 then some 359076435175 else none) else (if j = 101 then some 599594055767 else none)) else (if j < 103
    then (if j = 102 then some 599592948983 else none) else (if j = 103 then some 424843042391 else none))))
    else (if j < 108 then (if j < 106 then (if j < 105 then (if j = 104 then some 605231218263 else none) else
    (if j = 105 then some 763070248183 else none)) else (if j < 107 then (if j = 106 then some 1665014380631
    else none) else (if j = 107 then some 1665013273847 else none))) else (if j < 110 then (if j < 109 then (if
    j = 108 then some 799711672823 else none) else (if j = 109 then some 1694139621351 else none)) else (if j <
    111 then (if j = 110 then some 2761438994407 else none) else (if j = 111 then some 736646553087 else
    none))))) else (if j < 120 then (if j < 116 then (if j < 114 then (if j < 113 then (if j = 112 then some
    194542141311 else none) else (if j = 113 then some 1149098604927 else none)) else (if j < 115 then (if j =
    114 then some 900123852287 else none) else (if j = 115 then some 2764139552255 else none))) else (if j < 118
    then (if j < 117 then (if j = 116 then some 431302213503 else none) else (if j = 117 then some 1152856719231
    else none)) else (if j < 119 then (if j = 118 then some 3310004025727 else none) else (if j = 119 then some
    911398141439 else none)))) else (if j < 124 then (if j < 122 then (if j < 121 then (if j = 120 then some
    2820511104511 else none) else (if j = 121 then some 779629886975 else none)) else (if j < 123 then (if j =
    122 then some 432946380671 else none) else (if j = 123 then some 1154500886399 else none))) else (if j < 126
    then (if j < 125 then (if j = 124 then some 807815609855 else none) else (if j = 125 then some 1724791127551
    else none)) else (if j < 127 then (if j = 126 then some 1513399091071 else none) else (if j < 128 then (if j
    = 127 then some 3317285355391 else none) else (if j = 128 then some 1736065416703 else none))))))))) else
    (if j < 193 then (if j < 161 then (if j < 145 then (if j < 137 then (if j < 133 then (if j < 131 then (if j
    < 130 then (if j = 129 then some 801120958967 else none) else (if j = 130 then some 1214513127399 else
    none)) else (if j < 132 then (if j = 131 then some 1319739826151 else none) else (if j = 132 then some
    1348865070311 else none))) else (if j < 135 then (if j < 134 then (if j = 133 then some 371760010471 else
    none) else (if j = 134 then some 1694608282871 else none)) else (if j < 136 then (if j = 135 then some
    1446575603287 else none) else (if j = 136 then some 2769423794039 else none)))) else (if j < 141 then (if j
    < 139 then (if j < 138 then (if j = 137 then some 1792318734199 else none) else (if j = 138 then some
    919500995063 else none)) else (if j < 140 then (if j = 139 then some 1761314585079 else none) else (if j =
    140 then some 2776001617895 else none))) else (if j < 143 then (if j < 142 then (if j = 141 then some
    1452212720871 else none) else (if j = 142 then some 2835191168087 else none)) else (if j < 144 then (if j =
    143 then some 2887803830135 else none) else (if j = 144 then some 1796076885239 else none))))) else (if j <
    153 then (if j < 149 then (if j < 147 then (if j < 146 then (if j = 145 then some 728411632833 else none)
    else (if j = 146 then some 780084968897 else none)) else (if j < 148 then (if j = 147 then some 793238306241
    else none) else (if j = 148 then some 1740278595009 else none))) else (if j < 151 then (if j < 150 then (if
    j = 149 then some 247258411515 else none) else (if j = 150 then some 193705309437 else none)) else (if j <
    152 then (if j = 151 then some 298932008189 else none) else (if j = 152 then some 1140745598205 else
    none)))) else (if j < 157 then (if j < 155 then (if j < 154 then (if j = 153 then some 260411748859 else
    none) else (if j = 154 then some 1312678736379 else none)) else (if j < 156 then (if j = 155 then some
    1340864459259 else none) else (if j = 156 then some 303629613565 else none))) else (if j < 159 then (if j <
    158 then (if j = 157 then some 796761521601 else none) else (if j = 158 then some 262173356115 else none))
    else (if j < 160 then (if j = 159 then some 307270269013 else none) else (if j = 160 then some 327939817045
    else none)))))) else (if j < 177 then (if j < 169 then (if j < 165 then (if j < 163 then (if j < 162 then
    (if j = 161 then some 425650305109 else none) else (if j = 162 then some 2214504183893 else none)) else (if
    j < 164 then (if j = 163 then some 808035810753 else none) else (if j = 164 then some 439743160293 else
    none))) else (if j < 167 then (if j < 166 then (if j = 165 then some 3310928797669 else none) else (if j =
    166 then some 1725011328449 else none)) else (if j < 168 then (if j = 167 then some 1753197051329 else none)
    else (if j = 168 then some 2226717990885 else none)))) else (if j < 173 then (if j < 171 then (if j < 170
    then (if j = 169 then some 743091696123 else none) else (if j = 170 then some 848318394875 else none)) else
    (if j < 172 then (if j = 171 then some 1209096204795 else none) else (if j = 172 then some 328761898237 else
    none))) else (if j < 175 then (if j < 174 then (if j = 173 then some 433988596989 else none) else (if j =
    174 then some 1155543102717 else none)) else (if j < 176 then (if j = 175 then some 1381028885757 else none)
    else (if j = 176 then some 2222842475773 else none))))) else (if j < 185 then (if j < 181 then (if j < 179
    then (if j < 178 then (if j = 177 then some 876504117755 else none) else (if j = 178 then some 966698430971
    else none)) else (if j < 180 then (if j = 179 then some 3311751025147 else none) else (if j = 180 then some
    2274516529659 else none))) else (if j < 183 then (if j < 182 then (if j = 181 then some 979851768315 else
    none) else (if j = 182 then some 1220370493947 else none)) else (if j < 184 then (if j = 183 then some
    3370001625595 else none) else (if j = 184 then some 1383847442941 else none)))) else (if j < 189 then (if j
    < 187 then (if j < 186 then (if j = 185 then some 2285790818811 else none) else (if j = 186 then some
    809679977921 else none)) else (if j < 188 then (if j = 187 then some 1741687881153 else none) else (if j =
    188 then some 1357423571027 else none))) else (if j < 191 then (if j < 190 then (if j = 189 then some
    440447809621 else none) else (if j = 190 then some 1515263459137 else none)) else (if j < 192 then (if j =
    191 then some 3319149723457 else none) else (if j = 192 then some 988190030273 else none))))))) else (if j <
    225 then (if j < 209 then (if j < 201 then (if j < 197 then (if j < 195 then (if j < 194 then (if j = 193
    then some 1769873604033 else none) else (if j = 194 then some 3325726302181 else none)) else (if j < 196
    then (if j = 195 then some 1520900658369 else none) else (if j = 196 then some 1520900520021 else none)))
    else (if j < 199 then (if j < 198 then (if j = 197 then some 3384916570195 else none) else (if j = 198 then
    some 3437529759553 else none)) else (if j < 200 then (if j = 199 then some 1754606337473 else none) else (if
    j = 200 then some 1386313834433 else none)))) else (if j < 205 then (if j < 203 then (if j < 202 then (if j
    = 201 then some 1400406693057 else none) else (if j = 202 then some 1400406554709 else none)) else (if j <
    204 then (if j = 203 then some 2227187759189 else none) else (if j = 204 then some 2339930734401 else
    none))) else (if j < 207 then (if j < 206 then (if j = 205 then some 2345567933633 else none) else (if j =
    206 then some 2345567795285 else none)) else (if j < 208 then (if j = 207 then some 734855058679 else none)
    else (if j = 208 then some 847597895543 else none))))) else (if j < 217 then (if j < 213 then (if j < 211
    then (if j < 210 then (if j = 209 then some 801561360887 else none) else (if j = 210 then some 1214953529319
    else none)) else (if j < 212 then (if j = 211 then some 1320180228071 else none) else (if j = 212 then some
    853235094775 else none))) else (if j < 215 then (if j < 214 then (if j = 213 then some 1755178859607 else
    none) else (if j = 214 then some 1386886356567 else none)) else (if j < 216 then (if j = 215 then some
    1800276490327 else none) else (if j = 216 then some 1800275383543 else none)))) else (if j < 221 then (if j
    < 219 then (if j < 218 then (if j = 217 then some 320408992127 else none) else (if j = 218 then some
    1147190196607 else none)) else (if j < 220 then (if j = 219 then some 1400861702527 else none) else (if j =
    220 then some 2227642907007 else none))) else (if j < 223 then (if j < 222 then (if j = 221 then some
    803205528055 else none) else (if j = 222 then some 855818788855 else none)) else (if j < 224 then (if j =
    223 then some 373844579559 else none) else (if j = 224 then some 1696692851959 else none)))))) else (if j <
    241 then (if j < 233 then (if j < 229 then (if j < 227 then (if j < 226 then (if j = 225 then some
    1929694773111 else none) else (if j = 226 then some 868032599287 else none)) else (if j < 228 then (if j =
    227 then some 898097476855 else none) else (if j = 228 then some 2762114283607 else none))) else (if j < 231
    then (if j < 230 then (if j = 229 then some 2762113176823 else none) else (if j = 230 then some 919706515959
    else none)) else (if j < 232 then (if j = 231 then some 1761520105975 else none) else (if j = 232 then some
    2776207138791 else none)))) else (if j < 237 then (if j < 235 then (if j < 234 then (if j = 233 then some
    1933452924151 else none) else (if j = 234 then some 869794733567 else none)) else (if j < 236 then (if j =
    235 then some 914891996671 else none) else (if j = 236 then some 1417538255231 else none))) else (if j < 239
    then (if j < 238 then (if j = 237 then some 2244319459711 else none) else (if j = 238 then some
    2770452575487 else none)) else (if j < 240 then (if j = 239 then some 928045334015 else none) else (if j =
    240 then some 2822125911551 else none))))) else (if j < 249 then (if j < 245 then (if j < 243 then (if j <
    242 then (if j = 241 then some 2835279248895 else none) else (if j = 242 then some 2345788062079 else none))
    else (if j < 244 then (if j = 243 then some 1349775237095 else none) else (if j = 244 then some 921350683127
    else none))) else (if j < 247 then (if j < 246 then (if j = 245 then some 1763164273143 else none) else (if
    j = 246 then some 1455001935847 else none)) else (if j < 248 then (if j = 247 then some 1800745148407 else
    none) else (if j = 248 then some 1469094794471 else none)))) else (if j < 253 then (if j < 251 then (if j <
    250 then (if j = 249 then some 1829870392567 else none) else (if j = 250 then some 1995226739959 else none))
    else (if j < 252 then (if j = 251 then some 2776910681335 else none) else (if j = 252 then some
    2889653518199 else none))) else (if j < 255 then (if j < 254 then (if j = 253 then some 2001803393527 else
    none) else (if j = 254 then some 2843616983543 else none)) else (if j < 256 then (if j = 255 then some
    2895290717431 else none) else (if j < 257 then (if j = 256 then some 1934980177407 else none) else (if j =
    257 then some 2362464614783 else none))))))))))
  | 14 => (if j < 112 then (if j < 56 then (if j < 28 then (if j < 14 then (if j < 7 then (if j < 3 then (if j <
    1 then (if j = 0 then some 718149672447 else none) else (if j < 2 then (if j = 1 then some 718972329959 else
    none) else (if j = 2 then some 725547843447 else none))) else (if j < 5 then (if j < 4 then (if j = 3 then
    some 778161880151 else none) else (if j = 4 then some 1199069697255 else none)) else (if j < 6 then (if j =
    5 then some 169453821925 else none) else (if j = 6 then some 170276049403 else none)))) else (if j < 10 then
    (if j < 8 then (if j = 7 then some 228526649851 else none) else (if j < 9 then (if j = 8 then some
    1130469675515 else none) else (if j = 9 then some 177674747713 else none))) else (if j < 12 then (if j < 11
    then (if j = 10 then some 184251326437 else none) else (if j = 11 then some 1131291615205 else none)) else
    (if j < 13 then (if j = 12 then some 243441594451 else none) else (if j = 13 then some 296054783809 else
    none))))) else (if j < 21 then (if j < 17 then (if j < 15 then (if j = 14 then some 1137868373825 else none)
    else (if j < 16 then (if j = 15 then some 1310740967507 else none) else (if j = 16 then some 1671517664449
    else none))) else (if j < 19 then (if j < 18 then (if j = 17 then some 101676192999 else none) else (if j =
    18 then some 581772451815 else none)) else (if j < 20 then (if j = 19 then some 221817846271 else none) else
    (if j = 20 then some 582593961471 else none)))) else (if j < 24 then (if j < 22 then (if j = 21 then some
    761103646207 else none) else (if j < 23 then (if j = 22 then some 1663046671871 else none) else (if j = 23
    then some 246128049751 else none))) else (if j < 26 then (if j < 25 then (if j = 24 then some 116473697511
    else none) else (if j = 25 then some 589992132471 else none)) else (if j < 27 then (if j = 26 then some
    596569956327 else none) else (if j = 27 then some 1663869329383 else none)))))) else (if j < 42 then (if j <
    35 then (if j < 31 then (if j < 29 then (if j = 28 then some 791050976343 else none) else (if j < 30 then
    (if j = 29 then some 1685477228407 else none) else (if j = 30 then some 828631252855 else none))) else (if j
    < 33 then (if j < 32 then (if j = 31 then some 1723058879575 else none) else (if j = 32 then some
    110234693715 else none)) else (if j < 34 then (if j = 33 then some 289683546085 else none) else (if j = 34
    then some 123153150035 else none)))) else (if j < 38 then (if j < 36 then (if j = 35 then some 153217677397
    else none) else (if j < 37 then (if j = 36 then some 182342918117 else none) else (if j = 37 then some
    1114350821349 else none))) else (if j < 40 then (if j < 39 then (if j = 38 then some 178467403005 else none)
    else (if j = 39 then some 290270892539 else none)) else (if j < 41 then (if j = 40 then some 590918152699
    else none) else (if j = 41 then some 423683314171 else none))))) else (if j < 49 then (if j < 45 then (if j
    < 43 then (if j = 42 then some 604071490043 else none) else (if j < 44 then (if j = 43 then some
    694265803259 else none) else (if j = 44 then some 1115173048827 else none))) else (if j < 47 then (if j < 46
    then (if j = 45 then some 722451526139 else none) else (if j = 46 then some 827678224891 else none)) else
    (if j < 48 then (if j = 47 then some 2210658144763 else none) else (if j = 48 then some 1173423649275 else
    none)))) else (if j < 52 then (if j < 50 then (if j = 49 then some 184926615637 else none) else (if j < 51
    then (if j = 50 then some 297669590849 else none) else (if j = 51 then some 1139483180865 else none))) else
    (if j < 54 then (if j < 53 then (if j = 52 then some 319278555109 else none) else (if j = 53 then some
    2213359132645 else none)) else (if j < 55 then (if j = 54 then some 1144180711397 else none) else (if j = 55
    then some 2760161835457 else none))))))) else (if j < 84 then (if j < 70 then (if j < 63 then (if j < 59
    then (if j < 57 then (if j = 56 then some 842593169491 else none) else (if j < 58 then (if j = 57 then some
    1203370979411 else none) else (if j = 58 then some 1376243253057 else none))) else (if j < 61 then (if j <
    60 then (if j = 59 then some 2218056843073 else none) else (if j = 60 then some 2270670352467 else none))
    else (if j < 62 then (if j = 61 then some 719148490727 else none) else (if j = 62 then some 170349377919
    else none)))) else (if j < 66 then (if j < 64 then (if j = 63 then some 184442314751 else none) else (if j <
    65 then (if j = 64 then some 1131482603519 else none) else (if j = 65 then some 118558266599 else none)))
    else (if j < 68 then (if j < 67 then (if j = 66 then some 221905917159 else none) else (if j = 67 then some
    582682622039 else none)) else (if j < 69 then (if j = 68 then some 582681515255 else none) else (if j = 69
    then some 596775477223 else none))))) else (if j < 77 then (if j < 73 then (if j < 71 then (if j = 70 then
    some 1664074850279 else none) else (if j < 72 then (if j = 71 then some 187025930623 else none) else (if j =
    72 then some 358959004159 else none))) else (if j < 75 then (if j < 74 then (if j = 73 then some
    599476035071 else none) else (if j = 74 then some 190784044927 else none)) else (if j < 76 then (if j = 75
    then some 423786002815 else none) else (if j = 76 then some 1115275737471 else none)))) else (if j < 80 then
    (if j < 78 then (if j = 77 then some 731009408511 else none) else (if j < 79 then (if j = 78 then some
    1144401059839 else none) else (if j = 79 then some 896365755903 else none))) else (if j < 82 then (if j < 81
    then (if j = 80 then some 2760381455871 else none) else (if j = 81 then some 719500238335 else none)) else
    (if j < 83 then (if j = 82 then some 192428212095 else none) else (if j = 83 then some 1131952290175 else
    none)))))) else (if j < 98 then (if j < 91 then (if j < 87 then (if j < 85 then (if j = 84 then some
    762718453247 else none) else (if j < 86 then (if j = 85 then some 1664661478911 else none) else (if j = 86
    then some 431067332479 else none))) else (if j < 89 then (if j < 88 then (if j = 87 then some 1152621838207
    else none) else (if j = 88 then some 3309769144703 else none)) else (if j < 90 then (if j = 89 then some
    773992742399 else none) else (if j = 90 then some 1721033031167 else none)))) else (if j < 94 then (if j <
    92 then (if j = 91 then some 733476233191 else none) else (if j < 93 then (if j = 92 then some 1199480741863
    else none) else (if j = 93 then some 251500926183 else none))) else (if j < 96 then (if j < 95 then (if j =
    94 then some 364243844695 else none) else (if j = 95 then some 1145927786071 else none)) else (if j < 97
    then (if j = 96 then some 1311284133463 else none) else (if j = 97 then some 1672059649911 else none)))))
    else (if j < 105 then (if j < 101 then (if j < 99 then (if j = 98 then some 799241910775 else none) else (if
    j < 100 then (if j = 99 then some 1693669859303 else none) else (if j = 100 then some 2760969232359 else
    none))) else (if j < 103 then (if j < 102 then (if j = 101 then some 911045819479 else none) else (if j =
    102 then some 1211694552295 else none)) else (if j < 104 then (if j = 103 then some 1444696555095 else none)
    else (if j = 104 then some 2767544745847 else none)))) else (if j < 108 then (if j < 106 then (if j = 105
    then some 2820158782551 else none) else (if j < 107 then (if j = 106 then some 1315042202855 else none) else
    (if j = 107 then some 1735947975767 else none))) else (if j < 110 then (if j < 109 then (if j = 108 then
    some 1788560637815 else none) else (if j = 109 then some 719955320257 else none)) else (if j < 111 then (if
    j = 110 then some 778205920705 else none) else (if j = 111 then some 178672923901 else none)))))))) else (if
    j < 168 then (if j < 140 then (if j < 126 then (if j < 119 then (if j < 115 then (if j < 113 then (if j =
    112 then some 230346977787 else none) else (if j < 114 then (if j = 113 then some 1132290003451 else none)
    else (if j = 114 then some 243500315131 else none))) else (if j < 117 then (if j < 116 then (if j = 115 then
    some 1310799688187 else none) else (if j = 116 then some 247140970579 else none)) else (if j < 118 then (if
    j = 117 then some 125002838099 else none) else (if j = 118 then some 290358835285 else none)))) else (if j <
    122 then (if j < 120 then (if j = 119 then some 259354787777 else none) else (if j < 121 then (if j = 120
    then some 424710774757 else none) else (if j = 121 then some 762938654145 else none))) else (if j < 124 then
    (if j < 123 then (if j = 122 then some 1664881679809 else none) else (if j = 123 then some 791124377025 else
    none)) else (if j < 125 then (if j = 124 then some 302572642277 else none) else (if j = 125 then some
    2211685605349 else none))))) else (if j < 133 then (if j < 129 then (if j < 127 then (if j = 126 then some
    1723132280257 else none) else (if j < 128 then (if j = 127 then some 728059310587 else none) else (if j =
    128 then some 193470428413 else none))) else (if j < 131 then (if j < 130 then (if j = 129 then some
    298697127165 else none) else (if j = 130 then some 1140510717181 else none)) else (if j < 132 then (if j =
    131 then some 425533002235 else none) else (if j = 132 then some 605921178107 else none)))) else (if j < 136
    then (if j < 134 then (if j = 133 then some 831406961147 else none) else (if j < 135 then (if j = 134 then
    some 2214386881019 else none) else (if j = 135 then some 739333599739 else none))) else (if j < 138 then (if
    j < 137 then (if j = 136 then some 964819382779 else none) else (if j = 137 then some 3309871976955 else
    none)) else (if j < 139 then (if j = 138 then some 1175273337339 else none) else (if j = 139 then some
    842681250299 else none)))))) else (if j < 154 then (if j < 147 then (if j < 143 then (if j < 141 then (if j
    = 140 then some 1203459060219 else none) else (if j < 142 then (if j = 141 then some 2270758433275 else
    none) else (if j = 142 then some 779615206849 else none))) else (if j < 145 then (if j < 144 then (if j =
    143 then some 260059426899 else none) else (if j = 144 then some 432931700545 else none)) else (if j < 146
    then (if j = 145 then some 1154486206273 else none) else (if j = 146 then some 1312326414419 else none))))
    else (if j < 150 then (if j < 148 then (if j = 147 then some 807800929729 else none) else (if j < 149 then
    (if j = 148 then some 439508279269 else none) else (if j = 149 then some 3310693916645 else none))) else (if
    j < 152 then (if j < 151 then (if j = 150 then some 1724776447425 else none) else (if j = 151 then some
    979734327379 else none)) else (if j < 153 then (if j = 152 then some 1220253053011 else none) else (if j =
    153 then some 1513384410945 else none))))) else (if j < 161 then (if j < 157 then (if j < 155 then (if j =
    154 then some 3317270675265 else none) else (if j < 156 then (if j = 155 then some 3369884184659 else none)
    else (if j = 156 then some 1736050736577 else none))) else (if j < 159 then (if j < 158 then (if j = 157
    then some 792533663169 else none) else (if j = 158 then some 1739573951937 else none)) else (if j < 160 then
    (if j = 159 then some 1340277256275 else none) else (if j = 160 then some 303042410581 else none)))) else
    (if j < 164 then (if j < 162 then (if j = 161 then some 1377858060097 else none) else (if j < 163 then (if j
    = 162 then some 2219671650113 else none) else (if j = 163 then some 1752727289281 else none))) else (if j <
    166 then (if j < 165 then (if j = 164 then some 2226248228837 else none) else (if j = 165 then some
    1383495259329 else none)) else (if j < 167 then (if j = 166 then some 1383495120981 else none) else (if j =
    167 then some 2285438496851 else none))))))) else (if j < 196 then (if j < 182 then (if j < 175 then (if j <
    171 then (if j < 169 then (if j = 168 then some 2338051686209 else none) else (if j < 170 then (if j = 169
    then some 727338811255 else none) else (if j = 170 then some 733916635111 else none))) else (if j < 173 then
    (if j < 172 then (if j = 171 then some 1199921143783 else none) else (if j = 172 then some 793106185303 else
    none)) else (if j < 174 then (if j = 173 then some 845718847351 else none) else (if j = 174 then some
    1319240701159 else none)))) else (if j < 178 then (if j < 176 then (if j = 175 then some 1740146474071 else
    none) else (if j < 177 then (if j = 176 then some 185117522303 else none) else (if j = 177 then some
    1146250747903 else none))) else (if j < 180 then (if j < 179 then (if j = 178 then some 1340732339455 else
    none) else (if j = 179 then some 303497558399 else none)) else (if j < 181 then (if j = 180 then some
    253585495271 else none) else (if j = 181 then some 1689176604535 else none))))) else (if j < 189 then (if j
    < 185 then (if j < 183 then (if j = 182 then some 356933145831 else none) else (if j < 184 then (if j = 183
    then some 597449659639 else none) else (if j = 184 then some 830451580791 else none))) else (if j < 187 then
    (if j < 186 then (if j = 185 then some 799447431671 else none) else (if j = 186 then some 1693875380199 else
    none)) else (if j < 188 then (if j = 187 then some 2761174753255 else none) else (if j = 188 then some
    851121165559 else none)))) else (if j < 192 then (if j < 190 then (if j = 189 then some 1753064930391 else
    none) else (if j < 191 then (if j = 190 then some 1925936676727 else none) else (if j = 191 then some
    734503263743 else none))) else (if j < 194 then (if j < 193 then (if j = 192 then some 847246753791 else
    none) else (if j = 193 then some 320174111103 else none)) else (if j < 195 then (if j = 194 then some
    1146955315583 else none) else (if j = 195 then some 867915685375 else none)))))) else (if j < 210 then (if j
    < 203 then (if j < 199 then (if j < 197 then (if j = 196 then some 2243380011007 else none) else (if j < 198
    then (if j = 197 then some 897980562943 else none) else (if j = 198 then some 2761996262911 else none)))
    else (if j < 201 then (if j < 200 then (if j = 199 then some 911133900287 else none) else (if j = 200 then
    some 2820246863359 else none)) else (if j < 202 then (if j = 201 then some 1383715387775 else none) else (if
    j = 202 then some 2285658699007 else none)))) else (if j < 206 then (if j < 204 then (if j = 203 then some
    801091598839 else none) else (if j < 205 then (if j = 204 then some 1214483767271 else none) else (if j =
    205 then some 1319710466023 else none))) else (if j < 208 then (if j < 207 then (if j = 206 then some
    1348835710183 else none) else (if j = 207 then some 371730650343 else none)) else (if j < 209 then (if j =
    208 then some 1694578922743 else none) else (if j = 209 then some 1446546243159 else none))))) else (if j <
    217 then (if j < 213 then (if j < 211 then (if j = 210 then some 2769394433911 else none) else (if j < 212
    then (if j = 211 then some 1792289374071 else none) else (if j = 212 then some 919471634935 else none)))
    else (if j < 215 then (if j < 214 then (if j = 213 then some 1761285224951 else none) else (if j = 214 then
    some 2775972257767 else none)) else (if j < 216 then (if j = 215 then some 1452183360743 else none) else (if
    j = 216 then some 2835161807959 else none)))) else (if j < 221 then (if j < 219 then (if j < 218 then (if j
    = 217 then some 2887774470007 else none) else (if j = 218 then some 1796047525111 else none)) else (if j <
    220 then (if j = 219 then some 852648418815 else none) else (if j = 220 then some 1799688707583 else none)))
    else (if j < 223 then (if j < 222 then (if j = 221 then some 1400391940479 else none) else (if j = 222 then
    some 2227173144959 else none)) else (if j < 224 then (if j = 223 then some 1933101129215 else none) else (if
    j = 224 then some 2345553181055 else none)))))))))
  | 15 => (if j < 100 then (if j < 50 then (if j < 25 then (if j < 12 then (if j < 6 then (if j < 3 then (if j <
    1 then (if j = 0 then some 718032231511 else none) else (if j < 2 then (if j = 1 then some 718032803047 else
    none) else (if j = 2 then some 718031632759 else none))) else (if j < 4 then (if j = 3 then some
    168397001211 else none) else (if j < 5 then (if j = 4 then some 169218940901 else none) else (if j = 5 then
    some 175795699521 else none)))) else (if j < 9 then (if j < 7 then (if j = 6 then some 228409208915 else
    none) else (if j < 8 then (if j = 7 then some 1130352163137 else none) else (if j = 8 then some
    1130352234579 else none))) else (if j < 10 then (if j = 9 then some 1130352088293 else none) else (if j < 11
    then (if j = 10 then some 101558761983 else none) else (if j = 11 then some 219938798079 else none))))) else
    (if j < 18 then (if j < 15 then (if j < 13 then (if j = 12 then some 580714913279 else none) else (if j < 14
    then (if j = 13 then some 108957531735 else none) else (if j = 14 then some 581537570791 else none))) else
    (if j < 16 then (if j = 15 then some 242369953367 else none) else (if j < 17 then (if j = 16 then some
    588113084279 else none) else (if j = 17 then some 760986205271 else none)))) else (if j < 21 then (if j < 19
    then (if j = 18 then some 1662929230935 else none) else (if j < 20 then (if j = 19 then some 1662929802471
    else none) else (if j = 20 then some 1662928632183 else none))) else (if j < 23 then (if j < 22 then (if j =
    21 then some 109295173569 else none) else (if j = 22 then some 93088378963 else none)) else (if j < 24 then
    (if j = 23 then some 152278147045 else none) else (if j = 24 then some 153100374523 else none)))))) else (if
    j < 37 then (if j < 31 then (if j < 28 then (if j < 26 then (if j = 25 then some 574006718971 else none)
    else (if j < 27 then (if j = 26 then some 286512796155 else none) else (if j = 27 then some 587160056315
    else none))) else (if j < 29 then (if j = 28 then some 692386755067 else none) else (if j < 30 then (if j =
    29 then some 1113294000635 else none) else (if j = 30 then some 177410506561 else none)))) else (if j < 34
    then (if j < 32 then (if j = 31 then some 289213784037 else none) else (if j < 33 then (if j = 32 then some
    182108037093 else none) else (if j = 33 then some 1114115940325 else none))) else (if j < 35 then (if j = 34
    then some 722334085203 else none) else (if j < 36 then (if j = 35 then some 293911494465 else none) else (if
    j = 36 then some 1135725084481 else none))))) else (if j < 43 then (if j < 40 then (if j < 38 then (if j =
    37 then some 827560783955 else none) else (if j < 39 then (if j = 38 then some 2210540632385 else none) else
    (if j = 39 then some 2210540703827 else none))) else (if j < 41 then (if j = 40 then some 2210540557541 else
    none) else (if j < 42 then (if j = 41 then some 1173306208339 else none) else (if j = 42 then some
    169409929215 else none)))) else (if j < 46 then (if j < 44 then (if j = 43 then some 101646832871 else none)
    else (if j < 45 then (if j = 44 then some 581743091687 else none) else (if j = 45 then some 118440835583
    else none))) else (if j < 48 then (if j < 47 then (if j = 46 then some 123138471167 else none) else (if j =
    47 then some 153203063167 else none)) else (if j < 49 then (if j = 48 then some 182328385535 else none) else
    (if j = 49 then some 355200907775 else none))))))) else (if j < 75 then (if j < 62 then (if j < 56 then (if
    j < 53 then (if j < 51 then (if j = 50 then some 595717938687 else none) else (if j < 52 then (if j = 51
    then some 693429043199 else none) else (if j = 52 then some 1114336288767 else none))) else (if j < 54 then
    (if j = 53 then some 169879615871 else none) else (if j < 55 then (if j = 54 then some 221553605119 else
    none) else (if j = 55 then some 582329720319 else none)))) else (if j < 59 then (if j < 57 then (if j = 56
    then some 190549163903 else none) else (if j < 58 then (if j = 57 then some 423551121791 else none) else (if
    j = 58 then some 1115040856447 else none))) else (if j < 60 then (if j = 59 then some 713863093759 else
    none) else (if j < 61 then (if j = 60 then some 1127254745087 else none) else (if j = 61 then some
    758960356863 else none))))) else (if j < 68 then (if j < 65 then (if j < 63 then (if j = 62 then some
    1660903382527 else none) else (if j < 64 then (if j = 63 then some 718443847655 else none) else (if j = 64
    then some 183855111767 else none))) else (if j < 66 then (if j = 65 then some 228952374871 else none) else
    (if j < 67 then (if j = 66 then some 1130895400535 else none) else (if j = 67 then some 596305715175 else
    none)))) else (if j < 71 then (if j < 69 then (if j = 68 then some 1663605088231 else none) else (if j < 70
    then (if j = 69 then some 730657086551 else none) else (if j = 70 then some 730657658087 else none))) else
    (if j < 73 then (if j < 72 then (if j = 71 then some 362364796503 else none) else (if j = 72 then some
    1144048737879 else none)) else (if j < 74 then (if j = 73 then some 896013433943 else none) else (if j = 74
    then some 2760029133911 else none)))))) else (if j < 87 then (if j < 81 then (if j < 78 then (if j < 76 then
    (if j = 75 then some 2760029705447 else none) else (if j < 77 then (if j = 76 then some 2760028535159 else
    none) else (if j = 77 then some 1174113615447 else none))) else (if j < 79 then (if j = 78 then some
    773875301463 else none) else (if j < 80 then (if j = 79 then some 1194783118567 else none) else (if j = 80
    then some 1307526037079 else none)))) else (if j < 84 then (if j < 82 then (if j = 81 then some
    1668301553527 else none) else (if j < 83 then (if j = 82 then some 1720915590231 else none) else (if j = 83
    then some 718076272065 else none))) else (if j < 85 then (if j = 84 then some 170217329147 else none) else
    (if j < 86 then (if j = 85 then some 228467929595 else none) else (if j = 86 then some 1130410955259 else
    none))))) else (if j < 93 then (if j < 90 then (if j < 88 then (if j = 87 then some 109970452563 else none)
    else (if j < 89 then (if j = 88 then some 124063317953 else none) else (if j = 89 then some 221773806017
    else none))) else (if j < 91 then (if j = 90 then some 582549921217 else none) else (if j < 92 then (if j =
    91 then some 242443354049 else none) else (if j = 92 then some 287540256741 else none)))) else (if j < 96
    then (if j < 94 then (if j = 93 then some 761059605953 else none) else (if j < 95 then (if j = 94 then some
    1663002631617 else none) else (if j = 95 then some 178438042877 else none))) else (if j < 98 then (if j < 97
    then (if j = 96 then some 290241532411 else none) else (if j = 97 then some 590888792571 else none)) else
    (if j < 99 then (if j = 98 then some 423653954043 else none) else (if j = 99 then some 604042129915 else
    none)))))))) else (if j < 150 then (if j < 125 then (if j < 112 then (if j < 106 then (if j < 103 then (if j
    < 101 then (if j = 100 then some 694236443131 else none) else (if j < 102 then (if j = 101 then some
    1115143688699 else none) else (if j = 102 then some 722422166011 else none))) else (if j < 104 then (if j =
    103 then some 827648864763 else none) else (if j < 105 then (if j = 104 then some 2210628784635 else none)
    else (if j = 105 then some 1173394289147 else none)))) else (if j < 109 then (if j < 107 then (if j = 106
    then some 719485558209 else none) else (if j < 108 then (if j = 107 then some 192413531969 else none) else
    (if j = 108 then some 229994655827 else none))) else (if j < 110 then (if j = 109 then some 1131937610049
    else none) else (if j < 111 then (if j = 110 then some 1131937681491 else none) else (if j = 111 then some
    259119906753 else none))))) else (if j < 118 then (if j < 115 then (if j < 113 then (if j = 112 then some
    424475893733 else none) else (if j < 114 then (if j = 113 then some 762703773121 else none) else (if j = 114
    then some 1664646798785 else none))) else (if j < 116 then (if j = 115 then some 739216158803 else none)
    else (if j < 117 then (if j = 116 then some 431052652353 else none) else (if j = 117 then some 1152607158081
    else none)))) else (if j < 121 then (if j < 119 then (if j = 118 then some 964701941843 else none) else (if
    j < 120 then (if j = 119 then some 3309754464577 else none) else (if j = 120 then some 3309754536019 else
    none))) else (if j < 123 then (if j < 122 then (if j = 121 then some 3309754389733 else none) else (if j =
    122 then some 1175155896403 else none)) else (if j < 124 then (if j = 123 then some 773978062273 else none)
    else (if j = 124 then some 1307628797889 else none)))))) else (if j < 137 then (if j < 131 then (if j < 128
    then (if j < 126 then (if j = 125 then some 1721018351041 else none) else (if j < 127 then (if j = 126 then
    some 777501277633 else none) else (if j = 127 then some 242913112147 else none))) else (if j < 129 then (if
    j = 128 then some 295526301505 else none) else (if j < 130 then (if j = 129 then some 1137339891521 else
    none) else (if j = 130 then some 1310212485203 else none)))) else (if j < 134 then (if j < 132 then (if j =
    131 then some 790654614977 else none) else (if j < 133 then (if j = 132 then some 302102880229 else none)
    else (if j = 133 then some 2211215843301 else none))) else (if j < 135 then (if j = 134 then some
    1722662518209 else none) else (if j < 136 then (if j = 135 then some 842328928339 else none) else (if j =
    136 then some 1203106738259 else none))))) else (if j < 143 then (if j < 140 then (if j < 138 then (if j =
    137 then some 1375979011905 else none) else (if j < 139 then (if j = 138 then some 2217792601921 else none)
    else (if j = 139 then some 2270406111315 else none))) else (if j < 141 then (if j = 140 then some
    1735815855553 else none) else (if j < 142 then (if j = 141 then some 718884249575 else none) else (if j =
    142 then some 725459763063 else none)))) else (if j < 146 then (if j < 144 then (if j = 143 then some
    778073799767 else none) else (if j < 145 then (if j = 144 then some 1198981616871 else none) else (if j =
    145 then some 184178073599 else none))) else (if j < 148 then (if j < 147 then (if j = 146 then some
    1131218362367 else none) else (if j = 147 then some 243368195327 else none)) else (if j < 149 then (if j =
    148 then some 1310667568383 else none) else (if j = 149 then some 246069329495 else none))))))) else (if j <
    175 then (if j < 162 then (if j < 156 then (if j < 153 then (if j < 151 then (if j = 150 then some
    116414977255 else none) else (if j < 152 then (if j = 151 then some 589933412215 else none) else (if j = 152
    then some 596511236071 else none))) else (if j < 154 then (if j = 153 then some 1663810609127 else none)
    else (if j < 155 then (if j = 154 then some 790992256087 else none) else (if j = 155 then some 1685418508151
    else none)))) else (if j < 159 then (if j < 157 then (if j = 156 then some 828572532599 else none) else (if
    j < 158 then (if j = 157 then some 1723000159319 else none) else (if j = 158 then some 726987669503 else
    none))) else (if j < 160 then (if j = 159 then some 184882641279 else none) else (if j < 161 then (if j =
    160 then some 319234662399 else none) else (if j = 161 then some 356815714815 else none))))) else (if j <
    168 then (if j < 165 then (if j < 163 then (if j = 162 then some 597332745727 else none) else (if j < 164
    then (if j = 163 then some 830335320063 else none) else (if j = 164 then some 2213315239935 else none)))
    else (if j < 166 then (if j = 165 then some 730745167359 else none) else (if j < 167 then (if j = 166 then
    some 1144136818687 else none) else (if j = 167 then some 896101514751 else none)))) else (if j < 171 then
    (if j < 169 then (if j = 168 then some 2760117214719 else none) else (if j < 170 then (if j = 169 then some
    842549130495 else none) else (if j = 170 then some 1203326940415 else none))) else (if j < 173 then (if j <
    172 then (if j = 171 then some 2270626313471 else none) else (if j = 172 then some 733446873063 else none))
    else (if j < 174 then (if j = 173 then some 1199451381735 else none) else (if j = 174 then some 251471566055
    else none)))))) else (if j < 187 then (if j < 181 then (if j < 178 then (if j < 176 then (if j = 175 then
    some 364214484567 else none) else (if j < 177 then (if j = 176 then some 1145898425943 else none) else (if j
    = 177 then some 1311254773335 else none))) else (if j < 179 then (if j = 178 then some 1672030289783 else
    none) else (if j < 180 then (if j = 179 then some 799212550647 else none) else (if j = 180 then some
    1693640499175 else none)))) else (if j < 184 then (if j < 182 then (if j = 181 then some 2760939872231 else
    none) else (if j < 183 then (if j = 182 then some 911016459351 else none) else (if j = 183 then some
    1211665192167 else none))) else (if j < 185 then (if j = 184 then some 1444667194967 else none) else (if j <
    186 then (if j = 185 then some 2767515385719 else none) else (if j = 186 then some 2820129422423 else
    none))))) else (if j < 193 then (if j < 190 then (if j < 188 then (if j = 187 then some 1315012842727 else
    none) else (if j < 189 then (if j = 188 then some 1735918615639 else none) else (if j = 189 then some
    1788531277687 else none))) else (if j < 191 then (if j = 190 then some 845132824575 else none) else (if j <
    192 then (if j = 191 then some 1318653508095 else none) else (if j = 192 then some 1340262577407 else
    none)))) else (if j < 196 then (if j < 194 then (if j = 193 then some 303027796351 else none) else (if j <
    195 then (if j = 194 then some 850769370623 else none) else (if j = 195 then some 1925585534975 else none)))
    else (if j < 198 then (if j < 197 then (if j = 196 then some 2226233696255 else none) else (if j = 197 then
    some 1383480506751 else none)) else (if j < 199 then (if j = 198 then some 2285423817983 else none) else (if
    j = 199 then some 1795930611199 else none)))))))))
  | 16 => (if j < 80 then (if j < 40 then (if j < 20 then (if j < 10 then (if j < 5 then (if j < 2 then (if j <
    1 then (if j = 0 then some 168279488833 else none) else (if j = 1 then some 168279560275 else none)) else
    (if j < 3 then (if j = 2 then some 168279413989 else none) else (if j < 4 then (if j = 3 then some
    99679713791 else none) else (if j = 4 then some 107078483543 else none)))) else (if j < 7 then (if j < 6
    then (if j = 5 then some 219821357143 else none) else (if j = 6 then some 580597472343 else none)) else (if
    j < 8 then (if j = 7 then some 580598043879 else none) else (if j < 9 then (if j = 8 then some 580596873591
    else none) else (if j = 9 then some 92148858817 else none))))) else (if j < 15 then (if j < 12 then (if j <
    11 then (if j = 10 then some 151221326331 else none) else (if j = 11 then some 572127670779 else none)) else
    (if j < 13 then (if j = 12 then some 108825411521 else none) else (if j < 14 then (if j = 13 then some
    152043266021 else none) else (if j = 14 then some 173652410177 else none)))) else (if j < 17 then (if j < 16
    then (if j = 15 then some 286395283777 else none) else (if j = 16 then some 286395355219 else none)) else
    (if j < 18 then (if j = 17 then some 286395208933 else none) else (if j < 19 then (if j = 18 then some
    587042615379 else none) else (if j = 19 then some 692269314131 else none)))))) else (if j < 30 then (if j <
    25 then (if j < 22 then (if j < 21 then (if j = 20 then some 1113176488257 else none) else (if j = 21 then
    some 1113176559699 else none)) else (if j < 23 then (if j = 22 then some 1113176413413 else none) else (if j
    < 24 then (if j = 23 then some 93073700095 else none) else (if j = 24 then some 114682739199 else none))))
    else (if j < 27 then (if j < 26 then (if j = 25 then some 152263614463 else none) else (if j = 26 then some
    573169958911 else none)) else (if j < 28 then (if j = 27 then some 101294520831 else none) else (if j < 29
    then (if j = 28 then some 122903590143 else none) else (if j = 29 then some 152968182143 else none))))) else
    (if j < 35 then (if j < 32 then (if j < 31 then (if j = 30 then some 165182070783 else none) else (if j = 31
    then some 217795508735 else none)) else (if j < 33 then (if j = 32 then some 578571623935 else none) else
    (if j < 34 then (if j = 33 then some 691315113983 else none) else (if j = 34 then some 1112222359551 else
    none)))) else (if j < 37 then (if j < 36 then (if j = 35 then some 168822726231 else none) else (if j = 36
    then some 581273329639 else none)) else (if j < 38 then (if j = 37 then some 181976063575 else none) else
    (if j < 39 then (if j = 38 then some 354848585815 else none) else (if j = 39 then some 595365616727 else
    none))))))) else (if j < 60 then (if j < 50 then (if j < 45 then (if j < 42 then (if j < 41 then (if j = 40
    then some 595366188263 else none) else (if j = 41 then some 693076721239 else none)) else (if j < 43 then
    (if j = 42 then some 1113983966807 else none) else (if j < 44 then (if j = 43 then some 713745652823 else
    none) else (if j = 44 then some 713746224359 else none)))) else (if j < 47 then (if j < 46 then (if j = 45
    then some 225194278487 else none) else (if j = 46 then some 1127137304151 else none)) else (if j < 48 then
    (if j = 47 then some 758842915927 else none) else (if j < 49 then (if j = 48 then some 1660785941591 else
    none) else (if j = 49 then some 1660786513127 else none))))) else (if j < 55 then (if j < 52 then (if j < 51
    then (if j = 50 then some 1660785342839 else none) else (if j = 51 then some 1172234567255 else none)) else
    (if j < 53 then (if j = 52 then some 168338280955 else none) else (if j < 54 then (if j = 53 then some
    101514721729 else none) else (if j = 54 then some 107151884225 else none)))) else (if j < 57 then (if j < 56
    then (if j = 55 then some 219894757825 else none) else (if j = 56 then some 580670873025 else none)) else
    (if j < 58 then (if j = 57 then some 153071014395 else none) else (if j < 59 then (if j = 58 then some
    573977358843 else none) else (if j = 59 then some 286483436027 else none)))))) else (if j < 70 then (if j <
    65 then (if j < 62 then (if j < 61 then (if j = 60 then some 587130696187 else none) else (if j = 61 then
    some 692357394939 else none)) else (if j < 63 then (if j = 62 then some 1113264640507 else none) else (if j
    < 64 then (if j = 63 then some 169864935745 else none) else (if j = 64 then some 169865007187 else none))))
    else (if j < 67 then (if j < 66 then (if j = 65 then some 123828436929 else none) else (if j = 66 then some
    221538924993 else none)) else (if j < 68 then (if j = 67 then some 582315040193 else none) else (if j < 69
    then (if j = 68 then some 190534483777 else none) else (if j = 69 then some 423536441665 else none))))) else
    (if j < 75 then (if j < 72 then (if j < 71 then (if j = 70 then some 423536513107 else none) else (if j = 71
    then some 423536366821 else none)) else (if j < 73 then (if j = 72 then some 603924688979 else none) else
    (if j < 74 then (if j = 73 then some 694119002195 else none) else (if j = 74 then some 1115026176321 else
    none)))) else (if j < 77 then (if j < 76 then (if j = 75 then some 1115026247763 else none) else (if j = 76
    then some 713848413633 else none)) else (if j < 78 then (if j = 77 then some 225297039297 else none) else
    (if j < 79 then (if j = 78 then some 1127240064961 else none) else (if j = 79 then some 758945676737 else
    none)))))))) else (if j < 120 then (if j < 100 then (if j < 90 then (if j < 85 then (if j < 82 then (if j <
    81 then (if j = 80 then some 1660888702401 else none) else (if j = 81 then some 1172337328065 else none))
    else (if j < 83 then (if j = 82 then some 717371628993 else none) else (if j < 84 then (if j = 83 then some
    175267217217 else none) else (if j = 84 then some 227880726611 else none)))) else (if j < 87 then (if j < 86
    then (if j = 85 then some 1129823680833 else none) else (if j = 86 then some 1129823752275 else none)) else
    (if j < 88 then (if j = 87 then some 241973592001 else none) else (if j < 89 then (if j = 88 then some
    287070494693 else none) else (if j = 89 then some 760589843905 else none))))) else (if j < 95 then (if j <
    92 then (if j < 91 then (if j = 90 then some 1662532869569 else none) else (if j = 91 then some 722069844051
    else none)) else (if j < 93 then (if j = 92 then some 293647253313 else none) else (if j < 94 then (if j =
    93 then some 1135460843329 else none) else (if j = 94 then some 827296542803 else none)))) else (if j < 97
    then (if j < 96 then (if j = 95 then some 2210276391233 else none) else (if j = 96 then some 2210276462675
    else none)) else (if j < 98 then (if j = 97 then some 2210276316389 else none) else (if j < 99 then (if j =
    98 then some 1173041967187 else none) else (if j = 99 then some 773743181249 else none)))))) else (if j <
    110 then (if j < 105 then (if j < 102 then (if j < 101 then (if j = 100 then some 1307393916865 else none)
    else (if j = 101 then some 1720783470017 else none)) else (if j < 103 then (if j = 102 then some
    717944151127 else none) else (if j < 104 then (if j = 103 then some 717944722663 else none) else (if j = 104
    then some 717943552375 else none)))) else (if j < 107 then (if j < 106 then (if j = 105 then some
    169145688063 else none) else (if j = 106 then some 228335809791 else none)) else (if j < 108 then (if j =
    107 then some 1130278835455 else none) else (if j < 109 then (if j = 108 then some 108898811479 else none)
    else (if j = 109 then some 581478850535 else none))))) else (if j < 115 then (if j < 112 then (if j < 111
    then (if j = 110 then some 242311233111 else none) else (if j = 111 then some 588054364023 else none)) else
    (if j < 113 then (if j = 112 then some 760927485015 else none) else (if j < 114 then (if j = 113 then some
    1662870510679 else none) else (if j = 114 then some 1662871082215 else none)))) else (if j < 117 then (if j
    < 116 then (if j = 115 then some 1662869911927 else none) else (if j = 116 then some 116297546239 else
    none)) else (if j < 118 then (if j = 117 then some 289169891327 else none) else (if j < 119 then (if j = 118
    then some 589817151487 else none) else (if j = 119 then some 182064144383 else none))))))) else (if j < 140
    then (if j < 130 then (if j < 125 then (if j < 122 then (if j < 121 then (if j = 120 then some 354936666623
    else none) else (if j = 121 then some 595453697535 else none)) else (if j < 123 then (if j = 122 then some
    693164802047 else none) else (if j < 124 then (if j = 123 then some 1114072047615 else none) else (if j =
    124 then some 722290046207 else none)))) else (if j < 127 then (if j < 126 then (if j = 125 then some
    827516744959 else none) else (if j = 126 then some 2210496664831 else none)) else (if j < 128 then (if j =
    127 then some 1173262169343 else none) else (if j < 129 then (if j = 128 then some 718414487527 else none)
    else (if j = 129 then some 183825751639 else none))))) else (if j < 135 then (if j < 132 then (if j < 131
    then (if j = 130 then some 228923014743 else none) else (if j = 131 then some 1130866040407 else none)) else
    (if j < 133 then (if j = 132 then some 596276355047 else none) else (if j < 134 then (if j = 133 then some
    1663575728103 else none) else (if j = 134 then some 730627726423 else none)))) else (if j < 137 then (if j <
    136 then (if j = 135 then some 730628297959 else none) else (if j = 136 then some 362335436375 else none))
    else (if j < 138 then (if j = 137 then some 1144019377751 else none) else (if j < 139 then (if j = 138 then
    some 895984073815 else none) else (if j = 139 then some 2759999773783 else none)))))) else (if j < 150 then
    (if j < 145 then (if j < 142 then (if j < 141 then (if j = 140 then some 2760000345319 else none) else (if j
    = 141 then some 2759999175031 else none)) else (if j < 143 then (if j = 142 then some 1174084255319 else
    none) else (if j < 144 then (if j = 143 then some 773845941335 else none) else (if j = 144 then some
    1194753758439 else none)))) else (if j < 147 then (if j < 146 then (if j = 145 then some 1307496676951 else
    none) else (if j = 146 then some 1668272193399 else none)) else (if j < 148 then (if j = 147 then some
    1720886230103 else none) else (if j < 149 then (if j = 148 then some 724873740287 else none) else (if j =
    149 then some 1198394423807 else none))))) else (if j < 155 then (if j < 152 then (if j < 151 then (if j =
    150 then some 242898433279 else none) else (if j = 151 then some 1310197806335 else none)) else (if j < 153
    then (if j = 152 then some 302088347647 else none) else (if j < 154 then (if j = 153 then some 1685067366399
    else none) else (if j = 154 then some 828221390847 else none)))) else (if j < 158 then (if j < 156 then (if
    j = 155 then some 2211201310719 else none) else (if j < 157 then (if j = 156 then some 842314249471 else
    none) else (if j = 157 then some 1203092059391 else none))) else (if j < 159 then (if j = 158 then some
    2270391432447 else none) else (if j < 160 then (if j = 159 then some 1314895411711 else none) else (if j =
    160 then some 1788415016959 else none)))))))))
  | 17 => (if j < 47 then (if j < 23 then (if j < 11 then (if j < 5 then (if j < 2 then (if j < 1 then (if j = 0
    then some 99562272855 else none) else (if j = 1 then some 91913977793 else none)) else (if j < 3 then (if j
    = 2 then some 106006836417 else none) else (if j < 4 then (if j = 3 then some 151103813953 else none) else
    (if j = 4 then some 151103885395 else none)))) else (if j < 8 then (if j < 6 then (if j = 5 then some
    151103739109 else none) else (if j < 7 then (if j = 6 then some 572010229843 else none) else (if j = 7 then
    some 92838819071 else none))) else (if j < 9 then (if j = 8 then some 97536424447 else none) else (if j < 10
    then (if j = 9 then some 150149685247 else none) else (if j = 10 then some 571056029695 else none))))) else
    (if j < 17 then (if j < 14 then (if j < 12 then (if j = 11 then some 114330417239 else none) else (if j < 13
    then (if j = 12 then some 151911292503 else none) else (if j = 13 then some 572817636951 else none))) else
    (if j < 15 then (if j = 14 then some 165064629847 else none) else (if j < 16 then (if j = 15 then some
    217678067799 else none) else (if j = 16 then some 578454182999 else none)))) else (if j < 20 then (if j < 18
    then (if j = 17 then some 578454754535 else none) else (if j < 19 then (if j = 18 then some 691197673047
    else none) else (if j = 19 then some 1112104918615 else none))) else (if j < 21 then (if j = 20 then some
    99635673537 else none) else (if j < 22 then (if j = 21 then some 151191966203 else none) else (if j = 22
    then some 572098310651 else none)))))) else (if j < 35 then (if j < 29 then (if j < 26 then (if j < 24 then
    (if j = 23 then some 101279840705 else none) else (if j < 25 then (if j = 24 then some 122888910017 else
    none) else (if j = 25 then some 152953502017 else none))) else (if j < 27 then (if j = 26 then some
    152953573459 else none) else (if j < 28 then (if j = 27 then some 573859917907 else none) else (if j = 28
    then some 165167390657 else none)))) else (if j < 32 then (if j < 30 then (if j = 29 then some 217780828609
    else none) else (if j < 31 then (if j = 30 then some 578556943809 else none) else (if j = 31 then some
    691300433857 else none))) else (if j < 33 then (if j = 32 then some 1112207679425 else none) else (if j < 34
    then (if j = 33 then some 167751006529 else none) else (if j = 34 then some 167751077971 else none))))) else
    (if j < 41 then (if j < 38 then (if j < 36 then (if j = 35 then some 106682122177 else none) else (if j < 37
    then (if j = 36 then some 219424995777 else none) else (if j = 37 then some 580201110977 else none))) else
    (if j < 39 then (if j = 38 then some 173388169025 else none) else (if j < 40 then (if j = 39 then some
    286131042625 else none) else (if j = 40 then some 286131114067 else none)))) else (if j < 44 then (if j < 42
    then (if j = 41 then some 286130967781 else none) else (if j < 43 then (if j = 42 then some 586778374227
    else none) else (if j = 43 then some 692005072979 else none))) else (if j < 45 then (if j = 44 then some
    1112912247105 else none) else (if j < 46 then (if j = 45 then some 1112912318547 else none) else (if j = 46
    then some 713613532609 else none))))))) else (if j < 70 then (if j < 58 then (if j < 52 then (if j < 49 then
    (if j < 48 then (if j = 47 then some 225062158273 else none) else (if j = 48 then some 1127005183937 else
    none)) else (if j < 50 then (if j = 49 then some 758710795713 else none) else (if j < 51 then (if j = 50
    then some 1660653821377 else none) else (if j = 51 then some 1172102447041 else none)))) else (if j < 55
    then (if j < 53 then (if j = 52 then some 168206161151 else none) else (if j < 54 then (if j = 53 then some
    107019763287 else none) else (if j = 54 then some 219762636887 else none))) else (if j < 56 then (if j = 55
    then some 580538752087 else none) else (if j < 57 then (if j = 56 then some 580539323623 else none) else (if
    j = 57 then some 580538153335 else none))))) else (if j < 64 then (if j < 61 then (if j < 59 then (if j = 58
    then some 114418498047 else none) else (if j < 60 then (if j = 59 then some 151999373311 else none) else (if
    j = 60 then some 572905717759 else none))) else (if j < 62 then (if j = 61 then some 286351316223 else none)
    else (if j < 63 then (if j = 62 then some 586998576383 else none) else (if j = 63 then some 692225275135
    else none)))) else (if j < 67 then (if j < 65 then (if j = 64 then some 1113132520703 else none) else (if j
    < 66 then (if j = 65 then some 168793366103 else none) else (if j = 66 then some 581243969511 else none)))
    else (if j < 68 then (if j = 67 then some 181946703447 else none) else (if j < 69 then (if j = 68 then some
    354819225687 else none) else (if j = 69 then some 595336256599 else none)))))) else (if j < 82 then (if j <
    76 then (if j < 73 then (if j < 71 then (if j = 70 then some 595336828135 else none) else (if j < 72 then
    (if j = 71 then some 693047361111 else none) else (if j = 72 then some 1113954606679 else none))) else (if j
    < 74 then (if j = 73 then some 713716292695 else none) else (if j < 75 then (if j = 74 then some
    713716864231 else none) else (if j = 75 then some 225164918359 else none)))) else (if j < 79 then (if j < 77
    then (if j = 76 then some 1127107944023 else none) else (if j < 78 then (if j = 77 then some 758813555799
    else none) else (if j = 78 then some 1660756581463 else none))) else (if j < 80 then (if j = 79 then some
    1660757152999 else none) else (if j < 81 then (if j = 80 then some 1660755982711 else none) else (if j = 81
    then some 1172205207127 else none))))) else (if j < 88 then (if j < 85 then (if j < 83 then (if j = 82 then
    some 717357529599 else none) else (if j < 84 then (if j = 83 then some 227866047743 else none) else (if j =
    84 then some 1129809073407 else none))) else (if j < 86 then (if j = 85 then some 287055962111 else none)
    else (if j < 87 then (if j = 86 then some 587703222271 else none) else (if j = 87 then some 1662518770175
    else none)))) else (if j < 91 then (if j < 89 then (if j = 88 then some 722055165183 else none) else (if j <
    90 then (if j = 89 then some 827281863935 else none) else (if j = 90 then some 2210261783807 else none)))
    else (if j < 92 then (if j = 91 then some 1173027288319 else none) else (if j < 93 then (if j = 92 then some
    1194636327423 else none) else (if j = 93 then some 1668155932671 else none))))))))
  | 18 => (if j < 19 then (if j < 9 then (if j < 4 then (if j < 2 then (if j < 1 then (if j = 0 then some
    90974450881 else none) else (if j = 1 then some 97418983511 else none)) else (if j < 3 then (if j = 2 then
    some 150032244311 else none) else (if j = 3 then some 570938588759 else none))) else (if j < 6 then (if j <
    5 then (if j = 4 then some 92824138945 else none) else (if j = 5 then some 97521744321 else none)) else (if
    j < 7 then (if j = 6 then some 150135005121 else none) else (if j < 8 then (if j = 7 then some 571041349569
    else none) else (if j = 8 then some 99165911489 else none))))) else (if j < 14 then (if j < 11 then (if j <
    10 then (if j = 9 then some 105742595265 else none) else (if j = 10 then some 150839572801 else none)) else
    (if j < 12 then (if j = 11 then some 150839644243 else none) else (if j < 13 then (if j = 12 then some
    571745988691 else none) else (if j = 13 then some 164932509633 else none)))) else (if j < 16 then (if j < 15
    then (if j = 14 then some 217545947585 else none) else (if j = 15 then some 578322062785 else none)) else
    (if j < 17 then (if j = 16 then some 691065552833 else none) else (if j < 18 then (if j = 17 then some
    1111972798401 else none) else (if j = 18 then some 99503552599 else none)))))) else (if j < 28 then (if j <
    23 then (if j < 21 then (if j < 20 then (if j = 19 then some 151059846399 else none) else (if j = 20 then
    some 571966190847 else none)) else (if j < 22 then (if j = 21 then some 114301057111 else none) else (if j =
    22 then some 151881932375 else none))) else (if j < 25 then (if j < 24 then (if j = 23 then some
    572788276823 else none) else (if j = 24 then some 165035269719 else none)) else (if j < 26 then (if j = 25
    then some 217648707671 else none) else (if j < 27 then (if j = 26 then some 578424822871 else none) else (if
    j = 27 then some 578425394407 else none))))) else (if j < 33 then (if j < 30 then (if j < 29 then (if j = 28
    then some 691168312919 else none) else (if j = 29 then some 1112075558487 else none)) else (if j < 31 then
    (if j = 30 then some 167736399103 else none) else (if j < 32 then (if j = 31 then some 580187011583 else
    none) else (if j = 32 then some 286116435199 else none)))) else (if j < 35 then (if j < 34 then (if j = 33
    then some 586763695359 else none) else (if j = 34 then some 691990394111 else none)) else (if j < 36 then
    (if j = 35 then some 1112897639679 else none) else (if j < 37 then (if j = 36 then some 713599433215 else
    none) else (if j = 37 then some 1660639721983 else none)))))))
  | 19 => (if j < 5 then (if j < 2 then (if j < 1 then (if j = 0 then some 90710209729 else none) else (if j = 1
    then some 97286863297 else none)) else (if j < 3 then (if j = 2 then some 149900124097 else none) else (if j
    < 4 then (if j = 3 then some 570806468545 else none) else (if j = 4 then some 97389623383 else none)))) else
    (if j < 7 then (if j < 6 then (if j = 5 then some 150002884183 else none) else (if j = 6 then some
    570909228631 else none)) else (if j < 8 then (if j = 7 then some 150824965375 else none) else (if j < 9 then
    (if j = 8 then some 571731309823 else none) else (if j = 9 then some 578307963391 else none)))))
  | 20 => none
  | _ => none

private def codes (t j : Nat) : Option Nat :=
  if count t ≤ j then none else codesCore t j

private def successors (t j : Nat) : Option Nat := match t with
  | 0 => (if j = 0 then some 68988700677 else none)
  | 1 => (if j < 3 then (if j < 1 then (if j = 0 then some 703756431004174 else none) else (if j < 2 then (if j
    = 1 then some 1374927983631 else none) else (if j = 2 then some 70577589065232 else none))) else (if j < 4
    then (if j = 3 then some 176335122078225 else none) else (if j < 5 then (if j = 4 then some 317348023117843
    else none) else (if j = 5 then some 493614153344020 else none))))
  | 2 => (if j < 10 then (if j < 5 then (if j < 2 then (if j < 1 then (if j = 0 then some 1551136298375193 else
    none) else (if j = 1 then some 1551136432855578 else none)) else (if j < 3 then (if j = 2 then some
    1548186999331867 else none) else (if j < 4 then (if j = 3 then some 3029565185564 else none) else (if j = 4
    then some 73398309625885 else none)))) else (if j < 7 then (if j < 6 then (if j = 5 then some
    1548456786143774 else none) else (if j = 6 then some 143762230619167 else none)) else (if j < 8 then (if j =
    7 then some 211593185996320 else none) else (if j < 9 then (if j = 8 then some 317352460693537 else none)
    else (if j = 9 then some 1549007608633383 else none))))) else (if j < 15 then (if j < 12 then (if j < 11
    then (if j = 10 then some 425238274267176 else none) else (if j = 11 then some 493617912240169 else none))
    else (if j < 13 then (if j = 12 then some 599373837785130 else none) else (if j < 14 then (if j = 13 then
    some 740386740918315 else none) else (if j = 14 then some 1549902710064172 else none)))) else (if j < 17
    then (if j < 16 then (if j = 15 then some 882636859655724 else none) else (if j = 16 then some
    951908105996332 else none)) else (if j < 18 then (if j = 17 then some 1057665772964908 else none) else (if j
    < 19 then (if j = 18 then some 1198678674266156 else none) else (if j = 19 then some 1374944804493356 else
    none))))))
  | 3 => (if j < 22 then (if j < 11 then (if j < 5 then (if j < 2 then (if j < 1 then (if j = 0 then some
    2603653468526626 else none) else (if j = 1 then some 5085377600035 else none)) else (if j < 3 then (if j = 2
    then some 2608738710330404 else none) else (if j < 4 then (if j = 3 then some 2603722189053477 else none)
    else (if j = 4 then some 2608729332134438 else none)))) else (if j < 8 then (if j < 6 then (if j = 5 then
    some 2608729600570407 else none) else (if j < 7 then (if j = 6 then some 2603859644528168 else none) else
    (if j = 7 then some 75454675957801 else none))) else (if j < 9 then (if j = 8 then some 141091020487210 else
    none) else (if j < 10 then (if j = 9 then some 2604203241913387 else none) else (if j = 10 then some
    251385797426732 else none))))) else (if j < 16 then (if j < 13 then (if j < 12 then (if j = 11 then some
    321745951670829 else none) else (if j = 12 then some 2608730659132476 else none)) else (if j < 14 then (if j
    = 13 then some 2608730793612349 else none) else (if j < 15 then (if j = 14 then some 2604546825425982 else
    none) else (if j = 15 then some 427307644261439 else none)))) else (if j < 19 then (if j < 17 then (if j =
    16 then some 497676388963392 else none) else (if j < 18 then (if j = 17 then some 2604814201033793 else
    none) else (if j = 18 then some 568037898490946 else none))) else (if j < 20 then (if j = 19 then some
    634634305836099 else none) else (if j < 21 then (if j = 20 then some 740386748776516 else none) else (if j =
    21 then some 2605433884283973 else none)))))) else (if j < 33 then (if j < 27 then (if j < 24 then (if j <
    23 then (if j = 22 then some 884698455249990 else none) else (if j = 23 then some 951912143295559 else
    none)) else (if j < 25 then (if j = 24 then some 1057671406982217 else none) else (if j < 26 then (if j = 25
    then some 2608733617675338 else none) else (if j = 26 then some 2608733752155722 else none)))) else (if j <
    30 then (if j < 28 then (if j = 27 then some 2606058659668042 else none) else (if j < 29 then (if j = 28
    then some 1201363835970122 else none) else (if j = 29 then some 1271732580410442 else none))) else (if j <
    31 then (if j = 30 then some 2606328982302282 else none) else (if j < 32 then (if j = 31 then some
    1342097037226058 else none) else (if j = 32 then some 1410202333639242 else none))))) else (if j < 38 then
    (if j < 35 then (if j < 34 then (if j = 33 then some 1515961608336970 else none) else (if j = 34 then some
    2606879805838410 else none)) else (if j < 36 then (if j = 35 then some 1623573081920586 else none) else (if
    j < 37 then (if j = 36 then some 1692227060929610 else none) else (if j = 37 then some 1797983522288714 else
    none)))) else (if j < 41 then (if j < 39 then (if j = 38 then some 1938996421235784 else none) else (if j <
    40 then (if j = 39 then some 2607843761230922 else none) else (if j = 40 then some 2116156173882442 else
    none))) else (if j < 42 then (if j = 41 then some 2185770346517578 else none) else (if j < 43 then (if j =
    42 then some 2291528683263050 else none) else (if j = 43 then some 2432541586395210 else none)))))))
  | 4 => (if j < 37 then (if j < 18 then (if j < 9 then (if j < 4 then (if j < 2 then (if j < 1 then (if j = 0
    then some 3560562249175589 else none) else (if j = 1 then some 6954225243174 else none)) else (if j < 3 then
    (if j = 2 then some 3560562408828455 else none) else (if j = 3 then some 3560562677264424 else none))) else
    (if j < 6 then (if j < 5 then (if j = 4 then some 3553772577501737 else none) else (if j = 5 then some
    42138597078058 else none)) else (if j < 7 then (if j = 6 then some 3553841321883179 else none) else (if j <
    8 then (if j = 7 then some 3553910041360940 else none) else (if j = 8 then some 147678853086253 else
    none))))) else (if j < 13 then (if j < 11 then (if j < 10 then (if j = 9 then some 3560563079922734 else
    none) else (if j = 10 then some 211600851355183 else none)) else (if j < 12 then (if j = 11 then some
    3554184919271472 else none) else (if j = 12 then some 3554253616237130 else none))) else (if j < 15 then (if
    j < 14 then (if j = 13 then some 323601362373195 else none) else (if j = 14 then some 3560575809407564 else
    none)) else (if j < 16 then (if j = 15 then some 3554322337548877 else none) else (if j < 17 then (if j = 16
    then some 3560564019481166 else none) else (if j = 17 then some 3560564153698895 else none)))))) else (if j
    < 27 then (if j < 22 then (if j < 20 then (if j < 19 then (if j = 18 then some 3554459775191632 else none)
    else (if j = 19 then some 393982320888401 else none)) else (if j < 21 then (if j = 20 then some
    464351065852498 else none) else (if j = 21 then some 3554723400793683 else none))) else (if j < 24 then (if
    j < 23 then (if j = 22 then some 534708825112660 else none) else (if j = 23 then some 599384858575445 else
    none)) else (if j < 25 then (if j = 24 then some 710630954027606 else none) else (if j < 26 then (if j = 25
    then some 3560565630093912 else none) else (if j = 26 then some 3560565898529369 else none))))) else (if j <
    32 then (if j < 29 then (if j < 28 then (if j = 27 then some 3555284430932570 else none) else (if j = 28
    then some 816184741382747 else none)) else (if j < 30 then (if j = 29 then some 881409571998300 else none)
    else (if j < 31 then (if j = 30 then some 3555696729442913 else none) else (if j = 31 then some
    1027301022157410 else none)))) else (if j < 34 then (if j < 33 then (if j = 32 then some 1092919013722723
    else none) else (if j = 33 then some 1203214042319460 else none)) else (if j < 35 then (if j = 34 then some
    3556177769161317 else none) else (if j < 36 then (if j = 35 then some 1308767546532965 else none) else (if j
    = 36 then some 3560575816197733 else none))))))) else (if j < 55 then (if j < 46 then (if j < 41 then (if j
    < 39 then (if j < 38 then (if j = 37 then some 3556246489688165 else none) else (if j = 38 then some
    3560567777557093 else none)) else (if j < 40 then (if j = 39 then some 3560568045993061 else none) else (if
    j = 40 then some 3556383942540901 else none))) else (if j < 43 then (if j < 42 then (if j = 41 then some
    1379136842268773 else none) else (if j = 42 then some 1445459042009701 else none)) else (if j < 44 then (if
    j = 43 then some 3556727539928165 else none) else (if j < 45 then (if j = 44 then some 1555066621562469 else
    none) else (if j = 45 then some 1625428117983845 else none))))) else (if j < 50 then (if j < 48 then (if j <
    47 then (if j = 46 then some 3560569107171941 else none) else (if j = 47 then some 3560569241651813 else
    none)) else (if j < 49 then (if j = 48 then some 3557071126055525 else none) else (if j = 49 then some
    1730988471011941 else none))) else (if j < 52 then (if j < 51 then (if j = 50 then some 1801357215451749
    else none) else (if j = 51 then some 3557339841201253 else none)) else (if j < 53 then (if j = 52 then some
    1871720064779877 else none) else (if j < 54 then (if j = 53 then some 1939002338084965 else none) else (if j
    = 54 then some 2044761612783717 else none)))))) else (if j < 64 then (if j < 59 then (if j < 57 then (if j <
    56 then (if j = 55 then some 3557890661599837 else none) else (if j = 56 then some 2153196106336862 else
    none)) else (if j < 58 then (if j = 57 then some 2221027062237791 else none) else (if j = 58 then some
    2326781916138080 else none))) else (if j < 61 then (if j < 60 then (if j = 59 then some 2467798703983205
    else none) else (if j = 60 then some 3560572469168741 else none)) else (if j < 62 then (if j = 61 then some
    3560572603648613 else none) else (if j < 63 then (if j = 62 then some 3558789119527525 else none) else (if j
    = 63 then some 2610597779786341 else none))))) else (if j < 69 then (if j < 66 then (if j < 65 then (if j =
    64 then some 2680966524488293 else none) else (if j = 65 then some 3559061183580773 else none)) else (if j <
    67 then (if j = 66 then some 2751332722461285 else none) else (if j < 68 then (if j = 67 then some
    2820329623046757 else none) else (if j = 68 then some 2926086754446949 else none)))) else (if j < 71 then
    (if j < 70 then (if j = 69 then some 3559749720521317 else none) else (if j = 70 then some 3103177785523301
    else none)) else (if j < 72 then (if j = 71 then some 3172860542893669 else none) else (if j < 73 then (if j
    = 72 then some 3278619010976357 else none) else (if j = 73 then some 3419632183331429 else none))))))))
  | 5 => (if j < 50 then (if j < 25 then (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then (if j = 0
    then some 4573985821955114 else none) else (if j < 2 then (if j = 1 then some 4574054540652075 else none)
    else (if j = 2 then some 44118174085164 else none))) else (if j < 4 then (if j = 3 then some
    4582919385920045 else none) else (if j < 5 then (if j = 4 then some 4582902340270638 else none) else (if j =
    5 then some 105845444852783 else none)))) else (if j < 9 then (if j < 7 then (if j = 6 then some
    4574398170810928 else none) else (if j < 8 then (if j = 7 then some 184856366042161 else none) else (if j =
    8 then some 290409750745138 else none))) else (if j < 10 then (if j = 9 then some 4582903249175638 else
    none) else (if j < 11 then (if j = 10 then some 360794706740311 else none) else (if j = 11 then some
    4574741737833560 else none))))) else (if j < 18 then (if j < 15 then (if j < 13 then (if j = 12 then some
    395963239564377 else none) else (if j < 14 then (if j = 13 then some 4582919356875866 else none) else (if j
    = 14 then some 4574810459407451 else none))) else (if j < 16 then (if j = 15 then some 4574863906324060 else
    none) else (if j < 17 then (if j = 16 then some 466332819144797 else none) else (if j = 17 then some
    4575016646099550 else none)))) else (if j < 21 then (if j < 19 then (if j = 18 then some 501517057016927
    else none) else (if j < 20 then (if j = 19 then some 564135638091360 else none) else (if j = 20 then some
    4582904487806049 else none))) else (if j < 23 then (if j < 22 then (if j = 21 then some 677454084113506 else
    none) else (if j = 22 then some 4575414467449443 else none)) else (if j < 24 then (if j = 23 then some
    4582905024676968 else none) else (if j = 24 then some 4582905293112425 else none)))))) else (if j < 37 then
    (if j < 31 then (if j < 28 then (if j < 26 then (if j = 25 then some 4575635094176874 else none) else (if j
    < 27 then (if j = 26 then some 818191545468011 else none) else (if j = 27 then some 4575703840916588 else
    none))) else (if j < 29 then (if j = 28 then some 916652892376685 else none) else (if j < 30 then (if j = 29
    then some 4575978692871288 else none) else (if j = 30 then some 1029284357538937 else none)))) else (if j <
    34 then (if j < 32 then (if j = 31 then some 4576171858134138 else none) else (if j < 33 then (if j = 32
    then some 1099653798495355 else none) else (if j = 33 then some 1163438198948988 else none))) else (if j <
    35 then (if j = 34 then some 4582906903725182 else none) else (if j < 36 then (if j = 35 then some
    1304450565997695 else none) else (if j = 36 then some 4576734609736833 else none))))) else (if j < 43 then
    (if j < 40 then (if j < 38 then (if j = 37 then some 4582907552753282 else none) else (if j < 39 then (if j
    = 38 then some 1486694621145218 else none) else (if j = 39 then some 4582907708997250 else none))) else (if
    j < 41 then (if j = 40 then some 4582907977433218 else none) else (if j < 42 then (if j = 41 then some
    4577009489445506 else none) else (if j = 42 then some 1521878992979074 else none)))) else (if j < 46 then
    (if j < 44 then (if j = 43 then some 4577078230419074 else none) else (if j < 45 then (if j = 44 then some
    4577146949900930 else none) else (if j = 45 then some 1627420990413954 else none))) else (if j < 48 then (if
    j < 47 then (if j = 46 then some 4582908380095618 else none) else (if j = 47 then some 1692234597049986 else
    none)) else (if j < 49 then (if j = 48 then some 4577421827811970 else none) else (if j = 49 then some
    4577490528437378 else none))))))) else (if j < 75 then (if j < 62 then (if j < 56 then (if j < 53 then (if j
    < 51 then (if j = 50 then some 1803343503361154 else none) else (if j < 52 then (if j = 51 then some
    4582919367623810 else none) else (if j = 52 then some 4577559248962690 else none))) else (if j < 54 then (if
    j = 53 then some 4582909319612546 else none) else (if j < 55 then (if j = 54 then some 4582909588048514 else
    none) else (if j = 55 then some 4577696705711234 else none)))) else (if j < 59 then (if j < 57 then (if j =
    56 then some 1873712802991746 else none) else (if j < 58 then (if j = 57 then some 1939006219915394 else
    none) else (if j = 58 then some 4578040303099522 else none))) else (if j < 60 then (if j = 59 then some
    2049644595552386 else none) else (if j < 61 then (if j = 60 then some 2120004078708866 else none) else (if j
    = 61 then some 4582910645568622 else none))))) else (if j < 68 then (if j < 65 then (if j < 63 then (if j =
    62 then some 4582910914266223 else none) else (if j < 64 then (if j = 63 then some 4578383885567088 else
    none) else (if j = 64 then some 2225557851407473 else none))) else (if j < 66 then (if j = 65 then some
    2291537139532914 else none) else (if j < 67 then (if j = 66 then some 4578719444829299 else none) else (if j
    = 67 then some 2401480531838068 else none)))) else (if j < 71 then (if j < 69 then (if j = 68 then some
    2467802597098613 else none) else (if j < 70 then (if j = 69 then some 2573554504213110 else none) else (if j
    = 70 then some 4579345959814274 else none))) else (if j < 73 then (if j < 72 then (if j = 71 then some
    2718147652158594 else none) else (if j = 72 then some 2785080435606658 else none)) else (if j < 74 then (if
    j = 73 then some 2894063205418112 else none) else (if j = 74 then some 4579895719036034 else none)))))) else
    (if j < 88 then (if j < 81 then (if j < 78 then (if j < 76 then (if j = 75 then some 3034801233003650 else
    none) else (if j < 77 then (if j = 76 then some 4582919377323138 else none) else (if j = 77 then some
    4579964440347778 else none))) else (if j < 79 then (if j = 78 then some 4582914017264770 else none) else (if
    j < 80 then (if j = 79 then some 4582914151482498 else none) else (if j = 80 then some 4580101877990530 else
    none)))) else (if j < 84 then (if j < 82 then (if j = 81 then some 3105175749067906 else none) else (if j <
    83 then (if j = 82 then some 3175544494032002 else none) else (if j = 83 then some 4580371933481090 else
    none))) else (if j < 86 then (if j < 85 then (if j = 84 then some 3245908683180674 else none) else (if j =
    85 then some 3313876809075842 else none)) else (if j < 87 then (if j = 86 then some 3421830812075138 else
    none) else (if j = 87 then some 3525391593309309 else none))))) else (if j < 94 then (if j < 91 then (if j <
    89 then (if j = 88 then some 4582916164738178 else none) else (if j < 90 then (if j = 89 then some
    4582916433174146 else none) else (if j = 90 then some 4581201399046274 else none))) else (if j < 92 then (if
    j = 91 then some 3668122624647810 else none) else (if j < 93 then (if j = 92 then some 3736913902363778 else
    none) else (if j = 93 then some 4581611296064642 else none)))) else (if j < 97 then (if j < 95 then (if j =
    94 then some 3879229793043586 else none) else (if j < 96 then (if j = 95 then some 3948432454124674 else
    none) else (if j = 96 then some 4054189987131010 else none))) else (if j < 99 then (if j < 98 then (if j =
    97 then some 4582300908586114 else none) else (if j = 98 then some 4231075663250562 else none)) else (if j <
    100 then (if j = 99 then some 4300962567617154 else none) else (if j = 100 then some 4442181494964354 else
    none))))))))
  | 6 => (if j < 65 then (if j < 32 then (if j < 16 then (if j < 8 then (if j < 4 then (if j < 2 then (if j < 1
    then (if j = 0 then some 6028301610521652 else none) else (if j = 1 then some 6028278658509877 else none))
    else (if j < 3 then (if j = 2 then some 11773983600182 else none) else (if j = 3 then some 6016688019487287
    else none))) else (if j < 6 then (if j < 5 then (if j = 4 then some 46958356216888 else none) else (if j = 5
    then some 6016734367339065 else none)) else (if j < 7 then (if j = 6 then some 117304862725178 else none)
    else (if j = 7 then some 152511514957371 else none)))) else (if j < 12 then (if j < 10 then (if j < 9 then
    (if j = 8 then some 6016941062643772 else none) else (if j = 9 then some 282116448084541 else none)) else
    (if j < 11 then (if j = 10 then some 6017237778257510 else none) else (if j = 11 then some 6028280137340519
    else none))) else (if j < 14 then (if j < 13 then (if j = 12 then some 398802080061032 else none) else (if j
    = 13 then some 6028280715820649 else none)) else (if j < 15 then (if j = 14 then some 6017354050584682 else
    none) else (if j = 15 then some 433965687915115 else none))))) else (if j < 24 then (if j < 20 then (if j <
    18 then (if j < 17 then (if j = 16 then some 6017512655570028 else none) else (if j = 17 then some
    469170823644781 else none)) else (if j < 19 then (if j = 18 then some 528888049715310 else none) else (if j
    = 19 then some 6028301653857903 else none))) else (if j < 22 then (if j < 21 then (if j = 20 then some
    599394272172144 else none) else (if j = 21 then some 680256963634289 else none)) else (if j < 23 then (if j
    = 22 then some 6017925012809330 else none) else (if j = 23 then some 6018062413289085 else none)))) else (if
    j < 28 then (if j < 26 then (if j < 25 then (if j = 24 then some 785810310125182 else none) else (if j = 25
    then some 6028301653857919 else none)) else (if j < 27 then (if j = 26 then some 6018249148619392 else none)
    else (if j = 27 then some 856179763600513 else none))) else (if j < 30 then (if j < 29 then (if j = 28 then
    some 916672096263810 else none) else (if j = 29 then some 6028282558240406 else none)) else (if j < 31 then
    (if j = 30 then some 1022431336683159 else none) else (if j = 31 then some 6018662539286168 else none))))))
    else (if j < 48 then (if j < 40 then (if j < 36 then (if j < 34 then (if j < 33 then (if j = 32 then some
    1102471442028185 else none) else (if j = 33 then some 6018818330941082 else none)) else (if j < 35 then (if
    j = 34 then some 1137655645034139 else none) else (if j = 35 then some 1198696794248860 else none))) else
    (if j < 38 then (if j < 37 then (if j = 36 then some 1304456103548573 else none) else (if j = 37 then some
    6019436808328867 else none)) else (if j < 39 then (if j = 38 then some 1454316069672612 else none) else (if
    j = 39 then some 1586464193074853 else none)))) else (if j < 44 then (if j < 42 then (if j < 41 then (if j =
    40 then some 1700607480649385 else none) else (if j = 41 then some 6019970491045546 else none)) else (if j <
    43 then (if j = 42 then some 6020124006972587 else none) else (if j = 43 then some 6020192725667499 else
    none))) else (if j < 46 then (if j < 45 then (if j = 44 then some 1876530014228651 else none) else (if j =
    45 then some 6028301653807787 else none)) else (if j < 47 then (if j = 46 then some 6028286084559019 else
    none) else (if j = 47 then some 1939011722850987 else none))))) else (if j < 56 then (if j < 52 then (if j <
    50 then (if j < 49 then (if j = 48 then some 6020536352947883 else none) else (if j = 49 then some
    2017268203307179 else none)) else (if j < 51 then (if j = 50 then some 2122821588011179 else none) else (if
    j = 51 then some 6028286996600491 else none))) else (if j < 54 then (if j < 53 then (if j = 52 then some
    2193205069698731 else none) else (if j = 53 then some 6028287158293675 else none)) else (if j < 55 then (if
    j = 54 then some 6028287426729643 else none) else (if j = 55 then some 6020948642797739 else none)))) else
    (if j < 60 then (if j < 58 then (if j < 57 then (if j = 56 then some 2228389441477291 else none) else (if j
    = 57 then some 6021017389276331 else none)) else (if j < 59 then (if j = 58 then some 6021086108759211 else
    none) else (if j = 59 then some 2333928625845931 else none))) else (if j < 62 then (if j < 61 then (if j =
    60 then some 6028287829394091 else none) else (if j = 61 then some 2397301942043819 else none)) else (if j <
    63 then (if j = 62 then some 6021360986671787 else none) else (if j < 64 then (if j = 63 then some
    6028288207967875 else none) else (if j = 64 then some 6028288476665476 else none)))))))) else (if j < 97
    then (if j < 81 then (if j < 73 then (if j < 69 then (if j < 67 then (if j < 66 then (if j = 65 then some
    6021498402854533 else none) else (if j = 66 then some 2509864422430342 else none)) else (if j < 68 then (if
    j = 67 then some 6021567123117703 else none) else (if j = 68 then some 6028288903173768 else none))) else
    (if j < 71 then (if j < 70 then (if j = 69 then some 6028289171609225 else none) else (if j = 70 then some
    6021704560498314 else none)) else (if j < 72 then (if j = 71 then some 2615404921443979 else none) else (if
    j = 72 then some 2679326652323468 else none)))) else (if j < 77 then (if j < 75 then (if j < 74 then (if j =
    73 then some 6022036101838989 else none) else (if j = 74 then some 2791327610485390 else none)) else (if j <
    76 then (if j = 75 then some 2855592132394127 else none) else (if j = 76 then some 2961339998586512 else
    none))) else (if j < 79 then (if j < 78 then (if j = 77 then some 6022597916055211 else none) else (if j =
    78 then some 3107987743659691 else none)) else (if j < 80 then (if j = 79 then some 6022804095719083 else
    none) else (if j = 80 then some 3178367514662571 else none))))) else (if j < 89 then (if j < 85 then (if j <
    83 then (if j < 82 then (if j = 81 then some 3243365804889758 else none) else (if j = 82 then some
    6028291433911974 else none)) else (if j < 84 then (if j = 83 then some 3349135395477159 else none) else (if
    j = 84 then some 3424648321390248 else none))) else (if j < 87 then (if j < 86 then (if j = 85 then some
    6023422552659627 else none) else (if j = 86 then some 6028292375533227 else none)) else (if j < 88 then (if
    j = 87 then some 3600579964524203 else none) else (if j = 88 then some 6023628712400555 else none)))) else
    (if j < 93 then (if j < 91 then (if j < 90 then (if j = 89 then some 3635755342452395 else none) else (if j
    = 90 then some 6028301638129323 else none)) else (if j < 92 then (if j = 91 then some 6023697433974443 else
    none) else (if j = 92 then some 6023757712647851 else none))) else (if j < 95 then (if j < 94 then (if j =
    93 then some 3706124908685483 else none) else (if j = 94 then some 6023903607319211 else none)) else (if j <
    96 then (if j = 95 then some 3741309146557611 else none) else (if j = 96 then some 3807425589210795 else
    none)))))) else (if j < 113 then (if j < 105 then (if j < 101 then (if j < 99 then (if j < 98 then (if j =
    97 then some 6028293600794283 else none) else (if j = 98 then some 3917239328528043 else none)) else (if j <
    100 then (if j = 99 then some 6024308273772715 else none) else (if j = 100 then some 6024514821510815 else
    none))) else (if j < 103 then (if j < 102 then (if j = 101 then some 4057969824454304 else none) else (if j
    = 102 then some 4124703416211105 else none)) else (if j < 104 then (if j = 103 then some 4230456126822050
    else none) else (if j = 104 then some 6028295479821995 else none)))) else (if j < 109 then (if j < 107 then
    (if j < 106 then (if j = 105 then some 6028295748257963 else none) else (if j = 106 then some
    6025209266113195 else none)) else (if j < 108 then (if j = 107 then some 4409820526742699 else none) else
    (if j = 108 then some 6025277996863147 else none))) else (if j < 111 then (if j < 110 then (if j = 109 then
    some 4512481933077163 else none) else (if j = 110 then some 6028296544409259 else none)) else (if j < 112
    then (if j = 111 then some 6028296813106859 else none) else (if j = 112 then some 6025621586400939 else
    none))))) else (if j < 121 then (if j < 117 then (if j < 115 then (if j < 114 then (if j = 113 then some
    4620921796646571 else none) else (if j = 114 then some 4688752886765227 else none)) else (if j < 116 then
    (if j = 115 then some 6025960762450603 else none) else (if j = 116 then some 4796844469986475 else none)))
    else (if j < 119 then (if j < 118 then (if j = 117 then some 4865018344318635 else none) else (if j = 118
    then some 4970773868259499 else none)) else (if j < 120 then (if j = 119 then some 5111786771404459 else
    none) else (if j = 120 then some 6026858539865771 else none)))) else (if j < 125 then (if j < 123 then (if j
    < 122 then (if j = 121 then some 5289427150919339 else none) else (if j = 122 then some 6027062421569195
    else none)) else (if j < 124 then (if j = 123 then some 5359796570898603 else none) else (if j = 124 then
    some 5429067813044907 else none))) else (if j < 127 then (if j < 126 then (if j = 125 then some
    5605331930011307 else none) else (if j = 126 then some 6028300580113579 else none)) else (if j < 128 then
    (if j = 127 then some 5746345639235243 else none) else (if j < 129 then (if j = 128 then some
    5852379255756459 else none) else (if j = 129 then some 6028164214642347 else none)))))))))
  | 7 => (if j < 85 then (if j < 42 then (if j < 21 then (if j < 10 then (if j < 5 then (if j < 2 then (if j < 1
    then (if j = 0 then some 8249254834086974 else none) else (if j = 1 then some 8233174476796991 else none))
    else (if j < 3 then (if j = 2 then some 16111765829184 else none) else (if j < 4 then (if j = 3 then some
    8249223756141121 else none) else (if j = 4 then some 8233243256575042 else none)))) else (if j < 7 then (if
    j < 6 then (if j = 5 then some 86480510539331 else none) else (if j = 6 then some 8249224293018180 else
    none)) else (if j < 8 then (if j = 7 then some 121634474716229 else none) else (if j < 9 then (if j = 8 then
    some 8233518134488646 else none) else (if j = 9 then some 156849314230343 else none))))) else (if j < 15
    then (if j < 12 then (if j < 11 then (if j = 10 then some 8249254837081209 else none) else (if j = 11 then
    some 8233724235601018 else none)) else (if j < 13 then (if j = 12 then some 8249224829876347 else none) else
    (if j < 14 then (if j = 13 then some 8233792954186364 else none) else (if j = 14 then some 332741186174077
    else none)))) else (if j < 18 then (if j < 16 then (if j = 15 then some 8233930394189438 else none) else (if
    j < 17 then (if j = 16 then some 367955489865855 else none) else (if j = 17 then some 8234067890296960 else
    none))) else (if j < 19 then (if j = 18 then some 438324290935425 else none) else (if j < 20 then (if j = 19
    then some 8234107350315650 else none) else (if j = 20 then some 543848281961603 else none)))))) else (if j <
    31 then (if j < 26 then (if j < 23 then (if j < 22 then (if j = 21 then some 564149652846212 else none) else
    (if j = 22 then some 8249225847362712 else none)) else (if j < 24 then (if j = 23 then some 649430468777113
    else none) else (if j < 25 then (if j = 24 then some 8234451753000090 else none) else (if j = 25 then some
    684586709835419 else none)))) else (if j < 28 then (if j < 27 then (if j = 26 then some 8234617646112924
    else none) else (if j = 27 then some 719770947707549 else none)) else (if j < 29 then (if j = 28 then some
    775668202235038 else none) else (if j < 30 then (if j = 29 then some 8235029911688381 else none) else (if j
    = 30 then some 930905449157822 else none))))) else (if j < 36 then (if j < 33 then (if j < 32 then (if j =
    31 then some 8249227648554175 else none) else (if j = 32 then some 8235071115220160 else none)) else (if j <
    34 then (if j = 33 then some 1001247080043713 else none) else (if j < 35 then (if j = 34 then some
    8235236069594306 else none) else (if j = 35 then some 1036458564900035 else none)))) else (if j < 39 then
    (if j < 37 then (if j = 36 then some 1092945975563460 else none) else (if j < 38 then (if j = 37 then some
    8235510999405765 else none) else (if j = 38 then some 1177169395569862 else none))) else (if j < 40 then (if
    j = 39 then some 1269211484154055 else none) else (if j < 41 then (if j = 40 then some 1339691629050568 else
    none) else (if j = 41 then some 8235966216656087 else none))))))) else (if j < 63 then (if j < 52 then (if j
    < 47 then (if j < 44 then (if j < 43 then (if j = 42 then some 1458645397001432 else none) else (if j = 43
    then some 1493855405724889 else none)) else (if j < 45 then (if j = 44 then some 1551236169061594 else none)
    else (if j < 46 then (if j = 45 then some 8236379388105947 else none) else (if j = 46 then some
    1634568245990620 else none)))) else (if j < 49 then (if j < 48 then (if j = 47 then some 1692248583034077
    else none) else (if j = 48 then some 8236792598090981 else none)) else (if j < 50 then (if j = 49 then some
    1939020178642150 else none) else (if j < 51 then (if j = 50 then some 2021597546927335 else none) else (if j
    = 51 then some 8237160221234408 else none))))) else (if j < 57 then (if j < 54 then (if j < 53 then (if j =
    52 then some 8249254851154154 else none) else (if j = 53 then some 8249231764923626 else none)) else (if j <
    55 then (if j = 54 then some 2197542852142826 else none) else (if j < 56 then (if j = 55 then some
    8237572540647146 else none) else (if j = 56 then some 2232727224764650 else none)))) else (if j < 60 then
    (if j < 58 then (if j = 57 then some 8237618754542314 else none) else (if j < 59 then (if j = 58 then some
    2303073597316330 else none) else (if j = 59 then some 2338280383766250 else none))) else (if j < 61 then (if
    j = 60 then some 8237825449847530 else none) else (if j < 62 then (if j = 61 then some 2467816597417194 else
    none) else (if j = 62 then some 8238122299151594 else none)))))) else (if j < 74 then (if j < 68 then (if j
    < 65 then (if j < 64 then (if j = 63 then some 8238191017765098 else none) else (if j = 64 then some
    2584549472643818 else none)) else (if j < 66 then (if j = 65 then some 8249254894677226 else none) else (if
    j < 67 then (if j = 66 then some 8249233554066154 else none) else (if j = 67 then some 2644082015128810 else
    none)))) else (if j < 71 then (if j < 69 then (if j = 68 then some 8238534656319722 else none) else (if j <
    70 then (if j = 69 then some 2725287672996586 else none) else (if j = 70 then some 2830841057701610 else
    none))) else (if j < 72 then (if j = 71 then some 8238809497064607 else none) else (if j < 73 then (if j =
    72 then some 2901210033411232 else none) else (if j = 73 then some 8249254858839201 else none))))) else (if
    j < 79 then (if j < 76 then (if j < 75 then (if j = 74 then some 8249234723558562 else none) else (if j = 75
    then some 8249234992256163 else none)) else (if j < 77 then (if j = 76 then some 8239015656019108 else none)
    else (if j < 78 then (if j = 77 then some 2971599044990117 else none) else (if j = 78 then some
    8239084376544422 else none)))) else (if j < 82 then (if j < 80 then (if j = 79 then some 8249235433115303
    else none) else (if j < 81 then (if j = 80 then some 8249235701551272 else none) else (if j = 81 then some
    8239221851083433 else none))) else (if j < 83 then (if j = 82 then some 3077132870276266 else none) else (if
    j < 84 then (if j = 83 then some 3137625300981419 else none) else (if j = 84 then some 8239546657989804 else
    none)))))))) else (if j < 128 then (if j < 106 then (if j < 95 then (if j < 90 then (if j < 87 then (if j <
    86 then (if j = 85 then some 3253055536031405 else none) else (if j = 86 then some 3313890794989742 else
    none)) else (if j < 88 then (if j = 87 then some 8239822072770735 else none) else (if j < 89 then (if j = 88
    then some 8249236740494570 else none) else (if j = 89 then some 3490156219847914 else none)))) else (if j <
    92 then (if j < 91 then (if j = 90 then some 8240115204347114 else none) else (if j = 91 then some
    3569715690198250 else none)) else (if j < 93 then (if j = 92 then some 8240304048690377 else none) else (if
    j < 94 then (if j = 93 then some 3640085105464522 else none) else (if j = 94 then some 3701674802271435 else
    none))))) else (if j < 100 then (if j < 97 then (if j < 96 then (if j = 95 then some 8240733648180446 else
    none) else (if j = 96 then some 3851191843673311 else none)) else (if j < 98 then (if j = 97 then some
    8249238520190176 else none) else (if j < 99 then (if j = 98 then some 3948446412297441 else none) else (if j
    = 99 then some 4018936788669666 else none)))) else (if j < 103 then (if j < 101 then (if j = 100 then some
    4132667760956650 else none) else (if j < 102 then (if j = 101 then some 8241352154928362 else none) else (if
    j = 102 then some 8241489566618858 else none))) else (if j < 104 then (if j = 103 then some 8249239833269482
    else none) else (if j < 105 then (if j = 104 then some 4308605193802986 else none) else (if j = 105 then
    some 8249240399186666 else none)))))) else (if j < 117 then (if j < 111 then (if j < 108 then (if j < 107
    then (if j = 106 then some 8241612268834026 else none) else (if j = 107 then some 4343775231545066 else
    none)) else (if j < 109 then (if j = 108 then some 8241764443951338 else none) else (if j < 110 then (if j =
    109 then some 4378973937406698 else none) else (if j = 110 then some 4441989698360554 else none)))) else (if
    j < 114 then (if j < 112 then (if j = 111 then some 8249254894753002 else none) else (if j < 113 then (if j
    = 112 then some 4512495908235498 else none) else (if j = 113 then some 4590066507262698 else none))) else
    (if j < 115 then (if j = 114 then some 8242176788606186 else none) else (if j < 116 then (if j = 115 then
    some 8242301049361612 else none) else (if j = 116 then some 4695620404237517 else none))))) else (if j < 122
    then (if j < 119 then (if j < 118 then (if j = 117 then some 8242451642963150 else none) else (if j = 118
    then some 4730804643419343 else none)) else (if j < 120 then (if j = 119 then some 4794520617997520 else
    none) else (if j < 121 then (if j = 120 then some 8242782781691089 else none) else (if j = 121 then some
    4906727332500690 else none)))) else (if j < 125 then (if j < 123 then (if j = 122 then some 4970786075563219
    else none) else (if j < 124 then (if j = 123 then some 5076533562168532 else none) else (if j = 124 then
    some 8243402443183337 else none))) else (if j < 126 then (if j = 125 then some 8243619876650730 else none)
    else (if j < 127 then (if j = 126 then some 5364125491085546 else none) else (if j = 127 then some
    8249254894715626 else none))))))) else (if j < 149 then (if j < 138 then (if j < 133 then (if j < 130 then
    (if j < 129 then (if j = 128 then some 8243815587082986 else none) else (if j = 129 then some
    5434494927074538 else none)) else (if j < 131 then (if j = 130 then some 5499582472091370 else none) else
    (if j < 132 then (if j = 131 then some 8249244810859754 else none) else (if j = 132 then some
    8249245079557354 else none)))) else (if j < 135 then (if j < 134 then (if j = 133 then some 8244169637221610
    else none) else (if j = 134 then some 5610426972099818 else none)) else (if j < 136 then (if j = 135 then
    some 8244238357484778 else none) else (if j < 137 then (if j = 136 then some 8249245499482346 else none)
    else (if j = 137 then some 8249245767918314 else none))))) else (if j < 143 then (if j < 140 then (if j <
    139 then (if j = 138 then some 8244375794836714 else none) else (if j = 139 then some 5715970826528490 else
    none)) else (if j < 141 then (if j = 140 then some 5781607188883690 else none) else (if j < 142 then (if j =
    141 then some 8244710685109482 else none) else (if j = 142 then some 5891893509058282 else none)))) else (if
    j < 146 then (if j < 144 then (if j = 143 then some 5957872662442218 else none) else (if j < 145 then (if j
    = 144 then some 6063623884077290 else none) else (if j = 145 then some 8245330368386282 else none))) else
    (if j < 147 then (if j = 146 then some 6208554065843434 else none) else (if j < 148 then (if j = 147 then
    some 6275150472664298 else none) else (if j = 148 then some 6416156141933782 else none)))))) else (if j <
    160 then (if j < 154 then (if j < 151 then (if j < 150 then (if j = 149 then some 6521915807225060 else
    none) else (if j = 150 then some 8249248843683050 else none)) else (if j < 152 then (if j = 151 then some
    6662934484866282 else none) else (if j < 153 then (if j = 152 then some 8246294588528874 else none) else (if
    j = 153 then some 6736321794644714 else none)))) else (if j < 157 then (if j < 155 then (if j = 154 then
    some 8246437386493162 else none) else (if j < 156 then (if j = 155 then some 6771506023079658 else none)
    else (if j = 156 then some 6839199942418666 else none))) else (if j < 158 then (if j = 157 then some
    6944959226292970 else none) else (if j < 159 then (if j = 158 then some 7085967431806186 else none) else (if
    j = 159 then some 8247258265277674 else none))))) else (if j < 165 then (if j < 162 then (if j < 161 then
    (if j = 160 then some 7193720236135658 else none) else (if j = 161 then some 7262237044626666 else none))
    else (if j < 163 then (if j = 162 then some 7367993238082794 else none) else (if j < 164 then (if j = 163
    then some 8248017940233450 else none) else (if j = 164 then some 7580749539688170 else none)))) else (if j <
    168 then (if j < 166 then (if j = 165 then some 7720525495912682 else none) else (if j < 167 then (if j =
    166 then some 8249253281518826 else none) else (if j = 167 then some 7826286513345770 else none))) else (if
    j < 169 then (if j = 168 then some 7897409965901546 else none) else (if j < 170 then (if j = 169 then some
    8073332496651498 else none) else (if j = 170 then some 8249048467886826 else none)))))))))
  | 8 => (if j < 117 then (if j < 58 then (if j < 29 then (if j < 14 then (if j < 7 then (if j < 3 then (if j <
    1 then (if j = 0 then some 10575967735260222 else none) else (if j < 2 then (if j = 1 then some
    10575927548330559 else none) else (if j = 2 then some 10555351892509760 else none))) else (if j < 5 then (if
    j < 4 then (if j = 3 then some 10575927816773697 else none) else (if j = 4 then some 10555420690113090 else
    none)) else (if j < 6 then (if j = 5 then some 55800696431683 else none) else (if j = 6 then some
    10555558129067588 else none)))) else (if j < 10 then (if j < 8 then (if j = 7 then some 91024931186757 else
    none) else (if j < 9 then (if j = 8 then some 10575967736977537 else none) else (if j = 9 then some
    10575928007861890 else none))) else (if j < 12 then (if j < 11 then (if j = 10 then some 10555626771982467
    else none) else (if j = 11 then some 161393599064708 else none)) else (if j < 13 then (if j = 12 then some
    10555695568012933 else none) else (if j = 13 then some 196538587433094 else none))))) else (if j < 21 then
    (if j < 17 then (if j < 15 then (if j = 14 then some 10575928890518151 else none) else (if j < 16 then (if j
    = 15 then some 10555793815399560 else none) else (if j = 16 then some 10555970445930121 else none))) else
    (if j < 19 then (if j < 18 then (if j = 17 then some 302131163721866 else none) else (if j = 18 then some
    10575967739336872 else none)) else (if j < 20 then (if j = 19 then some 10575929427380905 else none) else
    (if j = 20 then some 10556069230169258 else none)))) else (if j < 25 then (if j < 23 then (if j < 22 then
    (if j = 21 then some 407646027927211 else none) else (if j = 22 then some 10556245323829420 else none)) else
    (if j < 24 then (if j = 23 then some 442868652069549 else none) else (if j = 24 then some 493652271191214
    else none))) else (if j < 27 then (if j < 26 then (if j = 25 then some 583568156816047 else none) else (if j
    = 26 then some 10556588850043097 else none)) else (if j < 28 then (if j = 27 then some 653974813694170 else
    none) else (if j = 28 then some 10575930159945947 else none)))))) else (if j < 43 then (if j < 36 then (if j
    < 32 then (if j < 30 then (if j = 29 then some 10556657568733404 else none) else (if j < 31 then (if j = 30
    then some 689121738250461 else none) else (if j = 31 then some 10556795008997598 else none))) else (if j <
    34 then (if j < 33 then (if j = 32 then some 724343558396127 else none) else (if j = 33 then some
    10556826620942560 else none)) else (if j < 35 then (if j = 34 then some 794675328997601 else none) else (if
    j = 35 then some 829896673614050 else none)))) else (if j < 39 then (if j < 37 then (if j = 36 then some
    10557138677029091 else none) else (if j < 38 then (if j = 37 then some 900228847786724 else none) else (if j
    = 38 then some 10557308596680421 else none))) else (if j < 41 then (if j < 40 then (if j = 39 then some
    1005782635149542 else none) else (if j = 40 then some 1057701810436839 else none)) else (if j < 42 then (if
    j = 41 then some 10575932042926340 else none) else (if j = 42 then some 10557619646126341 else none)))))
    else (if j < 50 then (if j < 46 then (if j < 44 then (if j = 43 then some 1216924771834118 else none) else
    (if j < 45 then (if j = 44 then some 10557825804818695 else none) else (if j = 45 then some 1252109143398664
    else none))) else (if j < 48 then (if j < 47 then (if j = 46 then some 10557859694795017 else none) else (if
    j = 47 then some 1322443326249226 else none)) else (if j < 49 then (if j = 48 then some 10558032030357771
    else none) else (if j = 49 then some 1357627564120332 else none)))) else (if j < 54 then (if j < 52 then (if
    j < 51 then (if j = 50 then some 1410232659630349 else none) else (if j = 51 then some 1533550095653134 else
    none)) else (if j < 53 then (if j = 52 then some 1551245092477199 else none) else (if j = 53 then some
    10575934328822047 else none))) else (if j < 56 then (if j < 55 then (if j = 54 then some 1709472697702688
    else none) else (if j = 55 then some 10558787881425185 else none)) else (if j < 57 then (if j = 56 then some
    1744690356574498 else none) else (if j = 57 then some 10558961219688739 else none))))))) else (if j < 87
    then (if j < 72 then (if j < 65 then (if j < 61 then (if j < 59 then (if j = 58 then some 1920579467368740
    else none) else (if j < 60 then (if j = 59 then some 1939029037046053 else none) else (if j = 60 then some
    10559337700415782 else none))) else (if j < 63 then (if j < 62 then (if j = 61 then some 2080009387923751
    else none) else (if j = 62 then some 10575967752069420 else none)) else (if j < 64 then (if j = 63 then some
    10559612516876076 else none) else (if j = 64 then some 2202087195459884 else none)))) else (if j < 68 then
    (if j < 66 then (if j = 65 then some 10575936138303788 else none) else (if j < 67 then (if j = 66 then some
    10559681297701676 else none) else (if j = 67 then some 2272455940169004 else none))) else (if j < 70 then
    (if j < 69 then (if j = 68 then some 10575936675180844 else none) else (if j = 69 then some 2307609368523564
    else none)) else (if j < 71 then (if j = 70 then some 10559956175615276 else none) else (if j = 71 then some
    2342824744908588 else none))))) else (if j < 79 then (if j < 75 then (if j < 73 then (if j = 72 then some
    10575967755065644 else none) else (if j < 74 then (if j = 73 then some 10575936884089644 else none) else (if
    j = 74 then some 2483562174784812 else none))) else (if j < 77 then (if j < 76 then (if j = 75 then some
    10560299714790188 else none) else (if j = 76 then some 2518746547406124 else none)) else (if j < 78 then (if
    j = 77 then some 10560338159263532 else none) else (if j = 78 then some 2589085150535980 else none)))) else
    (if j < 83 then (if j < 81 then (if j < 80 then (if j = 79 then some 2624299721614124 else none) else (if j
    = 80 then some 10560544854571308 else none)) else (if j < 82 then (if j = 81 then some 2749850205616940 else
    none) else (if j = 82 then some 10575938229786800 else none))) else (if j < 85 then (if j < 84 then (if j =
    83 then some 2835405899716785 else none) else (if j = 84 then some 10560918192543922 else none)) else (if j
    < 86 then (if j = 85 then some 2870561011292339 else none) else (if j = 86 then some 10575967759521972 else
    none)))))) else (if j < 102 then (if j < 94 then (if j < 90 then (if j < 88 then (if j = 87 then some
    10575938688435893 else none) else (if j < 89 then (if j = 88 then some 10575938956871862 else none) else (if
    j = 89 then some 10561124351396535 else none))) else (if j < 92 then (if j < 91 then (if j = 90 then some
    2940959015357624 else none) else (if j = 91 then some 10561193072185017 else none)) else (if j < 93 then (if
    j = 92 then some 10561233525728442 else none) else (if j = 93 then some 3046484135175867 else none)))) else
    (if j < 98 then (if j < 96 then (if j < 95 then (if j = 94 then some 10561399284623548 else none) else (if j
    = 95 then some 3081668373047997 else none)) else (if j < 97 then (if j = 96 then some 3137634212834494 else
    none) else (if j = 97 then some 10575940164844735 else none))) else (if j < 100 then (if j < 99 then (if j =
    98 then some 10561742882012864 else none) else (if j = 99 then some 10561948989413676 else none)) else (if j
    < 101 then (if j = 100 then some 3363171484719404 else none) else (if j = 101 then some 10575940567587116
    else none))))) else (if j < 109 then (if j < 105 then (if j < 103 then (if j = 102 then some
    3419658894858540 else none) else (if j < 104 then (if j = 103 then some 10575941104457960 else none) else
    (if j = 104 then some 10575941372893417 else none))) else (if j < 107 then (if j < 106 then (if j = 105 then
    some 10562223918438634 else none) else (if j = 106 then some 3503882448820459 else none)) else (if j < 108
    then (if j = 107 then some 3560671260334316 else none) else (if j = 108 then some 3701657773867308 else
    none)))) else (if j < 113 then (if j < 111 then (if j < 110 then (if j = 109 then some 10562747989907728
    else none) else (if j = 110 then some 3820542822865169 else none)) else (if j < 112 then (if j = 111 then
    some 3855752697370898 else none) else (if j = 112 then some 10563048503925011 else none))) else (if j < 115
    then (if j < 114 then (if j = 113 then some 3926096342309140 else none) else (if j = 114 then some
    10563230014527765 else none)) else (if j < 116 then (if j = 115 then some 4031650177636630 else none) else
    (if j = 116 then some 4089467685198103 else none)))))))) else (if j < 175 then (if j < 146 then (if j < 131
    then (if j < 124 then (if j < 120 then (if j < 118 then (if j = 117 then some 10563574371080492 else none)
    else (if j < 119 then (if j = 118 then some 4300986189502764 else none) else (if j = 119 then some
    4383494838049068 else none))) else (if j < 122 then (if j < 121 then (if j = 120 then some 10563987405166888
    else none) else (if j = 121 then some 10575967770532140 else none)) else (if j < 123 then (if j = 122 then
    some 10564216740272428 else none) else (if j = 123 then some 10575945130907436 else none)))) else (if j <
    127 then (if j < 125 then (if j = 124 then some 10564285458880812 else none) else (if j < 126 then (if j =
    125 then some 4594601966508844 else none) else (if j = 126 then some 10564422898883884 else none))) else (if
    j < 129 then (if j < 128 then (if j = 127 then some 4629808888225580 else none) else (if j = 128 then some
    10564560380575532 else none)) else (if j < 130 then (if j = 129 then some 4700177674879276 else none) else
    (if j = 130 then some 10564607222564140 else none))))) else (if j < 138 then (if j < 134 then (if j < 132
    then (if j = 131 then some 4805709047875372 else none) else (if j < 133 then (if j = 132 then some
    4829782608005420 else none) else (if j = 133 then some 10575946566490349 else none))) else (if j < 136 then
    (if j < 135 then (if j = 134 then some 10564882463873262 else none) else (if j = 135 then some
    4911262796241135 else none)) else (if j < 137 then (if j = 136 then some 10565041378973936 else none) else
    (if j = 137 then some 4946468241823985 else none)))) else (if j < 142 then (if j < 140 then (if j < 139 then
    (if j = 138 then some 5006048028678386 else none) else (if j = 139 then some 10565227040102643 else none))
    else (if j < 141 then (if j = 140 then some 5087185501051124 else none) else (if j = 141 then some
    10565384975571189 else none))) else (if j < 144 then (if j < 143 then (if j = 142 then some 5122369700387062
    else none) else (if j = 143 then some 5182313486244087 else none)) else (if j < 145 then (if j = 144 then
    some 10565708747528440 else none) else (if j = 145 then some 5298292404672761 else none)))))) else (if j <
    160 then (if j < 153 then (if j < 149 then (if j < 147 then (if j = 146 then some 5358578981558522 else
    none) else (if j < 148 then (if j = 147 then some 5464319063048955 else none) else (if j = 148 then some
    5605350586079512 else none))) else (if j < 151 then (if j < 150 then (if j = 149 then some 5720506176526633
    else none) else (if j = 150 then some 10566553210607914 else none)) else (if j < 152 then (if j = 151 then
    some 10566672699250987 else none) else (if j = 152 then some 10575950062641452 else none)))) else (if j <
    156 then (if j < 154 then (if j = 153 then some 5931630665229100 else none) else (if j < 155 then (if j =
    154 then some 10566948382416684 else none) else (if j = 155 then some 5966798158668076 else none))) else (if
    j < 158 then (if j < 157 then (if j = 156 then some 10567103001240364 else none) else (if j = 157 then some
    6001982396540204 else none)) else (if j < 159 then (if j = 158 then some 6063640812824364 else none) else
    (if j = 159 then some 10567446568786220 else none))))) else (if j < 167 then (if j < 163 then (if j < 161
    then (if j = 160 then some 6213089136367916 else none) else (if j < 162 then (if j = 161 then some
    10575967785212204 else none) else (if j = 162 then some 10575951407973164 else none))) else (if j < 165 then
    (if j < 164 then (if j = 163 then some 10575951676671276 else none) else (if j = 164 then some
    10567652727686956 else none)) else (if j < 166 then (if j = 165 then some 6283474389797164 else none) else
    (if j = 166 then some 10567721448213292 else none)))) else (if j < 171 then (if j < 169 then (if j < 168
    then (if j = 167 then some 10575952110261036 else none) else (if j = 168 then some 10575952378697004 else
    none)) else (if j < 170 then (if j = 169 then some 10567858915481388 else none) else (if j = 170 then some
    6389011965909292 else none))) else (if j < 173 then (if j < 172 then (if j = 171 then some 6451424791206700
    else none) else (if j = 172 then some 10568187480484140 else none)) else (if j < 174 then (if j = 173 then
    some 6564934631664428 else none) else (if j = 174 then some 6627690277874988 else none))))))) else (if j <
    204 then (if j < 189 then (if j < 182 then (if j < 178 then (if j < 176 then (if j = 175 then some
    10568462895264044 else none) else (if j < 177 then (if j = 176 then some 10575953720924460 else none) else
    (if j = 177 then some 10575953989359916 else none))) else (if j < 180 then (if j < 179 then (if j = 178 then
    some 10568683522513196 else none) else (if j = 179 then some 6811226015160620 else none)) else (if j < 181
    then (if j = 180 then some 6874461892663596 else none) else (if j = 181 then some 6980221193526572 else
    none)))) else (if j < 185 then (if j < 183 then (if j = 182 then some 10569220285946110 else none) else (if
    j < 184 then (if j = 183 then some 7092702226307327 else none) else (if j = 184 then some 7156486626760960
    else none))) else (if j < 187 then (if j < 186 then (if j = 185 then some 10569633385044251 else none) else
    (if j = 186 then some 7303809241340188 else none)) else (if j < 188 then (if j = 187 then some
    7368005178513693 else none) else (if j = 188 then some 7473752932768030 else none))))) else (if j < 196 then
    (if j < 192 then (if j < 190 then (if j = 189 then some 10570332798081324 else none) else (if j < 191 then
    (if j = 190 then some 7655664912062764 else none) else (if j = 191 then some 10575957344770860 else none)))
    else (if j < 194 then (if j < 193 then (if j = 192 then some 10570390778797356 else none) else (if j = 193
    then some 7726023320133420 else none)) else (if j < 195 then (if j = 194 then some 10570538955956524 else
    none) else (if j = 195 then some 7761218027774764 else none)))) else (if j < 200 then (if j < 198 then (if j
    < 197 then (if j = 196 then some 7826295373030700 else none) else (if j = 197 then some 10570813853006124
    else none)) else (if j < 199 then (if j = 198 then some 7901945602898732 else none) else (if j = 199 then
    some 8002560848954668 else none))) else (if j < 202 then (if j < 201 then (if j = 200 then some
    8073057771063084 else none) else (if j = 201 then some 10571354750450988 else none)) else (if j < 203 then
    (if j = 202 then some 8183421921787692 else none) else (if j = 203 then some 8249332489912620 else
    none)))))) else (if j < 219 then (if j < 211 then (if j < 207 then (if j < 205 then (if j = 204 then some
    10571630418745644 else none) else (if j < 206 then (if j = 205 then some 8359344572881196 else none) else
    (if j = 206 then some 10571775912073516 else none))) else (if j < 209 then (if j < 208 then (if j = 207 then
    some 8394528812063020 else none) else (if j = 208 then some 8460851026483500 else none)) else (if j < 210
    then (if j = 209 then some 10572112141113644 else none) else (if j = 210 then some 8570451491182892 else
    none)))) else (if j < 215 then (if j < 213 then (if j < 212 then (if j = 211 then some 8637116484049196 else
    none) else (if j = 212 then some 8742869060944684 else none)) else (if j < 214 then (if j = 213 then some
    8883888126843180 else none) else (if j = 214 then some 8954388415666476 else none))) else (if j < 217 then
    (if j < 216 then (if j = 215 then some 10573213791035692 else none) else (if j = 216 then some
    9168587821032236 else none)) else (if j < 218 then (if j = 217 then some 9203777294443820 else none) else
    (if j = 218 then some 9271672137724204 else none))))) else (if j < 226 then (if j < 222 then (if j < 220
    then (if j = 219 then some 10573626922383148 else none) else (if j < 221 then (if j = 220 then some
    9344510629919020 else none) else (if j = 221 then some 9412684511591212 else none))) else (if j < 224 then
    (if j < 223 then (if j = 222 then some 10574112381884716 else none) else (if j = 223 then some
    9590801899870508 else none)) else (if j < 225 then (if j = 224 then some 10575964458332972 else none) else
    (if j = 225 then some 9694709238609196 else none)))) else (if j < 230 then (if j < 228 then (if j < 227 then
    (if j = 226 then some 9765212608675116 else none) else (if j = 227 then some 9907462328178988 else none))
    else (if j < 229 then (if j = 228 then some 9976731959712044 else none) else (if j = 229 then some
    10575072981834028 else none))) else (if j < 232 then (if j < 231 then (if j = 230 then some
    10188252524730668 else none) else (if j = 231 then some 10259307525460780 else none)) else (if j < 233 then
    (if j = 232 then some 10575418056398124 else none) else (if j = 233 then some 10575761386658092 else
    none)))))))))
  | 9 => (if j < 150 then (if j < 75 then (if j < 37 then (if j < 18 then (if j < 9 then (if j < 4 then (if j <
    2 then (if j < 1 then (if j = 0 then some 11950843629413425 else none) else (if j = 1 then some
    11950843629420082 else none)) else (if j < 3 then (if j = 2 then some 11950843629420595 else none) else (if
    j = 3 then some 11950843629421108 else none))) else (if j < 6 then (if j < 5 then (if j = 4 then some
    11950843540803187 else none) else (if j = 5 then some 11950798129604212 else none)) else (if j < 7 then (if
    j = 6 then some 23341491300469 else none) else (if j < 8 then (if j = 7 then some 11950798398047350 else
    none) else (if j = 8 then some 11927616446285431 else none))))) else (if j < 13 then (if j < 11 then (if j <
    10 then (if j = 9 then some 58525863397496 else none) else (if j = 10 then some 11950843629423225 else
    none)) else (if j < 12 then (if j = 11 then some 11950798666476189 else none) else (if j = 12 then some
    11927753885232286 else none))) else (if j < 15 then (if j < 14 then (if j = 13 then some 128849778847391
    else none) else (if j = 14 then some 11927891236892832 else none)) else (if j < 16 then (if j = 15 then some
    164078979658401 else none) else (if j < 17 then (if j = 16 then some 11950798934920354 else none) else (if j
    = 17 then some 234447723844259 else none)))))) else (if j < 27 then (if j < 22 then (if j < 20 then (if j <
    19 then (if j = 18 then some 11950843544118997 else none) else (if j = 19 then some 11950798983046870 else
    none)) else (if j < 21 then (if j = 20 then some 11928028678104791 else none) else (if j = 21 then some
    269632011151064 else none))) else (if j < 24 then (if j < 23 then (if j = 22 then some 11950799337727705
    else none) else (if j = 23 then some 11928097396795098 else none)) else (if j < 25 then (if j = 24 then some
    340000840263387 else none) else (if j < 26 then (if j = 25 then some 11928190898156764 else none) else (if j
    = 26 then some 375141322995421 else none))))) else (if j < 32 then (if j < 29 then (if j < 28 then (if j =
    27 then some 410369584441054 else none) else (if j = 28 then some 11928397727683807 else none)) else (if j <
    30 then (if j = 29 then some 480695110358752 else none) else (if j < 31 then (if j = 30 then some
    11928578518964449 else none) else (if j = 31 then some 515922700557026 else none)))) else (if j < 34 then
    (if j < 33 then (if j = 32 then some 586291444735203 else none) else (if j = 33 then some 11950800545687310
    else none)) else (if j < 35 then (if j = 34 then some 11928784596281103 else none) else (if j < 36 then (if
    j = 35 then some 11928853314971408 else none) else (if j = 36 then some 691801663907601 else none)))))))
    else (if j < 56 then (if j < 46 then (if j < 41 then (if j < 39 then (if j < 38 then (if j = 37 then some
    11950801350993682 else none) else (if j = 38 then some 11928948288956179 else none)) else (if j < 40 then
    (if j = 39 then some 762171160962836 else none) else (if j = 40 then some 11929128193402645 else none)))
    else (if j < 43 then (if j < 42 then (if j = 41 then some 797397677418262 else none) else (if j = 42 then
    some 846188424898327 else none)) else (if j < 44 then (if j = 43 then some 11950801887864600 else none) else
    (if j < 45 then (if j = 44 then some 11929403152836377 else none) else (if j = 45 then some 938135165773594
    else none))))) else (if j < 51 then (if j < 48 then (if j < 47 then (if j = 46 then some 1008503909951259
    else none) else (if j = 47 then some 1043646808613148 else none)) else (if j < 49 then (if j = 48 then some
    11950802345830202 else none) else (if j < 50 then (if j = 49 then some 11929677952886587 else none) else (if
    j = 50 then some 1114015877998396 else none)))) else (if j < 53 then (if j < 52 then (if j = 51 then some
    11929815393150781 else none) else (if j = 52 then some 1149241322022718 else none)) else (if j < 54 then (if
    j = 53 then some 11950803095824191 else none) else (if j < 55 then (if j = 54 then some 11929843308341056
    else none) else (if j = 55 then some 11930021550794561 else none)))))) else (if j < 65 then (if j < 60 then
    (if j < 58 then (if j < 57 then (if j = 56 then some 1254794437502786 else none) else (if j = 57 then some
    1360307633956675 else none)) else (if j < 59 then (if j = 58 then some 1395491871827780 else none) else (if
    j = 59 then some 11930463070234437 else none))) else (if j < 62 then (if j < 61 then (if j = 60 then some
    1501045793400646 else none) else (if j = 61 then some 1551250337212231 else none)) else (if j < 63 then (if
    j = 62 then some 11950843553681747 else none) else (if j < 64 then (if j = 63 then some 11950804706306899
    else none) else (if j = 64 then some 11930914905697619 else none))))) else (if j < 70 then (if j < 67 then
    (if j < 66 then (if j = 65 then some 11950804974749523 else none) else (if j = 66 then some
    11930983700678995 else none)) else (if j < 68 then (if j = 67 then some 1782521575295827 else none) else (if
    j < 69 then (if j = 68 then some 11931121139633491 else none) else (if j = 69 then some 1817744467873619
    else none)))) else (if j < 72 then (if j < 71 then (if j = 70 then some 11950843555248979 else none) else
    (if j = 71 then some 11931189785170771 else none)) else (if j < 73 then (if j = 72 then some
    1888113138373971 else none) else (if j < 74 then (if j = 73 then some 11950805511614291 else none) else (if
    j = 74 then some 11931258578579795 else none)))))))) else (if j < 112 then (if j < 93 then (if j < 84 then
    (if j < 79 then (if j < 77 then (if j < 76 then (if j = 75 then some 1958481883083603 else none) else (if j
    = 76 then some 11950806048493907 else none)) else (if j < 78 then (if j = 77 then some 1993628881572691 else
    none) else (if j = 78 then some 11931533456495955 else none))) else (if j < 81 then (if j < 80 then (if j =
    79 then some 2028850700408659 else none) else (if j = 80 then some 11950843558799012 else none)) else (if j
    < 82 then (if j = 81 then some 11950806244959909 else none) else (if j < 83 then (if j = 82 then some
    2169588118365862 else none) else (if j = 83 then some 11931808262559399 else none))))) else (if j < 88 then
    (if j < 86 then (if j < 85 then (if j = 84 then some 2204735445178536 else none) else (if j = 85 then some
    11950843559189161 else none)) else (if j < 87 then (if j = 86 then some 11950807122228394 else none) else
    (if j = 87 then some 11931908997691051 else none))) else (if j < 90 then (if j < 89 then (if j = 88 then
    some 2275104932018348 else none) else (if j = 89 then some 11932083212303021 else none)) else (if j < 91
    then (if j = 90 then some 2310325677112494 else none) else (if j < 92 then (if j = 91 then some
    2362071443095215 else none) else (if j = 92 then some 2451063165475504 else none)))))) else (if j < 102 then
    (if j < 97 then (if j < 95 then (if j < 94 then (if j = 93 then some 11950807659109553 else none) else (if j
    = 94 then some 11932426809695922 else none)) else (if j < 96 then (if j = 95 then some 11932495461394259
    else none) else (if j = 96 then some 2556616214226771 else none))) else (if j < 99 then (if j < 98 then (if
    j = 97 then some 11932632900872019 else none) else (if j = 98 then some 2591800586839891 else none)) else
    (if j < 100 then (if j = 99 then some 11950808196097764 else none) else (if j < 101 then (if j = 100 then
    some 11950808464533221 else none) else (if j = 101 then some 11932770338776806 else none))))) else (if j <
    107 then (if j < 104 then (if j < 103 then (if j = 102 then some 2662169329968871 else none) else (if j =
    103 then some 11932839059826408 else none)) else (if j < 105 then (if j = 104 then some 2749855450441449
    else none) else (if j < 106 then (if j = 105 then some 11933079510507859 else none) else (if j = 106 then
    some 2838057032934227 else none)))) else (if j < 109 then (if j < 108 then (if j = 107 then some
    2890867816588627 else none) else (if j = 108 then some 11950809607218973 else none)) else (if j < 110 then
    (if j = 109 then some 11933388818786078 else none) else (if j < 111 then (if j = 110 then some
    3049197427926815 else none) else (if j = 111 then some 11933492567779104 else none))))))) else (if j < 131
    then (if j < 121 then (if j < 116 then (if j < 114 then (if j < 113 then (if j = 112 then some
    3084348244010785 else none) else (if j = 113 then some 3119566171842338 else none)) else (if j < 115 then
    (if j = 114 then some 11933699462309667 else none) else (if j = 115 then some 3189902230333220 else none)))
    else (if j < 118 then (if j < 117 then (if j = 116 then some 11933869918824229 else none) else (if j = 117
    then some 3225086468204326 else none)) else (if j < 119 then (if j = 118 then some 3278651823925031 else
    none) else (if j < 120 then (if j = 119 then some 3401041211991848 else none) else (if j = 120 then some
    11950811758372691 else none))))) else (if j < 126 then (if j < 123 then (if j < 122 then (if j = 121 then
    some 3506562592319315 else none) else (if j = 122 then some 11934488334608211 else none)) else (if j < 124
    then (if j = 123 then some 3541778641102675 else none) else (if j < 125 then (if j = 124 then some
    11934663279814483 else none) else (if j = 125 then some 3736941955295059 else none)))) else (if j < 128 then
    (if j < 127 then (if j = 126 then some 11950813027936072 else none) else (if j = 127 then some
    11935106869405513 else none)) else (if j < 129 then (if j = 128 then some 3948430364682067 else none) else
    (if j < 130 then (if j = 129 then some 11950843571644243 else none) else (if j = 130 then some
    11950813506237779 else none)))))) else (if j < 140 then (if j < 135 then (if j < 133 then (if j < 132 then
    (if j = 131 then some 11935450409006931 else none) else (if j = 132 then some 4069544224160083 else none))
    else (if j < 134 then (if j = 133 then some 11935519186165587 else none) else (if j = 134 then some
    4104698857333075 else none))) else (if j < 137 then (if j < 136 then (if j = 135 then some 11950814370015059
    else none) else (if j = 136 then some 11935627097221459 else none)) else (if j < 138 then (if j = 137 then
    some 11935794064075603 else none) else (if j < 139 then (if j = 138 then some 4210281769938259 else none)
    else (if j = 139 then some 11950814583760618 else none))))) else (if j < 145 then (if j < 142 then (if j <
    141 then (if j = 140 then some 11935931449911019 else none) else (if j = 141 then some 4315805976536812 else
    none)) else (if j < 143 then (if j = 142 then some 11936068890175213 else none) else (if j < 144 then (if j
    = 143 then some 4351019206747886 else none) else (if j = 144 then some 11950815175419631 else none)))) else
    (if j < 147 then (if j < 146 then (if j = 145 then some 11950814852458224 else none) else (if j = 146 then
    some 11950815255373553 else none)) else (if j < 148 then (if j = 147 then some 11936206328342258 else none)
    else (if j < 149 then (if j = 148 then some 4421387950139123 else none) else (if j = 149 then some
    4477325656631028 else none))))))))) else (if j < 225 then (if j < 187 then (if j < 168 then (if j < 159 then
    (if j < 154 then (if j < 152 then (if j < 151 then (if j = 150 then some 11936453610088181 else none) else
    (if j = 151 then some 4597282482595574 else none)) else (if j < 153 then (if j = 152 then some
    11936618697893623 else none) else (if j = 153 then some 4632466720466680 else none))) else (if j < 156 then
    (if j < 155 then (if j = 154 then some 4688775434381049 else none) else (if j = 155 then some
    11936935317414650 else none)) else (if j < 157 then (if j = 156 then some 4808389386118395 else none) else
    (if j < 158 then (if j = 157 then some 4865040944375548 else none) else (if j = 158 then some
    4970800218978557 else none))))) else (if j < 163 then (if j < 161 then (if j < 160 then (if j = 159 then
    some 11937443280758569 else none) else (if j = 160 then some 5054706649573162 else none)) else (if j < 162
    then (if j = 161 then some 5111812585334574 else none) else (if j = 162 then some 11937623939393354 else
    none))) else (if j < 165 then (if j < 164 then (if j = 163 then some 5230603144963915 else none) else (if j
    = 164 then some 5252824903624524 else none)) else (if j < 166 then (if j = 165 then some 5336156712380237
    else none) else (if j < 167 then (if j = 166 then some 11937993039193934 else none) else (if j = 167 then
    some 11938105830319951 else none)))))) else (if j < 177 then (if j < 172 then (if j < 170 then (if j < 169
    then (if j = 168 then some 11950843583088979 else none) else (if j = 169 then some 11950819604531539 else
    none)) else (if j < 171 then (if j = 170 then some 11938312391330643 else none) else (if j = 171 then some
    5547264018582867 else none))) else (if j < 174 then (if j < 173 then (if j = 172 then some 11938474123693907
    else none) else (if j = 173 then some 5582472281428307 else none)) else (if j < 175 then (if j = 174 then
    some 5640608912610131 else none) else (if j < 176 then (if j = 175 then some 5723186147468627 else none)
    else (if j = 176 then some 11950820097173331 else none))))) else (if j < 182 then (if j < 179 then (if j <
    178 then (if j = 177 then some 5793578471302995 else none) else (if j = 178 then some 11938886396503891 else
    none)) else (if j < 180 then (if j = 179 then some 5828739622594899 else none) else (if j < 181 then (if j =
    180 then some 11950843587029843 else none) else (if j = 181 then some 11950820544051539 else none)))) else
    (if j < 184 then (if j < 183 then (if j = 182 then some 11950820812487507 else none) else (if j = 183 then
    some 11939092555464019 else none)) else (if j < 185 then (if j = 184 then some 5899131586969427 else none)
    else (if j < 186 then (if j = 185 then some 11939161276252499 else none) else (if j = 186 then some
    11939207757796691 else none))))))) else (if j < 206 then (if j < 196 then (if j < 191 then (if j < 189 then
    (if j < 188 then (if j = 187 then some 6004662734788435 else none) else (if j = 188 then some
    11939367476894035 else none)) else (if j < 190 then (if j = 189 then some 6039846972660563 else none) else
    (if j = 190 then some 6098899149102419 else none))) else (if j < 193 then (if j < 192 then (if j = 191 then
    some 11950822020458323 else none) else (if j = 192 then some 11939711074281811 else none)) else (if j < 194
    then (if j = 193 then some 11950822113584979 else none) else (if j < 195 then (if j = 194 then some
    11950822382282579 else none) else (if j = 195 then some 11939917192406867 else none))))) else (if j < 201
    then (if j < 198 then (if j < 197 then (if j = 196 then some 6321344055256915 else none) else (if j = 197
    then some 11939985912407891 else none)) else (if j < 199 then (if j = 198 then some 11940123391132499 else
    none) else (if j < 200 then (if j = 199 then some 6426876407809363 else none) else (if j = 200 then some
    6521936247957331 else none)))) else (if j < 203 then (if j < 202 then (if j = 201 then some
    11950823631136512 else none) else (if j = 202 then some 11950823899571969 else none)) else (if j < 204 then
    (if j = 203 then some 11940535669794562 else none) else (if j < 205 then (if j = 204 then some
    6637983541929731 else none) else (if j = 205 then some 6698201668036356 else none)))))) else (if j < 215
    then (if j < 210 then (if j < 208 then (if j < 207 then (if j = 206 then some 6803960980481875 else none)
    else (if j = 207 then some 11940997918009135 else none)) else (if j < 209 then (if j = 208 then some
    6919459863177008 else none) else (if j = 209 then some 11941154148755249 else none))) else (if j < 212 then
    (if j < 211 then (if j = 210 then some 6954644102358834 else none) else (if j = 211 then some
    7015479495796531 else none)) else (if j < 213 then (if j = 212 then some 11941479661348660 else none) else
    (if j < 214 then (if j = 213 then some 7130566802450229 else none) else (if j = 214 then some
    7191744987703094 else none))))) else (if j < 220 then (if j < 217 then (if j < 216 then (if j = 215 then
    some 7297504262399799 else none) else (if j = 216 then some 11942030490904401 else none)) else (if j < 218
    then (if j = 217 then some 11942184945100627 else none) else (if j < 219 then (if j = 218 then some
    7517612716238675 else none) else (if j = 219 then some 11950826954544467 else none)))) else (if j < 222 then
    (if j < 221 then (if j = 220 then some 11942253663737683 else none) else (if j = 221 then some
    7552780578707795 else none)) else (if j < 223 then (if j = 222 then some 11942391104002899 else none) else
    (if j < 224 then (if j = 223 then some 7587981460888915 else none) else (if j = 224 then some
    11942443613027667 else none)))))))) else (if j < 262 then (if j < 243 then (if j < 234 then (if j < 229 then
    (if j < 227 then (if j < 226 then (if j = 225 then some 7658334128570195 else none) else (if j = 226 then
    some 7693534576158547 else none)) else (if j < 228 then (if j = 227 then some 11942734731284307 else none)
    else (if j = 228 then some 7763887647494483 else none))) else (if j < 231 then (if j < 230 then (if j = 229
    then some 11942925588895059 else none) else (if j = 230 then some 7869441434851155 else none)) else (if j <
    232 then (if j = 231 then some 7932059910543699 else none) else (if j < 233 then (if j = 232 then some
    11950828999803219 else none) else (if j = 233 then some 11950829268239187 else none))))) else (if j < 238
    then (if j < 236 then (if j < 235 then (if j = 234 then some 11943284487095635 else none) else (if j = 235
    then some 8045363832162131 else none)) else (if j < 237 then (if j = 236 then some 8108325340580179 else
    none) else (if j = 237 then some 11950829913155411 else none))) else (if j < 240 then (if j < 239 then (if j
    = 238 then some 11943614101235539 else none) else (if j = 239 then some 8256470979880787 else none)) else
    (if j < 241 then (if j = 240 then some 11943765500143443 else none) else (if j < 242 then (if j = 241 then
    some 8291668909270867 else none) else (if j = 242 then some 8355096986822483 else none)))))) else (if j <
    252 then (if j < 247 then (if j < 245 then (if j < 244 then (if j = 243 then some 11943958662784851 else
    none) else (if j = 244 then some 8432393670010707 else none)) else (if j < 246 then (if j = 245 then some
    11944109096740691 else none) else (if j = 246 then some 8467577884026707 else none))) else (if j < 249 then
    (if j < 248 then (if j = 247 then some 8531362444388179 else none) else (if j = 248 then some
    11944440370170707 else none)) else (if j < 250 then (if j = 249 then some 8643500573592915 else none) else
    (if j < 251 then (if j = 250 then some 8707627925022547 else none) else (if j = 251 then some
    8813375522739027 else none))))) else (if j < 257 then (if j < 254 then (if j < 253 then (if j = 252 then
    some 11945071173085011 else none) else (if j = 253 then some 8960171981842259 else none)) else (if j < 255
    then (if j = 254 then some 11945197760849747 else none) else (if j < 256 then (if j = 255 then some
    9030530143004499 else none) else (if j = 256 then some 9095411932243795 else none)))) else (if j < 259 then
    (if j < 258 then (if j = 257 then some 9201171206940499 else none) else (if j = 258 then some
    9271677370672953 else none)) else (if j < 260 then (if j = 259 then some 9377427116959570 else none) else
    (if j < 261 then (if j = 260 then some 11950834485705555 else none) else (if j = 261 then some
    11946101970189651 else none))))))) else (if j < 281 then (if j < 271 then (if j < 266 then (if j < 264 then
    (if j < 263 then (if j = 262 then some 9558306313092947 else none) else (if j = 263 then some
    11946308128887635 else none)) else (if j < 265 then (if j = 264 then some 9593490684663123 else none) else
    (if j = 265 then some 11946368542072659 else none))) else (if j < 268 then (if j < 267 then (if j = 266 then
    some 9663851390722387 else none) else (if j = 267 then some 11946514302526291 else none)) else (if j < 269
    then (if j = 268 then some 9699035628594515 else none) else (if j < 270 then (if j = 269 then some
    9765220657293139 else none) else (if j = 270 then some 9874958160130387 else none))))) else (if j < 276 then
    (if j < 273 then (if j < 272 then (if j = 271 then some 9906233038238547 else none) else (if j = 272 then
    some 11947125651711827 else none)) else (if j < 274 then (if j = 273 then some 10050880545138515 else none)
    else (if j < 275 then (if j = 274 then some 10086071897597779 else none) else (if j = 275 then some
    11947407643662163 else none)))) else (if j < 278 then (if j < 277 then (if j = 276 then some
    10156434064562515 else none) else (if j = 277 then some 11947607640140115 else none)) else (if j < 279 then
    (if j = 278 then some 10261987863718739 else none) else (if j < 280 then (if j = 279 then some
    10329270137023827 else none) else (if j = 280 then some 10470282493601619 else none)))))) else (if j < 290
    then (if j < 285 then (if j < 283 then (if j < 282 then (if j = 281 then some 11950838260868947 else none)
    else (if j = 282 then some 10540788676470611 else none)) else (if j < 284 then (if j = 283 then some
    11948433876363091 else none) else (if j = 284 then some 10684201931548499 else none))) else (if j < 287 then
    (if j < 286 then (if j = 285 then some 10752307228485459 else none) else (if j = 286 then some
    10858062618208083 else none)) else (if j < 288 then (if j = 287 then some 11950840671545171 else none) else
    (if j < 289 then (if j = 288 then some 11071231504590675 else none) else (if j = 289 then some
    11949263077943123 else none))))) else (if j < 295 then (if j < 292 then (if j < 291 then (if j = 290 then
    some 11106418696038227 else none) else (if j = 291 then some 11949466824119635 else none)) else (if j < 293
    then (if j = 292 then some 11282338274252627 else none) else (if j < 294 then (if j = 293 then some
    11316356697725267 else none) else (if j = 294 then some 11949812837425491 else none)))) else (if j < 297
    then (if j < 296 then (if j = 295 then some 11457367456523603 else none) else (if j = 296 then some
    11950086373155667 else none)) else (if j < 298 then (if j = 297 then some 11634183339681619 else none) else
    (if j < 299 then (if j = 298 then some 11950293872715603 else none) else (if j = 299 then some
    11950430641629011 else none))))))))))
  | 10 => (if j < 169 then (if j < 84 then (if j < 42 then (if j < 21 then (if j < 10 then (if j < 5 then (if j
    < 2 then (if j < 1 then (if j = 0 then some 11915590403362901 else none) else (if j = 1 then some
    11915590403366998 else none)) else (if j < 3 then (if j = 2 then some 11915590403367511 else none) else (if
    j < 4 then (if j = 3 then some 11915545037771387 else none) else (if j = 4 then some 11892363220227196 else
    none)))) else (if j < 7 then (if j < 6 then (if j = 5 then some 23272637339261 else none) else (if j = 6
    then some 11915590403369086 else none)) else (if j < 8 then (if j = 7 then some 11915590316238004 else none)
    else (if j < 9 then (if j = 8 then some 11915545084339381 else none) else (if j = 9 then some
    11892500659348662 else none))))) else (if j < 15 then (if j < 12 then (if j < 11 then (if j = 10 then some
    11915545574643895 else none) else (if j = 11 then some 11892569378825400 else none)) else (if j < 13 then
    (if j = 12 then some 164010125695673 else none) else (if j < 14 then (if j = 13 then some 11915545977301690
    else none) else (if j = 14 then some 11892706817617083 else none)))) else (if j < 18 then (if j < 16 then
    (if j = 15 then some 199194497789628 else none) else (if j < 17 then (if j = 16 then some 11892775537094845
    else none) else (if j = 17 then some 269563241968318 else none))) else (if j < 19 then (if j = 18 then some
    11915590403532017 else none) else (if j < 20 then (if j = 19 then some 11915546026222834 else none) else (if
    j = 20 then some 304747529282803 else none)))))) else (if j < 31 then (if j < 26 then (if j < 23 then (if j
    < 22 then (if j = 21 then some 11915546380117236 else none) else (if j = 22 then some 11892981695685877 else
    none)) else (if j < 24 then (if j = 23 then some 339888097109238 else none) else (if j < 25 then (if j = 24
    then some 11893119049966839 else none) else (if j = 25 then some 375116358395128 else none)))) else (if j <
    28 then (if j < 27 then (if j = 26 then some 11893187854116089 else none) else (if j = 27 then some
    445441481811194 else none)) else (if j < 29 then (if j = 28 then some 11915590403532027 else none) else (if
    j < 30 then (if j = 29 then some 11915547051046140 else none) else (if j = 30 then some 551038218681597 else
    none))))) else (if j < 36 then (if j < 33 then (if j < 32 then (if j = 31 then some 11915590320432427 else
    none) else (if j = 32 then some 11915590321743148 else none)) else (if j < 34 then (if j = 33 then some
    11915590322005293 else none) else (if j < 35 then (if j = 34 then some 11915547235755310 else none) else (if
    j = 35 then some 11893462649185583 else none)))) else (if j < 39 then (if j < 37 then (if j = 36 then some
    586222508352816 else none) else (if j < 38 then (if j = 37 then some 11915590322529585 else none) else (if j
    = 38 then some 11915547722294578 else none))) else (if j < 40 then (if j = 39 then some 11893557355521331
    else none) else (if j < 41 then (if j = 40 then some 691775707194676 else none) else (if j = 41 then some
    726959998543157 else none))))))) else (if j < 63 then (if j < 52 then (if j < 47 then (if j < 44 then (if j
    < 43 then (if j = 42 then some 11893764185040182 else none) else (if j = 43 then some 762102441223479 else
    none)) else (if j < 45 then (if j = 44 then some 11893943768360248 else none) else (if j < 46 then (if j =
    45 then some 797328823461177 else none) else (if j = 46 then some 867697567638842 else none)))) else (if j <
    49 then (if j < 48 then (if j = 47 then some 11894177038771515 else none) else (if j = 48 then some
    938024972756284 else none)) else (if j < 50 then (if j = 49 then some 11915590403385170 else none) else (if
    j < 51 then (if j = 50 then some 11915590403391314 else none) else (if j = 51 then some 11915590403391826
    else none))))) else (if j < 57 then (if j < 54 then (if j < 53 then (if j = 52 then some 11915590403392338
    else none) else (if j = 53 then some 11915590323163986 else none)) else (if j < 55 then (if j = 54 then some
    11915549198543186 else none) else (if j < 56 then (if j = 55 then some 11894493444074322 else none) else (if
    j = 56 then some 11915549466985810 else none)))) else (if j < 60 then (if j < 58 then (if j = 57 then some
    11894562243512146 else none) else (if j < 59 then (if j = 58 then some 1149131742021970 else none) else (if
    j = 59 then some 11894699682466642 else none))) else (if j < 61 then (if j = 60 then some 1184356916301138
    else none) else (if j < 62 then (if j = 61 then some 11915590325150847 else none) else (if j = 62 then some
    11915549656241280 else none)))))) else (if j < 73 then (if j < 68 then (if j < 65 then (if j < 64 then (if j
    = 63 then some 1254725582345857 else none) else (if j = 64 then some 11915550003850370 else none)) else (if
    j < 66 then (if j = 65 then some 11894837121412739 else none) else (if j < 67 then (if j = 66 then some
    1289869767241860 else none) else (if j = 67 then some 11894974560367237 else none)))) else (if j < 70 then
    (if j < 69 then (if j = 68 then some 1325094404650118 else none) else (if j = 69 then some 11915590403395719
    else none)) else (if j < 71 then (if j = 70 then some 1395463148835976 else none) else (if j < 72 then (if j
    = 71 then some 11915590403397257 else none) else (if j = 72 then some 11915590326986066 else none))))) else
    (if j < 78 then (if j < 75 then (if j < 74 then (if j = 73 then some 11895180642657618 else none) else (if j
    = 74 then some 1465831817127250 else none)) else (if j < 76 then (if j = 75 then some 11895249361347775 else
    none) else (if j < 77 then (if j = 76 then some 1500976594199744 else none) else (if j = 77 then some
    11915590327772353 else none)))) else (if j < 81 then (if j < 79 then (if j = 78 then some 11895455596848322
    else none) else (if j < 80 then (if j = 79 then some 1571385009415363 else none) else (if j = 80 then some
    11895524316191570 else none))) else (if j < 82 then (if j = 81 then some 1641715098754386 else none) else
    (if j < 83 then (if j = 82 then some 11895661755146066 else none) else (if j = 83 then some 1676899336626514
    else none)))))))) else (if j < 126 then (if j < 105 then (if j < 94 then (if j < 89 then (if j < 86 then (if
    j < 85 then (if j = 84 then some 11895730474623826 else none) else (if j = 85 then some 11915551809905918
    else none)) else (if j < 87 then (if j = 86 then some 11895867841094911 else none) else (if j < 88 then (if
    j = 87 then some 11915552077030656 else none) else (if j = 88 then some 11895936560309505 else none)))) else
    (if j < 91 then (if j < 90 then (if j = 89 then some 1888044285863170 else none) else (if j = 90 then some
    11915552688350467 else none)) else (if j < 92 then (if j = 91 then some 11896036088521988 else none) else
    (if j < 93 then (if j = 92 then some 1923191149339909 else none) else (if j = 93 then some 11896211511092486
    else none))))) else (if j < 99 then (if j < 96 then (if j < 95 then (if j = 94 then some 1958413102392583
    else none) else (if j = 95 then some 2009540393084168 else none)) else (if j < 97 then (if j = 96 then some
    11896417669522697 else none) else (if j < 98 then (if j = 97 then some 2134334962836746 else none) else (if
    j = 98 then some 2169519334795531 else none)))) else (if j < 102 then (if j < 100 then (if j = 99 then some
    11915553557882194 else none) else (if j < 101 then (if j = 100 then some 11896692479010130 else none) else
    (if j = 101 then some 2239851369506130 else none))) else (if j < 103 then (if j = 102 then some
    11896829919274322 else none) else (if j < 104 then (if j = 103 then some 2275072384345426 else none) else
    (if j = 104 then some 11915554298963282 else none)))))) else (if j < 115 then (if j < 110 then (if j < 107
    then (if j < 106 then (if j = 105 then some 2345405155550546 else none) else (if j = 106 then some
    11897036076918098 else none)) else (if j < 108 then (if j = 107 then some 2380625499825490 else none) else
    (if j < 109 then (if j = 108 then some 2521327890769234 else none) else (if j = 109 then some
    2556547427902781 else none)))) else (if j < 112 then (if j < 111 then (if j = 110 then some
    11915555104269630 else none) else (if j = 111 then some 11897517113779519 else none)) else (if j < 113 then
    (if j = 112 then some 11897688577189202 else none) else (if j < 114 then (if j = 113 then some
    2732434794390866 else none) else (if j = 114 then some 2785108407526738 else none))))) else (if j < 120 then
    (if j < 117 then (if j < 116 then (if j = 115 then some 11915590337343826 else none) else (if j = 116 then
    some 11915556446328146 else none)) else (if j < 118 then (if j = 117 then some 3013944264939346 else none)
    else (if j < 119 then (if j = 118 then some 11915556714765650 else none) else (if j = 119 then some
    11898273095278418 else none)))) else (if j < 123 then (if j < 121 then (if j = 120 then some
    3049128637030738 else none) else (if j < 122 then (if j = 121 then some 11915590403416914 else none) else
    (if j = 122 then some 11915556785923268 else none))) else (if j < 124 then (if j = 123 then some
    11898410472744133 else none) else (if j < 125 then (if j = 124 then some 3119497319982278 else none) else
    (if j = 125 then some 11915590340617415 else none))))))) else (if j < 147 then (if j < 136 then (if j < 131
    then (if j < 128 then (if j < 127 then (if j = 126 then some 11915557054883016 else none) else (if j = 127
    then some 11898616692778185 else none)) else (if j < 129 then (if j = 128 then some 11915590342452426 else
    none) else (if j < 130 then (if j = 129 then some 3154681753412811 else none) else (if j = 130 then some
    11915557654406348 else none)))) else (if j < 133 then (if j < 132 then (if j = 131 then some
    11915557385970893 else none) else (if j = 132 then some 11915557788624078 else none)) else (if j < 134 then
    (if j = 133 then some 11898754069341391 else none) else (if j < 135 then (if j = 134 then some
    3260234807551184 else none) else (if j = 135 then some 3313973500486865 else none))))) else (if j < 141 then
    (if j < 138 then (if j < 137 then (if j = 136 then some 11898997065701586 else none) else (if j = 137 then
    some 3436125054622419 else none)) else (if j < 139 then (if j = 138 then some 11899166448592084 else none)
    else (if j < 140 then (if j = 139 then some 3471309292610773 else none) else (if j = 140 then some
    3525423330403542 else none)))) else (if j < 144 then (if j < 142 then (if j = 141 then some
    11899510045864663 else none) else (if j < 143 then (if j = 142 then some 3647262962545880 else none) else
    (if j = 143 then some 11899647424636172 else none))) else (if j < 145 then (if j = 144 then some
    3752785014596877 else none) else (if j < 146 then (if j = 145 then some 11899853643359507 else none) else
    (if j = 146 then some 3823184823100692 else none)))))) else (if j < 158 then (if j < 152 then (if j < 149
    then (if j < 148 then (if j = 147 then some 11915560145823040 else none) else (if j = 148 then some
    11899891837740353 else none)) else (if j < 150 then (if j = 149 then some 11900059744904514 else none) else
    (if j < 151 then (if j = 150 then some 3928737882744131 else none) else (if j = 151 then some
    11900167310189892 else none)))) else (if j < 155 then (if j < 153 then (if j = 152 then some
    11915560549786949 else none) else (if j < 154 then (if j = 153 then some 4054288423363910 else none) else
    (if j = 154 then some 4174999284524359 else none))) else (if j < 156 then (if j = 155 then some
    11900540838126920 else none) else (if j < 157 then (if j = 156 then some 4265738253280585 else none) else
    (if j = 157 then some 11915561680845138 else none))))) else (if j < 163 then (if j < 160 then (if j < 159
    then (if j = 158 then some 11900815715941202 else none) else (if j = 159 then some 4350921815965010 else
    none)) else (if j < 161 then (if j = 160 then some 11900953099321170 else none) else (if j < 162 then (if j
    = 161 then some 4386134776430930 else none) else (if j = 162 then some 11915561949289298 else none)))) else
    (if j < 166 then (if j < 164 then (if j = 163 then some 4456503520615762 else none) else (if j < 165 then
    (if j = 164 then some 11915590350316882 else none) else (if j = 165 then some 11915562028963154 else none)))
    else (if j < 167 then (if j = 166 then some 4491687839733586 else none) else (if j < 168 then (if j = 167
    then some 11901159259055954 else none) else (if j = 168 then some 4526844159273298 else none))))))))) else
    (if j < 254 then (if j < 211 then (if j < 190 then (if j < 179 then (if j < 174 then (if j < 171 then (if j
    < 170 then (if j = 169 then some 11915590350744402 else none) else (if j = 170 then some 11915562888807250
    else none)) else (if j < 172 then (if j = 171 then some 11901268969211218 else none) else (if j < 173 then
    (if j = 172 then some 4597213628548946 else none) else (if j = 173 then some 11901434191235410 else none))))
    else (if j < 176 then (if j < 175 then (if j = 174 then some 4632425381055314 else none) else (if j = 175
    then some 4688775351979346 else none)) else (if j < 177 then (if j = 176 then some 4773162869416274 else
    none) else (if j < 178 then (if j = 177 then some 11915563425686354 else none) else (if j = 178 then some
    11901777788626258 else none))))) else (if j < 184 then (if j < 181 then (if j < 180 then (if j = 179 then
    some 11901846456804690 else none) else (if j = 180 then some 4878689225319762 else none)) else (if j < 182
    then (if j = 181 then some 11915590353200466 else none) else (if j < 183 then (if j = 182 then some
    11915563828325714 else none) else (if j = 183 then some 11915563962543954 else none)))) else (if j < 187
    then (if j < 185 then (if j = 184 then some 4949084678992210 else none) else (if j < 186 then (if j = 185
    then some 11902190105568594 else none) else (if j = 186 then some 5019427570099538 else none))) else (if j <
    188 then (if j = 187 then some 11902396263917394 else none) else (if j < 189 then (if j = 188 then some
    11915564718662875 else none) else (if j = 189 then some 11915564987360476 else none)))))) else (if j < 200
    then (if j < 195 then (if j < 192 then (if j < 191 then (if j = 190 then some 11902533654455517 else none)
    else (if j = 191 then some 5195375286330590 else none)) else (if j < 193 then (if j = 192 then some
    11902602374456543 else none) else (if j < 194 then (if j = 193 then some 11902739861382482 else none) else
    (if j = 194 then some 5300903486334290 else none)))) else (if j < 197 then (if j < 196 then (if j = 195 then
    some 5393837183378658 else none) else (if j = 196 then some 11915566332159253 else none)) else (if j < 198
    then (if j = 197 then some 11903059120530710 else none) else (if j < 199 then (if j = 198 then some
    5512010748044567 else none) else (if j = 199 then some 11903220853679384 else none))))) else (if j < 205
    then (if j < 202 then (if j < 201 then (if j = 200 then some 5547219011675417 else none) else (if j = 201
    then some 5605355689256218 else none)) else (if j < 203 then (if j = 202 then some 11903403702265115 else
    none) else (if j < 204 then (if j = 203 then some 5687933458359580 else none) else (if j = 204 then some
    11903564495103261 else none)))) else (if j < 208 then (if j < 206 then (if j = 205 then some
    5723117696230686 else none) else (if j < 207 then (if j = 206 then some 5781621190599967 else none) else (if
    j = 207 then some 11903908092486944 else none))) else (if j < 209 then (if j = 208 then some
    5899040093545761 else none) else (if j < 210 then (if j = 209 then some 5993139739993378 else none) else (if
    j = 210 then some 6110146954437970 else none))))))) else (if j < 232 then (if j < 221 then (if j < 216 then
    (if j < 213 then (if j < 212 then (if j = 211 then some 11915568928695627 else none) else (if j = 212 then
    some 11904526526096716 else none)) else (if j < 214 then (if j = 213 then some 11915590363686226 else none)
    else (if j < 215 then (if j = 214 then some 11915569156426066 else none) else (if j = 215 then some
    11904732686551890 else none)))) else (if j < 218 then (if j < 217 then (if j = 216 then some
    6356459574103378 else none) else (if j = 217 then some 11915569465504594 else none)) else (if j < 219 then
    (if j = 218 then some 11904801405314386 else none) else (if j < 220 then (if j = 219 then some
    6426828357612882 else none) else (if j = 220 then some 11904918215051090 else none))))) else (if j < 226
    then (if j < 223 then (if j < 222 then (if j = 221 then some 6461992194394450 else none) else (if j = 222
    then some 6497197101851986 else none)) else (if j < 224 then (if j = 223 then some 11905125044572498 else
    none) else (if j < 225 then (if j = 224 then some 6567545981752146 else none) else (if j = 225 then some
    11905282481968466 else none)))) else (if j < 229 then (if j < 227 then (if j = 226 then some
    6602750218065746 else none) else (if j < 228 then (if j = 227 then some 6673118962243922 else none) else (if
    j = 228 then some 11915570673465170 else none))) else (if j < 230 then (if j = 229 then some
    11915570941901138 else none) else (if j < 231 then (if j = 230 then some 11905557322120018 else none) else
    (if j = 231 then some 6743487668927826 else none)))))) else (if j < 243 then (if j < 237 then (if j < 234
    then (if j < 233 then (if j = 232 then some 11905626079346514 else none) else (if j = 233 then some
    6839213937511250 else none)) else (if j < 235 then (if j = 234 then some 11915571443705170 else none) else
    (if j < 236 then (if j = 235 then some 11905832204281170 else none) else (if j = 236 then some
    6919390743143762 else none)))) else (if j < 240 then (if j < 238 then (if j = 237 then some
    11905969644545362 else none) else (if j < 239 then (if j = 238 then some 6954593907025234 else none) else
    (if j = 239 then some 11915572015703378 else none))) else (if j < 241 then (if j = 240 then some
    11915571712402770 else none) else (if j < 242 then (if j = 241 then some 11915572115318098 else none) else
    (if j = 242 then some 11906107082712402 else none))))) else (if j < 248 then (if j < 245 then (if j < 244
    then (if j = 243 then some 7024962650416466 else none) else (if j = 244 then some 7086054298002770 else
    none)) else (if j < 246 then (if j = 245 then some 11906364411068754 else none) else (if j < 247 then (if j
    = 246 then some 7200867229483858 else none) else (if j = 247 then some 11906519432602962 else none)))) else
    (if j < 251 then (if j < 249 then (if j = 248 then some 7236051467412818 else none) else (if j < 250 then
    (if j = 249 then some 7297504095413586 else none) else (if j = 250 then some 11906846118497618 else none)))
    else (if j < 252 then (if j = 251 then some 7411974133108562 else none) else (if j < 253 then (if j = 252
    then some 7473769585747282 else none) else (if j = 253 then some 7579528860393810 else none)))))))) else (if
    j < 296 then (if j < 275 then (if j < 264 then (if j < 259 then (if j < 256 then (if j < 255 then (if j =
    254 then some 11907275316962642 else none) else (if j = 255 then some 7658265245033810 else none)) else (if
    j < 257 then (if j = 256 then some 11915574700057938 else none) else (if j < 258 then (if j = 257 then some
    11915574968493394 else none) else (if j = 258 then some 11907481505277266 else none)))) else (if j < 261
    then (if j < 260 then (if j = 259 then some 7728634555704658 else none) else (if j = 260 then some
    7791047380477266 else none)) else (if j < 262 then (if j = 261 then some 11907825102660946 else none) else
    (if j < 263 then (if j = 262 then some 7904571985405266 else none) else (if j = 263 then some
    11908031232779556 else none))))) else (if j < 269 then (if j < 266 then (if j < 265 then (if j = 264 then
    some 8010125073622309 else none) else (if j = 265 then some 8108325233927465 else none)) else (if j < 267
    then (if j = 266 then some 11908360873354574 else none) else (if j < 268 then (if j = 267 then some
    8186033245693263 else none) else (if j = 268 then some 8249337574499664 else none)))) else (if j < 272 then
    (if j < 270 then (if j = 269 then some 8355083587331409 else none) else (if j < 271 then (if j = 270 then
    some 11915577384369490 else none) else (if j = 271 then some 11908924591701842 else none))) else (if j < 273
    then (if j = 272 then some 11908993310398802 else none) else (if j < 274 then (if j = 273 then some
    8537877909216082 else none) else (if j = 274 then some 11915578189687634 else none)))))) else (if j < 285
    then (if j < 280 then (if j < 277 then (if j < 276 then (if j = 275 then some 11909118290439506 else none)
    else (if j = 276 then some 8608247347556178 else none)) else (if j < 278 then (if j = 277 then some
    11909268188836178 else none) else (if j < 279 then (if j = 278 then some 8643443799241554 else none) else
    (if j = 279 then some 8707627768231250 else none)))) else (if j < 282 then (if j < 281 then (if j = 280 then
    some 11915578726565714 else none) else (if j = 281 then some 11909543089555794 else none)) else (if j < 283
    then (if j = 282 then some 8784181287603026 else none) else (if j < 284 then (if j = 283 then some
    8854550031781202 else none) else (if j = 284 then some 8889722995365202 else none))))) else (if j < 290 then
    (if j < 287 then (if j < 286 then (if j = 285 then some 11915579242751314 else none) else (if j = 286 then
    some 11909817948349778 else none)) else (if j < 288 then (if j = 287 then some 8995287501546834 else none)
    else (if j < 289 then (if j = 288 then some 11909944514321746 else none) else (if j = 289 then some
    9030461134610258 else none)))) else (if j < 293 then (if j < 291 then (if j = 290 then some 9065656245428562
    else none) else (if j < 292 then (if j = 291 then some 11910151364294482 else none) else (if j = 292 then
    some 9136015076374866 else none))) else (if j < 294 then (if j = 293 then some 11910299003796306 else none)
    else (if j < 295 then (if j = 294 then some 9171199314246994 else none) else (if j = 295 then some
    9236424163999570 else none))))))) else (if j < 317 then (if j < 306 then (if j < 301 then (if j < 298 then
    (if j < 297 then (if j = 296 then some 9347131241025874 else none) else (if j = 297 then some
    11910848743122258 else none)) else (if j < 299 then (if j = 298 then some 9452684341060946 else none) else
    (if j < 300 then (if j = 299 then some 11910986181551442 else none) else (if j = 300 then some
    9523044226344274 else none)))) else (if j < 303 then (if j < 302 then (if j = 301 then some 9624208171246930
    else none) else (if j = 302 then some 9694714354357074 else none)) else (if j < 304 then (if j = 303 then
    some 11911390716405074 else none) else (if j < 305 then (if j = 304 then some 9769336175764818 else none)
    else (if j = 305 then some 11911535941297490 else none))))) else (if j < 311 then (if j < 308 then (if j <
    307 then (if j = 306 then some 9804520414946642 else none) else (if j = 307 then some 9870979799622994 else
    none)) else (if j < 309 then (if j = 308 then some 11911872438248786 else none) else (if j < 310 then (if j
    = 309 then some 9980443093542226 else none) else (if j = 310 then some 10047245270033746 else none)))) else
    (if j < 314 then (if j < 312 then (if j = 311 then some 10153004544730450 else none) else (if j < 313 then
    (if j = 312 then some 10261918998504786 else none) else (if j = 313 then some 10294016900244818 else none)))
    else (if j < 315 then (if j = 314 then some 11915585294869842 else none) else (if j < 316 then (if j = 315
    then some 11912910336599378 else none) else (if j = 316 then some 10543394918933842 else none)))))) else (if
    j < 328 then (if j < 322 then (if j < 319 then (if j < 318 then (if j = 317 then some 11913047776863570 else
    none) else (if j = 318 then some 10578584258389330 else none)) else (if j < 320 then (if j = 319 then some
    11915585974337874 else none) else (if j < 321 then (if j = 320 then some 11913111796613970 else none) else
    (if j = 321 then some 11913253934499154 else none)))) else (if j < 325 then (if j < 323 then (if j = 322
    then some 10684137373861714 else none) else (if j < 324 then (if j = 323 then some 10789686604375378 else
    none) else (if j = 324 then some 10824870842242386 else none))) else (if j < 326 then (if j = 325 then some
    11913731487997266 else none) else (if j < 327 then (if j = 326 then some 10930424763817810 else none) else
    (if j = 327 then some 10999078742303058 else none))))) else (if j < 333 then (if j < 330 then (if j < 329
    then (if j = 328 then some 11915587853391698 else none) else (if j = 329 then some 11914216013994322 else
    none)) else (if j < 331 then (if j = 330 then some 11914351301797202 else none) else (if j < 332 then (if j
    = 331 then some 11317454061872466 else none) else (if j = 332 then some 11351609655600466 else none)))) else
    (if j < 336 then (if j < 334 then (if j = 333 then some 11423007583675730 else none) else (if j < 335 then
    (if j = 334 then some 11914697047713106 else none) else (if j = 335 then some 11914833147108178 else none)))
    else (if j < 337 then (if j = 336 then some 11915040646407506 else none) else (if j < 338 then (if j = 337
    then some 11915108561888594 else none) else (if j = 338 then some 11774646488048978 else none))))))))))
  | 11 => (if j < 169 then (if j < 84 then (if j < 42 then (if j < 21 then (if j < 10 then (if j < 5 then (if j
    < 2 then (if j < 1 then (if j = 0 then some 10611221039679571 else none) else (if j = 1 then some
    10611220961450629 else none)) else (if j < 3 then (if j = 2 then some 10611221039831686 else none) else (if
    j < 4 then (if j = 3 then some 10611180640295559 else none) else (if j = 4 then some 10590605196659336 else
    none)))) else (if j < 7 then (if j < 6 then (if j = 5 then some 10611221039682697 else none) else (if j = 6
    then some 91053788239498 else none)) else (if j < 8 then (if j = 7 then some 10590742635616395 else none)
    else (if j < 9 then (if j = 8 then some 10611220962499263 else none) else (if j = 9 then some
    10611181177166528 else none))))) else (if j < 15 then (if j < 12 then (if j < 11 then (if j = 10 then some
    10590811355241153 else none) else (if j = 11 then some 161462529448642 else none)) else (if j < 13 then (if
    j = 12 then some 10611181311384259 else none) else (if j < 14 then (if j = 13 then some 196646824467140 else
    none) else (if j = 14 then some 231791813467333 else none)))) else (if j < 18 then (if j < 16 then (if j =
    15 then some 10611221039685318 else none) else (if j < 17 then (if j = 16 then some 10611220963547902 else
    none) else (if j = 17 then some 10611220964334335 else none))) else (if j < 19 then (if j = 18 then some
    10611181848255232 else none) else (if j < 20 then (if j = 19 then some 10591086233148161 else none) else (if
    j = 20 then some 10611220964858626 else none)))))) else (if j < 31 then (if j < 26 then (if j < 23 then (if
    j < 22 then (if j = 21 then some 10611182250908419 else none) else (if j = 22 then some 10591223672101636
    else none)) else (if j < 24 then (if j = 23 then some 372568761981701 else none) else (if j < 25 then (if j
    = 24 then some 10591292391578374 else none) else (if j = 25 then some 442937431710471 else none)))) else (if
    j < 28 then (if j < 27 then (if j = 26 then some 10611182653561608 else none) else (if j = 27 then some
    10611182787779337 else none)) else (if j < 29 then (if j = 28 then some 10591498550008586 else none) else
    (if j < 30 then (if j = 29 then some 10611221039831819 else none) else (if j = 30 then some 548490622425868
    else none))))) else (if j < 36 then (if j < 33 then (if j < 32 then (if j = 31 then some 10611221039691053
    else none) else (if j = 32 then some 10611221039695149 else none)) else (if j < 34 then (if j = 33 then some
    10611221039695661 else none) else (if j < 35 then (if j = 34 then some 10611221039696173 else none) else (if
    j = 35 then some 10611220965763156 else none)))) else (if j < 39 then (if j < 37 then (if j = 36 then some
    10611183056074325 else none) else (if j < 38 then (if j = 37 then some 10591773427775574 else none) else (if
    j = 38 then some 654043738552919 else none))) else (if j < 40 then (if j = 39 then some 10611221039696984
    else none) else (if j < 41 then (if j = 40 then some 689228110646873 else none) else (if j = 41 then some
    10611220966955821 else none))))))) else (if j < 63 then (if j < 52 then (if j < 47 then (if j < 44 then (if
    j < 43 then (if j = 42 then some 10611183251249804 else none) else (if j = 43 then some 724412410256013 else
    none)) else (if j < 45 then (if j = 44 then some 10591979586345614 else none) else (if j < 46 then (if j =
    45 then some 759559408212623 else none) else (if j = 46 then some 10611221039699245 else none)))) else (if j
    < 49 then (if j < 48 then (if j = 47 then some 10592117025167149 else none) else (if j = 48 then some
    829928554912045 else none)) else (if j < 50 then (if j = 49 then some 10611221039700781 else none) else (if
    j < 51 then (if j = 50 then some 10592254464122157 else none) else (if j = 51 then some 10611220969315015
    else none))))) else (if j < 57 then (if j < 54 then (if j < 53 then (if j = 52 then some 10611184058915528
    else none) else (if j = 53 then some 10592323113474761 else none)) else (if j < 55 then (if j = 54 then some
    10611184398392010 else none) else (if j < 56 then (if j = 55 then some 10592391903206091 else none) else (if
    j = 56 then some 970666580269772 else none)))) else (if j < 60 then (if j < 58 then (if j = 57 then some
    10592529342159565 else none) else (if j < 59 then (if j = 58 then some 1005887459580622 else none) else (if
    j = 59 then some 10611184801045199 else none))) else (if j < 61 then (if j = 60 then some 10592598061636304
    else none) else (if j < 62 then (if j = 61 then some 10592735500460241 else none) else (if j = 62 then some
    1181809319897298 else none)))))) else (if j < 73 then (if j < 68 then (if j < 65 then (if j < 64 then (if j
    = 63 then some 10611220971936557 else none) else (if j = 64 then some 10611220973247277 else none)) else (if
    j < 66 then (if j = 65 then some 10611220973771565 else none) else (if j < 67 then (if j = 66 then some
    10611185268710189 else none) else (if j = 67 then some 10592872871910189 else none)))) else (if j < 70 then
    (if j < 69 then (if j = 68 then some 1216958057044781 else none) else (if j = 69 then some 10593010312698669
    else none)) else (if j < 71 then (if j = 70 then some 1252177998666541 else none) else (if j < 72 then (if j
    = 71 then some 10611186009004845 else none) else (if j = 72 then some 10611221039831821 else none))))) else
    (if j < 78 then (if j < 75 then (if j < 74 then (if j = 73 then some 1322511911770925 else none) else (if j
    = 74 then some 1357731180469006 else none)) else (if j < 76 then (if j = 75 then some 10611220972722959 else
    none) else (if j < 77 then (if j = 76 then some 1410232795683629 else none) else (if j = 77 then some
    10593422695357229 else none)))) else (if j < 81 then (if j < 79 then (if j = 78 then some 1498434443303725
    else none) else (if j < 80 then (if j = 79 then some 10593560134310701 else none) else (if j = 80 then some
    1533618681174829 else none))) else (if j < 82 then (if j = 81 then some 10593628853787437 else none) else
    (if j < 83 then (if j = 82 then some 10593870043044653 else none) else (if j = 83 then some 1674357243271981
    else none)))))))) else (if j < 126 then (if j < 105 then (if j < 94 then (if j < 89 then (if j < 86 then (if
    j < 85 then (if j = 84 then some 1709574901357328 else none) else (if j = 85 then some 10611221039711533
    else none)) else (if j < 87 then (if j = 86 then some 10611221039713581 else none) else (if j < 88 then (if
    j = 87 then some 10611221039714093 else none) else (if j = 88 then some 10611220977441424 else none)))) else
    (if j < 91 then (if j < 90 then (if j = 89 then some 10594247329077905 else none) else (if j = 90 then some
    10611220977703570 else none)) else (if j < 92 then (if j = 91 then some 1920681133890195 else none) else (if
    j < 93 then (if j = 92 then some 10611220976130708 else none) else (if j = 93 then some 10611188093049493
    else none))))) else (if j < 99 then (if j < 96 then (if j < 95 then (if j = 94 then some 10594453487508118
    else none) else (if j = 95 then some 10611220977965719 else none)) else (if j < 97 then (if j = 96 then some
    1955865505979032 else none) else (if j < 98 then (if j = 97 then some 10611188693239449 else none) else (if
    j = 98 then some 10611188424923802 else none)))) else (if j < 102 then (if j < 100 then (if j = 99 then some
    10611188827576987 else none) else (if j < 101 then (if j = 100 then some 10594590926461596 else none) else
    (if j = 101 then some 2061418622245533 else none))) else (if j < 103 then (if j = 102 then some
    2115363411363998 else none) else (if j < 104 then (if j = 103 then some 10594865804254879 else none) else
    (if j = 104 then some 2237340482576544 else none)))))) else (if j < 115 then (if j < 110 then (if j < 107
    then (if j < 106 then (if j = 105 then some 10611189364335265 else none) else (if j = 106 then some
    10611189437323987 else none)) else (if j < 108 then (if j = 107 then some 2342893538138836 else none) else
    (if j < 109 then (if j = 108 then some 10595140682275547 else none) else (if j = 109 then some
    2378046698314460 else none)))) else (if j < 112 then (if j < 111 then (if j = 110 then some
    10611190110509841 else none) else (if j = 111 then some 10595346782509842 else none)) else (if j < 113 then
    (if j = 112 then some 2483631029377811 else none) else (if j < 114 then (if j = 113 then some
    10611220982422292 else none) else (if j = 114 then some 10611190572407573 else none))))) else (if j < 120
    then (if j < 117 then (if j < 116 then (if j = 115 then some 10595552999136022 else none) else (if j = 116
    then some 10611220982160151 else none)) else (if j < 118 then (if j = 117 then some 2553999831489304 else
    none) else (if j < 119 then (if j = 118 then some 10595660239100697 else none) else (if j = 119 then some
    10611190975060762 else none)))) else (if j < 123 then (if j < 121 then (if j = 120 then some
    2679412876532507 else none) else (if j < 122 then (if j = 121 then some 10596034035473180 else none) else
    (if j = 122 then some 2800290436111133 else none))) else (if j < 124 then (if j = 123 then some
    10611191780267309 else none) else (if j < 125 then (if j = 124 then some 10596240193804077 else none) else
    (if j = 125 then some 2941027924367661 else none))))))) else (if j < 147 then (if j < 136 then (if j < 131
    then (if j < 128 then (if j < 127 then (if j = 126 then some 10611221039740717 else none) else (if j = 127
    then some 10611220983887149 else none)) else (if j < 129 then (if j = 128 then some 10611191857857325 else
    none) else (if j < 130 then (if j = 129 then some 2976212240876845 else none) else (if j = 130 then some
    10611192182922029 else none)))) else (if j < 133 then (if j < 132 then (if j = 131 then some
    10596377632759085 else none) else (if j = 132 then some 3011367945953069 else none)) else (if j < 134 then
    (if j = 133 then some 10596515071713581 else none) else (if j < 135 then (if j = 134 then some
    3046581040636717 else none) else (if j = 135 then some 10611221039741741 else none))))) else (if j < 141
    then (if j < 138 then (if j < 137 then (if j = 136 then some 3116949784821037 else none) else (if j = 137
    then some 10611221039742765 else none)) else (if j < 139 then (if j = 138 then some 10611192664841005 else
    none) else (if j < 140 then (if j = 139 then some 3187318475086637 else none) else (if j = 140 then some
    10611220984940333 else none)))) else (if j < 144 then (if j < 142 then (if j = 141 then some
    10611220985989421 else none) else (if j < 143 then (if j = 142 then some 10596762032429869 else none) else
    (if j = 143 then some 3222475118107437 else none))) else (if j < 145 then (if j = 144 then some
    3257687273171245 else none) else (if j < 146 then (if j = 145 then some 3292871645354797 else none) else (if
    j = 146 then some 10611193525109549 else none)))))) else (if j < 158 then (if j < 152 then (if j < 149 then
    (if j < 148 then (if j = 147 then some 10597202214148771 else none) else (if j = 148 then some
    3433581835344548 else none)) else (if j < 150 then (if j = 149 then some 10611220988451493 else none) else
    (if j < 151 then (if j = 150 then some 10611193927850797 else none) else (if j = 151 then some
    10611194062068525 else none)))) else (if j < 155 then (if j < 153 then (if j = 152 then some
    3503977825983277 else none) else (if j < 154 then (if j = 153 then some 10597545863961256 else none) else
    (if j = 154 then some 3574320181172905 else none))) else (if j < 156 then (if j = 155 then some
    10597752022304045 else none) else (if j < 157 then (if j = 156 then some 10611194952571614 else none) else
    (if j = 157 then some 10597820693895903 else none))))) else (if j < 163 then (if j < 160 then (if j < 159
    then (if j = 158 then some 3750242530777824 else none) else (if j = 159 then some 10597958133635809 else
    none)) else (if j < 161 then (if j = 160 then some 3785452807674594 else none) else (if j < 162 then (if j =
    161 then some 10611195672681187 else none) else (if j = 162 then some 10598001264712420 else none)))) else
    (if j < 166 then (if j < 164 then (if j = 163 then some 3855796365843173 else none) else (if j < 165 then
    (if j = 164 then some 10598164339251942 else none) else (if j = 165 then some 3891005970864871 else none)))
    else (if j < 167 then (if j = 166 then some 3948455453416168 else none) else (if j < 168 then (if j = 167
    then some 10598345533184745 else none) else (if j = 168 then some 4031718763158250 else none))))))))) else
    (if j < 253 then (if j < 211 then (if j < 190 then (if j < 179 then (if j < 174 then (if j < 171 then (if j
    < 170 then (if j = 169 then some 4054214680664811 else none) else (if j = 170 then some 10598714095065836
    else none)) else (if j < 172 then (if j = 171 then some 4172456654166765 else none) else (if j < 173 then
    (if j = 172 then some 4265733277419758 else none) else (if j = 173 then some 10611197102676781 else none))))
    else (if j < 176 then (if j < 175 then (if j = 174 then some 4348402763455277 else none) else (if j = 175
    then some 4383563960441645 else none)) else (if j < 177 then (if j = 176 then some 4418771552197408 else
    none) else (if j < 178 then (if j = 177 then some 10611197640858401 else none) else (if j = 178 then some
    10599263806053154 else none))))) else (if j < 184 then (if j < 181 then (if j < 180 then (if j = 179 then
    some 10599401289833261 else none) else (if j = 180 then some 10611220996759853 else none)) else (if j < 182
    then (if j = 181 then some 10611198447737645 else none) else (if j < 183 then (if j = 182 then some
    10599744887145773 else none) else (if j = 183 then some 10611198893840173 else none)))) else (if j < 187
    then (if j < 185 then (if j = 184 then some 10599813606693677 else none) else (if j < 186 then (if j = 185
    then some 4805799645108525 else none) else (if j = 186 then some 10611199296496941 else none))) else (if j <
    188 then (if j = 187 then some 10599951045584685 else none) else (if j < 189 then (if j = 188 then some
    4840984017201453 else none) else (if j = 189 then some 10600019765062445 else none)))))) else (if j < 200
    then (if j < 195 then (if j < 192 then (if j < 191 then (if j = 190 then some 4911352761380141 else none)
    else (if j = 191 then some 10600157162325805 else none)) else (if j < 193 then (if j = 192 then some
    4946515617204525 else none) else (if j < 194 then (if j = 193 then some 10611221039762221 else none) else
    (if j = 194 then some 10600363362442029 else none)))) else (if j < 197 then (if j < 196 then (if j = 195
    then some 5016905877642541 else none) else (if j = 196 then some 10611199928851245 else none)) else (if j <
    198 then (if j = 197 then some 10600432044759853 else none) else (if j < 199 then (if j = 198 then some
    5087274584922925 else none) else (if j = 199 then some 10611221001296685 else none))))) else (if j < 205
    then (if j < 202 then (if j < 201 then (if j = 200 then some 10611200197810989 else none) else (if j = 201
    then some 10600638240414509 else none)) else (if j < 203 then (if j = 202 then some 10611221003131693 else
    none) else (if j < 204 then (if j = 203 then some 5122458993974061 else none) else (if j = 204 then some
    10611200772885805 else none)))) else (if j < 208 then (if j < 206 then (if j = 205 then some
    10611200504519469 else none) else (if j < 207 then (if j = 206 then some 10611200907172653 else none) else
    (if j = 207 then some 10600775641357101 else none))) else (if j < 209 then (if j = 208 then some
    5228012072491821 else none) else (if j < 210 then (if j = 209 then some 5288141652315949 else none) else (if
    j = 210 then some 10601031095639853 else none))))))) else (if j < 232 then (if j < 221 then (if j < 216 then
    (if j < 213 then (if j < 212 then (if j = 211 then some 5403914777485613 else none) else (if j = 212 then
    some 10601187996228397 else none)) else (if j < 214 then (if j = 213 then some 5439099015420717 else none)
    else (if j < 215 then (if j = 214 then some 5499591482301229 else none) else (if j = 215 then some
    10601531593554221 else none)))) else (if j < 218 then (if j < 217 then (if j = 216 then some
    5615040203160365 else none) else (if j = 217 then some 10611202348178221 else none)) else (if j < 219 then
    (if j = 218 then some 5720593285143341 else none) else (if j < 220 then (if j = 219 then some
    10611202517785389 else none) else (if j = 220 then some 10611202786220845 else none))))) else (if j < 226
    then (if j < 223 then (if j < 222 then (if j = 221 then some 10601806436653869 else none) else (if j = 222
    then some 5755777656970029 else none)) else (if j < 224 then (if j = 223 then some 10601875190995757 else
    none) else (if j < 225 then (if j = 224 then some 10601943910472493 else none) else (if j = 225 then some
    5861312822663981 else none)))) else (if j < 229 then (if j < 227 then (if j = 226 then some 5922628581024557
    else none) else (if j < 228 then (if j = 227 then some 10602287474825967 else none) else (if j = 228 then
    some 6037235321428720 else none))) else (if j < 230 then (if j = 229 then some 6098894006409973 else none)
    else (if j < 231 then (if j = 230 then some 10602631105239798 else none) else (if j = 231 then some
    6177990156638967 else none)))))) else (if j < 242 then (if j < 237 then (if j < 234 then (if j < 233 then
    (if j = 232 then some 10602752407132964 else none) else (if j = 233 then some 6283527270325029 else none))
    else (if j < 235 then (if j = 234 then some 10602905953524518 else none) else (if j < 236 then (if j = 235
    then some 6318727615634215 else none) else (if j = 236 then some 6389096360074024 else none)))) else (if j <
    239 then (if j < 238 then (if j = 237 then some 10603165291797289 else none) else (if j = 238 then some
    6459449832528682 else none)) else (if j < 240 then (if j = 239 then some 6521931137702699 else none) else
    (if j < 241 then (if j = 240 then some 6627690412399404 else none) else (if j = 241 then some
    10611221039779629 else none))))) else (if j < 247 then (if j < 244 then (if j < 243 then (if j = 242 then
    some 10611206248048429 else none) else (if j = 243 then some 6740940082751789 else none)) else (if j < 245
    then (if j = 244 then some 10611206544276781 else none) else (if j < 246 then (if j = 245 then some
    10603730616827693 else none) else (if j = 246 then some 6776110120812845 else none)))) else (if j < 250 then
    (if j < 248 then (if j = 247 then some 10603868028781357 else none) else (if j < 249 then (if j = 248 then
    some 6811308854199597 else none) else (if j = 249 then some 10603936775266093 else none))) else (if j < 251
    then (if j = 250 then some 6881663505522989 else none) else (if j < 252 then (if j = 251 then some
    10611221039801133 else none) else (if j = 252 then some 10611207215379757 else none)))))))) else (if j < 295
    then (if j < 274 then (if j < 263 then (if j < 258 then (if j < 255 then (if j < 254 then (if j = 253 then
    some 6987230714656557 else none) else (if j = 254 then some 10611207324982061 else none)) else (if j < 256
    then (if j = 255 then some 10604211629087533 else none) else (if j < 257 then (if j = 256 then some
    10611207592061741 else none) else (if j = 257 then some 10604280348257581 else none)))) else (if j < 260
    then (if j < 259 then (if j = 258 then some 7092783807049517 else none) else (if j = 259 then some
    10611208154892077 else none)) else (if j < 261 then (if j = 260 then some 10604404658260269 else none) else
    (if j < 262 then (if j = 261 then some 7127955452316461 else none) else (if j = 262 then some
    10604555250552109 else none))))) else (if j < 268 then (if j < 265 then (if j < 264 then (if j = 263 then
    some 7163152575090477 else none) else (if j = 264 then some 7226992968978733 else none)) else (if j < 266
    then (if j = 265 then some 10604761408988973 else none) else (if j < 267 then (if j = 266 then some
    7339074435541293 else none) else (if j = 267 then some 7374258807634733 else none)))) else (if j < 271 then
    (if j < 269 then (if j = 268 then some 10605036265429805 else none) else (if j < 270 then (if j = 269 then
    some 7444615585225517 else none) else (if j = 270 then some 10605162026654509 else none))) else (if j < 272
    then (if j = 271 then some 7514984731269933 else none) else (if j < 273 then (if j = 272 then some
    7550180647131949 else none) else (if j = 273 then some 10605448603786029 else none)))))) else (if j < 284
    then (if j < 279 then (if j < 276 then (if j < 275 then (if j = 274 then some 7620538272209709 else none)
    else (if j = 275 then some 10605654762188077 else none)) else (if j < 277 then (if j = 276 then some
    7726102528519981 else none) else (if j < 278 then (if j = 277 then some 10611210819885869 else none) else
    (if j = 278 then some 10605781714361133 else none)))) else (if j < 281 then (if j < 280 then (if j = 279
    then some 7831645560920877 else none) else (if j = 280 then some 10605929623083821 else none)) else (if j <
    282 then (if j = 281 then some 7866840000125741 else none) else (if j < 283 then (if j = 282 then some
    7932054783810349 else none) else (if j = 283 then some 10606126269094701 else none))))) else (if j < 289
    then (if j < 286 then (if j < 285 then (if j = 284 then some 8007568244235053 else none) else (if j = 285
    then some 10606273237506861 else none)) else (if j < 287 then (if j = 286 then some 8042752482106157 else
    none) else (if j < 288 then (if j = 287 then some 8108320258153261 else none) else (if j = 288 then some
    10606616834890541 else none)))) else (if j < 292 then (if j < 290 then (if j = 289 then some
    8218674879421229 else none) else (if j < 291 then (if j = 290 then some 8319838807520045 else none) else (if
    j = 291 then some 10611212971301677 else none))) else (if j < 293 then (if j = 292 then some
    10607029137333037 else none) else (if j < 294 then (if j = 293 then some 8429789956168493 else none) else
    (if j = 294 then some 8500158700608301 else none))))))) else (if j < 316 then (if j < 305 then (if j < 300
    then (if j < 297 then (if j < 296 then (if j = 295 then some 8535335570397997 else none) else (if j = 296
    then some 8570527458679597 else none)) else (if j < 298 then (if j = 297 then some 8672369723202349 else
    none) else (if j < 299 then (if j = 298 then some 8816811339569965 else none) else (if j = 299 then some
    10611221028821805 else none)))) else (if j < 302 then (if j < 301 then (if j = 300 then some
    10611221030132525 else none) else (if j = 301 then some 10611221030394669 else none)) else (if j < 303 then
    (if j = 302 then some 10611214854005549 else none) else (if j < 304 then (if j = 303 then some
    10607991213663533 else none) else (if j = 304 then some 8957555541157677 else none))))) else (if j < 310
    then (if j < 307 then (if j < 306 then (if j = 305 then some 10611221030906157 else none) else (if j = 306
    then some 10611215268469549 else none)) else (if j < 308 then (if j = 307 then some 10608122757791021 else
    none) else (if j < 309 then (if j = 308 then some 9063108667916077 else none) else (if j = 309 then some
    9098293031361325 else none)))) else (if j < 313 then (if j < 311 then (if j = 310 then some
    10608329587312941 else none) else (if j < 312 then (if j = 311 then some 9133472311823149 else none) else
    (if j = 312 then some 10608472260758829 else none))) else (if j < 314 then (if j = 313 then some
    9168661784186669 else none) else (if j < 315 then (if j = 314 then some 9239030528364845 else none) else (if
    j = 315 then some 10608742441048877 else none)))))) else (if j < 327 then (if j < 321 then (if j < 318 then
    (if j < 317 then (if j = 316 then some 9309394843360045 else none) else (if j = 317 then some
    9485321132982573 else none)) else (if j < 319 then (if j = 318 then some 10611217013293869 else none) else
    (if j < 320 then (if j = 319 then some 10609159455524141 else none) else (if j = 320 then some
    10611217678097197 else none)))) else (if j < 324 then (if j < 322 then (if j = 321 then some
    10609293265361709 else none) else (if j < 323 then (if j = 322 then some 10609434328980269 else none) else
    (if j = 323 then some 9661242989239085 else none))) else (if j < 325 then (if j = 324 then some
    10609568685382445 else none) else (if j < 326 then (if j = 325 then some 10611218082061101 else none) else
    (if j = 326 then some 9800537372777261 else none))))) else (if j < 332 then (if j < 329 then (if j < 328
    then (if j = 327 then some 9907531182130989 else none) else (if j = 328 then some 10609915369773869 else
    none)) else (if j < 330 then (if j = 329 then some 10011987202693421 else none) else (if j < 331 then (if j
    = 330 then some 10083453576829741 else none) else (if j = 331 then some 10611219563436845 else none)))) else
    (if j < 335 then (if j < 333 then (if j = 332 then some 10610396406111021 else none) else (if j < 334 then
    (if j = 333 then some 10610533845064493 else none) else (if j = 334 then some 10610670343445293 else none)))
    else (if j < 336 then (if j = 335 then some 10294561019157293 else none) else (if j < 337 then (if j = 336
    then some 10364518118087469 else none) else (if j = 337 then some 10470277124610861 else none))))))))))
  | 12 => (if j < 150 then (if j < 75 then (if j < 37 then (if j < 18 then (if j < 9 then (if j < 4 then (if j <
    2 then (if j < 1 then (if j = 0 then some 9095332252222555 else none) else (if j = 1 then some
    9095332319724124 else none)) else (if j < 3 then (if j = 2 then some 9095297691551837 else none) else (if j
    = 3 then some 17764320807518 else none))) else (if j < 6 then (if j < 5 then (if j = 4 then some
    9095332319855761 else none) else (if j = 5 then some 9077671347225746 else none)) else (if j < 7 then (if j
    = 6 then some 9095297959988371 else none) else (if j < 8 then (if j = 7 then some 88133064987284 else none)
    else (if j = 8 then some 9095298094335183 else none))))) else (if j < 13 then (if j < 11 then (if j < 10
    then (if j = 9 then some 9077808787490000 else none) else (if j = 10 then some 9095332319855825 else none))
    else (if j < 12 then (if j = 11 then some 158467852207314 else none) else (if j = 12 then some
    9077946226705619 else none))) else (if j < 15 then (if j < 14 then (if j = 13 then some 9095298631206100
    else none) else (if j = 14 then some 228837133255893 else none)) else (if j < 16 then (if j = 15 then some
    9095332319855830 else none) else (if j < 17 then (if j = 16 then some 9078221170148567 else none) else (if j
    = 17 then some 299239297647832 else none)))))) else (if j < 27 then (if j < 22 then (if j < 20 then (if j <
    19 then (if j = 18 then some 9095332319730228 else none) else (if j = 19 then some 9095332319732789 else
    none)) else (if j < 21 then (if j = 20 then some 9095332255106143 else none) else (if j = 21 then some
    9095299033859168 else none))) else (if j < 24 then (if j < 23 then (if j = 22 then some 369607977337953 else
    none) else (if j = 23 then some 9095332319734530 else none)) else (if j < 25 then (if j = 24 then some
    404759396232290 else none) else (if j < 26 then (if j = 25 then some 9095332319735554 else none) else (if j
    = 26 then some 9095332256416917 else none))))) else (if j < 32 then (if j < 29 then (if j < 28 then (if j =
    27 then some 9095299436512406 else none) else (if j = 28 then some 9078496048055447 else none)) else (if j <
    30 then (if j = 29 then some 475161158091928 else none) else (if j < 31 then (if j = 30 then some
    9095299570730137 else none) else (if j = 31 then some 9078633423832218 else none)))) else (if j < 34 then
    (if j < 33 then (if j = 32 then some 9095299973263515 else none) else (if j = 33 then some 9078702206366876
    else none)) else (if j < 35 then (if j = 34 then some 9095332257727746 else none) else (if j < 36 then (if j
    = 35 then some 9095332258776322 else none) else (if j = 36 then some 9095332259300610 else none))))))) else
    (if j < 56 then (if j < 46 then (if j < 41 then (if j < 39 then (if j < 38 then (if j = 37 then some
    9095300241818882 else none) else (if j = 38 then some 9095332319855833 else none)) else (if j < 40 then (if
    j = 39 then some 651082956670170 else none) else (if j = 40 then some 9078977024099586 else none))) else (if
    j < 43 then (if j < 42 then (if j = 41 then some 686267330594050 else none) else (if j = 42 then some
    9095332319855874 else none)) else (if j < 44 then (if j = 43 then some 9079045803869442 else none) else (if
    j < 45 then (if j = 44 then some 756604593636610 else none) else (if j = 45 then some 9095332319855874 else
    none))))) else (if j < 51 then (if j < 48 then (if j < 47 then (if j = 46 then some 9079183183054082 else
    none) else (if j = 47 then some 9095301449778434 else none)) else (if j < 49 then (if j = 48 then some
    9079251962299611 else none) else (if j < 50 then (if j = 49 then some 9095301718213890 else none) else (if j
    = 50 then some 9079458120729858 else none)))) else (if j < 53 then (if j < 52 then (if j = 51 then some
    897342887298306 else none) else (if j = 52 then some 932557995246812 else none)) else (if j < 54 then (if j
    = 53 then some 987189979251970 else none) else (if j < 55 then (if j = 54 then some 9095332319855715 else
    none) else (if j = 55 then some 9079732998636644 else none)))))) else (if j < 65 then (if j < 60 then (if j
    < 58 then (if j < 57 then (if j = 56 then some 9095332261397605 else none) else (if j = 57 then some
    1108479855690854 else none)) else (if j < 59 then (if j = 58 then some 9095332319855719 else none) else (if
    j = 59 then some 9095302120866920 else none))) else (if j < 62 then (if j < 61 then (if j = 60 then some
    9079939156953705 else none) else (if j = 61 then some 9095332261659754 else none)) else (if j < 63 then (if
    j = 62 then some 1143664227667051 else none) else (if j < 64 then (if j = 63 then some 9095332319747180 else
    none) else (if j = 64 then some 9095302523412077 else none))))) else (if j < 70 then (if j < 67 then (if j <
    66 then (if j = 65 then some 9095332319748206 else none) else (if j = 66 then some 9095332262446237 else
    none)) else (if j < 68 then (if j = 67 then some 9095302657737891 else none) else (if j < 69 then (if j = 68
    then some 1304467746194598 else none) else (if j = 69 then some 1389925572830375 else none)))) else (if j <
    72 then (if j < 71 then (if j = 70 then some 9095332264281309 else none) else (if j = 71 then some
    9095332265067742 else none)) else (if j < 73 then (if j = 72 then some 9080420193404127 else none) else (if
    j < 74 then (if j = 73 then some 1460294585550048 else none) else (if j = 74 then some 9080488858617057 else
    none)))))))) else (if j < 112 then (if j < 93 then (if j < 84 then (if j < 79 then (if j < 77 then (if j <
    76 then (if j = 75 then some 9095303731479778 else none) else (if j = 76 then some 9080626351834339 else
    none)) else (if j < 78 then (if j = 77 then some 9095332264805604 else none) else (if j = 78 then some
    1530692320756965 else none))) else (if j < 81 then (if j < 80 then (if j = 79 then some 9080763790787814
    else none) else (if j = 80 then some 1636245437023463 else none)) else (if j < 82 then (if j = 81 then some
    9095304134132968 else none) else (if j < 83 then (if j = 82 then some 9095304536786153 else none) else (if j
    = 83 then some 9095332319757058 else none))))) else (if j < 88 then (if j < 86 then (if j < 85 then (if j =
    84 then some 9095332266013954 else none) else (if j = 85 then some 9095304670905602 else none)) else (if j <
    87 then (if j = 86 then some 9081176107550466 else none) else (if j = 87 then some 1847351669459202 else
    none))) else (if j < 90 then (if j < 89 then (if j = 88 then some 9095332319764738 else none) else (if j =
    89 then some 1882536041554690 else none)) else (if j < 91 then (if j = 90 then some 9095332266902786 else
    none) else (if j < 92 then (if j = 91 then some 9095305073657090 else none) else (if j = 92 then some
    9095332319759106 else none)))))) else (if j < 102 then (if j < 97 then (if j < 95 then (if j < 94 then (if j
    = 93 then some 9081313546601730 else none) else (if j = 94 then some 1952904733132034 else none)) else (if j
    < 96 then (if j = 95 then some 1988062180059394 else none) else (if j = 96 then some 9095332319767298 else
    none))) else (if j < 99 then (if j < 98 then (if j = 97 then some 9095305424143472 else none) else (if j =
    98 then some 2058457850971249 else none)) else (if j < 100 then (if j = 99 then some 9095332267951362 else
    none) else (if j < 101 then (if j = 100 then some 9095332268999938 else none) else (if j = 101 then some
    9081630703092852 else none))))) else (if j < 107 then (if j < 104 then (if j < 103 then (if j = 102 then
    some 2093615967503477 else none) else (if j = 103 then some 2128826646173442 else none)) else (if j < 105
    then (if j = 104 then some 2164011018355830 else none) else (if j < 106 then (if j = 105 then some
    9095306281528578 else none) else (if j = 106 then some 9095306367337641 else none)))) else (if j < 109 then
    (if j < 108 then (if j = 107 then some 9082069413397674 else none) else (if j = 108 then some
    2304748459525291 else none)) else (if j < 110 then (if j = 109 then some 9095306684269740 else none) else
    (if j < 111 then (if j = 110 then some 9082138180322477 else none) else (if j = 111 then some
    2339907377431726 else none))))))) else (if j < 131 then (if j < 121 then (if j < 116 then (if j < 114 then
    (if j < 113 then (if j = 112 then some 9082275619275951 else none) else (if j = 113 then some
    2375117250888880 else none)) else (if j < 115 then (if j = 114 then some 9095307221140657 else none) else
    (if j = 115 then some 9082413009994930 else none))) else (if j < 118 then (if j < 117 then (if j = 116 then
    some 2445485947094195 else none) else (if j = 117 then some 2503072869647540 else none)) else (if j < 119
    then (if j = 118 then some 9082594520597685 else none) else (if j < 120 then (if j = 119 then some
    2586199055795382 else none) else (if j = 120 then some 2608832191268023 else none))))) else (if j < 126 then
    (if j < 123 then (if j < 122 then (if j = 121 then some 9082962813956280 else none) else (if j = 122 then
    some 2726936946717369 else none)) else (if j < 124 then (if j = 123 then some 9095332275029250 else none)
    else (if j < 125 then (if j = 124 then some 9095308697535746 else none) else (if j = 125 then some
    9095332319855852 else none)))) else (if j < 128 then (if j < 127 then (if j = 126 then some 2832514042430701
    else none) else (if j = 127 then some 9095332274767086 else none)) else (if j < 129 then (if j = 128 then
    some 2890856879752450 else none) else (if j < 130 then (if j = 129 then some 9095309100188930 else none)
    else (if j = 130 then some 9083512569857282 else none)))))) else (if j < 140 then (if j < 135 then (if j <
    133 then (if j < 132 then (if j = 131 then some 3078782144087298 else none) else (if j = 132 then some
    3102375473186034 else none)) else (if j < 134 then (if j = 133 then some 9095332276602114 else none) else
    (if j = 134 then some 9095332319780610 else none))) else (if j < 137 then (if j < 136 then (if j = 135 then
    some 9095309905495298 else none) else (if j = 136 then some 9083924886647554 else none)) else (if j < 138
    then (if j = 137 then some 9095332319789826 else none) else (if j < 139 then (if j = 138 then some
    3289888913425666 else none) else (if j = 139 then some 9084062325606146 else none))))) else (if j < 145 then
    (if j < 142 then (if j < 141 then (if j = 140 then some 9095310399824130 else none) else (if j = 141 then
    some 3360279627358978 else none)) else (if j < 143 then (if j = 142 then some 9084199764555010 else none)
    else (if j < 144 then (if j = 143 then some 3395442432341762 else none) else (if j = 144 then some
    9095332280534274 else none)))) else (if j < 147 then (if j < 146 then (if j = 145 then some 9084405923054850
    else none) else (if j = 146 then some 9095332280796418 else none)) else (if j < 148 then (if j = 147 then
    some 3501017157731586 else none) else (if j < 149 then (if j = 148 then some 9095332279223554 else none)
    else (if j = 149 then some 9095311207302402 else none))))))))) else (if j < 225 then (if j < 187 then (if j
    < 168 then (if j < 159 then (if j < 154 then (if j < 152 then (if j < 151 then (if j = 150 then some
    9084612081411330 else none) else (if j = 151 then some 9095332281058562 else none)) else (if j < 153 then
    (if j = 152 then some 3536201529747202 else none) else (if j = 153 then some 9095311784474882 else none)))
    else (if j < 156 then (if j < 155 then (if j = 154 then some 9095311516108034 else none) else (if j = 155
    then some 9095311918761218 else none)) else (if j < 157 then (if j = 156 then some 9084749520438530 else
    none) else (if j < 158 then (if j = 157 then some 3641754646086914 else none) else (if j = 158 then some
    3701746749209346 else none))))) else (if j < 163 then (if j < 161 then (if j < 160 then (if j = 159 then
    some 9085024398284034 else none) else (if j = 160 then some 3817676506470146 else none)) else (if j < 162
    then (if j = 161 then some 9095312455571714 else none) else (if j = 162 then some 9085230520337666 else
    none))) else (if j < 165 then (if j < 164 then (if j = 163 then some 9085299239027970 else none) else (if j
    = 164 then some 3958394496353538 else none)) else (if j < 166 then (if j = 165 then some 9095332319855874
    else none) else (if j < 167 then (if j = 166 then some 9095312992503042 else none) else (if j = 167 then
    some 4018955817714946 else none)))))) else (if j < 177 then (if j < 172 then (if j < 170 then (if j < 169
    then (if j = 168 then some 9085642873568514 else none) else (if j = 169 then some 4099132692692738 else
    none)) else (if j < 171 then (if j = 170 then some 4204686077402370 else none) else (if j = 171 then some
    9095313896899770 else none))) else (if j < 174 then (if j < 173 then (if j = 172 then some 4275073309607099
    else none) else (if j = 173 then some 9086055155893438 else none)) else (if j < 175 then (if j = 174 then
    some 4310257681433791 else none) else (if j < 176 then (if j = 175 then some 9086123909973184 else none)
    else (if j = 176 then some 4380608608994497 else none))))) else (if j < 182 then (if j < 179 then (if j <
    178 then (if j = 177 then some 4441992952677574 else none) else (if j = 178 then some 9095315241174259 else
    none)) else (if j < 180 then (if j = 179 then some 9086467475899636 else none) else (if j < 181 then (if j =
    180 then some 4556548289201397 else none) else (if j = 181 then some 9086536196162806 else none)))) else (if
    j < 184 then (if j < 183 then (if j = 182 then some 4626917034689783 else none) else (if j = 183 then some
    9086657157006584 else none)) else (if j < 185 then (if j = 184 then some 4662085196317945 else none) else
    (if j < 186 then (if j = 185 then some 9086811104740602 else none) else (if j = 186 then some
    4697269434189051 else none))))))) else (if j < 206 then (if j < 196 then (if j < 191 then (if j < 189 then
    (if j < 188 then (if j = 187 then some 4759270746621180 else none) else (if j = 188 then some
    9087154702124285 else none)) else (if j < 190 then (if j = 189 then some 4873207669196030 else none) else
    (if j = 190 then some 4978745350423807 else none))) else (if j < 193 then (if j < 192 then (if j = 191 then
    some 9095332290706178 else none) else (if j = 192 then some 9095317153207042 else none)) else (if j < 194
    then (if j = 193 then some 9087567018939650 else none) else (if j < 195 then (if j = 194 then some
    5119498273773314 else none) else (if j = 195 then some 9095317287433474 else none))))) else (if j < 201 then
    (if j < 198 then (if j < 197 then (if j = 196 then some 5154682617034498 else none) else (if j = 197 then
    some 5189852254015234 else none)) else (if j < 199 then (if j = 198 then some 9095332319826178 else none)
    else (if j < 200 then (if j = 199 then some 9095332292855042 else none) else (if j = 200 then some
    9095317662547202 else none)))) else (if j < 203 then (if j < 202 then (if j = 201 then some 9087841870102274
    else none) else (if j = 202 then some 9095317958514946 else none)) else (if j < 204 then (if j = 203 then
    some 9087910616324866 else none) else (if j < 205 then (if j = 204 then some 5295405907139842 else none)
    else (if j = 205 then some 9088048055279362 else none)))))) else (if j < 215 then (if j < 210 then (if j <
    208 then (if j < 207 then (if j = 206 then some 5330604506308866 else none) else (if j = 207 then some
    9095318361176322 else none)) else (if j < 209 then (if j = 208 then some 9088116774763266 else none) else
    (if j = 209 then some 9088254213723394 else none))) else (if j < 212 then (if j < 211 then (if j = 210 then
    some 5506526366766850 else none) else (if j = 211 then some 9095318738961666 else none)) else (if j < 213
    then (if j = 212 then some 5541710715028738 else none) else (if j < 214 then (if j = 213 then some
    9095319006610690 else none) else (if j = 214 then some 9088460347540738 else none))))) else (if j < 220 then
    (if j < 217 then (if j < 216 then (if j = 215 then some 5612079459468546 else none) else (if j = 216 then
    some 9088584792016130 else none)) else (if j < 218 then (if j = 217 then some 5647250970248450 else none)
    else (if j < 219 then (if j = 218 then some 5682448202859778 else none) else (if j = 219 then some
    9088803969532162 else none)))) else (if j < 222 then (if j < 221 then (if j = 220 then some 5752804623352578
    else none) else (if j = 221 then some 5787988861224194 else none)) else (if j < 223 then (if j = 222 then
    some 9095320487462146 else none) else (if j < 224 then (if j = 223 then some 9089216266241282 else none)
    else (if j = 224 then some 5963911507084546 else none)))))))) else (if j < 263 then (if j < 244 then (if j <
    234 then (if j < 229 then (if j < 227 then (if j < 226 then (if j = 225 then some 9089353705981186 else
    none) else (if j = 226 then some 5999107556902146 else none)) else (if j < 228 then (if j = 227 then some
    9095321179784450 else none) else (if j = 228 then some 9089411036349698 else none))) else (if j < 231 then
    (if j < 230 then (if j = 229 then some 6069465314362626 else none) else (if j = 230 then some
    9089559883810050 else none)) else (if j < 232 then (if j = 231 then some 6104660692305154 else none) else
    (if j < 233 then (if j = 232 then some 6169394439390466 else none) else (if j = 233 then some
    9089755304822018 else none))))) else (if j < 239 then (if j < 236 then (if j < 235 then (if j = 234 then
    some 6245387711677698 else none) else (if j = 235 then some 6275153694426370 else none)) else (if j < 237
    then (if j = 236 then some 9090109639592194 else none) else (if j < 238 then (if j = 237 then some
    6386125602654978 else none) else (if j = 238 then some 6486672263453954 else none)))) else (if j < 241 then
    (if j < 240 then (if j = 239 then some 9090384500229378 else none) else (if j = 240 then some
    6562047982961922 else none)) else (if j < 242 then (if j = 241 then some 9095332303340802 else none) else
    (if j < 243 then (if j = 242 then some 9095323193050370 else none) else (if j = 243 then some
    9090521956484354 else none)))))) else (if j < 253 then (if j < 248 then (if j < 246 then (if j < 245 then
    (if j = 244 then some 6667610628949250 else none) else (if j = 245 then some 6698190797145346 else none))
    else (if j < 247 then (if j = 246 then some 9090865553868034 else none) else (if j = 247 then some
    6773163761992962 else none))) else (if j < 250 then (if j < 249 then (if j = 248 then some 6878708825195778
    else none) else (if j = 249 then some 6909709362267394 else none)) else (if j < 251 then (if j = 250 then
    some 9095324520285442 else none) else (if j < 252 then (if j = 251 then some 7054638724809986 else none)
    else (if j = 252 then some 7089815863035138 else none))))) else (if j < 258 then (if j < 255 then (if j <
    254 then (if j = 253 then some 7125007482881281 else none) else (if j = 254 then some 9095332306991874 else
    none)) else (if j < 256 then (if j = 255 then some 9095332307778818 else none) else (if j < 257 then (if j =
    256 then some 9095325608957186 else none) else (if j = 257 then some 9091827626530562 else none)))) else (if
    j < 260 then (if j < 259 then (if j = 258 then some 9095332308321538 else none) else (if j = 259 then some
    9095326011614978 else none)) else (if j < 261 then (if j = 260 then some 9091965065488642 else none) else
    (if j < 262 then (if j = 261 then some 7371298087496450 else none) else (if j = 262 then some
    9092033784966402 else none))))))) else (if j < 282 then (if j < 272 then (if j < 267 then (if j < 265 then
    (if j < 264 then (if j = 263 then some 7441666820665090 else none) else (if j = 264 then some
    9095326414275842 else none)) else (if j < 266 then (if j = 265 then some 9095326548493570 else none) else
    (if j = 266 then some 9092239943402754 else none))) else (if j < 269 then (if j < 268 then (if j = 267 then
    some 9095332319854850 else none) else (if j = 268 then some 7547219947947266 else none)) else (if j < 270
    then (if j = 269 then some 9095332319844610 else none) else (if j < 271 then (if j = 270 then some
    7652773064203010 else none) else (if j = 271 then some 9095332319845634 else none))))) else (if j < 277 then
    (if j < 274 then (if j < 273 then (if j = 272 then some 7723141808390914 else none) else (if j = 273 then
    some 9095327479629058 else none)) else (if j < 275 then (if j = 274 then some 9092789691876610 else none)
    else (if j < 276 then (if j = 275 then some 7793510545491202 else none) else (if j = 276 then some
    9095332313302274 else none)))) else (if j < 279 then (if j < 278 then (if j = 277 then some 9095327890670850
    else none) else (if j = 278 then some 9092995857646850 else none)) else (if j < 280 then (if j = 279 then
    some 9095332313040130 else none) else (if j < 281 then (if j = 280 then some 7863879296746754 else none)
    else (if j = 281 then some 9093129135841026 else none)))))) else (if j < 291 then (if j < 286 then (if j <
    284 then (if j < 283 then (if j = 282 then some 9095328293324034 else none) else (if j = 283 then some
    8002623920267522 else none)) else (if j < 285 then (if j = 284 then some 9093476893981442 else none) else
    (if j = 285 then some 8110169901366530 else none))) else (if j < 288 then (if j < 287 then (if j = 286 then
    some 9093679960425730 else none) else (if j = 287 then some 8286091757356290 else none)) else (if j < 289
    then (if j = 288 then some 8321276133901570 else none) else (if j < 290 then (if j = 289 then some
    9095329635501314 else none) else (if j = 290 then some 9093957930321154 else none))))) else (if j < 296 then
    (if j < 293 then (if j < 292 then (if j = 291 then some 8426826834248962 else none) else (if j = 292 then
    some 9094299914470658 else none)) else (if j < 294 then (if j = 293 then some 8567565259769090 else none)
    else (if j < 295 then (if j = 294 then some 9094438965347586 else none) else (if j = 295 then some
    8602751109563650 else none)))) else (if j < 298 then (if j < 297 then (if j = 296 then some 8673119854003458
    else none) else (if j = 297 then some 9094712770823426 else none)) else (if j < 299 then (if j = 298 then
    some 8743487793661186 else none) else (if j < 300 then (if j = 299 then some 8813376306808066 else none)
    else (if j = 300 then some 8919135581504770 else none))))))))))
  | 13 => (if j < 129 then (if j < 64 then (if j < 32 then (if j < 16 then (if j < 8 then (if j < 4 then (if j <
    2 then (if j < 1 then (if j = 0 then some 7931975860224573 else none) else (if j = 1 then some
    7931975801356909 else none)) else (if j < 3 then (if j = 2 then some 7916513977960046 else none) else (if j
    = 3 then some 7931975801881257 else none))) else (if j < 6 then (if j < 5 then (if j = 4 then some
    7931945795568298 else none) else (if j = 5 then some 50676454507179 else none)) else (if j < 7 then (if j =
    6 then some 7931946064003756 else none) else (if j = 7 then some 7916651417027245 else none)))) else (if j <
    12 then (if j < 10 then (if j < 9 then (if j = 8 then some 7916788855980718 else none) else (if j = 9 then
    some 121045256618671 else none)) else (if j < 11 then (if j = 10 then some 7931975802667582 else none) else
    (if j = 11 then some 7931946332329023 else none))) else (if j < 14 then (if j < 13 then (if j = 12 then some
    191414000686656 else none) else (if j = 13 then some 7931975860339311 else none)) else (if j < 15 then (if j
    = 14 then some 7916926237786736 else none) else (if j = 15 then some 226598315999857 else none))))) else (if
    j < 24 then (if j < 20 then (if j < 18 then (if j < 17 then (if j = 16 then some 7931946600765554 else none)
    else (if j = 17 then some 7917063733780083 else none)) else (if j < 19 then (if j = 18 then some
    7931975803978416 else none) else (if j = 19 then some 7917132397789921 else none))) else (if j < 22 then (if
    j < 21 then (if j = 20 then some 332151433839329 else none) else (if j = 21 then some 7931975860339425 else
    none)) else (if j < 23 then (if j = 22 then some 367307138646705 else none) else (if j = 23 then some
    7931975805551329 else none)))) else (if j < 28 then (if j < 26 then (if j < 25 then (if j = 24 then some
    7931947674616498 else none) else (if j = 25 then some 7931947406181089 else none)) else (if j < 27 then (if
    j = 26 then some 7917338611794611 else none) else (if j = 27 then some 7931947808834273 else none))) else
    (if j < 30 then (if j < 29 then (if j = 28 then some 7917476050748129 else none) else (if j = 29 then some
    472888977507041 else none)) else (if j < 31 then (if j = 30 then some 7917613489701601 else none) else (if j
    = 31 then some 7931975860339265 else none)))))) else (if j < 48 then (if j < 40 then (if j < 36 then (if j <
    34 then (if j < 33 then (if j = 32 then some 7917682209072706 else none) else (if j = 33 then some
    7931975806075459 else none)) else (if j < 35 then (if j = 34 then some 613626465757252 else none) else (if j
    = 35 then some 7931948077167685 else none))) else (if j < 38 then (if j < 37 then (if j = 36 then some
    7931975860237894 else none) else (if j = 37 then some 7917888314131065 else none)) else (if j < 39 then (if
    j = 38 then some 683995156824698 else none) else (if j = 39 then some 7931948479821947 else none)))) else
    (if j < 44 then (if j < 42 then (if j < 41 then (if j = 40 then some 740413900340862 else none) else (if j =
    41 then some 7931948748358324 else none)) else (if j < 43 then (if j = 42 then some 824732647015093 else
    none) else (if j = 43 then some 7918163245515446 else none))) else (if j < 46 then (if j < 45 then (if j =
    44 then some 859890226938551 else none) else (if j = 45 then some 7918231913874104 else none)) else (if j <
    47 then (if j = 46 then some 7931975860339385 else none) else (if j = 47 then some 7931949285229242 else
    none))))) else (if j < 56 then (if j < 52 then (if j < 50 then (if j < 49 then (if j = 48 then some
    7931975860339387 else none) else (if j = 49 then some 7931949687882428 else none)) else (if j < 51 then (if
    j = 50 then some 1000628520600253 else none) else (if j = 51 then some 7918506842899134 else none))) else
    (if j < 54 then (if j < 53 then (if j = 52 then some 7931975860243681 else none) else (if j = 53 then some
    7931975860249313 else none)) else (if j < 55 then (if j = 54 then some 7931949956317921 else none) else (if
    j = 55 then some 7918712950997729 else none)))) else (if j < 60 then (if j < 58 then (if j < 57 then (if j =
    56 then some 7931950090447073 else none) else (if j = 57 then some 1176576419195617 else none)) else (if j <
    59 then (if j = 58 then some 7931975810794055 else none) else (if j = 59 then some 7931950358970954 else
    none))) else (if j < 62 then (if j < 61 then (if j = 60 then some 7931975860245217 else none) else (if j =
    61 then some 7918850440282699 else none)) else (if j < 63 then (if j = 62 then some 1246945114178124 else
    none) else (if j = 63 then some 1282104302529614 else none))))))) else (if j < 96 then (if j < 80 then (if j
    < 72 then (if j < 68 then (if j < 66 then (if j < 65 then (if j = 64 then some 7931975860252385 else none)
    else (if j = 65 then some 7931975813153407 else none)) else (if j < 67 then (if j = 66 then some
    7931950761624192 else none) else (if j = 67 then some 7919125318189697 else none))) else (if j < 70 then (if
    j < 69 then (if j = 68 then some 1352498279727746 else none) else (if j = 69 then some 7931975812104835 else
    none)) else (if j < 71 then (if j = 70 then some 7931950982087300 else none) else (if j = 71 then some
    7919262710219397 else none)))) else (if j < 76 then (if j < 74 then (if j < 73 then (if j = 72 then some
    1387682605154950 else none) else (if j = 73 then some 7931951432712839 else none)) else (if j < 75 then (if
    j = 74 then some 7919400196096648 else none) else (if j = 75 then some 1458051395994249 else none))) else
    (if j < 78 then (if j < 77 then (if j = 76 then some 1515981868483210 else none) else (if j = 77 then some
    7919582329467019 else none)) else (if j < 79 then (if j = 78 then some 1598765127725708 else none) else (if
    j = 79 then some 1621741189494925 else none))))) else (if j < 88 then (if j < 84 then (if j < 82 then (if j
    < 81 then (if j = 80 then some 7931975814988481 else none) else (if j = 81 then some 1739526327878338 else
    none)) else (if j < 83 then (if j = 82 then some 7920018627609313 else none) else (if j = 83 then some
    1774710701277921 else none))) else (if j < 86 then (if j < 85 then (if j = 84 then some 1845056403522244
    else none) else (if j = 85 then some 7931975815774945 else none)) else (if j < 87 then (if j = 86 then some
    7931953043325665 else none) else (if j = 87 then some 7931953445978849 else none)))) else (if j < 92 then
    (if j < 90 then (if j < 89 then (if j = 88 then some 7920430988247753 else none) else (if j = 89 then some
    1985794831401674 else none)) else (if j < 91 then (if j = 90 then some 2044778288366305 else none) else (if
    j = 91 then some 7931975817347809 else none))) else (if j < 94 then (if j < 93 then (if j = 92 then some
    7931975860265697 else none) else (if j = 93 then some 7931953848563425 else none)) else (if j < 95 then (if
    j = 94 then some 2161738837702881 else none) else (if j = 95 then some 7931975817793249 else none)))))) else
    (if j < 112 then (if j < 104 then (if j < 100 then (if j < 98 then (if j < 97 then (if j = 96 then some
    7931953982776545 else none) else (if j = 97 then some 2196923167581921 else none)) else (if j < 99 then (if
    j = 98 then some 2232085972827873 else none) else (if j = 99 then some 7931975860339425 else none))) else
    (if j < 102 then (if j < 101 then (if j = 100 then some 7920980743983329 else none) else (if j = 101 then
    some 7931975819444961 else none)) else (if j < 103 then (if j = 102 then some 2302476326048481 else none)
    else (if j = 103 then some 7931975860339425 else none)))) else (if j < 108 then (if j < 106 then (if j < 105
    then (if j = 104 then some 7931954653938401 else none) else (if j = 105 then some 7921186902419681 else
    none)) else (if j < 107 then (if j = 106 then some 7931975819707105 else none) else (if j = 107 then some
    2337660698143457 else none))) else (if j < 110 then (if j < 109 then (if j = 108 then some 7931975860274401
    else none) else (if j = 109 then some 7931955056527073 else none)) else (if j < 111 then (if j = 110 then
    some 7931975860275425 else none) else (if j = 111 then some 7931975821542113 else none))))) else (if j < 120
    then (if j < 116 then (if j < 114 then (if j < 113 then (if j = 112 then some 7931955151225569 else none)
    else (if j = 113 then some 2513582520124129 else none)) else (if j < 115 then (if j = 114 then some
    7921530461602529 else none) else (if j = 115 then some 2548766892737249 else none))) else (if j < 118 then
    (if j < 117 then (if j = 116 then some 7921579086621921 else none) else (if j = 117 then some
    2619115676413665 else none)) else (if j < 119 then (if j = 118 then some 2654320046944481 else none) else
    (if j = 119 then some 7921785781930721 else none)))) else (if j < 124 then (if j < 122 then (if j < 121 then
    (if j = 120 then some 2785093211181793 else none) else (if j = 121 then some 7922080220037774 else none))
    else (if j < 123 then (if j = 122 then some 7922148938728080 else none) else (if j = 123 then some
    2900591556543121 else none))) else (if j < 126 then (if j < 125 then (if j = 124 then some 7931956935639699
    else none) else (if j = 125 then some 2961358633681558 else none)) else (if j < 127 then (if j = 126 then
    some 7922492572549785 else none) else (if j < 128 then (if j = 127 then some 3041329752162970 else none)
    else (if j = 128 then some 3146883136804508 else none))))))))) else (if j < 193 then (if j < 161 then (if j
    < 145 then (if j < 137 then (if j < 133 then (if j < 131 then (if j < 130 then (if j = 129 then some
    7931975827047115 else none) else (if j = 130 then some 3217252117234380 else none)) else (if j < 132 then
    (if j = 131 then some 7922836138738381 else none) else (if j = 132 then some 7931958546252494 else none)))
    else (if j < 135 then (if j < 134 then (if j = 133 then some 7922887306887887 else none) else (if j = 134
    then some 3287621564744400 else none)) else (if j < 136 then (if j = 135 then some 7923042296382161 else
    none) else (if j = 136 then some 3322823084982994 else none)))) else (if j < 141 then (if j < 139 then (if j
    < 138 then (if j = 137 then some 3384395737187027 else none) else (if j = 138 then some 7923248486793940
    else none)) else (if j < 140 then (if j = 139 then some 3463560605057749 else none) else (if j = 140 then
    some 7931959083123414 else none))) else (if j < 143 then (if j < 142 then (if j = 141 then some
    7923506990138071 else none) else (if j = 142 then some 3569097615196888 else none)) else (if j < 144 then
    (if j = 143 then some 3631167408816857 else none) else (if j = 144 then some 3745019878294234 else none)))))
    else (if j < 153 then (if j < 149 then (if j < 147 then (if j < 146 then (if j = 145 then some
    7931975860289249 else none) else (if j = 146 then some 7924004370848993 else none)) else (if j < 148 then
    (if j = 147 then some 7931960425265889 else none) else (if j = 148 then some 3885773070089441 else none)))
    else (if j < 151 then (if j < 150 then (if j = 149 then some 7931975831185633 else none) else (if j = 150
    then some 7931960559468769 else none)) else (if j < 152 then (if j = 151 then some 7924141839942369 else
    none) else (if j = 152 then some 3920957442163937 else none)))) else (if j < 157 then (if j < 155 then (if j
    < 154 then (if j = 153 then some 7931960693694177 else none) else (if j = 154 then some 7924279250068705
    else none)) else (if j < 156 then (if j = 155 then some 7931961096355553 else none) else (if j = 156 then
    some 7924347998388449 else none))) else (if j < 159 then (if j < 158 then (if j = 157 then some
    7931975833600737 else none) else (if j = 158 then some 7931961202819809 else none)) else (if j < 160 then
    (if j = 159 then some 7924485410898657 else none) else (if j = 160 then some 7931961499042529 else
    none)))))) else (if j < 177 then (if j < 169 then (if j < 165 then (if j < 163 then (if j < 162 then (if j =
    161 then some 7924554129326817 else none) else (if j = 162 then some 4167248020620001 else none)) else (if j
    < 164 then (if j = 163 then some 7931961901655777 else none) else (if j = 164 then some 7924677502904545
    else none))) else (if j < 167 then (if j < 166 then (if j = 165 then some 4237616790973153 else none) else
    (if j = 166 then some 4265723031006433 else none)) else (if j < 168 then (if j = 167 then some
    4343156619691745 else none) else (if j = 168 then some 4378340857563361 else none)))) else (if j < 173 then
    (if j < 171 then (if j < 170 then (if j = 169 then some 7931962683409121 else none) else (if j = 170 then
    some 7925241329074913 else none)) else (if j < 172 then (if j = 171 then some 4483907373351649 else none)
    else (if j = 172 then some 7931962975437537 else none))) else (if j < 175 then (if j < 174 then (if j = 173
    then some 7925310071096033 else none) else (if j = 174 then some 4519079017038561 else none)) else (if j <
    176 then (if j = 175 then some 7925447510049505 else none) else (if j = 176 then some 4554276139811553 else
    none))))) else (if j < 185 then (if j < 181 then (if j < 179 then (if j < 178 then (if j = 177 then some
    7931963512308449 else none) else (if j = 178 then some 7925584925672161 else none)) else (if j < 180 then
    (if j = 179 then some 4624644860920545 else none) else (if j = 180 then some 4688760133763809 else none)))
    else (if j < 183 then (if j < 182 then (if j = 181 then some 7925779162017505 else none) else (if j = 182
    then some 4765370695364833 else none)) else (if j < 184 then (if j = 183 then some 4794519430444769 else
    none) else (if j = 184 then some 7926134704786657 else none)))) else (if j < 189 then (if j < 187 then (if j
    < 186 then (if j = 185 then some 4906108586381025 else none) else (if j = 186 then some 7931964699820769
    else none)) else (if j < 188 then (if j = 187 then some 5011672958878433 else none) else (if j = 188 then
    some 7931965257138913 else none))) else (if j < 191 then (if j < 190 then (if j = 189 then some
    7926340843061985 else none) else (if j = 190 then some 7926478283326177 else none)) else (if j < 192 then
    (if j = 191 then some 5082041702531809 else none) else (if j = 192 then some 7926615741154017 else
    none))))))) else (if j < 225 then (if j < 209 then (if j < 201 then (if j < 197 then (if j < 195 then (if j
    < 194 then (if j = 193 then some 5187584771080929 else none) else (if j = 194 then some 5222769008952033
    else none)) else (if j < 196 then (if j = 195 then some 7931966196663009 else none) else (if j = 196 then
    some 7926959338537697 else none))) else (if j < 199 then (if j < 198 then (if j = 197 then some
    5328322930524897 else none) else (if j = 198 then some 5393821987095265 else none)) else (if j < 200 then
    (if j = 199 then some 5539429549458145 else none) else (if j = 200 then some 7931975844610785 else none))))
    else (if j < 205 then (if j < 203 then (if j < 202 then (if j = 201 then some 7931967270404833 else none)
    else (if j = 202 then some 7927440374874845 else none)) else (if j < 204 then (if j = 203 then some
    5644991658574558 else none) else (if j = 204 then some 5675846704677601 else none))) else (if j < 207 then
    (if j < 206 then (if j = 205 then some 5820905884599009 else none) else (if j = 206 then some
    5852112177447648 else none)) else (if j < 208 then (if j = 207 then some 7931968344129249 else none) else
    (if j = 208 then some 7928127555993825 else none))))) else (if j < 217 then (if j < 213 then (if j < 211
    then (if j < 210 then (if j = 209 then some 7931975860328161 else none) else (if j = 210 then some
    5996828147685601 else none)) else (if j < 212 then (if j = 211 then some 7928264995216097 else none) else
    (if j = 212 then some 7931968881014497 else none))) else (if j < 215 then (if j < 214 then (if j = 213 then
    some 6067197428744929 else none) else (if j = 214 then some 7931975860339425 else none)) else (if j < 216
    then (if j = 215 then some 7928539886502625 else none) else (if j = 216 then some 6137572883806433 else
    none)))) else (if j < 221 then (if j < 219 then (if j < 218 then (if j = 217 then some 7931975860323041 else
    none) else (if j = 218 then some 6207941615387873 else none)) else (if j < 220 then (if j = 219 then some
    7928746044930785 else none) else (if j = 220 then some 6313494744251617 else none))) else (if j < 223 then
    (if j < 222 then (if j = 221 then some 7931975849853665 else none) else (if j = 222 then some
    7931975850640097 else none)) else (if j < 224 then (if j = 223 then some 7928883483886305 else none) else
    (if j = 224 then some 6348673210761953 else none)))))) else (if j < 241 then (if j < 233 then (if j < 229
    then (if j < 227 then (if j < 226 then (if j = 225 then some 7928952194188001 else none) else (if j = 226
    then some 7931970357397217 else none)) else (if j < 228 then (if j = 227 then some 7929089642302177 else
    none) else (if j = 228 then some 7931975850377953 else none))) else (if j < 231 then (if j < 230 then (if j
    = 229 then some 6419047860505825 else none) else (if j = 230 then some 7929227081263329 else none)) else (if
    j < 232 then (if j = 231 then some 6524600976780001 else none) else (if j = 232 then some 7931970760060129
    else none)))) else (if j < 237 then (if j < 235 then (if j < 234 then (if j = 233 then some 7931971162717921
    else none) else (if j = 234 then some 7931971423290081 else none)) else (if j < 236 then (if j = 235 then
    some 7929639391314657 else none) else (if j = 236 then some 7931975860339425 else none))) else (if j < 239
    then (if j < 238 then (if j = 237 then some 6806075945894625 else none) else (if j = 238 then some
    7931975860339425 else none)) else (if j < 240 then (if j = 239 then some 7929910517940961 else none) else
    (if j = 240 then some 6944958009426657 else none))))) else (if j < 249 then (if j < 245 then (if j < 243
    then (if j < 242 then (if j = 241 then some 7017178830581985 else none) else (if j = 242 then some
    7085970382242017 else none)) else (if j < 244 then (if j = 243 then some 7931973171004129 else none) else
    (if j = 244 then some 7930464028443361 else none))) else (if j < 247 then (if j < 246 then (if j = 245 then
    some 7157919671239393 else none) else (if j = 246 then some 7930532748706529 else none)) else (if j < 248
    then (if j = 247 then some 7228288416727777 else none) else (if j = 248 then some 7930668042797793 else
    none)))) else (if j < 253 then (if j < 251 then (if j < 250 then (if j = 249 then some 7263470911603425 else
    none) else (if j = 250 then some 7930807629234913 else none)) else (if j < 252 then (if j = 251 then some
    7298655149474529 else none) else (if j = 252 then some 7367995112669921 else none))) else (if j < 255 then
    (if j < 254 then (if j = 253 then some 7931151226618593 else none) else (if j = 254 then some
    7474579023184609 else none)) else (if j < 256 then (if j = 255 then some 7580131065709281 else none) else
    (if j < 257 then (if j = 256 then some 7931975859815137 else none) else (if j = 257 then some
    7791238371984097 else none))))))))))
  | 14 => (if j < 112 then (if j < 56 then (if j < 28 then (if j < 14 then (if j < 7 then (if j < 3 then (if j <
    1 then (if j = 0 then some 7050645209088083 else none) else (if j < 2 then (if j = 1 then some
    7050645157023885 else none) else (if j = 2 then some 7050618634080398 else none))) else (if j < 5 then (if j
    < 4 then (if j = 3 then some 7036901313843343 else none) else (if j = 4 then some 48955163512976 else none))
    else (if j < 6 then (if j = 5 then some 7050645209090090 else none) else (if j = 6 then some
    7050645157548116 else none)))) else (if j < 10 then (if j < 8 then (if j = 7 then some 7037107472174165 else
    none) else (if j < 9 then (if j = 8 then some 119323907592278 else none) else (if j = 9 then some
    7050645158072520 else none))) else (if j < 12 then (if j < 11 then (if j = 10 then some 7050618902515857
    else none) else (if j = 11 then some 154508229709970 else none)) else (if j < 13 then (if j = 12 then some
    7050619170951315 else none) else (if j = 13 then some 7037244911227080 else none))))) else (if j < 21 then
    (if j < 17 then (if j < 15 then (if j = 14 then some 189666747846856 else none) else (if j < 16 then (if j =
    15 then some 7037451069657236 else none) else (if j = 16 then some 7050645209190600 else none))) else (if j
    < 19 then (if j < 18 then (if j = 17 then some 7050645209093163 else none) else (if j = 18 then some
    7050645209095212 else none)) else (if j < 20 then (if j = 19 then some 7037588459065433 else none) else (if
    j = 20 then some 365614463029338 else none)))) else (if j < 24 then (if j < 22 then (if j = 21 then some
    7037725947470429 else none) else (if j < 23 then (if j = 22 then some 400798884308062 else none) else (if j
    = 23 then some 7050645160693909 else none))) else (if j < 26 then (if j < 25 then (if j = 24 then some
    7050620110475414 else none) else (if j = 25 then some 471167580344471 else none)) else (if j < 27 then (if j
    = 26 then some 7050620244693144 else none) else (if j = 27 then some 7050645161742489 else none)))))) else
    (if j < 42 then (if j < 35 then (if j < 31 then (if j < 29 then (if j = 28 then some 7050620647346330 else
    none) else (if j < 30 then (if j = 29 then some 541512213565595 else none) else (if j = 30 then some
    7038000825471132 else none))) else (if j < 33 then (if j < 32 then (if j = 31 then some 599398172168349 else
    none) else (if j = 32 then some 7050645162266824 else none)) else (if j < 34 then (if j = 33 then some
    7038344422768328 else none) else (if j = 34 then some 7050621318434862 else none)))) else (if j < 38 then
    (if j < 36 then (if j = 35 then some 7038413095931951 else none) else (if j < 37 then (if j = 36 then some
    7050621452566576 else none) else (if j = 37 then some 823011349381684 else none))) else (if j < 40 then (if
    j < 39 then (if j = 38 then some 7050645209190495 else none) else (if j = 39 then some 7050645163577440 else
    none)) else (if j < 41 then (if j = 40 then some 7050645163839585 else none) else (if j = 41 then some
    7050645209190498 else none))))) else (if j < 49 then (if j < 45 then (if j < 43 then (if j = 42 then some
    7050621721088099 else none) else (if j < 44 then (if j = 43 then some 7038619255672932 else none) else (if j
    = 44 then some 858195676729445 else none))) else (if j < 47 then (if j < 46 then (if j = 45 then some
    7050622123656294 else none) else (if j = 46 then some 7038756739631719 else none)) else (if j < 48 then (if
    j = 47 then some 928564465651304 else none) else (if j = 48 then some 987182179308137 else none)))) else (if
    j < 52 then (if j < 50 then (if j = 49 then some 7050645165150367 else none) else (if j < 51 then (if j = 50
    then some 7038962854891720 else none) else (if j = 51 then some 1069301911097544 else none))) else (if j <
    54 then (if j < 53 then (if j = 52 then some 7050622526394528 else none) else (if j = 53 then some
    1104486284234916 else none)) else (if j < 55 then (if j = 54 then some 1139648283906214 else none) else (if
    j = 55 then some 7050645209190600 else none))))))) else (if j < 84 then (if j < 70 then (if j < 63 then (if
    j < 59 then (if j < 57 then (if j = 56 then some 7039215898562729 else none) else (if j < 58 then (if j = 57
    then some 1210018101825706 else none) else (if j = 58 then some 7039375215005896 else none))) else (if j <
    61 then (if j < 60 then (if j = 59 then some 1245202071261384 else none) else (if j = 60 then some
    1304528722956459 else none)) else (if j < 62 then (if j = 61 then some 7050645209120456 else none) else (if
    j = 62 then some 7050645167696584 else none)))) else (if j < 66 then (if j < 64 then (if j = 63 then some
    7050624002719944 else none) else (if j < 65 then (if j = 64 then some 1491514419086536 else none) else (if j
    = 65 then some 7050645209111240 else none))) else (if j < 68 then (if j < 67 then (if j = 66 then some
    7039856251268296 else none) else (if j = 67 then some 7050645168296136 else none)) else (if j < 69 then (if
    j = 68 then some 1526698791169736 else none) else (if j = 69 then some 7050624271156936 else none))))) else
    (if j < 77 then (if j < 73 then (if j < 71 then (if j = 70 then some 7050645209123016 else none) else (if j
    < 72 then (if j = 71 then some 7050645169344712 else none) else (if j = 72 then some 7039993650712776 else
    none))) else (if j < 75 then (if j < 74 then (if j = 73 then some 1597067496100040 else none) else (if j =
    74 then some 7050624673804488 else none)) else (if j < 76 then (if j = 75 then some 7040062409700040 else
    none) else (if j = 76 then some 1667436240729288 else none)))) else (if j < 80 then (if j < 78 then (if j =
    77 then some 7050625210682056 else none) else (if j < 79 then (if j = 78 then some 1702600787398856 else
    none) else (if j = 79 then some 7040337287615176 else none))) else (if j < 82 then (if j < 81 then (if j =
    80 then some 1737805023712456 else none) else (if j = 81 then some 7050645172228202 else none)) else (if j <
    83 then (if j = 82 then some 7050625441435755 else none) else (if j = 83 then some 1878542475432045 else
    none)))))) else (if j < 98 then (if j < 91 then (if j < 87 then (if j < 85 then (if j = 84 then some
    7040680848625777 else none) else (if j < 86 then (if j = 85 then some 1913726848045170 else none) else (if j
    = 86 then some 7040730411405428 else none))) else (if j < 89 then (if j < 88 then (if j = 87 then some
    1984076569481333 else none) else (if j = 88 then some 2019280000487543 else none)) else (if j < 90 then (if
    j = 89 then some 7040937106644091 else none) else (if j = 90 then some 2150534200992893 else none)))) else
    (if j < 94 then (if j < 92 then (if j = 91 then some 7050626787283116 else none) else (if j < 93 then (if j
    = 92 then some 2230386201301165 else none) else (if j = 93 then some 7050627089797294 else none))) else (if
    j < 96 then (if j < 95 then (if j = 94 then some 7041299326537903 else none) else (if j = 95 then some
    2265552586379440 else none)) else (if j < 97 then (if j = 96 then some 7041436767850673 else none) else (if
    j = 97 then some 2300754946003122 else none))))) else (if j < 105 then (if j < 101 then (if j < 99 then (if
    j = 98 then some 7050645209190579 else none) else (if j < 100 then (if j = 99 then some 7050627492450484
    else none) else (if j = 100 then some 7050645176422581 else none))) else (if j < 103 then (if j < 102 then
    (if j = 101 then some 7041625912086710 else none) else (if j = 102 then some 2476660328861879 else none))
    else (if j < 104 then (if j = 103 then some 7041849116168376 else none) else (if j = 104 then some
    2511844566732985 else none)))) else (if j < 108 then (if j < 106 then (if j = 105 then some 2573571299840186
    else none) else (if j < 107 then (if j = 106 then some 7042314046378171 else none) else (if j = 107 then
    some 2758135976661180 else none))) else (if j < 110 then (if j < 109 then (if j = 108 then some
    2820342940799165 else none) else (if j = 109 then some 7050645178471624 else none)) else (if j < 111 then
    (if j = 110 then some 7042605030374600 else none) else (if j = 111 then some 7050645209136840 else
    none)))))))) else (if j < 168 then (if j < 140 then (if j < 126 then (if j < 119 then (if j < 115 then (if j
    < 113 then (if j = 112 then some 7042673719695560 else none) else (if j < 114 then (if j = 113 then some
    2969258016955592 else none) else (if j = 114 then some 7050629774114504 else none))) else (if j < 117 then
    (if j < 116 then (if j = 115 then some 7042811188806856 else none) else (if j = 116 then some
    7050645180616904 else none)) else (if j < 118 then (if j = 117 then some 7050630013227208 else none) else
    (if j = 118 then some 7042879880007880 else none)))) else (if j < 122 then (if j < 120 then (if j = 119 then
    some 7050630310977224 else none) else (if j < 121 then (if j = 120 then some 7042948627751112 else none)
    else (if j = 121 then some 7043086038655688 else none))) else (if j < 124 then (if j < 123 then (if j = 122
    then some 3145179879498952 else none) else (if j = 123 then some 7050630847858376 else none)) else (if j <
    125 then (if j = 124 then some 7043140290676936 else none) else (if j = 125 then some 3250733023562440 else
    none))))) else (if j < 133 then (if j < 129 then (if j < 127 then (if j = 126 then some 3278633131117768
    else none) else (if j < 128 then (if j = 127 then some 7050645183500488 else none) else (if j = 128 then
    some 7050631116329160 else none))) else (if j < 131 then (if j < 130 then (if j = 129 then some
    7043429664133320 else none) else (if j = 130 then some 3356286139863240 else none)) else (if j < 132 then
    (if j = 131 then some 7050645182451912 else none) else (if j = 132 then some 7050631358288072 else none))))
    else (if j < 136 then (if j < 134 then (if j = 133 then some 7043567077658824 else none) else (if j < 135
    then (if j = 134 then some 3391470486786248 else none) else (if j = 135 then some 7050631787374280 else
    none))) else (if j < 138 then (if j < 137 then (if j = 136 then some 7043704541998280 else none) else (if j
    = 137 then some 3461839256088776 else none)) else (if j < 139 then (if j = 138 then some 3525404747166920
    else none) else (if j = 139 then some 7043897681317576 else none)))))) else (if j < 154 then (if j < 147
    then (if j < 143 then (if j < 141 then (if j = 140 then some 3602563993768136 else none) else (if j < 142
    then (if j = 141 then some 3631164046776008 else none) else (if j = 142 then some 7044185558192328 else
    none))) else (if j < 145 then (if j < 144 then (if j = 143 then some 7050632837828808 else none) else (if j
    = 144 then some 7044254275834056 else none)) else (if j < 146 then (if j = 145 then some 3778486369358024
    else none) else (if j = 146 then some 7044460436361416 else none)))) else (if j < 150 then (if j < 148 then
    (if j = 147 then some 7050633532248264 else none) else (if j < 149 then (if j = 148 then some
    7044517364601032 else none) else (if j = 149 then some 3954420444664008 else none))) else (if j < 152 then
    (if j < 151 then (if j = 150 then some 3983694942802120 else none) else (if j = 151 then some
    7044793047814344 else none)) else (if j < 153 then (if j = 152 then some 4059963112657096 else none) else
    (if j = 153 then some 7044941492621512 else none))))) else (if j < 161 then (if j < 157 then (if j < 155
    then (if j = 154 then some 4095147082092744 else none) else (if j < 156 then (if j = 155 then some
    4160029139767496 else none) else (if j = 156 then some 4341438491990216 else none))) else (if j < 159 then
    (if j < 158 then (if j = 157 then some 7050635258990792 else none) else (if j = 158 then some
    4447001658888392 else none)) else (if j < 160 then (if j = 159 then some 7050635813949632 else none) else
    (if j = 160 then some 7045628669563073 else none)))) else (if j < 164 then (if j < 162 then (if j = 161 then
    some 7045766109827272 else none) else (if j < 163 then (if j = 162 then some 4517370402541768 else none)
    else (if j = 163 then some 4622914676691144 else none))) else (if j < 166 then (if j < 165 then (if j = 164
    then some 4658098914562244 else none) else (if j = 165 then some 7050636753473736 else none)) else (if j <
    167 then (if j = 166 then some 7046247162679493 else none) else (if j = 167 then some 4763652836135110 else
    none))))))) else (if j < 196 then (if j < 182 then (if j < 175 then (if j < 171 then (if j < 169 then (if j
    = 168 then some 4829769160036552 else none) else (if j < 170 then (if j = 169 then some 7050645193964744
    else none) else (if j = 170 then some 7050637290330312 else none))) else (if j < 173 then (if j < 172 then
    (if j = 171 then some 4974767241255624 else none) else (if j = 172 then some 7050637558780104 else none))
    else (if j < 174 then (if j = 173 then some 7046659479534792 else none) else (if j = 174 then some
    7046796918488776 else none)))) else (if j < 178 then (if j < 176 then (if j = 175 then some 5045136000127176
    else none) else (if j < 177 then (if j = 176 then some 7050645194751688 else none) else (if j = 177 then
    some 5115497496535240 else none))) else (if j < 180 then (if j < 179 then (if j = 178 then some
    7050638229864648 else none) else (if j = 179 then some 7047003076920008 else none)) else (if j < 181 then
    (if j = 180 then some 7050638364086472 else none) else (if j = 181 then some 5256242220863688 else none)))))
    else (if j < 189 then (if j < 185 then (if j < 183 then (if j = 182 then some 7047209235333832 else none)
    else (if j < 184 then (if j = 183 then some 5291420028060872 else none) else (if j = 184 then some
    7047277943277256 else none))) else (if j < 187 then (if j < 186 then (if j = 185 then some 7050645209179848
    else none) else (if j = 186 then some 7050638900947144 else none)) else (if j < 188 then (if j = 187 then
    some 7050645209180872 else none) else (if j = 188 then some 7050639303607496 else none)))) else (if j < 192
    then (if j < 190 then (if j = 189 then some 5432158321742024 else none) else (if j < 191 then (if j = 190
    then some 7047552832734920 else none) else (if j = 191 then some 7050639562870984 else none))) else (if j <
    194 then (if j < 193 then (if j = 192 then some 7047758983041224 else none) else (if j = 193 then some
    7050645198704840 else none)) else (if j < 195 then (if j = 194 then some 5608085944635592 else none) else
    (if j = 195 then some 7050640243134664 else none)))))) else (if j < 210 then (if j < 203 then (if j < 199
    then (if j < 197 then (if j = 196 then some 5643265493799112 else none) else (if j < 198 then (if j = 197
    then some 7048033860423880 else none) else (if j = 198 then some 5678454689337544 else none))) else (if j <
    201 then (if j < 200 then (if j = 199 then some 7048235598310600 else none) else (if j = 200 then some
    5887361906996424 else none)) else (if j < 202 then (if j = 201 then some 7048583624886984 else none) else
    (if j = 202 then some 5959925782121672 else none)))) else (if j < 206 then (if j < 204 then (if j = 203 then
    some 7050645203685576 else none) else (if j < 205 then (if j = 204 then some 6065479162368200 else none)
    else (if j = 205 then some 7048789779910856 else none))) else (if j < 208 then (if j < 207 then (if j = 206
    then some 7050642122182856 else none) else (if j = 207 then some 7048855147352264 else none)) else (if j <
    209 then (if j = 208 then some 6135848582090952 else none) else (if j = 209 then some 7048995937554632 else
    none))))) else (if j < 217 then (if j < 213 then (if j < 211 then (if j = 210 then some 6171035903037640
    else none) else (if j < 212 then (if j = 211 then some 6239892819775688 else none) else (if j = 212 then
    some 7049202100179144 else none))) else (if j < 215 then (if j < 214 then (if j = 213 then some
    6311773395325128 else none) else (if j = 214 then some 7050642659053768 else none)) else (if j < 216 then
    (if j = 215 then some 7049474830602440 else none) else (if j = 216 then some 6417324632543432 else none))))
    else (if j < 221 then (if j < 219 then (if j < 218 then (if j = 217 then some 6486664463618248 else none)
    else (if j = 218 then some 6593246895640264 else none)) else (if j < 220 then (if j = 219 then some
    7050643865440456 else none) else (if j = 220 then some 6733985860128968 else none))) else (if j < 223 then
    (if j < 222 then (if j = 221 then some 7050095453376712 else none) else (if j = 222 then some
    6804354603520200 else none)) else (if j < 224 then (if j = 223 then some 7050644538101960 else none) else
    (if j = 224 then some 6944954653970632 else none)))))))))
  | 15 => (if j < 100 then (if j < 50 then (if j < 25 then (if j < 12 then (if j < 6 then (if j < 3 then (if j <
    1 then (if j = 0 then some 5675769393398374 else none) else (if j < 2 then (if j = 1 then some
    5675769393398375 else none) else (if j = 2 then some 5675769393398376 else none))) else (if j < 4 then (if j
    = 3 then some 5675769393316404 else none) else (if j < 5 then (if j = 4 then some 5675769351717481 else
    none) else (if j = 5 then some 5675747784344225 else none)))) else (if j < 9 then (if j < 7 then (if j = 6
    then some 5664774277120618 else none) else (if j < 8 then (if j = 7 then some 11085487096481 else none) else
    (if j = 8 then some 46269859185259 else none))) else (if j < 10 then (if j = 9 then some 81454231274091 else
    none) else (if j < 11 then (if j = 10 then some 5675769351979573 else none) else (if j = 11 then some
    5664911715994167 else none))))) else (if j < 18 then (if j < 15 then (if j < 13 then (if j = 12 then some
    116638603283512 else none) else (if j < 14 then (if j = 13 then some 5675769352241772 else none) else (if j
    = 14 then some 5675769353028205 else none))) else (if j < 16 then (if j = 15 then some 5675748455432814 else
    none) else (if j < 17 then (if j = 16 then some 151802440139375 else none) else (if j = 17 then some
    5665117874504304 else none)))) else (if j < 21 then (if j < 19 then (if j = 18 then some 187007347540593
    else none) else (if j < 20 then (if j = 19 then some 5675769393398386 else none) else (if j = 20 then some
    187007347540595 else none))) else (if j < 23 then (if j < 22 then (if j = 21 then some 5675769393322145 else
    none) else (if j = 22 then some 5675769353552407 else none)) else (if j < 24 then (if j = 23 then some
    5665324032858649 else none) else (if j = 24 then some 5675769353814585 else none)))))) else (if j < 37 then
    (if j < 31 then (if j < 28 then (if j < 26 then (if j = 25 then some 5675769354076730 else none) else (if j
    < 27 then (if j = 26 then some 5675769393324091 else none) else (if j = 27 then some 5675749260665916 else
    none))) else (if j < 29 then (if j = 28 then some 5665461471815229 else none) else (if j < 30 then (if j =
    29 then some 362929207913022 else none) else (if j = 30 then some 5675769354863265 else none)))) else (if j
    < 34 then (if j < 32 then (if j = 31 then some 5665530153615989 else none) else (if j < 33 then (if j = 32
    then some 5675749529174647 else none) else (if j = 33 then some 468482287813243 else none))) else (if j < 35
    then (if j = 34 then some 5675750334481020 else none) else (if j < 36 then (if j = 35 then some
    5665648034529953 else none) else (if j = 36 then some 503647771640481 else none))))) else (if j < 43 then
    (if j < 40 then (if j < 38 then (if j = 37 then some 5665942508225149 else none) else (if j < 39 then (if j
    = 38 then some 538851068428961 else none) else (if j = 39 then some 574035440517758 else none))) else (if j
    < 41 then (if j = 40 then some 609219812606590 else none) else (if j < 42 then (if j = 41 then some
    669967830041215 else none) else (if j = 42 then some 5675769393333921 else none)))) else (if j < 46 then (if
    j < 44 then (if j = 43 then some 5675769393329825 else none) else (if j < 45 then (if j = 44 then some
    5675769393334433 else none) else (if j = 45 then some 5675769357484705 else none))) else (if j < 48 then (if
    j < 47 then (if j = 46 then some 5675750871283873 else none) else (if j = 47 then some 5666286069889697 else
    none)) else (if j < 49 then (if j = 48 then some 5675751139723937 else none) else (if j = 49 then some
    5666354825022625 else none))))))) else (if j < 75 then (if j < 62 then (if j < 56 then (if j < 53 then (if j
    < 51 then (if j = 50 then some 855492297772705 else none) else (if j < 52 then (if j = 51 then some
    5666492263977633 else none) else (if j = 52 then some 890694789256353 else none))) else (if j < 54 then (if
    j = 53 then some 5675769359057471 else none) else (if j < 55 then (if j = 54 then some 5666560949436994 else
    none) else (if j = 55 then some 961063499678275 else none)))) else (if j < 59 then (if j < 57 then (if j =
    56 then some 5675751676658244 else none) else (if j < 58 then (if j = 57 then some 5666629702992453 else
    none) else (if j = 58 then some 1031432244380234 else none))) else (if j < 60 then (if j = 59 then some
    5675752213468748 else none) else (if j < 61 then (if j = 60 then some 1066599604051022 else none) else (if j
    = 61 then some 5666904580841039 else none))))) else (if j < 68 then (if j < 65 then (if j < 63 then (if j =
    62 then some 1101801021792336 else none) else (if j < 64 then (if j = 63 then some 5675769362727552 else
    none) else (if j = 64 then some 5675752449458817 else none))) else (if j < 66 then (if j = 65 then some
    5667110708920962 else none) else (if j < 67 then (if j = 66 then some 1242538480059011 else none) else (if j
    = 67 then some 5675752584462980 else none)))) else (if j < 71 then (if j < 69 then (if j = 68 then some
    5675769364038277 else none) else (if j < 70 then (if j = 69 then some 5675753287271046 else none) else (if j
    = 70 then some 5675753287271047 else none))) else (if j < 73 then (if j < 72 then (if j = 71 then some
    5667231669502600 else none) else (if j = 72 then some 1312891282473609 else none)) else (if j < 74 then (if
    j = 73 then some 5667385617236618 else none) else (if j = 74 then some 1348091626472075 else none)))))) else
    (if j < 87 then (if j < 81 then (if j < 78 then (if j < 76 then (if j = 75 then some 5675769393398412 else
    none) else (if j < 77 then (if j = 76 then some 1348091626472077 else none) else (if j = 77 then some
    1445467096171150 else none))) else (if j < 79 then (if j = 78 then some 5667645194322575 else none) else (if
    j < 80 then (if j = 79 then some 1559183095054992 else none) else (if j = 80 then some 5667866653573777 else
    none)))) else (if j < 84 then (if j < 82 then (if j = 81 then some 1594367332926098 else none) else (if j <
    83 then (if j = 82 then some 1656985674400403 else none) else (if j = 83 then some 5675769393357985 else
    none))) else (if j < 85 then (if j = 84 then some 5675769364775073 else none) else (if j < 86 then (if j =
    85 then some 5668278970394785 else none) else (if j = 86 then some 1840672835677345 else none))))) else (if
    j < 93 then (if j < 90 then (if j < 88 then (if j = 87 then some 5675769365349025 else none) else (if j < 89
    then (if j = 88 then some 5675754897834657 else none) else (if j = 89 then some 5668347662075041 else
    none))) else (if j < 91 then (if j = 90 then some 1875857180231329 else none) else (if j < 92 then (if j =
    91 then some 5675755166281377 else none) else (if j = 92 then some 5668416409350305 else none)))) else (if j
    < 96 then (if j < 94 then (if j = 93 then some 5668553848304289 else none) else (if j < 95 then (if j = 94
    then some 1946225951945889 else none) else (if j = 95 then some 5675769393398433 else none))) else (if j <
    98 then (if j < 97 then (if j = 96 then some 5675769366659745 else none) else (if j = 97 then some
    5675769366921889 else none)) else (if j < 99 then (if j = 98 then some 5675769393351841 else none) else (if
    j = 99 then some 5675755568926881 else none)))))))) else (if j < 150 then (if j < 125 then (if j < 112 then
    (if j < 106 then (if j < 103 then (if j < 101 then (if j = 100 then some 5668691261035169 else none) else
    (if j < 102 then (if j = 101 then some 2016594670163617 else none) else (if j = 102 then some
    5675755971589793 else none))) else (if j < 104 then (if j = 103 then some 5668828726213793 else none) else
    (if j < 105 then (if j = 104 then some 2086963440304289 else none) else (if j = 105 then some
    2150528956286113 else none)))) else (if j < 109 then (if j < 107 then (if j = 106 then some 5675769371116193
    else none) else (if j < 108 then (if j = 107 then some 5675756215681697 else none) else (if j = 108 then
    some 5669103582134945 else none))) else (if j < 110 then (if j = 109 then some 2227700906934945 else none)
    else (if j < 111 then (if j = 110 then some 2262885279023777 else none) else (if j = 111 then some
    5675756642714273 else none))))) else (if j < 118 then (if j < 115 then (if j < 113 then (if j = 112 then
    some 5669172300038817 else none) else (if j < 114 then (if j = 113 then some 5669309741089441 else none)
    else (if j = 114 then some 2333254023725729 else none))) else (if j < 116 then (if j = 115 then some
    5675757582238369 else none) else (if j < 117 then (if j = 116 then some 5669366134031009 else none) else (if
    j = 117 then some 2403611112194721 else none)))) else (if j < 121 then (if j < 119 then (if j = 118 then
    some 5669653359968929 else none) else (if j < 120 then (if j = 119 then some 2438807161225889 else none)
    else (if j = 120 then some 2473991533314721 else none))) else (if j < 123 then (if j < 122 then (if j = 121
    then some 2509175905403553 else none) else (if j = 122 then some 2573634753610401 else none)) else (if j <
    124 then (if j = 123 then some 5669917231990433 else none) else (if j = 124 then some 5670065676798113 else
    none)))))) else (if j < 137 then (if j < 131 then (if j < 128 then (if j < 126 then (if j = 125 then some
    2785084604467873 else none) else (if j < 127 then (if j = 126 then some 5670340538483361 else none) else (if
    j = 127 then some 5675759039234710 else none))) else (if j < 129 then (if j = 128 then some 5670409256125089
    else none) else (if j < 130 then (if j = 129 then some 2931378152096417 else none) else (if j = 130 then
    some 5670615416652439 else none)))) else (if j < 134 then (if j < 132 then (if j = 131 then some
    5675759729722017 else none) else (if j < 133 then (if j = 132 then some 5670674354225816 else none) else (if
    j = 133 then some 3107310214136475 else none))) else (if j < 135 then (if j = 134 then some 3137615504425633
    else none) else (if j < 136 then (if j = 135 then some 5670950037439132 else none) else (if j = 136 then
    some 3212854891463325 else none))))) else (if j < 143 then (if j < 140 then (if j < 138 then (if j = 137
    then some 5671096468980385 else none) else (if j < 139 then (if j = 138 then some 3248038860898977 else
    none) else (if j = 139 then some 3313949697458846 else none))) else (if j < 141 then (if j = 140 then some
    3494330270827169 else none) else (if j < 142 then (if j = 141 then some 5675769378177185 else none) else (if
    j = 142 then some 5675761742981281 else none)))) else (if j < 146 then (if j < 144 then (if j = 143 then
    some 5671714944271009 else none) else (if j < 145 then (if j = 144 then some 3635075812240033 else none)
    else (if j = 145 then some 5675761877189281 else none))) else (if j < 148 then (if j < 147 then (if j = 146
    then some 3705444542252705 else none) else (if j = 147 then some 5675762011417761 else none)) else (if j <
    149 then (if j = 148 then some 5672058541649569 else none) else (if j = 149 then some 5675769380029089 else
    none))))))) else (if j < 175 then (if j < 162 then (if j < 156 then (if j < 153 then (if j < 151 then (if j
    = 150 then some 5675762279835809 else none) else (if j < 152 then (if j = 151 then some 3810997659561121
    else none) else (if j = 152 then some 5675762414061729 else none))) else (if j < 154 then (if j = 153 then
    some 5675769381063329 else none) else (if j < 155 then (if j = 154 then some 5675762816729761 else none)
    else (if j = 155 then some 3881360242848417 else none)))) else (if j < 159 then (if j < 157 then (if j = 156
    then some 5672333419558049 else none) else (if j < 158 then (if j = 157 then some 3948436626162337 else
    none) else (if j = 158 then some 5675769383699105 else none))) else (if j < 160 then (if j = 159 then some
    5675769382388385 else none) else (if j < 161 then (if j = 160 then some 5675763487818401 else none) else (if
    j = 161 then some 5672677006197409 else none))))) else (if j < 168 then (if j < 165 then (if j < 163 then
    (if j = 162 then some 4092466867552929 else none) else (if j < 164 then (if j = 163 then some
    5672814446461601 else none) else (if j = 164 then some 4127657012314785 else none))) else (if j < 166 then
    (if j = 165 then some 5675764158893217 else none) else (if j < 167 then (if j = 166 then some
    4198020665381537 else none) else (if j = 167 then some 5673020614317217 else none)))) else (if j < 171 then
    (if j < 169 then (if j = 168 then some 4233210137745057 else none) else (if j < 170 then (if j = 169 then
    some 5673221940918433 else none) else (if j = 170 then some 4373943062706849 else none))) else (if j < 173
    then (if j < 172 then (if j = 171 then some 4406726816513185 else none) else (if j = 172 then some
    5675764957397665 else none)) else (if j < 174 then (if j = 173 then some 4514685110010529 else none) else
    (if j = 174 then some 5675765232648865 else none)))))) else (if j < 187 then (if j < 181 then (if j < 178
    then (if j < 176 then (if j = 175 then some 5673570363589281 else none) else (if j < 177 then (if j = 176
    then some 4549865453732513 else none) else (if j = 177 then some 5673707804902049 else none))) else (if j <
    179 then (if j = 178 then some 4585053854712481 else none) else (if j < 180 then (if j = 179 then some
    5675769393398433 else none) else (if j = 180 then some 5675765635302049 else none)))) else (if j < 184 then
    (if j < 182 then (if j = 181 then some 5675769387893409 else none) else (if j < 183 then (if j = 182 then
    some 5673910880518817 else none) else (if j = 183 then some 4760973168951969 else none))) else (if j < 185
    then (if j = 184 then some 5674120125956769 else none) else (if j < 186 then (if j = 185 then some
    4796157406823073 else none) else (if j = 186 then some 4865017006867105 else none))))) else (if j < 193 then
    (if j < 190 then (if j < 188 then (if j = 187 then some 5674599014809249 else none) else (if j < 189 then
    (if j = 188 then some 5042448816751265 else none) else (if j = 189 then some 5111788647825569 else none)))
    else (if j < 191 then (if j = 190 then some 5674876038890145 else none) else (if j < 192 then (if j = 191
    then some 5674944759153313 else none) else (if j = 192 then some 5675768051221153 else none)))) else (if j <
    196 then (if j < 194 then (if j = 193 then some 5675013476795041 else none) else (if j < 195 then (if j =
    194 then some 5675768453874337 else none) else (if j = 195 then some 5675219637584545 else none))) else (if
    j < 198 then (if j < 197 then (if j = 196 then some 5359109239292577 else none) else (if j = 197 then some
    5675494515491489 else none)) else (if j < 199 then (if j = 198 then some 5499847130301089 else none) else
    (if j = 199 then some 5605400515003041 else none)))))))))
  | 16 => (if j < 80 then (if j < 40 then (if j < 20 then (if j < 10 then (if j < 5 then (if j < 2 then (if j <
    1 then (if j = 0 then some 3313803248319582 else none) else (if j = 1 then some 3313803248319540 else none))
    else (if j < 3 then (if j = 2 then some 3313803248319540 else none) else (if j < 4 then (if j = 3 then some
    3313803248271380 else none) else (if j = 4 then some 3313790631853109 else none)))) else (if j < 7 then (if
    j < 6 then (if j = 5 then some 3307343617506358 else none) else (if j = 6 then some 6472271969335 else
    none)) else (if j < 8 then (if j = 7 then some 3313803248319544 else none) else (if j < 9 then (if j = 8
    then some 6472271969337 else none) else (if j = 9 then some 3313803248271966 else none))))) else (if j < 15
    then (if j < 12 then (if j < 11 then (if j = 10 then some 3313803248273429 else none) else (if j = 11 then
    some 3313803248274454 else none)) else (if j < 13 then (if j = 12 then some 3313803224202334 else none) else
    (if j < 14 then (if j = 13 then some 3307412313652283 else none) else (if j = 14 then some 3313791034506334
    else none)))) else (if j < 17 then (if j < 16 then (if j = 15 then some 3307481056459870 else none) else (if
    j = 16 then some 3313803248319549 else none)) else (if j < 18 then (if j = 17 then some 3307481056459837
    else none) else (if j < 19 then (if j = 18 then some 3313791437159486 else none) else (if j = 19 then some
    3307755934366783 else none)))))) else (if j < 30 then (if j < 25 then (if j < 22 then (if j < 21 then (if j
    = 20 then some 112025388235870 else none) else (if j = 21 then some 147209760324672 else none)) else (if j <
    23 then (if j = 22 then some 182394132413504 else none) else (if j < 24 then (if j = 23 then some
    3313803248275038 else none) else (if j = 24 then some 3313803248277086 else none)))) else (if j < 27 then
    (if j < 26 then (if j = 25 then some 3313803248277598 else none) else (if j = 26 then some 3313803248278110
    else none)) else (if j < 28 then (if j = 27 then some 3313803225775127 else none) else (if j < 29 then (if j
    = 28 then some 3313791571377176 else none) else (if j = 29 then some 3307824631561241 else none))))) else
    (if j < 35 then (if j < 32 then (if j < 31 then (if j = 30 then some 3313791839771676 else none) else (if j
    = 31 then some 3307893373279773 else none)) else (if j < 33 then (if j = 32 then some 287935974350878 else
    none) else (if j < 34 then (if j = 33 then some 3308030812234783 else none) else (if j = 34 then some
    323131620730400 else none)))) else (if j < 37 then (if j < 36 then (if j = 35 then some 3313803227348033
    else none) else (if j = 36 then some 3313803228134466 else none)) else (if j < 38 then (if j = 37 then some
    3313792242465859 else none) else (if j < 39 then (if j = 38 then some 3308099531750468 else none) else (if j
    = 39 then some 393489493310533 else none))))))) else (if j < 60 then (if j < 50 then (if j < 45 then (if j <
    42 then (if j < 41 then (if j = 40 then some 3313792376683590 else none) else (if j = 41 then some
    3308236950780999 else none)) else (if j < 43 then (if j = 42 then some 428684717374536 else none) else (if j
    < 44 then (if j = 43 then some 3313793047772233 else none) else (if j = 44 then some 3313793047772234 else
    none)))) else (if j < 47 then (if j < 46 then (if j = 45 then some 3308295086980171 else none) else (if j =
    46 then some 499043414883404 else none)) else (if j < 48 then (if j = 47 then some 3308443129134157 else
    none) else (if j < 49 then (if j = 48 then some 534237853301838 else none) else (if j = 49 then some
    3313803248319567 else none))))) else (if j < 55 then (if j < 52 then (if j < 51 then (if j = 50 then some
    534237853301840 else none) else (if j = 51 then some 634637008813137 else none)) else (if j < 53 then (if j
    = 52 then some 3313803248288862 else none) else (if j < 54 then (if j = 53 then some 3313803228884574 else
    none) else (if j = 54 then some 3313793316177502 else none)))) else (if j < 57 then (if j < 56 then (if j =
    55 then some 3308718007011422 else none) else (if j = 56 then some 710159713716830 else none)) else (if j <
    58 then (if j = 57 then some 3313803229148254 else none) else (if j < 59 then (if j = 58 then some
    3313803229410910 else none) else (if j = 59 then some 3313803248291934 else none)))))) else (if j < 70 then
    (if j < 65 then (if j < 62 then (if j < 61 then (if j = 60 then some 3313793584616542 else none) else (if j
    = 61 then some 3308855445968478 else none)) else (if j < 63 then (if j = 62 then some 745344085809758 else
    none) else (if j < 64 then (if j = 63 then some 3313803231018078 else none) else (if j = 64 then some
    3313803231018078 else none)))) else (if j < 67 then (if j < 66 then (if j = 65 then some 3313793700510814
    else none) else (if j = 66 then some 3308924148431966 else none)) else (if j < 68 then (if j = 67 then some
    815712813235294 else none) else (if j < 69 then (if j = 68 then some 3313793987296350 else none) else (if j
    = 69 then some 3308992884948062 else none))))) else (if j < 75 then (if j < 72 then (if j < 71 then (if j =
    70 then some 3313803248319582 else none) else (if j = 71 then some 3308992884948062 else none)) else (if j <
    73 then (if j = 72 then some 3313794255731806 else none) else (if j < 74 then (if j = 73 then some
    3309199026863198 else none) else (if j = 74 then some 886081557937246 else none)))) else (if j < 77 then (if
    j < 76 then (if j = 75 then some 921265930026078 else none) else (if j = 76 then some 3313794792578142 else
    none)) else (if j < 78 then (if j = 77 then some 3309259038678622 else none) else (if j < 79 then (if j = 78
    then some 991626368933982 else none) else (if j = 79 then some 3309405201785438 else none)))))))) else (if j
    < 120 then (if j < 100 then (if j < 90 then (if j < 85 then (if j < 82 then (if j < 81 then (if j = 80 then
    some 1026819062522974 else none) else (if j = 81 then some 1092927199143518 else none)) else (if j < 83 then
    (if j = 82 then some 3313803235736670 else none) else (if j < 84 then (if j = 83 then some 3313795046358110
    else none) else (if j = 84 then some 3309680067394643 else none)))) else (if j < 87 then (if j < 86 then (if
    j = 85 then some 1167556538842206 else none) else (if j = 86 then some 1202740910931028 else none)) else (if
    j < 88 then (if j = 87 then some 3313795463691358 else none) else (if j < 89 then (if j = 88 then some
    3309748785298517 else none) else (if j = 89 then some 3309886226349150 else none))))) else (if j < 95 then
    (if j < 92 then (if j < 91 then (if j = 90 then some 1273109655632990 else none) else (if j = 91 then some
    3313796403215448 else none)) else (if j < 93 then (if j = 92 then some 3309947575647326 else none) else (if
    j < 94 then (if j = 93 then some 1343471700458590 else none) else (if j = 94 then some 3310229835529305 else
    none)))) else (if j < 97 then (if j < 96 then (if j = 95 then some 1378662783433822 else none) else (if j =
    96 then some 1413847155522650 else none)) else (if j < 98 then (if j = 97 then some 1449031527611482 else
    none) else (if j < 99 then (if j = 98 then some 1516033006156891 else none) else (if j = 99 then some
    3310498673638494 else none)))))) else (if j < 110 then (if j < 105 then (if j < 102 then (if j < 101 then
    (if j = 100 then some 3310642152389726 else none) else (if j = 101 then some 1727482847345758 else none))
    else (if j < 103 then (if j = 102 then some 3313803248319582 else none) else (if j < 104 then (if j = 103
    then some 3313803248313438 else none) else (if j = 104 then some 3313803248313438 else none)))) else (if j <
    107 then (if j < 106 then (if j = 105 then some 3313803237294686 else none) else (if j = 106 then some
    3310917030291038 else none)) else (if j < 108 then (if j = 107 then some 1836059620583518 else none) else
    (if j < 109 then (if j = 108 then some 3313803237571678 else none) else (if j = 109 then some
    3313803238343774 else none))))) else (if j < 115 then (if j < 112 then (if j < 111 then (if j = 110 then
    some 3313797879610462 else none) else (if j = 111 then some 1871239026617438 else none)) else (if j < 113
    then (if j = 112 then some 3311123188726878 else none) else (if j < 114 then (if j = 113 then some
    1906428364766302 else none) else (if j = 114 then some 3313803248315998 else none)))) else (if j < 117 then
    (if j < 116 then (if j = 115 then some 1906428364762718 else none) else (if j = 116 then some
    3313803238882398 else none)) else (if j < 118 then (if j = 117 then some 3313803239668830 else none) else
    (if j < 119 then (if j = 118 then some 3313803239930974 else none) else (if j = 119 then some
    3313798550685278 else none))))))) else (if j < 140 then (if j < 130 then (if j < 125 then (if j < 122 then
    (if j < 121 then (if j = 120 then some 3311329347143774 else none) else (if j = 121 then some
    2047161289706078 else none)) else (if j < 123 then (if j = 122 then some 3311466777972318 else none) else
    (if j < 124 then (if j = 123 then some 2082350217334878 else none) else (if j = 124 then some
    3313799087566942 else none)))) else (if j < 127 then (if j < 126 then (if j = 125 then some 3311604225061470
    else none) else (if j = 126 then some 2152718969386078 else none)) else (if j < 128 then (if j = 127 then
    some 2221026129262174 else none) else (if j < 129 then (if j = 128 then some 3313803243076702 else none)
    else (if j = 129 then some 3313799348927582 else none))))) else (if j < 135 then (if j < 132 then (if j <
    131 then (if j = 130 then some 3311810378513502 else none) else (if j = 131 then some 2293456453024862 else
    none)) else (if j < 133 then (if j = 132 then some 3313799483931742 else none) else (if j < 134 then (if j =
    133 then some 3313803244387422 else none) else (if j = 134 then some 3313800161311838 else none)))) else (if
    j < 137 then (if j < 136 then (if j = 135 then some 3313800161311838 else none) else (if j = 136 then some
    3311944332786782 else none)) else (if j < 138 then (if j = 137 then some 2363822249131102 else none) else
    (if j < 139 then (if j = 138 then some 3312085261401182 else none) else (if j = 139 then some
    2399009574009950 else none)))))) else (if j < 150 then (if j < 145 then (if j < 142 then (if j < 141 then
    (if j = 140 then some 3313803248319582 else none) else (if j = 141 then some 2399009574009950 else none))
    else (if j < 143 then (if j = 142 then some 2503050858380382 else none) else (if j < 144 then (if j = 143
    then some 3312357857606750 else none) else (if j = 144 then some 2610114061711454 else none)))) else (if j <
    147 then (if j < 146 then (if j = 145 then some 3312566297738334 else none) else (if j = 146 then some
    2645298299583070 else none)) else (if j < 148 then (if j = 147 then some 2714569411181662 else none) else
    (if j < 149 then (if j = 148 then some 3313801636133982 else none) else (if j = 149 then some
    2891590782729310 else none))))) else (if j < 155 then (if j < 152 then (if j < 151 then (if j = 150 then
    some 3313801771924574 else none) else (if j = 151 then some 3313116053552222 else none)) else (if j < 153
    then (if j = 152 then some 3313802040360030 else none) else (if j < 154 then (if j = 153 then some
    3313802308795486 else none) else (if j = 154 then some 3313253491194974 else none)))) else (if j < 158 then
    (if j < 156 then (if j = 155 then some 2997143898471518 else none) else (if j < 157 then (if j = 156 then
    some 3313390260370526 else none) else (if j = 157 then some 3102696613133406 else none))) else (if j < 159
    then (if j = 158 then some 3137606509968478 else none) else (if j < 160 then (if j = 159 then some
    3313665809366110 else none) else (if j = 160 then some 3313734528842846 else none)))))))))
  | 17 => (if j < 47 then (if j < 23 then (if j < 11 then (if j < 5 then (if j < 2 then (if j < 1 then (if j = 0
    then some 1339622589746194 else none) else (if j = 1 then some 1339622579784742 else none)) else (if j < 3
    then (if j = 2 then some 1339617489472550 else none) else (if j < 4 then (if j = 3 then some
    1337011249630246 else none) else (if j = 4 then some 1339622589746195 else none)))) else (if j < 8 then (if
    j < 6 then (if j = 5 then some 1337011249630227 else none) else (if j < 7 then (if j = 6 then some
    1339622589746196 else none) else (if j = 7 then some 1339622589746180 else none))) else (if j < 9 then (if j
    = 8 then some 1339622589727237 else none) else (if j < 10 then (if j = 9 then some 1339622589727750 else
    none) else (if j = 10 then some 1339622589728263 else none))))) else (if j < 17 then (if j < 14 then (if j <
    12 then (if j = 11 then some 1339622589746197 else none) else (if j < 13 then (if j = 12 then some
    1339622580309014 else none) else (if j = 13 then some 1339622580571159 else none))) else (if j < 15 then (if
    j = 14 then some 1339617757907992 else none) else (if j < 16 then (if j = 15 then some 1337079969106969 else
    none) else (if j = 16 then some 37796124838938 else none)))) else (if j < 20 then (if j < 18 then (if j = 17
    then some 1339617892125723 else none) else (if j < 19 then (if j = 18 then some 1337217408060444 else none)
    else (if j = 19 then some 72985194548253 else none))) else (if j < 21 then (if j = 20 then some
    1339622589730854 else none) else (if j < 22 then (if j = 21 then some 1339622589732390 else none) else (if j
    = 22 then some 1339622589732902 else none)))))) else (if j < 35 then (if j < 29 then (if j < 26 then (if j <
    24 then (if j = 23 then some 1339622581095462 else none) else (if j < 25 then (if j = 24 then some
    1339618026343462 else none) else (if j = 25 then some 1337286119148582 else none))) else (if j < 27 then (if
    j = 26 then some 1339622581357606 else none) else (if j < 28 then (if j = 27 then some 1339622581619750 else
    none) else (if j = 28 then some 1339618294766118 else none)))) else (if j < 32 then (if j < 30 then (if j =
    29 then some 1337354847001638 else none) else (if j < 31 then (if j = 30 then some 178534150053414 else
    none) else (if j = 31 then some 1337492285956134 else none))) else (if j < 33 then (if j = 32 then some
    213722682892838 else none) else (if j < 34 then (if j = 33 then some 1339622583192614 else none) else (if j
    = 34 then some 1339622583192606 else none))))) else (if j < 41 then (if j < 38 then (if j < 36 then (if j =
    35 then some 1339618555612198 else none) else (if j < 37 then (if j = 36 then some 1337560999152678 else
    none) else (if j = 37 then some 284091421051942 else none))) else (if j < 39 then (if j = 38 then some
    1339618831649830 else none) else (if j < 40 then (if j = 39 then some 1337629724920870 else none) else (if j
    = 40 then some 1339622589746208 else none)))) else (if j < 44 then (if j < 42 then (if j = 41 then some
    1337629724920864 else none) else (if j < 43 then (if j = 42 then some 1339619100085281 else none) else (if j
    = 43 then some 1337835877583906 else none))) else (if j < 45 then (if j = 44 then some 354460165753894 else
    none) else (if j < 46 then (if j = 45 then some 389644537842723 else none) else (if j = 46 then some
    1339619636956198 else none))))))) else (if j < 70 then (if j < 58 then (if j < 52 then (if j < 49 then (if j
    < 48 then (if j = 47 then some 1337901381602342 else none) else (if j = 48 then some 460010468953126 else
    none)) else (if j < 50 then (if j = 49 then some 1338042041781286 else none) else (if j < 51 then (if j = 50
    then some 495197659614246 else none) else (if j = 51 then some 564123294780454 else none)))) else (if j < 55
    then (if j < 53 then (if j = 52 then some 1339622589742118 else none) else (if j < 54 then (if j = 53 then
    some 1339619905391654 else none) else (if j = 54 then some 1338248200211494 else none))) else (if j < 56
    then (if j = 55 then some 635935147969574 else none) else (if j < 57 then (if j = 56 then some
    1339622589742630 else none) else (if j = 57 then some 635935147965990 else none))))) else (if j < 64 then
    (if j < 61 then (if j < 59 then (if j = 58 then some 1339622589737510 else none) else (if j < 60 then (if j
    = 59 then some 1339622584757286 else none) else (if j = 60 then some 1339622585019942 else none))) else (if
    j < 62 then (if j = 61 then some 1339622589743142 else none) else (if j < 63 then (if j = 62 then some
    1339620173824550 else none) else (if j = 63 then some 1338385639162918 else none)))) else (if j < 67 then
    (if j < 65 then (if j = 64 then some 671119520056870 else none) else (if j < 66 then (if j = 65 then some
    1339622586076198 else none) else (if j = 66 then some 1339622586862630 else none))) else (if j < 68 then (if
    j = 67 then some 1339620442262566 else none) else (if j < 69 then (if j = 68 then some 1338454358641702 else
    none) else (if j = 69 then some 741486250970150 else none)))))) else (if j < 82 then (if j < 76 then (if j <
    73 then (if j < 71 then (if j = 70 then some 1339620576480294 else none) else (if j < 72 then (if j = 71
    then some 1338591794973734 else none) else (if j = 72 then some 776672633965606 else none))) else (if j < 74
    then (if j = 73 then some 1339621247568934 else none) else (if j < 75 then (if j = 74 then some
    1339621247567910 else none) else (if j = 75 then some 1338658772241446 else none)))) else (if j < 79 then
    (if j < 77 then (if j = 76 then some 847040172543014 else none) else (if j < 78 then (if j = 77 then some
    1338797956025382 else none) else (if j = 78 then some 882225752591398 else none))) else (if j < 80 then (if
    j = 79 then some 1339622589745702 else none) else (if j < 81 then (if j = 80 then some 882225752590886 else
    none) else (if j = 81 then some 987160393567270 else none))))) else (if j < 88 then (if j < 85 then (if j <
    83 then (if j = 82 then some 1339622589221926 else none) else (if j < 84 then (if j = 83 then some
    1339072833932326 else none) else (if j = 84 then some 1058147613035558 else none))) else (if j < 86 then (if
    j = 85 then some 1339622588173350 else none) else (if j < 87 then (if j = 86 then some 1339621648911398 else
    none) else (if j = 87 then some 1339622589484070 else none)))) else (if j < 91 then (if j < 89 then (if j =
    88 then some 1339622052875302 else none) else (if j < 90 then (if j = 89 then some 1339278992362534 else
    none) else (if j = 90 then some 1128516357213222 else none))) else (if j < 92 then (if j = 91 then some
    1198678942960678 else none) else (if j < 93 then (if j = 92 then some 1269253845568550 else none) else (if j
    = 93 then some 1339622455528486 else none))))))))
  | 18 => (if j < 19 then (if j < 9 then (if j < 4 then (if j < 2 then (if j < 1 then (if j = 0 then some
    352532260459530 else none) else (if j = 1 then some 352532260459524 else none)) else (if j < 3 then (if j =
    2 then some 352532260459525 else none) else (if j = 3 then some 352532260459526 else none))) else (if j < 6
    then (if j < 5 then (if j = 4 then some 352532260459530 else none) else (if j = 5 then some 352532260454922
    else none)) else (if j < 7 then (if j = 6 then some 352532260455434 else none) else (if j < 8 then (if j = 7
    then some 352532260455946 else none) else (if j = 8 then some 352532258100234 else none))))) else (if j < 14
    then (if j < 11 then (if j < 10 then (if j = 9 then some 352530918282250 else none) else (if j = 10 then
    some 351845063595018 else none)) else (if j < 12 then (if j = 11 then some 352532258362375 else none) else
    (if j < 13 then (if j = 12 then some 352532258624520 else none) else (if j = 13 then some 352531186717706
    else none)))) else (if j < 16 then (if j < 15 then (if j = 14 then some 351913785168906 else none) else (if
    j = 15 then some 35871972135946 else none)) else (if j < 17 then (if j = 16 then some 352051224122378 else
    none) else (if j < 18 then (if j = 17 then some 71057283748874 else none) else (if j = 18 then some
    352532260459530 else none)))))) else (if j < 28 then (if j < 23 then (if j < 21 then (if j < 20 then (if j =
    19 then some 352532260457994 else none) else (if j = 20 then some 352532260458506 else none)) else (if j <
    22 then (if j = 21 then some 352532260459530 else none) else (if j = 22 then some 352532259148810 else
    none))) else (if j < 25 then (if j < 24 then (if j = 23 then some 352532259410954 else none) else (if j = 24
    then some 352531589370890 else none)) else (if j < 26 then (if j = 25 then some 352119943599114 else none)
    else (if j < 27 then (if j = 26 then some 141425491055626 else none) else (if j = 27 then some
    352531723588106 else none))))) else (if j < 33 then (if j < 30 then (if j < 29 then (if j = 28 then some
    352257382552586 else none) else (if j = 29 then some 176610400015370 else none)) else (if j < 31 then (if j
    = 30 then some 352532260459530 else none) else (if j < 32 then (if j = 31 then some 352532260197386 else
    none) else (if j = 32 then some 352532260459530 else none)))) else (if j < 35 then (if j < 34 then (if j =
    33 then some 352531992024074 else none) else (if j = 34 then some 352394821506058 else none)) else (if j <
    36 then (if j = 35 then some 246979144193034 else none) else (if j < 37 then (if j = 36 then some
    352532260459530 else none) else (if j = 37 then some 352532260459530 else none)))))))
  | 19 => (if j < 5 then (if j < 2 then (if j < 1 then (if j = 0 then some 0 else none) else (if j = 1 then some
    0 else none)) else (if j < 3 then (if j = 2 then some 0 else none) else (if j < 4 then (if j = 3 then some 0
    else none) else (if j = 4 then some 0 else none)))) else (if j < 7 then (if j < 6 then (if j = 5 then some 0
    else none) else (if j = 6 then some 0 else none)) else (if j < 8 then (if j = 7 then some 0 else none) else
    (if j < 9 then (if j = 8 then some 0 else none) else (if j = 9 then some 0 else none)))))
  | _ => none

private def decode (c : Nat) : State :=
  (Array.ofFn (fun i : Fin 7 => c / 8^(i.val + 7) % 8),
   Array.ofFn (fun i : Fin 7 => c / 8^i.val % 8))

private def check (n : Nat) : Bool :=
  (List.range (count n)).all fun j => (List.range 6).all fun i =>
    step (decode ((codes n j).getD 0)) i ==
      (codes (n + 1) ((successors n j).getD 0 / 512^i % 512)).map decode

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma check_0 : check 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma check_1 : check 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma check_2 : check 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma check_3 : check 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma check_4 : check 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma check_5 : check 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma check_6 : check 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma check_7 : check 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma check_8 : check 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma check_9 : check 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma check_10 : check 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma check_11 : check 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma check_12 : check 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma check_13 : check 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma check_14 : check 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma check_15 : check 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma check_16 : check 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma check_17 : check 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma check_18 : check 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma check_19 : check 19 = true := by decide +kernel

private def listed (t : Nat) (s : State) : Prop :=
  ∃ j < count t, ∃ c, codes t j = some c ∧ decode c = s

private lemma everyCheck {t : Nat} (ht : t < 20) : check t = true := by
  interval_cases t
  · exact check_0
  · exact check_1
  · exact check_2
  · exact check_3
  · exact check_4
  · exact check_5
  · exact check_6
  · exact check_7
  · exact check_8
  · exact check_9
  · exact check_10
  · exact check_11
  · exact check_12
  · exact check_13
  · exact check_14
  · exact check_15
  · exact check_16
  · exact check_17
  · exact check_18
  · exact check_19

private lemma listed_start : listed 0 (#[0,1,2,3,4,5,6], #[7,7,7,7,7,7,7]) := by
  refine ⟨0, by decide, _, rfl, ?_⟩
  decide +kernel

private lemma listed_step {t i : Nat} {s r : State} (ht : t < 20) (hi : i < 6)
    (hs : listed t s) (hr : step s i = some r) : listed (t+1) r := by
  rcases hs with ⟨j, hj, c, hc, rfl⟩
  have h := List.all_eq_true.mp (everyCheck ht) j (List.mem_range.mpr hj)
  have h' := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  let k := (successors t j).getD 0 / 512^i % 512
  have he : some r = (codes (t + 1) k).map decode := by
    apply LawfulBEq.eq_of_beq
    simpa [hc, hr, k] using h'
  cases hk : codes (t+1) k with
  | none => simp [hk] at he
  | some q =>
    refine ⟨k, ?_, q, hk, ?_⟩
    · unfold codes at hk
      split at hk
      · contradiction
      · omega
    · simpa [hk] using he.symm

private lemma unlisted_last (s : State) : ¬ listed 20 s := by
  rintro ⟨j, hj, -⟩
  have : j < 0 := hj
  omega

end PolygonSweep

namespace OMA.S_mo_513798

open Function Set

private abbrev Wire := Fin 7
private abbrev Vertex := Fin 21
private abbrev Pair := {ab : Wire × Wire // ab.1 < ab.2}

private lemma pairCard : Fintype.card Pair = 21 := by decide

private def wires (l : Vertex → Wire)
    (hd : ∀ i, l i ≠ l (i + 1)) (i : Vertex) : Pair :=
  ⟨(min (l (i - 1)) (l i), max (l (i - 1)) (l i)), by
    have h := hd (i - 1)
    rw [sub_add_cancel] at h
    exact min_lt_max.mpr h⟩

private def onLine (a b : Wire → ℝ) (p : ℝ × ℝ) (j : Wire) : Prop :=
  p.2 = a j * p.1 + b j

private lemma same_crossing {a b : Wire → ℝ}
    (hab : Injective (fun j => (a j, b j))) {p q : ℝ × ℝ} {j k : Wire} (hjk : j ≠ k)
    (hpj : onLine a b p j) (hpk : onLine a b p k)
    (hqj : onLine a b q j) (hqk : onLine a b q k) : p = q := by
  unfold onLine at *
  have hs : a j ≠ a k := by
    intro he
    apply hjk
    exact hab (Prod.ext he (show b j = b k by rw [he] at hpj; linarith))
  have hx : (a j - a k) * (p.1 - q.1) = 0 := by nlinarith
  have he : p.1 = q.1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr hs))
  exact Prod.ext he (by rw [he] at hpj; linarith)

private lemma on_wires {a b : Wire → ℝ} {v : Vertex → ℝ × ℝ} {l : Vertex → Wire}
    (hp : ∀ i, onLine a b (v i) (l i) ∧ onLine a b (v (i + 1)) (l i))
    (hd : ∀ i, l i ≠ l (i + 1)) (i : Vertex) :
    onLine a b (v i) (wires l hd i).val.1 ∧ onLine a b (v i) (wires l hd i).val.2 := by
  have h := (hp (i - 1)).2
  rw [sub_add_cancel] at h
  simp only [wires]
  rcases le_total (l (i - 1)) (l i) with hh | hh
  · rw [min_eq_left hh, max_eq_right hh]
    exact ⟨h, (hp i).1⟩
  · rw [min_eq_right hh, max_eq_left hh]
    exact ⟨(hp i).1, h⟩

private lemma wires_bijective {a b : Wire → ℝ} {v : Vertex → ℝ × ℝ} {l : Vertex → Wire}
    (hv : Injective v) (hab : Injective (fun j => (a j, b j)))
    (hd : ∀ i, l i ≠ l (i + 1))
    (hp : ∀ i, onLine a b (v i) (l i) ∧ onLine a b (v (i + 1)) (l i)) :
    Bijective (wires l hd) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by rw [pairCard, Fintype.card_fin]⟩
  intro i j hij
  apply hv
  have h₁ := on_wires hp hd i
  have h₂ := on_wires hp hd j
  rw [← hij] at h₂
  exact same_crossing hab (wires l hd i).property.ne h₁.1 h₁.2 h₂.1 h₂.2

private lemma vertex_on_segment_of_between {a b : Wire → ℝ} {p q r : ℝ × ℝ} {j : Wire}
    (hp : onLine a b p j) (hq : onLine a b q j) (hr : onLine a b r j)
    (hpr : p.1 < r.1) (hrq : r.1 < q.1) : r ∈ segment ℝ p q := by
  rw [segment_eq_image]
  let t := (r.1 - p.1) / (q.1 - p.1)
  have hpos : 0 < q.1 - p.1 := sub_pos.mpr (hpr.trans hrq)
  have ht : t ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr hpr.le) hpos.le
    · exact (div_le_iff₀ hpos).mpr (by linarith)
  refine ⟨t, ht, ?_⟩
  have hm : t * (q.1 - p.1) = r.1 - p.1 := div_mul_cancel₀ _ hpos.ne'
  have h₁ : (1 - t) * p.1 + t * q.1 = r.1 := by linarith
  unfold onLine at hp hq hr
  apply Prod.ext
  · exact h₁
  · change (1 - t) * p.2 + t * q.2 = r.2
    rw [hp, hq, hr, ← h₁]
    ring

private lemma no_intervening_vertex {a b : Wire → ℝ} {v : Vertex → ℝ × ℝ} {l : Vertex → Wire}
    (hs : SimplePolygon v)
    (hp : ∀ i, onLine a b (v i) (l i) ∧ onLine a b (v (i + 1)) (l i))
    {i j : Vertex} (hj : onLine a b (v j) (l i)) :
    ¬ ((v i).1 < (v j).1 ∧ (v j).1 < (v (i + 1)).1) ∧
    ¬ ((v (i + 1)).1 < (v j).1 ∧ (v j).1 < (v i).1) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hi, hj'⟩
    have hne : j ≠ i := fun h => hi.ne' (congrArg (fun x => (v x).1) h)
    have hne' : j ≠ i + 1 := fun h => hj'.ne (congrArg (fun x => (v x).1) h)
    exact hs.2.1 i j hne hne' (vertex_on_segment_of_between (hp i).1 (hp i).2 hj hi hj')
  · rintro ⟨hi, hj'⟩
    have hne : j ≠ i := fun h => hj'.ne (congrArg (fun x => (v x).1) h)
    have hne' : j ≠ i + 1 := fun h => hi.ne' (congrArg (fun x => (v x).1) h)
    apply hs.2.1 i j hne hne'
    rw [segment_symm]
    exact vertex_on_segment_of_between (hp i).2 (hp i).1 hj hi hj'


private def shear (d : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  (LinearMap.fst ℝ ℝ ℝ + d • LinearMap.snd ℝ ℝ ℝ).prod (LinearMap.snd ℝ ℝ ℝ)

private lemma shear_apply (d : ℝ) (p : ℝ × ℝ) : shear d p = (p.1 + d * p.2, p.2) := rfl

private lemma shear_inj (d : ℝ) : Injective (shear d) := by
  intro p q h
  have h₂ := congrArg Prod.snd h
  rw [shear_apply, shear_apply] at h₂
  have h₁ : p.1 + d * p.2 = q.1 + d * q.2 := congrArg Prod.fst h
  exact Prod.ext (by rw [h₂] at h₁; linarith) h₂

private lemma shear_simple (d : ℝ) {v : Vertex → ℝ × ℝ} (h : SimplePolygon v) :
    SimplePolygon (shear d ∘ v) := by
  have himage (p q : ℝ × ℝ) : (shear d) '' segment ℝ p q = segment ℝ (shear d p) (shear d q) := by
    simpa only [LinearMap.coe_toAffineMap] using image_segment ℝ (shear d).toAffineMap p q
  refine ⟨(shear_inj d).comp h.1, ?_, ?_⟩
  · intro i j hji hjn hj
    have hm : shear d (v j) ∈ (shear d) '' segment ℝ (v i) (v (cyclicNext i)) := by
      rw [himage]
      exact hj
    obtain ⟨p, hp, hpv⟩ := hm
    exact h.2.1 i j hji hjn ((shear_inj d hpv) ▸ hp)
  · intro i j hne h₁ h₂
    change Disjoint (segment ℝ (shear d (v i)) (shear d (v (cyclicNext i))))
      (segment ℝ (shear d (v j)) (shear d (v (cyclicNext j))))
    rw [← himage, ← himage]
    exact (h.2.2 i j hne h₁ h₂).image (shear_inj d).injOn (subset_univ _) (subset_univ _)

private lemma shear_distinct_x (a : Wire → ℝ) (v : Vertex → ℝ × ℝ) (hv : Injective v) :
    ∃ d : ℝ, (∀ i, 1 + d * a i ≠ 0) ∧ Injective (fun j => (shear d (v j)).1) := by
  let f (i : Wire) := (-1 : ℝ) / a i
  let g (ij : Vertex × Vertex) := ((v ij.2).1 - (v ij.1).1) / ((v ij.1).2 - (v ij.2).2)
  obtain ⟨d, hd⟩ := ((finite_range f).union (finite_range g)).exists_notMem
  refine ⟨d, ?_, ?_⟩
  · intro i hi
    have ha : a i ≠ 0 := by
      intro hz
      simp [hz] at hi
    apply hd
    apply Or.inl
    refine ⟨i, ?_⟩
    exact (div_eq_iff ha).2 (by linarith)
  · intro i j he
    change (v i).1 + d * (v i).2 = (v j).1 + d * (v j).2 at he
    by_cases hy : (v i).2 = (v j).2
    · apply hv
      exact Prod.ext (by rw [hy] at he; linarith) hy
    · exfalso
      apply hd
      apply Or.inr
      refine ⟨(i, j), ?_⟩
      exact (div_eq_iff (sub_ne_zero.mpr hy)).2 (by linarith)

private lemma shear_onLines (d : ℝ) {a b : Wire → ℝ} {v : Vertex → ℝ × ℝ} {l : Vertex → Wire}
    (hh : ∀ i, 1 + d * a i ≠ 0) (h : OnSupportingLines a b v l) :
    OnSupportingLines (fun i => a i / (1+d*a i)) (fun i => b i / (1+d*a i))
      (shear d ∘ v) l := by
  have changeLine (p : ℝ × ℝ) (i : Wire) (hp : onLine a b p i) :
      onLine (fun j => a j / (1+d*a j)) (fun j => b j / (1+d*a j)) (shear d p) i := by
    unfold onLine at *
    rw [shear_apply]
    change p.2 = a i / _ * (p.1 + d * p.2) + b i / _
    rw [div_mul_eq_mul_div, ← add_div, eq_comm]
    apply (div_eq_iff (hh i)).2
    linear_combination -hp
  refine ⟨?_, h.2.1, fun i => ⟨changeLine _ _ (h.2.2 i).1, changeLine _ _ (h.2.2 i).2⟩⟩
  intro i j hij
  have ha : a i = a j := by
    have he := congrArg Prod.fst hij
    dsimp at he
    have he' := (div_eq_div_iff (hh i) (hh j)).mp he
    linear_combination he'
  have hb : b i = b j := by
    have he := congrArg Prod.snd hij
    dsimp at he
    rw [ha] at he
    exact (div_left_inj' (hh j)).mp he
  exact h.1 (Prod.ext ha hb)


private def adjacentOn (l : Vertex → Wire) (i j : Vertex) (w : Wire) : Prop :=
  (j = i + 1 ∧ l i = w) ∨ (i = j + 1 ∧ l j = w)

private lemma neighbors_on {l : Vertex → Wire} (hd : ∀ i, l i ≠ l (i + 1))
    {v : Vertex} :
    adjacentOn l v (v+1) (l v) ∧
    adjacentOn l v (v-1) (l (v-1)) ∧ l v ≠ l (v-1) := by
  refine ⟨Or.inl ⟨rfl,rfl⟩, Or.inr ⟨by simp,rfl⟩, ?_⟩
  have h := hd (v-1)
  rw [sub_add_cancel] at h
  exact h.symm

private lemma adjacency_symm {l : Vertex → Wire} {i j : Vertex} {w : Wire}
    (h : adjacentOn l i j w) : adjacentOn l j i w := h.symm

private lemma side_endpoint {a b : Wire → ℝ} {v : Vertex → ℝ × ℝ} {l : Vertex → Wire}
    (hp : ∀ i, onLine a b (v i) (l i) ∧ onLine a b (v (i + 1)) (l i))
    {i j : Vertex} {w : Wire} (h : adjacentOn l i j w) :
    onLine a b (v i) w ∧ onLine a b (v j) w := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hp i
  · exact (hp j).symm

private lemma adjacent_no_between {a b : Wire → ℝ} {v : Vertex → ℝ × ℝ} {l : Vertex → Wire}
    (hs : SimplePolygon v)
    (hp : ∀ i, onLine a b (v i) (l i) ∧ onLine a b (v (i + 1)) (l i))
    {i j k : Vertex} {w : Wire} (hij : adjacentOn l i j w)
    (hk : onLine a b (v k) w) :
    ¬ ((v i).1 < (v k).1 ∧ (v k).1 < (v j).1) := by
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (no_intervening_vertex hs hp hk).1
  · exact (no_intervening_vertex hs hp hk).2

end OMA.S_mo_513798

namespace OMA.S_mo_513798

open Set Function

private noncomputable def imageOrder {n : ℕ} (f : Fin n → ℝ) (hf : Injective f) :
    Fin n ≃o Set.range f := by
  let e := Equiv.ofInjective f hf
  letI := Fintype.ofEquiv (Fin n) e
  exact Fintype.orderIsoFinOfCardEq _ ((Fintype.card_congr e).symm.trans (Fintype.card_fin n))

private noncomputable def sortedBy {n : ℕ} (f : Fin n → ℝ) (hf : Injective f) : Fin n ≃ Fin n :=
  (imageOrder f hf).toEquiv.trans (Equiv.ofInjective f hf).symm

private lemma sortedBy_value {n : ℕ} (f : Fin n → ℝ) (hf : Injective f) (i : Fin n) :
    f (sortedBy f hf i) = (imageOrder f hf i).val := by
  exact congrArg Subtype.val ((Equiv.ofInjective f hf).apply_symm_apply _)

private lemma sortedBy_lt {n : ℕ} (f : Fin n → ℝ) (hf : Injective f) {i j : Fin n} (h : i < j) :
    f (sortedBy f hf i) < f (sortedBy f hf j) := by
  rw [sortedBy_value f hf i, sortedBy_value f hf j]
  exact (imageOrder f hf).strictMono h

private lemma sortedBy_unique {n : ℕ} (f : Fin n → ℝ) (hf : Injective f)
    (e : Fin n ≃ Fin n) (he : StrictMono (f ∘ e)) : e = sortedBy f hf := by
  have hr (q : Fin n ≃ Fin n) : Set.range (f ∘ q) = Set.range f := q.surjective.range_comp f
  have hm : StrictMono (f ∘ sortedBy f hf) := fun _ _ hh => sortedBy_lt f hf hh
  have h := (he.range_inj hm).mp ((hr e).trans (hr _).symm)
  exact Equiv.ext fun i => hf (congrFun h i)

private lemma unique_intersection {a b : Wire → ℝ} (hab : Injective (fun j => (a j,b j)))
    {i j : Wire} (hij : i ≠ j) {x y : ℝ}
    (hx : a i*x+b i = a j*x+b j) (hy : a i*y+b i = a j*y+b j) : x = y := by
  have he := same_crossing hab hij (p := (x,a i*x+b i)) (q := (y,a i*y+b i))
    rfl hx rfl hy
  exact congrArg Prod.fst he

private lemma crossing_exists {a b : Wire → ℝ} {v : Vertex → ℝ × ℝ} {l : Vertex → Wire}
    (hv : Injective v) (hab : Injective (fun j => (a j,b j)))
    (hd : ∀ k, l k ≠ l (k + 1))
    (hp : ∀ k, onLine a b (v k) (l k) ∧ onLine a b (v (k+1)) (l k))
    {i j : Wire} (hij : i ≠ j) :
    ∃ k : Vertex, onLine a b (v k) i ∧ onLine a b (v k) j := by
  let p : Pair := ⟨(min i j,max i j), min_lt_max.mpr hij⟩
  obtain ⟨k,hk⟩ := (wires_bijective hv hab hd hp).2 p
  have he := on_wires hp hd k
  rw [hk] at he
  change onLine a b (v k) (min i j) ∧ onLine a b (v k) (max i j) at he
  rcases le_total i j with h | h
  · exact ⟨k, by simpa only [min_eq_left h, max_eq_right h] using he⟩
  · exact ⟨k, by simpa only [min_eq_right h, max_eq_left h] using he.symm⟩

private lemma cross_order {a b : Wire → ℝ} {i j : Wire}
    {x y : ℝ} (hxy : x < y)
    (h : a i * x + b i < a j * x + b j)
    (h' : a j * y + b j < a i * y + b i) :
    ∃ z ∈ Ioo x y, a i*z+b i = a j*z+b j := by
  have hd : 0 < a i - a j := by
    by_contra! hn
    have hh := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxy.le) hn
    nlinarith
  let z := (b j - b i) / (a i - a j)
  have hz : z * (a i - a j) = b j - b i := div_mul_cancel₀ _ hd.ne'
  refine ⟨z, ⟨(lt_div_iff₀ hd).mpr ?_, (div_lt_iff₀ hd).mpr ?_⟩, by nlinarith⟩
  · linarith
  · linarith

private lemma order_stable {a b : Wire → ℝ} {i j : Wire} {x y : ℝ}
    (hx : a i*x+b i ≠ a j*x+b j) (hy : a i*y+b i ≠ a j*y+b j)
    (hxy : x < y) (hno : ∀ z ∈ Ioo x y, a i*z+b i ≠ a j*z+b j) :
    a i*x+b i < a j*x+b j ↔ a i*y+b i < a j*y+b j := by
  constructor
  · intro h
    rcases lt_or_gt_of_ne hy with h' | h'
    · exact h'
    · obtain ⟨z,hz,hz'⟩ := cross_order hxy h h'
      exact (hno z hz hz').elim
  · intro h
    rcases lt_or_gt_of_ne hx with h' | h'
    · exact h'
    · obtain ⟨z,hz,hz'⟩ := cross_order hxy h' h
      exact (hno z hz hz'.symm).elim

private lemma ascending_before {a b : Wire → ℝ} {i j : Wire} {x y z : ℝ}
    (hx : x < z) (hy : y < z) (hz : a i*z+b i = a j*z+b j) :
    a i*x+b i < a j*x+b j ↔ a i*y+b i < a j*y+b j := by
  have h₁ : (a i*x+b i) - (a j*x+b j) = (a i-a j)*(x-z) := by
    linear_combination hz
  have h₂ : (a i*y+b i) - (a j*y+b j) = (a i-a j)*(y-z) := by
    linear_combination hz
  have hxy (t : ℝ) (ht : t < z) : (a i-a j)*(t-z) < 0 ↔ 0 < a i-a j := by
    rw [mul_neg_iff]
    exact ⟨fun hr => hr.elim (fun h => h.1) (fun h => ((sub_neg.mpr ht).not_gt h.2).elim),
      fun h => Or.inl ⟨h, sub_neg.mpr ht⟩⟩
  have hxa : (a i*x+b i < a j*x+b j) ↔ 0 < a i-a j :=
    (sub_neg.symm.trans (h₁ ▸ hxy x hx))
  have hya : (a i*y+b i < a j*y+b j) ↔ 0 < a i-a j :=
    (sub_neg.symm.trans (h₂ ▸ hxy y hy))
  exact hxa.trans hya.symm

private lemma swap_mono_except :
    ∀ i j x y : Wire, i.val+1 = j.val → x < y → (x ≠ i ∨ y ≠ j) →
      Equiv.swap i j x < Equiv.swap i j y := by decide

set_option maxHeartbeats 800000 in
private lemma swap_order {f g : Wire → ℝ} (hf : Injective f) (hg : Injective g) {a b : Wire}
    (hab : f a < f b) (hab' : g b < g a)
    (hstable : ∀ x y, (x ≠ a ∨ y ≠ b) → (x ≠ b ∨ y ≠ a) → (f x < f y ↔ g x < g y)) :
    ∃ i j : Wire, i.val+1 = j.val ∧ sortedBy f hf i = a ∧ sortedBy f hf j = b ∧
      sortedBy g hg = (Equiv.swap i j).trans (sortedBy f hf) := by
  let s := sortedBy f hf
  let i := s.symm a
  let j := s.symm b
  have ha : s i = a := s.apply_symm_apply a
  have hb : s j = b := s.apply_symm_apply b
  have hm : StrictMono (f ∘ s) := fun _ _ h => sortedBy_lt f hf h
  have hij : i < j := hm.lt_iff_lt.mp (by change f (s i) < f (s j); rwa [ha, hb])
  have hpair : i.val + 1 = j.val := by
    by_contra hn
    have hlt : i.val < j.val := hij
    let k : Wire := ⟨i.val+1, by have hj := j.isLt; omega⟩
    have hik : i < k := show i.val < i.val+1 by omega
    have hkj : k < j := show i.val+1 < j.val by omega
    have hka : s k ≠ a := fun h => hik.ne (s.injective (ha.trans h.symm))
    have hkb : s k ≠ b := fun h => hkj.ne (s.injective (h.trans hb.symm))
    have hs₁ : f a < f (s k) := by simpa only [Function.comp_apply, ha] using hm hik
    have hs₂ : f (s k) < f b := by simpa only [Function.comp_apply, hb] using hm hkj
    have h₁ := (hstable a (s k) (Or.inr hkb) (Or.inl (fun h => hab.ne (congrArg f h)))).mp hs₁
    have h₂ := (hstable (s k) b (Or.inl hka) (Or.inl hkb)).mp hs₂
    exact lt_asymm hab' (h₁.trans h₂)
  refine ⟨i,j,hpair,ha,hb,(sortedBy_unique _ hg _ ?_).symm⟩
  intro x y hxy
  change g (s (Equiv.swap i j x)) < g (s (Equiv.swap i j y))
  by_cases hspecial : x=i ∧ y=j
  · simpa [hspecial.1, hspecial.2, ha, hb] using hab'
  have hord := swap_mono_except i j x y hpair hxy (by simpa only [not_and_or] using hspecial)
  have cancel (x t : Wire) (h : Equiv.swap i j x = t) : x = Equiv.swap i j t := by
    simpa using congrArg (Equiv.swap i j) h
  have hneq₁ : s (Equiv.swap i j x) ≠ a ∨ s (Equiv.swap i j y) ≠ b := by
    by_contra! hc
    have hxj : x = j := by simpa using cancel x i (s.injective (hc.1.trans ha.symm))
    have hyi : y = i := by simpa using cancel y j (s.injective (hc.2.trans hb.symm))
    exact (not_lt_of_ge hij.le) (hxj ▸ hyi ▸ hxy)
  have hneq₂ : s (Equiv.swap i j x) ≠ b ∨ s (Equiv.swap i j y) ≠ a := by
    by_contra! hc
    have hxi : x = i := by simpa using cancel x j (s.injective (hc.1.trans hb.symm))
    have hyj : y = j := by simpa using cancel y i (s.injective (hc.2.trans ha.symm))
    exact hspecial ⟨hxi,hyj⟩
  exact (hstable _ _ hneq₁ hneq₂).mp (hm hord)

end OMA.S_mo_513798

namespace OMA.S_mo_513798

open Set Function

private noncomputable def cut (x : Vertex → ℝ) (hx : Injective x) (k : Vertex) : ℝ :=
  let s := sortedBy x hx
  if hk : k.val = 0 then x (s k) - 1 else
    (x (s ⟨k.val - 1, by have h := k.isLt; omega⟩) + x (s k)) / 2

private lemma cut_bounds (x : Vertex → ℝ) (hx : Injective x) (k : Vertex) :
    cut x hx k < x (sortedBy x hx k) ∧
    ∀ j < k, x (sortedBy x hx j) < cut x hx k := by
  let s := sortedBy x hx
  unfold cut
  split
  · rename_i h₀
    refine ⟨by linarith, fun j hj => ?_⟩
    have ht : j.val < k.val := hj
    omega
  · rename_i h₀
    let p : Vertex := ⟨k.val - 1, by have h := k.isLt; omega⟩
    have hpk : p < k := show k.val - 1 < k.val by omega
    have hsmall := sortedBy_lt x hx hpk
    refine ⟨by linarith, fun j hj => ?_⟩
    have hjp : j ≤ p := show j.val ≤ k.val - 1 by have h : j.val < k.val := hj; omega
    have hmono : StrictMono (x ∘ s) := fun _ _ h => sortedBy_lt x hx h
    have hle := hmono.monotone hjp
    change x (s j) ≤ x (s p) at hle
    linarith

private lemma vertex_lt_cut (x : Vertex → ℝ) (hx : Injective x) (k j : Vertex) :
    x j < cut x hx k ↔ ((sortedBy x hx).symm j) < k := by
  let s := sortedBy x hx
  have hs : j = s (s.symm j) := (s.apply_symm_apply j).symm
  have hmono : StrictMono (x ∘ s) := fun _ _ h => sortedBy_lt x hx h
  have hb := cut_bounds x hx k
  constructor
  · intro h
    by_contra! hn
    have hle : x (s k) ≤ x j := by
      change k ≤ s.symm j at hn
      simpa only [Function.comp_apply, s.apply_symm_apply] using hmono.monotone hn
    exact (not_lt_of_ge (le_trans hb.1.le hle)) h
  · intro h
    rw [hs]
    exact hb.2 _ h

private lemma cut_lt_vertex (x : Vertex → ℝ) (hx : Injective x) (k j : Vertex) :
    cut x hx k < x j ↔ k ≤ ((sortedBy x hx).symm j) := by
  let s := sortedBy x hx
  have hmono : StrictMono (x ∘ s) := fun _ _ h => sortedBy_lt x hx h
  have hb := cut_bounds x hx k
  constructor
  · intro h
    by_contra! hn
    exact (not_lt_of_ge ((vertex_lt_cut x hx k j).2 hn).le) h
  · intro h
    have hle : x (s k) ≤ x j := by
      change k ≤ s.symm j at h
      simpa only [Function.comp_apply, s.apply_symm_apply] using hmono.monotone h
    exact hb.1.trans_le hle

private lemma no_intermediate_events (x : Vertex → ℝ) (hx : Injective x)
    (k : Vertex) (hk : k.val + 1 < 21) (v : Vertex)
    (hl : cut x hx k < x v) (hr : x v < cut x hx (k+1)) :
    v = sortedBy x hx k := by
  have h₁ := (cut_lt_vertex x hx k v).mp hl
  have h₂ := (vertex_lt_cut x hx (k+1) v).mp hr
  have hk' : (k+1 : Vertex).val = k.val+1 := by rw [Fin.val_add]; exact Nat.mod_eq_of_lt hk
  have h₁' : k.val ≤ ((sortedBy x hx).symm v).val := h₁
  have h₂' : ((sortedBy x hx).symm v).val < (k+1 : Vertex).val := h₂
  have he : (sortedBy x hx).symm v = k := Fin.ext (by omega)
  exact ((sortedBy x hx).symm_apply_eq).mp he

end OMA.S_mo_513798

namespace OMA.S_mo_513798

open Function Set

private def frontier (P : Set Vertex) (l : Vertex → Wire) (w : Wire) (p : Vertex) : Prop :=
  p ∈ P ∧ ∃ q ∉ P, adjacentOn l p q w

private noncomputable def endAt (P : Set Vertex) (l : Vertex → Wire) (w : Wire) : Option Vertex := by
  classical
  exact if h : ∃ p, frontier P l w p then some h.choose else none

private lemma endAt_none {P : Set Vertex} {l : Vertex → Wire} {w : Wire} :
    endAt P l w = none ↔ ∀ p, ¬ frontier P l w p := by
  classical
  unfold endAt
  by_cases h : ∃ p, frontier P l w p <;> simp [h, not_exists.mp]

private lemma endAt_of_frontier {P : Set Vertex} {l : Vertex → Wire} {w : Wire} {p : Vertex}
    (huniq : ∀ q, frontier P l w q → q=p) (hp : frontier P l w p) :
    endAt P l w=some p := by
  classical
  have h : ∃ q, frontier P l w q := ⟨p,hp⟩
  unfold endAt
  rw [dif_pos h, huniq _ h.choose_spec]

private lemma other_frontier {P : Set Vertex} {l : Vertex → Wire} {w : Wire} {x : Vertex}
    (hnot : ∀ y, ¬ adjacentOn l x y w) (p : Vertex) :
    frontier (insert x P) l w p ↔ frontier P l w p := by
  constructor
  · rintro ⟨hp,q,hq,hpq⟩
    refine ⟨?_,q,fun h => hq (Or.inr h),hpq⟩
    rcases hp with rfl | hp
    · exact (hnot _ hpq).elim
    · exact hp
  · rintro ⟨hp,q,hq,hpq⟩
    refine ⟨Or.inr hp,q,?_,hpq⟩
    rintro (rfl | h)
    · exact hnot _ (adjacency_symm hpq)
    · exact hq h

private lemma frontier_before_event {a b : Wire → ℝ} {v : Vertex → ℝ × ℝ} {l : Vertex → Wire}
    (hs : SimplePolygon v)
    (hp : ∀ i, onLine a b (v i) (l i) ∧ onLine a b (v (i + 1)) (l i))
    {P : Set Vertex} {w : Wire} {x p : Vertex} (hx : x∉P) (hline : onLine a b (v x) w)
    (hleft : ∀ y∈P, (v y).1 < (v x).1)
    (hright : ∀ y∉insert x P, (v x).1 < (v y).1) :
    frontier P l w p ↔ p∈P ∧ adjacentOn l p x w := by
  constructor
  · rintro ⟨hp',q,hq,hpq⟩
    by_cases hqx : q=x
    · exact ⟨hp',hqx ▸ hpq⟩
    · have hq' : q∉insert x P := fun h => h.elim hqx hq
      exact (adjacent_no_between hs hp hpq hline ⟨hleft p hp',hright q hq'⟩).elim
  · rintro ⟨hp',hpx⟩
    exact ⟨hp',x,hx,hpx⟩

private lemma frontier_after_event {a b : Wire → ℝ} {v : Vertex → ℝ × ℝ} {l : Vertex → Wire}
    (hs : SimplePolygon v)
    (hp : ∀ i, onLine a b (v i) (l i) ∧ onLine a b (v (i + 1)) (l i))
    {P : Set Vertex} {w : Wire} {x p : Vertex} (hline : onLine a b (v x) w)
    (hleft : ∀ y∈P, (v y).1 < (v x).1)
    (hright : ∀ y∉insert x P, (v x).1 < (v y).1) :
    frontier (insert x P) l w p ↔ p=x ∧ ∃ q∉insert x P, adjacentOn l x q w := by
  constructor
  · rintro ⟨(rfl|hp'),q,hq,hpq⟩
    · exact ⟨rfl,q,hq,hpq⟩
    · exact (adjacent_no_between hs hp hpq hline ⟨hleft p hp',hright q hq⟩).elim
  · rintro ⟨rfl,q,hq,hxq⟩
    exact ⟨Or.inl rfl,q,hq,hxq⟩

private lemma unique_neighbor {l : Vertex → Wire} (hd : ∀ i, l i ≠ l (i+1))
    {x p q : Vertex} {w : Wire} (h₁ : adjacentOn l x p w) (h₂ : adjacentOn l x q w) :
    p=q := by
  rcases h₁ with ⟨rfl,hl⟩ | ⟨hp,hl⟩ <;> rcases h₂ with ⟨rfl,hl'⟩ | ⟨hq,hl'⟩
  · rfl
  · exact (hd q (hl'.trans (hq ▸ hl.symm))).elim
  · exact (hd p (hl.trans (hp ▸ hl'.symm))).elim
  · exact add_right_cancel (hp.symm.trans hq)

private lemma incident_ends {a b : Wire → ℝ} {v : Vertex → ℝ × ℝ} {l : Vertex → Wire}
    (hs : SimplePolygon v) (hd : ∀ i, l i ≠ l (i + 1))
    (hp : ∀ i, onLine a b (v i) (l i) ∧ onLine a b (v (i + 1)) (l i))
    {P : Set Vertex} {w : Wire} {x y : Vertex} (hx : x∉P) (hxy : x ≠ y)
    (hxyw : adjacentOn l x y w)
    (hleft : ∀ z∈P, (v z).1 < (v x).1)
    (hright : ∀ z∉insert x P, (v x).1 < (v z).1) :
    (by
      classical
      exact (endAt P l w = if y∈P then some y else none) ∧
        (endAt (insert x P) l w = if y∈P then none else some x)) := by
  classical
  have hxline := (side_endpoint hp hxyw).1
  have hb (p : Vertex) := frontier_before_event (p := p) hs hp hx hxline hleft hright
  have ha (p : Vertex) := frontier_after_event (p := p) hs hp hxline hleft hright
  by_cases hy : y∈P
  · simp only [hy, if_true]
    refine ⟨endAt_of_frontier (fun p hf => unique_neighbor hd (adjacency_symm ((hb _).mp hf).2) hxyw)
        ((hb _).mpr ⟨hy, adjacency_symm hxyw⟩), endAt_none.mpr ?_⟩
    intro p hf
    obtain ⟨_,q,hq,hxq⟩ := (ha _).mp hf
    exact hq (Or.inr ((unique_neighbor hd hxyw hxq) ▸ hy))
  · simp only [hy, if_false]
    refine ⟨endAt_none.mpr ?_, endAt_of_frontier (fun p hf => ((ha _).mp hf).1)
      ((ha _).mpr ⟨rfl,y,fun h => h.elim hxy.symm hy,hxyw⟩)⟩
    intro p hf
    obtain ⟨hp',hpx⟩ := (hb _).mp hf
    exact hy ((unique_neighbor hd (adjacency_symm hpx) hxyw) ▸ hp')

end OMA.S_mo_513798

namespace OMA.S_mo_513798

open Function Set

private lemma only_incident {a b : Wire → ℝ} {v : Vertex → ℝ × ℝ} {l : Vertex → Wire}
    (hv : Injective v) (hab : Injective (fun w => (a w,b w)))
    (hd : ∀ k, l k ≠ l (k+1))
    (hp : ∀ k, onLine a b (v k) (l k) ∧ onLine a b (v (k+1)) (l k))
    {x : Vertex} {w : Wire} (hw : onLine a b (v x) w) : w = l (x-1) ∨ w = l x := by
  by_cases h : w = l x
  · exact Or.inr h
  let p : Pair := ⟨(min w (l x),max w (l x)), min_lt_max.mpr h⟩
  obtain ⟨k,hk⟩ := (wires_bijective hv hab hd hp).2 p
  have he := on_wires hp hd k
  rw [hk] at he
  change onLine a b (v k) (min w (l x)) ∧ onLine a b (v k) (max w (l x)) at he
  have hpair : onLine a b (v k) w ∧ onLine a b (v k) (l x) := by
    rcases le_total w (l x) with h | h
    · simpa only [min_eq_left h, max_eq_right h] using he
    · simpa only [min_eq_right h, max_eq_left h] using he.symm
  have hkx := hv (same_crossing hab h hpair.1 hpair.2 hw (hp x).1)
  subst k
  have hl : w = (wires l hd x).val.1 ∨ w = (wires l hd x).val.2 := by
    rw [hk]
    change w = min w (l x) ∨ w = max w (l x)
    rcases le_total w (l x) with h | h
    · exact Or.inl (min_eq_left h).symm
    · exact Or.inr (max_eq_left h).symm
  have hmin := min_choice (l (x-1)) (l x)
  have hmax := max_choice (l (x-1)) (l x)
  exact hl.elim (fun h => h.symm ▸ hmin) (fun h => h.symm ▸ hmax)

private def heights (a b : Wire → ℝ) (t : ℝ) (w : Wire) : ℝ :=
  a w*t+b w

private lemma heights_injective {a b : Wire → ℝ} {v : Vertex → ℝ × ℝ} {l : Vertex → Wire}
    (hv : Injective v) (hab : Injective (fun w => (a w,b w)))
    (hd : ∀ k, l k ≠ l (k+1))
    (hp : ∀ k, onLine a b (v k) (l k) ∧ onLine a b (v (k+1)) (l k))
    {t : ℝ} (ht : ∀ k, (v k).1 ≠ t) : Injective (heights a b t) := by
  intro i j hij
  by_contra hn
  obtain ⟨k,hki,hkj⟩ := crossing_exists hv hab hd hp hn
  exact ht k (unique_intersection hab hn (hki.symm.trans hkj) hij)

private lemma crossing_flips {a b : Wire → ℝ} {i j : Wire} {s t z : ℝ}
    (hs : s < z) (ht : z < t) (hz : heights a b z i = heights a b z j)
    (hi : heights a b s i < heights a b s j) : heights a b t j < heights a b t i := by
  change a i*z+b i = a j*z+b j at hz
  change a i*s+b i < a j*s+b j at hi
  change a j*t+b j < a i*t+b i
  have h₁ : (a i*s+b i) - (a j*s+b j) = (a i-a j)*(s-z) := by linear_combination hz
  have h₂ : (a i*t+b i) - (a j*t+b j) = (a i-a j)*(t-z) := by linear_combination hz
  have hh : (a i-a j)*(s-z) < 0 := h₁ ▸ sub_neg.mpr hi
  have ha : 0 < a i-a j := by
    rcases mul_neg_iff.mp hh with h | h
    · exact h.1
    · exact ((sub_neg.mpr hs).not_gt h.2).elim
  exact sub_pos.mp (h₂.symm ▸ mul_pos ha (sub_pos.mpr ht))

private lemma cut_ne (x : Vertex → ℝ) (hx : Injective x) (k j : Vertex) :
    x j ≠ cut x hx k := by
  rcases lt_or_ge ((sortedBy x hx).symm j) k with h | h
  · exact ((vertex_lt_cut x hx k j).mpr h).ne
  · exact ((cut_lt_vertex x hx k j).mpr h).ne'

private lemma cut_insert (x : Vertex → ℝ) (hx : Injective x) (k : Vertex) (hk : k.val+1 < 21) :
    {v | x v < cut x hx (k+1)} = insert (sortedBy x hx k) {v | x v < cut x hx k} := by
  ext v
  change x v < cut x hx (k+1) ↔ v = sortedBy x hx k ∨ x v < cut x hx k
  rw [vertex_lt_cut, vertex_lt_cut, ← (sortedBy x hx).symm_apply_eq]
  have hk' : (k+1 : Vertex).val = k.val+1 := by rw [Fin.val_add]; exact Nat.mod_eq_of_lt hk
  rw [Fin.lt_def, Fin.lt_def, hk', Fin.ext_iff]
  omega

private lemma swap_at_event {a b : Wire → ℝ} {v : Vertex → ℝ × ℝ} {l : Vertex → Wire}
    (hv : Injective v) (hab : Injective (fun w => (a w,b w)))
    (hd : ∀ k, l k ≠ l (k+1))
    (hp : ∀ k, onLine a b (v k) (l k) ∧ onLine a b (v (k+1)) (l k))
    (hx : Injective (fun j => (v j).1)) (k : Vertex) (hk : k.val+1 < 21) :
    let x := fun j => (v j).1
    let z := sortedBy x hx k
    let F (m : Vertex) := heights a b (cut x hx m)
    let order (m : Vertex) := sortedBy (F m) (heights_injective hv hab hd hp (cut_ne x hx m))
    ∃ i j : Wire, i.val + 1 = j.val ∧
      (((order k) i = l (z-1) ∧ (order k) j = l z) ∨
       ((order k) i = l z ∧ (order k) j = l (z-1))) ∧
      ((order 0).symm ((order k) i)) < ((order 0).symm ((order k) j)) ∧
      order (k+1) = (Equiv.swap i j).trans (order k) := by
  dsimp only
  let x : Vertex → ℝ := fun j => (v j).1
  let z := sortedBy x hx k
  let F (m : Vertex) := heights a b (cut x hx m)
  let hF (m : Vertex) : Injective (F m) := heights_injective hv hab hd hp (cut_ne x hx m)
  let order (m : Vertex) := sortedBy (F m) (hF m)
  have hleft : cut x hx k < x z := (cut_bounds x hx k).1
  have hk' : (k+1 : Vertex).val = k.val+1 := by rw [Fin.val_add]; exact Nat.mod_eq_of_lt hk
  have hright : x z < cut x hx (k+1) := (cut_bounds x hx _).2 k (show k.val < (k+1 : Vertex).val by omega)
  have hzero : cut x hx 0 < x z := (cut_lt_vertex x hx 0 z).2 (Fin.zero_le _)
  have hmain {u w : Wire} (hu : onLine a b (v z) u) (hw : onLine a b (v z) w)
      (huw : u = l (z-1) ∧ w = l z ∨ u = l z ∧ w = l (z-1))
      (hpre : F k u < F k w) :
      ∃ i j : Wire, i.val+1 = j.val ∧
        ((order k i = l (z-1) ∧ order k j = l z) ∨ (order k i = l z ∧ order k j = l (z-1))) ∧
        (order 0).symm (order k i) < (order 0).symm (order k j) ∧
        order (k+1) = (Equiv.swap i j).trans (order k) := by
    have he : heights a b (x z) u = heights a b (x z) w := hu.symm.trans hw
    have hpost : F (k+1) w < F (k+1) u := crossing_flips hleft hright he hpre
    have hstable (r s : Wire) (h : r ≠ u ∨ s ≠ w) (h' : r ≠ w ∨ s ≠ u) :
        F k r < F k s ↔ F (k+1) r < F (k+1) s := by
      by_cases hrs : r=s
      · simp [hrs]
      refine order_stable (fun hh => hrs (hF k hh)) (fun hh => hrs (hF (k+1) hh))
        (hleft.trans hright) (fun t ht ht' => ?_)
      obtain ⟨p,hp₁,hp₂⟩ := crossing_exists hv hab hd hp hrs
      have hp' : x p = t := unique_intersection hab hrs (hp₁.symm.trans hp₂) ht'
      have hpz := no_intermediate_events x hx k hk p (hp'.symm ▸ ht.1) (hp'.symm ▸ ht.2)
      subst p
      have hr' := only_incident hv hab hd hp hp₁
      have hs' := only_incident hv hab hd hp hp₂
      rcases huw with ⟨hu',hw'⟩ | ⟨hu',hw'⟩
      all_goals
        rw [← hu', ← hw'] at hr' hs'
        rcases hr' with rfl | rfl <;> rcases hs' with rfl | rfl <;> simp_all
    obtain ⟨i,j,hij,hi,hj,heq⟩ := swap_order (hF k) (hF (k+1)) hpre hpost hstable
    refine ⟨i,j,hij,?_,?_,heq⟩
    · simpa only [show order k i = u from hi, show order k j = w from hj] using huw
    · have hinit : F 0 u < F 0 w := (ascending_before hleft hzero he).1 hpre
      rw [show order k i = u from hi, show order k j = w from hj]
      have hm : StrictMono (F 0 ∘ order 0) := fun _ _ h => sortedBy_lt _ _ h
      apply hm.lt_iff_lt.mp
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hinit
  have hprev : onLine a b (v z) (l (z-1)) := by simpa using (hp (z-1)).2
  have hcurr := (hp z).1
  have hne := (neighbors_on hd (v := z)).2.2
  rcases lt_or_gt_of_ne (fun h => hne.symm (hF k h)) with h | h
  · exact hmain hprev hcurr (Or.inl ⟨rfl,rfl⟩) h
  · exact hmain hcurr hprev (Or.inr ⟨rfl,rfl⟩) h

end OMA.S_mo_513798

namespace PolygonCycle

open Set

abbrev Vertex := Fin 21

def samePath (P : Set Vertex) (a b : Vertex) : Prop :=
  ∀ f : Vertex → Prop, (∀ i, i ∈ P → i + 1 ∈ P → (f i ↔ f (i+1))) → (f a ↔ f b)

lemma samePath_refl (P : Set Vertex) (a : Vertex) : samePath P a a :=
  fun _ _ => Iff.rfl

lemma samePath_symm {P : Set Vertex} {a b : Vertex} (h : samePath P a b) :
    samePath P b a := fun _ hf => (h _ hf).symm

lemma samePath_trans {P : Set Vertex} {a b c : Vertex}
    (h₁ : samePath P a b) (h₂ : samePath P b c) : samePath P a c :=
  fun _ hf => (h₁ _ hf).trans (h₂ _ hf)

lemma samePath_mono {P Q : Set Vertex} {a b : Vertex} (h : samePath P a b) (hle : P ⊆ Q) :
    samePath Q a b := fun _ hf => h _ (fun i hi hj => hf i (hle hi) (hle hj))

lemma samePath_edge {P : Set Vertex} {a : Vertex} (ha : a ∈ P) (hb : a+1 ∈ P) :
    samePath P a (a+1) := fun _ hf => hf a ha hb

lemma rank_succ (k i : Vertex) (hi : i+1 ≠ k) :
    ((i+1-k : Vertex)).val = ((i-k : Vertex)).val + 1 := by
  have hval : (i+1-k : Vertex).val = ((i-k : Vertex).val + 1) % 21 := by
    rw [show (i+1-k : Vertex) = i-k+1 by abel, Fin.val_add]
    rfl
  rw [hval]
  have ht : (i-k : Vertex).val < 21 := (i-k : Vertex).isLt
  by_cases hlt : (i-k : Vertex).val + 1 < 21
  · exact Nat.mod_eq_of_lt hlt
  have he : (i-k : Vertex).val + 1 = 21 := by omega
  have hz : (i+1-k : Vertex) = 0 := Fin.ext (by rw [hval, he]; decide)
  exact (hi (sub_eq_zero.mp hz)).elim

lemma no_closed_path {P : Set Vertex} {x k : Vertex} (hx : x ∉ P) (hk : k ∉ P)
    (hkx : x ≠ k) (_hprev : x-1 ∈ P) (hnxt : x+1 ∈ P) :
    ¬ samePath P (x-1) (x+1) := by
  intro h
  let f (i : Vertex) := ((i-k : Vertex)).val < ((x-k : Vertex)).val
  have hf (i : Vertex) (hi : i ∈ P) (hj : i+1 ∈ P) : f i ↔ f (i+1) := by
    have his : i+1 ≠ k := fun he => hk (he ▸ hj)
    have hr := rank_succ k i his
    have hne : ((i+1-k : Vertex)).val ≠ ((x-k : Vertex)).val := by
      intro he
      have hh : (i+1-k : Vertex) = x-k := Fin.ext he
      have hh' : i+1 = x := by simpa using congrArg (fun j : Vertex => j+k) hh
      exact hx (hh' ▸ hj)
    unfold f
    omega
  have hleft := rank_succ k (x-1) (by simpa using hkx)
  have hright := rank_succ k x (fun h => hk (h ▸ hnxt))
  simp only [sub_add_cancel] at hleft
  have hpq := h f hf
  unfold f at hpq
  omega

end PolygonCycle

namespace PolygonMatching

open Set PolygonCycle

abbrev Ends := Nat → Option Vertex

def matched (P : Set Vertex) (m : Nat → Nat) (e : Ends) : Prop :=
  ∀ i, i < 7 →
    (m i = 7 ∧ e i = none) ∨
    (m i < 7 ∧ m i ≠ i ∧ m (m i) = i ∧
      ∃ u v, e i = some u ∧ e (m i) = some v ∧
        u ∈ P ∧ v ∈ P ∧ samePath P u v)

def endsAfter (e : Ends) (i : Nat) (x : Vertex) : Ends :=
  fun k =>
    if k = i then if (e (i+1)).isNone then some x else none
    else if k = i+1 then if (e i).isNone then some x else none
    else e k

lemma path_to_new {P : Set Vertex} {u x : Vertex} (hu : u ∈ P) (h : u = x-1 ∨ u = x+1) :
    samePath (insert x P) u x := by
  rcases h with rfl | rfl
  · have h₁ : x-1 ∈ insert x P := Or.inr hu
    have h₂ : (x-1)+1 ∈ insert x P := by simp
    simpa using samePath_edge h₁ h₂
  · exact samePath_symm (samePath_edge (by simp) (Or.inr hu))

lemma cannot_close {P : Set Vertex} {m : Nat → Nat} {e : Ends} {i : Nat} {x z : Vertex}
    (h : matched P m e) (hi : i+1 < 7) (hx : x ∉ P) (hz : z ∉ P) (hxz : x ≠ z)
    (hEnds : ∀ u v, e i = some u → e (i+1) = some v →
      (u = x-1 ∧ v = x+1) ∨ (u = x+1 ∧ v = x-1)) : m i ≠ i+1 := by
  intro he
  rcases h i (by omega) with ⟨hh, _⟩ | ⟨_, _, _, u, v, hu, hv, huP, hvP, huv⟩
  · omega
  rw [he] at hv
  rcases hEnds u v hu hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact no_closed_path hx hz hxz huP hvP huv
  · exact no_closed_path hx hz hxz hvP huP (samePath_symm huv)


lemma matched_mono {P Q : Set Vertex} {m : Nat → Nat} {e : Ends}
    (h : matched P m e) (hle : P ⊆ Q) : matched Q m e := by
  intro i hi
  rcases h i hi with h | ⟨h₁,h₂,h₃,x,y,hx,hy,hxP,hyP,hxy⟩
  · exact Or.inl h
  · exact Or.inr ⟨h₁,h₂,h₃,x,y,hx,hy,hle hxP,hle hyP,samePath_mono hxy hle⟩

lemma matched_none {P : Set Vertex} {m : Nat → Nat} {e : Ends}
    (h : matched P m e) {i : Nat} (hi : i < 7) : e i = none ↔ m i = 7 := by
  rcases h i hi with ⟨hm,he⟩ | ⟨hm,_,_,x,y,hx,hy,_⟩
  · simp [hm,he]
  · simp [hx, ne_of_lt hm]

lemma matched_add_pair {P : Set Vertex} {m : Nat → Nat} {e : Ends}
    (h : matched P m e) {i j : Nat} (hi : i < 7) (hj : j < 7) (hij : i ≠ j)
    (hu : e i = none) (hv : e j = none) (x : Vertex) :
    matched (insert x P) (fun k => if k=i then j else if k=j then i else m k)
      (fun k => if k=i ∨ k=j then some x else e k) := by
  let Q := insert x P
  let m' (k : Nat) := if k=i then j else if k=j then i else m k
  let e' (k : Nat) := if k=i ∨ k=j then some x else e k
  change matched Q m' e'
  have hQ := matched_mono h (subset_insert x P)
  have hmi := (matched_none h hi).1 hu
  have hmj := (matched_none h hj).1 hv
  intro k hk
  by_cases hki : k=i
  · subst k
    refine Or.inr ⟨by simpa [m'] using hj, by simpa [m'] using hij.symm, by simp [m',hij.symm], x,x,?_,?_,?_,?_,?_⟩
    · simp [e']
    · simp [m',e']
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact samePath_refl Q x
  by_cases hkj : k=j
  · subst k
    refine Or.inr ⟨by simpa [m',hij.symm] using hi, by simpa [m',hij.symm] using hij, by simp [m',hij.symm], x,x,?_,?_,?_,?_,?_⟩
    · simp [e']
    · simp [m',e',hij.symm]
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact samePath_refl Q x
  · rcases hQ k hk with ⟨hm,he⟩ | ⟨hm,hn,hinv,u,v,hu',hv',huQ,hvQ,hh⟩
    · exact Or.inl ⟨by simpa [m',hki,hkj] using hm, by simpa [e',hki,hkj] using he⟩
    · have h₁ : m k ≠ i := fun he => by rw [he, hmi] at hinv; omega
      have h₂ : m k ≠ j := fun he => by rw [he, hmj] at hinv; omega
      simpa only [m', e', hki, hkj, h₁, h₂, false_or, if_false] using
        (show (m k=7 ∧ e k=none) ∨ (m k<7 ∧ m k≠k ∧ m (m k)=k ∧
          ∃ u v, e k=some u ∧ e (m k)=some v ∧ u∈Q ∧ v∈Q ∧ samePath Q u v) from
          Or.inr ⟨hm,hn,hinv,u,v,hu',hv',huQ,hvQ,hh⟩)

lemma matched_move {P : Set Vertex} {m : Nat → Nat} {e : Ends}
    (h : matched P m e) {i : Nat} (_hi : i < 7) {u x : Vertex}
    (he : e i = some u) (hin : u = x-1 ∨ u = x+1) :
    matched (insert x P) m (fun k => if k=i then some x else e k) := by
  intro k hk
  rcases h k hk with ⟨h₁,h₂⟩ | ⟨h₁,h₂,h₃,v,w,hv,hw,hvP,hwP,hvw⟩
  · have hne : k ≠ i := fun hki => by rw [hki, he] at h₂; contradiction
    exact Or.inl ⟨h₁, by simp [hne,h₂]⟩
  · refine Or.inr ⟨h₁,h₂,h₃,?_⟩
    have hnew := samePath_mono hvw (subset_insert x P)
    by_cases hki : k=i
    · subst k
      have hmv : m i ≠ i := h₂
      have heq : v = u := Option.some.inj (hv.symm.trans he)
      have hp := path_to_new hvP (heq.symm ▸ hin)
      exact ⟨x,w,by simp,by simp [hmv,hw],Or.inl rfl,Or.inr hwP,
        samePath_trans (samePath_symm hp) hnew⟩
    by_cases hmi : m k=i
    · have hm : w=u := Option.some.inj ((hmi ▸ hw).symm.trans he)
      have hp := path_to_new hwP (hm.symm ▸ hin)
      exact ⟨v,x,by simp [hki,hv],by simp [hmi],Or.inr hvP,Or.inl rfl,samePath_trans hnew hp⟩
    · exact ⟨v,w,by simp [hki,hv],by simp [hmi,hw],Or.inr hvP,Or.inr hwP,hnew⟩


lemma matched_join {P : Set Vertex} {m : Nat → Nat} {e : Ends}
    (h : matched P m e) {i j : Nat} (hi : i < 7) (hj : j < 7) (hij : i ≠ j)
    (hn : m i ≠ j) {u v x : Vertex} (he₁ : e i = some u) (he₂ : e j = some v)
    (hu : u = x-1 ∨ u = x+1) (hv : v = x-1 ∨ v = x+1) :
    matched (insert x P)
      (fun k => if k=i ∨ k=j then 7 else if k=m i then m j else if k=m j then m i else m k)
      (fun k => if k=i ∨ k=j then none else e k) := by
  let Q := insert x P
  let a := m i
  let b := m j
  let m' (k : Nat) := if k=i ∨ k=j then 7 else if k=a then b else if k=b then a else m k
  let e' (k : Nat) := if k=i ∨ k=j then none else e k
  change matched Q m' e'
  rcases h i hi with ⟨_,hnone⟩ | ⟨ha,hai,hia,u',A,hu',hA,huP,hAP,huA⟩
  · rw [he₁] at hnone
    contradiction
  rcases h j hj with ⟨_,hnone⟩ | ⟨hb,hbj,hjb,v',B,hv',hB,hvP,hBP,hvB⟩
  · rw [he₂] at hnone
    contradiction
  have hbi : b ≠ i := fun he => hn ((congrArg m he).symm.trans hjb)
  have hab : a ≠ b := fun he => hij (hia.symm.trans ((congrArg m he).trans hjb))
  have hai' : a ≠ i := hai
  have haj' : a ≠ j := hn
  have hbj' : b ≠ j := hbj
  have hA' : e a = some A := hA
  have hB' : e b = some B := hB
  have hua : u'=u := Option.some.inj (hu'.symm.trans he₁)
  have hvb : v'=v := Option.some.inj (hv'.symm.trans he₂)
  subst u'
  subst v'
  have hAB : samePath Q A B :=
    samePath_trans (samePath_mono (samePath_symm huA) (subset_insert x P)) <|
    samePath_trans (path_to_new huP hu) <|
    samePath_trans (samePath_symm (path_to_new hvP hv)) <|
    samePath_mono hvB (subset_insert x P)
  have hQ := matched_mono h (subset_insert x P)
  intro k hk
  by_cases hkz : k=i ∨ k=j
  · exact Or.inl ⟨by simp [m',hkz],by simp [e',hkz]⟩
  push Not at hkz
  by_cases hka : k=a
  · subst k
    have ham : m' a = b := by simp [m',hai',haj']
    have hbm : m' b = a := by simp [m',hbi,hbj',hab.symm]
    exact Or.inr ⟨ham ▸ hb, ham ▸ hab.symm, by rw [ham,hbm],
      A,B,by simp [e',hai',haj',hA'],by simp [ham,e',hbi,hbj',hB'],
      Or.inr hAP,Or.inr hBP,hAB⟩
  by_cases hkb : k=b
  · subst k
    have ham : m' a = b := by simp [m',hai',haj']
    have hbm : m' b = a := by simp [m',hbi,hbj',hab.symm]
    exact Or.inr ⟨hbm ▸ ha, hbm ▸ hab, by rw [hbm,ham],
      B,A,by simp [e',hbi,hbj',hB'],by simp [hbm,e',hai',haj',hA'],
      Or.inr hBP,Or.inr hAP,samePath_symm hAB⟩
  · rcases hQ k hk with ⟨h₁,h₂⟩ | ⟨h₁,h₂,h₃,X,Y,hX,hY,hXQ,hYQ,hXY⟩
    · exact Or.inl ⟨by simp [m',hkz.1,hkz.2,hka,hkb,h₁],by simp [e',hkz.1,hkz.2,h₂]⟩
    · have hki : m k ≠ i := fun hh => hka (((congrArg m hh).symm.trans h₃).symm)
      have hkj : m k ≠ j := fun hh => hkb (((congrArg m hh).symm.trans h₃).symm)
      have hmka : m k ≠ a := fun hh => hkz.1 (h₃.symm.trans ((congrArg m hh).trans hia))
      have hmkb : m k ≠ b := fun hh => hkz.2 (h₃.symm.trans ((congrArg m hh).trans hjb))
      have hmv : m' k = m k := by simp [m',hkz.1,hkz.2,hka,hkb]
      rw [show m' k = m k from hmv]
      exact Or.inr ⟨h₁,h₂,by simp [m',hki,hkj,hmka,hmkb,h₃],
        X,Y,by simp [e',hkz.1,hkz.2,hX],by simp [e',hki,hkj,hY],hXQ,hYQ,hXY⟩

end PolygonMatching

namespace OMA.S_mo_513798

open Function Set PolygonMatching

private noncomputable def sweepEnds (P : Set Vertex) (l : Vertex → Wire) (o : Wire ≃ Wire) :
    Ends := fun k => if hk : k < 7 then endAt P l (o ⟨k,hk⟩) else none

private lemma sweepEnds_get (P : Set Vertex) (l : Vertex → Wire) (o : Wire ≃ Wire) (k : Wire) :
    sweepEnds P l o k = endAt P l (o k) := dif_pos k.isLt

private lemma sweepEnds_event {a b : Wire → ℝ} {v : Vertex → ℝ × ℝ} {l : Vertex → Wire}
    (hs : SimplePolygon v) (hd : ∀ k, l k ≠ l (k+1))
    (hp : ∀ k, onLine a b (v k) (l k) ∧ onLine a b (v (k+1)) (l k))
    {P : Set Vertex} {o : Wire ≃ Wire} {i j : Wire} {x p q : Vertex}
    (hij : i.val+1 = j.val)
    (hpq : (p = x-1 ∧ q = x+1) ∨ (p = x+1 ∧ q = x-1))
    (hpi : adjacentOn l x p (o i)) (hqj : adjacentOn l x q (o j))
    (hother : ∀ w, (∀ y, ¬ adjacentOn l x y w) ∨ w = o i ∨ w = o j)
    (hx : x∉P) (hleft : ∀ y∈P, (v y).1 < (v x).1)
    (hright : ∀ y∉insert x P, (v x).1 < (v y).1) :
    (∀ u r, sweepEnds P l o i = some u → sweepEnds P l o j = some r →
       (u = x-1 ∧ r = x+1) ∨ (u = x+1 ∧ r = x-1)) ∧
    (∀ u, sweepEnds P l o i = some u → u = x-1 ∨ u = x+1) ∧
    (∀ r, sweepEnds P l o j = some r → r = x-1 ∨ r = x+1) ∧
    sweepEnds (insert x P) l ((Equiv.swap i j).trans o) =
      endsAfter (sweepEnds P l o) i x := by
  classical
  have hminus : ∀ x : Vertex, x ≠ x-1 := by decide
  have hplus : ∀ x : Vertex, x ≠ x+1 := by decide
  have hxp : x ≠ p := hpq.elim (fun h => h.1.symm ▸ hminus x) (fun h => h.1.symm ▸ hplus x)
  have hxq : x ≠ q := hpq.elim (fun h => h.2.symm ▸ hplus x) (fun h => h.2.symm ▸ hminus x)
  have hi' := incident_ends hs hd hp hx hxp hpi hleft hright
  have hj' := incident_ends hs hd hp hx hxq hqj hleft hright
  have hab : i ≠ j := fun h => by rw [h] at hij; omega
  have H (r : Option Vertex) (t z : Vertex) :
      (if z∈P then some z else none) = r →
      r = some t → t = z := by
    by_cases hz : z∈P <;> simp [hz] <;> aesop
  have hpi' (u : Vertex) (hu : sweepEnds P l o i = some u) : u=p :=
    H _ u p hi'.1.symm ((sweepEnds_get P l o i).symm.trans hu)
  have hqj' (u : Vertex) (hu : sweepEnds P l o j = some u) : u=q :=
    H _ u q hj'.1.symm ((sweepEnds_get P l o j).symm.trans hu)
  refine ⟨fun u r hu hr => (hpi' u hu).symm ▸ (hqj' r hr).symm ▸ hpq,
    fun u hu => (hpi' u hu).symm ▸ hpq.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1),
    fun r hr => (hqj' r hr).symm ▸ hpq.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2), ?_⟩
  have hf (w : Wire) (hnot : ∀ y, ¬ adjacentOn l x y w) :
      endAt (insert x P) l w = endAt P l w :=
    congrArg (fun f : Vertex → Prop => if h : ∃ p, f p then some h.choose else none)
      (funext fun t => propext (other_frontier hnot t))
  have hflip (y : Vertex) :
      (if y∈P then none else some x) =
      (if (if y∈P then some y else none : Option Vertex).isNone then some x else none) := by
    by_cases h : y∈P <;> simp [h]
  funext k
  rw [endsAfter, hij]
  by_cases hk : k < 7
  · let z : Wire := ⟨k,hk⟩
    change sweepEnds (insert x P) l ((Equiv.swap i j).trans o) z = _
    rw [sweepEnds_get]
    change endAt (insert x P) l (o (Equiv.swap i j z)) = _
    by_cases hki : z=i
    · rw [hki, Equiv.swap_apply_left, hj'.2]
      have hk' : k = i.val := congrArg Fin.val hki
      rw [if_pos hk', sweepEnds_get, hj'.1]
      exact hflip q
    · have hki' : k ≠ i.val := fun he => hki (Fin.ext he)
      by_cases hkj : z=j
      · rw [hkj, Equiv.swap_apply_right, hi'.2]
        have hk' : k = j.val := congrArg Fin.val hkj
        rw [if_neg hki', if_pos hk', sweepEnds_get, hi'.1]
        exact hflip p
      · have hkj' : k ≠ j.val := fun he => hkj (Fin.ext he)
        rw [if_neg hki', if_neg hkj', Equiv.swap_apply_of_ne_of_ne hki hkj]
        change endAt (insert x P) l (o z) = sweepEnds P l o z
        rw [sweepEnds_get]
        apply hf
        exact (hother (o z)).resolve_right (fun h => h.elim
          (fun he => hki (o.injective he)) (fun he => hkj (o.injective he)))
  · have hki : k ≠ i.val := fun h => hk (h.symm ▸ i.isLt)
    have hkj : k ≠ j.val := fun h => hk (h.symm ▸ j.isLt)
    simp [sweepEnds, hk,hki,hkj]

end OMA.S_mo_513798

namespace OMA.S_mo_513798

open Set Function PolygonMatching PolygonSweep

private lemma entry_lt_of_some {P : Set Vertex} {m : Nat → Nat} {e : Ends}
    (h : matched P m e) {i : Nat} (hi : i < 7) {u : Vertex} (hu : e i = some u) :
    m i < 7 := by
  rcases h i hi with ⟨_,he⟩ | ⟨hm,_⟩
  · rw [hu] at he
    contradiction
  · exact hm

private lemma entry_set {m : Array Nat} (hm : m.size = 7) {i : Nat} (hi : i < 7) (k z : Nat) :
    entry (m.setIfInBounds i z) k = if k=i then z else entry m k := by
  by_cases h : k=i
  · subst k
    rw [if_pos rfl, entry, Array.getElem?_setIfInBounds_self_of_lt (hm.symm ▸ hi)]
    rfl
  · simp only [entry, if_neg h, Array.getElem?_setIfInBounds_ne (Ne.symm h)]

private lemma update_matching {P : Set Vertex} {e : Ends} {m : Array Nat}
    (hm : m.size = 7) {i : Nat} (hi : i+1 < 7) {x : Vertex}
    (h : matched P (entry m) e) (hnclose : entry m i ≠ i+1)
    (h₁ : ∀ u, e i = some u → u = x-1 ∨ u = x+1)
    (h₂ : ∀ u, e (i+1) = some u → u = x-1 ∨ u = x+1) :
    ∃ m' : Array Nat, m'.size = 7 ∧
      (∀ p : Array Nat, entry p i < entry p (i+1) → entry m i ≠ i+1 →
        step (p,m) i = some (p.swapIfInBounds i (i+1),m')) ∧
      matched (insert x P) (entry m') (endsAfter e i x) := by
  let j := i+1
  have hj : j < 7 := hi
  have hi' : i < 7 := by omega
  have hij : i ≠ j := by omega
  have hmstep (p : Array Nat) (hp : entry p i < entry p j) (hn : entry m i ≠ j) :
      step (p,m) i =
        some (p.swapIfInBounds i j,
          if entry m i == 7 && entry m j == 7 then (m.setIfInBounds i j).setIfInBounds j i
          else if entry m i < 7 && entry m j < 7 then
            (((m.setIfInBounds (entry m i) (entry m j)).setIfInBounds (entry m j) (entry m i)).setIfInBounds i 7).setIfInBounds j 7
          else m) := by
    unfold step
    simp [j, hp.not_ge, hn]
  cases hu : e i with
  | none =>
    have ha := (matched_none h hi').1 hu
    cases hv : e j with
    | none =>
      have hb := (matched_none h hj).1 hv
      let m' := (m.setIfInBounds i j).setIfInBounds j i
      refine ⟨m', by simpa [m'] using hm, fun p hp hn => ?_, ?_⟩
      · simpa only [ha,hb,beq_self_eq_true,Bool.and_self,if_true] using hmstep p hp hn
      have hm' : entry m' = fun k => if k=i then j else if k=j then i else entry m k := by
        funext k
        dsimp only [m']
        rw [entry_set (by simpa using hm) hj, entry_set hm hi']
        by_cases hk : k=i <;> by_cases hk' : k=j <;> simp_all
      have he : endsAfter e i x = fun k => if k=i ∨ k=j then some x else e k := by
        funext k
        by_cases hk : k=i <;> by_cases hk' : k=j <;> simp [endsAfter, ← show j = i+1 from rfl, hu,hv,hk,hk']
      rw [hm',he]
      exact matched_add_pair h hi' hj hij hu hv x
    | some u =>
      have hb := entry_lt_of_some h hj hv
      refine ⟨m,hm,fun p hp hn => ?_,?_⟩
      · have h₀ : ¬7 < 7 := by omega
        simpa [ha, hb.ne, h₀] using hmstep p hp hn
      have he : endsAfter e i x = fun k => if k=j then some x else e k := by
        funext k
        by_cases hk : k=i <;> by_cases hk' : k=j <;> simp_all [endsAfter, ← show j = i+1 from rfl]
      rw [he]
      exact matched_move h hj hv (h₂ _ hv)
  | some u =>
    have ha := entry_lt_of_some h hi' hu
    cases hv : e j with
    | none =>
      have hb := (matched_none h hj).1 hv
      refine ⟨m,hm,fun p hp hn => ?_,?_⟩
      · have h₀ : ¬7 < 7 := by omega
        simpa [hb,ha.ne,h₀] using hmstep p hp hn
      have he : endsAfter e i x = fun k => if k=i then some x else e k := by
        funext k
        by_cases hk : k=i <;> by_cases hk' : k=j <;> simp_all [endsAfter, ← show j = i+1 from rfl]
      rw [he]
      exact matched_move h hi' hu (h₁ _ hu)
    | some r =>
      have hb := entry_lt_of_some h hj hv
      let a := entry m i
      let b := entry m j
      have hma : a < 7 := ha
      have hmb : b < 7 := hb
      let m' := (((m.setIfInBounds a b).setIfInBounds b a).setIfInBounds i 7).setIfInBounds j 7
      refine ⟨m', by simpa [m'] using hm,fun p hp hn => ?_,?_⟩
      · simpa [ha,ha.ne,hb] using hmstep p hp hn
      have hba : a ≠ b := by
        rcases h i hi' with ⟨_,hf⟩ | ⟨_,_,hA,_⟩
        · rw [hu] at hf
          contradiction
        rcases h j hj with ⟨_,hf⟩ | ⟨_,_,hB,_⟩
        · rw [hv] at hf
          contradiction
        intro he
        exact hij (hA.symm.trans ((congrArg (entry m) he).trans hB))
      have hm' : entry m' = fun k => if k=i ∨ k=j then 7
          else if k=a then b else if k=b then a else entry m k := by
        funext k
        dsimp only [m']
        rw [entry_set (by simpa using hm) hj, entry_set (by simpa using hm) hi',
          entry_set (by simpa using hm) hmb, entry_set hm hma]
        by_cases hk₁ : k=i <;> by_cases hk₂ : k=j <;> by_cases hk₃ : k=a <;>
          by_cases hk₄ : k=b <;> simp_all
      have he : endsAfter e i x = fun k => if k=i ∨ k=j then none else e k := by
        funext k
        by_cases hk : k=i <;> by_cases hk' : k=j <;> simp [endsAfter, ← show j = i+1 from rfl, hu,hv,hk,hk']
      rw [hm',he]
      exact matched_join h hi' hj hij hnclose hu hv (h₁ _ hu) (h₂ _ hv)

end OMA.S_mo_513798

namespace OMA.S_mo_513798

open Set Function PolygonMatching PolygonSweep

private def encodeOrder (o₀ o : Wire ≃ Wire) : Array Nat :=
  Array.ofFn (fun k : Wire => (o₀.symm (o k)).val)

private lemma entry_encodeOrder (o₀ o : Wire ≃ Wire) (k : Wire) :
    entry (encodeOrder o₀ o) k = (o₀.symm (o k)).val := by
  simp only [entry, encodeOrder, Array.getElem?_ofFn, dif_pos k.isLt, Option.getD_some]

private lemma encodeOrder_swap (o₀ o : Wire ≃ Wire) (i j : Wire) :
    (encodeOrder o₀ o).swapIfInBounds i j = encodeOrder o₀ ((Equiv.swap i j).trans o) := by
  apply Array.ext
  · simp [encodeOrder]
  · intro k hk hk'
    have hi : i.val < (encodeOrder o₀ o).size := i.isLt
    have hj : j.val < (encodeOrder o₀ o).size := j.isLt
    let w : Wire := ⟨k,by simpa [encodeOrder] using hk'⟩
    by_cases hki : k = i.val
    · subst k
      rw [Array.getElem_swapIfInBounds_left hj]
      simp [encodeOrder]
    by_cases hkj : k = j.val
    · subst k
      rw [Array.getElem_swapIfInBounds_right hi]
      simp [encodeOrder]
    · have hwi : w ≠ i := fun h => hki (congrArg Fin.val h)
      have hwj : w ≠ j := fun h => hkj (congrArg Fin.val h)
      rw [Array.getElem_swapIfInBounds_of_ne_of_ne hki hkj]
      simp only [encodeOrder, Array.getElem_ofFn, Equiv.trans_apply]
      change (o₀.symm (o w)).val = (o₀.symm (o (Equiv.swap i j w))).val
      rw [Equiv.swap_apply_of_ne_of_ne hwi hwj]

private lemma no_polygon_generic {a b : Wire → ℝ} {v : Vertex → ℝ × ℝ} {l : Vertex → Wire}
    (hs : SimplePolygon v) (hab : Injective (fun w => (a w,b w)))
    (hd : ∀ k, l k ≠ l (k+1))
    (hp : ∀ k, onLine a b (v k) (l k) ∧ onLine a b (v (k+1)) (l k))
    (hx : Injective (fun j => (v j).1)) : False := by
  let x : Vertex → ℝ := fun j => (v j).1
  let z (k : Vertex) := sortedBy x hx k
  let P (k : Vertex) : Set Vertex := {j | x j < cut x hx k}
  let F (k : Vertex) := heights a b (cut x hx k)
  let hF (k : Vertex) : Injective (F k) := heights_injective hs.1 hab hd hp (cut_ne x hx k)
  let o (k : Vertex) := sortedBy (F k) (hF k)
  let enc (k : Vertex) := encodeOrder (o 0) (o k)
  let e (k : Vertex) := sweepEnds (P k) l (o k)
  have hzero : P 0 = ∅ := by
    ext u
    change x u < cut x hx 0 ↔ u ∈ (∅ : Set Vertex)
    rw [vertex_lt_cut]
    simp
  have enc0 : enc 0 = #[0,1,2,3,4,5,6] := by
    have he : enc 0 = Array.ofFn (fun j : Wire => j.val) := by
      unfold enc encodeOrder
      simp only [Equiv.symm_apply_apply]
    rw [he]
    decide
  have start : ∃ m : Array Nat, m.size = 7 ∧
      PolygonSweep.listed 0 (enc 0,m) ∧ matched (P 0) (entry m) (e 0) := by
    refine ⟨#[7,7,7,7,7,7,7], rfl, enc0.symm ▸ PolygonSweep.listed_start, ?_⟩
    intro i hi
    exact Or.inl ⟨by interval_cases i <;> decide, by
      change sweepEnds (P 0) l (o 0) i = none
      rw [hzero, sweepEnds, dif_pos hi]
      exact endAt_none.mpr (fun _ h => h.1)⟩
  have step_exists (k : Vertex) (hk : k.val < 20) (m : Array Nat) (hm : m.size = 7)
      (hM : matched (P k) (entry m) (e k))
      (hL : PolygonSweep.listed k.val (enc k,m)) :
      ∃ m' : Array Nat, m'.size = 7 ∧ PolygonSweep.listed (k.val+1) (enc (k+1),m') ∧
        matched (P (k+1)) (entry m') (e (k+1)) := by
    have hk21 : k.val+1 < 21 := by omega
    obtain ⟨i,j,hij,hijw,hincr,ho⟩ := swap_at_event hs.1 hab hd hp hx k hk21
    change ((o k i = l (z k-1) ∧ o k j = l (z k)) ∨
      (o k i = l (z k) ∧ o k j = l (z k-1))) at hijw
    change (o 0).symm (o k i) < (o 0).symm (o k j) at hincr
    change o (k+1) = (Equiv.swap i j).trans (o k) at ho
    have hincr' : entry (enc k) i.val < entry (enc k) (i.val+1) := by
      rw [hij]
      exact (entry_encodeOrder (o 0) (o k) i).symm ▸ (entry_encodeOrder (o 0) (o k) j).symm ▸ hincr
    have hP : P (k+1) = insert (z k) (P k) := cut_insert x hx k hk21
    have hz : z k ∉ P k := by
      show ¬ x (z k) < cut x hx k
      exact (cut_bounds x hx k).1.not_gt
    have hlast : z 20 ∉ P k := by
      show ¬ x (z 20) < cut x hx k
      rw [vertex_lt_cut]
      change ¬ (sortedBy x hx).symm (sortedBy x hx 20) < k
      rw [Equiv.symm_apply_apply]
      exact not_lt_of_ge (show k.val ≤ 20 by omega)
    have hne : z k ≠ z 20 := fun h => by
      have he : k.val = 20 := congrArg Fin.val ((sortedBy x hx).injective h)
      omega
    have hleft (u : Vertex) (hu : u ∈ P k) : (v u).1 < (v (z k)).1 :=
      (show x u < cut x hx k from hu).trans (cut_bounds x hx k).1
    have hright (u : Vertex) (hu : u ∉ insert (z k) (P k)) : (v (z k)).1 < (v u).1 := by
      have hku : ¬ x u < cut x hx (k+1) := fun h => hu (hP ▸ h)
      have hr := (cut_lt_vertex x hx (k+1) u).2 (le_of_not_gt (fun hh => hku ((vertex_lt_cut x hx _ _).mpr hh)))
      have hk' : (k+1 : Vertex).val = k.val+1 := by rw [Fin.val_add]; exact Nat.mod_eq_of_lt hk21
      exact ((cut_bounds x hx (k+1)).2 k (show k.val < (k+1 : Vertex).val by omega)).trans hr
    have hother (w : Wire) : (∀ y, ¬ adjacentOn l (z k) y w) ∨ w = o k i ∨ w = o k j := by
      by_cases h : w = o k i ∨ w = o k j
      · exact Or.inr h
      refine Or.inl fun y hy => h ?_
      have hw := only_incident hs.1 hab hd hp (side_endpoint hp hy).1
      rcases hijw with ⟨hi,hj⟩ | ⟨hi,hj⟩
      · simpa [hi,hj] using hw
      · simpa [hi,hj,or_comm] using hw
    have hnbr := neighbors_on hd (v := z k)
    have hmatchEnds :
        (∀ u r, e k i.val = some u → e k j.val = some r →
          (u = z k-1 ∧ r = z k+1) ∨ (u = z k+1 ∧ r = z k-1)) ∧
        (∀ u, e k i.val = some u → u = z k-1 ∨ u = z k+1) ∧
        (∀ r, e k j.val = some r → r = z k-1 ∨ r = z k+1) ∧
        sweepEnds (insert (z k) (P k)) l ((Equiv.swap i j).trans (o k)) =
          endsAfter (e k) i.val (z k) := by
      rcases hijw with ⟨hi,hj⟩ | ⟨hi,hj⟩
      · exact sweepEnds_event hs hd hp hij (Or.inl ⟨rfl,rfl⟩)
          (hi.symm ▸ hnbr.2.1) (hj.symm ▸ hnbr.1) hother hz hleft hright
      · exact sweepEnds_event hs hd hp hij (Or.inr ⟨rfl,rfl⟩)
          (hi.symm ▸ hnbr.1) (hj.symm ▸ hnbr.2.1) hother hz hleft hright
    have hi7 : i.val+1 < 7 := hij ▸ j.isLt
    have hnclose := cannot_close hM hi7 hz hlast hne (hij.symm ▸ hmatchEnds.1)
    obtain ⟨m',hm',hstep,hM'⟩ := update_matching hm hi7 hM hnclose hmatchEnds.2.1
      (hij.symm ▸ hmatchEnds.2.2.1)
    have hstep' : step (enc k,m) i.val = some (enc (k+1),m') := by
      have hh := hstep (enc k) hincr' hnclose
      rwa [hij, encodeOrder_swap, ← ho] at hh
    refine ⟨m',hm',PolygonSweep.listed_step hk (by omega) hL hstep', ?_⟩
    have he : e (k+1) = endsAfter (e k) i.val (z k) := by
      change sweepEnds (P (k+1)) l (o (k+1)) = _
      rw [hP,ho]
      exact hmatchEnds.2.2.2
    rwa [hP,he]
  have reach (n : Nat) (hn : n < 21) :
      ∃ m : Array Nat, m.size = 7 ∧
        PolygonSweep.listed n (enc ⟨n,hn⟩,m) ∧ matched (P ⟨n,hn⟩) (entry m) (e ⟨n,hn⟩) := by
    induction n with
    | zero => exact start
    | succ n ih =>
      obtain ⟨m,hm,hL,hM⟩ := ih (by omega)
      let k : Vertex := ⟨n,by omega⟩
      have he : k+1 = ⟨n+1,hn⟩ := Fin.ext (by
        change (n+1)%21 = n+1
        exact Nat.mod_eq_of_lt hn)
      simpa only [he] using step_exists k (by change n < 20; omega) m hm hM hL
  obtain ⟨m,_,hL,_⟩ := reach 20 (by decide)
  exact PolygonSweep.unlisted_last _ hL

private lemma seven_lines_impossible (a b : Wire → ℝ) (v : Vertex → ℝ × ℝ) (l : Vertex → Wire)
    (hs : SimplePolygon v) (h : OnSupportingLines a b v l) : False := by
  obtain ⟨d,hd,hx⟩ := shear_distinct_x a v hs.1
  have h' := shear_onLines d hd h
  exact no_polygon_generic (l := l) (shear_simple d hs) h'.1 h'.2.1 h'.2.2 hx

end OMA.S_mo_513798

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_513798.main) := by
  intro h
  obtain ⟨a,b,v,l,hs,hl⟩ := h 7 (by decide)
  exact OMA.S_mo_513798.seven_lines_impossible a b v l hs hl
