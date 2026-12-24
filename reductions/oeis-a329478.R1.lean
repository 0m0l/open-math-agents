import OMAStatements.S_oeis_a329478
import Mathlib

namespace OMA.R_oeis_a329478_R1

open OMA.S_oeis_a329478

universe u

theorem NN_ex : ∃ f : ∀ (R : Type u) [CommRing R], R → R → R, (1 : ℕ) = 1 ∧
    ∀ (R : Type u) [CommRing R] (x y : R), f R x y = x^2*y + x^2 + x*y^2 + 3*x*y + 2*x + y^2 + 2*y + 1 :=
  ⟨fun (R : Type u) [CommRing R] (x y : R) => x^2*y + x^2 + x*y^2 + 3*x*y + 2*x + y^2 + 2*y + 1, rfl, fun _ _ _ _ => rfl⟩

theorem NN_spec {R : Type u} [CommRing R] (x y : R) : Classical.choose NN_ex R x y = x^2*y + x^2 + x*y^2 + 3*x*y + 2*x + y^2 + 2*y + 1 :=
  (Classical.choose_spec NN_ex).2 R x y

theorem Frho_ex : ∃ f : ∀ (R : Type u) [CommRing R], R → R → R, (2 : ℕ) = 2 ∧
    ∀ (R : Type u) [CommRing R] (x y : R), f R x y = 32*x^4*y^2 + 64*x^4*y + 32*x^4 + 64*x^3*y^3 + 264*x^3*y^2 + 328*x^3*y + 128*x^3 + 32*x^2*y^4 + 261*x^2*y^3 + 630*x^2*y^2 + 592*x^2*y + 192*x^2 + 61*x*y^4 + 322*x*y^3 + 589*x*y^2 + 456*x*y + 128*x + 32*y^4 + 128*y^3 + 192*y^2 + 128*y + 32 :=
  ⟨fun (R : Type u) [CommRing R] (x y : R) => 32*x^4*y^2 + 64*x^4*y + 32*x^4 + 64*x^3*y^3 + 264*x^3*y^2 + 328*x^3*y + 128*x^3 + 32*x^2*y^4 + 261*x^2*y^3 + 630*x^2*y^2 + 592*x^2*y + 192*x^2 + 61*x*y^4 + 322*x*y^3 + 589*x*y^2 + 456*x*y + 128*x + 32*y^4 + 128*y^3 + 192*y^2 + 128*y + 32, rfl, fun _ _ _ _ => rfl⟩

theorem Frho_spec {R : Type u} [CommRing R] (x y : R) : Classical.choose Frho_ex R x y = 32*x^4*y^2 + 64*x^4*y + 32*x^4 + 64*x^3*y^3 + 264*x^3*y^2 + 328*x^3*y + 128*x^3 + 32*x^2*y^4 + 261*x^2*y^3 + 630*x^2*y^2 + 592*x^2*y + 192*x^2 + 61*x*y^4 + 322*x*y^3 + 589*x*y^2 + 456*x*y + 128*x + 32*y^4 + 128*y^3 + 192*y^2 + 128*y + 32 :=
  (Classical.choose_spec Frho_ex).2 R x y

theorem Fsig_ex : ∃ f : ∀ (R : Type u) [CommRing R], R → R → R, (3 : ℕ) = 3 ∧
    ∀ (R : Type u) [CommRing R] (x y : R), f R x y = 8*x^2*y + 8*x^2 + 13*x*y^2 + 30*x*y + 16*x + 5*y^3 + 18*y^2 + 21*y + 8 :=
  ⟨fun (R : Type u) [CommRing R] (x y : R) => 8*x^2*y + 8*x^2 + 13*x*y^2 + 30*x*y + 16*x + 5*y^3 + 18*y^2 + 21*y + 8, rfl, fun _ _ _ _ => rfl⟩

theorem Fsig_spec {R : Type u} [CommRing R] (x y : R) : Classical.choose Fsig_ex R x y = 8*x^2*y + 8*x^2 + 13*x*y^2 + 30*x*y + 16*x + 5*y^3 + 18*y^2 + 21*y + 8 :=
  (Classical.choose_spec Fsig_ex).2 R x y

theorem num_ex : ∃ f : ∀ (R : Type u) [CommRing R], R → R → R, (4 : ℕ) = 4 ∧
    ∀ (R : Type u) [CommRing R] (x y : R), f R x y = 32*x^6*y^3 + 96*x^6*y^2 + 96*x^6*y + 32*x^6 + 66*x^5*y^4 + 452*x^5*y^3 + 898*x^5*y^2 + 704*x^5*y + 192*x^5 + 6*x^4*y^5 + 529*x^4*y^4 + 2099*x^4*y^3 + 3114*x^4*y^2 + 2018*x^4*y + 480*x^4 - 58*x^3*y^6 + 71*x^3*y^5 + 1538*x^3*y^4 + 4310*x^3*y^3 + 5213*x^3*y^2 + 2952*x^3*y + 640*x^3 - 30*x^2*y^7 - 117*x^2*y^6 + 154*x^2*y^5 + 1779*x^2*y^4 + 4166*x^2*y^3 + 4496*x^2*y^2 + 2348*x^2*y + 480*x^2 - 15*x*y^7 - 117*x*y^6 - 118*x*y^5 + 590*x*y^4 + 1725*x*y^3 + 1895*x*y^2 + 968*x*y + 192*x - 30*y^7 - 148*y^6 - 258*y^5 - 120*y^4 + 190*y^3 + 300*y^2 + 162*y + 32 :=
  ⟨fun (R : Type u) [CommRing R] (x y : R) => 32*x^6*y^3 + 96*x^6*y^2 + 96*x^6*y + 32*x^6 + 66*x^5*y^4 + 452*x^5*y^3 + 898*x^5*y^2 + 704*x^5*y + 192*x^5 + 6*x^4*y^5 + 529*x^4*y^4 + 2099*x^4*y^3 + 3114*x^4*y^2 + 2018*x^4*y + 480*x^4 - 58*x^3*y^6 + 71*x^3*y^5 + 1538*x^3*y^4 + 4310*x^3*y^3 + 5213*x^3*y^2 + 2952*x^3*y + 640*x^3 - 30*x^2*y^7 - 117*x^2*y^6 + 154*x^2*y^5 + 1779*x^2*y^4 + 4166*x^2*y^3 + 4496*x^2*y^2 + 2348*x^2*y + 480*x^2 - 15*x*y^7 - 117*x*y^6 - 118*x*y^5 + 590*x*y^4 + 1725*x*y^3 + 1895*x*y^2 + 968*x*y + 192*x - 30*y^7 - 148*y^6 - 258*y^5 - 120*y^4 + 190*y^3 + 300*y^2 + 162*y + 32, rfl, fun _ _ _ _ => rfl⟩

theorem num_spec {R : Type u} [CommRing R] (x y : R) : Classical.choose num_ex R x y = 32*x^6*y^3 + 96*x^6*y^2 + 96*x^6*y + 32*x^6 + 66*x^5*y^4 + 452*x^5*y^3 + 898*x^5*y^2 + 704*x^5*y + 192*x^5 + 6*x^4*y^5 + 529*x^4*y^4 + 2099*x^4*y^3 + 3114*x^4*y^2 + 2018*x^4*y + 480*x^4 - 58*x^3*y^6 + 71*x^3*y^5 + 1538*x^3*y^4 + 4310*x^3*y^3 + 5213*x^3*y^2 + 2952*x^3*y + 640*x^3 - 30*x^2*y^7 - 117*x^2*y^6 + 154*x^2*y^5 + 1779*x^2*y^4 + 4166*x^2*y^3 + 4496*x^2*y^2 + 2348*x^2*y + 480*x^2 - 15*x*y^7 - 117*x*y^6 - 118*x*y^5 + 590*x*y^4 + 1725*x*y^3 + 1895*x*y^2 + 968*x*y + 192*x - 30*y^7 - 148*y^6 - 258*y^5 - 120*y^4 + 190*y^3 + 300*y^2 + 162*y + 32 :=
  (Classical.choose_spec num_ex).2 R x y

theorem r4_ex : ∃ f : ∀ (R : Type u) [CommRing R], R → R → R, (5 : ℕ) = 5 ∧
    ∀ (R : Type u) [CommRing R] (x y : R), f R x y = -2560*x^8*y^4 - 10240*x^8*y^3 - 15360*x^8*y^2 - 10240*x^8*y - 2560*x^8 - 10400*x^7*y^5 - 56384*x^7*y^4 - 128160*x^7*y^3 - 149248*x^7*y^2 - 87552*x^7*y - 20480*x^7 - 15040*x^6*y^6 - 108848*x^6*y^5 - 343616*x^6*y^4 - 604048*x^6*y^3 - 608672*x^6*y^2 - 326112*x^6*y - 71680*x^6 - 8320*x^5*y^7 - 85104*x^5*y^6 - 375389*x^5*y^5 - 955908*x^5*y^4 - 1490100*x^5*y^3 - 1380928*x^5*y^2 - 691520*x^5*y - 143360*x^5 - 320*x^4*y^8 - 15675*x^4*y^7 - 131418*x^4*y^6 - 561714*x^4*y^5 - 1423202*x^4*y^4 - 2166116*x^4*y^3 - 1922752*x^4*y^2 - 913440*x^4*y - 179200*x^4 + 800*x^3*y^9 + 9050*x^3*y^8 + 36220*x^3*y^7 + 19286*x^3*y^6 - 322039*x^3*y^5 - 1179436*x^3*y^4 - 1931169*x^3*y^3 - 1691648*x^3*y^2 - 769920*x^3*y - 143360*x^3 + 2325*x^2*y^9 + 25390*x^2*y^8 + 111660*x^2*y^7 + 219148*x^2*y^6 + 68205*x^2*y^5 - 515170*x^2*y^4 - 1041750*x^2*y^3 - 921760*x^2*y^2 - 404512*x^2*y - 71680*x^2 + 2325*x*y^9 + 23700*x*y^8 + 97065*x*y^7 + 192448*x*y^6 + 152535*x*y^5 - 92820*x*y^4 - 313045*x*y^3 - 285120*x*y^2 - 121152*x*y - 20480*x + 800*y^9 + 7680*y^8 + 28800*y^7 + 53760*y^6 + 47040*y^5 - 40320*y^3 - 38400*y^2 - 15840*y - 2560 :=
  ⟨fun (R : Type u) [CommRing R] (x y : R) => -2560*x^8*y^4 - 10240*x^8*y^3 - 15360*x^8*y^2 - 10240*x^8*y - 2560*x^8 - 10400*x^7*y^5 - 56384*x^7*y^4 - 128160*x^7*y^3 - 149248*x^7*y^2 - 87552*x^7*y - 20480*x^7 - 15040*x^6*y^6 - 108848*x^6*y^5 - 343616*x^6*y^4 - 604048*x^6*y^3 - 608672*x^6*y^2 - 326112*x^6*y - 71680*x^6 - 8320*x^5*y^7 - 85104*x^5*y^6 - 375389*x^5*y^5 - 955908*x^5*y^4 - 1490100*x^5*y^3 - 1380928*x^5*y^2 - 691520*x^5*y - 143360*x^5 - 320*x^4*y^8 - 15675*x^4*y^7 - 131418*x^4*y^6 - 561714*x^4*y^5 - 1423202*x^4*y^4 - 2166116*x^4*y^3 - 1922752*x^4*y^2 - 913440*x^4*y - 179200*x^4 + 800*x^3*y^9 + 9050*x^3*y^8 + 36220*x^3*y^7 + 19286*x^3*y^6 - 322039*x^3*y^5 - 1179436*x^3*y^4 - 1931169*x^3*y^3 - 1691648*x^3*y^2 - 769920*x^3*y - 143360*x^3 + 2325*x^2*y^9 + 25390*x^2*y^8 + 111660*x^2*y^7 + 219148*x^2*y^6 + 68205*x^2*y^5 - 515170*x^2*y^4 - 1041750*x^2*y^3 - 921760*x^2*y^2 - 404512*x^2*y - 71680*x^2 + 2325*x*y^9 + 23700*x*y^8 + 97065*x*y^7 + 192448*x*y^6 + 152535*x*y^5 - 92820*x*y^4 - 313045*x*y^3 - 285120*x*y^2 - 121152*x*y - 20480*x + 800*y^9 + 7680*y^8 + 28800*y^7 + 53760*y^6 + 47040*y^5 - 40320*y^3 - 38400*y^2 - 15840*y - 2560, rfl, fun _ _ _ _ => rfl⟩

theorem r4_spec {R : Type u} [CommRing R] (x y : R) : Classical.choose r4_ex R x y = -2560*x^8*y^4 - 10240*x^8*y^3 - 15360*x^8*y^2 - 10240*x^8*y - 2560*x^8 - 10400*x^7*y^5 - 56384*x^7*y^4 - 128160*x^7*y^3 - 149248*x^7*y^2 - 87552*x^7*y - 20480*x^7 - 15040*x^6*y^6 - 108848*x^6*y^5 - 343616*x^6*y^4 - 604048*x^6*y^3 - 608672*x^6*y^2 - 326112*x^6*y - 71680*x^6 - 8320*x^5*y^7 - 85104*x^5*y^6 - 375389*x^5*y^5 - 955908*x^5*y^4 - 1490100*x^5*y^3 - 1380928*x^5*y^2 - 691520*x^5*y - 143360*x^5 - 320*x^4*y^8 - 15675*x^4*y^7 - 131418*x^4*y^6 - 561714*x^4*y^5 - 1423202*x^4*y^4 - 2166116*x^4*y^3 - 1922752*x^4*y^2 - 913440*x^4*y - 179200*x^4 + 800*x^3*y^9 + 9050*x^3*y^8 + 36220*x^3*y^7 + 19286*x^3*y^6 - 322039*x^3*y^5 - 1179436*x^3*y^4 - 1931169*x^3*y^3 - 1691648*x^3*y^2 - 769920*x^3*y - 143360*x^3 + 2325*x^2*y^9 + 25390*x^2*y^8 + 111660*x^2*y^7 + 219148*x^2*y^6 + 68205*x^2*y^5 - 515170*x^2*y^4 - 1041750*x^2*y^3 - 921760*x^2*y^2 - 404512*x^2*y - 71680*x^2 + 2325*x*y^9 + 23700*x*y^8 + 97065*x*y^7 + 192448*x*y^6 + 152535*x*y^5 - 92820*x*y^4 - 313045*x*y^3 - 285120*x*y^2 - 121152*x*y - 20480*x + 800*y^9 + 7680*y^8 + 28800*y^7 + 53760*y^6 + 47040*y^5 - 40320*y^3 - 38400*y^2 - 15840*y - 2560 :=
  (Classical.choose_spec r4_ex).2 R x y

theorem s4_ex : ∃ f : ∀ (R : Type u) [CommRing R], R → R → R, (6 : ℕ) = 6 ∧
    ∀ (R : Type u) [CommRing R] (x y : R), f R x y = 1440*x^7*y^5 + 9952*x^7*y^4 + 26336*x^7*y^3 + 33696*x^7*y^2 + 20992*x^7*y + 5120*x^7 + 6720*x^6*y^6 + 52960*x^6*y^5 + 180768*x^6*y^4 + 328032*x^6*y^3 + 327840*x^6*y^2 + 170176*x^6*y + 35840*x^6 + 11520*x^5*y^7 + 106779*x^5*y^6 + 456255*x^5*y^5 + 1101184*x^5*y^4 + 1568268*x^5*y^3 + 1300720*x^5*y^2 + 580160*x^5*y + 107520*x^5 + 8640*x^4*y^8 + 98886*x^4*y^7 + 538182*x^4*y^6 + 1701718*x^4*y^5 + 3281042*x^4*y^4 + 3891516*x^4*y^3 + 2767936*x^4*y^2 + 1082880*x^4*y + 179200*x^4 + 2400*x^3*y^9 + 39515*x^3*y^8 + 300504*x^3*y^7 + 1292816*x^3*y^6 + 3355043*x^3*y^5 + 5432047*x^3*y^4 + 5528319*x^3*y^3 + 3441408*x^3*y^2 + 1198720*x^3*y + 179200*x^3 + 4400*x^2*y^9 + 69270*x^2*y^8 + 463404*x^2*y^7 + 1683252*x^2*y^6 + 3688960*x^2*y^5 + 5120870*x^2*y^4 + 4549300*x^2*y^3 + 2513824*x^2*y^2 + 788672*x^2*y + 107520*x^2 + 5125*x*y^9 + 70030*x*y^8 + 383531*x*y^7 + 1153396*x*y^6 + 2142155*x*y^5 + 2577070*x*y^4 + 2022245*x*y^3 + 1002736*x*y^2 + 286016*x*y + 35840*x + 3200*y^9 + 30720*y^8 + 130560*y^7 + 322560*y^6 + 510720*y^5 + 537600*y^4 + 376320*y^3 + 168960*y^2 + 44160*y + 5120 :=
  ⟨fun (R : Type u) [CommRing R] (x y : R) => 1440*x^7*y^5 + 9952*x^7*y^4 + 26336*x^7*y^3 + 33696*x^7*y^2 + 20992*x^7*y + 5120*x^7 + 6720*x^6*y^6 + 52960*x^6*y^5 + 180768*x^6*y^4 + 328032*x^6*y^3 + 327840*x^6*y^2 + 170176*x^6*y + 35840*x^6 + 11520*x^5*y^7 + 106779*x^5*y^6 + 456255*x^5*y^5 + 1101184*x^5*y^4 + 1568268*x^5*y^3 + 1300720*x^5*y^2 + 580160*x^5*y + 107520*x^5 + 8640*x^4*y^8 + 98886*x^4*y^7 + 538182*x^4*y^6 + 1701718*x^4*y^5 + 3281042*x^4*y^4 + 3891516*x^4*y^3 + 2767936*x^4*y^2 + 1082880*x^4*y + 179200*x^4 + 2400*x^3*y^9 + 39515*x^3*y^8 + 300504*x^3*y^7 + 1292816*x^3*y^6 + 3355043*x^3*y^5 + 5432047*x^3*y^4 + 5528319*x^3*y^3 + 3441408*x^3*y^2 + 1198720*x^3*y + 179200*x^3 + 4400*x^2*y^9 + 69270*x^2*y^8 + 463404*x^2*y^7 + 1683252*x^2*y^6 + 3688960*x^2*y^5 + 5120870*x^2*y^4 + 4549300*x^2*y^3 + 2513824*x^2*y^2 + 788672*x^2*y + 107520*x^2 + 5125*x*y^9 + 70030*x*y^8 + 383531*x*y^7 + 1153396*x*y^6 + 2142155*x*y^5 + 2577070*x*y^4 + 2022245*x*y^3 + 1002736*x*y^2 + 286016*x*y + 35840*x + 3200*y^9 + 30720*y^8 + 130560*y^7 + 322560*y^6 + 510720*y^5 + 537600*y^4 + 376320*y^3 + 168960*y^2 + 44160*y + 5120, rfl, fun _ _ _ _ => rfl⟩

theorem s4_spec {R : Type u} [CommRing R] (x y : R) : Classical.choose s4_ex R x y = 1440*x^7*y^5 + 9952*x^7*y^4 + 26336*x^7*y^3 + 33696*x^7*y^2 + 20992*x^7*y + 5120*x^7 + 6720*x^6*y^6 + 52960*x^6*y^5 + 180768*x^6*y^4 + 328032*x^6*y^3 + 327840*x^6*y^2 + 170176*x^6*y + 35840*x^6 + 11520*x^5*y^7 + 106779*x^5*y^6 + 456255*x^5*y^5 + 1101184*x^5*y^4 + 1568268*x^5*y^3 + 1300720*x^5*y^2 + 580160*x^5*y + 107520*x^5 + 8640*x^4*y^8 + 98886*x^4*y^7 + 538182*x^4*y^6 + 1701718*x^4*y^5 + 3281042*x^4*y^4 + 3891516*x^4*y^3 + 2767936*x^4*y^2 + 1082880*x^4*y + 179200*x^4 + 2400*x^3*y^9 + 39515*x^3*y^8 + 300504*x^3*y^7 + 1292816*x^3*y^6 + 3355043*x^3*y^5 + 5432047*x^3*y^4 + 5528319*x^3*y^3 + 3441408*x^3*y^2 + 1198720*x^3*y + 179200*x^3 + 4400*x^2*y^9 + 69270*x^2*y^8 + 463404*x^2*y^7 + 1683252*x^2*y^6 + 3688960*x^2*y^5 + 5120870*x^2*y^4 + 4549300*x^2*y^3 + 2513824*x^2*y^2 + 788672*x^2*y + 107520*x^2 + 5125*x*y^9 + 70030*x*y^8 + 383531*x*y^7 + 1153396*x*y^6 + 2142155*x*y^5 + 2577070*x*y^4 + 2022245*x*y^3 + 1002736*x*y^2 + 286016*x*y + 35840*x + 3200*y^9 + 30720*y^8 + 130560*y^7 + 322560*y^6 + 510720*y^5 + 537600*y^4 + 376320*y^3 + 168960*y^2 + 44160*y + 5120 :=
  (Classical.choose_spec s4_ex).2 R x y

theorem dxr4_ex : ∃ f : ∀ (R : Type u) [CommRing R], R → R → R, (7 : ℕ) = 7 ∧
    ∀ (R : Type u) [CommRing R] (x y : R), f R x y = -20480*x^8*y^4 - 81920*x^8*y^3 - 122880*x^8*y^2 - 81920*x^8*y - 20480*x^8 - 72800*x^7*y^5 - 394688*x^7*y^4 - 897120*x^7*y^3 - 1044736*x^7*y^2 - 612864*x^7*y - 143360*x^7 - 90240*x^6*y^6 - 653088*x^6*y^5 - 2061696*x^6*y^4 - 3624288*x^6*y^3 - 3652032*x^6*y^2 - 1956672*x^6*y - 430080*x^6 - 41600*x^5*y^7 - 425520*x^5*y^6 - 1876945*x^5*y^5 - 4779540*x^5*y^4 - 7450500*x^5*y^3 - 6904640*x^5*y^2 - 3457600*x^5*y - 716800*x^5 - 1280*x^4*y^8 - 62700*x^4*y^7 - 525672*x^4*y^6 - 2246856*x^4*y^5 - 5692808*x^4*y^4 - 8664464*x^4*y^3 - 7691008*x^4*y^2 - 3653760*x^4*y - 716800*x^4 + 2400*x^3*y^9 + 27150*x^3*y^8 + 108660*x^3*y^7 + 57858*x^3*y^6 - 966117*x^3*y^5 - 3538308*x^3*y^4 - 5793507*x^3*y^3 - 5074944*x^3*y^2 - 2309760*x^3*y - 430080*x^3 + 4650*x^2*y^9 + 50780*x^2*y^8 + 223320*x^2*y^7 + 438296*x^2*y^6 + 136410*x^2*y^5 - 1030340*x^2*y^4 - 2083500*x^2*y^3 - 1843520*x^2*y^2 - 809024*x^2*y - 143360*x^2 + 2325*x*y^9 + 23700*x*y^8 + 97065*x*y^7 + 192448*x*y^6 + 152535*x*y^5 - 92820*x*y^4 - 313045*x*y^3 - 285120*x*y^2 - 121152*x*y - 20480*x :=
  ⟨fun (R : Type u) [CommRing R] (x y : R) => -20480*x^8*y^4 - 81920*x^8*y^3 - 122880*x^8*y^2 - 81920*x^8*y - 20480*x^8 - 72800*x^7*y^5 - 394688*x^7*y^4 - 897120*x^7*y^3 - 1044736*x^7*y^2 - 612864*x^7*y - 143360*x^7 - 90240*x^6*y^6 - 653088*x^6*y^5 - 2061696*x^6*y^4 - 3624288*x^6*y^3 - 3652032*x^6*y^2 - 1956672*x^6*y - 430080*x^6 - 41600*x^5*y^7 - 425520*x^5*y^6 - 1876945*x^5*y^5 - 4779540*x^5*y^4 - 7450500*x^5*y^3 - 6904640*x^5*y^2 - 3457600*x^5*y - 716800*x^5 - 1280*x^4*y^8 - 62700*x^4*y^7 - 525672*x^4*y^6 - 2246856*x^4*y^5 - 5692808*x^4*y^4 - 8664464*x^4*y^3 - 7691008*x^4*y^2 - 3653760*x^4*y - 716800*x^4 + 2400*x^3*y^9 + 27150*x^3*y^8 + 108660*x^3*y^7 + 57858*x^3*y^6 - 966117*x^3*y^5 - 3538308*x^3*y^4 - 5793507*x^3*y^3 - 5074944*x^3*y^2 - 2309760*x^3*y - 430080*x^3 + 4650*x^2*y^9 + 50780*x^2*y^8 + 223320*x^2*y^7 + 438296*x^2*y^6 + 136410*x^2*y^5 - 1030340*x^2*y^4 - 2083500*x^2*y^3 - 1843520*x^2*y^2 - 809024*x^2*y - 143360*x^2 + 2325*x*y^9 + 23700*x*y^8 + 97065*x*y^7 + 192448*x*y^6 + 152535*x*y^5 - 92820*x*y^4 - 313045*x*y^3 - 285120*x*y^2 - 121152*x*y - 20480*x, rfl, fun _ _ _ _ => rfl⟩

theorem dxr4_spec {R : Type u} [CommRing R] (x y : R) : Classical.choose dxr4_ex R x y = -20480*x^8*y^4 - 81920*x^8*y^3 - 122880*x^8*y^2 - 81920*x^8*y - 20480*x^8 - 72800*x^7*y^5 - 394688*x^7*y^4 - 897120*x^7*y^3 - 1044736*x^7*y^2 - 612864*x^7*y - 143360*x^7 - 90240*x^6*y^6 - 653088*x^6*y^5 - 2061696*x^6*y^4 - 3624288*x^6*y^3 - 3652032*x^6*y^2 - 1956672*x^6*y - 430080*x^6 - 41600*x^5*y^7 - 425520*x^5*y^6 - 1876945*x^5*y^5 - 4779540*x^5*y^4 - 7450500*x^5*y^3 - 6904640*x^5*y^2 - 3457600*x^5*y - 716800*x^5 - 1280*x^4*y^8 - 62700*x^4*y^7 - 525672*x^4*y^6 - 2246856*x^4*y^5 - 5692808*x^4*y^4 - 8664464*x^4*y^3 - 7691008*x^4*y^2 - 3653760*x^4*y - 716800*x^4 + 2400*x^3*y^9 + 27150*x^3*y^8 + 108660*x^3*y^7 + 57858*x^3*y^6 - 966117*x^3*y^5 - 3538308*x^3*y^4 - 5793507*x^3*y^3 - 5074944*x^3*y^2 - 2309760*x^3*y - 430080*x^3 + 4650*x^2*y^9 + 50780*x^2*y^8 + 223320*x^2*y^7 + 438296*x^2*y^6 + 136410*x^2*y^5 - 1030340*x^2*y^4 - 2083500*x^2*y^3 - 1843520*x^2*y^2 - 809024*x^2*y - 143360*x^2 + 2325*x*y^9 + 23700*x*y^8 + 97065*x*y^7 + 192448*x*y^6 + 152535*x*y^5 - 92820*x*y^4 - 313045*x*y^3 - 285120*x*y^2 - 121152*x*y - 20480*x :=
  (Classical.choose_spec dxr4_ex).2 R x y

theorem dys4_ex : ∃ f : ∀ (R : Type u) [CommRing R], R → R → R, (8 : ℕ) = 8 ∧
    ∀ (R : Type u) [CommRing R] (x y : R), f R x y = 7200*x^7*y^5 + 39808*x^7*y^4 + 79008*x^7*y^3 + 67392*x^7*y^2 + 20992*x^7*y + 40320*x^6*y^6 + 264800*x^6*y^5 + 723072*x^6*y^4 + 984096*x^6*y^3 + 655680*x^6*y^2 + 170176*x^6*y + 80640*x^5*y^7 + 640674*x^5*y^6 + 2281275*x^5*y^5 + 4404736*x^5*y^4 + 4704804*x^5*y^3 + 2601440*x^5*y^2 + 580160*x^5*y + 69120*x^4*y^8 + 692202*x^4*y^7 + 3229092*x^4*y^6 + 8508590*x^4*y^5 + 13124168*x^4*y^4 + 11674548*x^4*y^3 + 5535872*x^4*y^2 + 1082880*x^4*y + 21600*x^3*y^9 + 316120*x^3*y^8 + 2103528*x^3*y^7 + 7756896*x^3*y^6 + 16775215*x^3*y^5 + 21728188*x^3*y^4 + 16584957*x^3*y^3 + 6882816*x^3*y^2 + 1198720*x^3*y + 39600*x^2*y^9 + 554160*x^2*y^8 + 3243828*x^2*y^7 + 10099512*x^2*y^6 + 18444800*x^2*y^5 + 20483480*x^2*y^4 + 13647900*x^2*y^3 + 5027648*x^2*y^2 + 788672*x^2*y + 46125*x*y^9 + 560240*x*y^8 + 2684717*x*y^7 + 6920376*x*y^6 + 10710775*x*y^5 + 10308280*x*y^4 + 6066735*x*y^3 + 2005472*x*y^2 + 286016*x*y + 28800*y^9 + 245760*y^8 + 913920*y^7 + 1935360*y^6 + 2553600*y^5 + 2150400*y^4 + 1128960*y^3 + 337920*y^2 + 44160*y :=
  ⟨fun (R : Type u) [CommRing R] (x y : R) => 7200*x^7*y^5 + 39808*x^7*y^4 + 79008*x^7*y^3 + 67392*x^7*y^2 + 20992*x^7*y + 40320*x^6*y^6 + 264800*x^6*y^5 + 723072*x^6*y^4 + 984096*x^6*y^3 + 655680*x^6*y^2 + 170176*x^6*y + 80640*x^5*y^7 + 640674*x^5*y^6 + 2281275*x^5*y^5 + 4404736*x^5*y^4 + 4704804*x^5*y^3 + 2601440*x^5*y^2 + 580160*x^5*y + 69120*x^4*y^8 + 692202*x^4*y^7 + 3229092*x^4*y^6 + 8508590*x^4*y^5 + 13124168*x^4*y^4 + 11674548*x^4*y^3 + 5535872*x^4*y^2 + 1082880*x^4*y + 21600*x^3*y^9 + 316120*x^3*y^8 + 2103528*x^3*y^7 + 7756896*x^3*y^6 + 16775215*x^3*y^5 + 21728188*x^3*y^4 + 16584957*x^3*y^3 + 6882816*x^3*y^2 + 1198720*x^3*y + 39600*x^2*y^9 + 554160*x^2*y^8 + 3243828*x^2*y^7 + 10099512*x^2*y^6 + 18444800*x^2*y^5 + 20483480*x^2*y^4 + 13647900*x^2*y^3 + 5027648*x^2*y^2 + 788672*x^2*y + 46125*x*y^9 + 560240*x*y^8 + 2684717*x*y^7 + 6920376*x*y^6 + 10710775*x*y^5 + 10308280*x*y^4 + 6066735*x*y^3 + 2005472*x*y^2 + 286016*x*y + 28800*y^9 + 245760*y^8 + 913920*y^7 + 1935360*y^6 + 2553600*y^5 + 2150400*y^4 + 1128960*y^3 + 337920*y^2 + 44160*y, rfl, fun _ _ _ _ => rfl⟩

theorem dys4_spec {R : Type u} [CommRing R] (x y : R) : Classical.choose dys4_ex R x y = 7200*x^7*y^5 + 39808*x^7*y^4 + 79008*x^7*y^3 + 67392*x^7*y^2 + 20992*x^7*y + 40320*x^6*y^6 + 264800*x^6*y^5 + 723072*x^6*y^4 + 984096*x^6*y^3 + 655680*x^6*y^2 + 170176*x^6*y + 80640*x^5*y^7 + 640674*x^5*y^6 + 2281275*x^5*y^5 + 4404736*x^5*y^4 + 4704804*x^5*y^3 + 2601440*x^5*y^2 + 580160*x^5*y + 69120*x^4*y^8 + 692202*x^4*y^7 + 3229092*x^4*y^6 + 8508590*x^4*y^5 + 13124168*x^4*y^4 + 11674548*x^4*y^3 + 5535872*x^4*y^2 + 1082880*x^4*y + 21600*x^3*y^9 + 316120*x^3*y^8 + 2103528*x^3*y^7 + 7756896*x^3*y^6 + 16775215*x^3*y^5 + 21728188*x^3*y^4 + 16584957*x^3*y^3 + 6882816*x^3*y^2 + 1198720*x^3*y + 39600*x^2*y^9 + 554160*x^2*y^8 + 3243828*x^2*y^7 + 10099512*x^2*y^6 + 18444800*x^2*y^5 + 20483480*x^2*y^4 + 13647900*x^2*y^3 + 5027648*x^2*y^2 + 788672*x^2*y + 46125*x*y^9 + 560240*x*y^8 + 2684717*x*y^7 + 6920376*x*y^6 + 10710775*x*y^5 + 10308280*x*y^4 + 6066735*x*y^3 + 2005472*x*y^2 + 286016*x*y + 28800*y^9 + 245760*y^8 + 913920*y^7 + 1935360*y^6 + 2553600*y^5 + 2150400*y^4 + 1128960*y^3 + 337920*y^2 + 44160*y :=
  (Classical.choose_spec dys4_ex).2 R x y

theorem dxFrho_ex : ∃ f : ∀ (R : Type u) [CommRing R], R → R → R, (9 : ℕ) = 9 ∧
    ∀ (R : Type u) [CommRing R] (x y : R), f R x y = 128*x^4*y^2 + 256*x^4*y + 128*x^4 + 192*x^3*y^3 + 792*x^3*y^2 + 984*x^3*y + 384*x^3 + 64*x^2*y^4 + 522*x^2*y^3 + 1260*x^2*y^2 + 1184*x^2*y + 384*x^2 + 61*x*y^4 + 322*x*y^3 + 589*x*y^2 + 456*x*y + 128*x :=
  ⟨fun (R : Type u) [CommRing R] (x y : R) => 128*x^4*y^2 + 256*x^4*y + 128*x^4 + 192*x^3*y^3 + 792*x^3*y^2 + 984*x^3*y + 384*x^3 + 64*x^2*y^4 + 522*x^2*y^3 + 1260*x^2*y^2 + 1184*x^2*y + 384*x^2 + 61*x*y^4 + 322*x*y^3 + 589*x*y^2 + 456*x*y + 128*x, rfl, fun _ _ _ _ => rfl⟩

theorem dxFrho_spec {R : Type u} [CommRing R] (x y : R) : Classical.choose dxFrho_ex R x y = 128*x^4*y^2 + 256*x^4*y + 128*x^4 + 192*x^3*y^3 + 792*x^3*y^2 + 984*x^3*y + 384*x^3 + 64*x^2*y^4 + 522*x^2*y^3 + 1260*x^2*y^2 + 1184*x^2*y + 384*x^2 + 61*x*y^4 + 322*x*y^3 + 589*x*y^2 + 456*x*y + 128*x :=
  (Classical.choose_spec dxFrho_ex).2 R x y

theorem dyFrho_ex : ∃ f : ∀ (R : Type u) [CommRing R], R → R → R, (10 : ℕ) = 10 ∧
    ∀ (R : Type u) [CommRing R] (x y : R), f R x y = 64*x^4*y^2 + 64*x^4*y + 192*x^3*y^3 + 528*x^3*y^2 + 328*x^3*y + 128*x^2*y^4 + 783*x^2*y^3 + 1260*x^2*y^2 + 592*x^2*y + 244*x*y^4 + 966*x*y^3 + 1178*x*y^2 + 456*x*y + 128*y^4 + 384*y^3 + 384*y^2 + 128*y :=
  ⟨fun (R : Type u) [CommRing R] (x y : R) => 64*x^4*y^2 + 64*x^4*y + 192*x^3*y^3 + 528*x^3*y^2 + 328*x^3*y + 128*x^2*y^4 + 783*x^2*y^3 + 1260*x^2*y^2 + 592*x^2*y + 244*x*y^4 + 966*x*y^3 + 1178*x*y^2 + 456*x*y + 128*y^4 + 384*y^3 + 384*y^2 + 128*y, rfl, fun _ _ _ _ => rfl⟩

theorem dyFrho_spec {R : Type u} [CommRing R] (x y : R) : Classical.choose dyFrho_ex R x y = 64*x^4*y^2 + 64*x^4*y + 192*x^3*y^3 + 528*x^3*y^2 + 328*x^3*y + 128*x^2*y^4 + 783*x^2*y^3 + 1260*x^2*y^2 + 592*x^2*y + 244*x*y^4 + 966*x*y^3 + 1178*x*y^2 + 456*x*y + 128*y^4 + 384*y^3 + 384*y^2 + 128*y :=
  (Classical.choose_spec dyFrho_ex).2 R x y

theorem dxFsig_ex : ∃ f : ∀ (R : Type u) [CommRing R], R → R → R, (11 : ℕ) = 11 ∧
    ∀ (R : Type u) [CommRing R] (x y : R), f R x y = 16*x^2*y + 16*x^2 + 13*x*y^2 + 30*x*y + 16*x :=
  ⟨fun (R : Type u) [CommRing R] (x y : R) => 16*x^2*y + 16*x^2 + 13*x*y^2 + 30*x*y + 16*x, rfl, fun _ _ _ _ => rfl⟩

theorem dxFsig_spec {R : Type u} [CommRing R] (x y : R) : Classical.choose dxFsig_ex R x y = 16*x^2*y + 16*x^2 + 13*x*y^2 + 30*x*y + 16*x :=
  (Classical.choose_spec dxFsig_ex).2 R x y

theorem dyFsig_ex : ∃ f : ∀ (R : Type u) [CommRing R], R → R → R, (12 : ℕ) = 12 ∧
    ∀ (R : Type u) [CommRing R] (x y : R), f R x y = 8*x^2*y + 26*x*y^2 + 30*x*y + 15*y^3 + 36*y^2 + 21*y :=
  ⟨fun (R : Type u) [CommRing R] (x y : R) => 8*x^2*y + 26*x*y^2 + 30*x*y + 15*y^3 + 36*y^2 + 21*y, rfl, fun _ _ _ _ => rfl⟩

theorem dyFsig_spec {R : Type u} [CommRing R] (x y : R) : Classical.choose dyFsig_ex R x y = 8*x^2*y + 26*x*y^2 + 30*x*y + 15*y^3 + 36*y^2 + 21*y :=
  (Classical.choose_spec dyFsig_ex).2 R x y

theorem dxNN_ex : ∃ f : ∀ (R : Type u) [CommRing R], R → R → R, (13 : ℕ) = 13 ∧
    ∀ (R : Type u) [CommRing R] (x y : R), f R x y = 2*x^2*y + 2*x^2 + x*y^2 + 3*x*y + 2*x :=
  ⟨fun (R : Type u) [CommRing R] (x y : R) => 2*x^2*y + 2*x^2 + x*y^2 + 3*x*y + 2*x, rfl, fun _ _ _ _ => rfl⟩

theorem dxNN_spec {R : Type u} [CommRing R] (x y : R) : Classical.choose dxNN_ex R x y = 2*x^2*y + 2*x^2 + x*y^2 + 3*x*y + 2*x :=
  (Classical.choose_spec dxNN_ex).2 R x y

theorem dyNN_ex : ∃ f : ∀ (R : Type u) [CommRing R], R → R → R, (14 : ℕ) = 14 ∧
    ∀ (R : Type u) [CommRing R] (x y : R), f R x y = x^2*y + 2*x*y^2 + 3*x*y + 2*y^2 + 2*y :=
  ⟨fun (R : Type u) [CommRing R] (x y : R) => x^2*y + 2*x*y^2 + 3*x*y + 2*y^2 + 2*y, rfl, fun _ _ _ _ => rfl⟩

theorem dyNN_spec {R : Type u} [CommRing R] (x y : R) : Classical.choose dyNN_ex R x y = x^2*y + 2*x*y^2 + 3*x*y + 2*y^2 + 2*y :=
  (Classical.choose_spec dyNN_ex).2 R x y

theorem E1_ex : ∃ f : ∀ (R : Type u) [CommRing R], R → R → R, (15 : ℕ) = 15 ∧
    ∀ (R : Type u) [CommRing R] (x y : R), f R x y = 256*x^6*y^2 + 768*x^6*y + 768*x^6 + 928*x^5*y^3 + 4416*x^5*y^2 + 7584*x^5*y + 5632*x^5 + 1248*x^4*y^4 + 8592*x^4*y^3 + 22320*x^4*y^2 + 27680*x^4*y + 16544*x^4 + 736*x^3*y^5 + 7313*x^3*y^4 + 27332*x^3*y^3 + 50660*x^3*y^2 + 50000*x^3*y + 25216*x^3 + 160*x^2*y^6 + 2674*x^2*y^5 + 14792*x^2*y^4 + 39610*x^2*y^3 + 58244*x^2*y^2 + 48256*x^2*y + 21184*x^2 + 305*x*y^6 + 3124*x*y^5 + 12646*x*y^4 + 26980*x*y^3 + 33265*x*y^2 + 23920*x*y + 9344*x + 160*y^6 + 1216*y^5 + 3936*y^4 + 7040*y^3 + 7520*y^2 + 4800*y + 1696 :=
  ⟨fun (R : Type u) [CommRing R] (x y : R) => 256*x^6*y^2 + 768*x^6*y + 768*x^6 + 928*x^5*y^3 + 4416*x^5*y^2 + 7584*x^5*y + 5632*x^5 + 1248*x^4*y^4 + 8592*x^4*y^3 + 22320*x^4*y^2 + 27680*x^4*y + 16544*x^4 + 736*x^3*y^5 + 7313*x^3*y^4 + 27332*x^3*y^3 + 50660*x^3*y^2 + 50000*x^3*y + 25216*x^3 + 160*x^2*y^6 + 2674*x^2*y^5 + 14792*x^2*y^4 + 39610*x^2*y^3 + 58244*x^2*y^2 + 48256*x^2*y + 21184*x^2 + 305*x*y^6 + 3124*x*y^5 + 12646*x*y^4 + 26980*x*y^3 + 33265*x*y^2 + 23920*x*y + 9344*x + 160*y^6 + 1216*y^5 + 3936*y^4 + 7040*y^3 + 7520*y^2 + 4800*y + 1696, rfl, fun _ _ _ _ => rfl⟩

theorem E1_spec {R : Type u} [CommRing R] (x y : R) : Classical.choose E1_ex R x y = 256*x^6*y^2 + 768*x^6*y + 768*x^6 + 928*x^5*y^3 + 4416*x^5*y^2 + 7584*x^5*y + 5632*x^5 + 1248*x^4*y^4 + 8592*x^4*y^3 + 22320*x^4*y^2 + 27680*x^4*y + 16544*x^4 + 736*x^3*y^5 + 7313*x^3*y^4 + 27332*x^3*y^3 + 50660*x^3*y^2 + 50000*x^3*y + 25216*x^3 + 160*x^2*y^6 + 2674*x^2*y^5 + 14792*x^2*y^4 + 39610*x^2*y^3 + 58244*x^2*y^2 + 48256*x^2*y + 21184*x^2 + 305*x*y^6 + 3124*x*y^5 + 12646*x*y^4 + 26980*x*y^3 + 33265*x*y^2 + 23920*x*y + 9344*x + 160*y^6 + 1216*y^5 + 3936*y^4 + 7040*y^3 + 7520*y^2 + 4800*y + 1696 :=
  (Classical.choose_spec E1_ex).2 R x y

theorem GG_ex : ∃ f : ∀ (R : Type u) [CommRing R], R → R → R, (16 : ℕ) = 16 ∧
    ∀ (R : Type u) [CommRing R] (x y : R), f R x y = 256*x^6*y^6 + 768*x^6*y^5 + 768*x^6*y^4 + 256*x^6*y^3 + 1536*x^5*y^6 + 5632*x^5*y^5 + 7584*x^5*y^4 + 4416*x^5*y^3 + 928*x^5*y^2 + 3840*x^4*y^6 + 16544*x^4*y^5 + 27680*x^4*y^4 + 22320*x^4*y^3 + 8592*x^4*y^2 + 1248*x^4*y + 5120*x^3*y^6 + 25216*x^3*y^5 + 50000*x^3*y^4 + 50660*x^3*y^3 + 27332*x^3*y^2 + 7313*x^3*y + 736*x^3 + 3840*x^2*y^6 + 21184*x^2*y^5 + 48256*x^2*y^4 + 58244*x^2*y^3 + 39610*x^2*y^2 + 14792*x^2*y + 2674*x^2 + 1536*x*y^6 + 9344*x*y^5 + 23920*x*y^4 + 33265*x*y^3 + 26980*x*y^2 + 12646*x*y + 3124*x + 256*y^6 + 1696*y^5 + 4800*y^4 + 7520*y^3 + 7040*y^2 + 3936*y + 1216 :=
  ⟨fun (R : Type u) [CommRing R] (x y : R) => 256*x^6*y^6 + 768*x^6*y^5 + 768*x^6*y^4 + 256*x^6*y^3 + 1536*x^5*y^6 + 5632*x^5*y^5 + 7584*x^5*y^4 + 4416*x^5*y^3 + 928*x^5*y^2 + 3840*x^4*y^6 + 16544*x^4*y^5 + 27680*x^4*y^4 + 22320*x^4*y^3 + 8592*x^4*y^2 + 1248*x^4*y + 5120*x^3*y^6 + 25216*x^3*y^5 + 50000*x^3*y^4 + 50660*x^3*y^3 + 27332*x^3*y^2 + 7313*x^3*y + 736*x^3 + 3840*x^2*y^6 + 21184*x^2*y^5 + 48256*x^2*y^4 + 58244*x^2*y^3 + 39610*x^2*y^2 + 14792*x^2*y + 2674*x^2 + 1536*x*y^6 + 9344*x*y^5 + 23920*x*y^4 + 33265*x*y^3 + 26980*x*y^2 + 12646*x*y + 3124*x + 256*y^6 + 1696*y^5 + 4800*y^4 + 7520*y^3 + 7040*y^2 + 3936*y + 1216, rfl, fun _ _ _ _ => rfl⟩

theorem GG_spec {R : Type u} [CommRing R] (x y : R) : Classical.choose GG_ex R x y = 256*x^6*y^6 + 768*x^6*y^5 + 768*x^6*y^4 + 256*x^6*y^3 + 1536*x^5*y^6 + 5632*x^5*y^5 + 7584*x^5*y^4 + 4416*x^5*y^3 + 928*x^5*y^2 + 3840*x^4*y^6 + 16544*x^4*y^5 + 27680*x^4*y^4 + 22320*x^4*y^3 + 8592*x^4*y^2 + 1248*x^4*y + 5120*x^3*y^6 + 25216*x^3*y^5 + 50000*x^3*y^4 + 50660*x^3*y^3 + 27332*x^3*y^2 + 7313*x^3*y + 736*x^3 + 3840*x^2*y^6 + 21184*x^2*y^5 + 48256*x^2*y^4 + 58244*x^2*y^3 + 39610*x^2*y^2 + 14792*x^2*y + 2674*x^2 + 1536*x*y^6 + 9344*x*y^5 + 23920*x*y^4 + 33265*x*y^3 + 26980*x*y^2 + 12646*x*y + 3124*x + 256*y^6 + 1696*y^5 + 4800*y^4 + 7520*y^3 + 7040*y^2 + 3936*y + 1216 :=
  (Classical.choose_spec GG_ex).2 R x y

theorem QQ_ex : ∃ f : ∀ (R : Type u) [CommRing R], R → R → R, (17 : ℕ) = 17 ∧
    ∀ (R : Type u) [CommRing R] (x y : R), f R x y = 1 + x * y + y ^ 2 :=
  ⟨fun (R : Type u) [CommRing R] (x y : R) => 1 + x * y + y ^ 2, rfl, fun _ _ _ _ => rfl⟩

theorem QQ_spec {R : Type u} [CommRing R] (x y : R) : Classical.choose QQ_ex R x y = 1 + x * y + y ^ 2 :=
  (Classical.choose_spec QQ_ex).2 R x y


section Core

variable {A : Type*} [CommRing A]


lemma der_one {D : A →+ A} (hD : (∀ p₁ p₂, D (p₁ * p₂) = p₁ * D p₂ + D p₁ * p₂)) : D 1 = 0 := by
  have h := hD 1 1
  simp only [one_mul, mul_one] at h
  linear_combination -h

lemma der_natCast {D : A →+ A} (hD : (∀ p₁ p₂, D (p₁ * p₂) = p₁ * D p₂ + D p₁ * p₂)) (n : ℕ) : D (n : A) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, map_add, ih, (der_one hD), add_zero]

lemma der_intCast {D : A →+ A} (hD : (∀ p₁ p₂, D (p₁ * p₂) = p₁ * D p₂ + D p₁ * p₂)) (n : ℤ) : D (n : A) = 0 := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using (der_natCast hD) m
  · rw [Int.cast_neg, map_neg, Int.cast_natCast, (der_natCast hD), neg_zero]

lemma der_ofNat {D : A →+ A} (hD : (∀ p₁ p₂, D (p₁ * p₂) = p₁ * D p₂ + D p₁ * p₂)) (n : ℕ) [n.AtLeastTwo] :
    D (no_index (OfNat.ofNat n) : A) = 0 := by
  rw [← Nat.cast_ofNat]; exact (der_natCast hD) n

lemma der_pow {D : A →+ A} (hD : (∀ p₁ p₂, D (p₁ * p₂) = p₁ * D p₂ + D p₁ * p₂)) (a : A) (k : ℕ) : D (a ^ (k + 1)) = ((k : A) + 1) * a ^ k * D a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, hD, ih]
    push_cast
    ring

lemma der_pow' {D : A →+ A} (hD : (∀ p₁ p₂, D (p₁ * p₂) = p₁ * D p₂ + D p₁ * p₂)) (a : A) (k : ℕ) : D (a ^ k) = (k : A) * a ^ (k - 1) * D a := by
  rcases k with _ | k
  · simp [(der_one hD)]
  · rw [(der_pow hD), Nat.add_sub_cancel]; push_cast; ring

lemma der_inv {D : A →+ A} (hD : (∀ p₁ p₂, D (p₁ * p₂) = p₁ * D p₂ + D p₁ * p₂)) (u ui : A) (h : u * ui = 1) : D ui = -ui ^ 2 * D u := by
  have h1 := hD u ui
  rw [h, (der_one hD)] at h1
  linear_combination (-ui) * h1 - D ui * h




lemma hs_eq (c : ℕ → ℤ) (P : A) (m : ℕ) : (∑ κ ∈ Finset.range (m + 1), (15 * (Nat.cast κ) + 8) * (Int.cast (c κ)) * P ^ κ) = 15 * P * (∑ κ ∈ Finset.range m, ((Nat.cast κ) + 1) * (Int.cast (c (κ + 1))) * P ^ κ) + 8 * (∑ κ ∈ Finset.range (m + 1), (Int.cast (c κ)) * P ^ κ) := by
  induction m with
  | zero => simp []
  | succ m ih =>
    have h1 : (∑ κ ∈ Finset.range (m + 2), (15 * (Nat.cast κ) + 8) * (Int.cast (c κ)) * P ^ κ) = (∑ κ ∈ Finset.range (m + 1), (15 * (Nat.cast κ) + 8) * (Int.cast (c κ)) * P ^ κ) + (15 * ((m + 1 : ℕ) : A) + 8) * (c (m + 1) : A) * P ^ (m + 1) :=
      Finset.sum_range_succ _ _
    have h2 : (∑ κ ∈ Finset.range (m + 1), ((Nat.cast κ) + 1) * (Int.cast (c (κ + 1))) * P ^ κ) = (∑ κ ∈ Finset.range m, ((Nat.cast κ) + 1) * (Int.cast (c (κ + 1))) * P ^ κ) + ((m : A) + 1) * (c (m + 1) : A) * P ^ m := Finset.sum_range_succ _ _
    have h3 : (∑ κ ∈ Finset.range (m + 2), (Int.cast (c κ)) * P ^ κ) = (∑ κ ∈ Finset.range (m + 1), (Int.cast (c κ)) * P ^ κ) + (c (m + 1) : A) * P ^ (m + 1) := Finset.sum_range_succ _ _
    rw [h1, h2, h3, ih, pow_succ]
    push_cast
    ring

lemma key_poly (c : ℕ → ℤ) (hc0 : c 0 = 1) (hc1 : c 1 = -4)
    (hrec : ∀ k : ℕ, ((k : ℤ) + 2) * c (k + 2) + (8 * ((k : ℤ) + 2) - 4) * c (k + 1) + 20 * ((k : ℤ) + 1) * c k = 0)
    (P : A) (m : ℕ) :
    (1 + 8 * P + 20 * P ^ 2) * (∑ κ ∈ Finset.range m, ((Nat.cast κ) + 1) * (Int.cast (c (κ + 1))) * P ^ κ) + (4 + 20 * P) * (∑ κ ∈ Finset.range (m + 1), (Int.cast (c κ)) * P ^ κ)
      = ((m : A) + 1) * P ^ m * (-(c (m + 1) : A) + 20 * (c m : A) * P) := by
  induction m with
  | zero =>
    simp only [ Finset.range_zero, Finset.sum_empty, Finset.range_one, Finset.sum_singleton, hc0, hc1,
      pow_zero, zero_add]
    push_cast
    ring
  | succ m ih =>
    have h2 : (∑ κ ∈ Finset.range (m + 1), ((Nat.cast κ) + 1) * (Int.cast (c (κ + 1))) * P ^ κ) = (∑ κ ∈ Finset.range m, ((Nat.cast κ) + 1) * (Int.cast (c (κ + 1))) * P ^ κ) + ((m : A) + 1) * (c (m + 1) : A) * P ^ m := Finset.sum_range_succ _ _
    have h3 : (∑ κ ∈ Finset.range (m + 2), (Int.cast (c κ)) * P ^ κ) = (∑ κ ∈ Finset.range (m + 1), (Int.cast (c κ)) * P ^ κ) + (c (m + 1) : A) * P ^ (m + 1) := Finset.sum_range_succ _ _
    have hr := congrArg (Int.cast : ℤ → A) (hrec m)
    push_cast at hr
    rw [h2, h3]
    push_cast
    linear_combination ih + P ^ (m + 1) * hr

lemma der_gs {D : A →+ A} (hD : (∀ p₁ p₂, D (p₁ * p₂) = p₁ * D p₂ + D p₁ * p₂)) (c : ℕ → ℤ) (P : A) (m : ℕ) :
    D ((∑ κ ∈ Finset.range (m + 1), (Int.cast (c κ)) * P ^ κ)) = (∑ κ ∈ Finset.range m, ((Nat.cast κ) + 1) * (Int.cast (c (κ + 1))) * P ^ κ) * D P := by
  induction m with
  | zero => simp [ (der_intCast hD)]
  | succ m ih =>
    have h2 : (∑ κ ∈ Finset.range (m + 1), ((Nat.cast κ) + 1) * (Int.cast (c (κ + 1))) * P ^ κ) = (∑ κ ∈ Finset.range m, ((Nat.cast κ) + 1) * (Int.cast (c (κ + 1))) * P ^ κ) + ((m : A) + 1) * (c (m + 1) : A) * P ^ m := Finset.sum_range_succ _ _
    have h3 : (∑ κ ∈ Finset.range (m + 2), (Int.cast (c κ)) * P ^ κ) = (∑ κ ∈ Finset.range (m + 1), (Int.cast (c κ)) * P ^ κ) + (c (m + 1) : A) * P ^ (m + 1) := Finset.sum_range_succ _ _
    rw [h3, map_add, ih, h2, hD, (der_pow hD), (der_intCast hD)]
    ring

theorem core_exact {θx θy : A →+ A} (hx : (∀ p₁ p₂, θx (p₁ * p₂) = p₁ * θx p₂ + θx p₁ * p₂)) (hy : (∀ p₁ p₂, θy (p₁ * p₂) = p₁ * θy p₂ + θy p₁ * p₂)) (P R S T : A)
    (C1 : θx R + θy S + 4 * (4 + 20 * P) * T = 32)
    (C2 : 60 * P - (R * θx P + S * θy P) = 4 * (1 + 8 * P + 20 * P ^ 2) * T)
    (c : ℕ → ℤ) (hc0 : c 0 = 1) (hc1 : c 1 = -4)
    (hrec : ∀ k : ℕ, ((k : ℤ) + 2) * c (k + 2) + (8 * ((k : ℤ) + 2) - 4) * c (k + 1) + 20 * ((k : ℤ) + 1) * c k = 0)
    (m : ℕ) :
    4 * (∑ κ ∈ Finset.range (m + 1), (15 * (Nat.cast κ) + 8) * (Int.cast (c κ)) * P ^ κ) - 4 * (((m : A) + 1) * P ^ m * (-(c (m + 1) : A) + 20 * (c m : A) * P)) * T
      = θx (R * (∑ κ ∈ Finset.range (m + 1), (Int.cast (c κ)) * P ^ κ)) + θy (S * (∑ κ ∈ Finset.range (m + 1), (Int.cast (c κ)) * P ^ κ)) := by
  rw [hs_eq, ← key_poly c hc0 hc1 hrec P m, hx, hy, der_gs hx, der_gs hy]
  linear_combination (-((∑ κ ∈ Finset.range (m + 1), (Int.cast (c κ)) * P ^ κ))) * C1 + (∑ κ ∈ Finset.range m, ((Nat.cast κ) + 1) * (Int.cast (c (κ + 1))) * P ^ κ) * C2

theorem core_ct {K : Type*} [AddCommGroup K] {θx θy : A →+ A} (hx : (∀ p₁ p₂, θx (p₁ * p₂) = p₁ * θx p₂ + θx p₁ * p₂)) (hy : (∀ p₁ p₂, θy (p₁ * p₂) = p₁ * θy p₂ + θy p₁ * p₂)) (CT : A →+ K)
    (hcx : ∀ f, CT (θx f) = 0) (hcy : ∀ f, CT (θy f) = 0) (P R S T : A)
    (C1 : θx R + θy S + 4 * (4 + 20 * P) * T = 32)
    (C2 : 60 * P - (R * θx P + S * θy P) = 4 * (1 + 8 * P + 20 * P ^ 2) * T)
    (c : ℕ → ℤ) (hc0 : c 0 = 1) (hc1 : c 1 = -4)
    (hrec : ∀ k : ℕ, ((k : ℤ) + 2) * c (k + 2) + (8 * ((k : ℤ) + 2) - 4) * c (k + 1) + 20 * ((k : ℤ) + 1) * c k = 0)
    (m : ℕ) :
    CT (4 * (∑ κ ∈ Finset.range (m + 1), (15 * (Nat.cast κ) + 8) * (Int.cast (c κ)) * P ^ κ)) = CT (4 * (((m : A) + 1) * P ^ m * (-(c (m + 1) : A) + 20 * (c m : A) * P)) * T) := by
  have h := core_exact hx hy P R S T C1 C2 c hc0 hc1 hrec m
  have h2 := congrArg CT h
  rw [map_sub, map_add, hcx, hcy, add_zero, sub_eq_zero] at h2
  exact h2

end Core

section Hahn

open HahnSeries

variable {Γ : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]
variable {R : Type*} [CommRing R]

theorem tmap_ex (ψ : Γ → R →+ R) :
    ∃ D : HahnSeries Γ R →+ HahnSeries Γ R, ∀ f g, (D f).coeff g = ψ g (f.coeff g) := by
  refine ⟨{ toFun := fun f => { coeff := fun g => ψ g (f.coeff g),
                                isPWO_support' := f.isPWO_support.mono (by
                                  intro g hg
                                  simp only [Function.mem_support] at hg ⊢
                                  intro h
                                  exact hg (by rw [h, map_zero])) },
            map_zero' := ?_, map_add' := ?_ }, fun f g => rfl⟩
  · ext; simp
  · intro f g; ext a; simp [HahnSeries.coeff_add]

lemma tmap_support (ψ : Γ → R →+ R) (D : HahnSeries Γ R →+ HahnSeries Γ R)
    (hD : ∀ f g, (D f).coeff g = ψ g (f.coeff g)) (f : HahnSeries Γ R) : (D f).support ⊆ f.support := by
  intro g hg
  simp only [HahnSeries.mem_support, hD] at hg ⊢
  intro h
  exact hg (by rw [h, map_zero])

lemma tmap_mul (ψ : Γ → R →+ R) (hψ : ∀ a b r s, ψ (a + b) (r * s) = r * ψ b s + ψ a r * s)
    (D : HahnSeries Γ R →+ HahnSeries Γ R) (hD : ∀ f g, (D f).coeff g = ψ g (f.coeff g))
    (f g : HahnSeries Γ R) : D (f * g) = f * D g + D f * g := by
  ext a
  have sf : (D f).support ⊆ f.support := tmap_support ψ D hD f
  have sg : (D g).support ⊆ g.support := tmap_support ψ D hD g
  rw [HahnSeries.coeff_add, hD, HahnSeries.coeff_mul,
    HahnSeries.coeff_mul_right' g.isPWO_support sg,
    HahnSeries.coeff_mul_left' f.isPWO_support sf, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun ij hij => ?_)
  have h3 : ij.1 + ij.2 = a := by
    first
    | exact (Finset.mem_addAntidiagonal.1 hij).2.2
    | exact (Finset.mem_antidiagonal.1 hij).2.2
  rw [← h3, hψ, hD, hD]

lemma tmap_single (ψ : Γ → R →+ R) (D : HahnSeries Γ R →+ HahnSeries Γ R)
    (hD : ∀ f g, (D f).coeff g = ψ g (f.coeff g)) (g : Γ) (r : R) :
    D (HahnSeries.single g r) = HahnSeries.single g (ψ g r) := by
  ext a
  rw [hD, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs with h
  · rw [h]
  · simp

end Hahn

section CTP

open Polynomial

variable {A K : Type*} [CommRing A] [CommRing K]

lemma ct_poly (CT : A →+ K) (x xi y yi : A)
    (hm : ∀ a b c d : ℕ, CT (x ^ a * xi ^ b * (y ^ c * yi ^ d)) = if a = b ∧ c = d then 1 else 0)
    (F G : Polynomial ℤ) (a b : ℕ) :
    CT (aeval x F * xi ^ a * (aeval y G * yi ^ b)) = ((F.coeff a * G.coeff b : ℤ) : K) := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range]
  simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum]
  have e : ∀ i l : ℕ, CT (F.coeff i • x ^ i * xi ^ a * (G.coeff l • y ^ l * yi ^ b))
      = ((F.coeff i * G.coeff l : ℤ) : K) * (if i = a ∧ l = b then 1 else 0) := by
    intro i l
    rw [show F.coeff i • x ^ i * xi ^ a * (G.coeff l • y ^ l * yi ^ b)
        = (F.coeff i * G.coeff l) • (x ^ i * xi ^ a * (y ^ l * yi ^ b)) by
      rw [zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]; push_cast; ring, map_zsmul, hm, zsmul_eq_mul]
  simp_rw [e]
  by_cases ha : a ∈ Finset.range (F.natDegree + 1)
  · by_cases hb : b ∈ Finset.range (G.natDegree + 1)
    · rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
      · simp
      · intro l _ hl; simp [hl]
      · intro hb'; exact absurd hb hb'
      · intro i _ hi; apply Finset.sum_eq_zero; intro l _; simp [hi]
      · intro ha'; exact absurd ha ha'
    · have hG : G.coeff b = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        simp only [Finset.mem_range] at hb; omega
      rw [hG, mul_zero, Int.cast_zero]
      apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro l hl
      have : l ≠ b := fun h => hb (h ▸ hl)
      simp [this]
  · have hF : F.coeff a = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      simp only [Finset.mem_range] at ha; omega
    rw [hF, zero_mul, Int.cast_zero]
    apply Finset.sum_eq_zero; intro i hi; apply Finset.sum_eq_zero; intro l _
    have : i ≠ a := fun h => ha (h ▸ hi)
    simp [this]

theorem ct_Ppow (CT : A →+ K) (x xi y yi : A)
    (hm : ∀ a b c d : ℕ, CT (x ^ a * xi ^ b * (y ^ c * yi ^ d)) = if a = b ∧ c = d then 1 else 0)
    (k : ℕ) :
    CT (((1 + x) * (1 + y) * (1 + x + y) * xi * yi) ^ k)
      = ((∑ j ∈ Finset.range (k + 1), ((k.choose j) ^ 2 * (k + j).choose j : ℕ) : ℤ) : K) := by
  have e1 : ((1 + x) * (1 + y) * (1 + x + y) * xi * yi) ^ k
      = ∑ j ∈ Finset.range (k + 1), (k.choose j : A) *
          (aeval x ((X + 1) ^ (k + j) : ℤ[X]) * xi ^ k * (aeval y (X ^ (k - j) * (X + 1) ^ k : ℤ[X]) * yi ^ k)) := by
    have h3 : (1 + x + y) ^ k = ∑ j ∈ Finset.range (k + 1), (1 + x) ^ j * y ^ (k - j) * (k.choose j : A) :=
      add_pow (1 + x) y k
    rw [mul_pow, mul_pow, mul_pow, mul_pow, h3, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [map_pow, map_add, aeval_X, map_one, map_mul]
    ring
  rw [e1, map_sum]
  have e2 : ∀ j ∈ Finset.range (k + 1), CT ((k.choose j : A) *
          (aeval x ((X + 1) ^ (k + j) : ℤ[X]) * xi ^ k * (aeval y (X ^ (k - j) * (X + 1) ^ k : ℤ[X]) * yi ^ k)))
      = (((k.choose j) ^ 2 * (k + j).choose j : ℕ) : ℤ) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← nsmul_eq_mul, map_nsmul, ct_poly CT x xi y yi hm, coeff_X_add_one_pow, coeff_X_pow_mul',
      if_pos (Nat.sub_le k j), coeff_X_add_one_pow, Nat.sub_sub_self hjk, nsmul_eq_mul]
    rw [show (k + j).choose k = (k + j).choose j from Nat.choose_symm_add]
    push_cast
    ring
  rw [Finset.sum_congr rfl e2]
  push_cast
  rfl

end CTP

section TRec

open Polynomial


lemma tt_zero : t 0 = 1 := by simp [t]

lemma tt_one : t 1 = 4 := by
  simp only [t, pow_one]
  rw [coeff_sub, coeff_add, coeff_X_pow, coeff_one]
  rw [show (4 : ℤ[X]) * X = C 4 * X by simp, coeff_C_mul_X]
  norm_num

lemma tt_rec (k : ℕ) :
    ((k : ℤ) + 2) * t (k + 2) - (8 * ((k : ℤ) + 2) - 4) * t (k + 1) + 20 * ((k : ℤ) + 1) * t k = 0 := by
  set F : ℤ[X] := X ^ 2 + 4 * X - 1 with hF
  set G : ℤ[X] := F ^ (k + 1) * (X ^ 2 + 1) with hG
  have hd : derivative G = (((k + 1 : ℕ) : ℤ[X]) * F ^ k * (2 * X + 4)) * (X ^ 2 + 1) + F ^ (k + 1) * (2 * X) := by
    rw [hG, derivative_mul, derivative_pow, hF]
    simp only [derivative_sub, derivative_add, derivative_X_pow, derivative_mul, derivative_X,
      derivative_one, derivative_ofNat, Nat.add_sub_cancel]
    simp only [map_add, map_one, map_natCast, map_ofNat]
    push_cast
    ring
  have key : X * derivative G - (((k + 2 : ℕ) : ℤ[X])) * G
      = ((k + 2 : ℕ) : ℤ[X]) * F ^ (k + 2) - (C (8 * ((k : ℤ) + 2) - 4)) * (X * F ^ (k + 1))
        + C (20 * ((k : ℤ) + 1)) * (X ^ 2 * F ^ k) := by
    rw [hd, hG]
    simp only [map_sub, map_mul, map_add, map_ofNat, map_natCast, C_1]
    push_cast
    rw [hF]
    ring
  have hc := congrArg (fun p : ℤ[X] => p.coeff (k + 2)) key
  have c1 : (X * derivative G).coeff (k + 2) = G.coeff (k + 2) * (((k + 1 : ℕ) : ℤ) + 1) := by
    rw [show k + 2 = (k + 1) + 1 from rfl, coeff_X_mul, coeff_derivative]
  have c2 : (((k + 2 : ℕ) : ℤ[X]) * G).coeff (k + 2) = ((k + 2 : ℕ) : ℤ) * G.coeff (k + 2) :=
    coeff_natCast_mul
  have c3 : (((k + 2 : ℕ) : ℤ[X]) * F ^ (k + 2)).coeff (k + 2) = ((k + 2 : ℕ) : ℤ) * t (k + 2) := by
    rw [coeff_natCast_mul, t, ← hF]
  have c4 : (C (8 * ((k : ℤ) + 2) - 4) * (X * F ^ (k + 1))).coeff (k + 2) = (8 * ((k : ℤ) + 2) - 4) * t (k + 1) := by
    rw [coeff_C_mul, show k + 2 = (k + 1) + 1 from rfl, coeff_X_mul, t, ← hF]
  have c5 : (C (20 * ((k : ℤ) + 1)) * (X ^ 2 * F ^ k)).coeff (k + 2) = (20 * ((k : ℤ) + 1)) * t k := by
    rw [coeff_C_mul, coeff_X_pow_mul', if_pos (by omega), show k + 2 - 2 = k by omega, t, ← hF]
  simp only [coeff_sub, coeff_add] at hc
  rw [c1, c2, c3, c4, c5] at hc
  push_cast at hc
  linear_combination -hc


lemma cc_zero : ((-1 : ℤ) ^ 0 * t 0 : ℤ) = 1 := by simp [ tt_zero]
lemma cc_one : ((-1 : ℤ) ^ 1 * t 1 : ℤ) = -4 := by simp [ tt_one]

lemma cc_rec (k : ℕ) :
    ((k : ℤ) + 2) * ((-1 : ℤ) ^ (k + 2) * t (k + 2) : ℤ) + (8 * ((k : ℤ) + 2) - 4) * ((-1 : ℤ) ^ (k + 1) * t (k + 1) : ℤ) + 20 * ((k : ℤ) + 1) * ((-1 : ℤ) ^ k * t k : ℤ) = 0 := by
  have h := tt_rec k
  simp only [ pow_succ]
  linear_combination ((-1 : ℤ) ^ k) * h

end TRec

section Poly

variable {R : Type*} [CommRing R] (x y : R)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem idI1 : (Classical.choose Frho_ex _ x y) * (Classical.choose Fsig_ex _ x y) * ((Classical.choose dxr4_ex _ x y) - (Classical.choose r4_ex _ x y) + (Classical.choose dys4_ex _ x y) - (Classical.choose s4_ex _ x y))
    - (Classical.choose r4_ex _ x y) * ((Classical.choose Frho_ex _ x y) * (Classical.choose dxFsig_ex _ x y) + (Classical.choose dxFrho_ex _ x y) * (Classical.choose Fsig_ex _ x y))
    - (Classical.choose s4_ex _ x y) * ((Classical.choose Frho_ex _ x y) * (Classical.choose dyFsig_ex _ x y) + (Classical.choose dyFrho_ex _ x y) * (Classical.choose Fsig_ex _ x y))
    + 4 * (4 * x * y + 20 * (Classical.choose NN_ex _ x y)) * (Classical.choose num_ex _ x y) * ((Classical.choose Frho_ex _ x y) * (Classical.choose Fsig_ex _ x y))
    = 32 * x * y * ((Classical.choose Frho_ex _ x y) * (Classical.choose Fsig_ex _ x y)) ^ 2 := by
  simp only [NN_spec, Frho_spec, Fsig_spec, r4_spec, s4_spec, dxr4_spec, dys4_spec, dxFrho_spec, dyFrho_spec, dxFsig_spec, dyFsig_spec, num_spec]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem idI2 : 60 * (Classical.choose NN_ex _ x y) * x * y * ((Classical.choose Frho_ex _ x y) * (Classical.choose Fsig_ex _ x y)) - ((Classical.choose r4_ex _ x y) * ((Classical.choose dxNN_ex _ x y) - (Classical.choose NN_ex _ x y)) + (Classical.choose s4_ex _ x y) * ((Classical.choose dyNN_ex _ x y) - (Classical.choose NN_ex _ x y)))
    = 4 * (x ^ 2 * y ^ 2 + 8 * (Classical.choose NN_ex _ x y) * x * y + 20 * (Classical.choose NN_ex _ x y) ^ 2) * (Classical.choose num_ex _ x y) := by
  simp only [NN_spec, Frho_spec, Fsig_spec, r4_spec, s4_spec, dxNN_spec, dyNN_spec, num_spec]
  ring

end Poly

section Der

variable {A : Type*} [CommRing A]

set_option maxHeartbeats 0 in
theorem derx_r4 {D : A →+ A} (hD : (∀ p₁ p₂, D (p₁ * p₂) = p₁ * D p₂ + D p₁ * p₂)) (x y : A) (hx : D x = x) (hy : D y = 0) : D ((Classical.choose r4_ex _ x y)) = (Classical.choose dxr4_ex _ x y) := by
  have h' : ∀ a b, D (a * b) = a * D b + D a * b := hD
  simp only [r4_spec, dxr4_spec]
  simp only [map_add, map_sub, map_neg, h', (der_pow' hD), hx, hy, (der_ofNat hD), (der_one hD), mul_zero, zero_mul, add_zero,
    zero_add, sub_zero, mul_one]
  ring

set_option maxHeartbeats 0 in
theorem derx_Frho {D : A →+ A} (hD : (∀ p₁ p₂, D (p₁ * p₂) = p₁ * D p₂ + D p₁ * p₂)) (x y : A) (hx : D x = x) (hy : D y = 0) : D ((Classical.choose Frho_ex _ x y)) = (Classical.choose dxFrho_ex _ x y) := by
  have h' : ∀ a b, D (a * b) = a * D b + D a * b := hD
  simp only [Frho_spec, dxFrho_spec]
  simp only [map_add, map_sub, map_neg, h', (der_pow' hD), hx, hy, (der_ofNat hD), (der_one hD), mul_zero, zero_mul, add_zero,
    zero_add, sub_zero, mul_one]
  ring

set_option maxHeartbeats 0 in
theorem derx_Fsig {D : A →+ A} (hD : (∀ p₁ p₂, D (p₁ * p₂) = p₁ * D p₂ + D p₁ * p₂)) (x y : A) (hx : D x = x) (hy : D y = 0) : D ((Classical.choose Fsig_ex _ x y)) = (Classical.choose dxFsig_ex _ x y) := by
  have h' : ∀ a b, D (a * b) = a * D b + D a * b := hD
  simp only [Fsig_spec, dxFsig_spec]
  simp only [map_add, map_sub, map_neg, h', (der_pow' hD), hx, hy, (der_ofNat hD), (der_one hD), mul_zero, zero_mul, add_zero,
    zero_add, sub_zero, mul_one]
  ring

set_option maxHeartbeats 0 in
theorem derx_NN {D : A →+ A} (hD : (∀ p₁ p₂, D (p₁ * p₂) = p₁ * D p₂ + D p₁ * p₂)) (x y : A) (hx : D x = x) (hy : D y = 0) : D ((Classical.choose NN_ex _ x y)) = (Classical.choose dxNN_ex _ x y) := by
  have h' : ∀ a b, D (a * b) = a * D b + D a * b := hD
  simp only [NN_spec, dxNN_spec]
  simp only [map_add, map_sub, map_neg, h', (der_pow' hD), hx, hy, (der_ofNat hD), (der_one hD), mul_zero, zero_mul, add_zero,
    zero_add, sub_zero, mul_one]
  ring

set_option maxHeartbeats 0 in
theorem dery_s4 {D : A →+ A} (hD : (∀ p₁ p₂, D (p₁ * p₂) = p₁ * D p₂ + D p₁ * p₂)) (x y : A) (hx : D x = 0) (hy : D y = y) : D ((Classical.choose s4_ex _ x y)) = (Classical.choose dys4_ex _ x y) := by
  have h' : ∀ a b, D (a * b) = a * D b + D a * b := hD
  simp only [s4_spec, dys4_spec]
  simp only [map_add, map_sub, map_neg, h', (der_pow' hD), hx, hy, (der_ofNat hD), (der_one hD), mul_zero, zero_mul, add_zero,
    zero_add, sub_zero, mul_one]
  ring

set_option maxHeartbeats 0 in
theorem dery_Frho {D : A →+ A} (hD : (∀ p₁ p₂, D (p₁ * p₂) = p₁ * D p₂ + D p₁ * p₂)) (x y : A) (hx : D x = 0) (hy : D y = y) : D ((Classical.choose Frho_ex _ x y)) = (Classical.choose dyFrho_ex _ x y) := by
  have h' : ∀ a b, D (a * b) = a * D b + D a * b := hD
  simp only [Frho_spec, dyFrho_spec]
  simp only [map_add, map_sub, map_neg, h', (der_pow' hD), hx, hy, (der_ofNat hD), (der_one hD), mul_zero, zero_mul, add_zero,
    zero_add, sub_zero, mul_one]
  ring

set_option maxHeartbeats 0 in
theorem dery_Fsig {D : A →+ A} (hD : (∀ p₁ p₂, D (p₁ * p₂) = p₁ * D p₂ + D p₁ * p₂)) (x y : A) (hx : D x = 0) (hy : D y = y) : D ((Classical.choose Fsig_ex _ x y)) = (Classical.choose dyFsig_ex _ x y) := by
  have h' : ∀ a b, D (a * b) = a * D b + D a * b := hD
  simp only [Fsig_spec, dyFsig_spec]
  simp only [map_add, map_sub, map_neg, h', (der_pow' hD), hx, hy, (der_ofNat hD), (der_one hD), mul_zero, zero_mul, add_zero,
    zero_add, sub_zero, mul_one]
  ring

set_option maxHeartbeats 0 in
theorem dery_NN {D : A →+ A} (hD : (∀ p₁ p₂, D (p₁ * p₂) = p₁ * D p₂ + D p₁ * p₂)) (x y : A) (hx : D x = 0) (hy : D y = y) : D ((Classical.choose NN_ex _ x y)) = (Classical.choose dyNN_ex _ x y) := by
  have h' : ∀ a b, D (a * b) = a * D b + D a * b := hD
  simp only [NN_spec, dyNN_spec]
  simp only [map_add, map_sub, map_neg, h', (der_pow' hD), hx, hy, (der_ofNat hD), (der_one hD), mul_zero, zero_mul, add_zero,
    zero_add, sub_zero, mul_one]
  ring

theorem C1_core {θx θy : A →+ A} (hx : (∀ p₁ p₂, θx (p₁ * p₂) = p₁ * θx p₂ + θx p₁ * p₂)) (hy : (∀ p₁ p₂, θy (p₁ * p₂) = p₁ * θy p₂ + θy p₁ * p₂)) (x xi y yi Ei : A)
    (Fr Fs N nm r s dxr dys dxFr dyFr dxFs dyFs : A) (dr : θx r = dxr) (ds : θy s = dys) (dFrx : θx Fr = dxFr) (dFsx : θx Fs = dxFs) (dFry : θy Fr = dyFr) (dFsy : θy Fs = dyFs)
    (I1 : Fr * Fs * (dxr - r + dys - s) - r * (Fr * dxFs + dxFr * Fs) - s * (Fr * dyFs + dyFr * Fs) + 4 * (4 * x * y + 20 * N) * nm * (Fr * Fs) = 32 * x * y * (Fr * Fs) ^ 2)
    (hxx : θx x = x) (hxy : θx y = 0) (hyx : θy x = 0) (hyy : θy y = y)
    (hxi : x * xi = 1) (hyi : y * yi = 1) (hE : Fr * Fs * Ei = 1) :
    θx (r * xi * yi * Ei) + θy (s * xi * yi * Ei)
      + 4 * (4 + 20 * (N * xi * yi)) * (nm * Ei) = 32 := by
  have hx' : ∀ a b, θx (a * b) = a * θx b + θx a * b := hx
  have hy' : ∀ a b, θy (a * b) = a * θy b + θy a * b := hy
  have a1 : θx xi = -xi ^ 2 * x := by rw [(der_inv hx) x xi hxi, hxx]
  have a2 : θx yi = 0 := by rw [(der_inv hx) y yi hyi, hxy]; ring
  have a3 : θx Ei = -Ei ^ 2 * (Fr * dxFs + dxFr * Fs) := by
    rw [(der_inv hx) _ Ei hE, hx', dFrx, dFsx]
  have b1 : θy xi = 0 := by rw [(der_inv hy) x xi hxi, hyx]; ring
  have b2 : θy yi = -yi ^ 2 * y := by rw [(der_inv hy) y yi hyi, hyy]
  have b3 : θy Ei = -Ei ^ 2 * (Fr * dyFs + dyFr * Fs) := by
    rw [(der_inv hy) _ Ei hE, hy', dFry, dFsy]
  rw [hx', hx', hx', hy', hy', hy', a1, a2, a3, b1, b2, b3, dr, ds]
  linear_combination (xi * yi * Ei ^ 2) * I1 + (Ei*yi*(32*Ei*y*Fr^2*Fs^2 - 16*Ei*y*Fr*Fs*nm - xi*r)) * hxi + (Ei*(32*Ei*Fr^2*Fs^2 - 16*Ei*Fr*Fs*nm - xi*yi*s)) * hyi + (-80*Ei*xi*yi*N*nm - Ei*xi*yi*dxr - Ei*xi*yi*dys + Ei*xi*yi*r + Ei*xi*yi*s + 32*Ei*Fr*Fs - 16*Ei*nm + 32) * hE

theorem C2_core {θx θy : A →+ A} (hx : (∀ p₁ p₂, θx (p₁ * p₂) = p₁ * θx p₂ + θx p₁ * p₂)) (hy : (∀ p₁ p₂, θy (p₁ * p₂) = p₁ * θy p₂ + θy p₁ * p₂)) (x xi y yi Ei : A)
    (Fr Fs N nm r s dxN dyN : A) (dNx : θx N = dxN) (dNy : θy N = dyN)
    (I2 : 60 * N * x * y * (Fr * Fs) - (r * (dxN - N) + s * (dyN - N))
    = 4 * (x ^ 2 * y ^ 2 + 8 * N * x * y + 20 * N ^ 2) * nm)
    (hxx : θx x = x) (hxy : θx y = 0) (hyx : θy x = 0) (hyy : θy y = y)
    (hxi : x * xi = 1) (hyi : y * yi = 1) (hE : Fr * Fs * Ei = 1) :
    60 * (N * xi * yi) - (r * xi * yi * Ei * θx (N * xi * yi)
      + s * xi * yi * Ei * θy (N * xi * yi))
      = 4 * (1 + 8 * (N * xi * yi) + 20 * (N * xi * yi) ^ 2) * (nm * Ei) := by
  have hx' : ∀ a b, θx (a * b) = a * θx b + θx a * b := hx
  have hy' : ∀ a b, θy (a * b) = a * θy b + θy a * b := hy
  have a1 : θx xi = -xi ^ 2 * x := by rw [(der_inv hx) x xi hxi, hxx]
  have a2 : θx yi = 0 := by rw [(der_inv hx) y yi hyi, hxy]; ring
  have b1 : θy xi = 0 := by rw [(der_inv hy) x xi hxi, hyx]; ring
  have b2 : θy yi = -yi ^ 2 * y := by rw [(der_inv hy) y yi hyi, hyy]
  rw [hx', hx', hy', hy', a1, a2, b1, b2, dNx, dNy]
  linear_combination (xi ^ 2 * yi ^ 2 * Ei) * I2 + (Ei*yi^2*(4*x*xi*y^2*nm + xi^2*N*r - 60*xi*y*Fr*Fs*N + 32*xi*y*N*nm + 4*y^2*nm)) * hxi + (Ei*(xi^2*yi^2*N*s - 60*xi*yi*Fr*Fs*N + 32*xi*yi*N*nm + 4*y*yi*nm + 4*nm)) * hyi + (-60*xi*yi*N) * hE

set_option maxHeartbeats 0 in
theorem C1_gen {θx θy : A →+ A} (hx : (∀ p₁ p₂, θx (p₁ * p₂) = p₁ * θx p₂ + θx p₁ * p₂)) (hy : (∀ p₁ p₂, θy (p₁ * p₂) = p₁ * θy p₂ + θy p₁ * p₂)) (x xi y yi Ei : A)
    (hxx : θx x = x) (hxy : θx y = 0) (hyx : θy x = 0) (hyy : θy y = y)
    (hxi : x * xi = 1) (hyi : y * yi = 1) (hE : (Classical.choose Frho_ex _ x y) * (Classical.choose Fsig_ex _ x y) * Ei = 1) :
    θx ((Classical.choose r4_ex _ x y) * xi * yi * Ei) + θy ((Classical.choose s4_ex _ x y) * xi * yi * Ei)
      + 4 * (4 + 20 * ((Classical.choose NN_ex _ x y) * xi * yi)) * ((Classical.choose num_ex _ x y) * Ei) = 32 :=
  C1_core hx hy x xi y yi Ei _ _ _ _ _ _ _ _ _ _ _ _ (derx_r4 hx x y hxx hxy) (dery_s4 hy x y hyx hyy)
    (derx_Frho hx x y hxx hxy) (derx_Fsig hx x y hxx hxy) (dery_Frho hy x y hyx hyy) (dery_Fsig hy x y hyx hyy)
    (idI1 x y) hxx hxy hyx hyy hxi hyi hE

set_option maxHeartbeats 0 in
theorem C2_gen {θx θy : A →+ A} (hx : (∀ p₁ p₂, θx (p₁ * p₂) = p₁ * θx p₂ + θx p₁ * p₂)) (hy : (∀ p₁ p₂, θy (p₁ * p₂) = p₁ * θy p₂ + θy p₁ * p₂)) (x xi y yi Ei : A)
    (hxx : θx x = x) (hxy : θx y = 0) (hyx : θy x = 0) (hyy : θy y = y)
    (hxi : x * xi = 1) (hyi : y * yi = 1) (hE : (Classical.choose Frho_ex _ x y) * (Classical.choose Fsig_ex _ x y) * Ei = 1) :
    60 * ((Classical.choose NN_ex _ x y) * xi * yi) - ((Classical.choose r4_ex _ x y) * xi * yi * Ei * θx ((Classical.choose NN_ex _ x y) * xi * yi)
      + (Classical.choose s4_ex _ x y) * xi * yi * Ei * θy ((Classical.choose NN_ex _ x y) * xi * yi))
      = 4 * (1 + 8 * ((Classical.choose NN_ex _ x y) * xi * yi) + 20 * ((Classical.choose NN_ex _ x y) * xi * yi) ^ 2) * ((Classical.choose num_ex _ x y) * Ei) :=
  C2_core hx hy x xi y yi Ei _ _ _ _ _ _ _ _ (derx_NN hx x y hxx hxy) (dery_NN hy x y hyx hyy)
    (idI2 x y) hxx hxy hyx hyy hxi hyi hE

end Der

section Units

variable {R : Type*} [CommRing R] (x y : R)


set_option maxHeartbeats 0 in
theorem E_split0 : (Classical.choose Frho_ex _ x y) * (Classical.choose Fsig_ex _ x y) = 256 * (1 + x) ^ 6 + y * (Classical.choose E1_ex _ x y) := by
  simp only [Frho_spec, Fsig_spec, E1_spec]
  ring

set_option maxHeartbeats 0 in
theorem E_split1 (yi : R) (h : y * yi = 1) :
    (Classical.choose Frho_ex _ x y) * (Classical.choose Fsig_ex _ x y) * yi ^ 7 = 5 * (32 * x ^ 2 + 61 * x + 32) + yi * (Classical.choose GG_ex _ x yi) := by
  simp only [Frho_spec, Fsig_spec, GG_spec]
  linear_combination (256*x^6*y^2*yi^6 + 768*x^6*y*yi^6 + 256*x^6*y*yi^5 + 768*x^6*yi^6 + 768*x^6*yi^5 + 256*x^6*yi^4 + 928*x^5*y^3*yi^6 + 4416*x^5*y^2*yi^6 + 928*x^5*y^2*yi^5 + 7584*x^5*y*yi^6 + 4416*x^5*y*yi^5 + 928*x^5*y*yi^4 + 5632*x^5*yi^6 + 7584*x^5*yi^5 + 4416*x^5*yi^4 + 928*x^5*yi^3 + 1248*x^4*y^4*yi^6 + 8592*x^4*y^3*yi^6 + 1248*x^4*y^3*yi^5 + 22320*x^4*y^2*yi^6 + 8592*x^4*y^2*yi^5 + 1248*x^4*y^2*yi^4 + 27680*x^4*y*yi^6 + 22320*x^4*y*yi^5 + 8592*x^4*y*yi^4 + 1248*x^4*y*yi^3 + 16544*x^4*yi^6 + 27680*x^4*yi^5 + 22320*x^4*yi^4 + 8592*x^4*yi^3 + 1248*x^4*yi^2 + 736*x^3*y^5*yi^6 + 7313*x^3*y^4*yi^6 + 736*x^3*y^4*yi^5 + 27332*x^3*y^3*yi^6 + 7313*x^3*y^3*yi^5 + 736*x^3*y^3*yi^4 + 50660*x^3*y^2*yi^6 + 27332*x^3*y^2*yi^5 + 7313*x^3*y^2*yi^4 + 736*x^3*y^2*yi^3 + 50000*x^3*y*yi^6 + 50660*x^3*y*yi^5 + 27332*x^3*y*yi^4 + 7313*x^3*y*yi^3 + 736*x^3*y*yi^2 + 25216*x^3*yi^6 + 50000*x^3*yi^5 + 50660*x^3*yi^4 + 27332*x^3*yi^3 + 7313*x^3*yi^2 + 736*x^3*yi + 160*x^2*y^6*yi^6 + 2674*x^2*y^5*yi^6 + 160*x^2*y^5*yi^5 + 14792*x^2*y^4*yi^6 + 2674*x^2*y^4*yi^5 + 160*x^2*y^4*yi^4 + 39610*x^2*y^3*yi^6 + 14792*x^2*y^3*yi^5 + 2674*x^2*y^3*yi^4 + 160*x^2*y^3*yi^3 + 58244*x^2*y^2*yi^6 + 39610*x^2*y^2*yi^5 + 14792*x^2*y^2*yi^4 + 2674*x^2*y^2*yi^3 + 160*x^2*y^2*yi^2 + 48256*x^2*y*yi^6 + 58244*x^2*y*yi^5 + 39610*x^2*y*yi^4 + 14792*x^2*y*yi^3 + 2674*x^2*y*yi^2 + 160*x^2*y*yi + 21184*x^2*yi^6 + 48256*x^2*yi^5 + 58244*x^2*yi^4 + 39610*x^2*yi^3 + 14792*x^2*yi^2 + 2674*x^2*yi + 160*x^2 + 305*x*y^6*yi^6 + 3124*x*y^5*yi^6 + 305*x*y^5*yi^5 + 12646*x*y^4*yi^6 + 3124*x*y^4*yi^5 + 305*x*y^4*yi^4 + 26980*x*y^3*yi^6 + 12646*x*y^3*yi^5 + 3124*x*y^3*yi^4 + 305*x*y^3*yi^3 + 33265*x*y^2*yi^6 + 26980*x*y^2*yi^5 + 12646*x*y^2*yi^4 + 3124*x*y^2*yi^3 + 305*x*y^2*yi^2 + 23920*x*y*yi^6 + 33265*x*y*yi^5 + 26980*x*y*yi^4 + 12646*x*y*yi^3 + 3124*x*y*yi^2 + 305*x*y*yi + 9344*x*yi^6 + 23920*x*yi^5 + 33265*x*yi^4 + 26980*x*yi^3 + 12646*x*yi^2 + 3124*x*yi + 305*x + 160*y^6*yi^6 + 1216*y^5*yi^6 + 160*y^5*yi^5 + 3936*y^4*yi^6 + 1216*y^4*yi^5 + 160*y^4*yi^4 + 7040*y^3*yi^6 + 3936*y^3*yi^5 + 1216*y^3*yi^4 + 160*y^3*yi^3 + 7520*y^2*yi^6 + 7040*y^2*yi^5 + 3936*y^2*yi^4 + 1216*y^2*yi^3 + 160*y^2*yi^2 + 4800*y*yi^6 + 7520*y*yi^5 + 7040*y*yi^4 + 3936*y*yi^3 + 1216*y*yi^2 + 160*y*yi + 1696*yi^6 + 4800*yi^5 + 7520*yi^4 + 7040*yi^3 + 3936*yi^2 + 1216*yi + 160) * h

theorem E1_map {S : Type*} [CommRing S] (f : R →+* S) : f ((Classical.choose E1_ex _ x y)) = (Classical.choose E1_ex _ (f x) (f y)) := by
  simp only [E1_spec]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_neg]

theorem GG_map {S : Type*} [CommRing S] (f : R →+* S) : f ((Classical.choose GG_ex _ x y)) = (Classical.choose GG_ex _ (f x) (f y)) := by
  simp only [GG_spec]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_neg]

theorem E1_mem {A : Type*} [CommRing A] (S : Subring A) (a b : A) (ha : a ∈ S) (hb : b ∈ S) : (Classical.choose E1_ex _ a b) ∈ S := by
  have h := E1_map (⟨a, ha⟩ : S) ⟨b, hb⟩ S.subtype
  simp only [Subring.coe_subtype] at h
  rw [← h]
  exact SetLike.coe_mem _

theorem GG_mem {A : Type*} [CommRing A] (S : Subring A) (a b : A) (ha : a ∈ S) (hb : b ∈ S) : (Classical.choose GG_ex _ a b) ∈ S := by
  have h := GG_map (⟨a, ha⟩ : S) ⟨b, hb⟩ S.subtype
  simp only [Subring.coe_subtype] at h
  rw [← h]
  exact SetLike.coe_mem _

end Units

section Char2

variable {R : Type*} [CommRing R]


variable {A : Type*} [CommRing A] {θx θy : A →+ A}

set_option maxHeartbeats 0 in
theorem dec_P (hx : (∀ p₁ p₂, θx (p₁ * p₂) = p₁ * θx p₂ + θx p₁ * p₂)) (hy : (∀ p₁ p₂, θy (p₁ * p₂) = p₁ * θy p₂ + θy p₁ * p₂)) (x xi y yi : A) (hxx : θx x = x) (hxy : θx y = 0)
    (hyx : θy x = 0) (hyy : θy y = y) (hxi : x * xi = 1) (hyi : y * yi = 1) (h2 : (2 : A) = 0) :
    (Classical.choose NN_ex _ x y) * xi * yi = 1 ^ 2 + θx (xi * yi + xi * y + x * yi + x) + θy (y) := by
  have hx' : ∀ a b, θx (a * b) = a * θx b + θx a * b := hx
  have hy' : ∀ a b, θy (a * b) = a * θy b + θy a * b := hy
  have a1 : θx xi = -xi := by rw [(der_inv hx) x xi hxi, hxx]; linear_combination (-xi) * hxi
  have a2 : θx yi = 0 := by rw [(der_inv hx) y yi hyi, hxy]; ring
  have b1 : θy xi = 0 := by rw [(der_inv hy) x xi hxi, hyx]; ring
  have b2 : θy yi = -yi := by rw [(der_inv hy) y yi hyi, hyy]; linear_combination (-yi) * hyi
  simp only [map_add, hx', hy', (der_pow' hx), (der_pow' hy), hxx, hxy, hyx, hyy, a1, a2, b1, b2]
  simp only [NN_spec]
  linear_combination (x*y*yi + x*yi + y^2*yi + 3*y*yi + 2*yi) * hxi + (x + xi*y + 2*xi + y + 3) * hyi + (xi*y + xi*yi + xi + yi + 1) * h2

set_option maxHeartbeats 0 in
theorem dec_T (hx : (∀ p₁ p₂, θx (p₁ * p₂) = p₁ * θx p₂ + θx p₁ * p₂)) (hy : (∀ p₁ p₂, θy (p₁ * p₂) = p₁ * θy p₂ + θy p₁ * p₂)) (x xi y yi : A) (hxx : θx x = x) (hxy : θx y = 0)
    (hyx : θy x = 0) (hyy : θy y = y) (hxi : x * xi = 1) (hyi : y * yi = 1) (h2 : (2 : A) = 0) :
    (Classical.choose num_ex _ x y) * xi * yi ^ 3 = (Classical.choose QQ_ex _ x y) ^ 2 + θx (x * y + x * y ^ 3 + x ^ 3 + x ^ 3 * y) + θy (yi + y ^ 3 + x ^ 2 * yi) := by
  have hx' : ∀ a b, θx (a * b) = a * θx b + θx a * b := hx
  have hy' : ∀ a b, θy (a * b) = a * θy b + θy a * b := hy
  have a1 : θx xi = -xi := by rw [(der_inv hx) x xi hxi, hxx]; linear_combination (-xi) * hxi
  have a2 : θx yi = 0 := by rw [(der_inv hx) y yi hyi, hxy]; ring
  have b1 : θy xi = 0 := by rw [(der_inv hy) x xi hxi, hyx]; ring
  have b2 : θy yi = -yi := by rw [(der_inv hy) y yi hyi, hyy]; linear_combination (-yi) * hyi
  simp only [map_add, hx', hy', (der_pow' hx), (der_pow' hy), hxx, hxy, hyx, hyy, a1, a2, b1, b2]
  simp only [num_spec, QQ_spec]
  linear_combination (32*x^5*y^3*yi^3 + 96*x^5*y^2*yi^3 + 96*x^5*y*yi^3 + 32*x^5*yi^3 + 66*x^4*y^4*yi^3 + 452*x^4*y^3*yi^3 + 898*x^4*y^2*yi^3 + 704*x^4*y*yi^3 + 192*x^4*yi^3 + 6*x^3*y^5*yi^3 + 529*x^3*y^4*yi^3 + 2099*x^3*y^3*yi^3 + 3114*x^3*y^2*yi^3 + 2018*x^3*y*yi^3 + 480*x^3*yi^3 - 58*x^2*y^6*yi^3 + 71*x^2*y^5*yi^3 + 1538*x^2*y^4*yi^3 + 4310*x^2*y^3*yi^3 + 5213*x^2*y^2*yi^3 + 2952*x^2*y*yi^3 + 640*x^2*yi^3 - 30*x*y^7*yi^3 - 117*x*y^6*yi^3 + 154*x*y^5*yi^3 + 1779*x*y^4*yi^3 + 4166*x*y^3*yi^3 + 4496*x*y^2*yi^3 + 2348*x*y*yi^3 + 480*x*yi^3 - 15*y^7*yi^3 - 117*y^6*yi^3 - 118*y^5*yi^3 + 590*y^4*yi^3 + 1725*y^3*yi^3 + 1895*y^2*yi^3 + 968*y*yi^3 + 192*yi^3) * hxi + (32*x^5*y^2*yi^2 + 96*x^5*y*yi^2 + 32*x^5*y*yi + 96*x^5*yi^2 + 96*x^5*yi + 32*x^5 + 66*x^4*y^3*yi^2 + 452*x^4*y^2*yi^2 + 66*x^4*y^2*yi + 898*x^4*y*yi^2 + 452*x^4*y*yi + 66*x^4*y + 704*x^4*yi^2 + 898*x^4*yi + 452*x^4 + 6*x^3*y^4*yi^2 + 529*x^3*y^3*yi^2 + 6*x^3*y^3*yi + 2099*x^3*y^2*yi^2 + 529*x^3*y^2*yi + 6*x^3*y^2 + 3114*x^3*y*yi^2 + 2099*x^3*y*yi + 529*x^3*y + 2018*x^3*yi^2 + 3114*x^3*yi + 2099*x^3 - 58*x^2*y^5*yi^2 + 71*x^2*y^4*yi^2 - 58*x^2*y^4*yi + 1538*x^2*y^3*yi^2 + 71*x^2*y^3*yi - 58*x^2*y^3 + 4310*x^2*y^2*yi^2 + 1538*x^2*y^2*yi + 71*x^2*y^2 + 5213*x^2*y*yi^2 + 4310*x^2*y*yi + 1538*x^2*y + 2952*x^2*yi^2 + 5213*x^2*yi + 4310*x^2 - 30*x*y^6*yi^2 - 117*x*y^5*yi^2 - 30*x*y^5*yi + 154*x*y^4*yi^2 - 117*x*y^4*yi - 30*x*y^4 + 1779*x*y^3*yi^2 + 154*x*y^3*yi - 117*x*y^3 + 4166*x*y^2*yi^2 + 1779*x*y^2*yi + 154*x*y^2 + 4496*x*y*yi^2 + 4166*x*y*yi + 1779*x*y + 2348*x*yi^2 + 4496*x*yi + 4166*x - 30*xi*y^6*yi^2 - 148*xi*y^5*yi^2 - 30*xi*y^5*yi - 258*xi*y^4*yi^2 - 148*xi*y^4*yi - 30*xi*y^4 - 120*xi*y^3*yi^2 - 258*xi*y^3*yi - 148*xi*y^3 + 190*xi*y^2*yi^2 - 120*xi*y^2*yi - 258*xi*y^2 + 300*xi*y*yi^2 + 190*xi*y*yi - 120*xi*y + 162*xi*yi^2 + 300*xi*yi + 190*xi - 15*y^6*yi^2 - 117*y^5*yi^2 - 15*y^5*yi - 118*y^4*yi^2 - 117*y^4*yi - 15*y^4 + 590*y^3*yi^2 - 118*y^3*yi - 117*y^3 + 1725*y^2*yi^2 + 590*y^2*yi - 118*y^2 + 1895*y*yi^2 + 1725*y*yi + 590*y + 968*yi^2 + 1895*yi + 1725) * hyi + (16*x^5*yi^3 + 48*x^5*yi^2 + 48*x^5*yi + 16*x^5 + 33*x^4*y + 96*x^4*yi^3 + 352*x^4*yi^2 + 449*x^4*yi + 226*x^4 + 3*x^3*y^2 + 263*x^3*y + 240*x^3*yi^3 + 1009*x^3*yi^2 + 1557*x^3*yi + 1048*x^3 - 29*x^2*y^3 + 35*x^2*y^2 + 769*x^2*y + 320*x^2*yi^3 + 1476*x^2*yi^2 + 2607*x^2*yi + 2155*x^2 - 15*x*y^4 - 60*x*y^3 + 77*x*y^2 + 888*x*y + 240*x*yi^3 + 1174*x*yi^2 + 2248*x*yi + 2083*x - 15*xi*y^4 - 74*xi*y^3 - 129*xi*y^2 - 60*xi*y + 16*xi*yi^3 + 81*xi*yi^2 + 150*xi*yi + 95*xi - 8*y^4 - 60*y^3 - 60*y^2 + 295*y + 96*yi^3 + 484*yi^2 + 948*yi + 862) * h2

set_option maxHeartbeats 0 in
theorem dec_H (hx : (∀ p₁ p₂, θx (p₁ * p₂) = p₁ * θx p₂ + θx p₁ * p₂)) (hy : (∀ p₁ p₂, θy (p₁ * p₂) = p₁ * θy p₂ + θy p₁ * p₂)) (x xi y yi : A) (hxx : θx x = x) (hxy : θx y = 0)
    (hyx : θy x = 0) (hyy : θy y = y) (hxi : x * xi = 1) (hyi : y * yi = 1) (h2 : (2 : A) = 0) :
    ((Classical.choose QQ_ex _ x y) + x) * (Classical.choose QQ_ex _ x y) = (Classical.choose QQ_ex _ x y) ^ 2 + θx (x + x * y ^ 2) + θy (x ^ 2 * y) := by
  have hx' : ∀ a b, θx (a * b) = a * θx b + θx a * b := hx
  have hy' : ∀ a b, θy (a * b) = a * θy b + θy a * b := hy
  have a1 : θx xi = -xi := by rw [(der_inv hx) x xi hxi, hxx]; linear_combination (-xi) * hxi
  have a2 : θx yi = 0 := by rw [(der_inv hx) y yi hyi, hxy]; ring
  have b1 : θy xi = 0 := by rw [(der_inv hy) x xi hxi, hyx]; ring
  have b2 : θy yi = -yi := by rw [(der_inv hy) y yi hyi, hyy]; linear_combination (-yi) * hyi
  simp only [map_add, hx', hy', (der_pow' hx), (der_pow' hy), hxx, hxy, hyx, hyy, a1, a2, b1, b2]
  simp only [QQ_spec]
  linear_combination (0) * hxi + (0) * hyi + (0) * h2

set_option maxHeartbeats 0 in
theorem dec_PT (hx : (∀ p₁ p₂, θx (p₁ * p₂) = p₁ * θx p₂ + θx p₁ * p₂)) (hy : (∀ p₁ p₂, θy (p₁ * p₂) = p₁ * θy p₂ + θy p₁ * p₂)) (x xi y yi : A) (hxx : θx x = x) (hxy : θx y = 0)
    (hyx : θy x = 0) (hyy : θy y = y) (hxi : x * xi = 1) (hyi : y * yi = 1) (h2 : (2 : A) = 0) :
    (Classical.choose NN_ex _ x y) * (Classical.choose num_ex _ x y) * xi ^ 2 * yi ^ 4 = ((Classical.choose QQ_ex _ x y) + x) ^ 2 + θx (xi * yi ^ 2 + xi * yi + xi + xi * y + xi * y ^ 2 + xi * y ^ 3 + xi * y ^ 4 + xi * y ^ 5 + x ^ 3 * yi ^ 2 + x ^ 3 * yi + x ^ 3 + x ^ 3 * y) + θy (yi + y + y ^ 3 + y ^ 5 + x ^ 4 * yi + x ^ 4 * y) := by
  have hx' : ∀ a b, θx (a * b) = a * θx b + θx a * b := hx
  have hy' : ∀ a b, θy (a * b) = a * θy b + θy a * b := hy
  have a1 : θx xi = -xi := by rw [(der_inv hx) x xi hxi, hxx]; linear_combination (-xi) * hxi
  have a2 : θx yi = 0 := by rw [(der_inv hx) y yi hyi, hxy]; ring
  have b1 : θy xi = 0 := by rw [(der_inv hy) x xi hxi, hyx]; ring
  have b2 : θy yi = -yi := by rw [(der_inv hy) y yi hyi, hyy]; linear_combination (-yi) * hyi
  simp only [map_add, hx', hy', (der_pow' hx), (der_pow' hy), hxx, hxy, hyx, hyy, a1, a2, b1, b2]
  simp only [NN_spec, num_spec, QQ_spec]
  linear_combination (32*x^7*xi*y^4*yi^4 + 128*x^7*xi*y^3*yi^4 + 192*x^7*xi*y^2*yi^4 + 128*x^7*xi*y*yi^4 + 32*x^7*xi*yi^4 + 98*x^6*xi*y^5*yi^4 + 710*x^6*xi*y^4*yi^4 + 1798*x^6*xi*y^3*yi^4 + 2114*x^6*xi*y^2*yi^4 + 1184*x^6*xi*y*yi^4 + 256*x^6*xi*yi^4 + 32*x^6*y^4*yi^4 + 128*x^6*y^3*yi^4 + 192*x^6*y^2*yi^4 + 128*x^6*y*yi^4 + 32*x^6*yi^4 + 72*x^5*xi*y^6*yi^4 + 1217*x^5*xi*y^5*yi^4 + 5174*x^5*xi*y^4*yi^4 + 9835*x^5*xi*y^3*yi^4 + 9552*x^5*xi*y^2*yi^4 + 4642*x^5*xi*y*yi^4 + 896*x^5*xi*yi^4 + 98*x^5*y^5*yi^4 + 710*x^5*y^4*yi^4 + 1798*x^5*y^3*yi^4 + 2114*x^5*y^2*yi^4 + 1184*x^5*y*yi^4 + 256*x^5*yi^4 - 52*x^4*xi*y^7*yi^4 + 626*x^4*xi*y^6*yi^4 + 5891*x^4*xi*y^5*yi^4 + 18185*x^4*xi*y^4*yi^4 + 28033*x^4*xi*y^3*yi^4 + 23425*x^4*xi*y^2*yi^4 + 10156*x^4*xi*y*yi^4 + 1792*x^4*xi*yi^4 + 72*x^4*y^6*yi^4 + 1217*x^4*y^5*yi^4 + 5174*x^4*y^4*yi^4 + 9835*x^4*y^3*yi^4 + 9552*x^4*y^2*yi^4 + 4642*x^4*y*yi^4 + 896*x^4*yi^4 - 88*x^3*xi*y^8*yi^4 - 244*x^3*xi*y^7*yi^4 + 2213*x^3*xi*y^6*yi^4 + 14162*x^3*xi*y^5*yi^4 + 35005*x^3*xi*y^4*yi^4 + 46218*x^3*xi*y^3*yi^4 + 34396*x^3*xi*y^2*yi^4 + 13630*x^3*xi*y*yi^4 + 2240*x^3*xi*yi^4 - 52*x^3*y^7*yi^4 + 626*x^3*y^6*yi^4 + 5891*x^3*y^5*yi^4 + 18185*x^3*y^4*yi^4 + 28033*x^3*y^3*yi^4 + 23425*x^3*y^2*yi^4 + 10156*x^3*y*yi^4 + 1792*x^3*yi^4 - 30*x^2*xi*y^9*yi^4 - 280*x^2*xi*y^8*yi^4 - 434*x^2*xi*y^7*yi^4 + 3394*x^2*xi*y^6*yi^4 + 17740*x^2*xi*y^5*yi^4 + 38238*x^2*xi*y^4*yi^4 + 45476*x^2*xi*y^3*yi^4 + 31136*x^2*xi*y^2*yi^4 + 11528*x^2*xi*y*yi^4 + 1792*x^2*xi*yi^4 - 88*x^2*y^8*yi^4 - 244*x^2*y^7*yi^4 + 2213*x^2*y^6*yi^4 + 14162*x^2*y^5*yi^4 + 35005*x^2*y^4*yi^4 + 46218*x^2*y^3*yi^4 + 34396*x^2*y^2*yi^4 + 13630*x^2*y*yi^4 + 2240*x^2*yi^4 - 45*x*xi*y^9*yi^4 - 369*x*xi*y^8*yi^4 - 787*x*xi*y^7*yi^4 + 1566*x*xi*y^6*yi^4 + 10759*x*xi*y^5*yi^4 + 22927*x*xi*y^4*yi^4 + 26099*x*xi*y^3*yi^4 + 17020*x*xi*y^2*yi^4 + 6014*x*xi*y*yi^4 + 896*x*xi*yi^4 - 30*x*y^9*yi^4 - 280*x*y^8*yi^4 - 434*x*y^7*yi^4 + 3394*x*y^6*yi^4 + 17740*x*y^5*yi^4 + 38238*x*y^4*yi^4 + 45476*x*y^3*yi^4 + 31136*x*y^2*yi^4 + 11528*x*y*yi^4 + 1792*x*yi^4 - 45*xi*y^9*yi^4 - 385*xi*y^8*yi^4 - 1129*xi*y^7*yi^4 - 953*xi*y^6*yi^4 + 2101*xi*y^5*yi^4 + 6565*xi*y^4*yi^4 + 7925*xi*y^3*yi^4 + 5141*xi*y^2*yi^4 + 1772*xi*y*yi^4 + 256*xi*yi^4 - 45*y^9*yi^4 - 369*y^8*yi^4 - 787*y^7*yi^4 + 1566*y^6*yi^4 + 10759*y^5*yi^4 + 22927*y^4*yi^4 + 26099*y^3*yi^4 + 17020*y^2*yi^4 + 6014*y*yi^4 + 896*yi^4) * hxi + (32*x^6*y^3*yi^3 + 128*x^6*y^2*yi^3 + 32*x^6*y^2*yi^2 + 192*x^6*y*yi^3 + 128*x^6*y*yi^2 + 32*x^6*y*yi + 128*x^6*yi^3 + 192*x^6*yi^2 + 128*x^6*yi + 32*x^6 + 98*x^5*y^4*yi^3 + 710*x^5*y^3*yi^3 + 98*x^5*y^3*yi^2 + 1798*x^5*y^2*yi^3 + 710*x^5*y^2*yi^2 + 98*x^5*y^2*yi + 2114*x^5*y*yi^3 + 1798*x^5*y*yi^2 + 710*x^5*y*yi + 98*x^5*y + 1184*x^5*yi^3 + 2114*x^5*yi^2 + 1798*x^5*yi + 710*x^5 + 72*x^4*y^5*yi^3 + 1217*x^4*y^4*yi^3 + 72*x^4*y^4*yi^2 + 5174*x^4*y^3*yi^3 + 1217*x^4*y^3*yi^2 + 72*x^4*y^3*yi + 9835*x^4*y^2*yi^3 + 5174*x^4*y^2*yi^2 + 1217*x^4*y^2*yi + 72*x^4*y^2 + 9552*x^4*y*yi^3 + 9835*x^4*y*yi^2 + 5174*x^4*y*yi + 1217*x^4*y + 4642*x^4*yi^3 + 9552*x^4*yi^2 + 9835*x^4*yi + 5174*x^4 - 52*x^3*y^6*yi^3 + 626*x^3*y^5*yi^3 - 52*x^3*y^5*yi^2 + 5891*x^3*y^4*yi^3 + 626*x^3*y^4*yi^2 - 52*x^3*y^4*yi + 18185*x^3*y^3*yi^3 + 5891*x^3*y^3*yi^2 + 626*x^3*y^3*yi - 52*x^3*y^3 + 28033*x^3*y^2*yi^3 + 18185*x^3*y^2*yi^2 + 5891*x^3*y^2*yi + 626*x^3*y^2 + 23425*x^3*y*yi^3 + 28033*x^3*y*yi^2 + 18185*x^3*y*yi + 5891*x^3*y + 10156*x^3*yi^3 + 23425*x^3*yi^2 + 28033*x^3*yi + 18185*x^3 - 88*x^2*y^7*yi^3 - 244*x^2*y^6*yi^3 - 88*x^2*y^6*yi^2 + 2213*x^2*y^5*yi^3 - 244*x^2*y^5*yi^2 - 88*x^2*y^5*yi + 14162*x^2*y^4*yi^3 + 2213*x^2*y^4*yi^2 - 244*x^2*y^4*yi - 88*x^2*y^4 + 35005*x^2*y^3*yi^3 + 14162*x^2*y^3*yi^2 + 2213*x^2*y^3*yi - 244*x^2*y^3 + 46218*x^2*y^2*yi^3 + 35005*x^2*y^2*yi^2 + 14162*x^2*y^2*yi + 2213*x^2*y^2 + 34396*x^2*y*yi^3 + 46218*x^2*y*yi^2 + 35005*x^2*y*yi + 14162*x^2*y + 13630*x^2*yi^3 + 34396*x^2*yi^2 + 46218*x^2*yi + 35005*x^2 - 30*x*y^8*yi^3 - 280*x*y^7*yi^3 - 30*x*y^7*yi^2 - 434*x*y^6*yi^3 - 280*x*y^6*yi^2 - 30*x*y^6*yi + 3394*x*y^5*yi^3 - 434*x*y^5*yi^2 - 280*x*y^5*yi - 30*x*y^5 + 17740*x*y^4*yi^3 + 3394*x*y^4*yi^2 - 434*x*y^4*yi - 280*x*y^4 + 38238*x*y^3*yi^3 + 17740*x*y^3*yi^2 + 3394*x*y^3*yi - 434*x*y^3 + 45476*x*y^2*yi^3 + 38238*x*y^2*yi^2 + 17740*x*y^2*yi + 3394*x*y^2 + 31136*x*y*yi^3 + 45476*x*y*yi^2 + 38238*x*y*yi + 17740*x*y + 11528*x*yi^3 + 31136*x*yi^2 + 45476*x*yi + 38238*x - 30*xi^2*y^8*yi^3 - 208*xi^2*y^7*yi^3 - 30*xi^2*y^7*yi^2 - 584*xi^2*y^6*yi^3 - 208*xi^2*y^6*yi^2 - 30*xi^2*y^6*yi - 784*xi^2*y^5*yi^3 - 584*xi^2*y^5*yi^2 - 208*xi^2*y^5*yi - 30*xi^2*y^5 - 308*xi^2*y^4*yi^3 - 784*xi^2*y^4*yi^2 - 584*xi^2*y^4*yi - 208*xi^2*y^4 + 560*xi^2*y^3*yi^3 - 308*xi^2*y^3*yi^2 - 784*xi^2*y^3*yi - 584*xi^2*y^3 + 952*xi^2*y^2*yi^3 + 560*xi^2*y^2*yi^2 - 308*xi^2*y^2*yi - 784*xi^2*y^2 + 656*xi^2*y*yi^3 + 952*xi^2*y*yi^2 + 560*xi^2*y*yi - 308*xi^2*y + 226*xi^2*yi^3 + 656*xi^2*yi^2 + 952*xi^2*yi + 560*xi^2 - 45*xi*y^8*yi^3 - 385*xi*y^7*yi^3 - 45*xi*y^7*yi^2 - 1129*xi*y^6*yi^3 - 385*xi*y^6*yi^2 - 45*xi*y^6*yi - 953*xi*y^5*yi^3 - 1129*xi*y^5*yi^2 - 385*xi*y^5*yi - 45*xi*y^5 + 2101*xi*y^4*yi^3 - 953*xi*y^4*yi^2 - 1129*xi*y^4*yi - 385*xi*y^4 + 6565*xi*y^3*yi^3 + 2101*xi*y^3*yi^2 - 953*xi*y^3*yi - 1129*xi*y^3 + 7925*xi*y^2*yi^3 + 6565*xi*y^2*yi^2 + 2101*xi*y^2*yi - 953*xi*y^2 + 5141*xi*y*yi^3 + 7925*xi*y*yi^2 + 6565*xi*y*yi + 2101*xi*y + 1772*xi*yi^3 + 5141*xi*yi^2 + 7925*xi*yi + 6565*xi - 45*y^8*yi^3 - 369*y^7*yi^3 - 45*y^7*yi^2 - 787*y^6*yi^3 - 369*y^6*yi^2 - 45*y^6*yi + 1566*y^5*yi^3 - 787*y^5*yi^2 - 369*y^5*yi - 45*y^5 + 10759*y^4*yi^3 + 1566*y^4*yi^2 - 787*y^4*yi - 369*y^4 + 22927*y^3*yi^3 + 10759*y^3*yi^2 + 1566*y^3*yi - 787*y^3 + 26099*y^2*yi^3 + 22927*y^2*yi^2 + 10759*y^2*yi + 1566*y^2 + 17020*y*yi^3 + 26099*y*yi^2 + 22927*y*yi + 10759*y + 6014*yi^3 + 17020*yi^2 + 26099*yi + 22927) * hyi + (16*x^6*yi^4 + 64*x^6*yi^3 + 96*x^6*yi^2 + 64*x^6*yi + 16*x^6 + 49*x^5*y + 128*x^5*yi^4 + 592*x^5*yi^3 + 1057*x^5*yi^2 + 899*x^5*yi + 355*x^5 + 36*x^4*y^2 + 608*x^4*y + 448*x^4*yi^4 + 2321*x^4*yi^3 + 4776*x^4*yi^2 + 4918*x^4*yi + 2587*x^4 - 26*x^3*y^3 + 313*x^3*y^2 + 2944*x^3*y + 896*x^3*yi^4 + 5078*x^3*yi^3 + 11711*x^3*yi^2 + 14015*x^3*yi + 9091*x^3 - 44*x^2*y^4 - 122*x^2*y^3 + 1106*x^2*y^2 + 7080*x^2*y + 1120*x^2*yi^4 + 6815*x^2*yi^3 + 17198*x^2*yi^2 + 23109*x^2*yi + 17502*x^2 - 15*x*y^5 - 140*x*y^4 - 218*x*y^3 + 1696*x*y^2 + 8869*x*y + 896*x*yi^4 + 5764*x*yi^3 + 15568*x*yi^2 + 22738*x*yi + 19118*x - 15*xi^2*y^5 - 104*xi^2*y^4 - 292*xi^2*y^3 - 392*xi^2*y^2 - 154*xi^2*y + 16*xi^2*yi^4 + 113*xi^2*yi^3 + 328*xi^2*yi^2 + 476*xi^2*yi + 280*xi^2 - 22*xi*y^5 - 192*xi*y^4 - 564*xi*y^3 - 476*xi*y^2 + 1051*xi*y + 128*xi*yi^4 + 886*xi*yi^3 + 2571*xi*yi^2 + 3963*xi*yi + 3283*xi - 25*y^5 - 185*y^4 - 395*y^3 + 782*y^2 + 5379*y + 448*yi^4 + 3007*yi^3 + 8510*yi^2 + 13050*yi + 11463) * h2

set_option maxHeartbeats 0 in
theorem dec_PH (hx : (∀ p₁ p₂, θx (p₁ * p₂) = p₁ * θx p₂ + θx p₁ * p₂)) (hy : (∀ p₁ p₂, θy (p₁ * p₂) = p₁ * θy p₂ + θy p₁ * p₂)) (x xi y yi : A) (hxx : θx x = x) (hxy : θx y = 0)
    (hyx : θy x = 0) (hyy : θy y = y) (hxi : x * xi = 1) (hyi : y * yi = 1) (h2 : (2 : A) = 0) :
    (Classical.choose NN_ex _ x y) * xi * yi * (((Classical.choose QQ_ex _ x y) + x) * (Classical.choose QQ_ex _ x y)) = ((Classical.choose QQ_ex _ x y) + x) ^ 2 + θx (xi * yi + xi * y + xi * y ^ 3 + xi * y ^ 5 + x * yi + x + x * y ^ 3 + x * y ^ 4 + x ^ 3 + x ^ 3 * y ^ 2) + θy (yi + y + y ^ 3 + y ^ 5 + x ^ 2 * yi + x ^ 2 * y ^ 3) := by
  have hx' : ∀ a b, θx (a * b) = a * θx b + θx a * b := hx
  have hy' : ∀ a b, θy (a * b) = a * θy b + θy a * b := hy
  have a1 : θx xi = -xi := by rw [(der_inv hx) x xi hxi, hxx]; linear_combination (-xi) * hxi
  have a2 : θx yi = 0 := by rw [(der_inv hx) y yi hyi, hxy]; ring
  have b1 : θy xi = 0 := by rw [(der_inv hy) x xi hxi, hyx]; ring
  have b2 : θy yi = -yi := by rw [(der_inv hy) y yi hyi, hyy]; linear_combination (-yi) * hyi
  simp only [map_add, hx', hy', (der_pow' hx), (der_pow' hy), hxx, hxy, hyx, hyy, a1, a2, b1, b2]
  simp only [NN_spec, QQ_spec]
  linear_combination (x^3*y^3*yi + 2*x^3*y^2*yi + x^3*y*yi + 3*x^2*y^4*yi + 7*x^2*y^3*yi + 8*x^2*y^2*yi + 5*x^2*y*yi + x^2*yi + 3*x*y^5*yi + 9*x*y^4*yi + 14*x*y^3*yi + 14*x*y^2*yi + 9*x*y*yi + 3*x*yi + y^6*yi + 5*y^5*yi + 9*y^4*yi + 12*y^3*yi + 11*y^2*yi + 7*y*yi + 3*yi) * hxi + (x^3*y^2 + 2*x^3*y + x^3 + 3*x^2*y^3 + 7*x^2*y^2 + 8*x^2*y + 5*x^2 + 3*x*y^4 + 9*x*y^3 + 14*x*y^2 + 14*x*y + 9*x + xi*y^5 + 2*xi*y^4 + 3*xi*y^3 + 4*xi*y^2 + 3*xi*y + 2*xi + y^5 + 5*y^4 + 9*y^3 + 12*y^2 + 11*y + 7) * hyi + (-x^3*y^2 + x^3*y - x^3 + 3*x^2*y^2 + 3*x^2*y + x^2*yi + 2*x^2 + x*y^4 + 3*x*y^3 + 6*x*y^2 + 6*x*y + x*yi + 3*x + xi*y^5 + xi*y^4 + 2*xi*y^3 + 2*xi*y^2 + 2*xi*y + xi*yi + xi - 2*y^5 + 2*y^4 + 3*y^3 + 5*y^2 + 5*y + 2*yi + 3) * h2

lemma der_sq_zero {D : A →+ A} (hD : (∀ p₁ p₂, D (p₁ * p₂) = p₁ * D p₂ + D p₁ * p₂)) (h2 : (2 : A) = 0) (F : A) : D (F ^ 2) = 0 := by
  rw [(der_pow' hD) F 2]
  simp only [Nat.cast_ofNat, h2, zero_mul]

lemma dec_scale (hx : (∀ p₁ p₂, θx (p₁ * p₂) = p₁ * θx p₂ + θx p₁ * p₂)) (hy : (∀ p₁ p₂, θy (p₁ * p₂) = p₁ * θy p₂ + θy p₁ * p₂)) (h2 : (2 : A) = 0) (Qi : A) {g C Rx Ry : A}
    (hdec : g = C ^ 2 + θx Rx + θy Ry) :
    g * Qi ^ 2 = (C * Qi) ^ 2 + θx (Rx * Qi ^ 2) + θy (Ry * Qi ^ 2) := by
  have hx' : ∀ a b, θx (a * b) = a * θx b + θx a * b := hx
  have hy' : ∀ a b, θy (a * b) = a * θy b + θy a * b := hy
  rw [hx', hy', (der_sq_zero hx) h2, (der_sq_zero hy) h2, hdec]
  ring

lemma ct_sq_mul {K : Type*} [AddCommGroup K] (hx : (∀ p₁ p₂, θx (p₁ * p₂) = p₁ * θx p₂ + θx p₁ * p₂)) (hy : (∀ p₁ p₂, θy (p₁ * p₂) = p₁ * θy p₂ + θy p₁ * p₂)) (h2 : (2 : A) = 0) (CT : A →+ K)
    (hcx : ∀ f, CT (θx f) = 0) (hcy : ∀ f, CT (θy f) = 0) (F f S : A)
    (hf : ∃ U V, f = S ^ 2 + θx U + θy V) : CT (F ^ 2 * f) = CT ((F * S) ^ 2) := by
  obtain ⟨U, V, hf⟩ := hf
  have hx' : ∀ a b, θx (a * b) = a * θx b + θx a * b := hx
  have hy' : ∀ a b, θy (a * b) = a * θy b + θy a * b := hy
  have e : F ^ 2 * f = (F * S) ^ 2 + θx (F ^ 2 * U) + θy (F ^ 2 * V) := by
    rw [hx', hy', (der_sq_zero hx) h2, (der_sq_zero hy) h2, hf]; ring
  rw [e, map_add, map_add, hcx, hcy, add_zero, add_zero]

theorem ct_all_one (hx : (∀ p₁ p₂, θx (p₁ * p₂) = p₁ * θx p₂ + θx p₁ * p₂)) (hy : (∀ p₁ p₂, θy (p₁ * p₂) = p₁ * θy p₂ + θy p₁ * p₂)) (h2 : (2 : A) = 0) (CT : A →+ ZMod 2)
    (hcx : ∀ f, CT (θx f) = 0) (hcy : ∀ f, CT (θy f) = 0) (hsq : ∀ F, CT (F ^ 2) = CT F) (h1 : CT 1 = 1)
    (P T H : A) (dP : ∃ U V, P = 1 ^ 2 + θx U + θy V) (dT : ∃ U V, T = 1 ^ 2 + θx U + θy V)
    (dH : ∃ U V, H = 1 ^ 2 + θx U + θy V) (dPT : ∃ U V, P * T = H ^ 2 + θx U + θy V)
    (dPH : ∃ U V, P * H = H ^ 2 + θx U + θy V) : ∀ m, CT (P ^ m * T) = 1 := by
  have sq := ct_sq_mul hx hy h2 CT hcx hcy
  have cP : ∀ k, CT (P ^ k) = 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
      · rcases Nat.eq_zero_or_pos j with rfl | hj
        · simpa using h1
        · rw [show P ^ (2 * j) = (P ^ j) ^ 2 by ring, hsq]
          exact ih j (by omega)
      · rw [show P ^ (2 * j + 1) = (P ^ j) ^ 2 * P by ring, sq _ _ _ dP, mul_one, hsq]
        exact ih j (by omega)
  have cH : ∀ k, CT (P ^ k * H) = 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
      · rw [show P ^ (2 * j) * H = (P ^ j) ^ 2 * H by ring, sq _ _ _ dH, mul_one, hsq]
        exact cP j
      · rw [show P ^ (2 * j + 1) * H = (P ^ j) ^ 2 * (P * H) by ring, sq _ _ _ dPH, hsq]
        exact ih j (by omega)
  intro m
  rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
  · rw [show P ^ (2 * j) * T = (P ^ j) ^ 2 * T by ring, sq _ _ _ dT, mul_one, hsq]
    exact cP j
  · rw [show P ^ (2 * j + 1) * T = (P ^ j) ^ 2 * (P * T) by ring, sq _ _ _ dPT, hsq]
    exact cH j

end Char2

section Char2b

variable {A : Type*} [CommRing A]

set_option maxHeartbeats 0 in
theorem E_char2 (x y : A) (h2 : (2 : A) = 0) : (Classical.choose Frho_ex _ x y) * (Classical.choose Fsig_ex _ x y) = x * y ^ 3 * (Classical.choose QQ_ex _ x y) ^ 2 := by
  simp only [Frho_spec, Fsig_spec, QQ_spec]
  linear_combination (128*x^6*y^3 + 384*x^6*y^2 + 384*x^6*y + 128*x^6 + 464*x^5*y^4 + 2208*x^5*y^3 + 3792*x^5*y^2 + 2816*x^5*y + 768*x^5 + 624*x^4*y^5 + 4296*x^4*y^4 + 11160*x^4*y^3 + 13840*x^4*y^2 + 8272*x^4*y + 1920*x^4 + 368*x^3*y^6 + 3656*x^3*y^5 + 13666*x^3*y^4 + 25330*x^3*y^3 + 25000*x^3*y^2 + 12608*x^3*y + 2560*x^3 + 80*x^2*y^7 + 1336*x^2*y^6 + 7396*x^2*y^5 + 19804*x^2*y^4 + 29122*x^2*y^3 + 24128*x^2*y^2 + 10592*x^2*y + 1920*x^2 + 152*x*y^7 + 1562*x*y^6 + 6322*x*y^5 + 13490*x*y^4 + 16632*x*y^3 + 11960*x*y^2 + 4672*x*y + 768*x + 80*y^7 + 608*y^6 + 1968*y^5 + 3520*y^4 + 3760*y^3 + 2400*y^2 + 848*y + 128) * h2

theorem NN_map {B : Type*} [CommRing B] (φ : A →+* B) (x y : A) : φ ((Classical.choose NN_ex _ x y)) = (Classical.choose NN_ex _ (φ x) (φ y)) := by
  simp only [NN_spec]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_neg]

theorem num_map {B : Type*} [CommRing B] (φ : A →+* B) (x y : A) : φ ((Classical.choose num_ex _ x y)) = (Classical.choose num_ex _ (φ x) (φ y)) := by
  simp only [num_spec]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_neg]

theorem Frho_map {B : Type*} [CommRing B] (φ : A →+* B) (x y : A) : φ ((Classical.choose Frho_ex _ x y)) = (Classical.choose Frho_ex _ (φ x) (φ y)) := by
  simp only [Frho_spec]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_neg]

theorem Fsig_map {B : Type*} [CommRing B] (φ : A →+* B) (x y : A) : φ ((Classical.choose Fsig_ex _ x y)) = (Classical.choose Fsig_ex _ (φ x) (φ y)) := by
  simp only [Fsig_spec]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_neg]

end Char2b

section Char2c

set_option maxRecDepth 100000 in
theorem L_mod2_gen {A : Type*} [CommRing A] {θx θy : A →+ A} (hX : (∀ p₁ p₂, θx (p₁ * p₂) = p₁ * θx p₂ + θx p₁ * p₂)) (hY : (∀ p₁ p₂, θy (p₁ * p₂) = p₁ * θy p₂ + θy p₁ * p₂))
    (h2 : (2 : A) = 0) (CT2 : A →+ ZMod 2) (hcx : ∀ f, CT2 (θx f) = 0) (hcy : ∀ f, CT2 (θy f) = 0)
    (hsq : ∀ F, CT2 (F ^ 2) = CT2 F) (h1 : CT2 1 = 1)
    (x xi y yi Ei : A) (rx : x * xi = 1) (ry : y * yi = 1)
    (dxx : θx x = x) (dxy : θx y = 0) (dyx : θy x = 0) (dyy : θy y = y)
    (hQu : ∃ Qi, (Classical.choose QQ_ex _ x y) * Qi = 1) (hE : (Classical.choose Frho_ex _ x y) * (Classical.choose Fsig_ex _ x y) * Ei = 1) (m : ℕ) :
    CT2 (((Classical.choose NN_ex _ x y) * xi * yi) ^ m * ((Classical.choose num_ex _ x y) * Ei)) = 1 := by
  obtain ⟨Qi, hQ⟩ := hQu
  have hEi : Ei = xi * yi ^ 3 * Qi ^ 2 := by
    have e := E_char2 x y h2
    rw [e] at hE
    linear_combination (xi * yi ^ 3 * Qi ^ 2) * hE - Ei * rx - Ei * (x * xi) * (1 + y * yi + (y * yi) ^ 2) * ry
      - Ei * (x * xi) * (y * yi) ^ 3 * (1 + (Classical.choose QQ_ex _ x y) * Qi) * hQ
  have dP : ∃ U V, (Classical.choose NN_ex _ x y) * xi * yi = 1 ^ 2 + θx U + θy V :=
    ⟨_, _, dec_P hX hY x xi y yi dxx dxy dyx dyy rx ry h2⟩
  have dT : ∃ U V, (Classical.choose num_ex _ x y) * (xi * yi ^ 3 * Qi ^ 2) = 1 ^ 2 + θx U + θy V := by
    have d := dec_scale hX hY h2 Qi (dec_T hX hY x xi y yi dxx dxy dyx dyy rx ry h2)
    rw [hQ] at d
    exact ⟨_, _, (by ring : (Classical.choose num_ex _ x y) * (xi * yi ^ 3 * Qi ^ 2) = (Classical.choose num_ex _ x y) * xi * yi ^ 3 * Qi ^ 2).trans d⟩
  have eH : 1 + x * Qi = ((Classical.choose QQ_ex _ x y) + x) * (Classical.choose QQ_ex _ x y) * Qi ^ 2 := by
    linear_combination (-((Classical.choose QQ_ex _ x y) * Qi + 1 + x * Qi)) * hQ
  have dH : ∃ U V, 1 + x * Qi = 1 ^ 2 + θx U + θy V := by
    have d := dec_scale hX hY h2 Qi (dec_H hX hY x xi y yi dxx dxy dyx dyy rx ry h2)
    rw [hQ] at d
    exact ⟨_, _, eH.trans d⟩
  have eH2 : ((Classical.choose QQ_ex _ x y) + x) * Qi = 1 + x * Qi := by linear_combination hQ
  have dPT : ∃ U V, (Classical.choose NN_ex _ x y) * xi * yi * ((Classical.choose num_ex _ x y) * (xi * yi ^ 3 * Qi ^ 2))
      = (1 + x * Qi) ^ 2 + θx U + θy V := by
    have d := dec_scale hX hY h2 Qi (dec_PT hX hY x xi y yi dxx dxy dyx dyy rx ry h2)
    rw [eH2] at d
    exact ⟨_, _, (by ring : (Classical.choose NN_ex _ x y) * xi * yi * ((Classical.choose num_ex _ x y) * (xi * yi ^ 3 * Qi ^ 2))
      = (Classical.choose NN_ex _ x y) * (Classical.choose num_ex _ x y) * xi ^ 2 * yi ^ 4 * Qi ^ 2).trans d⟩
  have dPH : ∃ U V, (Classical.choose NN_ex _ x y) * xi * yi * (1 + x * Qi)
      = (1 + x * Qi) ^ 2 + θx U + θy V := by
    have d := dec_scale hX hY h2 Qi (dec_PH hX hY x xi y yi dxx dxy dyx dyy rx ry h2)
    rw [eH2] at d
    exact ⟨_, _, (by rw [eH]; ring : (Classical.choose NN_ex _ x y) * xi * yi * (1 + x * Qi)
      = (Classical.choose NN_ex _ x y) * xi * yi * (((Classical.choose QQ_ex _ x y) + x) * (Classical.choose QQ_ex _ x y)) * Qi ^ 2).trans d⟩
  rw [hEi]
  exact ct_all_one hX hY h2 CT2 hcx hcy hsq h1 _ _ _ dP dT dH dPT dPH m

end Char2c

section Wrappers

variable {A : Type*} [CommRing A]

theorem cert_gen {θx θy : A →+ A} (hx : (∀ p₁ p₂, θx (p₁ * p₂) = p₁ * θx p₂ + θx p₁ * p₂)) (hy : (∀ p₁ p₂, θy (p₁ * p₂) = p₁ * θy p₂ + θy p₁ * p₂)) (x xi y yi Ei : A)
    (hxx : θx x = x) (hxy : θx y = 0) (hyx : θy x = 0) (hyy : θy y = y)
    (hxi : x * xi = 1) (hyi : y * yi = 1) (hE : (Classical.choose Frho_ex _ x y) * (Classical.choose Fsig_ex _ x y) * Ei = 1)
    (P T : A) (hP : P = (Classical.choose NN_ex _ x y) * xi * yi) (hT : T = (Classical.choose num_ex _ x y) * Ei) :
    ∃ R S : A, θx R + θy S + 4 * (4 + 20 * P) * T = 32
      ∧ 60 * P - (R * θx P + S * θy P) = 4 * (1 + 8 * P + 20 * P ^ 2) * T := by
  subst hP hT
  exact ⟨_, _, C1_gen hx hy x xi y yi Ei hxx hxy hyx hyy hxi hyi hE,
    C2_gen hx hy x xi y yi Ei hxx hxy hyx hyy hxi hyi hE⟩

theorem split0_ex (S : Subring A) (x y : A) (hx : x ∈ S) (hy : y ∈ S) :
    ∃ e ∈ S, (Classical.choose Frho_ex _ x y) * (Classical.choose Fsig_ex _ x y) = 256 * (1 + x) ^ 6 + y * e :=
  ⟨_, E1_mem S x y hx hy, E_split0 x y⟩

theorem split1_ex (S : Subring A) (x y yi : A) (hx : x ∈ S) (hyi : yi ∈ S) (h : y * yi = 1) :
    ∃ e ∈ S, (Classical.choose Frho_ex _ x y) * (Classical.choose Fsig_ex _ x y) * yi ^ 7 = 5 * (32 * x ^ 2 + 61 * x + 32) + yi * e :=
  ⟨_, GG_mem S x yi hx hyi, E_split1 x y yi h⟩

theorem red_gen {B : Type*} [CommRing B] (ρ : A →+* B) (x xi y yi Ei : A) (x' xi' y' yi' : B)
    (hx : ρ x = x') (hxi : ρ xi = xi') (hy : ρ y = y') (hyi : ρ yi = yi') (m : ℕ) :
    ρ (((Classical.choose NN_ex _ x y) * xi * yi) ^ m * ((Classical.choose num_ex _ x y) * Ei)) = ((Classical.choose NN_ex _ x' y') * xi' * yi') ^ m * ((Classical.choose num_ex _ x' y') * ρ Ei)
      ∧ ((Classical.choose Frho_ex _ x y) * (Classical.choose Fsig_ex _ x y) * Ei = 1 → (Classical.choose Frho_ex _ x' y') * (Classical.choose Fsig_ex _ x' y') * ρ Ei = 1) := by
  subst hx hxi hy hyi
  refine ⟨?_, fun hE => ?_⟩
  · simp only [NN_spec, num_spec, map_mul, map_pow, map_add, map_sub, map_neg, map_one, map_ofNat]
  · have h := congrArg ρ hE
    simp only [Frho_spec, Fsig_spec, map_mul, map_pow, map_add, map_sub, map_neg, map_one, map_ofNat] at h ⊢
    exact h

end Wrappers

section Ring

open HahnSeries

variable (Γ : Type*) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] (K : Type*) [CommRing K]

lemma C_eq_single' (c : HahnSeries ℤ K) : (HahnSeries.C c : (HahnSeries Γ (HahnSeries ℤ K))) = HahnSeries.single 0 c := rfl

theorem thx_ex : ∃ D : (HahnSeries Γ (HahnSeries ℤ K)) →+ (HahnSeries Γ (HahnSeries ℤ K)), (∀ a b, D (a * b) = a * D b + D a * b) ∧ D ((HahnSeries.C (HahnSeries.single (1 : ℤ) (1 : K)) : HahnSeries Γ (HahnSeries ℤ K))) = (HahnSeries.C (HahnSeries.single (1 : ℤ) (1 : K)) : HahnSeries Γ (HahnSeries ℤ K))
    ∧ (∀ g : Γ, D (HahnSeries.single g 1) = 0) ∧ (∀ f, ((D f).coeff 0).coeff 0 = 0) := by
  obtain ⟨δ, hδ⟩ := tmap_ex (Γ := ℤ) (R := K) (fun h => h • AddMonoidHom.id K)
  obtain ⟨D, hD⟩ := tmap_ex (Γ := Γ) (R := HahnSeries ℤ K) (fun _ => δ)
  have hδm : ∀ r s, δ (r * s) = r * δ s + δ r * s := tmap_mul _ (fun a b r s => by
    show (a + b) • (r * s) = r * (b • s) + (a • r) * s
    rw [add_smul, mul_smul_comm, smul_mul_assoc, add_comm]) δ hδ
  refine ⟨D, fun a b => tmap_mul _ (fun _ _ r s => hδm r s) D hD a b, ?_, ?_, ?_⟩
  · rw [ C_eq_single', tmap_single _ D hD, tmap_single _ δ hδ]
    simp
  · intro g
    rw [tmap_single _ D hD, show (1 : HahnSeries ℤ K) = HahnSeries.single 0 1 from rfl, tmap_single _ δ hδ]
    simp
  · intro f
    rw [hD, hδ]
    simp

theorem thy_ex (φ : Γ →+ ℤ) : ∃ D : (HahnSeries Γ (HahnSeries ℤ K)) →+ (HahnSeries Γ (HahnSeries ℤ K)), (∀ a b, D (a * b) = a * D b + D a * b)
    ∧ (∀ g r, D (HahnSeries.single g r) = HahnSeries.single g ((φ g) • r)) ∧ (∀ f, ((D f).coeff 0).coeff 0 = 0) := by
  obtain ⟨D, hD⟩ := tmap_ex (Γ := Γ) (R := HahnSeries ℤ K) (fun g => (φ g) • AddMonoidHom.id (HahnSeries ℤ K))
  refine ⟨D, fun a b => tmap_mul _ (fun a b r s => by
    show (φ (a + b)) • (r * s) = r * ((φ b) • s) + ((φ a) • r) * s
    rw [map_add, add_smul, mul_smul_comm, smul_mul_assoc, add_comm]) D hD a b, ?_, ?_⟩
  · intro g r
    exact tmap_single _ D hD g r
  · intro f
    rw [hD]
    simp

theorem CT_ex : ∃ C : (HahnSeries Γ (HahnSeries ℤ K)) →+ K, ∀ f, C f = (f.coeff 0).coeff 0 := by
  refine ⟨{ toFun := fun f => (f.coeff 0).coeff 0, map_zero' := ?_, map_add' := ?_ }, fun f => rfl⟩
  · simp
  · intro f g; simp [HahnSeries.coeff_add]

variable {Γ K}

lemma CT_spec (f : (HahnSeries Γ (HahnSeries ℤ K))) : (Classical.choose (CT_ex Γ K)) f = (f.coeff 0).coeff 0 := Classical.choose_spec (CT_ex Γ K) f

lemma isDer_thx : (∀ p₁ p₂, ((Classical.choose (thx_ex Γ K))) (p₁ * p₂) = p₁ * ((Classical.choose (thx_ex Γ K))) p₂ + ((Classical.choose (thx_ex Γ K))) p₁ * p₂) := (Classical.choose_spec (thx_ex Γ K)).1

lemma isDer_thy (φ : Γ →+ ℤ) : (∀ p₁ p₂, ((Classical.choose (thy_ex Γ K φ))) (p₁ * p₂) = p₁ * ((Classical.choose (thy_ex Γ K φ))) p₂ + ((Classical.choose (thy_ex Γ K φ))) p₁ * p₂) := (Classical.choose_spec (thy_ex Γ K φ)).1

lemma xx_mul_xxi : (HahnSeries.C (HahnSeries.single (1 : ℤ) (1 : K)) : HahnSeries Γ (HahnSeries ℤ K)) * (HahnSeries.C (HahnSeries.single (-1 : ℤ) (1 : K)) : HahnSeries Γ (HahnSeries ℤ K)) = 1 := by
  rw [← map_mul, single_mul_single, add_neg_cancel, one_mul, ← HahnSeries.C_one]
  rfl

lemma yy_mul_yyi (g1 : Γ) : (HahnSeries.single g1 (1 : HahnSeries ℤ K) : HahnSeries Γ (HahnSeries ℤ K)) * (HahnSeries.single (-g1) (1 : HahnSeries ℤ K) : HahnSeries Γ (HahnSeries ℤ K)) = 1 := by
  rw [single_mul_single, add_neg_cancel, one_mul]
  rfl

lemma thx_xx : (Classical.choose (thx_ex Γ K)) ((HahnSeries.C (HahnSeries.single (1 : ℤ) (1 : K)) : HahnSeries Γ (HahnSeries ℤ K))) = (HahnSeries.C (HahnSeries.single (1 : ℤ) (1 : K)) : HahnSeries Γ (HahnSeries ℤ K)) := (Classical.choose_spec (thx_ex Γ K)).2.1

lemma thx_yy (g1 : Γ) : (Classical.choose (thx_ex Γ K)) ((HahnSeries.single g1 (1 : HahnSeries ℤ K) : HahnSeries Γ (HahnSeries ℤ K))) = 0 := (Classical.choose_spec (thx_ex Γ K)).2.2.1 g1

lemma thy_xx (φ : Γ →+ ℤ) : (Classical.choose (thy_ex Γ K φ)) ((HahnSeries.C (HahnSeries.single (1 : ℤ) (1 : K)) : HahnSeries Γ (HahnSeries ℤ K))) = 0 := by
  rw [C_eq_single', (Classical.choose_spec (thy_ex Γ K φ)).2.1]
  simp

lemma thy_yy (φ : Γ →+ ℤ) (g1 : Γ) (h1 : φ g1 = 1) : (Classical.choose (thy_ex Γ K φ)) ((HahnSeries.single g1 (1 : HahnSeries ℤ K) : HahnSeries Γ (HahnSeries ℤ K))) = (HahnSeries.single g1 (1 : HahnSeries ℤ K) : HahnSeries Γ (HahnSeries ℤ K)) := by
  rw [(Classical.choose_spec (thy_ex Γ K φ)).2.1, h1, one_smul]

lemma CT_thx (f : (HahnSeries Γ (HahnSeries ℤ K))) : (Classical.choose (CT_ex Γ K)) ((Classical.choose (thx_ex Γ K)) f) = 0 := by
  rw [CT_spec]
  exact (Classical.choose_spec (thx_ex Γ K)).2.2.2 f

lemma CT_thy (φ : Γ →+ ℤ) (f : (HahnSeries Γ (HahnSeries ℤ K))) : (Classical.choose (CT_ex Γ K)) ((Classical.choose (thy_ex Γ K φ)) f) = 0 := by
  rw [CT_spec]
  exact (Classical.choose_spec (thy_ex Γ K φ)).2.2 f

lemma CT_mono (φ : Γ →+ ℤ) (g1 : Γ) (h1 : φ g1 = 1) (a b c d : ℕ) :
    (Classical.choose (CT_ex Γ K)) ((HahnSeries.C (HahnSeries.single (1 : ℤ) (1 : K)) : HahnSeries Γ (HahnSeries ℤ K)) ^ a * (HahnSeries.C (HahnSeries.single (-1 : ℤ) (1 : K)) : HahnSeries Γ (HahnSeries ℤ K)) ^ b * ((HahnSeries.single g1 (1 : HahnSeries ℤ K) : HahnSeries Γ (HahnSeries ℤ K)) ^ c * (HahnSeries.single (-g1) (1 : HahnSeries ℤ K) : HahnSeries Γ (HahnSeries ℤ K)) ^ d))
      = if a = b ∧ c = d then 1 else 0 := by
  have e : (HahnSeries.C (HahnSeries.single (1 : ℤ) (1 : K)) : HahnSeries Γ (HahnSeries ℤ K)) ^ a * (HahnSeries.C (HahnSeries.single (-1 : ℤ) (1 : K)) : HahnSeries Γ (HahnSeries ℤ K)) ^ b * ((HahnSeries.single g1 (1 : HahnSeries ℤ K) : HahnSeries Γ (HahnSeries ℤ K)) ^ c * (HahnSeries.single (-g1) (1 : HahnSeries ℤ K) : HahnSeries Γ (HahnSeries ℤ K)) ^ d)
      = HahnSeries.single (c • g1 + d • (-g1)) (HahnSeries.single (a • (1 : ℤ) + b • (-1 : ℤ)) (1 : K)) := by
    have h1 : (HahnSeries.C (HahnSeries.single (1 : ℤ) (1 : K)) : HahnSeries Γ (HahnSeries ℤ K)) ^ a = HahnSeries.C (HahnSeries.single (a • (1 : ℤ)) (1 : K)) := by
      rw [← map_pow HahnSeries.C, single_pow, one_pow]
    have h2 : (HahnSeries.C (HahnSeries.single (-1 : ℤ) (1 : K)) : HahnSeries Γ (HahnSeries ℤ K)) ^ b = HahnSeries.C (HahnSeries.single (b • (-1 : ℤ)) (1 : K)) := by
      rw [← map_pow HahnSeries.C, single_pow, one_pow]
    have h3 : (HahnSeries.single g1 (1 : HahnSeries ℤ K) : HahnSeries Γ (HahnSeries ℤ K)) ^ c * (HahnSeries.single (-g1) (1 : HahnSeries ℤ K) : HahnSeries Γ (HahnSeries ℤ K)) ^ d = HahnSeries.single (c • g1 + d • (-g1)) (1 : HahnSeries ℤ K) := by
      rw [single_pow, single_pow, single_mul_single, one_pow, one_pow, one_mul]
    rw [h1, h2, h3, ← map_mul HahnSeries.C, single_mul_single, one_mul, C_eq_single', single_mul_single,
      zero_add, mul_one]
  rw [e, CT_spec, HahnSeries.coeff_single]
  have hcd : (0 : Γ) = c • g1 + d • (-g1) ↔ c = d := by
    constructor
    · intro h
      have := congrArg φ h
      rw [map_zero, map_add, map_nsmul, map_nsmul, map_neg, h1, smul_neg, nsmul_eq_mul, nsmul_eq_mul] at this
      push_cast at this
      omega
    · intro h; rw [h, smul_neg, add_neg_cancel]
  by_cases hc : c = d
  · rw [if_pos (hcd.2 hc), HahnSeries.coeff_single]
    by_cases ha : a = b
    · rw [if_pos (by rw [ha]; simp), if_pos ⟨ha, hc⟩]
    · rw [if_neg (by simp; omega), if_neg (fun h => ha h.1)]
  · rw [if_neg (fun h => hc (hcd.1 h)), if_neg (fun h => hc h.2)]
    simp

end Ring

section Positivity

open HahnSeries

theorem S0_ex (Γ C : Type*) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [CommRing C] :
    ∃ S : Subring (HahnSeries Γ C), ∀ f, f ∈ S ↔ 0 ≤ f.orderTop := by
  refine ⟨{ carrier := {f | 0 ≤ f.orderTop}, mul_mem' := ?_, one_mem' := ?_, add_mem' := ?_,
            zero_mem' := ?_, neg_mem' := ?_ }, fun f => Iff.rfl⟩
  · intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    exact le_trans (by simpa using add_le_add ha hb) HahnSeries.orderTop_add_le_mul
  · show 0 ≤ (1 : HahnSeries Γ C).orderTop
    rw [HahnSeries.le_orderTop_iff_forall]
    intro j hj
    rw [HahnSeries.coeff_one, if_neg]
    rintro rfl
    exact lt_irrefl _ (WithTop.coe_lt_coe.1 hj)
  · intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    exact le_trans (le_min ha hb) HahnSeries.min_orderTop_le_orderTop_add
  · simp
  · intro a ha
    show 0 ≤ (-a).orderTop
    rw [HahnSeries.orderTop_neg]; exact ha

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] {C : Type*} [CommRing C]

lemma mem_S0 (f : HahnSeries Γ C) : f ∈ (Classical.choose (S0_ex Γ C)) ↔ 0 ≤ f.orderTop := Classical.choose_spec (S0_ex Γ C) f

lemma single_mem_S0 (g : Γ) (hg : 0 ≤ g) (c : C) : HahnSeries.single g c ∈ (Classical.choose (S0_ex Γ C)) := by
  rw [mem_S0]
  rw [HahnSeries.le_orderTop_iff_forall]
  intro j hj
  rw [HahnSeries.coeff_single, if_neg]
  rintro rfl
  exact absurd hg (not_le.2 (WithTop.coe_lt_coe.1 hj))

lemma C_mem_S0 (c : C) : HahnSeries.C c ∈ (Classical.choose (S0_ex Γ C)) := single_mem_S0 0 le_rfl c

lemma pos_single_mul (g : Γ) (hg : 0 < g) (w : HahnSeries Γ C) (hw : w ∈ (Classical.choose (S0_ex Γ C))) :
    0 < (HahnSeries.single g 1 * w).orderTop := by
  have h1 : (g : WithTop Γ) ≤ (HahnSeries.single g (1 : C)).orderTop := by
    rw [HahnSeries.le_orderTop_iff_forall]
    intro j hj
    rw [HahnSeries.coeff_single, if_neg]
    rintro rfl
    exact lt_irrefl _ (WithTop.coe_lt_coe.1 hj)
  have h2 : (0 : WithTop Γ) ≤ w.orderTop := (mem_S0 w).1 hw
  calc (0 : WithTop Γ) < g := WithTop.coe_lt_coe.2 hg
    _ = g + 0 := (add_zero _).symm
    _ ≤ (HahnSeries.single g (1 : C)).orderTop + w.orderTop := add_le_add h1 h2
    _ ≤ _ := HahnSeries.orderTop_add_le_mul

lemma unit_of_lead (E : HahnSeries Γ C) (u ui : C) (hu : u * ui = 1) (z : HahnSeries Γ C)
    (hE : E = HahnSeries.C u + z) (hz : 0 < (HahnSeries.C ui * z).orderTop) : IsUnit E := by
  have h1 : E = HahnSeries.C u * (1 + HahnSeries.C ui * z) := by
    rw [hE, mul_add, mul_one, ← mul_assoc, ← map_mul, hu, map_one, one_mul]
  rw [h1]
  refine (IsUnit.of_mul_eq_one (HahnSeries.C ui) (by rw [← map_mul, hu, map_one])).mul ?_
  apply HahnSeries.isUnit_of_orderTop_pos
  simpa using hz

end Positivity

section Instances

open HahnSeries

variable {K : Type*} [CommRing K]

set_option maxRecDepth 20000 in

theorem unit_inst1 {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] (g1 : Γ) (hg : 0 < g1)
    (h2 : IsUnit (2 : K)) (x y : (HahnSeries Γ (HahnSeries ℤ K))) (hx : x = (HahnSeries.C (HahnSeries.single (1 : ℤ) (1 : K)) : HahnSeries Γ (HahnSeries ℤ K))) (hy : y = (HahnSeries.single g1 (1 : HahnSeries ℤ K) : HahnSeries Γ (HahnSeries ℤ K))) :
    ∃ Ei : (HahnSeries Γ (HahnSeries ℤ K)), (Classical.choose Frho_ex _ x y) * (Classical.choose Fsig_ex _ x y) * Ei = 1 := by
  obtain ⟨X, hX⟩ : ∃ X : HahnSeries ℤ K, X = HahnSeries.single (1 : ℤ) (1 : K) := ⟨_, rfl⟩
  have hu : IsUnit ((256 : HahnSeries ℤ K) * (1 + X) ^ 6) := by
    refine IsUnit.mul ?_ (IsUnit.pow 6 ?_)
    · have : IsUnit ((256 : K)) := by
        have := IsUnit.pow 8 h2; norm_num at this; exact this
      have h := this.map (HahnSeries.C : K →+* HahnSeries ℤ K)
      rwa [map_ofNat] at h
    · apply HahnSeries.isUnit_of_orderTop_pos
      rw [add_sub_cancel_left, hX]
      simpa using pos_single_mul (Γ := ℤ) (C := K) 1 Int.one_pos 1 ((Classical.choose (S0_ex ℤ K))).one_mem
  obtain ⟨ui, hui⟩ := hu.exists_right_inv
  have hxS : x ∈ (Classical.choose (S0_ex Γ (HahnSeries ℤ K))) := by rw [hx]; exact C_mem_S0 _
  have hyS : y ∈ (Classical.choose (S0_ex Γ (HahnSeries ℤ K))) := by rw [hy]; exact single_mem_S0 g1 hg.le 1
  obtain ⟨e, heS, he⟩ := split0_ex _ x y hxS hyS
  have hunit : IsUnit ((Classical.choose Frho_ex _ x y) * (Classical.choose Fsig_ex _ x y)) := by
    refine unit_of_lead _ _ ui hui (y * e) ?_ ?_
    · have e1 : (HahnSeries.C ((256 : HahnSeries ℤ K) * (1 + X) ^ 6) : (HahnSeries Γ (HahnSeries ℤ K))) = 256 * (1 + x) ^ 6 := by
        rw [map_mul, map_pow, map_add, map_one, map_ofNat, hx, hX]
      rw [e1]
      exact he
    · rw [show HahnSeries.C ui * (y * e) = HahnSeries.single g1 1 * (HahnSeries.C ui * e) by rw [hy]; ring]
      exact pos_single_mul g1 hg _ (((Classical.choose (S0_ex Γ (HahnSeries ℤ K)))).mul_mem (C_mem_S0 ui) heS)
  exact hunit.exists_right_inv

end Instances

section Instance2

open HahnSeries

theorem phiD_ex : ∃ φ : ℤᵒᵈ →+ ℤ, φ (OrderDual.toDual 1) = 1 :=
  ⟨{ toFun := OrderDual.ofDual, map_zero' := rfl, map_add' := fun _ _ => rfl }, rfl⟩

lemma phiD_one : (Classical.choose phiD_ex) (OrderDual.toDual 1) = 1 := Classical.choose_spec phiD_ex

lemma zmod_odd_unit (M c : ℕ) (hc : Nat.Coprime c 2) : IsUnit (c : ZMod (2 ^ M)) :=
  (ZMod.unitOfCoprime c (Nat.Coprime.pow_right M hc)).isUnit

lemma zmod_32_pow (M : ℕ) : (32 : ZMod (2 ^ M)) ^ M = 0 := by
  have h : ((2 ^ M : ℕ) : ZMod (2 ^ M)) = 0 := ZMod.natCast_self _
  push_cast at h
  rw [show (32 : ZMod (2 ^ M)) = 2 ^ 5 by norm_num, ← pow_mul, mul_comm, pow_mul, h, zero_pow (by norm_num)]

lemma neg_toDual_pos : (0 : ℤᵒᵈ) < -OrderDual.toDual 1 := by
  show OrderDual.toDual (0 : ℤ) < OrderDual.toDual (-1 : ℤ)
  exact OrderDual.toDual_lt_toDual.2 (by norm_num)

set_option maxRecDepth 20000 in

theorem unit_inst2_gen {K : Type*} [CommRing K] (M : ℕ) (h32 : (32 : K) ^ M = 0) (h5 : IsUnit (5 : K))
    (h61 : IsUnit (61 : K)) (g1 : ℤᵒᵈ) (hg : (0 : ℤᵒᵈ) < -g1) (x y yi : (HahnSeries ℤᵒᵈ (HahnSeries ℤ K))) (hx : x = (HahnSeries.C (HahnSeries.single (1 : ℤ) (1 : K)) : HahnSeries ℤᵒᵈ (HahnSeries ℤ K)))
    (hy : y = (HahnSeries.single g1 (1 : HahnSeries ℤ K) : HahnSeries ℤᵒᵈ (HahnSeries ℤ K))) (hyi : yi = (HahnSeries.single (-g1) (1 : HahnSeries ℤ K) : HahnSeries ℤᵒᵈ (HahnSeries ℤ K))) :
    ∃ Ei : (HahnSeries ℤᵒᵈ (HahnSeries ℤ K)), (Classical.choose Frho_ex _ x y) * (Classical.choose Fsig_ex _ x y) * Ei = 1 := by
  obtain ⟨X, hX⟩ : ∃ X : HahnSeries ℤ K, X = HahnSeries.single (1 : ℤ) (1 : K) := ⟨_, rfl⟩
  obtain ⟨Xi, hXi⟩ : ∃ Xi : HahnSeries ℤ K, Xi = HahnSeries.single (-1 : ℤ) (1 : K) := ⟨_, rfl⟩
  have hXX : X * Xi = 1 := by rw [hX, hXi, single_mul_single]; simp
  have hu : IsUnit ((5 : HahnSeries ℤ K) * (32 * X ^ 2 + 61 * X + 32)) := by
    have e : (5 : HahnSeries ℤ K) * (32 * X ^ 2 + 61 * X + 32) = (5 * X) * (61 + 32 * (X + Xi)) := by
      linear_combination (-160 : HahnSeries ℤ K) * hXX
    rw [e]
    refine IsUnit.mul (IsUnit.mul ?_ (IsUnit.of_mul_eq_one Xi hXX)) ?_
    · have := h5.map (HahnSeries.C : K →+* HahnSeries ℤ K)
      rwa [map_ofNat] at this
    · have h61' := h61.map (HahnSeries.C : K →+* HahnSeries ℤ K)
      rw [map_ofNat] at h61'
      refine IsNilpotent.isUnit_add_left_of_commute ?_ h61' (Commute.all _ _)
      refine ⟨M, ?_⟩
      rw [mul_pow, show (32 : HahnSeries ℤ K) ^ M = HahnSeries.C ((32 : K) ^ M) by
        rw [map_pow, map_ofNat], h32, map_zero, zero_mul]
  obtain ⟨ui, hui⟩ := hu.exists_right_inv
  have hxS : x ∈ (Classical.choose (S0_ex ℤᵒᵈ (HahnSeries ℤ K))) := by rw [hx]; exact C_mem_S0 _
  have hyiS : yi ∈ (Classical.choose (S0_ex ℤᵒᵈ (HahnSeries ℤ K))) := by rw [hyi]; exact single_mem_S0 _ hg.le 1
  have ry : y * yi = 1 := by rw [hy, hyi]; exact yy_mul_yyi g1
  obtain ⟨e, heS, he⟩ := split1_ex _ x y yi hxS hyiS ry
  have hunit : IsUnit ((Classical.choose Frho_ex _ x y) * (Classical.choose Fsig_ex _ x y) * yi ^ 7) := by
    refine unit_of_lead _ _ ui hui (yi * e) ?_ ?_
    · have e1 : (HahnSeries.C ((5 : HahnSeries ℤ K) * (32 * X ^ 2 + 61 * X + 32)) : (HahnSeries ℤᵒᵈ (HahnSeries ℤ K)))
          = 5 * (32 * x ^ 2 + 61 * x + 32) := by
        rw [hx, ← hX]
        simp only [map_mul, map_add, map_pow, map_ofNat]
      rw [e1]
      exact he
    · rw [show HahnSeries.C ui * (yi * e) = HahnSeries.single (-g1) 1 * (HahnSeries.C ui * e) by rw [hyi]; ring]
      exact pos_single_mul (-g1) hg _ (((Classical.choose (S0_ex ℤᵒᵈ (HahnSeries ℤ K)))).mul_mem (C_mem_S0 ui) heS)
  exact (isUnit_of_mul_isUnit_left hunit).exists_right_inv

theorem unit_inst2 (M : ℕ) (x y yi : (HahnSeries ℤᵒᵈ (HahnSeries ℤ (ZMod (2 ^ M))))) (hx : x = (HahnSeries.C (HahnSeries.single (1 : ℤ) (1 : (ZMod (2 ^ M)))) : HahnSeries ℤᵒᵈ (HahnSeries ℤ (ZMod (2 ^ M)))))
    (hy : y = (HahnSeries.single (OrderDual.toDual 1) (1 : HahnSeries ℤ (ZMod (2 ^ M))) : HahnSeries ℤᵒᵈ (HahnSeries ℤ (ZMod (2 ^ M))))) (hyi : yi = (HahnSeries.single (-(OrderDual.toDual 1)) (1 : HahnSeries ℤ (ZMod (2 ^ M))) : HahnSeries ℤᵒᵈ (HahnSeries ℤ (ZMod (2 ^ M))))) :
    ∃ Ei : (HahnSeries ℤᵒᵈ (HahnSeries ℤ (ZMod (2 ^ M)))), (Classical.choose Frho_ex _ x y) * (Classical.choose Fsig_ex _ x y) * Ei = 1 :=
  unit_inst2_gen M (zmod_32_pow M) (by exact_mod_cast zmod_odd_unit M 5 (by norm_num))
    (by exact_mod_cast zmod_odd_unit M 61 (by norm_num)) _ neg_toDual_pos x y yi hx hy hyi

end Instance2

section Formula

open OMA.S_oeis_a329478

variable {A : Type*} [CommRing A] {K : Type*} [CommRing K]

lemma CT_intmul (CT : A →+ K) (f : A) (z : ℤ) : CT ((z : A) * f) = (z : K) * CT f := by
  rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

set_option maxRecDepth 100000 in

theorem formula {θx θy : A →+ A} (hX : (∀ p₁ p₂, θx (p₁ * p₂) = p₁ * θx p₂ + θx p₁ * p₂)) (hY : (∀ p₁ p₂, θy (p₁ * p₂) = p₁ * θy p₂ + θy p₁ * p₂)) (CT : A →+ K)
    (hcx : ∀ f, CT (θx f) = 0) (hcy : ∀ f, CT (θy f) = 0) (x xi y yi Ei : A)
    (hxx : θx x = x) (hxy : θx y = 0) (hyx : θy x = 0) (hyy : θy y = y)
    (hxi : x * xi = 1) (hyi : y * yi = 1)
    (hm : ∀ a b c d : ℕ, CT (x ^ a * xi ^ b * (y ^ c * yi ^ d)) = if a = b ∧ c = d then 1 else 0)
    (hE : (Classical.choose Frho_ex _ x y) * (Classical.choose Fsig_ex _ x y) * Ei = 1) (P T : A) (hP : P = (Classical.choose NN_ex _ x y) * xi * yi) (hT : T = (Classical.choose num_ex _ x y) * Ei) (m : ℕ) :
    (4 : K) * ((∑ κ ∈ Finset.range (m + 1), (-1 : ℤ) ^ κ * (15 * (κ : ℤ) + 8) * beta κ * t κ : ℤ) : K) = 4 * ((m : K) + 1) *
      (-(((-1 : ℤ) ^ (m + 1) * t (m + 1) : ℤ) : K) * CT (P ^ m * T) + 20 * (((-1 : ℤ) ^ m * t m : ℤ) : K) * CT (P ^ (m + 1) * T)) := by
  obtain ⟨R, S, C1, C2⟩ := cert_gen hX hY x xi y yi Ei hxx hxy hyx hyy hxi hyi hE P T hP hT
  have core := core_ct hX hY CT hcx hcy P R S T C1 C2 (fun k => ((-1 : ℤ) ^ k * t k : ℤ)) cc_zero cc_one cc_rec m
  beta_reduce at core
  have hPk : ∀ k : ℕ, CT (P ^ k) = (beta k : K) := by
    intro k
    have e : P = (1 + x) * (1 + y) * (1 + x + y) * xi * yi := by rw [hP, NN_spec]; ring
    rw [e, ct_Ppow CT _ _ _ _ hm k]
    rfl
  have L : CT (4 * (∑ κ ∈ Finset.range (m + 1), (15 * (Nat.cast κ) + 8) * (Int.cast (((-1 : ℤ) ^ κ * t κ : ℤ))) * P ^ κ)) = (4 : K) * ((∑ κ ∈ Finset.range (m + 1), (-1 : ℤ) ^ κ * (15 * (κ : ℤ) + 8) * beta κ * t κ : ℤ) : K) := by
    rw [Finset.mul_sum, map_sum, Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [show (4 : A) * ((15 * (k : A) + 8) * (((-1 : ℤ) ^ k * t k : ℤ) : A) * P ^ k)
        = ((4 * (15 * (k : ℤ) + 8) * ((-1 : ℤ) ^ k * t k : ℤ) : ℤ) : A) * P ^ k by push_cast; ring, CT_intmul, hPk]
    push_cast
    ring
  have R' : CT (4 * (((m : A) + 1) * P ^ m * (-(((-1 : ℤ) ^ (m + 1) * t (m + 1) : ℤ) : A) + 20 * (((-1 : ℤ) ^ m * t m : ℤ) : A) * P)) * T)
      = 4 * ((m : K) + 1) * (-(((-1 : ℤ) ^ (m + 1) * t (m + 1) : ℤ) : K) * CT (P ^ m * T) + 20 * (((-1 : ℤ) ^ m * t m : ℤ) : K) * CT (P ^ (m + 1) * T)) := by
    rw [show (4 : A) * (((m : A) + 1) * P ^ m * (-(((-1 : ℤ) ^ (m + 1) * t (m + 1) : ℤ) : A) + 20 * (((-1 : ℤ) ^ m * t m : ℤ) : A) * P)) * T
        = ((4 * ((m : ℤ) + 1) * -((-1 : ℤ) ^ (m + 1) * t (m + 1) : ℤ) : ℤ) : A) * (P ^ m * T)
          + ((4 * ((m : ℤ) + 1) * 20 * ((-1 : ℤ) ^ m * t m : ℤ) : ℤ) : A) * (P ^ (m + 1) * T) by push_cast; ring,
      map_add, CT_intmul, CT_intmul]
    push_cast
    ring
  rw [← L, core, R']

theorem formula_ex {θx θy : A →+ A} (hX : (∀ p₁ p₂, θx (p₁ * p₂) = p₁ * θx p₂ + θx p₁ * p₂)) (hY : (∀ p₁ p₂, θy (p₁ * p₂) = p₁ * θy p₂ + θy p₁ * p₂)) (CT : A →+ K)
    (hcx : ∀ f, CT (θx f) = 0) (hcy : ∀ f, CT (θy f) = 0) (x xi y yi : A)
    (hxx : θx x = x) (hxy : θx y = 0) (hyx : θy x = 0) (hyy : θy y = y)
    (hxi : x * xi = 1) (hyi : y * yi = 1)
    (hm : ∀ a b c d : ℕ, CT (x ^ a * xi ^ b * (y ^ c * yi ^ d)) = if a = b ∧ c = d then 1 else 0)
    (hU : ∃ Ei : A, (Classical.choose Frho_ex _ x y) * (Classical.choose Fsig_ex _ x y) * Ei = 1) (m : ℕ) :
    ∃ L0 L1 : K, (4 : K) * ((∑ κ ∈ Finset.range (m + 1), (-1 : ℤ) ^ κ * (15 * (κ : ℤ) + 8) * beta κ * t κ : ℤ) : K) = 4 * ((m : K) + 1) * (-(((-1 : ℤ) ^ (m + 1) * t (m + 1) : ℤ) : K) * L0 + 20 * (((-1 : ℤ) ^ m * t m : ℤ) : K) * L1) := by
  obtain ⟨Ei, hE⟩ := hU
  exact ⟨_, _, formula hX hY CT hcx hcy x xi y yi Ei hxx hxy hyx hyy hxi hyi hm hE _ _ rfl rfl m⟩

end Formula

section Part1

open OMA.S_oeis_a329478

theorem formula_inst {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] (K : Type*) [CommRing K]
    (φ : Γ →+ ℤ) (g1 : Γ) (h1 : φ g1 = 1)
    (hU : ∃ Ei : (HahnSeries Γ (HahnSeries ℤ K)), (Classical.choose Frho_ex _ ((HahnSeries.C (HahnSeries.single (1 : ℤ) (1 : K)) : HahnSeries Γ (HahnSeries ℤ K))) ((HahnSeries.single g1 (1 : HahnSeries ℤ K) : HahnSeries Γ (HahnSeries ℤ K)))) * (Classical.choose Fsig_ex _ ((HahnSeries.C (HahnSeries.single (1 : ℤ) (1 : K)) : HahnSeries Γ (HahnSeries ℤ K))) ((HahnSeries.single g1 (1 : HahnSeries ℤ K) : HahnSeries Γ (HahnSeries ℤ K)))) * Ei = 1) (m : ℕ) :
    ∃ L0 L1 : K, (4 : K) * ((∑ κ ∈ Finset.range (m + 1), (-1 : ℤ) ^ κ * (15 * (κ : ℤ) + 8) * beta κ * t κ : ℤ) : K) = 4 * ((m : K) + 1) * (-(((-1 : ℤ) ^ (m + 1) * t (m + 1) : ℤ) : K) * L0 + 20 * (((-1 : ℤ) ^ m * t m : ℤ) : K) * L1) :=
  formula_ex isDer_thx (isDer_thy φ) ((Classical.choose (CT_ex Γ K))) CT_thx (CT_thy φ) _ _ _ _ thx_xx (thx_yy g1) (thy_xx φ)
    (thy_yy φ g1 h1) xx_mul_xxi (yy_mul_yyi g1) (CT_mono φ g1 h1) hU m

lemma t_two_dvd (n : ℕ) (hn : 0 < n) : (2 : ℤ) ∣ t n := by
  have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
    rw [show (2 : Polynomial (ZMod 2)) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm]
    rw [show (2 : ZMod 2) = 0 from rfl, map_zero]
  have hF : (Polynomial.X ^ 2 + 4 * Polynomial.X - 1 : Polynomial (ZMod 2)) = (Polynomial.X + 1) ^ 2 := by
    linear_combination (Polynomial.X - 1 : Polynomial (ZMod 2)) * h2
  have e : ((t n : ℤ) : ZMod 2) = (((Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 * n)).coeff n) := by
    rw [t, show (((((Polynomial.X ^ 2 + 4 * Polynomial.X - 1 : Polynomial ℤ) ^ n).coeff n : ℤ)) : ZMod 2)
        = Int.castRingHom (ZMod 2) (((Polynomial.X ^ 2 + 4 * Polynomial.X - 1 : Polynomial ℤ) ^ n).coeff n) from rfl,
      ← Polynomial.coeff_map, Polynomial.map_pow]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one, Polynomial.map_ofNat]
    rw [hF, ← pow_mul]
  rw [Polynomial.coeff_X_add_one_pow, ← Nat.centralBinom_eq_two_mul_choose] at e
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨c, hc⟩ := Nat.two_dvd_centralBinom_succ k
  rw [hc] at e
  push_cast at e
  rw [show (2 : ZMod 2) = 0 from rfl, zero_mul] at e
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 e

set_option maxRecDepth 100000 in
theorem odd_gen {K : Type*} [CommRing K] (h2 : IsUnit (2 : K)) (m : ℕ) (hm : (m : K) + 1 = 0) :
    ((∑ κ ∈ Finset.range (m + 1), (-1 : ℤ) ^ κ * (15 * (κ : ℤ) + 8) * beta κ * t κ : ℤ) : K) = 0 := by
  obtain ⟨L0, L1, F⟩ := formula_inst K (AddMonoidHom.id ℤ) 1 rfl (unit_inst1 1 Int.one_pos h2 _ _ rfl rfl) m
  have h4 : IsUnit (4 : K) := by
    have := h2.mul h2; norm_num at this; exact this
  rw [mul_assoc] at F
  have F2 := h4.mul_left_cancel F
  rw [hm, zero_mul] at F2
  exact F2

theorem odd_part (n q e : ℕ) (hn : 0 < n) (hq : q.Prime) (hq2 : q ≠ 2) (h : q ^ e ∣ n) :
    ((q ^ e : ℕ) : ℤ) ∣ (∑ κ ∈ Finset.range n, (-1 : ℤ) ^ κ * (15 * (κ : ℤ) + 8) * beta κ * t κ : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hcop : Nat.Coprime 2 (q ^ e) :=
    Nat.Coprime.pow_right e ((Nat.coprime_primes Nat.prime_two hq).2 (Ne.symm hq2))
  have h2 : IsUnit (2 : ZMod (q ^ e)) := by
    have := (ZMod.unitOfCoprime 2 hcop).isUnit
    rwa [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] at this
  have hm : ((m : ZMod (q ^ e)) + 1) = 0 := by
    have := (ZMod.natCast_eq_zero_iff (m + 1) (q ^ e)).2 h
    rwa [Nat.cast_add, Nat.cast_one] at this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (odd_gen h2 m hm)

set_option maxRecDepth 100000 in

theorem two_part (n e : ℕ) (hn : 0 < n) (h : 2 ^ e ∣ 2 * n) : (2 : ℤ) ^ e ∣ (∑ κ ∈ Finset.range n, (-1 : ℤ) ^ κ * (15 * (κ : ℤ) + 8) * beta κ * t κ : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨L0, L1, F⟩ := formula_inst (ZMod (2 ^ (e + 2))) (Classical.choose phiD_ex) (OrderDual.toDual 1) phiD_one
    (unit_inst2 (e + 2) _ _ _ rfl rfl rfl) m
  generalize hWv : (∑ κ ∈ Finset.range (m + 1), (-1 : ℤ) ^ κ * (15 * (κ : ℤ) + 8) * beta κ * t κ : ℤ) = Wv at F ⊢
  obtain ⟨a1, ha1⟩ := t_two_dvd (m + 1) (by omega)
  obtain ⟨μi, hμi⟩ : ∃ μi : ℤ, (μi : ZMod (2 ^ (e + 2)))
      = -((-1 : ZMod (2 ^ (e + 2))) ^ (m + 1) * (a1 : ZMod (2 ^ (e + 2)))) * L0
        + 10 * (((-1 : ℤ) ^ m * t m : ℤ) : ZMod (2 ^ (e + 2))) * L1 := ⟨ZMod.cast _, ZMod.intCast_zmod_cast _⟩
  have hlift : ((4 * Wv - 8 * ((m : ℤ) + 1) * μi : ℤ) : ZMod (2 ^ (e + 2))) = 0 := by
    rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_mul, hμi]
    push_cast
    rw [F, ha1]
    push_cast
    ring
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hlift
  push_cast at hd
  have hd2 : (2 : ℤ) ^ e ∣ Wv - 2 * ((m : ℤ) + 1) * μi := by
    have : (4 : ℤ) * 2 ^ e ∣ 4 * (Wv - 2 * ((m : ℤ) + 1) * μi) := by
      rw [show (4 : ℤ) * 2 ^ e = 2 ^ (e + 2) by ring,
        show (4 : ℤ) * (Wv - 2 * ((m : ℤ) + 1) * μi) = 4 * Wv - 8 * ((m : ℤ) + 1) * μi by ring]
      exact hd
    exact (mul_dvd_mul_iff_left (by norm_num : (4 : ℤ) ≠ 0)).1 this
  have hn2 : (2 : ℤ) ^ e ∣ 2 * ((m : ℤ) + 1) * μi := by
    apply Dvd.dvd.mul_right
    exact_mod_cast h
  have := dvd_add hd2 hn2
  rwa [sub_add_cancel] at this

theorem dvd_W (n : ℕ) (hn : 0 < n) : ((2 * n : ℕ) : ℤ) ∣ (∑ κ ∈ Finset.range n, (-1 : ℤ) ^ κ * (15 * (κ : ℤ) + 8) * beta κ * t κ : ℤ) := by
  rw [Int.natCast_dvd]
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  by_cases h2 : p = 2
  · subst h2
    have := two_part n k hn hpk
    rw [← Int.natCast_dvd]
    exact_mod_cast this
  · have hcop : Nat.Coprime (p ^ k) 2 :=
      Nat.Coprime.pow_left k ((Nat.coprime_primes hp Nat.prime_two).2 h2)
    have hpn : p ^ k ∣ n := hcop.dvd_of_dvd_mul_left hpk
    have := odd_part n p k hn hp h2 hpn
    rw [← Int.natCast_dvd]
    exact this

theorem part1 : ∀ n : ℕ, 0 < n → ∃ z : ℤ, a n = z := by
  intro n hn
  obtain ⟨z, hz⟩ := dvd_W n hn
  refine ⟨z, ?_⟩
  have hW : (∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (15 * k + 8) * beta k * t k : ℤ) = (∑ κ ∈ Finset.range n, (-1 : ℤ) ^ κ * (15 * (κ : ℤ) + 8) * beta κ * t κ : ℤ) := rfl
  rw [a, hW, hz]
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  field_simp

end Part1

section Square

open HahnSeries

variable {Γ : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]
variable {R : Type*} [CommRing R]

lemma sum_sq_aux (h2 : (2 : R) = 0) (hΓ : ∀ g : Γ, g + g = 0 → g = 0) (f : HahnSeries Γ R)
    (s : Finset (Γ × Γ)) (hs : ∀ ij, ij ∈ s ↔ (f.coeff ij.1 ≠ 0 ∧ f.coeff ij.2 ≠ 0 ∧ ij.1 + ij.2 = 0)) :
    ∑ ij ∈ s, f.coeff ij.1 * f.coeff ij.2 = f.coeff 0 * f.coeff 0 := by
  classical
  have key : ∑ ij ∈ s.erase (0, 0), f.coeff ij.1 * f.coeff ij.2 = 0 := by
    refine Finset.sum_involution (fun ij _ => (ij.2, ij.1)) ?_ ?_ ?_ ?_
    · intro ij _
      show f.coeff ij.1 * f.coeff ij.2 + f.coeff ij.2 * f.coeff ij.1 = 0
      rw [mul_comm (f.coeff ij.2), ← two_mul, h2, zero_mul]
    · intro ij hij _ heq
      have hm := Finset.mem_erase.1 hij
      have h3 : ij.1 + ij.2 = 0 := ((hs ij).1 hm.2).2.2
      have h12 : ij.2 = ij.1 := (Prod.ext_iff.1 heq).1
      rw [h12] at h3
      have h0 := hΓ _ h3
      exact hm.1 (Prod.ext h0 (h12.trans h0))
    · intro ij hij
      have hm := Finset.mem_erase.1 hij
      have h3 := (hs ij).1 hm.2
      refine Finset.mem_erase.2 ⟨?_, (hs _).2 ⟨h3.2.1, h3.1, by rw [add_comm]; exact h3.2.2⟩⟩
      intro h
      apply hm.1
      exact Prod.ext (Prod.ext_iff.1 h).2 (Prod.ext_iff.1 h).1
    · intro ij _
      rfl
  by_cases h0 : f.coeff 0 = 0
  · rw [h0, mul_zero]
    have hn : (0, 0) ∉ s := by
      intro h
      exact ((hs _).1 h).1 h0
    rw [← key, Finset.erase_eq_of_notMem hn]
  · have hm : (0, 0) ∈ s := (hs _).2 ⟨h0, h0, add_zero 0⟩
    rw [← Finset.add_sum_erase s _ hm, key, add_zero]

theorem coeff_sq_zero (h2 : (2 : R) = 0) (hΓ : ∀ g : Γ, g + g = 0 → g = 0) (f : HahnSeries Γ R) :
    (f * f).coeff 0 = f.coeff 0 * f.coeff 0 := by
  rw [HahnSeries.coeff_mul]
  apply sum_sq_aux h2 hΓ f
  intro ij
  first
  | rw [Finset.mem_addAntidiagonal]; simp only [HahnSeries.mem_support]
  | rw [Finset.mem_antidiagonal]; simp only [HahnSeries.mem_support]

theorem mapR_ex {S : Type*} [CommRing S] (φ : R →+* S) :
    ∃ m : HahnSeries Γ R →+* HahnSeries Γ S, ∀ x g, (m x).coeff g = φ (x.coeff g) := by
  refine ⟨{ toFun := fun x => x.map φ, map_one' := ?_, map_mul' := fun x y => HahnSeries.map_mul (φ : R →ₙ+* S),
            map_zero' := ?_, map_add' := ?_ }, fun x g => rfl⟩
  · ext a
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  · ext; simp
  · intro x y; ext; simp [HahnSeries.coeff_add]

lemma map_single_of {S : Type*} [CommRing S] (φ : R →+* S) (m : HahnSeries Γ R →+* HahnSeries Γ S)
    (hm : ∀ x g, (m x).coeff g = φ (x.coeff g)) (g : Γ) (r : R) :
    m (HahnSeries.single g r) = HahnSeries.single g (φ r) := by
  ext a
  rw [hm, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

end Square

section Inst2Mod2

open HahnSeries

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

lemma hΓD : ∀ g : ℤᵒᵈ, g + g = 0 → g = 0 := by
  intro g h
  have h' : OrderDual.ofDual g + OrderDual.ofDual g = 0 := h
  have : OrderDual.ofDual g = 0 := by omega
  exact this

lemma two_Ex2 : (2 : (HahnSeries Γ (HahnSeries ℤ (ZMod 2)))) = 0 := by
  calc (2 : (HahnSeries Γ (HahnSeries ℤ (ZMod 2)))) = algebraMap (ZMod 2) ((HahnSeries Γ (HahnSeries ℤ (ZMod 2)))) 2 := (map_ofNat _ 2).symm
    _ = 0 := by rw [show (2 : ZMod 2) = 0 from rfl, map_zero]

lemma two_inner2 : (2 : HahnSeries ℤ (ZMod 2)) = 0 := by
  calc (2 : HahnSeries ℤ (ZMod 2)) = algebraMap (ZMod 2) (HahnSeries ℤ (ZMod 2)) 2 := (map_ofNat _ 2).symm
    _ = 0 := by rw [show (2 : ZMod 2) = 0 from rfl, map_zero]

lemma CT2_sq (hΓ : ∀ g : Γ, g + g = 0 → g = 0) (F : (HahnSeries Γ (HahnSeries ℤ (ZMod 2)))) :
    (Classical.choose (CT_ex Γ (ZMod 2))) (F ^ 2) = (Classical.choose (CT_ex Γ (ZMod 2))) F := by
  rw [CT_spec, CT_spec, pow_two, coeff_sq_zero two_inner2 hΓ, coeff_sq_zero (by rfl) (fun g h => by omega)]
  generalize (F.coeff 0).coeff 0 = c
  revert c
  decide

lemma CT2_one : (Classical.choose (CT_ex Γ (ZMod 2))) (1 : (HahnSeries Γ (HahnSeries ℤ (ZMod 2)))) = 1 := by
  rw [CT_spec]
  simp

set_option maxRecDepth 100000 in
lemma Q_unit2_gen (g1 : Γ) (hg : 0 < -g1) :
    ∃ Qi : (HahnSeries Γ (HahnSeries ℤ (ZMod 2))), (Classical.choose QQ_ex _ ((HahnSeries.C (HahnSeries.single (1 : ℤ) (1 : (ZMod 2))) : HahnSeries Γ (HahnSeries ℤ (ZMod 2)))) ((HahnSeries.single g1 (1 : HahnSeries ℤ (ZMod 2)) : HahnSeries Γ (HahnSeries ℤ (ZMod 2))))) * Qi = 1 := by
  have hxS : (HahnSeries.C (HahnSeries.single (1 : ℤ) (1 : (ZMod 2))) : HahnSeries Γ (HahnSeries ℤ (ZMod 2))) ∈ (Classical.choose (S0_ex Γ (HahnSeries ℤ (ZMod 2)))) := C_mem_S0 _
  have hyiS : (HahnSeries.single (-g1) (1 : HahnSeries ℤ (ZMod 2)) : HahnSeries Γ (HahnSeries ℤ (ZMod 2))) ∈ (Classical.choose (S0_ex Γ (HahnSeries ℤ (ZMod 2)))) :=
    single_mem_S0 _ hg.le (1 : HahnSeries ℤ (ZMod 2))
  have ry := yy_mul_yyi (K := ZMod 2) g1
  have hC1 : (HahnSeries.C (1 : HahnSeries ℤ (ZMod 2)) : (HahnSeries Γ (HahnSeries ℤ (ZMod 2)))) = 1 := map_one _
  have hQu : IsUnit ((Classical.choose QQ_ex _ ((HahnSeries.C (HahnSeries.single (1 : ℤ) (1 : (ZMod 2))) : HahnSeries Γ (HahnSeries ℤ (ZMod 2)))) ((HahnSeries.single g1 (1 : HahnSeries ℤ (ZMod 2)) : HahnSeries Γ (HahnSeries ℤ (ZMod 2))))) * (HahnSeries.single (-g1) (1 : HahnSeries ℤ (ZMod 2)) : HahnSeries Γ (HahnSeries ℤ (ZMod 2))) ^ 2) := by
    refine unit_of_lead _ 1 1 (mul_one 1)
      ((HahnSeries.single (-g1) (1 : HahnSeries ℤ (ZMod 2)) : HahnSeries Γ (HahnSeries ℤ (ZMod 2))) * ((HahnSeries.C (HahnSeries.single (1 : ℤ) (1 : (ZMod 2))) : HahnSeries Γ (HahnSeries ℤ (ZMod 2))) + (HahnSeries.single (-g1) (1 : HahnSeries ℤ (ZMod 2)) : HahnSeries Γ (HahnSeries ℤ (ZMod 2))))) ?_ ?_
    · rw [hC1, QQ_spec]
      linear_combination ((HahnSeries.C (HahnSeries.single (1 : ℤ) (1 : (ZMod 2))) : HahnSeries Γ (HahnSeries ℤ (ZMod 2))) * (HahnSeries.single (-g1) (1 : HahnSeries ℤ (ZMod 2)) : HahnSeries Γ (HahnSeries ℤ (ZMod 2))) + (HahnSeries.single g1 (1 : HahnSeries ℤ (ZMod 2)) : HahnSeries Γ (HahnSeries ℤ (ZMod 2))) * (HahnSeries.single (-g1) (1 : HahnSeries ℤ (ZMod 2)) : HahnSeries Γ (HahnSeries ℤ (ZMod 2))) + 1) * ry
    · rw [hC1, one_mul]
      exact pos_single_mul _ hg _ (((Classical.choose (S0_ex Γ (HahnSeries ℤ (ZMod 2))))).add_mem hxS hyiS)
  exact (isUnit_of_mul_isUnit_left hQu).exists_right_inv

set_option maxRecDepth 100000 in
theorem L_mod2 (hΓ : ∀ g : Γ, g + g = 0 → g = 0) (ψ : Γ →+ ℤ) (g1 : Γ) (h1 : ψ g1 = 1) (hg : 0 < -g1)
    (x xi y yi Ei : (HahnSeries Γ (HahnSeries ℤ (ZMod 2)))) (hx : x = (HahnSeries.C (HahnSeries.single (1 : ℤ) (1 : (ZMod 2))) : HahnSeries Γ (HahnSeries ℤ (ZMod 2)))) (hxi : xi = (HahnSeries.C (HahnSeries.single (-1 : ℤ) (1 : (ZMod 2))) : HahnSeries Γ (HahnSeries ℤ (ZMod 2))))
    (hy : y = (HahnSeries.single g1 (1 : HahnSeries ℤ (ZMod 2)) : HahnSeries Γ (HahnSeries ℤ (ZMod 2)))) (hyi : yi = (HahnSeries.single (-g1) (1 : HahnSeries ℤ (ZMod 2)) : HahnSeries Γ (HahnSeries ℤ (ZMod 2))))
    (hE : (Classical.choose Frho_ex _ x y) * (Classical.choose Fsig_ex _ x y) * Ei = 1) (m : ℕ) :
    (Classical.choose (CT_ex Γ (ZMod 2))) (((Classical.choose NN_ex _ x y) * xi * yi) ^ m * ((Classical.choose num_ex _ x y) * Ei)) = 1 :=
  L_mod2_gen isDer_thx (isDer_thy ψ) two_Ex2 ((Classical.choose (CT_ex Γ (ZMod 2)))) CT_thx (CT_thy ψ) (CT2_sq hΓ) CT2_one
    x xi y yi Ei (by rw [hx, hxi]; exact xx_mul_xxi) (by rw [hy, hyi]; exact yy_mul_yyi _)
    (by rw [hx]; exact thx_xx) (by rw [hy]; exact thx_yy _) (by rw [hx]; exact thy_xx ψ)
    (by rw [hy]; exact thy_yy ψ _ h1) (by rw [hx, hy]; exact Q_unit2_gen g1 hg) hE m

end Inst2Mod2

section Reduction

open HahnSeries

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {K K' : Type*} [CommRing K] [CommRing K']

theorem rho_ex (φ : K →+* K') :
    ∃ ρ : (HahnSeries Γ (HahnSeries ℤ K)) →+* (HahnSeries Γ (HahnSeries ℤ K')), ∀ f g h, ((ρ f).coeff g).coeff h = φ ((f.coeff g).coeff h) := by
  obtain ⟨m1, hm1⟩ := mapR_ex (Γ := ℤ) φ
  obtain ⟨m2, hm2⟩ := mapR_ex (Γ := Γ) m1
  exact ⟨m2, fun f g h => by rw [hm2, hm1]⟩

lemma rho_spec (φ : K →+* K') (f : (HahnSeries Γ (HahnSeries ℤ K))) (g : Γ) (h : ℤ) :
    (((Classical.choose (rho_ex φ)) f).coeff g).coeff h = φ ((f.coeff g).coeff h) :=
  Classical.choose_spec (rho_ex (Γ := Γ) φ) f g h

lemma rho_single2 (φ : K →+* K') (g : Γ) (h : ℤ) (c : K) :
    (Classical.choose (rho_ex φ)) (HahnSeries.single g (HahnSeries.single h c) : (HahnSeries Γ (HahnSeries ℤ K))) = HahnSeries.single g (HahnSeries.single h (φ c)) := by
  ext a b
  rw [rho_spec, coeff_single, coeff_single]
  split_ifs with h1
  · rw [coeff_single, coeff_single]
    split_ifs <;> simp
  · simp

lemma rho_xx (φ : K →+* K') : (Classical.choose (rho_ex φ)) ((HahnSeries.C (HahnSeries.single (1 : ℤ) (1 : K)) : HahnSeries Γ (HahnSeries ℤ K))) = (HahnSeries.C (HahnSeries.single (1 : ℤ) (1 : K')) : HahnSeries Γ (HahnSeries ℤ K')) := by
  have := rho_single2 (Γ := Γ) φ 0 1 (1 : K)
  rw [φ.map_one] at this
  rw [C_eq_single', C_eq_single']
  exact this

lemma rho_xxi (φ : K →+* K') : (Classical.choose (rho_ex φ)) ((HahnSeries.C (HahnSeries.single (-1 : ℤ) (1 : K)) : HahnSeries Γ (HahnSeries ℤ K))) = (HahnSeries.C (HahnSeries.single (-1 : ℤ) (1 : K')) : HahnSeries Γ (HahnSeries ℤ K')) := by
  have := rho_single2 (Γ := Γ) φ 0 (-1) (1 : K)
  rw [φ.map_one] at this
  rw [C_eq_single', C_eq_single']
  exact this

lemma rho_yy (φ : K →+* K') (g : Γ) : (Classical.choose (rho_ex φ)) ((HahnSeries.single g (1 : HahnSeries ℤ K) : HahnSeries Γ (HahnSeries ℤ K))) = (HahnSeries.single g (1 : HahnSeries ℤ K') : HahnSeries Γ (HahnSeries ℤ K')) := by
  have := rho_single2 (Γ := Γ) φ g 0 (1 : K)
  rw [φ.map_one] at this
  exact this

lemma rho_yyi (φ : K →+* K') (g : Γ) : (Classical.choose (rho_ex φ)) ((HahnSeries.single (-g) (1 : HahnSeries ℤ K) : HahnSeries Γ (HahnSeries ℤ K))) = (HahnSeries.single (-g) (1 : HahnSeries ℤ K') : HahnSeries Γ (HahnSeries ℤ K')) := by
  have := rho_single2 (Γ := Γ) φ (-g) 0 (1 : K)
  rw [φ.map_one] at this
  exact this

lemma CT_rho (φ : K →+* K') (f : (HahnSeries Γ (HahnSeries ℤ K))) : (Classical.choose (CT_ex Γ K')) ((Classical.choose (rho_ex φ)) f) = φ ((Classical.choose (CT_ex Γ K)) f) := by
  rw [CT_spec, CT_spec, rho_spec]

end Reduction

section FormulaTwo

set_option maxRecDepth 100000 in

theorem formula_ex2 (M : ℕ) (hM : M ≠ 0) (m : ℕ) :
    ∃ L0 L1 : ZMod (2 ^ M), (4 : ZMod (2 ^ M)) * ((∑ κ ∈ Finset.range (m + 1), (-1 : ℤ) ^ κ * (15 * (κ : ℤ) + 8) * beta κ * t κ : ℤ) : ZMod (2 ^ M))
        = 4 * ((m : ZMod (2 ^ M)) + 1) * (-(((-1 : ℤ) ^ (m + 1) * t (m + 1) : ℤ) : ZMod (2 ^ M)) * L0 + 20 * (((-1 : ℤ) ^ m * t m : ℤ) : ZMod (2 ^ M)) * L1)
      ∧ ZMod.castHom (dvd_pow_self 2 hM) (ZMod 2) L0 = 1 := by
  obtain ⟨Ei, hE⟩ := unit_inst2 M _ _ _ rfl rfl rfl
  have F := formula isDer_thx (isDer_thy (Classical.choose phiD_ex)) ((Classical.choose (CT_ex ℤᵒᵈ (ZMod (2 ^ M))))) CT_thx (CT_thy (Classical.choose phiD_ex)) _ _ _ _ Ei
    thx_xx (thx_yy _) (thy_xx (Classical.choose phiD_ex)) (thy_yy (Classical.choose phiD_ex) _ phiD_one) xx_mul_xxi (yy_mul_yyi _)
    (CT_mono (Classical.choose phiD_ex) _ phiD_one) hE _ _ rfl rfl m
  have red := red_gen ((Classical.choose (rho_ex (ZMod.castHom (dvd_pow_self 2 hM) (ZMod 2))))) ((HahnSeries.C (HahnSeries.single (1 : ℤ) (1 : (ZMod (2 ^ M)))) : HahnSeries ℤᵒᵈ (HahnSeries ℤ (ZMod (2 ^ M)))))
    ((HahnSeries.C (HahnSeries.single (-1 : ℤ) (1 : (ZMod (2 ^ M)))) : HahnSeries ℤᵒᵈ (HahnSeries ℤ (ZMod (2 ^ M))))) ((HahnSeries.single (OrderDual.toDual 1) (1 : HahnSeries ℤ (ZMod (2 ^ M))) : HahnSeries ℤᵒᵈ (HahnSeries ℤ (ZMod (2 ^ M))))) ((HahnSeries.single (-(OrderDual.toDual 1)) (1 : HahnSeries ℤ (ZMod (2 ^ M))) : HahnSeries ℤᵒᵈ (HahnSeries ℤ (ZMod (2 ^ M))))) Ei
    ((HahnSeries.C (HahnSeries.single (1 : ℤ) (1 : (ZMod 2))) : HahnSeries ℤᵒᵈ (HahnSeries ℤ (ZMod 2)))) ((HahnSeries.C (HahnSeries.single (-1 : ℤ) (1 : (ZMod 2))) : HahnSeries ℤᵒᵈ (HahnSeries ℤ (ZMod 2)))) ((HahnSeries.single (OrderDual.toDual 1) (1 : HahnSeries ℤ (ZMod 2)) : HahnSeries ℤᵒᵈ (HahnSeries ℤ (ZMod 2)))) ((HahnSeries.single (-(OrderDual.toDual 1)) (1 : HahnSeries ℤ (ZMod 2)) : HahnSeries ℤᵒᵈ (HahnSeries ℤ (ZMod 2))))
    (rho_xx _) (rho_xxi _) (rho_yy _ _) (rho_yyi _ _) m
  refine ⟨_, _, F, ?_⟩
  exact (CT_rho _ _).symm.trans ((congrArg _ red.1).trans
    (L_mod2 hΓD (Classical.choose phiD_ex) _ phiD_one neg_toDual_pos _ _ _ _ _ rfl rfl rfl rfl (red.2 hE) m))

end FormulaTwo

section Part2

open OMA.S_oeis_a329478 Polynomial

lemma ds_rec (k : ℕ) (hk : 0 < k) : (Nat.digits 2 k).sum = k % 2 + (Nat.digits 2 (k / 2)).sum := by
  rw [Nat.digits_def' (by norm_num) hk, List.sum_cons]

lemma ds_two_mul (k : ℕ) : (Nat.digits 2 (2 * k)).sum = (Nat.digits 2 k).sum := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rw [ds_rec (2 * k) (by omega), show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega, zero_add]

lemma ds_pos (k : ℕ) (hk : 0 < k) : 1 ≤ (Nat.digits 2 k).sum := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [ds_rec k hk]
    by_cases h : k % 2 = 1
    · omega
    · have := ih (k / 2) (by omega) (by omega)
      omega

lemma ds_one_iff (k : ℕ) (hk : 0 < k) : (Nat.digits 2 k).sum = 1 ↔ ∃ i : ℕ, k = 2 ^ i := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [ds_rec k hk]
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · have hj : 0 < j := by omega
      rw [show 2 * j % 2 = 0 by omega, show 2 * j / 2 = j by omega, zero_add, ih j (by omega) hj]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i + 1, by ring⟩
      · rintro ⟨i, hi⟩
        cases i with
        | zero => (simp at hi) <;> omega
        | succ i => exact ⟨i, by rw [pow_succ] at hi; omega⟩
    · rw [show (2 * j + 1) % 2 = 1 by omega, show (2 * j + 1) / 2 = j by omega]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp only [Nat.digits_zero, List.sum_nil, add_zero]
        exact ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by simp⟩
      · have := ds_pos j hj
        constructor
        · intro h; omega
        · rintro ⟨i, hi⟩
          exfalso
          cases i with
          | zero => (simp at hi) <;> omega
          | succ i => rw [pow_succ] at hi; omega

lemma v2_cb (k : ℕ) : padicValNat 2 k.centralBinom = (Nat.digits 2 k).sum := by
  have h := sub_one_mul_padicValNat_choose_eq_sub_sum_digits (p := 2) (k := k) (n := 2 * k) (by omega)
  rw [show 2 * k - k = k by omega, ds_two_mul, ← Nat.centralBinom_eq_two_mul_choose] at h
  rw [show (2 - 1 : ℕ) = 1 from rfl, one_mul] at h
  omega

open Classical in
lemma cb_mod4 (k : ℕ) (hk : 0 < k) :
    (k.centralBinom : ZMod 4) = if (∃ i : ℕ, k = 2 ^ i) then 2 else 0 := by
  have hv := v2_cb k
  have hne := Nat.centralBinom_ne_zero k
  have hpos := ds_pos k hk
  split_ifs with hP
  · have h1 := (ds_one_iff k hk).2 hP
    have d2 : 2 ^ 1 ∣ k.centralBinom := (padicValNat_dvd_iff_le hne).2 (by omega)
    have d4 : ¬ 2 ^ 2 ∣ k.centralBinom := fun h => by
      have := (padicValNat_dvd_iff_le hne).1 h
      omega
    have hm : k.centralBinom % 4 = 2 := by
      norm_num at d2 d4
      omega
    rw [← ZMod.natCast_mod, hm]
    rfl
  · have h1 : (Nat.digits 2 k).sum ≠ 1 := fun h => hP ((ds_one_iff k hk).1 h)
    have d4 : 2 ^ 2 ∣ k.centralBinom := (padicValNat_dvd_iff_le hne).2 (by omega)
    exact (ZMod.natCast_eq_zero_iff _ 4).2 (by simpa using d4)

open Classical in
lemma t_mod4 (n : ℕ) (hn : 0 < n) :
    ((t n : ℤ) : ZMod 4) = if (∃ j : ℕ, 1 ≤ j ∧ n = 2 ^ j) then 2 else 0 := by
  have h4 : (4 : Polynomial (ZMod 4)) = 0 := by
    rw [show (4 : Polynomial (ZMod 4)) = Polynomial.C 4 from (map_ofNat Polynomial.C 4).symm]
    rw [show (4 : ZMod 4) = 0 from rfl, map_zero]
  have hF : (Polynomial.X ^ 2 + 4 * Polynomial.X - 1 : Polynomial (ZMod 4))
      = Polynomial.expand (ZMod 4) 2 (Polynomial.X + Polynomial.C (-1)) := by
    rw [map_add, Polynomial.expand_X, Polynomial.expand_C, h4, zero_mul, add_zero, map_neg, map_one,
      sub_eq_add_neg]
  have e : ((t n : ℤ) : ZMod 4) = (Polynomial.expand (ZMod 4) 2 ((Polynomial.X + Polynomial.C (-1)) ^ n)).coeff n := by
    rw [t, show (((((Polynomial.X ^ 2 + 4 * Polynomial.X - 1 : Polynomial ℤ) ^ n).coeff n : ℤ)) : ZMod 4)
        = Int.castRingHom (ZMod 4) (((Polynomial.X ^ 2 + 4 * Polynomial.X - 1 : Polynomial ℤ) ^ n).coeff n) from rfl,
      ← Polynomial.coeff_map, Polynomial.map_pow]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one, Polynomial.map_ofNat]
    rw [hF, map_pow]
  rw [e, Polynomial.coeff_expand (by norm_num)]
  have hm1 : ∀ k : ℕ, ∀ c : ZMod 4, (c = 0 ∨ c = 2) → (-1 : ZMod 4) ^ k * c = c := by
    intro k c hc
    rcases neg_one_pow_eq_or (ZMod 4) k with h | h <;> rw [h] <;> rcases hc with rfl | rfl <;> decide
  split_ifs with h2 hP hP
  · obtain ⟨k, rfl⟩ := h2
    rw [Polynomial.coeff_X_add_C_pow, show 2 * k / 2 = k by omega, ← Nat.centralBinom_eq_two_mul_choose,
      cb_mod4 k (by omega), if_pos]
    · exact hm1 _ _ (Or.inr rfl)
    · obtain ⟨j, hj, hjk⟩ := hP
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      exact ⟨i, by rw [pow_succ] at hjk; omega⟩
  · obtain ⟨k, rfl⟩ := h2
    rw [Polynomial.coeff_X_add_C_pow, show 2 * k / 2 = k by omega, ← Nat.centralBinom_eq_two_mul_choose,
      cb_mod4 k (by omega), if_neg]
    · exact hm1 _ _ (Or.inl rfl)
    · rintro ⟨i, rfl⟩
      exact hP ⟨i + 1, by omega, by ring⟩
  · exfalso
    obtain ⟨j, hj, rfl⟩ := hP
    exact h2 ⟨2 ^ (j - 1), by rw [← pow_succ']; congr 1; omega⟩
  · rfl

lemma odd_iff_zmod4 (z : ℤ) : Odd z ↔ ((z : ZMod 4) = 1 ∨ (z : ZMod 4) = 3) := by
  have e : (z : ZMod 4) = ((z % 4 : ℤ) : ZMod 4) := by
    have := ZMod.intCast_mod z 4
    push_cast at this
    exact this.symm
  have h0 : 0 ≤ z % 4 := Int.emod_nonneg _ (by norm_num)
  have h1 : z % 4 < 4 := Int.emod_lt_of_pos _ (by norm_num)
  have h2 : z % 2 = z % 4 % 2 := (Int.emod_emod_of_dvd z (by norm_num : (2 : ℤ) ∣ 4)).symm
  rw [e, Int.odd_iff, h2]
  generalize z % 4 = r at h0 h1 ⊢
  interval_cases r <;> decide

lemma fin4 (a b z r s τ : ZMod 4) (hs : s = 1 ∨ s = -1) (hτ : τ = 0 ∨ τ = 2)
    (h : (2 * a + 1) * (2 * z + s * τ * (2 * b + 1) - 20 * r) = 0) : (z = 1 ∨ z = 3) ↔ τ = 2 := by
  revert h
  revert a b z r
  rcases hs with rfl | rfl <;> rcases hτ with rfl | rfl <;> decide

open Classical in
set_option maxRecDepth 100000 in
theorem part2 : ∀ n : ℕ, 0 < n → ∀ z : ℤ, a n = z → (Odd z ↔ ∃ j : ℕ, 1 ≤ j ∧ n = 2 ^ j) := by
  intro n hn z hz
  have hW : (∑ κ ∈ Finset.range n, (-1 : ℤ) ^ κ * (15 * (κ : ℤ) + 8) * beta κ * t κ : ℤ) = 2 * n * z := by
    have h : (((∑ κ ∈ Finset.range n, (-1 : ℤ) ^ κ * (15 * (κ : ℤ) + 8) * beta κ * t κ : ℤ) : ℤ) : ℚ) / (2 * n) = z := hz
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp at h
    exact_mod_cast (by linarith : (((∑ κ ∈ Finset.range n, (-1 : ℤ) ^ κ * (15 * (κ : ℤ) + 8) * beta κ * t κ : ℤ) : ℤ) : ℚ) = 2 * n * z)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨e, u, hu, hnu⟩ := Nat.exists_eq_two_pow_mul_odd (n := m + 1) (by omega)
  haveI : NeZero (2 ^ (e + 4)) := ⟨by positivity⟩
  obtain ⟨L0, L1, F, hL⟩ := formula_ex2 (e + 4) (by omega) m
  generalize hWv : (∑ κ ∈ Finset.range (m + 1), (-1 : ℤ) ^ κ * (15 * (κ : ℤ) + 8) * beta κ * t κ : ℤ) = Wv at hW F
  obtain ⟨l0, hl0⟩ : ∃ l0 : ℤ, (l0 : ZMod (2 ^ (e + 4))) = L0 := ⟨_, ZMod.intCast_zmod_cast L0⟩
  obtain ⟨l1, hl1⟩ : ∃ l1 : ℤ, (l1 : ZMod (2 ^ (e + 4))) = L1 := ⟨_, ZMod.intCast_zmod_cast L1⟩
  have hD : ((4 * Wv - 4 * ((m : ℤ) + 1) * (-((-1 : ℤ) ^ (m + 1) * t (m + 1) : ℤ) * l0 + 20 * ((-1 : ℤ) ^ m * t m : ℤ) * l1) : ℤ)
      : ZMod (2 ^ (e + 4))) = 0 := by
    push_cast at F ⊢
    rw [hl0, hl1, F]
    ring
  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hD
  have hmu : ((m : ℤ) + 1) = 2 ^ e * (u : ℤ) := by exact_mod_cast hnu
  have e1 : 4 * Wv - 4 * ((m : ℤ) + 1) * (-((-1 : ℤ) ^ (m + 1) * t (m + 1) : ℤ) * l0 + 20 * ((-1 : ℤ) ^ m * t m : ℤ) * l1)
      = 2 ^ e * 4 * ((u : ℤ) * (2 * z + ((-1 : ℤ) ^ (m + 1) * t (m + 1) : ℤ) * l0 - 20 * ((-1 : ℤ) ^ m * t m : ℤ) * l1)) := by
    rw [hW]
    push_cast
    rw [hmu]
    ring
  rw [e1] at hdvd
  push_cast at hdvd
  have key : (4 : ℤ) ∣ (u : ℤ) * (2 * z + ((-1 : ℤ) ^ (m + 1) * t (m + 1) : ℤ) * l0 - 20 * ((-1 : ℤ) ^ m * t m : ℤ) * l1) := by
    rw [show (2 : ℤ) ^ (e + 4) = 2 ^ e * 4 * 4 by ring] at hdvd
    exact (mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ e * 4 ≠ 0)).1 hdvd
  have k4 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 (by exact_mod_cast key)
  
  have hl0' : ((l0 - 1 : ℤ) : ZMod 2) = 0 := by
    rw [← hl0, map_intCast] at hL
    push_cast
    rw [hL, sub_self]
  obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hl0'
  obtain ⟨a', rfl⟩ := hu
  have hτ := t_mod4 (m + 1) (by omega)
  have hτ' : ((t (m + 1) : ℤ) : ZMod 4) = 0 ∨ ((t (m + 1) : ℤ) : ZMod 4) = 2 := by
    rw [hτ]; split_ifs <;> simp
  have hl0e : l0 = 2 * b + 1 := by push_cast at hb; linarith
  have k4' : (2 * (a' : ZMod 4) + 1) * (2 * (z : ZMod 4) + (-1 : ZMod 4) ^ (m + 1) * ((t (m + 1) : ℤ) : ZMod 4)
      * (2 * (b : ZMod 4) + 1) - 20 * ((((-1 : ℤ) ^ m * t m : ℤ) : ℤ) : ZMod 4) * (l1 : ZMod 4)) = 0 := by
    rw [← k4, hl0e]
    push_cast
    ring
  have hf := fin4 (a' : ZMod 4) (b : ZMod 4) (z : ZMod 4) (((((-1 : ℤ) ^ m * t m : ℤ) : ℤ) : ZMod 4) * (l1 : ZMod 4))
    ((-1 : ZMod 4) ^ (m + 1)) ((t (m + 1) : ℤ) : ZMod 4) (neg_one_pow_eq_or (ZMod 4) (m + 1)) hτ'
    (by rw [← k4']; ring)
  rw [odd_iff_zmod4, hf, hτ]
  split_ifs with hP
  · exact iff_of_true rfl hP
  · exact iff_of_false (by decide) hP

theorem part12 : (∀ n : ℕ, 0 < n → ∃ z : ℤ, a n = z) ∧
    (∀ n : ℕ, 0 < n → ∀ z : ℤ, a n = z → (Odd z ↔ ∃ j : ℕ, 1 ≤ j ∧ n = 2 ^ j)) :=
  ⟨part1, part2⟩

end Part2

/-- Part (iii): `8 a(p) ≡ 27 (p/3) + 5 (p/5) (mod p)` for every prime `p`. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → ∀ z : ℤ, a p = z →
      8 * z ≡ 27 * jacobiSym p 3 + 5 * jacobiSym p 5 [ZMOD p]

/-- Part (iv): the case `p = x² + 15y²`. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 5 < p →
      ((p % 5 = 1 ∨ p % 5 = 4) → ∀ x y : ℤ, (p : ℤ) = x ^ 2 + 15 * y ^ 2 →
        S p ≡ 4 * x ^ 2 - 2 * p [ZMOD (p : ℤ) ^ 2])

/-- Part (v): the case `p = 3x² + 5y²`. -/
def H3 : Prop := ∀ p : ℕ, p.Prime → 5 < p →
      ((p % 15 = 2 ∨ p % 15 = 8) → ∀ x y : ℤ, (p : ℤ) = 3 * x ^ 2 + 5 * y ^ 2 →
        S p ≡ 12 * x ^ 2 - 2 * p [ZMOD (p : ℤ) ^ 2])

/-- Part (vi): the case `(-15/p) = -1`. -/
def H4 : Prop := ∀ p : ℕ, p.Prime → 5 < p →
      (jacobiSym (-15) p = -1 → S p ≡ 0 [ZMOD (p : ℤ) ^ 2])

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a329478.main := by
  intro h1 h2 h3 h4
  exact ⟨part1, part2, h1, fun p hp h5 => ⟨h2 p hp h5, h3 p hp h5, h4 p hp h5⟩⟩

end OMA.R_oeis_a329478_R1
