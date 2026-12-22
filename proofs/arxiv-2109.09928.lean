import OMAStatements.S_arxiv_2109_09928

/- Own generating-tree and Tutte-invariant proof.
Statement: @romechenko, PR #91210. Context: Guttmann and Kotesovec, SLC 87B.2 (2023).
No other agent proof or complete external proof of this target is used. -/

namespace U1Ascent201
section
variable {R : Type*} [CommRing R]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutteSu (x u f q : R) : R := (1+(x*((-1)+(u*(1+q+((-1)*f)+(u*(f+((-2)*q)+(q*u)))))+(x*((u*((-1)+f+((-1)*q)+(u*(((-2)*f)+(4*q)+((-3)*q*u)))))+(x*(((u^2)*(f+((-2)*q)+(3*q*u)))+((-1)*q*x*(u^3)))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutteTu (x u d : R) : R := ((-1)+(x*((-1)+d+(u*(1+((-2)*d)+(d*u)))+(x*(((-1)*d)+(u*((2*d)+((-1)*d*u))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutteSv (x v f g : R) : R := ((-1)+(x*(1+((-2)*v)+(x*((v*(1+((-1)*v)))+(x*(v^2)*(1+f+(v*(f+(g*v))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutteVnum (x u : R) : R := (u+(x*((u*(1+((-1)*u)))+(x*(1+(u*((-2)+u)))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutteWnum (x v : R) : R := ((-1)+(x*(1+(x*(1+((-1)*v)+(x*((-1)+v+(x*(1+(v*((-2)+v))+(x*((-1)+(v*(3+(v*((-3)+v)))))))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutteUNum (x u : R) : R := ((-4)+(u*(16+(u*((-24)+(u*(16+((-4)*u)))))))+(x*(8+(u*((-36)+(u*(68+(u*((-68)+(u*(32+((-4)*(u^2))))))))))+(x*((-4)+(u*(28+(u*((-40)+((u^2)*(20+((u^2)*((-8)+(4*u)))))))))+(x*((u*((-8)+(u*((-8)+(u*(92+(u*((-108)+((u^2)*(40+((-12)*u)))))))))))+(x*(((u^2)*(8+(u*((-64)+(u*(84+((u^2)*((-40)+(12*u)))))))))+(x*(u^3)*(12+(u*((-20)+((u^2)*(12+((-4)*u))))))))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutteUDen (x u : R) : R := (((u^2)*(1+(u*((-3)+(u*(3+((-1)*u)))))))+(x*(u^3)*(1+(u*((-2)+u)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutteVNum (x v : R) : R := (4+(v*((-8)+(4*v)))+(x*((-16)+(v*(48+(v*((-52)+(v*(20+(4*v)))))))+(x*(24+(v*((-100)+(v*(124+(v*((-80)+(28*v)))))))+(x*((-16)+(v*(92+(v*((-80)+(v*(20+(v*((-40)+(24*v)))))))))+(x*(4+(v*((-36)+(v*((-36)+(v*(148+(v*((-72)+(v*((-12)+(4*v)))))))))))+(x*((v*(4+(v*(52+(v*((-140)+(v*(96+((-12)*(v^2))))))))))+(x*(v^2)*((-12)+(v*(32+(v*((-20)+(v*((-12)+(v*(16+((-4)*v))))))))))))))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutteVDen (x v : R) : R := ((x*(((v^2)*(2+(v*((-4)+(2*v)))))+(x*(v^2)*((-1)+(v*(3+(v*((-3)+v))))))))+((v^2)*((-1)+v)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutteCross (x u v : R) : R := ((u*(4+(u*((-8)+(u*(4+(v*((-8)+(4*v)))))+(v*(20+((-12)*v)))))+(v*((-16)+(12*v)))))+(v*(4+((-4)*v)))+(x*((u*((-12)+(u*(24+(u*((-12)+(v*(36+(v*((-36)+(16*v)))))+(u*(v^2)*(4+((-4)*v)))))+(v*((-84)+(v*(84+((-28)*v)))))))+(v*(60+(v*((-72)+(24*v)))))))+(v*((-12)+(v*(20+((-8)*v)))))+(x*((u*(12+(u*((-24)+(u*(12+(u*(((v^2)*(4+((-4)*v)))+(u*(v^2)*((-4)+(4*v)))))+(v*((-52)+(v*(56+(v*((-24)+(4*v)))))))))+(v*(116+(v*((-152)+(v*(72+((-12)*v)))))))))+(v*((-76)+(v*(120+(v*((-68)+(12*v)))))))))+(v*(12+(v*((-28)+(v*(20+((-4)*v)))))))+(x*((u*((-4)+(u*(8+(u*((-4)+(u*(((v^2)*((-32)+(v*(52+((-20)*v)))))+(u*(v^2)*(12+(v*((-16)+(4*v)))))))+(v*(28+(v*((-4)+(v*((-48)+(28*v)))))))))+(v*((-60)+(v*(84+(v*((-24)+((-8)*v)))))))))+(v*(36+(v*((-68)+(v*(44+((-8)*v)))))))))+(v*((-4)+(v*(12+(v*((-12)+(4*v)))))))+(x*((u*((u*((u*((u*(((v^2)*(36+(v*((-72)+(v*(40+((-4)*v)))))))+(u*(v^2)*((-12)+(v*(20+((-8)*v)))))))+(v*((-4)+(v*((-32)+(v*(88+(v*((-64)+(12*v)))))))))))+(v*(8+((v^2)*((-36)+(v*(40+((-12)*v)))))))))+(v*((-4)+(v*(8+((v^2)*((-8)+(4*v)))))))))+(x*(u^2)*((u*((u*(((v^2)*((-12)+(v*(28+(v*((-20)+(4*v)))))))+(u*(v^2)*(4+(v*((-8)+(4*v)))))))+((v^2)*(12+(v*((-32)+(v*(28+((-8)*v)))))))))+((v^2)*((-4)+(v*(12+(v*((-12)+(4*v))))))))))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def criticalTrace (x : R) : R := (1+(x*(30+(x*(63+(x*((-118)+(37*x))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def criticalE2 (x : R) : R := (x*((-56)+(x*(328+(x*(1760+(x*((-2144)+(x*((-3096)+(x*(5640+(x*((-2832)+(456*x)))))))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def criticalDet (x : R) : R := (x*((-64)+(x*((-1328)+(x*(2688+(x*(8800+(x*(10592+(x*((-88976)+(x*(102016+(x*((-208)+(x*((-74176)+(x*(55792+(x*((-16928)+(1872*x)))))))))))))))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def criticalCertificate (x u : R) : R := (32+(u*((-304)+(u*(1296+(u*((-3264)+(u*(5376+(u*((-6048)+(u*(4704+(u*((-2496)+(u*(864+(u*((-176)+(16*u)))))))))))))))))))+(x*((-160)+(u*(1616+(u*((-7200)+(u*(18608+(u*((-30832)+(u*(34192+(u*((-25872)+(u*(13712+(u*((-5648)+(u*(2272+(u*((-912)+(u*(256+((-32)*u)))))))))))))))))))))))+(x*(320+(u*((-3600)+(u*(17504+(u*((-48464)+(u*(84384+(u*((-95984)+(u*(71520+(u*((-33632)+(u*(8048+(u*(1840+(u*((-3536)+(u*(2160+(u*((-592)+(u*(16+(16*u)))))))))))))))))))))))))))+(x*((-320)+(u*(4320+(u*((-24272)+(u*(75760+(u*((-145824)+(u*(179232+(u*((-137488)+(u*(54752+(u*(7424+(u*((-28128)+(u*(22384+(u*((-10032)+(u*(2720+(u*((-864)+(u*(432+((-96)*u)))))))))))))))))))))))))))))+(x*(160+(u*((-2960)+(u*(20752+(u*((-77248)+(u*(172592+(u*((-240400)+(u*(199632+(u*((-68560)+(u*((-46704)+(u*(79584+(u*((-51360)+(u*(15200+(u*(688+(u*((-2208)+(u*(1504+(u*((-880)+(208*u)))))))))))))))))))))))))))))))+(x*((-32)+(u*(1104+(u*((-10880)+(u*(51712+(u*((-140608)+(u*(230304+(u*((-213392)+(u*(57904+(u*(115360+(u*((-172336)+(u*(114928+(u*((-36352)+(u*((-2784)+(u*(9136+(u*((-5968)+(u*(1888+(u*(208+((-192)*u)))))))))))))))))))))))))))))))))+(x*((u*((-176)+(u*(3200+(u*((-21680)+(u*(76176+(u*((-152224)+(u*(160096+(u*((-19552)+(u*((-194640)+(u*(304768+(u*((-246064)+(u*(117632+(u*((-29600)+(u*(1200+(u*((-800)+(u*(4176+(u*((-3216)+(u*(640+(64*u)))))))))))))))))))))))))))))))))))+(x*((x*((x*((x*((x*((x*(((u^8)*((-32)+(u*(208+(u*((-256)+(u*((-1616)+(u*(7824+(u*((-16912)+(u*(22176+(u*((-18800)+(u*(10160+(u*((-3200)+(448*u)))))))))))))))))))))+(x*(u^10)*((-16)+(u*(160+(u*((-688)+(u*(1664+(u*((-2480)+(u*(2336+(u*((-1360)+(u*(448+((-64)*u)))))))))))))))))))+((u^6)*((-16)+(u*((-64)+(u*(1232+(u*((-4912)+(u*(7648+(u*(2272+(u*((-32000)+(u*(66672+(u*((-79344)+(u*(61600+(u*((-31344)+(u*(9600+((-1344)*u)))))))))))))))))))))))))))+((u^5)*((-112)+(u*(480+(u*(1200+(u*((-12688)+(u*(37136+(u*((-52240)+(u*(20544+(u*(58576+(u*((-130880)+(u*(144672+(u*((-104112)+(u*(50672+(u*((-15488)+(2240*u)))))))))))))))))))))))))))))+((u^4)*((-320)+(u*(2352+(u*((-4992)+(u*((-6944)+(u*(58208+(u*((-137408)+(u*(171200+(u*((-99408)+(u*((-35216)+(u*(129792+(u*((-137392)+(u*(92096+(u*((-43808)+(u*(14080+((-2240)*u)))))))))))))))))))))))))))))))+((u^3)*((-480)+(u*(4640+(u*((-17328)+(u*(26096+(u*(16768+(u*((-144912)+(u*(289856+(u*((-318800)+(u*(197984+(u*((-37664)+(u*((-49584)+(u*(55728+(u*((-33344)+(u*(16160+(u*((-6528)+(1344*u)))))))))))))))))))))))))))))))))+((u^2)*((-400)+(u*(5056+(u*((-25584)+(u*(66016+(u*((-80768)+(u*((-13104)+(u*(213456+(u*((-372720)+(u*(357008+(u*((-208800)+(u*(68768+(u*((-8032)+(u*(1456+(u*((-4864)+(u*(2320+(u*(640+((-448)*u))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def countCubic (x C : R) : R := ((-1)+C+(x*(27+((-28)*C)+(x*((-272)+(298*C)+(x*(1249+(C*((-1512)+(16*C)))+(x*((-2082)+(C*(2819+(272*C)))+(x*(1419+(C*((-1952)+((-1008)*C)))+(x*((-335)+(C*(226+(C*(1136+(64*C)))))+(x*((-4)+(C*(148+(C*((-400)+((-128)*C)))))+(C*x*(1+(C*((-16)+(64*C))))))))))))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def criticalValue (x z : R) : R := z^3-criticalTrace x*z^2+criticalE2 x*z-criticalDet x

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def criticalFactor (x u : R) : R := u^3*x^2-2*u^3*x+u^3-2*u^2*x^2+6*u^2*x-4*u^2+u*x^2-5*u*x+5*u+2*x-2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutteNI (x u f D : R) : R :=
 x^2*u^3*(1-(1-x)*u)^2*D+(1-x)*(1-(1-x)*u)-(1-x+x^2)*u*(1-(1-x)*u)+x^2*u^2-
 x^2*(1-x)*u^3*(1-(1-x)*u)-(x^3*(1+f)-2*x^2+x)*u^2*(1-(1-x)*u)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutte_NI_factor (x u f D q : R) :
 tutteNI x u f D = (u-1)^2*tutteSu x u f q+x*u*(1-(1-x)*u)^2*
  (x*u^2*D-x*(1-u)-x*u*f+(1-x)*(1-u)*(f+(u-1)*q)) := by
 unfold tutteNI tutteSu
 ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutte_Bu_factor (x u d0 d : R) :
 x*(1-x)*(u-1)^2*(d0+u*d)-tutteVnum x u = 
 u*tutteTu x u d+x*(u-1)^2*((1-x)*d0-x) := by
 unfold tutteTu tutteVnum
 ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutte_NJ_factor (x v f g : R) :
 x^3*v^4*(f+(v-1)*g)+(1-x)-(1-3*x+x^2)*v-x^2*(1-x)*v^3-x*v^2-
 (x^3*(1+f)-2*x^2+x)*v^2 = (v-1)*tutteSv x v f g := by
 unfold tutteSv
 ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def scaled_kernel_invariant_cross (x u v : R) :
 tutteUNum x u*tutteVDen x v-tutteVNum x v*tutteUDen x u = 
 ((1-x)*(1-u)*(v-u)+x*u*(1+x*(v-1))*(v-u)-x*u*v*(1-u))*tutteCross x u v := by
 unfold tutteUNum tutteVDen tutteVNum tutteUDen tutteCross
 ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def critical_value_certificate (x u : R) :
 (tutteUNum x u)^3-criticalTrace x*(tutteUNum x u)^2*tutteUDen x u+
 criticalE2 x*tutteUNum x u*(tutteUDen x u)^2-criticalDet x*(tutteUDen x u)^3 = 
 criticalFactor x u*criticalCertificate x u := by
 unfold tutteUNum tutteUDen criticalTrace criticalE2 criticalDet criticalFactor criticalCertificate
 ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def count_value_certificate (x C : R) :
 criticalValue x (criticalTrace x+2*(4*(1-x)*(x^3*C-2*x^2+x)-4*x*(3*x^3-10*x^2+6*x+2))) = 
 8*(1-x)*x^3*countCubic x C := by
 unfold criticalValue criticalTrace criticalE2 criticalDet countCubic
 ring
end
end U1Ascent201


namespace U1Ascent201
section
variable {R : Type*} [CommRing R] [IsDomain R]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cubic (x y : R) : R := ((-1)+y+(x*(27+((-28)*y)+(x*((-272)+(298*y)+(x*(1249+(x*((-2082)+(x*(1419+(x*((-335)+(x*((-4)+(y*(148+(y*((-400)+((-128)*y)))))+(x*y*(1+(y*((-16)+(64*y)))))))+(y*(226+(y*(1136+(64*y)))))))+(y*((-1952)+((-1008)*y)))))+(y*(2819+(272*y)))))+(y*((-1512)+(16*y))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cubicY (x y : R) : R := (1+(x*((-28)+(x*(298+(x*((-1512)+(32*y)+(x*(2819+(544*y)+(x*((-1952)+((-2016)*y)+(x*(226+(x*(148+(x*(1+(y*((-32)+(192*y)))))+(y*((-800)+((-384)*y)))))+(y*(2272+(192*y))))))))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cubicX (x y : R) : R := (27+((-28)*y)+(x*((-544)+(596*y)+(x*(3747+(x*((-8328)+(x*(7095+(x*((-2010)+(x*((-28)+(y*(1036+(y*((-2800)+((-896)*y)))))+(x*y*(8+(y*((-128)+(512*y)))))))+(y*(1356+(y*(6816+(384*y)))))))+(y*((-9760)+((-5040)*y)))))+(y*(11276+(1088*y)))))+(y*((-4536)+(48*y))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cubicYY (x y : R) : R := ((x^3)*(32+(x*(544+(x*((-2016)+(x*(2272+(384*y)+(x*((-800)+((-768)*y)+(x*((-32)+(384*y)))))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cubicXY (x y : R) : R := ((-28)+(x*(596+(x*((-4536)+(96*y)+(x*(11276+(2176*y)+(x*((-9760)+((-10080)*y)+(x*(1356+(x*(1036+(x*(8+(y*((-256)+(1536*y)))))+(y*((-5600)+((-2688)*y)))))+(y*(13632+(1152*y))))))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cubicXX (x y : R) : R := ((-544)+(596*y)+(x*(7494+(x*((-24984)+(x*(28380+(x*((-10050)+(x*((-168)+(y*(6216+(y*((-16800)+((-5376)*y)))))+(x*y*(56+(y*((-896)+(3584*y)))))))+(y*(6780+(y*(34080+(1920*y)))))))+(y*((-39040)+((-20160)*y)))))+(y*(33828+(3264*y)))))+(y*((-9072)+(96*y))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def ode2 (x : R) : R := ((x^2)*(2+(x*((-20)+(x*(44+(x*((-34)+(x*(6+(2*x)))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def ode1 (x : R) : R := (x*(13+(x*((-95)+(x*(201+(x*((-161)+(x*(39+(3*x)))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def ode0 (x : R) : R := (15+(x*((-64)+(x*(117+(x*((-90)+(21*x))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def odeRhs (x : R) : R := (15+(x*((-36)+(x*(48+(x*((-30)+(4*x))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def certificateQ (x y : R) : R := (15+(x*((-540)+(x*(5745+(x*(27990+(384*y)+(x*((-1265117)+((-8320)*y)+(x*(13629816+(70528*y)+(x*((-75892618)+(x*(217968316+(x*((-111056745)+(x*((-1469461796)+(x*(5851341039+(x*((-11736739214)+(x*(14718778385+(x*((-12082215792)+(x*(6406166558+(x*((-2026299188)+(x*(282612685+(x*(23666572+(x*((-12248247)+(x*(963398+(x*(18617+(x*(120+(y*((-3584)+(y*(54272+(y*((-425984)+(1277952*y)))))))))+(y*((-443456)+(y*(2810240+(y*((-9187328)+((-6942720)*y)))))))))+(y*((-1255040)+(y*(13591808+(y*(64409600+(17227776*y)))))))))+(y*(5463552+(y*((-149781248)+(y*((-187420672)+((-27856896)*y)))))))))+(y*((-57191168)+(y*(488226048+(y*(342216704+(34308096*y)))))))))+(y*(454243904+(y*((-958503808)+(y*((-463466496)+((-31678464)*y)))))))))+(y*((-1506614912)+(y*(1451781632+(y*(480686080+(19243008*y)))))))))+(y*(2504870848+(y*((-1812251520)+(y*((-355733504)+((-6279168)*y)))))))))+(y*((-2045565568)+(y*(1718240512+(y*(165769216+(589824*y)))))))))+(y*(278621888+(y*((-1102385024)+(y*((-38465536)+(110592*y)))))))))+(y*(999199232+(y*(422564352+(684032*y)))))))+(y*((-962948672)+(y*((-74713984)+(897024*y)))))))+(y*(412453248+(y*((-873216)+(36864*y)))))))+(y*((-89839104)+(1098496*y)))))+(y*(9645952+(136448*y)))))+(y*((-699712)+(4992*y))))))))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def differential_algebra (a b c d e L2 L1 L0 Rhs y y1 y2 : R) :
 a^3*(L2*y2+L1*y1+L0*y-Rhs) = 
 (L2*(-c*b^2+2*d*b*a-e*a^2)-L1*b*a^2+(L0*y-Rhs)*a^3)+
 L2*a^2*(a*y2+c*y1^2+2*d*y1+e)+
 (L1*a^2-L2*c*(a*y1-b)-2*L2*d*a)*(a*y1+b) := by ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def differential_remainder (x y : R) :
 ode2 x*(-cubicYY x y*(cubicX x y)^2+2*cubicXY x y*cubicX x y*cubicY x y-
 cubicXX x y*(cubicY x y)^2)-ode1 x*cubicX x y*(cubicY x y)^2+
 (ode0 x*y-odeRhs x)*(cubicY x y)^3 = certificateQ x y*cubic x y := by
 unfold cubic cubicY cubicX cubicYY cubicXY cubicXX ode2 ode1 ode0 odeRhs certificateQ
 ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def differential_certificate (x y y1 y2 : R) :
    (cubicY x y)^3*(ode2 x*y2+ode1 x*y1+ode0 x*y-odeRhs x)  = 
    certificateQ x y*cubic x y+
    ode2 x*(cubicY x y)^2*(cubicY x y*y2+cubicYY x y*y1^2+2*cubicXY x y*y1+cubicXX x y)+
    (ode1 x*(cubicY x y)^2-ode2 x*cubicYY x y*(cubicY x y*y1-cubicX x y)-
      2*ode2 x*cubicXY x y*cubicY x y)*(cubicY x y*y1+cubicX x y) := by
 rw [← differential_remainder]
 exact differential_algebra _ _ _ _ _ _ _ _ _ _ _ _

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def ode_of_cubic (x y y1 y2 : R)
    (h0 : cubic x y = 0) (h1 : cubicY x y*y1+cubicX x y = 0)
    (h2 : cubicY x y*y2+cubicYY x y*y1^2+2*cubicXY x y*y1+cubicXX x y = 0)
    (ha : cubicY x y ≠ 0) : ode2 x*y2+ode1 x*y1+ode0 x*y = odeRhs x := by
  have h := differential_certificate x y y1 y2
  rw [h0,h1,h2,mul_zero,mul_zero,mul_zero,add_zero,add_zero] at h
  have hz := (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 ha)
  exact sub_eq_zero.mp hz

end
end U1Ascent201

namespace U1Ascent201
section
variable {R : Type*} [CommRing R]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutteINum (x u D : R) : R := (4+(u*((-8)+(4*u)))+(x*((-8)+(u*(20+((-12)*u)))+(x*(4+(u*((-20)+(u*(20+(u*((-4)+(4*D)+(u*(4+((-8)*D)+(4*D*u)))))))))+(x*((u*(8+(u*((-16)+(u*(8+((-4)*D)+(u*((-12)+(16*D)+((-12)*D*u)))))))))+(x*(((u^2)*(4+(u*((-4)+(u*(12+((-8)*D)+(12*D*u)))))))+(x*(u^4)*((-4)+((-4)*D*u))))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutteIDen (x u : R) : R := ((x*(u^3))+((u^2)*(1+((-1)*u))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutteINumD (x u D e : R) : R := ((-8)+(8*u)+(x*(20+((-24)*u)+(x*((-20)+(u*(40+(u*((-12)+(12*D)+(u*(16+((-32)*D)+(4*e)+(u*(((-8)*e)+(20*D)+(4*e*u)))))))))+(x*(8+(u*((-32)+(u*(24+((-12)*D)+(u*((-48)+((-4)*e)+(64*D)+(u*(((-60)*D)+(16*e)+((-12)*e*u)))))))))+(x*((u*(8+(u*((-12)+(u*(48+((-32)*D)+(u*(((-8)*e)+(60*D)+(12*e*u)))))))))+(x*(u^3)*((-16)+(u*(((-20)*D)+((-4)*e*u))))))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutteIDenD (x u : R) : R := ((u*(2+((-3)*u)))+(3*x*(u^2)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutteUNumD (x u : R) : R := (16+(u*((-48)+(u*(48+((-16)*u)))))+(x*((-36)+(u*(136+(u*((-204)+(u*(128+((-24)*(u^2))))))))+(x*(28+(u*((-80)+((u^2)*(80+((u^2)*((-48)+(28*u)))))))+(x*((-8)+(u*((-16)+(u*(276+(u*((-432)+((u^2)*(240+((-84)*u)))))))))+(x*((u*(16+(u*((-192)+(u*(336+((u^2)*((-240)+(84*u)))))))))+(x*(u^2)*(36+(u*((-80)+((u^2)*(72+((-28)*u))))))))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutteUDenD (x u : R) : R := ((u*(2+(u*((-9)+(u*(12+((-5)*u)))))))+(x*(u^2)*(3+(u*((-8)+(5*u))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def criticalQDerivativeCert (x u : R) : R := ((u*((-4)+(u*(16+(u*((-24)+(u*(16+((-4)*u)))))))))+(x*((u*(4+(u*((-24)+(u*(44+(u*((-32)+(u*(12+(u*((-8)+(4*u)))))))))))))+(x*((x*(((u^3)*(4+(u*((-8)+(u*((-12)+(u*(40+(u*((-40)+(16*u)))))))))))+(x*(u^5)*(4+(u*((-16)+(u*(20+((-8)*u)))))))))+((u^2)*(8+(u*((-28)+(u*(24+(u*(4+(u*((-16)+(u*(16+((-8)*u))))))))))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def criticalUNumReduced (t w : R) : R := ((t*((t*((-4)+(t*((t*((t*((t*((t*((t*((t*((t*((t*((t*(((-16)*(w^6))+((-4)*t*(w^7))))+((w^5)*((-12)+(12*(w^2))))))+((w^4)*(20+(44*(w^2))))))+((w^3)*(32+((w^2)*(12+((-12)*(w^2))))))))+((w^2)*(12+((w^2)*((-96)+((-44)*(w^2))))))))+((w^3)*((-108)+((w^2)*((-12)+(4*(w^2))))))))+((w^2)*((-28)+((w^2)*(72+(20*(w^2))))))))+(w*(4+((w^2)*(40+(36*(w^2))))))))+((w^2)*((-32)+((w^2)*(40+((-4)*(w^2))))))))+(w*((-24)+((w^2)*(60+((-24)*(w^2))))))))+((w^2)*(44+((-28)*(w^2))))))+(w*(8+((-20)*(w^2))))))+((w^2)*((-4)+((-4)*(w^2)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def criticalUDenReduced (t w : R) : R := (((-1)*(w^3))+(t*((t*((t*((3*(w^4))+(t*(w^5))))+((w^3)*(3+((-1)*(w^2))))))+((w^2)*(1+((-2)*(w^2)))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def criticalICrossReduced (t w D e : R) : R := (((-4)*(w^2))+(t*((8*w)+(t*((t*((t*((t*((t*(((-4)*D)+(t*((t*(4+(4*e)+(12*D)+(t*((t*((-4)+((-8)*D)+((-4)*e)+(t*((t*((t*((t*((t*((t*((t*(((w^7)*(((-32)*e)+((-8)*D)))+((-4)*e*t*(w^8))))+((w^6)*((-4)+((-112)*e)+((-56)*D)+(16*e*(w^2))))))+((w^5)*((-24)+((-224)*e)+((-168)*D)+((w^2)*((32*D)+(116*e)))))))+((w^4)*((-60)+((-280)*D)+((-280)*e)+((w^2)*(16+(204*D)+(364*e)+((-24)*e*(w^2))))))))+((w^3)*((-80)+((-280)*D)+((-224)*e)+((w^2)*(88+(552*D)+(644*e)+((w^2)*(((-156)*e)+((-48)*D)))))))))+((w^2)*((-60)+((-168)*D)+((-112)*e)+((w^2)*(196+(700*e)+(820*D)+((w^2)*((-24)+((-432)*e)+((-276)*D)+(16*e*(w^2))))))))))+(w*((-24)+((-56)*D)+((-32)*e)+((w^2)*(224+(476*e)+(720*D)+((w^2)*((-120)+((-664)*D)+((-660)*e)+((w^2)*((32*D)+(92*e)))))))))))+((w^2)*(136+(196*e)+(372*D)+((w^2)*((-224)+((-860)*D)+((-600)*e)+((w^2)*(16+(164*D)+(220*e)+((-4)*e*(w^2))))))))))+(w*(40+(44*e)+(104*D)+((w^2)*((-192)+((-640)*D)+((-324)*e)+((w^2)*(72+(280*e)+(344*D)+((w^2)*(((-20)*e)+((-8)*D)))))))))))+((w^2)*((-72)+((-268)*D)+((-96)*e)+((w^2)*(92+(200*e)+(376*D)+((w^2)*((-4)+((-40)*e)+((-36)*D)))))))))+(w*((-8)+((-56)*D)+((-12)*e)+((w^2)*(24+(76*e)+(224*D)+((w^2)*((-16)+((-64)*D)+((-40)*e)))))))))+((w^2)*((-20)+(12*e)+(68*D)+((w^2)*(8+((-56)*D)+((-20)*e)))))))+(w*((-8)+(8*D)+((w^2)*(32+((-24)*D)+((-4)*e)))))))+((w^2)*(4+((-16)*(w^2))+((-4)*D)))))+(w*((-8)+((-8)*(w^2))))))+((w^2)*(16+(4*(w^2)))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def critical_Q_derivative_certificate (x u : R) :
 tutteUNumD x u*tutteUDen x u-tutteUNum x u*tutteUDenD x u = 
 criticalFactor x u*criticalQDerivativeCert x u := by
 unfold tutteUNumD tutteUDen tutteUNum tutteUDenD criticalFactor criticalQDerivativeCert
 ring
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def critical_UNum_rescale (t w : R) :
 tutteUNum (t^2) (1+t*w) = t^4*criticalUNumReduced t w := by
 unfold tutteUNum criticalUNumReduced
 ring
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def critical_UDen_rescale (t w : R) :
 tutteUDen (t^2) (1+t*w) = t^3*criticalUDenReduced t w := by
 unfold tutteUDen criticalUDenReduced
 ring
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def critical_ICross_rescale (t w D e : R) :
 tutteINumD (t^2) (1+t*w) D e*tutteIDen (t^2) (1+t*w)-
 tutteINum (t^2) (1+t*w) D*tutteIDenD (t^2) (1+t*w) = 
 t^2*criticalICrossReduced t w D e := by
 unfold tutteINumD tutteIDen tutteINum tutteIDenD criticalICrossReduced
 ring
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def critical_UNumReduced_zero (w : R) : criticalUNumReduced 0 w  =  -4*w^2*(w^2+1) := by
 unfold criticalUNumReduced
 ring
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def critical_UDenReduced_zero (w : R) : criticalUDenReduced 0 w  =  -w^3 := by
 unfold criticalUDenReduced
 ring
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def critical_ICrossReduced_zero (w D e : R) : criticalICrossReduced 0 w D e  =  -4*w^2 := by
 unfold criticalICrossReduced
 ring
end
end U1Ascent201


/- Exact target definitions from statement @romechenko, PR #91210.
   This is a private ingredient experiment, not a proof of the recurrence. -/
namespace OMA.S_arxiv_2109_09928

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cPrefix {n : ℕ} (w : Fin n → Fin (n+1)) (i : Fin n) : ℕ :=
  ((Finset.range i.val).filter (fun j : ℕ =>
    if h : j + 1  <  i.val then w ⟨j,by omega⟩  <  w ⟨j+1,by omega⟩ else False)).card

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def prefix_eq_cPrefix {n : ℕ} (w : Fin n → Fin (n+1)) (i : Fin n) :
    prefixAscents w i  =  cPrefix w i := by
  have hs : {j : ℕ | ∃ h : j + 1  <  i.val,
      w ⟨j,by omega⟩  <  w ⟨j+1,by omega⟩}  = 
      ↑((Finset.range i.val).filter (fun j : ℕ =>
        if h : j + 1  <  i.val then w ⟨j,by omega⟩  <  w ⟨j+1,by omega⟩ else False)) := by
    ext j
    by_cases h : j + 1  <  i.val
    · have hj : j  <  i.val := by omega
      simp [h,hj]
    · simp [h]
  unfold prefixAscents cPrefix
  rw [hs,Set.ncard_coe_finset]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def CIsAsc {n : ℕ} (w : Fin n → Fin (n+1)) : Prop :=
  ∀ i : Fin n, if i.val = 0 then (w i).val = 0 else (w i).val ≤ 1+cPrefix w i

instance {n : ℕ} (w : Fin n → Fin (n+1)) : Decidable (CIsAsc w) :=
  inferInstanceAs (Decidable (∀ i : Fin n,
    if i.val = 0 then (w i).val = 0 else (w i).val ≤ 1+cPrefix w i))

instance {n : ℕ} (w : Fin n → Fin (n+1)) : Decidable (Avoids201 w) :=
  inferInstanceAs (Decidable (∀ i j k : Fin n,
    i < j → j < k → ¬(w j < w k ∧ w k < w i)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def isAsc_iff_CIsAsc {n : ℕ} (w : Fin n → Fin (n+1)) :
    IsAscentSequence w ↔ CIsAsc w := by
  simp only [IsAscentSequence,CIsAsc,prefix_eq_cPrefix]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cCount (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun w : Fin n → Fin (n+1) => CIsAsc w ∧ Avoids201 w)).card

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def count_eq_cCount (n : ℕ) : countAvoiders n  =  (cCount n : ℤ) := by
  have hs : {w : Fin n → Fin (n+1) | IsAscentSequence w ∧ Avoids201 w}  = 
      ↑(Finset.univ.filter (fun w : Fin n → Fin (n+1) => CIsAsc w ∧ Avoids201 w)) := by
    ext w
    simp [isAsc_iff_CIsAsc]
  unfold countAvoiders cCount
  rw [hs,Set.ncard_coe_finset]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cCount_zero : cCount 0 = 1 := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cCount_one : cCount 1 = 1 := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cCount_two : cCount 2 = 2 := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cCount_three : cCount 3 = 5 := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cCount_four : cCount 4 = 15 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def initial_counts : countAvoiders 0 = 1 ∧ countAvoiders 1 = 1 ∧ countAvoiders 2 = 2 ∧
    countAvoiders 3 = 5 ∧ countAvoiders 4 = 15 := by
  simp only [count_eq_cCount,cCount_zero,cCount_one,cCount_two,cCount_three,cCount_four]
  norm_num

end OMA.S_arxiv_2109_09928



namespace U1Ascent201
open Finset

variable {n : ℕ}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def Avoid (w : Fin n → ℕ) : Prop :=
  ∀ i j k : Fin n, i  <  j → j  <  k → ¬(w j  <  w k ∧ w k  <  w i)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def Active (w : Fin n → ℕ) (z : ℕ) : Prop :=
  ∀ i j : Fin n, i  <  j → ¬(w j  <  z ∧ z  <  w i)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def avoid_snoc_iff (w : Fin n → ℕ) (z : ℕ) :
    Avoid (Fin.snoc w z) ↔ Avoid w ∧ Active w z := by
  constructor
  · intro h
    constructor
    · intro i j k hij hjk
      simpa only [Fin.snoc_castSucc] using h i.castSucc j.castSucc k.castSucc hij hjk
    · intro i j hij
      simpa only [Fin.snoc_castSucc,Fin.snoc_last] using
        h i.castSucc j.castSucc (Fin.last n) hij j.castSucc_lt_last
  · rintro ⟨h,ha⟩ i j k hij hjk
    cases k using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => simp only [Fin.lt_def,Fin.val_last,Fin.val_castSucc] at *; omega
      | cast j =>
        cases i using Fin.lastCases with
        | last => simp only [Fin.lt_def,Fin.val_last,Fin.val_castSucc] at *; omega
        | cast i => simpa only [Fin.snoc_castSucc,Fin.snoc_last] using ha i j hij
    | cast k =>
      cases j using Fin.lastCases with
      | last => simp only [Fin.lt_def,Fin.val_last,Fin.val_castSucc] at *; omega
      | cast j =>
        cases i using Fin.lastCases with
        | last => simp only [Fin.lt_def,Fin.val_last,Fin.val_castSucc] at *; omega
        | cast i => simpa only [Fin.snoc_castSucc] using h i j k hij hjk

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def active_snoc_iff (w : Fin n → ℕ) (z t : ℕ) :
    Active (Fin.snoc w z) t ↔ Active w t ∧ ∀ i : Fin n, ¬(z  <  t ∧ t  <  w i) := by
  constructor
  · intro h
    constructor
    · intro i j hij
      simpa only [Fin.snoc_castSucc] using h i.castSucc j.castSucc hij
    · intro i
      simpa only [Fin.snoc_castSucc,Fin.snoc_last] using
        h i.castSucc (Fin.last n) i.castSucc_lt_last
  · rintro ⟨h,ha⟩ i j hij
    cases j using Fin.lastCases with
    | last =>
      cases i using Fin.lastCases with
      | last => simp only [Fin.lt_def,Fin.val_last,Fin.val_castSucc] at *; omega
      | cast i => simpa only [Fin.snoc_castSucc,Fin.snoc_last] using ha i
    | cast j =>
      cases i using Fin.lastCases with
      | last => simp only [Fin.lt_def,Fin.val_last,Fin.val_castSucc] at *; omega
      | cast i => simpa only [Fin.snoc_castSucc] using h i j hij

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def maxVal (w : Fin n → ℕ) : ℕ := univ.sup w

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def le_maxVal (w : Fin n → ℕ) (i : Fin n) : w i  ≤  maxVal w := le_sup (mem_univ i)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def active_ge_max (w : Fin n → ℕ) (t : ℕ) (ht : maxVal w  ≤  t) : Active w t := by
  intro i j hij h
  have := le_maxVal w i
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def active_snoc_max (w : Fin n → ℕ) (z t : ℕ) :
    Active (Fin.snoc w z) t ↔ Active w t ∧ ¬(z  <  t ∧ t  <  maxVal w) := by
  rw [active_snoc_iff]
  constructor
  · rintro ⟨ha,h⟩
    refine ⟨ha,?_⟩
    intro hz
    obtain ⟨i,hi,ht⟩ := Finset.lt_sup_iff.mp hz.2
    exact h i ⟨hz.1,ht⟩
  · rintro ⟨ha,h⟩
    refine ⟨ha,?_⟩
    intro i hz
    exact h ⟨hz.1,hz.2.trans_le (le_maxVal w i)⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def maxVal_snoc (w : Fin n → ℕ) (z : ℕ) :
    maxVal (Fin.snoc w z)  =  max (maxVal w) z := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    cases i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using le_max_right (maxVal w) z
    | cast i => simpa only [Fin.snoc_castSucc] using (le_maxVal w i).trans (le_max_left _ z)
  · apply max_le
    · apply Finset.sup_le
      intro i hi
      simpa only [Fin.snoc_castSucc] using le_maxVal (Fin.snoc w z) i.castSucc
    · simpa only [Fin.snoc_last] using le_maxVal (Fin.snoc w z) (Fin.last n)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def no_active_between_last_max (w : Fin (n+1) → ℕ) (t : ℕ)
    (ht : Active w t) (hlt : t  <  maxVal w) : t  ≤  w (Fin.last n) := by
  by_contra h
  have hl : w (Fin.last n)  <  t := by omega
  obtain ⟨i,hi,hv⟩ := Finset.lt_sup_iff.mp hlt
  have hil : i  <  Fin.last n := by
    have hle := Fin.le_last i
    by_contra hn
    have heq : i  =  Fin.last n := le_antisymm hle (by omega)
    subst i
    omega
  exact ht i (Fin.last n) hil ⟨hl,hv⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
noncomputable def allowed (w : Fin n → ℕ) : Finset ℕ := by
  classical
  exact (range (maxVal w+1)).filter (Active w)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def mem_allowed (w : Fin n → ℕ) (t : ℕ) :
    t  ∈  allowed w ↔ t  ≤  maxVal w ∧ Active w t := by
  classical
  simp only [allowed,mem_filter,mem_range,Nat.lt_succ_iff]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def allowed_snoc_below (w : Fin n → ℕ) (z : ℕ) (hz : z  <  maxVal w) :
    allowed (Fin.snoc w z)   =   insert (maxVal w) ((allowed w).filter (fun t => t  ≤  z)) := by
  classical
  ext t
  rw [mem_allowed,maxVal_snoc,max_eq_left hz.le,active_snoc_max]
  simp only [mem_insert,mem_filter,mem_allowed]
  constructor
  · rintro ⟨ht,ha,hnew⟩
    by_cases heq : t  =  maxVal w
    · exact Or.inl heq
    · right
      refine ⟨⟨ht,ha⟩,?_⟩
      by_contra hn
      exact hnew ⟨by omega,by omega⟩
  · rintro (rfl | ⟨⟨ht,ha⟩,htz⟩)
    · exact ⟨le_rfl,active_ge_max w _ le_rfl,by omega⟩
    · exact ⟨ht,ha,by omega⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def card_allowed_snoc_below (w : Fin n → ℕ) (z : ℕ) (hz : z  <  maxVal w) :
    (allowed (Fin.snoc w z)).card   =   ((allowed w).filter (fun t => t  ≤  z)).card+1 := by
  classical
  rw [allowed_snoc_below w z hz,Finset.card_insert_of_notMem]
  simp only [mem_filter,mem_allowed]
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def allowed_snoc_above (w : Fin n → ℕ) (z : ℕ) (hz : maxVal w  ≤  z) :
    allowed (Fin.snoc w z)   =   allowed w ∪ Icc (maxVal w+1) z := by
  classical
  ext t
  rw [mem_allowed,maxVal_snoc,max_eq_right hz,active_snoc_max]
  simp only [mem_union,mem_allowed,mem_Icc]
  constructor
  · rintro ⟨ht,ha,hnew⟩
    by_cases h : t  ≤  maxVal w
    · exact Or.inl ⟨h,ha⟩
    · exact Or.inr ⟨by omega,ht⟩
  · rintro (⟨ht,ha⟩ | ⟨hlo,hhi⟩)
    · exact ⟨ht.trans hz,ha,by omega⟩
    · exact ⟨hhi,active_ge_max w _ (by omega),by omega⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def card_allowed_snoc_above (w : Fin n → ℕ) (z : ℕ) (hz : maxVal w  ≤  z) :
    (allowed (Fin.snoc w z)).card   =   (allowed w).card+(z-maxVal w) := by
  classical
  rw [allowed_snoc_above w z hz,card_union_of_disjoint]
  · rw [Nat.card_Icc]
    omega
  · apply disjoint_left.mpr
    intro t ht hI
    have h := (mem_allowed w t).mp ht
    simp only [mem_Icc] at hI
    omega


set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def active_last_of_avoid (w : Fin (n+1) → ℕ) (h : Avoid w) :
    Active w (w (Fin.last n)) := by
  intro i j hij
  by_cases hj : j  =  Fin.last n
  · subst j
    intro hh
    exact (lt_irrefl _) hh.1
  · exact h i j (Fin.last n) hij (Fin.lt_last_iff_ne_last.mpr hj)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def max_mem_allowed (w : Fin n → ℕ) : maxVal w  ∈  allowed w :=
  (mem_allowed _ _).mpr ⟨le_rfl,active_ge_max w _ le_rfl⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def last_mem_allowed (w : Fin (n+1) → ℕ) (h : Avoid w) : w (Fin.last n)  ∈  allowed w :=
  (mem_allowed _ _).mpr ⟨le_maxVal _ _,active_last_of_avoid w h⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def old_ascent_iff_max (w : Fin (n+1) → ℕ) (z : ℕ)
    (ha : Active w z) (hz : z  ≤  maxVal w) :
    w (Fin.last n)  <  z ↔ z  =  maxVal w ∧ w (Fin.last n)  <  maxVal w := by
  constructor
  · intro hl
    have heq : z  =  maxVal w := by
      by_contra h
      have := no_active_between_last_max w z ha (by omega)
      omega
    exact ⟨heq,by omega⟩
  · rintro ⟨rfl,hl⟩
    exact hl



set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def asc (w : Fin (n+1) → ℕ) : ℕ :=
  ∑ i : Fin n, if w i.castSucc   <   w i.succ then 1 else 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def asc_snoc (w : Fin (n+1) → ℕ) (z : ℕ) :
    asc (Fin.snoc w z)   =   asc w + if w (Fin.last n)  <  z then 1 else 0 := by
  unfold asc
  rw [Fin.sum_univ_castSucc]
  simp only [← Fin.castSucc_succ,Fin.snoc_castSucc,Fin.succ_last,Fin.snoc_last]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def maxVal_le_asc_snoc (w : Fin (n+1) → ℕ) (z : ℕ)
    (h : maxVal w  ≤  asc w) (hz : z  ≤  asc w+1) :
    maxVal (Fin.snoc w z)  ≤  asc (Fin.snoc w z) := by
  rw [maxVal_snoc,asc_snoc]
  by_cases hl : w (Fin.last n)  <  z
  · simp only [if_pos hl]
    omega
  · simp only [if_neg hl]
    have hzold : z  ≤  maxVal w := (Nat.le_of_not_gt hl).trans (le_maxVal w _)
    omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def old_max_state (w : Fin (n+1) → ℕ) :
    (allowed (Fin.snoc w (maxVal w))).card  =  (allowed w).card ∧
    maxVal (Fin.snoc w (maxVal w))  =  maxVal w ∧
    asc (Fin.snoc w (maxVal w))  =  asc w+(if w (Fin.last n)  =  maxVal w then 0 else 1) := by
  refine ⟨?_,?_,?_⟩
  · simpa using card_allowed_snoc_above w (maxVal w) le_rfl
  · simp [maxVal_snoc]
  · rw [asc_snoc]
    split_ifs <;> have := le_maxVal w (Fin.last n) <;> omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def old_below_state (w : Fin (n+1) → ℕ) (z : ℕ)
    (ha : Active w z) (hz : z  <  maxVal w) :
    (allowed (Fin.snoc w z)).card  =  ((allowed w).filter (fun t => t  ≤  z)).card+1 ∧
    maxVal (Fin.snoc w z)  =  maxVal w ∧ asc (Fin.snoc w z)  =  asc w := by
  refine ⟨card_allowed_snoc_below w z hz,?_,?_⟩
  · rw [maxVal_snoc,max_eq_left hz.le]
  · rw [asc_snoc,if_neg]
    · omega
    · have := no_active_between_last_max w z ha hz
      omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def new_max_state (w : Fin (n+1) → ℕ) (s : ℕ) (hs : 0  <  s) :
    (allowed (Fin.snoc w (maxVal w+s))).card  =  (allowed w).card+s ∧
    maxVal (Fin.snoc w (maxVal w+s))  =  maxVal w+s ∧
    asc (Fin.snoc w (maxVal w+s))  =  asc w+1 := by
  refine ⟨?_,?_,?_⟩
  · simpa using card_allowed_snoc_above w (maxVal w+s) (by omega)
  · rw [maxVal_snoc,max_eq_right (by omega)]
  · rw [asc_snoc,if_pos]
    have := le_maxVal w (Fin.last n)
    omega



set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
noncomputable def extensions (w : Fin (n+1) → ℕ) : Finset ℕ := by
  classical
  exact (range (asc w+2)).filter (Active w)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def extensions_eq (w : Fin (n+1) → ℕ) (hw : maxVal w  ≤  asc w) :
    extensions w  =  allowed (Fin.snoc w (asc w+1)) := by
  classical
  ext z
  simp only [extensions,mem_filter,mem_range,mem_allowed,maxVal_snoc,
    max_eq_right (by omega : maxVal w  ≤  asc w+1),active_snoc_max]
  constructor
  · rintro ⟨hz,ha⟩
    exact ⟨by omega,ha,by omega⟩
  · rintro ⟨hz,ha,hnew⟩
    exact ⟨by omega,ha⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def card_extensions (w : Fin (n+1) → ℕ) (hw : maxVal w  ≤  asc w) :
    (extensions w).card  =  (allowed w).card+(asc w-maxVal w)+1 := by
  rw [extensions_eq w hw,card_allowed_snoc_above w (asc w+1) (by omega)]
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def card_prefix_rank (s : Finset ℕ) (i : Fin s.card) :
    (s.filter (fun z => z   ≤   s.orderEmbOfFin rfl i)).card  =  i.val+1 := by
  classical
  let e := s.orderEmbOfFin rfl
  have hm : Finset.univ.map e.toEmbedding  =  s := s.map_orderEmbOfFin_univ rfl
  have hf : Finset.univ.filter (fun j : Fin s.card => e j  ≤  e i)  =  Iic i := by
    ext j
    simp
  change (s.filter (fun z => z  ≤  e i)).card  =  i.val+1
  have heq : s.filter (fun z => z  ≤  e i)   =  
      (Finset.univ.filter (fun j : Fin s.card => e j  ≤  e i)).map e.toEmbedding := by
    have hh := congrArg (fun t : Finset ℕ => t.filter (fun z => z  ≤  e i)) hm
    rw [Finset.filter_map] at hh
    exact hh.symm
  rw [heq,Finset.card_map,hf]
  exact Fin.card_Iic i



section Weights
variable {R : Type*} [CommRing R]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
noncomputable def wordWeight (u v : R) (w : Fin (n+1) → ℕ) : R :=
  u^((allowed w).card-1)*v^(asc w-maxVal w)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
noncomputable def topWeight (u v : R) (w : Fin (n+1) → ℕ) : R :=
  if w (Fin.last n)  =  maxVal w then wordWeight u v w else 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
noncomputable def lowWeight (u v : R) (w : Fin (n+1) → ℕ) : R :=
  if w (Fin.last n)  =  maxVal w then 0 else wordWeight u v w

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def top_add_low (u v : R) (w : Fin (n+1) → ℕ) :
    topWeight u v w+lowWeight u v w  =  wordWeight u v w := by
  unfold topWeight lowWeight
  split_ifs <;> simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def weight_old_max (u v : R) (w : Fin (n+1) → ℕ) (hw : maxVal w  ≤  asc w) :
    wordWeight u v (Fin.snoc w (maxVal w))  =  
      wordWeight u v w*(if w (Fin.last n)  =  maxVal w then 1 else v) := by
  obtain ⟨hc,hm,ha⟩ := old_max_state w
  unfold wordWeight
  rw [hc,hm,ha]
  split_ifs
  · simp
  · have hd : asc w+1-maxVal w  =  (asc w-maxVal w)+1 := by omega
    rw [hd,pow_succ]
    ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def weight_old_below (u v : R) (w : Fin (n+1) → ℕ) (z : ℕ)
    (ha : Active w z) (hz : z  <  maxVal w) :
    wordWeight u v (Fin.snoc w z)  =  
      u^((allowed w).filter (fun t => t  ≤  z)).card*v^(asc w-maxVal w) := by
  obtain ⟨hc,hm,has⟩ := old_below_state w z ha hz
  unfold wordWeight
  rw [hc,hm,has]
  simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def weight_new_max (u v : R) (w : Fin (n+1) → ℕ) (s : ℕ)
    (hw : maxVal w  ≤  asc w) (hs : 0  <  s) :
    wordWeight u v (Fin.snoc w (maxVal w+s))  =  
      u^((allowed w).card-1+s)*v^((asc w-maxVal w)+1-s) := by
  obtain ⟨hc,hm,ha⟩ := new_max_state w s hs
  have hr : 0  <  (allowed w).card := Finset.card_pos.mpr ⟨maxVal w,max_mem_allowed w⟩
  have he : (allowed w).card+s-1  =  (allowed w).card-1+s := by omega
  have hd : asc w+1-(maxVal w+s)  =  (asc w-maxVal w)+1-s := by omega
  unfold wordWeight
  rw [hc,hm,ha,he,hd]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def top_old_max (u v : R) (w : Fin (n+1) → ℕ) (hw : maxVal w  ≤  asc w) :
    topWeight u v (Fin.snoc w (maxVal w))  =  topWeight u v w+v*lowWeight u v w := by
  simp only [topWeight,Fin.snoc_last,maxVal_snoc,max_self,if_true]
  rw [weight_old_max u v w hw]
  unfold lowWeight
  split_ifs <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def low_old_max (u v : R) (w : Fin (n+1) → ℕ) :
    lowWeight u v (Fin.snoc w (maxVal w))  =  0 := by
  simp [lowWeight,Fin.snoc_last,maxVal_snoc]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def top_old_below (u v : R) (w : Fin (n+1) → ℕ) (z : ℕ) (hz : z  <  maxVal w) :
    topWeight u v (Fin.snoc w z)  =  0 := by
  simp [topWeight,Fin.snoc_last,maxVal_snoc,max_eq_left hz.le,ne_of_lt hz]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def low_old_below (u v : R) (w : Fin (n+1) → ℕ) (z : ℕ)
    (ha : Active w z) (hz : z  <  maxVal w) :
    lowWeight u v (Fin.snoc w z)  =  
      u^((allowed w).filter (fun t => t  ≤  z)).card*v^(asc w-maxVal w) := by
  simp only [lowWeight,Fin.snoc_last,maxVal_snoc,max_eq_left hz.le,
    if_neg (ne_of_lt hz)]
  exact weight_old_below u v w z ha hz

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def top_new_max (u v : R) (w : Fin (n+1) → ℕ) (s : ℕ)
    (hw : maxVal w  ≤  asc w) (hs : 0  <  s) :
    topWeight u v (Fin.snoc w (maxVal w+s))  =  
      u^((allowed w).card-1+s)*v^((asc w-maxVal w)+1-s) := by
  have hm : max (maxVal w) (maxVal w+s)  =  maxVal w+s := max_eq_right (by omega)
  simp only [topWeight,Fin.snoc_last,maxVal_snoc,hm,if_true]
  exact weight_new_max u v w s hw hs

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def low_new_max (u v : R) (w : Fin (n+1) → ℕ) (s : ℕ) :
    lowWeight u v (Fin.snoc w (maxVal w+s))  =  0 := by
  have hm : max (maxVal w) (maxVal w+s)  =  maxVal w+s := max_eq_right (by omega)
  simp only [lowWeight,Fin.snoc_last,maxVal_snoc,hm,if_true]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def finite_low_sum (u v : R) (k d : ℕ) :
    (1-u)*(∑ j   ∈   range k, u^(j+1)*v^d)  =  u*(1-u^k)*v^d := by
  have h := (Commute.one_right u).mul_neg_geom_sum₂ k
  simp only [one_pow,mul_one] at h
  have hs : (∑ j   ∈   range k, u^(j+1)*v^d)  =  u*v^d*(∑ j   ∈   range k, u^j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [pow_succ]
    ring
  rw [hs]
  calc
    (1-u)*(u*v^d*(∑ j   ∈   range k, u^j))  =  u*((1-u)*(∑ j   ∈   range k, u^j))*v^d := by ring
    _  =  u*(1-u^k)*v^d := by rw [h]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def finite_new_sum (u v : R) (r d : ℕ) :
    (v-u)*(∑ j   ∈   range (d+1), u^(r+j)*v^(d-j))  =  
      u^r*(v^(d+1)-u^(d+1)) := by
  have h := (Commute.all u v).mul_neg_geom_sum₂ (d+1)
  simp only [Nat.add_sub_cancel] at h
  have hs : (∑ j   ∈   range (d+1), u^(r+j)*v^(d-j))  =  
      u^r*(∑ j   ∈   range (d+1),u^j*v^(d-j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [pow_add]
    ring
  rw [hs]
  calc
    (v-u)*(u^r*(∑ j   ∈   range (d+1), u^j*v^(d-j)))  =  
      u^r*((v-u)*(∑ j   ∈   range (d+1),u^j*v^(d-j))) := by ring
    _  =  u^r*(v^(d+1)-u^(d+1)) := by rw [h]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def zero_word_weights (u v : R) :
    wordWeight u v (fun _ : Fin (n+1) => 0)  =  1 ∧
    topWeight u v (fun _ : Fin (n+1) => 0)  =  1 ∧
    lowWeight u v (fun _ : Fin (n+1) => 0)  =  0 := by
  have hm : maxVal (fun _ : Fin (n+1) => 0)  =  0 := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i hi
      exact le_rfl
    · exact Nat.zero_le _
  have ha : ∀ t : ℕ, Active (fun _ : Fin (n+1) => 0) t := by
    intro t i j hij h
    exact Nat.not_lt_zero _ h.2
  have hal : allowed (fun _ : Fin (n+1) => 0)  =  {0} := by
    ext t
    rw [mem_allowed,hm]
    simp [ha]
  have has : asc (fun _ : Fin (n+1) => 0)  =  0 := by simp [asc]
  simp [wordWeight,topWeight,lowWeight,hm,hal,has]



set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def sum_prefix_rank (s : Finset ℕ) (f : ℕ → R) :
    (∑ z   ∈   s, f ((s.filter (fun t => t  ≤  z)).card))  =  
      ∑ j : Fin s.card, f (j.val+1) := by
  classical
  let e := s.orderEmbOfFin rfl
  have hm : Finset.univ.map e.toEmbedding  =  s := s.map_orderEmbOfFin_univ rfl
  have hh := congrArg (fun S : Finset ℕ => ∑ z   ∈   S, f ((s.filter (fun t => t  ≤  z)).card)) hm
  rw [Finset.sum_map] at hh
  calc
    (∑ z   ∈   s, f ((s.filter (fun t => t  ≤  z)).card))  =  
        ∑ j : Fin s.card, f ((s.filter (fun t => t  ≤  e j)).card) := hh.symm
    _  =  ∑ j : Fin s.card, f (j.val+1) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hc : (s.filter (fun t => t  ≤  e j)).card  =  j.val+1 := card_prefix_rank s j
      rw [hc]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def filter_prefix_erase (s : Finset ℕ) (M z : ℕ) (hz : z  <  M) :
    (s.erase M).filter (fun t => t  ≤  z)  =  s.filter (fun t => t  ≤  z) := by
  classical
  ext t
  simp only [Finset.mem_filter,Finset.mem_erase]
  constructor
  · rintro ⟨⟨hne,ht⟩,htz⟩
    exact ⟨ht,htz⟩
  · rintro ⟨ht,htz⟩
    exact ⟨⟨by omega,ht⟩,htz⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def sum_erase_prefix (s : Finset ℕ) (M : ℕ) (hM : M  ∈  s)
    (hb : ∀ z  ∈  s, z  ≤  M) (f : ℕ → R) :
    (∑ z   ∈   s.erase M, f ((s.filter (fun t => t  ≤  z)).card))  =  
      ∑ j   ∈   range (s.card-1), f (j+1) := by
  classical
  calc
    (∑ z   ∈   s.erase M, f ((s.filter (fun t => t  ≤  z)).card))  =  
        ∑ z   ∈   s.erase M, f (((s.erase M).filter (fun t => t  ≤  z)).card) := by
      apply Finset.sum_congr rfl
      intro z hz
      have hze := Finset.mem_erase.mp hz
      have hzb := hb z hze.2
      have hlt : z  <  M := by omega
      exact congrArg f (congrArg Finset.card (filter_prefix_erase s M z hlt).symm)
    _  =  ∑ j : Fin (s.erase M).card, f (j.val+1) := sum_prefix_rank (s.erase M) f
    _  =  ∑ j   ∈   range (s.card-1), f (j+1) := by
      rw [Finset.card_erase_of_mem hM]
      exact Fin.sum_univ_eq_sum_range (fun j : ℕ => f (j+1)) (s.card-1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def sum_Icc_shift (M d : ℕ) (f : ℕ → R) :
    (∑ z   ∈   Icc (M+1) (M+d+1), f z)  =  ∑ j   ∈   range (d+1), f (M+j+1) := by
  classical
  apply Finset.sum_bij (fun z hz => z-M-1)
  · intro z hz
    have hh := Finset.mem_Icc.mp hz
    simp only [Finset.mem_range]
    omega
  · intro a ha b hb he
    have hha := Finset.mem_Icc.mp ha
    have hhb := Finset.mem_Icc.mp hb
    omega
  · intro j hj
    refine ⟨M+j+1,?_,?_⟩
    · simp only [Finset.mem_Icc,Finset.mem_range] at *
      omega
    · simp only [Finset.mem_range] at hj
      omega
  · intro z hz
    have hh := Finset.mem_Icc.mp hz
    congr 1
    omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def sum_extensions (w : Fin (n+1) → ℕ) (hw : maxVal w  ≤  asc w) (f : ℕ → R) :
    (∑ z   ∈   extensions w, f z)  =  f (maxVal w)+
      (∑ z   ∈   (allowed w).erase (maxVal w), f z)+
      (∑ z   ∈   Icc (maxVal w+1) (asc w+1), f z) := by
  classical
  have hs : extensions w  =  allowed w ∪ Icc (maxVal w+1) (asc w+1) := by
    rw [extensions_eq w hw,allowed_snoc_above w (asc w+1) (by omega)]
  have hd : Disjoint (allowed w) (Icc (maxVal w+1) (asc w+1)) := by
    apply Finset.disjoint_left.mpr
    intro z hz hi
    have hb := (mem_allowed w z).mp hz
    simp only [Finset.mem_Icc] at hi
    omega
  have hOld : (∑ z   ∈   allowed w, f z)  =  f (maxVal w)+
      ∑ z   ∈   (allowed w).erase (maxVal w), f z := by
    calc
      (∑ z   ∈   allowed w, f z)  =  ∑ z   ∈   insert (maxVal w) ((allowed w).erase (maxVal w)), f z := by
        rw [Finset.insert_erase (max_mem_allowed w)]
      _  =  f (maxVal w)+(∑ z   ∈   (allowed w).erase (maxVal w), f z) :=
        by rw [Finset.sum_insert (by simp)]
  rw [hs,Finset.sum_union hd,hOld]



set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def sum_low_erase (u v : R) (w : Fin (n+1) → ℕ) :
    (∑ z   ∈   (allowed w).erase (maxVal w),lowWeight u v (Fin.snoc w z))  =  
      ∑ j   ∈   range ((allowed w).card-1),u^(j+1)*v^(asc w-maxVal w) := by
  classical
  calc
    (∑ z   ∈   (allowed w).erase (maxVal w),lowWeight u v (Fin.snoc w z))  =  
        ∑ z   ∈   (allowed w).erase (maxVal w),
          u^((allowed w).filter (fun t => t  ≤  z)).card*v^(asc w-maxVal w) := by
      apply Finset.sum_congr rfl
      intro z hz
      have hze := Finset.mem_erase.mp hz
      have hb := (mem_allowed w z).mp hze.2
      exact low_old_below u v w z hb.2 (by omega)
    _  =  ∑ j   ∈   range ((allowed w).card-1),u^(j+1)*v^(asc w-maxVal w) := by
      exact sum_erase_prefix (allowed w) (maxVal w) (max_mem_allowed w)
        (fun z hz => ((mem_allowed w z).mp hz).1)
        (fun k : ℕ => u^k*v^(asc w-maxVal w))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def sum_top_erase (u v : R) (w : Fin (n+1) → ℕ) :
    (∑ z   ∈   (allowed w).erase (maxVal w),topWeight u v (Fin.snoc w z))  =  0 := by
  classical
  apply Finset.sum_eq_zero
  intro z hz
  have hze := Finset.mem_erase.mp hz
  have hb := (mem_allowed w z).mp hze.2
  exact top_old_below u v w z (by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def low_ge_max (u v : R) (w : Fin (n+1) → ℕ) (z : ℕ) (hz : maxVal w  ≤  z) :
    lowWeight u v (Fin.snoc w z)  =  0 := by
  simp only [lowWeight,Fin.snoc_last,maxVal_snoc,max_eq_right hz,if_true]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def sum_low_new (u v : R) (w : Fin (n+1) → ℕ) :
    (∑ z   ∈   Icc (maxVal w+1) (asc w+1),lowWeight u v (Fin.snoc w z))  =  0 := by
  classical
  apply Finset.sum_eq_zero
  intro z hz
  have hh := Finset.mem_Icc.mp hz
  exact low_ge_max u v w z (by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def sum_top_new (u v : R) (w : Fin (n+1) → ℕ) (hw : maxVal w  ≤  asc w) :
    (∑ z   ∈   Icc (maxVal w+1) (asc w+1),topWeight u v (Fin.snoc w z))  =  
      ∑ j   ∈   range ((asc w-maxVal w)+1),u^((allowed w).card+j)*v^((asc w-maxVal w)-j) := by
  classical
  have he : asc w+1  =  maxVal w+(asc w-maxVal w)+1 := by omega
  rw [he,sum_Icc_shift]
  apply Finset.sum_congr rfl
  intro j hj
  have hz : maxVal w+j+1  =  maxVal w+(j+1) := by omega
  rw [hz,top_new_max u v w (j+1) hw (by omega)]
  have hr : 0  <  (allowed w).card := Finset.card_pos.mpr ⟨maxVal w,max_mem_allowed w⟩
  have hp : (allowed w).card-1+(j+1)  =  (allowed w).card+j := by omega
  have hd : (asc w-maxVal w)+1-(j+1)  =  (asc w-maxVal w)-j := by omega
  rw [hp,hd]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cleared_low_extensions (u v : R) (w : Fin (n+1) → ℕ) (hw : maxVal w  ≤  asc w) :
    (1-u)*(∑ z   ∈   extensions w,lowWeight u v (Fin.snoc w z))  =  
      u*(wordWeight 1 v w-wordWeight u v w) := by
  rw [sum_extensions w hw,low_old_max,sum_low_erase,sum_low_new,zero_add,add_zero,
    finite_low_sum]
  simp only [wordWeight,one_pow,one_mul]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cleared_top_extensions (u v : R) (w : Fin (n+1) → ℕ) (hw : maxVal w  ≤  asc w) :
    (v-u)*(∑ z   ∈   extensions w,topWeight u v (Fin.snoc w z))  =  
      (v-u)*(topWeight u v w+v*lowWeight u v w)+
        u*(v*wordWeight u v w-u*wordWeight u u w) := by
  rw [sum_extensions w hw,top_old_max u v w hw,sum_top_erase,add_zero,sum_top_new u v w hw,
    mul_add,finite_new_sum]
  have hr : 0  <  (allowed w).card := Finset.card_pos.mpr ⟨maxVal w,max_mem_allowed w⟩
  have hp : u^(allowed w).card  =  u^((allowed w).card-1)*u := by
    calc
      u^(allowed w).card  =  u^((allowed w).card-1+1) := by congr 1; omega
      _  =  u^((allowed w).card-1)*u := pow_succ _ _
  unfold wordWeight
  rw [hp,pow_succ,pow_succ]
  ring

end Weights

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def pNatAsc {n : ℕ} (w : Fin n → ℕ) (i : Fin n) : ℕ :=
  ((range i.val).filter (fun j : ℕ =>
    if h : j+1   <   i.val then w ⟨j,by omega⟩  <  w ⟨j+1,by omega⟩ else False)).card

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def pNatAsc_snoc_cast {n : ℕ} (w : Fin n → ℕ) (z : ℕ) (i : Fin n) :
    pNatAsc (Fin.snoc w z) i.castSucc  =  pNatAsc w i := by
  unfold pNatAsc
  simp only [Fin.val_castSucc]
  congr 1
  apply Finset.filter_congr
  intro j hj
  by_cases h : j+1   <   i.val
  · have hjn : j  <  n := by omega
    have hj1n : j+1  <  n := by omega
    simp [h,Fin.snoc,hjn,hj1n]
  · simp [h]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def pNatAsc_snoc_last (w : Fin (n+1) → ℕ) (z : ℕ) :
    pNatAsc (Fin.snoc w z) (Fin.last (n+1))  =  asc w := by
  unfold pNatAsc asc
  simp only [Fin.val_last]
  rw [Finset.card_eq_sum_ones,Finset.sum_filter,Finset.sum_range_succ]
  simp only [lt_self_iff_false,dite_false,if_false,add_zero]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  have hip : i.val+1  <  n+1 := by omega
  have hi0 : i.val  <  n+1 := by omega
  simp [hip,Fin.snoc,hi0] <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def NatValid {n : ℕ} (w : Fin n → ℕ) : Prop :=
  ∀ i : Fin n, if i.val  =  0 then w i  =  0 else w i  ≤  1+pNatAsc w i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def valid_snoc_iff (w : Fin (n+1) → ℕ) (z : ℕ) :
    NatValid (Fin.snoc w z) ↔ NatValid w ∧ z  ≤  asc w+1 := by
  constructor
  · intro h
    constructor
    · intro i
      simpa only [Fin.val_castSucc,Fin.snoc_castSucc,pNatAsc_snoc_cast] using h i.castSucc
    · have hl := h (Fin.last (n+1))
      simpa [pNatAsc_snoc_last,Nat.add_comm] using hl
  · rintro ⟨h,hz⟩ i
    cases i using Fin.lastCases with
    | last => simpa [pNatAsc_snoc_last,Nat.add_comm] using hz
    | cast i =>
      simpa only [Fin.val_castSucc,Fin.snoc_castSucc,pNatAsc_snoc_cast] using h i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def valid_singleton (w : Fin 1 → ℕ) : NatValid w ↔ w 0  =  0 := by
  constructor
  · intro h
    simpa using h 0
  · intro h i
    have hi : i  =  0 := by
      apply Fin.ext
      omega
    subst i
    simpa using h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def maxVal_le_asc_of_valid : ∀ {n : ℕ} (w : Fin (n+1) → ℕ),
    NatValid w → maxVal w  ≤  asc w := by
  intro n
  induction n with
  | zero =>
    intro w hw
    have hz := (valid_singleton w).mp hw
    have he : w  =  fun _ => 0 := by
      ext i
      have hi : i  =  0 := by
        apply Fin.ext
        omega
      subst i
      exact hz
    simp [he,maxVal,asc]
  | succ n ih =>
    intro w hw
    have hh : NatValid (Fin.init w) ∧
        w (Fin.last (n+1))  ≤  asc (Fin.init w)+1 := by
      apply (valid_snoc_iff (Fin.init w) (w (Fin.last (n+1)))).mp
      simpa only [Fin.snoc_init_self] using hw
    have hr := maxVal_le_asc_snoc (Fin.init w) (w (Fin.last (n+1))) (ih _ hh.1) hh.2
    simpa only [Fin.snoc_init_self] using hr




set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def mem_extensions (w : Fin (n+1) → ℕ) (z : ℕ) :
    z  ∈  extensions w ↔ z  ≤  asc w+1 ∧ Active w z := by
  classical
  simp only [extensions,mem_filter,mem_range,Nat.lt_succ_iff]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
noncomputable def words : (n : ℕ) → Finset (Fin (n+1) → ℕ)
  | 0 => {fun _ => 0}
  | n+1 => by
    classical
    exact (words n).biUnion (fun w => (extensions w).image (Fin.snoc w))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def mem_words_snoc (w : Fin (n+1) → ℕ) (z : ℕ) :
    Fin.snoc w z  ∈  words (n+1) ↔ w  ∈  words n ∧ z  ∈  extensions w := by
  classical
  simp only [words,Finset.mem_biUnion,Finset.mem_image]
  constructor
  · rintro ⟨w',hw',z',hz',he⟩
    have hp : w'  =  w := by
      have hh := congrArg Fin.init he
      simpa only [Fin.init_snoc] using hh
    have hq : z'  =  z := by
      have hh := congrFun he (Fin.last (n+1))
      simpa only [Fin.snoc_last] using hh
    subst w'
    subst z'
    exact ⟨hw',hz'⟩
  · rintro ⟨hw,hz⟩
    exact ⟨w,hw,z,hz,rfl⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def mem_words_iff : ∀ n (w : Fin (n+1) → ℕ),
    w  ∈  words n ↔ NatValid w ∧ Avoid w := by
  intro n
  induction n with
  | zero =>
    intro w
    change w  ∈  ({fun _ : Fin 1 => 0} : Finset (Fin 1 → ℕ)) ↔ NatValid w ∧ Avoid w
    constructor
    · intro hw
      have he := Finset.mem_singleton.mp hw
      subst w
      simp [NatValid,Avoid]
    · rintro ⟨hw,ha⟩
      apply Finset.mem_singleton.mpr
      funext i
      have hi : i  =  0 := by
        apply Fin.ext
        omega
      subst i
      exact (valid_singleton w).mp hw
  | succ n ih =>
    intro w
    have hs : Fin.snoc (Fin.init w) (w (Fin.last (n+1)))  ∈  words (n+1) ↔
        NatValid (Fin.snoc (Fin.init w) (w (Fin.last (n+1)))) ∧
        Avoid (Fin.snoc (Fin.init w) (w (Fin.last (n+1)))) := by
      rw [mem_words_snoc,ih,mem_extensions,valid_snoc_iff,avoid_snoc_iff]
      tauto
    simpa only [Fin.snoc_init_self] using hs

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def pNatAsc_le {n : ℕ} (w : Fin n → ℕ) (i : Fin n) :
    pNatAsc w i   ≤   i.val-1 := by
  unfold pNatAsc
  rw [← Finset.card_range (i.val-1)]
  apply Finset.card_le_card
  intro j hj
  have hp := (Finset.mem_filter.mp hj).2
  split_ifs at hp with h
  simp only [Finset.mem_range]
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def nat_entry_le_index {n : ℕ} (w : Fin n → ℕ) (hw : NatValid w) (i : Fin n) :
    w i   ≤   i.val := by
  have h := hw i
  by_cases hz : i.val  =  0
  · rw [if_pos hz] at h
    omega
  · rw [if_neg hz] at h
    have hp := pNatAsc_le w i
    omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def words_entry_bound (w : Fin (n+1) → ℕ) (hw : w  ∈  words n) (i : Fin (n+1)) :
    w i   <   n+2 := by
  have h := nat_entry_le_index w ((mem_words_iff n w).mp hw).1 i
  omega



set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def snoc_images_disjoint (w w' : Fin (n+1) → ℕ) (hne : w  ≠  w') :
    Disjoint ((extensions w).image (fun z : ℕ => (Fin.snoc w z : Fin (n+2) → ℕ)))
      ((extensions w').image (fun z : ℕ => (Fin.snoc w' z : Fin (n+2) → ℕ))) := by
  classical
  apply Finset.disjoint_left.mpr
  intro v hv hv'
  obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hv
  obtain ⟨z',hz',he'⟩ := Finset.mem_image.mp hv'
  apply hne
  have hh := congrArg Fin.init (he.trans he'.symm)
  simpa only [Fin.init_snoc] using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def sum_words_succ {R : Type*} [AddCommMonoid R] (f : (Fin (n+2) → ℕ) → R) :
    ∑ w   ∈   words (n+1), f w   =  
    ∑ w   ∈   words n, ∑ z   ∈   extensions w, f (Fin.snoc w z) := by
  classical
  rw [words,Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro w hw
    apply Finset.sum_image
    intro z hz z' hz' he
    have hh := congrFun he (Fin.last (n+1))
    simpa only [Fin.snoc_last] using hh
  · intro w hw w' hw' hne
    exact snoc_images_disjoint w w' hne


section SequenceTransfers
variable {R : Type*} [CommRing R]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
noncomputable def Fseq (n : ℕ) (u v : R) : R := ∑ w   ∈   words n,wordWeight u v w
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
noncomputable def Mseq (n : ℕ) (u v : R) : R := ∑ w   ∈   words n,topWeight u v w
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
noncomputable def Pseq (n : ℕ) (u v : R) : R := ∑ w   ∈   words n,lowWeight u v w

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def seq_zero (u v : R) : Fseq 0 u v  =  1 ∧ Mseq 0 u v  =  1 ∧ Pseq 0 u v  =  0 := by
  classical
  unfold Fseq Mseq Pseq
  simp only [words,Finset.sum_singleton]
  exact zero_word_weights u v

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def Fseq_eq (n : ℕ) (u v : R) : Fseq n u v  =  Mseq n u v+Pseq n u v := by
  classical
  unfold Fseq Mseq Pseq
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w hw
  exact (top_add_low u v w).symm

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def low_seq_transfer (n : ℕ) (u v : R) :
    (1-u)*Pseq (n+1) u v  =  u*(Fseq n 1 v-Fseq n u v) := by
  classical
  unfold Pseq Fseq
  rw [sum_words_succ]
  calc
    (1-u)*(∑ w   ∈   words n,∑ z   ∈   extensions w,lowWeight u v (Fin.snoc w z))  =  
        ∑ w   ∈   words n,(1-u)*(∑ z   ∈   extensions w,lowWeight u v (Fin.snoc w z)) := by
      rw [Finset.mul_sum]
    _  =  ∑ w   ∈   words n,u*(wordWeight 1 v w-wordWeight u v w) := by
      apply Finset.sum_congr rfl
      intro w hw
      exact cleared_low_extensions u v w
        (maxVal_le_asc_of_valid w ((mem_words_iff n w).mp hw).1)
    _  =  u*((∑ w   ∈   words n,wordWeight 1 v w)-(∑ w   ∈   words n,wordWeight u v w)) := by
      rw [← Finset.mul_sum,Finset.sum_sub_distrib]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def top_seq_transfer (n : ℕ) (u v : R) :
    (v-u)*Mseq (n+1) u v  =  (v-u)*(Mseq n u v+v*Pseq n u v)+
      u*(v*Fseq n u v-u*Fseq n u u) := by
  classical
  unfold Mseq Pseq Fseq
  rw [sum_words_succ]
  calc
    (v-u)*(∑ w   ∈   words n,∑ z   ∈   extensions w,topWeight u v (Fin.snoc w z))  =  
        ∑ w   ∈   words n,(v-u)*(∑ z   ∈   extensions w,topWeight u v (Fin.snoc w z)) := by
      rw [Finset.mul_sum]
    _  =  ∑ w   ∈   words n,((v-u)*(topWeight u v w+v*lowWeight u v w)+
        u*(v*wordWeight u v w-u*wordWeight u u w)) := by
      apply Finset.sum_congr rfl
      intro w hw
      exact cleared_top_extensions u v w
        (maxVal_le_asc_of_valid w ((mem_words_iff n w).mp hw).1)
    _  =  (v-u)*((∑ w   ∈   words n,topWeight u v w)+v*(∑ w   ∈   words n,lowWeight u v w))+
        u*(v*(∑ w   ∈   words n,wordWeight u v w)-u*(∑ w   ∈   words n,wordWeight u u w)) := by
      simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def Fseq_one_one (n : ℕ) : Fseq n (1 : R) 1  =  (words n).card := by
  classical
  simp [Fseq,wordWeight]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def map_Fseq {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) (u v : R) :
    f (Fseq n u v)  =  Fseq n (f u) (f v) := by
  classical
  simp [Fseq,wordWeight,map_sum]



set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
noncomputable def FPS (u v : R) : PowerSeries R :=
  PowerSeries.X*PowerSeries.mk (fun n => Fseq n u v)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
noncomputable def MPS (u v : R) : PowerSeries R :=
  PowerSeries.X*PowerSeries.mk (fun n => Mseq n u v)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
noncomputable def PPS (u v : R) : PowerSeries R :=
  PowerSeries.X*PowerSeries.mk (fun n => Pseq n u v)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
@[simp] lemma coeff_zero_X_left (S : PowerSeries R) :
    PowerSeries.coeff 0 (PowerSeries.X*S)  =  0 := by
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
@[simp] lemma coeff_FPS_zero (u v : R) : PowerSeries.coeff 0 (FPS u v)  =  0 := coeff_zero_X_left _
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
@[simp] lemma coeff_MPS_zero (u v : R) : PowerSeries.coeff 0 (MPS u v)  =  0 := coeff_zero_X_left _
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
@[simp] lemma coeff_PPS_zero (u v : R) : PowerSeries.coeff 0 (PPS u v)  =  0 := coeff_zero_X_left _
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
@[simp] lemma coeff_FPS_succ (n : ℕ) (u v : R) :
    PowerSeries.coeff (n+1) (FPS u v)  =  Fseq n u v := by
  simp only [FPS,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_mk]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
@[simp] lemma coeff_MPS_succ (n : ℕ) (u v : R) :
    PowerSeries.coeff (n+1) (MPS u v)  =  Mseq n u v := by
  simp only [MPS,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_mk]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
@[simp] lemma coeff_PPS_succ (n : ℕ) (u v : R) :
    PowerSeries.coeff (n+1) (PPS u v)  =  Pseq n u v := by
  simp only [PPS,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_mk]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def coeff_add_series (n : ℕ) (P Q : PowerSeries R) :
    PowerSeries.coeff n (P+Q)  =  PowerSeries.coeff n P+PowerSeries.coeff n Q := map_add _ _ _
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def coeff_sub_series (n : ℕ) (P Q : PowerSeries R) :
    PowerSeries.coeff n (P-Q)  =  PowerSeries.coeff n P-PowerSeries.coeff n Q := map_sub _ _ _

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def FPS_eq (u v : R) : FPS u v  =  MPS u v+PPS u v := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp only [coeff_FPS_zero,coeff_add_series,coeff_MPS_zero,coeff_PPS_zero,add_zero]
  | succ n => simpa only [coeff_FPS_succ,coeff_add_series,coeff_MPS_succ,coeff_PPS_succ] using Fseq_eq n u v

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def map_FPS {S : Type*} [CommRing S] (f : R →+* S) (u v : R) :
    (FPS u v).map f  =  FPS (f u) (f v) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp
  | succ n => simp only [PowerSeries.coeff_map,coeff_FPS_succ,map_Fseq]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def GF_low (u v : R) :
    PowerSeries.C (1-u)*PPS u v  =  
      PowerSeries.X*(PowerSeries.C u*(FPS 1 v-FPS u v)) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    simp only [PowerSeries.coeff_C_mul,coeff_PPS_zero,coeff_zero_X_left,mul_zero]
  | succ n =>
    cases n with
    | zero =>
      simp only [PowerSeries.coeff_C_mul,PowerSeries.coeff_succ_X_mul,
        coeff_PPS_succ,coeff_sub_series,coeff_FPS_zero,(seq_zero u v).2.2,
        mul_zero,sub_self]
    | succ n =>
      simpa only [PowerSeries.coeff_C_mul,PowerSeries.coeff_succ_X_mul,
        coeff_PPS_succ,coeff_sub_series,coeff_FPS_succ] using low_seq_transfer n u v

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def GF_top (u v : R) :
    PowerSeries.C (v-u)*MPS u v  =  PowerSeries.X*PowerSeries.C (v-u)+
      PowerSeries.X*(PowerSeries.C (v-u)*(MPS u v+PowerSeries.C v*PPS u v))+
      PowerSeries.X*(PowerSeries.C u*(PowerSeries.C v*FPS u v-PowerSeries.C u*FPS u u)) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    simp only [PowerSeries.coeff_C_mul,coeff_MPS_zero,coeff_add_series,
      coeff_zero_X_left,mul_zero,add_zero]
  | succ n =>
    cases n with
    | zero =>
      simp only [PowerSeries.coeff_C_mul,coeff_add_series,coeff_sub_series,
        PowerSeries.coeff_succ_X_mul,coeff_MPS_succ,coeff_MPS_zero,coeff_PPS_zero,
        coeff_FPS_zero,PowerSeries.coeff_zero_C,(seq_zero u v).2.1,
        mul_zero,mul_one,add_zero,zero_add,sub_self]
    | succ n =>
      simpa only [coeff_add_series,PowerSeries.coeff_C_mul,PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_succ_C,coeff_MPS_succ,coeff_PPS_succ,coeff_sub_series,coeff_FPS_succ,
        zero_add] using top_seq_transfer n u v

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
noncomputable def kernelPS (u v : R) : PowerSeries R :=
  (1-PowerSeries.X)*(1-PowerSeries.C u)*(PowerSeries.C v-PowerSeries.C u)+
    PowerSeries.X*PowerSeries.C u*(1+PowerSeries.X*(PowerSeries.C v-1))*
      (PowerSeries.C v-PowerSeries.C u)-
    PowerSeries.X*PowerSeries.C u*PowerSeries.C v*(1-PowerSeries.C u)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def algebra_kernel (x u v F M P G D : R)
    (hp : (1-u)*P  =  x*(u*(G-F)))
    (hm : (v-u)*M  =  x*(v-u)+x*((v-u)*(M+v*P))+x*(u*(v*F-u*D)))
    (hf : F  =  M+P) :
    ((1-x)*(1-u)*(v-u)+x*u*(1+x*(v-1))*(v-u)-x*u*v*(1-u))*F  =  
      x*(1-u)*(v-u)+x*u*(1+x*(v-1))*(v-u)*G-x*u^2*(1-u)*D := by
  linear_combination (1-u)*hm+(1+x*(v-1))*(v-u)*hp+(1-x)*(1-u)*(v-u)*hf

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def GF_kernel (u v : R) :
    kernelPS u v*FPS u v  =  PowerSeries.X*(1-PowerSeries.C u)*(PowerSeries.C v-PowerSeries.C u)+
      PowerSeries.X*PowerSeries.C u*(1+PowerSeries.X*(PowerSeries.C v-1))*
        (PowerSeries.C v-PowerSeries.C u)*FPS 1 v-
      PowerSeries.X*(PowerSeries.C u)^2*(1-PowerSeries.C u)*FPS u u := by
  have hp := GF_low u v
  have hm := GF_top u v
  simp only [map_sub,map_one] at hp hm
  exact algebra_kernel PowerSeries.X (PowerSeries.C u) (PowerSeries.C v)
    (FPS u v) (MPS u v) (PPS u v) (FPS 1 v) (FPS u u) hp hm (FPS_eq u v)

end SequenceTransfers
end U1Ascent201
namespace U1Ascent201
noncomputable section

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def dividedDifference (r : ℚ) (P : PowerSeries (Polynomial ℚ)) : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk (fun n => (PowerSeries.coeff n P) /ₘ (Polynomial.X-Polynomial.C r))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def dividedDifference_decomp (r : ℚ) (P : PowerSeries (Polynomial ℚ)) :
    P = (P.map (Polynomial.evalRingHom r)).map Polynomial.C+
      PowerSeries.C (Polynomial.X-Polynomial.C r)*dividedDifference r P := by
  apply PowerSeries.ext
  intro n
  simp only [map_add,PowerSeries.coeff_map,PowerSeries.coeff_C_mul,
    dividedDifference,PowerSeries.coeff_mk]
  rw [Polynomial.coe_evalRingHom]
  have hh := (Polynomial.modByMonic_add_div (PowerSeries.coeff n P)
    (Polynomial.X-Polynomial.C r)).symm
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at hh
  exact hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def eval_embedded_constants (r : ℚ) (P : PowerSeries ℚ) :
    (P.map Polynomial.C).map (Polynomial.evalRingHom r) = P := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_map,Polynomial.coe_evalRingHom,Polynomial.eval_C]

end
end U1Ascent201
namespace U1Ascent201
noncomputable section
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
abbrev CatPS := PowerSeries (Polynomial ℚ)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
abbrev catU : CatPS := PowerSeries.C Polynomial.X
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
abbrev catX : CatPS := PowerSeries.X
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
abbrev embedQ (S : PowerSeries ℚ) : CatPS := S.map Polynomial.C

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def Dcat : CatPS := FPS Polynomial.X Polynomial.X
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def Fcat : CatPS := FPS Polynomial.X 1
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def Gcat : CatPS := FPS 1 Polynomial.X
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def ftotal : PowerSeries ℚ := FPS 1 1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def embed_f : embedQ ftotal = FPS (1 : Polynomial ℚ) 1 := by
  simpa only [embedQ,ftotal,map_one] using map_FPS (Polynomial.C : ℚ →+* Polynomial ℚ) 1 1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cat_one_sub_u_ne : (1-catU : CatPS)  ≠  0 := by
  intro h
  have hh := congrArg (PowerSeries.constantCoeff) h
  have hp : (1-Polynomial.X : Polynomial ℚ) = 0 := by simpa using hh
  have he := congrArg (fun P : Polynomial ℚ => P.coeff 1) hp
  norm_num [Polynomial.coeff_one] at he

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cat_u_ne : (catU : CatPS)  ≠  0 := by
  intro h
  have hh := congrArg (PowerSeries.constantCoeff) h
  have he := congrArg (fun P : Polynomial ℚ => P.coeff 1) hh
  norm_num [catU] at he

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def boundary_diag :
    catX*catU^2*Dcat-catX*(1-catU)-catX*catU*embedQ ftotal+
      (1-catX)*(1-catU)*Fcat = 0 := by
  have hk := GF_kernel (Polynomial.X : Polynomial ℚ) 1
  simp only [map_one] at hk
  have hz : (1-catU)*(catX*catU^2*Dcat-catX*(1-catU)-catX*catU*embedQ ftotal+
      (1-catX)*(1-catU)*Fcat) = 0 := by
    rw [embed_f]
    dsimp [kernelPS,Dcat,Fcat,catU,catX] at *
    simp only [map_one] at hk
    linear_combination hk
  exact (mul_eq_zero.mp hz).resolve_left cat_one_sub_u_ne

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def boundary_zero_full : (1-catX)*FPS (0 : Polynomial ℚ) Polynomial.X = catX := by
  have hk := GF_kernel (0 : Polynomial ℚ) Polynomial.X
  simp only [map_zero,sub_zero,mul_zero,zero_mul,zero_add,one_mul,zero_pow,
    zero_ne_one,ne_eq,not_false_eq_true] at hk
  have hz : catU*((1-catX)*FPS (0 : Polynomial ℚ) Polynomial.X-catX) = 0 := by
    dsimp [kernelPS,catU,catX] at *
    simp only [map_zero] at hk
    linear_combination hk
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left cat_u_ne)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def boundary_zero : (1-PowerSeries.X)*FPS (0 : ℚ) 0 = PowerSeries.X := by
  have hh := congrArg (PowerSeries.map (Polynomial.evalRingHom (0 : ℚ))) boundary_zero_full
  simpa only [map_mul,map_sub,map_one,PowerSeries.map_X,map_FPS,
    Polynomial.coe_evalRingHom,Polynomial.eval_zero,Polynomial.eval_X,catX] using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def Fcat_decomp : Fcat = embedQ ftotal+(catU-1)*dividedDifference 1 Fcat := by
  have hh := dividedDifference_decomp 1 Fcat
  have hm : Fcat.map (Polynomial.evalRingHom (1 : ℚ)) = ftotal := by
    simp only [Fcat,map_FPS,Polynomial.coe_evalRingHom,Polynomial.eval_X,
      Polynomial.eval_one,ftotal]
  rw [hm] at hh
  simpa only [map_sub,map_one,Polynomial.map_one,catU,embedQ] using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def Dcat_decomp : Dcat = embedQ (FPS (0 : ℚ) 0)+catU*dividedDifference 0 Dcat := by
  have hh := dividedDifference_decomp 0 Dcat
  have hm : Dcat.map (Polynomial.evalRingHom (0 : ℚ)) = FPS (0 : ℚ) 0 := by
    simp only [Dcat,map_FPS,Polynomial.coe_evalRingHom,Polynomial.eval_X]
  rw [hm] at hh
  simpa only [map_sub,map_zero,sub_zero,catU,embedQ] using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def Gcat_decomp : Gcat = embedQ ftotal+(catU-1)*dividedDifference 1 Gcat := by
  have hh := dividedDifference_decomp 1 Gcat
  have hm : Gcat.map (Polynomial.evalRingHom (1 : ℚ)) = ftotal := by
    simp only [Gcat,map_FPS,Polynomial.coe_evalRingHom,Polynomial.eval_X,
      Polynomial.eval_one,ftotal]
  rw [hm] at hh
  simpa only [map_sub,map_one,catU,embedQ] using hh
end
end U1Ascent201

namespace U1Ascent201
noncomputable section

local instance : UniformSpace ℚ := ⊥
local instance : UniformSpace (Polynomial ℚ) := ⊥
open scoped PowerSeries.WithPiTopology

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def polySeriesEval (U : PowerSeries ℚ) :
    PowerSeries (Polynomial ℚ) →+* PowerSeries ℚ :=
  PowerSeries.eval₂Hom
    (φ := Polynomial.eval₂RingHom PowerSeries.C U)
    (a := PowerSeries.X) (continuous_of_discreteTopology) PowerSeries.HasEval.X

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def polySeriesEval_C (U : PowerSeries ℚ) (p : Polynomial ℚ) :
    polySeriesEval U (PowerSeries.C p) = p.eval₂ PowerSeries.C U := by
  unfold polySeriesEval
  rw [PowerSeries.coe_eval₂Hom,PowerSeries.eval₂_C]
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def polySeriesEval_X (U : PowerSeries ℚ) :
    polySeriesEval U PowerSeries.X = PowerSeries.X := by
  unfold polySeriesEval
  rw [PowerSeries.coe_eval₂Hom,PowerSeries.eval₂_X]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def polySeriesEval_C_C (U : PowerSeries ℚ) (c : ℚ) :
    polySeriesEval U (PowerSeries.C (Polynomial.C c)) = PowerSeries.C c := by
  rw [polySeriesEval_C,Polynomial.eval₂_C]

end
end U1Ascent201


namespace U1Ascent201
noncomputable section
variable {R : Type*} [CommRing R] [Algebra ℚ R]
variable (phi : Polynomial ℚ →+* PowerSeries R)
variable (E : PowerSeries (Polynomial ℚ) →+* PowerSeries R)
variable (hphi : ∀ c : ℚ, phi (Polynomial.C c) = PowerSeries.C (algebraMap ℚ R c))
variable (hEC : ∀ p : Polynomial ℚ, E (PowerSeries.C p) = phi p)
variable (hEX : E PowerSeries.X = PowerSeries.X)

include hphi
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def polynomial_eval_constantCoeff (p : Polynomial ℚ) :
    PowerSeries.constantCoeff (phi p) = 
      p.eval₂ (algebraMap ℚ R) (PowerSeries.constantCoeff (phi Polynomial.X)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,Polynomial.eval₂_add,hp,hq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,hphi]
    simp only [map_mul,map_pow,PowerSeries.constantCoeff_C,Polynomial.eval₂_monomial,
      Polynomial.eval₂_mul,Polynomial.eval₂_pow,Polynomial.eval₂_C,Polynomial.eval₂_X]

include hEC hEX
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def series_eval_constantCoeff (P : PowerSeries (Polynomial ℚ)) :
    PowerSeries.constantCoeff (E P) = 
      (PowerSeries.constantCoeff P).eval₂ (algebraMap ℚ R)
        (PowerSeries.constantCoeff (phi Polynomial.X)) := by
  have h := congrArg E (PowerSeries.eq_X_mul_shift_add_const P)
  have hc := congrArg PowerSeries.constantCoeff h
  simp only [map_add,map_mul,hEX,hEC,PowerSeries.constantCoeff_X,zero_mul,zero_add] at hc
  exact hc.trans (polynomial_eval_constantCoeff phi hphi _)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def series_eval_coeff_of_lower_constant (n : ℕ) (P : PowerSeries (Polynomial ℚ))
    (hprev : ∀ m < n, ∃ c : ℚ, PowerSeries.coeff m P = Polynomial.C c) :
    PowerSeries.coeff n (E P) = 
      (PowerSeries.coeff n P).eval₂ (algebraMap ℚ R)
        (PowerSeries.constantCoeff (phi Polynomial.X)) := by
  induction n generalizing P with
  | zero =>
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using
      series_eval_constantCoeff phi E hphi hEC hEX P
  | succ n ih =>
    obtain ⟨c,hc⟩ := hprev 0 (by omega)
    let S := PowerSeries.mk (fun j => PowerSeries.coeff (j+1) P)
    have hP : P = PowerSeries.X*S+PowerSeries.C (Polynomial.C c) := by
      have hh := PowerSeries.eq_X_mul_shift_add_const P
      simpa only [← PowerSeries.coeff_zero_eq_constantCoeff_apply,hc] using hh
    have hEP : E P = PowerSeries.X*E S+PowerSeries.C (algebraMap ℚ R c) := by
      rw [hP,map_add,map_mul,hEX,hEC,hphi]
    calc
      PowerSeries.coeff (n+1) (E P) = PowerSeries.coeff n (E S) := by
        rw [hEP,map_add,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_succ_C,add_zero]
      _ = (PowerSeries.coeff n S).eval₂ (algebraMap ℚ R)
          (PowerSeries.constantCoeff (phi Polynomial.X)) := by
        apply ih
        intro m hm
        simpa only [S,PowerSeries.coeff_mk] using hprev (m+1) (by omega)
      _ = (PowerSeries.coeff (n+1) P).eval₂ (algebraMap ℚ R)
          (PowerSeries.constantCoeff (phi Polynomial.X)) := by
        simp only [S,PowerSeries.coeff_mk]

end
end U1Ascent201

namespace U1Ascent201
noncomputable section

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def eval_coeff_lower_constant (U : PowerSeries ℚ) (P : PowerSeries (Polynomial ℚ)) (n : ℕ)
    (hp : ∀ m < n, ∃ c : ℚ, PowerSeries.coeff m P = Polynomial.C c) :
    PowerSeries.coeff n (polySeriesEval U P) = 
      (PowerSeries.coeff n P).eval (PowerSeries.constantCoeff U) := by
  let phi : Polynomial ℚ →+* PowerSeries ℚ := Polynomial.eval₂RingHom PowerSeries.C U
  have hc : ∀ c : ℚ, phi (Polynomial.C c) = PowerSeries.C (algebraMap ℚ ℚ c) := by
    intro c
    simp [phi]
  have hE : ∀ p : Polynomial ℚ, polySeriesEval U (PowerSeries.C p) = phi p := by
    intro p
    exact polySeriesEval_C U p
  have hh := series_eval_coeff_of_lower_constant phi (polySeriesEval U) hc hE
    (polySeriesEval_X U) n P hp
  simpa [phi] using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def polynomial_eq_of_cofinite_eval (p q : Polynomial ℚ)
    (h : ∀ z : ℚ, z ≠ 0 → z ≠ 1 → p.eval z = q.eval z) : p = q := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hf : ({0,1} : Set ℚ).Finite := by simp
  apply hf.infinite_compl.mono
  intro z hz
  have hn : z ≠ 0 ∧ z ≠ 1 := by simpa only [Set.mem_compl_iff,Set.mem_insert_iff,
    Set.mem_singleton_iff,not_or] using hz
  exact h z hn.1 hn.2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def branch_series_invariant (P Q : PowerSeries (Polynomial ℚ))
    (U V : ℚ → PowerSeries ℚ)
    (hU : ∀ z : ℚ, z ≠ 0 → z ≠ 1 → PowerSeries.constantCoeff (U z) = 1)
    (hV : ∀ z : ℚ, z ≠ 0 → z ≠ 1 → PowerSeries.constantCoeff (V z) = z)
    (hUV : ∀ z : ℚ, z ≠ 0 → z ≠ 1 → polySeriesEval (U z) P = Q.map (Polynomial.evalRingHom z))
    (hVU : ∀ z : ℚ, z ≠ 0 → z ≠ 1 → polySeriesEval (V z) Q = P.map (Polynomial.evalRingHom z)) :
    ∀ n, PowerSeries.coeff n P = Polynomial.C ((PowerSeries.coeff n P).eval 1) ∧
      PowerSeries.coeff n Q = PowerSeries.coeff n P := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hp : ∀ m < n, ∃ c : ℚ, PowerSeries.coeff m P = Polynomial.C c := by
      intro m hm
      exact ⟨(PowerSeries.coeff m P).eval 1,(ih m hm).1⟩
    have hq : ∀ m < n, ∃ c : ℚ, PowerSeries.coeff m Q = Polynomial.C c := by
      intro m hm
      exact ⟨(PowerSeries.coeff m P).eval 1,(ih m hm).2.trans (ih m hm).1⟩
    have hQ : PowerSeries.coeff n Q = Polynomial.C ((PowerSeries.coeff n P).eval 1) := by
      apply polynomial_eq_of_cofinite_eval
      intro z hz0 hz1
      have hc := eval_coeff_lower_constant (U z) P n hp
      rw [hU z hz0 hz1] at hc
      have he := congrArg (PowerSeries.coeff n) (hUV z hz0 hz1)
      simp only [PowerSeries.coeff_map] at he
      simp only [Polynomial.eval_C]
      exact he.symm.trans hc
    have hP : PowerSeries.coeff n P = PowerSeries.coeff n Q := by
      apply polynomial_eq_of_cofinite_eval
      intro z hz0 hz1
      have hc := eval_coeff_lower_constant (V z) Q n hq
      rw [hV z hz0 hz1] at hc
      have he := congrArg (PowerSeries.coeff n) (hVU z hz0 hz1)
      simp only [PowerSeries.coeff_map] at he
      exact he.symm.trans hc
    exact ⟨hP.trans hQ,hP.symm⟩

end
end U1Ascent201
namespace U1Ascent201
noncomputable section
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def polySeriesEval_embed (U : PowerSeries ℚ) (S : PowerSeries ℚ) :
 polySeriesEval U (S.map Polynomial.C) = S := by
 apply PowerSeries.ext
 intro n
 have hc : ∀ m < n, ∃ c : ℚ, PowerSeries.coeff m (S.map Polynomial.C) = Polynomial.C c := by
  intro m _
  exact ⟨PowerSeries.coeff m S,PowerSeries.coeff_map _ _ _⟩
 rw [eval_coeff_lower_constant U (S.map Polynomial.C) n hc]
 simp only [PowerSeries.coeff_map,Polynomial.eval_C]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def polySeriesEval_const (z : ℚ) (P : PowerSeries (Polynomial ℚ)) :
 polySeriesEval (PowerSeries.C z) P = P.map (Polynomial.evalRingHom z) := by
 apply PowerSeries.ext
 intro n
 induction n generalizing P with
 | zero =>
  rw [eval_coeff_lower_constant _ _ 0 (by omega)]
  simp only [PowerSeries.constantCoeff_C,PowerSeries.coeff_map,Polynomial.coe_evalRingHom]
 | succ n ih =>
  let S := PowerSeries.mk (fun j => PowerSeries.coeff (j+1) P)
  have hP : P = PowerSeries.X*S+PowerSeries.C (PowerSeries.constantCoeff P) :=
   PowerSeries.eq_X_mul_shift_add_const P
  rw [hP,map_add,map_mul,polySeriesEval_X,polySeriesEval_C]
  simp only [map_add,PowerSeries.coeff_succ_X_mul,ih,PowerSeries.coeff_map,
   PowerSeries.coeff_mk]
  have hc : (PowerSeries.constantCoeff P).eval₂ PowerSeries.C (PowerSeries.C z) = 
    PowerSeries.C ((PowerSeries.constantCoeff P).eval z) := by
   rw [← Polynomial.eval₂_at_apply]
  rw [hc,PowerSeries.coeff_succ_C,add_zero]
  simp only [PowerSeries.coeff_succ_C,add_zero,PowerSeries.map_X,
    PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_map,PowerSeries.coeff_mk,map_zero,add_zero]
end
end U1Ascent201
namespace U1Ascent201
section
variable {R : Type*} [CommRing R]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutteUDen_formula (x u : R) : tutteUDen x u = u^2*(u-1)^2*(1-(1-x)*u) := by
 unfold tutteUDen
 ring
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutteVDen_formula (x v : R) : tutteVDen x v = v^2*(v-1)*(1-x+x*v)^2 := by
 unfold tutteVDen
 ring

end
section
variable {R : Type*} [Field R]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutteI0 (x u : R) : R := 4*(1-x)*((1-x)/u^2-(1-x+x^2)/u+x^2/(1-(1-x)*u)-x^2*(1-x)*u)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutteJ0 (x v : R) : R := 4*(1-x)*((1-x)/v^2-(1-3*x+x^2)/v-x^2*(1-x)*v-x)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutteI (x u D : R) : R := 4*(1-x)*x^2*u*(1-(1-x)*u)*D+tutteI0 x u
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutteJ (x v G : R) : R := 4*(1-x)*x^3*v^2*G+tutteJ0 x v
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutteH (x : R) : R := 4*x*(3*x^3-10*x^2+6*x+2)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutteC (x f : R) : R := 4*(1-x)*(x^3*(1+f)-2*x^2+x)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutteQU (x u : R) : R := -tutteI0 x u+tutteH x-4*x*u*(1-(1-x)*u)*tutteVnum x u/(u-1)^2
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutteQV (x v : R) : R := -tutteJ0 x v+tutteH x-4*x*v^2*tutteWnum x v/((v-1)*(1-x+x*v)^2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutte_QU_fraction (x u : R) (hu : u  ≠  0) (h1 : u-1  ≠  0)
 (ha : 1-(1-x)*u  ≠  0) : tutteQU x u = tutteUNum x u/tutteUDen x u := by
 rw [tutteUDen_formula]
 unfold tutteQU tutteI0 tutteH tutteVnum tutteUNum
 field_simp [hu,h1,ha]
 <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutte_QV_fraction (x v : R) (hv : v  ≠  0) (h1 : v-1  ≠  0)
 (ha : 1-x+x*v  ≠  0) : tutteQV x v = tutteVNum x v/tutteVDen x v := by
 rw [tutteVDen_formula]
 unfold tutteQV tutteJ0 tutteH tutteWnum tutteVNum
 field_simp [hv,h1,ha]
 <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutte_IminusC (x u f D : R) (hu : u  ≠  0) (ha : 1-(1-x)*u  ≠  0) :
 tutteI x u D-tutteC x f = 4*(1-x)*tutteNI x u f D/(u^2*(1-(1-x)*u)) := by
 unfold tutteI tutteI0 tutteC tutteNI
 field_simp [hu,ha]
 <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutte_IsumQ (x u D : R) (h1 : u-1  ≠  0) :
 tutteI x u D+tutteQU x u-tutteH x = 
 4*x*u*(1-(1-x)*u)*(x*(1-x)*(u-1)^2*D-tutteVnum x u)/(u-1)^2 := by
 unfold tutteI tutteQU
 field_simp [h1]
 <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutte_JsumQ (x v G : R) (h1 : v-1  ≠  0) (ha : 1-x+x*v  ≠  0) :
 tutteJ x v G+tutteQV x v-tutteH x = 
 4*x*v^2*(x^2*(1-x)*(v-1)*(1-x+x*v)^2*G-tutteWnum x v)/((v-1)*(1-x+x*v)^2) := by
 unfold tutteJ tutteQV
 field_simp [h1,ha]
 <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutte_U_product (x u f d0 d q : R) (hu : u  ≠  0) (h1 : u-1  ≠  0)
 (ha : 1-(1-x)*u  ≠  0)
 (hs : x*u^2*(d0+u*d)-x*(1-u)-x*u*f+(1-x)*(1-u)*(f+(u-1)*q) = 0)
 (hd : (1-x)*d0 = x) :
 (tutteI x u (d0+u*d)-tutteC x f)*(tutteI x u (d0+u*d)+tutteQU x u-tutteH x) = 
 16*(1-x)*x*tutteSu x u f q*tutteTu x u d := by
 rw [tutte_IminusC x u f (d0+u*d) hu ha,tutte_IsumQ x u (d0+u*d) h1,
  tutte_NI_factor x u f (d0+u*d) q,hs,mul_zero,add_zero,
  tutte_Bu_factor x u d0 d,hd,sub_self,mul_zero,add_zero]
 field_simp [hu,h1,ha]
 <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutte_JminusC (x v f g : R) (hv : v  ≠  0) :
 tutteJ x v (f+(v-1)*g)-tutteC x f = 4*(1-x)*(v-1)*tutteSv x v f g/v^2 := by
 unfold tutteJ tutteJ0 tutteC tutteSv
 field_simp [hv]
 <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutte_V_product (x v f g : R) (hv : v  ≠  0) (h1 : v-1  ≠  0)
 (ha : 1-x+x*v  ≠  0) :
 (tutteJ x v (f+(v-1)*g)-tutteC x f)*
 (tutteJ x v (f+(v-1)*g)+tutteQV x v-tutteH x) = 
 16*(1-x)*x*tutteSv x v f g*
 (x^2*(1-x)*(v-1)*(1-x+x*v)^2*(f+(v-1)*g)-tutteWnum x v)/(1-x+x*v)^2 := by
 rw [tutte_JminusC x v f g hv,tutte_JsumQ x v (f+(v-1)*g) h1 ha]
 field_simp [hv,h1,ha]
 <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def invariantKernel {S : Type*} [CommRing S] (x u v : S) : S :=
 (1-x)*(1-u)*(v-u)+x*u*(1+x*(v-1))*(v-u)-x*u*v*(1-u)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutte_I0_kernel (x u v : R) (hu : u  ≠  0) (hv : v  ≠  0)
 (ha : 1-(1-x)*u  ≠  0) :
 tutteI0 x u-tutteJ0 x v+4*(1-x)*x^2*(1-(1-x)*u)*(v-u)/u = 
 invariantKernel x u v*(4*(1-x)*(u+v-(1-x)*u*v)/(u^2*v^2*(1-(1-x)*u))) := by
 unfold tutteI0 tutteJ0 invariantKernel
 field_simp [hu,hv,ha]
 <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutte_IJ_kernel (x u v D G : R) (hx : x  ≠  0) (hu : u  ≠  0)
 (hv : v  ≠  0) (h1 : 1-u  ≠  0) (ha : 1-(1-x)*u  ≠  0)
 (hk : invariantKernel x u v = 0)
 (hf : x*(1-u)*(v-u)+x*u*(1+x*(v-1))*(v-u)*G-x*u^2*(1-u)*D = 0) :
 tutteI x u D = tutteJ x v G := by
 have hl : x*(1-u)*(u^2*(1-(1-x)*u)*D-x*u*v^2*G-(1-(1-x)*u)*(v-u)) = 0 := by
  unfold invariantKernel at hk
  linear_combination -(1-(1-x)*u)*hf+x*u*G*hk
 have hh := (mul_eq_zero.mp hl).resolve_left (mul_ne_zero hx h1)
 have he : u*(1-(1-x)*u)*D-x*v^2*G = (1-(1-x)*u)*(v-u)/u := by
  apply (eq_div_iff hu).mpr
  linear_combination hh
 have hi := tutte_I0_kernel x u v hu hv ha
 rw [hk,zero_mul] at hi
 unfold tutteI tutteJ
 have hg : 4*(1-x)*x^2*(u*(1-(1-x)*u)*D-x*v^2*G)+tutteI0 x u-tutteJ0 x v = 0 := by
  rw [he]
  convert hi using 1 <;> ring
 linear_combination hg

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def critical_complement {S : Type*} [CommRing S] [IsDomain S]
 (T E D p q : S) (hp : p^3-T*p^2+E*p-D = 0)
 (hq : q^3-T*q^2+E*q-D = 0) (hne : p  ≠  q) :
 (T-p-q)^3-T*(T-p-q)^2+E*(T-p-q)-D = 0 := by
 have hz : (p-q)*(p^2+p*q+q^2-T*(p+q)+E) = 0 := by
  linear_combination hp-hq
 have he := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)
 linear_combination hp+(T-2*p-q)*he

end
end U1Ascent201

namespace U1Ascent201
section
variable {R : Type*} [CommRing R]
end
end U1Ascent201

namespace U1Ascent201
noncomputable section

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tuttePolyU : CatPS := 16*(1-catX)*catX*
 tutteSu catX catU (embedQ ftotal) (dividedDifference 1 Fcat)*
 tutteTu catX catU (dividedDifference 0 Dcat)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutteVBase : CatPS := 1-catX+catX*catU
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tuttePolyV : CatPS := 16*(1-catX)*catX*
 tutteSv catX catU (embedQ ftotal) (dividedDifference 1 Gcat)*
 (catX^2*(1-catX)*(catU-1)*tutteVBase^2*Gcat-tutteWnum catX catU)*
 (Ring.inverse tutteVBase)^2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutteVBase_unit : IsUnit tutteVBase := by
 apply PowerSeries.isUnit_iff_constantCoeff.mpr
 have h : PowerSeries.constantCoeff tutteVBase = 1 := by simp [tutteVBase,catX,catU]
 rw [h]
 exact isUnit_one

variable {K : Type*} [Field K]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def map_tuttePolyU (phi : CatPS →+* K)
 (hu : phi catU  ≠  0) (h1 : phi catU-1  ≠  0)
 (ha : 1-(1-phi catX)*phi catU  ≠  0) :
 phi tuttePolyU = (tutteI (phi catX) (phi catU) (phi Dcat)-tutteC (phi catX) (phi (embedQ ftotal)))*
 (tutteI (phi catX) (phi catU) (phi Dcat)+tutteQU (phi catX) (phi catU)-tutteH (phi catX)) := by
 let x := phi catX
 let u := phi catU
 let f := phi (embedQ ftotal)
 let d0 := phi (embedQ (FPS (0 : ℚ) 0))
 let d := phi (dividedDifference 0 Dcat)
 let q := phi (dividedDifference 1 Fcat)
 have hdcat : phi Dcat = d0+u*d := by
  simpa only [map_add,map_mul] using congrArg phi Dcat_decomp
 have hfcat : phi Fcat = f+(u-1)*q := by
  simpa only [map_add,map_mul,map_sub,map_one] using congrArg phi Fcat_decomp
 have hs : x*u^2*(d0+u*d)-x*(1-u)-x*u*f+(1-x)*(1-u)*(f+(u-1)*q) = 0 := by
  have hh := congrArg phi boundary_diag
  simpa only [map_add,map_sub,map_mul,map_pow,map_one,map_zero,hdcat,hfcat] using hh
 have hd : (1-x)*d0 = x := by
  have hh := congrArg (fun S : PowerSeries ℚ => phi (embedQ S)) boundary_zero
  simpa only [embedQ,map_mul,map_sub,map_one,PowerSeries.map_X] using hh
 have ht := tutte_U_product x u f d0 d q hu h1 ha hs hd
 rw [← hdcat] at ht
 rw [ht]
 simp only [tuttePolyU,tutteSu,tutteTu,map_mul,map_add,map_sub,map_pow,map_one,map_ofNat,map_neg,map_zero,
  x,u,f,d,q]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def map_tuttePolyV (phi : CatPS →+* K)
 (hv : phi catU  ≠  0) (h1 : phi catU-1  ≠  0)
 (ha : 1-phi catX+phi catX*phi catU  ≠  0) :
 phi tuttePolyV = (tutteJ (phi catX) (phi catU) (phi Gcat)-tutteC (phi catX) (phi (embedQ ftotal)))*
 (tutteJ (phi catX) (phi catU) (phi Gcat)+tutteQV (phi catX) (phi catU)-tutteH (phi catX)) := by
 let x := phi catX
 let v := phi catU
 let f := phi (embedQ ftotal)
 let g := phi (dividedDifference 1 Gcat)
 have hgcat : phi Gcat = f+(v-1)*g := by
  simpa only [map_add,map_mul,map_sub,map_one] using congrArg phi Gcat_decomp
 have hi : phi (Ring.inverse tutteVBase) = 1/(1-x+x*v) := by
  have hh := congrArg phi (Ring.mul_inverse_cancel tutteVBase tutteVBase_unit)
  simp only [map_mul,map_one,tutteVBase,map_sub,map_add] at hh
  apply (eq_div_iff ha).mpr
  simpa only [tutteVBase,mul_comm,x,v] using hh
 have ht := tutte_V_product x v f g hv h1 ha
 rw [← hgcat] at ht
 rw [ht]
 have hb : phi tutteVBase = 1-x+x*v := by
  simp only [tutteVBase,map_add,map_sub,map_one,map_mul,x,v]
 simp only [tuttePolyV,map_mul,map_add,map_sub,map_pow,map_one,map_ofNat,map_neg,map_zero,hi,hb]
 simp only [tutteSv,tutteWnum,map_mul,map_add,map_sub,map_pow,map_one,map_ofNat,map_neg,map_zero]
 dsimp [x,v,f,g] at *
 field_simp [ha]
 <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def kernel_one_u (x u v : K) (hx : x  ≠  0) (hb : 1-x+x*v  ≠  0)
 (hv1 : v-1  ≠  0) (hk : invariantKernel x u v = 0) : 1-u  ≠  0 := by
 intro he
 have hu : u = 1 := (sub_eq_zero.mp he).symm
 subst u
 have hh : x*(1-x+x*v)*(v-1) = 0 := by
  unfold invariantKernel at hk
  linear_combination hk
 exact (mul_ne_zero (mul_ne_zero hx hb) hv1) hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def kernel_a_u (x u v : K) (hx : x  ≠  0) (hv : v  ≠  0)
 (hk : invariantKernel x u v = 0) : 1-(1-x)*u  ≠  0 := by
 intro he
 have hh : x^2*v^2 = 0 := by
  unfold invariantKernel at hk
  linear_combination (1-x)*hk+
   (((1-x)*u+1)*(1-x+x*v)-(1-x)-(1-x+x^2)*v+x^2*v^2)*he
 exact (mul_ne_zero (pow_ne_zero 2 hx) (pow_ne_zero 2 hv)) hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutte_Q_kernel (x u v : K) (hu : u  ≠  0) (hv : v  ≠  0)
 (hu1 : u-1  ≠  0) (hv1 : v-1  ≠  0) (ha : 1-(1-x)*u  ≠  0)
 (hb : 1-x+x*v  ≠  0) (hk : invariantKernel x u v = 0) :
 tutteQU x u = tutteQV x v := by
 rw [tutte_QU_fraction x u hu hu1 ha,tutte_QV_fraction x v hv hv1 hb]
 have hdu : tutteUDen x u  ≠  0 := by
  rw [tutteUDen_formula]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hu) (pow_ne_zero 2 hu1)) ha
 have hdv : tutteVDen x v  ≠  0 := by
  rw [tutteVDen_formula]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hv) hv1) (pow_ne_zero 2 hb)
 apply (div_eq_div_iff hdu hdv).mpr

 have hc := scaled_kernel_invariant_cross x u v
 change _ = invariantKernel x u v*tutteCross x u v at hc
 rw [hk,zero_mul] at hc
 exact sub_eq_zero.mp hc
end
end U1Ascent201

namespace U1Ascent201
noncomputable section

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def paired_tutte_images {K : Type*} [Field K] (phi psi : CatPS →+* K)
 (hxeq : psi catX = phi catX) (hfeq : psi (embedQ ftotal) = phi (embedQ ftotal))
 (hx : phi catX  ≠  0) (hu : phi catU  ≠  0) (hv : psi catU  ≠  0)
 (hv1 : psi catU-1  ≠  0) (hb : 1-phi catX+phi catX*psi catU  ≠  0)
 (hk : invariantKernel (phi catX) (phi catU) (psi catU) = 0)
 (hf : phi catX*(1-phi catU)*(psi catU-phi catU)+
   phi catX*phi catU*(1+phi catX*(psi catU-1))*(psi catU-phi catU)*psi Gcat-
   phi catX*(phi catU)^2*(1-phi catU)*phi Dcat = 0) :
 phi tuttePolyU = psi tuttePolyV := by
 have hu1 := kernel_one_u (phi catX) (phi catU) (psi catU) hx hb hv1 hk
 have hu1' : phi catU-1  ≠  0 := by
  simpa only [sub_ne_zero] using Ne.symm (sub_ne_zero.mp hu1)
 have ha := kernel_a_u (phi catX) (phi catU) (psi catU) hx hv hk
 have hI := tutte_IJ_kernel (phi catX) (phi catU) (psi catU) (phi Dcat) (psi Gcat)
  hx hu hv hu1 ha hk hf
 have hQ := tutte_Q_kernel (phi catX) (phi catU) (psi catU) hu hv hu1' hv1 ha hb hk
 rw [map_tuttePolyU phi hu hu1' ha,map_tuttePolyV psi hv hv1 (by simpa only [hxeq] using hb)]
 rw [hxeq,hfeq,hI,hQ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
abbrev SeriesFrac := FractionRing (PowerSeries ℚ)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
abbrev fracQ : PowerSeries ℚ →+* SeriesFrac := algebraMap _ _
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
abbrev evalAt (z : ℚ) : CatPS →+* PowerSeries ℚ := PowerSeries.map (Polynomial.evalRingHom z)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def fracQ_inj : Function.Injective fracQ := IsFractionRing.injective _ _
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def fracQ_ne {S : PowerSeries ℚ} (h : S  ≠  0) : fracQ S  ≠  0 := by
 intro he
 apply h
 apply fracQ_inj
 simpa only [map_zero] using he
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def series_ne_of_const {S : PowerSeries ℚ} (h : PowerSeries.constantCoeff S  ≠  0) : S  ≠  0 := by
 intro he
 apply h
 simp only [he,map_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def fracQ_X_ne : fracQ (PowerSeries.X : PowerSeries ℚ)  ≠  0 := by
 apply fracQ_ne
 intro he
 have h := congrArg (PowerSeries.coeff 1) he
 simpa using h
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def fracQ_base_ne (S : PowerSeries ℚ) : 1-fracQ PowerSeries.X+fracQ PowerSeries.X*fracQ S  ≠  0 := by
 have hn : (1-PowerSeries.X+PowerSeries.X*S : PowerSeries ℚ)  ≠  0 := by
  apply series_ne_of_const
  simp
 simpa only [map_add,map_sub,map_one,map_mul] using fracQ_ne hn

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def evalAt_U (z : ℚ) : evalAt z catU = PowerSeries.C z := by
 simp only [evalAt,catU,PowerSeries.map_C,Polynomial.coe_evalRingHom,Polynomial.eval_X]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def evalAt_X (z : ℚ) : evalAt z catX = PowerSeries.X := PowerSeries.map_X _
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def evalAt_embed (z : ℚ) (S : PowerSeries ℚ) : evalAt z (embedQ S) = S := eval_embedded_constants z S
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def evalAt_D (z : ℚ) : evalAt z Dcat = FPS z z := by
 simp only [evalAt,Dcat,map_FPS,Polynomial.coe_evalRingHom,Polynomial.eval_X]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def evalAt_G (z : ℚ) : evalAt z Gcat = FPS 1 z := by
 simp only [evalAt,Gcat,map_FPS,Polynomial.coe_evalRingHom,Polynomial.eval_X,Polynomial.eval_one]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def eval_FPS_C_C (U : PowerSeries ℚ) (a b : ℚ) :
 polySeriesEval U (FPS (Polynomial.C a) (Polynomial.C b)) = FPS a b := by
 rw [← map_FPS (Polynomial.C : ℚ →+* Polynomial ℚ) a b,polySeriesEval_embed]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def eval_FPS_1_C (U : PowerSeries ℚ) (b : ℚ) :
 polySeriesEval U (FPS (1 : Polynomial ℚ) (Polynomial.C b)) = FPS 1 b := by
 have h : FPS (1 : Polynomial ℚ) (Polynomial.C b) = embedQ (FPS 1 b) := by
  simpa only [map_one] using (map_FPS (Polynomial.C : ℚ →+* Polynomial ℚ) 1 b).symm
 rw [h,polySeriesEval_embed]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutte_U_branch (z : ℚ) (hz0 : z  ≠  0) (hz1 : z  ≠  1) (U : PowerSeries ℚ)
 (hc : PowerSeries.constantCoeff U = 1)
 (hk : invariantKernel PowerSeries.X U (PowerSeries.C z) = 0) :
 polySeriesEval U tuttePolyU = evalAt z tuttePolyV := by
 let phi : CatPS →+* SeriesFrac := fracQ.comp (polySeriesEval U)
 let psi : CatPS →+* SeriesFrac := fracQ.comp (evalAt z)
 have hpX : phi catX = fracQ PowerSeries.X := by simp only [phi,RingHom.comp_apply,catX,polySeriesEval_X]
 have hpU : phi catU = fracQ U := by simp only [phi,RingHom.comp_apply,catU,polySeriesEval_C,Polynomial.eval₂_X]
 have hsX : psi catX = fracQ PowerSeries.X := by simp only [psi,RingHom.comp_apply,evalAt_X]
 have hsU : psi catU = fracQ (PowerSeries.C z) := by simp only [psi,RingHom.comp_apply,evalAt_U]
 have hfeq : psi (embedQ ftotal) = phi (embedQ ftotal) := by
  simp only [phi,psi,RingHom.comp_apply,evalAt_embed,embedQ,polySeriesEval_embed]
 have hK : invariantKernel (phi catX) (phi catU) (psi catU) = 0 := by
  rw [hpX,hpU,hsU]
  simpa only [invariantKernel,map_add,map_sub,map_mul,map_one,map_zero] using congrArg fracQ hk
 have hKE : polySeriesEval U (kernelPS (Polynomial.X : Polynomial ℚ) (Polynomial.C z)) = 0 := by
  simpa only [kernelPS,map_add,map_sub,map_mul,map_one,polySeriesEval_X,polySeriesEval_C,
   Polynomial.eval₂_X,Polynomial.eval₂_C,invariantKernel] using hk
 have hh := congrArg (polySeriesEval U) (GF_kernel (Polynomial.X : Polynomial ℚ) (Polynomial.C z))
 simp only [map_mul,hKE,zero_mul,map_add,map_sub,map_pow,map_one,polySeriesEval_X,
  polySeriesEval_C,Polynomial.eval₂_X,Polynomial.eval₂_C,eval_FPS_1_C] at hh
 have hF : phi catX*(1-phi catU)*(psi catU-phi catU)+
   phi catX*phi catU*(1+phi catX*(psi catU-1))*(psi catU-phi catU)*psi Gcat-
   phi catX*(phi catU)^2*(1-phi catU)*phi Dcat = 0 := by
  rw [hpX,hpU,hsU]
  simpa only [phi,psi,RingHom.comp_apply,evalAt_G,Dcat,map_add,map_sub,map_mul,map_pow,
   map_one,map_zero] using (congrArg fracQ hh).symm
 have hu : phi catU  ≠  0 := by
  rw [hpU]
  exact fracQ_ne (series_ne_of_const (by rw [hc]; norm_num))
 have hv : psi catU  ≠  0 := by
  rw [hsU]
  exact fracQ_ne (series_ne_of_const (by simpa using hz0))
 have hv1 : psi catU-1  ≠  0 := by
  rw [hsU]
  have hn : (PowerSeries.C z-1 : PowerSeries ℚ)  ≠  0 := by
   apply series_ne_of_const
   simpa only [map_sub,PowerSeries.constantCoeff_C,map_one] using sub_ne_zero.mpr hz1
  simpa only [map_sub,map_one] using fracQ_ne hn
 have h := paired_tutte_images phi psi (hsX.trans hpX.symm) hfeq
  (by simpa only [hpX] using fracQ_X_ne) hu hv hv1
  (by simpa only [hpX,hsU] using fracQ_base_ne (PowerSeries.C z)) hK hF
 exact fracQ_inj h

end
end U1Ascent201

namespace U1Ascent201
noncomputable section
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutte_V_branch (z : ℚ) (hz0 : z  ≠  0) (hz1 : z  ≠  1) (V : PowerSeries ℚ)
 (hc : PowerSeries.constantCoeff V = z)
 (hk : invariantKernel PowerSeries.X (PowerSeries.C z) V = 0) :
 polySeriesEval V tuttePolyV = evalAt z tuttePolyU := by
 let phi : CatPS →+* SeriesFrac := fracQ.comp (evalAt z)
 let psi : CatPS →+* SeriesFrac := fracQ.comp (polySeriesEval V)
 have hpX : phi catX = fracQ PowerSeries.X := by simp only [phi,RingHom.comp_apply,evalAt_X]
 have hpU : phi catU = fracQ (PowerSeries.C z) := by simp only [phi,RingHom.comp_apply,evalAt_U]
 have hsX : psi catX = fracQ PowerSeries.X := by simp only [psi,RingHom.comp_apply,catX,polySeriesEval_X]
 have hsU : psi catU = fracQ V := by simp only [psi,RingHom.comp_apply,catU,polySeriesEval_C,Polynomial.eval₂_X]
 have hfeq : psi (embedQ ftotal) = phi (embedQ ftotal) := by
  simp only [phi,psi,RingHom.comp_apply,evalAt_embed,embedQ,polySeriesEval_embed]
 have hK : invariantKernel (phi catX) (phi catU) (psi catU) = 0 := by
  rw [hpX,hpU,hsU]
  simpa only [invariantKernel,map_add,map_sub,map_mul,map_one,map_zero] using congrArg fracQ hk
 have hKE : polySeriesEval V (kernelPS (Polynomial.C z) (Polynomial.X : Polynomial ℚ)) = 0 := by
  simpa only [kernelPS,map_add,map_sub,map_mul,map_one,polySeriesEval_X,polySeriesEval_C,
   Polynomial.eval₂_X,Polynomial.eval₂_C,invariantKernel] using hk
 have hh := congrArg (polySeriesEval V) (GF_kernel (Polynomial.C z) (Polynomial.X : Polynomial ℚ))
 simp only [map_mul,hKE,zero_mul,map_add,map_sub,map_pow,map_one,polySeriesEval_X,
  polySeriesEval_C,Polynomial.eval₂_X,Polynomial.eval₂_C,eval_FPS_C_C] at hh
 have hF : phi catX*(1-phi catU)*(psi catU-phi catU)+
   phi catX*phi catU*(1+phi catX*(psi catU-1))*(psi catU-phi catU)*psi Gcat-
   phi catX*(phi catU)^2*(1-phi catU)*phi Dcat = 0 := by
  rw [hpX,hpU,hsU]
  simpa only [phi,psi,RingHom.comp_apply,evalAt_D,Gcat,map_add,map_sub,map_mul,map_pow,
   map_one,map_zero] using (congrArg fracQ hh).symm
 have hu : phi catU  ≠  0 := by
  rw [hpU]
  exact fracQ_ne (series_ne_of_const (by simpa using hz0))
 have hv : psi catU  ≠  0 := by
  rw [hsU]
  exact fracQ_ne (series_ne_of_const (by rw [hc]; exact hz0))
 have hv1 : psi catU-1  ≠  0 := by
  rw [hsU]
  have hn : (V-1 : PowerSeries ℚ)  ≠  0 := by
   apply series_ne_of_const
   simpa only [map_sub,hc,map_one] using sub_ne_zero.mpr hz1
  simpa only [map_sub,map_one] using fracQ_ne hn
 have h := paired_tutte_images phi psi (hsX.trans hpX.symm) hfeq
  (by simpa only [hpX] using fracQ_X_ne) hu hv hv1
  (by simpa only [hpX,hsU] using fracQ_base_ne V) hK hF
 exact (fracQ_inj h).symm
end
end U1Ascent201


namespace U1Ascent201
noncomputable section

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
abbrev QPS := PowerSeries ℚ

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def criticalH : Polynomial QPS :=
  Polynomial.X^3+(Polynomial.C PowerSeries.X*Polynomial.X^2+
    Polynomial.C (PowerSeries.X^4-1)*Polynomial.X+
    Polynomial.C (PowerSeries.X*(1-PowerSeries.X^2)^2))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def criticalH_monic : criticalH.Monic := by
  unfold criticalH
  apply Polynomial.monic_X_pow_add
  compute_degree <;> norm_num

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def criticalH_root_lift (eps : ℚ) (heps : eps^2 = 1) :
    ∃ z : QPS, criticalH.IsRoot z ∧ PowerSeries.constantCoeff z = eps := by
  let I : Ideal QPS := Ideal.span {PowerSeries.X}
  haveI : HenselianRing QPS I := inferInstance
  have heval : criticalH.eval (PowerSeries.C eps)  ∈  I := by
    change criticalH.eval (PowerSeries.C eps)  ∈  Ideal.span {PowerSeries.X}
    rw [Ideal.mem_span_singleton,PowerSeries.X_dvd_iff]
    have he : eps^3-eps = 0 := by
      calc
        eps^3-eps = eps*(eps^2-1) := by ring
        _ = 0 := by rw [heps]; ring
    simpa [criticalH,sub_eq_add_neg] using he
  have hder : IsUnit (criticalH.derivative.eval (PowerSeries.C eps)) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    have hc : PowerSeries.constantCoeff (criticalH.derivative.eval (PowerSeries.C eps)) = 2 := by
      simp [criticalH,Polynomial.derivative_mul,Polynomial.derivative_pow,heps,map_ofNat]
      norm_num
    rw [hc]
    norm_num
  obtain ⟨z,hz,hcong⟩ := HenselianRing.is_henselian (I := I) criticalH
    criticalH_monic (PowerSeries.C eps) heval (hder.map (Ideal.Quotient.mk I))
  refine ⟨z,hz,?_⟩
  change z-PowerSeries.C eps  ∈  Ideal.span {PowerSeries.X} at hcong
  rw [Ideal.mem_span_singleton,PowerSeries.X_dvd_iff] at hcong
  simpa only [map_sub,PowerSeries.constantCoeff_C,sub_eq_zero] using hcong

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def criticalH_two_roots : ∃ zp zm : QPS,
    criticalH.IsRoot zp ∧ PowerSeries.constantCoeff zp = 1 ∧
    criticalH.IsRoot zm ∧ PowerSeries.constantCoeff zm = (-1) := by
  obtain ⟨zp,hp,hpc⟩ := criticalH_root_lift 1 (by norm_num)
  obtain ⟨zm,hm,hmc⟩ := criticalH_root_lift (-1) (by norm_num)
  exact ⟨zp,zm,hp,hpc,hm,hmc⟩



set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def lift_monic_series_root (p : Polynomial QPS) (hp : p.Monic) (c : ℚ)
    (hv : PowerSeries.constantCoeff (p.eval (PowerSeries.C c)) = 0)
    (hd : PowerSeries.constantCoeff (p.derivative.eval (PowerSeries.C c)) ≠ 0) :
    ∃ z : QPS, p.IsRoot z ∧ PowerSeries.constantCoeff z = c := by
  let I : Ideal QPS := Ideal.span {PowerSeries.X}
  haveI : HenselianRing QPS I := inferInstance
  have hi : p.eval (PowerSeries.C c) ∈ I := by
    change p.eval (PowerSeries.C c) ∈ Ideal.span {PowerSeries.X}
    rw [Ideal.mem_span_singleton,PowerSeries.X_dvd_iff]
    exact hv
  have hu : IsUnit (p.derivative.eval (PowerSeries.C c)) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hd)
  obtain ⟨z,hz,hc⟩ := HenselianRing.is_henselian (I := I) p hp (PowerSeries.C c)
    hi (hu.map (Ideal.Quotient.mk I))
  refine ⟨z,hz,?_⟩
  change z-PowerSeries.C c ∈ Ideal.span {PowerSeries.X} at hc
  rw [Ideal.mem_span_singleton,PowerSeries.X_dvd_iff] at hc
  simpa only [map_sub,PowerSeries.constantCoeff_C,sub_eq_zero] using hc



set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def kernelPoly {R : Type*} [CommRing R] (x u v : R) : R :=
  (1-x)*(1-u)*(v-u)+x*u*(1+x*(v-1))*(v-u)-x*u*v*(1-u)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def kernelPoly_expanded {R : Type*} [CommRing R] (x u v : R) :
    kernelPoly x u v = (1-x)*(1-x+x*v)*u^2+
      (-(1-x)-(1-x+x^2)*v+x^2*v^2)*u+(1-x)*v := by
  unfold kernelPoly
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def kernelU_root (z : ℚ) (hz1 : z ≠ 1) :
    ∃ U : QPS, kernelPoly PowerSeries.X U (PowerSeries.C z) = 0 ∧
      PowerSeries.constantCoeff U = 1 := by
  let a : QPS := 1-PowerSeries.X
  let b : QPS := 1-PowerSeries.X+PowerSeries.X^2
  let v : QPS := PowerSeries.C z
  let AU : QPS := a*(a+PowerSeries.X*v)
  let BU : QPS := -a-b*v+PowerSeries.X^2*v^2
  let CU : QPS := a*v
  have ha : IsUnit AU := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    have hc : PowerSeries.constantCoeff AU = 1 := by simp [AU,a,v]
    rw [hc]
    exact isUnit_one
  obtain ⟨au,hau⟩ := ha
  let i : QPS := ↑au⁻¹
  have hAi : AU*i = 1 := by
    rw [← hau]
    simp [i]
  have hi0 : PowerSeries.constantCoeff i = 1 := by
    have hh := congrArg PowerSeries.constantCoeff hAi
    simpa [AU,a,v] using hh
  let p : Polynomial QPS := Polynomial.X^2+
    (Polynomial.C (i*BU)*Polynomial.X+Polynomial.C (i*CU))
  have hp : p.Monic := by
    dsimp [p]
    apply Polynomial.monic_X_pow_add
    compute_degree <;> norm_num
  have hv : PowerSeries.constantCoeff (p.eval (PowerSeries.C 1)) = 0 := by
    simp [p,BU,CU,a,b,v,hi0] <;> ring
  have hd : PowerSeries.constantCoeff (p.derivative.eval (PowerSeries.C 1)) ≠ 0 := by
    have hh : PowerSeries.constantCoeff (p.derivative.eval (PowerSeries.C 1)) = 1-z := by
      simp [p,Polynomial.derivative_mul,Polynomial.derivative_pow,BU,CU,a,b,v,hi0,map_ofNat] <;> ring
    rw [hh]
    exact sub_ne_zero.mpr (Ne.symm hz1)
  obtain ⟨U,hU,hc⟩ := lift_monic_series_root p hp 1 hv hd
  refine ⟨U,?_,hc⟩
  change p.eval U = 0 at hU
  have he : AU*p.eval U = kernelPoly PowerSeries.X U v := by
    simp only [p,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_C]
    rw [kernelPoly_expanded]
    change AU*(U^2+(i*BU*U+i*CU)) = AU*U^2+BU*U+CU
    linear_combination (BU*U+CU)*hAi
  rw [hU,mul_zero] at he
  exact he.symm



set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def kernelPoly_asv {R : Type*} [CommRing R] (x u v : R) :
    kernelPoly x u v = (x^2*u)*v^2+
      ((1-x)-(1-x+x^2)*u+x*(1-x)*u^2)*v+(1-x)*u*((1-x)*u-1) := by
  unfold kernelPoly
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def reverse_quadratic_root {R : Type*} [CommRing R] (a b c w v : R)
    (h : c*w^2+b*w+a = 0) (hi : w*v = 1) : a*v^2+b*v+c = 0 := by
  linear_combination v^2*h-(c*(w*v+1)+b*v)*hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def kernelV_root (z : ℚ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    ∃ V : QPS, kernelPoly PowerSeries.X (PowerSeries.C z) V = 0 ∧
      PowerSeries.constantCoeff V = z := by
  let a : QPS := 1-PowerSeries.X
  let b : QPS := 1-PowerSeries.X+PowerSeries.X^2
  let Z : QPS := PowerSeries.C z
  let AV : QPS := PowerSeries.X^2*Z
  let BV : QPS := a-b*Z+PowerSeries.X*a*Z^2
  let CV : QPS := a*Z*(a*Z-1)
  have hc0 : PowerSeries.constantCoeff CV = z*(z-1) := by simp [CV,a,Z]
  have hn : z*(z-1) ≠ 0 := mul_ne_zero hz0 (sub_ne_zero.mpr hz1)
  have hu : IsUnit CV := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [hc0]
    exact isUnit_iff_ne_zero.mpr hn
  obtain ⟨cu,hcu⟩ := hu
  let i : QPS := ↑cu⁻¹
  have hCi : CV*i = 1 := by
    rw [← hcu]
    simp [i]
  have hi0 : PowerSeries.constantCoeff i = 1/(z*(z-1)) := by
    have hh := congrArg PowerSeries.constantCoeff hCi
    simp only [map_mul,map_one,hc0] at hh
    apply (eq_div_iff hn).mpr
    simpa only [mul_comm] using hh
  let p : Polynomial QPS := Polynomial.X^2+
    (Polynomial.C (i*BV)*Polynomial.X+Polynomial.C (i*AV))
  have hp : p.Monic := by
    dsimp [p]
    apply Polynomial.monic_X_pow_add
    compute_degree <;> norm_num
  have hv : PowerSeries.constantCoeff (p.eval (PowerSeries.C (1/z))) = 0 := by
    simp [p,AV,BV,CV,a,b,Z,hi0]
    field_simp [hz0,sub_ne_zero.mpr hz1]
    ring
  have hd : PowerSeries.constantCoeff (p.derivative.eval (PowerSeries.C (1/z))) ≠ 0 := by
    have hh : PowerSeries.constantCoeff (p.derivative.eval (PowerSeries.C (1/z))) = 1/z := by
      simp [p,Polynomial.derivative_mul,Polynomial.derivative_pow,AV,BV,CV,a,b,Z,hi0,map_ofNat]
      field_simp [hz0,sub_ne_zero.mpr hz1]
      ring
    rw [hh]
    exact one_div_ne_zero hz0
  obtain ⟨W,hW,hcW⟩ := lift_monic_series_root p hp (1/z) hv hd
  have hWunit : IsUnit W := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [hcW]
    exact isUnit_iff_ne_zero.mpr (one_div_ne_zero hz0)
  obtain ⟨wu,hwu⟩ := hWunit
  let V : QPS := ↑wu⁻¹
  have hWV : W*V = 1 := by
    rw [← hwu]
    simp [V]
  have hcV : PowerSeries.constantCoeff V = z := by
    have hh := congrArg PowerSeries.constantCoeff hWV
    simp only [map_mul,map_one,hcW] at hh
    field_simp [hz0] at hh
    exact hh
  refine ⟨V,?_,hcV⟩
  change p.eval W = 0 at hW
  have he : CV*p.eval W = CV*W^2+BV*W+AV := by
    simp only [p,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_C]
    linear_combination (BV*W+AV)*hCi
  rw [hW,mul_zero] at he
  have hr := reverse_quadratic_root AV BV CV W V he.symm hWV
  rw [kernelPoly_asv]
  change AV*V^2+BV*V+CV = 0
  exact hr

end
end U1Ascent201
namespace U1Ascent201
noncomputable section
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutte_polynomial_constant : ∃ B : PowerSeries ℚ,
 tuttePolyU = embedQ B ∧ tuttePolyV = embedQ B := by
 classical
 have hex : ∀ z : ℚ, ∃ U V : PowerSeries ℚ, ∀ hz0 : z  ≠  0, ∀ hz1 : z  ≠  1,
   PowerSeries.constantCoeff U = 1 ∧ PowerSeries.constantCoeff V = z ∧
   invariantKernel PowerSeries.X U (PowerSeries.C z) = 0 ∧
   invariantKernel PowerSeries.X (PowerSeries.C z) V = 0 := by
  intro z
  by_cases h0 : z = 0
  · refine ⟨0,0,?_⟩
    intro hn _
    exact (hn h0).elim
  by_cases h1 : z = 1
  · refine ⟨0,0,?_⟩
    intro _ hn
    exact (hn h1).elim
  obtain ⟨U,hU,hUc⟩ := kernelU_root z h1
  obtain ⟨V,hV,hVc⟩ := kernelV_root z h0 h1
  exact ⟨U,V,fun _ _ => ⟨hUc,hVc,hU,hV⟩⟩
 choose U V h using hex
 have hinv := branch_series_invariant tuttePolyU tuttePolyV U V
  (fun z hz0 hz1 => (h z hz0 hz1).1)
  (fun z hz0 hz1 => (h z hz0 hz1).2.1)
  (fun z hz0 hz1 => tutte_U_branch z hz0 hz1 (U z) (h z hz0 hz1).1 (h z hz0 hz1).2.2.1)
  (fun z hz0 hz1 => tutte_V_branch z hz0 hz1 (V z) (h z hz0 hz1).2.1 (h z hz0 hz1).2.2.2)
 refine ⟨evalAt 1 tuttePolyU,?_,?_⟩
 · apply PowerSeries.ext
   intro n
   simpa only [embedQ,evalAt,PowerSeries.coeff_map,Polynomial.coe_evalRingHom] using (hinv n).1
 · apply PowerSeries.ext
   intro n
   simpa only [embedQ,evalAt,PowerSeries.coeff_map,Polynomial.coe_evalRingHom] using
    (hinv n).2.trans (hinv n).1
end
end U1Ascent201

namespace U1Ascent201
section
variable {R : Type*} [CommRing R]

end
end U1Ascent201

namespace U1Ascent201
noncomputable section

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def criticalH_root_inverse (eps : ℚ) (heps : eps^2 = 1) :
    ∃ z w : QPS, criticalH.IsRoot z ∧ z*w = 1 ∧ PowerSeries.constantCoeff w = eps := by
  obtain ⟨z,hz,hc⟩ := criticalH_root_lift eps heps
  have hu : IsUnit z := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [hc]
    apply isUnit_iff_ne_zero.mpr
    intro he
    rw [he] at heps
    norm_num at heps
  obtain ⟨zu,hzu⟩ := hu
  let w : QPS := ↑zu⁻¹
  have hw : z*w = 1 := by
    rw [← hzu]
    simp [w]
  refine ⟨z,w,hz,hw,?_⟩
  have hv : eps*PowerSeries.constantCoeff w = 1 := by
    have hh := congrArg PowerSeries.constantCoeff hw
    simpa only [map_mul,hc,map_one] using hh
  calc
    PowerSeries.constantCoeff w = eps^2*PowerSeries.constantCoeff w := by rw [heps]; ring
    _ = eps*(eps*PowerSeries.constantCoeff w) := by ring
    _ = eps := by rw [hv]; ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def criticalB3 {R : Type*} [CommRing R] (x u : R) : R :=
  u^3*x^2-2*u^3*x+u^3-2*u^2*x^2+6*u^2*x-4*u^2+u*x^2-5*u*x+5*u+2*x-2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def criticalHvalue {R : Type*} [CommRing R] (t z : R) : R :=
  z^3+t*z^2+(t^4-1)*z+t*(1-t^2)^2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def criticalB3_certificate {R : Type*} [CommRing R] (t z w : R) :
    criticalB3 (t^2) (1+t*w) = t^2*w^3*criticalHvalue t z+
      t^2*(1-w*z)*(1+w*z+(w*z)^2+t*w*(1+w*z)+(t^4-1)*w^2) := by
  unfold criticalB3 criticalHvalue
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def criticalB3_root_lift (eps : ℚ) (heps : eps^2 = 1) :
    ∃ u : QPS, criticalB3 (PowerSeries.X^2) u = 0 ∧
      PowerSeries.constantCoeff u = 1 ∧ PowerSeries.coeff 1 u = eps := by
  obtain ⟨z,w,hz,hw,hc⟩ := criticalH_root_inverse eps heps
  have hh : criticalHvalue (PowerSeries.X : QPS) z = 0 := by
    change criticalH.eval z = 0 at hz
    simpa [criticalH,criticalHvalue,add_assoc] using hz
  refine ⟨1+PowerSeries.X*w,?_,?_,?_⟩
  · rw [criticalB3_certificate,hh,mul_zero]
    have hw' : w*z = 1 := by simpa only [mul_comm] using hw
    simp [hw']
  · simp
  · simpa [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_zero_eq_constantCoeff_apply] using hc

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def criticalB3_two_roots : ∃ up um : QPS,
    criticalB3 (PowerSeries.X^2) up = 0 ∧ PowerSeries.constantCoeff up = 1 ∧
      PowerSeries.coeff 1 up = 1 ∧
    criticalB3 (PowerSeries.X^2) um = 0 ∧ PowerSeries.constantCoeff um = 1 ∧
      PowerSeries.coeff 1 um = (-1) := by
  obtain ⟨up,hp,hp0,hp1⟩ := criticalB3_root_lift 1 (by norm_num)
  obtain ⟨um,hm,hm0,hm1⟩ := criticalB3_root_lift (-1) (by norm_num)
  exact ⟨up,um,hp,hp0,hp1,hm,hm0,hm1⟩

end
end U1Ascent201

namespace U1Ascent201
noncomputable section

local instance : UniformSpace ℚ := ⊥
local instance : UniformSpace (Polynomial ℚ) := ⊥
open scoped PowerSeries.WithPiTopology

end
end U1Ascent201


namespace U1Ascent201
noncomputable section
variable {R : Type*} [CommRing R] [Algebra ℚ R]
variable (phi : Polynomial ℚ →+* PowerSeries R)
variable (E : PowerSeries (Polynomial ℚ) →+* PowerSeries R)
variable (hphi : ∀ c : ℚ, phi (Polynomial.C c) = PowerSeries.C (algebraMap ℚ R c))
variable (hEC : ∀ p : Polynomial ℚ, E (PowerSeries.C p) = phi p)
variable (hEX : E PowerSeries.X = PowerSeries.X)

include hphi
end
end U1Ascent201

namespace U1Ascent201
noncomputable section

end
end U1Ascent201
namespace U1Ascent201
noncomputable section
end
end U1Ascent201

namespace U1Ascent201
section
variable {R S : Type*} [CommRing R] [CommRing S]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def map_tutteUNum (phi : R →+* S) (x u : R) :
 phi (tutteUNum x u) = tutteUNum (phi x) (phi u) := by
 simp only [tutteUNum,map_add,map_sub,map_mul,map_neg,map_pow,map_one,map_ofNat,map_zero]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def map_tutteUDen (phi : R →+* S) (x u : R) :
 phi (tutteUDen x u) = tutteUDen (phi x) (phi u) := by
 simp only [tutteUDen,map_add,map_sub,map_mul,map_neg,map_pow,map_one,map_ofNat,map_zero]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def map_tutteINum (phi : R →+* S) (x u D : R) :
 phi (tutteINum x u D) = tutteINum (phi x) (phi u) (phi D) := by
 simp only [tutteINum,map_add,map_sub,map_mul,map_neg,map_pow,map_one,map_ofNat,map_zero]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def map_tutteIDen (phi : R →+* S) (x u : R) :
 phi (tutteIDen x u) = tutteIDen (phi x) (phi u) := by
 simp only [tutteIDen,map_add,map_sub,map_mul,map_neg,map_pow,map_one,map_ofNat,map_zero]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def map_tutteINumD (phi : R →+* S) (x u D e : R) :
 phi (tutteINumD x u D e) = tutteINumD (phi x) (phi u) (phi D) (phi e) := by
 simp only [tutteINumD,map_add,map_sub,map_mul,map_neg,map_pow,map_one,map_ofNat,map_zero]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def map_tutteIDenD (phi : R →+* S) (x u : R) :
 phi (tutteIDenD x u) = tutteIDenD (phi x) (phi u) := by
 simp only [tutteIDenD,map_add,map_sub,map_mul,map_neg,map_pow,map_one,map_ofNat,map_zero]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def map_tutteUNumD (phi : R →+* S) (x u : R) :
 phi (tutteUNumD x u) = tutteUNumD (phi x) (phi u) := by
 simp only [tutteUNumD,map_add,map_sub,map_mul,map_neg,map_pow,map_one,map_ofNat,map_zero]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def map_tutteUDenD (phi : R →+* S) (x u : R) :
 phi (tutteUDenD x u) = tutteUDenD (phi x) (phi u) := by
 simp only [tutteUDenD,map_add,map_sub,map_mul,map_neg,map_pow,map_one,map_ofNat,map_zero]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def map_criticalUNumReduced (phi : R →+* S) (t w : R) :
 phi (criticalUNumReduced t w) = criticalUNumReduced (phi t) (phi w) := by
 simp only [criticalUNumReduced,map_add,map_sub,map_mul,map_neg,map_pow,map_one,map_ofNat,map_zero]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def map_criticalUDenReduced (phi : R →+* S) (t w : R) :
 phi (criticalUDenReduced t w) = criticalUDenReduced (phi t) (phi w) := by
 simp only [criticalUDenReduced,map_add,map_sub,map_mul,map_neg,map_pow,map_one,map_ofNat,map_zero]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def map_criticalICrossReduced (phi : R →+* S) (t w D e : R) :
 phi (criticalICrossReduced t w D e) = criticalICrossReduced (phi t) (phi w) (phi D) (phi e) := by
 simp only [criticalICrossReduced,map_add,map_sub,map_mul,map_neg,map_pow,map_one,map_ofNat,map_zero]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def map_criticalFactor (phi : R →+* S) (x u : R) :
 phi (criticalFactor x u) = criticalFactor (phi x) (phi u) := by
 simp only [criticalFactor,map_add,map_sub,map_mul,map_neg,map_pow,map_one,map_ofNat,map_zero]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def map_countCubic (phi : R →+* S) (x C : R) :
 phi (countCubic x C) = countCubic (phi x) (phi C) := by
 simp only [countCubic,map_add,map_sub,map_mul,map_neg,map_pow,map_one,map_ofNat,map_zero]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def map_criticalTrace (phi : R →+* S) (x : R) :
 phi (criticalTrace x) = criticalTrace (phi x) := by
 simp only [criticalTrace,map_add,map_sub,map_mul,map_neg,map_pow,map_one,map_ofNat,map_zero]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def map_criticalE2 (phi : R →+* S) (x : R) :
 phi (criticalE2 x) = criticalE2 (phi x) := by
 simp only [criticalE2,map_add,map_sub,map_mul,map_neg,map_pow,map_one,map_ofNat,map_zero]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def map_criticalDet (phi : R →+* S) (x : R) :
 phi (criticalDet x) = criticalDet (phi x) := by
 simp only [criticalDet,map_add,map_sub,map_mul,map_neg,map_pow,map_one,map_ofNat,map_zero]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def map_criticalValue (phi : R →+* S) (x z : R) :
 phi (criticalValue x z) = criticalValue (phi x) (phi z) := by
 simp only [criticalValue,map_add,map_sub,map_mul,map_neg,map_pow,map_one,map_ofNat,map_zero,
  map_criticalTrace,map_criticalE2,map_criticalDet]

end
noncomputable section
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
abbrev QCFrac := FractionRing QPS
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
abbrev qFrac : QPS →+* QCFrac := algebraMap _ _
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def qFrac_inj : Function.Injective qFrac := IsFractionRing.injective _ _
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def qFrac_ne {S : QPS} (h : S  ≠  0) : qFrac S  ≠  0 := by
 intro he
 apply h
 apply qFrac_inj
 simpa only [map_zero] using he
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def qps_ne_const {S : QPS} (h : PowerSeries.constantCoeff S  ≠  0) : S  ≠  0 := by
 intro he
 apply h
 simp only [he,map_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def qpsX_ne : (PowerSeries.X : QPS)  ≠  0 := by
 intro he
 have hh := congrArg (PowerSeries.coeff 1) he
 simpa using hh

section
local instance : Algebra (Polynomial ℚ) (PowerSeries (Polynomial ℚ)) := MvPowerSeries.instAlgebra
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
abbrev squareQ : QPS →+* QPS := (PowerSeries.expand 2 (by decide)).toRingHom
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def squareQ_X : squareQ (PowerSeries.X : QPS) = PowerSeries.X^2 := by
 change PowerSeries.expand 2 (by decide) PowerSeries.X = PowerSeries.X^2
 exact PowerSeries.expand_X 2 (by decide)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def squareQ_coeff (n : ℕ) (S : QPS) : PowerSeries.coeff (2*n) (squareQ S) = PowerSeries.coeff n S := by
 change PowerSeries.coeff (2*n) (PowerSeries.expand 2 (by decide) S) = PowerSeries.coeff n S
 exact PowerSeries.coeff_expand_mul 2 (by decide) S n
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
noncomputable def criticalEval (w : QPS) : PowerSeries (Polynomial ℚ) →+* QPS :=
 (polySeriesEval (1+PowerSeries.X*w)).comp (PowerSeries.expand 2 (by decide)).toRingHom
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def criticalEval_X (w : QPS) : criticalEval w PowerSeries.X = PowerSeries.X^2 := by
 change polySeriesEval _ (PowerSeries.expand 2 (by decide) PowerSeries.X) = _
 rw [PowerSeries.expand_X,map_pow,polySeriesEval_X]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def criticalEval_U (w : QPS) : criticalEval w (PowerSeries.C Polynomial.X) = 1+PowerSeries.X*w := by
 change polySeriesEval _ (PowerSeries.expand 2 (by decide) (PowerSeries.C Polynomial.X)) = _
 rw [PowerSeries.expand_C,polySeriesEval_C,Polynomial.eval₂_X]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def criticalEval_embed (w S : QPS) : criticalEval w (S.map Polynomial.C) = squareQ S := by
 change polySeriesEval _ (PowerSeries.expand 2 (by decide) (S.map Polynomial.C)) = _
 rw [← PowerSeries.map_expand,polySeriesEval_embed]
 rfl
end

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def critical_param_root (eps : ℚ) (heps : eps^2 = 1) :
 ∃ w : QPS, criticalFactor (PowerSeries.X^2) (1+PowerSeries.X*w) = 0 ∧
 PowerSeries.constantCoeff w = eps := by
 obtain ⟨z,w,hz,hw,hc⟩ := criticalH_root_inverse eps heps
 have hh : criticalHvalue (PowerSeries.X : QPS) z = 0 := by
  change criticalH.eval z = 0 at hz
  simpa [criticalH,criticalHvalue,add_assoc] using hz
 refine ⟨w,?_,hc⟩
 change criticalB3 (PowerSeries.X^2) (1+PowerSeries.X*w) = 0
 rw [criticalB3_certificate,hh,mul_zero]
 have hw' : w*z = 1 := by simpa only [mul_comm] using hw
 simp [hw']

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def critical_denominators (w : QPS) (eps : ℚ) (hc : PowerSeries.constantCoeff w = eps) (he : eps  ≠  0) :
 tutteIDen (PowerSeries.X^2) (1+PowerSeries.X*w)  ≠  0 ∧
 tutteUDen (PowerSeries.X^2) (1+PowerSeries.X*w)  ≠  0 := by
 have hu : (1+PowerSeries.X*w : QPS)  ≠  0 := by apply qps_ne_const; simp
 have hw : w  ≠  0 := qps_ne_const (by rw [hc]; exact he)
 have hr : (-w+PowerSeries.X+PowerSeries.X^2*w : QPS)  ≠  0 := by
  apply qps_ne_const
  simpa [hc] using neg_ne_zero.mpr he
 have ha : (1-(1-PowerSeries.X^2)*(1+PowerSeries.X*w) : QPS)  ≠  0 := by
  have hh : (1-(1-PowerSeries.X^2)*(1+PowerSeries.X*w) : QPS) = 
   PowerSeries.X*(-w+PowerSeries.X+PowerSeries.X^2*w) := by ring
  rw [hh]
  exact mul_ne_zero qpsX_ne hr
 constructor
 · have hd : tutteIDen (PowerSeries.X^2) (1+PowerSeries.X*w) = 
   (1+PowerSeries.X*w)^2*(1-(1-PowerSeries.X^2)*(1+PowerSeries.X*w)) := by
    unfold tutteIDen
    ring
   rw [hd]
   exact mul_ne_zero (pow_ne_zero 2 hu) ha
 · rw [critical_UDen_rescale]
   apply mul_ne_zero (pow_ne_zero 3 qpsX_ne)
   apply qps_ne_const
   rw [map_criticalUDenReduced,PowerSeries.constantCoeff_X,hc,critical_UDenReduced_zero]
   exact neg_ne_zero.mpr (pow_ne_zero 3 he)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def critical_Icross_ne (w D e : QPS) (eps : ℚ) (hc : PowerSeries.constantCoeff w = eps)
 (he : eps^2 = 1) :
 tutteINumD (PowerSeries.X^2) (1+PowerSeries.X*w) D e*
 tutteIDen (PowerSeries.X^2) (1+PowerSeries.X*w)-
 tutteINum (PowerSeries.X^2) (1+PowerSeries.X*w) D*
 tutteIDenD (PowerSeries.X^2) (1+PowerSeries.X*w)  ≠  0 := by
 rw [critical_ICross_rescale]
 apply mul_ne_zero (pow_ne_zero 2 qpsX_ne)
 apply qps_ne_const
 rw [map_criticalICrossReduced,PowerSeries.constantCoeff_X,hc,critical_ICrossReduced_zero,he]
 norm_num

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def critical_Q_values_distinct (wp wm : QPS)
 (hp : PowerSeries.constantCoeff wp = 1) (hm : PowerSeries.constantCoeff wm = (-1)) :
 qFrac (tutteUNum (PowerSeries.X^2) (1+PowerSeries.X*wp))/
 qFrac (tutteUDen (PowerSeries.X^2) (1+PowerSeries.X*wp))  ≠ 
 qFrac (tutteUNum (PowerSeries.X^2) (1+PowerSeries.X*wm))/
 qFrac (tutteUDen (PowerSeries.X^2) (1+PowerSeries.X*wm)) := by
 have hdp := (critical_denominators wp 1 hp (by norm_num)).2
 have hdm := (critical_denominators wm (-1) hm (by norm_num)).2
 intro he
 have hx := (div_eq_div_iff (qFrac_ne hdp) (qFrac_ne hdm)).mp he
 have hc : tutteUNum (PowerSeries.X^2) (1+PowerSeries.X*wp)*
  tutteUDen (PowerSeries.X^2) (1+PowerSeries.X*wm)-
  tutteUNum (PowerSeries.X^2) (1+PowerSeries.X*wm)*
  tutteUDen (PowerSeries.X^2) (1+PowerSeries.X*wp) = 0 := by
  apply qFrac_inj
  simpa only [map_sub,map_mul,map_zero,sub_eq_zero] using hx
 rw [critical_UNum_rescale,critical_UNum_rescale,critical_UDen_rescale,critical_UDen_rescale] at hc
 have heq : (PowerSeries.X : QPS)^7*(criticalUNumReduced PowerSeries.X wp*
   criticalUDenReduced PowerSeries.X wm-criticalUNumReduced PowerSeries.X wm*
   criticalUDenReduced PowerSeries.X wp) = 0 := by linear_combination hc
 have hh := (mul_eq_zero.mp heq).resolve_left (pow_ne_zero 7 qpsX_ne)
 have hz := congrArg PowerSeries.constantCoeff hh
 simp only [map_sub,map_mul,map_criticalUNumReduced,map_criticalUDenReduced,
  PowerSeries.constantCoeff_X,hp,hm,critical_UNumReduced_zero,critical_UDenReduced_zero,map_zero] at hz
 norm_num at hz
end
end U1Ascent201

namespace U1Ascent201
noncomputable section
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
abbrev CPS := PowerSeries (Polynomial ℚ)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def catalyticD (P : CPS) : CPS := PowerSeries.mk (fun n => Polynomial.derivative (PowerSeries.coeff n P))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def catalyticD_add (P Q : CPS) : catalyticD (P+Q) = catalyticD P+catalyticD Q := by
 apply PowerSeries.ext
 intro n
 simp [catalyticD]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def catalyticD_mul (P Q : CPS) : catalyticD (P*Q) = P*catalyticD Q+Q*catalyticD P := by
 apply PowerSeries.ext
 intro n
 simp only [catalyticD,PowerSeries.coeff_mk,PowerSeries.coeff_mul,map_sum,map_add,
  Polynomial.derivative_mul]
 rw [Finset.sum_add_distrib]
 have hh : (∑ j  ∈  Finset.HasAntidiagonal.antidiagonal n,
   Polynomial.derivative (PowerSeries.coeff j.1 P)*PowerSeries.coeff j.2 Q) = 
   ∑ j  ∈  Finset.HasAntidiagonal.antidiagonal n,
   PowerSeries.coeff j.1 Q*Polynomial.derivative (PowerSeries.coeff j.2 P) := by
  calc
   _  =  ∑ j  ∈  Finset.HasAntidiagonal.antidiagonal n,
     PowerSeries.coeff j.2 Q*Polynomial.derivative (PowerSeries.coeff j.1 P) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact mul_comm _ _
   _  =  _ := Finset.Nat.sum_antidiagonal_swap (n := n)
    (f := fun j => PowerSeries.coeff j.1 Q*Polynomial.derivative (PowerSeries.coeff j.2 P))
 rw [hh,add_comm]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def catalyticD_smul (c : ℚ) (P : CPS) : catalyticD (c • P) = c • catalyticD P := by
 apply PowerSeries.ext
 intro n
 simp [catalyticD]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def catalyticDerivation : Derivation ℚ CPS CPS where
 toLinearMap := {
  toFun := catalyticD
  map_add' := catalyticD_add
  map_smul' := catalyticD_smul }
 map_one_eq_zero' := by
  apply PowerSeries.ext
  intro n
  by_cases hn : n = 0 <;> simp [catalyticD,PowerSeries.coeff_one,hn]
 leibniz' := by intro P Q; exact catalyticD_mul P Q

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def catalyticDerivation_X : catalyticDerivation (PowerSeries.X : CPS) = 0 := by
 change catalyticD (PowerSeries.X : CPS) = 0
 apply PowerSeries.ext
 intro n
 by_cases hn : n = 1 <;> simp [catalyticD,PowerSeries.coeff_X,hn]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def catalyticDerivation_U : catalyticDerivation (PowerSeries.C Polynomial.X : CPS) = 1 := by
 change catalyticD (PowerSeries.C Polynomial.X : CPS) = 1
 apply PowerSeries.ext
 intro n
 by_cases hn : n = 0
 · subst n; simp [catalyticDerivation,catalyticD]
 · simp [catalyticDerivation,catalyticD,PowerSeries.coeff_C,hn]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def catalyticDerivation_embed (S : PowerSeries ℚ) : catalyticDerivation (S.map Polynomial.C) = 0 := by
 change catalyticD (S.map Polynomial.C) = 0
 apply PowerSeries.ext
 intro n
 simp [catalyticDerivation,catalyticD]
end
end U1Ascent201
namespace U1Ascent201
section
variable {R : Type*} [CommRing R]

end
end U1Ascent201

namespace U1Ascent201
noncomputable section
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cat_deriv_num_2 : catalyticDerivation (2 : CPS) = 0 := by
 exact catalyticDerivation.map_natCast 2
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cat_deriv_num_3 : catalyticDerivation (3 : CPS) = 0 := by
 exact catalyticDerivation.map_natCast 3
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cat_deriv_num_4 : catalyticDerivation (4 : CPS) = 0 := by
 exact catalyticDerivation.map_natCast 4
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cat_deriv_num_5 : catalyticDerivation (5 : CPS) = 0 := by
 exact catalyticDerivation.map_natCast 5
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cat_deriv_num_8 : catalyticDerivation (8 : CPS) = 0 := by
 exact catalyticDerivation.map_natCast 8
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cat_deriv_num_9 : catalyticDerivation (9 : CPS) = 0 := by
 exact catalyticDerivation.map_natCast 9
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cat_deriv_num_12 : catalyticDerivation (12 : CPS) = 0 := by
 exact catalyticDerivation.map_natCast 12
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cat_deriv_num_16 : catalyticDerivation (16 : CPS) = 0 := by
 exact catalyticDerivation.map_natCast 16
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cat_deriv_num_20 : catalyticDerivation (20 : CPS) = 0 := by
 exact catalyticDerivation.map_natCast 20
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cat_deriv_num_24 : catalyticDerivation (24 : CPS) = 0 := by
 exact catalyticDerivation.map_natCast 24
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cat_deriv_num_28 : catalyticDerivation (28 : CPS) = 0 := by
 exact catalyticDerivation.map_natCast 28
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cat_deriv_num_32 : catalyticDerivation (32 : CPS) = 0 := by
 exact catalyticDerivation.map_natCast 32
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cat_deriv_num_36 : catalyticDerivation (36 : CPS) = 0 := by
 exact catalyticDerivation.map_natCast 36
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cat_deriv_num_40 : catalyticDerivation (40 : CPS) = 0 := by
 exact catalyticDerivation.map_natCast 40
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cat_deriv_num_48 : catalyticDerivation (48 : CPS) = 0 := by
 exact catalyticDerivation.map_natCast 48
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cat_deriv_num_60 : catalyticDerivation (60 : CPS) = 0 := by
 exact catalyticDerivation.map_natCast 60
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cat_deriv_num_64 : catalyticDerivation (64 : CPS) = 0 := by
 exact catalyticDerivation.map_natCast 64
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cat_deriv_num_68 : catalyticDerivation (68 : CPS) = 0 := by
 exact catalyticDerivation.map_natCast 68
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cat_deriv_num_72 : catalyticDerivation (72 : CPS) = 0 := by
 exact catalyticDerivation.map_natCast 72
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cat_deriv_num_80 : catalyticDerivation (80 : CPS) = 0 := by
 exact catalyticDerivation.map_natCast 80
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cat_deriv_num_84 : catalyticDerivation (84 : CPS) = 0 := by
 exact catalyticDerivation.map_natCast 84
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cat_deriv_num_92 : catalyticDerivation (92 : CPS) = 0 := by
 exact catalyticDerivation.map_natCast 92
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cat_deriv_num_108 : catalyticDerivation (108 : CPS) = 0 := by
 exact catalyticDerivation.map_natCast 108
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cat_deriv_num_128 : catalyticDerivation (128 : CPS) = 0 := by
 exact catalyticDerivation.map_natCast 128
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cat_deriv_num_136 : catalyticDerivation (136 : CPS) = 0 := by
 exact catalyticDerivation.map_natCast 136
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cat_deriv_num_192 : catalyticDerivation (192 : CPS) = 0 := by
 exact catalyticDerivation.map_natCast 192
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cat_deriv_num_204 : catalyticDerivation (204 : CPS) = 0 := by
 exact catalyticDerivation.map_natCast 204
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cat_deriv_num_240 : catalyticDerivation (240 : CPS) = 0 := by
 exact catalyticDerivation.map_natCast 240
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cat_deriv_num_276 : catalyticDerivation (276 : CPS) = 0 := by
 exact catalyticDerivation.map_natCast 276
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cat_deriv_num_336 : catalyticDerivation (336 : CPS) = 0 := by
 exact catalyticDerivation.map_natCast 336
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cat_deriv_num_432 : catalyticDerivation (432 : CPS) = 0 := by
 exact catalyticDerivation.map_natCast 432

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cat_deriv_tutteINum (D : CPS) : catalyticDerivation (tutteINum PowerSeries.X (PowerSeries.C Polynomial.X) D) = 
 tutteINumD PowerSeries.X (PowerSeries.C Polynomial.X) D (catalyticDerivation D) := by
 unfold tutteINum tutteINumD
 simp [Derivation.leibniz,Derivation.leibniz_pow,catalyticDerivation_X,catalyticDerivation_U,
  nsmul_eq_mul,smul_eq_mul,
  cat_deriv_num_2,
  cat_deriv_num_3,
  cat_deriv_num_4,
  cat_deriv_num_5,
  cat_deriv_num_8,
  cat_deriv_num_9,
  cat_deriv_num_12,
  cat_deriv_num_16,
  cat_deriv_num_20,
  cat_deriv_num_24,
  cat_deriv_num_28,
  cat_deriv_num_32,
  cat_deriv_num_36,
  cat_deriv_num_40,
  cat_deriv_num_48,
  cat_deriv_num_60,
  cat_deriv_num_64,
  cat_deriv_num_68,
  cat_deriv_num_72,
  cat_deriv_num_80,
  cat_deriv_num_84,
  cat_deriv_num_92,
  cat_deriv_num_108,
  cat_deriv_num_128,
  cat_deriv_num_136,
  cat_deriv_num_192,
  cat_deriv_num_204,
  cat_deriv_num_240,
  cat_deriv_num_276,
  cat_deriv_num_336,
  cat_deriv_num_432]
 <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cat_deriv_tutteIDen : catalyticDerivation (tutteIDen PowerSeries.X (PowerSeries.C Polynomial.X)) = 
 tutteIDenD PowerSeries.X (PowerSeries.C Polynomial.X) := by
 unfold tutteIDen tutteIDenD
 simp [Derivation.leibniz,Derivation.leibniz_pow,catalyticDerivation_X,catalyticDerivation_U,
  nsmul_eq_mul,smul_eq_mul,
  cat_deriv_num_2,
  cat_deriv_num_3,
  cat_deriv_num_4,
  cat_deriv_num_5,
  cat_deriv_num_8,
  cat_deriv_num_9,
  cat_deriv_num_12,
  cat_deriv_num_16,
  cat_deriv_num_20,
  cat_deriv_num_24,
  cat_deriv_num_28,
  cat_deriv_num_32,
  cat_deriv_num_36,
  cat_deriv_num_40,
  cat_deriv_num_48,
  cat_deriv_num_60,
  cat_deriv_num_64,
  cat_deriv_num_68,
  cat_deriv_num_72,
  cat_deriv_num_80,
  cat_deriv_num_84,
  cat_deriv_num_92,
  cat_deriv_num_108,
  cat_deriv_num_128,
  cat_deriv_num_136,
  cat_deriv_num_192,
  cat_deriv_num_204,
  cat_deriv_num_240,
  cat_deriv_num_276,
  cat_deriv_num_336,
  cat_deriv_num_432]
 <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cat_deriv_tutteUNum : catalyticDerivation (tutteUNum PowerSeries.X (PowerSeries.C Polynomial.X)) = 
 tutteUNumD PowerSeries.X (PowerSeries.C Polynomial.X) := by
 unfold tutteUNum tutteUNumD
 simp [Derivation.leibniz,Derivation.leibniz_pow,catalyticDerivation_X,catalyticDerivation_U,
  nsmul_eq_mul,smul_eq_mul,
  cat_deriv_num_2,
  cat_deriv_num_3,
  cat_deriv_num_4,
  cat_deriv_num_5,
  cat_deriv_num_8,
  cat_deriv_num_9,
  cat_deriv_num_12,
  cat_deriv_num_16,
  cat_deriv_num_20,
  cat_deriv_num_24,
  cat_deriv_num_28,
  cat_deriv_num_32,
  cat_deriv_num_36,
  cat_deriv_num_40,
  cat_deriv_num_48,
  cat_deriv_num_60,
  cat_deriv_num_64,
  cat_deriv_num_68,
  cat_deriv_num_72,
  cat_deriv_num_80,
  cat_deriv_num_84,
  cat_deriv_num_92,
  cat_deriv_num_108,
  cat_deriv_num_128,
  cat_deriv_num_136,
  cat_deriv_num_192,
  cat_deriv_num_204,
  cat_deriv_num_240,
  cat_deriv_num_276,
  cat_deriv_num_336,
  cat_deriv_num_432]
 <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cat_deriv_tutteUDen : catalyticDerivation (tutteUDen PowerSeries.X (PowerSeries.C Polynomial.X)) = 
 tutteUDenD PowerSeries.X (PowerSeries.C Polynomial.X) := by
 unfold tutteUDen tutteUDenD
 simp [Derivation.leibniz,Derivation.leibniz_pow,catalyticDerivation_X,catalyticDerivation_U,
  nsmul_eq_mul,smul_eq_mul,
  cat_deriv_num_2,
  cat_deriv_num_3,
  cat_deriv_num_4,
  cat_deriv_num_5,
  cat_deriv_num_8,
  cat_deriv_num_9,
  cat_deriv_num_12,
  cat_deriv_num_16,
  cat_deriv_num_20,
  cat_deriv_num_24,
  cat_deriv_num_28,
  cat_deriv_num_32,
  cat_deriv_num_36,
  cat_deriv_num_40,
  cat_deriv_num_48,
  cat_deriv_num_60,
  cat_deriv_num_64,
  cat_deriv_num_68,
  cat_deriv_num_72,
  cat_deriv_num_80,
  cat_deriv_num_84,
  cat_deriv_num_92,
  cat_deriv_num_108,
  cat_deriv_num_128,
  cat_deriv_num_136,
  cat_deriv_num_192,
  cat_deriv_num_204,
  cat_deriv_num_240,
  cat_deriv_num_276,
  cat_deriv_num_336,
  cat_deriv_num_432]
 <;> ring

end
end U1Ascent201

namespace U1Ascent201
section
variable {K : Type*} [Field K]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def discriminant_from_differentiated_product
 (B c h ni di nq dq nip dip nqp dqp : K)
 (hdi : di  ≠  0) (hdq : dq  ≠  0)
 (hcross : nip*di-ni*dip  ≠  0) (hq : nqp*dq-nq*dqp = 0)
 (h0 : B*di^2*dq-(ni-c*di)*(ni*dq+nq*di-h*di*dq) = 0)
 (h1 : B*(2*di*dip*dq+di^2*dqp)-
  (nip-c*dip)*(ni*dq+nq*di-h*di*dq)-
  (ni-c*di)*(nip*dq+ni*dqp+nqp*di+nq*dip-h*(dip*dq+di*dqp)) = 0) :
 (nq/dq+c-h)^2+4*B = 0 := by
 have hw : (2*ni*dq+(nq-(c+h)*dq)*di)*(nip*di-ni*dip)*dq+
   (ni-c*di)*(nqp*dq-nq*dqp)*di^2 = 0 := by
  linear_combination -(di*dq)*h1+(2*dip*dq+di*dqp)*h0
 rw [hq,mul_zero,zero_mul,add_zero] at hw
 have hl := (mul_eq_zero.mp hw).resolve_right hdq
 have hl' := (mul_eq_zero.mp hl).resolve_right hcross
 have hi : 2*(ni/di)+nq/dq-c-h = 0 := by
  field_simp [hdi,hdq]
  linear_combination hl'
 have hp : (ni/di-c)*(ni/di+nq/dq-h) = B := by
  field_simp [hdi,hdq]
  linear_combination -h0
 linear_combination -4*hp+(2*(ni/di)+nq/dq-c-h)*hi
end
end U1Ascent201

namespace U1Ascent201
noncomputable section

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def iNumCat : CatPS := tutteINum catX catU Dcat
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def iDenCat : CatPS := tutteIDen catX catU
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def qNumCat : CatPS := tutteUNum catX catU
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def qDenCat : CatPS := tutteUDen catX catU
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cCat : CatPS := embedQ (4*(1-PowerSeries.X)*
 (PowerSeries.X^3*(1+ftotal)-2*PowerSeries.X^2+PowerSeries.X))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def hCat : CatPS := embedQ (4*PowerSeries.X*
 (3*PowerSeries.X^3-10*PowerSeries.X^2+6*PowerSeries.X+2))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutteI_fraction {K : Type*} [Field K] (x u D : K)
 (hu : u  ≠  0) (ha : 1-(1-x)*u  ≠  0) :
 tutteI x u D = tutteINum x u D/tutteIDen x u := by
 have hden : tutteIDen x u = u^2*(1-(1-x)*u) := by unfold tutteIDen; ring
 rw [hden]
 unfold tutteI tutteI0 tutteINum
 field_simp [hu,ha]
 <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def map_cCat {K : Type*} [Field K] (phi : CatPS →+* K) :
 phi cCat = tutteC (phi catX) (phi (embedQ ftotal)) := by
 simp only [cCat,embedQ,map_mul,map_add,map_sub,map_pow,map_ofNat,map_one,
  PowerSeries.map_X,tutteC,catX]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def map_hCat {K : Type*} [Field K] (phi : CatPS →+* K) :
 phi hCat = tutteH (phi catX) := by
 simp only [hCat,embedQ,map_mul,map_add,map_sub,map_pow,map_ofNat,map_one,
  PowerSeries.map_X,tutteH,catX]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutte_cleared_U :
 tuttePolyU*iDenCat^2*qDenCat-
 (iNumCat-cCat*iDenCat)*(iNumCat*qDenCat+qNumCat*iDenCat-hCat*iDenCat*qDenCat) = 0 := by
 let phi : CatPS →+* FractionRing CatPS := algebraMap _ _
 have hinj : Function.Injective phi := IsFractionRing.injective _ _
 have hmapne : ∀ S : CatPS, S  ≠  0 → phi S  ≠  0 := by
  intro S hn he
  apply hn
  apply hinj
  simpa only [map_zero] using he
 have hu : phi catU  ≠  0 := hmapne _ cat_u_ne
 have hu1 : phi catU-1  ≠  0 := by
  have hn : (catU-1 : CatPS)  ≠  0 := by
   intro he
   apply cat_one_sub_u_ne
   linear_combination -he
  simpa only [map_sub,map_one] using hmapne _ hn
 have ha : 1-(1-phi catX)*phi catU  ≠  0 := by
  have hn : (1-(1-catX)*catU : CatPS)  ≠  0 := by
   intro he
   have hh := congrArg (fun S : CatPS => (PowerSeries.constantCoeff S).eval (0 : ℚ)) he
   norm_num [catX,catU] at hh
  simpa only [map_sub,map_mul,map_one] using hmapne _ hn
 have hdi : tutteIDen (phi catX) (phi catU)  ≠  0 := by
  have hh : tutteIDen (phi catX) (phi catU) = 
   (phi catU)^2*(1-(1-phi catX)*phi catU) := by unfold tutteIDen; ring
  rw [hh]
  exact mul_ne_zero (pow_ne_zero 2 hu) ha
 have hdq : tutteUDen (phi catX) (phi catU)  ≠  0 := by
  rw [tutteUDen_formula]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hu) (pow_ne_zero 2 hu1)) ha
 have ht := map_tuttePolyU phi hu hu1 ha
 rw [tutteI_fraction _ _ _ hu ha,tutte_QU_fraction _ _ hu hu1 ha] at ht
 have hh : phi tuttePolyU*(tutteIDen (phi catX) (phi catU))^2*tutteUDen (phi catX) (phi catU)-
  (tutteINum (phi catX) (phi catU) (phi Dcat)-tutteC (phi catX) (phi (embedQ ftotal))*
   tutteIDen (phi catX) (phi catU))*
  (tutteINum (phi catX) (phi catU) (phi Dcat)*tutteUDen (phi catX) (phi catU)+
   tutteUNum (phi catX) (phi catU)*tutteIDen (phi catX) (phi catU)-
   tutteH (phi catX)*tutteIDen (phi catX) (phi catU)*tutteUDen (phi catX) (phi catU)) = 0 := by
  field_simp [hdi,hdq] at ht
  linear_combination ht
 apply hinj
 simpa only [map_zero,map_sub,map_mul,map_add,map_pow,iNumCat,iDenCat,qNumCat,qDenCat,
  map_tutteINum,map_tutteIDen,map_tutteUNum,map_tutteUDen,map_cCat,map_hCat] using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def catalytic_tutte_zero : catalyticDerivation tuttePolyU = 0 := by
 obtain ⟨B,hB,_⟩ := tutte_polynomial_constant
 rw [hB]
 exact catalyticDerivation_embed B
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def catalytic_c_zero : catalyticDerivation cCat = 0 := catalyticDerivation_embed _
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def catalytic_h_zero : catalyticDerivation hCat = 0 := catalyticDerivation_embed _

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def tutte_cleared_derivative :
 tuttePolyU*(2*iDenCat*catalyticDerivation iDenCat*qDenCat+iDenCat^2*catalyticDerivation qDenCat)-
 (catalyticDerivation iNumCat-cCat*catalyticDerivation iDenCat)*
  (iNumCat*qDenCat+qNumCat*iDenCat-hCat*iDenCat*qDenCat)-
 (iNumCat-cCat*iDenCat)*
 (catalyticDerivation iNumCat*qDenCat+iNumCat*catalyticDerivation qDenCat+
  catalyticDerivation qNumCat*iDenCat+qNumCat*catalyticDerivation iDenCat-
  hCat*(catalyticDerivation iDenCat*qDenCat+iDenCat*catalyticDerivation qDenCat)) = 0 := by
 have hh := congrArg catalyticDerivation tutte_cleared_U
 simp only [map_sub,map_add,Derivation.leibniz,Derivation.leibniz_pow,
  catalytic_tutte_zero,catalytic_c_zero,catalytic_h_zero,map_zero,smul_eq_mul,nsmul_eq_mul] at hh
 linear_combination hh

end
end U1Ascent201

namespace U1Ascent201
section
variable {R : Type*} [CommRing R]
end
end U1Ascent201

namespace U1Ascent201
noncomputable section

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def criticalQ (w : QPS) : QCFrac :=
 tutteUNum (qFrac (PowerSeries.X^2)) (qFrac (1+PowerSeries.X*w))/
 tutteUDen (qFrac (PowerSeries.X^2)) (qFrac (1+PowerSeries.X*w))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def critical_discriminant (B w : QPS) (hB : tuttePolyU = embedQ B)
 (eps : ℚ) (hc : PowerSeries.constantCoeff w = eps) (he : eps^2 = 1)
 (hroot : criticalFactor (PowerSeries.X^2) (1+PowerSeries.X*w) = 0) :
 (criticalQ w+tutteC (qFrac (PowerSeries.X^2)) (qFrac (squareQ ftotal))-
 tutteH (qFrac (PowerSeries.X^2)))^2+4*qFrac (squareQ B) = 0 := by
 let phi : CatPS →+* QCFrac := qFrac.comp (criticalEval w)
 have he0 : eps  ≠  0 := by intro hz; rw [hz] at he; norm_num at he
 have hden := critical_denominators w eps hc he0
 have hdi : phi iDenCat  ≠  0 := by
  simpa only [phi,RingHom.comp_apply,iDenCat,catX,catU,map_tutteIDen,
   criticalEval_X,criticalEval_U] using qFrac_ne hden.1
 have hdq : phi qDenCat  ≠  0 := by
  simpa only [phi,RingHom.comp_apply,qDenCat,catX,catU,map_tutteUDen,
   criticalEval_X,criticalEval_U] using qFrac_ne hden.2
 have hi : phi (catalyticDerivation iNumCat)*phi iDenCat-
  phi iNumCat*phi (catalyticDerivation iDenCat)  ≠  0 := by
  have hh := critical_Icross_ne w (criticalEval w Dcat)
   (criticalEval w (catalyticDerivation Dcat)) eps hc he
  simpa only [phi,RingHom.comp_apply,iNumCat,iDenCat,catX,catU,
   cat_deriv_tutteINum,cat_deriv_tutteIDen,map_tutteINum,map_tutteIDen,
   map_tutteINumD,map_tutteIDenD,criticalEval_X,criticalEval_U,map_sub,map_mul] using qFrac_ne hh
 have hq : phi (catalyticDerivation qNumCat)*phi qDenCat-
  phi qNumCat*phi (catalyticDerivation qDenCat) = 0 := by
  have hh : tutteUNumD (PowerSeries.X^2) (1+PowerSeries.X*w)*
   tutteUDen (PowerSeries.X^2) (1+PowerSeries.X*w)-
   tutteUNum (PowerSeries.X^2) (1+PowerSeries.X*w)*
   tutteUDenD (PowerSeries.X^2) (1+PowerSeries.X*w) = 0 := by
    rw [critical_Q_derivative_certificate,hroot,zero_mul]
  simpa only [phi,RingHom.comp_apply,qNumCat,qDenCat,catX,catU,
   cat_deriv_tutteUNum,cat_deriv_tutteUDen,map_tutteUNum,map_tutteUDen,
   map_tutteUNumD,map_tutteUDenD,criticalEval_X,criticalEval_U,map_sub,map_mul,map_zero] using congrArg qFrac hh
 have hh0 := congrArg phi tutte_cleared_U
 have hh1 := congrArg phi tutte_cleared_derivative
 simp only [map_sub,map_mul,map_pow,map_add,map_ofNat,map_zero] at hh0 hh1
 have hh := discriminant_from_differentiated_product (phi tuttePolyU) (phi cCat) (phi hCat)
  (phi iNumCat) (phi iDenCat) (phi qNumCat) (phi qDenCat)
  (phi (catalyticDerivation iNumCat)) (phi (catalyticDerivation iDenCat))
  (phi (catalyticDerivation qNumCat)) (phi (catalyticDerivation qDenCat)) hdi hdq hi hq hh0 hh1
 have hQQ : phi qNumCat/phi qDenCat = criticalQ w := by
  simp only [phi,RingHom.comp_apply,qNumCat,qDenCat,catX,catU,
   map_tutteUNum,map_tutteUDen,criticalEval_X,criticalEval_U,criticalQ]
 have hcc : phi cCat = tutteC (qFrac (PowerSeries.X^2)) (qFrac (squareQ ftotal)) := by
  rw [map_cCat]
  simp only [phi,RingHom.comp_apply,catX,criticalEval_X,embedQ,criticalEval_embed]
 have hhh : phi hCat = tutteH (qFrac (PowerSeries.X^2)) := by
  rw [map_hCat]
  simp only [phi,RingHom.comp_apply,catX,criticalEval_X]
 have hTT : phi tuttePolyU = qFrac (squareQ B) := by
  rw [hB]
  simp only [phi,RingHom.comp_apply,embedQ,criticalEval_embed]
 rw [hQQ,hcc,hhh,hTT] at hh
 exact hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def critical_Q_cubic (w : QPS) (eps : ℚ) (hc : PowerSeries.constantCoeff w = eps)
 (he : eps^2 = 1) (hr : criticalFactor (PowerSeries.X^2) (1+PowerSeries.X*w) = 0) :
 criticalValue (qFrac (PowerSeries.X^2)) (criticalQ w) = 0 := by
 have he0 : eps  ≠  0 := by intro hz; rw [hz] at he; norm_num at he
 let x : QCFrac := qFrac (PowerSeries.X^2)
 let u : QCFrac := qFrac (1+PowerSeries.X*w)
 have hdq : tutteUDen x u  ≠  0 := by
  rw [← map_tutteUDen qFrac]
  exact qFrac_ne (critical_denominators w eps hc he0).2
 have hroot : criticalFactor x u = 0 := by
  simpa only [map_criticalFactor,map_zero] using congrArg qFrac hr
 have hh := critical_value_certificate x u
 rw [hroot,zero_mul] at hh
 change criticalValue x (tutteUNum x u/tutteUDen x u) = 0
 unfold criticalValue
 field_simp [hdq]
 linear_combination hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def count_series_cubic : countCubic (PowerSeries.X : QPS) (1+ftotal) = 0 := by
 obtain ⟨B,hB,_⟩ := tutte_polynomial_constant
 obtain ⟨wp,hp,hpc⟩ := critical_param_root 1 (by norm_num)
 obtain ⟨wm,hm,hmc⟩ := critical_param_root (-1) (by norm_num)
 let x : QCFrac := qFrac (PowerSeries.X^2)
 let f : QCFrac := qFrac (squareQ ftotal)
 let c : QCFrac := tutteC x f
 let h : QCFrac := tutteH x
 let p := criticalQ wp
 let q := criticalQ wm
 have hdp : (p+c-h)^2+4*qFrac (squareQ B) = 0 := critical_discriminant B wp hB 1 hpc (by norm_num) hp
 have hdm : (q+c-h)^2+4*qFrac (squareQ B) = 0 := critical_discriminant B wm hB (-1) hmc (by norm_num) hm
 have hpq : p  ≠  q := by
  have hh := critical_Q_values_distinct wp wm hpc hmc
  simpa only [p,q,criticalQ,map_tutteUNum,map_tutteUDen] using hh
 have hsum0 : (p-q)*(p+q+2*(c-h)) = 0 := by linear_combination hdp-hdm
 have hsum := (mul_eq_zero.mp hsum0).resolve_left (sub_ne_zero.mpr hpq)
 have hcp : criticalValue x p = 0 := critical_Q_cubic wp 1 hpc (by norm_num) hp
 have hcq : criticalValue x q = 0 := critical_Q_cubic wm (-1) hmc (by norm_num) hm
 have hcomp := critical_complement (criticalTrace x) (criticalE2 x) (criticalDet x) p q hcp hcq hpq
 have heq : criticalTrace x-p-q = criticalTrace x+2*(c-h) := by linear_combination -hsum
 change criticalValue x (criticalTrace x-p-q) = 0 at hcomp
 rw [heq] at hcomp
 have hcert := count_value_certificate x (1+f)
 have hval : criticalValue x (criticalTrace x+
  2*(4*(1-x)*(x^3*(1+f)-2*x^2+x)-4*x*(3*x^3-10*x^2+6*x+2))) = 0 := hcomp
 rw [hval] at hcert
 have hx : x  ≠  0 := qFrac_ne (pow_ne_zero 2 qpsX_ne)
 have ha : 1-x  ≠  0 := by
  have hh : (1-PowerSeries.X^2 : QPS)  ≠  0 := by
   apply qps_ne_const
   simp
  simpa only [map_sub,map_one] using qFrac_ne hh
 have hz : countCubic x (1+f) = 0 := by
  have h8 : (8 : QCFrac)  ≠  0 := by
   have hh : (8 : QPS)  ≠  0 := by
    apply qps_ne_const
    norm_num [map_ofNat]
   simpa only [map_ofNat] using qFrac_ne hh
  have ht : 8*(1-x)*x^3  ≠  0 := mul_ne_zero (mul_ne_zero h8 ha) (pow_ne_zero 3 hx)
  exact (mul_eq_zero.mp hcert.symm).resolve_left ht
 have hsq : squareQ (countCubic (PowerSeries.X : QPS) (1+ftotal)) = 0 := by
  apply qFrac_inj
  simpa only [map_countCubic,map_add,map_one,squareQ_X,map_zero,x,f] using hz
 apply PowerSeries.ext
 intro n
 have hh := congrArg (PowerSeries.coeff (2*n)) hsq
 simpa only [squareQ_coeff,map_zero] using hh
end
end U1Ascent201



namespace U1Ascent201
section
variable {R : Type*} [CommRing R] [IsDomain R]

end
end U1Ascent201


namespace U1Ascent201
section
variable {R : Type*} [CommRing R] [IsDomain R]

end
end U1Ascent201

namespace U1Ascent201
noncomputable section
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
abbrev PSQ := PowerSeries ℚ

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_3 : PowerSeries.derivative ℚ (3 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 3

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_4 : PowerSeries.derivative ℚ (4 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 4

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_8 : PowerSeries.derivative ℚ (8 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 8

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_16 : PowerSeries.derivative ℚ (16 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 16

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_27 : PowerSeries.derivative ℚ (27 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 27

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_28 : PowerSeries.derivative ℚ (28 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 28

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_32 : PowerSeries.derivative ℚ (32 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 32

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_48 : PowerSeries.derivative ℚ (48 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 48

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_56 : PowerSeries.derivative ℚ (56 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 56

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_64 : PowerSeries.derivative ℚ (64 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 64

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_96 : PowerSeries.derivative ℚ (96 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 96

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_128 : PowerSeries.derivative ℚ (128 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 128

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_148 : PowerSeries.derivative ℚ (148 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 148

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_168 : PowerSeries.derivative ℚ (168 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 168

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_192 : PowerSeries.derivative ℚ (192 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 192

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_226 : PowerSeries.derivative ℚ (226 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 226

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_256 : PowerSeries.derivative ℚ (256 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 256

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_272 : PowerSeries.derivative ℚ (272 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 272

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_298 : PowerSeries.derivative ℚ (298 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 298

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_335 : PowerSeries.derivative ℚ (335 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 335

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_384 : PowerSeries.derivative ℚ (384 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 384

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_400 : PowerSeries.derivative ℚ (400 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 400

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_512 : PowerSeries.derivative ℚ (512 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 512

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_544 : PowerSeries.derivative ℚ (544 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 544

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_596 : PowerSeries.derivative ℚ (596 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 596

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_768 : PowerSeries.derivative ℚ (768 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 768

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_800 : PowerSeries.derivative ℚ (800 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 800

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_896 : PowerSeries.derivative ℚ (896 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 896

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_1008 : PowerSeries.derivative ℚ (1008 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 1008

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_1036 : PowerSeries.derivative ℚ (1036 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 1036

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_1088 : PowerSeries.derivative ℚ (1088 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 1088

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_1136 : PowerSeries.derivative ℚ (1136 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 1136

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_1152 : PowerSeries.derivative ℚ (1152 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 1152

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_1249 : PowerSeries.derivative ℚ (1249 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 1249

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_1356 : PowerSeries.derivative ℚ (1356 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 1356

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_1419 : PowerSeries.derivative ℚ (1419 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 1419

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_1512 : PowerSeries.derivative ℚ (1512 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 1512

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_1536 : PowerSeries.derivative ℚ (1536 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 1536

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_1920 : PowerSeries.derivative ℚ (1920 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 1920

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_1952 : PowerSeries.derivative ℚ (1952 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 1952

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_2010 : PowerSeries.derivative ℚ (2010 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 2010

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_2016 : PowerSeries.derivative ℚ (2016 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 2016

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_2082 : PowerSeries.derivative ℚ (2082 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 2082

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_2176 : PowerSeries.derivative ℚ (2176 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 2176

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_2272 : PowerSeries.derivative ℚ (2272 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 2272

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_2688 : PowerSeries.derivative ℚ (2688 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 2688

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_2800 : PowerSeries.derivative ℚ (2800 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 2800

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_2819 : PowerSeries.derivative ℚ (2819 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 2819

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_3264 : PowerSeries.derivative ℚ (3264 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 3264

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_3584 : PowerSeries.derivative ℚ (3584 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 3584

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_3747 : PowerSeries.derivative ℚ (3747 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 3747

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_4536 : PowerSeries.derivative ℚ (4536 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 4536

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_5040 : PowerSeries.derivative ℚ (5040 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 5040

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_5376 : PowerSeries.derivative ℚ (5376 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 5376

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_5600 : PowerSeries.derivative ℚ (5600 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 5600

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_6216 : PowerSeries.derivative ℚ (6216 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 6216

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_6780 : PowerSeries.derivative ℚ (6780 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 6780

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_6816 : PowerSeries.derivative ℚ (6816 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 6816

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_7095 : PowerSeries.derivative ℚ (7095 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 7095

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_7494 : PowerSeries.derivative ℚ (7494 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 7494

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_8328 : PowerSeries.derivative ℚ (8328 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 8328

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_9072 : PowerSeries.derivative ℚ (9072 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 9072

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_9760 : PowerSeries.derivative ℚ (9760 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 9760

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_10050 : PowerSeries.derivative ℚ (10050 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 10050

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_10080 : PowerSeries.derivative ℚ (10080 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 10080

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_11276 : PowerSeries.derivative ℚ (11276 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 11276

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_13632 : PowerSeries.derivative ℚ (13632 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 13632

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_16800 : PowerSeries.derivative ℚ (16800 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 16800

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_20160 : PowerSeries.derivative ℚ (20160 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 20160

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_24984 : PowerSeries.derivative ℚ (24984 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 24984

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_28380 : PowerSeries.derivative ℚ (28380 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 28380

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_33828 : PowerSeries.derivative ℚ (33828 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 33828

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_34080 : PowerSeries.derivative ℚ (34080 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 34080

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_num_39040 : PowerSeries.derivative ℚ (39040 : PSQ) = 0 := by
 exact (PowerSeries.derivative ℚ).map_natCast 39040

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_cubic (C : PSQ) :
 PowerSeries.derivative ℚ (cubic PowerSeries.X C) = 
 cubicY PowerSeries.X C*PowerSeries.derivative ℚ C+cubicX PowerSeries.X C := by
 unfold cubic cubicY cubicX
 simp [Derivation.leibniz,PowerSeries.derivative_pow,
  derivative_num_3,
  derivative_num_4,
  derivative_num_8,
  derivative_num_16,
  derivative_num_27,
  derivative_num_28,
  derivative_num_32,
  derivative_num_48,
  derivative_num_56,
  derivative_num_64,
  derivative_num_96,
  derivative_num_128,
  derivative_num_148,
  derivative_num_168,
  derivative_num_192,
  derivative_num_226,
  derivative_num_256,
  derivative_num_272,
  derivative_num_298,
  derivative_num_335,
  derivative_num_384,
  derivative_num_400,
  derivative_num_512,
  derivative_num_544,
  derivative_num_596,
  derivative_num_768,
  derivative_num_800,
  derivative_num_896,
  derivative_num_1008,
  derivative_num_1036,
  derivative_num_1088,
  derivative_num_1136,
  derivative_num_1152,
  derivative_num_1249,
  derivative_num_1356,
  derivative_num_1419,
  derivative_num_1512,
  derivative_num_1536,
  derivative_num_1920,
  derivative_num_1952,
  derivative_num_2010,
  derivative_num_2016,
  derivative_num_2082,
  derivative_num_2176,
  derivative_num_2272,
  derivative_num_2688,
  derivative_num_2800,
  derivative_num_2819,
  derivative_num_3264,
  derivative_num_3584,
  derivative_num_3747,
  derivative_num_4536,
  derivative_num_5040,
  derivative_num_5376,
  derivative_num_5600,
  derivative_num_6216,
  derivative_num_6780,
  derivative_num_6816,
  derivative_num_7095,
  derivative_num_7494,
  derivative_num_8328,
  derivative_num_9072,
  derivative_num_9760,
  derivative_num_10050,
  derivative_num_10080,
  derivative_num_11276,
  derivative_num_13632,
  derivative_num_16800,
  derivative_num_20160,
  derivative_num_24984,
  derivative_num_28380,
  derivative_num_33828,
  derivative_num_34080,
  derivative_num_39040]
 <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_cubicY (C : PSQ) :
 PowerSeries.derivative ℚ (cubicY PowerSeries.X C) = 
 cubicYY PowerSeries.X C*PowerSeries.derivative ℚ C+cubicXY PowerSeries.X C := by
 unfold cubicY cubicYY cubicXY
 simp [Derivation.leibniz,PowerSeries.derivative_pow,
  derivative_num_3,
  derivative_num_4,
  derivative_num_8,
  derivative_num_16,
  derivative_num_27,
  derivative_num_28,
  derivative_num_32,
  derivative_num_48,
  derivative_num_56,
  derivative_num_64,
  derivative_num_96,
  derivative_num_128,
  derivative_num_148,
  derivative_num_168,
  derivative_num_192,
  derivative_num_226,
  derivative_num_256,
  derivative_num_272,
  derivative_num_298,
  derivative_num_335,
  derivative_num_384,
  derivative_num_400,
  derivative_num_512,
  derivative_num_544,
  derivative_num_596,
  derivative_num_768,
  derivative_num_800,
  derivative_num_896,
  derivative_num_1008,
  derivative_num_1036,
  derivative_num_1088,
  derivative_num_1136,
  derivative_num_1152,
  derivative_num_1249,
  derivative_num_1356,
  derivative_num_1419,
  derivative_num_1512,
  derivative_num_1536,
  derivative_num_1920,
  derivative_num_1952,
  derivative_num_2010,
  derivative_num_2016,
  derivative_num_2082,
  derivative_num_2176,
  derivative_num_2272,
  derivative_num_2688,
  derivative_num_2800,
  derivative_num_2819,
  derivative_num_3264,
  derivative_num_3584,
  derivative_num_3747,
  derivative_num_4536,
  derivative_num_5040,
  derivative_num_5376,
  derivative_num_5600,
  derivative_num_6216,
  derivative_num_6780,
  derivative_num_6816,
  derivative_num_7095,
  derivative_num_7494,
  derivative_num_8328,
  derivative_num_9072,
  derivative_num_9760,
  derivative_num_10050,
  derivative_num_10080,
  derivative_num_11276,
  derivative_num_13632,
  derivative_num_16800,
  derivative_num_20160,
  derivative_num_24984,
  derivative_num_28380,
  derivative_num_33828,
  derivative_num_34080,
  derivative_num_39040]
 <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def derivative_cubicX (C : PSQ) :
 PowerSeries.derivative ℚ (cubicX PowerSeries.X C) = 
 cubicXY PowerSeries.X C*PowerSeries.derivative ℚ C+cubicXX PowerSeries.X C := by
 unfold cubicX cubicXY cubicXX
 simp [Derivation.leibniz,PowerSeries.derivative_pow,
  derivative_num_3,
  derivative_num_4,
  derivative_num_8,
  derivative_num_16,
  derivative_num_27,
  derivative_num_28,
  derivative_num_32,
  derivative_num_48,
  derivative_num_56,
  derivative_num_64,
  derivative_num_96,
  derivative_num_128,
  derivative_num_148,
  derivative_num_168,
  derivative_num_192,
  derivative_num_226,
  derivative_num_256,
  derivative_num_272,
  derivative_num_298,
  derivative_num_335,
  derivative_num_384,
  derivative_num_400,
  derivative_num_512,
  derivative_num_544,
  derivative_num_596,
  derivative_num_768,
  derivative_num_800,
  derivative_num_896,
  derivative_num_1008,
  derivative_num_1036,
  derivative_num_1088,
  derivative_num_1136,
  derivative_num_1152,
  derivative_num_1249,
  derivative_num_1356,
  derivative_num_1419,
  derivative_num_1512,
  derivative_num_1536,
  derivative_num_1920,
  derivative_num_1952,
  derivative_num_2010,
  derivative_num_2016,
  derivative_num_2082,
  derivative_num_2176,
  derivative_num_2272,
  derivative_num_2688,
  derivative_num_2800,
  derivative_num_2819,
  derivative_num_3264,
  derivative_num_3584,
  derivative_num_3747,
  derivative_num_4536,
  derivative_num_5040,
  derivative_num_5376,
  derivative_num_5600,
  derivative_num_6216,
  derivative_num_6780,
  derivative_num_6816,
  derivative_num_7095,
  derivative_num_7494,
  derivative_num_8328,
  derivative_num_9072,
  derivative_num_9760,
  derivative_num_10050,
  derivative_num_10080,
  derivative_num_11276,
  derivative_num_13632,
  derivative_num_16800,
  derivative_num_20160,
  derivative_num_24984,
  derivative_num_28380,
  derivative_num_33828,
  derivative_num_34080,
  derivative_num_39040]
 <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cubicY_nonzero (C : PSQ) : cubicY PowerSeries.X C  ≠  0 := by
 intro he
 have h := congrArg PowerSeries.constantCoeff he
 simp [cubicY] at h
end
end U1Ascent201


namespace U1Ascent201
section
variable {R : Type*} [CommRing R] [IsDomain R]

end
end U1Ascent201
namespace U1Ascent201
noncomputable section
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
abbrev RPS := PowerSeries ℚ
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def thetaPS (C : RPS) : RPS := PowerSeries.X*PowerSeries.derivative ℚ C
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def coeff_thetaPS (n : ℕ) (C : RPS) :
 PowerSeries.coeff n (thetaPS C) = (n : ℚ)*PowerSeries.coeff n C := by
 cases n with
 | zero => simp [thetaPS]
 | succ n =>
  rw [thetaPS,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_derivative]
  push_cast
  ring
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def thetaPS_twice (C : RPS) :
 thetaPS (thetaPS C) = PowerSeries.X*PowerSeries.derivative ℚ C+
 PowerSeries.X^2*PowerSeries.derivative ℚ (PowerSeries.derivative ℚ C) := by
 simp only [thetaPS,Derivation.leibniz,PowerSeries.derivative_X,smul_eq_mul,one_mul]
 ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def thetaBlock (a b c : ℚ) (C : RPS) : RPS :=
 PowerSeries.C a*thetaPS (thetaPS C)+PowerSeries.C b*thetaPS C+PowerSeries.C c*C
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def coeff_thetaBlock (n : ℕ) (a b c : ℚ) (C : RPS) :
 PowerSeries.coeff n (thetaBlock a b c C) = (a*(n : ℚ)^2+b*n+c)*PowerSeries.coeff n C := by
 simp only [thetaBlock,map_add,PowerSeries.coeff_C_mul,coeff_thetaPS]
 ring
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def ode_theta_form (C : RPS) :
 ode2 PowerSeries.X*PowerSeries.derivative ℚ (PowerSeries.derivative ℚ C)+
 ode1 PowerSeries.X*PowerSeries.derivative ℚ C+ode0 PowerSeries.X*C = 
 thetaBlock 2 11 15 C+
 PowerSeries.X^1*thetaBlock (-20) (-75) (-64) C+
 PowerSeries.X^2*thetaBlock 44 157 117 C+
 PowerSeries.X^3*thetaBlock (-34) (-127) (-90) C+
 PowerSeries.X^4*thetaBlock 6 33 21 C+
 PowerSeries.X^5*thetaBlock 2 1 0 C := by
 unfold ode2 ode1 ode0 thetaBlock
 rw [thetaPS_twice]
 simp only [map_neg,map_ofNat,map_one,map_zero,thetaPS]
 ring
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def coeff_shift5 (k : ℕ) (hk : k  ≤  5) (n : ℕ) (S : RPS) :
 PowerSeries.coeff (n+5) (PowerSeries.X^k*S) = PowerSeries.coeff (n+(5-k)) S := by
 have hn : n+5 = (n+(5-k))+k := by omega
 rw [hn,PowerSeries.coeff_X_pow_mul]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def coeff_rhs_high (n : ℕ) : PowerSeries.coeff (n+5) (odeRhs (PowerSeries.X : RPS)) = 0 := by
 have hr : odeRhs (PowerSeries.X : RPS) = PowerSeries.C 4*PowerSeries.X^4-
  PowerSeries.C 30*PowerSeries.X^3+PowerSeries.C 48*PowerSeries.X^2-
  PowerSeries.C 36*PowerSeries.X+PowerSeries.C 15 := by
  unfold odeRhs
  simp only [map_ofNat]
  ring
 rw [hr]
 have hn4 : n+5  ≠  4 := by omega
 have hn3 : n+5  ≠  3 := by omega
 have hn2 : n+5  ≠  2 := by omega
 have hn1 : n+5  ≠  1 := by omega
 have hn0 : n+5  ≠  0 := by omega
 simp only [map_add,map_sub,PowerSeries.coeff_C_mul_X_pow,PowerSeries.coeff_X_pow,hn4,hn3,hn2,
  PowerSeries.coeff_C_mul,PowerSeries.coeff_X,hn1,PowerSeries.coeff_C,hn0,
  if_false,mul_zero,sub_self,zero_add,add_zero,sub_zero]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def recurrence_of_ode (C : RPS)
 (hode : ode2 PowerSeries.X*PowerSeries.derivative ℚ (PowerSeries.derivative ℚ C)+
 ode1 PowerSeries.X*PowerSeries.derivative ℚ C+ode0 PowerSeries.X*C = odeRhs PowerSeries.X)
 (n : ℕ) :
 (2*(n : ℚ)^2+n)*PowerSeries.coeff n C+
 (6*(n : ℚ)^2+45*n+60)*PowerSeries.coeff (n+1) C-
 (34*(n : ℚ)^2+263*n+480)*PowerSeries.coeff (n+2) C+
 (44*(n : ℚ)^2+421*n+984)*PowerSeries.coeff (n+3) C-
 (20*(n : ℚ)^2+235*n+684)*PowerSeries.coeff (n+4) C+
 (2*(n : ℚ)^2+31*n+120)*PowerSeries.coeff (n+5) C = 0 := by
 have hc := congrArg (PowerSeries.coeff (n+5)) hode
 rw [ode_theta_form,coeff_rhs_high] at hc
 simp only [map_add,coeff_shift5 1 (by decide),coeff_shift5 2 (by decide),
  coeff_shift5 3 (by decide),coeff_shift5 4 (by decide),coeff_shift5 5 (by decide),
  coeff_thetaBlock] at hc
 norm_num only [Nat.reduceSub,Nat.cast_add,Nat.cast_ofNat] at hc
 linear_combination hc
end
end U1Ascent201

namespace U1Ascent201
noncomputable section
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def ode_of_series_cubic (C : PowerSeries ℚ) (h0 : cubic PowerSeries.X C = 0) :
 ode2 PowerSeries.X*PowerSeries.derivative ℚ (PowerSeries.derivative ℚ C)+
 ode1 PowerSeries.X*PowerSeries.derivative ℚ C+ode0 PowerSeries.X*C = odeRhs PowerSeries.X := by
 have h1 := congrArg (PowerSeries.derivative ℚ) h0
 rw [derivative_cubic,map_zero] at h1
 have h2 := congrArg (PowerSeries.derivative ℚ) h1
 simp only [map_add,Derivation.leibniz,derivative_cubicY,derivative_cubicX,
  map_zero,smul_eq_mul] at h2
 apply ode_of_cubic PowerSeries.X C (PowerSeries.derivative ℚ C)
  (PowerSeries.derivative ℚ (PowerSeries.derivative ℚ C)) h0 h1 _ (cubicY_nonzero C)
 linear_combination h2
end
end U1Ascent201



namespace U1Ascent201
open Finset

variable {n : ℕ}

section Weights
variable {R : Type*} [CommRing R]

end Weights

section SequenceTransfers
variable {R : Type*} [CommRing R]

end SequenceTransfers
end U1Ascent201
namespace U1Ascent201
noncomputable section

end
end U1Ascent201
namespace U1Ascent201
noncomputable section
end
end U1Ascent201


namespace U1Ascent201
open Finset

variable {n : ℕ}

end U1Ascent201

/- Exact target definitions from statement @romechenko, PR #91210.
   This is a private ingredient experiment, not a proof of the recurrence. -/
namespace OMA.S_arxiv_2109_09928

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def cPrefix_le {n : ℕ} (w : Fin n → Fin (n+1)) (i : Fin n) :
    cPrefix w i   ≤   i.val-1 := by
  unfold cPrefix
  rw [← Finset.card_range (i.val-1)]
  apply Finset.card_le_card
  intro j hj
  have hp := (Finset.mem_filter.mp hj).2
  split_ifs at hp with h
  · simp only [Finset.mem_range]
    omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def entry_le_index {n : ℕ} (w : Fin n → Fin (n+1)) (hw : IsAscentSequence w)
    (i : Fin n) : (w i).val   ≤   i.val := by
  have h := hw i
  by_cases hz : i.val  =  0
  · rw [if_pos hz] at h
    omega
  · rw [if_neg hz,prefix_eq_cPrefix] at h
    have hc := cPrefix_le w i
    omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def init_value_bound {n : ℕ} (w : Fin (n+1) → Fin (n+2))
    (hw : IsAscentSequence w) (i : Fin n) : (w i.castSucc).val   <   n+1 := by
  have := entry_le_index w hw i.castSucc
  simp only [Fin.val_castSucc] at this
  omega

end OMA.S_arxiv_2109_09928

namespace U1Ascent201

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def fin_prefix_eq {n : ℕ} (w : Fin n → Fin (n+1)) (i : Fin n) :
    OMA.S_arxiv_2109_09928.cPrefix w i  =  pNatAsc (fun j => (w j).val) i := by
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def fin_valid_iff {n : ℕ} (w : Fin n → Fin (n+1)) :
    OMA.S_arxiv_2109_09928.CIsAsc w ↔ NatValid (fun j => (w j).val) := by
  simp only [OMA.S_arxiv_2109_09928.CIsAsc,NatValid,fin_prefix_eq]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def fin_avoid_iff {n : ℕ} (w : Fin n → Fin (n+1)) :
    OMA.S_arxiv_2109_09928.Avoids201 w ↔ Avoid (fun j => (w j).val) := by
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
noncomputable def boundedWord {n : ℕ} (w : Fin (n+1) → ℕ) (hw : w  ∈  words n) :
    Fin (n+1) → Fin (n+2) := fun i => ⟨w i,words_entry_bound w hw i⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def finite_count_eq_words (n : ℕ) :
    OMA.S_arxiv_2109_09928.cCount (n+1)  =  (words n).card := by
  classical
  unfold OMA.S_arxiv_2109_09928.cCount
  apply Finset.card_bij (fun w hw => fun i => (w i).val)
  · intro w hw
    have ht := (Finset.mem_filter.mp hw).2
    apply (mem_words_iff n _).mpr
    exact ⟨(fin_valid_iff w).mp ht.1,(fin_avoid_iff w).mp ht.2⟩
  · intro w hw w' hw' he
    funext i
    apply Fin.ext
    exact congrFun he i
  · intro w hw
    let b := boundedWord w hw
    have hb : b  ∈  Finset.univ.filter (fun w : Fin (n+1) → Fin (n+2) =>
        OMA.S_arxiv_2109_09928.CIsAsc w ∧ OMA.S_arxiv_2109_09928.Avoids201 w) := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_,?_⟩
      · apply (fin_valid_iff b).mpr
        simpa only [b,boundedWord] using ((mem_words_iff n w).mp hw).1
      · apply (fin_avoid_iff b).mpr
        simpa only [b,boundedWord] using ((mem_words_iff n w).mp hw).2
    exact ⟨b,hb,rfl⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def exact_count_eq_words (n : ℕ) :
    OMA.S_arxiv_2109_09928.countAvoiders (n+1)  =  ((words n).card : ℤ) := by
  rw [OMA.S_arxiv_2109_09928.count_eq_cCount,finite_count_eq_words]

end U1Ascent201


/- Exact target definitions from statement @romechenko, PR #91210.
   This is a private ingredient experiment, not a proof of the recurrence. -/
namespace OMA.S_arxiv_2109_09928

end OMA.S_arxiv_2109_09928

namespace U1Ascent201
noncomputable section
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def coeff_total_count (n : ℕ) :
 PowerSeries.coeff n ((1 : PowerSeries ℚ)+ftotal)  =  
 (OMA.S_arxiv_2109_09928.countAvoiders n : ℚ) := by
 cases n with
 | zero =>
  rw [OMA.S_arxiv_2109_09928.initial_counts.1]
  simp only [map_add,ftotal,coeff_FPS_zero,PowerSeries.coeff_one,if_true,add_zero,Int.cast_one]
 | succ n =>
  rw [exact_count_eq_words]
  simp only [map_add,ftotal,coeff_FPS_succ,Fseq_one_one,PowerSeries.coeff_one,
   Nat.succ_ne_zero,if_false,zero_add,Int.cast_natCast]
end
end U1Ascent201


namespace U1Ascent201
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def countCubic_eq_cubic {R : Type*} [CommRing R] [IsDomain R] (x C : R) :
 countCubic x C = cubic x C := by
 unfold countCubic cubic
 ring
end U1Ascent201


set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2109_09928.main := by
  have hinit := OMA.S_arxiv_2109_09928.initial_counts
  refine ⟨hinit.1,hinit.2.1,hinit.2.2.1,hinit.2.2.2.1,hinit.2.2.2.2,?_⟩
  intro n
  have hc : U1Ascent201.cubic PowerSeries.X ((1 : PowerSeries ℚ)+U1Ascent201.ftotal) = 0 := by
   rw [← U1Ascent201.countCubic_eq_cubic]
   exact U1Ascent201.count_series_cubic
  have hr := U1Ascent201.recurrence_of_ode ((1 : PowerSeries ℚ)+U1Ascent201.ftotal)
   (U1Ascent201.ode_of_series_cubic _ hc) n
  simp only [U1Ascent201.coeff_total_count] at hr
  exact_mod_cast hr
