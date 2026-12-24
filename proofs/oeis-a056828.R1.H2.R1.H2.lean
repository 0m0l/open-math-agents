import OMAReductions.R_oeis_a056828_R1_H2_R1

/-!
For each of the six multipliers we represent m p² by X² + 8Y² + 27Z².
For p = 1 mod 6 sufficiently far along each residue class modulo 2592,
subtract a fixed square t² from 7p. The remainder is 81n or 324n,
where Legendre's theorem represents n by three squares. In the first
case n = 3 mod 8, so all three coordinates are odd. This gives a
quaternion of norm 7p whose imaginary coordinates are multiples of
nine of the same parity.

Permuting and changing signs of those coordinates allows multiplication
on the right by (2,1,1,1) and division by seven in the integer quaternions.
The resulting norm is p and the coordinate congruences give the frame
(2b+9u, b, b+18v, b+18w). For each m the three integral quadratic
polynomials in frame_forms give the desired identity. The starting values
within each residue class are covered by explicit ternary witnesses.
-/

namespace PowerfulRotations

open OMA.S_oeis_a056828

private def Good (r : ℕ) : Prop := r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 6

private instance (r : ℕ) : Decidable (Good r) := by unfold Good; infer_instance

-- Remove the square factor before invoking the three-square theorem.
private lemma three {n : ℕ} (hn : Good (n % 8)) :
    ∃ x y z : ℕ, x^2+y^2+z^2=n := by
  obtain ⟨m,s,he,hm⟩ := Nat.sq_mul_squarefree n
  have hmod : n % 8 = ((s % 8)^2 * (m % 8)) % 8 := by
    rw [← he, Nat.mul_mod, Nat.pow_mod s]
    simp
  have cert : ∀ a b : Fin 8, Good ((a.val^2*b.val)%8) → Good b.val := by decide
  obtain ⟨x,y,z,h⟩ := MollinWalshThreeSquares.three_squares_squarefree m hm
    (cert ⟨_,Nat.mod_lt s (by decide)⟩ ⟨_,Nat.mod_lt m (by decide)⟩ (hmod ▸ hn))
  exact ⟨s*x,s*y,s*z, by rw [← he, ← h]; ring⟩

private def Atom (u : ℕ) : Prop := u = 0 ∨ IsPowerful u

private lemma atom (u v : ℕ) : Atom (u^2*v^3) := by
  by_cases hu : u = 0
  · exact Or.inl (by simp [hu])
  by_cases hv : v = 0
  · exact Or.inl (by simp [hv])
  refine Or.inr ⟨by positivity, ?_⟩
  intro q hq hd
  rcases hq.dvd_mul.mp hd with h | h
  · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hq.dvd_of_dvd_pow h) 2) _
  · exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd (hq.dvd_of_dvd_pow h) 2).trans
      (pow_dvd_pow v (by decide : 2 ≤ 3))) _

private def Form (p m : ℕ) : Prop :=
  ∃ x y z : ℤ, x^2 + 8*y^2 + 27*z^2 = (p : ℤ)^2*m

private lemma represent {p m : ℕ} (h : Form p m) :
    ∃ x y z : ℕ, Atom x ∧ Atom y ∧ Atom z ∧ x+y+z=p^2*m := by
  obtain ⟨x,y,z,h⟩ := h
  refine ⟨_,_,_,atom x.natAbs 1,atom y.natAbs 2,atom z.natAbs 3,?_⟩
  apply Int.ofNat_inj.mp
  push_cast
  simp only [sq_abs]
  linear_combination h

private def shuffle {R : Type} [Neg R] (k : ℕ) (x y z : R) : R × R × R :=
  let v := match k / 8 with
    | 0 => (x,y,z)
    | 1 => (x,z,y)
    | 2 => (y,x,z)
    | 3 => (y,z,x)
    | 4 => (z,x,y)
    | _ => (z,y,x)
  (if k%2=0 then v.1 else -v.1,
   if k/2%2=0 then v.2.1 else -v.2.1,
   if k/4%2=0 then v.2.2 else -v.2.2)

private lemma shuffle_properties (k : Fin 48) (x y z : ℤ) (hxy : x%2=y%2) (hyz : y%2=z%2) :
    let v := shuffle k x y z
    v.1^2+v.2.1^2+v.2.2^2=x^2+y^2+z^2 ∧
      v.1%2=v.2.1%2 ∧ v.2.1%2=v.2.2%2 := by
  fin_cases k <;> norm_num [shuffle] <;> omega

private lemma shuffle_cast (k : Fin 48) (x y z : ℤ) :
    let v := shuffle k x y z
    shuffle k (x : ZMod 7) (y : ZMod 7) (z : ZMod 7) =
      ((v.1 : ZMod 7),(v.2.1 : ZMod 7),(v.2.2 : ZMod 7)) := by
  fin_cases k <;> simp [shuffle]

-- Coordinates of the product with the quaternion (2,1,1,1).
private def Clears (t : ZMod 7) (v : ZMod 7 × ZMod 7 × ZMod 7) : Prop :=
  2*t-v.1-v.2.1-v.2.2=0 ∧ t+2*v.1+v.2.1-v.2.2=0 ∧
  t+2*v.2.1+v.2.2-v.1=0 ∧ t+2*v.2.2+v.1-v.2.1=0

private instance (t v) : Decidable (Clears t v) := by unfold Clears; infer_instance

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private lemma move_spec : ∀ a b c d : ZMod 7, a^2+b^2+c^2+d^2=0 →
    ∃ k : Fin 48, Clears a (shuffle k b c d) := by decide +kernel

private lemma orient (t x y z : ℤ)
    (hn : (7 : ℤ) ∣ t^2+x^2+y^2+z^2) (hxy : x%2=y%2) (hyz : y%2=z%2)
    (hx : 9 ∣ x) (hy : 9 ∣ y) (hz : 9 ∣ z) :
    ∃ b c d : ℤ, b^2+c^2+d^2=x^2+y^2+z^2 ∧ b%2=c%2 ∧ c%2=d%2 ∧
      9 ∣ b ∧ 9 ∣ c ∧ 9 ∣ d ∧
      7 ∣ 2*t-b-c-d ∧ 7 ∣ t+2*b+c-d ∧ 7 ∣ t+2*c+d-b ∧ 7 ∣ t+2*d+b-c := by
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hn
  push_cast at h
  obtain ⟨k,hg⟩ := move_spec _ _ _ _ h
  let v := shuffle k x y z
  rw [shuffle_cast k x y z] at hg
  obtain ⟨h1,h2,h3,h4⟩ := hg
  obtain ⟨hn',hbc,hcd⟩ := shuffle_properties k x y z hxy hyz
  have divs (j : Fin 48) :
      let u := shuffle j x y z
      9 ∣ u.1 ∧ 9 ∣ u.2.1 ∧ 9 ∣ u.2.2 := by
    fin_cases j <;> simp [shuffle,hx,hy,hz]
  obtain ⟨d1,d2,d3⟩ := divs k
  refine ⟨v.1,v.2.1,v.2.2,hn',hbc,hcd,d1,d2,d3,?_,?_,?_,?_⟩
  all_goals apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
  all_goals push_cast
  · exact h1
  · exact h2
  · exact h3
  · exact h4

-- The quaternion after division by seven has its last three coordinates
-- congruent modulo eighteen. Its first coordinate is twice the second modulo nine.
private def Frame (p : ℕ) : Prop :=
  ∃ b u v w : ℤ,
    (2*b+9*u)^2+b^2+(b+18*v)^2+(b+18*w)^2=(p : ℤ)

private lemma frame_of_norm (p : ℕ) (t x y z : ℤ)
    (hn : t^2+x^2+y^2+z^2=7*(p : ℤ)) (hxy : x%2=y%2) (hyz : y%2=z%2)
    (hx : 9 ∣ x) (hy : 9 ∣ y) (hz : 9 ∣ z) : Frame p := by
  obtain ⟨b,c,d,hs,hbc,hcd,db,dc,dd,⟨A,hA⟩,⟨B,hB⟩,⟨C,hC⟩,⟨D,hD⟩⟩ :=
    orient t x y z ⟨_,hn⟩ hxy hyz hx hy hz
  have hn' : t^2+b^2+c^2+d^2=7*(p : ℤ) := by linarith
  have idn : (2*t-b-c-d)^2+(t+2*b+c-d)^2+(t+2*c+d-b)^2+(t+2*d+b-c)^2 =
      7*(t^2+b^2+c^2+d^2) := by ring
  rw [hA,hB,hC,hD,hn'] at idn
  have diff (i j : ℤ) (di : 9 ∣ i) (dj : 9 ∣ j) (he : i%2=j%2) : 18 ∣ i-j := by
    obtain ⟨I,rfl⟩ := di
    obtain ⟨J,rfl⟩ := dj
    refine ⟨(I-J)/2,?_⟩
    omega
  obtain ⟨e,he⟩ := diff c b dc db hbc.symm
  obtain ⟨f,hf⟩ := diff d b dd db (hbc.trans hcd).symm
  obtain ⟨i,hi⟩ := db
  obtain ⟨j,hj⟩ := dc
  obtain ⟨l,hl⟩ := dd
  let u := -3*(A-2*B)+4*(-5*i-3*j+l)
  let v := 13*(e+2*f)-5*(C-B)
  let w := 13*(3*f-2*e)-5*(D-B)
  have hu : 2*B+9*u=A := by dsimp [u]; linarith only [hA,hB,hi,hj,hl]
  have hv : B+18*v=C := by dsimp [v]; linarith only [hB,hC,he,hf]
  have hw : B+18*w=D := by dsimp [w]; linarith only [hB,hD,he,hf]
  refine ⟨B,u,v,w,?_⟩
  rw [hu,hv,hw]
  linarith only [idn]

-- The map (X,Y,Z) ↦ (X+4Y+9Z,X+4Y-9Z,-2X+4Y) has squared length
-- 6*(X²+8Y²+27Z²). Conjugate a vector of squared length 6m by a
-- norm-p frame, allowing sign choices on the imaginary coordinates, and
-- apply the inverse map. The following expanded coordinates have integral
-- coefficients. At b=1 and u=v=w=0 they give the seed solutions for 49m.
private lemma frame_forms {p m : ℕ} (hf : Frame p)
    (hm : m ∈ ({7,15,23,87,111,119} : Finset ℕ)) : Form p m := by
  obtain ⟨b,u,v,w,hp⟩ := hf
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨10*b^2 - 162*u^2 + 108*v^2 - 216*w^2 - 18*b*u + 144*b*v + 144*b*w + 324*u*v + 324*u*w + 1512*v*w,
      - 270*v^2 + 216*w^2 - 27*b*v + 72*b*w + 81*u*v + 162*u*w - 54*v*w,
      3*b^2 + 27*u^2 + 72*v^2 - 108*w^2 + 24*b*u + 4*b*v + 4*b*w + 72*u*v + 72*u*w - 144*v*w, ?_⟩
    rw [← hp]
    push_cast
    ring
  · refine ⟨26*b^2 + 270*u^2 - 540*v^2 - 216*w^2 + 126*b*u + 216*b*v + 144*b*w + 540*u*v - 108*u*w + 1512*v*w,
      2*b^2 + 54*u^2 + 54*v^2 - 432*w^2 + 18*b*u - 27*b*v - 72*b*w - 297*u*v - 54*u*w - 54*v*w,
      1*b^2 + 9*u^2 - 216*v^2 - 36*w^2 + 8*b*u - 52*b*v + 44*b*w - 72*u*v + 216*u*w - 144*v*w, ?_⟩
    rw [← hp]
    push_cast
    ring
  · refine ⟨30*b^2 + 378*u^2 - 972*v^2 + 216*w^2 + 162*b*u + 288*b*w - 324*u*v + 108*u*w + 1944*v*w,
      5*b^2 + 27*u^2 + 162*v^2 - 540*w^2 + 18*b*u + 153*b*v - 36*b*w + 405*u*v + 54*u*w + 162*v*w,
      1*b^2 + 9*u^2 - 216*v^2 - 36*w^2 + 8*b*u - 12*b*v - 52*b*w + 144*u*v - 216*u*w - 288*v*w, ?_⟩
    rw [← hp]
    push_cast
    ring
  · refine ⟨62*b^2 + 162*u^2 + 1620*v^2 - 648*w^2 + 342*b*u + 216*b*v + 144*b*w + 972*u*v + 1620*u*w - 4536*v*w,
      7*b^2 + 81*u^2 + 810*v^2 - 324*w^2 + 36*b*u + 135*b*v + 180*b*w - 243*u*v + 810*u*w + 1134*v*w,
      1*b^2 - 135*u^2 - 216*v^2 + 540*w^2 - 48*b*u + 36*b*v + 108*b*w + 216*u*w, ?_⟩
    rw [← hp]
    push_cast
    ring
  · refine ⟨70*b^2 + 486*u^2 - 2268*v^2 + 3240*w^2 + 450*b*u + 216*b*v + 360*b*w + 2268*u*v + 324*u*w - 1944*v*w,
      8*b^2 - 243*u^2 + 810*v^2 - 324*w^2 - 45*b*u + 135*b*v + 18*b*w + 405*u*v + 162*u*w - 1458*v*w,
      1*b^2 - 27*u^2 + 216*v^2 + 108*w^2 - 24*b*u + 156*b*v + 60*b*w + 432*u*v - 216*u*w + 864*v*w, ?_⟩
    rw [← hp]
    push_cast
    ring
  · refine ⟨54*b^2 - 378*u^2 + 3348*v^2 - 2808*w^2 + 90*b*u + 504*b*v + 216*b*w + 540*u*v + 1188*u*w + 1512*v*w,
      19*b^2 + 216*u^2 + 54*v^2 + 216*w^2 + 171*b*u + 9*b*v + 90*b*w + 675*u*v + 594*u*w - 1998*v*w,
      1*b^2 - 99*u^2 - 216*v^2 + 396*w^2 - 32*b*u + 52*b*v + 172*b*w + 360*u*v + 216*u*w + 720*v*w, ?_⟩
    rw [← hp]
    push_cast
    ring

private lemma odd_coords {n x y z : ℕ} (hs : x^2+y^2+z^2=n) (hn : n % 8 = 3) :
    x%2=1 ∧ y%2=1 ∧ z%2=1 := by
  have tab : ∀ a b c : Fin 8, (a.val^2+b.val^2+c.val^2)%8=3 →
      a.val%2=1 ∧ b.val%2=1 ∧ c.val%2=1 := by decide
  have h : ((x%8)^2+(y%8)^2+(z%8)^2)%8=3 := by
    rw [← hs] at hn
    have hq (a : ℕ) := (Nat.mod_modEq a 8).pow 2
    exact Eq.trans (((hq x).add (hq y)).add (hq z)) hn
  have hh := tab ⟨_,Nat.mod_lt x (by decide)⟩ ⟨_,Nat.mod_lt y (by decide)⟩
    ⟨_,Nat.mod_lt z (by decide)⟩ h
  dsimp at hh
  omega

private lemma frame_double {p t n : ℕ} (hp : 7*p=t^2+324*n) (hn : Good (n%8)) : Frame p := by
  obtain ⟨x,y,z,hs⟩ := three hn
  have he : (7 : ℤ)*p = (t : ℤ)^2+324*n := by exact_mod_cast hp
  have hs' : (x : ℤ)^2+(y : ℤ)^2+(z : ℤ)^2=n := by exact_mod_cast hs
  apply frame_of_norm p t (18*x) (18*y) (18*z)
  · linear_combination 324*hs' - he
  all_goals omega

private lemma frame_single {p t n : ℕ} (hp : 7*p=t^2+81*n) (hn : n%8=3) : Frame p := by
  obtain ⟨x,y,z,hs⟩ := three (n := n) (Or.inr (Or.inr (Or.inl hn)))
  have ho := odd_coords hs hn
  have he : (7 : ℤ)*p = (t : ℤ)^2+81*n := by exact_mod_cast hp
  have hs' : (x : ℤ)^2+(y : ℤ)^2+(z : ℤ)^2=n := by exact_mod_cast hs
  apply frame_of_norm p t (9*x) (9*y) (9*z)
  · linear_combination 81*hs' - he
  all_goals omega

private def kernels : List ℕ := [7,15,23,87,111,119]

private abbrev Witness := ℕ × ℕ × ℕ
private abbrev Block := List Witness

private def checkBlock (p : ℕ) : List ℕ → Block → Bool
  | [], [] => true
  | m::ms, (x,y,z)::ws =>
    decide (x^2+8*y^2+27*z^2=p^2*m) && checkBlock p ms ws
  | _, _ => false

private lemma block_sound (p m : ℕ) {ms : List ℕ} {ws : Block}
    (hb : checkBlock p ms ws = true) (hm : m ∈ ms) : Form p m := by
  induction ms generalizing ws with
  | nil => simp at hm
  | cons a as ih =>
    cases ws with
    | nil => simp [checkBlock] at hb
    | cons w ws =>
      obtain ⟨x,y,z⟩ := w
      simp only [checkBlock,Bool.and_eq_true,decide_eq_true_eq] at hb
      rcases List.mem_cons.mp hm with rfl | h
      · exact ⟨x,y,z,by exact_mod_cast hb.1⟩
      · exact ih hb.2 h

-- One row per residue class 37+6i modulo 2592. The initial blocks supply
-- direct witnesses (or nothing, when that term is composite) until some
-- square can be subtracted from 7p.
private def validate (p : ℕ) : List Block → Bool
  | [] => decide (∃ t < 240, t^2 ≤ 7*p ∧ ((7*p-t^2)%81=0 ∧ (7*p-t^2)/81%8=3 ∨
      (7*p-t^2)%324=0 ∧ Good ((7*p-t^2)/324%8)))
  | b::bs => (checkBlock p kernels b || decide (∃ d : ℕ, d < 90 ∧ 1 < d ∧ d < p ∧ d ∣ p)) &&
      validate (p+2592) bs

private lemma row_sound (p k : ℕ) (bs : List Block) (hv : validate p bs = true)
    {m : ℕ} (hm : m ∈ kernels) (hq : (p+2592*k).Prime) :
    Frame (p+2592*k) ∨ Form (p+2592*k) m := by
  induction bs generalizing p k with
  | nil =>
    left
    simp only [validate, decide_eq_true_eq] at hv
    obtain ⟨t, -, ht, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hv
    · exact frame_single (t := t) (n := (7*p-t^2)/81+224*k) (by omega) (by omega)
    · exact frame_double (t := t) (n := (7*p-t^2)/324+56*k) (by omega)
        (by rwa [show ((7*p-t^2)/324+56*k)%8 = (7*p-t^2)/324%8 by omega])
  | cons b bs ih =>
    simp only [validate, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hv
    cases k with
    | zero =>
      right
      rcases hv.1 with h | ⟨d, -, h1, h2, h3⟩
      · simpa using block_sound p m h hm
      · exact absurd hq (Nat.not_prime_of_dvd_of_lt h3 h1 (by simpa using h2))
    | succ k =>
      have h := ih (p+2592) k hv.2 (by rwa [show p+2592+2592*k = p+2592*(k+1) by omega])
      rwa [show p+2592*(k+1) = p+2592+2592*k by omega]

private def rows : List (List Block) := [
  [],
  [[(10,39,5),(146,23,9),(150,50,1),(350,65,13),(422,58,3),(174,154,1)],[]],
  [],
  [[],[(6970,240,13),(10142,529,3),(12630,452,5),(23734,2405,1),(25034,4345,3),(13314,9059,1)],[]],
  [[(98,45,3),(230,19,1),(6,103,5),(470,113,5),(614,64,11),(354,199,5)]],
  [[(106,42,15),(250,14,11),(198,89,5),(598,62,9),(590,137,1),(654,115,5)]],
  [[(58,63,9),(190,74,1),(150,110,11),(442,182,11),(758,46,1),(174,274,11)]],
  [[(170,42,5),(290,32,7),(90,130,3),(734,19,7),(826,35,5),(858,28,3)]],
  [[]],
  [[]],
  [[(226,42,5),(370,16,9),(378,95,7),(790,149,25),(974,109,5),(1050,46,3)]],
  [[(250,30,13),(394,22,1),(378,109,15),(802,187,1),(1078,44,1),(462,362,5)]],
  [[(266,39,3),(410,17,17),(210,169,5),(878,181,5),(1066,151,1),(1158,95,5)],[]],
  [[]],
  [[]],
  [[(58,117,1),(490,8,7),(66,214,3),(1130,125,7),(1286,130,7),(246,482,3)]],
  [[]],
  [],
  [[]],
  [[(386,36,3),(566,52,1),(402,212,11),(1282,206,5),(1586,44,1),(1458,271,1)]],
  [[(398,42,1),(454,143,1),(738,26,25),(1354,197,5),(1598,151,1),(1566,245,5)]],
  [],
  [[]],
  [[]],
  [],
  [[],[],[]],
  [[(502,33,1),(622,146,7),(774,179,7),(1474,365,9),(1358,535,5),(1146,623,23)]],
  [[(526,6,3),(710,106,1),(114,335,1),(1750,217,15),(2014,206,1),(282,761,1)]],
  [[]],
  [[(146,189,13),(734,127,1),(822,208,9),(1162,560,23),(2222,22,5),(1782,515,5)]],
  [[]],
  [[(514,102,5),(862,14,7),(762,265,7),(1990,209,25),(2162,325,5),(1542,665,9)]],
  [],
  [],
  [],
  [[]],
  [[]],
  [],
  [[]],
  [[(698,51,15),(938,166,7),(1170,200,3),(2506,109,23),(2834,122,7),(2082,742,3)]],
  [],
  [],
  [],
  [],
  [[]],
  [],
  [],
  [],
  [[]],
  [[(298,291,5),(1162,191,7),(1338,302,1),(3082,1,35),(3394,283,7),(2082,1043,3)],[]],
  [],
  [[],[],[(10822,3477,9),(20638,2009,3),(12210,8318,5),(42938,10087,1),(57934,2075,13),(59886,2471,1)]],
  [],
  [[]],
  [[],[(7790,210,13),(10718,1411,3),(13698,1271,15),(24142,4688,11),(27802,4937,3),(29874,4261,1)]],
  [],
  [[(794,207,5),(838,416,3),(1782,55,3),(3074,575,19),(3842,292,3),(3906,403,3)],[]],
  [],
  [],
  [[],[],[]],
  [[(994,120,1),(1534,37,1),(1902,29,5),(2626,923,5),(4118,259,1),(4218,347,5)]],
  [],
  [],
  [],
  [],
  [],
  [],
  [[(998,210,3),(1406,338,1),(2058,157,1),(3770,565,1),(4214,674,1),(4782,91,1)]],
  [[]],
  [[]],
  [[(1162,117,9),(1594,272,1),(2178,86,5),(4006,515,1),(4802,124,1),(4926,271,1)]],
  [],
  [[]],
  [[]],
  [[]],
  [],
  [[]],
  [[(1262,135,13),(1906,113,1),(2190,341,5),(4654,16,7),(5222,215,1),(4854,871,5)]],
  [[]],
  [[]],
  [],
  [[(1382,18,9),(1922,226,3),(2118,475,3),(4370,766,15),(5174,670,3),(3582,1570,1)]],
  [[]],
  [[]],
  [],
  [],
  [[],[]],
  [[],[]],
  [[]],
  [],
  [],
  [],
  [],
  [[]],
  [[(442,540,3),(2306,112,1),(2802,238,11),(4630,1117,15),(5630,1024,17),(5658,1171,1)]],
  [[(830,486,5),(2338,86,7),(1758,820,13),(4082,1387,9),(6034,749,5),(2310,2194,3)]],
  [[(1426,273,5),(2062,416,3),(2934,61,13),(5710,100,17),(6218,617,7),(3822,1940,1)]],
  [],
  [[]],
  [[(634,546,3),(1658,634,17),(2874,335,1),(5422,809,15),(6146,896,1),(6882,49,1)]],
  [[],[(2654,2871,3),(9046,3053,1),(15174,1093,5),(27362,4450,7),(28022,6820,11),(26538,8189,11)]],
  [],
  [[]],
  [],
  [[(1622,231,5),(2510,178,3),(3114,208,15),(5866,671,3),(6550,836,13),(7182,227,3)]],
  [[],[(6718,1911,5),(12502,614,3),(15450,835,13),(30386,301,3),(32474,3943,7),(30270,6592,1)],[(13982,2349,5),(19514,4073,9),(26694,3058,15),(54574,76,17),(61474,1618,3),(63126,3335,3)]],
  [[(1162,477,1),(2606,8,9),(3126,284,3),(5318,1177,39),(6962,475,5),(6402,1270,19)]],
  [],
  [],
  [],
  [],
  [],
  [[(658,621,5),(2390,478,3),(3030,545,13),(6554,311,13),(7190,716,3),(7722,154,1)]],
  [[],[(8746,87,5),(12674,653,9),(15030,1790,1),(29290,3419,35),(26962,7802,13),(35934,1127,3)],[]],
  [[]],
  [],
  [[(1618,378,1),(2710,299,1),(3414,296,7),(6266,967,5),(5302,1985,15),(4302,2383,5)]],
  [],
  [[]],
  [[(1978,66,5),(2578,476,7),(3330,485,7),(6890,442,35),(5750,1921,27),(7878,794,19)],[(8818,243,1),(9194,3223,11),(11214,4051,7),(24302,6907,39),(33242,4115,5),(35934,2198,3)]],
  [[(1930,189,5),(2818,286,3),(3630,20,1),(6506,970,1),(6602,1582,3),(7986,743,3)]],
  [],
  [],
  [],
  [[]],
  [],
  [],
  [[]],
  [],
  [],
  [],
  [],
  [],
  [],
  [[]],
  [[],[],[]],
  [],
  [],
  [[]],
  [[]],
  [],
  [],
  [],
  [],
  [[]],
  [],
  [[]],
  [],
  [],
  [],
  [],
  [[]],
  [],
  [],
  [],
  [[(2558,3,9),(3514,458,1),(4422,494,5),(8642,913,1),(10162,257,3),(10458,488,5)],[(2234,3234,13),(13562,871,3),(14622,3113,1),(33062,1054,5),(25394,9754,1),(37086,4061,15)]],
  [],
  [],
  [],
  [],
  [],
  [],
  [[(1598,756,5),(3734,407,11),(3210,1280,13),(9374,296,3),(9862,1403,5),(9042,2219,9)]],
  [[],[(6058,2607,9),(13198,1619,3),(7050,5585,1),(28786,6157,15),(33758,6170,15),(22974,11294,11)]],
  [[(2518,345,13),(3926,167,1),(4890,89,5),(7862,1900,7),(10226,1180,5),(654,3931,5)]],
  [],
  [],
  [],
  [],
  [],
  [],
  [[(2786,135,9),(3998,346,17),(1338,1739,15),(9722,688,11),(10078,1727,3),(7374,3164,11)]],
  [],
  [],
  [],
  [[(1322,903,1),(4142,266,7),(4794,724,3),(9454,1295,9),(9362,2332,7),(11490,1036,3)],[],[(13582,3369,15),(18934,5378,9),(29190,2560,3),(58486,296,3),(59938,9827,5),(66378,5849,9)]],
  [[(2734,333,5),(2582,1186,3),(5190,260,1),(8342,2072,1),(11338,712,3),(3498,4030,1)]],
  [],
  [],
  [[],[]],
  [[(778,1008,1),(4246,293,1),(4422,1069,5),(8474,2143,5),(11746,256,5),(11286,1624,9)]],
  [],
  [[(34,1056,3),(3890,706,1),(3570,1439,15),(9982,1186,5),(10834,1736,1),(11682,1379,1)]],
  [[],[(9022,1407,1),(13790,1508,7),(17874,16,3),(34130,2335,7),(29878,9008,7),(20574,12398,3)]],
  [],
  [],
  [[(2506,615,1),(4274,457,11),(5058,790,3),(9778,1583,9),(10298,2278,7),(8022,3425,9)]],
  [[],[],[(15310,2430,3),(23890,2024,1),(24210,6512,5),(52318,9767,1),(66758,1078,17),(51534,16325,15)]],
  [],
  [],
  [[]],
  [],
  [],
  [],
  [[(1622,966,5),(4642,104,7),(210,2035,7),(10754,1109,7),(11162,2107,5),(12678,1168,3)]],
  [],
  [[(478,1122,1),(3778,986,27),(5802,149,5),(10970,979,5),(11630,1873,1),(13218,217,5)]],
  [],
  [],
  [[(3250,75,1),(4382,664,7),(5862,247,9),(11474,151,7),(10378,2750,9),(4038,4528,3)],[(6274,2805,1),(14798,176,7),(18282,490,3),(32894,4867,25),(36394,6101,5),(39246,4987,23)]],
  [],
  [],
  [[(550,1152,5),(4802,206,7),(5850,455,7),(11362,910,3),(13118,367,5),(11922,2332,3)]],
  [],
  [[]],
  [],
  [],
  [],
  [[]],
  [],
  [],
  [[(3430,120,13),(3634,1238,1),(5778,841,15),(10342,2257,1),(12038,2333,3),(13746,1279,1)]],
  [[]],
  [],
  [[(2654,804,3),(4882,541,3),(2454,2065,1),(12058,896,5),(13210,1549,3),(14358,433,17)]],
  [[(2738,777,1),(5062,314,7),(5598,1070,13),(10678,2213,9),(12578,2158,7),(9930,3724,3)],[(7490,2535,1),(15178,26,7),(10518,5507,9),(32978,5575,7),(39638,4087,5),(12354,14470,3)],[]],
  [],
  [],
  [],
  [[],[(10310,561,25),(14842,1271,3),(270,6685,1),(35314,3632,5),(41458,934,1),(22314,13001,1)]],
  [[]],
  [],
  [],
  [[]],
  [[(3526,336,23),(5330,157,7),(6126,890,1),(7658,3661,45),(10114,3698,3),(4122,5123,3)]],
  [],
  [[]],
  [],
  [[]],
  [],
  [],
  [[(1886,1152,5),(5282,556,7),(4434,1834,13),(13250,275,7),(14062,1838,7),(1626,5458,13)]],
  [],
  [[]],
  [],
  [],
  [],
  [[(2434,1059,13),(5650,31,1),(6978,182,9),(13262,1079,5),(15262,647,15),(4854,5359,5)]],
  [],
  [[(3890,42,5),(5398,644,7),(4722,1853,9),(13498,869,25),(14606,1832,7),(14982,2032,13)]],
  [],
  [],
  [[(3602,564,5),(5750,151,21),(4458,1972,19),(13874,224,3),(14494,2122,7),(4830,5483,9)]],
  [],
  [],
  [],
  [[]],
  [],
  [],
  [],
  [],
  [[(3850,480,3),(5974,13,29),(6630,1162,5),(13910,1306,5),(15626,1585,13),(16374,1379,1)]],
  [[(742,1425,3),(5966,223,1),(7026,853,5),(12446,2594,23),(16282,392,5),(16662,994,9)]],
  [[]],
  [[]],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [[],[(10606,1266,3),(15158,2201,3),(20274,295,1),(36754,5081,33),(39562,7262,15),(19158,14846,11)]],
  [],
  [],
  [[(1390,1470,3),(5650,1076,1),(7890,335,1),(10874,3883,15),(16958,1466,1),(10266,5260,5)]],
  [],
  [[(4390,162,25),(5950,893,7),(6918,1423,19),(15314,989,3),(16150,2459,7),(17418,1874,1)]],
  [[],[]],
  [],
  [[],[],[(17962,990,3),(22634,4948,1),(30858,4087,1),(55550,11300,11),(72166,2014,1),(68658,10631,1)]],
  [],
  [[(3842,825,3),(3926,1867,1),(3306,2633,5),(13418,2981,5),(16978,2005,1),(17406,2251,5)]],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [[(4666,339,23),(4474,1892,1),(1686,2995,1),(16670,733,15),(18230,1861,3),(16062,4000,5)]],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [[]],
  [[]],
  [[(2314,1536,23),(7190,178,3),(8262,1193,19),(17330,350,1),(18514,2282,3),(16098,4373,13)]],
  [],
  [],
  [],
  [],
  [],
  [[]],
  [[]],
  [[]],
  [],
  [],
  [[]],
  [[(1610,1716,15),(4894,2003,1),(8382,1400,7),(16906,2215,21),(18266,3184,5),(18918,3293,5)]],
  [],
  [],
  [],
  [],
  [],
  [[]],
  [],
  [],
  [],
  [],
  [],
  [[]],
  [],
  [],
  [],
  [[(3094,1551,3),(6670,1469,1),(9726,107,5),(17438,2600,7),(20458,2192,5),(6930,7432,9)]],
  [],
  [],
  [[],[(11590,1428,5),(16838,2216,7),(11586,6715,9),(38866,6724,13),(45382,6415,21),(27366,15050,3)]],
  [[(5134,627,5),(7594,833,9),(9834,169,13),(18386,1892,15),(20302,2638,3),(22170,1121,3)]],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [[(1078,1962,19),(6718,1709,13),(7530,2458,5),(19042,2083,1),(13918,6257,3),(7926,7751,1)]],
  [[(5062,903,1),(8290,142,7),(9366,1496,3),(17590,3356,35),(22558,335,5),(23346,428,3)],[],[]],
  [],
  [],
  [],
  [],
  [],
  [[(5566,531,3),(8426,167,1),(4986,3247,5),(17542,3629,5),(18826,4645,15),(23394,1489,5)]],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [[]],
  [],
  [[(3502,1689,15),(7250,1682,7),(2238,3713,9),(19498,2645,7),(22882,2027,5),(11178,7678,3)]],
  [],
  [[(5954,24,23),(6878,1894,3),(9570,1766,15),(20762,1105,3),(18682,5165,9),(24222,1426,1)]],
  [],
  [[]],
  [],
  [],
  [],
  [],
  [],
  [],
  [[]],
  [[(5354,1044,3),(7634,1652,1),(10482,1273,1),(21170,1435,1),(23666,2023,3),(19818,5509,1)],[(3250,4440,13),(18662,1241,3),(8682,7726,5),(45218,2417,31),(45230,8822,1),(27594,16199,1)]],
  [[]],
  [],
  [],
  [],
  [],
  [],
  [],
  [[]],
  [],
  [],
  [],
  [[(4958,1377,1),(9122,496,7),(4902,3650,3),(18530,4340,3),(24310,2218,9),(25794,1142,3)],[]],
  [],
  [],
  [],
  [[]],
  [],
  [],
  [],
  [[]],
  [],
  [],
  [],
  [[],[]],
  [],
  [],
  [],
  [],
  [],
  [],
  [[]],
  [],
  [],
  [],
  [],
  [[],[(12790,1575,1),(19510,1246,9),(23154,2885,9),(47354,2161,7),(53906,592,7),(11802,19297,23)]],
  [],
  [],
  [[]],
  [],
  [[(6746,180,1),(9874,268,11),(12150,587,5),(22310,2981,5),(26938,104,11),(21234,6395,5)]],
  [[]],
  [],
  [],
  [[]],
  [[]],
  [],
  [[]],
  [],
  [],
  [[(3826,2040,19),(8134,2138,1),(4806,4099,17),(24022,1532,11),(27022,1937,3),(23298,5833,15)]],
  [[],[]]]

private def row (i : ℕ) : List Block := rows[i]!

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma valid_rows : ∀ i : Fin 432, validate (37+6*i.val) (row i.val) = true := by
  decide +kernel

private lemma covers {p m : ℕ} (hp : 37 ≤ p) (hmod : p%6=1) (hq : p.Prime)
    (hm : m ∈ ({7,15,23,87,111,119} : Finset ℕ)) : Form p m := by
  let j := (p-37)/6
  let i : Fin 432 := ⟨j%432,Nat.mod_lt _ (by decide)⟩
  let k := j/432
  have he : 37+6*i.val+2592*k = p := by dsimp [i,k,j]; omega
  have hk : m ∈ kernels := by
    simpa [kernels] using hm
  have hr := row_sound (37+6*i.val) k (row i.val) (valid_rows i) hk (he ▸ hq)
  rw [he] at hr
  exact hr.elim (fun h => frame_forms h hm) id

end PowerfulRotations

theorem OMA.solution : OMA.R_oeis_a056828_R1_H2_R1.H2 := by
  intro m hm p hp hlarge hmod _
  have hodd := hp.odd_of_ne_two (by omega)
  have h2 := Nat.odd_iff.mp hodd
  exact PowerfulRotations.represent (PowerfulRotations.covers (by omega) (by omega) hp hm)
