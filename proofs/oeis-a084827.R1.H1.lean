import OMAReductions.R_oeis_a084827_R1
/-!
Rules out the six boundary packings in the first premise of the OEIS A084827
reduction contributed by @Air-crypto. The corresponding separation bounds are
classical Tammes problems. See Schütte and van der Waerden, Danzer's *Finite
point-sets on S² with minimum distance as large as possible* (1986), and
Henry Cohn's table at https://cohn.mit.edu/spherical-codes/.

For thirteen centers the proof uses a positive definite degree-five polynomial,
with a rational sum-of-squares decomposition on the unit sphere. For the other
sizes, choose a center as the north pole. On a stereographic radial rectangle,
a pair at bounded angular separation is excluded by four integer corner
inequalities and separate concavity. Summing the angular lower bounds around a
cycle excludes the corresponding box. The checker transports such exclusions
along cyclic subsequences and joins overlapping radial intervals. For odd
sizes, points in small antipodal caps form a matching. An unmatched pole gives
the common lower radial bound used by the checker.

The radial intervals cover real radii and have endpoints on the 1/512 grid.
A turn has 2,048 angular ticks. The cosine lower bounds have denominator 2^48.
Packet tags 0, 1, and 2 encode an interval join, a forbidden pair, and an
angular cycle. A bit mask selects the rows exported by each block. Blocks of at most 96
steps check each exported box against its computed value. In a join, the
child intervals overlap in one coordinate. The resulting box takes their
union there and their intersection elsewhere. For each size, a single final
box covers the whole permitted radial range. The bound for volume 26 uses
the original Euclidean norm and center separation directly.
-/

noncomputable section
open Finset
namespace SphereSmall
abbrev V := Fin 3 → ℝ
def dot (x y : V) := x 0*y 0+x 1*y 1+x 2*y 2
def sqNorm (x : V) := x 0^2+x 1^2+x 2^2
def F (t : ℝ) := (1000*t-481)*(10*t+9)^2*(3*t+1)^2
def PosKernel (f : V → V → ℝ) := ∀ (N : ℕ) (x : Fin N → V), 0 ≤ ∑ i, ∑ j, f (x i) (x j)
theorem weight_pos (w : ℝ) (hw : 0≤w) (f : V → ℝ) :
    PosKernel (fun x y => w*f x*f y) := by
  intro N x
  simp_rw [←Finset.mul_sum]
  have eqn : (∑ i, w*f (x i)*(∑ j, f (x j)))=w*(∑ i,f (x i))^2 := by
    rw [←Finset.sum_mul,←Finset.mul_sum];ring
  rw [eqn]
  exact mul_nonneg hw (sq_nonneg _)
theorem add_pos {f g : V → V → ℝ} (hf : PosKernel f) (hg : PosKernel g) :
    PosKernel (fun x y => f x y+g x y) := by
  intro N v
  simp only [Finset.sum_add_distrib]
  exact add_nonneg (hf N v) (hg N v)
private def h4n0 (x : V) : ℝ := x 2^4 + ((-64777:ℝ)/102286)*x 1^2*x 2^2 + ((-22163:ℝ)/102286)*x 1^4 + ((-64777:ℝ)/102286)*x 0^2*x 2^2 + ((-22163:ℝ)/51143)*x 0^2*x 1^2 + ((-22163:ℝ)/102286)*x 0^4
private def h4n1 (x : V) : ℝ := x 1*x 2^3 + ((-6817:ℝ)/89783)*x 1^3*x 2 + ((-6817:ℝ)/89783)*x 0^2*x 1*x 2
private def h4n2 (x : V) : ℝ := x 1^2*x 2^2 + ((-2687144291:ℝ)/23826609409)*x 1^4 + ((-5118589729:ℝ)/23826609409)*x 0^2*x 2^2 + ((-4677004920:ℝ)/23826609409)*x 0^2*x 1^2 + ((-1989860629:ℝ)/23826609409)*x 0^4
private def h4n3 (x : V) : ℝ := x 1^3*x 2 + ((-6817:ℝ)/82966)*x 0^2*x 1*x 2
private def h4n4 (x : V) : ℝ := x 1^4 + ((-12380748583:ℝ)/14568165872)*x 0^2*x 2^2 + ((-14774769911:ℝ)/14568165872)*x 0^2*x 1^2 + ((-66489:ℝ)/175592)*x 0^4
private def h4n5 (x : V) : ℝ := x 0*x 2^3 + ((-6817:ℝ)/89783)*x 0*x 1^2*x 2 + ((-6817:ℝ)/89783)*x 0^3*x 2
private def h4n6 (x : V) : ℝ := x 0*x 1*x 2^2 + ((-6817:ℝ)/282983)*x 0*x 1^3 + ((-6817:ℝ)/282983)*x 0^3*x 1
private def h4n7 (x : V) : ℝ := x 0*x 1^2*x 2 + ((-6817:ℝ)/262532)*x 0^3*x 2
private def h4n8 (x : V) : ℝ := x 0*x 1^3 + ((-20451:ℝ)/262532)*x 0^3*x 1
private def h4n9 (x : V) : ℝ := x 0^2*x 2^2 + ((-504613:ℝ)/1251307)*x 0^2*x 1^2 + ((-248898:ℝ)/1251307)*x 0^4
private def h4n10 (x : V) : ℝ := x 0^2*x 1*x 2
private def h4n11 (x : V) : ℝ := x 0^2*x 1^2 + ((-1:ℝ)/3)*x 0^4
private def h4n12 (x : V) : ℝ := x 0^3*x 2
private def h4n13 (x : V) : ℝ := x 0^3*x 1
private def K4 (x y : V) := ((3784582:ℝ)/3)*h4n0 x*h4n0 y + (6643942:ℝ)*h4n1 x*h4n1 y + ((881584548133:ℝ)/102286)*h4n2 x*h4n2 y + ((593074154400:ℝ)/89783)*h4n3 x*h4n3 y + ((26034769229851200:ℝ)/23826609409)*h4n4 x*h4n4 y + (6643942:ℝ)*h4n5 x*h4n5 y + (20940742:ℝ)*h4n6 x*h4n6 y + ((1876683748800:ℝ)/89783)*h4n7 x*h4n7 y + ((1876683748800:ℝ)/282983)*h4n8 x*h4n8 y + ((27067206603865785:ℝ)/3642041468)*h4n9 x*h4n9 y + ((865245910200:ℝ)/41483)*h4n10 x*h4n10 y + ((7787213191800:ℝ)/1251307)*h4n11 x*h4n11 y + ((432622955100:ℝ)/65633)*h4n12 x*h4n12 y + ((432622955100:ℝ)/65633)*h4n13 x*h4n13 y
private theorem pos4 : PosKernel K4 := by
  exact (add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (weight_pos ((3784582:ℝ)/3) (by norm_num) h4n0) (weight_pos (6643942:ℝ) (by norm_num) h4n1)) (weight_pos ((881584548133:ℝ)/102286) (by norm_num) h4n2)) (weight_pos ((593074154400:ℝ)/89783) (by norm_num) h4n3)) (weight_pos ((26034769229851200:ℝ)/23826609409) (by norm_num) h4n4)) (weight_pos (6643942:ℝ) (by norm_num) h4n5)) (weight_pos (20940742:ℝ) (by norm_num) h4n6)) (weight_pos ((1876683748800:ℝ)/89783) (by norm_num) h4n7)) (weight_pos ((1876683748800:ℝ)/282983) (by norm_num) h4n8)) (weight_pos ((27067206603865785:ℝ)/3642041468) (by norm_num) h4n9)) (weight_pos ((865245910200:ℝ)/41483) (by norm_num) h4n10)) (weight_pos ((7787213191800:ℝ)/1251307) (by norm_num) h4n11)) (weight_pos ((432622955100:ℝ)/65633) (by norm_num) h4n12)) (weight_pos ((432622955100:ℝ)/65633) (by norm_num) h4n13))
set_option maxHeartbeats 4000000 in
private theorem expansion4 (x y : V) : K4 x y = ((-820031:ℝ)/3)*(dot x y)^0*(sqNorm x * sqNorm y)^2 + (-252229:ℝ)*(dot x y)^2*(sqNorm x * sqNorm y)^1 + (1787100:ℝ)*(dot x y)^4*(sqNorm x * sqNorm y)^0 := by
  simp only [K4,h4n0,h4n1,h4n2,h4n3,h4n4,h4n5,h4n6,h4n7,h4n8,h4n9,h4n10,h4n11,h4n12,h4n13,dot,sqNorm]
  ring
private def h5n0 (x : V) : ℝ := x 2^5 + ((181244:ℝ)/750917)*x 1^2*x 2^3 + ((-119673:ℝ)/750917)*x 1^4*x 2 + ((181244:ℝ)/750917)*x 0^2*x 2^3 + ((-239346:ℝ)/750917)*x 0^2*x 1^2*x 2 + ((-119673:ℝ)/750917)*x 0^4*x 2
private def h5n1 (x : V) : ℝ := x 1*x 2^4 + ((340808:ℝ)/1130699)*x 1^3*x 2^2 + ((-39891:ℝ)/1130699)*x 1^5 + ((340808:ℝ)/1130699)*x 0^2*x 1*x 2^2 + ((-79782:ℝ)/1130699)*x 0^2*x 1^3 + ((-39891:ℝ)/1130699)*x 0^4*x 1
private def h5n2 (x : V) : ℝ := x 1^2*x 2^3 + ((13157426267:ℝ)/70835531267)*x 1^4*x 2 + ((-2549305569:ℝ)/141671062534)*x 0^2*x 2^3 + ((21046886965:ℝ)/141671062534)*x 0^2*x 1^2*x 2 + ((-5267965569:ℝ)/141671062534)*x 0^4*x 2
private def h5n3 (x : V) : ℝ := x 1^3*x 2^2 + ((12285896267:ℝ)/305034071267)*x 1^5 + ((53697523293:ℝ)/610068142534)*x 0^2*x 1*x 2^2 + ((1587515827:ℝ)/610068142534)*x 0^2*x 1^3 + ((-22984276707:ℝ)/610068142534)*x 0^4*x 1
private def h5n4 (x : V) : ℝ := x 1^4*x 2 + ((-30151298543:ℝ)/500216640272)*x 0^2*x 2^3 + ((130352406661:ℝ)/500216640272)*x 0^2*x 1^2*x 2 + ((-39891:ℝ)/1272052)*x 0^4*x 2
private def h5n5 (x : V) : ℝ := x 1^5 + ((-150756492715:ℝ)/500216640272)*x 0^2*x 1*x 2^2 + ((116749682625:ℝ)/500216640272)*x 0^2*x 1^3 + ((-199455:ℝ)/1272052)*x 0^4*x 1
private def h5n6 (x : V) : ℝ := x 0*x 2^4 + ((340808:ℝ)/1130699)*x 0*x 1^2*x 2^2 + ((-39891:ℝ)/1130699)*x 0*x 1^4 + ((340808:ℝ)/1130699)*x 0^3*x 2^2 + ((-79782:ℝ)/1130699)*x 0^3*x 1^2 + ((-39891:ℝ)/1130699)*x 0^5
private def h5n7 (x : V) : ℝ := x 0*x 1*x 2^3 + ((42059:ℝ)/192059)*x 0*x 1^3*x 2 + ((42059:ℝ)/192059)*x 0^3*x 1*x 2
private def h5n8 (x : V) : ℝ := x 0*x 1^2*x 2^2 + ((4986830459:ℝ)/71783724209)*x 0*x 1^4 + ((17899174431:ℝ)/574269793672)*x 0^3*x 2^2 + ((32233218103:ℝ)/574269793672)*x 0^3*x 1^2 + ((-7661425569:ℝ)/574269793672)*x 0^5
private def h5n9 (x : V) : ℝ := x 0*x 1^3*x 2 + ((42059:ℝ)/234118)*x 0^3*x 1*x 2
private def h5n10 (x : V) : ℝ := x 0*x 1^4 + ((-30151298543:ℝ)/422961324688)*x 0^3*x 2^2 + ((121817626145:ℝ)/422961324688)*x 0^3*x 1^2 + ((-119673:ℝ)/3613232)*x 0^5
private def h5n11 (x : V) : ℝ := x 0^2*x 2^3 + ((94404713648578:ℝ)/588436517841703)*x 0^2*x 1^2*x 2 + ((434152539362437:ℝ)/2353746071366812)*x 0^4*x 2
private def h5n12 (x : V) : ℝ := x 0^2*x 1*x 2^2 + ((94404713648578:ℝ)/1576500126227953)*x 0^2*x 1^3 + ((434152539362437:ℝ)/6306000504911812)*x 0^4*x 1
private def h5n13 (x : V) : ℝ := x 0^2*x 1^2*x 2 + ((4416203393:ℝ)/75668118572)*x 0^4*x 2
private def h5n14 (x : V) : ℝ := x 0^2*x 1^3 + ((13248610179:ℝ)/75668118572)*x 0^4*x 1
private def h5n15 (x : V) : ℝ := x 0^3*x 2^2 + ((117227132537437:ℝ)/11343507340757437)*x 0^3*x 1^2 + ((456429241146187:ℝ)/11343507340757437)*x 0^5
private def h5n16 (x : V) : ℝ := x 0^3*x 1*x 2
private def h5n17 (x : V) : ℝ := x 0^3*x 1^2 + ((3899138393:ℝ)/97905624286)*x 0^5
private def h5n18 (x : V) : ℝ := x 0^4*x 2
private def h5n19 (x : V) : ℝ := x 0^4*x 1
private def h5n20 (x : V) : ℝ := x 0^5
private def K5 (x y : V) := (1501834:ℝ)*h5n0 x*h5n0 y + (6784194:ℝ)*h5n1 x*h5n1 y + ((8500263752040:ℝ)/750917)*h5n2 x*h5n2 y + ((12201362850680:ℝ)/1130699)*h5n3 x*h5n3 y + ((450194976244800000:ℝ)/70835531267)*h5n4 x*h5n4 y + ((450194976244800000:ℝ)/305034071267)*h5n5 x*h5n5 y + (6784194:ℝ)*h5n6 x*h5n6 y + (23047080:ℝ)*h5n7 x*h5n7 y + ((34456187620320:ℝ)/1130699)*h5n8 x*h5n8 y + ((4214124000000:ℝ)/192059)*h5n9 x*h5n9 y + ((475831490274000000:ℝ)/71783724209)*h5n10 x*h5n10 y + ((353061910705021800:ℝ)/31263540017)*h5n11 x*h5n11 y + ((945900075736771800:ℝ)/31263540017)*h5n12 x*h5n12 y + ((17632513673037487125000:ℝ)/588436517841703)*h5n13 x*h5n13 y + ((17632513673037487125000:ℝ)/1576500126227953)*h5n14 x*h5n14 y + ((283587683518935925:ℝ)/26435082793)*h5n15 x*h5n15 y + ((2485593000000:ℝ)/117059)*h5n16 x*h5n16 y + ((121676767192955799000000:ℝ)/11343507340757437)*h5n17 x*h5n17 y + ((118001818829812500:ℝ)/18917029643)*h5n18 x*h5n18 y + ((118001818829812500:ℝ)/18917029643)*h5n19 x*h5n19 y + ((70801091297887500:ℝ)/48952812143)*h5n20 x*h5n20 y
private theorem pos5 : PosKernel K5 := by
  exact (add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (weight_pos (1501834:ℝ) (by norm_num) h5n0) (weight_pos (6784194:ℝ) (by norm_num) h5n1)) (weight_pos ((8500263752040:ℝ)/750917) (by norm_num) h5n2)) (weight_pos ((12201362850680:ℝ)/1130699) (by norm_num) h5n3)) (weight_pos ((450194976244800000:ℝ)/70835531267) (by norm_num) h5n4)) (weight_pos ((450194976244800000:ℝ)/305034071267) (by norm_num) h5n5)) (weight_pos (6784194:ℝ) (by norm_num) h5n6)) (weight_pos (23047080:ℝ) (by norm_num) h5n7)) (weight_pos ((34456187620320:ℝ)/1130699) (by norm_num) h5n8)) (weight_pos ((4214124000000:ℝ)/192059) (by norm_num) h5n9)) (weight_pos ((475831490274000000:ℝ)/71783724209) (by norm_num) h5n10)) (weight_pos ((353061910705021800:ℝ)/31263540017) (by norm_num) h5n11)) (weight_pos ((945900075736771800:ℝ)/31263540017) (by norm_num) h5n12)) (weight_pos ((17632513673037487125000:ℝ)/588436517841703) (by norm_num) h5n13)) (weight_pos ((17632513673037487125000:ℝ)/1576500126227953) (by norm_num) h5n14)) (weight_pos ((283587683518935925:ℝ)/26435082793) (by norm_num) h5n15)) (weight_pos ((2485593000000:ℝ)/117059) (by norm_num) h5n16)) (weight_pos ((121676767192955799000000:ℝ)/11343507340757437) (by norm_num) h5n17)) (weight_pos ((118001818829812500:ℝ)/18917029643) (by norm_num) h5n18)) (weight_pos ((118001818829812500:ℝ)/18917029643) (by norm_num) h5n19)) (weight_pos ((70801091297887500:ℝ)/48952812143) (by norm_num) h5n20))
set_option maxHeartbeats 4000000 in
private theorem expansion5 (x y : V) : K5 x y = (-239346:ℝ)*(dot x y)^1*(sqNorm x * sqNorm y)^2 + (841180:ℝ)*(dot x y)^3*(sqNorm x * sqNorm y)^1 + (900000:ℝ)*(dot x y)^5*(sqNorm x * sqNorm y)^0 := by
  simp only [K5,h5n0,h5n1,h5n2,h5n3,h5n4,h5n5,h5n6,h5n7,h5n8,h5n9,h5n10,h5n11,h5n12,h5n13,h5n14,h5n15,h5n16,h5n17,h5n18,h5n19,h5n20,dot,sqNorm]
  ring
private theorem f_decomp (x y : V) (hx : sqNorm x=1) (hy : sqNorm y=1) : F (dot x y)=((703148:ℝ)/3)+(K4 x y+K5 x y) := by
  rw [expansion4,expansion5,hx,hy];unfold F;ring
theorem noThirteen (v : Fin 13 → V) (unit : ∀ i,sqNorm (v i)=1)
    (off : ∀ i j, i≠j → dot (v i) (v j)≤481/1000) : False := by
  have lb := (add_pos pos4 pos5) 13 v
  have eqn (i j : Fin 13) := f_decomp _ _ (unit i) (unit j)
  have upper : (∑ i,∑ j,F (dot (v i) (v j))) ≤ ∑ i : Fin 13,∑ j : Fin 13,if i=j then F 1 else 0 := by
    apply sum_le_sum;intro i _
    apply sum_le_sum;intro j _
    by_cases e:i=j
    · subst j
      have self : dot (v i) (v i)=1 := by simpa only [dot,sqNorm,pow_two] using unit i
      simp [self]
    · rw [if_neg e,F]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith [off i j e]) (sq_nonneg _)) (sq_nonneg _)
  simp_rw [eqn,Finset.sum_add_distrib] at upper
  norm_num [F] at upper
  simp only [Finset.sum_add_distrib] at lb
  linarith
end SphereSmall
end

noncomputable section
namespace SphereSmall
abbrev Space := EuclideanSpace ℝ (Fin 3)
def normalize (r : ℝ) (x : Space) : V := fun k => x k/r
theorem normalized {N : ℕ} {r : ℝ} (c : Fin N → Space) (rp:0<r)
    (on : ∀ i, ‖c i‖=r) (sep : ∀ i j, i≠j → 2≤dist (c i) (c j)) :
    (∀ i, sqNorm (normalize r (c i))=1) ∧
    ∀ i j, i≠j → dot (normalize r (c i)) (normalize r (c j))≤1-2/r^2 := by
  have raw (i : Fin N) : (c i 0)^2+(c i 1)^2+(c i 2)^2=r^2 := by
    have eqn:=congrArg (fun a : ℝ => a^2) (on i)
    change ‖c i‖^2=r^2 at eqn
    rw [EuclideanSpace.real_norm_sq_eq] at eqn
    simpa only [Fin.sum_univ_three,add_assoc] using eqn
  constructor
  · intro i
    dsimp [sqNorm,normalize]
    field_simp
    nlinarith only [raw i]
  · intro i j ne
    have hsep := sep i j ne
    have sq : 4≤dist (c i) (c j)^2 := by nlinarith
    rw [EuclideanSpace.dist_sq_eq] at sq
    simp only [Fin.sum_univ_three,Real.dist_eq,sq_abs] at sq
    dsimp [dot,normalize]
    field_simp
    nlinarith only [raw i,raw j,sq]
theorem noVolume26 (c : Fin 13 → Space)
    (on : ∀ i,‖c i‖=(26:ℝ)^((1:ℝ)/3)-1)
    (sep : ∀ i j,i≠j → 2≤dist (c i) (c j)) : False := by
  let R:ℝ:=26^((1:ℝ)/3)
  have cube : R^3=26 := by
    rw [show R=(26:ℝ)^((1:ℝ)/3) by rfl,←Real.rpow_natCast,←Real.rpow_mul (by norm_num)]
    norm_num
  have pos : 0≤R := Real.rpow_nonneg (by norm_num) _
  have rp : 0<R-1 := by
    by_contra! h
    have e:=pow_le_pow_left₀ pos (show R≤1 by linarith) 3
    rw [cube] at e;norm_num at e
  have up : R<2963/1000 := by
    by_contra! h
    have e:=pow_le_pow_left₀ (show (0:ℝ)≤2963/1000 by norm_num) h 3
    rw [cube] at e;norm_num at e
  obtain ⟨unit,cr⟩:=normalized c rp on sep
  apply noThirteen _ unit
  intro i j ne
  apply (cr i j ne).trans
  have rr := pow_le_pow_left₀ rp.le (show R-1≤1963/1000 by linarith) 2
  have bp : (R-1)^2>0 := sq_pos_of_pos rp
  apply (le_div_iff₀ (show (0:ℝ)<1000 by norm_num)).mpr
  field_simp
  nlinarith only [rr]
end SphereSmall
end

noncomputable section
namespace SphereGeometry
abbrev V := Fin 3 → ℝ
def dot (v w : V) : ℝ := v 0*w 0+v 1*w 1+v 2*w 2
private theorem comm (x y : V) : dot x y=dot y x := by dsimp [dot];ring
def north : V := ![0,0,1]
theorem align (u : V) (unit : dot u u=1) :
    ∃ f : V → V, f u=north ∧ ∀ x y, dot (f x) (f y)=dot x y := by
  by_cases same : u=north
  · exact ⟨id,same,fun _ _ => rfl⟩
  let a:V := fun k => u k-north k
  have pos : 0<dot a a := by
    by_contra! h
    simp [dot,a,north] at h
    have x : u 0=0 := by nlinarith [sq_nonneg (u 0),sq_nonneg (u 1),sq_nonneg (u 2-1)]
    have y : u 1=0 := by nlinarith [sq_nonneg (u 1),sq_nonneg (u 2-1)]
    have z : u 2=1 := by nlinarith [sq_nonneg (u 0),sq_nonneg (u 1),sq_nonneg (u 2-1)]
    apply same
    funext k;fin_cases k <;> simp [north,x,y,z]
  let f:=fun (x:V) (k:Fin 3) => x k-(2*dot x a/dot a a)*a k
  have ua : 2*dot u a=dot a a := by simp [dot,a,north] at unit ⊢;nlinarith
  refine ⟨f,?_,?_⟩
  · funext k
    simp [f,ua,div_self pos.ne',a]
  · intro x y
    have ex (v w : V) (h t : ℝ) :
        dot (fun k => v k-h*a k) (fun k => w k-t*a k)
         = dot v w-h*dot w a-t*dot v a+h*t*dot a a := by dsimp [dot];ring
    dsimp only [f]
    rw [ex]
    field_simp
    ring
def radial (v : V) : ℝ := ‖(⟨v 0,v 1⟩:ℂ)‖ / (1-v 2)
def bearing (v : V) : ℝ := (⟨v 0,v 1⟩:ℂ).arg
theorem stereo (v : V) (unit : dot v v=1) (below : v 2<1) :
    0≤radial v ∧
    v 2*(1+radial v^2)=radial v^2-1 ∧
    v 0*(1+radial v^2)=2*radial v*Real.cos (bearing v) ∧
    v 1*(1+radial v^2)=2*radial v*Real.sin (bearing v) := by
  let z:ℂ:=⟨v 0,v 1⟩
  have normZ : ‖z‖^2=(v 0)^2+(v 1)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    dsimp [z];ring
  have height : ‖z‖^2=(1-v 2)*(1+v 2) := by dsimp [dot] at unit;nlinarith
  have p : 0<1-v 2 := by linarith
  change 0≤‖z‖/(1-v 2) ∧ _
  refine ⟨div_nonneg (norm_nonneg _) p.le,?_,?_,?_⟩
  · dsimp [radial];change v 2*(1+(‖z‖/(1-v 2))^2)=_
    field_simp; nlinarith [congrArg (fun t : ℝ => t*v 2) height]
  · have cc:=Complex.norm_mul_cos_arg z
    change ‖z‖*Real.cos z.arg=v 0 at cc
    change v 0*(1+(‖z‖/(1-v 2))^2)=2*(‖z‖/(1-v 2))*Real.cos z.arg
    field_simp
    linear_combination (v 0)*height-2*(1-v 2)*cc
  · have cc:=Complex.norm_mul_sin_arg z
    change ‖z‖*Real.sin z.arg=v 1 at cc
    change v 1*(1+(‖z‖/(1-v 2))^2)=2*(‖z‖/(1-v 2))*Real.sin z.arg
    field_simp
    linear_combination (v 1)*height-2*(1-v 2)*cc
end SphereGeometry
end

noncomputable section
namespace SphereGeometry
def face (h c u v : ℝ) : ℝ := 1+u^2*v^2-h^2*(u^2+v^2)+2*c*(1+h^2)*u*v
theorem polar_face {x y : V} {h : ℝ} (ux : dot x x=1) (uy : dot y y=1)
    (zx : x 2<1) (zy : y 2<1)
    (lim : (1+h^2)*dot x y ≤ h^2-1) :
    face h (Real.cos (bearing x-bearing y)) (radial x) (radial y) ≤ 0 := by
  obtain ⟨_,hz,hx,hy⟩:=stereo x ux zx
  obtain ⟨_,kz,kx,ky⟩:=stereo y uy zy
  have eqn : dot x y*((1+radial x^2)*(1+radial y^2)) =
      4*radial x*radial y*Real.cos (bearing x-bearing y)+(radial x^2-1)*(radial y^2-1) := by
    rw [Real.cos_sub]
    calc
      _ = (x 0*(1+radial x^2))*(y 0*(1+radial y^2))+
          (x 1*(1+radial x^2))*(y 1*(1+radial y^2))+
          (x 2*(1+radial x^2))*(y 2*(1+radial y^2)) := by dsimp [dot];ring
      _ = _ := by rw [hx,kx,hy,ky,hz,kz];ring
  have e := mul_le_mul_of_nonneg_right lim (show 0≤(1+radial x^2)*(1+radial y^2) by positivity)
  rw [mul_assoc,eqn] at e
  dsimp [face]
  nlinarith only [e]
private theorem interval_quadratic {A B C l h x : ℝ} (a : A ≤ 0) (lo : l ≤ x) (hi : x ≤ h)
    (pl : 0<A*l^2+B*l+C) (ph : 0<A*h^2+B*h+C) : 0<A*x^2+B*x+C := by
  by_cases eq:l=h
  · have : x=l:=by linarith
    simpa [this] using pl
  have width : 0<h-l := sub_pos.mpr (lt_of_le_of_ne (lo.trans hi) eq)
  have st : 0<(h-x)*(A*l^2+B*l+C)+(x-l)*(A*h^2+B*h+C) := by
    by_cases e:x=l
    · subst x;simp [width,pl]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) pl.le) (mul_pos (sub_pos.mpr (lt_of_le_of_ne lo (Ne.symm e))) ph)
  have extra : 0≤(-A)*(x-l)*(h-x)*(h-l) := mul_nonneg (mul_nonneg (mul_nonneg (neg_nonneg.mpr a) (sub_nonneg.mpr lo)) (sub_nonneg.mpr hi)) width.le
  have p : 0 < (h-l)*(A*x^2+B*x+C) := by nlinarith only [extra,st]
  exact (mul_pos_iff_of_pos_left width).mp p
private theorem face_one {h c l u x v : ℝ} (vh : v^2≤h^2) (xl:l≤x) (xu:x≤u)
    (a : 0<face h c l v) (b : 0<face h c u v) : 0<face h c x v := by
  have eqn (w:ℝ) : face h c w v=(v^2-h^2)*w^2+(2*c*(1+h^2)*v)*w+(1-h^2*v^2) := by
    dsimp [face];ring
  simp only [eqn] at a b ⊢
  exact interval_quadratic (by linarith) xl xu a b
theorem corners {h c l u a b x y : ℝ} (lh:0≤l) (ah:0≤a) (xl:l≤x) (xu:x≤u) (ya:a≤y)
    (yb:y≤b) (ug:u≤h) (bg:b≤h)
    (la:0<face h c l a) (lb:0<face h c l b) (ua:0<face h c u a) (ub:0<face h c u b) :
    0<face h c x y := by
  have flip (w z : ℝ) : face h c w z=face h c z w := by unfold face;ring
  apply face_one (by nlinarith [sq_nonneg (h-y),mul_nonneg (by linarith : 0≤h-y) (by linarith : 0≤h+y)]) xl xu
  · rw [flip l y]
    exact face_one (by nlinarith [mul_nonneg (by linarith : 0≤h-l) (by linarith : 0≤h+l)]) ya yb ((flip l a) ▸ la) ((flip l b) ▸ lb)
  · rw [flip u y]
    exact face_one (by nlinarith [mul_nonneg (by linarith : 0≤h-u) (by linarith : 0≤h+u)]) ya yb ((flip u a) ▸ ua) ((flip u b) ▸ ub)
end SphereGeometry
end

namespace SphereAngles
def scale : ℤ := 2^48
def pack (a : ℚ) : ℤ := ⌊(scale:ℚ)*a⌋
def unpack (b : ℤ) : ℚ := (b:ℚ)/(scale:ℚ)
theorem pack_lower (a : ℚ) : (unpack (pack a) : ℝ) ≤ (a:ℝ) := by
  have h : unpack (pack a) ≤ a := by
    unfold pack unpack
    apply (div_le_iff₀ (by norm_num [scale])).mpr
    simpa [mul_comm] using (Int.floor_le ((scale:ℚ)*a))
  exact_mod_cast h
def liftDouble (b : ℤ) := pack (2*(max 0 (unpack b))^2-1)
def repeatDouble : ℕ → ℤ → ℤ
  | 0,b => b
  | k+1,b => liftDouble (repeatDouble k b)
theorem repeat_lower (k : ℕ) {x : ℝ} {b : ℤ} (pos : 0≤x)
    (upper : (2:ℝ)^k*x≤Real.pi) (seed : (unpack b : ℝ)≤Real.cos x) :
    (unpack (repeatDouble k b):ℝ)≤Real.cos ((2:ℝ)^k*x) := by
  induction k with
  | zero => simpa [repeatDouble] using seed
  | succ k ih =>
    have half : (2:ℝ)^k*x≤Real.pi/2 := by rw [pow_succ] at upper;linarith
    have xnon : 0 ≤ (2:ℝ)^k*x := by positivity
    have co := Real.cos_nonneg_of_mem_Icc (show (2:ℝ)^k*x∈Set.Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith [Real.pi_pos],half⟩)
    have prev:=ih (by linarith [Real.pi_pos])
    let z:=unpack (repeatDouble k b)
    have mx : (max 0 (z:ℝ))≤Real.cos ((2:ℝ)^k*x) := max_le co prev
    have sq:=pow_le_pow_left₀ (le_max_left 0 (z:ℝ)) mx 2
    have pk:=pack_lower (2*(max 0 z)^2-1)
    change (unpack (liftDouble (repeatDouble k b)):ℝ)≤_
    calc
      _ ≤ ((2*(max 0 z)^2-1:ℚ):ℝ) := pk
      _ ≤ Real.cos (2*((2:ℝ)^k*x)) := by push_cast;rw [Real.cos_two_mul];linarith
      _ = _ := by rw [pow_succ];congr 1;ring
def lower (m i : ℕ) : ℤ :=
  let t:ℚ := (2*(3927/1250)*(i:ℚ)/(m:ℚ))/256
  repeatDouble 8 (pack (1-t^2/2))
theorem lower_spec {m i : ℕ} (mp : 0 < m) (im : 2*i ≤ m) :
    (unpack (lower m i):ℝ) ≤ Real.cos (2*Real.pi*i/m) := by
  let x:ℝ := (2*Real.pi*i/m)/256
  let y:ℚ := (2*(3927/1250)*(i:ℚ)/(m:ℚ))/256
  have mp' : 0 < (m:ℝ) :=  by exact_mod_cast mp
  have ni : 2*(i:ℝ) ≤ m := by exact_mod_cast im
  have px : 0≤x := by dsimp [x]; positivity
  have xy : x ≤ (y:ℝ) := by
    dsimp [x,y];push_cast
    gcongr
    linarith [Real.pi_lt_d4]
  have xx := pow_le_pow_left₀ px xy 2
  have pk:=pack_lower (1-y^2/2)
  have c := Real.one_sub_sq_div_two_le_cos (x:=x)
  have base : (unpack (pack (1-y^2/2)):ℝ) ≤ Real.cos x := by push_cast at pk;linarith
  have whole : (2:ℝ)^8*x=2*Real.pi*i/m := by dsimp [x];ring
  have maxx : (2:ℝ)^8*x ≤ Real.pi := by
    rw [whole,div_le_iff₀ mp']
    nlinarith only [mul_nonneg (sub_nonneg.mpr ni) Real.pi_pos.le]
  simpa only [whole, lower, y] using repeat_lower 8 px maxx base
end SphereAngles

noncomputable section
namespace SphereGeometry
open SphereAngles
def cornerI (H : ℕ) (C : ℤ) (a b : ℕ) : ℤ :=
  scale*(512^4+(a:ℤ)^2*(b:ℤ)^2-(H:ℤ)^2*((a:ℤ)^2+(b:ℤ)^2))+
    2*C*(512^2+(H:ℤ)^2)*a*b
theorem corner_pos {H a b : ℕ} {c : ℤ} (ok : 0 < cornerI H c a b) :
    0 < face ((H:ℝ)/512) (unpack c) ((a:ℝ)/512) ((b:ℝ)/512) := by
  have cast : 0 < ((cornerI H c a b : ℤ):ℝ) := by exact_mod_cast ok
  simp only [cornerI,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
    Int.cast_ofNat,scale] at cast
  dsimp [face,unpack,scale]
  push_cast
  nlinarith only [cast]
def Four (H : ℕ) (c : ℤ) (l u a b : ℕ) : Prop :=
  0 < cornerI H c l a ∧ 0 < cornerI H c l b ∧ 0 < cornerI H c u a ∧ 0 < cornerI H c u b
instance (H : ℕ) (c : ℤ) (l u a b : ℕ) : Decidable (Four H c l u a b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
theorem four_cos {H l u a b : ℕ} {x y g : ℝ} {c : ℤ}
    (xu : (l:ℝ)/512 ≤ x ∧ x ≤ (u:ℝ)/512) (yu : (a:ℝ)/512 ≤ y ∧ y ≤ (b:ℝ)/512)
    (uh : u ≤ H) (bh : b ≤ H) (f : face ((H:ℝ)/512) g x y ≤ 0)
    (ok : Four H c l u a b) : g < (unpack c:ℝ) := by
  have h := corners (by positivity : (0:ℝ) ≤ l/512) (by positivity : (0:ℝ) ≤ a/512)
    xu.1 xu.2 yu.1 yu.2 (by gcongr : (u:ℝ)/512 ≤ H/512) (by gcongr : (b:ℝ)/512 ≤ H/512)
    (corner_pos ok.1) (corner_pos ok.2.1) (corner_pos ok.2.2.1) (corner_pos ok.2.2.2)
  by_contra! cg
  have x0 : 0 ≤ x := le_trans (by positivity) xu.1
  have y0 : 0 ≤ y := le_trans (by positivity) yu.1
  dsimp [face] at h f
  nlinarith only [h,f,mul_nonneg (sub_nonneg.mpr cg) (show 0 ≤ 2*(1+((H:ℝ)/512)^2)*x*y by positivity)]
def turn (t : ℝ) := 2*Real.pi*t/2048
theorem lower_turn {i : ℕ} (hi : 2*i ≤ 2048) {g : ℝ} (g0 : 0 ≤ g) (gu : g ≤ 2048)
    (co : Real.cos (turn g) < (unpack (lower 2048 i):ℝ)) :
    (i:ℝ) < g ∧ (i:ℝ) < 2048-g := by
  have bound := lower_spec (m:=2048) (i:=i) (by decide) hi
  have cr : Real.cos (turn g) < Real.cos (turn i) := co.trans_le bound
  have top : turn i ≤ Real.pi := by
    have hn : 2*(i:ℝ) ≤ 2048 := by exact_mod_cast hi
    dsimp [turn]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hn) Real.pi_pos.le]
  have go {z : ℝ} (pos : 0 ≤ z) (arg : Real.cos (turn z) < Real.cos (turn i)) : (i:ℝ) < z := by
    by_contra! hz
    exact (not_le.mpr arg) (Real.cos_le_cos_of_nonneg_of_le_pi
      (by dsimp [turn];positivity) top (by dsimp [turn];gcongr))
  refine ⟨go g0 cr,go (by linarith) ?_⟩
  rw [show turn (2048-g)=2*Real.pi-turn g by dsimp [turn];ring,Real.cos_two_pi_sub]
  exact cr
end SphereGeometry
end

noncomputable section
namespace SphereGeometry
structure Word (H k : ℕ) where
  radius : Fin k → ℝ
  ang : Fin k → ℝ
  bound : ∀ i, 0 ≤ radius i ∧ radius i ≤ (H:ℝ)/512
  ordered : ∀ i j, i < j → 0 ≤ ang j-ang i ∧ ang j-ang i ≤ 2048
  apart : ∀ i j, i ≠ j →
    face ((H:ℝ)/512) (Real.cos (turn (ang j-ang i))) (radius i) (radius j) ≤ 0

end SphereGeometry
end

noncomputable section
namespace SphereGeometry
private def shift (b : Bool) : ℝ := if b then 2048 else 0
private theorem cos_lift (x y : ℝ) (a b : Bool) :
    Real.cos (turn ((y+shift b)-(x+shift a))) = Real.cos (turn (y-x)) := by
  cases a <;> cases b <;> simp only [shift,Bool.false_eq_true,↓reduceIte,add_zero]
  · rw [show turn (y+2048-x)=turn (y-x)+2*Real.pi by dsimp [turn];ring,Real.cos_add_two_pi]
  · rw [show turn (y-(x+2048))=turn (y-x)-2*Real.pi by dsimp [turn];ring,Real.cos_sub_two_pi]
  · congr 2
    ring
def Cyc {m n : ℕ} (p : Fin m → Fin n) (s : Fin m → Bool) : Prop :=
  ∀ i j, i < j → (s i=s j ∧ p i < p j) ∨ (s i=false ∧ s j=true ∧ p j < p i)
theorem cyc_injective {m n : ℕ} {p : Fin m → Fin n} {s : Fin m → Bool} (ord : Cyc p s) :
    Function.Injective p := by
  intro i j eqn
  by_contra ne
  rcases lt_or_gt_of_ne ne with h|h
  · rcases ord _ _ h with ⟨_,z⟩|⟨_,_,z⟩ <;> omega
  · rcases ord _ _ h with ⟨_,z⟩|⟨_,_,z⟩ <;> omega
def Word.restrict {H k m : ℕ} (w : Word H k) (p : Fin m → Fin k) (s : Fin m → Bool)
    (ord : Cyc p s) : Word H m where
  radius i := w.radius (p i)
  ang i := w.ang (p i)+shift (s i)
  bound i := w.bound _
  ordered i j h := by
    rcases ord i j h with ⟨eqn,less⟩|⟨lo,hi,less⟩
    · have rel:=w.ordered _ _ less
      rw [eqn];constructor <;> linarith
    · have rel:=w.ordered _ _ less
      rw [lo,hi];simp only [shift,Bool.false_eq_true,↓reduceIte,add_zero]
      constructor <;> linarith
  apart i j ne := by
    rw [cos_lift]
    exact w.apart _ _ ((cyc_injective ord).ne ne)
def Word.reverse {H k : ℕ} (w : Word H k) : Word H k where
  radius i := w.radius (Fin.rev i)
  ang i := -(w.ang (Fin.rev i))
  bound i := w.bound _
  ordered i j h := by
    have ij : j.rev < i.rev := Fin.rev_lt_rev.mpr h
    have hh:=w.ordered _ _ ij
    constructor <;> linarith
  apart i j ne := by
    have eqn (a b : ℝ) : turn (-a - -b)= -(turn (a-b)) := by dsimp [turn];ring
    rw [eqn,Real.cos_neg]
    exact w.apart _ _ (fun e => ne (Fin.rev_injective e))
end SphereGeometry
end

noncomputable section
namespace SphereGeometry
abbrev Band := ℕ × ℕ
abbrev Box := Array Band
def InBand (b : Band) (r : ℝ) : Prop := (b.1:ℝ)/512 ≤ r ∧ r ≤ (b.2:ℝ)/512
def Fits {H k : ℕ} (w : Word H k) (b : Box) := ∀ i : Fin k, InBand b[i.val]! (w.radius i)
def Bad (H : ℕ) (b : Box) := ∀ w : Word H b.size, ¬Fits w b
def Dom (H : ℕ) (b : Box) : Bool := b.all fun x => decide (x.1 ≤ x.2 ∧ x.2 ≤ H)
theorem dom_bound {H : ℕ} {b : Box} (ok : Dom H b) (i : Fin b.size) : b[i.val]!.2 ≤ H := by
  have e := (Array.all_eq_true_iff_forall_mem.mp ok) (b[i.val]) (Array.getElem_mem i.isLt)
  simpa [getElem!_pos] using (of_decide_eq_true e).2
def ends (H : ℕ) (a b : Band) (c : ℤ) : Prop := Four H c a.1 a.2 b.1 b.2
instance (H : ℕ) (a b : Band) (c : ℤ) : Decidable (ends H a b c) := inferInstanceAs (Decidable (Four ..))
def edge (H : ℕ) (b : Box) (i j d : ℕ) : Bool :=
  decide (i < b.size ∧ j < b.size ∧ i ≠ j ∧ 2*d ≤ 2048) &&
  (d==0 || decide (ends H b[i]! b[j]! (SphereAngles.lower 2048 d)))
def weight (i j d : ℕ) : ℤ := if i < j then d else (d:ℤ)-2048
theorem edge_le {H : ℕ} {b : Box} {d : ℕ} (w : Word H b.size) (sat : Fits w b)
    (ok : Dom H b) (i j : Fin b.size) (e : edge H b i j d) :
    (weight i j d:ℝ) ≤ w.ang j-w.ang i := by
  obtain ⟨h,valid⟩:=Bool.and_eq_true_iff.mp e
  obtain ⟨_,_,hne,small⟩:=of_decide_eq_true h
  have ne : i ≠ j := fun eqn => hne (congrArg Fin.val eqn)
  by_cases asc : i < j
  · have ord:=w.ordered _ _ asc
    rw [weight,if_pos (show i.val < j.val from asc),Int.cast_natCast]
    rcases Bool.or_eq_true_iff.mp valid with z|v
    · simp at z;subst d;simpa using ord.1
    · have c := four_cos (sat i) (sat j) (dom_bound ok i) (dom_bound ok j) (w.apart i j ne) (of_decide_eq_true v)
      exact (lower_turn small ord.1 ord.2 c).1.le
  · have desc : j < i := lt_of_le_of_ne (le_of_not_gt asc) (Ne.symm ne)
    have ord:=w.ordered _ _ desc
    rw [weight,if_neg (show ¬i.val < j.val from asc)]
    push_cast
    rcases Bool.or_eq_true_iff.mp valid with z|v
    · simp at z;subst d;push_cast;linarith only [ord.2]
    · have c := four_cos (sat i) (sat j) (dom_bound ok i) (dom_bound ok j) (w.apart i j ne) (of_decide_eq_true v)
      have eqn : turn (w.ang j-w.ang i) = -(turn (w.ang i-w.ang j)) := by dsimp [turn];ring
      rw [eqn,Real.cos_neg] at c
      have z := (lower_turn small ord.1 ord.2 c).2
      linarith
def blocked (H : ℕ) (b : Box) (i j : ℕ) := decide (i < b.size ∧ j < b.size ∧ i≠j) &&
  decide (ends H b[i]! b[j]! (-SphereAngles.scale))
theorem impossible_blocked {H : ℕ} {b : Box} {i j : ℕ} (ok : Dom H b)
    (cert : blocked H b i j) : Bad H b := by
  intro w sat
  obtain ⟨h,e⟩:=Bool.and_eq_true_iff.mp cert
  obtain ⟨hi,hj,ne⟩:=of_decide_eq_true h
  let u:Fin b.size:=⟨i,hi⟩
  let v:Fin b.size:=⟨j,hj⟩
  have c:=four_cos (sat u) (sat v) (dom_bound ok u) (dom_bound ok v)
    (w.apart u v (fun eqn => ne (congrArg Fin.val eqn))) (of_decide_eq_true e)
  norm_num [SphereAngles.unpack,SphereAngles.scale] at c
  exact (not_lt_of_ge (Real.neg_one_le_cos _)) c
def pathOK (H : ℕ) (b : Box) (start : ℕ) : ℕ → ℤ → List (ℕ × ℕ) → Bool
  | i, z, [] => decide (i=start ∧ 0 < z)
  | i, z, (j,d)::xs => edge H b i j d && pathOK H b start j (z+weight i j d) xs
private theorem contradict_path {H : ℕ} {b : Box} (w : Word H b.size) (sat : Fits w b)
    (ok : Dom H b) (start : Fin b.size) (xs : List (ℕ × ℕ)) (i : Fin b.size) (z : ℤ)
    (weightOK : (z:ℝ) ≤ w.ang i-w.ang start) (acc : pathOK H b start i z xs) : False := by
  induction xs generalizing i z with
  | nil =>
    obtain ⟨eqn,strict⟩ := of_decide_eq_true acc
    have eqn' : i=start := Fin.ext eqn
    rw [eqn',sub_self] at weightOK
    exact (not_lt_of_ge weightOK) (by exact_mod_cast strict)
  | cons hd xs ih =>
    rcases hd with ⟨j,d⟩
    obtain ⟨e,rest⟩:=Bool.and_eq_true_iff.mp acc
    have je : j < b.size := (of_decide_eq_true (Bool.and_eq_true_iff.mp e).1).2.1
    let v : Fin b.size := ⟨j,je⟩
    have gap:=edge_le w sat ok i v e
    apply ih v (z+weight i j d) _ rest
    push_cast
    change (weight i j d:ℝ) ≤ _ at gap
    linarith
theorem impossible_cycle {H : ℕ} {b : Box} {start : ℕ} {xs : List (ℕ × ℕ)}
    (ok : Dom H b) (i : start < b.size) (cert : pathOK H b start start 0 xs) : Bad H b := by
  intro w sat
  let first : Fin b.size := ⟨start,i⟩
  exact contradict_path w sat ok first xs first 0 (by simp) cert
end SphereGeometry
end

noncomputable section
namespace SphereGeometry
def Sel (ids : Array ℕ) (i : ℕ) : Bool := decide (ids[i]! < ids[0]!)
def BandIncl (u v : Band) : Prop := v.1 ≤ u.1 ∧ u.2 ≤ v.2
instance (u v : Band) : Decidable (BandIncl u v) := inferInstanceAs (Decidable (_ ∧ _))
instance decCyc {k m : ℕ} (p : Fin k → Fin m) (s : Fin k → Bool) : Decidable (Cyc p s) :=
  inferInstanceAs (Decidable (∀ i j, i < j → (_ ∧ _) ∨ (_ ∧ _ ∧ _)))
def back {n : ℕ} (rev : Bool) (i : Fin n) := if rev then i.rev else i
def projOK (b a : Box) (ids : Array ℕ) (rev : Bool) : Bool :=
  if h : ∀ i : Fin b.size, ids[i.val]! < a.size then
    let p (i : Fin b.size) : Fin a.size := ⟨ids[i.val]!,h i⟩
    decide (Cyc p (fun i => Sel ids i.val) ∧
      ∀ i : Fin b.size, BandIncl a[(back rev (p i)).val]! b[i.val]!)
  else false
private theorem band_mono {u v : Band} {x : ℝ} (ok : BandIncl u v) (hit : InBand u x) : InBand v x := by
  rcases ok with ⟨l,h⟩
  exact ⟨le_trans (by gcongr) hit.1,le_trans hit.2 (by gcongr)⟩
theorem bad_project {H : ℕ} {b a : Box} {ids : Array ℕ} {rev : Bool}
    (prior : Bad H b) (ck : projOK b a ids rev) : Bad H a := by
  intro w fit
  unfold projOK at ck
  split at ck
  next h =>
    let p (i : Fin b.size) : Fin a.size := ⟨ids[i.val]!,h i⟩
    obtain ⟨ord,inc⟩ := of_decide_eq_true ck
    let w' := if rev then w.reverse else w
    apply prior (w'.restrict p (fun i => Sel ids i.val) ord)
    intro i
    have sub := band_mono (inc i) (fit (back rev (p i)))
    cases rev <;> exact sub
  next => contradiction

def halfBox (a : Box) (j cut : ℕ) (left : Bool) : Box :=
  Array.ofFn fun i : Fin a.size =>
    let v := a[i.val]!
    if i.val=j then
      if left then (v.1,min v.2 cut) else (max v.1 cut,v.2)
    else v
private theorem use_bad {H n : ℕ} {t : Box} (ht : Bad H t) (w : Word H n) (eqn : n=t.size)
    (fit : Fits w t) : False := by subst n;exact ht w fit
theorem bad_resolve {H : ℕ} {a : Box} {j cut : ℕ} (bound : j < a.size)
    (lo : Bad H (halfBox a j cut true)) (hi : Bad H (halfBox a j cut false)) : Bad H a := by
  intro w fit
  let k : Fin a.size := ⟨j,bound⟩
  by_cases low : w.radius k ≤ (cut:ℝ)/512
  · apply use_bad lo w (by simp [halfBox])
    intro i
    have hit := fit i
    by_cases eqn : i.val=j
    · have eqn' : i=k := Fin.ext eqn
      subst i
      have e : (halfBox a j cut true)[j]! = (a[j]!.1,min a[j]!.2 cut) := by
        simp [halfBox,getElem!_pos,bound]
      change InBand ((halfBox a j cut true)[j]!) (w.radius k)
      rw [e]
      by_cases le : a[j]!.2 ≤ cut
      · simpa only [min_eq_left le] using hit
      · exact ⟨hit.1,by simpa only [min_eq_right (le_of_not_ge le)] using low⟩
    · simpa [halfBox,eqn,i.isLt,getElem!_pos] using hit
  · apply use_bad hi w (by simp [halfBox])
    intro i
    have hit := fit i
    by_cases eqn : i.val=j
    · have eqn' : i=k := Fin.ext eqn
      subst i
      have e : (halfBox a j cut false)[j]! = (max a[j]!.1 cut,a[j]!.2) := by
        simp [halfBox,getElem!_pos,bound]
      change InBand ((halfBox a j cut false)[j]!) (w.radius k)
      rw [e]
      by_cases le : cut ≤ a[j]!.1
      · simpa only [max_eq_left le] using hit
      · exact ⟨by simpa only [max_eq_right (le_of_not_ge le)] using (le_of_not_ge low),hit.2⟩
    · simpa [halfBox,eqn,i.isLt,getElem!_pos] using hit
end SphereGeometry
end

noncomputable section
namespace SphereGeometry
inductive Op
  | pair (box : Box) (i j : ℕ)
  | loop (box : Box) (start : ℕ) (path : List (ℕ × ℕ))
  | join (m a b j : ℕ) (ia ib : Array ℕ) (ra rb : Bool)
def dead : Box := #[(1,0)]
theorem bad_dead (H : ℕ) : Bad H dead := by
  intro w fit
  have h:=fit (⟨0,by decide⟩ : Fin dead.size)
  norm_num [dead,InBand] at h
  linarith [h.1,h.2]
def spread (H m : ℕ) (box : Box) (idx : Array ℕ) : Box :=
  (List.range box.size).foldl (fun c i => c.setIfInBounds idx[i]! box[i]!) (Array.replicate m (0,H))
def envelope (m j : ℕ) (a b : Box) : Box :=
  Array.ofFn fun i : Fin m =>
    let u := a[i.val]!
    let v := b[i.val]!
    if i.val=j then (min u.1 v.1,max u.2 v.2) else (max u.1 v.1,min u.2 v.2)
def premap (m : ℕ) (a : Array ℕ) (rev : Bool) := if rev then a.map (fun k => m-1-k) else a
def joinBox (H m j : ℕ) (a b : Box) (ia ib : Array ℕ) (ra rb : Bool) : Box :=
  let x := spread H m a ia
  let y := spread H m b ib
  let v := envelope m j x y
  let cut := x[j]!.2
  if j < v.size ∧ projOK a (halfBox v j cut true) (premap m ia ra) ra ∧
      projOK b (halfBox v j cut false) (premap m ib rb) rb then v else dead
theorem join_sound {H m j : ℕ} {a b : Box} {ia ib : Array ℕ} {ra rb : Bool}
    (pa : Bad H a) (pb : Bad H b) : Bad H (joinBox H m j a b ia ib ra rb) := by
  unfold joinBox
  dsimp only
  split
  next cert => exact bad_resolve cert.1 (bad_project pa cert.2.1) (bad_project pb cert.2.2)
  next => exact bad_dead _
def entry (H : ℕ) (db : Array Box) : Op → Box
  | .pair b i j => if Dom H b && blocked H b i j then b else dead
  | .loop b i path => if Dom H b ∧ i < b.size ∧ pathOK H b i i 0 path then b else dead
  | .join m a b j ia ib ra rb => if a < db.size ∧ b < db.size then
      joinBox H m j db[a]! db[b]! ia ib ra rb else dead
def Good (H : ℕ) (db : Array Box) : Prop := ∀ i : Fin db.size, Bad H db[i.val]!
theorem entry_sound {H : ℕ} {db : Array Box} (good : Good H db) (op : Op) : Bad H (entry H db op) := by
  cases op with
  | pair b i j =>
    simp only [entry];split
    next h => obtain ⟨ok,cert⟩:= Bool.and_eq_true_iff.mp h;exact impossible_blocked ok cert
    next => exact bad_dead _
  | loop b i path =>
    simp only [entry];split
    next h => exact impossible_cycle h.1 h.2.1 h.2.2
    next => exact bad_dead _
  | join m a b j ia ib ra rb =>
    simp only [entry];split
    next h => exact join_sound (good ⟨a,h.1⟩) (good ⟨b,h.2⟩)
    next => exact bad_dead _
def run (H : ℕ) (db : Array Box) (ops : List Op) : Array Box :=
  ops.foldl (fun d op => d.push (entry H d op)) db
theorem run_sound {H : ℕ} {db : Array Box} (good : Good H db) (ops : List Op) : Good H (run H db ops) := by
  induction ops generalizing db with
  | nil => exact good
  | cons op ops ih =>
    apply ih
    intro i
    by_cases h : i.val < db.size
    · have h' : i.val < (db.push (entry H db op)).size := i.isLt
      change Bad H (db.push (entry H db op))[i.val]!
      rw [getElem!_pos (db.push (entry H db op)) i.val h',Array.getElem_push_lt h]
      simpa [getElem!_pos,h] using (good ⟨i.val,h⟩)
    · have eqn : i.val=db.size := by have := i.isLt;simp at this;omega
      simpa [eqn,getElem!_pos] using (entry_sound good op)
theorem empty_good (H : ℕ) : Good H #[] := by intro i;exact Fin.elim0 i
end SphereGeometry
end

noncomputable section
namespace SphereGeometry
theorem unmatched {N : ℕ} (odd : Odd N) (R : Fin N → Fin N → Prop) (symm : ∀ {i j}, R i j → R j i)
    (ir : ∀ i, ¬R i i) (single : ∀ i j k, R i j → R i k → j=k) :
    ∃ i, ∀ j, ¬R i j := by
  classical
  by_contra! all
  choose f hf using all
  have inv (i) : f (f i)=i := single _ _ _ (hf _) (symm (hf _))
  have ne (i) : f i ≠ i := by
    intro eqn
    have h:=hf i
    rw [eqn] at h
    exact ir i h
  let P (i : Fin N) := i < f i
  let e : {i // P i} ≃ {i // ¬P i} := {
    toFun := fun i => ⟨f i,by change ¬f i < f (f i);rw [inv];exact not_lt.mpr (le_of_lt i.2)⟩
    invFun := fun i => ⟨f i,by change f i < f (f i);rw [inv];exact lt_of_le_of_ne (le_of_not_gt i.2) (ne _)⟩
    left_inv := fun i => Subtype.ext (inv _)
    right_inv := fun i => Subtype.ext (inv _) }
  have h:=Fintype.card_congr (Equiv.sumCompl P)
  rw [Fintype.card_sum,Fintype.card_fin,←Fintype.card_congr e] at h
  rcases odd with ⟨d,hd⟩
  omega
theorem odd_pole {N : ℕ} (odd : Odd N) (v : Fin N → V) {c s : ℝ} (neg : c < 0) (cut : 1+s ≤ 2*c^2)
    (unit : ∀ i, dot (v i) (v i)=1) (off : ∀ i j, i≠j → dot (v i) (v j) ≤ s) :
    ∃ i, ∀ j, c ≤ dot (v j) (v i) := by
  have comm (a b : V) : dot a b=dot b a := by dsimp [dot];ring
  let R (i j : Fin N) := dot (v i) (v j) < c
  have single (i j k : Fin N) (hj : R i j) (hk : R i k) : j=k := by
    by_contra ne
    let x := v i
    let y := v j
    let z := v k
    let t : V := fun a => y a+z a-2*c*x a
    have tpos : 0 ≤ dot t t := by dsimp [dot];nlinarith [sq_nonneg (t 0),sq_nonneg (t 1),sq_nonneg (t 2)]
    have eqn : dot t t = dot y y+dot z z+2*dot y z-4*c*(dot x y+dot x z)+4*c^2*dot x x := by
      dsimp only [dot,t];ring
    rw [eqn,show dot x x=1 from unit _,show dot y y=1 from unit _,show dot z z=1 from unit _] at tpos
    have cr : 0 < (-4*c)*(2*c-(dot x y+dot x z)) := mul_pos (by linarith) (by
      change dot x y < c at hj;change dot x z < c at hk;linarith)
    have upper : dot y z ≤ s := off _ _ ne
    nlinarith only [cr,tpos,upper,cut]
  obtain ⟨i,h⟩:=unmatched odd R (fun {a b} e => by simpa only [R,comm (v b) (v a)] using e)
    (fun i e => by change dot (v i) (v i) < c at e;rw [unit] at e;linarith) single
  exact ⟨i,fun j => by rw [comm];exact le_of_not_gt (h _)⟩
end SphereGeometry
end

noncomputable section
namespace SphereGeometry
theorem word_of_pole {H T k : ℕ} (v : Fin (k+1) → V) (unit : ∀ i,dot (v i) (v i)=1)
    (off : ∀ i j, i ≠ j → (1+((H:ℝ)/512)^2)*dot (v i) (v j) ≤ ((H:ℝ)/512)^2-1)
    (south : ∀ i : Fin k, (((T:ℝ)/512)^2-1) ≤ (1+((T:ℝ)/512)^2)*dot (v i.castSucc) (v (Fin.last k))) :
    ∃ w : Word H k, ∀ i, (T:ℝ)/512 ≤ w.radius i := by
  classical
  let h : ℝ := H/512
  let last := Fin.last k
  obtain ⟨f,fnorth,fiso⟩:=align (v last) (unit last)
  let u (i : Fin k) := f (v i.castSucc)
  have uv (i) : dot (u i) (u i)=1 := (fiso _ _).trans (unit _)
  have height (i : Fin k) : (1+h^2)*(u i 2) ≤ h^2-1 := by
    have lim:=off i.castSucc last (Fin.castSucc_ne_last i)
    rw [←fiso,fnorth] at lim
    simpa [dot,north,u,h] using lim
  have below (i) : u i 2 < 1 := by
    by_contra! high
    nlinarith only [height i,mul_nonneg (show 0 ≤ 1+h^2 by positivity) (sub_nonneg.mpr high)]
  have rb (i : Fin k) : 0 ≤ radial (u i) ∧ radial (u i) ≤ h := by
    obtain ⟨r0,e,-⟩:=stereo (u i) (uv i) (below i)
    have eqn := mul_le_mul_of_nonneg_right (height i) (show 0 ≤ 1+radial (u i)^2 by positivity)
    rw [mul_assoc,e] at eqn
    have hh : 0 ≤ h := by dsimp [h];positivity
    constructor
    · exact r0
    · nlinarith only [eqn,hh,r0]
  have low (i : Fin k) : (T:ℝ)/512 ≤ radial (u i) := by
    have lim:=south i
    change _ ≤ _*dot (v i.castSucc) (v last) at lim
    rw [←fiso,fnorth] at lim
    have z : ((T:ℝ)/512)^2-1 ≤ (1+((T:ℝ)/512)^2)*(u i 2) := by simpa [dot,north,u] using lim
    obtain ⟨rn,e,_⟩:=stereo (u i) (uv i) (below i)
    have r:=mul_le_mul_of_nonneg_right z (show 0 ≤ 1+radial (u i)^2 by positivity)
    rw [mul_assoc,e] at r
    nlinarith only [r,rn,show 0 ≤ (T:ℝ)/512 by positivity]
  let B (i : Fin k) := bearing (u i)
  let p := Tuple.sort B
  have mono : Monotone (B ∘ p) := Tuple.monotone_sort B
  let a (i : Fin k) := 2048*(B (p i))/(2*Real.pi)
  refine ⟨⟨fun i => radial (u (p i)), a,fun i => rb (p i),?_,?_⟩,fun i => low (p i)⟩
  · intro i j ij
    have o : B (p i) ≤ B (p j) := mono ij.le
    have l : -Real.pi ≤ B (p i) := (Complex.neg_pi_lt_arg _).le
    have g : B (p j) ≤ Real.pi := Complex.arg_le_pi _
    have den : 0 < 2*Real.pi := by positivity
    dsimp only [a]
    rw [←sub_div]
    exact ⟨div_nonneg (by linarith) den.le,(div_le_iff₀ den).mpr (by nlinarith)⟩
  · intro i j ne
    have ineq := off (p i).castSucc (p j).castSucc (fun e => ne (p.injective (Fin.castSucc_injective _ e)))
    rw [←fiso] at ineq
    have PF:=polar_face (uv (p i)) (uv (p j)) (below (p i)) (below (p j)) (h:=h) ineq
    change face h (Real.cos (turn (a j-a i))) _ _ ≤ 0
    have eqn : turn (a j-a i) = -(B (p i)-B (p j)) := by
      dsimp only [turn,a]
      field_simp [Real.pi_ne_zero]
      ring
    simpa only [eqn,Real.cos_neg] using PF
def sepRatio (h : ℕ) : ℝ := (((h:ℝ)/512)^2-1)/(1+((h:ℝ)/512)^2)
theorem odd_word {N H T : ℕ} (o : Odd (N+1)) (v : Fin (N+1) → V) (unit : ∀ i, dot (v i) (v i)=1)
    (off : ∀ i j, i≠j → dot (v i) (v j) ≤ sepRatio H)
    (neg : sepRatio T < 0) (cut : 1+sepRatio H ≤ 2*(sepRatio T)^2) :
    ∃ w : Word H N, ∀ i, (T:ℝ)/512 ≤ w.radius i := by
  classical
  obtain ⟨m,good⟩:=odd_pole o v neg cut unit off
  let p := Equiv.swap (Fin.last N) m
  have last : p (Fin.last N)=m := Equiv.swap_apply_left _ _
  apply word_of_pole (fun i => v (p i)) (fun i => unit _)
  · intro i j neq
    have h:=off (p i) (p j) (p.injective.ne neq)
    have d : 0 < 1+((H:ℝ)/512)^2 := by positivity
    simpa [mul_comm] using (le_div_iff₀ d).mp h
  · intro i
    rw [last]
    have d : 0 < 1+((T:ℝ)/512)^2 := by positivity
    simpa [mul_comm] using (div_le_iff₀ d).mp (good (p i.castSucc))
end SphereGeometry
end

noncomputable section
namespace SphereGeometry
theorem normalize_physical {n N H : ℕ} (b : ℝ) (gt : 1 < n) (one : 1 ≤ b)
    (cube : (n:ℝ) ≤ b^3) (bsq : (b-1)^2 ≤ 1+((H:ℝ)/512)^2)
    (c : Fin N → SphereSmall.Space) (on : ∀ i,‖c i‖=(n:ℝ)^((1:ℝ)/3)-1)
    (sep : ∀ i j, i≠j → 2 ≤ dist (c i) (c j)) :
    ∃ v : Fin N → V, (∀ i, dot (v i) (v i)=1) ∧ ∀ i j, i≠j → dot (v i) (v j) ≤ sepRatio H := by
  let R : ℝ := (n:ℝ)^((1:ℝ)/3)
  have R3 : R^3=n := by
    dsimp [R]
    rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity)]
    norm_num
  have rp0 : 0 ≤ R := Real.rpow_nonneg (by positivity) _
  have rp : 0 < R-1 := by
    by_contra! h
    have m:=pow_le_pow_left₀ rp0 (show R≤1 by linarith) 3
    rw [R3] at m
    norm_num at m
    exact (not_le.mpr gt) (by exact_mod_cast m)
  have up : R ≤ b := by
    by_contra! h
    have m:=pow_lt_pow_left₀ h (show 0 ≤ b by linarith) (by decide : (3:ℕ)≠0)
    rw [R3] at m
    linarith
  have r2 : (R-1)^2 ≤ 1+((H:ℝ)/512)^2 :=
    (pow_le_pow_left₀ rp.le (by linarith : R-1≤b-1) 2).trans bsq
  obtain ⟨unit,off⟩:=SphereSmall.normalized c rp on sep
  let v (i:Fin N) := SphereSmall.normalize (R-1) (c i)
  refine ⟨v,?_,?_⟩
  · intro i
    simpa only [v,dot,SphereSmall.sqNorm,pow_two] using unit i
  · intro i j ne
    have d : 0 < 1+((H:ℝ)/512)^2 := by positivity
    have eqn : sepRatio H=1-2/(1+((H:ℝ)/512)^2) := by
      unfold sepRatio
      field_simp
      ring
    rw [eqn]
    apply (off i j ne).trans
    exact sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos rp) r2) 1
theorem even_word {k H : ℕ} (v : Fin (k+1) → V) (unit : ∀ i, dot (v i) (v i)=1)
    (off : ∀ i j, i≠j → dot (v i) (v j) ≤ sepRatio H) :
    ∃ w : Word H k, ∀ i, (0:ℝ)/512 ≤ w.radius i := by
  have h : ∀ i j, i≠j → (1+((H:ℝ)/512)^2)*dot (v i) (v j) ≤ ((H:ℝ)/512)^2-1 := by
    intro i j ne
    have d : 0 < 1+((H:ℝ)/512)^2 := by positivity
    simpa [mul_comm] using (le_div_iff₀ d).mp (off _ _ ne)
  obtain ⟨w,lower⟩:=word_of_pole (T:=0) v unit h (fun i => by
    let x:=v i.castSucc
    let y:=v (Fin.last k)
    have one : dot x x=1 := unit _
    have two : dot y y=1 := unit _
    have l : -1 ≤ dot x y := by
      dsimp [dot] at one two ⊢
      nlinarith only [one,two,sq_nonneg (x 0+y 0),sq_nonneg (x 1+y 1),sq_nonneg (x 2+y 2)]
    simpa using l)
  exact ⟨w,by simpa only [Nat.cast_zero] using lower⟩

end SphereGeometry
end

noncomputable section
namespace SphereGeometry
inductive Tree
  | empty
  | tip (b : Box)
  | fork (left right : Tree)
private def child (r : Bool) : Tree → Tree
  | .fork l h => if r then h else l
  | _ => .empty
def fetchTree : ℕ → ℕ → Tree → Box
  | 0, _, .tip b => b
  | 0, _, _ => dead
  | n+1, i, t => fetchTree n (i/2) (child (i%2==1) t)
def putTree : ℕ → ℕ → Box → Tree → Tree
  | 0, _, b, _ => .tip b
  | n+1, i, b, t =>
    if i%2=0 then .fork (putTree n (i/2) b (child false t)) (child true t)
    else .fork (child false t) (putTree n (i/2) b (child true t))
def AllBad (H : ℕ) : Tree → Prop
  | .empty => True
  | .tip b => Bad H b
  | .fork l r => AllBad H l ∧ AllBad H r
private theorem child_sound {H : ℕ} {t : Tree} (valid : AllBad H t) (r : Bool) : AllBad H (child r t) := by
  cases t with
  | empty => trivial
  | tip => trivial
  | fork => cases r <;> first | exact valid.1 | exact valid.2
theorem fetch_sound {H : ℕ} (d i : ℕ) {t : Tree} (h : AllBad H t) : Bad H (fetchTree d i t) := by
  induction d generalizing i t with
  | zero => cases t <;> first | exact h | exact bad_dead _
  | succ d ih => exact ih _ (child_sound h _)
theorem put_sound {H : ℕ} (d i : ℕ) {b : Box} {t : Tree} (hb : Bad H b) (ht : AllBad H t) :
    AllBad H (putTree d i b t) := by
  induction d generalizing i t with
  | zero => exact hb
  | succ d ih =>
    simp only [putTree];split
    · exact ⟨ih _ (child_sound ht _), child_sound ht _⟩
    · exact ⟨child_sound ht _, ih _ (child_sound ht _)⟩
end SphereGeometry
end

namespace SphereAngles
set_option maxHeartbeats 2000000 in
private def cosRows : Array (Array ℤ) := #[
#[281474976710656,281473651966971,281469677944992,281463054616405,281453782044102,281441860248966,281427289474657,281410069727898,281390201301827,281367684250292,281342518852999,281314705345451,281284243990441,281251135077836,281215378910746,281176975834595,281135926141122,281092230343912,281045888730056,280996901800801,280945270076342,280890993919261,280834073897230,280774510552684,280712304448875,280647456181535,280579966328301,280509835475542,280437064418456,280361653723163,280283604200493,280202916468268],
#[280119591369847,280033629657038,279945032151706,279853799702834,279759933145445,279663433386016,279564301252761,279462537800078,279358143944363,279251120595517,279141468816178,279029189692659,278914284187511,278796753422432,278676598507519,278553820594047,278428420735506,278300400258032,278169760321378,278036502054238,277900626872976,277762135897824,277621030524012,277477312072349,277330981882999,277182041345058,277030491853157,276876334851567,276719571759125,276560204022977,276398233232713,276233660818115],
#[276066488445624,275896717554984,275724349823752,275549386842565,275371830299285,275191681817522,275008943139275,274823615959394,274635702042133,274445203056509,274252120956509,274056457402634,273858214330769,273657393669484,273453997152580,273248026785744,273039484476026,272828372221246,272614691943095,272398445745898,272179635637053,271958263593618,271734331828021,271507842338556,271278797296564,271047198866934,270813049223631,270576350591177,270337105159286,270095315233124,269850983038820,269604110843319],
#[269354701082442,269102755990551,268848278036339,268591269515825,268331732916591,268069670665696,267805085223642,267537979086436,267268354781621,266996214830672,266721561751222,266444398231564,266164726759211,265882550106811,265597870804959,265310691565032,265021015117153,264728844194758,264434181524875,264137029886241,263837392092932,263535270874796,263230669232809,262923589959092,262614035853223,262302009939899,261987515122158,261670554427514,261351130724056,261029247068688,260704906438323,260378112017466],
#[260048866800266,259717173886385,259383036368040,259046457401425,258707440266700,258365987997729,258022103871553,257675791156152,257327053082372,256975892924273,256622314008393,256266319664473,255907913173621,255547098027853,255183877503216,254818255137105,254450234271338,254079818399061,253707011027368,253331815652065,252954235810678,252574275061997,252191936984773,251807225109769,251420143174226,251030694700262,250638883490515,250244713104582,249848187308277,249449309823551,249048084437166,248644514891621],
#[248238605000527,247830358584486,247419779488480,247006871509525,246591638661499,246174084712878,245754213685693,245332029566004,244907536229274,244480737720766,244051638040645,243620241258588,243186551402717,242750572527131,242312308838733,241871764326586,241428943294568,240983849763276,240536487990804,240086862248400,239634976638218,239180835484307,238724443071009,238265803599485,237804921545483,237341801167005,236876446761775,236408862832580,235939053673549,235467023750028,234992777571933,234516319471136],
#[234037654016207,233556785676605,233073718966204,232588458511526,232101008840451,231611374466817,231119560129152,230625570338880,230129409857195,229631083249998,229130595246948,228627950562338,228123153938507,227616210132717,227107123884472,226595899965467,226082543266361,225567058543051,225049450719848,224529724597627,224007885096479,223483937188067,222957885695892,222429735631906,221899491896998,221367159610124,220832743712480,220296249244336,219757681196706,219217044760533,218674344884298,218129586756544],
#[217582775484442,217033916246614,216483014178660,215930074482926,215375102362013,214818103025489,214259081726758,213698043683999,213134994269443,212569938675705,212002882266313,211433830409230,210862788507397,210289761796661,209714755760523,209137775734652,208558827260573,207977915749468,207395046585171,206810225399346,206223457551689,205634748709051,205044104279838,204451529878460,203857031090771,203260613506213,202662282757220,202062044438656,201459904178576,200855867741297,200249940698597,199642128865184],
#[199032437864209,198420873478655,197807441519103,197192147656208,196574997730244,195955997544140,195335152885535,194712469693585,194087953774960,193461610966847,192833447258363,192203468461536,191571680555797,190938089552574,190302701290514,189665521816229,189026557131526,188385813177975,187743296099291,187099011900769,186452966587861,185805166355549,185155617176469,184504325229224,183851296691384,183196537619532,182540054210120,181881852633732,181221939123542,180560319797113,179897001029288,179231988975007],
#[178565289849628,177896910029930,177226855721505,176555133272994,175881748991989,175206709245549,174530020369512,173851688724095,173171720717526,172490122738267,171806901127957,171122062458657,170435613054057,169747559479612,169057908119306,168366665490240,167673838124814,166979432519626,166283455246533,165585912820834,164886811828959,164186158771490,163483960394303,162780223155096,162074953816667,161368158902545,160659845092628,159950019101922,159238687563091,158525857212927,157811534720548,157095726838335],
#[156378440248214,155659681796067,154939458148912,154217776198986,153494642611729,152770064261840,152044047960602,151316600601446,150587728873486,149857439801447,149125740183823,148392636939621,147658136887599,146922247044552,146184974262666,145446325570874,144706307798162,143964927993877,143222193109274,142478110158943,141732686120400,140985928025568,140237842911573,139488437743646,138737719704520,137985695743163,137232372990645,136477758588210,135721859535765,134964683009221,134206236108537,133446526003300],
#[132685559843249,131923344707912,131159887905024,130395196567314,129629277815080,128862138981796,128093787190696,127324229710491,126553473781192,125781526687706,125008395651781,124234087978695,123458610957879,122681971817854,121904177991158,121125236689343,120345155340852,119563941191257,118781601646847,117998144123392,117213575877293,116427904358494,115641136907777,114853281038426,114064344107296,113274333546830,112483256737296,111691121163610,110897934356167,110103703667514,109308436611774,108512140700395],
#[107714823410466,106916492249410,106117154745309,105316818393580,104515490700066,103713179302646,102909891641669,102105635388621,101300418014618,100494247146471,99687130376015,98879075292564,98070089498828,97260180621397,96449356271710,95637624045724,94824991666776,94011466696657,93197056894622,92381769810897,91565613185313,90748594742797,89930722066622,89112002865619,88292444943802,87472055953679,86650843641055,85828815662004,85005979863578,84182343892156,83357915595867,82532702641905],
#[81706712838757,80879953963710,80052433801522,79224160136593,78395140767001,77565383456061,76734896089595,75903686457562,75071762323992,74239131566419,73405802083841,72571781608931,71737078038651,70901699245347,70065653075406,69228947402478,68391590058444,67553589026738,66714952086394,65875687221985,65035802252969,64195305178660,63354203800401,62512506109199,61670219988041,60827353405985,59983914267587,59139910477337,58295350072066,57450240954897,56604591031905,55758408356962],
#[54911700790128,54064476368402,53216743045028,52368508820706,51519781666901,50670569573018,49820880529492,48970722536536,48120103561126,47269031674851,46417514823573,45565561054314,44713178441506,43860374908786,43007158522560,42153537330013,41299519351064,40445112635348,39590325178393,38735165098146,37879640381525,37023759153339,36167529382420,35310959214220,34454056630254,33596829738577,32739286607464,31881435310361,31023283906979,30164840445323,29306113102834,28447109894609],
#[27587838869598,26728308167184,25868525926259,25008500128762,24148238939981,23287750429974,22427042724756,21566123909234,20705002099172,19843685334520,18982181830041,18120499608391,17258646842866,16396631596040,15534461984362,14672146150530,13809692210510,12947108265705,12084402449382,11221582882681,10358657672121,9495634908537,8632522792420,7769329377965,6906062858793,6042731284700,5179342819864,4315905596774,3452427735527,2588917358740,1725382607721,861831607119],
#[-1727562130,-865286684640,-1728837709352,-2592372445496,-3455882826144,-4319360691952,-5182797919725,-6046186366639,-6909517922798,-7772784458862,-8635977840718,-9499089985135,-10362112694922,-11225037932156,-12087857480803,-12950563299950,-13813147233037,-14675601168537,-15537916981698,-16400086563763,-17262101781070,-18123954537340,-18985636715981,-19847140234361,-20708456923252,-21569578746281,-22430497517694,-23291205206560,-24151693690471,-25011954852211,-25871980611218,-26731762856738],
#[-27591293496296,-28450564494488,-29309567670530,-30168294977120,-31026738389265,-31884889768283,-32742741001965,-33600284100557,-34457510943086,-35314413465008,-36170983609688,-37027213303099,-37883094536841,-38738619168436,-39593779210097,-40448566568830,-41302973245455,-42156991131072,-43010612265262,-43863828581725,-44716632035046,-45569014606970,-46420968274166,-47272485053414,-48123556858756,-48974175705794,-49824333636123,-50674022571749,-51523234582877,-52371961657471,-53220195776836,-54067928979001],
#[-54915153284712,-55761860709590,-56608043292194,-57453693052348,-58298802092593,-59143362361056,-59987365995897,-60830805010989,-61673671430522,-62515957394910,-63357654937108,-64198756137457,-65039253088038,-65879137861787,-66718402591888,-67557039315095,-68395040173037,-69232397309562,-70069102800730,-70905148745318,-71740527345487,-72575230693830,-73409250942545,-74242580242281,-75075210740662,-75907134637034,-76738344038239,-77568831156424,-78398588193110,-79227607319086,-80055880690422,-80883400586384],
#[-81710159171654,-82536148676227,-83361361319058,-84185789325948,-85009424953994,-85832260474331,-86654288069390,-87475500082237,-88295888704283,-89115446287630,-89934165082592,-90752037352474,-91569055457233,-92385211680640,-93200498367780,-94014907786413,-94828432294326,-95641064246449,-96452796015570,-97263619936300,-98073528340685,-98882513665185,-99690568267043,-100497684548007,-101303854894865,-102109071734806,-102913327483484,-103716614561719,-104518925455280,-105320252543856,-106120588339078,-106919925251743],
#[-107718255825266,-108515572508033,-109311867800859,-110107134199188,-110901364226319,-111694550399137,-112486685258783,-113277761371862,-114067771238451,-114856707450143,-115644562608088,-116431329275577,-117217000030194,-118001567472793,-118785024252187,-119567362976934,-120348576308465,-121128656844016,-121907597257399,-122685390253393,-123462028456699,-124237504598436,-125011811339937,-125784941446181,-126556887603140,-127327642552044,-128097199032712,-128865549807942,-129632687636931,-130398605309866,-131163295644660,-131926751371752],
#[-132688965377180,-133449930424054,-134209639411704,-134968085155376,-135725260509461,-136481158362250,-137235771589760,-137989093089263,-138741115773135,-139491832581837,-140241236409927,-140989320241721,-141736076992663,-142481499683276,-143225581274468,-143968314755023,-144709693133713,-145449709439310,-146188356705869,-146925627977460,-147661516335438,-148396014814161,-149129116540199,-149860814564960,-150591102052469,-151319972107810,-152047417835066,-152773432450974,-153498009088268,-154221140947361,-154942821176641,-155663043017250],
#[-156381799700410,-157099084411701,-157814890462470,-158529211052861,-159242039508319,-159953369102948,-160663193140147,-161371504933088,-162078297820248,-162783565144900,-163487300266038,-164189496588036,-164890147454840,-165589246311514,-166286786539551,-166982761615030,-167677164966553,-168369990049714,-169061230355431,-169750879365568,-170438930601582,-171125377575696,-171810213850825,-172493432943348,-173175028460098,-173854993937096,-174533323028093,-175210009319013,-175885046447764,-176558428051772,-177230147802328,-177900199362996],
#[-178568576437767,-179235272732995,-179900281995130,-180563597918887,-181225214305065,-181885124905276,-182543323486102,-183199803891725,-183854559929171,-184507585427388,-185158874239622,-185808420246592,-186456217342838,-187102259391249,-187746540357327,-188389054130485,-189029794708859,-189668756037892,-190305932079253,-190941316884253,-191574904441904,-192206688797838,-192836664020051,-193464824135848,-194091163260186,-194715675510536,-195338354976711,-195959195827841,-196578192200146,-197195338259693,-197810628225046,-198424056285925],
#[-199035616678308,-199645303651233,-200253111436017,-200859034327178,-201463066644575,-202065202659923,-202665436744538,-203263763209595,-203860176463257,-204454670876072,-205047240842316,-205637880790868,-206226585161541,-206813348413352,-207398165037501,-207981029501021,-208561936345622,-209140880067558,-209717855257408,-210292856467415,-210865878262469,-211436915285173,-212005962142443,-212573013499984,-213138063980606,-213701108289124,-214262141115717,-214821157202236,-215378151255521,-215933118060994,-216486052379638,-217036949008903],
#[-217585802762462,-218132608469888,-218677360988394,-219220055192575,-219760685967173,-220299248230047,-220835736922693,-221370146963073,-221902473358067,-222432711077750,-222960855113331,-223486900526572,-224010842353533,-224532675655465,-225052395544360,-225569997087860,-226085475438288,-226598825751655,-227110043164511,-227619122904023,-228126060140498,-228630850135220,-229133488118934,-229633969363946,-230132289156227,-230628442805209,-231122425643631,-231614233033766,-232103860316943,-232591302898137,-233076556205599,-233559615658886],
#[-234040476691485,-234519134808660,-234995585491194,-235469824252823,-235941846627911,-236411648191032,-236879224490906,-237344571138126,-237807683769224,-238268557994036,-238727189501828,-239183573965870,-239637707073489,-240089584576906,-240539202212487,-240986555741544,-241431640972712,-241874453684366,-242314989725056,-242753244960305,-243189215240248,-243622896485584,-244054284586121,-244483375510114,-244910165202757,-245334649649619,-245756824852283,-246176686840362,-246594231657747,-247009455387835,-247422354096907,-247832923922647],
#[-248241160979859,-248647061442988,-249050621486645,-249451837305990,-249850705127000,-250247221195539,-250641381777032,-251033183165506,-251422621666243,-251809693629000,-252194395388577,-252576723343092,-252956673875310,-253334243424196,-253709428430510,-254082225360648,-254452630705032,-254820640977377,-255186252716020,-255549462474790,-255910266844470,-256268662413523,-256624645824138,-256978213708166,-257329362756685,-257678089651834,-258024391112072,-258368263879765,-258709704717558,-259048710407595,-259385277763147,-259719403613743],
#[-260051084822955,-260380318251254,-260707100817719,-261031429436601,-261353301046857,-261672712636464,-261989661187084,-262304143718032,-262616157268693,-262925698908849,-263232765707330,-263537354784888,-263839463282140,-264139088335305,-264436227144438,-264730876901719,-265023034833731,-265312698190727,-265599864246408,-265884530296487,-266166693662887,-266446351686309,-266723501746403,-266998141215336,-267270267522993,-267539878094744,-267806970405335,-268071541935489,-268333590192604,-268593112711489,-268850107046321,-269104570781628],
#[-269356501519585,-269605896895596,-269852754547751,-270097072167762,-270338847440068,-270578078103725,-270814761899498,-271048896599746,-271280479998618,-271509509917060,-271735984199791,-271959900713947,-272181257353037,-272400052035999,-272616282694535,-272829947303556,-273041043845947,-273249570328922,-273455524800457,-273658905316232,-273859709960894,-274057936845163,-274253584107992,-274446649896277,-274637132398996,-274825029826675,-275010340401728,-275193062387450,-275373194061937,-275550733726367,-275725679706029,-275898030362946],
#[-276067784075423,-276234939234939,-276399494273304,-276561447640950,-276720797816902,-276877543294609,-277031682603632,-277183214290752,-277332136929301,-277478449113146,-277622149471931,-277763236653784,-277901709321284,-278037566176553,-278170805939745,-278301427359252,-278429429198539,-278554810259568,-278677569359518,-278797705337350,-278915217070466,-279030103447998,-279142363388140,-279251995834981,-279358999758320,-279463374145833,-279565118016348,-279664230415726,-279760710405326,-279854557081423,-279945769558212,-280034346976143],
#[-280120288502451,-280203593326837,-280284260665539,-280362289758579,-280437679871505,-280510430296018,-280580540343851,-280648009357864,-280712836699328,-280775021761625,-280834563956608,-280891462724305,-280945717528319,-280997327858008,-281046293227595,-281092613175082,-281136287266107,-281177315086671,-281215696252577,-281251430400145,-281284517194744,-281314956323616,-281342747499958,-281367890461900,-281390384972726,-281410230820116,-281427427817173,-281441975802155,-281453874636956,-281463124209972,-281469724433409,-281473675245162],
#[-281474976710656]
]
def storedCos (n : ℕ) : ℤ := (cosRows[n/32]!)[n%32]!
set_option maxRecDepth 150000 in
set_option maxHeartbeats 8000000 in
private theorem table_checked : (List.range 1025).all (fun i => decide (storedCos i=lower 2048 i)) := by
  decide +kernel
theorem stored_eq {i : ℕ} (ok : 2*i ≤ 2048) : storedCos i=lower 2048 i :=
  of_decide_eq_true ((List.all_eq_true.mp table_checked) i (List.mem_range.mpr (by omega)))
end SphereAngles

noncomputable section
namespace SphereGeometry
def liftSlot (n : ℕ) (a : Array ℕ) (i : ℕ) := a[i]! + if a[i]! < a[0]! then n else 0
def seqOK (n k : ℕ) (a : Array ℕ) :=
  (List.range (k-1)).all (fun i => decide (liftSlot n a i < liftSlot n a (i+1)))
private theorem seq_strict {n k : ℕ} {a : Array ℕ} (pass : seqOK n k a) :
    StrictMono (fun i : Fin k => liftSlot n a i.val) := by
  cases k with
  | zero => intro i;exact Fin.elim0 i
  | succ k =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    exact of_decide_eq_true ((List.all_eq_true.mp pass) i.val (List.mem_range.mpr (by simp)))
private theorem seq_cyc {k n : ℕ} {a : Array ℕ} (p : Fin k → Fin n) (defn : ∀ i, (p i).val=a[i.val]!)
    (ok : seqOK n k a) : Cyc p (fun i => Sel a i.val) := by
  intro i j ij
  have ord:=seq_strict ok ij
  have pi:= (p i).isLt
  have pj:= (p j).isLt
  have eqi:=defn i
  have eqj:=defn j
  dsimp only [liftSlot] at ord
  by_cases u:a[i.val]! < a[0]! <;> by_cases v:a[j.val]! < a[0]!
  · left;refine ⟨by simp [Sel,u,v],?_⟩
    change (p i).val < (p j).val
    simp [u,v] at ord;omega
  · simp [u,v] at ord;omega
  · right;refine ⟨by simp [Sel,u],by simp [Sel,v],?_⟩
    change (p j).val < (p i).val;omega
  · left;refine ⟨by simp [Sel,u,v],?_⟩
    change (p i).val < (p j).val;simp [u,v] at ord;omega
def linearProj (b a : Box) (ids : Array ℕ) (rev : Bool) :=
  seqOK a.size b.size ids && (List.range b.size).all (fun i =>
    let j := ids[i]!
    decide (j < a.size ∧ BandIncl a[if rev then a.size-1-j else j]! b[i]!))
theorem fast_proj {b a : Box} {ids : Array ℕ} {rev : Bool} (ok : linearProj b a ids rev) :
    projOK b a ids rev := by
  obtain ⟨ord,all⟩:=Bool.and_eq_true_iff.mp ok
  have values (i : Fin b.size) := of_decide_eq_true ((List.all_eq_true.mp all) i.val (List.mem_range.mpr i.isLt))
  have bounds (i : Fin b.size) : ids[i.val]! < a.size := (values i).1
  unfold projOK
  rw [dif_pos bounds]
  apply decide_eq_true
  refine ⟨seq_cyc _ (fun _=>rfl) ord,?_⟩
  intro i
  cases rev <;> simpa [back,Fin.rev,Nat.sub_sub,Nat.add_comm] using (values i).2
def qEdge (H : ℕ) (b : Box) (i j d : ℕ) : Bool :=
  decide (i < b.size ∧ j < b.size ∧ i≠j ∧ 2*d ≤ 2048) &&
  (d==0 || decide (ends H b[i]! b[j]! (SphereAngles.storedCos d)))
private theorem qEdge_eq (H : ℕ) (b : Box) (i j d : ℕ) : qEdge H b i j d=edge H b i j d := by
  by_cases h : 2*d ≤ 2048
  · simp only [qEdge,edge,SphereAngles.stored_eq h]
  · simp [qEdge,edge,h]
def qPath (H : ℕ) (b : Box) (start : ℕ) : ℕ → ℤ → List (ℕ×ℕ) → Bool
  | i,z,[] => decide (i=start ∧ 0 < z)
  | i,z,(j,d)::xs => qEdge H b i j d && qPath H b start j (z+weight i j d) xs
private theorem qPath_eq (H : ℕ) (b : Box) (start i : ℕ) (z : ℤ) (xs : List (ℕ×ℕ)) :
    qPath H b start i z xs=pathOK H b start i z xs := by
  induction xs generalizing i z with
  | nil => rfl
  | cons hd xs ih => rcases hd with ⟨j,d⟩;simp only [qPath,pathOK,qEdge_eq,ih]
def qJoin (H m j : ℕ) (a b : Box) (ia ib : Array ℕ) (ra rb : Bool) : Box :=
  let x := spread H m a ia
  let y := spread H m b ib
  let v := envelope m j x y
  let cut := x[j]!.2
  if j < v.size ∧ linearProj a (halfBox v j cut true) (premap m ia ra) ra ∧
      linearProj b (halfBox v j cut false) (premap m ib rb) rb then v else dead
theorem qJoin_sound {H m j : ℕ} {a b : Box} {ia ib : Array ℕ} {ra rb : Bool}
    (pa : Bad H a) (pb : Bad H b) : Bad H (qJoin H m j a b ia ib ra rb) := by
  unfold qJoin
  dsimp only
  split
  next cert => exact bad_resolve cert.1 (bad_project pa (fast_proj cert.2.1)) (bad_project pb (fast_proj cert.2.2))
  next => exact bad_dead _
def qevalTree (H bits : ℕ) (db : Tree) : Op → Box
  | .pair b i j => if Dom H b && blocked H b i j then b else dead
  | .loop b i path => if Dom H b ∧ i < b.size ∧ qPath H b i i 0 path then b else dead
  | .join m a b j ia ib ra rb =>
      qJoin H m j (fetchTree bits a db) (fetchTree bits b db) ia ib ra rb
theorem qeval_sound {H bits : ℕ} {db : Tree} (good : AllBad H db) (op : Op) : Bad H (qevalTree H bits db op) := by
  cases op with
  | pair b i j => exact entry_sound (empty_good H) (.pair b i j)
  | loop b i path => simp only [qevalTree,qPath_eq];exact entry_sound (empty_good H) (.loop b i path)
  | join m a b j ia ib ra rb => exact qJoin_sound (fetch_sound _ _ good) (fetch_sound _ _ good)
end SphereGeometry
end

noncomputable section
namespace SphereGeometry

private theorem contained_bad {H : ℕ} {a b : Box} (old : Bad H b) (sz : a.size=b.size)
    (inc : ∀ i : Fin a.size, BandIncl a[i.val]! b[i.val]!) : Bad H a := by
  intro w hit
  have applyOld {n : ℕ} (v : Word H n) (e : n=b.size) (f : Fits v b) : False := by
    subst n; exact old v f
  apply applyOld w sz
  intro i
  obtain ⟨l,u⟩:=inc i
  have h:=hit i
  exact ⟨le_trans (by gcongr) h.1, le_trans h.2 (by gcongr)⟩

theorem hull_bad {H m j : ℕ} {x y : Box} (hx : Bad H x) (hy : Bad H y)
    (sx : x.size=m) (sy : y.size=m) (bound : j < m)
    (ordered : x[j]!.1 ≤ y[j]!.1 ∧ y[j]!.1 ≤ x[j]!.2 ∧ x[j]!.2 ≤ y[j]!.2) :
    Bad H (envelope m j x y) := by
  let v:=envelope m j x y
  have vs : v.size=m := by simp [v,envelope]
  have vi (i : ℕ) (ih : i < m) :
      v[i]! = (if i=j then (min x[i]!.1 y[i]!.1,max x[i]!.2 y[i]!.2)
                   else (max x[i]!.1 y[i]!.1,min x[i]!.2 y[i]!.2)) := by
    simp [v,envelope,getElem!_pos,ih]
  have side (left : Bool) : Bad H (halfBox v j x[j]!.2 left) := by
    let o:=if left then x else y
    have old : Bad H o := by cases left <;> first | exact hx | exact hy
    apply contained_bad old
    · cases left <;> simp [halfBox,vs,o,sx,sy]
    · intro i
      have ih : i.val < m := by simpa only [halfBox,Array.size_ofFn,vs] using i.isLt
      have ihv : i.val < v.size := vs.symm ▸ ih
      have he : (halfBox v j x[j]!.2 left)[i.val]! =
          (if i.val=j then if left then (v[i.val]!.1,min v[i.val]!.2 x[j]!.2)
             else (max v[i.val]!.1 x[j]!.2,v[i.val]!.2) else v[i.val]!) := by
        simp [halfBox,getElem!_pos,ihv]
      rw [he,vi _ ih]
      by_cases e : i.val=j
      · simp only [e,if_true,min_eq_left ordered.1,max_eq_right ordered.2.2]
        cases left <;> simp [o,BandIncl] <;> omega
      · simp only [if_neg e];cases left <;> simp [o,BandIncl]
  exact bad_resolve (by simpa only [vs] using bound : j < v.size) (side true) (side false)

def lifted (H m : ℕ) (a : Box) (ia : Array ℕ) (ra : Bool) : Box :=
  if ia.isEmpty then a else
    let x:=spread H m a ia
    if linearProj a x (premap m ia ra) ra then x else dead

theorem lifted_good {H m : ℕ} {a : Box} (ha : Bad H a) (ia : Array ℕ) (ra : Bool) :
    Bad H (lifted H m a ia ra) := by
  unfold lifted;split
  · exact ha
  · dsimp only;split
    next ok => exact bad_project ha (fast_proj ok)
    next => exact bad_dead _

def smallJoin (H m j : ℕ) (a b : Box) (ia ib : Array ℕ) (ra rb : Bool) : Box :=
  let x:=lifted H m a ia ra
  let y:=lifted H m b ib rb
  if j < m ∧ x.size=m ∧ y.size=m ∧
      x[j]!.1 ≤ y[j]!.1 ∧ y[j]!.1 ≤ x[j]!.2 ∧ x[j]!.2 ≤ y[j]!.2
  then envelope m j x y else dead

theorem smallJoin_sound {H m j : ℕ} {a b : Box} {ia ib : Array ℕ} {ra rb : Bool}
    (ha : Bad H a) (hb : Bad H b) : Bad H (smallJoin H m j a b ia ib ra rb) := by
  unfold smallJoin; dsimp only; split
  next ok =>
    rcases ok with ⟨jm,sx,sy,l,c,u⟩
    exact hull_bad (lifted_good ha ia ra) (lifted_good hb ib rb) sx sy jm ⟨l,c,u⟩
  next => exact bad_dead _
end SphereGeometry
end

noncomputable section
namespace SphereGeometry
theorem sole_root (H T k : ℕ) (ids : Array ℕ) (rev : Bool) {b : Box} (old : Bad H b)
    (checked : linearProj b (Array.replicate k (T,H)) (premap k ids rev) rev) :
    ¬ ∃ w : Word H k, ∀ i, (T:ℝ)/512 ≤ w.radius i := by
  have bad:=bad_project old (fast_proj checked)
  rintro ⟨w,lo⟩
  have applyBad {n : ℕ} {a : Box} (h : Bad H a) (v : Word H n) (sz : n=a.size)
      (fit : Fits v a) : False := by subst n;exact h v fit
  apply applyBad bad w (by simp)
  intro i
  simpa [InBand,getElem!_pos,i.isLt] using And.intro (lo i) (w.bound i).2
end SphereGeometry
end

noncomputable section
namespace SphereGeometry.Trim
abbrev Rows := Array (Array ℕ)
def rowGet (a : Rows) (i : ℕ) := (a[i/32]!)[i%32]!
structure Wire where
  bandBits : ℕ
  priorBits : ℕ
  localBits : ℕ
  palette : Rows
  bounds : Rows
private def bitsM (k : ℕ) : StateM ℕ ℕ := fun n => (n % 2^k,n / 2^k)
private def readBand (w : Wire) : StateM ℕ Band := do
  let kind ← bitsM 1
  let idx ← bitsM (if kind=0 then 4 else w.bandBits)
  let v := rowGet w.palette idx
  return (v%1024,v/1024)
private def bands (w : Wire) (m : ℕ) : StateM ℕ Box := do
  return (← (List.range m).mapM (fun _ => readBand w)).toArray
def boxAt (w : Wire) (i : ℕ) : Box :=
  let v := rowGet w.bounds i
  (bands w (v%16)).run' (v/16)
private def indexM (w : Wire) (prior localId : ℕ) : StateM ℕ ℕ := do
  let external ← bitsM 1
  if external=1 then return ← bitsM w.priorBits
  let direct ← bitsM 1
  if direct=0 then return prior+(localId-1)
  return prior+(← bitsM w.localBits)
private def embedM (m : ℕ) : StateM ℕ (Array ℕ×Bool) := do
  let full := 2^m-1
  let ext ← bitsM 1
  let mask : ℕ ← if ext=0 then pure full else do
    let sparse ← bitsM 1
    if sparse=0 then do
      let j ← bitsM 4
      pure (full-2^j)
    else bitsM m
  let nontriv ← bitsM 1
  let (start,sgn) ← if nontriv=0 then pure (0,0) else do
    let start ← bitsM 4
    let sgn ← bitsM 1
    pure (start,sgn)
  if ext=0 && nontriv=0 then return (#[],false)
  let slots:=((List.range m).filter (fun i=>mask.testBit i)).toArray
  let n:=slots.size
  return (Array.ofFn (fun i : Fin n => slots[(if sgn=0 then start+i.val else start+n-i.val)%n]!),decide (sgn≠0))
private def readWire (w : Wire) (prior localId : ℕ) : StateM ℕ Op := do
  let tag ← bitsM 2
  let m ← bitsM 4
  if tag=0 then
    let j ← bitsM 4
    let a ← indexM w prior localId
    let b ← indexM w prior localId
    let (ia,ra) ← embedM m
    let (ib,rb) ← embedM m
    return .join m a b j ia ib ra rb
  let b ← bands w m
  if tag=1 then return .pair b 0 1
  let route ← (List.range m).mapM fun i => do
    let d ← bitsM 11
    pure ((i+1)%m,d)
  return .loop b 0 route
def Before (H : ℕ) (w : Wire) (n : ℕ) := ∀ i, i < n → Bad H (boxAt w i)
theorem startBefore (H : ℕ) (w : Wire) : Before H w 0 := by intro i h;omega
def getRef (w : Wire) (prior : ℕ) (t : Tree) (i : ℕ) : Box :=
  if i < prior then boxAt w i else fetchTree w.localBits (i-prior) t
private theorem get_good {H prior : ℕ} {w : Wire} {t : Tree} (h : Before H w prior)
    (localOK : AllBad H t) (i : ℕ) : Bad H (getRef w prior t i) := by
  unfold getRef;split
  next lt => exact h _ lt
  next => exact fetch_sound _ _ localOK
def nextBox (H : ℕ) (w : Wire) (prior : ℕ) (t : Tree) : Op → Box
  | .pair b i j => if Dom H b && blocked H b i j then b else dead
  | .loop b i path => if Dom H b ∧ i < b.size ∧ qPath H b i i 0 path then b else dead
  | .join m a b j ia ib ra rb =>
      smallJoin H m j (getRef w prior t a) (getRef w prior t b) ia ib ra rb
private theorem next_sound {H prior : ℕ} {w : Wire} {t : Tree} (h : Before H w prior)
    (localOK : AllBad H t) (op : Op) : Bad H (nextBox H w prior t op) := by
  cases op with
  | pair b i j => exact qeval_sound (bits:=0) (db:=Tree.empty) (by trivial) (.pair b i j)
  | loop b i route => exact qeval_sound (bits:=0) (db:=Tree.empty) (by trivial) (.loop b i route)
  | join m a b j ia ib ra rb => exact smallJoin_sound (get_good h localOK a) (get_good h localOK b)
def micro (H : ℕ) (w : Wire) (prior : ℕ) : ℕ → ℕ → ℕ → Tree → ℕ × Tree
  | 0,_,i,t => (i,t)
  | n+1,z,i,t =>
    let p := readWire w prior i z
    micro H w prior n p.2 (i+1) (putTree w.localBits i (nextBox H w prior t p.1) t)
private theorem micro_sound {H prior : ℕ} {w : Wire} (old : Before H w prior)
    (n z i : ℕ) (t : Tree) (ok : AllBad H t) : AllBad H (micro H w prior n z i t).2 := by
  induction n generalizing z i t with
  | zero => exact ok
  | succ n ih => exact ih _ _ _ (put_sound _ _ (next_sound old ok _) ok)
def localBook (H : ℕ) (w : Wire) (prior : ℕ) (chunks : List (ℕ×ℕ)) : Tree :=
  (chunks.foldl (fun p c => micro H w prior c.1 c.2 p.1 p.2) (0,Tree.empty)).2
private theorem local_sound {H prior : ℕ} {w : Wire} (old : Before H w prior) (chunks : List (ℕ×ℕ)) :
    AllBad H (localBook H w prior chunks) := by
  have recu (xs : List (ℕ×ℕ)) (p : ℕ×Tree) (ok : AllBad H p.2) :
      AllBad H (xs.foldl (fun p c => micro H w prior c.1 c.2 p.1 p.2) p).2 := by
    induction xs generalizing p with
    | nil => exact ok
    | cons c xs ih => exact ih _ (micro_sound old _ _ _ _ ok)
  exact recu chunks (0,Tree.empty) trivial
def exported (len mask : ℕ) := ((List.range len).filter (fun i=>mask.testBit i)).toArray
def blockOK (H : ℕ) (w : Wire) (prior len mask total : ℕ) (chunks : List (ℕ×ℕ)) :=
  let outs:=exported len mask
  let t:=localBook H w prior chunks
  (List.range total).all (fun k => decide (fetchTree w.localBits outs[k]! t = boxAt w (prior+k)))
theorem extendBefore (H : ℕ) (w : Wire) (prior len mask total : ℕ) (chunks : List (ℕ×ℕ))
    (old : Before H w prior) (valid : blockOK H w prior len mask total chunks) : Before H w (prior+total) := by
  intro i lt
  by_cases prev : i < prior
  · exact old _ prev
  let k:=i-prior
  have eqn : prior+k=i := by dsimp [k];omega
  have e:=of_decide_eq_true ((List.all_eq_true.mp valid) k (List.mem_range.mpr (by dsimp [k];omega)))
  have h:=fetch_sound w.localBits ((exported len mask)[k]!) (local_sound old chunks)
  rw [e,eqn] at h
  exact h
end SphereGeometry.Trim
end

namespace SphereGeometry.Trim.Uniform7
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def pal : Rows := #[
#[0x9b4b7,0x9b566,0x9b56d,0x37c00,0x9b400,0x9b4a7,0x9b4a5,0x8b4df,0x9b498,0x9b562,0x5b894,0x5a0b7,0x38400,0x37cb1,0x37cb7,0x698df,0x914b7,0x9b499,0x9b4bf]
]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def bounds : Rows := #[
#[0x6]
]
private def wire : Wire := ⟨5,0,7,pal,bounds⟩
private def p0 : List (ℕ×ℕ) := [(12,0x1123016004ac11734c698a214322e42121841a00340c1214120980280e2602550148c1302d25a4b496925aa731cc534178063509e9692d25115723c8e696554ab95518d83887944288510a21e200000b51a),(10,0x460600c1185805046260a2144288510d214d0000214ad0002160019130420648c058012b0464d214428868c8c884094a3689c008d8)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c0 : Before 621 wire 1 :=
  extendBefore 621 wire 0 22 0x200000 1 p0 (startBefore 621 wire) (by decide +kernel)
set_option maxRecDepth 30000 in
theorem impossible : ¬(∃ w : Word 621 6, ∀ i, ((183:ℕ):ℝ)/512 ≤ w.radius i) :=
  sole_root 621 183 6 #[0,1,2,3,4,5] false (c0 0 (by decide)) (by decide +kernel)
end SphereGeometry.Trim.Uniform7

namespace SphereGeometry.Trim.Uniform8
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def pal : Rows := #[
#[0xa3946,0xa3800,0x51c00,0xa39e6,0x64000,0x7a946,0xa3891,0xa3a3a,0xa3a3c,0xa3990,0xa38a3,0x52000,0x28c00,0x51ca3,0x40800,0x408be,0x3d400,0x7a940,0xa3901,0x524a3,0x51cf5,0x51cbe,0x8f1e6,0x2f800,0x5389a,0xa38b6,0xa3944,0xa2095,0x7a947,0x3d88f,0x520a3,0x3d899],
#[0x640a3,0x52400,0x760be,0x524bc,0x51d01,0x640be,0xa39e0,0xa39c2,0xa38f5,0xa38b2,0xa39d6,0xa3935,0xa38d0,0x35c00,0x524b7,0x5a400,0x52496,0x59000,0x51cd6,0x524d7,0x3c400,0x524be,0x51c8a,0x2dc00,0x520be,0x3e000,0x7b494,0x7a896,0x7a92b,0x51cbc,0x19800,0x7a872],
#[0x6f102,0xa3836,0x734be,0xa3850,0x7a8c2,0x7b0be,0x7a8d8,0x77102,0xa385d,0x7f4be,0x7a935,0x408bc,0x7a915,0x40cbc,0x18800,0x2b83a,0x16800,0x51cfb,0x2904d,0x29c00,0x408bb,0x8f000,0x23c00,0x28c76,0x29883,0x410be,0x2987f,0xa39ba,0x2d000,0x64101,0xa3953,0xa38be],
#[0x524d2,0x3d49f,0x3d4a3,0x3dc93,0x520f5,0xa3898,0x8f0cc,0x860f5,0x3309e,0x47800,0x330a3,0xa39d1,0x51d1e,0x2dca3,0x9963a,0x8291e,0xa3a4f,0xa38a6,0xa38a4,0x82d1e,0x33c8d,0x640cc,0x8dcf5,0xa38ee,0xa38ed,0x3d8a3,0xa388c,0xa389e]
]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def bounds : Rows := #[
#[0x4b08845,0x182f2,0x1a316,0x4002d85,0x4002c47,0x35336,0x827,0x842108847,0x10948af87,0x1a2739376,0x18a3d213b5,0x314822293f6,0x842108427]
]
private def wire : Wire := ⟨7,4,7,pal,bounds⟩
private def p0 : List (ℕ×ℕ) := [(12,0x17e2fc5f8001c738000000be843d299f004ce06f80257057c01338445f02c0e10732e65c001e63cd29490c8bad21b3cc7990d12d65b481fc0123817e0095c13f004ce00032e4a8001c038070252594210878e01c0380700e021084216),(12,0x182f240c902c2a0292058d43b8798991313b8467132b1ac150048c044012b00fc0b0302e0cb8003cc798f34a4443230b40048dc004c8e002a570940399c),(12,0x31e17854038e17914460448bf11245e560038b7ac0909c8e05f85a570340f99c048660706890d42e0c52fc5f8bf0de3c800001a31684297e2fc0012024000004c36b4062e178980005f8bf1123cc8340003591a5a),(12,0x411b802791c0144ae0681b3381414c0e1052fc5f8bf17d20a000006a66d0002fc5f8bf17e0008240000004737a3463b0399c0df0b4ae068153380fe2381c8d10f9e6e05c),(12,0x1cc4a16535456102196319266e6562ec6a88923932c637a5e5562666a8891122b06a0c693918f8d68883581c2325f8d511232c46146345c4c3b4041719c4e15f2fc44889158350a642c1c0bfb5c7d24b897e32c798cb314f68ef2b0b12fc448cb1963280022bba2bab400f89c),(12,0x8717e2244488923f5312c4574ad03c670a02719c682ab2b054d55a48a8e852a410af219c121020604f9af32c7991b9191a3927d60006bccb112224a608c8d2c4573ad004631b83b63295c020de67012e2058),(12,0x109f926260133e11807c95028068d5155472abedcb7dcb558484c95807c95028150da112470abe0eb3e58ac345e4a8181b86a8da11256a5b077abd65c88e5727395a72ad2aa54956faaea69d207e46818),(12,0x308bf18a1bc53d05314822293f684e97e314829293147a4276b0b52fc378f318a30000689ce4dda030b85e2700c8e1791c01fc2e010e5700a4899c0214ab13860cd5112224560ac18d7e4a4b7ad014e360001a92b0560892964d4dbb17ae5a)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c0 : Before 654 wire 12 :=
  extendBefore 654 wire 0 96 0xf000000000010c2808c00000 12 p0 (startBefore 654 wire) (by decide +kernel)
private def p1 : List (ℕ×ℕ) := [(12,0x1db04cae0de36a3786f16a2d437a1c34a6fd28f1a63684351816a86eedecebac344da0de49e93e0ed5d3d158d19aa270378a794f4f2da28a8a7b42fcd51aa29e5e89298c6cfcdcb680071282b4d514f414944c6c921c758699aa1bc94d2998d8a4386b090010304b4bf18a3cc7998a27260ac09bd458),(12,0x524d50de414378a418daf3f1ef6875c0b1384e081a370020795c27440f338440840e0fe3686d0a794e1fce83bb54d4da0a03a4704a1b424a494a7a2083bac453d2d0eb8222708d205c0e0e53686d0b516a1c0e83b9f978da),(12,0x182185d63272536e7e0b381ee055c17702ce0110700fae1c9c29114701a4c5c0280a5709cd014ce005a0701a5609c),(12,0x4e1546e034570b84a08ae2706897e2fc3786f1a71a200028aaabeef08f2fc5f8bf17e2f400000af56a504313ac66e02879b802191c0114ae1087b3802381c8c594509c),(12,0xf1700531380338dc01ac8e1a1a2b90a1259ece0487ab90a1319ece0387a380e14cae1084b3802a81c),(6,0x3b81c030ee170143b89c070ee370243b91c2592cb15c)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c1 : Before 654 wire 13 :=
  extendBefore 654 wire 12 66 0x20000000000000000 1 p1 c0 (by decide +kernel)
set_option maxRecDepth 30000 in
theorem impossible : ¬(∃ w : Word 654 7, ∀ i, ((0:ℕ):ℝ)/512 ≤ w.radius i) :=
  sole_root 654 0 7 #[0,1,2,3,4,5,6] false (c1 12 (by decide)) (by decide +kernel)
end SphereGeometry.Trim.Uniform8

namespace SphereGeometry.Trim.Uniform9
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def pal : Rows := #[
#[0xb2975,0xb2a03,0x348a4,0x5d4a4,0xb28a4,0x81175,0x5d504,0xb2a5e,0x410d2,0x410a4,0xb2a5b,0x41000,0xb28d2,0x34800,0xb29c6,0xb2807,0xb2800,0x3ac00,0x97a03,0xb29b6,0x8be03,0x775b6,0xb29e1,0x3acd2,0x4e800,0x414a4,0x4e904,0xb29c0,0x5d400,0xb2904,0xb2a8e,0xb2a91],
#[0xb280a,0x41017,0x6e000,0x811b6,0xb2a56,0xb2a43,0x5d53a,0xb29f6,0xb293a,0xb2937,0x2eca4,0x811db,0x6e175,0xb29db,0x47800,0xb28c9,0xb2a29,0x348bb,0x41417,0x2ec00,0x97a2f,0xb2806,0x5d416,0xb290b,0x348a2,0xb28eb,0xb2a5d,0xb29ee,0x5bca4,0x5dc10,0xb291e,0x6e194],
#[0xb2a2f,0xb298e,0x34880,0xb2994,0xb2a4d,0xb2973,0x34c00,0x4ed04,0x5d539,0xb2a8f,0x5d424,0x49c00,0x97800,0x414d2,0x97994,0xb2876,0xb29ac,0xb28df,0xb299e,0x81000,0x97a29,0x8e1c6,0x41400,0x4e91e,0x5bceb,0x8100a,0x5d502,0x3481c,0x81134,0x4101c,0x5d418,0x8e16c],
#[0xb296c,0x81173,0x811aa,0x34865,0x65400,0xb29fb,0x3489c,0xb29cc,0x2f000,0x8a0a4,0x31400,0x775af,0xa464d,0x97a1a,0xb2a0a,0x5d505,0xb2965,0xb2a37,0xb2a38,0x5d527,0x35400,0x5bd04,0x97809,0x4b000,0xb28ea,0x2ec80,0x410eb,0xb286a,0xa4a5e,0x71c0a,0x5d470,0x34816],
#[0x5dcf5,0x41015,0x7680c,0x5d503,0x5f0c0,0x89409,0x4a400,0x34c95,0x41cb0,0xb2a54,0xb2957,0xb2a7b,0xb29df,0x39800,0x8a097,0x6e174,0x738d2,0xb28ff,0x8115d,0xa80d2,0xb28ce,0x8116e,0x38c00,0xb29ff,0x34c65,0x97942,0x811af,0x8bdc6,0xb295a,0x358af,0x34892,0x35057],
#[0x97884,0x979fb,0xb29d3,0x979ac,0x2ec8e,0x354b4,0x97948,0x811b4,0x979f6,0x2c000,0x3b000,0x30400,0x354b9,0xa49db,0xb29c4,0x354b1,0x410bc,0x8111e,0xb2955,0x81575,0x9ad04,0xa2104,0x3487f,0xb28b3,0xb28b7,0x811cd,0x3489e,0x35047,0x8c494,0x32000,0x2f0a4,0xb29d7],
#[0x348a0,0xa0407,0x5d410,0x49015,0x34c18,0x9f168,0x3fc00,0x3b0d2,0x37c00,0x38000,0x4e91d,0x47904,0x9f000,0xb28e9,0x5d904,0xb2809,0xb2837,0x65575,0xb2a6b,0x378d2,0x3acde,0xb29b9,0xb28ee,0xb28bc,0x8bdff,0xb29bc,0x2ec9e,0xa4a5b,0x39400,0x97e03,0x5d409,0xb2816],
#[0x4149e,0x5bc8e,0x420a4,0x41c00,0xb296e,0x6500f,0x48000,0x41012,0x5f0f4,0x5f0b6,0x98c05,0x69c00,0x48c00,0x41070,0x44000,0x46800,0x5c811,0x5d408,0x34c0b,0x40018,0x464ba,0x4180c,0x7140d,0x6c00e,0x5dd04,0x5e8be,0x4142b,0x44008,0x41c15,0x55412,0x59000,0x8d400],
#[0x418cd,0x3c000,0x4b800,0x62400,0x4106d,0x410cf,0x410d3,0x34815,0x34811,0x40400,0x418de,0x41814,0x4280e,0x36c9d,0x8e009,0x414c3,0x36ca2,0x979df,0xb29aa,0x9f009,0x348a1,0x55c00,0x4e903,0xa4800,0x37400,0x35c00,0x4e92b,0x5bcdf,0x979ea,0xb29ba,0x34c0c,0x5bcd2],
#[0x3480c,0x350a1,0x5613a,0x34c1c,0x3b0d0,0x414d9,0x42400,0x3b4d8,0x4ed1e,0x3c400,0x38800,0x4b11d,0x4e92c,0xb292c,0xb2a73,0xb28dd,0xb28dc,0x9751e,0x3b800,0xa6504,0xb20eb,0xa6904,0x41410,0x3b4c8,0x3b0cc,0x414eb,0x414e7,0x34814,0x3d819,0x4280f,0x45407,0x5d56e],
#[0x428be,0x81152,0xb289f,0x8112b,0x2ec9c,0x35800,0x2ec58,0x2eca2,0x2ec5b,0x34cbb,0x2ec6a,0xa4483,0x6e195,0x2eca0,0x34cb5,0x304b0,0x2ec7a,0xa454e,0x811d6,0x2f400,0x2ec98,0x3486a,0x450ae,0x428b6,0x56400,0x56000,0x31800,0x8c575,0xa8504,0xa7905,0x3488c,0x81154],
#[0x994d2,0xb2979,0x348ab,0x32400,0xb28b8,0x2ec48,0x5bcbb,0x914b0,0x70995,0xa465e,0xb28b0,0x77596,0xb29d4,0x2ecb0,0xb2a79,0xb2a92,0x46c00,0x420c1,0x3f000,0x77400,0xb28b1,0x2fc00,0x410cb,0x834a4,0x8bdf2,0xb2a1f,0xb2a26,0x39000,0x34cc5,0x348c5,0x36000,0xb28c1],
#[0xb28b9,0x36886,0x9a201,0x34886,0x36485,0x9b203,0x97a04,0xa49f2,0x35c84,0x35884,0x52400,0x9c104,0xb2934]
]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def bounds : Rows := #[
#[0x30da3d98fb5,0x10441104c369fa67,0x82209800312a68,0x8000003186d8,0x8400003186d8,0x42100018c68,0x42108418c68,0x16b58974,0x652d4b30cc395,0x58b70e4ff4,0x7380031016,0x41104c0300c68,0x390003910d036,0x6000041d056,0x2833255096,0x1800300c68,0x209800300c68,0x310b7,0x39019bd8,0x40000300c68,0x82601841104c68,0xa9590d6,0x2e50ac410f6,0x842549116,0x8000c68,0xdfa100000c68,0x42108000c68,0x42108420c68,0x216799e40c437,0x425ef99e2ec437,0x78bdf17be2ecbb7,0xbf60865131c17],
#[0x117455d40ed136,0x4f145d41f44f6,0x8314442144836,0x11960882623248,0x3126c990d4975,0xc4231751b4,0x104c6098c1318268,0x520c36,0x344114854,0xa1092147d1d6,0x48c59240c55,0x2709c4249d256,0x138044140c57,0xc2a524ad296,0x1092fd692d6,0x12149528,0x12049528,0x4d533269315,0x13911c6fd11376,0x17c2b2693b5,0x1588693d5,0x14d429cb446,0x5a12e09d6,0x165412593f5,0x3247108cc74,0x28a22902f50cc76,0x1d41cd476,0x1145508d494,0x4f8fe408d4b5,0xb4590b482819648,0x53d4d258cd5,0x6784eea61516],
#[0x1688e0210f0094cd8,0x67555533,0x5f0ac5508d575,0x2f856408d595,0x5745714c670bd5b6,0x16c5b0fc3d0bcd16,0x5b16dd40bd5f6,0x4f09dd41cc4f6,0x13c4733c827c2848,0xa111c6f840a16,0x8421609d6,0x1d461750895,0x842141616,0xc0cd636,0x16959d656,0x1083b1dc776,0xfa01dc77608337,0x16b28ca37,0x6018068,0x42106018068,0x5a12a047294a56,0x429c53214e46,0x10a0a09c790856d8,0x8b9282734d528,0x8b54840928d38,0x40a4370ac855,0x2495240a43709c857,0x2484a40a43709c857,0x1a19cd53,0x20d225e8d55,0x124612044b35d6f6,0x49184834897a35c218],
#[0x124612044b5cd716,0x3a840a43711d757,0x402d09479115776,0x40250b479114716,0xbc75225c3114556,0x1d41cdd4165797,0x887c04a1688e87,0x2f1d4d95f57b5,0xea05ee224555fc558,0x48045c9528,0x946984ea909c58,0x1084a909c77,0x1c900660548528,0xd225902b3758136c218,0x1b66e905712c8d1a4218,0x22e4a148528,0x2a42048528,0x8420949a6,0x10882110448,0x1ce0bdce405288,0x42108421088]
]
private def wire : Wire := ⟨9,7,7,pal,bounds⟩
private def p0 : List (ℕ×ℕ) := [(12,0x4cb0000300444889620007109cf381d80032b1838817e068e02a37c0d240000c0180320000e21ade70421946d1ede41a4f49e9c436d229c330e5cf58001802c4588001c43f3ce0001c886e6bc127f0048e04afc012b8133f004ce000300600001ad35a69f9ce0da3d9fae5bc5f4d69ad35a5f4c368f663ed6),(12,0x1a049200094b012ba049a02534093c0000b11622c4588001ad1980000001ecceac412cf802680269f004f01501d040190c01622c4000d69ace70001ec9574de0a816181bd80b8a01fc600b11622266b39c000df745a),(12,0x30044cd69c43fbce1bec2886efb4427f0e46e111a1d95c00f4ac000330640889c4408729c626086eeb403cc01902227110695621304376da000600811c43887dce12ac330e443765a388710bc13d3883296a598661cac0fc331b0000c0111388834cff38c10e4ebb47d106a0d3e96b58974822048e0),(12,0x75e269a027ebc3b3c0d7c88ae0803c198320640889c0394e31098f4b40de278dc06f1448e00033030d068c3222714e538e101ad8f3bc9f11c1c4313a1943979524728e4e69c2b16e1c9fe9000300409069c435c70957210de3785a0686e270682291c),(12,0x600889ad222444d0f38f8b06b63def03bc6d2405488de680001803204448891137dc109835b1877800180204710889113327095619b06b63daf20c27a5e0d699391665ab0af5ac031960292fc391403433bc39240000c0111222640889bee703b1098c3bc525f8722801de06920),(12,0x3cf866560ad9332c400106a0439c00b59f76825af004d004d5e009e001f41035f12408601fe600b11622226b79c001880b44673435138224c0162222710e0f38063eaf9b40912c3000d6380883a960),(12,0x324a7e368a08cd130611c120588b113d3886b00050664aa12d024930b804d8dc368000b1113226444da072001be35b1fb78684b99c31c444b11622206398000107415a16f0348e1a6bd2c1a57008f1306fc00162222711058720030437e5a),(12,0x460acf04669720201a24b70c0000b11622c458888968000000310b780b3138000b11622c4444e2106000006066ffbc000b11622c4001069ce00000b59fd78272f004f0074a10404649421803bbc9907042ef9321a0)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c0 : Before 714 wire 20 :=
  extendBefore 714 wire 0 96 0xd18212220000008013740011 20 p0 (startBefore 714 wire) (by decide +kernel)
private def p1 : List (ℕ×ℕ) := [(12,0x220819f82a0c15a5f3c2c3290001218001c240167f832b0000300444e20002c44449cf38c194006307112f9e0ca413fe659fe2a32b00240348001758009c85a0),(12,0x1b9903205889ea0b1084a9222d000320640b11620008744212b1680de2a04e0805b96227a4f4b1000419852158b402f17f22118602544f49e9621868e0b942b1043da000588b11622c40013ce158563474bc000b116227a834f9800a9590d68001622c4588b093d27a00000618f253bd189d3c5c05e00973c0168026cf005e0),(12,0x22118300082480001622c4444889620006e40000760041303c41107c50006e3808bcf084b0118312b8000b1190320640001ef00842115b02bc3cf084b000566808cbe7842780481681c),(12,0x34a0001470009e4800532c00a21a08c78941de023740368231e4904bc000d9600074d01180578234423020),(12,0x547303036c8891122279d060427584247da1568f491122279d0786a1086a56c26b00da250d91112827111cb3c2688708ac6fc889113ce8e583591f683d6075f03d180a8c606094d1844c0bc2664cc62a0d41be39fd06da0b6814d04c9438c4cc61a0d47073fa166256),(12,0x684581c25a57888990222710bf0ec42643ed0d6be1c0b83dcaf1c43ce8061d60ca18aeab0f52bc444c81413985f8762109b0db4091ac6e11b23595c23778e2170c891ec6e1a2222504a08c3412cf09be8432d150772306f0a09113ce8304df11f685d6),(12,0x3bb2ae519a033a54ca999c22244517455d40ed1368f29e643886a2bd0ba74a435af2742e09c2b8504ce12b402c58a2ea15f14b4280ae1cd43887227244b7174715837e498e077675c952c061ca0941338444a5c4a28ba81dc46d1c62ce34d00a00244ed2062c4ac730a099029652c6709a1684a7593310b480100a0140018e8312352),(12,0x3ec7cd0520e0c4231751b48ec1e723e52cec0624d9321a92eb016a281ddc22ccd016d282504c8141282418a2210a241b4157244d00136180a44c8e00eb92a5800a509e077614e280c69412826709592b13c517507d13da)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c1 : Before 714 wire 38 :=
  extendBefore 714 wire 20 96 0xe81400870000b01000854000 18 p1 c0 (by decide +kernel)
private def p2 : List (ℕ×ℕ) := [(12,0x84008360578962c10d7896ac044031304248064600091b07e4958dd1ba4a8fc95e10c6e10b2ac9b4355e028583fc4acd21363fc5787e1ec6b19ac7ecfca0640e18b2277c6291ea3e63d8a21ea0c58f8bcaf63563fe444788f12207fc35084b10862d3a5a),(12,0x75c1d2c011084f01f7027240734a08f11e24450009be2c4210d64769dd886140eeceba08d01e128230d05212914210bc5d64d602150c2704e15c28267088a1b62c517519790da32659c8f9e7402489da4d86320ac64ca08c323e52d0009be8fc990d63d68c514128230cf394b8ec4df408f8e5a),(12,0x2225828340959f341482421944231764f58fba0a4147dc5d08c5d935200f40a11127679cf39e7664352b43192d620a4ecf39e73e6cc86a5686324ac023a4001a8a097bb848a666803ee0b9a01ed8321803ee0d8e0),(12,0xebb88e6802ee018e02175c032c044154100d92564acd212b2563607d1f43f0f6639865f7a17dc0b0903bb3ee278a03324ac959a426e4de5d1f43f0f65b205a1aaf12cac1f826e690952049643f0f65795563f6819031fb3bd913be534822218d4),(12,0x152504a08c3414827c26f82f1766f68d696723e79cf39227693618cdab13abe248c0357104f000d20809f5f19c900ee222444788f1222440771e3359e3349e333b36cdc47dc1849000c6160f91111e23c4951f20d4212c4216566568f99111e23c488a0a23c212c42165c23686ae248a0),(12,0x3b040120ec90010e2825eee122c29a001ccd012f6e0c8e00eb8ea581db83e8201d6504a099c22279c51145d40d67569eb83c920168504a08f13ce7cfc26fa730c67169ddbd7430a0),(12,0x3ee146480a09112be57c889e0633f3fb3e1acfad1f7a4369a0350504889112227944df1d61086b3db404d85838e4448891128071d9e677c48cf2d1bc22244488911402c1ad83586b3bb41ae876d004abe088c052bb8227001bae08ac0050fde0),(12,0x584b11622c44f49e8000520c3682757005e002cc10028b3140122cc901a34d6b1340050f4a002649006ba1cb401f727c101d0a714070c88911222504a08896799df09bea05e)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c2 : Before 714 wire 40 :=
  extendBefore 714 wire 38 96 0xc00000000000000000000000 2 p2 c1 (by decide +kernel)
private def p3 : List (ℕ×ℕ) := [(12,0x680e280ef80892026e58861a0d2c44d95884287a15a026fc090c035af02cae1562f65ecc80c32c41384e2124e92b45dcb118d47258923164903156258588c80c333261d4212428fa3ad06085a1b80455b802570a817b2f60013f13d1bc471bf44a0da4fc9f8c6978d10452152),(12,0xac31034d3f27c4d5332693158776279c03d70ad600074d012fae15bc11f5e068081dd8d0d0504a0852f0dc000640c78004fc990424bf5a4b5a25f5c2b781af80b8201725889ea0d27a57f0a9492b4a5a),(12,0x33e6c92c2583247108cc748a197b1a68e51b8b2a092c9fac5bcb116232047c8f8001684b8275a2a07a260929621868e53f2b10d27ab02af802460037230000c31860009f93b8a62b8a7ad516d0d2a198180565ecb327e4ee2f8564d276b1602f60013f2a80ac5fd6a8958c017b2f60013f10d4e4471bf444dda),(12,0x12af88e4606951640c0582de6352c25527c7f2046a5ac0d1544a1452de1f12c2791fc9f18c23a3563046353ca791145508d4948776218e00eb88a581ddb5f12c501782c4588ce0f1270003a839a8ed013b88e460c716f31a9608fa8a3f902f50d6),(12,0x3165bc3e2394a43f93e31da9b586b635860256dc6b1c0eeceb8da580ce96f2de690788f1710e1f87a39b4ad1622f420529252a6697156d4aac66cb798d4a4460751fc553d4d9586951940c07c2c46c91ca38685a31c6d49ac0d1844a1982c41f11ca5268da118ed48ac6acd92524a464d1f63cd2),(12,0x3bb3ae4596031a5ecbd99c18647ccf09dd4c2a2d13331234d1ca3953d4d258cd580530c05214c70075c452c04bab88a7807ae2f8a01eb8d2681db83c8200bc5bcb799c1e28e08721dd43d69d68eb83a920),(12,0x30c618d20db4ec2d8b61f87ad4d4ed00030c618d20c351c2d8b61f87ad39a2d1043142053ca79a96a3154233cd630c618c30004f23d95d15c5319c2f56da1a1360603997b2cc9612a8be15902356562a34971304e4bd87c4b09e42b17c6308ea1581f24c0a0372f65993ca7017c2b15423a7d66049dd448ceaaaa6712f76218e0),(12,0x5223c70075c8b2c0eec296e280c697b2f6670788f113c277507313da0493e570685881c082618c319c1869545b16dd40bd5f68ef0ad1b84b8c307c4b09e45714c6308ea95894d2844e0d3bca3238052858)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c3 : Before 714 wire 73 :=
  extendBefore 714 wire 40 96 0x92114b700000246f85e090f1 33 p3 c2 (by decide +kernel)
private def p4 : List (ℕ×ℕ) := [(12,0xc8588b10c341a8270ac42d57b44a68d24c01a2c458861a3944f85621aab5a1eb8d6500d00324004024ae1782f65ec61a0d1865088e37c2050b404f70144e17c2c458861a0d1e2d58b27bc0f56ada2c458861a224b02c9ef008eab5807b6802460460),(12,0x66ccc19833866875185d4225676e36340825042c686e00032063c002794d21b852138ce11d6ad00032064069a393aa2104a4b566d16f320640c80c323e210858275a017498000640c80c347279442143558b44beb856f005011040090542e099c068dc),(12,0x14104100d9490842e081320640c80c341a210850585a1eb846281eb81d920000640c80c341a84442142cc6b43bb0943012f76128e01eb84e58097d709cf03bb23c281d58169a0),(12,0x14fd62a9607d60b2680b11623204448898b00841d8ee3bb4fae5f5c1d780c71622c44448898d32eb70ec3b13ccb68a91622c4444bc1620000b4aceb2b44acb11622227109e80006066b1b40308c05217ce01eb856b0003e68097d70ade0),(12,0xdd2c4588b1111220374000016b28ca3783f5e90db29200194500106d2403d4b116222644c8891100015db5b5cb5af05f762a86027eec551c0467f6c532c138258ab6533380289201ed8a61807d62a8e0),(12,0x259f14458133eb8a28c010a150a4428d44fc4f4c3186274415c5315c71593f13d2f65eca810471bc2baf562e66406993d2f65cc2d09502394a52b4120a5600135a02106af000e6080883a8a0),(12,0x4a2f6fa327bc053f589ed005ede27bc004b8201a136580409901865889e93d2a2215825ca2bf6bde132ebe298c11a319fd5d54dc94ff16c2801fe4796017eb1feae0c08e4b1162000634bbc1581e4455b5a),(12,0x36f1ee5d8200a2660cb9982f25c0491848112cd75bda13cb70a8a34699980f8a3483489631d8eb294550b1b4339aa7004a92b8047f2bc2e17d33034c8698f2fa2495286c5b36cda02ac0a27e21a640bd96b20521b85762acaa0869902f650481486e159e6b1643204348698f2c81b85286c427b0da)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c4 : Before 714 wire 96 :=
  extendBefore 714 wire 73 96 0xee8c02832808260200840020 23 p4 c3 (by decide +kernel)
private def p5 : List (ℕ×ℕ) := [(12,0x4fb7952f00241c2400fe598b8447f0340e06f338640c81862a0ea0521b8af64b4aa08699030c4d881486e2bb6ab13ede54bc0092dd202304b56800bf181b78f72ec200d2660cb99830453c491848112d735c5a),(12,0x2527c51180277b2a4e000649000366809f6f2a5e0007c3036f0040411ef7192e02b9281b797a0411ef7192f7b72504a9f6f1754bc00059a0),(12,0x1fe1992025e7c333404bcf862780481e960000670788f1338588c2ba839ba82caf2f0293e388c0dbc7f86e0801b99c338670b7987751d4b46cf68167c772613c8c33361f0ca11a0bc75226cd116cb691c91f320000c698c804a168f2228e2d2371866406998d22f00b4251e4455dda),(12,0x47cb89e781b7c24b90610037348690d21702dc1f87a1f87b6bdaad460c6289e5600532289e48419f2f6599a9b4c930ac5559480f633e5ecb0b4e7c92615b6ab16d3383d87b19f2dae6df07c92641b49986199b102af02f1d4d95f57b58a411b55c1419d17fa96701fe188e0),(12,0x15f58de6808f9e2799c23093c830701b9a4348688002e00fc3db7edd19edb68c219c1ec30cd2184736f80fc3db65a01448c18533e30c7b19f30ae24f07c926bfb4dbcbd0208f7b2f42801ee278e00778ae48073e2c9a0),(12,0x2f2c002486009deca9380122692029fac7f6809f6f2a5e0a7eb23c5800690c0dbc0101047bd8020a007b89e3807d636920),(12,0xddc28c100942c4588b113d415856152b8da0fb93e2827567eed654ce025096ead183f84f4c793d3f819a9419dc2b12ef6279c0057a40058b4017b789ef047b78ae040dec570a0),(12,0x10ede3dee4040a809e986000a7882b8a646dd6b36f1ae5b8201de660bd97b32a3bc6912c27374dbba5a538598b1a9c25cec0aae903dc9d240542a4d0048a2db38142f01c9410aae138000c81902c44f5210842512e568277716de0)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c5 : Before 714 wire 111 :=
  extendBefore 714 wire 96 96 0xa4882000200000c08b000201 15 p5 c4 (by decide +kernel)
private def p6 : List (ℕ×ℕ) := [(12,0x3eb2a5a00014f01492618c00f7024900f700b1409849e9860f898482b8a631b72b4ff5ca4be0dcac118670544f8598bd80054840ac5f3448d58a492dc600bddc657803776d20),(12,0x3f5cc56800fd731de08f6f94ff7573080025140127bd6b4ac015a2c04e6b8a290003218024f718ce01f5952d005eee226578024f718ce0),(12,0x13fd61704580887cf33d5c8c5a2e25588cf721c2827fae33def6156000bc30049ee379c007eb98ad001fae63bc1492172c0801cde389b919fc325e7245c),(12,0x14164501689261b82c8c800031a58861a0d10aef164f785daf0bf58ae2c001e9202924cd18024f71f4e01f5952d005ede3fbc05ede4781000824823ddc8d0a0),(12,0x224b74802c62d55c32c660698d332e658492a5034deb79b4092dd202304b5681b78f72ec20102660cb9983184b4491848112ef16bda000640c81901a69f842104a4d352a531b65e029fac4f680946abc0014820),(12,0x7b90a0a09feb94976b5cac00ff6f0900147f0301420c4c27421a6403e27420521b8c77eac265972e5584fc4dcc81902597d8521b85231ac473cb91513110d3202853090290def9bdd623ddc693c0038860),(12,0x11eee349e09f6b25c181b784f8200e6670ce19c3204a9d475029c05a8f7b8c976b5c9412a3dde64d278007b34047bb8d278008b0c00479206de3dcbb0804a19c330660cc10975061124a9bfda),(12,0x36f2840411ef650b44a002b4300ddc691c0059920951eef62693c003d9a023ddc693c04ed64bc79201bb8d238009b24004e9a0)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c6 : Before 714 wire 116 :=
  extendBefore 714 wire 111 96 0xa0000000001c000000000000 5 p6 c5 (by decide +kernel)
private def p7 : List (ℕ×ℕ) := [(12,0x1bb81e7825dec8f0a01ee24b74813e0d333030d2b906912c2f23560aa650ca1901868c425c15bb0b6181b4072ac037738ce005fac95480a7eb255a023ddce37829fac8f1609f6b25f9c60),(12,0x4284a67002703016504e260cf19032067cd20922707e1eac630c819033830c7b084ea630f682619432067061a32c370b752184b400b9a01bb8327825dec8f0a0276b1ef2e2409848699018690081486ec7b72b055320640c80c34721285add85b0c1da),(12,0xdec95180977b254e005fac95480ad3f592ad00feb0b2e338104c819c33830d1a84b4752189b437b2546025dec95380023240150bcd00ddc7c3c0104c819d33830d1a04ad2ba90c45a),(12,0x6093a6e15824eab95825a33e9ece01a63001b27001be9001c2d012aa6bbc00258208f7795329228000d14001d960),(12,0xbdec9d1809f7b274e02a5089015a7eb13da02412c5654db3802c9600184303eb0a318e00313a4c1622c44448899031600076210eed0002c44448896227a77800c5f0a962af09977b13ce0),(12,0x28373800a74800812c00419a07d678257809e9622c4588b093d0000022f196a542a50b7802c1bb404207de001e4101595461400368a0),(12,0x930d042850e0b7802c1bb410a14989de00906eb00488f3404f770a1462f0038374801c479600244d013edc28519bc10a13e815e0),(11,0x588200316218014588a007162380245892024ff2d0a16000dc60023c50013238009f240051960)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c7 : Before 714 wire 117 :=
  extendBefore 714 wire 116 95 0x400000000000000000000000 1 p7 c6 (by decide +kernel)
set_option maxRecDepth 30000 in
theorem impossible : ¬(∃ w : Word 714 8, ∀ i, ((164:ℕ):ℝ)/512 ≤ w.radius i) :=
  sole_root 714 164 8 #[0,1,2,3,4,5,6,7] false (c7 116 (by decide)) (by decide +kernel)
end SphereGeometry.Trim.Uniform9

namespace SphereGeometry.Trim.Uniform10
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def pal : Rows := #[
#[0xc01d0,0xc0112,0x74512,0x44800,0x5a512,0x94dd0,0xc024f,0xc0253,0x74568,0xc0171,0xc0168,0x44880,0xc008d,0x74912,0xc0000,0x7450e,0x74400,0x20000,0x448c6,0x5a400,0x31800,0x448b5,0x4f000,0x4f112,0x5a53c,0xc00a8,0x66968,0xc02a3,0x448b6,0xc01d2,0x74599,0x74569],
#[0x44840,0xc01cb,0x45440,0x44c00,0xc0127,0xc013c,0x74511,0x31859,0xc0271,0x839d0,0x94e0b,0x49c00,0x5ad12,0x31880,0xc01cd,0xc0113,0xc0199,0x454c6,0x74567,0xc02a2,0x94dcb,0x5a50e,0xc01fd,0x20040,0xc0252,0xc0066,0xc0050,0x448e2,0x448eb,0xc0012,0xc010e,0xc023f],
#[0xc01b4,0xc020b,0xc01bb,0x28800,0x3ac00,0x66800,0xc0155,0x5a431,0xc0015,0x4f038,0x3e800,0x454b5,0x94c19,0x49d12,0x55400,0xc02b4,0x44845,0x94cc6,0xc01b1,0x44c40,0xc01a8,0x4f512,0x9c5fd,0x448ab,0x44c80,0x94dcd,0xfc00,0xc02b0,0xc016e,0xc00e2,0x66969,0x94dd1],
#[0x864b5,0x7dd12,0x5b4c6,0x74424,0x74968,0x55480,0xc01c7,0xc0232,0x6d599,0x2d000,0x82112,0x5a912,0xc0067,0xc0083,0x7459a,0x318a2,0x554c6,0x32480,0xc0180,0x94c00,0xc029f,0x318b4,0x38800,0x44876,0xa3880,0xc0201,0x44ceb,0x74911,0xc0111,0x83800,0xc01d1,0x3acc6],
#[0x454b6,0x44cdd,0x25c00,0x10800,0xc01c5,0x448dd,0xc01d8,0x28880,0xa8e4f,0x454e2,0x16400,0xc0131,0x94d78,0x4f127,0x37400,0x10000,0x4483f,0x37800,0xc01f0,0x9e8b5,0xc0193,0xa8e51,0xc016b,0x745b4,0xc0080,0x44cab,0x7490e,0x7454e,0x44cc6,0xc0213,0xc00b8,0x18040],
#[0xc0216,0x5a511,0xc010c,0x448fa,0x20800,0x31856,0x448b4,0xad271,0x3e8e2,0x74564,0xc00c6,0xc01d5,0x18000,0x5a437,0xc013e,0xc0204,0xc02cf,0x46c00,0x32400,0x20400,0xc02d9,0x744d3,0xc00b6,0x9f112,0xc01c8,0x36000,0xc0164,0xc0182,0xc0157,0x20060,0xc0130,0x44cb5],
#[0x44ce2,0xc01bd,0xc0169,0xc0186,0x448bd,0xc0167,0xc0251,0x2e460,0xc022e,0xc0208,0xc0296,0x810c6,0x83880,0xc00fc,0x7bdd0,0x94c18,0xa8e53,0x9e651,0x3acd8,0x74565,0x12000,0xc012d,0xc0178,0x11000,0xc0195,0xc010a,0x4483e,0xc024b,0x94dc5,0x44cfa,0xc008e,0x75968],
#[0xc0175,0xc01c4,0x31876,0x45000,0x5a552,0xc0152,0xc02a4,0xc022a,0xc0226,0xc021e,0x74598,0x74967,0x954c6,0xc01ca,0x838b5,0x94dc2,0x3bc00,0x94d70,0x4483c,0x11c00,0x16000,0xc014d,0x99d68,0xc0170,0x99d12,0xaa93c,0xa3080,0x448fb,0x448f7,0x94c6c,0x29c80,0xc0279],
#[0x4a112,0x9ecb6,0x5a800,0x554b5,0x34400,0x31c70,0x3ec00,0x44cb4,0x2a400,0x74543,0x928b5,0x21800,0x9e0b5,0x30400,0x975d0,0x94ce4,0x4a400,0x54800,0x3b400,0xa4c60,0xc01b8,0xc0298,0xc021a,0x31c00,0xc00a6,0x29000,0xac8a2,0x6d400,0x648b4,0xa8e71,0xb42a2,0xc008c],
#[0x74505,0x10400,0xc0082,0x5b512,0x4484c,0x898e2,0x45400,0x5a93c,0xc0136,0xc013b,0xc0108,0x3dc00,0xc02d0,0x66967,0xc0119,0x94c1b,0x31868,0x44878,0x24400,0x44879,0x4e000,0x52c00,0x4bc00,0x44870,0x4f800,0x52400,0x63800,0x9c5fc,0x46400,0xc02b3,0x3f000,0x41000],
#[0x6d0b5,0x94cc4,0x798b5,0x88ce2,0x7e01f,0x94d0a,0x8a568,0x955d0,0xc020f,0x388b5,0x9f169,0xc0173,0x94db4,0x83968,0x3fc00,0xc01af,0x950c6,0x74559,0x74546,0x3b000,0x83c80,0x45480,0x4f912,0x31ca2,0x31c80,0xc0262,0xc0297,0x448b1,0x28c80,0xa91f0,0x7e112,0x94cc1],
#[0xc01a6,0xc0142,0xc0143,0x38000,0x7f912,0x5a510,0x3bc52,0x5a438,0xab999,0xc01c2,0x12400,0x6cc29,0xc0165,0x94db1,0xc0140,0xc0191,0xc00f5,0x94d8d,0xa1c80,0xc00fb,0x7510c,0xba112,0xc0197,0x951d0,0x44cf7,0x44904,0xc01f3,0x554eb,0xc0294,0xc00eb,0x60568,0x45c00],
#[0x13000,0x94dd2,0xbb06a,0x55512,0x5ac31,0x2ac00,0x2d800,0x448a8,0x5e000,0x5a434,0x5a831,0x2dc00,0x75109,0x46c53,0x31861,0x44cbd,0x57800,0x4481c,0x554c5,0x33800,0x32459,0x62000,0x2041b,0x2a800,0x32060,0x23400,0x44ca7,0x448a7,0xb66b0,0xc0290,0x37c00,0x39800],
#[0xb429f,0x7448b,0x23000,0xc011c,0x75800,0x955d1,0x94daf,0x860b5,0x44859,0x43c00,0x31830,0xc00ca,0xc0104,0xc0150,0x36800,0xc01cc,0xc0243,0x3ac47,0xa90c3,0xc027e,0x860c6,0xc011f,0xc023a,0xa7999,0x468d9,0x31882,0x74595,0xc008b,0xc00a9,0x74999,0x3247e,0x66d69],
#[0x88c7a,0x448b8,0xc01aa,0x318a1,0x3d000,0x44856,0x3c800,0x31865,0x7249e,0x3208e,0x4482e,0x44824,0xa924f,0x3b8c4,0x450e3,0x454e1,0x4a800,0xa8e1e,0x44cf2,0x11400,0x90000,0x74531,0x2002b,0x20028,0x99d69,0xc0246,0x784f8,0x7dd0f,0x7450f,0x9ecb5,0x94d71,0x18400],
#[0x94d93,0x4f0db,0x448df,0x9dc17,0xc0250,0xc0105,0xc0088,0x5a911,0x8e512,0xa487f,0x34080,0x8d0a5,0x318a0,0xc00fa,0xc018d,0xc009d,0xc0011,0x6d112,0x76d02,0x74d12,0xc0135,0x80155,0x22000,0x30800,0x448e1,0x22400,0x31000,0x378c4,0xad26b,0x7456a,0x26000,0xc01f7],
#[0xc0236,0x29c00,0xa8c00,0xc02a1,0x3f800,0x448fe,0x66835,0x94e08,0x6d59a,0x3f8eb,0x2d0a2,0x318bd,0x36400,0x324a2,0xc02b8,0xb4294,0xc02cc,0xc0278,0x44cfe,0xc0115,0xc0128,0x4f527,0xc0139,0xc0121,0xc0151,0xc015e,0x4d000,0xc0114,0x26400,0x4585a,0x800ca,0x24810],
#[0x38c00,0x47459,0x58000,0x32053,0x4488d,0x44cb3,0x44c5a,0x44c91,0x44873,0x5c000,0x4d0d6,0x3201b,0x45027,0x6ec00,0x61400,0x5547f,0x47c00,0x39400,0x68400,0x44895,0x3241e,0x44c2d,0x44cc5,0x46000,0x448a1,0x44ca1,0x44861,0x39000,0x32464,0x37000,0x48800,0x94d8f],
#[0x44cdb,0xa923b,0xb423f,0x40400,0xa8e4c,0xc02ae,0x74431,0x7dd11,0x65400,0x3245c,0x74d68,0x3206d,0x33019,0x45086,0x94da4,0x7488a,0x25400,0x388b3,0x7455e,0x9b0b5,0x21018,0x74945,0x79d11,0x7f968,0xc00bb,0xc0124,0x839cd,0x388b6,0x7452b,0x7e8e2,0x5a8a7,0x74549],
#[0x944b5,0x955cd,0xc016f,0xac969,0x21400,0x95586,0x35c00,0x7e800,0x938da,0x76d69,0xc0098,0x76d68,0x7ac8f,0x7acc6,0x44cc2,0x94d68,0x94d1f,0x318ac,0x46892,0x468bf,0x94dc8,0x454bd,0x3ac3d,0x44c35,0xac999,0x91d99,0x2e400,0x44c29,0xc00e0,0xa8e49,0xa8d6b,0x3fc39],
#[0x468d3,0x524dd,0x91599,0xc01b6,0x920b2,0x839bd,0x44cb8,0xc0249,0xa7969,0x3ac3e,0xbd1d0,0x454bf,0x50000,0xa9226,0x554a2,0x2d080,0x28863,0x554c4,0x28c43,0x31827,0x92c99,0x955cb,0xba8ae,0xb10a1,0x75169,0xc0091,0x90cc6,0xc01a4,0xbac93,0x7ec87,0xb009e,0xbd0ac],
#[0x31840,0x34064,0x34068,0x28826,0x32483,0x3246d,0x31839,0x3189d,0x77c96,0x28871,0x3acc5,0x2883f,0x9dc67,0x454c3,0x68cae,0x6f880,0x9e8a2,0x31860,0x2f400,0x31899,0x3188f,0x28c1a,0x32ca2,0x975e1,0x28865,0x3588c,0x31831,0xc017f,0x35800,0x44c1a,0x3b0c1,0x464e4],
#[0x454e4,0x44cea,0x44898,0x50112,0x448e6,0x3b8d8,0x3b800,0x448b0,0x9001a,0x20819,0x7d90e,0x74492,0x6e0b5,0x74532,0x8541d,0x5a829,0x11800,0x72825,0x994b5,0x1b800,0x20c3a,0x94d7c,0x2a000,0x22012,0x82512,0xc0132,0x31c67,0xa54ac,0x94d64,0xa11b3,0x5a4cb,0x6dc28],
#[0x5ac80,0x74418,0x598b5,0x82cfc,0x5aca9,0x7441e,0x59ce2,0x76d01,0x774fb,0x94d41,0xa5d12,0xa6112,0x4f111,0x554e2,0x94d82,0xc0141,0xc400,0x4f036,0x5a521,0x14800,0xc00e1,0x15400,0x448cc,0xc0086,0xc0109,0xc012e,0x4f10e,0x5a506,0x92512,0xc00b7,0x92912,0x20033],
#[0x3884f,0x20036,0x5b02a,0x7495d,0x7c512,0x6b02a,0x5a509,0x5acf8,0x89800,0x9bc17,0x5a90b,0x5a825,0x5b112,0xc0064,0x74553,0x978b6,0x81912,0xc0060,0x74504,0x83cb4,0xc015d,0x74910,0xb406f,0xaf873,0x2884f,0x3749f,0xc017d,0x7d912,0x94cbe,0xc009a,0xc00be,0x5a8fb],
#[0x9515e,0x92568,0x5a436,0xc0068,0x4fd12,0x12c00,0x94d6d,0x96968,0xa8dc0,0xc00f2,0x44c9f,0x48c00,0x96dd0,0xc0257,0x4fc00,0x31866,0x23800,0x94d84,0x94d86,0xa8e4b,0x448ee,0x9e400,0xc0263,0xa924e,0x21c00,0x33c00,0x955a6,0xc01c0,0x7456c,0x964c6,0x74969,0x9fcb4],
#[0x74965,0xc0222,0x448e7,0xa905d,0xc0268,0x38400,0x66802,0xc00e7,0xc00e4,0x8ad68,0xc00da,0xc00e5,0x60400,0x448ed,0x9c840,0xc00ea,0xc00e9,0x42000,0xc00ff,0x66980,0xc0106,0xc0244,0xa9271,0x5493c,0x31ca1,0xb6cb3,0x554b4,0xb44b4,0x708a2,0x28c00,0x74597,0x29800],
#[0x839ed,0x668cd,0x32c00,0x358a1,0x5a53e,0x31cb4,0x3b0c6,0xc029c,0xa8d52,0x839cf,0x41c00,0xc02ac,0xc01ed,0x4483b,0xa8e79,0x25000,0x5a900,0x13400,0xb886c,0xc0161,0x12800,0xc0120,0x448db,0xc008f,0xc012b,0x94cfd,0x4483d,0xc01db,0xc01e7,0xc004f,0xc004a,0xc009f],
#[0xc013a,0xc0129,0xc017a,0xc018f,0xc013d,0x80000,0x44c77,0x44c68,0x31864,0x44c64,0x45459,0x4486f,0x374a7,0xa8e4e,0x20c10,0x35000,0x88cb4,0x8a569,0x25c1b,0x44892,0xc0019,0x4486c,0xc005d,0xc0018,0xc00c3,0x454e6,0x524c6,0x488c6,0x80c40,0x8c000,0xb4480,0x28843],
#[0x31863,0x3186d,0x8106d,0xbd000,0xba800,0xb0000,0x3247f,0x7ec43,0x744cd,0x77ca2,0xb0080,0x44c5c,0x31c26,0x31844,0xa79d0,0x324a1,0x32465,0x448b3,0x448f2,0x85400,0x31869,0x8d075,0x81080,0x46c75,0x44847,0x9e0b6,0x744a7,0x44868,0x44863,0x5ad0e,0x59cb5,0x74902],
#[0xab968,0xa5d68,0x74510,0x4484f,0x9dc00,0x5ad0c,0x20851,0x5a50b,0x928b6,0x88cb6,0xc00fd,0xc01b3,0x94da8,0x8d080,0x3184f,0x3744f,0xaa912,0x454b4,0x74438,0xaa838,0xc01a2,0x93800,0xb4d68,0xc0034,0x8b912,0xc0153,0x60800,0x8b800,0x801d0,0x56000,0x44c09,0x9c5be],
#[0x44ca5,0x4ac00,0x49800,0x40800,0x31877,0x31870,0x4508d,0x56800,0x44c0f,0x5e800,0x44c7c,0x450e0,0x96dd1,0x458a8,0x450df,0x450d9,0x450a5,0x44cdc,0xbc5d1,0x9c600,0x468a6,0x468dd,0x5d800,0x27000,0x9956a,0x2e000,0x4dc00,0x31c73,0x44c98,0x33c16,0x44cb0,0x460da],
#[0x62800,0x61c00,0x3187f,0x31c79,0x3186b,0x554c8,0x4488f,0x5b800,0x44853,0x63400,0x448c5,0x44cb7,0x74913,0x57000,0x448a0,0x450e7,0x448ca,0x26c00,0x67000,0x3186f,0x59800,0x44837,0x4e800,0x59000,0x44830,0x464d9,0x388a7,0x378ab,0x458be,0x448de,0x458d8,0x44cd2],
#[0x47800,0x46cd6,0x42c00,0x454dc,0x448bc,0x95123,0x44cde,0x450dd,0x3dcd5,0x460dd,0x44400,0x9c9fd,0x4c8d6,0x4490b,0x3cc00,0x4d800,0x3a800,0xc02bb,0xa9278,0xc02d1,0xa9126,0x36c00,0x380bf,0x3a400,0x3fcb9,0xb42a0,0x3dcc8,0xb66ae,0x46cd8,0x3dcdc,0x460ea,0x3e8dd],
#[0x414d8,0x3dcdd,0xb423b,0xc029d,0xc02c7,0x2b400,0x2d400,0x20c00,0x5a53d,0x44cdf,0x2ec00,0x3e400,0x2c000,0x3f400,0x35091,0x51c00,0x48890,0x45896,0x48400,0x830e2,0x388b4,0x75d5a,0x744df,0x7bcb5,0x9cc17,0x21019,0x20818,0xc024d,0xc0255,0x95580,0x75969,0x961d5],
#[0x554b6,0xb806c,0x990bf,0x7e8d6,0x468d7,0x9b0bc,0x448d6,0x44886,0x778b6,0x744c8,0x951c2,0xa499a,0xc0172,0x44c61,0x951c5,0xa619a,0x4485d,0x388b0,0x9ecb7,0x74cea,0xae4a0,0xa18b1,0x468b2,0x4ac12,0x7494e,0x7d512,0x318aa,0x44cf9,0x318b5,0x448f9,0x3189b,0x4506c],
#[0xc01fa,0x454d8,0x9520b,0x450c7,0x3d0c9,0x454d5,0x44c17,0x44cd5,0xa8c18,0x46c1c,0x83dd1,0x45103,0x94ded,0x45829,0x448fd,0x450ed,0x3ac2f,0x448ff,0x3ac42,0x40428,0x400e6,0x9e800,0x454fb,0xc00f6,0xa8e68,0x454e0,0x9ea51,0xc027a,0x44cd7,0x8293c,0xa8cc9,0x4502e],
#[0x44cec,0x74552,0x46026,0x3acac,0x554ff,0x3acd3,0x588d1,0x8bc0e,0x558d8,0x55860,0x6681c,0x3accd,0x94dad,0xc0148,0x94d43,0xbb4eb,0x839b8,0x5ec60,0x83971,0x95204,0x488ff,0xc01bf,0x360c0,0x558d7,0x83801,0x3607f,0x408b8,0x8bc00,0x408cd,0x94e2e,0xc0218,0x6ec60],
#[0x60536,0x7bd04,0x44c82,0x450ff,0x44ce7,0x9e649,0x9e52d,0xbd4ed,0x86d80,0x8c568,0x14000,0xa923f,0x9d040,0x60569,0xc0276,0xa9133,0x14040,0x80c50,0xc0299,0x83997,0x34013,0x3184c,0x324ab,0x47c17,0x32020,0x3341a,0x358b0,0x324b5,0xc0235,0x97646,0x44d09,0x4681f],
#[0xa9152,0x468e4,0x44cef,0x8c0a7,0x74998,0xa8cc4,0x2d0a1,0x318b2,0xb54b4,0x8e876,0x7448f,0x6bcc6,0x744c9,0xc00a7,0xb0490,0x9d8a3,0x8c0c6,0xa68c6,0x38c5c,0x3acc3,0x2887b,0xb6c6d,0x74513,0xb80b1,0xbd491,0x32493,0x32800,0x959cb,0x2887f,0x944c6,0xaaca2,0xa747c],
#[0x808c8,0xb04ba,0x84cba,0x28868,0x2c800,0x2d085,0x7459b,0x31873,0x29c7f,0x32481,0x2887d,0x84c7f,0x744b9,0x724c6,0x89c7b,0x744c3,0x73cc6,0x34073,0x744bf,0x730c6,0x7457d,0x9bcc6,0x454ab,0x46886,0x87cb1,0x448dc,0x68cb1,0x83850,0x66cc6,0x6d489,0x6ec80,0x318b3],
#[0x554d9,0x24480,0x708a3,0x78c91,0x3189e,0x554ec,0x30000,0xbd57a,0x318a4,0x744b7,0x3acb4,0x87cc2,0xac19a,0x44c86,0x29c6b,0x324a7,0x44c1f,0x600c0,0x2d076,0x66cb4,0x31c33,0x3182a,0x2883e,0x324a9,0x28831,0x34096,0x32420,0x4c800,0x32489,0x2d04c,0x3281c,0x3ace4],
#[0x324b4,0x28844,0x6aca9,0xa79ed,0x29026,0x2882e,0x32495,0x4481d,0x318bc,0x44c1b,0x31cbd,0x4c000,0x468b5,0x454c1,0x4549b,0x454be,0x48000,0x975cb,0x45104,0x45818,0x450f7,0xa9253,0xc02ad,0x454e8,0x44ce8,0xc02c5,0xc021c,0xaa251,0x454ea,0x3b0c5,0x450cf,0x3b828],
#[0x3d0b5,0x3d0c6,0xa91ed,0x448c1,0x50400,0x458b3,0x450eb,0x450f0,0xace53,0xc020e,0x448f1,0x49000,0x52800,0xa8df0,0x2d4a2,0x468ea,0x454e5,0x464ea,0xb4296,0x54000,0x3b4b6,0x3b4c7,0x3acb5,0x3bcc8,0x42400,0x3b0d8,0xc028d,0xa8e78,0x364c6,0x44000,0x44cf4,0x744b4],
#[0x8e0b5,0x20021,0x24c00,0x5a4c6,0x6682c,0x24800,0xad168,0xc023e,0xc0254,0x31c69,0x74423,0xae475,0x3c000,0x31c5c,0x31c7b,0x5a555,0x3a000,0xa8e36,0x74892,0x94d97,0x9e8b6,0xc0126,0x20025,0x448ea,0x66c2c,0x454eb,0xa05d0,0xb40b5,0x2003f,0xbe094,0x75569,0xc0092],
#[0x75568,0x5b8b5,0x7595a,0x77cfb,0x9ac17,0x5a90e,0x76502,0x7496a,0x74943,0x13800,0x4f10f,0xfc26,0x6e029,0x5a533,0x94d73,0x524e2,0x6953c,0x27c00,0x7456b,0x7c820,0x60435,0x5a476,0x2083e,0x4e03b,0x5d036,0x17c36,0x3245b,0x20853,0x94d91,0x1b000,0xc00f0,0xc0100],
#[0x5ad11,0x47c51,0xc006c,0x74520,0x8a0b5,0x39c00,0x955b8,0x94cb1,0x7a912,0x37459,0x23c00,0x94d37,0xa1d12,0x5d880,0xa4880,0xc0158,0xb7168,0x78c22,0x28830,0x3189a,0x37498,0xc029a,0x9edbb,0xc0177,0x29400,0x4f129,0x28000,0x2707f,0x8be0b,0xc01ad,0x29095,0xc012f],
#[0x57433,0x5ad08,0x3e850,0x94dca,0xc016a,0x5bcf1,0x1402d,0x67952,0x44cfb,0x1042f,0x66951,0xc0047,0x6713b,0x7f13c,0x17800,0x9506c,0x4f03c,0x38c4f,0xc0095,0x85112,0x94cdc,0x38cb6,0x4cc3f,0x1b43e,0x18c00,0x3e847,0x17c00,0x2144e,0x7f93c,0xc01e4,0x94d61,0x450fb],
#[0x51837,0x53c35,0x82c1e,0xa7c7b,0x5aceb,0x1e400,0x94da2,0x94d9d,0x95195,0xb8d3d,0x8400,0xb4d3c,0x8b01e,0x5a53b,0xbf93c,0x9381c,0x6d512,0x14400,0x8b999,0x5bd12,0x5a442,0x1c400,0xc0016,0x47c3f,0x1883f,0x1cc00,0x4a000,0x19c00,0x6382d,0xc0103,0xc011e,0xb4927],
#[0xb7d28]
]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def bounds : Rows := #[
#[0x9d09d09d09d09d5,0x739c1b309d09d09d09d8,0x39ce739c0474350479,0xc604730b4,0x61330210af02d5,0x1c2d0dc2bcc60af6,0x739c318c67,0x36836800a0af2057,0x2330d2,0x210882fe64397,0x2113c16261637,0x3c09a87a162643b6,0x7bd60292615,0x7bd602930f5,0x101cc8162670d6,0x4680040b12633117,0x1ce739c370c69,0xc611d0ed4,0x3057aa460ed6,0x1ce1b86e70c69,0x84420702102b2657,0x1084217f02102b2658,0x3675a000062098,0xc611f3,0x62a62614e643f5,0x17e94000064418,0x840000063178,0x2f8842373860239,0x1084402b10509d7,0x80402b0230b16,0x81f4805604766,0x200060232676],
#[0xbe2108c04767,0x1ef7bd64436,0x27bd64457,0x1f404f7ad67,0xfa0fa4f7ad67,0x230290953,0x6f0271b50894,0x18e0d60de64475,0x4d3190230294495,0x4d13504502704144b6,0x18e0d60de644d5,0x131013702544f6,0x263c04604264517,0x13d62697,0x26eb004604260ef7,0x100de626b6,0x43100254537,0x2302926d6,0x450270a74557,0x80013d631b7,0x2001002531d6,0x2000046042631d7,0x2000804131f6,0x2000402531f6,0x960477,0x40000c44960b18,0x842101192d68,0x1ad00062098,0x30c324003233218,0x114a00064577,0x214a000620b7,0x114a00064597],
#[0x94f011800626f8,0x500032545b8,0x13480023070d68,0xbe00000045f45d8,0x2f884202310ad69,0x5f108816204360b18,0xf7ac043670f6,0xba0ba40cb02105b3277,0x3290270414617,0x1009e64636,0x40e102113932b7,0x40e102105b2717,0x80e30210e14657,0x10000290294676,0x200013a40b10257,0x10840b12d68,0x108440b12630b17,0x5d0291657,0x4000a0254696,0x80410291636,0x4000a02546b6,0x5398a02546d6,0x731009e646f6,0x5f10846108c69,0x1ce7386108c69,0x410271211494,0x2709702102b32d5,0xa700056002102b1678,0x5f0000402b32f7,0x2f8840560fa402b1678,0x5f1100ac0005f2670239,0x840300022670239],
#[0x17c4230840be60239,0x3de06b04f4715,0x80e6406b0414736,0x4c01190136c67,0x20008c044754757,0x842023112d68,0x2f884046210ad69,0xe001627ad68,0x1f41f45627ad68,0x2065d0086c68,0x402058d0086d68,0x40fa4b50086d68,0x4f02714b4774,0x2001005b20b6,0x2106302704f3315,0x800080414796,0x200040257116,0x200047130256,0x4038a809626f7,0x10000202d68,0x100160101f6d69,0x108561101f6d69,0xbe0be40f12000626d9,0x421089e02b2738,0x2113de02b47b7,0x414d1076,0xd9d130402b3337,0x421000402b47d8,0x1084227ad68,0x80200967177,0x42000040cb2758,0x1ce739ce70c69],
#[0x4ee4ee15e08e63356,0x19a15a15e604747f2797,0x5686698c67196,0x15a0a236ea0af4816,0x1b41b42bcc61b93377,0xda0da66e21215ea0af1b70af9,0x6685699b98c66,0xa20a2611d10b1b711d7,0xa20a230261814836,0x53c9ec42cc61236,0x13e16e2a261514856,0x13e6722a2609527d6,0x13e16e37660954876,0x5105107710b48907733b1238,0xa20a20eee3621660831238,0xa229e0ee08e633d6,0x9527f20d33f4,0x9162d212a682609533f7,0x1ce1b86e1b869,0xc13c05660236,0x12346f5014e671d6,0x52940b90b30391057,0x86202fe60236,0x841e61056,0x422000ac060238,0x91fa000c60237,0x2168007107f0856,0x42d00003907f20f0854919,0x10842370c20239,0x42108c04667,0x10842b12d68,0x18e0d609e64935],
#[0x60d2546fc001836,0x18e0d614e64975,0xd618e27264995,0x18e0d614e649b5,0x960290296,0x1005b02549d6,0x524a02527d7,0x10082671f6,0x960291636,0x731004aa0836,0x39805e60f50f36,0x1cc04b07107f1256,0x211016018169,0x5d1c16,0x1080030098c169,0x210846118469,0x1ce7386118469,0x3de28134328149f6,0x20000402b2117,0x2b1532830394a15,0x3102070214a31496,0x30042056043802b0211678,0x400028516b28516b7,0x840002b16b02b16b1678,0xa0654a74a56,0x92a502871536,0x92a507211533457,0x2b02102b0211678,0x4000a0394a96,0x25686480004ab6,0x1008214e82895,0x282002080014e82899],
#[0x1381caa4606f6,0x4000e40003906f7,0x12c52bca2c5b5522152138,0x4b74b54b30ed2175,0x1428d04316d0b31c30ed2178,0x14a49524bb4b97,0x50614a3dcc2190657,0x51c8c02da005d0390652179,0x4000000a14bd7,0x4c14bf7,0x208002fe42899,0x21080e41f4407240239,0xf7d000402b21b7,0x34902102b0213470390e51678,0x4ee024f029113b6,0x700840ac086407201678,0x26381824f04c54c37,0xa2a424f007107f7,0xa39902934c96,0x12918534b21d1291296,0x14a49520bb34d7,0xa3402da005d0390852179,0x295000004cb6,0xa000006d06d6,0x16f000000391877258,0x842303e88c20239,0x2114d0231c54,0x84005603490230210ef8,0xf90234cd7,0x34047a4cf8,0x207d101587ce808c969,0x3004205604380230210ef8],
#[0x4d74d54d34d17,0x864072003b0230210ef8,0x4667,0x68e04205609a6320461ca68,0x34f04d0c92977,0x480840ac087804600ef8,0x1084610808c569,0x4660211c54,0x26f808fc63430ef7,0x83e7c047e0ef16b0ef8,0x43100c50bd4d96,0x7e06700c503f4db6,0x2103332d02102503f0257,0x210330230210ef0210ef7,0x4df011800616b0ef8,0x10840462158969,0x26500de64dd5,0x408a804f0417,0x1006b0632996,0x4220119006a204519,0x26500de60295,0x5a04663534,0x6f0350750470295,0x9c0cc1be006663557,0x35929b35729b4e11554df7,0x4660fb4e34,0x10d06106106115710d6,0xaac01841be02aa04bc0299,0x55408418408c084554dc3559,0x21804502704f1896,0x13008a804f1896,0x750210330230291896],
#[0xd6e180450270632997,0x28e180450270414e57,0xd6c80660de87290250817279,0x84e918b0690694e76,0x2706f0250fb4eb5,0x270450350750794ed6,0x2d0230250e71c75,0x15935d2,0x4e0660df035f0250e71898,0x803304506521f0254ef7,0xf304b0bf4f106d0f36,0xcf105f811a79b8cc1c79,0x4462b262214,0x72f02706f0bd72d72b3611b58,0x1781983781eb989b868,0x15929d2253,0x2713d4f503d13d0793637,0x4e27a0de07a27a63637,0x3103303d3650794f76,0x4fd04b0610610674fb4f97,0x3921b627e1a21b664ff7,0xe91cb08108136718d6,0x3a781022b21026ce618d2219,0xe902708113f0611cd07912b7339,0x2718f0d10e912b5016,0x4b501020de07e6be04bc1899,0x1910352270351cf1916,0x6d03d03322703506d06d7,0x350495050490535036,0x10740810811930836,0x2290610810815072296,0x10d0dd08106115736950b5098],
#[0x1b5c02041be06d6e6ea7359,0x20067021f02550d6,0x13f0350751c72255,0x1c4dbe9436d07f6,0x1c5444395ce54441c4ca1e69,0x29518706d6,0x8a80a50a57,0x61ca54018a07,0x842023202c00ef9,0x3e9080460018169,0x40201187e80c026f9,0x33c4a07107f0cf6,0x310490530490795136,0x310435150430553716,0x310430550430555176,0x85398a0976,0x80398a0256,0xae04665194,0x4b40c40003712b0f57,0x146c12c001411416,0x74412c0022b1956,0x3a206200531cb07918d0f58,0x1d304b08308322d1d36,0x80000011c168,0x10840462158569,0x10856012d68,0x842b03e92c04369,0x4b12c473b8,0x40fa4b12c40b18,0x290290873,0xa306505b02922f5,0xdf02151d08b3735],
#[0xeb3752310d30d35,0x293752310d30d35,0x1ba14aa3fc29f0eb0210eb8,0xdd0a573d1d529f0eb1d50eb8,0x251533770872335,0x10f0215230215215,0xdf0210e108b5255,0x270630210255275,0x2103373f0df1d50e16,0x2137974102137905b0210638,0x40337430210250210257,0x419704d19704d5296,0x403374504d02504d0257,0x1f4814b62052d8969,0x24a52b02903f02903f0298,0x2a4a02915305b1657,0x398a0290650290297,0x4905304903d0330dd52d7,0xd20d2543053353152f7,0x39905352a36,0x14ddc51e07f405b0650258,0x31cc02910f2a56,0x31cc03f23503f5397,0x92a5019903553b7,0x108562052d8969,0x258c41637,0x40fa4b58967,0xc424a0690292617,0x1fb98a1d753d6,0xfc5540a58a0291d705b8,0xdd04905304937b53f6,0xc21ba2ae052010d7490dd7479],
#[0xfc5540a5cc02903f05b8,0xc2400a5800a82405b9,0x270630690690655436,0x42a4a0655456,0x271210295474,0x4398a0655496,0x13831aa5037d6,0x85399054b6,0x431cc02954d6,0x3100a30250291656,0xa01fb98a0291d774b8,0x8495208754f6,0x1bfc95203d5516,0x1fb1cc02903f05b7,0x2704f02502174d5,0x870892113,0xd35552375534,0xd32a71053,0xbd23919d19b12f3816,0x8738308b5574,0x831cc0c50bd5597,0x8003180004b037d8,0x61207e9a8800082405b9,0x6103f0014800e9f00259,0xc24002780066240259,0x80031801055b7,0xc207e2ae3b2a10d55f75155d9,0x210ac2158969,0x10856112d68,0x81e240a93857,0x207d258815363850b19,0x8503d0815610610850857],
#[0x2508b3872334,0x10a04210260210855630855639,0x9e80991393895,0x4f0271b55654,0x13009e80415416,0xa30650cb08b0255676,0x21e04260874,0x10a07e102ea607a10aa7,0x8b0cb08b0255695,0x1db03d0331990351711db7,0x5d0bd2a90d105d05d6,0x830bd0812a90611930837,0x200660b7021f0250477,0x50ebbaa81fb8cc0878,0xfc18432c0fdc04ac0299,0x7e9020416c86d604a004f9,0x2704f0210291215,0x1f840862c0007,0xaac5bc007,0x842b103f6c1fb69,0x404d757000c004f9,0x8440b1000c00b19,0x13281210297595,0x16f01c580005201c59,0x3104305504307956b6,0x2d02908938d4,0x2f5398a56d6,0x10a730ca75b7,0xbf131cc56f6,0x31639865716,0x83031639805737,0x1fa802ba80004aa38f9],
#[0x2812c001931936,0x407eabaa9804ae14b9,0xa129cc5776,0x129cc0cf6,0x802bcb98607138f9,0xc2800075d3917,0x10c0c418d4086a75f7,0x17b1cc0533936,0xbf131cc21d3937,0x20d0c730c07618,0xfd16f0fd38b000c01c59,0x16f002780005200259,0xab5cc05310f2736,0x4398a2af3956,0x87394562a0257,0x80031818a0257,0x80031800562a0258,0x5c5004a17ea22f1d157b8,0x4280964a22f3977,0x19f438e5d8a22f0258,0x5a608727f4,0x5a0f2732e11157d6,0x5e34232ae11139b6,0x17b98e11139d6,0x7086858e2b36,0x570ff1a303706757f6,0x571730292214,0x571a523b0370675816,0x9b03706703723d39f6,0x3709b0371a506703706739f8,0x13b0490670372b513b6,0x380bdc1eac0370375838],
#[0xb780d443f400b600259,0x2d0870250fb5855,0x2d2b90530430552b76,0x8002d80004aa0258,0x2d0870893a14,0x5870430552bb0792056,0x6e23a308322b0676,0x1c02f3a302908322b0890675899,0x407e82da9c04ae7639,0xbd8052e0f304738d7,0xab58e1110ff2696,0x1c02f1d302912b0370890377659,0x9b03703703758b0673a57,0x9b03702903703758d0673a58,0x16f0fdb07e82c00259,0x1ce70c2118469,0x1c11842118469,0x1ce1842118469,0x1c30842118469,0x421084402b3338,0x9e58f3a76,0x13c12e85917,0x8fc9e06b0971a76,0x8f06b0c702b5935,0x3105950652190656,0x20009e02b21b7,0x78847e402b06b6,0x4c13042b71a97,0xf43080972416,0x860357105995977,0x130409759b7,0x200805643a98],
#[0x812e859d7,0x2100080973ab7,0xd5000805647678,0x42108805641498,0x2687be8001dd2417,0xf90f9d680002b2412099,0x810a4a03959f7,0x1ed00b23722ea65a17,0xb30391076,0x2000b2005d0392438,0x42108000451435a39,0x400164000393ad7,0x1084b44b4005a52a38,0x800000da0238,0x840d00007240239,0x1092bd2450c30c91091097,0x1013280413af5,0xf40cd00f681132bf7,0x5a4e265a74,0x4010080415a97,0xec4b0c543b12c12c17,0xd5c431014d1057,0x2a4808f1135ab6,0x1522470910310415ad7,0xa940e51777,0x400081215af6,0x177100140e51777,0x2d07be8002c57,0x16c46f432430c000857,0xd684b44b4005b37,0x10842108c20239,0x210842258969],
#[0x3de06b14b5b55,0x2609e05b7696,0x4c108eda476b7,0x40013d631b7,0x840212c476f8,0x10844258968,0x80e6814b2c77,0x2c90a306505b2797,0x80e680e30657,0x6ae21803f5b78,0x2000405b20b6,0x210842158969,0x10842112d68,0x842278426c21369,0xfbe2122901f6c21369,0x494808f0635b96,0xe608423b32b37,0xe609c05e76673ac8,0x250415271602b19,0x8420bf5bb7,0x929011e09e66,0x204c5010671e00399,0x49480591df1756,0x5084210d10d7,0x400084df66,0x210842118469,0x1ce739ce18469,0x2000e4000390f70f70239,0x2970180002b04d1350239,0x840720fa0fa07209a40239,0x70007200210ef0210238,0xcf80720fbe30f0210238],
#[0xe000e4084007203490239,0x19f00e4084007200210239,0xc5a00e4000390b318b06f9,0x13820c94606f6,0x27ab7aee2c7199006f9,0xa01fbb981ca1857,0x3910a516f0458,0x108c2118420239,0x14247750a18,0xe02c003bb93d69,0x1ce5b80b13d69,0x1ce5b9cb13d69,0x2948ef214a04360a502105b9,0x40e32cb5bf7,0x40000042ab7,0x1ce1842308469,0x1c3084230b869,0x2168818243b57,0xed1152,0x98a01ed022703b77,0x131261012f03b91158,0x80a30655c55c35c16,0x2bf0c303f3bb03f5c76,0x462185cd5cb5c97,0x2621877d06577b1158,0x304c100afd07,0x304c100afde2cd8,0x304c130057e3b91e19,0x2000818245cf7,0xf90f9d0003ba404d8,0x42000018245d18,0x4210003ba404d8],
#[0x8421080ac841499,0x2122904d40142077f8,0xd68001177,0x42000ac023a99,0x8442000ac1a3a99,0x9a4110005601358,0x1455d70bb5d55d30bb1e31458,0x1ed013281e51076,0x77a808f1131e31456,0x31cc5db0e75d91e77,0x930270413bf4,0x49017685df1e55dd0f91079,0x1e08812c12dcc1ab7,0x65e12,0x4ebc660b54,0x2cf08f0415e53bf5,0x38b3d880410275e77,0xc43081e50b56,0x4a4817681ad14d1771430b59,0x8c8a940b90b35e97,0x3c308b5ed5eb4,0x1ab148b464a1ab7,0x1ad0592d3781619481e79,0xd682c969bc1aef99481e79,0x60357100a30391a97,0x2f7964851c3061e77,0x2322a51cc5f17,0x12c12e9407107f5f37,0x8184185cc02f1e97,0x5f50213c52d54,0x70990719822d59,0x2d32025a000822ef40b59],
#[0x2cb08f0455f72d75,0xc3c2e1008a82d77,0x854a00080938,0x894100114080939,0x2d95fd5fb5f928b16d1b92d98,0x5b6808f1012db1eb6,0x1012286015ff5,0x1012280997876036,0xb747b4420b30b92dd7,0xa0f68840ba0ff47,0x1480900ba2025bf48,0x20000d72496056,0xc120008006077,0x1000804560d60b7,0x8422000e4040239,0xad82c800a60f6,0x22fad00001177,0x45f5a000023c78,0x3e75a0000e41a7899,0x1028af1600713c90597,0x8102c80007200d78,0x1a1172bd0000e41a8,0x3b03b1018a3cb7,0x8421080e4440239,0x170904d4818242e17,0x20989dcf80ad181158,0x92861c3049701257,0x92861c30c2301251158,0x4c7bc056043878d8,0x41100ac807,0x441100ac807,0x2000805640a97],
#[0x420100ac807,0x4211045c0ac801499,0x3dfad00018241ef8,0x1f3ad0003ba41ef8,0x102100008a86138,0x201655207761507b7,0x408c89cc0a16177,0x84018678f07b1158,0x10108002496193cd8,0x4a50000a13cf61b8,0x94100007283cd1159,0x2c8bca00079103f1df8,0x201664a61f61d0db7,0x14112a449701417,0x14112a4c2301411158,0x621109cc2871a723f8,0x106b47c40079303f2d31159,0x4dd00006276256238,0x8421080e4800239,0x42107c900ac001499,0x85ad000e4008,0x2a47cc4207107f0a97,0x152204b04b07107f0a97,0x40009cc2e37,0x3d1001001017952e38,0x100020690692c57,0x8401000e4000239,0x842d000e4000239,0x5ad00006297,0xad82cc94611f6,0x4081640ec067970bf11f9,0x2012c1640ec067990a90b59],
#[0x100059000cc0cf0b59,0x10842118420239,0x2108441f504d62b8,0x42278b97c43d38,0x4c78f57de3d57,0x203990b97c43d77,0x609825bc479b8,0x103df40ba0ba462d7,0xa0f68bc88174147,0x141f1179200100e38,0x9a0000462f7,0x842000042ab8,0x210842b00969,0x210842b08969,0x2bda061e829c000419,0x10004b08168,0x211004b00169,0x210844b00169,0x211340b00169,0x80912cf04f6315,0x10122804f06906979d7,0x10212a4a6337,0x10242813e4a79f8,0xa97a16055b98a3d98,0x3b1084a1571577,0xec40101ce7,0x54a04c5000850bf0258,0x42000006357,0x210842308469,0x1ce739c308469,0x42108774809a48,0x3041552015e3c41e19],
#[0x20124835a8,0x804001583448,0x842101c88841e19,0x421100ac803b58,0x989dbc093500f681158,0xaee88182415d15d7,0x15d21030482ba22cd8,0x844c01590021e19,0x840043080938,0x42000115237080939,0x40001e8c8004d8,0x842101c90041e19,0x142507c4284001f10939,0x800204b801a8,0x420f9201c801a02d9,0x105a001c801a0959,0x2a481010b30b919b7,0x152131cc3db7,0x11eeb9c21e98,0x8007203dd3d11e99,0x8014a14a20458,0x25882a42a5c0e221e98,0x5040000020938,0x842101c88440239,0x421080ac8415d1e19,0x8422015e0801499,0x808f24d1e31453bd1157,0x2180d70a10d72836,0x43081136396371317,0x20d1af2,0x3d03324f0a124f63b6,0x1e9412d0c7a142c7a83df0b59],
#[0x8a50175881197,0x45280ba0ba81197,0x4621863f19f06b3e18,0x4621820519f06b3e11af9,0x15f6436412e704b04b15f7,0x894078cc096815f1af9,0x3e30750350751f702d11f7,0x4025a0061ef1751df0b59,0xb3c12d9141fc1041c6940b59,0x1eb1cc02f17b6,0x2042002180938,0x2005080408,0x844001c80800239,0x6b40000420458,0xd68003004224d9,0x100007200d71df8,0x3b10010d4203b7,0x525080b10e1af9,0x203871d9c0710b59,0xc3aa45ce23221877,0x82a42a5c0e2204b1e98,0x10842308420239,0x210856010969,0x85e424c7c6908,0x210856000969,0x210856108969,0x108842ab110169,0x5d26081c6805d2d78,0x10bc8f8849d2008,0x1ce7386108469,0x1ce70c2108469,0x1ce1842108469],
#[0x1c30842108469,0x210b5a6473e73e58,0x1080ec0ef41b3a2e98,0x1084210b5a8,0x5ac93c02f11f5,0x3980b2807b02f0b57,0x945e9c4062202f3e925164b9,0x94447d222531f32531f31079,0x40d6a06b50f5280b59,0x1b364f64d2eb2552eb2551b38,0xa3d6bb8c24717d0317ab9,0x8807af010080939,0x6510ab02d0ab2ed2ed6,0x807b1010040239,0x700f2c0ec407628,0x1de80ef407622759,0x2001de80ef4077a2759,0x421680ec807640239,0x421080ec807640239,0x108407607601716538,0x85a03b008008,0x84203b008008,0x10842108420239,0x210842108969,0x210842110169,0x5a03bd01d88008,0x1ce739ce739c9]
]
private def wire : Wire := ⟨11,10,7,pal,bounds⟩
private def p0 : List (ℕ×ℕ) := [(12,0x31f004f24aca8f8680512033e009a40a7c013c85527c014480009192324648c001c835a11a11a11a11a11a08e86a13b101fc012400bf004b004fc0134023f004f000024648868000348690d2046846bd98d984e84e84e84ec4690d21a43486902742742742742756),(12,0x2465cc001db3b66d42341b41b411ccf7af76f11a212958218590001db3b676dee50dcc08e66556800123246474ed9db1d011a11a7d626661337b7780012324648c8e9db34011a11a11a7d615ecaaf6af1c43b653ca79c43099810857816ac898ed9db44a63023985a42102c720340b2480099644202e69254a0d019e0),(12,0x198b99642c8614001db0ad0001446dccf82f0002e65d4b20003b67683342b42fe408e61c778de0b62ea20ced9bc0af0bf7bf1333135b4000b99642c85905b1ac06d06d001415e40af03f8024702fc012b827e0099c03f08c0e018fc230b80e3f08c6e0052470321695c),(12,0xcd784a59013f094520dde1392427e5e169e41cbc2d44836f882291bbc13cb20002e65ccb98003b67341b41b41b41b411ccf86f191ef10c920244534024688e780001882c8590001db3ac0a20a2a90239858de),(12,0x3746e964246000ed9e51080008d04733e3c40389a000048c6e8dd246000eda2608d08d104684682398c2e2000374bc8dd246000ed9d00d9d6823423411ccf8b10001ba3746e9573b68e0421105fcc872f0119869219780279052f00512025e118240325e118640525e118e40725e119a4),(12,0x988dd1ba584ed9da2039904e4cf9ad14d2f247507a0ff7ac05261eb010e2607e0dd1ba584eda0f2039904e4cf96d10c1ba3748ea0f41e4073202d99f25a1ca5e48ea0f4efef580a498561525e4b18c83b6767c09a87a162643b68000dd1ba5e48e9db3ac2113c162616378000dd1ba3746e8004b08d84210846023657880c171b4500346f24003a960),(12,0x519602574652a6800713401526c7012aa4d9e00005946e8dd2c8000ed9a303b03b100067d57d388001232c848c641db36811a001f5d9f45f3de02048e064932b8000919641ba474ed9a508d00081624c6622f01160609444898),(12,0x33cbb0b076ced8b62c8158ed984cd5210b04768fd1db3fa8bcc611d0ed4812059241ebc3f2c8241acd212ba1f9a02501278007d04003f860250fa2801a4c920)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c0 : Before 768 wire 19 :=
  extendBefore 768 wire 0 96 0xb000064700c0000180470011 19 p0 (startBefore 768 wire) (by decide +kernel)
private def p1 : List (ℕ×ℕ) := [(12,0x6bf17f012848140c41862c8590001db05105165b548cfc6f0662e6618b21640007682b414596d5233f0bc0ff0128400f0b98833b62d8b20003b419a15a15e266a919f7e2000cf20d7e02a246bf17f012848180c41642ee590001da051051659548cfbaf0762e6590bb9640007642b43359655233edbcd7e2fe025090321732ea5dcb20003b419a15afb2a919f5de),(12,0x129e41afc27448d7e3fe108240ac620b2164308000eb82882881cc33f5bc1acb99642c8610001d70ad001cc33f4bcd7e3fe108240ac5ccba964308000ed866bf3bf2b986103788c74f0118b87ec5b1643081b4fd857a9cc0772c76800d2c815044f20d7e09a24),(12,0x16f0049c80673c012b202be0092909fa7802de41d3c017120d7e00f29001d1c80179646bf0330480f0b9973308610001d706d06d6398637179afe329e023190001732e6610c206d34c0da0dac7301ddfb5e),(12,0x3133b6c4cc611f388baf8a6290000dd2f2374b21640008183675a00006209881201348022299600003746e96400055caba351080020702102b7ef88000dd1ba55cab957484211081c0840ac995e153c00312029e0070900ca7801c640529e0074901ca7801da4),(12,0x2234551480006e8dd2c8590b2000436210000018c5e20174f20ebe298a4220d6890001651ba374b21640008680ec0ec40000cfe71009e2f824220ca690000de2624c4b21640007e417e9400006441888aa78c2890001321ba374b2164000935fc442000063ed885019a35876d2018a989853990fd6),(12,0xc916570000de2c8590002584060be0000c046cbaf1101ba590002584b04000c0464ced12aa01b4609401d560001641ba55d2c2110008056046fead0001ba3746e957476760421100ac414275e0301e0111900c23804524048b23907cf009ac80399a4),(12,0x6ade5191c206374989812c283898809b812bfbb41dcbc9ac4b083431c1ac1bcc88eb2b73586a8fa0378138da844a4a3da4a2b02302909538324b95c235497338000b20dd2f25e48e9b10009ef59115e1485e4bc97923a757def7ac886d0186c0224e01063701a4491c),(12,0xad0382de5785c05178be3702a5889c1ab79664709b0dd262604b09db262026e04a89ed0a92f26b12c1db0c706b06f3226ac554bc8003586b0ed82689a822813820a25b44c4bc00069283c134c6408c0a5125602f27c2e028bc5f1b807e5089c)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c1 : Before 768 wire 45 :=
  extendBefore 768 wire 19 96 0x8783fc3b0409b30000000000 26 p1 c0 (by decide +kernel)
private def p2 : List (ℕ×ℕ) := [(12,0xd781445c051780bcdc1a440a64e13e2f2374989613b609bac40095fe5a02f0258b80a2f0179b8343f026938428bc8dd26258507826eb100251c5681a0495803a05968069902cbc0000b21641ba5e48e9c600004f589a5e),(12,0xdbc270c00a1780bce00a8f82800c9642c8000d61ac390000011409c29d155e000590b20006927c0000011814936b402f0258c00a1780bce001f8134a01aebc1b2c0000b21312624c4b09a9002188012a29bc000b20dd358960de000806f3135b400781c),(12,0x2a6374b21312c276c80040095ff5a2b8374b20dd35876c80020104c7da02f0258b80a2f0179b8343f02693801c9581964c4b21312c283e00040094c75a24c374b21312c282100040095feda0ee374b20dd2f2474eb100027ac636f074193401102cbc0012820),(12,0x111cf02aac8000b20dd2f24c4b20003640006186480064664310002c8374bc8dd2c800103001ad00062098800724001a960013cd00d94900fbc0000b21642c83748e9db0000025811de0a8327803a218203bebbc270c0022898),(12,0x45678155608c0e8670c20dd2624c4b20003b48a5000322cbc0a2780bd2022b3c09eb000d26707e1312624c4b200041d0a50003105bc5446e9312625900020d4528001915de2377e0477901a038a423b7e045890142780bd24),(12,0x11a2340432280067348211f4f2034031481d1ed120e9e138640509e02f49089e7836590001642c84c4989640005cc000500032545b881a0592800710400a2780bd20),(12,0x274d2013e79088d154520001bc590b21642c8000c982f800000117d17628ddf8d51278a41091e7901a198a40a8f689088498240865906e8dd2c8590001d800040000cfff10284f017a4845d3c198d9a4),(12,0xb20dd37283cfc000804f3231b4000b21640006e4d61d4000065204e0828c2f0002c63748e91d23a9a817417481960420b664ef016a060ab17923a4748e9dbf7832c086c41ed0240322c0de2f24748e96141fef065810812b2fb40900aac04af78075a0000378b20dd23a4748e98b05f00081960421970031024591c8046964)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c2 : Before 768 wire 74 :=
  extendBefore 768 wire 45 96 0xf1210080a230731648187001 29 p2 c1 (by decide +kernel)
private def p3 : List (ℕ×ℕ) := [(12,0x97af00ebc0005860220083802a0912806910c22c0000b20dd372474b098900101c60421c28caf110071c0000b20dd2c25848e9e100081c20420b64e2f05412250466baf0fa2c0000b20dd3729dcc8000804f80580368001641ba584b096133a00103840844e4cade),(12,0x4a48055e03a0460823340de0b8090946e1331ba5900016123a83c80007081082dc06bc4e86e9640009dd079000029029467683a0d8603a03a380770dd2c8000b116141e400202c084096025e3be6434891280880dd2c80008e91d4ec400032c08416e01de0df8235a0),(12,0xb20dd1ba590c20003f600080e618b1e20005906e9ac1dc590001c200100c6a9023b2ec45886e9642c83b90620005012a34b445d3c19893690001642c8590b18004e4000000ba0522caf46efc685b19148001547095900eab84a881f03ace0022d200064b000731a0),(12,0x1841ba6e5079d8731009e646f6876164308590771db5398a02546d68001642766e50799a929009f02b026d0002c83749d9772c8000d5000206954a04603e2326374b21641dc76d000280951ada8d174f106348000b20dd35883d028008041029163686bf0fc320082490880cc6901bf10c52112a228e4),(12,0x23441063480df8ae2908956b228e48d10418d2037e2b8a4220ca390067240000b20dd1ba610c20003b600098e61811e20005906e93b2c86100019d0004a73205ccae21244592c83af16cd03af6be2e9e0),(12,0x90d4720f9e1d964020cd2010a79088d10e62292377e3438978a400f4f2034171484bd3c03b1200a20900550c8038924),(12,0x112be519a00004c49896426255cd9d2800405fe06de2a26b0ab9574ac04e12e04205665ab2553586ad2a8208138908a4a4000bc8dd2c8374aba138193e70008056436f0f9e00d590004ed2118042f211800b12000dc241f3c082320022524),(12,0x5631fe0d41f94805b9e4231fe03f290000de1ba55c001642c80011382f82f9030400018cbe6000374bc9570005906f0004241b3a20608000be63ef988c7f00d9c00d014ac0442b4d00001bc590b20dd2ae89c17c000100accbde0893e78009e02f0800be508a0)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c3 : Before 768 wire 96 :=
  extendBefore 768 wire 74 96 0xc4a344000000ca02a2240051 22 p3 c2 (by decide +kernel)
private def p4 : List (ℕ×ℕ) := [(12,0x1471ba374bc9ac3b640732035820a39b40a4f017a3827e0689c2319fc09e6e1461ba4c4c091d41e4c404dc16e075a28e5e4bc9b941fef035827a38ad193c2884b1500c078044640310e011590120bb3908c7f80ed24017e2f5a4),(12,0x27812c600513c05e90017c09a501179e1842fac011024ac01d084d0113216c7801fc0b03800a85c052780bd1c0882e2708c67f0ae154dc),(12,0x2346306f430b809e04b170149e02f47088be1a42693846e8426801a05978002f0403cf0c4300289e02f48022520a01005906e8dd1ba6b0ed00040734020c0fbc1a4b18dd000d250782e82e8808c0a4fc5a),(12,0x511e02f590ac63fc4185f4908e10f4f20443d1483e78166240511e02f590ac63fc3c85f4900271c001f9600e8926808990e23c002281c),(12,0x118e7f0b6235e0048a23900692480359a423844b3c85488874b1491a385944679005b34847087a7901a118a423643b4483c7818c64),(12,0x111a1844cac03412e2400df21c50468bcf0fa29d602c6474dc9b941e0421c604e09f042b03411e300d04a8900347d14045e7861126b00002c83748e9b93584f8002071813831a67bc11024ac046bf8235a0),(12,0x5091c22afcf8270639613586e53a010831813827998ac445f2744e0fc1ba5909891d4ec400200b6416d2483726e1240278138a5a3ba41df046b404be78075e0021410011a180682544801a3e8a0),(12,0xde1ba4748e8dd2c8000e582f82f903c4800189b66048f6490124d9a40fbcb33c85488ee2904c668710e2f0110af0391a306fad0b04429c2e00690982301b5581ae4c4b20dd358832000201051e5a)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c4 : Before 768 wire 119 :=
  extendBefore 768 wire 96 96 0xcf52f8002c00011000010850 23 p4 c3 (by decide +kernel)
private def p5 : List (ℕ×ℕ) := [(12,0xd2480079a42b181d2f207443871282347084867bc80019a423841aaf2058ff00e94846c834e24000590b200023a374b20003b600003c48001811e60f3c11af2058ff1da074a4),(12,0xb21641ba55983000020a6883b40006e8dd2f25e4ab9fe1089ef015a3dbc0006e8dd1ba374bc95737a210844f015939c4470800de48d1ba2bc01c48467fc01ad211aff006bc846002c4800c10908c0c1190019ab2003ace4),(12,0x7cf0d4f20843f1480006f0dd1ba3746e96400092c17c17c42100063f398000dd1ba374bc8dd1bc0011b0842d6817c17cd047300563800392400006e8dd1ba5906e9573a42108002015a3ec40d0b4b0112a2e46800311380006e9791ba4c4aba460d9d6b1002b33378000dd2f23746e9ac48a1b3a2039a0105985e),(12,0x220e105c1f23746e8dd1ba4753b901cc80e6405b827783a04948022049580000dd1ba5906e97923a5c0420009e0cb825880c078044640487e39004d2480006e8dd1ba374b20de00092c421080005f31f9cc020964011cd20001ba374b20dd1ba3780024b10800102f82f98fce6),(12,0x235fe047790000de2c8374bc8dd1bc000d702f801ad02f82fc15c14cc0916c9200ce59048359a40003746e9642c83748e9851080001032c9d62237de067790cb9f8e708e520f5e0496903ef184f2153bf1ce11ca4220e301c),(12,0x3746e8dd2c85906f000388210800002f980b660224d246ac611319e40003746e9791ba5906f00035e216b40002fc18c17cc03c9640204d2098c39da4f211b7f023bc83af811ca423afe045890001641ba3746e8dd2c8000e28002108003416cc3e78125a4),(12,0x5290004272002c5240094b200526908c0217908c005890055048461543200e6390087248046964),(12,0x1761605f17330a590871d90ad0511b72ef83b839687997330a5905b1fc0ad0511b7541ba40b40e7e023360389730da76ced9fa0ad0cd077047341ab405681c0214af138520b98833b676c868668568999840d1fda0785cc419db3fa7dc3342b44ccc23b066d018cee023270a117310676ced9130cd0ad13330c0b31b41c4be0833b676ced93b93b85782398cd5a)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c5 : Before 768 wire 132 :=
  extendBefore 768 wire 119 96 0x941800000041200024e00000 13 p5 c4 (by decide +kernel)
private def p6 : List (ℕ×ℕ) := [(12,0x7f4fe9fd1d647c48cc7ee1cecd2b2043fa7f50188e9848e11521a440b3380a7e068d803262c371fd3fa7d49ecfe4fdcc23b086d1f23fa8410189198fd6105213e620c58563fa7f053c1440dc42c48e0fda066620c28ca3fa7e814414599c42c4760f5a233b808c9c0239dc0468e1433101b4ed9db2260a20a2302618166569afbaf20e41420),(12,0x158143fa7f4ed90d23e24661030e7669590c1fd3b64348208e9840c39e14560ac62c371fd3b67689ecfe4fdcc684f680a1050700a1089c1ae5cc001db3b6438798568668239a13612cd5de1725cc001db3fa7f42b433411cc247092d051fc1b238140c40563b67f4fd8288288819847611da0281a2500a0a814),(12,0x158c40563b6434869d805105110b1030e710b8537a74e7e3a0466c099cfe3a1b238464808c540c18bc36352b4feb80880bc0010357002733800381c007c4e011fc2f238580c40563b676c868288288819840c6e5a),(12,0x2c818270414d80325cc7b1db3b67243342b440cc08f0b2d039f808cd80005cc7e1db3b677033615c1dc11cd0aad14fd70ecb2052a1e9e4220027801fc4103802185c0488a370a4fe2091c),(12,0x4e0a4030427e388d800062c591db3b68381440dc51c11cc45ed2103b67a5169811c254fd52314620621db19461814453c1dc40d224ceda306620369db3b634c144144604c302906d039dc0468e13820485c27040b2b85204cce010cee0a89c26a64c369fd3fa34827c2dc1dc48e16c2e5a),(12,0x3dc831c03db214303eb7ae439a0328658369ea1e663427e19c5447e619618da00064c4f9ea3d47ec27cce4544c12a4fad1843261b4f51ea15213e16e2a2615148569049ea21e3d90484a8fcb358a8c30ac0428fa270bb9930da7b0f60b209f0b7077257147083681f8f2360001931647b0ff9d109f0b714725709585f69011ff3fe80825495c2561752),(12,0x685199c00062c621db3b67f09ecfe41dc11cc67ad111a4f81c0a8620c28ca3b67ec53c14599c40cd0dad000310310ed9db3fe0a229e0ee08e686b687d6379a01eb8ee7801a4092002126280c51930da76c798f716413e16e0ee5e30d27b6cdaf3d708f2c0000c98b23b67a8fb84f85b8dd9825521da),(12,0x445f2ec4e00032c650739ea40c9162d26825e612ab1ad20d3e87d10604a93f90699fa414a158027c0c018310310ed9db3ce29e29e0ee08e6871680a539a01db8ee780a9120470010a5489c2ce64cc38f33b62c82dc27d9bc7e46ec435a00064cc38f33d48282dc27d9bc7e42561bda)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c6 : Before 768 wire 146 :=
  extendBefore 768 wire 132 96 0xb200410c0860840020000000 14 p6 c5 (by decide +kernel)
private def p7 : List (ℕ×ℕ) := [(12,0x355beb826890cd19b334664cc8b48b48b092c8b0ac0be12127088be0681c044658cd0c63d47fe1dc5a4584bcc2561d5a42e7a8f5217095304a9aea43eb80259075b08a8c83ab845de46eb157090a4864ccb19a18c39cc884f8b48b09acc3985bb40d24645d5c),(12,0x3423ab20eae11f790757089c48eb60422900231b0550c98b23b676c5904f85b8dd986ec2a5a31464c369ea3b62c827c2dc544c376cdad3ab846469000b1c83eb80259075b08a8c83ab845de4),(12,0x9c50ecce050fc03804287a270b79930ac76ced8f309f0b7103317895db4228c98563b676cec04f85b8858239a1f5a0a064c2b1db3d880427c2dc40cc4af0f6d0333102e8ed9db3ac0a229e21608e6879688cab808ca41d7c21e9203957011b483ad8444640a846ce4),(12,0xedc3d1403b712c704fdb87e1601bd89e1809f7b13c900edc4d340dee7edc4d3c0664cd99a15876c560b48b48b08fc978c44b460cc999115876c6985b84fc438fc978c42b40ccc98913d876cf184f99cc4198d102d056326158f61ec3d413e16e2164ae687f680a1d95c),(12,0x1d5c017120ebe10919002167214fd7084ac83ab8435e427eae10d89003904836d072690a45124900edc3b3404fdb876781db87e020),(12,0x4aa8155180004c4c09573b68771013717f3446b40006e97935876d12039901ac29cd116d0aae0018901570038480655c00e5202957003a480e55c00ed20495f0048c80bb8024e4033ae0095909fab802de4),(12,0x1d7936581d78d03dbc004f8980004c49896c3b69621884499808da0004c4989573f493a188149999c5a0004c4989312c63411dd2940b90b303910578220315600951b00009910f35876d1c9fd8dec4885398ff5a0004c86e9c33b6950fec6f42ac11cd11ed01f0178300458d8),(12,0xf56fae5d9642b84c4989643065702168007107f0856800131262590681db3214a49407241e922f00f80bc1c25640beae0002f24c4b20003b686123c32400047344abc3af24cd03af0a93c00558d8000590989563b68ec00810798415a0005906e9ac3b68e400405398ff5a01780bc20)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c7 : Before 768 wire 156 :=
  extendBefore 768 wire 146 96 0xd28262100000000000000000 10 p7 c6 (by decide +kernel)
private def p8 : List (ℕ×ℕ) := [(12,0x139a0751900a02b3907d7009ac805098b481401cf200bc05e10091a07b780001312c8590001db45b4000008e6233787d7099c4802b80bc24257ae05f7907b726e4ace4),(12,0x11fab357250f21422f2584eda0a06b0c7139324cac3d0bc9ac3b683431c1ac29cc92eb06ae119a47ab95ab846790ae9313024c4b215d1834951bf00060da1685e4dca0f41818e0d609e6493581227c50a40061b008939280820e4dc0302e0112900c23804524),(12,0x2c84c4989641dc7a400a49404a4faf1522c84c48ea0f1dc004016c095275a9409b0980005906e91d4ee8b000202d814c4bb44bf5c02b120066090a4189240d5c353491fab95ab9287909397935876ced0638358539926d600a49206ae159a4),(12,0x1a9641ba6b0eda04549014e689d680591b0000c210e35876cf439806214e689b68001841ba710eda017300bcc6173680531b0000b210e35876d042a406214e667368001641ba710eda215480bcc689968001642766b0ed9db929014e604768001641ba4ec771db37800202644e4c4d6f0eae0936908bad88a190bfac29350e0),(12,0xa736000164262585079fc002004a052caed0029cd80005909891d4ee76000802d814c4fb43ab88629004d2483ab8ca6908bada48190a1164262584ed8ee002004a272cc6d00a24601742b002b818),(12,0x1dae3d6e0ab8900891b05c4c210e3583b8b23980620c6a3ff680850b05dcc20dd3883b8bbb9805e04a0aa106d14b308374e212d2c8e60178128298d8b43ab8fe69293ad937450c8028918015a2b0098b20dd37283ce92a4804f3450b4039898),(12,0x24c720fae279641d5c513c83ab92a891eadd7c9b3485bcc210e21c60cb7b980960e20fe24ad010a4b89c2e86106e9c43b6235cc02f307a879b4000c20dd3887d0f439805e60898a568301641ba6b0ed9d9549014e68a3687d713cb20eae289e4),(12,0x172791eae5fae01f8909c9642c8590b19390000005d1c16a94bf5ecc0562400fcf212f5700ec480378241d5c7914804192402a4d25275b26ece19097ad82a464)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c8 : Before 768 wire 175 :=
  extendBefore 768 wire 156 96 0xa80050401004000e0467a000 19 p8 c7 (by decide +kernel)
private def p9 : List (ℕ×ℕ) := [(12,0x25a5e4ab9572ae55bde28134328149f687d7006ac80125690a4125790840ff8900272120fae13b290a41394909cd09e8c80509e9c83eb82856402ba565a4),(12,0x84df05a8c00d7059a401d705ab4005eb84a2808b9312ae55c9886d2db88093c3114e54af00026255cab95559b88103810a518a4b48f4ab9601a08f40ac54ca0c0e52856231ee01b4907b7014b48eee032790000dd2c85906e95745020000402b211782b5d8b7224),(12,0x3b82cce01dd8725800910fcd01142c8610001572ae55c0e610a90990a909bc042876270971642c84c4b696d92a5028715368001642c84c4ab2b292a508a934568951642c8584ab95700140ca94e94ad015c05e10014ee0b5780b39312c8000ab9572af0000a145aca145ade04b80bc20),(12,0x26ee2b8e422ddc591c05b0bc8dd2c861000157806181cc8af8ad78c0979358340b21273fb06b10154a2ada274374b21641a0949000280e52a5a2701755c0b38978596707d7014b4834c8627900373c0057017840423f82d460),(12,0x4e86e9843082352aa18e603cc5ab461c9d9643060012c2140e20fe63af680f3c09a2c142358340b208d4a404e202a903cc59b454a7c6b3c8000989312c8590001ac2574a00000454458c459cd61db35859d008214e8289580970178484fa7c0a6323b58309e42f25e4989642c84592b4324000255b434b80c624),(12,0x3bd8522c520fd2624c4b21640da5b69492a4976972f010e480001312621b489963000af02eca342ec2ec2cc2e43b4fb62221fc831c0000989312ee5d8002b2a5010c15470c3b4d15e582470b180058296e96a9661da42eb114262584680d02c8000aba58a579458b6aa442a427104457138151cc6e044752b8443a781345c),(12,0x298374b21642c8000d610000002852f5e01a512012e02f09006f0c81fb8fe7907770959c85423c92050248960024c2e0002624c4c21840da8aa9463980ee806f0002624c4c2182000a66948b98b74010ed10578981312c2590c20002af418528f730864195e),(12,0xbc8dd2c8374aba130f7d000402b21b780211c80289241e7c553480529e402b512012e02f091dec1bc3211a2c8590b216400055c00000098297ef150970178480129c300bf5852821ede0)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c9 : Before 768 wire 205 :=
  extendBefore 768 wire 175 96 0xc188416382a20820db062c40 30 p9 c8 (by decide +kernel)
private def p10 : List (ℕ×ℕ) := [(12,0x970178400d7059a401d705ab402d705abc03eb024303eb1ee167380989812ae55c989701bf8093c0bd4bd5a2c2604ab9572625022f6024f03478bb688c7f00d9c00d014ac0442ca3401116e665e0),(12,0x5cf0025c05e10035c16690075c16ad0003a181f58f70b39c000f9582f24c4ab9572625e04ee024f029113b68b31602ae55c9895c8bf8093c0214215a1eb85a4a0a7eb1ee5cc5815f9572601b527149832e01dd9c56),(12,0x1ee1673907d70c4d2057eb0ecf20ebc3d0c00009898400055c9806d4b1473086419700ee04710002626109895758947320526992d1312c25900015726260e8a9093c01c41fde7eb7d70c4d20066570b0931308000ab9312c630ae6093c131530de2c2584b20002ae4c4a9a63aa424f02c367578001312c8340ab9573dd492a3040840ace25e),(12,0x3cf0978f0013c05e100f3c252b03cf224b43dbc03eb80a5a40c85e79004f4482feb0d73262cd24025c05e1201ae0b34904d705ac4801c864),(12,0xfdc306f2150710c92fd6149a92b3807770959c8ed613512477b0a189290ab931262590b206d2274a49520bb34d78a51312c25dcb214a12918534b21d1291296809701784854fdc306f24bf5852821ede01e7849da0),(12,0x2b924028c269007b3c84f6b0ad912150970178480503dbc03eb1f4303eb0a12b380989312c8590b2173a000006d06d68b09312c8590b2143295000004cb6806744804b80bc24),(12,0xdbc3a5c166f015d262590989812ba07e000df81fc62b4428ab25869204229a04638a90f2e03d690324c9e412f2e03f890001642c8000ab9792f23c00001a782689a9230e29449ee5ac288400605c0225201887008ac801971900a038e4),(12,0x251972d7460800a12483cb80f5a41095e790abcb80fe241214b1040064b21642c8374bc96600000d6a31de000590b21641b60017d0000007c811a66bc29728c100192e02f280169f05a8c0475b82d4e0)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c10 : Before 768 wire 224 :=
  extendBefore 768 wire 205 96 0xc5820804c430000068810800 19 p10 c9 (by decide +kernel)
private def p11 : List (ℕ×ℕ) := [(12,0x1b787cb859da02b64c4c216526256c0fdcc03b03f8cb6879701eb48190dfbc83cb80fe241e5c010480625c05e52054030c8edefae065490219642c84c4989312c6000135d35534d345e050590b20dd1ba000d61ab000040730450278c988001642c60012b2e400017411c08c475a),(12,0xde9c80099241e5c07ad20542109e422f3c07ef0006e41c032590b21642c80012c000000008e335e14b86d4200325c05e5002d3e0b51800e97059bc04aa85d520),(12,0x659313084c47d256839806a0df1b6d3b597b882390af931262590b716ea52364bbe35e355a24e55c681611f496234e3447ec96c1be33da1e5c07ad2064333c83cb80fe240312e02f291fac91ee0553909c1642c8000ab9792620000d3c134324a5de25e5c036f04a24f733614420),(12,0x9e19005324806e5c2ced2158f4b859e247d67dc471c060498931308534a6867d1cc0610cf688f4b859e2497b597ba490472008a490a86e5c2ced23eb3ee238e02c04c49898429a5ba9473237e375a),(12,0x128cb99f36a10007e49079701eb480349e41e5c07f120eee1b9092554312e6c4179484ba5c03712052e1b50900c4b80bca42356e0b53900d4b82cde4),(12,0x27ed61b9735e59da47eb0892c8578989310da44cb215d67728d0bb0bb50c1b3bbc4f6b2972b63c8530c52d34b01171c60471c290f2e03d690323c9e41e5c07f120f2e008240312e02f2905fd6fae64c32a484bcb806de0),(12,0xb45d72c61449c8414da84b2400c4980456400bc3200ea3900852483cb80f5a40a1387908fbb816e240a5c36a1201a97059bc8046924),(12,0x49fc16a6e119ebe0b56700b30b005a8d82c04c4a69612c25859f40cc0f59ed9e59eda2ae4c49898f2c25600ff006a18acf31cad1332624c4b098f2f90c403142f5365a0e9526800a0597800be52820a428be5bcda9400be5281c)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c11 : Before 768 wire 237 :=
  extendBefore 768 wire 224 96 0xa31600000800000005050004 13 p11 c10 (by decide +kernel)
private def p12 : List (ℕ×ℕ) := [(12,0x72e0512801497017ac06ab2f2e5b4a2b4001d35803a039a00c80e7800be1cf08293d72ee18ca005f0e78380a5f0da9380a57017a380e5f3b22cc5c),(12,0x1410312013e1cf090144f86d4a40512e02f5901c4f82cc642b399f05ab480106c70003a480001642624c4c20002c255800a3983b207ecff10002c84c4b0964000584a300145487640fe3a62114590989312c83b8af801492936e39de04f873c20),(12,0x1a0892400c4d2007e7908fbb96838c481906512013e1cf090144f86d4a40512e02f5910817f190acf4f82d5e02a84c4b2164000584a981f80000a30658eb78420c9e4),(12,0x1b78a6190377154723b5b4b8ae890be8dd2f26049897c6838f36811bf1d3683687393b358960ed84ca01bcc9bab0eb2f2604b08ee39a2871e20ca14604b1ded1ab2f26049896418e286d0237f25476b404b812ca40512e02f590a86b81352427eb8dd72f630da002832ce4),(12,0x144b80bd641f5c712490f6b79728229da4273f85f51c000590988003586e503801404502704f279787d702cc480288240e5c0a25202897017ac81eb814d242572e1456909ed617b1e4),(12,0xb32766b12c20f09940379a3d5601b4f20fae0598900771480a25c05eb201024921ed6f2e5042fb484e75c2fad20eb63c8647eb8c7b8ae390b2164262000d60dd2fe0050115039e39ef1592c84c4bc9ac1dc00401ac18ca65a),(12,0x1a4a582a243c08e3ec3ed38d21a1380441c19c584989312c283c28e188012c7cb44c498931262584770ee35929b35729b4e11554df781fc971b829e4999c23193c0962e19821c534a68b241e06206607a06628e6aad11cf0258a8c7c7d13116081c1bc0d41d63dcc9d638a8212c1dd02d02331a9a40b804414),(12,0x7ef720e4222380441c2824c4989611dc83e188051812c7eb43eb94a89008700884807b92e4903f72b4f23b584f952190b394d29a534a696610d06106106115710d688c64f0258b85d49894d29a2c90781a81981e8198a39b9b4462812c90)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c12 : Before 768 wire 252 :=
  extendBefore 768 wire 237 96 0x80918b401100081000001008 15 p12 c11 (by decide +kernel)
private def p13 : List (ℕ×ℕ) := [(12,0x80584988003586b0eb851c3008a04e0829caf1592624c4001ac3583b8d6e1804502706329978147c05e4c11af8135182b19a1ed460ae14d000d250781e8198118148c4ac4e885f5582b84c4001ac37283e1804502704f189680970259480a25c05eb201ae04d4903f73ee7bde4),(12,0xd61ac4b04b49201383781287da75ac6806e94d2dc3b8eda00cc0f487c0953bda3564ecb09612ee38909d23160d20d29ced13ad70bebc83ed82a1908c7b8784e41f5c17448fd603a790b794d29a000d60dd2de24a07a06608a812512579facb5c192485cc989310006b08717206d03507504503190106d78b08fa410710ed0458378169a3fd6),(12,0xacf886570d89bb18e534469f402718f03d03307936368270fc0a1b2358a508e0f302713f0790e790958564d7490287ac143868212c0ee1e005a04604a1cf20eb0cf85e1704850cc0e1ac3583e89897720e04e08a06a6bf20b206d11e78134583526b07d13111a7d009c1140d41d41e53b5a),(12,0x70c9d96e29a61062017c8c830b9922ed1811ba570bc94d30219e29154f30cf0cf68ab9ac1f4530711d60270450bd687079913685d1333583e8c99db91103104508b68590f688952d06e1313583e8b08ee3b604e08a4b63f604b21ad0643924029f0f4f006449040563a5c09a501ac21c534a688d2384100c40cc0f40ccbdc39e42de23cb81349c),(12,0x8d970269401f716c700f5c593c075c1b4b018a376540c99d902718f08b68591b59f59971a4d01852426b07d1313085f239208a06ad126c2d1b13dca50e71118ac98885276b0633c85d0871512dc534b987982585fa78836879b485dac5d348dbd4b87ac20),(12,0x6589094d29a2f0fa0e486d86886dc91c90b4ca56b20215929d2253852e1eb0808e9702694029f1f430196ee3f8e012cb8d2570e1a0818e534c809202d17b03d1cd40791f68e00dd29a57c711d60ab03303d36507916368e22084b03887d81681183ca02c8eac46eb8326803ee19820),(12,0x2946250d81ac5284587d81389fa05c95c94ac61cd62da3e804e27e81324e90d0266438a694d30c3413f412c18418419d3ed3e5e314438a695f1c476c0c40cc0f4d941e53dda23a781345c2a2284700931b8454f1a4ce1ad242564ac88d3e839227a25e27a0f324ad0a78d2670889e4685c),(12,0x3566ec8914d30e2d409c63c3443a44ad405a02dc923b594b8d2790c3921242564ac9860e91cb08108136718d6829f2ac32052e349e476f3f72bc120a9242484a694d3143c872c72c1841847364c64bde22a7946170d292129a5345d1e71c90db0d10db40b4ff680a70286b0d629420444c09c4fc1e59ae4b56)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c13 : Before 768 wire 281 :=
  extendBefore 768 wire 252 96 0xf081e060201c0a00c1b00e38 29 p13 c12 (by decide +kernel)
private def p14 : List (ℕ×ℕ) := [(12,0x1d11484044a782218048121242534a68ba3b61b72861b61a21b6817282f195358b68f301389fa04c9fa42f89990e29a534469db93d93b03303d033079939783771129c83b7889e246ef045eb20644626e01320085c318438dd8c72b26300dc0c463c4bc0de4dda3586ec6395930e3cc09c63c4bc3a64d64cda),(12,0x1910da482110ebc81fb888c242352e04d29000d0c81bb8894e41ddc0f4486406cb23eb3ee061203046ec8914d11a76009c63c34436c1e6515a02a2d1240a78865a0),(12,0x6683e89888d2383e44fc0d41d4bdc39e55da04b887d6006b8720808d970e4503eb95df0ec30180262540a81312fe32206a44e06a39e322d1902a0540c89242392ab2a6d1b2a329f29ad024350a0bd8a81914542f61172962e692d65ec8d808c5cda2ce56e3e8988bc2a843c1bc0d41d65243ee51da10884464),(12,0x3af82d824086534a693131e4b49bb4a81e81981a862cb2b4abc1fe34cc148042b887d202b6534a68002a063c9683e81e819cb1a06862cb0bc1913c121595913c520802624c49893111a4708a347b49b48b49b48cafcaeb47c40228a0023fc492c0558989502a04c44691c95b0352270352fb2fb9597843883c18),(12,0x3710f9a8111c40a1912a0adc9693c68d17b0ff97196f597b2b725a49c08c3fc3ee5b520154f200be191dbc19c1207929a534989312ec45a86df4a0e1a07b4bbceb60c6290ba94d29a4c4ca12d96b03d03303596996769fac25c43eb217329a534001502625cc1b40f40cc89c0d41b41b5e),(12,0x2352e1c8a41210e191dd97f810d01a230e448a69801f33032fe1a32fb2f72f2d3b594fc08790d118756e4907eb4c8bd8d2cbbcbaaced652e3f9e42e8500a014d29a5cc3cc3941841841b43cda33261d5ba2a69917b08997349b783c8203244c4a694d2c85000d412541412414d40da95553eba0a0),(12,0x3db0a3340574ac95929a5e09682f89789e8689b4a85b4facef9f50602e0534a69782904dd04436c344da660d425a108fa191dbc264120792624c4a694d2ec45a940610611c340f6977a3ef634829009710fac8ed6122490bb931262564ac976083a0408408c9841b4041824),(12,0x176360a613129a5b8771db801981e90f81299ab405b9582b2534989611dc76c0f40cc0d47ec095435a2ea4c4989611dc76c0d41d40d47ec096615a1dec3e27211f6f0f8c480379242a13e791f587d4181f58539202b6534a69592b25688a418420420541c8a5a)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c14 : Before 768 wire 290 :=
  extendBefore 768 wire 281 96 0x843002002001000041000000 9 p14 c13 (by decide +kernel)
private def p15 : List (ℕ×ℕ) := [(12,0x649312b2b10729056a92fd9a169b99f6a9680897044501842625647d1401783f667666e665a9da95a9665de5e2c88f74ca94eb519c62c989310005649898a03703507569d2fd33b05178a890249208a2624c4a01401244107fb4fcc9b50cc8b50cc7cc6b4fc423498931000564989862045f606a0ead3a5fa0cf3165f711932624c4a60e53b606a0ea17ad0ed37312d3eb1ee8d45804f10f8a8ca47d1311787c44fc0d41d661c8956),(12,0x7eb8fab80e890680789c3204c49894028063c73681ca1cb34a80ed06ee038e423eae03a240034320fd60792476b320e9e4302500a014028060033c39439439464433da7d6032580ba9312ec4c4a017415f2fd9a36a70f315f69cf80a820),(12,0x40a92008cde401208c81bb890ce423eae2438921ed61c8491dac0dcf218329a534989313040e26df4a1b683fb4190141212b2028a400a43206ee038e4),(12,0xe286b51c1c50d78ae4a2856c3702895300e14c2c85909898f25b25480d431669da2b0590b2000358374ac00000454052852bd1a31af35a2c009d0d60e0fae05d89003f2120f2e1ff290144b80bd64),(12,0xddc6d1c025bb8de480888e011070dc979262610b20b61430c9731535ad1b42f2584b200041e2863aea91a6ada1fc5e4989641dc81c50c3264a0259a96803ced2009e7907d7145120f2e06329008a25c05eb2110a2a8e0),(12,0x76b697791e1890b20dd2f2584b21820061b3e947b55a00b44c4bc9312c83b8ea0a1864c9404b35ed012e04b290144b80bd640e5c09ed247dac2823c8211dc3206ee368e40ddc6f248ed6d2e1e9890bd8dd2f24c4c217b22d0c30c97308b5a),(12,0x2897017ac855e5c29ed207f5855314d3808fbb811624022412072e051290144b80bd642572e1456923ed61411e4236de1e519037722c720ed646924),(12,0x141031201520900ad1480a25c05eb215b7f58aa6903fac5307005fd61a748027eb0d6b404fd71eee6bc55bc00a25c05eb24aabcbd1853b4804b812ca4)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c15 : Before 768 wire 299 :=
  extendBefore 768 wire 290 96 0x800100000020860050000002 9 p15 c14 (by decide +kernel)
private def p16 : List (ℕ×ℕ) := [(12,0x438044206dea5c3d6f01b921c610c216419c062c731536ed1111c0220e1b7276590c216418685398a9b56853c3d6ce000a3708c64f0258b8528871772ee2c90481882182a8218a3cd9b446327812c5c2d8438b21641648340c412414c12451e6c5a04aa94de4),(12,0x21ed613e92cf98c8210743206ee0a53903f703492004269097b583e8903ed652e55cf5bc8ed6d2e1e9890c08dd276590c19810cf1281c41fc33da1bb8294e00281a48012089a0),(12,0xa7c41af00a7c4123036f03f2406b0871772ee5dc7101882182a82182aa8bb4dbc2876080d590e2c8590bb909031043515043055371688c74f0268b86a8871642c8234fa01882482982483ca89b404b812ca40512e02f59002d3c8043804424),(12,0xb390e2c85bc711d70310490539c10799bf68221eb050222b8d419c3e1042583b7c11b02334deac6e9172583820ae0466519486970f0c48ed6085d242f03749d9773045e0a44417f377372522d0ddc1527036f047241282a62306b09d96430859067214e62825da),(12,0x7d67dc5f1c003895831e438871642c863873412c0022b19568bf13321c590b217a51b04b000504505a127dc5f1c00227670323085c0265158ae00c6060dc10e2c8590c58e86af0000ddab6715a37c438b2164316389abc000376ad41368d590e2c8590c38f90310003a468e70da),(12,0xddc15272010e490214348ed6d2e3e3c31200aa6906970f0c4834b8ba791dac1f49217c21c438bb9772f63a609610610645a3a6d07ee1d8242b1a97026948037860),(12,0x1df1900a0cb39004a2920002690a84d9e427eb8c52b61c5e00282162400dc120f2e1ff290144b80bd648fb7893c7904227864),(12,0x1f2ec0a0962c24753ba760a306505b0296b15962a7758a05205210e707dc11ad012fae01d7801a588200005906e91d23a4748e94c00081e240f124e3c418214719492702963fc11a920035d6023741cad0118d50e2395e0)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c16 : Before 768 wire 319 :=
  extendBefore 768 wire 299 96 0xb4c840009540083150008000 20 p16 c15 (by decide +kernel)
private def p17 : List (ℕ×ℕ) := [(12,0x37c0b2c00df034303eb1ae079202b0534ab1562b255c2943767444bca7c295a5205c4b82900eb2379cf4f5494d1562ac5c4a5075810b5a91ba8facb18a41562ac51d054085ad4086735613c05228a68ab14b000b183acdd48c434c34d653eb194f8698699fa9c554a694d2be57caa06e9bc9bdce5ce4b59b49dca414830a5d437c08547422cdcd6),(12,0x312e27b290144b89ed64037c010c806b5c012480ea7c013c819064122195905c522df01d2c0554ab1562ac558aa06eb5b8eab5b8eab59b44e4f81e1827dbe937c441a4801ee048a0),(12,0x1df0d43001fb61d548085ef0eab40facef87a180a994d2c2584a69522c103d9e303d5372c1689a1612c2524b415a1379e12a59df4119dd681ee198a00a1fb61d5480001312c2584a6000585803f1d96bd9db0296bb78851612c2520c29689d99d79d56b90bd9d3691696125c001a28128a99bb843919ac04b89ec24),(12,0x2c52905c0b81140df0212f70219e95a704770308e2f029057d3520a810cf3b5fa4b08a416131e41c37c08438422d49566a2474b01601a621e042a46042a42b1b5372474b096116804e1c60421c20433cad190312c8167f87f4600eb8375202375c1bad00076080941d8a0),(12,0x546904052e8ce4802fe1d5180a57f0ea9c012bf86a680df95030104e0d27f030591c293f8ae4701fc590b84e08754dc2164352b83f82e89c),(12,0x1d1164ac15429a001629482a61ba06610e1be3ab3ded00a6290c8d1f4b20d2cff0fe8c0191fc6e0609ee75c570c21ac2c258507813831810812a93ac3ccb09ac3585847a1018c09c18e7b67ada091fc1ba30108fe0dd3802fe2a9a0),(12,0x5224ff0a811b92b2861c2c84f4f83746009b7c552400b4f8375e02564691400d244b012ebe1d518016df0d49004dbe1d57825d7e5640cd62806ca887545c),(12,0x6862f13d8b8000c21642c252138398a0650df9f568685e27b070251642c85808ea7254942a60b73e6d015c4f610110c5713d940000b21772c2520a41359294ac0fc8d40fe7c5e1b5c11b120116090f7c29452150a72384fcb09612c25849f1065c13465c1354a5a)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c17 : Before 768 wire 337 :=
  extendBefore 768 wire 319 96 0xa93a00810000180002014019 18 p17 c16 (by decide +kernel)
private def p18 : List (ℕ×ℕ) := [(12,0x9713d8480625c4f6520289713dac806f89fc64291be27f4909ed61f51e476f0a03824000590b214d29a534a902482982481e81986ea96bcebc3f8a0c60000590b214d2aca5812414c1240f43acc35a0a0a75a00542a7d9c),(12,0x610c20002c24c00026863981460cb8029673880a128200284e280001642c8000b09482905224a90ec81f91a81f91ac4000b21640005848dabd92a41c20433f22caf0002c85900016123aaee4a907081082db5fbc258bb8ee2c24c4989430690692a18299a98a97bc000bb9632624c4002c59f70b30b98600a421de27f3e1e31907d70f1a480d00cd2149a01a24),(12,0x1dd85c560776082680931643084c4b0961039905352a36a7443d01001a47f145a404bcb2164000520b096192a53fa34f3f634ef003e5909fcf878c641f5c3c69213f9b0a5b480d0b4f20517f5863624),(12,0x520b4d005f6e14b7808bdb15c50000308610989482904e18e601f91a81fa9cbc45cc2184000b148eb1cc02910f2a568ad2685a792324bf5cc694b780681d8a4012c900002c8590001622c25848a8000a0104d19724ffc44e6824460028244e0),(12,0x3296427f3e1e31907d70f1a484fe6c296d20906b3c8000b2184000584989312ac0730a861803f67f884baf8ce190001642c8000b093129a56a4a9150c00cc37680e2000590b213123a5ccbc495280cc81aa9dbc4fe7c3c6320fae1e3490682a9a4),(12,0x144262610b216128607ee62875d4f5a3318210b8394989642ee2653bc24a0690df261689d9046ab84a280759c0c10a38ca89380d13cb48029b790a4d13bc480288241a0ee290001642c80008e9612c25680000fa8268cb928162),(12,0x9713d8480625c4f6520289713dac84adfc670c80ea7c4fef20bdac3ea2486de12e090a814d2c8590a694f0dd04905304937b53f6a3ef71e97092832910bbb91a490979713eb40dbc4b89ec20),(12,0x1b91ba610b2161244873140caa92d18235683d62813890814aa3a46e09d9642c858472a1525032aa2b46e0d60ee2ee5846b813831834834832aa1b4017f1900d4b8365e4025472210a92484bcb89f5a004b89ec209550c975927b28095cb89f5a4)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c18 : Before 768 wire 358 :=
  extendBefore 768 wire 337 96 0xf88052d600081a0200020010 21 p18 c17 (by decide +kernel)
private def p19 : List (ℕ×ℕ) := [(12,0x1ef0aae408000131262610b18005714a3980ba052806f0002625847720f4e5880518128148b2b40028e02abbc07240144812570d28dd30861000277431cc02954d68dc93b2c8610988f4429cc82a5b46e4d60ee2c84c48c813831aa5037d685de2c54806de2c7681b7a97596b2420),(12,0xf784a6805fac3ea2410bde2bd0208c13eea8c2809294e2c8590002c6a0d0490530490d3a0b68bf9312c8590a693c37f92a407aaa2d143262590b200058b092a410ea9ed112fe0e9a0000534a69642c80014fc8b464a9014d04bc570c78ee2c600162a0686285985c814d03b43bb8add242af2e099a4),(12,0x5fc641082279001b1c801b92437f79704cd2058a2ab07250555a13840c9898430800162c18e6043d07b43cb826690a850841207dc231404ae8abc60),(12,0x2e462c8d16e0005848d85e91cb608f5d0dd0cd0bbc5b8c59392c85648905e91c8ce8cd8979c0b4b148d1640005e0a307582982499291bd0ab45425cc4048cb12a2820d32a7105397f2562f04d434d5548dd54d26589c5330438449089cfae574d3aaf18004b0286e4dca0f2c247c09c13c09408684d637a6e50796123604e09e04a043422b00b0d64),(12,0x1c24c4c218400063cac418e606285eaacbcd451798c1ea10e706116aae905451348543101212b7f1578c80afc790dfc19c9216d2625dcbb8002c2450dfc10c15410e88687e875e77b0c585217f82c9640c8b6170122e91c),(12,0xa996909016e31e4b4b20002c24482f431414c12689e894e05e1bb8294e02abbc0724009024ae1b81ba610c20002c240d0c73038408688de00bf8c814f89e79095bb852ce42a0e6490942a95805facea47060),(12,0xa8620a40372e289590acaa7cbca3464012452010659002fe320848b3c84addc29672151ec2484adfc55e323bda123cf213e29a534b216400058645a3254a8ae8a5e),(12,0x54bfcbc0c8548b08ee2c8000b998903f1d954957db0d575e089662708952d46e1ac1ba590c21312be80399055b68d59ac1dc5909892702706354a145ed1ac1ba590b216129e800140cb45ad005fc640553e0dd7902db785c4e42db78a9c4908db785c5a4)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c19 : Before 768 wire 379 :=
  extendBefore 768 wire 358 96 0xa14100200c004e8040060a38 21 p19 c18 (by decide +kernel)
private def p20 : List (ℕ×ℕ) := [(12,0x11f7702dc4802ed09000b14801216400bf8c84ea7d77a8f79005e2b2005fc640fbc5e6f205b6f0b89c85b6f15389211b6f5ea5c5a4),(12,0x3d7046bc8fd72f9700ec48554b20dd23a4746e95400081e240a9385781398d138004ea7200ac5241e7c56ad2002e7908fbb81c6242a032090001642c8590b200023a5500000003ea09b463111f7732a28ca4),(12,0x1bdc4304847bdcdc148247f1448b9387ea442611698f30ab0009422ce1c8cd2025c4f6120189713d9480a25c4f6b201ad713fa48fd70ad713fbc8348a3d09c2b8534a416729a5702140f5584344214215a),(12,0x3916123a5ccc7a0f0a30650cb08b025567680592c92f6b846b9a73f2492f6b9c6b9a75ce9213a217d5601f8a2060ae1310006e4d620f860ca409c10505da5106e4d521604f0271b556549191b92763b8f6827a02644e4e25600f4b205ae0dd4908d6b8375e4),(12,0x27fae525d6cae3580c49732945e0969166c3a3da3ba39a37a3569facb5c6f3c8588a694d0005cc989611db03d0331990351711db78be9732e663d07845865845812ab4ac06b8ce591fae11ae1f9242744ccb655c25245be2834b23a5ad17087810d19b5da402e82497b5b6b9a7124),(12,0x69147613858c98973294534b182e85e95486882e82eb43fc21c502c523a5344814a1f021e07a0674961f7492d1d0770400d1d48e14922e51704991f4ae1852fc4d8ac96e20217b48e25e3d6d8348ad0971e44c2fa23a5641e13d23148625e27b4821f747ed2ef57c950995064594e),(12,0x18d1200da09009f2c8fd6349cc9200e64900913c8ed61f50640ff095148b148e94d11a5247e08781e81997b87d9ecb45447e048ed738d747ab85247eb3245864),(12,0x1eb8ae4909d6b8b75e402a43207ee568e40492448192bc123b58399242c85849894d29a5c4bbe80c20c27fe7fed0ff58d7572ce58088fe90c0714111d2c23b90982d832851812d26ac3bd87c4e4)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c20 : Before 768 wire 400 :=
  extendBefore 768 wire 379 96 0x88c000c0019889c082b80000 21 p20 c19 (by decide +kernel)
private def p21 : List (ℕ×ℕ) := [(12,0x11923071509491649a8654dc9482b883c09d06c08505ce5560181948031f59032009240b5c51ef2004050c853bad8e9713902b6f61e1c058c9896131e63c7705cc03150343142cda2419dd75e65f5a0),(12,0xc597358a8f822c43c0a695527eb8d6bb13622f201b97144ac8fd630f1247eb0d4bb13602f2003a2902f707c924fdae35ee69d85bc85848e9732c228107d298cc92d8fdd28812b4fd61b97144ac81161e1384f09894830a584b30e0c1ae42f4d2e93da),(12,0x25f2e2d389002b14801f9647eb1879692400b492090333c8eec47a1c10f7623d1a07765fcfa830177294528a696428a8222621a233633b4aed3f5a162e0c8dbd4ba39020),(12,0x22c3c270ac1312c263c989570a5806281a94f852b41eb87f5240b5c173c802486401447212f97492b4e2425f2e2d389095918d948ed605a490c0131262534b7164191a14bd2c9778c8b40128e4),(12,0x7db1008c817b8d6391fadf5c407121106d1b85dc9894c372374bb841c297d0106106d1832624c4001bd1ba6081c618a5d41b683fbc49c8e9b92763b8ed810871a026409696da016cb211ad7147a48fd72b2009e4220be07295254e5c458),(12,0x320462a6e18d2e6474ac96424e17a55225e0920a74c6d045898ae15d2625ccb99312b830606a33206a10a306d14aef1668c864fdc4267213fd62cf7821fac6f0b03eb3ae3d9202fe374de91d29a5f873d03fa07a3a239ed16737a5ccc79db0271fd08b025a61589d6b85f5e4),(12,0xdae08d8900110480348a40274b206594024900792480439e40fdc63272098fab890e24009163800ec34004ab17060),(12,0x5d964b7f59cb9c928af214feb0c8b491f6b95cb94127ef200bf5a4029cf23f5cff5c56712009349c073435a8e0e686bc5725342b613852cb21640005cc9894a1b15486640d44a46c5e)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c21 : Before 768 wire 405 :=
  extendBefore 768 wire 400 96 0x890000000002000000000800 5 p21 c20 (by decide +kernel)
private def p22 : List (ℕ×ℕ) := [(12,0xbdad0a4b1246dea5c11040628989642c85908d01a824829824829d33b45acc2a7753411670e0534ca90016792dfd72f9764a0762425f2e0178900652120006592dfd72b9739251de42572e1456923ed72b9728250de4),(12,0x5427138150a46e110f9eb4582ab8630d60ee2c80013b813831aa40534d6d01e78c1c5833a6b0001641bc9d809c1164a417a6968222c90504b13b35683d3b04ca04840a5ac560352e0d9790144b89ed6427b5856c7921ed624b064),(12,0x411b8465278b7c5c294438bb97711a8b80c410c15410c1e55ada23293d2cadf170f19e341e4b47f81681481287d86fad2f6b954b9b8d4f23eb3ee6e1a03c24ecbb9640008280bc1a5520476c568b210e2a25dcb2163002585f90e82e81a3b87d117a0202d08732bca400f96417f59fba4f1e4),(12,0x15c6e11969e2685c2d8438bb97711a8300c410c15410c1e69d5a370438bb9772c83a40c410c15410c14e9cda232d3d2ca685c01248e12d3c353381512c6e1153d0c0b8668dc23e4e204e2961134e291aa37242cb200045e04f4de0a60926a6d68969e1a99c),(12,0x8955b02e12e78de4600f3c1b22c157372330bb07547404f50281e3874ff4fad1b43728f92b013827844d3da444aac8370dc9b91fe590b20c802741b053049053a79689c90fc6c0cf18c2c1b83c6264bb88d39205a1be0aa0861eb4eed1d03c68f9080168148449c6a429e1a99c),(12,0xed653e1f8642ee4ec6e9843085a82fc4c7315bda02906070289850ce1e1276590c216413205ea7314adad1b92a2590c200041e062a730c09ed1af276590c200045e853986a83683f71541207ee309640bdc693c81f78da190fde7dd62c924),(12,0x409240dfc8b348049a240fdc97048ede7ef361e4951969e5558c2e4a0994da0b86dc8718430859068018b1cc053573688cb4f0d4ce1bc21c610c200045e062c730cae2d007a0925ed62151e4),(12,0xed65d9a425ed7424af1202571582c84ec9d9643084fd425398aeed0543b348057a240fdc612c93feb2f79b349e40fdc612c8ed65ee349e42c8544871642c85d94096000c98c9b41bb8294e4)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c22 : Before 768 wire 421 :=
  extendBefore 768 wire 405 96 0xb83024680002000202020080 16 p22 c21 (by decide +kernel)
private def p23 : List (ℕ×ℕ) := [(12,0x5044961b9282642c0b8610989642c85909001a8248298248ce9c8b4fd600e5909342b62b8348812270b11312625b8b71611dba0b8d438b88edb45709898825a590ad84281ad428ce914842b4ef72897352b7ca4019f8c81bb8294e40692d0d24),(12,0x1b93583b8b21641cc04e0c6a9029d46b41508cce0549c1b8654d612d2c8001178138318298249aa2da22559882e1823583b8bb8004dc04e0c60aa086113512d1e13883b8b200041405a04aa9023b62b40029e487b5892c1905ed624b12476f01104848215b15c),(12,0x7846e9843080011d817b1cc0891656849f70f4104a088545700996720b87886e9843085906b017b1cc0533936819d8ac1f21ba610c200045405ec730c806d193f70b412093ee119a00c85e172704ca5d0dc36e6b0969642ee25809c18c14c10c155b1da),(12,0x1543206ee0a5390acfbac4c2920fac68eb012fd69a4aef006ee0a5390a81c9240e8cdd600114f007dc3d04024fbb3d1a094155058),(12,0x4b4b8b2560a4952e6a1e037078d3b9ef02d029029a97480a349200adbc40ed0118e9e307170a88dd3085906f20d4398aa95a93688c74f1838b85746e9642ee37507a24a069a91a8f68065e5200425905fd624f1e4),(12,0x6acd60ee2ee5dc67013831834834834d4cb51f6f1278f20847b0c81fb8fe39095cb8cb5a423d2e305890954b8b25649ff594bb3d733c80348dc25e7b6996ab80388e06de261120),(12,0x112a9843700a10b06b0d60ee2c85dc70013831a810c156a7da3586b0771642c83cc09c18d52053a9d68aaef23c9002440eae050971386546e9842c82650721cc51579cab42424cce1ac220610b21771ccd92e6281a6a6da9490a54c370d78dd308590549e42ad73014c43c9cda),(12,0x724e222f48a05a608727f48dfcba7ccadc301173cb70b855c9d9642c82650721525157991b45ec9d0ee45e8bc50c67c09421ce5d627fac40ef01f70af140528d60ee2ee26506813831834834957abdb4facfb956680bf10e3583b8bb9641d10310630bf21d1d168df1c41dc5dc0021a02d0250bfaa3087aa168484f8e0)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c23 : Before 768 wire 437 :=
  extendBefore 768 wire 421 96 0xe41831400004004284001000 16 p23 c22 (by decide +kernel)
private def p24 : List (ℕ×ℕ) := [(12,0x70ce20c630861056016979b1ccaa968323634903f71b2b48051b3c486ee35b0a42a84073c81fd67dcab87013a21c610b20a9450062e602995cd53b465bb8d64e01971b4838265cb8da55c386710631772ee3180b4bcc10c15410ea95a),(12,0x53c1f23844a84e37009423071c8918730e0010d0558958748c6814b51b4714e20e23080010901683cd55b00a4d4da3a4374c81860008f00bc0dc19d43c0a4895a3a4448c398730822c0bc684655c222736d1d3388388c218410005a0f2732e11157d68e59d347c8940b42240a4a7520fb597f9571e41971b4838265cb8da55c),(12,0x1fbbb58666908a9e1a85c0390ac1ce1ba640c383441613606e0ce2561d649ad1fbbb586669053c350b844a86e670e10f830e6101a20811b1957088b6597fb4734f18913080d10402b87f8d0888b6597fb4708e9a5642e05a1121a65fe91851ba448c218430ae10d0b1c566d1c31ba610c21841aa05ee638444e75a),(12,0xc88dd1ba64cc9990037136792cb67d56b46486e9e311a640c901b84d8d291e81ba0eb47386e9903206405304d81b83381b91e9cfb44ff5846781f59d14cd018f1f074c4898731e06e236d9a25606e56ad0244b2382597134ae1ce3c6300c59900ea0ae34a47606e0ceb02d1c43da968fb02b8b9814910a4730f18c630e6403a82b87f8d181b833abfb401f924),(12,0xe71d911a62cc58b70574132f91ff41faaf68e79cf11a61c19a1c0570f50e91a34150476836f0c4320092390322c9241dac333484bdac33448ed60ca790bc8f81f0640c797913b0490670372b513b68494b89a59009bf16c300d222e89c),(12,0x1bb8860a476b0893c85ec7c0f832061cbf91682481b833d5bd5ab417b8ea390bdc4906590e79cf17462c0021e0574250370510d333417f1dc30112fe3c8e002647b23864c6e8dd332638c681b8896458508eacda39e3e4c998e31c22826cd050847fd08560da39e7645e98b31c20c15d04d07c7fd086ac5a),(12,0x732c81b7862190484a8e427dec311c03bb0ccb012f76199e097bb19c3405fc20c901ce39e2e8c81901140ae84a0ce06e0cf572d13eeb0c4920ed6199a425ed619a24),(12,0xe21f4152590bb8c502d2b90530430552b768e21f445e4b47681684381287dac2ac03575923ede24f1e4108d846400547213eeb130a483b58d1da425ed625789001d1481f6b0ab8f207ee17824)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c24 : Before 768 wire 451 :=
  extendBefore 768 wire 437 96 0xe0010000000a20e003030000 14 p24 c23 (by decide +kernel)
private def p25 : List (ℕ×ℕ) := [(12,0x440b0b8444b603844a81e370d910e2dc5b8bb8ee031043ac5043055ac368d91bd1d2590bb8ce0271fd19d043055ac168c39bd1525bc48a140271fd6d36d10ffabf68d610e2c8590b211b03192a40a612ed0953e3831808951c29b8000818386374bb9772ee3f00bc10c15410c156af5a3a6374bb9772ee3b00bc10c15410c156aeda),(12,0x4bdacbdd9c8920cf2902c1bb3e89c4f08168438449d0a46c8fa0a92c8234e081695c82982487ad64b43770549c0dbc4c224000c960a4932d347804b3e0d85c38878c4c9642ee3980b437d40860ab58ed1c43c683c9691e02d0290250fb3835848049e0),(12,0x21898388374bb97730e3ac0bc20c20db5c446b55a386374bb97c3083a80bc20eb4eb44446b3da22a78ccc5c390374bb97711a7840bc10c15410eb35b55a7eb0392c836745a0b35571dada5da08f20ca2767d1179d90e702f0873565ac4bdac68b124ffac6a22c8ed62151e4),(12,0xddc4b2148fd65ee068e406899d9c1a45541385d4871bd1d2590ba0af8188fe8ce8798afb46148710e2dc5b8c217c825b6cb6cb449b0b4150b46e1153c2b0b802595837a3e0bb97711a74446c10c15410c1e6b5da39e374bb97711a76826c10c15410c3d411da346374bb97c1c46b161c10c154aec1e4815a),(12,0x1dada5c734486406e9122f85dcc781b88e8c20c8ac19da1b4448f1a3e3e880a05e052112b12b1af3c6264be09139205a1be0ab5b61ff5b2d07ee299e476b13689200be090a89ac2900630c8ed65ee9a584723b797ba650e434e6f45496f1227d009c7f5b4db443fdb6da),(12,0x13feb19e8f213eeb1a7a481fb882090ddc4f0521936f11c3207dc711c03971ccf01ef07d2c0704f18cc2ee6404501687582a81b833d6fb4faccb8f2680c38f83d6264bb9870e911badd0550e918d68e2a034ac78c15c34c22415d2),(12,0x146460e78dd31c638cc8a009b1614232591613a568e60f9316638cc88a09bae5423259161ae368e69f806862c469f00570eb6dd41f1a52ff68e70dd31662cc80b009b03705103723dae168e79f812c61cc808d0570eb1a30370670f56a5ed652edf5e4f21b51ba610c20913ac55ac708887f934b52a2a79556662e006a69003d448037964),(12,0x567a5c6ea500246f22e090b4e0dc366374c819011a71080419c0dc8f562eb9da01dcd20d2e39a24026cb24bdad0b7d1e417793a4809e971ba94036f27c3036f5ee508e0)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c25 : Before 768 wire 462 :=
  extendBefore 768 wire 451 96 0xc8001c000c00001000280000 11 p25 c24 (by decide +kernel)
private def p26 : List (ℕ×ℕ) := [(12,0x39149076b1a3b484bdac4af1207dac2ae3c81fb8e4c2495bb855429036f1b78c81bb8e54e401cba48038f69097b58e362497b5a16fae6de4),(12,0x1821f03e0c3986304d5609232ae1ff40168121185c29242323825970940e1e23c6244c598b12a0ae1fe47606e4775d6d1e83c68591002b844844b45a4788f189130e61c4e82b87f8958748d1d74b47488918430e61c458178958c68748959cdb425bbb5f1527047dbc49e3c8211c38c81bb82a4e4),(12,0x3a878c4898b0667ec15c3fdb74be4696bc5a3b678d15219057089173095483771ca9c80199240dbc6dad23b5a16fa3c836f0d43036f52e128203c2374c819031626026c0dc19c0dc8eebbda3c6374c819030e26826c19c0dc19c68ebb5a0dbc21348ed65fe169e4),(12,0x218640ddc72a72009e49076b1b8b484bdac71b124bdacfddbe8f21153c450b87546e9903200ccfe04d83381b833d79b6ab44fbac6db124bdaccb7d1e43ef3fd61a92019e22858),(12,0x3b58dc5a425ed638d8925ed637d1e4a492f76f60487b4e788d3200011402b87a81b833953a0cb41bb8e54e40bbc6d69206de36d691dacbfdbe8f214923731729242b7701c3da73c469900008a015c3d473501ca9d065a),(12,0x73c6e9903206405284d81b83381b833d7eb4740f6a414060ae2e62e75f6913ef636d7825eecab7d1a00c8dccdc3205bb88e18e1ba7b44898b31a06e1375f35ee32b5ead4addc2aa14802f96401b43206ee3953909f758dbd24),(12,0x6de36f19049bbb7f72a7206de36f1903771ca9c80922c920ed637169097b58e362497b58df4790dfc24c52015cca881c1285bd8b236f52e46820),(12,0x1c094800e9648fb7893c790420f8640ddc1527213eeb130a483b58d1da425ed62578903ed61571e40204124addc2aa148051964)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c26 : Before 768 wire 463 :=
  extendBefore 768 wire 462 96 0x800000000000000000000000 1 p26 c25 (by decide +kernel)
private def p27 : List (ℕ×ℕ) := [(12,0x250495e42103fe2400d984801cd29004e2b200bdc64028be4e40193a48032b690a89bc7908fbb816e24073ad5424),(12,0x284668bc9574aa11e0d618e056b26b12f1ba5e4bc9ac2ae47e4f03584b8d3b4000b20dd2f255cd61440009e09742c8bc000b20dd2f254d7a0004f2c79d3b400ef38007b8900741eab0112a5947ab412a314af8038908dfb8035e495084c086240b009da4),(12,0x2ec5e46e8dd3586b3c40730d70a16e1680a0f1580281f9a0000374b20dd2f255d0988002780ac86de03dec52ef00bdc29040190ac300dec2d1c014a866480000dd1ba4c4c095747d80d5c404dc0adb7de027b85e570981312f25e4ab957c41654194864195a),(12,0x15c704b7d86216002adc2f3c04dc988dd1ba4c4ab95786035710599597797d9114cb01772f24c46e9ac2afe861012e482d019eee17d670ab1311ba668d6157861011e12f5fed0096270000dd1ba374989545ca1ab80d5c40adc6a5e0003746e8dd1ba6a172901cc80e681e51a97a505a098),(12,0x1286704e1031ba374b20dd35855c42001012e756f0002c85906e9573585640001025d0b3af0141ead000c67806ee0f30800910ac3000ca270821641ba374989572ae0006ae21602b36f1032c83746e8dd35855c002039a025ceade0289e0805f624860),(12,0x3746e8dd1ba6040030c108420cf0cf3121c40006e99a276580002ef07b402c8dc8ba99685e3143746e8dd2c8340d620429280e567de0fec853c8157ec3b9121772f25e46e96400055c1343df4000ee920bc02292001c4b0050b28d0014332f00bdc1e610013239860),(12,0x3746e8dd1ba590001ac2fa21084000228a1ad1cc04d8645f72642c80531e3c82bf910500002c8590b18d060c00002cc0e441da5f70972c8000b2133266590002d30004b4003180bcdee126790001312f2374b000063437a19218621221260b57829fd9163902a468e0),(12,0x542ecf2462ca38a6ede01bec85448052824029c32010b12c84986e8dd2664ccb20002ae21096896800b4a547107ee63c790221792702a548dc31c3746e8dd3080012c2042730c75af1703344ecb20004b02b60b2a91ac0da)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c27 : Before 768 wire 495 :=
  extendBefore 768 wire 463 96 0xc288c0762650149101f8f000 32 p27 c26 (by decide +kernel)
private def p28 : List (ℕ×ℕ) := [(12,0x7d71d98f20dae06a247eb7d703c921601ba3746e979262580424af491430c324424425e0003746e8dd2f26b122839901cc80d6082cc2f0002f25e4bc95747fef7bc05760ad01474e7203478e92000259108f6c690c857b60b5e407baf2da4),(12,0x374989311ba6b11c86ae21840209febc2be0e99c009c4e00029a3746e90e3589000f40cc91c2440c4106c2de1a0464700014d21c690e223e03d033031093336fb4445f1be038854d99c34ec05a4e265a748af14d1ba3746e9ac22607a066807b408995fbc364c799a356952c26c1c23c4856a5630e4ec9d9ac4b0809940209d7ac3eb83c5a4),(12,0xb293b3346b10d8e0981a023c104c5da2ce5906e99a35844d524047889ad5b43eb8edc241f5c31248fae076690000dd2624c4989564761ab8862029a20af3f5aab8ebe2400cc0e118330b84c4988dd1ba4c4989831ed10a94b11b0f78b09311ba374989312a676221161d86961b3abc01691c),(12,0x1d6374b20dd356935000204856bda1f5c1eaf20086891fadf5c55248504b20dd1ba4c49894000054a0728bbbd180fe23809619c0689a270001641ba374871ac452a9123848818820ad6bc000b20dd3487112c2a480933011b40d11cae0003083746e8dd3568edcc403da0484415e),(12,0x2624c46e99a1ba59073c308059000975e0005e4bc8dd2c60016787b87be8174174cdc6f0dd1ba5e4bc8dd2c84505a0f7d00058af003259005d348fae1651e41f5c333120bae0f3091fadf5c632485046e8dd2c84c498940177100140e517778322f95c0004c4989641ba6b0d95280020104c85e),(12,0x29ab7a6f20dee3a8247eb0872c8374bc8dd2664ccb2104d684b44b4005b37a5fd67eef67aef20fd6399e40a07722417dc750481feb0442c8fd60f26906e8dd2625e46e9642b8b6237a19218600042bcfd6b2e0da24),(12,0x280d4690c859f02d79008534854264f246287147800a6c4080000dd2ca590b08005f4203b03b00b8986bde02351201220903fd62b85903f7356f5de40ff58ae164),(12,0xe12f25e4dc276f781ac52d6d560283e52402dcb20001ba3746e9641ba4748e8ef108400103c48dcb30f6e0496908dfb83ede4000374b20dd1ba3748e91d1de200080e640f12372cc0605c0225200161900a3a7390071248051964)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c28 : Before 768 wire 513 :=
  extendBefore 768 wire 495 96 0xc1000010220488845101a100 18 p28 c27 (by decide +kernel)
private def p29 : List (ℕ×ℕ) := [(12,0x14092b0053a089a000b619d9c00340e14a1ba374bc91d23a52881b3a207890f5de02812270830dd1ba5e4b096120da0d9d0268cb92c5de08900498000c6c0de1ba4c4c091d4ee4c404dc16d97da2344802ac0e8262374bc11d4ed0c22c5416ec4da),(12,0x4bed856490001641ba37498931262540000d5c43007eb6f11302c83746e8dd372474002039a038c195e1a3bf0a4250f54641f5c192483eb836590cbeb83a79253652db5aaf00002c84ec6e93123a8de4a0d5c40ac6c65e0005906e93b2c2475038005921460ca0b64f2f0002c83746e8dd370938002039a052cb1de),(12,0x1c9a40a0e71e40d344ef124b08d78a0481f778a140036c2605a0dd2c8374dca762000804fb1b68961054f211fd707dc480148241a3bf0a4250f5464),(12,0x24924015cb22114c3486637eea60b6f2009e690a8289e49c98c564a1c5e0951ef7350458908dfb8115e423bee045890001641ba5e46e96400047474801ad0001e24305981a0b964),(12,0x398247eb3d77be315247eb3d77be2484506e8dd2f26b107101cc80d608363ad003e4e001949000fd16023740ced0158d90e219de0068125601b1ba261f6d000ffce4),(12,0x2ee3746e8dd3888bc15410cc1f805e608778001642763746e9ac3f925201ed008267af0002c8374cd13b1dc7f400059404c812891bc35fac5f6b215776419a02c19454daeb384b8b213b3346b077494808f0635b969fadf5df88c924951f57790438907d7024b48fae0987908f6b810e24),(12,0x3eb932892bdd615712487d5855c6900bab9362902c7b78dbc2030a6106e8dd1ba374c23982108eccacde0006106e9b43a6865cc0ab02d089b216a3446b60380fbc270684891c000590919a438884952b1f09331f7b44688d659c),(12,0x3f58bed641d5cb93c92b31fd76a6f36240005909d99a37283e4a404782799a2b05906e8dd1ba4ecb980021082fd6ede0204523f58fc44923fae07f1a40224320eee458e41fac5f6b20fae469e4)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c29 : Before 768 wire 534 :=
  extendBefore 768 wire 513 96 0x9c00c002c081000040603f10 21 p29 c28 (by decide +kernel)
private def p30 : List (ℕ×ℕ) := [(12,0x971642766689d95f92900b23be2ead0d7eb17dac83bb20fb405ef718a54de6bc0fd63f11248feb81ec6900010c810ac3907eb17dac83ab90a5e42775c7f5d2bbcd8907eb85709ce4),(12,0x6c720fd62fb5907eb074f2018feb8f3624af770ab87043eb855c5802118300513084080c11841ba3746e9d3122e6183f00bdb36c8de2c85909d8dd1ba374b38142108434435e1fac5f6b20ed6061e4),(12,0x836b20503d3481ef1ce340038c0608c3860a8b0041d7908feb83ee2402128480078a47eb1f889247f5c0fe34800a864),(12,0x1287fa520105c64029064e4011c9200a2591089bc690cc6fdd3785b79004b348544de3c92a3dee7a08b120fd63f7790bfd71df77f611624),(12,0x9b8dd2c8590001ac2f24000014279f64af03ba1d168070ec9dd3a2f011bce01b580d0ea9c73a2f00281fe72005852401cfac803a3690074af21081ff1200ff424),(12,0x119ee01b480a510edb412a51c336ef008471248111d4b214f3f063bc803ea24049c05e121bbec727e7242a8c809380bc241bec771495edb7e72f660e24),(12,0x127017848426bc16a32034e0b359002498a41a3ce167490024a9a00304346f00184ff0d2ac03dcc206d2da4c4c20f773092e0e6595bc384b20d02ae4c4c18e192aca600e20fe84ef0648d34234040cb20d02ae55c6814c92880c0fc80ec9c45de),(12,0x6c9c09a721efb9f972690c79ac11a610c2131000b7b666c7329662f52a5944282c5c03cf0268b05f8d60002c846d2c013822c9565f65ad004ad248fb67ce181590980dd358000c21632c231680457302cc62de23a374d60002c8340681571eb4022c942da69a3d7114faf0edbc81ae86de24)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c30 : Before 768 wire 549 :=
  extendBefore 768 wire 534 96 0x8a3000b14041000100004800 15 p30 c29 (by decide +kernel)
private def p31 : List (ℕ×ℕ) := [(12,0x113c84279c30e924fb7c324e8dd0f848fb709e70c3a484b09898b0005dcbb12c6e70352390430551c36e778739312ae340bb9641ce4ba07e4060d2a912ebc26d0614e0ac18d0dc16c4c4ab8d02c8590958cd81f901aa4a19b78088a5207ce4474903e789260564),(12,0x1f1c95fdb0c58d2010270c852c989570005908986d29436207e7772505d8948d8c401084f201eeb11ca493edfa49fa3748a1213126262c001642261b498500d48e64a0bb18ba455fdb0c58d2002e191f6c044f214b29a55c001642c85286c4376cdc4a6cd44a46c5e),(12,0x10886f12024e02f09084ff860c640014f20040b148340c492004332404821c1160177b1fe91c18169800308610988f50ed639806b672d0e126255c6816430638509c0fc80d40e20fe84ef0fb606964),(12,0x21d9480921fa4804435900473c8026a243224e02f0900ce6893460032435a2e0648a35ed2cdc049c05e12109ff0c18c82edb7e728260e24),(12,0x1cfc733c86efb84c9565120e1c32463b380eefc3b6f203dbf0edc4809380bc242136e0b5290a7dd8f056427d761711900f5d85c5e42f5d86748907fb709bf3165a5a4),(12,0x10e5900893c84edb8456d5d124284ea87312128a1cb792142ebfa1ec484679c036b200fa792bdf70992c41892156ab68eec480521fa48038964),(12,0x2b5613cea1540b48425fc11a92109bf046ac80ecfc11af2191e9f8236240319a19118292431413222e018270089c80641c022d200be19007b148041924),(12,0x2ec7253dbcd2951a4ad51498d2024e27b0900c9389ece40524e27b69016f13f8c806d9c4fe9203b2f13fbc80548249491ca1c3908f938a0ce4)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c31 : Before 768 wire 557 :=
  extendBefore 768 wire 549 96 0x8006d0000000020000000010 8 p31 c30 (by decide +kernel)
private def p32 : List (ℕ×ℕ) := [(12,0x11a3097d6bb0d1709c97836464212fe30949048069e4952960abb78012713d84864324e27b3900891578c15ab2ff6266e1088ab12011642495f78e533164e4),(12,0x1b7c4856090291643084c498931268a732d06cfecf6cede8f7b84b7572c34a0006512197e705c120048380122af180ac1189a404fb61f51a01af9d518100002c8590a611d5a00920a6092d7a21e7ded3afbf3aa5024),(12,0x1d8e400fcd2016ef1e08c95ab18ac8d799c03778f0464af7dc25bd918dd4900153480a5bc5ba321097f184a48427fc632b200527925dde2db224),(12,0x1bbc5b0c84a4aa975a48000b21641ba474dc986000040e32cb5bf7884b78c8464212fe1fb49032259643209a7902fe70a5bc14fb729291d748c017b9c9c52e241cd2258d043ed8934eabc60),(12,0x6df0733c93a73255f6ce1a84da8a712059ef046ac80029e41b9c86312008e0900611c80861a41bbc7823257bec92dec8d47a4802c9a4),(12,0x2278480e2279c81a227b4803e864270f62901c3e9242d0ee590343e9e4276dc22b6ee89008ae5200e249034ff839564),(12,0x413932380cd0dd2624c43696d29c8c430b9ab96b92f12b2765e4ab9572e857e18607e77607eb8ed19a276584ab95723a80a30655c55c35c16837ec77234004139323806c0dd1ba374d616d2f2262807b4089c0edde0ed11524570dd1ba5e4ab9572e42168818243b57a142742016240d0085e421008624),(12,0x88598240274b50c006c8ed45c0c45dd86e1271ba5e4d61573026ee406b0971a7b4568368dd1ba55cab979366407325a1863835966bc442b43201bf63b52803047773e4800ddd8ed4a442449f2c93f763b11e0)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c32 : Before 768 wire 572 :=
  extendBefore 768 wire 557 96 0xe017be000400200000000000 15 p32 c31 (by decide +kernel)
private def p33 : List (ℕ×ℕ) := [(12,0x1ba5e4bc9573584bc1cc9ef04ba2d25e000374bc9792acb701cc9ef0a6b74b4091e3a4804014b200165805a0dd1ba590b20002ae5d042000018245d1880dd1e4b4006c8f25e01685946e8dd2c8000ab97303b03b10001824b47887bb231b48f7611dde4180374b20dd2ae55cba880020609173de),(12,0x2f25e46e8dd1ba5908a07be842002d45e006cf2004234483d38ea4247db7af1d58c840cb20dd2f2374b21030035a00045de9c907c04025eb83a480bb0dd1ba5e49916418442450c3b4f002d35e2ec3746e9793586b080e64b4b0a16e1687a7054123edbd7bf7064),(12,0x259c433403748710e21c6b08993b101884881888988c89e440690d62910930270413bf4809671f2b403c08710e1ba710899416eb03109102f0775dd6eb78001843081b48993a47ec73176c39d76479de02139194dc26e4eccd1ac2264d8ef5011e2263c628ad0001ba4ec9d9a860c0f6809940f2883b40409c8ca720d31ba3746e93b22644c9b0a2aeb85daeaae985d8f18a2c425eb8ed420),(12,0x3a2b8605ee0b2480001842205448830c731b2497cf1490da9c12ae8a7cad00001ba3749d9133888d500f6809907702db53780013b1ba3749d0cc60c132807b40cf8a6883bc01a9241e9c3734835f8768900272329c8455fc3d0c8020920),(12,0x1823427118d013af19ad5d232f092000c20dd35871118398804102d5e7686af19c323edbd38d6590a513b1ba438871841fe782204b04b7306ade0be3e54600015121c360e230625f031091b553083b40009d99a358710de04ca023c1040b415da1eb86e5800a2a9e000b9194a0),(12,0x2244ec6e93126258c8908c8a940b90b35e979e9c224f20002624c46e9a8635886103ca16ad00a629012329241e9c37348f5e0e2890bf2a3985c02886450171d40a1883346b0d6187b5b08f0455e5b59581e3a810),(12,0x3749d9612621b5752f7964851c300ee3cef0001ba374989611a0b9701ab8805181c8d4bc01a924077b642d6907db23d12004e465390224a9647db57f0f4320ff1ba374a694d2c85286ac522d19286ade0259c9134035c8710e2626488993807db61075035b5fb5d07d7916192320accf0c22d7b57ad2),(12,0x9c8ca7201665903df2d4323ed953d787911e1792d8b817d4084f14b552000374a694d3083751488184185cc02f1e9785af2b4323ed9539227908010e21c4c4989832000960974a03883faf9bc000c2131324710fb39806adda05b6c6d1352763749893130833846454a398be2f00791945c)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c33 : Before 768 wire 607 :=
  extendBefore 768 wire 572 96 0x8cb709e1944002025b5602e1 35 p33 c32 (by decide +kernel)
private def p34 : List (ℕ×ℕ) := [(12,0x1e9c91ed23f3c3b6c85b1200791945c2a579274dc00061087151224c31cc03125f3f124368094ab23d38039e40004cc999312aec4dbbed95bbe005623ed012bca41f9c962920fce4b36907db97b2d624),(12,0x35ebc2b2c80006e8dd2624c4b20dd34821528002024e20bf09cae0002624c46e9ac3585ab10c2011516cef1883346b0d61872cb08f0455f72d75800d0c92fdb1f48b23d3928c790092e52002e4902a724eac93fdb2a796f255e4),(12,0x34a4386e8dd3084c46f818884e601adb7bc81cda1c43243c00b40b5bb422edb5604872160d08dd1ba4ec89a58403da02641dd80da0f3872380304bfbe306032a668d61132c22cadac23c44c7ec96eda5a00d44a18e1ba438daad34048818b009d6ac6746e8dd3aeb4d00f605e1dabfeb158276668d60d02b05b6808f1012db1eb68978dd1ba3749d8d01a0580b657f57ed7e4a2c5b46e4b662),(12,0x81cd210e3085343b849818b9807b6eed057e289e43df222b8243724386e8dd30853457818884e601edbabc04b38a6380a490e21c374e20b22925be06212205e28e5be5bef1a13487357781384984adb9a439c7ca0c2083687103694d18e05a05a0ee06607a2f6d0d0492c06606e90e21c610988bb4025825b9806b6e2f0d55e229e0),(12,0x2468de1800711384c4989311ba374c1931a0f68840e20ff478891312623749d9632245ba3da2105985c96ebc3f4989311ba6b0681496f186102036f2de2f0443f1481f38864903a70e4720844d0c802e9649fed97fcb71e41ad392541c),(12,0xdd2c8374d61ac3162001008ac1ac16f3ed8448642f2374b20dd1ba59094b04800200181de9fedbd7c851640a0483338000989641ba6a972d00040da8d4b46306e9641ba6b0d5a0000d7249605680248b89002504801786497ed8fa459008369e4),(12,0xfce509247db7e71e7ac834c6e99a1ba610c18d3145402c9e483883f8a2bc0006e99a1ba5906827907b402cc940736f6f19a334374b21642502b60b2002983da0244b480409e4025512157a789a3cc240234123ed9160649fedbd7c85164),(12,0x2ef27c30090a3cd382952ad1a7c6e13fdb1fbc48342bc12010b10c040c6e9791ba590b2103117d6800008bbc0006e9791ba590b20dd2521b3ad000041e3c53fdb1fd8320bf6c7be3481fdb1fc8f207b64f8a4)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c34 : Before 768 wire 629 :=
  extendBefore 768 wire 607 96 0xb600c0a20d00000213e90000 22 p34 c33 (by decide +kernel)
private def p35 : List (ℕ×ℕ) := [(12,0x65f6c0f3c8f9c5f6c4aef000f2328b0000c21843081a586398e61f8921b42f8b293b1ba610c20be1c1303131ccb7f79f6db9c7a292000e370641651ba374c216426407607627314796f09b2ca3749d9642c84840ec0ec4a92adf5e9491ef81052493845827247f33a5e0),(12,0x1d7d31534769003c8ca2e0001ba374b21630dac4c429282e41dc47de179c7a2921ed84ad590cd0dd2ca61cb213a401db6bb15702d01395e40080a890c913409000d1483738f452429fb604964),(12,0x240948091e3a4804dd590023348247b63c81a686ee243a44d02497ed8fc41929049aa3c80148a4179c7a2920fce16964),(12,0x444f148076ec75ab253eec8e63481dbb1d891214dbb2358c884bf6646d79008272329c05bc6e9792621b4b69311250c386092e024af13df63b54827bec7723c148209e33c65380538dd2f25e4ab9571ba5c24135206090b85e),(12,0x26a3746e8dd3586b06e85c901cc35c28435c2e5e008ed45c034475a6e0dd2f2374989572ac3c35ac42e26e1ee15e1eec493c92824e3224220be0905ee308a003bec75a90520998e62c0182f3bb175ece0622f25e4ab9ac355ef7825c09ee0da),(12,0xbf13b276374c200035881191398142c2ef0104e4653806e99a276590369ac1a480595481dd8541ede25a3746e8dd2c8000d612d408400022a184e2008f25e026c374bc8dd2c8000ab8dd1efd68000c120f7c4f760de69007d2b86a92fb7b33803a99c0c3bd05c9c3c30dc),(12,0x8eef216a404ec6e8dd1ba610001572a97222139842a42771f115b1ba374b20d02ae5845e452510181fdc6bc04274d20d71ba4c4989640006b06d9294000284f3d86e202132890951311ba374b2000356376021000492c3279b11d7f31e6a4814234b000b91949c67c93e0b8000cd0dd3081b4e21d515b0597301dc0b6e2de),(12,0x9fed8fa4692504826448012a4320bf65592402c4b2010272329c83746e8dd1ba6103696d25ec422139850e34e47f121a7ed929de40209c8ca7017a1ba4ecb206d2da4c45044a9125c0505e1ba6686e9641a055c91201664a61f61d0db783a518e0)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c35 : Before 768 wire 657 :=
  extendBefore 768 wire 629 96 0x82f1a8bfe010039800000024 28 p35 c34 (by decide +kernel)
private def p36 : List (ℕ×ℕ) := [(12,0xf348140bdb1e43591928f00c72f2374b216400055863026e8000313b12b11c401283bc86efb19291200020900a018a40c11ec8d24a0bf3c137af120a41ba3746e9640006b0db104200011409ee4e20a43454a4),(12,0x52091fd64009cd23f385947905bf6fcf174ccc483f383d5e4177d91748907e71db8483f38f9d247e71f58d23edab3be975f1201478e920140d64),(12,0x2c83746e8dd38834cb780c1f805e0ee5760783decf3bed99a7007f6c7e32fd6400ec124ff6c9c22c91fdb6a77bef86249fed93845925fb63f91e48fedbd3bdf2240006686e8dd34ec18c2500f686db10768123f76804d290b3ade0),(12,0x2a83746e90e21c60caa0548812c12c1c41fc2a5e7db0593c85508710e1ba374c19540a91f31081c41fc2a5e1eec4714817389a491f6ce9c512c858c6e8dd1f23e4c796305d1214a1481b95a82ebc4a6898d1440e3e06e9cf4ac237c20130b3ac091242a1ff3684487c24402d0ab4051f7b9559019b439a9f40b40b4834fb52),(12,0x860903fb63f1164024d51e4019c32045941481e71f0ac037b265bc0becf395399a70044451481f3933d240e9c99a723ed82e964),(12,0x1e9e37b7124aed20f9c87340f9e57ec4beb00001ba6106e9a963427310dea16ad0002765906e9a95b825490deadd2d0dd1ba5906e93b2ee550400081a41a4b15e12347b0c003e89c276374b20dd1ba610a3880013985c6f13b1ba5906e93b2c8426e640012a572ef13b1ba5906e9ac1a04b0f44004080b79b79bc020a24),(12,0xdd1ba5e46e9642c84a45ad00006297802199a401e4f213d6c2b644804c8240fed8fd45923fb6f4efd5f9c481fdb1fa8b2004830c8112345212fdb1fc920f4e439e4),(12,0x5e72ac9207b76e68eb20bce5592402d4b207f6d49d7d275a40204e4653906e8dd1ba4ecb286d2265284211818e085d9e08d5c4763fb6427291edbe72ac9013b334374b29862c8805903b70ffa9a01e4651600019a1ba59089b1315b0599281dc47da)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c36 : Before 768 wire 673 :=
  extendBefore 768 wire 657 96 0xa12e00068000a00002802100 16 p36 c35 (by decide +kernel)
private def p37 : List (ℕ×ℕ) := [(12,0x29294805274900a6eb205351a41f6ca72f2000e0905fb63f11a48fedbf3bf17af120bf6c7e23491fdb1f8912014f4640a834fca4),(12,0x740ac1014a1ba3748e91d2f252880e642e5f10f5de0ec750e00a8421709d50844e03aa1091c2363749891d23a6048eeb10131137137b9d788e97923a474bc9b8f7ae6c31c1acf55a0003746e97923a474bc91b1089e2e5f10f4e21b43746e8dd1ba4748e9791084220fa826b15c40609c02272013bc64),(12,0x21fb64d17925ddefb6b6c890ae1641ba3749893124aa9085e6e845e6e7de0083a4900352c801c9a40003746e9642c80008e9791d22100001f504dd182cc4f083e7927667462897a240883e69022179e49d57a78a30c624),(12,0x16cd23cf9f3c5d862f212bef202bc837390c624013c121bfac9f61c8377916c641afd704e08a486feb27d8720dde45b1907e7206a483f3903d64),(12,0x25248131216f7c9fe048342638c806374822d010a69a185c0f7c633c83d7901624090e1c8fb6f5f214190001641ba5e48e9b92e20013c1c68ba3787c9792f2374b18dd1f240f7d02e82e918b5e04902d64),(12,0xfce049691f9c80e3c847b9c087123edd67be5fd2401045200c2490683d9643a45d1602a762e8d01032f2374b21641ba40c9a0000462f7806d348ebe45d1e4),(12,0x6946250cc0dd21c6e562a02440c413ee95636a690f1ac5027093029631487db1fbbc8fb73a42cca24023cb22125c34864254f20a0be78bb0c5e023ece043890d349d60494831be7a4700ce4),(12,0x4ed2b1a02a4469e2e1e3368374c217712405a156e602a9ecb435d394e080db0dd1ba4ecb216411c8109525319bc3ce5381c23f394e3700ad2386dc6e90e372264bb8964048818a0d834834b63bc152a4ce1b621c374f18992ee1b40c42440bc37c1a41a6ea5e3c66d0f18992ee1dc0b40b437c1a41a6e9da)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c37 : Before 768 wire 696 :=
  extendBefore 768 wire 673 96 0x9c09581d4182000000d0e000 23 p37 c36 (by decide +kernel)
private def p38 : List (ℕ×ℕ) := [(12,0x8550ab86e066855c572146842038110344e1831ba3746e8dd30e60c1c44215d583883fbc5a06e9b4224610b937b8178558d09ccb7bb45946e8dd1ba4ecb216603b1084a157157783bf2b4948212b6a484ff6c96ad20d3a72b384804a5b5bd20),(12,0x9fed92ac591b6cf9c293c8560871a4276590ac052818817a8294295a3e63746e93b1dc8b00bf860e1ce04b762d15c1ba3746e9ac1dc5d2ebd00f680630bfbad783fb63f116487ed8fc47900090c8fb7380714800589c068d1d1c0310bd9c),(12,0x1701f06f06e9902e05ea23613606e0ce5ead1bf04104083ce29cf11a5dc2d02b82b87a82182addeb4f6cdf87a180bc8dd38a374c817913b09b20103706713b68738723610a9c539e2e8bb827057057425bbbbb9bb769091c53b294415c15d026ed522d8374da11230c5b1be40bc2ac6847fdbe5a25347124a1f11ba3e8e9a6602fe5d9844908ac7be56b024),(12,0x4ff6c96ad201fdb217c4834010123ed94b4591f6ca563c816b7c6b232193a70d47213f7638b2807b61b9207b6092580ba0dd3683e0c81740f302f42b0370670f369ed8229a0),(12,0x730c8fb73874c229253673398c52004a3903fb63f1164024d51e4020c6190483a0601a1922fb580a912a732d9c1eec27148018924),(12,0x4edb9c56eb0c4805656908957c7909c55d89007104803d8e40fed8fc45900935479008d690324a95d67138a00fed8fc45921fb63f11e4),(12,0x45f69008c2f21081ff120150c2427150ce402ad8c84e2ac948056349008d2c8fb61226906e8dd1ba590b216427c210000031abc3ed94e5e4),(12,0xd23a8123ed91cc1900ded8ed4a40691a5649ded8ec479097ed952e243a7b646b692b0423cf58ca90018a8a9006ad18ff3c5600703fd240710d564)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c38 : Before 768 wire 704 :=
  extendBefore 768 wire 696 96 0x80a102004000000000004020 8 p38 c37 (by decide +kernel)
private def p39 : List (ℕ×ℕ) := [(12,0xac108f19e32a40042d018c6b0004afa72010032c958a522c056241b4006245bc109a4d90200cd26c83012687d7c859aeb00fb6463691f6c8f35fde4),(12,0x3ef64fd890a8138240274940c01b4bc9572ae3746e9b3f1030480e682cd79dec08c321101ba5e4ab9571ba440577440c120ae8aebc150647202b7b1d6b495f7b2398f215b7b235948147ef73dea5c4852fd8ed560),(12,0x219a40c1047a3f195240b5fbba3b29e240c12898f201feb1e6ac8210ccd21d0ff5943624023919520022492630102308610369ac1ba4058e603b86bddf8bebc18211e85c654803ef65011e4),(12,0x7fac7931200a609008a20642224551c80006e8dd2c84c4988dd348210010c2024e20003746e9640006b0cd19d1080004508f08fbc18808278649c1a09d112800411c94fbb1f48f201825172900dfd946564),(12,0x3bbb216b4875eec94f12560847a37195207c72518f210c2198a429df63cd390ac1284b48f9f4efb943436240082a5900313480417cf21a08664b48de0),(12,0x2835a2ed05780a77d8f26240214120120c0c845f3e62cc3590084086494dacfa689a400389641c12098f200ee290adfd9464e4ac1047a3f19524),(12,0x12b2c8374d60d02c62d952408085985c8cdbc4427c124a0997be0c0154bc8dd2c85906e9b104dd000045e2bd2fbb1ef83253eeca723493fbb1fc912018550cc520d2339c280cd0dd1ba6b06816419a807b4080aa5786f158247b69008469e4),(12,0x4a0ceabf549a300beec7ea34806094c4a42254ad1c84e094bd200095e780ac7f9895da01c10abcb9170949641ba374c2184164a9098e61edbc14094e78094112fab804272a7194dc)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c39 : Before 768 wire 725 :=
  extendBefore 768 wire 704 96 0xc88c02900009180001240e30 21 p39 c38 (by decide +kernel)
private def p40 : List (ℕ×ℕ) := [(12,0x47232a482fbb5efa5724c64b41047074654900847232a406646e96422644cb209d4494176a95e5bc4beec84e724feecae22c80411c8ca920cd1ba374b21130da5889a0852505dde4de392ac406094a5e402cfc4844b5369c24),(12,0x3f765771e40d4437712110270492823f198a304beec7e20c83fbb1f88f2001a290880e8e49c13b4b65c8c021044b20026690afdd92d624),(12,0xc123f8d201f7b231bc81f7b23c91242a96340903ef64730a403ee63b53902958e23481fe709dcd897800b0a520165ce402ceac80029a4),(12,0x13820bc918ca4e13a21c438d61c427606212206208205e33ed06088f24632a38fb65011a41f6c9faf21bf6cb16448349f20480d2799494fdb2398d21bf6ced8b224ac108f1be32a40060951564),(12,0x7e388d802e49b0601013121c6b0e223203507503104102dbcd691e9c43888f40b4c05a35295608276b4653800847232a40474988dd35844c9d8dc8610226c72c6e262f160262374d61ac2770c06b85086b941b44493e0b02dc93a6c0b724aab005d7526c18),(12,0xf76548b3484589890e21c6108690d03504b04b732f66f5de023926c200238f248007f2c005eb902280901311f07105a12024006a0ea2363eedfb7aadfaf0622623e0e21b83f406a0ea2366223bd36808d71ec5012e262374e78b42424840d41d426ef45beef3dbede50c738db9f605724d2232d5488346bc9),(12,0x75719d120546d1c80d1bcb2150914483d7254503db0992c0500a690e3586b08701e819927850927b1db404238f2480a194d1ba7105a10e21c07a06605e3ee7bf7b67bef03f1c46c00029a438d61c446c07a06606208205adc6d0eae3b8a4),(12,0x37498931168711251f183a81a83a8fb81688fbc3eb8be7900471e4924ff6c7c63487f6bae598a42ea4c4b092a168438870afb21b209738258258afbc000c79612547111186281adef8fb816deeb40411c792483586e9312622d0951381ac8c430c7e33e0d67c3101894e4e0625a86e1291ba4c4b09631ba4a514a05985ca0f1de)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c40 : Before 768 wire 743 :=
  extendBefore 768 wire 725 96 0xc5e820001030301008108000 18 p40 c39 (by decide +kernel)
private def p41 : List (ℕ×ℕ) := [(12,0x3f76a8f2664eb4805bf692b049aa4483dd970c6402e39c805cb5900472dda480019a41edc9725207eed51e5bcbb8907d72e69481fbb54796f2a624),(12,0xd864008c72004a59054724eb494fbb54796f25624b41047b8b6ed240304992b215fbb2e0bc802396ed24b5fdaa3dc993ad20afe5b53908edd90b564),(12,0x43c70ce725202d1c7057bf1481c94d1ba710e22160d10db02f3016df7b43d4988dd3586b0d301a83aa011409efb5aac12dc870560bb7391b9e0025b912002f5c373c04e8a68dd36a3409d8dd03d03345f5df4df3df2bc394988dd36a6d4d201a83aa2f8c09ef85a0054524feec7d23481824d5224),(12,0xa294d1ba7105910e21c07a06605e28edff7f2dfef0d051348edc15c1003129a438d61c440a07a06606208205b7eed05776298e00005348710e1647111101e8198188488a3816dfabc52ca690e3627346e81e819818df9817918b4d6eebe2682418e534c21841ba8200f58e60178bdb405114ce011dc4713852cac8dd3887107c09789e8179846c8c5a),(12,0xc123354890d20dd1ba374b21312620010210010c049c40379a4ac18519ab64624155c983120543d1c80d104b214f5b2dbbc83ab886891dec17452092de88e1492298dc),(12,0x169aebdfa8b01189be0c0389be8c04085601fc0b1487f06c15b2c8374e21c41baa9017980bc235a2d66106e9ac358375cc0d70a10d7bfb68ad1641ba6b0d610e54835c28493c72da00d41200e62927f763e91a4),(12,0x57cb21642c84ec9d800050877da2213a090304a721403823df1a01412c57f336de00fdd94e42907f763df1e417dd8d7f24483e7a1f4ed202d04b06f20107d44869a3f5060),(12,0xf5634769097d5895e24011cb7692136edf5cab8520001ba374c20b438693042732ffc0b42d5e135fdb2d0c4928209ed1dbb3803529db4ccdc16f94e2806892a4901471ba374b21841ba4ec1244073045c6f12c1ba374b20d03584ec429280e435eff5e)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c41 : Before 768 wire 755 :=
  extendBefore 768 wire 743 96 0x858605000400008000102000 12 p41 c40 (by decide +kernel)
private def p42 : List (ℕ×ℕ) := [(12,0x27f763f50a41fdd8fd4790025df1907bb2f09c844f5c092c87ddf58d1d60340374c21831ba68107920e20fe8c0368d10dd2c8340d61a2449420204f802d4feec7ea148012ef8c83dd9784e40bcb78d64),(12,0x9fdd8fc4292b049aa4480118e42204a5929042d2d972500e0823d75b769215824c95929f7686b88d20108e5bb480a19642c82d09513b1ba30ea917388c8861de02eec48003824),(12,0x1588fab00eeda8bb655a00087a5900858f690eda64b66da01ba3746e8dd2ae55c6e902108440c120be8bec405b13900b66b201765a4006cf213eac2b64490a25ad024),(12,0xae0905f763f11a40c15bf9aa448578cd0dd2c8590b2000402c80000602bc2fbb1f88d206093548900b9e32009a2903f76573491c80248e42186e88f9649c1047aeb6ed24),(12,0x1825455908951c4d20001ba374b20dd2f25e48a08400104d4980f10001ba3748e91d2f25e48d88441f504d13521e9c40611c02292016bc6400ec52008639002239640350d20f765397909d7615b224),(12,0x216fe54b024216ff63ea4a48092a3b48144d5fa9af200ee39007d2c90a25db1a42b04906f2019cdb035362406951da4069535e41c17c79c70c624),(12,0x3bf2a7bc83e79016240005906e97923a000b20dd1d2006881e20068c166022cb20132691e7c8ba3c94a911689008f3c84e4953624021221921367551b22504a8d2a2364ce4),(12,0x119b3aa8dd5480085261a4058c6e8dd262474dc8dd05d0d5c4038d00baf034b53c9382faf76e02c492831fcf53c21bc00438a4028472112ab8b2014e6902957c79073fb3355624)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c42 : Before 768 wire 765 :=
  extendBefore 768 wire 755 96 0xd28002040080000000084000 10 p42 c41 (by decide +kernel)
private def p43 : List (ℕ×ℕ) := [(12,0x4964003cd23db91747929112edc480059e4034aeb81a242d1a56048900bead20d2af8f2148beb123ed93ec49008dbf37dca4),(12,0x522f89c80129647bb2bb8d20f765397909d7748ad91a24007cd20d2af8f20f7ee945d1b4483dd8fdde47bb2429120e91ba374bc91d000590b2000d06ce881e20000c1662917b4e4),(12,0x10a1579043120581fed205886af242846e1ff120481feb204886ad2048af6f21081ff12017ac242917ad2402f98c800c8a4),(12,0xb6380698dd1ba3746e9651ba5e0421080ec0ef45d31009e4800552c034c6e8dd2ca3746e8dd2f02101d81de836745d310584f3401e134f00d32ca3746e8dd1ba374bc01d81de836741b3a2e988610dd1ba374bc8dd1ba5d44216b4c8e7ce7cb10c21ba3746e8dd1ba5e4ba884210b5a3e58a142866016240d0085e4),(12,0x1dd8c6690941246c4817f8ca191bec1b4721021ba6686e90f2a252c5f500b22fb8278222faf437eccc99164026fc6734042c871a41ba3749d94f42d03102f10b03d0b5e41a6d0da13b2a20000b40b42af03412f02da0006686e8dd2764ed1b984a01ed013205e602f19a2764eccd13b238825f059404ce04b40268a0),(12,0x3a418649411ec1c8fb64991647bb2e7214f21432a24386e9b41ba3c59940c42440bc2ad0bd0bde4946cc6e8dd49405ac93c02f11f58001641ba3746e8dd1ba93152403da01ec0bc2d628413bf7b0320002764eccd0dd1ba8dc16497c16500f605e602f012ff1e43210c1ba3746e93b27637485b8088421191216b80c4000cd13b2763746ea37309404ca01ec0bcc05e),(12,0x9f2c804b9ca13c84208710e21c4386e8dd20e4a23e621f3108fa49462472690870dd47212606212205ec96b05ce429e42bf09904857cd21b41ba438afe0d849855848818e0cb401392639008439265908190e21c3e07c0f81f040845f05c1241241241245f445e2057c1524001841ba6686e8dd498e602ca01ec0bc2d5e),(12,0x54264120002624c4c20dd1ba438a9d28e6123848818e0fc4340989612763746e8dd19a366c9ec9a5d64aa5d64aa367100ee29007d2480409a4023d120b7e48864029c72120946164b412ffa30f22473683748710e21a0000b42ac94f07494c94c41de)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c43 : Before 768 wire 779 :=
  extendBefore 768 wire 765 96 0xb0440104000108b480000000 14 p43 c42 (by decide +kernel)
private def p44 : List (ℕ×ℕ) := [(12,0x4f7c972320fa1ba374a694d1ba3747cb8188584a21214b81c41f78161903078723ed973cb71e4462648980dd4627864b60ea05f846b0001b84c4988dd34890b0841d40d41d5012674ef01845e40304b8a92004c26d214826138905bfc2b82c64),(12,0x26fd9544590dfe63e91e400947205ff83c1900019a1ba534a68dd4262b60b206607a06605f856f05ff83c190001991ba4c4988dd49985384e0ea06a0ea05e16af0012592bfe63f11e423bf65c3290341309a48009964),(12,0x15f7b2a88f2060f0e40c1a2c844b9cc12f20103b1c04b88710e1ba6d07c12e17503109102f42b17517578081b920254438870f83783749521981884888d84da19a19bc04b386668090121242374e28dd24086239385a136402862862f1f83627114a1119d082b8d7a40108e4),(12,0x68b64510d8f81ba7152608df080415f0dd6478714e2a3c057c35057c33490f9b4368374a685002d02d0ab0db0d1c3168af1123686d06e94c6510ab02d0ab2ed2ed68d519a1ba3746e9311ea2b60b20ea7c60ea06b85ef152c88720d2628b242a957dd51e4334668cd19a3322b662662ac8a612b0062190bbf63e9164),(12,0x2ff1543237d8388e4290374cd0dd21e43ca3b83a0165c25c24f75c1de2410542c8f76846b3c84f08710e1ba6d06e93b70503109102f0ab1ad7057a1d7cba60402bf164300f9c631c08846e8dd1ba3e07c15900005e210248248408408acc44448be361109b41f03752b816a15f026c5656),(12,0x8459e42511c9ae73b5601fcc1579d242104c0f1200960900530c93aa5ef0e42efd8fa4590b54bf23c85a0984ca407bf65c34909fed92d5a4),(12,0x37ed9784a41adf76944906e9652ca5949d8dd1ba0760760766062109e0904c0ed20112790841303c4804a82487ddbafd39064000590b21652ca374c90000760760768c397a1f7653906427f58fe43907fd6539164),(12,0x284b2015a6902ac3c81a686ee248492ed8120efec7f20c82bfb29c87211dfb2e194835fced5de14902c1303bc81e09816241a5a9024)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c44 : Before 768 wire 787 :=
  extendBefore 768 wire 779 96 0x8001604800000a0000000000 8 p44 c43 (by decide +kernel)
private def p45 : List (ℕ×ℕ) := [(12,0x226903f765771e41c13510d1bb8902c1303bc8061188e24ad51fa8705a08fc458022018a02354bc2f04208dae73b4601885906e99a27658c6200080590b30b9c3b78141c4b81d24),(12,0x23900192480409cb20a01ba3746e9652c858450084203b03b00b8b29c4120981da40fbd95dc7903550ddc48649c604848261d0e42bbf65e1492156dfe77a6f3b480e0981d64),(12,0x3452968701249384581d781f9e02d05dc6e9b436837415410c2ac0b42ac395a0724aaa9005f5e619680a81b8602be590c90dd1ba3e47c82981ba0e88977104975e2aebc331c0584b21921f03e06e8dd05303741dc3f10b0f5e2c45906e9bc38a37414c1240bc15c8050bda00981ca4),(12,0xc20c5124e68fd4182b647e21c0164806080d09050b01311ba4ecb20dd3343768254900b34782c1303bc8061186e242534bc21042295cc780a552f39411a24e1060),(12,0x1822e994f2018260739006324803496405f0d205826077909dd708ad98a240904c0ed21a08ba1e4850984628901c1303ac80299a4),(12,0x1886401d45201023901fc2480e0981d6405f0d24277bc3efdde40504c0e92010792c824aee2c108b2eb03b40120981da4),(12,0xc24f49a2400981ca4027472212ab892111c1aaf81d640504c0e920d2ab8b204826076903108f20692603890b84b0e04834aa785c64),(12,0x31a4f6077800c13039c80589240a5571640904c0ed25a08f61e42d9341b0381e240704c0eb201526921349c63c939a68360703c48160981de4)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c45 : Before 768 wire 794 :=
  extendBefore 768 wire 787 96 0xc00400806000000000100000 7 p45 c44 (by decide +kernel)
private def p46 : List (ℕ×ℕ) := [(12,0xbfed201805e42103fe240316848062f190086312900071407836270e005181ce00c5624012303ac118c538cda0),(12,0x34109a40f0427904410a24009412210c1606410981c6494d0a0ec0e52003fc64021a948057b3900bf692017f564),(6,0x420900c10864050422901c108e4090424902c10964)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c46 : Before 768 wire 795 :=
  extendBefore 768 wire 794 30 0x20000000 1 p46 c45 (by decide +kernel)
set_option maxRecDepth 30000 in
theorem impossible : ¬(∃ w : Word 768 9, ∀ i, ((0:ℕ):ℝ)/512 ≤ w.radius i) :=
  sole_root 768 0 9 #[0,1,2,3,4,5,6,7,8] false (c46 794 (by decide)) (by decide +kernel)
end SphereGeometry.Trim.Uniform10

namespace SphereGeometry.Trim.Uniform11
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def pal : Rows := #[
#[0xcca2d,0xcc981,0x8b981,0xcc8ef,0x608ff,0x3fc93,0xcc982,0x60893,0x3fc00,0x4f4ff,0x8bd81,0x6093d,0xcc9d1,0x8b982,0x4f400,0x40093,0xcc93b,0xcc893,0x31c93,0x65493,0x8b9d1,0x8b980,0x31c00,0x400c7,0x74581,0x74400,0xcc93d,0x4f8ff,0x3fcc7,0x4f4bc,0x60800,0x6089b],
#[0x8b800,0xc14ff,0x74582,0xc0cff,0x8c181,0xccaa0,0xcca0d,0xcca96,0x4f4fd,0xcc96b,0xa822d,0x47400,0xcc8ff,0xcca2a,0x40000,0x50093,0xcca65,0xcca62,0xcc8c7,0xcc845,0x995d1,0x4f8bc,0x8c182,0x8c1d1,0x500ff,0xcc89c,0xcc8f0,0x74580,0x61093,0x4f51d,0x608bc,0x8bd82],
#[0x608fe,0xa1d3d,0x4f800,0x4f8fd,0x8b84e,0x6093c,0x5793d,0xcc9cf,0x8b85c,0x32093,0xa14ff,0xcc93c,0xa153d,0x8b8fa,0xcca2e,0x8b9cf,0xcc9fc,0xcc980,0x6093b,0xcc9e4,0x8b94e,0xa60c7,0x608fd,0xcc84e,0xcc83a,0x41000,0xa8181,0x4f91d,0xa1cff,0x40c00,0xcca13,0x8b968],
#[0xcc9f9,0x999d1,0x4f44d,0x4d0c7,0x8b978,0xcc932,0x3fc91,0x608d3,0xcc800,0x38800,0x474fd,0x6093e,0x60925,0x6c880,0x60933,0xc00ff,0x3fc92,0x48c8e,0xcc841,0x8b9be,0x474ff,0xcc9a6,0x6095e,0x4005d,0x7dc5c,0x60900,0x41800,0x44800,0x51c00,0x3fcdb,0xcc8ed,0xa80c4],
#[0xa8000,0xcc8fc,0x5a000,0x57800,0x5b800,0x43493,0x60868,0x608ce,0x66c91,0x500c7,0x4f4e0,0x84864,0x6948b,0x400c6,0x31c41,0x8c180,0x48400,0xcc9a7,0xa58c7,0x6193d,0xcca48,0xcc9ef,0xcca19,0xcc95e,0x9a552,0x32080,0xcc927,0xcc9cb,0x6a000,0x8b97b,0xa78ff,0x3fcc4],
#[0x5a800,0xcca1d,0xcc946,0xcc923,0x80459,0x608fc,0x7b86e,0x5d800,0x4c800,0x42800,0x6948e,0x60cff,0x41c00,0x6d893,0x43c00,0x3fca5,0xcc8f6,0x32493,0x3fce2,0x52800,0xa213d,0xcc962,0x8b9cb,0x45c00,0x40c8a,0xcc8fe,0xcc939,0xcc9c4,0x618ff,0x39400,0x478c9,0x4f51e],
#[0x608fa,0x60862,0x6a800,0x4008f,0x3fc7d,0x7386e,0x4f893,0x6092f,0x64c93,0x72470,0x78065,0x6b48f,0x32000,0x56800,0x49800,0x33c00,0x45000,0x43400,0x3fc62,0x54400,0xa8981,0x518fd,0x624fa,0xcca46,0xcca23,0x57d3d,0x4f450,0x4f84d,0xccae5,0xccae4,0x474c9,0x400b1],
#[0x9196b,0x9715c,0x53800,0x8b989,0x3fc96,0x3fcb3,0xcc992,0xb9296,0xccad9,0xccabb,0x8b957,0xab8ff,0x8acff,0x400ba,0x33800,0x3fcb4,0xcc9dd,0x400ca,0x31c8f,0xcc9c7,0x8b9c0,0x36400,0xcc8f1,0x8b98a,0x50000,0x40800,0x8b949,0xcc9d6,0xcc9e7,0xcc9df,0xcc8f3,0x8d181],
#[0xcc97d,0x608f9,0xcc83b,0x8b97c,0x8685c,0x6f478,0x690fa,0xcc834,0x40042,0x4e800,0x3fc7c,0x3fc84,0x6dc7c,0x608fb,0x40074,0x40086,0x40083,0x81067,0x608f7,0x60927,0x5e093,0x79463,0x40081,0x42400,0x36800,0x3f400,0x34c00,0x63400,0x400bb,0x5a064,0x3ac00,0x46000],
#[0x3fcd0,0x57c00,0xa8581,0x500fd,0x54000,0x5cc00,0x51000,0x45490,0x3fc11,0x69093,0x51cfb,0x40014,0x58400,0x3fc6a,0x4007b,0xcc929,0x995a7,0x60d5e,0x6583c,0x99443,0xcca04,0x4f437,0x474d1,0x60d3d,0x48c00,0x95162,0x8b933,0xaa0c3,0x3fcd9,0x3fcb8,0xcca0a,0xcca10],
#[0x3fc83,0x3fcbf,0x4c000,0x41c91,0x43c8f,0xcc9b6,0x8b9a2,0xa81cf,0xcc98f,0x474fa,0xcc91d,0xa822c,0xac22e,0xcc890,0x7495a,0x828ff,0x8b93e,0x4f4fe,0xa822e,0x8b958,0xa7d81,0x4ac00,0x8b962,0x8b955,0x8b9c2,0x400c8,0x4d093,0x32072,0x32090,0x4a800,0x4f46f,0xcca9f],
#[0xcc9a0,0xcc8e1,0x8b960,0x8b9a9,0x8b9c7,0x92ceb,0xc98f3,0xcc9cd,0xcca07,0xa6000,0x31c7c,0x62cfa,0x4a400,0x7c800,0x66c93,0x44000,0x4d400,0x50400,0x3fcc2,0x8bdd1,0x400c2,0x47455,0x8b990,0xcc995,0x74845,0x84834,0x5c800,0x49493,0x3fc66,0x90c53,0x628fa,0x3fc68],
#[0x6a488,0xa583c,0x6d07f,0x71472,0x3fc3b,0x620fc,0x5c091,0x5bc93,0x76c42,0x6b800,0x7b860,0x31c77,0x7e46b,0x4006f,0x40091,0x7506b,0x5f000,0x53cfe,0x40084,0x99553,0x608dc,0x4f49d,0x4f486,0x60878,0x4f491,0x4b400,0xa1c3e,0x6091b,0x69492,0x73400,0xc1493,0x36c00],
#[0x5f400,0x444c7,0x3fcd8,0x35c00,0x400c1,0x68800,0x6ac90,0x3e800,0x32800,0xa50c7,0x7048f,0x61d3d,0x4f410,0x5b400,0x40cc4,0x5a08f,0x84c54,0x3fc44,0x6bc92,0x508ff,0x614fa,0x4f8d9,0x504c8,0x3fc8e,0x400c3,0x31c7f,0x8c16a,0x9913d,0x8b96a,0xcc8de,0x8c177,0x9d93d],
#[0xcc8bc,0xcc9cc,0xb09f4,0xc093d,0xcc98c,0xcc9f2,0x995ab,0x608c9,0xa8219,0xcca56,0x478d1,0xcca97,0x5793c,0xb901e,0x578ea,0xcca44,0xbde68,0x4f409,0xcc849,0x4f8ae,0x4784f,0xccae9,0x8b95a,0x400b8,0xa1d3b,0xa113d,0x8f573,0x8b97e,0xbf0ff,0x40479,0x40089,0x3fcaf],
#[0x97159,0xa10ff,0x3a800,0x408a3,0x74560,0x8b999,0xa8143,0x31c90,0x8b995,0xad0bd,0x49400,0xbea23,0xaf22e,0xcca14,0xcca17,0xcc9e1,0xa8210,0x31c87,0xc4618,0xa8a2e,0xb9ea0,0xcca0e,0x36000,0x3206b,0xcc9d9,0xccae2,0xccae7,0xcc9d8,0x31c88,0xa8207,0xcc9d5,0xbea96],
#[0x3fca2,0xa80c5,0x8b950,0xcc936,0x31c83,0xa8213,0xcc9e6,0x32076,0x8b910,0x8b9d0,0x418ad,0x53400,0x400b3,0xcc90b,0x90d81,0x31c73,0x3247e,0xcca11,0x8b945,0x8b963,0x74968,0x7456c,0x8b9a0,0x6d490,0x37000,0x3d800,0x32886,0x40c8f,0xcc8e6,0x9e13d,0x3a090,0x418a3],
#[0xcc83e,0x81400,0xa816a,0x8b9bc,0x3ec00,0x31c26,0x3fc26,0x8c582,0x74572,0x74532,0x3fcb1,0x400b6,0xcc9d4,0x40caa,0x7b86f,0x64000,0x4f4ea,0xcca78,0xa6093,0xa8982,0x8b95d,0xcc90e,0x3fc99,0x418b3,0x510fb,0x4f889,0x9d8d4,0x4f4a1,0x4f4fa,0x8b901,0x4f8d4,0x48800],
#[0x8edcf,0xa822a,0xcca8c,0x32491,0xcc9a4,0xcc9a2,0x400be,0xcc8c6,0x8b97d,0x39893,0x8b973,0x878ff,0xa60ff,0x8c186,0x8d182,0xcc8f4,0x69c89,0x6848f,0xb6843,0x71080,0xa8049,0x31c6c,0x614fb,0x60854,0x6085c,0x5b493,0x608e5,0x4b800,0x46800,0x4f4f7,0x510fa,0x3fc02],
#[0x6d093,0x504ff,0x3fccf,0x3c000,0xcca3f,0x4f91c,0xcca20,0xcca31,0x4f4b6,0xcc940,0xccabd,0xcca16,0xcca9b,0x38c00,0x31c91,0xa8204,0x3fce0,0x8b9cd,0xcb93d,0x74561,0xcc9bc,0xcc92b,0xc88fe,0xcc8f9,0x63cfd,0x32c00,0x3a000,0xcc9af,0x8b94c,0x8b9a1,0x8b992,0xa862d],
#[0x745a7,0xc0d00,0xc50ff,0x8d1d1,0x8e5d1,0x35000,0xa3cca,0x3fc54,0x60866,0x60877,0x60886,0x53cff,0x6088f,0x5a093,0x50490,0x6948f,0x40064,0x3fc90,0xcc842,0x6085d,0x41893,0x8b977,0x99445,0xcc81e,0xcca68,0x4f4e9,0x4d091,0x4a093,0xad0ff,0x9e0ff,0x4fcef,0x48493],
#[0xcc86f,0x6086f,0xa1493,0x43c93,0xcc957,0x60863,0x8b932,0xa6080,0x858ff,0x6e451,0x94050,0x7e865,0x60924,0x40493,0x77866,0x90849,0x6090c,0x8cc4c,0x3fc3e,0x40054,0xa3c46,0x7d06d,0x31c86,0x400bc,0x94856,0x5fc00,0x70481,0x71074,0x70800,0x74800,0x74879,0x3fc8d],
#[0x78800,0x34044,0x6d888,0x684a9,0x6091c,0x518fb,0x60921,0x6a4f9,0x53cfa,0x6081e,0x54093,0x60929,0x62513,0x560ff,0x60832,0x56893,0x588fa,0x4f458,0x534fc,0x528f9,0x534fe,0x4003d,0x60930,0x4f4aa,0x624cb,0x62517,0x51cb6,0x6080e,0x52093,0x4f86a,0x62498,0x4f898],
#[0x52400,0x4fc00,0x9e040,0x6092d,0x40075,0x7b060,0x6f084,0x7dc5d,0x46c00,0x60cfa,0x61cf9,0x60935,0x60899,0x66cfe,0x6d4fa,0x6d0ff,0x684ff,0x690fd,0x624ff,0x86053,0x69c92,0x45400,0x4f900,0x614fc,0x60909,0x64cfe,0x4f8f5,0x82857,0x5b000,0x4148e,0x5c400,0x48492],
#[0x618fa,0x6a093,0x558fa,0x504fc,0x3fc05,0x614fe,0x69c91,0x638fa,0x6ec91,0x6a4fb,0x694ff,0x6b4fa,0x6acff,0x52c00,0x3fc21,0x3fcce,0x4488f,0x528fb,0x6586e,0x60892,0x3fcb6,0x40c91,0x34c93,0x4189e,0xcc94e,0x995b8,0xcca9c,0xccac2,0x995ec,0x3fcbc,0x51cc4,0x99406],
#[0xcc9e0,0xb0a04,0xcca74,0x40062,0xccac0,0x6095f,0xa8223,0xcc9fd,0x46092,0x8c1af,0xcc919,0x31c63,0x9962a,0x40caf,0x99452,0x99616,0xcc976,0x995db,0x31c80,0x33436,0x31c6b,0x400aa,0x40c40,0x40080,0xcca53,0xb0a64,0xcca66,0x48cff,0x49c53,0xb9a2d,0xcca1e,0x40c5e],
#[0xb96a0,0xccaf7,0x4f8f7,0x55800,0x4f8fe,0x51051,0x4f8e9,0xb0845,0x474a0,0x478ae,0x47800,0xb9604,0xcc9ed,0x47886,0xb9000,0xccad3,0x48448,0x47891,0x4f917,0x4bc4e,0x4f92b,0xcc81b,0x4f8b2,0x4f879,0x474b2,0x4f91a,0xb9400,0x8b99b,0x3fceb,0xcc905,0x5bc00,0x400da],
#[0x400d9,0xcc8da,0x74933,0x3448e,0x32c92,0x3fc9b,0x4a0c9,0x3d400,0x32400,0xbd296,0x388c7,0x39800,0x40492,0x74550,0x38cb8,0x3fcd6,0x40087,0x8c11a,0x8c172,0x8bdcf,0x6f48e,0x630ff,0x40cb8,0x400e5,0x8106a,0x4e000,0x400a8,0xb91f1,0xcc9d7,0xccaae,0x388c6,0x4048c],
#[0x8b99a,0xcc903,0x628ff,0x8b857,0x44891,0x91c00,0xa8153,0xcc910,0xa8182,0x7b800,0x33492,0x6b492,0x60923,0x97000,0xa81ba,0x7514d,0x8c11d,0x40c93,0xc7cfc,0x474ef,0x4fd05,0x504fa,0x474f7,0x47892,0x50511,0xcc8cf,0x8b959,0x8b986,0x3fcfb,0x35800,0x400c0,0x7454e],
#[0x8b9c9,0x3208f,0x47c00,0x4007f,0x39c00,0x3fca9,0x3388f,0xa8a2d,0x3fca3,0x74936,0x50800,0x8b924,0x8c942,0x8b90d,0x48490,0x6c893,0x6153d,0x37c00,0x3204e,0x31c56,0x69000,0x500c8,0xa81a0,0xcc95b,0x400a2,0x34093,0x34000,0x400a5,0x9bd3d,0x404de,0x8b96e,0x7495d],
#[0x8b9a6,0x31c50,0x8b9ab,0x8b8fe,0x8b99f,0x60939,0x74479,0x3d000,0x32869,0x76181,0x35892,0x6a492,0x8b852,0x33493,0x8b9bd,0x478ff,0x5010b,0xcc8fd,0x4f8fb,0x4f4c7,0xcc8c8,0x4a000,0x8b9b8,0xca53d,0xa6d81,0x8d0f7,0x8d0fa,0xa2cce,0x74982,0x8acfd,0xcc8b1,0x404e3],
#[0xcc4fa,0x508fd,0x31c06,0x8edcb,0xcc941,0x8edc6,0x8b993,0x8b969,0x3588e,0x98dad,0x8c18d,0xcc8fa,0x74534,0x8c4c7,0x74543,0x74549,0x920c7,0x74575,0xa0cc7,0x34890,0x3fcc5,0x8c1c2,0xa0d82,0xb50b4,0x9b1a1,0xcc93a,0x9715b,0x40400,0xcc8d6,0xa9dd1,0x32887,0x8b967],
#[0xb30ff,0x8c123,0x8593d,0x7493b,0x7d4ff,0x74973,0x3406e,0x33467,0x400a6,0x31c85,0x3fc9f,0x48000,0xcc966,0xcc9b2,0xa6cff,0xbdcff,0x8b906,0x8d8ff,0x31c66,0xcc8df,0x9ad3d,0xc30ff,0x608e6,0x74555,0x95cc7,0x8b96c,0xb58ff,0x7616e,0x75181]
]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def bounds : Rows := #[
#[0xe739ce2f16,0x19c19c4e739ce8,0xce0ce046e739ce8,0x10842139ce2f39,0x2310842739ce9,0x118118842739ce9,0x67023023023023023739cea,0x318109ce2f72f58,0x18c08480270d92098,0x18c08407aa0d92098,0x20a03f03f2f95,0x8108880810db7,0xc604407903f0d92fb8,0x6302139ce2fd8,0x46046046046046e139cea,0x739502ff5,0x8218804e820b7,0x412860270813017,0x53069429483037,0x1eaa1c0ef5,0x1a414c0f54a03d0ef7,0x410000271813057,0x520c405f03d0cd7,0x56a0860271813077,0x290112803f3096,0x29015e15e803f50f7,0x3181084802730b8,0x57857a88a9407e87,0x318108804e820d8,0x187a08630d1831837,0x67067709c2139cea,0x33b8427033833b9cea],
#[0x10842109ce3119,0x20f10842139ce9,0x67023109c2139cea,0x20f02313842139cea,0x107811811b842139cea,0x11811811811811811811b9cea,0x8c08c08c42739ce9,0x23023023023023739ce9,0x200ac0ad0a2116,0x318c110a2137,0x3184051910a2118,0xa60d2805f03d05f1857,0x821ac122a2157,0x180001610b1097,0x3da077980f54a7,0x18c205e1214a9,0xa60d2803f03f05f3137,0x7e07e07702175,0x18001f800fc00faa2179,0xc61c27084354a9,0x318429481877,0x31803d5290a7,0x29834e9004e83157,0xad04180161897,0xad01e803bc007aa8,0xab00163176,0xa6186a053b00165139,0x300001a80163198,0x630a601e883bc407aaa,0x2b5005605682196,0x10112802721b18b6,0xa60d280cf0270811497],
#[0x739e0910a531b6,0x1a414ec077e0dd6,0x63080af4051f88831da,0x7a0760bbc21d5,0x18001e801f7d221d8,0x739e03d21f5,0xd20a607a077e0dd21f7,0x1a4007a007da78c821fa,0x18418c0f400fb4f191ea,0x61063000160277,0xa60d2807903f0811497,0x1a414ede03b0dd6,0xe7ac16362216,0x1a414c0f7c0fa16282218,0x210112814b31f6,0x30c14d007610bc0bb7,0x180001606b3217,0x318731c2709caa,0x3187086a9487,0x18c08880270ad7,0x18c00080270dd7,0xc20c60023c87,0x18c398e139489,0x6300011087,0xc6048001391089,0x630432240518139108a,0x18c28a89c250908a,0x318869419e07e88,0xc620c501007e89,0xc600f58a1202bd08a,0x530c30bb05303d18d03b5178,0x318000163237],
#[0x67067731c2709cea,0x4188056056818b7,0x83114a10f0277,0x102000881117,0x4084a028880279,0x8350d603b3257,0x2c2100162237,0xe631cc709ca9,0x1861c42429488,0x1946442429488,0x19c21086a9488,0x3004e2111004e88,0x19383fd0c80272257,0xc402b19110f02718f7,0xd20a6419110f0273297,0x40270cf0272277,0x106a1ade32b7,0x1000011e32d7,0x61020013811e0ad9,0x187084a123c89,0x187084e139489,0x45240008832f7,0x608a440011088,0x3c4302390d63318,0x407903f18f7,0x81057a028c09c881119,0x30e109cc50908a,0x8313c603d03b18d8,0x1c05d03b03d18d5,0xc2040020080819,0x187084a1202bd08a,0x944020007e007d03fa],
#[0x200020007e007d06b9,0xcee631cc709cea,0x842139ca3338,0x842101ea90e8,0x8421088822b8,0x842111083358,0x1084407903f0811938,0x607f049000081958,0x2000080f18,0x840000080f18,0x982000834080279,0x842109ce3378,0x4c109c2709cea,0x46c109c2709cea,0x8c08c08c08dcc709cea,0x1080000822d7,0x31873842709caa,0x630a508480270ad9,0x6308408480270ad9,0x18c39c2123c89,0x8b502001087,0x6706773842709cea,0x67731cc63819dcea,0x42108407aa22f8,0x1a86a50d614d8,0x350c4278c814d9,0x1a94350d614d8,0x10842278c83399,0x2103f82480081978,0x5a05bc2314,0x350c22606604bc2338,0x42c600003714f8],
#[0x4a06605fc2355,0x7206605fc1995,0x210290210310251152377,0x2104102102503102511502f8,0x660be06605fc2396,0x4205204206205f233b7,0x420820420be06205f22398,0x842100161178,0x100080f18,0x800100464080279,0x4c62842f091ea,0xa820472000823b9,0x84c0472004640851ba,0x982000ce4080279,0x131821384e0f39,0x46c63842709cea,0x230236398c709cea,0x2104102502103102511502f8,0x2104103902103102511502f8,0x420820be04206205f202f8,0xb408621000823b9,0x2619eb042709cea,0x4e63042709cea,0x23023023023023023709cea,0x33b84273819c19dcea,0x42109ce109cea,0x462109ce109cea,0x8c08c08c08dce109cea,0x33b84e63819c19dcea,0x21088056057e19b8,0x4222a1019d7,0x21000402b10b1098],
#[0x21002d33f4,0xd4350c43433418,0xa1a1002d3456,0x800a188a0f58,0x8420008a0f58,0x2005b019f4,0x6a188073023d7,0x6a1a1002d1a17,0x1a86203290d01519,0x400421023f7,0x1003903311b1a35,0x2100005204301538,0x12606607300b35,0x8420df1088a0f59,0xd434a103477,0x21a5002d3496,0x21a405b02416,0x6a1aca1a52437,0x21110a0e134b7,0x310c8510c34b09,0x290056056a0b36,0x8426021808a0f59,0x4211011c8605f1859,0x840002390d00bb9,0x130400014a8,0x1304c0430014a9,0x4c1398e1094aa,0x854a50c834d8,0x1002503305134f5,0x12e48a12e16a05204323518,0x6a18822608320f78,0x11d0250332471a75],
#[0x350c23a04a08204322499,0x2004a0620e7205d6,0x351a903506f02902103724b8,0xd6806a6a623e052043224d9,0x800a50c81978,0x62015aa1c1217,0x8622a1c24f7,0x86a1a863573558,0x11503590f97,0x14350d61178,0x1080002902103714f8,0x840050d61178,0x80000880277,0x800010c80278,0x800100081558,0x4c049000081558,0x842047250c851d9,0x844401390c80db9,0x189202503308735b7,0x86901790d235d8,0x982000081558,0x98c0471000835f9,0x4c6384a1091ea,0x42111011283618,0x844027410c80db9,0x840002390c823b9,0x98c6021800835f9,0x4c6398e109caa,0x2111500e11577,0x350c40392511ab7,0xd4340903631ab8,0x42000003651ad8],
#[0x6a190a1a53677,0x421384a60948a,0x8540004a3e88,0x210988011489,0x1084c405191489,0x5400011c8252121b9,0x108404e24105e081a,0x21024e810c002533699,0xd436810c002572559,0x210b48003c89,0x4103902503305136b6,0x86203290d236d8,0x10800209088,0x15054001088,0x10982001088,0x4c6398e609cea,0x230236398e609cea,0x11811811b98e609cea,0x86a188056a0e38,0x42a188056a0e38,0x421008056a0e38,0x421088056a0e38,0x854a188a0e38,0x10352005b06,0x2140428008a36fa,0x2140428088a36fa,0x40800506094aa,0x4280890d094aa,0x1f64350d01597,0x204021810086108,0x62420083002d7,0x4280810d094aa],
#[0x4280850d094aa,0x1fc1240025b2598,0x8320250330393716,0x2460da106607f0491237,0x100026094a8,0x4c7318e6094aa,0x100390330870b35,0x1889281880123737,0x26298250808523a,0x4c7318e609cea,0x237084c33d609cea,0x52510842109ce9,0x46046046046046e631cea,0x23023639cc631cea,0x46e109cc609cea,0x46e13842609cea,0x8c08c08c08c08c08c08c08dcea,0x3d1077880f54a7,0x21a25271214a7,0x1c27084354a7,0x7d0b1b7b9e6,0x3e85883efb9e6,0xdeec077e3793773757,0x9387e84cd0d609115b8,0xd40d40d40d40037f37d8,0x35381035b0009c1652b529a,0x14c1f40d502f000f49ea,0x14c1f40d502f080f49ea,0x3481e81dfac0a7e7,0x1d86ea96b814ede7,0x70a11607604b63836,0xbd0990fd0990490350350bd8],
#[0x1807d0fd413c0a607a17bea,0xeec09a0ab625d6,0x9840d40d40d40038725f8,0x9841640d6c0f02c712aa,0x1603503505504d08b1117,0x129b01ad8036361af0279,0x129b01ad8004e36361b1027a,0x2520fa06b6001382c363ea,0xc380d5c25084344aa,0x101e8942401aa04aa,0xd5015e80af4057a09ea,0xb058d81af9e6,0x71a8003e801f400fa717ea,0x3e8729c782681d839e8,0x3e80e3c1341f40077e8,0x4aec0760d763916,0x72f603b3952633936,0x25b603b0b712f12f12d7,0x39d0c50b739b3992656,0x3a108d1b71b51b339f6,0x53108d52f0b71b91b51bb08d1b9265a,0x30e1384e1384aa,0x4e1384e12848a,0x4ce803f03f03f2256,0x33d8e9641a3212f3a3269533a,0x58396c0d7c3a76,0x6741d2a019e44d24d64d32a,0x1604b04f26f26d1bd6,0x8d04b3ab08d0c53a96,0xcee1384e1384ea,0x350c40390393ad7,0xc60000290391537],
#[0x10820c2100256,0x53e00005b0a76,0x2109428068c04aa,0x8004294a7,0x108485288a8,0x10c0e208207303af7,0x8404020a94a8,0x108482280ad4a9,0x83202f0330391bf6,0xc1012040106109,0x2109c25051a84aa,0x210b4087a1c17,0x62015fb9015d7,0x3ad28608306d1c37,0xd1a863b311f3b17,0x27b902717,0x28608306d1317,0x68124003b93b73b57,0x420820bbc02d0256,0x6209a0ab202d3bb6,0x3302505702d15f5,0x3104b04f07b02d3bd6,0x1141340941202d3bf7,0x18c001202d1597,0x10000710330251bf7,0x30c0781202d0398,0x1080008306d1317,0x1a0000087a3c17,0x87a2737,0xc0000087a2737,0xc60bcc3c3d408aa,0x21100ad0a0f77],
#[0x2943110a0f77,0xd4312500b37,0xc43110a0bf05d8,0x400111e19d7,0x421110a0bf05d8,0x161a50d60c72757,0x161a50d65352753c58,0x250d60270452777,0x9b07705f03d0253c76,0x5605204360252796,0x86a1aca0e17,0x862127980f54a8,0x50d60273c97,0x5204361631c57,0x2013810d8ca6e41c5a,0x1089e02103d3288aa,0x1a200484007a312a8,0xc4134156501336,0x26a08a1fe05bc02f0e77,0x79a08a04bc02f3cb6,0x1350310250570390e76,0x6209609e0f700256,0x18c001202f1c77,0x1143fc0bf903cf6,0x590310390570393d16,0xc4134156501c96,0x6209609e0f7027b6,0x1143fc0bf901cb6,0x200160270453d37,0x18801602515f6,0x2100160c70c97,0x6040059419308],
#[0x40002ca3d57,0x10a1a17,0x8000f90214a8,0x18c128483288aa,0x137a18808e41377,0x146431011c81c626ea9,0x10844411426ea9,0x1080007104103902d8,0xe688000990491cd7,0x18c67848d280aa,0x300920ea0da10611f87,0x54075d2023d580b39,0x842d2023d580b39,0x4d07f04903503527d04d7,0x1a90350350c10c17,0x4c2780d40f49f5409aaa,0x7bac0553db3d93d76,0x7c2c04b04f0553df6,0x6209639e1d303e36,0x7d6c3e91d13e73e56,0x2d0570d33ed4,0x27204a0af03ef5,0x3f71233f53f30553f16,0x30009609e06,0x8a004813e001339,0x602a80006,0x4fec04b04f0551d36,0x8a0048101d31339,0x330390570d33f95,0x3fd0310390571653fb6,0x96204b04f09d3ff6,0x45002413b004f1339],
#[0x6209639e1d304016,0x27204a0af02815,0x8a004813e001c99,0x8a0048101d31c99,0x330390570d31cb5,0x6088000350c10c17,0x18c629886284aa,0x2111007fe0f97,0x54048006e083002d9,0x10c06fc0250454037,0x6610fc02d2835,0xc0688021c1202d2838,0x1080013d0a906513b8,0x6a1ac07702857,0x1a0490010312a7,0x203d0c06fc02f4057,0x650080214192a9,0x800010a2877,0x400010a2877,0x330d50570d34095,0x40d0310d505716540b6,0x620e60f60af040f6,0x620e60a20af027b6,0x18c639886284aa,0x18c6398e6284aa,0x2111004e84117,0x2100041d71d57,0x84240009c881d59,0x8424029813e91a9,0x1a86408ff91a8,0x1d698463c11e173a9,0x8424051f823d1a9],
#[0x108480a3f311a9,0x8a0b23b282613f20257,0x4205204205213f21677,0x10c0e206604bc4157,0x8a3b213e13f21db6,0x26091a05fd201ea,0x1a049003417262898,0xa103105102d07b0a16,0x1420620a205bc0a11dd7,0x18c00005324177,0x28480903c08320a11dda,0x8a0aa09a05324196,0x3305102d0571df5,0x1420620a205bc0a11df7,0x1a04328b7,0x400034828b0278,0x18c1219ed200aa,0x51a0ee0a204b641b6,0x280520420520422d267,0xc50c13209211f87,0xbd41d0590590290350350bd8,0x202ca9ce809c0d6c09,0x421235e0200aa,0x5220620a20bb228f6,0x272527005741f5,0x620e60f700574216,0x3c224232992972951e17,0xb40404ea82741640aa,0x100080c1f003441ea,0x18c6398a6218aa,0x42111084257,0x1880560f207e80c97],
#[0x21880f207e84277,0x85605fc03742929b6,0x18c000029f29d7,0x18c000005942d7,0x2100160372a17,0x5ac000013811a8,0x4c178480234aa,0x260bc24057a34aa,0x8440274110042f9,0x5b20412a34315,0x100510330514335,0xcc0be408324356,0xcc78e408324376,0x4c12988d200aa,0x101fc1240043b4397,0x1dc26c096420321e57,0x29c1bc1bc000a76,0x1dc26c0979c1db6,0x4ac1fc1240003512b7,0x1a27800b2005904d187a,0xb44f010053b04d31da,0x8042052043603b43d7,0x4350d603b43f7,0x80424f010a11050043ea,0x4f038003705b443a,0x8409a0ab20374457,0x96c04b04f2a504f6,0x18004f2a504f6,0x60000b213a0b208,0x2109024011a9,0x2109024311a9,0x18c6398e6398aa],
#[0x18c6398a62988a,0x4212188d7b48a,0xe60620e606fc02d53d7,0x18c000016d1037,0xc1008003e83da095a,0x228023e409e0ba00519,0x114011f22a505d04f0519,0x18c6398e6398ea,0x11811811b98e6398ea,0x402b02b0390bb7,0x100022a0a7,0x402b03916f7,0x102002280ae0a9,0x10a002280ae0a9,0x10a022280ae0a9,0x6203290c40652a78,0x40104085405b06,0x2a90210290654477,0x402f2ab7,0x20405d2ab8,0x2128425120056aa,0x8056a0392ad7,0x102015aa055b09,0x8a0392af7,0x6a09204a05204300392b18,0x1e7203290001e77,0x18c00100391e97,0x18101280100391e98,0x100045400a8,0x20030a0400a9,0x425084a1404aa,0x3125002d4496],
#[0x312405b01eb6,0x36a4622a017f09,0x7506d08307506d06d1c37,0x8a44b1677,0x9880a3d2b489a17eaa,0x6202390da1c17,0x1221a005b06,0x2390c406513b8,0x990491ed44f1317,0x60025743db0d434aa,0x60825743db0d434aa,0x400005bd1348a8,0x3a836841988a0cd03d8,0x4881423be143002d7,0x2390c05a07248,0x2390d003916d8,0x6592500390a96,0x1964942015307,0xc6398c5303358aa,0x942190a0e17,0x5b204111b1eb5,0x4a082043202503313f7,0x8a2046052043202d13f7,0x1a9008c8043202d13f8,0x2e90d202d02d6,0x5d21a4083002d7,0x510086405b08,0x28613d0a906513b8,0x4405d002408300259,0x22812801202d15f7,0x30cf001202d0398,0x6a0de052043202f1ef7],
#[0x6203290d202f0bf8,0xd49e2010ca017ea9,0x1260620e760931f16,0x15990d60251216,0x161278804362b52752799,0xc40840a6502b76,0x4021f100850a0e18,0x52043202f1c77,0x50d60c70c97,0x18c001202f4537,0x1142ac154136502b97,0x26a08a15609609f202f0e78,0x18605580120390e72b99,0x18605580120390e74559,0x631421214192a9,0xc62982469411eaa,0x5b03102302905b05b05b7,0x16c12408c0a40005b7,0xb404640200a05b0e1a,0x14e14e04a204800ba0b70a,0xc0ab000007,0x488603702d1f36,0x91032c0dc2a6107,0x18c731886284aa,0x18c7318e6298aa,0x4260343afa7,0x213014f43afa7,0xea4d6bc0ea173a8,0x804d78c173a8,0x42d6bc0ea173a8,0x6a18805f21f57,0x75a60404e11f606d8],
#[0x1000278c173a8,0x10004f191a8,0x65854c08c64402d7,0x4a06605f20414576,0x80420520422cf209f0258,0x60456e0040120299,0x4c5318a0234aa,0x4c5318a6234aa,0x4d015ebc04207a653f9,0x280ac0afdc02d6,0x1260ee13604bc2bb6,0x7dc80cba0494591f77,0xfc9008f440250a71151f902fa,0xc402b02b02f2bd1417,0x43100afdc45b7,0x806a052052043602145d8,0x402b02f46145f7,0x104940840c4096402379,0xa1e3180551436,0x63182bf4636,0x14e00a4094122c18,0x1a05fc100e6400399,0xfdd0c06204f61fb7,0x28a110ad40d6c09,0x1a5608a0200aa,0x16280005204362c30278,0x119d1940a8201419,0x1001af0150c1e9,0x4c5034a0200aa,0x4c5334a0200aa,0x80be4002e838005da,0x133045002409f09],
#[0x18c5318a6218aa,0x2390000592c78,0x910000710331717,0x95200012a41719,0x2359240bb24696,0xb5b02e400f011a9,0x2604ab18a0235ea,0x2604ab18a6235ea,0x5ed0164164804e06b60bd9,0x318172c628275013aaa,0xc62a2b18a6218aa,0x6a50d60371f57,0x4be808c804002548aa,0x72083208703346d6,0x2600120372c97,0x30c02f002400370bf9,0x4c530486234aa,0x402a432ca8c9202d7,0x1e21ac12320f97,0x100007103305146f7,0x18c53048d200aa,0x984d20007e00799,0xc5081040de4011d9,0xc29bc05f81b824002fa,0x1d74311160eb7,0x232a338016400b213b0a,0x1800000f4007e00799,0x18c531886218aa,0xb5b010c004011a9,0x2604ab0486234aa,0x2605cb048d201ea,0x13010c5a40100547a],
#[0x98410120481ea,0x2d7a043000007,0x18c7318e6398aa,0x250d20250452cb7,0xd03290c1be057a2cd8,0x40710331634717,0xc6798c46809f48a,0x3305f03305102d4736,0x250d202f0454757,0x3305f03305105d4776,0x14214204a0620e60a205bc8,0x4d05511303305102d4797,0x68086405e08328,0x282eb61750272c51739,0xa92cf680807b48a,0x114011f202f47b0517,0x18c7318e62988a,0x260848023489,0x18cf318862348a,0xb60820be0620b610e0b7c05b47da,0x18c7318e6398ea,0x46e6318e6398ea,0x21084204d04d7,0x8421084804d22b9,0x263042709c254ba,0x46046046046046e6398ea,0x20a02b02b03947f6,0xc40d1228084a9c0e490a,0x291450294816,0x20450a29140830a,0x21408a1452288aa,0x2af04010011509],
#[0x401001140830a,0x21284a0a32288aa,0x400a26140830a,0x4250944c288aa,0x184832d12cf6,0x1805b48508f6,0x4010600b600fb0d1025a,0x300b60b786,0x20080005a6c2d3a,0x42531421298aa,0x80786057ed695a0d1a,0x10d60cd02d4876,0x8003d0288056a0cd9,0x1c02f02b02b0930b36,0x1310146ad695a0cda,0x10d224032c2a6109,0x488603102516f6,0x6082574a145d2b50a,0x10000114a7,0x2104a820022b4aa,0xc104ab140d2b4aa,0x18c4314cd2b4aa,0x1202503148b4897,0x25a0250491771778,0xcbd2023d42c4090a,0xa1ac04204fa0212770299,0x43595048d6,0x900094980298,0x480bd537187,0x18c4315ac2b4aa,0x43023900049148f8,0x685142e74a00204023a],
#[0x2d82d92386881280023b81a7a,0x5909d8000a9ec2d3a,0x18c4314c62b4aa,0x2414e04a0920de08,0x492601058,0x100002280a8,0x4c4314cd280aa,0x4c469440401ea,0x2082dc816c094344027e0025a,0x2010c80bc104007200259,0x2010d8b0cad432403e20093a,0xb20f10008,0x2620004e00280aa,0x18c4314c6298aa,0x18c7314c6298aa,0x8196824832c2a60a9,0x189203702104102511d8,0x424310cd2b4aa,0x1824091ac2b4aa,0x1824690002b4aa,0xc6202750002b4aa,0x1d64458420eb7,0x18c731cc6298aa,0x3188d013e85dc2e75ea,0x1880005204322d57,0x21ac04204fa0214974959,0x13100f6b0aa3a023a,0xb5b100f000173a9,0x18c433cc6235ea,0x18c433dad201ea,0x409500b88080e209,0x409500b880812a09],
#[0x40001482402d58,0x1016001396282c0027a,0x98800138000b213aaa,0x18c7314c6218aa,0x18c531000234aa,0x18c5310c6234aa,0x100be404208206e01419,0xc629880a3d200aa,0x18c5311a0200aa,0x18c504ea4c80093213aaa,0x23023731cc6398ea,0x46e631cc6398ea,0x49f1ff1fd1ff1fd49d49b7,0x6308020940daa9,0x318c13013540daa9,0x18c6314c62b4aa,0x11811811811811811811b98ea,0x42108422011478,0x118842108428ee9,0x230230230230230237318ea,0x46046046046046e6318ea,0x46046046046e108428eea,0x8c08c08dc2108428eea,0x11811b842108428eea,0x23023023023023023023023023023a]
]
private def wire : Wire := ⟨11,10,7,pal,bounds⟩
private def p0 : List (ℕ×ℕ) := [(12,0x14823646c0017a2f463f18109ce2f72f5881ff8124a03df8125a12bcfc093504f080e7909d101d1200023646c8d91b0005e8bd0a110842139ce2f3981fe009600b5fc01340173f80278000148236000bd17a2f44c318139ce72a9c4434bd17a2f45e886b9ce738bc5a),(12,0x377c1d150ddf06c250097c1f3d07477e108e82234232c8000a411b2365a42417d2ab8c080042acaabc4000a411b23615cbd17d26b8c0880f207e1b25f7116f09046c8d9282fa5bd0211101021b6f1da3b45e8be9568280fc0fcbe5600647000029046c8d8482f45e8a3e30212009c36482620005208d91b000768bd12fc60428283655562),(12,0x29046c8d95c0ae5e8ab63022015813840aaec4d7f14f8822a00014823646c8d8482f469b181084855b1a788ac97a2f4768ed39ca817fac1f7c092d03d7c09350340f0f405b2f8028a02e97c014d0ddf031050080a411b236000bd17a2df8c084e738bf621bbe0b868),(12,0x35fdd3e2da680005ccb491b236000bd175061063050c04e15a943103f8aa1700c27f1548e112290364bd1da2f40d20a76529585a2925e8ed1b236407aa8703bd60005208317a3b45e872829834a14a4181bc5d09415c236000bd17441286027081301783223924323fe24964000520a416923615cbd11cc60002013a157e22d24a08d91b0ae5e8b4a0862013a082de),(12,0x2ff1c4744a17fb684a0ed17a25046c0017a1e0a410c0be07aacaf1da2f41208d8572f45e54831017c0f4335e0729f104f40544f1d05418c94191ff194b2000290520b49690005e892e30000009d0ac7116e25046cb48002f45b50400009c604c15e06fe289a81d3e29a28),(12,0xec97a0905a42417d270a4000803f56778ed17a2504a0be8e0520225007e612d151ca7c413d00278e4069092191ff144b20002905208d91b0905f4bb6318a190296233100de5a00773d01513c741517fb484a0b217d25046c0017a2c615a821809c604c1de),(12,0x5e8bd128236000bc95130f410c61a306306f02029046c8d91b0ae5e8bbe30211009d041b14a24ff261f23804e8a00685208d91b236120bd172c604212009cc2e20405208d91b236000ed16ec604214145af1008a1a008115004596805fefa1e80891a3701a4691c),(12,0x2202d1200023646c8d91b236000bd10010842109ce3119a51793e72014d016d3e00a280ba9f0053401360a06bf9421a1afe4f82a074f9465a01f43d035fca51d1285ff36128)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c0 : Before 818 wire 34 :=
  extendBefore 818 wire 0 96 0xf00e8240110427118203ecf9 34 p0 (startBefore 818 wire) (by decide +kernel)
private def p1 : List (ℕ×ℕ) := [(12,0x290520b48002f45f488e300003c81f86cab4c4000d3a0003a94000a5a0009350940863d076394218098a094ffc006f419957fc218038a07cf8015a8001ebd0540860fe28),(12,0x1080152408801564001634816cfc002f205d3f000c4864036048190078c819009948640221c80e4fc03ed206403292190cff80ed64),(12,0x1ff3f0b213d7c04e4e111ebe027670b8948236364bd1da08ba1aca2816875f0dcf235fce57c04e520002905a4b48d92f465300002c216212f16c25046c6c9480ae76904358245442af000290418bd17a2f451414c1a500be07a0be30af151fe18920000520a411b2505e8da63182214426f1022505709417a3b2802b02b428845a),(12,0xb98482f4768bd1780610634294406946f1295f00f948025924092be01f690221a8e4033be03159075f134f235f8af9d8290b917d30c6c8ed01f81f81dc085d60005208317d2fa5e89f829834a00fc0fc17cc4de072be01f690221a8e4),(12,0x252af0138d03452af013ad0645fc6f048000a41481b2364b48d92fa0a61860a606a00580fe24085e86c9691b25a156002c62ed12d5e02718068b57809d603b415ca40d92d2364b6ab41060058625e000520a81282f45e8a6829834e9004e8315781cfe01f470004aae000a59c),(12,0x364674d90572905879cf04885298db4000a41692d246c941a4c0000248b65e0005208317d2f45e8a1029834a033c09c204525e2be4a09417a2f45790112802721b18b68b617d2505709416c0ad4015815a0865a212ff114540697f88a4a01ff8da6a00774504a55e0271a1bbe2957809d68000520b48d91b25a46c95cc00006a0058c662),(12,0x1482d2364bd1b22978002de916dbc594c31b23646c80f40ec177843ab02df21c9403af224d40eaf22d14357c265340002e65a4b491b2505e418418c00220445e22d5f23434192a49924000520b48d92f415ca415ec0016027091b2b5c4fac7f91e580971481b2618d917a069053b01df8375a),(12,0x1f5e548686efbabecc2d04a7f2bc8e0002e6364c31b22f440c18418ec077eb252bc3ebca90d0ddf7579625a0001482d2364a411b1b24ef00004cd0d65718808ff2211c02ac0a1b233a6c8bd186e73c07aadeb1c533a6c8bd173e73c07aadab1517e528e0)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c1 : Before 818 wire 73 :=
  extendBefore 818 wire 34 96 0x899601bc12de41d43fa00419 39 p1 c0 (by decide +kernel)
private def p2 : List (ℕ×ℕ) := [(12,0x852a00052500ebc0fad40eaf03fc50004a686afbebc112340002e65a4b49691b25e818418c0005809de1f5e0891a1bbeeaf0ee2356807de0216a075781fe28012223e68),(12,0x1d7c1d3c8d7e052890001732d246c9417d2ca0c20c602210aeef0d7e0f8646bf75f08c520002905a48d9482fa5c3000102942955d5e0309fc10e8e12e290364bd1b230c0d20a76f01d86eb4000a41692364a0c3187c00044035ab9bc000a41062f45e8be942053069403c81f8408a4bc3abc0d6b4001e5e8),(12,0x109fc10e8e0002e6364bd1b230c40c18418ede03bb252bc4472be08b290001730904a08d8d930c69018418c11c86b01d96cc4090d430024231c0247f86e580001481b25e8bd17d2de1860a7607903f0a54a778d91b22f43646c971e7ac1636221681cfe087470001481b25e8bd1862cc1860a7605f03d0375797884df81ed64),(12,0x12189280144d40eaf075140ebf0fd34357c48581a1afc72be08b290001732d25a46c9862ba0c20c600580dd5ede1d5e0ea281d7e1fa68048861a0ababc471d0000b984825046c6c8d91b25e018418c11c86b058d928e6),(12,0x1255e0631a1bbf09578770c6b404957818c681b09578750c6b40dde06d7925dde02b224092de0631907fdbbc651c87682b9282fa36c6c9775044a035c816cafef00029046c9418630c5a830c14c8806b08b57d781cabc03ef40495f81f4a8),(12,0xe299d1bc378c315de01b88081b81ea55b4708ce99d1bc47085f3806e953658369afc690e290001482d25a46c98631180001606b32178a9120c700002905a46c98633a553000580ec0dd605e0005202418633a674d8861829a00ec2178176f15c2fa4a09417d2b684044a052cc7da2b2bf0189500bbc062940446f350039a28),(12,0x922c3435fc284740002905a4b48db1b6364ac6000006b902d888e26ef81dc5a1d5e1c87a1abe1320a0169482d25a4b48d92f00d20000165877815f91a2a017791e4a1abe3af244d40002905d8bd97b1b25d300c209609609f658578e28de1bc674c315d9080c81ac0f52ada),(12,0x120671a001b1d003196801fcf40495f81f4a805de40928075e07d6a075781fe28029d34357c48581a1afdd7e24148000b98482fa618ce9a6061063401f835f09c5e)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c2 : Before 818 wire 82 :=
  extendBefore 818 wire 73 96 0x800000130000000088014020 9 p2 c1 (by decide +kernel)
private def p3 : List (ℕ×ℕ) := [(12,0x1afe32be027090661482905a42417a2f58c00080270dd7888069a029015d9c0905cc001da2f45e8bc030831c1419e04e2aef158cbf013840290a41500ae5e8bd17a053069d013867813ac4bc00291c076520a411b24e5e8bd63182040813856bc0aca411b2b84a0bc976c60805682dd4ad789cfe01f3705520661a51c),(12,0x6bf02472034252c83af815de429ebe057891afdd7c543a09022057680a5102bbc054883a0805717323615cbd17a2f40c20c640270cf02758d78159730905e8bd17a35a0c20c6805f03d52c5bc35f8123901a09964),(12,0x6249003d34835f8123900f6f805d641d7cdc185e41afc091c807b7c02eb215aa09b791afe9ebe095890054038120b99692d2120bd1b20610630011e93c00d9a4),(12,0x5e1732d246c2b97a2fa0c20c60203c81facbbcddfa4abc1163403b2e65a424128236364c30308318011c86b043c454154100b82905202417a2f45f414c30c14d00f207e44ef1514bf0439c0080a41481b25e8bd1840530c3053b2caac9ac8bc76b2df03da50ebef5e259a4090520a41692364a0bee3000110878071482364a0bd17a2e98c11004e102b1ef0ebe018a4),(12,0x511500339281b5e259a81f5e2ca2829eaf03fcd0d5f06905023cb99692d25a42417c0610630000859979abf4957893116340daf12cd40faf1651414f5781fe686b782e828),(12,0x248125036bc4b3503abc0ff141da7abc0ff343af8d602475f7af1260c8080b99690905e8d9191061063023cb46b42f03fe02159075f03fbc853d7c0ff1235f955f0120482e6134be9280ae5e8c1830831879a022567d67566e2),(12,0x3d7dd5e518680765cc241282365a46c98606106304720016087881a1730905e8bd1863300c20c6805f03d03b5a5786bf024720349b2c8d7e395f15063090884b9a02907830b385472fc2c18c201d5e0375a00773d00288a8),(12,0x569454c27ce0049427a024afc0fa540d6f02494015a6a075782562829eaf030cd0d6f054050d5f757893a30d03abc12b1414f578186686d783e028)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c3 : Before 818 wire 95 :=
  extendBefore 818 wire 82 96 0xc000a400000001d004000412 13 p3 c2 (by decide +kernel)
private def p4 : List (ℕ×ℕ) := [(12,0x6b7829d2803daf00bb50004a283b4f5781fe6876f0548123afbd7828190211732d2120be9863300c20c60401f81dad4bcd6f054814357c48061a0211482905a4b48d93098c0000b191bcd7e3417a5200e290520b48db30c6671800035c0ed69de),(12,0xb6af000c501755e0019a001461402415a34002d4e8005dad000c9e8005995035bc14e9401ed7805da81d5e220ff14002cca8),(12,0x2276f15a0ade41ebcf47e691d7debc3f3485e42411b2d246c9417940800220445e2f41208d8573b45e8bca0c452843c09de44ede2b410bc857c2411b2b85709415f4188056056818b789657807ce49fd780dc5901e57807e2417bc0bad2226ef15a175e4),(12,0x9a5900554480ae12417bcf4085a416bd1c1f5a4219fe05d290367f8175240e81c5a444642f8717901e57807e240114920f5e1f9a4),(12,0x7640011b2505f4be8eb8188803f03f5ab781e57807e240997e07d29076f00ba4808e1a4048c61900671c8ebe97eca133123afc32bc10f121581b246c8d9691b2562c2100162237888f2f822ca02e41208d91b1b2618d920d43580ecc95e),(12,0x13a7e01f380d7406e3404aa81752035d9510d21756000e43200be3900752c80b62242b97e0312904ef018a483d78ee69114bebc329f9e4),(12,0xd284b212c24e9a45bf8d2f8a904e12012e580324c9e0331a7e0270805c16923615cbd17a2f4001009c33c09c89de1b45208d8572f45e4bd0348299064443c09cca5e331a7e0270806311b2b815cbd1792f4620158c88878138c7bc3f8a815c236120bd17a32707fa19004e44af198dd14e08560),(12,0x15279022488e402ccb2110def80bda43274548101730905a4b48482f46c9000011e32d780dcf81eda4177c99448bbe866c04846797c10e5017e09046c8d8d92f46c906a1ade32b7822488e4)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c4 : Before 818 wire 116 :=
  extendBefore 818 wire 95 96 0x942037e800050003a0800004 21 p4 c3 (by decide +kernel)
private def p5 : List (ℕ×ℕ) := [(12,0x44520f5e0c5691146a8b91aef20246489203418ab01e222dc10b400d06a94800e74900013c81106b9c80777c728175925111ce35ce4),(12,0xf7c0ac9217a0ae46c6c97a2f45212cc86b259a58a58bc4febbe138a42f46c8940ee30e4e3d20410c74af4af686391b236120e297a2fa6a1a404a07eb5af0da657822c6436415c8d84825046c6c979f10c08e4358cc622b4df03da50f5f8debc076d4193a2bc580bd0572365a48d9282d245240008832f782657805624),(12,0x2510c1446ebf2dd79c8658d11f5fa6579c8458c846f5e03b6a00313d02dbc334d0b6f037050318b496923615cbd17d0000407903f18f78fbe1dd7838c68364000b484825046c6c98205d00011c86b2d7c439ca416923615cbd17d06900080f207e96af094a12828),(12,0x614269690904a02b97a30a1e600202256e56dd6d62137c0f6923afad78c70fad200422a004125046f5e03b6a00473d02d7c494d0b5f04b050264b49692d25a42417c000000216cde35d7c3baf14238c68174520b49692d2120be03480000216c5e),(12,0xb28a04a2e8a8048ce4a02d781f5a8431bbf835de81d7c49448ebe268091d7c3f5e2fc718c817f8085640dfc042d20b7e19a245bf4272024),(12,0x94d225a1e03241208d91b1b2618c948d43580ec90de2b61208d857364674cea0c4f738b76f0441ae72034812c84b08fa6916fc74be2a43184803d9600c8375e0323a7e37c318406474fc6d8630804a0c968),(12,0x2f782a409177cfbc5f83217c0905a4b484830c675000010076b7ef11bbf835de8175e0dd9a175e946f814024910c8542547217c09046c8d8d91b2364be20d43582c6cb7b13afa578cd22433a6c8d91862f5c05d03b03d18d581a458a0),(12,0x6f5f7af1420c86c4001690905f4c319c8000803f06b5c3784a5a8288dd7c49c81a03b7f29a3363c5247d7debce40c86ac2b91b0905f4c3199510c803f06b5c1781244a28094bf03e9503dbc1ae94150a1350470835da4)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c5 : Before 818 wire 129 :=
  extendBefore 818 wire 116 96 0xa11003001000400010026020 13 p5 c4 (by decide +kernel)
private def p6 : List (ℕ×ℕ) := [(12,0x90748d000f53a001fab400128a04a0f32a07b7835d282a1dd78fb02ed405a5f8274a81ede0d74a00eebc02ed4003fde85b7a515240428),(12,0xd0a4f20d94901cc48000b491b2365a4b48482900008000203c6200046cae11b2d25a424155303f824800040cac40008d91b23615cbd17d2c4210880f207e102327100023646c8d91b2505f478084211108335880011b23646c8d91b25054842108444115c44e0747000023646c8d8c22f45e87d084212e3813a1716200046c8d91b0005e8bd1bc108427394667105e5780066812833c28),(12,0xc17a001b45046023cd0f6f03d0502848d91b23646c0017a2f4210842738cde21f5e0e8681f5e108e81ebe118a81ede129282afaf09cd40d02f3480008d91b2d25a4b48482902100000203c62),(12,0x7de2c8681efbcbc11ad414e2fa3648d91b1b2538206c6a1acb96f1662fa1208d8573646c80fd0627b8b92f16f2fa1208d91b2505bc2050211101b6f1299f00f9483fe09e590b139f06e07d9c0733e01f6907fca8154e42d083482d4707d78015a8),(12,0xf2f035b50467fe0d17a01ef8ae2a07fe0ce4a0689017ac003485c2905f4241692d2364a4a100002cb9ef1702fa120b49690906c80fd00002445af0f2f03fc5002fa681a3ef164340002e6120be84823646c6c972061063420d43597366),(12,0x3997807de80933f03e950427de02f4a007f2d03cbc12b140d79f826e6867f0498320002e6120bd0002d25a4241b206106340138000902ecc3cbc12b140d79f826e688cff837c190001730905e82b91b2d2120d4830831a009c800497466),(12,0x405cc2417a0ae46c2417a2f00c20c68027219004eba730f3e0577919fe9f3e2ac2bc4833f829ce4233fe0c54901d948000768001680905e8bd6310802d82da009c2b66048aa1a00771d03ff08f35046069bc00d15c500dbdbc27520),(12,0x1625900b534833f829ce40b3be07d490071480905f4241690905e8b9e308400080275d59867f0539c928b3be07d4900a134833f829ce40a50920f3e057790a7cf815e24)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c6 : Before 818 wire 148 :=
  extendBefore 818 wire 129 96 0xa001200000400013833f6000 19 p6 c5 (by decide +kernel)
private def p7 : List (ℕ×ℕ) := [(12,0x2cf4069ef805ca81a240d2501a7fc05692020290134be8482d25a42416dc603cd0000177d77660845202697d09046c2b97a2f38c079a0c40274b55db9834f7c02e540f7c014945a3447c15a38f2f3cffc1ee140ce290000bd17a2f45f7180795d907903f5d77879f24e294a4),(12,0x484947a034f7c02e540f7d9de0e14e94024246f40499f81f4a819de0a74a0120d9681e5e0958a06d3e5e0619a01d9730905e8001692d2120bb830831a009c0002f2af1cc120a40482f415c8d8482fa5e318401390c82035e19879780dda8),(12,0x11b23646cae05736452cd43100afd22db880011b236570ae0572f45084220158158138408a4c401f8a000046c8d91b236120bd1d310842121445f100023646c8d91b000768dd884210a104b78a317a5e40c00cd016e5e0018a02ecbc003340048428048021a00191d00149a8),(12,0x2415cf200b27800016923646c8d8572f45d800a18804e296233104f23646c8d91b0ae5e8ba90d431009c2b57a621a24530c80008d95c23646c8d8d92c06a50d4358536200046cae11b23615cd914b3528627a45b71024453482412cf20002365a48d95c0ae5e89a88002015813a179e21a24470c80008d91b2365708d8d92c06a1a943585362),(12,0x1dbefaf1ccb400023646ca41482d2120c50858c00006e29f100023646c0014421e714d99a86113033025e119c48c5269c537c05a05bc231480673400349e00005a48d95c2365a4241550001fc1240040cac40c48d91b2b846cb48482e44303f8248002f232f1000236570ae11b2d2120b103a82483f8248008193880512c82417cd200023646cb491b0ae5e8bb084001009c52c4662),(12,0x76f89750b400023646c00144236000e29a7350c24a0620e605bc12199dbefaf750b411955f1ecd00002905208d90f38a6080840a40840c40944548dde01e47400fa6a1dbe1af750b4203288510d91c403903302fe0ccacedf0d7ba85a11d90f2886c8e0812819817f08d56025e389a8),(12,0xc850a281b29230a240005a4b491b2365a4241480000200101e313b7c2743400023646c8d91b2d2364a9884210016117880850500488e876fbebdd42d044bf9266800014829046ca21b22c004205204206205f233b789d90f21e510d91b203305f03302fe11cb40459a8),(12,0x1a113ad3483b7c6f3d0646d288a0a93e06400046c8d84825046cb484831e6a1811c8004841661dbe1092a0323292802a4b40669c3d00d087bc83652488aea241dbe379e8)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c7 : Before 818 wire 174 :=
  extendBefore 818 wire 148 96 0xd4068e18a784043260000008 26 p7 c6 (by decide +kernel)
private def p8 : List (ℕ×ℕ) := [(12,0xd08494809085a4804545901a1396900a98f20d1253c1925045c2800011b23646c8d84d33a6acd4350cbdbc5eb8802aad40edf0849501909ba50642b656568),(12,0x34494f06408446c8d91b236134c3180350d43079afaaf9c40d08494801374900ad8b2034272d201531e41b29253c2c3212825e5003423646c8d91b0e45e4bb08421097c4b757be21dde12f1a0c8038e8),(12,0x36fcb094527af2004ade80096c5046022cd06406c140241f0c80158e4068424a404842d2494901a8b2034272d201531e4),(12,0x2b2b7e52ca4b4002b9e86efbebc9f8b415959f28a50da06efbebc9f8b415959f28a505a0012c74009a7a1bbe2af27e50d686ef8abc9f9415a0948bc276f4377c493f168),(12,0xe8d2a64506429e0c80008d92809046c8d96909063cda043108009082cc377c2125407426e941d0ad8b40ddf09cb50742a6450ddf0a783400a60a005d1d0ddf7d793f168),(12,0x10c6fbe54c1cbd129319a41c978c8472802e282384017341d0f405037bc25e341d05c1d00389e81bbe1092a03a1374a0e856c5a06ef84e5a8),(12,0x2409e9400475680114d401167a04810c8a08cd003cd0252341407bf7841c680f7df0859501efde10d4a10856c5a05ef84e5a8),(12,0x1f9e0056a024539e802a514118093343f3c2cc1404223646c8d8002f45e8bd0842139ce081887e78414681f9e1074a079f8424a827ff30849d00008d91b236000bd0482d21209e88421013a00042fbd518bccf25600668)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c8 : Before 818 wire 188 :=
  extendBefore 818 wire 174 96 0x981820080400940340000000 14 p8 c7 (by decide +kernel)
private def p9 : List (ℕ×ℕ) := [(12,0x11050ebf3a78781a08211b00076902204a1a1002d34569d7e14f0343400023646c8d91b2363b8c61a86a18868668311f43b48111842005a67e90ebf00cb43afde9e029e800046c8d9692365702b994108002015885884c40008d91b0ae768ed1c01088a840675e00046c8d91b2b85702b9a11084402b02bf0cdc518bd4f18200668),(12,0x11b2d2000ed1da392200210811fbc667f4f0a49400023646c8d8ee1dc46c001b9350c406521a02a3300023646c001da4087b4d4342005a342f00023646c8d8ee3b47a0d43100e6047af1fd408810fec00b6033e900163a1d7e03a5a00011b23646cb491b0ae7544210004507ac43d3c053d0ebf0174500008d96923646c8d8573aa2002862283d62),(12,0x8d91b290520b48003a421630004054e23fc43ca21da3ac12606607300b3580332d03d3c053d0f4f0bc4503d3c290d04fe9e1492875f85bc351d00008d91b2d2520a40003a421000052043015388e81da28850ce8400e40cc46c68d61e9e029e87a7816a28),(12,0x8d91b0904a08d91b0ae73842102390c4f16fcc1500c9215220e1a400046c8d9282505702b9c810881be056056a4b9880231500218e81e9e029e87a785e22827f4f0a49400926a1d7f08e7a38d4b43afc39e22968),(12,0x7d78b27a08838a2800046cb48482505708d80032c200011c9432fdafcccf4f06d3500008d91b1b25e8ed19e350d650d2921bc3d3c6505074e9e561281f646c241c5408768869016c0905a1ca46c241b240880c869400b4d25a00046c8d848364768fb9a86942068ef00ba390a83e124),(12,0x22459688fafde9f06793d00008d91b0904a08d96900075c4210239000805dcc03b9681e9e3c9e875f9520514468c8e1f3c0f9e3785907cf19412079e3492400046c8d8483643b88d8003906a1a405e43412e6600046c8d9282f4768a78844428384d2de),(12,0x324f9683254a13d00008d91b2d21209411b00075c4200011c86805dcc0008d91b0ae5e89411b0006dc422013a0868170cc0008d91b2364a09411b0005144211011c8605f18598c85fc971d0441f0b200023646c8d92809046c2b9ce1085a043313c5bf31d62f44a0ae0573aca4015815a82cda015cd4044631500448e8),(12,0x12a4a00b935011b7318a8027454190a71d0442a4b24620c2c00559a0230327800016923646cb496900064000100005ff5fd880011b2b846cb4969000674c0fe092000096c966200046c8d91b250120b48003ae210b408600402ee6)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c9 : Before 818 wire 219 :=
  extendBefore 818 wire 188 96 0x8602a801109e00040cbc92cf 31 p9 c8 (by decide +kernel)
private def p10 : List (ℕ×ℕ) := [(12,0x1d940843c8d8483650025031073902eb40778223900011b23600126857290120cb9a8602d0250290219124cc6c92690f2ba6584740940cc91c69d600046c8d91b1dc3b8941ac350c4113041907bc40008d91b236570a404838812e48a12e16a052043235188eea0421e574da400940cc144d3d60004d0000678000169236570ae11b09058800a528640c9c40f48d91b2b85708d8482e643529430bc9a6c40008d95c2b85708d8482de6a529432036e2),(12,0x1d7e049e875f812a28009cf00002d25a48d95c236120aa8000a50c8195881891b2d246cae11b0905c8800528617919789d7e13106877781e1280a82a6a0885fc171d0540649200023646ca4168290120c581a8d481a83781481081b925c40008d91b000510ae14809066cd431a983b814810c89366),(12,0x8d91b0007687711b090680d43400e4869170cc0008d91b2d2520a40483142100005204206e29f100668a00394d0ebf7a78761a00016923646c8d91b1b254c00a1a86b08bc4000b491b0ae768d919a0008a81ac87cbcebf7a786a1a01891b23646c8d91b1b25c086a1a86357355881e91b23615ced1b2356431150e127bcebf7a793506800046cae0573b46c8d3988056a870485e),(12,0x2514f09db50ebf7e793f27ab4005e5a00433d0ebf04f45009144f00002d25a4b491b236120a40000050c80f1882b91b2d25a48d9282f44000044013bcebf04b0d00008d91b2d246c8d8d92a621001435845e22a2384a1d7e17f450b8e8),(12,0x3afc29e0d003382801bc943afdf9e4fca6ad00349a875fbf3c9f8b411955f28a50da075fbf3c9f9475a005f2500309a875f873c9f9435a1d7e1cf27e50568),(12,0x23646c241282b846c2419c350c08e4a1a45c730ebf08495002d8e801fcb40ebf7d0f40043da002223c00808d91b2365a4b48482ec41080000ab8aac43afc272f43afc1dd1401511e004046cb491b2365a4241762000200055c5562),(12,0x11b2363646c91b236120cd9a86169350d224d9809f05077f09b2503a88d8483643b88d84836243480bc8691aec4d7f09b2500008d9283643b88d84837662480bc8690bdc4ebf6b7a283a00011b2507148795d31a62480940cc21cd6de00046c8d9282f415c8d8482de2111004e432036e60a812690a8561e432131064),(12,0x8d3503afc21254110b11d0542d4920113852c01509cb48547b157790224a9680a92e7a1d7e2a88a1d7e2681a088529a8)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c10 : Before 818 wire 247 :=
  extendBefore 818 wire 219 96 0x98011c04200005446d206df0 28 p10 c9 (by decide +kernel)
private def p11 : List (ℕ×ℕ) := [(12,0x6402c74110f48b2044272d2110ee8f2110a783200023646c8d9280905a42418f350da043002420b30eef004b4192a019e8221d706400046c8d9690904a08d84831e2100008e4348416600046c8d8572f44a08d8482de211009d0432036e600046c8d91b2504a094138108444044a0d862),(12,0x388d91b2d25a48d8572f2210000216e901c43d3c213d056a869e288fafe7f4f3be696681d7e0f96875fbd3c213d00808d91b2d246cae0572e821000402b603601882411b23615ced1da2f02111500e1157781591b23646cae15c0ae5d8421100ac0ac94d2b6200da8d001ed4a075f8424a8),(12,0x27f9e1a30241f3c372480ec8d91b0007687711b0006b4d43400e4862511ab987a78427a00a44511f5f84d40a0dfef4f0dc9412223646c770ee236000d910c40652181752ee204046c8d800408810d19a8680169b1b02bc0138e800b4b43afde9e109e8),(12,0x592d0ebf7a78427a01011b2365a4b49690005c042000003651ad887a78427a00a44511f5fbf3ce9814111a1b8a007646c8d91b1dc768d69a86201c9288d5bc0209681e9e109e83254474511a32fcf22614e24),(12,0x6846c8d8482505708d8003606a1811c94325fb03cc0338e801bcb43afde9e5e34af40f4f0d2bd0112911446a873c0901011b2361209411b23615cd71a860472188a4bd9875f83e5a1d7ef4f231a57a00351500278e8),(12,0xf4f0d2bd00522288fafde9e74e041400fa5a07a78695e8322488a23ebf7a79d702803461b81208d91b0906c8ed1af350d283049b3bc3d3c34af4044a44511aa135024),(12,0x460e4b411a31dd212f001366903f9e0c71e48cd0e781202023646c8d92809046c2b9ae350da043311497b302023646cae12809046c2b96d10812740866226096bcc0808d91b2361209415c0ae5b44210837c0ac0ad304b5e6018cd400ea2a00891d010e168),(12,0x2b23646c8d9280905a4001ac350da04300095c956604046c8d95c250120b48002ec21024e810c0025336998321ad5a0c952bcf401667901011b2d25a424128236000b48800002390cc22c1f3468875c0901591b2365a424128236000d60840002390c4ae4ab304223646c2b97a25046c00175108804e821983582e6026472110a32c805e160)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c11 : Before 818 wire 265 :=
  extendBefore 818 wire 247 96 0xe2680801000023000001440b 18 p11 c10 (by decide +kernel)
private def p12 : List (ℕ×ℕ) := [(12,0xf023646c770ee236120ce10c406521a46db1054382d4112b79c70e820c3b90210f2ba6741040e40940cc144dada0101a5019104950641069d044014b201ff40ab00083da40fe7831c7923443a684424),(12,0x23075c0800eb83004823646cb491b236120ce0840050d24c3882a11a282b1f5f8426680405a48d8573b415c8d8482e400114a21986585e605646cae0573b415c8d8482e862015a944330ab09cc3afc36ef43afc3924511f5f84d40a1d7e13106837f80a928),(12,0x808d91b0904a0ae11b0905f0421023928640d6cc3afc212543afc0d47400384800272b001dd1a08c1d3020029e0c01208d91b23646cb484833821084004930e20084b43afc0a4f401db1a0),(12,0x3ee14001e1a00512503afc212543afc410740eef0f7ad0ebf2a623e2f4008a6a075f8424a875f8820e80888e5a1d7e54c478de8),(12,0x4046c8d95c23646c2b9c221a9431141c71000236570ae11b23615cd09a94a189e19b8802f690017f160019cd000d27800016923646c8d95c0ae65000a188056216213102023646c8d91b2b815ce110d43100ad41c710002365708d91b2b815cd09a943100afc33710682e2f4005e6282300f668),(12,0x1b7f18874d0000b491b2b85708d800354005294330eb0dc40008d95c2b85708d80036e6a5294340b8621b7e398e86df86245a06df8fa6a1b7e1872286df8f3cc18344a967cc298126007534003b9e00005a48d95c23646c2b9940029431042c4262),(12,0x27c9010cfe3f9e0234cde195380da0ee236520a400036807240210290218109bc46793c302f01d421046c8d91b0007503ec86a1a02b2f01226a00954511edfc63630e9a0e87c9e645fc9415149f31a62ca01b7e45a28),(12,0x5a48d95c2365a40019d0001fc1240025b2598809b2d00ffca935012e2282367f2c43401f278fe4a1b7f493799732a74119bc3022e029bc3166e039bc3028e000236420ed0f921080cc40fb4c50410fb199788c49860)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c12 : Before 818 wire 290 :=
  extendBefore 818 wire 265 96 0xe1106818c396800121000904 25 p12 c11 (by decide +kernel)
private def p13 : List (ℕ×ℕ) := [(12,0x3222b390c86244903222d590c861c7900011b2501208d91b23615ce71b40866a189e2df9804665400904e86df86c45a00033504646a8fe282308de286dfc64868c668),(12,0x8d18d89897808f6fc453343ecc09cf41332365206c91b2b846c48c1b420cc0fe092246f044190501efc1b0d075299112822cde0e8e41f04a02411b2b8520001dad02184b85a814810c187e21d04a0e290f288764106404a0660726e2d0fb2501208d95c236001026810cd4a180b4906200046c940482365708d8003c86d0219a9434131e6),(12,0xf47436fc3622d04433cf0d4b50642f0f20002364a02411b2365a4001d736810c4200201773110332d001b9643318bc6bde400c8bc91a31b335712019e786a5a86df816a28),(12,0x6dfbf3ce29655a013f870ce86dfbf3ce29635a1bde1bd1286df89bcdd9b93a004b25046124f404417150743661d04449d84cb4001a7a0220b8a8),(12,0x234499fcfd99f781b7e27f0e19d00008d95c236520a404832e607f0490210290219124c44cfe1a11208d1964f3f64ede01b7e1b76a1b7e1c92286df84c41a00590505ff10b89400ba7a013f870ce8),(12,0xdbf1379d50e83ac768a215d36100390330870b35807b45003fa686df874c1a07fe3b84a1b7e27f0e19d0000b491b236520a40483140015481081481081b8a7c4dbf0e783447b7e3ff306e20a1b7e1350681ff83a928),(12,0x28cf436fc59e4fca1ad0dbf16793f282b41292784ede86df84fc5a1b9e6bf28a4503a0a21442365a4241c503112503100246e6f00da5a008b350dbf0eb83404784a1b7e27f3aa70ce8),(12,0x1323a1b7e1e91681b7e1396a1b7e1dd2286df853c1a00a90500579286dfbf3c9f9675a00ab3d0dbf7e793f2cab436fdf9e4fcb1ad0050928)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c13 : Before 818 wire 297 :=
  extendBefore 818 wire 290 96 0x800020400000040000904000 7 p13 c12 (by decide +kernel)
private def p14 : List (ℕ×ℕ) := [(12,0x6964321dd2d2f2001249000d2c86631db416f211835af2468c84d03c481a7fc1b2b2190e48f2190988320002364a02411b2b846c2419c36810cd4a1a45c730dbf4a2424a8),(12,0xe87cc6a0021450012a681ff9d1de0d0000b491b2361209411b09063c00a1811c869082cc3ff3a3bc1a01891b23646c24128236120d610d4302390d2621987fe74778340002365708d84825046c2419c3528604721a45c73110013d0190849480098e4),(12,0x36fc2620d05ff10b894007e7a1b7e66f3d2153a1b7e26f0df9d00ac8d91b236570a404833212e48a12e16a052043262388049634003a4a088361e81b7e1092a0e87d43a06f787bd68),(12,0x11051350643923c80808d92809046cae11b0905f0da0433528640d6cc36fc2125436fc43a1d00269686df88646a1b7f18494511a321b212f00dbf0dbb50dbf0e491447b7e135028),(12,0x230761a00672504619cf40dbf084950dbf10e8740def0f7ad0dbf1ffa191a82ec4a08d84825046824176410c1be0561fa8119880593d036fc2125436fc43a1d00a6168),(12,0x11b236120bd00023646c001d3108480271085022fa80011b236000ed00023646c001bb108508084205d4b7a802eeb40088da801f4f41107f45022020c480008d91b23646c8d91b00057c42108421313b12cd1a344b58079a08e5026c50420afcd001d828),(12,0x110f8bd0e7f8c7fceba011a02c499a81cfe1092a0a87ac3a02a1e14a0221e37a1cfe1db22873f875c1a00011b236120bd00023646c2418b350c8027350c06e49754623c2d00469a8),(12,0x46bfe0038a0841759a00b3050462cc34058b32d00388d91b0005e82411b236120be8842027408424101d4049868028cb405086a02c7fc34a54190f5874058f7814528)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c14 : Before 818 wire 302 :=
  extendBefore 818 wire 297 96 0x800000229000000000000000 5 p14 c13 (by decide +kernel)
private def p15 : List (ℕ×ℕ) := [(12,0x113d0644ae4511a1748c8099a0865004c511a184b98099a00013500029e82a2572288d1aa57c03cd046dfe0038a234243e46e68233ff4b600de8),(12,0x13d7c04e4e111ebe027670840730600c073160c28d92d2364c39dab00162e562968009654005bce8012ca50006968005cd42512b8f41d8e54ae01e28),(12,0x4246c98636415ca414837bb01df8de4ddcdd5e08821cd8142a22647cab04b5f00f93801991c09af807d9c21540626e019a03157057c0c64e118ebe560c6ce1180ba6e001755c),(12,0x322d9e02e83646c948236364a40571270fd099a1ac1222b711b130c5208d8d92901180ec22e86b048b15bc4edf8205a03eeeec531c05bcc31281dc61cb785281b820863852a53b446c6c98638a5e8a403ad80ec096c092d075711454256bf8926a08d2e892890ba0d91b23648d94829015c49cc2d2620528488adc404fb8205a0),(12,0x632d01d5c45150357c67350fbb2ff8da8a0898d91b23646c9691b25200d40d40d40d40037f37d89af911a4101b030c5e8bd14811e07619e04e14a122c5ed1c130c364b48d929015c0eec00582458b5e2764102ae060c6c8830022e0757114541efdbbe2c9a8),(12,0xd75e459602dc364c313a2903646ca64d82dcb9c0d40d5325e2d2364c41e42f4364161bd025b01a2ac434c31c52f4364e1422c0ec096c706d1471b2618e297a238523603b025b147b474eae228a81d7c7b348f767ee3e9e42784ccbe9482363646cb19845d81240d40d58c5e24d9c912e0051ca4195ee25c45ab80288e8),(12,0x36fe913a9a00cafb916680a991f30c364bf0d91b2c729976637635035389780854d01d5c451501d25cd43eecbee3ea282c23646c8d929046c6c8d90bd0990fd0990490350350bd8895ab822de43d71542480677ae00159075e43820),(12,0x1f761768a0941331b23646c9691b23649840d40d40d40038725f89b6e1560a0325689c0c95e370325895c15447cc30d92f6364c2b1fa65d812c13ecc7af1c6310364bd8d930c4da4de09609f663b68d91862385a46c96b03bb02a826d8975a3646186c9692385ac0eec09a0ab625d68956dc871d04ab6e44968)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c15 : Before 818 wire 324 :=
  extendBefore 818 wire 302 96 0xc04110107980400f82040208 22 p15 c14 (by decide +kernel)
private def p16 : List (ℕ×ℕ) := [(12,0x9428306004faac0028242c1285060c000e5600090b05a86c98636461c7fa67d80ecba592d33da2f2364c31b233c365926c076c8e366c8ad15c21a618d91871b2c861160765d3664168b28d930c714bd0fe4cdb01d812876a66b41d5c4d6540d5f50e9e5a8),(12,0x69a03ab89aca81abe0d9a8255b706514117ad83a1a095fb83a39009fb83e490b80d91b23646c97b1b23644a40d40d40d412c13c0d46be22f23646c91c2d2360bcd80d40d415413422c445e2cc3646c8d92f45e88e327d82c6c04f664d780caf7045ab8022098),(12,0x1a0d42d01fdc3d15096bd7f0ec941957704cc485d06c91b2903646c9480ae24e0ea09360b1b0488adc40f57822ce084986bf4f69a5e007d5f131b5042bee2658a004ee341484ea7400a0568),(12,0x1fb911547200ae470944a8c8670d09861b6364c29a103b0d7205b2688a8b44a33d7c643e59c3ee544f2400a883e5582f03646d98633a6cac40a1ae0d7c187689dee0f95700c6c80045c280364c319d33a4a097ec0d7c0371e96a106a068),(12,0x12aee07d3a02eb8275680eae07d7a01a2f8a801a49402731a82fbee15774fea28a06afa731a80c8c25700c6c80045c26e364c319d30c521956c0760d7665368d519d33a618a404fe701ac294245945a),(12,0x2c4418ce99d30c36597c0df80d762cf68fae2e84a0fee10a6a1d7c2c8ae780bd0d91b2618ce9b2b058d81af9e689d55c1f314355c1fc1405d266618ce99d362cba11607610bc65b69abf086f4d004f71e44e168266618ce99d14ccb21160d7c0b738b68a918633a6a0f201e835f015d95d6),(12,0xb7988350674e281e8bef38ccab011a2a009b25045aff321a8030bee439a026a4ccc31861b63646c9c684583586b81a81aa69bc4425cd401957ba85193c835fc91450d5b8437a682984ccc319d30c36598c22c0ec1aeccc2d3db842a9e0),(12,0x48ba0e01d7c485800af030112c46c044b32b05bc7f0a833a674d90768728bf842f19bda308648ce99d36220e18a10bc66d58c1188350674d901e8bef38cd6b044a71b0112a4ac15c1fc2a0ce99d38a1da1ca2fe10bc66968b919233a674e1883862842f199d6)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c16 : Before 818 wire 335 :=
  extendBefore 818 wire 324 96 0xc004000808000010101c8000 11 p16 c15 (by decide +kernel)
private def p17 : List (ℕ×ℕ) := [(12,0xba0d930c6a0c40fe397b01d9ca9319c9b465cc91a833265c41c314bac41d9e560680667000d1385906c9861bc404c30d9143b01b88085bd850de06812470b10d930c4046f1881b29af60b710167726f4d7780050b058c6c98836e6207f096d86f49b498c4b5a2ee364c41b7332365356c37a5d611acead17221a618ce9861b2ce61160760d7667168b18d930c674c311c12bb01d835d8e45a),(12,0x2db84a5a00c2eae119e875f6af09d1218b1b2364c49891b2365a0c0d46ec6e46ec0d46e5e2e23d8c919d324364e842346dc6d46cce7da33c6486d1801b267841c2dda047442359fda2fa648ce8da1fc5f4e743142dce6ce64995a2d2364c919d3243f99f42346dc6d46cd9eda1bd812481bd82e0a0b412ee0a9a02c6364c319d14c3f87f096d80ec2dc4bc4bc4b5e),(12,0x1089d7b51ea2468051e35042fee29b8a06ad8021a06ed8265a06ad8069a07af83e4a0875fc1d350d7b0641516fad8322281ab6108680aee118e8),(12,0xa45280149b5042bee2658a0052a3404abb81f4e80bae09d5a03ab81f5e8014ccd01fdc53a54008a4a01478d410abb8a5e28),(12,0x132238378ce99d33764a990429d1b45b4618c319d33a3786e81e835f00dc405a25a32a674ce99d32a4d7c08526b6875806d03041c8317d2fa5f4be933a00fc0fc0fc3cda1fc418be97d2fa61899d007e07e07ed0ad01fab899d28018cd4028527140a94c252a344a2d5fd49a658a03eb899ca8),(12,0x448b2b05e47f0a833a674d40768728bf842f1a8da31c648ce99d34e20e18a10bc6a1582dfdc1b450356c7f0d0eab2bb9023a0c18fe1fc5ecc01874d512f4d94d91bb69f68b99883503706d1a803d17d17f69d07b69b68ae0fe3106a0ce8da6990ed17de05bb4bb460cc31a83506a00f40eda578d26b17f30c674d41b703d06be02bb48ac25c8698633a674ceb4784581d842f1a35a),(12,0x7ab84a82808932370c9127cae1841fc2a0ce99d33a1da1ca2fe10bc6ad682a4d81817e364c919d33a675aac2343142178d52d193324674ce9a21070c5085e353ac4ea9164604c8fe3106a0ce99d0e50ed17de71a95a0aae3d8a80aae3e9283ab8449a8),(12,0x1941b26046c99235011a09675611a18a752d4e01c1306106c97b1b2664dbd812c13c234badac5a02bcd41d5e915a8a00b11b05a86c8fe30c674ced83943b41af8d5ed1831b2364c919d33b60b108d1b7e1d3b4155c7345052bae3a9680eae3b9e81aae3ca68)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c17 : Before 818 wire 349 :=
  extendBefore 818 wire 335 96 0xd440000001210000004a1801 14 p17 c16 (by decide +kernel)
private def p18 : List (ℕ×ℕ) := [(12,0xdee0382823ed701c5452dee2a312827b5c5464501b7c090d052aee2a53a2d12daeaa553ad06486c97b1b26486d0d608d04b04f08d0b76b56b378122b71729095461b8485422b012572a9cd8),(12,0x9c9401286a0255dc5671442c93af6a2d448d01208cd4089468da28015aa5000e9a80b5d71b2b38a0342b18a09db5c53eb404b6b8a7de8),(12,0x255dc0fa7405aeb81f5680eae07d7a06ab8abe6800c41400722a0146e128050464a290661a80d0368a0553adea35448d00118a8),(12,0x2863ca02b38218d4800ce7f0ca8b84b08d9183b47687735d91ae60072d6ed0fa23646c8d8ee3b43b8d43100e40e4eb5e0bd57000cd002ab0a0055a5402855a9404855ad406855b1403aaf81f468),(12,0xf5788bce42977e23d590a45f8654a475f15578655e4000520a41692903b8e96300001481c8a9bc050beac0143263400be0201418c77472604a01f5c2fad23eb864c7906b7b88f424),(12,0x27757224d43aac55570cac50540a41482d25a0a8053e00005b0a7681cfc3026c01aa19946000148210768ed1fd0210290fb84067da2b0ca4907af0beb48f5e1931e427f5e1cb8906bf11e8483d7863c64),(12,0x1434ab00509f3404e0fcb38000b49690905e8ed19300008529af5e0b48d19fd4807af8da1a00a418e829fd71b4b40f570bebd0f570c991413fab872e681aae44828),(12,0x1ebc33a12075e19f1903af0d09c815f96a291d7c555ede49af20c62506c8a21443b2083202f0330391bf6848d113b4834a30d00d0d18901d1a19d0801a1a12706a91b0904a0771da3b24303882081cc0ebde)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c18 : Before 818 wire 362 :=
  extendBefore 818 wire 349 96 0x871a403000800c0000000000 13 p18 c17 (by decide +kernel)
private def p19 : List (ℕ×ℕ) := [(12,0x3d5c34af43d5c58e45047aae1a99a1eae1a31a81eae19d0a25eab1555d61a4d8a01ab34d2ac002cf4907af0d2b48f5e2c71e423d5e1a9891ebc346b4d64),(12,0x3c8b491b236364a414f0028608306d131780016923615cd91b23840013dc8138bceeb9fd5c39a9414823646c8d8d929051f46a18ecc47cec5e775bd5c232503f08d95c236364a4152075a50c1060da386f0002365702b9b236473cc402bf7202baf10923646c8d92825055c4216810f4382f00b15a81ebe2c91a00a048e81fae05968),(12,0x7e91b2f6298e2a0303104b04f07b02d3bd689310f3c87910201981282b8168afac4c4a100038a7150202287f816f00b4efda1b046cb48de38a8080c4134156405a776d520b6b9bd0a4273f09d9b006a850518000520839b238a8ec0840a5aff805a46ad1592b846cb48482505634092001dc9db9dabc013a2800ad343badeae16928),(12,0x77582d9281e446c8d9691b2520a788400041836898bc150fc1453ef6fd737a150028920221abe9e286d00c62365a42415d21e80c8000388198128dfbc44e89a680001482905a4241c53f78c001202d1597822208dc068865708abe2289c),(12,0x10623646ca417a4064310294095b05a00046c8d91b2905e8f71a862052a936de00046c8d91b2506c8eb1a8624a0166f0002b846c8d9282f4736943110a0f7780011b2365709417a39a21100ad0a0f7787758425a00353d0eeb06145003199c2045a4b49690904a0aa00000021e89cde2a446cb49690904a0a968000021e8f05e1dd61ba68),(12,0x4290e2800890384848d95c236364c38ee161a50d60c71ef786611b2b846c6c9872866a50d60c76c5780011b2b846c6c97943a6a50d64dd3c5780a379600a0fe6800011b2d246c9417a380200088f0cebc051cc701d0a3a820028ee2708391b236520c38ee20e431029431c2fdb0de),(12,0x28c0e08323646c8d8d92f476886a1aca6cb7809f0b813c8d91b236364c3a0121a86b172b64bc0808d91b236364bca3e21a86b26eb63bc3db8463902a4782477b3f78d052111a4995c20c570a40d92f48100ac0a4086c04a4f2d0a12b843cbd17a4021360ee0be07a04a78ed0e82b846c6c97a21e5009435809c1149dde),(12,0x27e46ca100038a6c87709a82287f816f00bc39de1d446cb48de36480c0c41341565013368346734379cb2801a4ea281fae54a681eae1692876d8578a82205a48d91b1b2620788014359b35255e76bd3ed6559e80005a4a41481b25e8da80005204361631c5788016923646c6c97a21e0050d60273c9788ce68734a0)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c19 : Before 818 wire 403 :=
  extendBefore 818 wire 362 96 0xf27807c583ce4acd48d78000 41 p19 c18 (by decide +kernel)
private def p20 : List (ℕ×ℕ) := [(12,0x6eed760a0e425046ca21c638c3b81640c40e415c0e4f45a214508269b23648101143fc0bf903cf68a45f85046477b00b3c8480a41482d2120d90eec600090178e3bc1bb8c8d241eec64ad21bbb5d8063908791b2f6298d920403104b04f07b8012b44fc8d90f3c87187709a81881282b81c873b452ca110f38a6c8771e6822812f00bcf2da),(12,0xef6068790377094920f76325690dddaec031c84e48d97b14c6c8ed01882582783dc09eda22646cb48de3647680c4134156501c9686b7172948008964294429a323bd81a1e40ddc64692076e099a4),(12,0x46c8d9691b261d010840058b95b45e00046c8d9691b25e9078840058095b3de008c120145e6520062590a510a68c8ef606879037709492076e199a43776bb270a8e4268508269b23647681143fc0bf901cb68a45f850c64),(12,0x119cd0e89400008d9692d2364bd1c110000b28f55e028c86242a0863900a248200214511404508d91b2d2364c38ee10800b063864bc19134ae000290520b48d92f46d718002c2c638af1262365a46c97a408062005809457da1bc46cb48d92f443c9e9000b0138229e9bc02285c),(12,0x7eb8c5e68b7badeae91d6ca503eb8bfda40a1871e47eb8c5112c485148d91b2364a09411b137a18808e41377876f8c25681a0c7de80a0b6790882f9e000b6138000b49692d2120d91cc00000940685e),(12,0x9311b2365a46c94823639a2000264124735e01fc120245e6320106590a45f8934a475f8d5fabf5a2f2148bf126948ebf1abf57e915e42ad5e2e51900011b2365a4241281dc810420001c41040e40b6201dd144fed6fd73b2c5e68),(12,0xeeb7ab8b65282be46cae11b1b2364af02683f82481a81a93e826bc3eb8bfda47d71838f20fae301891fadf5c6069214823646c8d9481b251f00920ea0da10611f878323996801ecf43f5c651140fd7190cd0eeb0a46928),(12,0x14b2664ccc49692bc7ee2467ea7e60aa7e2d10d28e790e320313902505781f7ac8d0f21d542805a0ae1a67da91622364c0c01692d67d6c3e91d13e73e5687c91b2f62a0e320403104b1cf0e981f1b4580a111b2f65a4b01f0b012c13c154f7da2cc46ca11692d25b0f7580aa7b67b27aed01528a07eb8c5e68775bd5c5be941582d246c8d8d91b2560001a90350350c10c1787eb8c5e68)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c20 : Before 818 wire 439 :=
  extendBefore 818 wire 403 96 0xff26b08042e64a60020c0647 36 p20 c19 (by decide +kernel)
private def p21 : List (ℕ×ℕ) := [(12,0x1eacf5c646b2001a36000f0b05a08d91b2f6600b402d8813c12c74416da2d246c8d97b2f65b00204f04b6d30345808d9422d25ecb013fb015412c13c9fda0dae3235a07558d85e836b8cac4a036b8d95681d563677a1d565576dadae28),(12,0x2ba46ca91c638c2acff40c538415c594feda2b846ca21d538c2af0062daa0ae2ca9bed0fb288718eaa270330390570d33f95a5eab161914190190d002e0e47ab3d7191ac800d8d801b1ab05f88d91b2f65a4b48258812c13c03a6d169236508b49692d20602a800068c8058e8),(12,0xb83903d7191ac83d58366907ab1b1c483d5918190bd91b2365ecb496c04b102582784e9ffb4641707406d7191ad035d563617a0dddafd95872013dc2b1380168d8),(12,0x7ab3d71533359036b8ccd681d563617a0dae3351280dae279681d563677a1d565576da4504d8a39e438c7684e409415e0502b1232365ec541c63b406209639e1d30401680293512f558b0c8a0c81d868),(12,0x3d58d8e241ead8c7a190377199a481db8cdda43776bf66a1c804f73104e134288718ea9ee0330390570d31cb5a5eab161914190610d00be0e47ab3d721333590c82e8e8),(12,0xd7de87eb8d148a07eb8c86687758429282b046c8d9691b2364ac06088000350c10c17804d0500349a897aac5864500d1cc341917c1d01b5c666b4193ab8cdde8),(12,0x13cae11b2d2120d91d8d024801205d6d9780011b236364c31b23746a1ac0770285788b11b2365a4241281dc3b8420004f42a41944ee22257d778d013e2ba674e2a04033087e016941ac3ac8d84833a714879422180df804a08a806f157af69e0c80008d91b090674e2222350d208502d6d7780011b2364a0be97a3582111007fe0f978068e3400d4ce80c8d6568),(12,0x6821381188d9692d2120d91d420000940a1de1ddca94485467e1c8f6e52859022588247bb0b5ea11480429322800ab0385188d91b090674d90ee407a180df805e9c6f0f023646c2419d364510d4301bf00bdb6de0c06f09c)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c21 : Before 818 wire 466 :=
  extendBefore 818 wire 439 96 0xa097ec08002481884124ac00 27 p21 c20 (by decide +kernel)
private def p22 : List (ℕ×ℕ) := [(12,0x1eae38f7a1dae0088a076b8e7668775856a2250f5e39b16401c88484448e5c6400046c8d84833a4a0771d0350d203704102f1a3882a3094907b71c7b48eee0e85e40686e8d9c),(12,0x12f558b0c8a0c8dfc1a0c8dc43a036b8c8d681aeab1b0bd06ee45958721f72a0f92019e46c531a838c80c0c41cc1ec15e081ed013dc1b1385848d95d36e71855a0681886a82b8b2a05b43c4ae9b73aa89c0cc35415c34d02560c8d3568),(12,0xbc144bd562c322832387068323850e80dae3335a0faeeab1b0bd0446b3509c0886a3607c91b14c6a0e31d903107307b0578370b401881429a574db9c63b40661aa0af06df589c95d36e718f701986a82bc1b756),(12,0x3dc8d91b2d246c941281080020eb8eabc21c8d91b2505e8bd128108880274208bc02d54a0071ad4034070d000c8e80c8d65681eae38f7a1dae0088a076b8e76687758e2c4a1eae39b1a8),(12,0x27f5e0a71e49fafbd7b55690c80d174b04e6829c6801a348600c91ab744808791b236120d917a2906a1a5eb372bc0328dc13e46c8d8d92f46c8939a86b7a4dc6f0f723646c241b23644a0d434817643aaf13f5f16ba48ebef5e2e9a4),(12,0x321bd0e41afc3ca520d1213d49089d214d0000290520a41682506640840a40840a427e42cef054810b843c8d8482505a09d1c50310590594136e707b025788415d2505a0941e40451d909f09f0e91e5682b95c2504a0ae1282f40560561be056056802778063148091cc920f5e2e9a4),(12,0x4fdec2af922404046cb48482505709416920001be056056dd6dd310db71fd344fd762f50a80feac2ae11a8023c12190de8720d7e1e529069f7922490897f870d013a2ba4a0b412836408a3b213e13f21db685e91b090574879c536043038819812f1055e),(12,0x1eee1764a00011b236120d90ee2506ecd43480bc10642f710d770f29d0eb76af96a8a0001482905a4a41283318c0000532417780852c44e159236574e29c514c1420620a205a0f6142d000236574e29e43c00e60620a205a0ae3bad1208548e1400c4ae11b2d246c941add02480049144bc0bebe0d77a08851a28)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c22 : Before 818 wire 491 :=
  extendBefore 818 wire 466 96 0x8ea0030c6483f00010016001 25 p22 c21 (by decide +kernel)
private def p23 : List (ℕ×ℕ) := [(12,0x11b236364c39b23726a1ac5d3c23d780011b236364bd1c53666a1ac04bc2337807aa140500925015f816291d7c757ef4c7906a928364510ae9b10419017819828b76b435dc3ca743addabef4c8a009eef3c2709a95d38a790e301982881682b8efac4d0a11692904a0d902282a826814c9065a),(12,0x3cb5a017d7c1aef43afc09514010a1d97809d9692d25a48d92809000001a04328b7875f8f36689faec6a21500099a81eae0c8283db87ed63193a08911b1b2364a412836440214e50210299377bc00a89c),(12,0x148290120e29c533e042052043202de379bc3d5c331502fed89bc6a27edb18589414eed8c3d6875db57c3945046cae1482905206c8d9a0148108148108b499e0214353384c0ae15d38a5e86c94683b828812d906da13e5b8ae9c52f456139d39c14409422dbc5a9c0db0dc0625708d8483646c8d69286902ef0a25e),(12,0xb091b236120941481b23642f50741641640a40d40d42f627d58d164d414823646c6c94823651f14304c824847e1e0134120444f1c8050a6a493f7b2f765a3c84a8ae9281dc6c8d9019838820817f1bd5a0a551c0a6802911247200023646c241281dc6c8dd9a8607104102fe0bdc414a8f45a0),(12,0x5548d95d38c7185437c81886ac03a5bdda28e46cae9b2364378a440c4144176451ed4fd76f576b6662a017d7c1aef400ca8a29fab09c4d03d5c671502fadda19ac75a80ae46cb48482f46c8d9100047b9e780454d004174540da7778ce524),(12,0x9f11b2365f4b490114c9d2204b6fb0552954e978eae0604350eaed5edd5dc1212f558d866875d8418a829a46c8d9692dc404530f08908ca64a5ca54785e3ab83f9a81ca46c531b238c78c0c41cc1ee00ae842d0d5b1dc3412f558d9e6897aacaaedb48a08e97438c718f209c949c015d07d6),(12,0x75d9d5e14150112846c103236298d91c638a0620e60f700576ff6809d028548ae9c638c7180cc35600ae9c2b1432ba718e31d50330d5802bb7ead2f558b0c8a06ad8ea1a25eab1b787401125a07558dcde875d8468a8),(12,0x13d562c32689faedeaed759c5400e69a27ebb1c585407f5635d1a8026c144bd562c32281ab63a86897aac6de1d00539681d563737a1d767578f528a8)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c23 : Before 818 wire 509 :=
  extendBefore 818 wire 491 96 0xa00000051501a00028980007 18 p23 c22 (by decide +kernel)
private def p24 : List (ℕ×ℕ) := [(12,0xa091b236000e299d2509d743016f00dcac5e003cae4a0758ce15523646c2b97a2fa4a086203c81fa109de22846cae0572f45f4941880560f207e80c9787191b23646c9417d2502108884212bc5a1c6b50011e08d003e13a007dab402faf835de807f2fde28),(12,0xa4140f5f270d401847f173951807af8326a0080f86875f6af084f212f290520b49690904a31800000b285af12b236510d919d250e0606205fc03770169d7655f06d140fa290520b496909057718000053e53af10a2886c8ce95d20e85605fc03742929b680ce3f86fc60),(12,0x4ffac29d922407a46c8d8572f44a09416d218804e870770542f880011b2b815cbd1282505a4c402b0274044a082e229f7b0f79d03b6c0d2d03d6c153d0efb03745138d35efaf978037aec5ef344fd763550a876d8179281b646c8d9691b26189408400580dca85e),(12,0x16b545535015f8ae291d7cafde98f210828c6c8941283620663c72041921bb43c0799b22ba574d90208f1828819828959b405f8965900bf134523af95fbd31e41ee510d91282507100cc0be4083243568f01b22ba574dac01440cc1450cd645e7149412737c05b20412a3431580a219e4),(12,0x7991b2b815ce299d1bce1e06213604bc03770d780011b2b843ce299d2326203b812f00ddc2de75dbd5c6f15044cae15c2365a46c8d9203f824800876872f0462b85702b97a30c6b00ac0ac0ac17c0f40edc25e2d0825a02a249e875f8f7c8a0ac5125344fd763510a87758d444a00a2a828),(12,0xf571d4f43aaceaf022282745702b9c533a6c81dc26c0979c1db69eae10a6a00011b2b83b8d919d29a62015817f00ddc4de1eae3a9e875583fa282a0520b41482d254029c1bc1bc000a7687ad8ee1a1d567771e474169236570a41692e0071106f00948d7b4420ae05738a3786f1c507709b0259080c8795e),(12,0x111a5196007a46ca41481b2618dd100840a4086c07687af00023646c8797a30c6f28603105f03d03b0d378deee45cf8125208573e24013c8d91b0ae714ce9c3218804bce38abc039a6875d84a8a82a846cae11b2d23646c89583f82480006a256f3bac6b62500448287ab90e1a8),(12,0x3d5cb90d417d56f575863d0000b491b21e714ce90c0000c4097806ee36f0002d246c771b233a500002017f00dd10de0695a2a02d3ebe559282af5e579a40ae46ca41481b23646c9742010814810893a208938adc413c8d91b21e5e8be9762180c41e40fdc65c5de0a142390885382014246c8d91b1b2618d810d43580ed0fde)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c24 : Before 818 wire 537 :=
  extendBefore 818 wire 509 96 0x88143821114010f1910261e0 28 p24 c23 (by decide +kernel)
private def p25 : List (ℕ×ℕ) := [(12,0xf5e901e48006e66c00d8d5806eadf41806812281eb896de2404248d91b2d2378ce8de108134156406e88af13d23646cb49691bc37842000154165c75e0214c50042f9a03f5b0788543bac6bb0c528),(12,0x1da46c8d84833a674ae1a86037e01bb8fbc040f1a008367416881ab4000e7a00214504f55da586069a1df76884f344e68e2c18028e2c38000f0412fae36f0a0),(12,0x3badeeed444a00011b236120c31282506b4d43200dc10642bb100ee4a41dbc7fa920f5e3b3690a902c7927ebe25aa832111b0242800331b82988d91b1b6618ce927350c1ae07606ee42f005e0709091b236120ce99d2502c34301bf00dc7bde),(12,0x4e06d86e0572b846c2419d33a6c4943482178e46f02faf835de817b7c1da4504fdae3ff9a00bf5df585400023646c24128250618d69a864044a00ec57621dee1ef5a02a4117a1d7e3df2282b14823344fd763510a8),(12,0x4ea850b28042001d895003fb4a002d3500110c3400a23a005b2d00bebe0d77a008c450efb07c4d13f5d8d6c2a27eeb7abc25128),(12,0x10a3a069061681a18234d7a0223b9e497bb87eedd1b9d890683e9681edc34ad2044773c92f770fddb4373b120f570d2bd0faf7af8ee8a01a11b2d21209415c2b8484400021e81b41b5c962),(12,0x17d5c2524515b255f589407f5c48cb16408446c8d84833a4a0ae1204efa1a406fa06d4ed88b43b16a068478680b58832480d0d2ac044692668254a68614d9c01008382d48d91b0905e8ed17a350c8528365e),(12,0x4fd5e3e7028ad91f589407eae0cb1a87ad8e7c2a03af8e4c68757bd5cb14500d0a41482d25a4a2926c600000b6881bc44c95a0703211b2ba674e29c3073031087e016b94b45608d84833a714f201883981bf00b5c9da2b64772b401fb58ff5e8)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c25 : Before 818 wire 549 :=
  extendBefore 818 wire 537 96 0x832080000400000300008520 12 p25 c24 (by decide +kernel)
private def p26 : List (ℕ×ℕ) := [(12,0x1fae0260a0346534668e1281dd655a889407f5c1962c81402c5202023646c2419d2503b8d81a86901b82081cb95c53feb7d715f115e402219d056c8efd6803f5700bbd02fab84a48a0459892ede68),(12,0x640ac743d5cef5db7bef591aae04e0a04511b2ba674d91b0073031087e25fb98b53f759d5dfa89400423608691b14c6a0e31c503107307b0578397b456c8d84836e718e301883987482bc1cb5a2b6476eb401fb58ff5e8ad505891401fab808e68),(12,0x3e3a0ad91dfad007eae0177a05f5709491401fab808e687eb82a0287758e2c4a03f570658d44bd562c32283205e1a00b41c8f573bd786efbd64),(12,0x5a21fb500121e8d03ddc511d056c90ed6805f5f06bbd029a0fb22877d87eaf0e411cd00ec8d91b0905f4941282f62109080894278c56ad0ebda80220a505a21fb50004868),(12,0x5a4b491b2b83b8e50000201581c8b7bc15c8d96923615ced1da200045414f119223b7900c911dc48dbe3de22f19000169236570ae0ee3ae00100ac0ac0e42ede0d05e5e8015dc5042110cd0043f0a004d150027928),(12,0x3eec22cf40f82363b87711b2363b8771880ca4310194a9e22925f0a18d04472771c49d0df729f7194ac84788d95c290520770ee0970b5029021029065737781d3e18b570768f91f246c00204406e6ae6643400b446de01ccb2119223b7906ef1d51236f8f788bc64),(12,0x3d727454129eb8b05282725f0ca8d0dbba49dc32a7413e2d246c8d9481dc3b8002a902102906544778942c12601e7c316ac119a143460e68f9290001021ef4c5029021801687bb4395c5821407d720c54129eb8b0528),(12,0xdf63ee4e8a42045a48d95c0ae76877000402b501c956bc051fcb4015a6a0a454a286fbce68f69a06892bc300002d25a4b491b1dc6f400000805e556f0002d25a4b480040870800002005a3e2f012a8a09cd1f534119eb88bc28)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c26 : Before 818 wire 567 :=
  extendBefore 818 wire 549 96 0xe300c040ec64000001400000 18 p26 c25 (by decide +kernel)
private def p27 : List (ℕ×ℕ) := [(12,0x28646c770ee2365a4a18f3901948000f3bc524fc28632011b70ccac855cf8ca5a0282520b41480007687701a837814810c00e4ac5e000cb2118a23b7906f722ac48df63ee22f2907a9692d246c2b9da1dc00008a0392af788c511dbc84e8db16e24),(12,0x129f71609c80139a42727e1951925df709b757e655642927e1431925df636eafcccac84e69176681cae2c10a09795c8c254129eb8b05280682a7a1f57392f865468),(12,0x7371608484bcdc8c252007a6909c9f8654646fb159b9c8cabc806927e143190ab9f194b40500a41482d2000ed0eec6000801c8f4bc3408d141388b712119f71178480fb9184a4),(12,0x522abc018216328700002d25a48d8574086e40001009602a2f118a23b7900c511dc481efb94fbc5758272011a4e80681a5a0681b9a80124f24ecce8cf1662427117624),(12,0x1ccf417b5709abac332ad417b56357586665a82714594d0395c5821412f2b9184a8253d7160a500321e806ae1996a1b572b2bc213331400b2590cc6288ede4),(12,0x8d92838a810fa989202d80f5b40008d9283648110418928016a24b4029868290a23a01a3196801f4d41d07f4504fab9c5586be89294e2bc9553400e28a09c518534129eb8b0528),(12,0x49155e01a262b8300002d25a48d8574086e40001148962cef3eac693a7a07e11b2903648d95c2a40ea0da1060ea0da0da386f01260900a4a8a495fbb9dacb0e420e46c941c54083b8c4901681c85fb40008d92809046c2ba034026d021989e02d1f3887372345237db9babd0e4),(12,0x13a7467a53c03eacad45052285343eac2d4f40f22d2364a411b23653c000990491ed44f13179f763d72c4541162d21209411b2363b87700008e43101944ee21b288d1306c4941254087fe4082e7205a176b1092364a09411b23655cc404721b4382f019eb86a5a86fb850a28)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c27 : Before 818 wire 588 :=
  extendBefore 818 wire 567 96 0xeb62c0e10000800030000904 21 p27 c26 (by decide +kernel)
private def p28 : List (ℕ×ℕ) := [(12,0x4a49204dc13387b6ae1c0250520001d93f1202902105d839db4067dc352b2190093c80522abc0042c6f90e50050906d20002365206c91b0ae768bc83a836841988a0cd03d880912b401255a86efd292f24e28),(12,0x5fab1a4c5005075340bf563511e81a3f705c1403ee48d290020f8e40339bf1688c8514b484825046c001da1dc0002390d003916d888d9690904a08d8004083b8000472180b40e4914a49d070d2093a0b8201c64a09411b000768ec9011c86841cf5e),(12,0xcfb86a564324791e49d1f371d1a98900051d00d044b4005e6a1bbe49722817eadcbed547a00ca292349c00c40c1442364a0d91da1dc19649400e5d05a1dc46c941b23b4510c49400e5cfda),(12,0xc54270b343500e0312b85708d84836480c94a1a507437808faf400821a0a4208e80688e5a004b350748f64514a3e57491a99a0afeac76b1457f5615ee8ea68),(12,0x12c605c2d3cf99f276ac00de5800011b1dc3b88d84838a788c406521a405ae8b1019be1b9480a9d1a4d00002905a0a404838a7f00d41bc0a4086405a1eaf14221e15ca404838a81114408c0a4086405a27ef01edc372ae2040ae520241c521e5080940a4086404a06627ef164a7e67c671199c52503b4fa016c810446c7ad6),(12,0xa9d5de340151739b804391c2acfaeb5d24e1567c5d24e0e82845a4531c540608a0aa09a0f605ae8ed1972f69eb946422c5a48d91b0904a0770ee0028613d0a906513b8807b2c054b3fde4eb5202a19be1b948000169290520241c53f600014810c80b4565e),(12,0x17bb9d8ca4e4256570a40a63647681dc0a40841ee0e96d03ee3a8a42cfb867c690a49f850464033ee1c3591bec25cf21212905a0a40483643b80d41bc0a4086405e3def0fbb9d8ca4e444015ca40a63647a80940a40841ec175d25a023cb0150d9f5de50da0),(12,0xdf67eec2c290c85c95c3863c08d8d92f4780acc86b012890b454cb1311c38443c8d8d92f470824c0c41cec1263e2d01460900a398a40215a6908391b1dc3b88d8483643b8c406521a405e17f11493f0a18c8067dc386b237d9321e4)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c28 : Before 818 wire 613 :=
  extendBefore 818 wire 588 96 0xac8012438e1990000c018408 25 p28 c27 (by decide +kernel)
private def p29 : List (ℕ×ℕ) := [(12,0x524fc2823237d867dc386b21202d2520a40483643b80002902190178e3bc5462a1405ebe4a10202cff0cf8b0150cff0e1a400d014ce031290520a40483647f80a40840a40865074d786091b2904a0d9203031021029940adda02619c819992c3424),(12,0xdf6142b148450b491b236364c38ee00286b063864bc3fc98e2c0547fb1b98a9000360900a4b529001d348166fc5a23237d967dc4ceb5642927e2a2863203ee4b1290b3ee19f1a4),(12,0xdf74b3f0a4bc8328a41482d2120d9144c60009017a29bc524fc2823237d8cb47902f7191a4801c9642f773b656ca4e41f773b1949c89080016914c6c8ff016ba782683dc0775a000cf2014114480138e4),(12,0x5b2c85eee76cd5949c85eee76329390921422d2298d91da04505504d07b83a8b439b8b94a4010cd2008e191bec65a3c817b8c8d24027ee2496427e46ca20002f6120d90ee1350450ab04b04f9017873c4428a204d2d2120d92030450ab05504d940ae5e),(12,0xc8cfc3900570480525e9480329a4011c3237d8cb47902f7199a4804fdd2c2c84cca204d2d2120d91da0450ab05504d941155e2927e143191bec65a3c817b8ccd24),(12,0x94d8c9fc777b2520dd7253cd16ef58548e2500ff92cc240492bc6434ff8b2c6908c9f8f64a494d8d9fc7148af206461292006a591bdc74a3c837b8e7624),(12,0x4b9090124bd19009d348524fc49a5236fc6cfd5fad17908c9f8f64a46df8d9fabf48af2011a8a07eb8229a0ddeb0af9c4a0124b5190d3fe2cb1a4),(12,0x17b5619ebac3386d40dd7253cd0deb1ad8943eac8e63d0fab0cf5c386d4112108ae16823643c2b9482d05a016c0c408c0a416c16c16de0e8d35680264d4375c74a450375c73b3437ac2b51128)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c29 : Before 818 wire 628 :=
  extendBefore 818 wire 613 96 0xc70000008040013400400304 15 p29 c28 (by decide +kernel)
private def p30 : List (ℕ×ℕ) := [(12,0xe8dc43a02eb8c8d681b563616a0bae32b1280bae3655a06d58d9da86d5995db6b6b8a009cb140fd7266cd0deb1ae8940139de82f6acb3d7586eb5a8),(12,0xe8e143a02eb8ccd681b563616a0bae3351280bae3815a06d58d9da86d5995db6b838a1f560367a25445862b85a08d9440005a4b496805b0450ab00000b6f4bb562c32283a377068),(12,0xe1928236120d920103721a504f3681a4dd1a009be740746b2b400126a1bae3a52281bae39d9a1bd638b1280084143eac1f0f44bb562c32283a387068),(12,0x1bbe33f12897eedfaf23c2a00011b250120b4848388804da0430000dc0b47ce21ebe3058a00a26a681fb81644a1ed63f79223d129a265082e1b125046c241c440322180dc0b47cda1ff1216439251264580bd7c7fca1020),(12,0x1fae0e64a0001690904a08d8d92f46e80004721aca285885fab1ad447a01f711c1203ee278a40229bf20c8c8494b484825046c241b21dc0002390d202f2ed88303bd2c500ddf184ad002c9a86eb8e948a06eb8e7668),(12,0x341ecd437b8e947906f71cec486467e1c8040824028b62900336df4320145b148019b20c83408d9280905a4241b22866d021801202f753887af8c16281fae34a68),(12,0x1366a1bae3a52281bae39d9a1bd615a88940245b0c80008d9280905a4241281dc6bcda0430001c41040bdd5660a8d2e280289a9a07ee059128b7eac7eed5544f400ce3a06ef8c2568),(12,0x76a23856245ab868d3495aece01295280114f401261a00a91d01d1acad007a1a80272c515fd5bf5deeb4a680e8d3568)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c30 : Before 818 wire 634 :=
  extendBefore 818 wire 628 96 0x980000000000018000008000 6 p30 c29 (by decide +kernel)
private def p31 : List (ℕ×ℕ) := [(12,0x3c1237db9f8223907411b23646c771b22506a18805f21f57a90493fca19528e53cecb3ef28572b480029a09c3cd1e034d12b6c1809f11b2365702b9b225043100afd27577ab344c850601fa46cae15c0ae6c894188056057e9234bc4e9e6b5cdc),(12,0x46ae1416a1b7e7e5e4cb790981482d0520b484825006a0de0de0002c946bd48329de5093b4706fd81a6a1bf603a8a25243b23c069a25708301312365a48d8573644a080013d275b79bf6341715139a25aa8900e023646c8d90f2f451cd43018813d9d65e),(12,0x6ef9a7ee2ed6a2506515e29457809dbb248854006a0a072f8224a29e5b2508f41392f8934680235f2d0d420321e510d91281a204a06605f20414576872f8524a29e5b2508f41392f86fc68),(12,0x34efc5e2344bbb669fbbd35dad41bb762f50a89f77c37a0500259280689e7a069a77e2f11a0c8dba28a1ac84e4fc37e32191b7451415909f95c5caf4069df8bc468),(12,0x4e4fc49a324bbec6fde99b9640927e4a9690849f8f6464977dc26fde9a455900612500d194f40d34efc5e2344bbec6dde99435909c9f86fc64977d8dbbd3282b21292b84ede8),(12,0x3392fc49268d14f2d92847a00ce4be1bf1a1b7e7e5f01e65bc8021a28016d341bb763510a81a0da0a00731c803b9a42727e24d1925df709bf7a6b4564),(12,0xfae508a47b7a7ed8c3d640ae570ae15c290364ba815e847c0a4085d85d7de07a570ae15c0ae6c8d3815815815815fb8ebaf0dbb00474004e5a0087350dfb20591406edd8bde686fd8360a802341453cb64a11e8),(12,0x236570ae0ee364638c402b02b02f2bd14179f561727a0a511b1dc3b8ae11b2923ee4065d024a2c8fbbc3f5c2c6b403d72c4d436ae56570a0c50544a41682d0520a80fc8378378378538fcb475c8795c0ae714d184983b84d812f0aeda02ac4c1f10ae570771b237aa02b02b02fe3b1b416172ab07907715c0ae714db81c815815812f131da)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c31 : Before 818 wire 654 :=
  extendBefore 818 wire 634 96 0xe188c0100000000408132265 20 p31 c30 (by decide +kernel)
private def p32 : List (ℕ×ℕ) := [(12,0x447ae06968323ee079649410af947805a91b2905a0a40d92c006206a0de052043645d792590f2b85206c92a025077029021b3b2b49342b95c21e5e8bc01284d83b82f81e8f2b4547f944c2016a46c8d95c0ae6c8d890c402bf7116de0e944668976ec83a1500f5ca2614375ca3746528),(12,0xf5c2b2d05ed5967af08611b505ac7815c21e714bb3b584d83b812a5dbb4b40f5c252d05ed58f5e10d156a0eb8572b843ce29a309309b077025e15db43f5c0b1506edb8c2c0a00173d044b3d7188ad0647dc4c2c8810a215c2903649e01c83b814810d9d9da),(12,0x7ae243f0400208582d2520a41482905e018c60afd18da2c8520a41482b85a450f18c02a8a1b44bca414829015ce28de76f02902102902593b6bcdef2f7b28a93de4001d1400469a0ddbb1ad854375c0c4940002d246cae0ee364604002015817a30a2fbc0149e8),(12,0x1fae1655a1bf72b2ba38a1c503f5c2c6b437ee5657471418a068269280b3ee2e56901770a1a493efb0acb47900011b288000a40ee3646e81cc1142ac0840a40bf89eb1059eb8b95e80687a5a1bf74f2f8bb628),(12,0x2b8281a0c24a006b348050b3a493efb3f765a3c848ca20002903b8d91b20450ab02102902fe3b8bc050b3a493efb1968f213f3b1918c84fcdc65f124fcee75eecad9894802d9e8),(12,0x8d96923643ce298e100006204a57a282f148394d0041dc544fbbc67a1c80409a41bbc79248dbf3f2f7d33b7906ef1e49236fb978f679097948290520a40d91b25820de06a0de06a06a582f13723643d2697a1b29ee06204a04b64f768a711b23646c8797a1b23f743018813d87ede),(12,0x5feb27489213eadf5d61c79641f5c9b148467fb631959009a28c65e021c520b49482903646c814800052042ef2586f012e0705391b2d246c2b9b236440009ee3bbbc04989c00046cb491b1dc6c8e108002017f1dd5e023c6e0572365a4a405738a708800014812f1dcde),(12,0x16e0a0a45a9287d5938c6a23fab95d5e709498a00b1250fab2398f43eac6af38ca0b50fab9495e3993b7a003b35074235140146890df7635d0a4)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c32 : Before 818 wire 671 :=
  extendBefore 818 wire 654 96 0x80f080301200000b42000210 17 p32 c31 (by decide +kernel)
private def p33 : List (ℕ×ℕ) := [(12,0x17b562c31a8220221a0bdd659f76dec8ce40b3b71919d017b563735a02f6ac6c71417b56161a9341677dcbd95832039f8da4181445a40024d3c87141541340b40b415ddeda2914ee68976ec84b4f4a8),(12,0x1bb7638b0a800649447f564e91e82f6ac5863504413034059db8c8ce80bdab1b9ad017b563638a0bdab0b0d49a0b3bef5ecac190b4493fb7b6f20e47f564e91e8),(12,0x2365206c91b0ae6c8d083a836841989ee0a8c455cfcfd0a021846c941c538a4a0c49016c9df5a02878d0522869d0053b5a003335001aa282917a9ccd14a918a9dcd0001a282914c668),(12,0xddbb17a8544bfae2387a27ddf0de81400a64a09cf7c3ca34377e73f7a12f6da8273df0f28d0ddf9cfde84bd16a06fd93eda86fd940c8a1bf6367f8540502229a4),(12,0x1927f8320bf5dcbdaa8d200de0609911b2506c8d912846b2481764f02d0fd2364a0d91b22ba62481764efed02fd58d2628220be9a0ddf63510a417f58d4469008ffb08190d89282365a42415d1ff220000e20662e2f1342d21209411b2d21209400008e4000164b1e2),(12,0xbf562e11e836edc616050447ae439683329f7a3ef8d6438a4a0ae10f2f44be41360ee0be07af06d4a328e1600cd1d01c3744a0ae0573646ea4056057ee27ab436ec9ea74009e5a008369a83240b1e4),(12,0x3f5c470f4013a0a0694ac4a01a5235a1bf6e5fa52f6e287eb84c92800046c940482363b8d91bb36810cc402fe0bdc40d291ad0dfb72fd297a314014267140bf562f92681fae428a8),(12,0xb12d005a9a802dd14148bd5e9a2952b358a682bfab1dac50522f55a680254d41d29b914148954d00429c540d6ef7d34b524)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c33 : Before 818 wire 682 :=
  extendBefore 818 wire 671 96 0x80100000d213000100000200 11 p33 c32 (by decide +kernel)
private def p34 : List (ℕ×ℕ) := [(12,0x3a08d95c236364c312835286b01b8fabc0068240c110b8d21093f1ca8c8df629bf0721559030442e3484e4fc37e3237d866dc37eb2135236570a404833a4a025c2d40a4086406ef0af01505e802a78d052aa7534e8),(12,0x977d866dc579bf592744a5e150ddb02725049c8d91b23636cc312821a860d703778778ddd71cf8140341f3d034d3bf1788d064936f425caac84e4fc37e32190cdbd0937eb213b76364885437d80a8e4),(12,0x1b450016a68376ec6b510a86fb03d1c836cb491b236364c312800286b01b950bc01982400d4d24bbeeb37e2bc590ed0ee250674ae9170390419043819a36b52efb14df8af42ab2005e6925df649b715ee5564),(12,0x6ed90244a0057050046aa87a1bee127e9e72a32011a289e86ef13c048dbe5f2f80b00de46fb9c9f86fc6402199b802491c28646c8d97b0906749408409609f20372c9789711b2845a42419d2502602a826c80dde25e),(12,0x16ef58548e25049df2508d21493f20a94864b3be4cb5900011b2b8520241282506a825c2d40a40841c4106447f1126d33f94304d9c1b764f53a06ed8ff568011cd437ec8164501bb762f79a1bf64ff0a8),(12,0x7b450041a689f6fc9fe1503f71fc25049db92847a27469277a17054e89f6fc2cff0a81ff07d1c86b02b91b1b25209419af10d6091907cbc6eef1ff73eda0909f6fc9ef3457b764910a8),(12,0x4fb763510a86f5856a225004a8240264d205fe4d8a46df33f7a7065e419646cb48482ba574d8100007103305146f78a49f9054a46dfa59fbd382ef21493f209b4809f9054a46df33f7a705de4),(12,0x27ddb13c2d13ef5d2daf01601c5005b9a49f7d925dd3ce55249f7d865dd3c6fd2402c4f2520cff5e05c018929fd73fd75eeffe241bee1ef5a008f350dbf1ef91413edf93e668)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c34 : Before 818 wire 696 :=
  extendBefore 818 wire 682 96 0xa48020008060048008002804 14 p34 c33 (by decide +kernel)
private def p35 : List (ℕ×ℕ) := [(12,0x4eeb89b44a0ddd71cf81447f56fd7a2e3d054337c37e900572b8570a404833a717423e05204206fc025783a56b6a05ddf07691413eeb8ffe686ed8018a826446c8d91b2505f46c875d0c44583adea77ec9fe2500dadf5b428),(12,0x1d24d5cace55a83a19ab86fda89d197ebd2928b1200329a25dbb21285437ac6b625000e8287d5938c6a23faba5d5e70c038a1f564731e87d5866af38cdfb513a252f0a8),(12,0x1677c4b2b0642cff1aeac280b4493fba974e0e4e894bc2a1fae0664a0a90b40807f81b9603c23b88d8db30c6d80e4860d703b78f68a8df8562409048796a30a708095e35e2d34467d63775c73e0500169e8),(12,0x268b711b2d25a4241c40777930001279178029450020a68376ec716150deb1ae89447f564e91e82f6ac58635044a7e0d01676e3233a09f76c866b405ed58d8e282f6ac2c35268),(12,0x9f6ec6b61513ef590944a25dd72908143f5c1b4f4159f9f6b423681bae0d28a02795c2905a42419d381a06f0000df8f2af0db717d340dab1843436ae9e7720f9d0520ae11b2d25a4b817385a80025235ed15c2b846cb49692b85ce16a000137da),(12,0x44a8e4d13a236a8854062811de1c85388d84825046c2419d2504302390d20374f9880ac234015a4e80034b400ba6a0e83ca2827d58b0c8925faf4878d35491bf6439268),(12,0xdbf0af7c8a00011b250120b48482504a0ba9b408600202250943303fd593d6289d10b52c9a02791b0904a08d8482504a0ba10c08e430bcbcc8bcbcbcc36ec9ea740ddb1fead004244d4192058f219133fc1908b91b250120b484830c4a0da043001006e40f10156628),(12,0x7eae5651e83775c73e0507429586a1ebd77c49f12057290120ae95d33a70c0a40841c40cc21f8f36f074ad6d40bbbe0ed22827ed71ffcd005faf5442a00011b2501208d92830c6b4da04331100762bb10df70f7ad00519a8)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c35 : Before 818 wire 705 :=
  extendBefore 818 wire 696 96 0x842048084000100000000004 9 p35 c34 (by decide +kernel)
private def p36 : List (ℕ×ℕ) := [(12,0x2aaa5005777a00af634015f4e802bfad00039a83afabaea4503ad3dd5f2ce15fd58ed6280ae64d13a25510a80ff5c1df60528),(12,0x25daf16d81437ac5b62505ff02715047cae11b0904a0770ee23faa184f42a4197459b11fbc08cf411f1dc3b88d8482505708fe8194860df02bd166c4177c1b0d0267d7706c741934ff8f0d6409046cae1480904a0b11280970b50290210594fb4fb059888c15c236120e290f2ac4a1a404a08a596f013c4a8),(12,0x22e8fac0a1bd62e11286fd92dc2a00393d04babe5451a049a7ee3c73a1b7cb37e66792b212eaf95146812d770c47436f9a7fc786b20342d2520a41482cc4980002902102979d10378159692364a0ae90f37c00101c40cc58d1c5e),(12,0x1b5f2feb8b28a01a1482d0520b494624c06a0de0de00271881bc1df14cd035f0550401e4a415c2ba714e101081483b828816bd0b4120a405721e46c241c53c60420520460620e7202d79f887e90f21e574e29c403305f03305102d47368add1dcad00259a86f5d25f68e8a002f45022e8ee668),(12,0x547f93152005646cae1481b25e8e204b85a814810d824de95e1a0c62a02ff1943219223596406846cae1480906c8771260970b50290219017a7e881c454fb8ce6801d9482b8574d90ee24a0420520ee0a205e5daf46f12221e43cae9b23640660be0660a20ba8eed1002b846c241b2288530943480bc1151d5e0bbe0d8681fae2d9a8),(12,0x405a4269442ba714e282682a889819828816a3cbc4babe5451a1b5efd721cd40342d2520a416928a49800c0002da206f17af8ff79e040586bf30983b243cae1e43b204a06652605af56b0fb5e2470281a0e64a1bec2b0b0a43a0ee580770f01e046c6c97a38a80af524358095e9de),(12,0x342d2508ae9b21dc4941341541141440bcbb440de0234f412eaf9514686d79121a8025474059d78f5d681eae47a287d797aae3ef9a02117b0005108d97b28649c12c13c4940c412c13cb245ce21eae47a287d797aae3ef9a02117b0005108d9692aa49c12c13c4940c41353fdeb45ce2),(12,0x2051408ba3b79a25daf1a88141d0b325025f6c632320422d246c8d8d91b251c93800f622eaf5e2ea13e2e71377c2945412a254518009199e2c005395c0b147dece0482f646cae9b21dc49812c13c0c41440bd3f4165e)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c36 : Before 818 wire 719 :=
  extendBefore 818 wire 705 96 0x89000088000c030001043010 14 p36 c35 (by decide +kernel)
private def p37 : List (ℕ×ℕ) := [(12,0x33d053cbe3c71a29dfb4b4a48a00091c84f75c7deb23d7cbf5cb2ed215b288000bd97b2904901142ac13c12c13c0a5ed5e27bae3ef591ebe5fae597690ad9440005ecb495c24408a15609609e0aa052f66f13aef962c68a77ee5fd7a5365628),(12,0x6faf44f75dbc4822e8ede689f6bc7ce0515ba3eb1286ef80b8a80e83218009d65a3404e28fbd1c006cae15d2365ec241b21dc49811412c13e405e136f76f1562845a4241b21dc461ee4154136405e8f6596f0f82365a4241b228851c800480bc115edde),(12,0x3c843c9996915a714095404134155efc15da09347e28c1d821e4cc241d4396126a02f7a1d29b65b2d11eeb830e68976bc6b6050deb1ad8943eac9c63511fd5caeaf386c9c50058d3a0add1dfad0059d6a0e816a28),(12,0x20a28117477f344bb5e38b0286f58d744a23fab2748f417b562c31a8a5d22583452e91343a0ddaf1fbbf50282c91f986e024450b8349d78fc55c),(12,0xadd1dcad00389a86f5d25f6de8a03dfdc777140945d1dccd0080b484d25046c241282b847000503a1810f40daf833006e1a0a41a8e82b7477eb400be6a29daf274914523f6fd7502e68),(12,0x20cd41d0bc45022e8ede689f6bc7ce0515ba35f589419945253c8a429f5f1ddc5022e8ede68976bc6a2050746d9b1283216cc85203b2d21349411b090714e0000a074349f15f0e2),(12,0x9f763648852012ab8700422365708d84833a4a090277d286901be93b622913bd2801acf401261a0a4488e82b7477eb403186a04655d3bd8a00771d056e8efd68),(12,0x47f567579c24505308790f2ba674ce81982f819843f11f5a3a1634e81f6c7fab2015e6900bc3c8046cff0a409046c8d9690906189412410800401be94162029cf208876f121beec6b510a40905a48d91b0906189412400286401be94162)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c37 : Before 818 wire 724 :=
  extendBefore 818 wire 719 96 0xb00100000000000000010000 5 p37 c36 (by decide +kernel)
private def p38 : List (ℕ×ℕ) := [(12,0x2d28d052e968ce82b74876b41d00d35149105a1dc4874025141e8a28730ee241174877344bb5e35b028976ec84a150deb1ad8943eac9c769da8),(12,0x3c2618a0841619a00b0a1401684a829161528005cf4074190d052e968ce82b74876b41d03c35076bfab0b3b58a07bbb473d4e4),(12,0x70ced0572b83b8e1c140560560728fed0484c2b401145a800bcf400628a08425f9a0285740a07eb84bca8232fed8424687eb0a1093908d91b23646c8d91b2be21084204d04d7a94289e11e68),(12,0x16cac1472f6520a41482ce09609ea1228aa12902d1592d2520a41482ce9fe09a052042052f96d1452d2570a41482ce09a0aaa0ef92a0ef8ed0597f1178486ebf97a7abd45e3212f4b9184a897dee12f78bf185e80a892790ad51251235fc65fe29ac11907fcbe7918460),(12,0xa2ba680b2f71178500358a8092f7160ad04e53e1951a1af7495bc6332a740497b8b0568212f7230bd00e53e1991a084adc3327435ae33970a1b5002c918),(12,0x3241a280290a9a02cbdc45e1435dc8ca1504ebd8e53f38ccc8d06ebf2cbfc6f45e120f2e2c109097cb9184a4213ee4616900ce67c32a321272363b8ed0002363b8770b9900e6062032be6c4029a28),(12,0x232f71609506427cb4099ccf8654641418cff8eacc4e0272970c0bd00a53e3891a00c65de3294a0a75b949564a75bba7d271e42105a44d2044083b81341543ec0b40e5f3da2d644f25003c9a8),(12,0x52970c5ad00e52e1817a0a4a7c332341524e5c712d4375927dc951c805889828e5a4a41482f451c00c15fa42847b4518b49482b85a0a300184832d12cf68bc3c9a82d64574504a245340597b918428)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c38 : Before 818 wire 743 :=
  extendBefore 818 wire 724 96 0x859002241401010c27200000 19 p38 c37 (by decide +kernel)
private def p39 : List (ℕ×ℕ) := [(12,0x57af7194bce9302544a95716e1cd0162dec504a2ddcd0000828250022a02c009682f0027a09ca7c32a3435ae13970cab504eb977245823297b9a604a8),(12,0x4bd3c8c2320497f160a48425fc8c2d21495f0ca948d7e2b4f57e655e4235b55822c0170ce802e3a500099a8005514128b83340fade4e9028),(12,0x2d2864769a2f163f119a805ee129280b0466a00a19a282314b7f340597b88bc280a1682a024bdc582b453ad7095b818cc9d047d3c254483a78b0424),(12,0x4046cb491b2b83b8fc1000201581cbe8bc1188d8d92f28112510d60cd02d48768dd7f097f8d744c242dfeb27bc502fb58b8c9a05f6b16e8f40bedf097bd89a261400461a00431d00229280b0466a02c21a28),(12,0x5195345e094bc7a084bdca261435dc8ae1502f706b2d06c0d90ee2b815cff700bc0ac0ac24c2cda0729f0a08d02612f728a9d1683197fa52c9ce4016cd21bafc8d6048d7ee9e2e864),(12,0xddc851d0d6b84e5edca4d6a01ca7c2823403772147435ae1397b726fda83544a08d91b21e7aa4430188128b7b52a24a105c0f9e4a54d054723f6b0b2147a2537e1fcf9432cc640164d416ff593de28),(12,0xaf5ee12b79c2504e83446f01c9446f05c0ae46cb496923615d25900001009424de8fdadd3f24651bd047ed648b8a007f4d0f6b2488f403f720c144a6ee4a10a8022cb4039cf941c68),(12,0x13e8a06bb94a9a2bf6b2128f4015a0a1aee4650a802bcb413af64e3068af5ec92bf9c2524e8275ec729f9c6504686bb91942a014a5c276b413af64e3068)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c39 : Before 818 wire 756 :=
  extendBefore 818 wire 743 96 0x800440046044490000001002 13 p39 c38 (by decide +kernel)
private def p40 : List (ℕ×ℕ) := [(12,0x1fcb92cca8003cb43fae739f1228d05708d8482503b87711b2460fe613d0a906523ebbeac43a7c050d007dae4ab4a084e5c372d43dac5a970dccd058ca40482505a0a413602902105902906f4d37d37850aacadb1ece01775280bcf78da8),(12,0x1197b8b94a817fac7322d0feb17a7c976340d22128a02845a4241282b8520a1000087a06f17717778989690907148791b26000480940c522d225e17dac5b63d000b8281d2e19f2a09eef10b8b43dbc729f0a18d03708d8482505708d9471b843021e81245d427ce062),(12,0x7dae4ab4a0bd6b16a5edc9b99a2dfeb74fcff946f402fb58b5e28008d345e094bc7a002f0500198a817fac7322d0feb1ca7ca450c6817fac7322d0feb1ca7ca450468),(12,0x74b867ca81fbbc9822d03eb7ab5e39a454a08cbdc5ca54190492d0027864213ae1434905fd62f9797e70e24213ae14349008b67cb2712145290120d90ee290000a2014810c80bc0a4085f6df6621d3e02868),(12,0x490b48483643b8a40002880aa09b202f0290217e17df89fd62f4f92ec68b44694928a00184f43a5c1ac140e0236364bd1da3b243595048d680ba5cbae540bddc6162483a78c6092bf6e1f6f7cac3ce429646c6c97a40851086b01281cbeeb402c828),(12,0x24ef85252403f363237907245f3f35e6ac48feb1ca7dcc50468232f7172950641d4b400fe1905fd709d765a50d240309d70a1a4807e78ccda001dcf01122f6120d90ee290000a2025827c80bc0a4085f95f8e2),(12,0x10d1400e29a2f04a5e3d0043828025454190972d0fd648819009277df4525247f58e53ee628634190892d0fd611e19050a65b34c9c),(12,0x8fdac48e3d0f6f0b90503b48d84825046cb49181da43023900049148f880fe5c96654015e5a09ce7c48a34129cb8f65a8875ac5e97b7270e681d3e02868213970dcb510eb58b52f6e4dccd00209a8)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c40 : Before 818 wire 768 :=
  extendBefore 818 wire 756 96 0xa01001000244000200140003 12 p40 c39 (by decide +kernel)
private def p41 : List (ℕ×ℕ) := [(12,0x44b4039cf941c681f5ae1397b9e935a80729f0a08d03eb5c272f73cdfb500e5c011500029682739f1228d03eb5ca72f73decb50045e9f25d8d03eb70fe7dcf5e2b20614d9524ec94),(12,0x5f6b1ad8f447aee465028a75bc9c60d03eb78bd2f384e1cd00bed63498a00bff340bed63511e8003414002e2a00192d04e73e265a234011ca7c0c50c68),(12,0x5f6b1c58f40fade4e9028af5ec9d21500a52e13b5a001c0d053ad63733a1aee06e4a0001692d25a4bd800496000012c13c0b4665e24129f8d435fc3e9b191c50145fac6c2f00002f65a4b716800091c12c13ca64a5cb440b53cde),(12,0x6bb915c2a05ee5db1687f5c25ee5153a09d7c8c21bda50054697140bed62f726817dac2addbbef4017ace802fda500139a802f8c50017a68),(12,0x3896806ee5e13a07f6b84e5e03a4d6a01bb9784e81fdae139780e6fda802efb48e9e46fa81203d236364a411b23615cfd90c13343114fcf100ae6a0b7fac9f314014bb3345bed635b1e8),(12,0xb49692d246c8799c00000031493105788fa5c353345bed63511e8029020a097a5c91a54059fa7c936b44a89afc9f5a2524a8ba7c9d8fe3203fb593d628028da9a2df6b1aa8f44a6ee4a10a8),(12,0x1da46c241282d0520001d9202c82c84f814810c046e203f972599502ff592dc5a00fb5c95694109cb86e5a8175ac5a97b726e668019c9400fe6a1afe11a8a00a5e5780291942829fac2dcf0e0),(12,0x109d70a1a482feb17cbccf3871201f6b92ad28175ac5a97b9e6e6682dfeb281c502fb58be49a05f6b1708f4050a50503a7867c647cf1658920ade2453908be78f1d64)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c41 : Before 818 wire 778 :=
  extendBefore 818 wire 768 96 0xa80025000000110800000080 10 p41 c40 (by decide +kernel)
private def p42 : List (ℕ×ℕ) := [(12,0x3cf43a5cbea0502f7593445a07feb0fa5e99cc59a028018281d3c33e32000e49056f052d139056f1229c91ebf74f57eeb624232f717295064c2784568),(12,0x22f9e3c75907591b0904a0a416900076880b20b20520041fa620094b4129cb8f65a8a7dac5e9788e70e68213970dcb514fb58b52f11cdccd0060f6a0b7faca07143fac05d345a68d745808d6bf3824e0),(12,0x2e9bd006051a00c1a7400424a00393505bfd640b8a0b4baff74705cd057ed63b58a0b17449a03f6b1f38f40502b050f9e2cb124),(12,0x377ac48e2d0f6b2488f4109fb958c2894ddc942150feb14e7c82e341412d21209412809046cae000087a0434eb7ed7eb88dbeb0b2145a03f9e5651a42f67c27fe50d63091fd719fb8c05a82a2a23fd6803065eeb8d9c),(12,0xd2092b0442e1480368647eba5db8854e425e46c9419d090520b13f992406e042052fe2f09a5db8854e400046c9419d090520ae135312406e06a0de08afdf15608542e148526f86fca000046c9419d0905202ba3a312406e04205204aa1710f9f182c50029a68),(12,0x1aee5e59a2bdeb1ad8b457ed64251e8020c1413af64e3068af5ec52bf9c300ce86bb91942a09d7b27183457af7495bce137e743bac1e4b40fb2364a0be8d9236548c44581d41b5fd5e8fdaccc911e8),(12,0x253ff182b500bdd63fd8a09448a6817fac9fe2d15f7595c47a0724cd5f028025c520bfae33af575caa482feba4ebd5d37e92009a4a006335003ea28),(12,0x2ed140bfd72a1cc7a68952a852a9a07cf8c1628251269a2bdeb1a88b40bed63511e802b4143fac539fa94191a084e5c826543fae139f20b8d04a0b48482504a02416825000021e810c16c16cbbe2)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c42 : Before 818 wire 789 :=
  extendBefore 818 wire 778 96 0x900804000008010c40002200 11 p42 c41 (by decide +kernel)
private def p43 : List (ℕ×ℕ) := [(12,0x7fc30fa485b0941481b246c2b9da46820cc4510abc467ee3016a017bac7fb144a30c93407bd6657a8b43f58fb80e6908111b1b26189415b20443580dc81c81dfe5e3626749415c0ae763806e056057e7f7680c467401895280c5389da8),(12,0x2df6b1a88f4190a128280a04e2900011b2506742411b1dc740c4901b98805e34710ffae976e2bd0a9c92a2564ee211902234b8a00a0ba68b7eac6aa3d129bb92842a1fd63772f09d04a0b48482504a02414829000021e810cbbdfecbbe2),(12,0x6191a8088d5e282d2ae88fa6829deb1dab500bdd63fd8a254ac32669a00132500119a86bf982c8a09407a6877581796826446c9417d1b246c8d87591161083ade),(12,0x6dfb16d8520bf6c5b634829a5ac481201f6f2c39c8445f9e299642ac46c241282d052024128202c82c84f814810c00bffc47109415c236120ae8f9912860710337fd780c3ab4128c36f4000a1a003b1d0020928),(12,0x2c48d9282f415c8d8d9290622009c868058038ad15d3e7fd4969017dac5af140545f4d15ebd891c2a2f04aa23d0031828277ecbfa2d0feb1afdef0683644a0ae1282ba51a40560560e20663c6d13bf65fd1687f58dfef7a9868),(12,0x1592363646c91b236120ae90c2d26a1925e02e23f5fc96e0500429680b2ff1e38d0d7f0fb6e0564528008fa1a1afe1f6d961d282feb0b6e47807011b2d2520a404838a06200014810c8b55e6bf0fb7961ce429046cb4948290120ae900002902180980778a83a864),(12,0x23ca280212a9a0bd7e3e7064bc5511a42a1364902864df9b3e10052fb81235f8fdbc49e720fa2d25a4a414809057400001481094f94ebc6ebd8b842a008469e808df3024),(12,0x2df6e3511a49519fafd43a8a52058b5350d7fb7fac9f3144e9d02e80bc035ec9ea7401524a008569a8af5fdeb0752de405f6b1a4c5054b547714d00399a8)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c43 : Before 818 wire 799 :=
  extendBefore 818 wire 789 96 0xa48801008200010001000000 10 p43 c42 (by decide +kernel)
private def p44 : List (ℕ×ℕ) := [(12,0xfd6bae09a24290520241b228846c8c014810c80bc0c4804805e11c574d91442ba70c0cc1440bc0cc14603da6bf99034940bf585b9f8c5e01ff5aebe31224162574e290f2ba7080cc1440940cc146035a031da501631cb50d7f1ef914019f5fc9f3344fafc6a38f464),(12,0xfeb30b934004e2a02c139e86bf8bdd74cd8ca5000f9e8030a850f7717bac632940aa2363646c948290120d9100853940840a40865023100360a09ef72c79c5a00112d0d7f321e128),(12,0xbfb64f79a0d2ff02c8540bfb6697fcff9dab4058c36f4018e46800247400664a02c6396a0b7fac81714162f5ff01e179a02c6396a02c04a28),(12,0x13af64910a81c92978b400aa0a09f7b2478f443fd7094fdef72a3413ef648f1e887fae729fbde6fc6805deb27ab50023a280451341a5fe0590a83776cd2ff9233b568),(12,0xc28a0bc30a68375ec6a21515ef58d445a00690505e19cf437ec73ecaab63400c67a1bf669bf8bc4682685a48d9280905a42412800340860002c963c52a729fc026fc6825175668),(12,0x375ec5ef344faf63550a81c92978b400fe0a0c8409e887f58ffdf90643b46c8241690905748fc2400038819c0abd0ff5c253f7ddca8d0641e4f443fac7fefc832204364120b48482ba3d6120001c40ce04de87fae729fbee6fc68),(12,0x1afe3df22827d7f27ccd13ebd996a21503ee13a590e217a1b246c941a7558c4940bb4427dc9d6d205a7dd959ce400046c771b20905209418e3100be404205206e28310d7b27a9d002892801dcd457af6583228),(12,0x6a228bc1a89a27d7b1ad85407bd635b168a75dcb30143bac2c4f411b2b83b8d90482d24e4805605f200206de2f5fddd781c8a08d95c21e7142416920a40770259001032f5ebd4e97350165ee0514a0bc4a9a8)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c44 : Before 818 wire 810 :=
  extendBefore 818 wire 799 96 0x80602a000000000108100081 11 p44 c43 (by decide +kernel)
private def p45 : List (ℕ×ℕ) := [(12,0x10c5ed402f771febc8006a241492b3fc4908b9690906189411b0904a000401b90d03e40f11bbbc92224815c663485388d84833a4a08d84825043480dc8681d4f9880c96340193ce80328a505eca7925a8),(12,0xa8149a8323df1e42d3b38fe7cc480fed64f58a0b54b637c6b340d7b27a9d000b9280203a6a2bd7f7ac1d7979017dac69314150351c9a09691b0904a0940482d21209410c087a04300208e0866),(12,0x17fac8164d001e8a81f7ec4e22d03bef218f410c236120ce9282363646c90d203721a0a609e20f7ac6a22d10f7598ac7a2d14c9a050d7f339044a29fd6bae2bc8904415d33a574ae9c50330510870330518256817b81ed28),(12,0x23ff1f0d417d2504a0241690904a089a3408600202260b6209046c2417d25046c2412824c2121043021ea0ae6031695006475a00073d001286800c47400964a0322949a800a4d402f758ff628),(12,0x630d00358e801b49416ba0f9a8a75bcb4e96b45178b3398cd402f703da505a28b66a1afeef77be4500ec8d9282fa1208d9282f66221062213c621af64f53a0322d928),(12,0x4e9161808f11b23646c8d91b2b893e3fe3fa3fe3fa93a936f0f323646c8d91b2b851880ea0920ea09208aa1af0f77b6e1500008d91b23646c8d8574466a1a8620128bdc52a15a908b340784c3141082073400b20a0942c8a80b0b25a0bc2c9e8),(12,0x2428412013af9c1807991b2365708d91b28c43528604550d7808526c52051f38100f523646c8d95c236000a21a86a50d06305f100023646c8d95c2340011d1a86201587e816a85c43ddc456943ddc31235005e97a1eee2492287b7844828),(12,0x150991d01feb2d6892015a5907fd65ad1a402bcf217facb5a44918a1830248c18c58f438a49518b564571202feb27ab48144923c846288a624)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c45 : Before 818 wire 816 :=
  extendBefore 818 wire 810 96 0xc80000460000000000000000 6 p45 c44 (by decide +kernel)
private def p46 : List (ℕ×ℕ) := [(12,0x10a23646c8d91b236120940842108506b0671001a5a0a8160682a172e874044d5a2b390a865f1a1facb5a1c805115a48143122c805116b48144923c90feb8c5b5a8a624),(12,0x320bf5280a1891640288b5a40b2924e5b792142edab017340584c2d401955e8032bc504212ecd12aa0c80a0a80a8a800daf064),(12,0x1e130c512a10f8b6cd01a130bd0013a2821095668959064050641905400666a0c81606832172e99b3a0c8160683265d0e8),(12,0x26b13ed60245ad15c0cb203918cb20b84308d91b23646c8d96e350d4341cc1bbc0a1309d005b34a00252d00219a8011cf40512b914228c5b6201e68),(12,0x141a56b5a490149a349641fed96b46903fb679743c81518c3207dbcb5a1c8269545f2483a25ad16023685f3405a15ad5b3380927a9c02925ad120),(12,0x324482832282448e80319b0a170c803f8e402106190486b5a2e1800ca68c62903242dad9ea7003d819274a6bc98c523ed96b4290683a924),(12,0x1c2a9680254d401327a0684da2803084af120b123646c8d91b236460588842108440228f14284d450439a03c2618a27429116b9a0342617a0342aa2821094e68),(12,0xec32cf821c501a130bd064d4f955140584c2d4058553d054b4faa5140484c2b404855350122a4f41127c4510a144f410e6807098528)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c46 : Before 818 wire 824 :=
  extendBefore 818 wire 816 96 0xd210c0000000040000000000 8 p46 c45 (by decide +kernel)
private def p47 : List (ℕ×ℕ) := [(12,0x380d1d012034940580d2d01a034d41a7fe7b318f40098468033095006673a00cd294019ad680336b5094ccb9bde8),(3,0x68280301a1a014068a8)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem c47 : Before 818 wire 825 :=
  extendBefore 818 wire 824 15 0x4000 1 p47 c46 (by decide +kernel)
set_option maxRecDepth 30000 in
theorem impossible : ¬(∃ w : Word 818 10, ∀ i, ((147:ℕ):ℝ)/512 ≤ w.radius i) :=
  sole_root 818 147 10 #[0,1,2,3,4,5,6,7,8,9] false (c47 824 (by decide)) (by decide +kernel)
end SphereGeometry.Trim.Uniform11

noncomputable section
namespace SphereGeometry
theorem noVolume17 (c : Fin 7 → SphereSmall.Space)
    (on : ∀ i, ‖c i‖=(17:ℝ)^((1:ℝ)/3)-1) (sep : ∀ i j, i≠j → 2 ≤ dist (c i) (c j)) : False := by
  obtain ⟨u,unit,off⟩:=normalize_physical (H:=621) (25713/10000) (by decide : 1 < 17) (by norm_num) (by norm_num) (by norm_num) c on sep
  apply Trim.Uniform7.impossible
  exact odd_word (N:=6) (T:=183) (by decide) u unit off (by norm_num [sepRatio]) (by norm_num [sepRatio])
end SphereGeometry
end

noncomputable section
namespace SphereGeometry
theorem noVolume18 (c : Fin 8 → SphereSmall.Space)
    (on : ∀ i, ‖c i‖=(18:ℝ)^((1:ℝ)/3)-1) (sep : ∀ i j, i≠j → 2 ≤ dist (c i) (c j)) : False := by
  obtain ⟨u,unit,off⟩:=normalize_physical (H:=654) (26208/10000) (by decide : 1 < 18) (by norm_num) (by norm_num) (by norm_num) c on sep
  apply Trim.Uniform8.impossible
  simpa only [Nat.cast_zero] using even_word (k:=7) u unit off
end SphereGeometry
end

noncomputable section
namespace SphereGeometry
theorem noVolume20 (c : Fin 9 → SphereSmall.Space)
    (on : ∀ i, ‖c i‖=(20:ℝ)^((1:ℝ)/3)-1) (sep : ∀ i j, i≠j → 2 ≤ dist (c i) (c j)) : False := by
  obtain ⟨u,unit,off⟩:=normalize_physical (H:=714) (27145/10000) (by decide : 1 < 20) (by norm_num) (by norm_num) (by norm_num) c on sep
  apply Trim.Uniform9.impossible
  exact odd_word (N:=8) (T:=164) (by decide) u unit off (by norm_num [sepRatio]) (by norm_num [sepRatio])
end SphereGeometry
end

noncomputable section
namespace SphereGeometry
theorem noVolume22 (c : Fin 10 → SphereSmall.Space)
    (on : ∀ i, ‖c i‖=(22:ℝ)^((1:ℝ)/3)-1) (sep : ∀ i j, i≠j → 2 ≤ dist (c i) (c j)) : False := by
  obtain ⟨u,unit,off⟩:=normalize_physical (H:=768) (28021/10000) (by decide : 1 < 22) (by norm_num) (by norm_num) (by norm_num) c on sep
  apply Trim.Uniform10.impossible
  simpa only [Nat.cast_zero] using even_word (k:=9) u unit off
end SphereGeometry
end

noncomputable section
namespace SphereGeometry
theorem noVolume24 (c : Fin 11 → SphereSmall.Space)
    (on : ∀ i, ‖c i‖=(24:ℝ)^((1:ℝ)/3)-1) (sep : ∀ i j, i≠j → 2 ≤ dist (c i) (c j)) : False := by
  obtain ⟨u,unit,off⟩:=normalize_physical (H:=818) (28845/10000) (by decide : 1 < 24) (by norm_num) (by norm_num) (by norm_num) c on sep
  apply Trim.Uniform11.impossible
  exact odd_word (N:=10) (T:=147) (by decide) u unit off (by norm_num [sepRatio]) (by norm_num [sepRatio])
end SphereGeometry
end

theorem OMA.solution : OMA.R_oeis_a084827_R1.H1 := by
  intro n mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> rintro ⟨c,on,sep⟩
  · exact SphereGeometry.noVolume17 c on sep
  · exact SphereGeometry.noVolume18 c on sep
  · exact SphereGeometry.noVolume20 c on sep
  · exact SphereGeometry.noVolume22 c on sep
  · exact SphereGeometry.noVolume24 c on sep
  · exact SphereSmall.noVolume26 c on sep
