import FormalConjectures.OEIS.«160324»

/-!
# Square divisors in Sun's square–pentagonal–hexagonal conjecture

H1 is the original positivity statement on the remaining indices. H2 is
Sun's signed universality theorem with even square coordinate. Each
similarity below gives an integer representation in the positive quadrant
after multiplication of the smaller completed-square norm by d².

The multipliers include all primes from 19 through 97 and all products of
two primes from {5,7,11,13,17} except 25. The multiplier 125 is also covered.
The conversion to the original counting function is from @perturbedmuffin's
accepted R2, blob 3d8f8b5a28c5348d46169e1f30167b2754cd6969.
Credit: @vubui
-/
namespace OMA.R_OeisA160324_conjecture1_R3

open OeisA160324 (a polygonalNumber hexagonal)

private theorem polygonal_identity (k t : ℕ) :
    2 * (polygonalNumber k t : ℤ) =
      ((k - 2 : ℕ) : ℤ) * (t : ℤ) * ((t : ℤ) - 1) + 2 * (t : ℤ) := by
  have hd : 2 * (t * (t - 1) / 2) = t * (t - 1) :=
    Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one t)
  have hd' : 2 * ((t * (t - 1) / 2 : ℕ) : ℤ) = ((t * (t - 1) : ℕ) : ℤ) := by
    exact_mod_cast hd
  have hprod : ((t * (t - 1) : ℕ) : ℤ) = (t : ℤ) * ((t : ℤ) - 1) := by
    cases t with
    | zero => norm_num
    | succ t =>
      push_cast [Nat.cast_sub (Nat.succ_pos t)]
      ring
  calc
    _ = ((k - 2 : ℕ) : ℤ) * (2 * ((t * (t - 1) / 2 : ℕ) : ℤ)) + 2 * (t : ℤ) := by
      simp only [polygonalNumber, Nat.cast_add, Nat.cast_mul]
      ring
    _ = _ := by rw [hd', hprod]; ring

private theorem pentagonal_bound (t : ℕ) : t ^ 2 ≤ OeisA160324.pentagonal t := by
  have ht : (t : ℤ) ≤ (t : ℤ) ^ 2 := by
    exact_mod_cast (by simpa [pow_two] using Nat.le_mul_self t : t ≤ t ^ 2)
  have hp := polygonal_identity 5 t
  change 2 * (OeisA160324.pentagonal t : ℤ) = 3 * (t : ℤ) * ((t : ℤ) - 1) + 2 * (t : ℤ) at hp
  exact_mod_cast (show (t : ℤ) ^ 2 ≤ (OeisA160324.pentagonal t : ℤ) by nlinarith)

private theorem hexagonal_bound (t : ℕ) : t ^ 2 ≤ hexagonal t := by
  have ht : (t : ℤ) ≤ (t : ℤ) ^ 2 := by
    exact_mod_cast (by simpa [pow_two] using Nat.le_mul_self t : t ≤ t ^ 2)
  have hp := polygonal_identity 6 t
  change 2 * (hexagonal t : ℤ) = 4 * (t : ℤ) * ((t : ℤ) - 1) + 2 * (t : ℤ) at hp
  exact_mod_cast (show (t : ℤ) ^ 2 ≤ (hexagonal t : ℤ) by nlinarith)

private theorem of_quadrant {n : ℕ} {x y z : ℤ}
    (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hf : 24 * x ^ 2 + (6 * y - 1) ^ 2 + 3 * (4 * z - 1) ^ 2 = 24 * (n : ℤ) + 4) :
    0 < a n := by
  let X := x.natAbs
  let Y := y.toNat
  let Z := z.toNat
  have hY : (Y : ℤ) = y := Int.toNat_of_nonneg hy
  have hZ : (Z : ℤ) = z := Int.toNat_of_nonneg hz
  have hX : (X : ℤ) ^ 2 = x ^ 2 := by
    change ((x.natAbs : ℕ) : ℤ) ^ 2 = x ^ 2
    rw [Int.natCast_natAbs, sq_abs]
  have hp := polygonal_identity 5 Y
  have hh := polygonal_identity 6 Z
  change 2 * (OeisA160324.pentagonal Y : ℤ) = 3 * (Y : ℤ) * ((Y : ℤ) - 1) + 2 * (Y : ℤ) at hp
  change 2 * (hexagonal Z : ℤ) = 4 * (Z : ℤ) * ((Z : ℤ) - 1) + 2 * (Z : ℤ) at hh
  rw [hY] at hp
  rw [hZ] at hh
  have hval : X ^ 2 + OeisA160324.pentagonal Y + hexagonal Z = n := by
    exact_mod_cast (show (X : ℤ) ^ 2 + (OeisA160324.pentagonal Y : ℤ) + (hexagonal Z : ℤ) = (n : ℤ) by
      rw [hX]
      nlinarith only [hf, hp, hh])
  have hxle : X ≤ n.sqrt := Nat.le_sqrt'.mpr (by omega)
  have hyle : Y ≤ n.sqrt := Nat.le_sqrt'.mpr ((pentagonal_bound Y).trans (by omega))
  have hzle : Z ≤ n.sqrt := Nat.le_sqrt'.mpr ((hexagonal_bound Z).trans (by omega))
  unfold a
  dsimp only
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨X, Finset.mem_range.mpr (by omega), ?_⟩
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨Y, Finset.mem_range.mpr (by omega), ?_⟩
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨Z, Finset.mem_range.mpr (by omega), ?_⟩
  simp [hval]

private def form (y z x : ℤ) := y^2+3*z^2+24*x^2

private def Lift (d : ℕ) : Prop := ∀ y z x : ℤ, y%6=5 → z%4=3 → 0≤x →
  ∃ u v k : ℤ, 0<u ∧ 0<v ∧ u%6=5 ∧ v%4=3 ∧ form u v k=(d:ℤ)^2*form y z x

private def GoodAt (d : ℕ) (Y Z X : ℤ) : Prop :=
  ∃ u v k : ℤ, 0<u ∧ 0<v ∧ u%6=5 ∧ v%4=3 ∧ form u v k=(d:ℤ)^2*form Y Z X

private def EvenLift (d : ℕ) : Prop := ∀ a b c : ℤ, 0≤c → GoodAt d (6*a-1) (4*b-1) (2*c)

private theorem evenLift_of_lift {d : ℕ} (hl : Lift d) : EvenLift d := by
  intro a b c hc
  exact hl _ _ _ (by omega) (by omega) (by omega)

private theorem positive_of_evenLift {d n m : ℕ} (lift : EvenLift d)
    (scaled : 6*n+1=d^2*(6*m+1))
    (seed : ∃ x y z : ℤ, 24*(2*x)^2+(6*y-1)^2+3*(4*z-1)^2=24*(m:ℤ)+4) :
    0 < OeisA160324.a n := by
  obtain ⟨x,y,z,h⟩ := seed
  obtain ⟨u,v,k,hu,hv,hu6,hv4,hk⟩ := lift y z |x| (abs_nonneg _)
  have hy : 6*((u+1)/6)-1=u := by omega
  have hz : 4*((v+1)/4)-1=v := by omega
  have hs : 6*(n:ℤ)+1=(d:ℤ)^2*(6*(m:ℤ)+1) := by exact_mod_cast scaled
  apply of_quadrant (x:=k) (y:=(u+1)/6) (z:=(v+1)/4) (by omega) (by omega)
  rw [hy,hz]
  unfold form at hk
  rw [mul_pow, sq_abs] at hk
  calc
    _ = (d:ℤ)^2*(24*(2*x)^2+(6*y-1)^2+3*(4*z-1)^2) := by linarith only [hk]
    _ = 24*(n:ℤ)+4 := by rw [h]; linarith only [hs]

private theorem lift_29 : Lift 29 := by
  intro y z x hy hz hx
  have hny : y ≠ 0 := by omega
  have hnz : z ≠ 0 := by omega
  by_cases h0 : 0 < (-5*y + 36*z + 96*x) ∧ 0 < (12*y - 11*z + 48*x)
  · exact ⟨(-5*y + 36*z + 96*x),(12*y - 11*z + 48*x),(-4*y - 6*z + 13*x),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (7*y - 48*z + 24*x) ∧ 0 < (-8*y + z + 72*x)
  · exact ⟨(7*y - 48*z + 24*x),(-8*y + z + 72*x),(-5*y - 3*z - 13*x),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (-29*y) ∧ 0 < (29*z)
  · exact ⟨(-29*y),(29*z),(-29*x),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (25*y - 24*z - 24*x) ∧ 0 < (-8*y - 19*z - 48*x)
  · exact ⟨(25*y - 24*z - 24*x),(-8*y - 19*z - 48*x),(-y - 6*z + 23*x),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (7*y + 24*z - 120*x) ∧ 0 < (16*y + z + 24*x)
  · exact ⟨(7*y + 24*z - 120*x),(16*y + z + 24*x),(-y + 9*z + 13*x),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h5 : 0 < (25*y + 24*z - 24*x) ∧ 0 < (8*y - 19*z + 48*x)
  · exact ⟨(25*y + 24*z - 24*x),(8*y - 19*z + 48*x),(-y + 6*z + 23*x),h5.1,h5.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h6 : 0 < (7*y - 24*z + 120*x) ∧ 0 < (-16*y + z + 24*x)
  · exact ⟨(7*y - 24*z + 120*x),(-16*y + z + 24*x),(-y - 9*z - 13*x),h6.1,h6.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h7 : 0 < (-5*y - 36*z + 96*x) ∧ 0 < (-12*y - 11*z - 48*x)
  · exact ⟨(-5*y - 36*z + 96*x),(-12*y - 11*z - 48*x),(-4*y + 6*z + 13*x),h7.1,h7.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  clear hy hz
  omega

private theorem lift_31 : Lift 31 := by
  intro y z x hy hz hx
  have hny : y ≠ 0 := by omega
  have hnz : z ≠ 0 := by omega
  by_cases h0 : 0 < (-23*y - 12*z + 96*x) ∧ 0 < (4*y + 25*z + 48*x)
  · exact ⟨(-23*y - 12*z + 96*x),(4*y + 25*z + 48*x),(-4*y + 6*z - 17*x),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (13*y - 48*z - 24*x) ∧ 0 < (-8*y - 11*z + 72*x)
  · exact ⟨(13*y - 48*z - 24*x),(-8*y - 11*z + 72*x),(-5*y - 3*z - 17*x),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (7*y + 12*z + 144*x) ∧ 0 < (4*y + 29*z - 24*x)
  · exact ⟨(7*y + 12*z + 144*x),(4*y + 29*z - 24*x),(-6*y + 3*z + 5*x),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (19*y + 120*x) ∧ 0 < (-31*z)
  · exact ⟨(19*y + 120*x),(-31*z),(-5*y + 19*x),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (-23*y + 36*z) ∧ 0 < (-12*y - 23*z)
  · exact ⟨(-23*y + 36*z),(-12*y - 23*z),(-31*x),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  clear hy hz
  omega

private theorem lift_35 : Lift 35 := by
  intro y z x hy hz hx
  have hny : y ≠ 0 := by omega
  have hnz : z ≠ 0 := by omega
  by_cases h0 : 0 < (31*y + 12*z + 72*x) ∧ 0 < (-4*y - 23*z + 72*x)
  · exact ⟨(31*y + 12*z + 72*x),(-4*y - 23*z + 72*x),(-3*y + 9*z + 19*x),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (y + 12*z + 168*x) ∧ 0 < (-20*y + 5*z)
  · exact ⟨(y + 12*z + 168*x),(-20*y + 5*z),(-y - 12*z + 7*x),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (-5*y + 60*z) ∧ 0 < (20*y + 5*z)
  · exact ⟨(-5*y + 60*z),(20*y + 5*z),(-35*x),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (-5*y - 60*z) ∧ 0 < (-20*y + 5*z)
  · exact ⟨(-5*y - 60*z),(-20*y + 5*z),(-35*x),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (y + 60*z - 24*x) ∧ 0 < (-4*y + 5*z + 96*x)
  · exact ⟨(y + 60*z - 24*x),(-4*y + 5*z + 96*x),(-7*y - 7*x),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h5 : 0 < (13*y - 24*z + 144*x) ∧ 0 < (-8*y - 31*z - 24*x)
  · exact ⟨(13*y - 24*z + 144*x),(-8*y - 31*z - 24*x),(-6*y + 3*z + 17*x),h5.1,h5.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h6 : 0 < (19*y - 48*z - 48*x) ∧ 0 < (16*y + 13*z + 48*x)
  · exact ⟨(19*y - 48*z - 48*x),(16*y + 13*z + 48*x),(-2*y - 6*z + 29*x),h6.1,h6.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  clear hy hz
  omega

private theorem lift_37 : Lift 37 := by
  intro y z x hy hz hx
  have hny : y ≠ 0 := by omega
  have hnz : z ≠ 0 := by omega
  by_cases h0 : 0 < (y + 48*z + 120*x) ∧ 0 < (8*y - 23*z + 72*x)
  · exact ⟨(y + 48*z + 120*x),(8*y - 23*z + 72*x),(-7*y - 3*z + 11*x),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (y - 48*z - 120*x) ∧ 0 < (-8*y - 23*z + 72*x)
  · exact ⟨(y - 48*z - 120*x),(-8*y - 23*z + 72*x),(-7*y + 3*z - 11*x),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (-29*y + 36*z + 48*x) ∧ 0 < (12*y + 17*z + 72*x)
  · exact ⟨(-29*y + 36*z + 48*x),(12*y + 17*z + 72*x),(-2*y - 9*z + 25*x),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (-29*y - 36*z - 48*x) ∧ 0 < (-12*y + 17*z + 72*x)
  · exact ⟨(-29*y - 36*z - 48*x),(-12*y + 17*z + 72*x),(-2*y + 9*z - 25*x),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (31*y + 24*z - 72*x) ∧ 0 < (8*y + 5*z + 96*x)
  · exact ⟨(31*y + 24*z - 72*x),(8*y + 5*z + 96*x),(-3*y + 12*z + x),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  clear hy hz
  omega

private theorem lift_43 : Lift 43 := by
  intro y z x hy hz hx
  have hny : y ≠ 0 := by omega
  have hnz : z ≠ 0 := by omega
  by_cases h0 : 0 < (25*y - 12*z + 168*x) ∧ 0 < (-20*y + z + 72*x)
  · exact ⟨(25*y - 12*z + 168*x),(-20*y + z + 72*x),(-y - 15*z - 5*x),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (25*y + 12*z + 168*x) ∧ 0 < (20*y + z - 72*x)
  · exact ⟨(25*y + 12*z + 168*x),(20*y + z - 72*x),(-y + 15*z - 5*x),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (-11*y + 24*z + 192*x) ∧ 0 < (-8*y + 37*z - 48*x)
  · exact ⟨(-11*y + 24*z + 192*x),(-8*y + 37*z - 48*x),(-8*y - 6*z - 5*x),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (7*y - 60*z + 120*x) ∧ 0 < (-20*y - 19*z - 48*x)
  · exact ⟨(7*y - 60*z + 120*x),(-20*y - 19*z - 48*x),(-5*y + 6*z + 31*x),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (43*y) ∧ 0 < (-7*z + 120*x)
  · exact ⟨(43*y),(-7*z + 120*x),(-15*z - 7*x),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  clear hy hz
  omega

private theorem lift_47 : Lift 47 := by
  intro y z x hy hz hx
  have hny : y ≠ 0 := by omega
  have hnz : z ≠ 0 := by omega
  by_cases h0 : 0 < (25*y + 12*z + 192*x) ∧ 0 < (-20*y - 19*z + 72*x)
  · exact ⟨(25*y + 12*z + 192*x),(-20*y - 19*z + 72*x),(-4*y + 15*z + 5*x),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (-29*y + 48*z + 120*x) ∧ 0 < (8*y + 37*z - 72*x)
  · exact ⟨(-29*y + 48*z + 120*x),(8*y + 37*z - 72*x),(-7*y - 3*z - 31*x),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (25*y - 60*z - 96*x) ∧ 0 < (4*y - 19*z + 120*x)
  · exact ⟨(25*y - 60*z - 96*x),(4*y - 19*z + 120*x),(-8*y - 9*z - 5*x),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (-41*y - 36*z - 48*x) ∧ 0 < (-12*y + 25*z + 96*x)
  · exact ⟨(-41*y - 36*z - 48*x),(-12*y + 25*z + 96*x),(-2*y + 12*z - 31*x),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (25*y - 12*z + 192*x) ∧ 0 < (20*y - 19*z - 72*x)
  · exact ⟨(25*y - 12*z + 192*x),(20*y - 19*z - 72*x),(-4*y - 15*z + 5*x),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h5 : 0 < (-29*y + 24*z + 168*x) ∧ 0 < (16*y + 37*z + 24*x)
  · exact ⟨(-29*y + 24*z + 168*x),(16*y + 37*z + 24*x),(-5*y + 9*z - 31*x),h5.1,h5.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  clear hy hz
  omega

private theorem lift_49 : Lift 49 := by
  intro y z x hy hz hx
  have hny : y ≠ 0 := by omega
  have hnz : z ≠ 0 := by omega
  by_cases h0 : 0 < (37*y - 36*z + 120*x) ∧ 0 < (-12*y + 13*z + 120*x)
  · exact ⟨(37*y - 36*z + 120*x),(-12*y + 13*z + 120*x),(-5*y - 15*z + x),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (-5*y + 60*z + 168*x) ∧ 0 < (-28*y - 7*z)
  · exact ⟨(-5*y + 60*z + 168*x),(-28*y - 7*z),(-y + 12*z - 35*x),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (37*y + 36*z - 120*x) ∧ 0 < (12*y + 13*z + 120*x)
  · exact ⟨(37*y + 36*z - 120*x),(12*y + 13*z + 120*x),(-5*y + 15*z - x),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (-47*y - 24*z) ∧ 0 < (8*y - 47*z)
  · exact ⟨(-47*y - 24*z),(8*y - 47*z),(-49*x),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (-5*y - 84*z - 24*x) ∧ 0 < (20*y - 7*z + 96*x)
  · exact ⟨(-5*y - 84*z - 24*x),(20*y - 7*z + 96*x),(-7*y + 35*x),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h5 : 0 < (-5*y - 36*z + 216*x) ∧ 0 < (-12*y + 41*z + 48*x)
  · exact ⟨(-5*y - 36*z + 216*x),(-12*y + 41*z + 48*x),(-9*y - 6*z - 13*x),h5.1,h5.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  clear hy hz
  omega

private theorem lift_53 : Lift 53 := by
  intro y z x hy hz hx
  have hny : y ≠ 0 := by omega
  have hnz : z ≠ 0 := by omega
  by_cases h0 : 0 < (-29*y + 36*z + 192*x) ∧ 0 < (12*y - 35*z + 96*x)
  · exact ⟨(-29*y + 36*z + 192*x),(12*y - 35*z + 96*x),(-8*y - 12*z - 11*x),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (19*y + 84*z - 48*x) ∧ 0 < (-4*y + 13*z + 144*x)
  · exact ⟨(19*y + 84*z - 48*x),(-4*y + 13*z + 144*x),(-10*y + 6*z - 11*x),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (-35*y - 60*z + 96*x) ∧ 0 < (4*y - 31*z - 120*x)
  · exact ⟨(-35*y - 60*z + 96*x),(4*y - 31*z - 120*x),(-8*y + 9*z - 25*x),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (49*y + 24*z - 72*x) ∧ 0 < (8*y + 5*z + 144*x)
  · exact ⟨(49*y + 24*z - 72*x),(8*y + 5*z + 144*x),(-3*y + 18*z - x),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (-53*y) ∧ 0 < (53*z)
  · exact ⟨(-53*y),(53*z),(-53*x),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h5 : 0 < (-35*y + 12*z - 192*x) ∧ 0 < (-20*y - 31*z + 72*x)
  · exact ⟨(-35*y + 12*z - 192*x),(-20*y - 31*z + 72*x),(-4*y + 15*z + 25*x),h5.1,h5.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h6 : 0 < (-35*y - 12*z + 192*x) ∧ 0 < (20*y - 31*z + 72*x)
  · exact ⟨(-35*y - 12*z + 192*x),(20*y - 31*z + 72*x),(-4*y - 15*z - 25*x),h6.1,h6.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  clear hy hz
  omega

private theorem lift_55 : Lift 55 := by
  intro y z x hy hz hx
  have hny : y ≠ 0 := by omega
  have hnz : z ≠ 0 := by omega
  by_cases h0 : 0 < (-47*y + 36*z - 96*x) ∧ 0 < (-12*y + z + 144*x)
  · exact ⟨(-47*y + 36*z - 96*x),(-12*y + z + 144*x),(-4*y - 18*z - 7*x),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (31*y + 60*z - 144*x) ∧ 0 < (20*y + 5*z + 120*x)
  · exact ⟨(31*y + 60*z - 144*x),(20*y + 5*z + 120*x),(-6*y + 15*z + 19*x),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (-17*y - 60*z + 192*x) ∧ 0 < (28*y + 5*z + 72*x)
  · exact ⟨(-17*y - 60*z + 192*x),(28*y + 5*z + 72*x),(-4*y + 15*z + 29*x),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (-53*y - 72*x) ∧ 0 < (-55*z)
  · exact ⟨(-53*y - 72*x),(-55*z),(-3*y + 53*x),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (-11*y - 72*z - 168*x) ∧ 0 < (-35*z + 120*x)
  · exact ⟨(-11*y - 72*z - 168*x),(-35*z + 120*x),(-11*y + 3*z + 7*x),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  clear hy hz
  omega

private theorem lift_59 : Lift 59 := by
  intro y z x hy hz hx
  have hny : y ≠ 0 := by omega
  have hnz : z ≠ 0 := by omega
  by_cases h0 : 0 < (43*y + 48*z + 144*x) ∧ 0 < (-16*y - 11*z + 144*x)
  · exact ⟨(43*y + 48*z + 144*x),(-16*y - 11*z + 144*x),(-6*y + 18*z - 5*x),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (-23*y + 84*z - 120*x) ∧ 0 < (4*y + 29*z + 144*x)
  · exact ⟨(-23*y + 84*z - 120*x),(4*y + 29*z + 144*x),(-11*y - 6*z + 17*x),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (43*y - 48*z - 144*x) ∧ 0 < (16*y - 11*z + 144*x)
  · exact ⟨(43*y - 48*z - 144*x),(16*y - 11*z + 144*x),(-6*y - 18*z + 5*x),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (-59*y) ∧ 0 < (-59*z)
  · exact ⟨(-59*y),(-59*z),(-59*x),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (-23*y - 84*z + 120*x) ∧ 0 < (-4*y + 29*z + 144*x)
  · exact ⟨(-23*y - 84*z + 120*x),(-4*y + 29*z + 144*x),(-11*y + 6*z - 17*x),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h5 : 0 < (55*y - 36*z - 24*x) ∧ 0 < (12*y + 49*z + 72*x)
  · exact ⟨(55*y - 36*z - 24*x),(12*y + 49*z + 72*x),(-y - 9*z + 53*x),h5.1,h5.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  clear hy hz
  omega

private theorem lift_61 : Lift 61 := by
  intro y z x hy hz hx
  have hny : y ≠ 0 := by omega
  have hnz : z ≠ 0 := by omega
  by_cases h0 : 0 < (-11*y - 60*z + 240*x) ∧ 0 < (20*y + 37*z + 96*x)
  · exact ⟨(-11*y - 60*z + 240*x),(20*y + 37*z + 96*x),(-10*y + 12*z + 13*x),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (-53*y - 12*z + 144*x) ∧ 0 < (-4*y - 55*z - 72*x)
  · exact ⟨(-53*y - 12*z + 144*x),(-4*y - 55*z - 72*x),(-6*y + 9*z - 47*x),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (7*y + 72*z - 216*x) ∧ 0 < (24*y + 29*z + 96*x)
  · exact ⟨(7*y + 72*z - 216*x),(24*y + 29*z + 96*x),(-9*y + 12*z + 25*x),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (7*y - 96*z - 120*x) ∧ 0 < (16*y - 19*z + 144*x)
  · exact ⟨(7*y - 96*z - 120*x),(16*y - 19*z + 144*x),(-11*y - 6*z + 23*x),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (7*y + 48*z + 264*x) ∧ 0 < (-32*y - 19*z + 48*x)
  · exact ⟨(7*y + 48*z + 264*x),(-32*y - 19*z + 48*x),(-5*y + 18*z - 23*x),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h5 : 0 < (-11*y + 60*z - 240*x) ∧ 0 < (-20*y + 37*z + 96*x)
  · exact ⟨(-11*y + 60*z - 240*x),(-20*y + 37*z + 96*x),(-10*y - 12*z - 13*x),h5.1,h5.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h6 : 0 < (37*y - 84*z) ∧ 0 < (28*y + 37*z)
  · exact ⟨(37*y - 84*z),(28*y + 37*z),(-61*x),h6.1,h6.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  clear hy hz
  omega

private theorem lift_65 : Lift 65 := by
  intro y z x hy hz hx
  have hny : y ≠ 0 := by omega
  have hnz : z ≠ 0 := by omega
  by_cases h0 : 0 < (25*y + 60*z + 240*x) ∧ 0 < (-20*y - 35*z + 120*x)
  · exact ⟨(25*y + 60*z + 240*x),(-20*y - 35*z + 120*x),(-10*y + 15*z - 5*x),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (y + 48*z + 288*x) ∧ 0 < (16*y + 53*z - 72*x)
  · exact ⟨(y + 48*z + 288*x),(16*y + 53*z - 72*x),(-12*y + 9*z - 11*x),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (-11*y - 60*z + 264*x) ∧ 0 < (4*y - 55*z - 96*x)
  · exact ⟨(-11*y - 60*z + 264*x),(4*y - 55*z - 96*x),(-13*y - 13*x),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (-53*y + 60*z - 72*x) ∧ 0 < (-20*y - 35*z + 120*x)
  · exact ⟨(-53*y + 60*z - 72*x),(-20*y - 35*z + 120*x),(-3*y - 15*z - 47*x),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (43*y + 60*z - 168*x) ∧ 0 < (28*y - 35*z + 72*x)
  · exact ⟨(43*y + 60*z - 168*x),(28*y - 35*z + 72*x),(-y - 15*z - 49*x),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  clear hy hz
  omega

private theorem lift_67 : Lift 67 := by
  intro y z x hy hz hx
  have hny : y ≠ 0 := by omega
  have hnz : z ≠ 0 := by omega
  by_cases h0 : 0 < (-35*y - 72*z + 192*x) ∧ 0 < (24*y + 13*z + 144*x)
  · exact ⟨(-35*y - 72*z + 192*x),(24*y + 13*z + 144*x),(-8*y + 18*z + 19*x),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (-29*y + 24*z + 288*x) ∧ 0 < (8*y + 65*z - 24*x)
  · exact ⟨(-29*y + 24*z + 288*x),(8*y + 65*z - 24*x),(-12*y + 3*z - 31*x),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (-65*y - 12*z - 72*x) ∧ 0 < (-4*y - 43*z + 144*x)
  · exact ⟨(-65*y - 12*z - 72*x),(-4*y - 43*z + 144*x),(-3*y + 18*z + 41*x),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (61*y - 48*z) ∧ 0 < (16*y + 61*z)
  · exact ⟨(61*y - 48*z),(16*y + 61*z),(-67*x),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (y - 108*z - 120*x) ∧ 0 < (12*y - 23*z + 168*x)
  · exact ⟨(y - 108*z - 120*x),(12*y - 23*z + 168*x),(-13*y - 3*z + 19*x),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h5 : 0 < (-35*y + 72*z - 192*x) ∧ 0 < (-24*y + 13*z + 144*x)
  · exact ⟨(-35*y + 72*z - 192*x),(-24*y + 13*z + 144*x),(-8*y - 18*z - 19*x),h5.1,h5.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  clear hy hz
  omega

private theorem lift_71 : Lift 71 := by
  intro y z x hy hz hx
  have hny : y ≠ 0 := by omega
  have hnz : z ≠ 0 := by omega
  by_cases h0 : 0 < (-47*y - 36*z + 240*x) ∧ 0 < (12*y + 53*z + 120*x)
  · exact ⟨(-47*y - 36*z + 240*x),(12*y + 53*z + 120*x),(-10*y + 15*z - 29*x),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (37*y - 72*z + 216*x) ∧ 0 < (-24*y - 55*z - 48*x)
  · exact ⟨(37*y - 72*z + 216*x),(-24*y - 55*z - 48*x),(-9*y + 6*z + 53*x),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (-5*y + 96*z + 216*x) ∧ 0 < (40*y + 13*z - 24*x)
  · exact ⟨(-5*y + 96*z + 216*x),(40*y + 13*z - 24*x),(-3*y + 15*z - 55*x),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (37*y - 48*z - 264*x) ∧ 0 < (32*y + 41*z + 48*x)
  · exact ⟨(37*y - 48*z - 264*x),(32*y + 41*z + 48*x),(-5*y + 18*z - 43*x),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (-5*y - 96*z + 216*x) ∧ 0 < (-40*y + 13*z + 24*x)
  · exact ⟨(-5*y - 96*z + 216*x),(-40*y + 13*z + 24*x),(-3*y - 15*z - 55*x),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h5 : 0 < (-17*y + 84*z - 240*x) ∧ 0 < (-4*y + 49*z + 144*x)
  · exact ⟨(-17*y + 84*z - 240*x),(-4*y + 49*z + 144*x),(-14*y - 6*z + 7*x),h5.1,h5.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  clear hy hz
  omega

private theorem lift_73 : Lift 73 := by
  intro y z x hy hz hx
  have hny : y ≠ 0 := by omega
  have hnz : z ≠ 0 := by omega
  by_cases h0 : 0 < (61*y - 36*z + 168*x) ∧ 0 < (-12*y + 37*z + 168*x)
  · exact ⟨(61*y - 36*z + 168*x),(-12*y + 37*z + 168*x),(-7*y - 21*z + 25*x),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (-29*y + 36*z + 312*x) ∧ 0 < (-36*y + 17*z - 96*x)
  · exact ⟨(-29*y + 36*z + 312*x),(-36*y + 17*z - 96*x),(-5*y - 24*z + 11*x),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (55*y - 48*z + 192*x) ∧ 0 < (-16*y - 67*z - 24*x)
  · exact ⟨(55*y - 48*z + 192*x),(-16*y - 67*z - 24*x),(-8*y + 3*z + 61*x),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (61*y + 36*z - 168*x) ∧ 0 < (12*y + 37*z + 168*x)
  · exact ⟨(61*y + 36*z - 168*x),(12*y + 37*z + 168*x),(-7*y + 21*z - 25*x),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (-71*y - 24*z + 48*x) ∧ 0 < (8*y - 23*z + 192*x)
  · exact ⟨(-71*y - 24*z + 48*x),(8*y - 23*z + 192*x),(-2*y + 24*z + 25*x),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h5 : 0 < (25*y + 336*x) ∧ 0 < (73*z)
  · exact ⟨(25*y + 336*x),(73*z),(-14*y + 25*x),h5.1,h5.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  clear hy hz
  omega

private theorem lift_77 : Lift 77 := by
  intro y z x hy hz hx
  have hny : y ≠ 0 := by omega
  have hnz : z ≠ 0 := by omega
  by_cases h0 : 0 < (-59*y + 12*z + 240*x) ∧ 0 < (28*y - 7*z + 168*x)
  · exact ⟨(-59*y + 12*z + 240*x),(28*y - 7*z + 168*x),(-2*y - 27*z - x),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (-59*y - 12*z - 240*x) ∧ 0 < (-28*y - 7*z + 168*x)
  · exact ⟨(-59*y - 12*z - 240*x),(-28*y - 7*z + 168*x),(-2*y + 27*z + x),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (55*y - 264*x) ∧ 0 < (24*y + 49*z + 120*x)
  · exact ⟨(55*y - 264*x),(24*y + 49*z + 120*x),(-7*y + 21*z - 35*x),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (-77*y) ∧ 0 < (49*z - 168*x)
  · exact ⟨(-77*y),(49*z - 168*x),(-21*z - 49*x),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (-11*y - 84*z + 288*x) ∧ 0 < (44*y - 7*z + 24*x)
  · exact ⟨(-11*y - 84*z + 288*x),(44*y - 7*z + 24*x),(-21*z - 49*x),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h5 : 0 < (55*y + 72*z - 168*x) ∧ 0 < (49*z + 168*x)
  · exact ⟨(55*y + 72*z - 168*x),(49*z + 168*x),(-11*y + 15*z - 35*x),h5.1,h5.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  clear hy hz
  omega

private theorem lift_83 : Lift 83 := by
  intro y z x hy hz hx
  have hny : y ≠ 0 := by omega
  have hnz : z ≠ 0 := by omega
  by_cases h0 : 0 < (61*y + 48*z + 240*x) ∧ 0 < (-32*y + 17*z + 168*x)
  · exact ⟨(61*y + 48*z + 240*x),(-32*y + 17*z + 168*x),(-2*y + 27*z - 31*x),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (-17*y - 60*z + 360*x) ∧ 0 < (20*y - 71*z - 72*x)
  · exact ⟨(-17*y - 60*z + 360*x),(20*y - 71*z - 72*x),(-15*y - 9*z - 29*x),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (79*y - 36*z - 72*x) ∧ 0 < (12*y + 25*z + 216*x)
  · exact ⟨(79*y - 36*z - 72*x),(12*y + 25*z + 216*x),(-3*y - 27*z + 29*x),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (19*y + 96*z + 288*x) ∧ 0 < (-32*y - 35*z + 144*x)
  · exact ⟨(19*y + 96*z + 288*x),(-32*y - 35*z + 144*x),(-12*y + 18*z - 29*x),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (-35*y - 120*z - 144*x) ∧ 0 < (-40*y + 17*z + 120*x)
  · exact ⟨(-35*y - 120*z - 144*x),(-40*y + 17*z + 120*x),(-6*y + 15*z - 65*x),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h5 : 0 < (61*y + 96*z - 48*x) ∧ 0 < (-16*y + 17*z - 216*x)
  · exact ⟨(61*y + 96*z - 48*x),(-16*y + 17*z - 216*x),(-10*y + 21*z + 31*x),h5.1,h5.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  clear hy hz
  omega

private theorem lift_85 : Lift 85 := by
  intro y z x hy hz hx
  have hny : y ≠ 0 := by omega
  have hnz : z ≠ 0 := by omega
  by_cases h0 : 0 < (49*y + 48*z + 312*x) ∧ 0 < (-40*y + 25*z + 120*x)
  · exact ⟨(49*y + 48*z + 312*x),(-40*y + 25*z + 120*x),(-y - 27*z + 37*x),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (-17*y + 408*x) ∧ 0 < (-48*y + 5*z - 48*x)
  · exact ⟨(-17*y + 408*x),(-48*y + 5*z - 48*x),(-y - 30*z - x),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (49*y - 48*z + 312*x) ∧ 0 < (40*y + 25*z - 120*x)
  · exact ⟨(49*y - 48*z + 312*x),(40*y + 25*z - 120*x),(-y + 27*z + 37*x),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (-47*y + 96*z - 216*x) ∧ 0 < (40*y + 25*z - 120*x)
  · exact ⟨(-47*y + 96*z - 216*x),(40*y + 25*z - 120*x),(-3*y - 21*z - 59*x),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (79*y - 48*z + 72*x) ∧ 0 < (-16*y - 43*z + 192*x)
  · exact ⟨(79*y - 48*z + 72*x),(-16*y - 43*z + 192*x),(-3*y - 24*z - 49*x),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  clear hy hz
  omega

private theorem lift_89 : Lift 89 := by
  intro y z x hy hz hx
  have hny : y ≠ 0 := by omega
  have hnz : z ≠ 0 := by omega
  by_cases h0 : 0 < (55*y - 24*z + 336*x) ∧ 0 < (-40*y - 23*z + 144*x)
  · exact ⟨(55*y - 24*z + 336*x),(-40*y - 23*z + 144*x),(-2*y + 30*z + 25*x),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (73*y + 72*z - 144*x) ∧ 0 < (24*y - 19*z + 216*x)
  · exact ⟨(73*y + 72*z - 144*x),(24*y - 19*z + 216*x),(-6*y + 27*z + 35*x),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (-83*y + 36*z - 120*x) ∧ 0 < (-12*y + 17*z + 240*x)
  · exact ⟨(-83*y + 36*z - 120*x),(-12*y + 17*z + 240*x),(-5*y - 30*z + 11*x),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (7*y - 72*z - 384*x) ∧ 0 < (-24*y - 71*z + 96*x)
  · exact ⟨(7*y - 72*z - 384*x),(-24*y - 71*z + 96*x),(-16*y + 12*z - 25*x),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (25*y + 144*z - 96*x) ∧ 0 < (48*y - 19*z + 72*x)
  · exact ⟨(25*y + 144*z - 96*x),(48*y - 19*z + 72*x),(-4*y + 9*z + 83*x),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h5 : 0 < (13*y - 132*z - 216*x) ∧ 0 < (28*y - 31*z + 192*x)
  · exact ⟨(13*y - 132*z - 216*x),(28*y - 31*z + 192*x),(-15*y - 12*z + 37*x),h5.1,h5.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  clear hy hz
  omega

private theorem lift_91 : Lift 91 := by
  intro y z x hy hz hx
  have hny : y ≠ 0 := by omega
  have hnz : z ≠ 0 := by omega
  by_cases h0 : 0 < (-53*y - 48*z + 336*x) ∧ 0 < (32*y + 41*z + 168*x)
  · exact ⟨(-53*y - 48*z + 336*x),(32*y + 41*z + 168*x),(-10*y + 27*z - 7*x),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (-41*y - 60*z + 360*x) ∧ 0 < (-20*y - 67*z - 144*x)
  · exact ⟨(-41*y - 60*z + 360*x),(-20*y - 67*z - 144*x),(-15*y + 18*z - 17*x),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (-23*y + 132*z + 216*x) ∧ 0 < (28*y + 49*z - 168*x)
  · exact ⟨(-23*y + 132*z + 216*x),(28*y + 49*z - 168*x),(-15*y + 3*z - 53*x),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (37*y - 144*z) ∧ 0 < (48*y + 37*z)
  · exact ⟨(37*y - 144*z),(48*y + 37*z),(-91*x),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (-77*y - 84*z) ∧ 0 < (-28*y + 77*z)
  · exact ⟨(-77*y - 84*z),(-28*y + 77*z),(-91*x),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  clear hy hz
  omega

private theorem lift_97 : Lift 97 := by
  intro y z x hy hz hx
  have hny : y ≠ 0 := by omega
  have hnz : z ≠ 0 := by omega
  by_cases h0 : 0 < (-65*y + 72*z + 288*x) ∧ 0 < (24*y - 43*z + 216*x)
  · exact ⟨(-65*y + 72*z + 288*x),(24*y - 43*z + 216*x),(-12*y - 27*z - 11*x),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (-11*y - 84*z + 408*x) ∧ 0 < (52*y - 35*z - 24*x)
  · exact ⟨(-11*y - 84*z + 408*x),(52*y - 35*z - 24*x),(-7*y - 27*z - 49*x),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (-11*y + 108*z - 360*x) ∧ 0 < (36*y + 61*z + 120*x)
  · exact ⟨(-11*y + 108*z - 360*x),(36*y + 61*z + 120*x),(-15*y + 15*z + 47*x),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (-65*y - 72*z - 288*x) ∧ 0 < (-24*y - 43*z + 216*x)
  · exact ⟨(-65*y - 72*z - 288*x),(-24*y - 43*z + 216*x),(-12*y + 27*z + 11*x),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (-95*y - 96*x) ∧ 0 < (97*z)
  · exact ⟨(-95*y - 96*x),(97*z),(-4*y + 95*x),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h5 : 0 < (49*y + 144*z + 48*x) ∧ 0 < (48*y - 47*z - 48*x)
  · exact ⟨(49*y + 144*z + 48*x),(48*y - 47*z - 48*x),(-2*y + 6*z - 95*x),h5.1,h5.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  clear hy hz
  omega

private theorem lift_119 : Lift 119 := by
  intro y z x hy hz hx
  have hny : y ≠ 0 := by omega
  have hnz : z ≠ 0 := by omega
  by_cases h0 : 0 < (85*y + 408*x) ∧ 0 < (-48*y - 7*z + 240*x)
  · exact ⟨(85*y + 408*x),(-48*y - 7*z + 240*x),(-y + 42*z + 5*x),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (85*y - 408*x) ∧ 0 < (48*y - 7*z + 240*x)
  · exact ⟨(85*y - 408*x),(48*y - 7*z + 240*x),(-y - 42*z - 5*x),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (-17*y - 12*z + 576*x) ∧ 0 < (-68*y + z - 48*x)
  · exact ⟨(-17*y - 12*z + 576*x),(-68*y + z - 48*x),(-42*z - 7*x),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (-47*y - 132*z - 384*x) ∧ 0 < (28*y - 91*z + 168*x)
  · exact ⟨(-47*y - 132*z - 384*x),(28*y - 91*z + 168*x),(-20*y - 3*z + 67*x),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (43*y + 144*z - 360*x) ∧ 0 < (24*y + 61*z + 264*x)
  · exact ⟨(43*y + 144*z - 360*x),(24*y + 61*z + 264*x),(-21*y + 21*z + 7*x),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  clear hy hz
  omega

private theorem lift_121 : Lift 121 := by
  intro y z x hy hz hx
  have hny : y ≠ 0 := by omega
  have hnz : z ≠ 0 := by omega
  by_cases h0 : 0 < (-83*y + 84*z + 360*x) ∧ 0 < (44*y - 11*z + 264*x)
  · exact ⟨(-83*y + 84*z + 360*x),(44*y - 11*z + 264*x),(-9*y - 39*z + 23*x),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (7*y - 48*z + 576*x) ∧ 0 < (-16*y - 115*z - 72*x)
  · exact ⟨(7*y - 48*z + 576*x),(-16*y - 115*z - 72*x),(-24*y + 9*z + 13*x),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (-77*y + 132*z - 264*x) ∧ 0 < (-4*y + 65*z + 288*x)
  · exact ⟨(-77*y + 132*z - 264*x),(-4*y + 65*z + 288*x),(-19*y - 24*z + 37*x),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (121*y) ∧ 0 < (77*z + 264*x)
  · exact ⟨(121*y),(77*z + 264*x),(-33*z + 77*x),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (-83*y - 132*z - 216*x) ∧ 0 < (-28*y - 11*z + 312*x)
  · exact ⟨(-83*y - 132*z - 216*x),(-28*y - 11*z + 312*x),(-15*y + 33*z - 23*x),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h5 : 0 < (73*y + 144*z - 240*x) ∧ 0 < (48*y - 23*z + 240*x)
  · exact ⟨(73*y + 144*z - 240*x),(48*y - 23*z + 240*x),(-10*y + 30*z + 71*x),h5.1,h5.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  clear hy hz
  omega

private theorem lift_125 : Lift 125 := by
  intro y z x hy hz hx
  have hny : y ≠ 0 := by omega
  have hnz : z ≠ 0 := by omega
  by_cases h0 : 0 < (-95*y - 60*z + 360*x) ∧ 0 < (20*y + 85*z + 240*x)
  · exact ⟨(-95*y - 60*z + 360*x),(20*y + 85*z + 240*x),(-15*y + 30*z - 55*x),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (37*y - 180*z - 288*x) ∧ 0 < (12*y - 55*z + 312*x)
  · exact ⟨(37*y - 180*z - 288*x),(12*y - 55*z + 312*x),(-24*y - 15*z + x),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (91*y + 132*z - 192*x) ∧ 0 < (-20*y + 85*z + 240*x)
  · exact ⟨(91*y + 132*z - 192*x),(-20*y + 85*z + 240*x),(-16*y + 18*z - 83*x),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (-101*y - 108*z - 192*x) ∧ 0 < (-36*y + 37*z + 288*x)
  · exact ⟨(-101*y - 108*z - 192*x),(-36*y + 37*z + 288*x),(-8*y + 36*z - 61*x),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (91*y - 60*z - 384*x) ∧ 0 < (44*y + 85*z + 144*x)
  · exact ⟨(91*y - 60*z - 384*x),(44*y + 85*z + 144*x),(-8*y + 30*z - 83*x),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  clear hy hz
  omega

private theorem lift_143 : Lift 143 := by
  intro y z x hy hz hx
  have hny : y ≠ 0 := by omega
  have hnz : z ≠ 0 := by omega
  by_cases h0 : 0 < (55*y - 132*z + 528*x) ∧ 0 < (-44*y + 77*z + 264*x)
  · exact ⟨(55*y - 132*z + 528*x),(-44*y + 77*z + 264*x),(-22*y - 33*z - 11*x),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (-35*y - 72*z + 648*x) ∧ 0 < (-24*y - 127*z - 144*x)
  · exact ⟨(-35*y - 72*z + 648*x),(-24*y - 127*z - 144*x),(-27*y + 18*z - 19*x),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (55*y + 132*z + 528*x) ∧ 0 < (-20*y + 121*z - 192*x)
  · exact ⟨(55*y + 132*z + 528*x),(-20*y + 121*z - 192*x),(-26*y + 65*x),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (61*y + 72*z + 600*x) ∧ 0 < (72*y + 17*z - 192*x)
  · exact ⟨(61*y + 72*z + 600*x),(72*y + 17*z - 192*x),(-7*y + 48*z - 29*x),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (-131*y - 96*z - 72*x) ∧ 0 < (-32*y + 113*z + 192*x)
  · exact ⟨(-131*y - 96*z - 72*x),(-32*y + 113*z + 192*x),(-3*y + 24*z - 125*x),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h5 : 0 < (-35*y + 72*z + 648*x) ∧ 0 < (24*y - 127*z + 144*x)
  · exact ⟨(-35*y + 72*z + 648*x),(24*y - 127*z + 144*x),(-27*y - 18*z - 19*x),h5.1,h5.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  clear hy hz
  omega

private theorem lift_169 : Lift 169 := by
  intro y z x hy hz hx
  have hny : y ≠ 0 := by omega
  have hnz : z ≠ 0 := by omega
  by_cases h0 : 0 < (25*y - 264*z - 336*x) ∧ 0 < (-8*y - 71*z + 432*x)
  · exact ⟨(25*y - 264*z - 336*x),(-8*y - 71*z + 432*x),(-34*y - 6*z - 23*x),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (7*y + 192*z + 624*x) ∧ 0 < (16*y + 125*z - 312*x)
  · exact ⟨(7*y + 192*z + 624*x),(16*y + 125*z - 312*x),(-34*y + 9*z - 13*x),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (7*y - 192*z + 624*x) ∧ 0 < (-16*y + 125*z + 312*x)
  · exact ⟨(7*y - 192*z + 624*x),(-16*y + 125*z + 312*x),(-34*y - 9*z - 13*x),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (-137*y - 168*z - 96*x) ∧ 0 < (-56*y + 125*z + 168*x)
  · exact ⟨(-137*y - 168*z - 96*x),(-56*y + 125*z + 168*x),(-4*y + 21*z - 157*x),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (73*y - 264*z) ∧ 0 < (88*y + 73*z)
  · exact ⟨(73*y - 264*z),(88*y + 73*z),(-169*x),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  clear hy hz
  omega

private theorem lift_187 : Lift 187 := by
  intro y z x hy hz hx
  have hny : y ≠ 0 := by omega
  have hnz : z ≠ 0 := by omega
  by_cases h0 : 0 < (-101*y - 24*z + 768*x) ∧ 0 < (88*y - 55*z + 264*x)
  · exact ⟨(-101*y - 24*z + 768*x),(88*y - 55*z + 264*x),(-8*y - 63*z - 41*x),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (-155*y + 120*z - 384*x) ∧ 0 < (-40*y + 37*z + 480*x)
  · exact ⟨(-155*y + 120*z - 384*x),(-40*y + 37*z + 480*x),(-16*y - 60*z + 5*x),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (85*y + 816*x) ∧ 0 < (96*y - 11*z - 240*x)
  · exact ⟨(85*y + 816*x),(96*y - 11*z - 240*x),(-2*y - 66*z + 5*x),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (91*y - 264*z + 288*x) ∧ 0 < (-88*y - 55*z + 264*x)
  · exact ⟨(91*y - 264*z + 288*x),(-88*y - 55*z + 264*x),(-12*y - 33*z - 151*x),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  clear hy hz
  omega

private theorem lift_221 : Lift 221 := by
  intro y z x hy hz hx
  have hny : y ≠ 0 := by omega
  have hnz : z ≠ 0 := by omega
  by_cases h0 : 0 < (-167*y + 48*z + 696*x) ∧ 0 < (64*y - 115*z + 432*x)
  · exact ⟨(-167*y + 48*z + 696*x),(64*y - 115*z + 432*x),(-19*y - 66*z - 73*x),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (-65*y + 156*z + 936*x) ∧ 0 < (-52*y + 169*z - 312*x)
  · exact ⟨(-65*y + 156*z + 936*x),(-52*y + 169*z - 312*x),(-39*y - 39*z - 13*x),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (103*y - 72*z + 936*x) ∧ 0 < (96*y - 95*z - 312*x)
  · exact ⟨(103*y - 72*z + 936*x),(96*y - 95*z - 312*x),(-21*y - 69*z + 13*x),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (-167*y + 192*z + 456*x) ∧ 0 < (16*y - 115*z + 528*x)
  · exact ⟨(-167*y + 192*z + 456*x),(16*y - 115*z + 528*x),(-29*y - 54*z - 73*x),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (-5*y - 84*z + 1056*x) ∧ 0 < (100*y + 133*z + 96*x)
  · exact ⟨(-5*y - 84*z + 1056*x),(100*y + 133*z + 96*x),(-28*y + 60*z + 35*x),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  clear hy hz
  omega

private theorem lift_289 : Lift 289 := by
  intro y z x hy hz hx
  have hny : y ≠ 0 := by omega
  have hnz : z ≠ 0 := by omega
  by_cases h0 : 0 < (-161*y + 240*z + 960*x) ∧ 0 < (80*y - 139*z + 600*x)
  · exact ⟨(-161*y + 240*z + 960*x),(80*y - 139*z + 600*x),(-40*y - 75*z - 11*x),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (235*y - 156*z - 696*x) ∧ 0 < (92*y + 41*z + 672*x)
  · exact ⟨(235*y - 156*z - 696*x),(92*y + 41*z + 672*x),(-11*y - 96*z + 83*x),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (-113*y + 48*z + 1296*x) ∧ 0 < (-128*y + 149*z - 312*x)
  · exact ⟨(-113*y + 48*z + 1296*x),(-128*y + 149*z - 312*x),(-30*y - 87*z - 37*x),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (-203*y - 348*z - 216*x) ∧ 0 < (44*y - 131*z + 696*x)
  · exact ⟨(-203*y - 348*z - 216*x),(44*y - 131*z + 696*x),(-39*y + 57*z + 145*x),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (85*y + 204*z + 1224*x) ∧ 0 < (68*y + 221*z - 408*x)
  · exact ⟨(85*y + 204*z + 1224*x),(68*y + 221*z - 408*x),(-51*y + 51*z + 17*x),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  clear hy hz
  omega

private theorem class_19_00 (a b c : ℤ) (hc : 0 ≤ c) : GoodAt 19 (12*a - 1) (8*b - 1) (2*c) := by
  by_cases h0 : 0 < (-96*a + 168*b + 120*c - 13) ∧ 0 < (-12*a - 112*b + 72*c + 15)
  · exact ⟨(-96*a + 168*b + 120*c - 13),(-12*a - 112*b + 72*c + 15),(-42*a - 12*b - 14*c + 5),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (156*a + 192*b - 37) ∧ 0 < (-96*a + 104*b - 5)
  · exact ⟨(156*a + 192*b - 37),(-96*a + 104*b - 5),(38*c),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (-96*a - 24*b + 168*c + 11) ∧ 0 < (84*a - 112*b + 24*c + 7)
  · exact ⟨(-96*a - 24*b + 168*c + 11),(84*a - 112*b + 24*c + 7),(-30*a - 36*b - 14*c + 7),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (228*a - 19) ∧ 0 < (-152*b + 19)
  · exact ⟨(228*a - 19),(-152*b + 19),(-38*c),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (-204*a - 96*b - 48*c + 29) ∧ 0 < (-48*a + 40*b + 96*c - 1)
  · exact ⟨(-204*a - 96*b - 48*c + 29),(-48*a + 40*b + 96*c - 1),(-12*a + 48*b - 14*c - 5),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h5 : 0 < (228*a - 19) ∧ 0 < (136*b + 48*c - 17)
  · exact ⟨(228*a - 19),(136*b + 48*c - 17),(-24*b + 34*c + 3),h5.1,h5.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  omega

private theorem class_19_01 (a b c : ℤ) (hc : 0 ≤ c) : GoodAt 19 (12*a - 1) (8*b + 3) (2*c) := by
  by_cases h0 : 0 < (-96*a + 168*b + 120*c + 71) ∧ 0 < (-12*a - 112*b + 72*c - 41)
  · exact ⟨(-96*a + 168*b + 120*c + 71),(-12*a - 112*b + 72*c - 41),(-42*a - 12*b - 14*c - 1),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (156*a + 192*b + 59) ∧ 0 < (-96*a + 104*b + 47)
  · exact ⟨(156*a + 192*b + 59),(-96*a + 104*b + 47),(38*c),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (-96*a - 24*b + 168*c - 1) ∧ 0 < (84*a - 112*b + 24*c - 49)
  · exact ⟨(-96*a - 24*b + 168*c - 1),(84*a - 112*b + 24*c - 49),(-30*a - 36*b - 14*c - 11),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (228*a - 19) ∧ 0 < (-152*b - 57)
  · exact ⟨(228*a - 19),(-152*b - 57),(-38*c),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (-204*a - 96*b - 48*c - 19) ∧ 0 < (-48*a + 40*b + 96*c + 19)
  · exact ⟨(-204*a - 96*b - 48*c - 19),(-48*a + 40*b + 96*c + 19),(-12*a + 48*b - 14*c + 19),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h5 : 0 < (228*a - 19) ∧ 0 < (136*b + 48*c + 51)
  · exact ⟨(228*a - 19),(136*b + 48*c + 51),(-24*b + 34*c - 9),h5.1,h5.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  omega

private theorem class_19_10 (a b c : ℤ) (hc : 0 ≤ c) : GoodAt 19 (12*a + 5) (8*b - 1) (2*c) := by
  by_cases h0 : 0 < (-204*a + 96*b + 48*c - 97) ∧ 0 < (48*a + 40*b + 96*c + 15)
  · exact ⟨(-204*a + 96*b + 48*c - 97),(48*a + 40*b + 96*c + 15),(-12*a - 48*b + 14*c + 1),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (228*a + 95) ∧ 0 < (136*b + 48*c - 17)
  · exact ⟨(228*a + 95),(136*b + 48*c - 17),(-24*b + 34*c + 3),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (-204*a - 96*b - 48*c - 73) ∧ 0 < (-48*a + 40*b + 96*c - 25)
  · exact ⟨(-204*a - 96*b - 48*c - 73),(-48*a + 40*b + 96*c - 25),(-12*a + 48*b - 14*c - 11),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (228*a + 95) ∧ 0 < (-152*b + 19)
  · exact ⟨(228*a + 95),(-152*b + 19),(-38*c),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (-96*a - 168*b - 120*c - 19) ∧ 0 < (12*a - 112*b + 72*c + 19)
  · exact ⟨(-96*a - 168*b - 120*c - 19),(12*a - 112*b + 72*c + 19),(-42*a + 12*b + 14*c - 19),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  omega

private theorem class_19_11 (a b c : ℤ) (hc : 0 ≤ c) : GoodAt 19 (12*a + 5) (8*b + 3) (2*c) := by
  by_cases h0 : 0 < (-204*a + 96*b + 48*c - 49) ∧ 0 < (48*a + 40*b + 96*c + 35)
  · exact ⟨(-204*a + 96*b + 48*c - 49),(48*a + 40*b + 96*c + 35),(-12*a - 48*b + 14*c - 23),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (228*a + 95) ∧ 0 < (136*b + 48*c + 51)
  · exact ⟨(228*a + 95),(136*b + 48*c + 51),(-24*b + 34*c - 9),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (-204*a - 96*b - 48*c - 121) ∧ 0 < (-48*a + 40*b + 96*c - 5)
  · exact ⟨(-204*a - 96*b - 48*c - 121),(-48*a + 40*b + 96*c - 5),(-12*a + 48*b - 14*c + 13),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (228*a + 95) ∧ 0 < (-152*b - 57)
  · exact ⟨(228*a + 95),(-152*b - 57),(-38*c),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (-96*a - 168*b - 120*c - 103) ∧ 0 < (12*a - 112*b + 72*c - 37)
  · exact ⟨(-96*a - 168*b - 120*c - 103),(12*a - 112*b + 72*c - 37),(-42*a + 12*b + 14*c - 13),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  omega

private theorem evenLift_19 : EvenLift 19 := by
  intro a b c hc
  rcases (show a%2=0 ∨ a%2=1 by omega) with ha|ha <;> rcases (show b%2=0 ∨ b%2=1 by omega) with hb|hb
  · rw [show 6*a-1=(12*(a/2) - 1) by omega,show 4*b-1=(8*(b/2) - 1) by omega]
    exact class_19_00 _ _ _ hc
  · rw [show 6*a-1=(12*(a/2) - 1) by omega,show 4*b-1=(8*(b/2) + 3) by omega]
    exact class_19_01 _ _ _ hc
  · rw [show 6*a-1=(12*(a/2) + 5) by omega,show 4*b-1=(8*(b/2) - 1) by omega]
    exact class_19_10 _ _ _ hc
  · rw [show 6*a-1=(12*(a/2) + 5) by omega,show 4*b-1=(8*(b/2) + 3) by omega]
    exact class_19_11 _ _ _ hc

private theorem class_23_00 (a b c : ℤ) (hc : 0 ≤ c) : GoodAt 23 (12*a - 1) (8*b - 1) (2*c) := by
  by_cases h0 : 0 < (-240*a - 120*b - 72*c + 35) ∧ 0 < (-60*a + 16*b + 120*c + 3)
  · exact ⟨(-240*a - 120*b - 72*c + 35),(-60*a + 16*b + 120*c + 3),(-18*a + 60*b - 10*c - 6),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (12*a - 288*b + 96*c + 35) ∧ 0 < (144*a + 40*b + 48*c - 17)
  · exact ⟨(12*a - 288*b + 96*c + 35),(144*a + 40*b + 48*c - 17),(-24*a + 24*b + 38*c - 1),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (12*a + 288*b + 96*c - 37) ∧ 0 < (-144*a + 40*b - 48*c + 7)
  · exact ⟨(12*a + 288*b + 96*c - 37),(-144*a + 40*b - 48*c + 7),(-24*a - 24*b + 38*c + 5),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (-132*a - 192*b - 144*c + 35) ∧ 0 < (-96*a - 56*b + 96*c + 15)
  · exact ⟨(-132*a - 192*b - 144*c + 35),(-96*a - 56*b + 96*c + 15),(-36*a + 48*b - 10*c - 3),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (48*a + 312*b - 24*c - 43) ∧ 0 < (132*a - 16*b + 72*c - 9)
  · exact ⟨(48*a + 312*b - 24*c - 43),(132*a - 16*b + 72*c - 9),(-30*a + 12*b + 38*c + 1),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  omega

private theorem class_23_01 (a b c : ℤ) (hc : 0 ≤ c) : GoodAt 23 (12*a - 1) (8*b + 3) (2*c) := by
  by_cases h0 : 0 < (-240*a - 120*b - 72*c - 25) ∧ 0 < (-60*a + 16*b + 120*c + 11)
  · exact ⟨(-240*a - 120*b - 72*c - 25),(-60*a + 16*b + 120*c + 11),(-18*a + 60*b - 10*c + 24),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (12*a - 288*b + 96*c - 109) ∧ 0 < (144*a + 40*b + 48*c + 3)
  · exact ⟨(12*a - 288*b + 96*c - 109),(144*a + 40*b + 48*c + 3),(-24*a + 24*b + 38*c + 11),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (12*a + 288*b + 96*c + 107) ∧ 0 < (-144*a + 40*b - 48*c + 27)
  · exact ⟨(12*a + 288*b + 96*c + 107),(-144*a + 40*b - 48*c + 27),(-24*a - 24*b + 38*c - 7),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (-132*a - 192*b - 144*c - 61) ∧ 0 < (-96*a - 56*b + 96*c - 13)
  · exact ⟨(-132*a - 192*b - 144*c - 61),(-96*a - 56*b + 96*c - 13),(-36*a + 48*b - 10*c + 21),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (48*a + 312*b - 24*c + 113) ∧ 0 < (132*a - 16*b + 72*c - 17)
  · exact ⟨(48*a + 312*b - 24*c + 113),(132*a - 16*b + 72*c - 17),(-30*a + 12*b + 38*c + 7),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  omega

private theorem class_23_10 (a b c : ℤ) (hc : 0 ≤ c) : GoodAt 23 (12*a + 5) (8*b - 1) (2*c) := by
  by_cases h0 : 0 < (-132*a + 192*b + 144*c - 79) ∧ 0 < (96*a - 56*b + 96*c + 47)
  · exact ⟨(-132*a + 192*b + 144*c - 79),(96*a - 56*b + 96*c + 47),(-36*a - 48*b + 10*c - 9),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (48*a + 72*b + 216*c + 11) ∧ 0 < (-36*a + 176*b - 24*c - 37)
  · exact ⟨(48*a + 72*b + 216*c + 11),(-36*a + 176*b - 24*c - 37),(-54*a - 12*b + 10*c - 21),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (-132*a - 192*b - 144*c - 31) ∧ 0 < (-96*a - 56*b + 96*c - 33)
  · exact ⟨(-132*a - 192*b - 144*c - 31),(-96*a - 56*b + 96*c - 33),(-36*a + 48*b - 10*c - 21),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (12*a - 288*b + 96*c + 41) ∧ 0 < (144*a + 40*b + 48*c + 55)
  · exact ⟨(12*a - 288*b + 96*c + 41),(144*a + 40*b + 48*c + 55),(-24*a + 24*b + 38*c - 13),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (48*a + 264*b + 120*c - 13) ∧ 0 < (156*a - 16*b - 24*c + 67)
  · exact ⟨(48*a + 264*b + 120*c - 13),(156*a - 16*b - 24*c + 67),(-6*a + 36*b - 38*c - 7),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  omega

private theorem class_23_11 (a b c : ℤ) (hc : 0 ≤ c) : GoodAt 23 (12*a + 5) (8*b + 3) (2*c) := by
  by_cases h0 : 0 < (-132*a + 192*b + 144*c + 17) ∧ 0 < (96*a - 56*b + 96*c + 19)
  · exact ⟨(-132*a + 192*b + 144*c + 17),(96*a - 56*b + 96*c + 19),(-36*a - 48*b + 10*c - 33),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (48*a + 72*b + 216*c + 47) ∧ 0 < (-36*a + 176*b - 24*c + 51)
  · exact ⟨(48*a + 72*b + 216*c + 47),(-36*a + 176*b - 24*c + 51),(-54*a - 12*b + 10*c - 27),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (-132*a - 192*b - 144*c - 127) ∧ 0 < (-96*a - 56*b + 96*c - 61)
  · exact ⟨(-132*a - 192*b - 144*c - 127),(-96*a - 56*b + 96*c - 61),(-36*a + 48*b - 10*c + 3),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (12*a - 288*b + 96*c - 103) ∧ 0 < (144*a + 40*b + 48*c + 75)
  · exact ⟨(12*a - 288*b + 96*c - 103),(144*a + 40*b + 48*c + 75),(-24*a + 24*b + 38*c - 1),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (48*a + 264*b + 120*c + 119) ∧ 0 < (156*a - 16*b - 24*c + 59)
  · exact ⟨(48*a + 264*b + 120*c + 119),(156*a - 16*b - 24*c + 59),(-6*a + 36*b - 38*c + 11),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  omega

private theorem evenLift_23 : EvenLift 23 := by
  intro a b c hc
  rcases (show a%2=0 ∨ a%2=1 by omega) with ha|ha <;> rcases (show b%2=0 ∨ b%2=1 by omega) with hb|hb
  · rw [show 6*a-1=(12*(a/2) - 1) by omega,show 4*b-1=(8*(b/2) - 1) by omega]
    exact class_23_00 _ _ _ hc
  · rw [show 6*a-1=(12*(a/2) - 1) by omega,show 4*b-1=(8*(b/2) + 3) by omega]
    exact class_23_01 _ _ _ hc
  · rw [show 6*a-1=(12*(a/2) + 5) by omega,show 4*b-1=(8*(b/2) - 1) by omega]
    exact class_23_10 _ _ _ hc
  · rw [show 6*a-1=(12*(a/2) + 5) by omega,show 4*b-1=(8*(b/2) + 3) by omega]
    exact class_23_11 _ _ _ hc

private theorem class_41_00 (a b c : ℤ) (hc : 0 ≤ c) : GoodAt 41 (12*a - 1) (8*b - 1) (2*c) := by
  by_cases h0 : 0 < (300*a - 192*b + 288*c - 1) ∧ 0 < (-96*a + 232*b + 144*c - 21)
  · exact ⟨(300*a - 192*b + 288*c - 1),(-96*a + 232*b + 144*c - 21),(-72*a - 72*b + 26*c + 15),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (-384*a - 312*b + 120*c + 71) ∧ 0 < (132*a - 272*b - 72*c + 23)
  · exact ⟨(-384*a - 312*b + 120*c + 71),(132*a - 272*b - 72*c + 23),(-42*a + 12*b - 74*c + 2),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (84*a + 384*b + 288*c - 55) ∧ 0 < (-192*a + 200*b - 96*c - 9)
  · exact ⟨(84*a + 384*b + 288*c - 55),(-192*a + 200*b - 96*c - 9),(-72*a - 48*b + 46*c + 12),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (480*a - 72*b - 72*c - 31) ∧ 0 < (36*a - 112*b + 216*c + 11)
  · exact ⟨(480*a - 72*b - 72*c - 31),(36*a - 112*b + 216*c + 11),(-18*a - 108*b - 26*c + 15),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (-276*a - 384*b + 192*c + 71) ∧ 0 < (-192*a + 232*b + 48*c - 13)
  · exact ⟨(-276*a - 384*b + 192*c + 71),(-192*a + 232*b + 48*c - 13),(-48*a - 24*b - 70*c + 7),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h5 : 0 < (300*a + 192*b + 288*c - 49) ∧ 0 < (96*a + 232*b - 144*c - 37)
  · exact ⟨(300*a + 192*b + 288*c - 49),(96*a + 232*b - 144*c - 37),(-72*a + 72*b + 26*c - 3),h5.1,h5.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  omega

private theorem class_41_01 (a b c : ℤ) (hc : 0 ≤ c) : GoodAt 41 (12*a - 1) (8*b + 3) (2*c) := by
  by_cases h0 : 0 < (300*a - 192*b + 288*c - 97) ∧ 0 < (-96*a + 232*b + 144*c + 95)
  · exact ⟨(300*a - 192*b + 288*c - 97),(-96*a + 232*b + 144*c + 95),(-72*a - 72*b + 26*c - 21),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (-384*a - 312*b + 120*c - 85) ∧ 0 < (132*a - 272*b - 72*c - 113)
  · exact ⟨(-384*a - 312*b + 120*c - 85),(132*a - 272*b - 72*c - 113),(-42*a + 12*b - 74*c + 8),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (84*a + 384*b + 288*c + 137) ∧ 0 < (-192*a + 200*b - 96*c + 91)
  · exact ⟨(84*a + 384*b + 288*c + 137),(-192*a + 200*b - 96*c + 91),(-72*a - 48*b + 46*c - 12),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (480*a - 72*b - 72*c - 67) ∧ 0 < (36*a - 112*b + 216*c - 45)
  · exact ⟨(480*a - 72*b - 72*c - 67),(36*a - 112*b + 216*c - 45),(-18*a - 108*b - 26*c - 39),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (-276*a - 384*b + 192*c - 121) ∧ 0 < (-192*a + 232*b + 48*c + 103)
  · exact ⟨(-276*a - 384*b + 192*c - 121),(-192*a + 232*b + 48*c + 103),(-48*a - 24*b - 70*c - 5),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h5 : 0 < (300*a + 192*b + 288*c + 47) ∧ 0 < (96*a + 232*b - 144*c + 79)
  · exact ⟨(300*a + 192*b + 288*c + 47),(96*a + 232*b - 144*c + 79),(-72*a + 72*b + 26*c + 33),h5.1,h5.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  omega

private theorem class_41_10 (a b c : ℤ) (hc : 0 ≤ c) : GoodAt 41 (12*a + 5) (8*b - 1) (2*c) := by
  by_cases h0 : 0 < (300*a - 192*b + 288*c + 149) ∧ 0 < (-96*a + 232*b + 144*c - 69)
  · exact ⟨(300*a - 192*b + 288*c + 149),(-96*a + 232*b + 144*c - 69),(-72*a - 72*b + 26*c - 21),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (192*a - 120*b + 360*c + 95) ∧ 0 < (60*a - 304*b - 72*c + 63)
  · exact ⟨(192*a - 120*b + 360*c + 95),(60*a - 304*b - 72*c + 63),(-90*a - 36*b + 26*c - 33),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (84*a + 384*b + 288*c - 13) ∧ 0 < (-192*a + 200*b - 96*c - 105)
  · exact ⟨(84*a + 384*b + 288*c - 13),(-192*a + 200*b - 96*c - 105),(-72*a - 48*b + 46*c - 24),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (-420*a + 288*b + 48*c - 211) ∧ 0 < (-144*a - 248*b - 96*c - 29)
  · exact ⟨(-420*a + 288*b + 48*c - 211),(-144*a - 248*b - 96*c - 29),(-12*a - 48*b + 74*c + 1),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (300*a + 192*b + 288*c + 101) ∧ 0 < (96*a + 232*b - 144*c + 11)
  · exact ⟨(300*a + 192*b + 288*c + 101),(96*a + 232*b - 144*c + 11),(-72*a + 72*b + 26*c - 39),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h5 : 0 < (-420*a - 288*b + 48*c - 139) ∧ 0 < (144*a - 248*b + 96*c + 91)
  · exact ⟨(-420*a - 288*b + 48*c - 139),(144*a - 248*b + 96*c + 91),(-12*a + 48*b + 74*c - 11),h5.1,h5.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  omega

private theorem class_41_11 (a b c : ℤ) (hc : 0 ≤ c) : GoodAt 41 (12*a + 5) (8*b + 3) (2*c) := by
  by_cases h0 : 0 < (300*a - 192*b + 288*c + 53) ∧ 0 < (-96*a + 232*b + 144*c + 47)
  · exact ⟨(300*a - 192*b + 288*c + 53),(-96*a + 232*b + 144*c + 47),(-72*a - 72*b + 26*c - 57),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (192*a - 120*b + 360*c + 35) ∧ 0 < (60*a - 304*b - 72*c - 89)
  · exact ⟨(192*a - 120*b + 360*c + 35),(60*a - 304*b - 72*c - 89),(-90*a - 36*b + 26*c - 51),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (84*a + 384*b + 288*c + 179) ∧ 0 < (-192*a + 200*b - 96*c - 5)
  · exact ⟨(84*a + 384*b + 288*c + 179),(-192*a + 200*b - 96*c - 5),(-72*a - 48*b + 46*c - 48),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (-420*a + 288*b + 48*c - 67) ∧ 0 < (-144*a - 248*b - 96*c - 153)
  · exact ⟨(-420*a + 288*b + 48*c - 67),(-144*a - 248*b - 96*c - 153),(-12*a - 48*b + 74*c - 23),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (300*a + 192*b + 288*c + 197) ∧ 0 < (96*a + 232*b - 144*c + 127)
  · exact ⟨(300*a + 192*b + 288*c + 197),(96*a + 232*b - 144*c + 127),(-72*a + 72*b + 26*c - 3),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h5 : 0 < (-420*a - 288*b + 48*c - 283) ∧ 0 < (144*a - 248*b + 96*c - 33)
  · exact ⟨(-420*a - 288*b + 48*c - 283),(144*a - 248*b + 96*c - 33),(-12*a + 48*b + 74*c + 13),h5.1,h5.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  omega

private theorem evenLift_41 : EvenLift 41 := by
  intro a b c hc
  rcases (show a%2=0 ∨ a%2=1 by omega) with ha|ha <;> rcases (show b%2=0 ∨ b%2=1 by omega) with hb|hb
  · rw [show 6*a-1=(12*(a/2) - 1) by omega,show 4*b-1=(8*(b/2) - 1) by omega]
    exact class_41_00 _ _ _ hc
  · rw [show 6*a-1=(12*(a/2) - 1) by omega,show 4*b-1=(8*(b/2) + 3) by omega]
    exact class_41_01 _ _ _ hc
  · rw [show 6*a-1=(12*(a/2) + 5) by omega,show 4*b-1=(8*(b/2) - 1) by omega]
    exact class_41_10 _ _ _ hc
  · rw [show 6*a-1=(12*(a/2) + 5) by omega,show 4*b-1=(8*(b/2) + 3) by omega]
    exact class_41_11 _ _ _ hc

private theorem class_79_00 (a b c : ℤ) (hc : 0 ≤ c) : GoodAt 79 (12*a - 1) (8*b - 1) (2*c) := by
  by_cases h0 : 0 < (624*a - 696*b - 312*c + 35) ∧ 0 < (132*a - 208*b + 408*c + 15)
  · exact ⟨(624*a - 696*b - 312*c + 35),(132*a - 208*b + 408*c + 15),(-138*a - 156*b - 10*c + 31),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (-240*a + 840*b - 456*c - 85) ∧ 0 < (-60*a + 368*b + 360*c - 41)
  · exact ⟨(-240*a + 840*b - 456*c - 85),(-60*a + 368*b + 360*c - 41),(-186*a - 60*b + 10*c + 23),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (-348*a + 720*c + 29) ∧ 0 < (-632*b + 79)
  · exact ⟨(-348*a + 720*c + 29),(-632*b + 79),(-180*a - 58*c + 15),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (84*a + 96*b + 768*c - 19) ∧ 0 < (-528*a - 152*b + 48*c + 63)
  · exact ⟨(84*a + 96*b + 768*c - 19),(-528*a - 152*b + 48*c + 63),(-48*a + 216*b - 10*c - 23),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (-240*a + 888*b + 408*c - 91) ∧ 0 < (516*a + 208*b - 24*c - 69)
  · exact ⟨(-240*a + 888*b + 408*c - 91),(516*a + 208*b - 24*c - 69),(-42*a + 108*b - 134*c - 10),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  omega

private theorem class_79_01 (a b c : ℤ) (hc : 0 ≤ c) : GoodAt 79 (12*a - 1) (8*b + 3) (2*c) := by
  by_cases h0 : 0 < (624*a - 696*b - 312*c - 313) ∧ 0 < (132*a - 208*b + 408*c - 89)
  · exact ⟨(624*a - 696*b - 312*c - 313),(132*a - 208*b + 408*c - 89),(-138*a - 156*b - 10*c - 47),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (-240*a + 840*b - 456*c + 335) ∧ 0 < (-60*a + 368*b + 360*c + 143)
  · exact ⟨(-240*a + 840*b - 456*c + 335),(-60*a + 368*b + 360*c + 143),(-186*a - 60*b + 10*c - 7),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (-348*a + 720*c + 29) ∧ 0 < (-632*b - 237)
  · exact ⟨(-348*a + 720*c + 29),(-632*b - 237),(-180*a - 58*c + 15),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (84*a + 96*b + 768*c + 29) ∧ 0 < (-528*a - 152*b + 48*c - 13)
  · exact ⟨(84*a + 96*b + 768*c + 29),(-528*a - 152*b + 48*c - 13),(-48*a + 216*b - 10*c + 85),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h4 : 0 < (-240*a + 888*b + 408*c + 353) ∧ 0 < (516*a + 208*b - 24*c + 35)
  · exact ⟨(-240*a + 888*b + 408*c + 353),(516*a + 208*b - 24*c + 35),(-42*a + 108*b - 134*c + 44),h4.1,h4.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  omega

private theorem class_79_10 (a b c : ℤ) (hc : 0 ≤ c) : GoodAt 79 (12*a + 5) (8*b - 1) (2*c) := by
  by_cases h0 : 0 < (660*a - 672*b + 288*c + 359) ∧ 0 < (-336*a - 152*b + 336*c - 121)
  · exact ⟨(660*a - 672*b + 288*c + 359),(-336*a - 152*b + 336*c - 121),(-72*a - 168*b - 86*c - 9),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (-240*a + 120*b + 744*c - 115) ∧ 0 < (-420*a + 368*b - 120*c - 221)
  · exact ⟨(-240*a + 120*b + 744*c - 115),(-420*a + 368*b - 120*c - 221),(-114*a - 180*b - 10*c - 25),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (624*a + 264*b + 552*c + 227) ∧ 0 < (348*a + 208*b - 312*c + 119)
  · exact ⟨(624*a + 264*b + 552*c + 227),(348*a + 208*b - 312*c + 119),(-78*a + 204*b + 10*c - 58),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (876*a - 96*b - 288*c + 377) ∧ 0 < (48*a - 568*b + 192*c + 91)
  · exact ⟨(876*a - 96*b - 288*c + 377),(48*a - 568*b + 192*c + 91),(-72*a - 96*b - 130*c - 18),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  omega

private theorem class_79_11 (a b c : ℤ) (hc : 0 ≤ c) : GoodAt 79 (12*a + 5) (8*b + 3) (2*c) := by
  by_cases h0 : 0 < (660*a - 672*b + 288*c + 23) ∧ 0 < (-336*a - 152*b + 336*c - 197)
  · exact ⟨(660*a - 672*b + 288*c + 23),(-336*a - 152*b + 336*c - 197),(-72*a - 168*b - 86*c - 93),h0.1,h0.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h1 : 0 < (-240*a + 120*b + 744*c - 55) ∧ 0 < (-420*a + 368*b - 120*c - 37)
  · exact ⟨(-240*a + 120*b + 744*c - 55),(-420*a + 368*b - 120*c - 37),(-114*a - 180*b - 10*c - 115),h1.1,h1.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h2 : 0 < (624*a + 264*b + 552*c + 359) ∧ 0 < (348*a + 208*b - 312*c + 223)
  · exact ⟨(624*a + 264*b + 552*c + 359),(348*a + 208*b - 312*c + 223),(-78*a + 204*b + 10*c + 44),h2.1,h2.2,by omega,by omega,by unfold form; push_cast; ring⟩
  by_cases h3 : 0 < (876*a - 96*b - 288*c + 329) ∧ 0 < (48*a - 568*b + 192*c - 193)
  · exact ⟨(876*a - 96*b - 288*c + 329),(48*a - 568*b + 192*c - 193),(-72*a - 96*b - 130*c - 66),h3.1,h3.2,by omega,by omega,by unfold form; push_cast; ring⟩
  exfalso
  omega

private theorem evenLift_79 : EvenLift 79 := by
  intro a b c hc
  rcases (show a%2=0 ∨ a%2=1 by omega) with ha|ha <;> rcases (show b%2=0 ∨ b%2=1 by omega) with hb|hb
  · rw [show 6*a-1=(12*(a/2) - 1) by omega,show 4*b-1=(8*(b/2) - 1) by omega]
    exact class_79_00 _ _ _ hc
  · rw [show 6*a-1=(12*(a/2) - 1) by omega,show 4*b-1=(8*(b/2) + 3) by omega]
    exact class_79_01 _ _ _ hc
  · rw [show 6*a-1=(12*(a/2) + 5) by omega,show 4*b-1=(8*(b/2) - 1) by omega]
    exact class_79_10 _ _ _ hc
  · rw [show 6*a-1=(12*(a/2) + 5) by omega,show 4*b-1=(8*(b/2) + 3) by omega]
    exact class_79_11 _ _ _ hc

private def multipliers : Finset ℕ := {19, 23, 29, 31, 35, 37, 41, 43, 47, 49, 53, 55, 59, 61, 65, 67, 71, 73, 77, 79, 83, 85, 89, 91, 97, 119, 121, 125, 143, 169, 187, 221, 289}

private theorem lift_of_mem {d : ℕ} (hd : d ∈ multipliers) : EvenLift d := by
  simp only [multipliers, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact evenLift_19
  · exact evenLift_23
  · exact evenLift_of_lift lift_29
  · exact evenLift_of_lift lift_31
  · exact evenLift_of_lift lift_35
  · exact evenLift_of_lift lift_37
  · exact evenLift_41
  · exact evenLift_of_lift lift_43
  · exact evenLift_of_lift lift_47
  · exact evenLift_of_lift lift_49
  · exact evenLift_of_lift lift_53
  · exact evenLift_of_lift lift_55
  · exact evenLift_of_lift lift_59
  · exact evenLift_of_lift lift_61
  · exact evenLift_of_lift lift_65
  · exact evenLift_of_lift lift_67
  · exact evenLift_of_lift lift_71
  · exact evenLift_of_lift lift_73
  · exact evenLift_of_lift lift_77
  · exact evenLift_79
  · exact evenLift_of_lift lift_83
  · exact evenLift_of_lift lift_85
  · exact evenLift_of_lift lift_89
  · exact evenLift_of_lift lift_91
  · exact evenLift_of_lift lift_97
  · exact evenLift_of_lift lift_119
  · exact evenLift_of_lift lift_121
  · exact evenLift_of_lift lift_125
  · exact evenLift_of_lift lift_143
  · exact evenLift_of_lift lift_169
  · exact evenLift_of_lift lift_187
  · exact evenLift_of_lift lift_221
  · exact evenLift_of_lift lift_289

/-- Positivity for indices outside the square-divisor progressions. -/
def H1 : Prop := ∀ n : ℕ, (∀ d ∈ multipliers, ¬ d^2 ∣ 6*n+1) → 0 < OeisA160324.a n

/-- Sun's signed representation theorem, with an even square coordinate. -/
def H2 : Prop := ∀ m : ℕ, ∃ x y z : ℤ,
  24*(2*x)^2+(6*y-1)^2+3*(4*z-1)^2=24*(m:ℤ)+4

theorem main : H1 → H2 → type_of% @OeisA160324.conjecture1 := by
  intro h1 h2 n
  by_cases h : ∀ d ∈ multipliers, ¬ d^2 ∣ 6*n+1
  · exact h1 n h
  push Not at h
  obtain ⟨d,hd,k,hk⟩ := h
  have residues : ∀ i ∈ multipliers, i^2%6=1 := by decide
  have hm : k%6=1 := by
    have hdk : (d^2*k)%6=1 := by rw [← hk]; omega
    rw [Nat.mul_mod,residues d hd,one_mul,Nat.mod_mod] at hdk
    exact hdk
  have he : 6*n+1=d^2*(6*(k/6)+1) := by
    rw [show 6*(k/6)+1=k by omega]
    exact hk
  exact positive_of_evenLift (lift_of_mem hd) he (h2 _)

end OMA.R_OeisA160324_conjecture1_R3
