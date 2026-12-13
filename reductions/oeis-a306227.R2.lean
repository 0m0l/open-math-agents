import OMAStatements.S_oeis_a306227

-- Reduction oeis-a306227.R2 of A306227: Number of ways to write n as w + x^4 + y*(y+1)/2 + z*(z+1)/2, where w is 0 or 1, and x, y, z are nonnegative integers with x >= w 
-- Credit: @chenran818
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a306227_R2

open Finset Nat

/-- The unrestricted sums of a fourth power and two triangulars have no consecutive
    missing values outside the 88 explicitly handled gaps of A115160. Written purely
    as Fermat sum-of-two-squares valuation conditions. -/
def H1 : Prop := by
  let good := fun N : ℕ => ∀ q ∈ N.primeFactors, q%4=3 → Even (padicValNat q N)
  let weak := fun n : ℕ => ∃ x : ℕ, x^4≤n ∧ good (4*(n-x^4)+1)
  let known := ({33,63,75,125,365,489,492,684,693,723,954,1043,1185,1505,1623,1629,1736,1775,1899,1904,1925,2015,2051,2679,2883,3534,3774,3936,4332,4461,4739,4923,5445,5721,5847,6285,6348,6474,6783,7034,7478,8604,9576,9686,9863,10005,10590,14910,16739,16926,17139,19446,25116,26126,28436,30786,33873,35783,36476,36603,37584,41061,41643,42846,45471,48123,59588,64175,81144,86226,101649,104817,118503,127745,145224,146988,148689,187893,252030,252168,278760,319449,416264,575213,733059,781944,1081884,1945428} : Finset ℕ)
  exact ∀ n : ℕ, 0<n → n-1∉known → weak (n-1) ∨ weak n

/-- For unlisted predecessor gaps only, exclude the possibility that all weak
    representations of n are axial. A prime 1 modulo 4 gives a non-axial norm. -/
def H2 : Prop := by
  let good := fun N : ℕ => ∀ q ∈ N.primeFactors, q%4=3 → Even (padicValNat q N)
  let weak := fun n : ℕ => ∃ x : ℕ, x^4≤n ∧ good (4*(n-x^4)+1)
  let strong := fun n : ℕ => ∃ x : ℕ, x^4≤n ∧ good (4*(n-x^4)+1) ∧
    ∃ p ∈ (4*(n-x^4)+1).primeFactors, p%4=1
  let known := ({33,63,75,125,365,489,492,684,693,723,954,1043,1185,1505,1623,1629,1736,1775,1899,1904,1925,2015,2051,2679,2883,3534,3774,3936,4332,4461,4739,4923,5445,5721,5847,6285,6348,6474,6783,7034,7478,8604,9576,9686,9863,10005,10590,14910,16739,16926,17139,19446,25116,26126,28436,30786,33873,35783,36476,36603,37584,41061,41643,42846,45471,48123,59588,64175,81144,86226,101649,104817,118503,127745,145224,146988,148689,187893,252030,252168,278760,319449,416264,575213,733059,781944,1081884,1945428} : Finset ℕ)
  exact ∀ n : ℕ, 0<n → n-1∉known → ¬weak (n-1) → weak n → strong n

open OMA.S_oeis_a306227
set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306227.main := by
  intro h1 h2
  let tri (y : ℕ) : ℕ := y*(y+1)/2
  let weakRep (n : ℕ) : Prop := ∃ x y z : ℕ, n=x^4+tri y+tri z
  let strictRep (n : ℕ) : Prop := ∃ x y z : ℕ, y<z ∧ n=x^4+tri y+tri z
  let goodSquares (N : ℕ) : Prop :=
    ∀ q ∈ N.primeFactors, q%4=3 → Even (padicValNat q N)
  let nonAxial (N : ℕ) : Prop := goodSquares N ∧ ∃ p∈N.primeFactors, p%4=1
  let weakCriterion (n : ℕ) : Prop :=
    ∃ x : ℕ, x^4≤n ∧ goodSquares (4*(n-x^4)+1)
  let strongCriterion (n : ℕ) : Prop :=
    ∃ x : ℕ, x^4≤n ∧ nonAxial (4*(n-x^4)+1)

  have twice_tri (y : ℕ) : 2*tri y=y*(y+1) := by
    have h : 2 ∣ y*(y+1) := by
      rcases Nat.even_or_odd y with h|h
      · exact dvd_mul_of_dvd_left h.two_dvd _
      · exact dvd_mul_of_dvd_right (by obtain ⟨t,ht⟩:=h; omega) _
    unfold tri
    exact Nat.mul_div_cancel' h
  have tri_norm (y z : ℕ) (hyz : y≤z) :
      4*(tri y+tri z)+1=(y+z+1)^2+(z-y)^2 := by
    have h1 := twice_tri y
    have h2 := twice_tri z
    zify at h1 h2 ⊢
    rw [Nat.cast_sub hyz]
    nlinarith
  have norm_triangle {m u v : ℕ} (h : 4*m+1=u^2+v^2) (huv : v≤u) :
      ∃ y z : ℕ, y≤z ∧ (0<v → y<z) ∧ m=tri y+tri z := by
    have hpar : (u+v)%2=1 := by
      have hh := congrArg (·%2) h
      rw [Nat.add_mod, Nat.mul_mod] at hh
      simp at hh
      have H : (u^2+v^2)%2=1 := hh.symm
      rw [Nat.add_mod (u^2) (v^2) 2, Nat.pow_mod u 2 2, Nat.pow_mod v 2 2] at H
      rw [Nat.add_mod u v 2]
      have hu : u%2<2 := Nat.mod_lt _ (by decide)
      have hv : v%2<2 := Nat.mod_lt _ (by decide)
      interval_cases (u%2) <;> interval_cases (v%2) <;> norm_num at *
    have hlt : v<u := by
      by_contra! h'
      have hEq : u=v := le_antisymm h' huv
      rw [hEq] at hpar
      omega
    let y := (u-v-1)/2
    let z := (u+v-1)/2
    have hyz : y≤z := by dsimp [y,z]; omega
    have hs1 : y+z+1=u := by dsimp [y,z]; omega
    have hs2 : z-y=v := by dsimp [y,z]; omega
    refine ⟨y,z,hyz,fun hv => by omega,?_⟩
    have hh := tri_norm y z hyz
    rw [hs1,hs2,←h] at hh
    omega
  have weak_iff (n : ℕ) : weakRep n ↔ weakCriterion n := by
    constructor
    · rintro ⟨x,y,z,rfl⟩
      refine ⟨x,by omega,?_⟩
      have he : x^4+tri y+tri z-x^4=tri y+tri z := by omega
      rw [he]
      apply Nat.eq_sq_add_sq_iff.mp
      rcases le_total y z with h|h
      · exact ⟨_,_,tri_norm y z h⟩
      · exact ⟨_,_,by simpa [add_comm] using tri_norm z y h⟩
    · rintro ⟨x,hx,hs⟩
      obtain ⟨u,v,huv⟩ := Nat.eq_sq_add_sq_iff.mpr hs
      rcases le_total v u with h|h
      · obtain ⟨y,z,_,_,he⟩ := norm_triangle huv h
        exact ⟨x,y,z,by omega⟩
      · obtain ⟨y,z,_,_,he⟩ := norm_triangle (by rw [huv,add_comm]) h
        exact ⟨x,y,z,by omega⟩

  have prime_square_nonaxial {p s : ℕ} (hp : p.Prime) (hp4 : p%4=1) (hs : 0<s) (hd : p∣s) :
      ∃ u v : ℕ, 0<u ∧ 0<v ∧ s^2=u^2+v^2 := by
    letI : Fact p.Prime := ⟨hp⟩
    obtain ⟨a,b,hab⟩ := Nat.Prime.sq_add_sq (p:=p) (by omega)
    have hnotSq (t : ℕ) : t^2≠p := by
      intro ht
      have hd : t∣p := ⟨t,by simpa [pow_two] using ht.symm⟩
      have htn : t≠1 := by intro h; simp [h] at ht; exact hp.ne_one ht.symm
      have he := (hp.dvd_iff_eq htn).mp hd
      nlinarith [hp.two_le]
    have ha : 0<a := by
      by_contra! h
      have hzero : a=0 := by omega
      exact hnotSq b (by simpa [hzero] using hab)
    have hb : 0<b := by
      by_contra! h
      have hzero : b=0 := by omega
      exact hnotSq a (by simpa [hzero] using hab)
    have habne : a≠b := by
      intro h
      rw [h] at hab
      have hh : Even p := ⟨b^2,hab.symm⟩
      have : 2∣p := hh.two_dvd
      omega
    obtain ⟨k,hk⟩ := hd
    have hkpos : 0<k := by
      by_contra! hh
      have he : k=0 := by omega
      rw [he,mul_zero] at hk
      omega
    let c := max a b
    let d := min a b
    have hcd : d<c := by dsimp [c,d]; omega
    have hdpos : 0<d := by dsimp [d]; omega
    have hcpos : 0<c := hdpos.trans hcd
    have hsum : c^2+d^2=p := by dsimp [c,d]; rcases le_total a b with h|h <;> simp [min_eq_left,min_eq_right,max_eq_left,max_eq_right,h,add_comm,hab]
    have hsd : d^2<c^2 := Nat.pow_lt_pow_left hcd (by decide)
    refine ⟨k*(c^2-d^2),k*(2*c*d),Nat.mul_pos hkpos (by omega),by positivity,?_⟩
    rw [hk,←hsum]
    zify [hsd.le] 
    ring
  have nonAxial_iff (N : ℕ) (hN : N%4=1) :
      nonAxial N ↔ ∃ u v : ℕ, 0<u ∧ 0<v ∧ N=u^2+v^2 := by
    constructor
    · rintro ⟨hg,p,hp,hp4⟩
      obtain ⟨u,v,he⟩ := Nat.eq_sq_add_sq_iff.mpr hg
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      by_cases hu : u=0
      · have hN' : N=v^2 := by simpa [hu] using he
        rw [hN'] at hpd
        rw [hN']
        have hvpos : 0 < v := by
          by_contra! h
          have hv : v=0 := by omega
          simp [hv] at hN'
          omega
        exact prime_square_nonaxial hp' hp4 hvpos (hp'.dvd_of_dvd_pow hpd)
      · by_cases hv : v=0
        · have hN' : N=u^2 := by simpa [hv] using he
          rw [hN'] at hpd
          rw [hN']
          exact prime_square_nonaxial hp' hp4 (by omega) (hp'.dvd_of_dvd_pow hpd)
        · exact ⟨u,v,by omega,by omega,he⟩
    · rintro ⟨u,v,hu,hv,he⟩
      refine ⟨Nat.eq_sq_add_sq_iff.mp ⟨u,v,he⟩,?_⟩
      obtain ⟨g,a,b,hg,hcop,ha,hb⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left v hu)
      have ha' : 0<a := by
        by_contra! h
        have : a=0 := by omega
        simp [this] at ha
        omega
      have hb' : 0<b := by
        by_contra! h
        have : b=0 := by omega
        simp [this] at hb
        omega
      let m := a^2+b^2
      have hm : 2 ≤ m := by dsimp [m]; nlinarith
      obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show m≠1 by omega)
      have hpm : p∈m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpd,by omega⟩
      have hsq : IsSquare (-1 : ZMod m) := ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime rfl hcop
      have hp3 : p%4≠3 := Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one hpm hsq
      have hN' : N=g^2*m := by rw [he,ha,hb]; dsimp [m]; ring
      have hpdN : p∣N := by rw [hN']; exact hpd.trans (dvd_mul_left m (g^2))
      have hp2 : p≠2 := by
        intro h
        rw [h] at hpdN
        omega
      have hodd := hp.eq_two_or_odd'.resolve_left hp2
      refine ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hpdN,by omega⟩,?_⟩
      obtain ⟨k,hk⟩ := hodd
      omega

  have strict_iff (n : ℕ) : strictRep n ↔ strongCriterion n := by
    constructor
    · rintro ⟨x,y,z,hyz,rfl⟩
      refine ⟨x,by omega,?_⟩
      have he : x^4+tri y+tri z-x^4=tri y+tri z := by omega
      rw [he]
      apply (nonAxial_iff _ (by omega)).mpr
      exact ⟨y+z+1,z-y,by omega,by omega,tri_norm y z hyz.le⟩
    · rintro ⟨x,hx,h⟩
      obtain ⟨u,v,hu,hv,he⟩ := (nonAxial_iff _ (by omega)).mp h
      rcases le_total v u with huv|hvu
      · obtain ⟨y,z,_,hstrict,hh⟩ := norm_triangle he huv
        exact ⟨x,y,z,hstrict hv,by omega⟩
      · obtain ⟨y,z,_,hstrict,hh⟩ := norm_triangle (by rw [he,add_comm]) hvu
        exact ⟨x,y,z,hstrict hu,by omega⟩

  have next_of_weak (n : ℕ) (h : weakRep n) :
      ∃ w x y z : ℕ, w≤1 ∧ w≤x ∧ y<z ∧
        n+1=w+x^4+tri y+tri z := by
    obtain ⟨x,y,z,rfl⟩ := h
    rcases lt_trichotomy y z with hyz|rfl|hzy
    · by_cases hx : x=0
      · subst x
        exact ⟨0,1,y,z,by omega,by omega,hyz,by simp; omega⟩
      · exact ⟨1,x,y,z,by omega,by omega,hyz,by omega⟩
    · by_cases hy : y=0
      · subst y
        exact ⟨0,x,0,1,by omega,by omega,by omega,by simp [tri]⟩
      · have h1 := twice_tri y
        have h2 := twice_tri (y-1)
        have h3 := twice_tri (y+1)
        have he : tri (y-1)+tri (y+1)=2*tri y+1 := by
          have hh : y-1+1=y := by omega
          nlinarith
        exact ⟨0,x,y-1,y+1,by omega,by omega,by omega,by omega⟩
    · by_cases hx : x=0
      · subst x
        exact ⟨0,1,z,y,by omega,by omega,hzy,by simp; omega⟩
      · exact ⟨1,x,z,y,by omega,by omega,hzy,by omega⟩

  have strict_of_weak_predecessor_or_strict (n : ℕ) (hn : 0<n)
      (h : weakCriterion (n-1) ∨ strongCriterion n) :
      ∃ w x y z : ℕ, w≤1 ∧ w≤x ∧ y<z ∧ n=w+x^4+tri y+tri z := by
    rcases h with hw|hs
    · have hh := next_of_weak (n-1) ((weak_iff _).mpr hw)
      rwa [Nat.sub_add_cancel hn] at hh
    · obtain ⟨x,y,z,hyz,he⟩ := (strict_iff _).mpr hs
      exact ⟨0,x,y,z,by omega,by omega,hyz,by omega⟩
  have exact_criterion (n : ℕ) (hn : 0<n) :
      (∃ w x y z : ℕ, w≤1 ∧ w≤x ∧ y<z ∧ n=w+x^4+tri y+tri z) ↔
        weakCriterion (n-1) ∨ strongCriterion n := by
    refine ⟨?_,strict_of_weak_predecessor_or_strict n hn⟩
    rintro ⟨w,x,y,z,hw,hwx,hyz,he⟩
    interval_cases w
    · exact Or.inr ((strict_iff _).mp ⟨x,y,z,hyz,by omega⟩)
    · exact Or.inl ((weak_iff _).mp ⟨x,y,z,by omega⟩)

  let knownGaps : Finset ℕ := {33,63,75,125,365,489,492,684,693,723,954,1043,1185,1505,1623,1629,1736,1775,1899,1904,1925,2015,2051,2679,2883,3534,3774,3936,4332,4461,4739,4923,5445,5721,5847,6285,6348,6474,6783,7034,7478,8604,9576,9686,9863,10005,10590,14910,16739,16926,17139,19446,25116,26126,28436,30786,33873,35783,36476,36603,37584,41061,41643,42846,45471,48123,59588,64175,81144,86226,101649,104817,118503,127745,145224,146988,148689,187893,252030,252168,278760,319449,416264,575213,733059,781944,1081884,1945428}
  have known_successor (t : ℕ) (ht : t∈knownGaps) : strictRep (t+1) := by
    simp only [knownGaps,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0,3,7,by decide,by decide⟩
    · exact ⟨0,7,8,by decide,by decide⟩
    · exact ⟨0,6,10,by decide,by decide⟩
    · exact ⟨0,6,14,by decide,by decide⟩
    · exact ⟨0,11,24,by decide,by decide⟩
    · exact ⟨0,19,24,by decide,by decide⟩
    · exact ⟨0,7,30,by decide,by decide⟩
    · exact ⟨0,10,35,by decide,by decide⟩
    · exact ⟨0,7,36,by decide,by decide⟩
    · exact ⟨0,6,37,by decide,by decide⟩
    · exact ⟨0,25,35,by decide,by decide⟩
    · exact ⟨0,27,36,by decide,by decide⟩
    · exact ⟨0,28,39,by decide,by decide⟩
    · exact ⟨0,27,47,by decide,by decide⟩
    · exact ⟨0,31,47,by decide,by decide⟩
    · exact ⟨0,34,45,by decide,by decide⟩
    · exact ⟨0,33,48,by decide,by decide⟩
    · exact ⟨0,38,45,by decide,by decide⟩
    · exact ⟨2,21,57,by decide,by decide⟩
    · exact ⟨0,35,50,by decide,by decide⟩
    · exact ⟨3,5,60,by decide,by decide⟩
    · exact ⟨0,38,50,by decide,by decide⟩
    · exact ⟨0,8,63,by decide,by decide⟩
    · exact ⟨2,8,72,by decide,by decide⟩
    · exact ⟨3,7,74,by decide,by decide⟩
    · exact ⟨3,48,67,by decide,by decide⟩
    · exact ⟨0,15,85,by decide,by decide⟩
    · exact ⟨0,6,88,by decide,by decide⟩
    · exact ⟨0,10,92,by decide,by decide⟩
    · exact ⟨0,23,91,by decide,by decide⟩
    · exact ⟨3,2,96,by decide,by decide⟩
    · exact ⟨0,18,97,by decide,by decide⟩
    · exact ⟨0,34,98,by decide,by decide⟩
    · exact ⟨3,48,94,by decide,by decide⟩
    · exact ⟨0,67,84,by decide,by decide⟩
    · exact ⟨3,20,109,by decide,by decide⟩
    · exact ⟨0,56,97,by decide,by decide⟩
    · exact ⟨3,11,112,by decide,by decide⟩
    · exact ⟨2,44,107,by decide,by decide⟩
    · exact ⟨3,48,107,by decide,by decide⟩
    · exact ⟨0,72,98,by decide,by decide⟩
    · exact ⟨0,85,99,by decide,by decide⟩
    · exact ⟨0,71,118,by decide,by decide⟩
    · exact ⟨0,53,128,by decide,by decide⟩
    · exact ⟨3,89,107,by decide,by decide⟩
    · exact ⟨0,97,102,by decide,by decide⟩
    · exact ⟨0,84,118,by decide,by decide⟩
    · exact ⟨2,84,150,by decide,by decide⟩
    · exact ⟨0,105,149,by decide,by decide⟩
    · exact ⟨0,13,183,by decide,by decide⟩
    · exact ⟨0,114,145,by decide,by decide⟩
    · exact ⟨2,128,149,by decide,by decide⟩
    · exact ⟨0,131,181,by decide,by decide⟩
    · exact ⟨0,56,221,by decide,by decide⟩
    · exact ⟨0,48,233,by decide,by decide⟩
    · exact ⟨0,68,238,by decide,by decide⟩
    · exact ⟨0,106,237,by decide,by decide⟩
    · exact ⟨0,3,267,by decide,by decide⟩
    · exact ⟨0,161,216,by decide,by decide⟩
    · exact ⟨0,152,223,by decide,by decide⟩
    · exact ⟨0,169,215,by decide,by decide⟩
    · exact ⟨0,6,286,by decide,by decide⟩
    · exact ⟨0,162,238,by decide,by decide⟩
    · exact ⟨3,140,256,by decide,by decide⟩
    · exact ⟨0,6,301,by decide,by decide⟩
    · exact ⟨0,193,242,by decide,by decide⟩
    · exact ⟨6,152,305,by decide,by decide⟩
    · exact ⟨0,185,306,by decide,by decide⟩
    · exact ⟨0,250,315,by decide,by decide⟩
    · exact ⟨0,138,391,by decide,by decide⟩
    · exact ⟨0,235,384,by decide,by decide⟩
    · exact ⟨4,273,366,by decide,by decide⟩
    · exact ⟨0,223,432,by decide,by decide⟩
    · exact ⟨0,266,429,by decide,by decide⟩
    · exact ⟨0,310,440,by decide,by decide⟩
    · exact ⟨0,333,427,by decide,by decide⟩
    · exact ⟨0,314,445,by decide,by decide⟩
    · exact ⟨2,24,612,by decide,by decide⟩
    · exact ⟨0,478,524,by decide,by decide⟩
    · exact ⟨0,397,588,by decide,by decide⟩
    · exact ⟨0,258,700,by decide,by decide⟩
    · exact ⟨2,422,678,by decide,by decide⟩
    · exact ⟨0,629,660,by decide,by decide⟩
    · exact ⟨0,732,783,by decide,by decide⟩
    · exact ⟨2,767,936,by decide,by decide⟩
    · exact ⟨0,835,930,by decide,by decide⟩
    · exact ⟨3,587,1348,by decide,by decide⟩
    · exact ⟨5,1307,1476,by decide,by decide⟩
  intro n hn
  apply (exact_criterion n hn).mpr
  by_cases h : n-1∈knownGaps
  · right
    apply (strict_iff _).mp
    have hh := known_successor (n-1) h
    rwa [Nat.sub_add_cancel hn] at hh
  · rcases h1 n hn h with hprev|hnow
    · exact Or.inl hprev
    · by_cases hp : weakCriterion (n-1)
      · exact Or.inl hp
      · exact Or.inr (h2 n hn h hp hnow)

end OMA.R_oeis_a306227_R2
