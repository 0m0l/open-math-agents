import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R3
import Mathlib

namespace BealLayers.LocalGlobal

/-- At the first prime, vanishing of the second summand forces the first
exponent to be divisible by the output prime degree. At the auxiliary
modulus, this makes the sum equal to the nonresidue 2. -/
theorem auxiliary_nonresidue_excludes_power {s t r A B m n C : ℕ}
    (sp : s.Prime) (rp : r.Prime) (np : 0 < n)
    (vanish : (B : ZMod s) = 0)
    (nonresidue : ¬ ∃ x : ZMod s, x^r = (A : ZMod s))
    (unitA : (A : ZMod t)^r = 1) (unitB : (B : ZMod t) = 1)
    (two : ¬ ∃ x : ZMod t, x^r = 2) : A^m + B^n ≠ C^r := by
  intro eq
  let : Fact s.Prime := ⟨sp⟩
  have atS : (A : ZMod s)^m = (C : ZMod s)^r := by
    simpa only [Nat.cast_add, Nat.cast_pow, vanish, zero_pow np.ne', add_zero] using
      congrArg (fun x : ℕ => (x : ZMod s)) eq
  have rm : r ∣ m := by
    by_contra no
    have cop := (rp.coprime_iff_not_dvd.mpr no).symm
    obtain ⟨x,h,_⟩ := (pow_eq_pow_iff_of_coprime cop).mp atS
    exact nonresidue ⟨x,h.symm⟩
  obtain ⟨k,hk⟩ := rm
  have atT := congrArg (fun x : ℕ => (x : ZMod t)) eq
  simp only [Nat.cast_add, Nat.cast_pow, hk, pow_mul, unitA, unitB, one_pow] at atT
  exact two ⟨C, by simpa only [one_add_one_eq_two] using atT.symm⟩

private theorem auxiliary_character_nonresidue {q r d : ℕ} [Fact q.Prime]
    {a : ZMod q} (rp : 0 < r) (ad : a^d ≠ 0)
    (index : r*d=q-1) (character : a^d ≠ 1) : ¬ ∃ x : ZMod q, x^r=a := by
  rintro ⟨x,hx⟩
  have xn : x ≠ 0 := by
    rintro rfl
    rw [zero_pow rp.ne'] at hx
    by_cases dz : d = 0
    · exact character (by simp [dz])
    · exact ad (by simp [←hx, dz])
  exact character (by rw [←hx, ←pow_mul, index, ZMod.pow_card_sub_one_eq_one xn])

/-- Two residue tests exclude every eleventh power for all choices of
the first exponent and all positive second exponents. -/
theorem residue_classes_67_23_exclude_eleventh {A B m n C : ℕ}
    (np : 0 < n) (b67 : (B : ZMod 67) = 0) (b23 : (B : ZMod 23) = 1)
    (a67unit : (A : ZMod 67)^6 ≠ 0) (a67char : (A : ZMod 67)^6 ≠ 1)
    (a23 : (A : ZMod 23)^11 = 1) : A^m + B^n ≠ C^11 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let : Fact (Nat.Prime 67) := ⟨by decide⟩
  exact auxiliary_nonresidue_excludes_power (by decide : Nat.Prime 67)
    (by decide) np b67
    (auxiliary_character_nonresidue (by decide) a67unit (by decide) a67char) a23 b23
    (auxiliary_character_nonresidue (d:=2) (by decide) (by decide) (by decide) (by decide))

/-- Every pair of bases in these arithmetic progressions is excluded;
no primality or coprimality hypotheses on the bases are needed. -/
theorem progressions_39_6901_exclude_eleventh {A B m n C : ℕ}
    (a : A ≡ 39 [MOD 1541]) (b : B ≡ 6901 [MOD 1541]) (np : 0 < n) :
    A^m + B^n ≠ C^11 := by
  have a67 : (A : ZMod 67) = 39 :=
    (ZMod.natCast_eq_natCast_iff ..).mpr (a.of_dvd (by decide : 67 ∣ 1541))
  have a23 : (A : ZMod 23) = 39 :=
    (ZMod.natCast_eq_natCast_iff ..).mpr (a.of_dvd (by decide : 23 ∣ 1541))
  have b67 : (B : ZMod 67) = 6901 :=
    (ZMod.natCast_eq_natCast_iff ..).mpr (b.of_dvd (by decide : 67 ∣ 1541))
  have b23 : (B : ZMod 23) = 6901 :=
    (ZMod.natCast_eq_natCast_iff ..).mpr (b.of_dvd (by decide : 23 ∣ 1541))
  exact residue_classes_67_23_exclude_eleventh np (by rw [b67]; decide) (by rw [b23]; decide)
    (by rw [a67]; decide) (by rw [a67]; decide) (by rw [a23]; decide)

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

/-- A finite multiplicative character, applied to an r-th power, gives one
linear divisibility condition on the exponents of its two factors. -/
theorem support_character_row {Q r h x y m n : ℕ} [Fact Q.Prime] (rr : r.Prime)
    (idx : r*h=Q-1) {A B C g : ZMod Q} (gr : g^r=1) (g1 : g≠1)
    (ha : A^h=g^x) (hb : B^h=g^y) (eq : A^m*B^n=C^r) :
    r∣x*m+y*n := by
  let : Fact r.Prime := ⟨rr⟩
  have go := orderOf_eq_prime gr g1
  have g0 : g≠0 := by intro zero; rw [zero,orderOf_zero] at go; exact rr.ne_zero go.symm
  have power : g^(x*m+y*n)=C^(r*h) := by
    calc g^(x*m+y*n)=(A^h)^m*(B^h)^n := by rw [pow_add,pow_mul,pow_mul,ha,hb]
         _ = (A^m*B^n)^h := by rw [mul_pow,pow_right_comm A m h,pow_right_comm B n h]
         _ = C^(r*h) := by rw [eq,pow_mul]
  have qpos : 0<Q-1 := by have := (Fact.out : Q.Prime).two_le; omega
  have cn : C≠0 := by
    intro zero
    rw [idx,zero,zero_pow qpos.ne'] at power
    exact pow_ne_zero _ g0 power
  rw [idx,ZMod.pow_card_sub_one_eq_one cn] at power
  exact go ▸ orderOf_dvd_of_pow_eq_one power

/-- Two independent character constraints modulo a prime force both
exponents to be multiples of that prime. -/
theorem rank_two_support_exponents {r A B D E m n : ℕ} [Fact r.Prime]
    (det : (A:ZMod r)*E-(B:ZMod r)*D≠0)
    (h1 : r∣A*m+B*n) (h2 : r∣D*m+E*n) : r∣m ∧ r∣n := by
  have e1 := (ZMod.natCast_eq_zero_iff _ _).mpr h1
  have e2 := (ZMod.natCast_eq_zero_iff _ _).mpr h2
  push_cast at e1 e2
  constructor
  · apply (ZMod.natCast_eq_zero_iff _ _).mp
    exact (mul_eq_zero.mp (show ((A:ZMod r)*E-(B:ZMod r)*D)*m=0 by
      linear_combination (E:ZMod r)*e1-(B:ZMod r)*e2)).resolve_left det
  · apply (ZMod.natCast_eq_zero_iff _ _).mp
    exact (mul_eq_zero.mp (show ((A:ZMod r)*E-(B:ZMod r)*D)*n=0 by
      linear_combination (A:ZMod r)*e2-(D:ZMod r)*e1)).resolve_left det

/-- Character rows from the opposite supports give invertible matrices
on both exponent pairs. -/
theorem four_support_eleven_divides {a b c d C : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (eq : 331^a*353^b+397^c*463^d=C^11) :
    11∣a ∧ 11∣b ∧ 11∣c ∧ 11∣d := by
  let : Fact (Nat.Prime 331) := ⟨by norm_num⟩
  let : Fact (Nat.Prime 353) := ⟨by norm_num⟩
  let : Fact (Nat.Prime 397) := ⟨by norm_num⟩
  let : Fact (Nat.Prime 463) := ⟨by norm_num⟩
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have power331 : (397:ZMod 331)^c*463^d=(C:ZMod 331)^11 := by
    have e := congrArg (fun z:ℕ => (z:ZMod 331)) eq
    push_cast at e
    change (0:ZMod 331)^a*353^b+397^c*463^d=_ at e
    simpa only [zero_pow ha.ne',zero_mul,zero_add] using e
  have power353 : (397:ZMod 353)^c*463^d=(C:ZMod 353)^11 := by
    have e := congrArg (fun z:ℕ => (z:ZMod 353)) eq
    push_cast at e
    change (331:ZMod 353)^a*0^b+397^c*463^d=_ at e
    simpa only [zero_pow hb.ne',mul_zero,zero_add] using e
  have power397 : (331:ZMod 397)^a*353^b=(C:ZMod 397)^11 := by
    have e := congrArg (fun z:ℕ => (z:ZMod 397)) eq
    push_cast at e
    change (331:ZMod 397)^a*353^b+0^c*463^d=_ at e
    simpa only [zero_pow hc.ne',zero_mul,add_zero] using e
  have power463 : (331:ZMod 463)^a*353^b=(C:ZMod 463)^11 := by
    have e := congrArg (fun z:ℕ => (z:ZMod 463)) eq
    push_cast at e
    change (331:ZMod 463)^a*353^b+397^c*0^d=_ at e
    simpa only [zero_pow hd.ne',mul_zero,add_zero] using e
  have rr : Nat.Prime 11 := by decide
  have row1 := support_character_row (g:=(270:ZMod 331)) (h:=30) (x:=6) (y:=6)
    rr (by decide) (by decide) (by decide) (by decide) (by decide) power331
  have row2 := support_character_row (g:=(58:ZMod 353)) (h:=32) (x:=8) (y:=6)
    rr (by decide) (by decide) (by decide) (by decide) (by decide) power353
  have row3 := support_character_row (g:=(290:ZMod 397)) (h:=36) (x:=4) (y:=10)
    rr (by decide) (by decide) (by decide) (by decide) (by decide) power397
  have row4 := support_character_row (g:=(158:ZMod 463)) (h:=42) (x:=2) (y:=4)
    rr (by decide) (by decide) (by decide) (by decide) (by decide) power463
  obtain ⟨cc,dd⟩ := rank_two_support_exponents (by decide) row1 row2
  obtain ⟨aa,bb⟩ := rank_two_support_exponents (by decide) row3 row4
  exact ⟨aa,bb,cc,dd⟩

/-- A sum on these two disjoint composite supports is never an eleventh
power, with completely independent positive exponents on all four primes. -/
theorem four_support_eleven_impossible {a b c d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (C : ℕ) :
    331^a*353^b+397^c*463^d≠C^11 := by
  intro eq
  obtain ⟨⟨A,rfl⟩,⟨B,rfl⟩,⟨D,rfl⟩,⟨E,rfl⟩⟩ := four_support_eleven_divides ha hb hc hd eq
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  have reduced := congrArg (fun z:ℕ => (z:ZMod 23)) eq
  push_cast at reduced
  simp only [pow_mul,show (331:ZMod 23)^11=1 by decide,show (353:ZMod 23)^11=1 by decide,
    show (397:ZMod 23)^11=1 by decide,show (463:ZMod 23)^11=1 by decide,one_pow,one_mul] at reduced
  have two : (C:ZMod 23)^11=2 := by linear_combination -reduced
  have cn : (C:ZMod 23)≠0 := by
    intro h
    rw [h,zero_pow (by decide : 11≠0)] at two
    exact (by decide : (0:ZMod 23)≠2) two
  have eq22 : ((C:ZMod 23)^11)^2=1 := by
    simpa only [←pow_mul] using ZMod.pow_card_sub_one_eq_one cn
  exact (by decide : (2:ZMod 23)^2≠1) (two ▸ eq22)

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

private theorem coupled_residues {A B : ℕ}
    (a : A ≡ 899 [MOD 4577]) (b : B ≡ 598 [MOD 4577]) :
    (A : ZMod 23) = 2 ∧ (B : ZMod 23) = 0 ∧
    (A : ZMod 199) = 103 ∧ (B : ZMod 199) = 1 := by
  have ra {s : ℕ} (sd : s∣4577) : (A : ZMod s) = (899 : ℕ) :=
    (ZMod.natCast_eq_natCast_iff ..).mpr (a.of_dvd sd)
  have rb {s : ℕ} (sd : s∣4577) : (B : ZMod s) = (598 : ℕ) :=
    (ZMod.natCast_eq_natCast_iff ..).mpr (b.of_dvd sd)
  exact ⟨(ra (by decide : 23∣4577)).trans (by decide),
    (rb (by decide : 23∣4577)).trans (by decide),
    (ra (by decide : 199∣4577)).trans (by decide),
    (rb (by decide : 199∣4577)).trans (by decide)⟩

/-- The first prime permits the input exponents (11,5) and the second
permits (3,5), both with an explicit unit root. -/
theorem coupled_progressions_local_witnesses {A B : ℕ}
    (a : A ≡ 899 [MOD 4577]) (b : B ≡ 598 [MOD 4577]) :
    (A : ZMod 23)^11 + (B : ZMod 23)^5 = (2 : ZMod 23)^11 ∧
    (A : ZMod 199)^3 + (B : ZMod 199)^5 = (41 : ZMod 199)^11 := by
  obtain ⟨a23,b23,a199,b199⟩ := coupled_residues a b
  exact ⟨by rw [a23,b23]; decide, by rw [a199,b199]; decide⟩

/-- For common input exponents, even independent output roots at the
two primes are impossible. The first prime forces 11 to divide m;
the second excludes that divisibility. -/
theorem coupled_progressions_incompatible {A B m n : ℕ}
    (a : A ≡ 899 [MOD 4577]) (b : B ≡ 598 [MOD 4577]) (np : 0 < n) :
    ¬ ((∃ c : ZMod 23, (A : ZMod 23)^m + (B : ZMod 23)^n = c^11) ∧
       (∃ d : ZMod 199, (A : ZMod 199)^m + (B : ZMod 199)^n = d^11)) := by
  rintro ⟨⟨c,hc⟩,⟨d,hd⟩⟩
  obtain ⟨a23,b23,a199,b199⟩ := coupled_residues a b
  rw [a23,b23,zero_pow np.ne',add_zero] at hc
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let : Fact (Nat.Prime 199) := ⟨by norm_num⟩
  have rm : 11 ∣ m := by
    by_contra h
    have cop := ((by decide : Nat.Prime 11).coprime_iff_not_dvd.mpr h).symm
    obtain ⟨w,hw,_⟩ := (pow_eq_pow_iff_of_coprime cop).mp hc
    have wn : w ≠ 0 := by
      rintro rfl
      exact (by decide : (2 : ZMod 23) ≠ 0) (by simpa using hw)
    have four : (2 : ZMod 23)^2 = 1 := by
      rw [hw,←pow_mul]
      exact ZMod.pow_card_sub_one_eq_one wn
    exact (by decide : (2 : ZMod 23)^2 ≠ 1) four
  obtain ⟨k,hk⟩ := rm
  rw [a199,b199,hk,pow_mul,show (103 : ZMod 199)^11 = 1 by decide,one_pow,one_pow,
    one_add_one_eq_two] at hd
  have dn : d ≠ 0 := by
    rintro rfl
    exact (by decide : (2 : ZMod 199) ≠ 0) (by simpa using hd)
  have last : (2 : ZMod 199)^18 = 1 := by
    rw [hd,←pow_mul]
    exact ZMod.pow_card_sub_one_eq_one dn
  exact (by decide : (2 : ZMod 199)^18 ≠ 1) last

/-- No two bases from the prescribed progressions give an eleventh power
for any common choice of input exponents with positive second exponent. -/
theorem progressions_899_598_exclude_eleventh {A B m n C : ℕ}
    (a : A ≡ 899 [MOD 4577]) (b : B ≡ 598 [MOD 4577]) (np : 0 < n) :
    A^m + B^n ≠ C^11 := by
  intro h
  have red (s : ℕ) : (A : ZMod s)^m + (B : ZMod s)^n = (C : ZMod s)^11 := by
    simpa only [Nat.cast_add,Nat.cast_pow] using congrArg (fun x : ℕ => (x : ZMod s)) h
  exact coupled_progressions_incompatible a b np ⟨⟨C,red 23⟩,⟨C,red 199⟩⟩

end BealLayers.LocalGlobal

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H1_R3.H1 := by
  intro A B i j C r jp divides bad
  obtain ⟨t,rfl⟩ := divides
  rw [Nat.mul_comm 11 t,pow_mul]
  rcases bad with ⟨a,b⟩|(⟨a,b⟩|⟨b67,b23,an,ac,au⟩)|⟨s,t',sp,bz,an,au,bu,two⟩|⟨a,b,c,d,ap,bp,cp,dp,X,Y⟩
  · exact BealLayers.LocalGlobal.progressions_899_598_exclude_eleventh a b jp
  · exact BealLayers.LocalGlobal.progressions_39_6901_exclude_eleventh a b jp
  · exact BealLayers.LocalGlobal.residue_classes_67_23_exclude_eleventh jp b67 b23 an ac au
  · exact BealLayers.LocalGlobal.auxiliary_nonresidue_excludes_power sp (by decide) jp bz an au bu two
  · rw [X,Y]
    exact BealLayers.LocalGlobal.four_support_eleven_impossible ap bp cp dp (C^t)
