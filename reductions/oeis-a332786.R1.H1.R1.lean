import OMAReductions.R_oeis_a332786_R1

/-! Scale the harmonic sum at a prime power, discard the terms of high
valuation, and evaluate the remaining polynomial on a finite orbit. The
rational residue rules and sparse reindexing used inside the test are adapted
from @parton69's merged parent reduction:
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a332786.R1.lean
The prime-power polynomial, the stabilized test, and the explicit exclusions
below extend that computation. -/
namespace OMA.R_oeis_a332786_R1_H1_R1
open OMA.S_oeis_a332786

private theorem residueTest (p e b d : ℕ) (hp : p.Prime) (p5 : 5 ≤ p) (e2 : 2 ≤ e)
    (be : b ≤ e) (bd : d ≤ b+1 ∨ b=e) (_dpos : 0<d) (cap : d ≤ 3*e)
    (y : ZMod (p^d)) (hy : (2 : ZMod (p^d))^(p^(e-b))=y)
    (test : (∑ j ∈ Finset.Icc 1 (p^b),
      let g := (p^b).gcd j
      y^j*(2 : ZMod (p^d))⁻¹*((p^b/g : ℕ) : ZMod (p^d))*((j/g : ℕ) : ZMod (p^d))⁻¹) ≠ 1) :
    ¬ (((p^e : ℕ) : ℤ)^2 ∣ a (p^e)) := by
  let HasResidue (L : ℕ) (x : ℚ) (v : ZMod L) : Prop :=
    ∃ a : ℤ, ∃ b : ℕ, 0 < b ∧ IsUnit (b : ZMod L) ∧ x=(a : ℚ)/b ∧ (a : ZMod L)=v*b
  have residue_add {L : ℕ} {x y : ℚ} {u v : ZMod L}
      (hx : HasResidue L x u) (hy : HasResidue L y v) : HasResidue L (x+y) (u+v) := by
    obtain ⟨a,b,hb,bu,he,hv⟩ := hx
    obtain ⟨c,d,hd,du,hf,hw⟩ := hy
    refine ⟨a*d+c*b,b*d,Nat.mul_pos hb hd,by push_cast; exact bu.mul du,?_,?_⟩
    · rw [he,hf]
      push_cast
      field_simp
    · push_cast
      rw [hv,hw]
      ring
  have residue_mul {L : ℕ} {x y : ℚ} {u v : ZMod L}
      (hx : HasResidue L x u) (hy : HasResidue L y v) : HasResidue L (x*y) (u*v) := by
    obtain ⟨a,b,hb,bu,he,hv⟩ := hx
    obtain ⟨c,d,hd,du,hf,hw⟩ := hy
    refine ⟨a*c,b*d,Nat.mul_pos hb hd,by push_cast; exact bu.mul du,?_,?_⟩
    · rw [he,hf]; push_cast; ring
    · push_cast; rw [hv,hw]; ring
  have residue_zero (L : ℕ) : HasResidue L 0 0 := by
    exact ⟨0,1,by decide,by simp,by simp,by simp⟩
  have residue_nat (L n : ℕ) : HasResidue L (n : ℚ) n := by
    exact ⟨n,1,by decide,by simp,by simp,by simp⟩
  have residue_neg {L : ℕ} {x : ℚ} {u : ZMod L} (hx : HasResidue L x u) :
      HasResidue L (-x) (-u) := by
    obtain ⟨a,b,hb,bu,he,hv⟩ := hx
    refine ⟨-a,b,hb,bu,?_,?_⟩
    · rw [he]; push_cast; ring
    · push_cast; rw [hv]; ring
  have residue_sum {L : ℕ} {ι : Type} (s : Finset ι) (f : ι → ℚ) (g : ι → ZMod L)
      (h : ∀ i ∈ s, HasResidue L (f i) (g i)) : HasResidue L (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using residue_zero L
    | insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      exact residue_add (h i (Finset.mem_insert_self _ _)) (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj)))
  have residue_fraction {L : ℕ} {a : ℤ} {b : ℕ} (hb : 0 < b) (hu : IsUnit (b : ZMod L))
      {v : ZMod L} (hv : (a : ZMod L)=v*b) : HasResidue L ((a : ℚ)/b) v :=
    ⟨a,b,hb,hu,rfl,hv⟩
  have quotient_factor {p k : ℕ} [Fact p.Prime] (hk : 0 < k) :
      let v := padicValNat p k
      let b := k / p^v
      k=p^v*b ∧ 0 < b ∧ ¬ p ∣ b := by
    let v := padicValNat p k
    let b := k / p^v
    change k=p^v*b ∧ 0 < b ∧ ¬ p ∣ b
    have hp : p.Prime := Fact.out
    have he : p^v*b=k := Nat.mul_div_cancel' pow_padicValNat_dvd
    refine ⟨he.symm, Nat.pos_of_ne_zero ?_, ?_⟩
    · intro hz
      rw [hz,mul_zero] at he
      exact hk.ne' he.symm
    · intro hd
      have hnd : ¬ p^(v+1) ∣ k := pow_succ_padicValNat_not_dvd (p:=p) hk.ne'
      apply hnd
      have hD : p^v*p ∣ p^v*b := Nat.mul_dvd_mul_left _ hd
      rwa [he, ← pow_succ] at hD
  have unit_of_not_dvd {p q : ℕ} (hp : p.Prime) (h : ¬ p ∣ q) (d : ℕ) :
      IsUnit (q : ZMod (p^d)) := by
    rw [ZMod.isUnit_iff_coprime]
    exact (hp.coprime_iff_not_dvd.mpr h).symm.pow_right d
  have zero_of_scaled_num {L c : ℕ} {x : ℚ} {v : ZMod L}
      (h : HasResidue L ((c : ℚ)*x) v) (hnum : (L : ℤ) ∣ (c : ℤ)*x.num)
      (hden : IsUnit (x.den : ZMod L)) : v=0 := by
    obtain ⟨a,b,hb,bu,he,hv⟩ := h
    have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have hdq : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
    have hQ : (a : ℚ)*(x.den : ℚ) = ((c : ℚ)*(x.num : ℚ))*b := by
      rw [← Rat.num_div_den x] at he
      field_simp [hbq,hdq] at he
      linarith only [he]
    have hZ : a*(x.den : ℤ) = ((c : ℤ)*x.num)*b := by exact_mod_cast hQ
    have hc : (((c : ℤ)*x.num : ℤ) : ZMod L)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hnum
    have hCast : (a : ZMod L)*(x.den : ZMod L) = 0 := by
      calc
        _ = ((a*(x.den : ℤ) : ℤ) : ZMod L) := by push_cast; rfl
        _ = _ := by rw [hZ, Int.cast_mul, hc, zero_mul]
    have hProd : v*((b : ZMod L)*(x.den : ZMod L))=0 := by
      rw [← mul_assoc,← hv,hCast]
    exact (bu.mul hden).mul_right_cancel (by simpa using hProd :
        v*((b : ZMod L)*(x.den : ZMod L))=0*((b : ZMod L)*(x.den : ZMod L)))
  have den_unit_from_num {p : ℕ} (hp : p.Prime) {x : ℚ}
      (h : (p : ℤ) ∣ x.num) (d : ℕ) : IsUnit (x.den : ZMod (p^d)) := by
    apply unit_of_not_dvd hp _ d
    intro hden
    have hd : p ∣ x.num.natAbs := by
      obtain ⟨z,hz⟩ := h
      rw [hz,Int.natAbs_mul,Int.natAbs_natCast]
      exact dvd_mul_right p _
    have hdiv := Nat.dvd_gcd hd hden
    rw [x.reduced.gcd_eq_one] at hdiv
    exact hp.ne_one (Nat.dvd_one.mp hdiv)
  have scale_division {p A k v b : ℕ} (hp : 0 < p) (hb : 0 < b)
      (he : k=p^v*b) (hv : v ≤ A) :
      (p : ℚ)^A/(k : ℚ)=(p : ℚ)^(A-v)/b := by
    have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    rw [he,Nat.cast_mul,Nat.cast_pow, pow_sub₀ _ hpq hv]
    field_simp [pow_ne_zero v hpq,hbq]
  have small_exponent_bound {p k A : ℕ} [Fact p.Prime]
      (hk : 0 < k) (hlt : k < p^(A+1)) : padicValNat p k ≤ A := by
    by_contra! he
    have hp : p.Prime := Fact.out
    have hs : p^(A+1) ≤ p^(padicValNat p k) := Nat.pow_le_pow_right hp.pos (by omega)
    exact (not_lt_of_ge (hs.trans (Nat.le_of_dvd hk pow_padicValNat_dvd))) hlt
  have residue_scaled_summand {p A k d : ℕ} [Fact p.Prime]
      (hk : 0 < k) (hlt : k < p^(A+1)) :
      let v := padicValNat p k
      let b := k / p^v
      HasResidue (p^d) ((p : ℚ)^A*((2 : ℚ)^(k-1)/k))
        ((p : ZMod (p^d))^(A-v)*(2 : ZMod (p^d))^(k-1)*(b : ZMod (p^d))⁻¹) := by
    let v := padicValNat p k
    let b := k / p^v
    have hp : p.Prime := Fact.out
    have ⟨he,hb,hnd⟩ := quotient_factor (p:=p) hk
    have hle : v ≤ A := small_exponent_bound hk hlt
    have hu := unit_of_not_dvd hp hnd d
    change HasResidue (p^d) ((p : ℚ)^A*((2 : ℚ)^(k-1)/k))
      ((p : ZMod (p^d))^(A-v)*(2 : ZMod (p^d))^(k-1)*(b : ZMod (p^d))⁻¹)
    have hScale : (p : ℚ)^A*((2 : ℚ)^(k-1)/k)=
        (((p : ℤ)^(A-v)*(2 : ℤ)^(k-1) : ℤ) : ℚ)/b := by
      calc
        _ = ((p : ℚ)^A/(k : ℚ))*(2 : ℚ)^(k-1) := by ring
        _ = _ := by rw [scale_division hp.pos hb he hle]; push_cast; ring
    rw [hScale]
    apply residue_fraction hb hu
    push_cast
    rw [mul_assoc,ZMod.inv_mul_of_unit _ hu,mul_one]
  have modulus_power_zero {p d e : ℕ} (h : d ≤ e) :
      (p : ZMod (p^d))^e = 0 := by
    rw [← Nat.add_sub_of_le h, pow_add]
    norm_cast
    simp
  have residue_summand_zero {p A k d : ℕ} [Fact p.Prime]
      (hk : 0 < k) (hlt : k < p^(A+1)) (hd : d ≤ A-padicValNat p k) :
      HasResidue (p^d) ((p : ℚ)^A*((2 : ℚ)^(k-1)/k)) 0 := by
    have hh := residue_scaled_summand (p:=p) (A:=A) (d:=d) hk hlt
    dsimp only at hh
    simpa [modulus_power_zero hd] using hh
  have residue_sparse_sum {L : ℕ} (s t : Finset ℕ) (f : ℕ → ℚ) (g : ℕ → ZMod L)
      (ht : t ⊆ s) (hsmall : ∀ j ∈ t, HasResidue L (f j) (g j))
      (hzero : ∀ j ∈ s, j ∉ t → HasResidue L (f j) 0) :
      HasResidue L (∑ j ∈ s, f j) (∑ j ∈ t, g j) := by
    let tgt (j : ℕ) := if j ∈ t then g j else 0
    have tt : ∑ j ∈ t, g j = ∑ j ∈ s, tgt j := by
      calc
        _ = ∑ j ∈ t, tgt j := Finset.sum_congr rfl (fun j hj => by simp [tgt,hj])
        _ = _ := Finset.sum_subset ht (fun j _ hj => by simp [tgt,hj])
    rw [tt]
    apply residue_sum
    intro j hj
    by_cases hd : j ∈ t
    · simpa [tgt,hd] using hsmall j hd
    · simpa [tgt,hd] using hzero j hj hd
  have residue_sum_multiples {L M m : ℕ} (hM : 0 < M)
      (f : ℕ → ℚ) (g : ℕ → ZMod L)
      (hsmall : ∀ j ∈ Finset.Icc 1 (m/M), HasResidue L (f (M*j)) (g j))
      (hzero : ∀ k ∈ Finset.Icc 1 m, ¬ M ∣ k → HasResidue L (f k) 0) :
      HasResidue L (∑ k ∈ Finset.Icc 1 m, f k) (∑ j ∈ Finset.Icc 1 (m/M), g j) := by
    let em : ℕ ↪ ℕ := ⟨fun j => M*j,fun x y he => Nat.eq_of_mul_eq_mul_left hM he⟩
    let t := (Finset.Icc 1 (m/M)).map em
    let G (k : ℕ) := g (k/M)
    have he (j : ℕ) : G (em j)=g j := by
      change g ((M*j)/M)=g j
      rw [Nat.mul_div_cancel_left _ hM]
    have hs : (∑ k ∈ t, G k) = ∑ j ∈ Finset.Icc 1 (m/M), g j := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl (fun j _ => he j)
    rw [← hs]
    apply residue_sparse_sum (t:=t)
    · intro k hk
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hk
      obtain ⟨hj1,hjm⟩ := Finset.mem_Icc.mp hj
      have hle := (Nat.le_div_iff_mul_le hM).mp hjm
      have hjp : 0 < j := by omega
      change M*j ∈ Finset.Icc 1 m
      exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hM hjp,by simpa [mul_comm] using hle⟩
    · intro k hk
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hk
      rw [he]
      exact hsmall j hj
    · intro k hk hkt
      apply hzero k hk
      rintro ⟨j,rfl⟩
      obtain ⟨hklo,hkhi⟩ := Finset.mem_Icc.mp hk
      have hj : 1 ≤ j := by
        by_contra! hbad
        have : j=0 := by omega
        simp [this] at hklo
      apply hkt
      refine Finset.mem_map.mpr ⟨j,Finset.mem_Icc.mpr ⟨hj,?_⟩,rfl⟩
      exact (Nat.le_div_iff_mul_le hM).mpr (by simpa [mul_comm] using hkhi)
  have power_pred_mod {L e : ℕ} (he : 0 < e) {u : ZMod L} (hu : (2 : ZMod L)*u=1) :
      (2 : ZMod L)^(e-1)=(2 : ZMod L)^e*u := by
    nth_rw 2 [← Nat.sub_add_cancel (show 1 ≤ e by omega)]
    rw [pow_add,pow_one,mul_assoc,hu,mul_one]
  let : Fact p.Prime := ⟨hp⟩
  let M := p^(e-b)
  let N := p^b
  let n := p^e
  let w (j : ℕ) :=
    let g := N.gcd j
    ((N/g : ℕ) : ZMod (p^d))*((j/g : ℕ) : ZMod (p^d))⁻¹
  have pm : 0<M := pow_pos hp.pos _
  have pn : 0<n := pow_pos hp.pos _
  have upper : n<p^(e+1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
  have nMN : n=M*N := by dsimp [n,M,N]; rw [←pow_add,Nat.sub_add_cancel be]
  have divMN : n/M=N := by rw [nMN,Nat.mul_div_cancel_left _ pm]
  have wt (j : ℕ) (hj : 0<j) (hl : j≤N) : HasResidue (p^d) ((N:ℚ)/j) (w j) := by
    obtain ⟨he,hq,hnd⟩ := quotient_factor (p:=p) hj
    let v := padicValNat p j
    let q := j/p^v
    have le : v≤b := small_exponent_bound hj (hl.trans_lt (Nat.pow_lt_pow_right hp.one_lt (by omega)))
    have NN : N = p^v*p^(b-v) := by dsimp [N]; rw [← pow_add]; congr 1; omega
    have gc : N.gcd j=p^v := by
      have cp : (p^(b-v)).Coprime q := (hp.coprime_iff_not_dvd.mpr hnd).pow_left _
      change j=p^v*q at he
      conv_lhs => rw [NN,he,Nat.gcd_mul_left,cp.gcd_eq_one,mul_one]
    have nu : N/(N.gcd j) = p^(b-v) := by
      rw [gc,NN,Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
    have unit := unit_of_not_dvd hp hnd d
    change HasResidue _ _ (((N/(N.gcd j) : ℕ) : ZMod (p^d)) * ((j/(N.gcd j) : ℕ) : ZMod (p^d))⁻¹)
    rw [nu,gc]
    change HasResidue _ _ (((p^(b-v) : ℕ) : ZMod (p^d)) * ((q:ℕ) : ZMod (p^d))⁻¹)
    have scale := scale_division hp.pos hq he le
    change (p:ℚ)^b/(j:ℚ)=(p:ℚ)^(b-v)/q at scale
    change HasResidue _ (((p^b:ℕ):ℚ)/j) _
    rw [Nat.cast_pow,scale]
    have eqz : (((p:ℤ)^(b-v):ℤ):ZMod (p^d)) =
        (((p^(b-v):ℕ):ZMod (p^d))*((q:ℕ):ZMod (p^d))⁻¹)*(q:ℕ) := by
      push_cast
      rw [mul_assoc,ZMod.inv_mul_of_unit _ unit,mul_one]
    simpa only [Int.cast_pow,Int.cast_natCast] using residue_fraction hq unit eqz
  have u2 := unit_of_not_dvd hp (q:=2) (fun hd => (by omega : ¬ p≤2) (Nat.le_of_dvd (by decide) hd)) d
  have hs : HasResidue (p^d) ((n:ℚ)*(∑ k ∈ Finset.Icc 1 n,(2:ℚ)^(k-1)/k))
      (∑ j ∈ Finset.Icc 1 N, y^j*(2:ZMod (p^d))⁻¹*w j) := by
    rw [Finset.mul_sum,←divMN]
    refine residue_sum_multiples pm _ _ ?_ ?_
    · intro j hj
      obtain ⟨hjlo,hjhi⟩ := Finset.mem_Icc.mp hj
      have pm0 : (M:ℚ)≠0 := by exact_mod_cast pm.ne'
      have j0 : (j:ℚ)≠0 := by exact_mod_cast (show j≠0 by omega)
      have hscl : (n:ℚ)*((2:ℚ)^(M*j-1)/(M*j:ℕ))=(2:ℚ)^(M*j-1)*((N:ℚ)/j) := by
        rw [nMN]; push_cast; field_simp [pm0,j0]
      rw [hscl]
      apply residue_mul _ (wt j hjlo (hjhi.trans_eq divMN))
      have poweq := power_pred_mod (Nat.mul_pos pm hjlo) (ZMod.mul_inv_of_unit _ u2)
      change (2:ZMod (p^d))^(M*j-1) = (2:ZMod (p^d))^(M*j)*2⁻¹ at poweq
      rw [pow_mul,show (2:ZMod (p^d))^M=y from hy] at poweq
      rw [←poweq]
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using residue_nat (p^d) (2^(M*j-1))
    · intro k hk nd
      obtain ⟨hpos,hlim⟩ := Finset.mem_Icc.mp hk
      have val : d≤e-padicValNat p k := by
        rcases bd with small|eq
        · by_contra! h
          apply nd
          exact (Nat.pow_dvd_pow p (by omega : e-b≤padicValNat p k)).trans pow_padicValNat_dvd
        · have M1 : M=1 := by simp [M,eq]
          exact False.elim (nd (M1 ▸ one_dvd k))
      simpa [n] using residue_summand_zero (p:=p) (A:=e) hpos (hlim.trans_lt upper) val
  have hn : (n:ℚ)≠0 := by exact_mod_cast pn.ne'
  have neg : HasResidue (p^d) ((n:ℚ)*(-1/n)) (-1) := by
    rw [show (n:ℚ)*(-1/n)= -1 by field_simp]
    simpa using residue_neg (residue_nat (p^d) 1)
  let z : ℚ := (-1/n : ℚ)+∑ k ∈ Finset.Icc 1 n,(2:ℚ)^(k-1)/k
  intro bad
  change (n:ℤ)^2 ∣ z.num at bad
  have hd : p^d ∣ n^3 := by dsimp [n]; rw [←pow_mul]; apply Nat.pow_dvd_pow; omega
  have num : ((p^d:ℕ):ℤ) ∣ (n:ℤ)*z.num := by
    refine (by exact_mod_cast hd : ((p^d:ℕ):ℤ) ∣ (n:ℤ)^3).trans ?_
    rw [show (n:ℤ)^3=(n:ℤ)*(n:ℤ)^2 from pow_succ' _ 2]
    exact mul_dvd_mul_left _ bad
  have pdiv : (p:ℤ) ∣ (n:ℤ) := by exact_mod_cast (dvd_pow_self p (by omega : e≠0))
  have den := den_unit_from_num hp (pdiv.trans ((dvd_pow_self (n:ℤ) (by decide : 2≠0)).trans bad)) d
  have total := residue_add neg hs
  rw [←mul_add] at total
  have zero := zero_of_scaled_num (x:=z) total num den
  apply test
  change (∑ j ∈ Finset.Icc 1 N, y^j*(2:ZMod (p^d))⁻¹*((N/(N.gcd j):ℕ):ZMod (p^d))*((j/(N.gcd j):ℕ):ZMod (p^d))⁻¹) = 1
  simpa only [w,mul_assoc] using (show (∑ j ∈ Finset.Icc 1 N,y^j*(2:ZMod (p^d))⁻¹*w j) = 1 by linear_combination zero)



private theorem stablePower (p t : ℕ) (hp : p.Prime) (p5 : 5 ≤ p) (ht : 3 ≤ t) :
    (2 : ZMod (p^4))^(p^t) = 2^(p^3) := by
  have cop : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr (fun h => (by omega : ¬ p≤2) (Nat.le_of_dvd (by decide) h))
  have modEq := Nat.ModEq.pow_totient (cop.symm.pow_right 4)
  have eu := (ZMod.natCast_eq_natCast_iff _ _ _).mpr modEq
  rw [Nat.totient_prime_pow_succ hp 3] at eu
  push_cast at eu
  have fixed : ((2 : ZMod (p^4))^(p^3))^p = 2^(p^3) := by
    rw [←pow_mul,show p^3*p=p^3+p^3*(p-1) by
      rw [add_comm, ←Nat.mul_succ, show (p-1).succ=p by omega],pow_add,eu,mul_one]
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [pow_succ p k,pow_mul,ih,fixed]

private theorem iterateOrbit {R : Type} [Monoid R] (p : ℕ) (x : R) (s : List R)
    (start : x ∈ s) (closed : ∀ z ∈ s, z^p ∈ s) (k : ℕ) : x^(p^k) ∈ s := by
  induction k with
  | zero => simpa using start
  | succ k ih => rw [pow_succ,pow_mul]; exact closed _ ih

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 100000 in
private theorem exclude5 (e : ℕ) (he : 2≤e) :
    ¬ (((5^e : ℕ) : ℤ)^2 ∣ a (5^e)) := by
  by_cases hb : 3≤e
  · let orbit : List (ZMod (5^4)) := [2, 32, 57, 182]
    let y : ZMod (5^4) := 2^(5^(e-3))
    have hy : y ∈ orbit := iterateOrbit 5 2 orbit (by decide +kernel) (by
      intro z hz
      simp only [orbit,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> decide +kernel) _
    apply residueTest 5 e 3 4 (by decide) (by decide) he hb (Or.inl (by decide)) (by decide) (by omega) y rfl
    simp only [orbit,List.mem_cons,List.not_mem_nil,or_false] at hy
    change (∑ j ∈ Finset.Icc 1 (5^3),
      let g := (5^3 : ℕ).gcd j
      y^j*(2 : ZMod (5^4))⁻¹*((5^3/g : ℕ) : ZMod (5^4))*((j/g : ℕ) : ZMod (5^4))⁻¹) ≠ 1
    generalize y = z at hy ⊢
    rcases hy with rfl | rfl | rfl | rfl <;> decide +kernel
  · have upper : e ≤ 2 := by omega
    interval_cases e
    · apply residueTest 5 2 2 4 (by decide) (by decide) (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) 2 (by decide)
      decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 100000 in
private theorem exclude7 (e : ℕ) (he : 2≤e) :
    ¬ (((7^e : ℕ) : ℤ)^2 ∣ a (7^e)) := by
  by_cases hb : 4≤e
  · let orbit : List (ZMod (7^5)) := [2, 128, 9585, 8556, 1353]
    let y : ZMod (7^5) := 2^(7^(e-4))
    have hy : y ∈ orbit := iterateOrbit 7 2 orbit (by decide +kernel) (by
      intro z hz
      simp only [orbit,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> decide +kernel) _
    apply residueTest 7 e 4 5 (by decide) (by decide) he hb (Or.inl (by decide)) (by decide) (by omega) y rfl
    simp only [orbit,List.mem_cons,List.not_mem_nil,or_false] at hy
    change (∑ j ∈ Finset.Icc 1 (7^4),
      let g := (7^4 : ℕ).gcd j
      y^j*(2 : ZMod (7^5))⁻¹*((7^4/g : ℕ) : ZMod (7^5))*((j/g : ℕ) : ZMod (7^5))⁻¹) ≠ 1
    generalize y = z at hy ⊢
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · have upper : e ≤ 3 := by omega
    interval_cases e
    · apply residueTest 7 2 2 5 (by decide) (by decide) (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) 2 (by decide)
      decide +kernel
    · apply residueTest 7 3 3 5 (by decide) (by decide) (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) 2 (by decide)
      decide +kernel


/-- The four small exponents, restricted to the primes passing their own
truncated test. For exponent two the entire normalized sum survives. -/
def H1 : Prop := ∀ p e : ℕ, p.Prime → 11 ≤ p → 2 ≤ e → e < 6 →
  let b := min e 3
  let y := (2 : ZMod (p^4))^(p^(e-b))
  (∑ j ∈ Finset.Icc 1 (p^b),
    let g := (p^b).gcd j
    y^j*(2 : ZMod (p^4))⁻¹*((p^b/g : ℕ) : ZMod (p^4))*((j/g : ℕ) : ZMod (p^4))⁻¹) = 1 →
  ¬ (((p^e : ℕ) : ℤ)^2 ∣ a (p^e))

/-- For large exponents one congruence depending only on the base prime
decides whether its entire remaining tower needs further consideration. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 11 ≤ p →
  let y := (2 : ZMod (p^4))^(p^3)
  (∑ j ∈ Finset.Icc 1 (p^3),
    let g := (p^3).gcd j
    y^j*(2 : ZMod (p^4))⁻¹*((p^3/g : ℕ) : ZMod (p^4))*((j/g : ℕ) : ZMod (p^4))⁻¹) = 1 →
  ∀ e : ℕ, 6 ≤ e → ¬ (((p^e : ℕ) : ℤ)^2 ∣ a (p^e))

theorem main : H1 → H2 → OMA.R_oeis_a332786_R1.H1 := by
  intro small large p e hp p5 e2
  by_cases p11 : 11 ≤ p
  · by_cases e6 : e < 6
    · let b := min e 3
      let y := (2 : ZMod (p^4))^(p^(e-b))
      let z := ∑ j ∈ Finset.Icc 1 (p^b),
        let g := (p^b).gcd j
        y^j*(2 : ZMod (p^4))⁻¹*((p^b/g : ℕ) : ZMod (p^4))*((j/g : ℕ) : ZMod (p^4))⁻¹
      by_cases hz : z = 1
      · exact small p e hp p11 e2 e6 hz
      · exact residueTest p e b 4 hp p5 e2 (min_le_left _ _)
          (by dsimp [b]; omega) (by decide) (by omega) y rfl hz
    · let y := (2 : ZMod (p^4))^(p^3)
      let z := ∑ j ∈ Finset.Icc 1 (p^3),
        let g := (p^3).gcd j
        y^j*(2 : ZMod (p^4))⁻¹*((p^3/g : ℕ) : ZMod (p^4))*((j/g : ℕ) : ZMod (p^4))⁻¹
      by_cases hz : z = 1
      · exact large p hp p11 hz e (by omega)
      · exact residueTest p e 3 4 hp p5 e2 (by omega) (Or.inl (by decide))
          (by decide) (by omega) y (stablePower p (e-3) hp p5 (by omega)) hz
  · have p10 : p≤10 := by omega
    interval_cases p <;> first | exact exclude5 e e2 | exact exclude7 e e2 | norm_num at hp
end OMA.R_oeis_a332786_R1_H1_R1
