import OMAReductions.R_Oppermann_oppermann_conjecture_parts_i_R1_H2_R1

/-!
# Exact prime-gap thresholds for the lower Oppermann interval

Each prime gap accounts for a consecutive and exactly determined set of
candidate failures. We count the exceptional square indices in any finite
band and bound them by the second moment of the relevant gaps. Two-sided
composite runs disprove any fixed endpoint-offset strategy, including on
prescribed arithmetic progressions. The explicit progression below is tested
at a 29-digit index using a Lucas certificate.
-/
namespace OMA.R_Oppermann_oppermann_conjecture_parts_i_R1_H2_R1_H2_R1
open Finset Nat

private def gap (p q : ℕ) : Prop := p.Prime ∧ q.Prime ∧ p < q ∧
  ∀ r : ℕ, p < r → r < q → ¬r.Prime

private def first (p : ℕ) := if p ≤ p.sqrt*(p.sqrt+1) then p.sqrt+1 else p.sqrt+2

theorem first_iff {p : ℕ} (pos : 0 < p) (x : ℕ) : first p ≤ x ↔ p ≤ x*(x-1) := by
  let a := p.sqrt
  have lower : a*a ≤ p := Nat.sqrt_le p
  have upper : p<(a+1)*(a+1) := Nat.lt_succ_sqrt p
  by_cases early : x ≤ a
  · have not1 : ¬ first p ≤ x := by unfold first;split <;>dsimp only [a] at early <;> omega
    have not2 : ¬ p ≤ x*(x-1) := by
      by_cases zero : x=0
      · simp [zero,pos.ne']
      · have strict := Nat.mul_lt_mul_of_pos_left (show x-1<x by omega) (show 0<x by omega)
        exact not_le_of_gt (strict.trans_le ((Nat.mul_le_mul early early).trans lower))
    exact ⟨fun h => (not1 h).elim,fun h => (not2 h).elim⟩
  by_cases one : x=a+1
  · rw [one];unfold first;change (if p≤a*(a+1) then a+1 else a+2) ≤ a+1 ↔ _
    rw [Nat.add_sub_cancel];by_cases h : p≤a*(a+1) <;> simp [h,Nat.mul_comm]
  · have far : a+2 ≤ x := by omega
    have f1 : first p ≤ x := by unfold first;split <;>dsimp only [a] at far <;> omega
    have f2 := Nat.mul_le_mul far (show a+1 ≤ x-1 by omega)
    exact ⟨fun _ => (upper.le.trans ((Nat.mul_le_mul_right (a+1) (show a+1 ≤ a+2 by omega)).trans f2)),fun _ => f1⟩

private def emptyBelow (x : ℕ) : Prop := ¬∃ r∈Ioo (x*(x-1)) (x^2), Nat.Prime r

private theorem surrounding (u : ℕ) (two : 2 ≤ u) : ∃ p q, gap p q ∧ p ≤ u ∧ u < q := by
  let S := (Icc 2 u).filter Nat.Prime
  have ne : S.Nonempty := ⟨2,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,two⟩,Nat.prime_two⟩⟩
  let p := S.max' ne
  obtain ⟨bounds,pp⟩ := mem_filter.mp (S.max'_mem ne)
  have pu : p ≤ u := (mem_Icc.mp bounds).2
  have ex := Nat.exists_infinite_primes (u+1)
  let q := Nat.find ex
  obtain ⟨uq,qp⟩ := Nat.find_spec ex
  refine ⟨p,q,⟨pp,qp,by omega,?_⟩,pu,by omega⟩
  intro r pr rq rp
  by_cases small : r≤u
  · have hr : r∈S := mem_filter.mpr ⟨mem_Icc.mpr ⟨rp.two_le,small⟩,rp⟩
    exact (not_lt_of_ge (S.le_max' r hr)) pr
  · exact Nat.find_min ex rq ⟨by omega,rp⟩

/-- The exceptional indices belonging to this particular gap form a single
integer interval. Both ends are exact even when clipping at a cutoff. -/
theorem failure_iff (x : ℕ) (hx : 2 ≤ x) :
    emptyBelow x ↔ ∃ p q, gap p q ∧ first p ≤ x ∧ x ≤ Nat.sqrt q := by
  constructor
  · intro miss
    have two : 2 ≤ x*(x-1) := by
      have h := Nat.mul_le_mul hx (show 1 ≤ x-1 by omega)
      omega
    obtain ⟨p,q,g,pu,uq⟩ := surrounding _ two
    refine ⟨p,q,g,(first_iff g.1.pos x).mpr pu,Nat.le_sqrt.mpr ?_⟩
    by_contra bad
    exact miss ⟨q,mem_Ioo.mpr ⟨uq,by simpa [pow_two] using (lt_of_not_ge bad)⟩,g.2.1⟩
  · rintro ⟨p,q,g,lo,hi⟩ ⟨r,hr,prime⟩
    obtain ⟨ur,rs⟩ := mem_Ioo.mp hr
    have pu := (first_iff g.1.pos x).mp lo
    exact g.2.2.2 r (pu.trans_lt ur) (rs.trans_le (by simpa [pow_two] using Nat.le_sqrt.mp hi)) prime

private def assigned (A B p q : ℕ) := Icc (max A (first p)) (min B q.sqrt)

theorem assigned_count (A B p q : ℕ) :
    (assigned A B p q).card=min B q.sqrt+1-max A (first p) := Nat.card_Icc _ _

/-- Each failed index in a band with lower endpoint A spends at least A
integers from the prime gap. Disjointness gives a square-moment estimate. -/
theorem gap_mass {A B p q : ℕ} (g : gap p q) (Apos : 2 ≤ A) :
    (assigned A B p q).card*A^2 ≤ (q-p)^2 := by
  classical
  let E := assigned A B p q
  let band (x : ℕ) := Ioc (x*(x-1)) (x*x)
  have part (x : ℕ) (hx : x∈E) : A≤x ∧ first p≤x ∧ x≤q.sqrt := by
    have h := mem_Icc.mp hx
    exact ⟨(le_max_left _ _).trans h.1,(le_max_right _ _).trans h.1,h.2.trans (min_le_right _ _)⟩
  have size (x : ℕ) (hx : x∈E) : (band x).card=x := by
    rw [show band x=Ioc (x*(x-1)) (x*x) from rfl,Nat.card_Ioc]
    have z : (x-1)+1=x := by have := (part x hx).1;omega
    have e := congrArg (x*·) z
    simp only [Nat.mul_add,Nat.mul_one] at e
    omega
  have sub : E.biUnion band ⊆ Ioc p q := by
    intro v hv
    obtain ⟨x,hx,xv⟩ := mem_biUnion.mp hv
    obtain ⟨_,beg,last⟩ := part x hx
    obtain ⟨lo,hi⟩ := mem_Ioc.mp xv
    exact mem_Ioc.mpr ⟨((first_iff g.1.pos x).mp beg).trans_lt lo,hi.trans (Nat.le_sqrt.mp last)⟩
  have disj : ∀ x∈E, ∀ y∈E, x≠y → Disjoint (band x) (band y) := by
    intro x hx y hy ne
    apply disjoint_left.mpr
    intro v vx vy
    have xx := mem_Ioc.mp vx
    have yy := mem_Ioc.mp vy
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact (not_lt_of_ge (xx.2.trans (Nat.mul_le_mul lt.le (show x≤y-1 by omega)))) yy.1
    · exact (not_lt_of_ge (yy.2.trans (Nat.mul_le_mul gt.le (show y≤x-1 by omega)))) xx.1
  have len : E.card*A ≤ q-p := calc
    E.card*A = ∑ _∈E,A := by simp
    _ ≤ ∑ x∈E,(band x).card := sum_le_sum (fun x hx => by rw [size x hx];exact (part x hx).1)
    _ = (E.biUnion band).card := (card_biUnion disj).symm
    _ ≤ (Ioc p q).card := card_le_card sub
    _ = _ := Nat.card_Ioc _ _
  by_cases empty : E.card=0
  · change E.card*A^2 ≤ _;simp [empty]
  · have one : 1 ≤ E.card := by omega
    have wid : A ≤ q-p := (by simpa using Nat.mul_le_mul_right A one : A ≤ E.card*A).trans len
    simpa [pow_two,Nat.mul_assoc] using Nat.mul_le_mul len wid

private def nextP (p : ℕ) := Nat.find (Nat.exists_infinite_primes (p+1))

private theorem canonical_gap {p : ℕ} (pp : p.Prime) : gap p (nextP p) := by
  have ex := Nat.exists_infinite_primes (p+1)
  have spec := Nat.find_spec ex
  exact ⟨pp,spec.2,spec.1,fun r pr rq prime => Nat.find_min ex rq ⟨pr,prime⟩⟩

private theorem next_eq {p q : ℕ} (g : gap p q) : nextP p=q := by
  have z := canonical_gap g.1
  have le : nextP p ≤ q := Nat.find_min' (Nat.exists_infinite_primes (p+1)) ⟨g.2.2.1,g.2.1⟩
  exact le_antisymm le (le_of_not_gt (fun h => g.2.2.2 _ z.2.2.1 h z.2.1))

open scoped Classical in
private noncomputable def failures (A B : ℕ) := (Icc A B).filter emptyBelow
private def relevant (A B : ℕ) := (Icc 2 (B*B)).filter (fun p => p.Prime ∧ A ≤ nextP p-p)

private theorem failure_union {A B : ℕ} (apos : 2 ≤ A) :
    failures A B = (relevant A B).biUnion (fun p => assigned A B p (nextP p)) := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨sx,m⟩ := mem_filter.mp hx
    obtain ⟨ax,xb⟩ := mem_Icc.mp sx
    obtain ⟨p,q,g,lo,hi⟩ := (failure_iff x (apos.trans ax)).mp m
    have eq := next_eq g
    have pu := (first_iff g.1.pos x).mp lo
    have xq := Nat.le_sqrt.mp hi
    have id : x*(x-1)+x=x*x := by
      have e := congrArg (x*·) (show x-1+1=x by omega)
      simpa only [Nat.mul_add,Nat.mul_one] using e
    have bound : p ≤ B*B := pu.trans ((Nat.mul_le_mul_left _ (show x-1≤x by omega)).trans (Nat.mul_le_mul xb xb))
    refine mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨g.1.two_le,bound⟩,g.1,?_⟩,?_⟩
    · rw [eq];omega
    · exact mem_Icc.mpr ⟨max_le ax lo,le_min xb (eq.symm ▸ hi)⟩
  · intro hx
    obtain ⟨p,hp,mem⟩ := mem_biUnion.mp hx
    obtain ⟨l,r⟩ := mem_Icc.mp mem
    have ax := (le_max_left _ _).trans l
    have xb := r.trans (min_le_left _ _)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨ax,xb⟩,(failure_iff x (apos.trans ax)).mpr
      ⟨p,nextP p,canonical_gap (mem_filter.mp hp).2.1,(le_max_right _ _).trans l,r.trans (min_le_right _ _)⟩⟩

private theorem gap_disjoint {A B p r : ℕ} (apos : 2 ≤ A) (pp : p.Prime) (rp : r.Prime) (pr : p<r) :
    Disjoint (assigned A B p (nextP p)) (assigned A B r (nextP r)) := by
  apply disjoint_left.mpr
  intro x xp xr
  have qr : nextP p ≤ r := Nat.find_min' (Nat.exists_infinite_primes (p+1)) ⟨pr,rp⟩
  have lo := (le_max_right _ _).trans (mem_Icc.mp xr).1
  have hi := (mem_Icc.mp xp).2.trans (min_le_right _ _)
  have rlo := (first_iff rp.pos x).mp lo
  have xqr := Nat.le_sqrt.mp hi
  have ax := (le_max_left _ _).trans (mem_Icc.mp xp).1
  have strict := Nat.mul_lt_mul_of_pos_left (show x-1<x by omega) (show 0<x by omega)
  exact (not_lt_of_ge (xqr.trans (qr.trans rlo))) strict

/-- Exact exceptional count in any finite band from just its relevant
prime gaps. This can be evaluated from gaps without testing each square. -/
theorem exact_band {A B : ℕ} (apos : 2 ≤ A) :
    (failures A B).card=∑ p∈relevant A B, (min B (nextP p).sqrt+1-max A (first p)) := by
  classical
  rw [failure_union apos,card_biUnion]
  · exact sum_congr rfl (fun p _ => assigned_count A B p (nextP p))
  · intro i hi j hj ne
    have ip := (mem_filter.mp hi).2.1
    have jp := (mem_filter.mp hj).2.1
    rcases lt_or_gt_of_ne ne with h|h
    · exact gap_disjoint apos ip jp h
    · exact (gap_disjoint apos jp ip h).symm

/-- A moment bound for arbitrary bands; only gaps at least A contribute. -/
theorem band_moment {A B : ℕ} (apos : 2 ≤ A) :
    (failures A B).card*A^2 ≤ ∑ p∈relevant A B,(nextP p-p)^2 := by
  rw [exact_band apos,Finset.sum_mul]
  exact sum_le_sum (fun p hp => (assigned_count A B p (nextP p) ▸
    gap_mass (A:=A) (B:=B) (canonical_gap (mem_filter.mp hp).2.1) apos))

/-- Every arithmetic progression contains a subprogression on which all
of the first K entries at either end of the lower Oppermann interval are
composite. Thus no finite fixed collection of such candidates can suffice. -/
theorem composite_ends (r d K : ℕ) (hd : 0 < d) :
    ∃ y D : ℕ, K+3 ≤ y ∧ 0 < D ∧ ∀ t : ℕ, 0 < t →
      let x := y+t*D
      x ≡ r [MOD d] ∧ ∀ j : ℕ, 1 ≤ j → j ≤ K →
        ¬(x^2-j).Prime ∧ ¬(x*(x-1)+j).Prime := by
  let y := r+(K+3)*d
  let D := d*(y^2).factorial
  have hy : K+3 ≤ y := by
    have z := Nat.mul_le_mul_left (K+3) (show 1 ≤ d by omega)
    dsimp only [y];omega
  have hD : 0 < D := Nat.mul_pos hd (Nat.factorial_pos _)
  refine ⟨y,D,hy,hD,?_⟩
  intro t ht x
  have xy : y<x := by have h := Nat.mul_pos ht hD;dsimp only [x];omega
  have cong (b : ℕ) (bD : b∣D) : x ≡ y [MOD b] := by
    symm
    apply (Nat.modEq_iff_dvd' xy.le).mpr
    change b ∣ y+t*D-y
    rw [Nat.add_sub_cancel_left]
    exact bD.trans (dvd_mul_left _ _)
  have yd : y ≡ r [MOD d] := by
    dsimp only [y]
    simpa using ((dvd_mul_left d (K+3)).modEq_zero_nat.add_left r)
  refine ⟨(cong d (dvd_mul_right _ _)).trans yd,?_⟩
  intro j hj hk
  have y0 : 2 ≤ y^2-j := by
    have z : 2 ≤ y := by omega
    have wz := Nat.mul_le_mul_left y z
    rw [pow_two];omega
  have xinc : y^2<x^2 := by nlinarith
  have ysq : j ≤ y^2 := by omega
  have yf : (y^2-j) ∣ D := (Nat.dvd_factorial (by omega) (Nat.sub_le _ _)).trans (dvd_mul_left _ _)
  have cs := (cong _ yf).pow 2
  have cd : x^2-j ≡ y^2-j [MOD y^2-j] :=
    ((Nat.modEq_iff_dvd' (show y^2-j ≤ x^2-j by omega)).mpr (by
      rw [show x^2-j-(y^2-j)=x^2-y^2 by omega]
      exact cs.symm.dvd')).symm
  have div := (cd.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
  constructor
  · intro pr
    rcases pr.eq_one_or_self_of_dvd _ div with h|h <;>omega
  · let m := y*(y-1)+j
    have ident (v : ℕ) (v0 : 0 < v) : v*(v-1)+v=v^2 := by
      have eq := congrArg (v*·) (show v-1+1=v by omega)
      simpa only [Nat.mul_add,Nat.mul_one,pow_two] using eq
    have iy := ident y (by omega)
    have ix := ident x (by omega)
    have bm : m ≤ y^2 := by dsimp only [m];omega
    have posm : 2 ≤ m := by
      have z := Nat.mul_le_mul (show 2≤y by omega) (show 1≤y-1 by omega)
      dsimp only [m];omega
    have mf : m∣D := (Nat.dvd_factorial (by omega) bm).trans (dvd_mul_left _ _)
    have cxy := cong m mf
    have pred : x-1 ≡ y-1 [MOD m] :=
      ((Nat.modEq_iff_dvd' (show y-1 ≤ x-1 by omega)).mpr (by
        rw [show x-1-(y-1)=x-y by omega];exact cxy.symm.dvd')).symm
    have fin : x*(x-1)+j ≡ m [MOD m] := (cxy.mul pred).add_right j
    have dvd := (fin.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
    have strict := (Nat.mul_lt_mul_of_pos_right xy (show 0<y-1 by omega)).trans_le
      (Nat.mul_le_mul_left x (show y-1≤x-1 by omega))
    intro prime
    rcases prime.eq_one_or_self_of_dvd _ dvd with h|h <;>dsimp only [m] at * <;>omega

private def wheelY : ℕ := 32539671152469316493225316751
private def wheelD : ℕ := 40729680599249024150621323470

set_option maxRecDepth 8192 in
private theorem wheel_gcd : ∀ j : Fin 64,
    1 < wheelD.gcd (wheelY^2-(j.val+1)) ∧ 1 < wheelD.gcd (wheelY*(wheelY-1)+(j.val+1)) := by
  decide +kernel

private theorem sub_mod {a b r h : ℕ} (le : b≤a) (base : r≤b) (eq : a≡b [MOD h]) :
    a-r ≡ b-r [MOD h] := by
  symm
  apply (Nat.modEq_iff_dvd' (show b-r≤a-r by omega)).mpr
  rw [show a-r-(b-r)=a-b by omega]
  exact eq.symm.dvd'

/-- A particular progression with x congruent to 1 modulo 30 on which
the first and last 64 positions are all composite. -/
theorem wheel_64 (t : ℕ) (j : Fin 64) :
    let x := wheelY+t*wheelD
    x ≡ 1 [MOD 30] ∧ ¬(x^2-(j.val+1)).Prime ∧ ¬(x*(x-1)+(j.val+1)).Prime := by
  intro x
  have xy : x ≡ wheelY [MOD wheelD] := by
    change wheelY+t*wheelD ≡ wheelY [MOD wheelD]
    simpa using ((dvd_mul_left wheelD t).modEq_zero_nat.add_left wheelY)
  have one : x ≡ 1 [MOD 30] := (xy.of_dvd (by decide : 30∣wheelD)).trans (by decide)
  have le : wheelY≤x := by dsimp only [x];omega
  have posY : 0 < wheelY := by decide
  have big1 : wheelD < wheelY^2-64 := by decide
  have big2 : wheelD < wheelY*(wheelY-1) := by decide
  have room : 64 ≤ wheelY^2 := by decide
  have sq : wheelY^2 ≤ x^2 := Nat.pow_le_pow_left le 2
  have low : wheelY*(wheelY-1) ≤ x*(x-1) := Nat.mul_le_mul le (by omega)
  have top := sub_mod sq (show j.val+1≤wheelY^2 by omega) (xy.pow 2)
  have bot := (xy.mul (sub_mod le posY xy)).add_right (j.val+1)
  have stick (v w : ℕ) (c : v≡w [MOD wheelD]) (big : wheelD<v) (non : 1<wheelD.gcd w) : ¬v.Prime := by
    intro pr
    have dv := (c.dvd_iff (Nat.gcd_dvd_left wheelD w)).mpr (Nat.gcd_dvd_right _ _)
    have sz := Nat.le_of_dvd (by decide : 0<wheelD) (Nat.gcd_dvd_left wheelD w)
    rcases pr.eq_one_or_self_of_dvd _ dv with eq|eq <;> omega
  exact ⟨one,stick _ _ top (by have := j.isLt;omega) (wheel_gcd j).1,
    stick _ _ bot (by omega) (wheel_gcd j).2⟩
private theorem digit_sound (m g : ℕ) (L : List ℕ) (v e : ℕ) (hv : v ≡ g^e [MOD m]) :
    L.foldl (fun a d => (a^16*g^d)%m) v ≡ g^(L.foldl (fun a d => a*16+d) e) [MOD m] := by
  induction L generalizing v e with
  | nil => exact hv
  | cons d L ih =>
    apply ih
    rw [pow_add,pow_mul]
    exact (Nat.mod_modEq _ _).trans ((hv.pow 16).mul_right _)

private theorem certPow (m g E r : ℕ) (L : List ℕ)
    (digits : L.foldl (fun a d => a*16+d) 0=E)
    (calcR : L.foldl (fun a d => (a^16*g^d)%m) 1=r) : (g:ZMod m)^E=(r:ℕ) := by
  have h := digit_sound m g L 1 0 (by rw [pow_zero])
  rw [digits,calcR] at h
  simpa only [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h.symm

private theorem lucas_of_list (n g : ℕ) (T : List ℕ) (fac : T.prod=n-1) (pr : ∀ q∈T,Nat.Prime q)
    (full : (g : ZMod n)^(n-1)=1) (parts : ∀ q∈T, (g : ZMod n)^((n-1)/q)≠1) : n.Prime := by
  apply lucas_primality _ g full
  intro q qp dv
  apply parts q
  exact mem_list_primes_of_dvd_prod qp.prime (fun z hz => (pr z hz).prime) (fac.symm ▸ dv)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem certPrime203989 : (203989:ℕ).Prime := by
  apply lucas_of_list 203989 2 [2,2,3,89,191] (by decide +kernel)
  · intro q h
    have uniq : q∈([2, 3, 89, 191]:List ℕ) := (show ∀ z∈([2,2,3,89,191]:List ℕ), z∈([2, 3, 89, 191]:List ℕ) by decide +kernel) q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at uniq
    rcases uniq with rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
  · exact certPow 203989 2 203988 1 [3,1,12,13,4] (by decide +kernel) (by decide +kernel)
  · intro q h
    have uniq : q∈([2, 3, 89, 191]:List ℕ) := (show ∀ z∈([2,2,3,89,191]:List ℕ), z∈([2, 3, 89, 191]:List ℕ) by decide +kernel) q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at uniq
    rcases uniq with rfl | rfl | rfl | rfl
    · change ((2 : ℕ):ZMod 203989)^101994≠1
      exact fun hbad => (show ((203988 : ℕ):ZMod 203989)≠1 by decide +kernel) ((certPow 203989 2 101994 203988 [1,8,14,6,10] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
    · change ((2 : ℕ):ZMod 203989)^67996≠1
      exact fun hbad => (show ((167578 : ℕ):ZMod 203989)≠1 by decide +kernel) ((certPow 203989 2 67996 167578 [1,0,9,9,12] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
    · change ((2 : ℕ):ZMod 203989)^2292≠1
      exact fun hbad => (show ((190027 : ℕ):ZMod 203989)≠1 by decide +kernel) ((certPow 203989 2 2292 190027 [8,15,4] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
    · change ((2 : ℕ):ZMod 203989)^1068≠1
      exact fun hbad => (show ((83480 : ℕ):ZMod 203989)≠1 by decide +kernel) ((certPow 203989 2 1068 83480 [4,2,12] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem certPrime476926283 : (476926283:ℕ).Prime := by
  apply lucas_of_list 476926283 2 [2,7,167,203989] (by decide +kernel)
  · intro q h
    have uniq : q∈([2, 7, 167, 203989]:List ℕ) := (show ∀ z∈([2,7,167,203989]:List ℕ), z∈([2, 7, 167, 203989]:List ℕ) by decide +kernel) q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at uniq
    rcases uniq with rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact certPrime203989
  · exact certPow 476926283 2 476926282 1 [1,12,6,13,5,1,4,10] (by decide +kernel) (by decide +kernel)
  · intro q h
    have uniq : q∈([2, 7, 167, 203989]:List ℕ) := (show ∀ z∈([2,7,167,203989]:List ℕ), z∈([2, 7, 167, 203989]:List ℕ) by decide +kernel) q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at uniq
    rcases uniq with rfl | rfl | rfl | rfl
    · change ((2 : ℕ):ZMod 476926283)^238463141≠1
      exact fun hbad => (show ((476926282 : ℕ):ZMod 476926283)≠1 by decide +kernel) ((certPow 476926283 2 238463141 476926282 [14,3,6,10,8,10,5] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
    · change ((2 : ℕ):ZMod 476926283)^68132326≠1
      exact fun hbad => (show ((237387485 : ℕ):ZMod 476926283)≠1 by decide +kernel) ((certPow 476926283 2 68132326 237387485 [4,0,15,9,13,14,6] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
    · change ((2 : ℕ):ZMod 476926283)^2855846≠1
      exact fun hbad => (show ((217966586 : ℕ):ZMod 476926283)≠1 by decide +kernel) ((certPow 476926283 2 2855846 217966586 [2,11,9,3,10,6] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
    · change ((2 : ℕ):ZMod 476926283)^2338≠1
      exact fun hbad => (show ((305010093 : ℕ):ZMod 476926283)≠1 by decide +kernel) ((certPow 476926283 2 2338 305010093 [9,2,2] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem certPrime2425681 : (2425681:ℕ).Prime := by
  apply lucas_of_list 2425681 13 [2,2,2,2,3,3,3,5,1123] (by decide +kernel)
  · intro q h
    have uniq : q∈([2, 3, 5, 1123]:List ℕ) := (show ∀ z∈([2,2,2,2,3,3,3,5,1123]:List ℕ), z∈([2, 3, 5, 1123]:List ℕ) by decide +kernel) q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at uniq
    rcases uniq with rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
  · exact certPow 2425681 13 2425680 1 [2,5,0,3,5,0] (by decide +kernel) (by decide +kernel)
  · intro q h
    have uniq : q∈([2, 3, 5, 1123]:List ℕ) := (show ∀ z∈([2,2,2,2,3,3,3,5,1123]:List ℕ), z∈([2, 3, 5, 1123]:List ℕ) by decide +kernel) q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at uniq
    rcases uniq with rfl | rfl | rfl | rfl
    · change ((13 : ℕ):ZMod 2425681)^1212840≠1
      exact fun hbad => (show ((2425680 : ℕ):ZMod 2425681)≠1 by decide +kernel) ((certPow 2425681 13 1212840 2425680 [1,2,8,1,10,8] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
    · change ((13 : ℕ):ZMod 2425681)^808560≠1
      exact fun hbad => (show ((659916 : ℕ):ZMod 2425681)≠1 by decide +kernel) ((certPow 2425681 13 808560 659916 [12,5,6,7,0] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
    · change ((13 : ℕ):ZMod 2425681)^485136≠1
      exact fun hbad => (show ((2088467 : ℕ):ZMod 2425681)≠1 by decide +kernel) ((certPow 2425681 13 485136 2088467 [7,6,7,1,0] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
    · change ((13 : ℕ):ZMod 2425681)^2160≠1
      exact fun hbad => (show ((2139125 : ℕ):ZMod 2425681)≠1 by decide +kernel) ((certPow 2425681 13 2160 2139125 [8,7,0] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem certPrime10578297813761 : (10578297813761:ℕ).Prime := by
  apply lucas_of_list 10578297813761 6 [2,2,2,2,2,2,2,2,5,3407,2425681] (by decide +kernel)
  · intro q h
    have uniq : q∈([2, 5, 3407, 2425681]:List ℕ) := (show ∀ z∈([2,2,2,2,2,2,2,2,5,3407,2425681]:List ℕ), z∈([2, 5, 3407, 2425681]:List ℕ) by decide +kernel) q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at uniq
    rcases uniq with rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact certPrime2425681
  · exact certPow 10578297813761 6 10578297813760 1 [9,9,14,15,3,10,14,15,11,0,0] (by decide +kernel) (by decide +kernel)
  · intro q h
    have uniq : q∈([2, 5, 3407, 2425681]:List ℕ) := (show ∀ z∈([2,2,2,2,2,2,2,2,5,3407,2425681]:List ℕ), z∈([2, 5, 3407, 2425681]:List ℕ) by decide +kernel) q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at uniq
    rcases uniq with rfl | rfl | rfl | rfl
    · change ((6 : ℕ):ZMod 10578297813761)^5289148906880≠1
      exact fun hbad => (show ((10578297813760 : ℕ):ZMod 10578297813761)≠1 by decide +kernel) ((certPow 10578297813761 6 5289148906880 10578297813760 [4,12,15,7,9,13,7,7,13,8,0] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
    · change ((6 : ℕ):ZMod 10578297813761)^2115659562752≠1
      exact fun hbad => (show ((7788189720466 : ℕ):ZMod 10578297813761)≠1 by decide +kernel) ((certPow 10578297813761 6 2115659562752 7788189720466 [1,14,12,9,7,2,2,15,15,0,0] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
    · change ((6 : ℕ):ZMod 10578297813761)^3104871680≠1
      exact fun hbad => (show ((8070566693089 : ℕ):ZMod 10578297813761)≠1 by decide +kernel) ((certPow 10578297813761 6 3104871680 8070566693089 [11,9,1,0,9,5,0,0] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
    · change ((6 : ℕ):ZMod 10578297813761)^4360960≠1
      exact fun hbad => (show ((1190526247283 : ℕ):ZMod 10578297813761)≠1 by decide +kernel) ((certPow 10578297813761 6 4360960 1190526247283 [4,2,8,11,0,0] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem certPrime170857 : (170857:ℕ).Prime := by
  apply lucas_of_list 170857 15 [2,2,2,3,3,3,7,113] (by decide +kernel)
  · intro q h
    have uniq : q∈([2, 3, 7, 113]:List ℕ) := (show ∀ z∈([2,2,2,3,3,3,7,113]:List ℕ), z∈([2, 3, 7, 113]:List ℕ) by decide +kernel) q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at uniq
    rcases uniq with rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
  · exact certPow 170857 15 170856 1 [2,9,11,6,8] (by decide +kernel) (by decide +kernel)
  · intro q h
    have uniq : q∈([2, 3, 7, 113]:List ℕ) := (show ∀ z∈([2,2,2,3,3,3,7,113]:List ℕ), z∈([2, 3, 7, 113]:List ℕ) by decide +kernel) q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at uniq
    rcases uniq with rfl | rfl | rfl | rfl
    · change ((15 : ℕ):ZMod 170857)^85428≠1
      exact fun hbad => (show ((170856 : ℕ):ZMod 170857)≠1 by decide +kernel) ((certPow 170857 15 85428 170856 [1,4,13,11,4] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
    · change ((15 : ℕ):ZMod 170857)^56952≠1
      exact fun hbad => (show ((64832 : ℕ):ZMod 170857)≠1 by decide +kernel) ((certPow 170857 15 56952 64832 [13,14,7,8] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
    · change ((15 : ℕ):ZMod 170857)^24408≠1
      exact fun hbad => (show ((30723 : ℕ):ZMod 170857)≠1 by decide +kernel) ((certPow 170857 15 24408 30723 [5,15,5,8] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
    · change ((15 : ℕ):ZMod 170857)^1512≠1
      exact fun hbad => (show ((86507 : ℕ):ZMod 170857)≠1 by decide +kernel) ((certPow 170857 15 1512 86507 [5,14,8] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem certPrime159133291 : (159133291:ℕ).Prime := by
  apply lucas_of_list 159133291 2 [2,3,5,1163,4561] (by decide +kernel)
  · intro q h
    have uniq : q∈([2, 3, 5, 1163, 4561]:List ℕ) := (show ∀ z∈([2,3,5,1163,4561]:List ℕ), z∈([2, 3, 5, 1163, 4561]:List ℕ) by decide +kernel) q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at uniq
    rcases uniq with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
  · exact certPow 159133291 2 159133290 1 [9,7,12,2,14,6,10] (by decide +kernel) (by decide +kernel)
  · intro q h
    have uniq : q∈([2, 3, 5, 1163, 4561]:List ℕ) := (show ∀ z∈([2,3,5,1163,4561]:List ℕ), z∈([2, 3, 5, 1163, 4561]:List ℕ) by decide +kernel) q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at uniq
    rcases uniq with rfl | rfl | rfl | rfl | rfl
    · change ((2 : ℕ):ZMod 159133291)^79566645≠1
      exact fun hbad => (show ((159133290 : ℕ):ZMod 159133291)≠1 by decide +kernel) ((certPow 159133291 2 79566645 159133290 [4,11,14,1,7,3,5] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
    · change ((2 : ℕ):ZMod 159133291)^53044430≠1
      exact fun hbad => (show ((40277790 : ℕ):ZMod 159133291)≠1 by decide +kernel) ((certPow 159133291 2 53044430 40277790 [3,2,9,6,4,12,14] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
    · change ((2 : ℕ):ZMod 159133291)^31826658≠1
      exact fun hbad => (show ((74568156 : ℕ):ZMod 159133291)≠1 by decide +kernel) ((certPow 159133291 2 31826658 74568156 [1,14,5,10,2,14,2] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
    · change ((2 : ℕ):ZMod 159133291)^136830≠1
      exact fun hbad => (show ((13717216 : ℕ):ZMod 159133291)≠1 by decide +kernel) ((certPow 159133291 2 136830 13717216 [2,1,6,7,14] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
    · change ((2 : ℕ):ZMod 159133291)^34890≠1
      exact fun hbad => (show ((127484480 : ℕ):ZMod 159133291)≠1 by decide +kernel) ((certPow 159133291 2 34890 127484480 [8,8,4,10] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem certPrime12863566948911053 : (12863566948911053:ℕ).Prime := by
  apply lucas_of_list 12863566948911053 2 [2,2,11,139,13217,159133291] (by decide +kernel)
  · intro q h
    have uniq : q∈([2, 11, 139, 13217, 159133291]:List ℕ) := (show ∀ z∈([2,2,11,139,13217,159133291]:List ℕ), z∈([2, 11, 139, 13217, 159133291]:List ℕ) by decide +kernel) q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at uniq
    rcases uniq with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact certPrime159133291
  · exact certPow 12863566948911053 2 12863566948911052 1 [2,13,11,3,5,8,9,2,8,8,12,7,12,12] (by decide +kernel) (by decide +kernel)
  · intro q h
    have uniq : q∈([2, 11, 139, 13217, 159133291]:List ℕ) := (show ∀ z∈([2,2,11,139,13217,159133291]:List ℕ), z∈([2, 11, 139, 13217, 159133291]:List ℕ) by decide +kernel) q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at uniq
    rcases uniq with rfl | rfl | rfl | rfl | rfl
    · change ((2 : ℕ):ZMod 12863566948911053)^6431783474455526≠1
      exact fun hbad => (show ((12863566948911052 : ℕ):ZMod 12863566948911053)≠1 by decide +kernel) ((certPow 12863566948911053 2 6431783474455526 12863566948911052 [1,6,13,9,10,12,4,9,4,4,6,3,14,6] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
    · change ((2 : ℕ):ZMod 12863566948911053)^1169415177173732≠1
      exact fun hbad => (show ((5197283171099326 : ℕ):ZMod 12863566948911053)≠1 by decide +kernel) ((certPow 12863566948911053 2 1169415177173732 5197283171099326 [4,2,7,9,3,11,0,3,10,15,10,14,4] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
    · change ((2 : ℕ):ZMod 12863566948911053)^92543647114468≠1
      exact fun hbad => (show ((6334160868358149 : ℕ):ZMod 12863566948911053)≠1 by decide +kernel) ((certPow 12863566948911053 2 92543647114468 6334160868358149 [5,4,2,10,15,15,3,6,6,4,14,4] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
    · change ((2 : ℕ):ZMod 12863566948911053)^973259207756≠1
      exact fun hbad => (show ((6988625809626611 : ℕ):ZMod 12863566948911053)≠1 by decide +kernel) ((certPow 12863566948911053 2 973259207756 6988625809626611 [14,2,9,10,12,4,15,4,4,12] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
    · change ((2 : ℕ):ZMod 12863566948911053)^80835172≠1
      exact fun hbad => (show ((1849256377707023 : ℕ):ZMod 12863566948911053)≠1 by decide +kernel) ((certPow 12863566948911053 2 80835172 1849256377707023 [4,13,1,7,2,6,4] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem certPrime43956609163801915648421 : (43956609163801915648421:ℕ).Prime := by
  apply lucas_of_list 43956609163801915648421 2 [2,2,5,170857,12863566948911053] (by decide +kernel)
  · intro q h
    have uniq : q∈([2, 5, 170857, 12863566948911053]:List ℕ) := (show ∀ z∈([2,2,5,170857,12863566948911053]:List ℕ), z∈([2, 5, 170857, 12863566948911053]:List ℕ) by decide +kernel) q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at uniq
    rcases uniq with rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact certPrime170857
    · exact certPrime12863566948911053
  · exact certPow 43956609163801915648421 2 43956609163801915648420 1 [9,4,14,14,4,7,14,10,6,6,1,9,5,8,5,6,9,10,4] (by decide +kernel) (by decide +kernel)
  · intro q h
    have uniq : q∈([2, 5, 170857, 12863566948911053]:List ℕ) := (show ∀ z∈([2,2,5,170857,12863566948911053]:List ℕ), z∈([2, 5, 170857, 12863566948911053]:List ℕ) by decide +kernel) q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at uniq
    rcases uniq with rfl | rfl | rfl | rfl
    · change ((2 : ℕ):ZMod 43956609163801915648421)^21978304581900957824210≠1
      exact fun hbad => (show ((43956609163801915648420 : ℕ):ZMod 43956609163801915648421)≠1 by decide +kernel) ((certPow 43956609163801915648421 2 21978304581900957824210 43956609163801915648420 [4,10,7,7,2,3,15,5,3,3,0,12,10,12,2,11,4,13,2] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
    · change ((2 : ℕ):ZMod 43956609163801915648421)^8791321832760383129684≠1
      exact fun hbad => (show ((15670565840950977959149 : ℕ):ZMod 43956609163801915648421)≠1 by decide +kernel) ((certPow 43956609163801915648421 2 8791321832760383129684 15670565840950977959149 [1,13,12,9,4,1,9,5,4,7,9,14,10,11,4,4,8,5,4] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
    · change ((2 : ℕ):ZMod 43956609163801915648421)^257271338978221060≠1
      exact fun hbad => (show ((8625627469332628764583 : ℕ):ZMod 43956609163801915648421)≠1 by decide +kernel) ((certPow 43956609163801915648421 2 257271338978221060 8625627469332628764583 [3,9,2,0,2,14,11,7,2,10,15,9,12,0,4] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
    · change ((2 : ℕ):ZMod 43956609163801915648421)^3417140≠1
      exact fun hbad => (show ((36532701700431597202777 : ℕ):ZMod 43956609163801915648421)≠1 by decide +kernel) ((certPow 43956609163801915648421 2 3417140 36532701700431597202777 [3,4,2,4,3,4] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem certPrime1058830198710843815815743543807967443087837716124281190073 : (1058830198710843815815743543807967443087837716124281190073:ℕ).Prime := by
  apply lucas_of_list 1058830198710843815815743543807967443087837716124281190073 5 [2,2,2,3,3,23,31,4523,20563,476926283,10578297813761,43956609163801915648421] (by decide +kernel)
  · intro q h
    have uniq : q∈([2, 3, 23, 31, 4523, 20563, 476926283, 10578297813761, 43956609163801915648421]:List ℕ) := (show ∀ z∈([2,2,2,3,3,23,31,4523,20563,476926283,10578297813761,43956609163801915648421]:List ℕ), z∈([2, 3, 23, 31, 4523, 20563, 476926283, 10578297813761, 43956609163801915648421]:List ℕ) by decide +kernel) q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at uniq
    rcases uniq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact certPrime476926283
    · exact certPrime10578297813761
    · exact certPrime43956609163801915648421
  · exact certPow 1058830198710843815815743543807967443087837716124281190073 5 1058830198710843815815743543807967443087837716124281190072 1 [2,11,2,14,11,3,15,13,3,5,4,7,14,2,0,10,11,5,10,6,8,13,4,9,13,11,7,15,10,9,9,13,10,7,7,11,7,11,12,4,12,11,4,1,11,6,11,8] (by decide +kernel) (by decide +kernel)
  · intro q h
    have uniq : q∈([2, 3, 23, 31, 4523, 20563, 476926283, 10578297813761, 43956609163801915648421]:List ℕ) := (show ∀ z∈([2,2,2,3,3,23,31,4523,20563,476926283,10578297813761,43956609163801915648421]:List ℕ), z∈([2, 3, 23, 31, 4523, 20563, 476926283, 10578297813761, 43956609163801915648421]:List ℕ) by decide +kernel) q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at uniq
    rcases uniq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change ((5 : ℕ):ZMod 1058830198710843815815743543807967443087837716124281190073)^529415099355421907907871771903983721543918858062140595036≠1
      exact fun hbad => (show ((1058830198710843815815743543807967443087837716124281190072 : ℕ):ZMod 1058830198710843815815743543807967443087837716124281190073)≠1 by decide +kernel) ((certPow 1058830198710843815815743543807967443087837716124281190073 5 529415099355421907907871771903983721543918858062140595036 1058830198710843815815743543807967443087837716124281190072 [1,5,9,7,5,9,15,14,9,10,10,3,15,1,0,5,5,10,13,3,4,6,10,4,14,13,11,15,13,4,12,14,13,3,11,13,11,13,14,2,6,5,10,0,13,11,5,12] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
    · change ((5 : ℕ):ZMod 1058830198710843815815743543807967443087837716124281190073)^352943399570281271938581181269322481029279238708093730024≠1
      exact fun hbad => (show ((1014252798962923910210078839853586795801229047973129148641 : ℕ):ZMod 1058830198710843815815743543807967443087837716124281190073)≠1 by decide +kernel) ((certPow 1058830198710843815815743543807967443087837716124281190073 5 352943399570281271938581181269322481029279238708093730024 1014252798962923910210078839853586795801229047973129148641 [14,6,4,14,6,10,9,11,12,6,13,4,11,5,8,14,7,3,7,8,4,6,13,15,3,13,5,3,8,8,9,14,2,7,14,7,14,9,6,14,14,6,11,3,12,14,8] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
    · change ((5 : ℕ):ZMod 1058830198710843815815743543807967443087837716124281190073)^46036095596123644165901893209042062742949465918447008264≠1
      exact fun hbad => (show ((616801358583334772580496723461262560500169010063678125712 : ℕ):ZMod 1058830198710843815815743543807967443087837716124281190073)≠1 by decide +kernel) ((certPow 1058830198710843815815743543807967443087837716124281190073 5 46036095596123644165901893209042062742949465918447008264 616801358583334772580496723461262560500169010063678125712 [1,14,0,10,3,10,6,13,5,12,11,7,9,2,1,13,11,6,0,4,8,14,12,15,3,4,8,5,5,4,9,10,3,1,11,10,1,3,5,1,3,15,7,11,10,0,8] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
    · change ((5 : ℕ):ZMod 1058830198710843815815743543807967443087837716124281190073)^34155812861640123090830436897031207841543152133041328712≠1
      exact fun hbad => (show ((888476430034331073633958912236750754911683411766440961468 : ℕ):ZMod 1058830198710843815815743543807967443087837716124281190073)≠1 by decide +kernel) ((certPow 1058830198710843815815743543807967443087837716124281190073 5 34155812861640123090830436897031207841543152133041328712 888476430034331073633958912236750754911683411766440961468 [1,6,4,9,10,7,3,8,5,13,9,0,7,4,10,10,11,0,5,5,15,6,5,7,10,11,1,8,9,9,9,11,11,1,4,7,15,13,13,0,14,13,0,9,2,4,8] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
    · change ((5 : ℕ):ZMod 1058830198710843815815743543807967443087837716124281190073)^234099093236976302413385705020554376097244686297652264≠1
      exact fun hbad => (show ((460256633128738332889042141787705037086932665768352754721 : ℕ):ZMod 1058830198710843815815743543807967443087837716124281190073)≠1 by decide +kernel) ((certPow 1058830198710843815815743543807967443087837716124281190073 5 234099093236976302413385705020554376097244686297652264 460256633128738332889042141787705037086932665768352754721 [2,7,1,11,1,1,9,7,11,4,10,3,2,0,9,5,2,8,15,1,13,7,2,11,8,2,5,9,0,2,3,2,15,7,5,3,0,4,4,3,0,13,12,2,8] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
    · change ((5 : ℕ):ZMod 1058830198710843815815743543807967443087837716124281190073)^51492009858038409561627366814568275207306215830583144≠1
      exact fun hbad => (show ((699837754678640197394230437452286445947550082895504729894 : ℕ):ZMod 1058830198710843815815743543807967443087837716124281190073)≠1 by decide +kernel) ((certPow 1058830198710843815815743543807967443087837716124281190073 5 51492009858038409561627366814568275207306215830583144 699837754678640197394230437452286445947550082895504729894 [8,9,10,0,4,3,4,10,13,9,10,4,3,8,15,3,15,11,5,9,12,10,2,10,9,8,9,10,3,1,15,14,3,9,12,8,12,11,11,11,15,7,6,8] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
    · change ((5 : ℕ):ZMod 1058830198710843815815743543807967443087837716124281190073)^2220112911476601963276038497983067632881616038184≠1
      exact fun hbad => (show ((963035923155478821950807068797714639671310836419372397635 : ℕ):ZMod 1058830198710843815815743543807967443087837716124281190073)≠1 by decide +kernel) ((certPow 1058830198710843815815743543807967443087837716124281190073 5 2220112911476601963276038497983067632881616038184 963035923155478821950807068797714639671310836419372397635 [1,8,4,14,1,4,14,5,8,1,2,2,7,10,1,1,13,11,10,8,13,13,3,12,10,8,6,7,0,6,3,9,5,1,7,7,8,2,9,2,8] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
    · change ((5 : ℕ):ZMod 1058830198710843815815743543807967443087837716124281190073)^100094572619561003661474209245878939960954552≠1
      exact fun hbad => (show ((548217212574222843779719201832195044627252263650281755686 : ℕ):ZMod 1058830198710843815815743543807967443087837716124281190073)≠1 by decide +kernel) ((certPow 1058830198710843815815743543807967443087837716124281190073 5 100094572619561003661474209245878939960954552 548217212574222843779719201832195044627252263650281755686 [4,7,13,0,7,8,2,15,11,13,13,9,3,2,3,13,15,1,3,5,14,14,2,12,1,12,15,2,13,6,4,0,3,4,14,11,8] (by decide +kernel) (by decide +kernel)).symm.trans hbad)
    · change ((5 : ℕ):ZMod 1058830198710843815815743543807967443087837716124281190073)^24088077284696155981806918723628632≠1
      exact fun hbad => (show ((416365307024386753891569907042263294123716019149970298210 : ℕ):ZMod 1058830198710843815815743543807967443087837716124281190073)≠1 by decide +kernel) ((certPow 1058830198710843815815743543807967443087837716124281190073 5 24088077284696155981806918723628632 416365307024386753891569907042263294123716019149970298210 [4,10,3,10,2,4,7,7,11,9,4,6,3,2,6,7,3,6,0,5,2,13,5,1,6,14,14,5,8] (by decide +kernel) (by decide +kernel)).symm.trans hbad)

theorem tested_wheel_square : ∃ p∈Ioo (32539671152469316493225316751*(32539671152469316493225316751-1)) (32539671152469316493225316751^2), Nat.Prime p :=
  ⟨1058830198710843815815743543807967443087837716124281190073,Finset.mem_Ioo.mpr ⟨by decide +kernel,by decide +kernel⟩,certPrime1058830198710843815815743543807967443087837716124281190073⟩

/-- The gap begins in the lower half of the interval between its two
bounding squares. Only the next square can be the first missed square. -/
def H1 : Prop := ∀ p q : ℕ, gap p q → p ≤ p.sqrt*(p.sqrt+1) →
    q < (max 1000001 (p.sqrt+1))^2

/-- When the gap begins in the upper half, the first candidate is one
square later. This is a different allowable gap length at the same scale. -/
def H2 : Prop := ∀ p q : ℕ, gap p q → p.sqrt*(p.sqrt+1) < p →
    q < (max 1000001 (p.sqrt+2))^2

theorem necessary (orig : OMA.R_Oppermann_oppermann_conjecture_parts_i_R1_H2_R1.H2)
    {p q : ℕ} (g : gap p q) : q < (max 1000001 (first p))^2 := by
  let x := max 1000001 (first p)
  have large : 1000000 < x := (show 1000001 ≤ x from le_max_left _ _)
  have lo : first p ≤ x := le_max_right _ _
  by_contra h
  have hi : x ≤ q.sqrt := Nat.le_sqrt.mpr (by simpa [pow_two,x] using (le_of_not_gt h))
  exact ((failure_iff x (by omega)).mpr ⟨p,q,g,lo,hi⟩) (orig x large)

theorem exact_converse (orig : OMA.R_Oppermann_oppermann_conjecture_parts_i_R1_H2_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro p q g h;simpa only [first,if_pos h] using necessary orig g
  · intro p q g h;simpa only [first,if_neg (not_le_of_gt h)] using necessary orig g

theorem main : H1 → H2 → OMA.R_Oppermann_oppermann_conjecture_parts_i_R1_H2_R1.H2 := by
  intro lower upper x big
  by_contra fail
  obtain ⟨p,q,g,lo,hi⟩ := (failure_iff x (by omega)).mp fail
  have bound : q < (max 1000001 (first p))^2 := by
    by_cases h : p≤p.sqrt*(p.sqrt+1)
    · simpa only [first,if_pos h] using lower p q g h
    · simpa only [first,if_neg h] using upper p q g (lt_of_not_ge h)
  have le : max 1000001 (first p) ≤ x := max_le big lo
  exact (not_lt_of_ge ((Nat.pow_le_pow_left le 2).trans (by simpa [pow_two] using Nat.le_sqrt.mp hi))) bound

end OMA.R_Oppermann_oppermann_conjecture_parts_i_R1_H2_R1_H2_R1

