import OMAStatements.S_oeis_a141399

/-!
# OEIS A141399. Separating smooth neighbors from primorial multiples

Credit: @para1lel

For the primorial side we prove the four required lower bounds by CRT.
Generate half the local choices on each side and sweep their sorted union.
At order 22 this compares 4096 residues instead of 4194304 pairs. Only
selected high bits are sorted. The gap check itself uses the full integers.

For the smooth side use Størmer descent, as in D. H. Lehmer, *On a problem
of Størmer* (1964), §1. See also the square-divisibility argument in
Erdos1052.erdos_1052.R3.H2.R14.H3.R1.H1.R2.H2.R1.H3. Here a second-order
expansion shows that at primes at least five the coefficient needs only
one copy of the prime. Thus it suffices to check the fundamental solutions
for divisors of 6 P², with P the primorial, in place of all powers of units.

The first two hypotheses concern just four finite lists of coefficients,
one fundamental solution per nonsquare coefficient. The third is a uniform
upper bound from order 30 onward. None requires finding the first positive
solution of the simultaneous primorial congruences.
-/

namespace OMA.R_oeis_a141399_R1
open OMA.S_oeis_a141399

/-- The fold chooses a subset of a list of CRT digits. Each digit is −1 at
its own prime and 0 at every other prime. The factor q is the omitted product. -/
private lemma choose_digits {P j : ℕ} (pos : 0 < P) (hj : P ∣ j * (j + 1))
    (l : List (ℕ × ℕ)) (q : ℕ) (eq : q * (l.map Prod.fst).prod = P)
    (ok : ∀ v ∈ l, v.1.Prime ∧ v.1 ∣ v.2+1 ∧ P / v.1 ∣ v.2 ∧ v.1.Coprime (P / v.1)) :
    ∃ x ∈ l.foldr (fun c (s : List ℕ) => s ++ s.map (fun x => (x + c.2) % P)) [0],
      x < P ∧ q ∣ x ∧ j ≡ x [MOD (l.map Prod.fst).prod] := by
  induction l generalizing q with
  | nil => exact ⟨0, by simp, pos, dvd_zero _, Nat.modEq_one⟩
  | cons v l ih =>
    let d := (l.map Prod.fst).prod
    obtain ⟨pr,h1,h2,co⟩ := ok v (by simp)
    simp only [List.map_cons, List.prod_cons] at eq ⊢
    have he : P = v.1 * (q*d) := by rw [← eq]; dsimp [d]; ring
    have he' : P / v.1 = q*d := by rw [he, Nat.mul_div_cancel_left _ pr.pos]
    rw [he'] at h2 co
    have hr : v.1.Coprime d := co.of_dvd_right (dvd_mul_left _ _)
    obtain ⟨x,hx,bx,dx,mx⟩ := ih (q*v.1) (by rw [mul_assoc, eq]) (fun u h => ok u (by simp [h]))
    have gx : q ∣ x := (dvd_mul_right _ _).trans dx
    have zx := Nat.modEq_zero_iff_dvd.mpr ((dvd_mul_left v.1 q).trans dx)
    have vp : v.1 ∣ P := ⟨_,he⟩
    have dp : d ∣ P := by rw [he]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    have qp : q ∣ P := ⟨_,eq.symm⟩
    rcases pr.dvd_mul.mp (vp.trans hj) with h|h
    · exact ⟨x, List.mem_append_left _ hx, bx, gx,
        (Nat.modEq_and_modEq_iff_modEq_mul hr).mp
          ⟨(Nat.modEq_zero_iff_dvd.mpr h).trans zx.symm, mx⟩⟩
    · have mv : j ≡ v.2 [MOD v.1] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
        ((Nat.modEq_zero_iff_dvd.mpr h).trans (Nat.modEq_zero_iff_dvd.mpr h1).symm)
      have vv : j ≡ x + v.2 [MOD v.1] := by exact mv.trans (by simpa using zx.symm.add_right v.2)
      have vd : j ≡ x + v.2 [MOD d] := by
        have z := Nat.modEq_zero_iff_dvd.mpr ((dvd_mul_left d q).trans h2)
        simpa using mx.add z.symm
      have dv : q ∣ x + v.2 := dvd_add gx ((dvd_mul_right _ _).trans h2)
      have red := Nat.mod_modEq (x + v.2) P
      refine ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨x,hx,rfl⟩),
        Nat.mod_lt _ pos, (red.dvd_iff qp).mpr dv, ?_⟩
      exact (Nat.modEq_and_modEq_iff_modEq_mul hr).mp
        ⟨vv.trans (red.symm.of_dvd vp),vd.trans (red.symm.of_dvd dp)⟩

private lemma add_zero_digit (P : ℕ) (l : List (ℕ × ℕ)) :
    0 ∈ l.foldr (fun c (s : List ℕ) => s ++ s.map (fun x => (x + c.2) % P)) [0] := by
  induction l with
  | nil => simp
  | cons v l ih => exact List.mem_append_left _ ih

private lemma keep (x base : ℕ) (ks l : List ℕ) (h : x ∈ l) :
    x ∈ ks.foldl (fun (s : List ℕ) k =>
      s.filter (fun y => !((y+1).testBit (k+base))) ++ s.filter (fun y => (y+1).testBit (k+base))) l := by
  induction ks generalizing l with
  | nil => exact h
  | cons k ks ih =>
    apply ih
    by_cases e : (x+1).testBit (k+base) = true <;> simp [h,e]

private lemma gaps (l : List ℕ) (K : ℕ)
    (ok : (l.zip l.tail).all (fun t => ((t.1+1)/2 == (t.2+1)/2) ||
      decide ((t.1+1)/2 + K ≤ (t.2+1)/2)) = true) :
    ∀ x ∈ l, ∀ y ∈ l, y ≤ x → y + (2*K-1) ≤ x ∨ x ≤ y+1 := by
  let R := fun a b : ℕ => (a+1)/2 = (b+1)/2 ∨ (a+1)/2 + K ≤ (b+1)/2
  letI : Trans R R R := ⟨by unfold R; intros; omega⟩
  have chain : l.IsChain R := by
    induction l with
    | nil => simp
    | cons a t ih =>
      cases t with
      | nil => simp
      | cons b t =>
        rw [List.isChain_cons_cons]
        change (_ :: ((b::t).zip t)).all _ = true at ok
        rw [List.all_cons, Bool.and_eq_true] at ok
        exact ⟨by simpa [R] using ok.1, ih ok.2⟩
  let S := fun a b : ℕ => R a b ∨ R b a
  letI : Std.Symm S := ⟨fun _ _ h => Or.symm h⟩
  have all : l.Pairwise S := (List.isChain_iff_pairwise.mp chain).imp (fun h => Or.inl h)
  intro x hx y hy le
  by_cases eq : x = y
  · omega
  have cut := all.forall hx hy eq
  unfold S R at cut
  omega

/-- The two lists are residues of half the choices of local roots, with
one side reflected. Their difference is j modulo P. A sweep need only compare
neighbors. Rounding in pairs also absorbs the unavoidable root −1. -/
private lemma cutoff (a b : List (ℕ × ℕ)) (P K base width : ℕ)
    (positive : 6 < P ∧ 2*K ≤ P)
    (mul : (a.map Prod.fst).prod * (b.map Prod.fst).prod = P)
    (cp : (a.map Prod.fst).prod.Coprime (b.map Prod.fst).prod)
    (ok : ∀ v ∈ a ++ b, v.1.Prime ∧ v.1 ∣ v.2+1 ∧ P / v.1 ∣ v.2 ∧ v.1.Coprime (P / v.1))
    (scan :
      let f := fun (c : ℕ × ℕ) (s : List ℕ) => s ++ s.map (fun x => (x + c.2) % P)
      let z := a.foldr f [0] ++ (b.foldr f [0]).map (fun x => P-x)
      let l := (List.range width).foldl (fun (s : List ℕ) k =>
        s.filter (fun x => !((x+1).testBit (k+base))) ++ s.filter (fun x => (x+1).testBit (k+base))) z
      (l.zip l.tail).all (fun t => ((t.1+1)/2 == (t.2+1)/2) ||
        decide ((t.1+1)/2 + K ≤ (t.2+1)/2)) = true)
    (j : ℕ) (hj : 1 ≤ j) (hd : P ∣ j * (j+1)) : 2*K-1 ≤ j := by
  have pos : 0 < P := by omega
  obtain ⟨x,xa,xp,xb,xj⟩ := choose_digits pos hd a (b.map Prod.fst).prod
    ((mul_comm _ _).trans mul) (fun v hv => ok v (List.mem_append_left _ hv))
  obtain ⟨y,yb,yp,ya,yj⟩ := choose_digits pos hd b (a.map Prod.fst).prod
    mul (fun v hv => ok v (List.mem_append_right _ hv))
  have eq : j ≡ x+y [MOD P] := by
    rw [← mul]
    exact (Nat.modEq_and_modEq_iff_modEq_mul cp).mp ⟨
      by simpa using xj.add (Nat.modEq_zero_iff_dvd.mpr ya).symm,
      by simpa using (Nat.modEq_zero_iff_dvd.mpr xb).symm.add yj⟩
  let f := fun (c : ℕ × ℕ) (s : List ℕ) => s ++ s.map (fun x => (x + c.2) % P)
  let z := a.foldr f [0] ++ (b.foldr f [0]).map (fun x => P-x)
  have bound : ∀ u ∈ z, ∀ v ∈ z, v ≤ u → v+(2*K-1) ≤ u ∨ u ≤ v+1 := by
    intro u hu v hv
    exact gaps _ K scan u (keep u base (List.range width) z hu) v (keep v base (List.range width) z hv)
  have hx : x ∈ z := List.mem_append_left _ xa
  have hy : P-y ∈ z := List.mem_append_right _ (List.mem_map.mpr ⟨y,yb,rfl⟩)
  have h0 : 0 ∈ z := List.mem_append_left _ (add_zero_digit P a)
  have hP : P ∈ z := List.mem_append_right _ (List.mem_map.mpr ⟨0,add_zero_digit P b,rfl⟩)
  have j3 : 3 ≤ j := by
    have h := Nat.le_of_dvd (show 0 < j*(j+1) by positivity) hd
    by_contra! small
    have := Nat.mul_le_mul (show j ≤ 2 by omega) (show j+1 ≤ 3 by omega)
    omega
  by_contra! contra
  change j % P = (x+y) % P at eq
  rw [Nat.mod_eq_of_lt (by omega : j < P), Nat.add_mod_eq_sub,
    Nat.mod_eq_of_lt xp, Nat.mod_eq_of_lt yp] at eq
  split at eq
  · have := bound x hx 0 h0 (by omega)
    have := bound P hP (P-y) hy (by omega)
    omega
  · have := bound x hx (P-y) hy (by omega)
    omega
private lemma nth_of_count (i p : ℕ) (h : p.Prime) (e : Nat.count Nat.Prime p = i) :
    Nat.nth Nat.Prime i = p := by rw [← e,Nat.nth_count h]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private lemma endpoints :
    S_oeis_a141399.primorial 14 = 13082761331670030 ∧
    S_oeis_a141399.primorial 15 = 614889782588491410 ∧
    S_oeis_a141399.primorial 17 = 1922760350154212639070 ∧
    S_oeis_a141399.primorial 22 = 3217644767340672907899084554130 := by
  have aux (r : ℕ) : S_oeis_a141399.primorial (r+1) = S_oeis_a141399.primorial r * Nat.nth Nat.Prime r :=
    Finset.prod_range_succ _ _
  have h0 : S_oeis_a141399.primorial 0 = 1 := by simp [S_oeis_a141399.primorial]
  have h1 : S_oeis_a141399.primorial 1 = 2 := by
    rw [aux 0,h0,nth_of_count 0 2 (by decide) (by decide +kernel)]
  have h2 : S_oeis_a141399.primorial 2 = 6 := by
    rw [aux 1,h1,nth_of_count 1 3 (by decide) (by decide +kernel)]
  have h3 : S_oeis_a141399.primorial 3 = 30 := by
    rw [aux 2,h2,nth_of_count 2 5 (by decide) (by decide +kernel)]
  have h4 : S_oeis_a141399.primorial 4 = 210 := by
    rw [aux 3,h3,nth_of_count 3 7 (by decide) (by decide +kernel)]
  have h5 : S_oeis_a141399.primorial 5 = 2310 := by
    rw [aux 4,h4,nth_of_count 4 11 (by decide) (by decide +kernel)]
  have h6 : S_oeis_a141399.primorial 6 = 30030 := by
    rw [aux 5,h5,nth_of_count 5 13 (by decide) (by decide +kernel)]
  have h7 : S_oeis_a141399.primorial 7 = 510510 := by
    rw [aux 6,h6,nth_of_count 6 17 (by decide) (by decide +kernel)]
  have h8 : S_oeis_a141399.primorial 8 = 9699690 := by
    rw [aux 7,h7,nth_of_count 7 19 (by decide) (by decide +kernel)]
  have h9 : S_oeis_a141399.primorial 9 = 223092870 := by
    rw [aux 8,h8,nth_of_count 8 23 (by decide) (by decide +kernel)]
  have h10 : S_oeis_a141399.primorial 10 = 6469693230 := by
    rw [aux 9,h9,nth_of_count 9 29 (by decide) (by decide +kernel)]
  have h11 : S_oeis_a141399.primorial 11 = 200560490130 := by
    rw [aux 10,h10,nth_of_count 10 31 (by decide) (by decide +kernel)]
  have h12 : S_oeis_a141399.primorial 12 = 7420738134810 := by
    rw [aux 11,h11,nth_of_count 11 37 (by decide) (by decide +kernel)]
  have h13 : S_oeis_a141399.primorial 13 = 304250263527210 := by
    rw [aux 12,h12,nth_of_count 12 41 (by decide) (by decide +kernel)]
  have h14 : S_oeis_a141399.primorial 14 = 13082761331670030 := by
    rw [aux 13,h13,nth_of_count 13 43 (by decide) (by decide +kernel)]
  have h15 : S_oeis_a141399.primorial 15 = 614889782588491410 := by
    rw [aux 14,h14,nth_of_count 14 47 (by decide) (by decide +kernel)]
  have h16 : S_oeis_a141399.primorial 16 = 32589158477190044730 := by
    rw [aux 15,h15,nth_of_count 15 53 (by decide) (by decide +kernel)]
  have h17 : S_oeis_a141399.primorial 17 = 1922760350154212639070 := by
    rw [aux 16,h16,nth_of_count 16 59 (by decide) (by decide +kernel)]
  have h18 : S_oeis_a141399.primorial 18 = 117288381359406970983270 := by
    rw [aux 17,h17,nth_of_count 17 61 (by decide) (by decide +kernel)]
  have h19 : S_oeis_a141399.primorial 19 = 7858321551080267055879090 := by
    rw [aux 18,h18,nth_of_count 18 67 (by decide) (by decide +kernel)]
  have h20 : S_oeis_a141399.primorial 20 = 557940830126698960967415390 := by
    rw [aux 19,h19,nth_of_count 19 71 (by decide) (by decide +kernel)]
  have h21 : S_oeis_a141399.primorial 21 = 40729680599249024150621323470 := by
    rw [aux 20,h20,nth_of_count 20 73 (by decide) (by decide +kernel)]
  have h22 : S_oeis_a141399.primorial 22 = 3217644767340672907899084554130 := by
    rw [aux 21,h21,nth_of_count 21 79 (by decide) (by decide +kernel)]
  exact ⟨h14,h15,h17,h22⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma crt_14 (j : ℕ) (hj : 1 ≤ j) (hd : 13082761331670030 ∣ j * (j+1)) :
    715041747420 ≤ j := by
  have h : 715041747419 ≤ j := cutoff [(2,6541380665835015),(5,10466209065336024),(11,7136051635456380),(17,9234890351767080),(23,6825788520871320),(31,10128589418067120),(41,5424559576546110)]
    [(3,4360920443890010),(7,7475863618097160),(13,12076395075387720),(19,688566385877370),(29,4962426712012770),(37,7778939170182180),(43,11561510014033980)]
    13082761331670030 357520873710 40 14
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) j hj hd
  by_contra! lo
  have e : j = 715041747419 := by omega
  rw [e] at hd
  exact (by decide : ¬ 13082761331670030 ∣ 715041747419 * (715041747419+1)) hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma crt_15 (j : ℕ) (hj : 1 ≤ j) (hd : 614889782588491410 ∣ j * (j+1)) :
    51913478860880 ≤ j := by
  have h : 51913478860879 ≤ j := cutoff [(2,307444891294245705),(3,409926521725660940),(5,245955913035396564),(7,439206987563208150),(11,111798142288816620),(13,378393712362148560),(17,506379820955228220)]
    [(19,550164542316018630),(23,320812060480952040),(29,593686686637164120),(31,337197622709817870),(37,282516927135252810),(41,554900535506687370),(43,443292633959144970),(47,52331045326680120)]
    614889782588491410 25956739430440 46 14
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) j hj hd
  by_contra! lo
  have e : j = 51913478860879 := by omega
  rw [e] at hd
  exact (by decide : ¬ 614889782588491410 ∣ 51913478860879 * (51913478860879+1)) hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma crt_17 (j : ℕ) (hj : 1 ≤ j) (hd : 1922760350154212639070 ∣ j * (j+1)) :
    9314160363311804 ≤ j := by
  have h : 9314160363311803 ≤ j := cutoff [(2,961380175077106319535),(3,1281840233436141759380),(5,384552070030842527814),(7,274680050022030377010),(11,1398371163748518282960),(13,443713926958664455170),(17,339310650027213995130),(19,505989565830055957650)]
    [(23,919581037030275609990),(29,397812486238802614980),(31,1178466021062259359430),(37,1766860862303871073740),(41,1031725065936406781940),(43,44715356980330526490),(47,1390933019260494249540),(53,1269747401045234761650),(59,1792403716245452460150)]
    1922760350154212639070 4657080181655902 52 19
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) j hj hd
  by_contra! lo
  have e : j = 9314160363311803 := by omega
  rw [e] at hd
  exact (by decide : ¬ 1922760350154212639070 ∣ 9314160363311803 * (9314160363311803+1)) hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma crt_22 (j : ℕ) (hj : 1 ≤ j) (hd : 3217644767340672907899084554130 ∣ j * (j+1)) :
    286495021083846822067820 ≤ j := by
  have h : 286495021083846822067819 ≤ j := cutoff [(2,1608822383670336453949542277065),(3,1072548255780224302633028184710),(5,2574115813872538326319267643304),(7,459663538191524701128440650590),(11,1170052642669335602872394383320),(13,1732577951644977719637968606070),(17,2649825102515848277093363750460),(19,3048295042743795386430711682860),(23,1818668781540380339247308661030),(29,1553345749750669679675420129580),(31,2387284827381789576828353056290)]
    [(37,869633720902884569702455284900),(41,706312266001611126124189292370),(43,149657896155380135251120211820),(47,2464578970729026057114192424440),(53,2306990587904633405663494585980),(59,272681759944124822703312250350),(61,210993099497749043140923577320),(67,2161104694482541505305355297550),(71,997016688471757802447603664660),(73,2776871511540580728734826396030),(79,2403051155355692424886658084730)]
    3217644767340672907899084554130 143247510541923411033910 79 23
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) j hj hd
  by_contra! lo
  have e : j = 286495021083846822067819 := by omega
  rw [e] at hd
  exact (by decide : ¬ 3217644767340672907899084554130 ∣ 286495021083846822067819 * (286495021083846822067819+1)) hd

open Pell

/-- The quotient of Pell second coordinates. Modulo any divisor
of D the first coordinate is a pure power, hence the quotient has the
same residue as a formal derivative. -/
private lemma multiplier {D : ℤ} (v : Solution₁ D) (hv : 1 < v.x) (n : ℕ) :
    ∃ c : ℤ, (v^(n+1)).y = v.y*c ∧ (n : ℤ)+1 ≤ c ∧
      (0 < n → (n : ℤ)+1 < c) ∧
      ∀ t : ℤ, t ∣ D → (v^(n+1)).x ≡ v.x^(n+1) [ZMOD t] ∧
        c ≡ ((n : ℤ)+1)*v.x^n [ZMOD t] := by
  induction n with
  | zero => exact ⟨1,by simp,by simp,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨c,m,hc,_,h⟩ := ih
    have hx := Solution₁.x_pow_pos (zero_lt_one.trans hv) (n+1)
    have hc' : c < v.x*c := lt_mul_of_one_lt_left (by omega) hv
    refine ⟨(v^(n+1)).x + v.x*c, ?_, by omega, by omega, ?_⟩
    · rw [pow_succ v (n+1), Solution₁.y_mul, m]
      ring
    intro t ht
    obtain ⟨a,b⟩ := h t ht
    constructor
    · rw [pow_succ v (n+1),Solution₁.x_mul,pow_succ v.x (n+1)]
      have z : D*((v^(n+1)).y*v.y) ≡ 0 [ZMOD t] :=
        Int.modEq_zero_iff_dvd.mpr (ht.trans (dvd_mul_right _ _))
      simpa using (a.mul_right v.x).add z
    · refine (a.add (b.mul_left v.x)).trans ?_
      unfold Int.ModEq
      congr 1
      push_cast
      rw [pow_succ]
      ring


/-- Keeping the first correction modulo D² makes a single factor of
p in the coefficient sufficient when p ≥ 5. The factor 6 clears both
binomial denominators. -/
private lemma expand {D : ℤ} (v : Solution₁ D) (hv : 0 < v.y) (hx : 1 < v.x)
    (n : ℕ) (c : ℤ) (hc : (v^(n+1)).y = v.y*c) :
    ∃ f g : ℤ,
      6*v.x^2*(v^(n+1)).x = 6*v.x^(n+3) +
        3*n*(n+1:ℤ)*v.x^(n+1)*D*v.y^2 + D^2*f ∧
      6*v.x^2*c = 6*(n+1:ℤ)*v.x^(n+2) +
        (n-1:ℤ)*n*(n+1:ℤ)*v.x^n*D*v.y^2 + D^2*g := by
  induction n generalizing c with
  | zero =>
    simp only [zero_add,pow_one] at hc
    have he : 1 = c := mul_left_cancel₀ (a := v.y) hv.ne' (by simpa using hc)
    subst c
    refine ⟨0,0,?_ ,?_⟩ <;> simp <;> ring
  | succ n ih =>
    obtain ⟨b,hb,_⟩ := multiplier v hx n
    obtain ⟨f,g,h1,h2⟩ := ih b hb
    have cc : c = (v^(n+1)).x + v.x*b := by
      apply mul_left_cancel₀ hv.ne'
      rw [← hc, pow_succ v (n.succ), Solution₁.y_mul, hb]
      ring
    refine ⟨v.x*f + D*v.y^2*g + (n-1:ℤ)*n*(n+1:ℤ)*v.x^n*v.y^4,
      f+v.x*g, ?_, ?_⟩
    · rw [pow_succ v (n.succ), Solution₁.x_mul, hb]
      push_cast
      linear_combination v.x*h1 + D*v.y^2*h2
    · rw [cc]
      push_cast
      linear_combination h1 + v.x*h2

/-- Størmer descent with a smaller coefficient. Choose a prime index p of
a proper power. Its multiplier is larger than p, but every prime q dividing
it must equal p, and even q² cannot divide it. -/
private lemma initial {D : ℤ} (u : Solution₁ D) (hx : 1 < u.x) (hy : 0 < u.y)
    (support : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ u.y →
      (p : ℤ) ∣ D ∧ ((p : ℤ) ∣ 6 → (p : ℤ)^2 ∣ D)) :
    IsFundamental u := by
  obtain ⟨v,hv⟩ := IsFundamental.exists_of_not_isSquare
    (u.d_pos_of_one_lt_x hx) (u.d_nonsquare_of_one_lt_x hx)
  obtain ⟨n,hn⟩ := hv.eq_pow_of_nonneg (zero_lt_one.trans hx) hy.le
  by_cases h1 : n = 1
  · simpa [hn,h1] using hv
  obtain ⟨p,hp,dvd⟩ := Nat.exists_prime_and_dvd h1
  obtain ⟨k,hk⟩ := dvd
  have hk0 : k ≠ 0 := by
    intro e
    simp [hk,e] at hn
    simp [hn] at hy
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  obtain ⟨c,e,_,large,res⟩ := multiplier v hv.1 a
  have big : (p : ℤ) < c := by
    have := large (by have := hp.two_le; omega)
    omega
  have dcy : c ∣ u.y := by
    rw [hn,hk,pow_mul]
    have step (s : ℕ) : (v^p).y ∣ ((v^p)^s).y := by
      induction s with
      | zero => simp
      | succ s ih =>
        rw [pow_succ, Solution₁.y_mul]
        exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)
    apply dvd_trans _ (step _)
    rw [ha,e]
    exact dvd_mul_left _ _
  have castc : (c.natAbs : ℤ) = c := Int.natAbs_of_nonneg (by omega)
  have ub : p < c.natAbs := by omega
  have fac {q : ℕ} (hq : q.Prime) (dq : q ∣ c.natAbs) : q = p ∧ ¬ q*q ∣ c.natAbs := by
    have prime := Nat.prime_iff_prime_int.mp hq
    have qc : (q : ℤ) ∣ c := Int.natCast_dvd.mpr dq
    obtain ⟨d1,special⟩ := support q hq (qc.trans dcy)
    have nx (s : ℕ) : ¬ (q : ℤ) ∣ v.x ^ s := by
      intro e'
      apply prime.not_dvd_one
      rw [← v.prop]
      exact dvd_sub (dvd_pow (prime.dvd_of_dvd_pow e') (by decide : 2 ≠ 0))
        (d1.trans (dvd_mul_right _ _))
    have mod (t : ℤ) (dt : t ∣ D) : t ∣ c ↔ t ∣ (p : ℤ)*v.x^a := by
      rw [ha, Nat.cast_succ]
      exact (res t dt).2.dvd_iff
    have qp : (q : ℤ) ∣ p := (prime.dvd_mul.mp ((mod _ d1).mp qc)).resolve_right (nx a)
    have qp' := (Nat.dvd_prime_two_le hp hq.two_le).mp (by exact_mod_cast qp)
    refine ⟨qp',fun h2 => ?_⟩
    have q2 : (q : ℤ)^2 ∣ c := by
      rw [pow_two,← castc]
      exact_mod_cast h2
    by_cases small : (q : ℤ) ∣ 6
    · have wrong := (mod _ (special small)).mp q2
      rw [pow_two,← qp'] at wrong
      exact nx a ((mul_dvd_mul_iff_left prime.ne_zero).mp wrong)
    obtain ⟨f,g,_,corr⟩ := expand v hv.2.1 hv.1 a c e
    have ix : (a : ℤ) + 1 = q := by omega
    rw [ix] at corr
    have lead : (q : ℤ)^2 ∣ 6*(q : ℤ)*v.x^(a+2) := by
      have endterm : (q : ℤ)^2 ∣ D^2*g := dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd d1 _) _
      have middle : (q : ℤ)^2 ∣ (a-1:ℤ)*a*(q : ℤ)*v.x^a*D*v.y^2 := by
        rw [pow_two]
        obtain ⟨z,hz⟩ := d1
        exact ⟨((a-1:ℤ)*a*v.x^a*v.y^2*z), by
          linear_combination ((a-1:ℤ)*a*q*v.x^a*v.y^2)*hz⟩
      have whole : (q : ℤ)^2 ∣ 6*v.x^2*c := dvd_mul_of_dvd_right q2 _
      rw [corr] at whole
      exact (dvd_add_left middle).mp ((dvd_add_left endterm).mp whole)
    rw [pow_two, mul_comm 6 (q:ℤ),mul_assoc] at lead
    have res' := (mul_dvd_mul_iff_left prime.ne_zero).mp lead
    exact nx (a+2) ((prime.dvd_mul.mp res').resolve_left small)
  obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd (show c.natAbs ≠ 1 by omega)
  obtain ⟨qp,d2⟩ := fac hq dq
  obtain ⟨w,hw⟩ := dq
  have ne : w ≠ 1 := by intro one; rw [one,mul_one] at hw; omega
  obtain ⟨z,hz,dz⟩ := Nat.exists_prime_and_dvd ne
  have ze := (fac hz (dz.trans (show w ∣ c.natAbs from hw.symm ▸ dvd_mul_left w q))).1
  exfalso
  apply d2
  rw [hw]
  exact Nat.mul_dvd_mul (dvd_refl _) (by rwa [qp,← ze])

private lemma Ppos (r : ℕ) : 0 < S_oeis_a141399.primorial r :=
  Finset.prod_pos fun i _ => (Nat.prime_nth_prime i).pos

private lemma dividesP {q r : ℕ} (hr : 1 ≤ r) (hq : q.Prime)
    (h : q ≤ Nat.nth Nat.Prime (r-1)) : q ∣ S_oeis_a141399.primorial r := by
  have e := Nat.nth_count hq
  have hi : Nat.count Nat.Prime q ≤ r-1 :=
    (Nat.nth_strictMono Nat.infinite_setOf_prime).le_iff_le.mp (e.le.trans h)
  have d := Finset.dvd_prod_of_mem (Nat.nth Nat.Prime)
    (show Nat.count Nat.Prime q ∈ Finset.range r from Finset.mem_range.mpr (by omega))
  rwa [e] at d

/-- For fixed r there are only finitely many coefficients D and at most
one fundamental solution at each D. Put only the primes missing from the
squarefree part, and possibly 2 and 3, into the extra square factor. -/
private lemma extract {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    (left : Smooth r m) (right : Smooth r (m+1)) :
    ∃ D : ℕ, D ∣ 6*(S_oeis_a141399.primorial r)^2 ∧ ∃ u : Solution₁ (D : ℤ),
      IsFundamental u ∧
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ u.y → (p : ℤ) ∣ D) ∧
      u.x = (2*m+1:ℤ) := by
  let P := S_oeis_a141399.primorial r
  let A := 4*m*(m+1)
  have hA : 0 < A := by unfold A; positivity
  have all (p : ℕ) (hp : p.Prime) (hd : p ∣ A) : p ∣ P := by
    apply dividesP hr hp
    rcases hp.dvd_mul.mp hd with h|h
    · rcases hp.dvd_mul.mp h with h|h
      · have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (n:=2) (by simpa using h)
        exact ((Nat.dvd_prime_two_le Nat.prime_two hp.two_le).mp h2).le.trans
          (Nat.prime_nth_prime _).two_le
      exact left p hp h
    exact right p hp h
  obtain ⟨d,y,_,hy,eq,free⟩ := Nat.sq_mul_squarefree_of_pos hA
  have da : d ∣ A := eq ▸ dvd_mul_left d (y^2)
  have ya : y ∣ A := by
    rw [← eq]
    exact (dvd_pow_self y (by decide : 2 ≠ 0)).trans (dvd_mul_right _ _)
  have dp : d ∣ P := by
    rw [← Nat.prod_primeFactors_of_squarefree free, Nat.prod_primeFactors_dvd_iff (Ppos r).ne']
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    exact Nat.mem_primeFactors.mpr ⟨pr,all p pr ((Nat.dvd_of_mem_primeFactors hp).trans da),(Ppos r).ne'⟩
  obtain ⟨w,hw⟩ := dp
  let c := y.gcd (P.gcd (6*w))
  have cp : c ∣ P := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have cw : c ∣ 6*w := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  obtain ⟨z,hz⟩ : c ∣ y := Nat.gcd_dvd_left _ _
  have hz0 : 0 < z := Nat.pos_of_mul_pos_left (hz ▸ hy : 0 < c*z)
  let D := d*c^2
  have small : D ∣ 6*P^2 := by
    have e : d*(6*w) = 6*P := by rw [hw]; ring
    have h := Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl d) cw) cp
    rw [e, mul_assoc d, ← pow_two, mul_assoc 6, ← pow_two] at h
    exact h
  have de : (2*m+1:ℤ)^2 - (D:ℤ)*(z:ℤ)^2 = 1 := by
    change y^2*d = 4*m*(m+1) at eq
    rw [hz] at eq
    have e : ((c:ℤ)*z)^2*d = 4*m*(m+1:ℤ) := by exact_mod_cast eq
    unfold D
    push_cast
    linear_combination -e
  let u := Solution₁.mk (2*m+1:ℤ) (z:ℤ) de
  have supp : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ u.y →
      (p : ℤ) ∣ D ∧ ((p : ℤ) ∣ 6 → (p : ℤ)^2 ∣ (D:ℤ)) := by
    intro p hp h
    change (p:ℤ) ∣ (z:ℤ) at h
    have pz : p ∣ z := by exact_mod_cast h
    have py : p ∣ y := by rw [hz]; exact dvd_mul_of_dvd_right pz _
    have pp := all p hp (py.trans ya)
    have sq (h6 : p ∣ 6*w) : (p:ℤ)^2 ∣ (D:ℤ) := by
      have pc : p ∣ c := Nat.dvd_gcd py (Nat.dvd_gcd pp h6)
      have h' : p^2 ∣ D := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd pc _) _
      exact_mod_cast h'
    constructor
    · rw [hw] at pp
      rcases hp.dvd_mul.mp pp with pd|pw
      · exact_mod_cast (show p ∣ D from dvd_mul_of_dvd_left pd _)
      exact (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (sq (dvd_mul_of_dvd_right pw _))
    · intro p6
      exact sq (dvd_mul_of_dvd_left (by exact_mod_cast p6) _)
  exact ⟨D,small,u,initial u (show 1 < (2*m+1:ℤ) by omega)
    (show 0 < (z:ℤ) by omega) supp,fun p hp h => (supp p hp h).1,rfl⟩

/-- Fundamental solutions for the endpoint prime sets ending at 43, 53 and 73. -/
def H1 : Prop :=
  (∀ D : ℕ, D ∣ 6*(S_oeis_a141399.primorial 14)^2 →
    ∀ u : Solution₁ (D : ℤ), IsFundamental u → Odd u.x →
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ u.y → (p : ℤ) ∣ D) →
      u.x < 1430083494841) ∧
  (∀ D : ℕ, D ∣ 6*(S_oeis_a141399.primorial 16)^2 →
    ∀ u : Solution₁ (D : ℤ), IsFundamental u → Odd u.x →
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ u.y → (p : ℤ) ∣ D) →
      u.x < 103826957721761) ∧
  (∀ D : ℕ, D ∣ 6*(S_oeis_a141399.primorial 21)^2 →
    ∀ u : Solution₁ (D : ℤ), IsFundamental u → Odd u.x →
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ u.y → (p : ℤ) ∣ D) →
      u.x < 18628320726623609)

/-- The last finite endpoint, corresponding to the prime 109. -/
def H2 : Prop :=
  ∀ D : ℕ, D ∣ 6*(S_oeis_a141399.primorial 29)^2 →
    ∀ u : Solution₁ (D : ℤ), IsFundamental u → Odd u.x →
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ u.y → (p : ℤ) ∣ D) →
      u.x < 572990042167693644135641

/-- Above 109, bound the square of the fundamental first coordinate when
all prime factors of the second coordinate occur in the coefficient. -/
def H3 : Prop :=
  ∀ r : ℕ, 30 ≤ r → ∀ D : ℕ, D ∣ 6*(S_oeis_a141399.primorial r)^2 →
    ∀ u : Solution₁ (D : ℤ), IsFundamental u → Odd u.x →
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ u.y → (p : ℤ) ∣ D) →
      u.x^2 < 4*(S_oeis_a141399.primorial r : ℤ)+1

private lemma mono {a b : ℕ} (h : a ≤ b) :
    S_oeis_a141399.primorial a ∣ S_oeis_a141399.primorial b :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono h)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a141399.main := by
  rintro ⟨a,b,c⟩ e h r hr m j hm l t hj hd
  obtain ⟨D,div,u,hu,sp,hx⟩ := extract (by omega : 1 ≤ r) hm l t
  have odd : Odd u.x := ⟨m,hx⟩
  have push {s : ℕ} (h : r ≤ s) : D ∣ 6*(S_oeis_a141399.primorial s)^2 :=
    div.trans (Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (mono h) _))
  have pull {s z : ℕ} (h : s ≤ r) (eq : S_oeis_a141399.primorial s = z) : z ∣ j*(j+1) :=
    eq ▸ (mono h).trans hd
  obtain ⟨p14,p15,p17,p22⟩ := endpoints
  by_cases lo : r ≤ 14
  · have := a D (push lo) u hu odd sp
    have := crt_14 j hj (pull (by omega) p14)
    omega
  by_cases mid : r ≤ 16
  · have := b D (push mid) u hu odd sp
    have := crt_15 j hj (pull (by omega) p15)
    omega
  by_cases high : r ≤ 21
  · have := c D (push high) u hu odd sp
    have := crt_17 j hj (pull (by omega) p17)
    omega
  by_cases last : r ≤ 29
  · have := e D (push last) u hu odd sp
    have := crt_22 j hj (pull (by omega) p22)
    omega
  have ub := h r (by omega) D div u hu odd sp
  rw [hx] at ub
  have upper : m*(m+1) < S_oeis_a141399.primorial r := by
    have le : (m:ℤ)*(m+1) < (S_oeis_a141399.primorial r : ℤ) := by nlinarith
    exact_mod_cast le
  by_contra! rev
  exact (Nat.not_le.mpr upper) ((Nat.le_of_dvd (by positivity) hd).trans
    (Nat.mul_le_mul rev (Nat.succ_le_succ rev)))

end OMA.R_oeis_a141399_R1
