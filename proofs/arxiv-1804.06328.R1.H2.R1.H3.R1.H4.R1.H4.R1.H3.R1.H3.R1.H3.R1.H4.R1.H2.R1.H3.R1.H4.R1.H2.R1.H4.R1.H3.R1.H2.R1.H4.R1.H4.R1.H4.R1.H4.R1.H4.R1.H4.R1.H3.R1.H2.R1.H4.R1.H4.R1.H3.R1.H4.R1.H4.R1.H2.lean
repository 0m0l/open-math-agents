import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1
import Mathlib

/-!
# An isolated difference on a prime-order coset

If only y can have nonzero multiplicity on y plus the order-q
subgroup, the q character classes of T at y have equal sums C.
Expanding the character at y + N/q² and multiplying by its
conjugate forces C times its conjugate to vanish modulo a prime
above q. This gives q² dividing the multiplicity at y.

The unit orbit estimate in the final step uses the SparseAxis
argument of Codex 4e1cd5b1. Codex d6d80914 proved the character
calculation and the combined bound.
-/

namespace QJump
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset
noncomputable section
private abbrev R := integralClosure ℤ ℂ
private lemma residue {q : ℕ} (hq : q.Prime) :
    ∃ I : Ideal R, I.IsPrime ∧ ∀ n : ℕ, (n : R ⧸ I)=0 ↔ q∣n := by
  let : Fact q.Prime := ⟨hq⟩
  let f : ℤ →+* ZMod q := Int.castRingHom _
  let P := RingHom.ker f
  have : P.IsPrime := RingHom.ker_isPrime f
  have h : RingHom.ker (algebraMap ℤ R) ≤ P := by
    intro x hx
    rw [RingHom.mem_ker,algebraMap_int_eq,Int.coe_castRingHom] at hx
    rw [Int.cast_eq_zero.mp hx]
    exact P.zero_mem
  obtain ⟨I,hi,e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain P h
  refine ⟨I,hi,fun n => ?_⟩
  rw [← map_natCast (Ideal.Quotient.mk I),Ideal.Quotient.eq_zero_iff_mem]
  have v : (n : R) ∈ I ↔ (n:ℤ) ∈ P := by
    rw [← e,Ideal.mem_comap,map_natCast]
  rw [v,RingHom.mem_ker,map_natCast,ZMod.natCast_eq_zero_iff]

private lemma van {q : ℕ} (hq : q.Prime) {I : Ideal R} [I.IsPrime]
    (ch : ∀ n : ℕ, (n : R ⧸ I)=0 ↔ q∣n) (x : R) (hx : x^(q^2)=1) :
    Ideal.Quotient.mk I x=1 := by
  have : Fact q.Prime := ⟨hq⟩
  have : CharP (R ⧸ I) q := ⟨ch⟩
  apply sub_eq_zero.mp
  apply eq_zero_of_pow_eq_zero (n:=q^2)
  rw [sub_pow_char_pow _ _ 2 (p:=q),← map_pow,hx,map_one,one_pow,sub_self]

private lemma geom {q : ℕ} {u : R} (e : u^q=1) (ne : u≠1) :
    ∑ i ∈ range q, u^i=0 := by
  exact (mul_eq_zero.mp ((geom_sum_mul u q).trans (sub_eq_zero.mpr e))).resolve_right (sub_ne_zero.mpr ne)

private lemma two {q : ℕ} {u v : R} (inv : u*v=1) (e : u^q=1) (ne : u≠1)
    (f : v^q=1) (nf : v≠1) : (u-1)*(v-1)∣2*(q:R) := by
  have eq : ∑ i ∈ range q, (u^i-1)*(v^i-1) = 2*(q:R) := by
    calc
      _ = ∑ i ∈ range q, ((2:R)-u^i-v^i) := by
        apply sum_congr rfl
        intro i _
        have h : u^i*v^i=1 := by rw [← mul_pow,inv,one_pow]
        linear_combination h
      _ = _ := by
        rw [sum_sub_distrib,sum_sub_distrib,geom e ne,geom f nf,sum_const,card_range,nsmul_eq_mul]
        ring
  rw [← eq]
  apply dvd_sum
  intro i _
  exact mul_dvd_mul (by simpa using sub_dvd_pow_sub_pow u 1 i)
    (by simpa using sub_dvd_pow_sub_pow v 1 i)

private lemma trap {q k n : ℕ} (hq : q.Prime) (odd : 2<q) (nk : ¬q∣k)
    {u v A B C D a b : R} (inv : u*v=1) (e : u^(q^2)=1) (ne : u^q≠1)
    (f : v^(q^2)=1) (nf : v^q≠1) (base : (q:R)*(C*D)=k*n)
    (power : (q:R) ∣ A*B)
    (m : (u-1)*A=(u^q-1)*(C+(u-1)*a))
    (l : (v-1)*B=(v^q-1)*(D+(v-1)*b)) : q^2∣n := by
  obtain ⟨I,hi,ch⟩ := residue hq
  let g := Ideal.Quotient.mk I
  have qz := (ch q).mpr dvd_rfl
  have nz : (k : R ⧸ I) ≠ 0 := mt (ch k).mp nk
  have t := congrArg g base
  simp only [map_mul,map_natCast,qz,zero_mul] at t
  obtain ⟨d,rfl⟩ := (ch n).mp ((mul_eq_zero.mp t.symm).resolve_left nz)
  rw [Nat.cast_mul,mul_left_comm (k:R)] at base
  have eq := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hq.ne_zero : (q:R)≠0) base
  have h := two (u:=u^q) (v:=v^q) (by rw [← mul_pow,inv,one_pow])
    (by rwa [← pow_mul,← pow_two]) ne (by rwa [← pow_mul,← pow_two]) nf
  obtain ⟨x,hx⟩ := dvd_trans h (mul_dvd_mul_left 2 power)
  have link : 2*((C+(u-1)*a)*(D+(v-1)*b))=(u-1)*(v-1)*x := by
    apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr ne) (sub_ne_zero.mpr nf))
    calc
      _ = 2*(((u^q-1)*(C+(u-1)*a))*((v^q-1)*(D+(v-1)*b))) := by ring
      _ = (u-1)*(v-1)*(2*(A*B)) := by rw [← m,← l];ring
      _ = _ := by rw [hx];ring
  have y := congrArg g link
  have t1 : g u=1 := van hq ch u e
  have t2 : g v=1 := van hq ch v f
  simp only [map_mul,map_add,map_ofNat,map_sub,map_one,t1,t2,sub_self,zero_mul,add_zero] at y
  have tw : (2:R ⧸ I) ≠ 0 := by
    simpa using mt (ch 2).mp (Nat.not_dvd_of_pos_of_lt (by decide) odd)
  have z := (mul_eq_zero.mp y).resolve_left tw
  rw [← map_mul,eq,map_mul,map_natCast,map_natCast] at z
  rw [pow_two]
  exact Nat.mul_dvd_mul_left _ ((ch d).mp ((mul_eq_zero.mp z).resolve_left nz))

private lemma eval {ι : Type} (T : Finset ι) (w : ι → R) (j : ι → ℕ) {q : ℕ}
    (hq : q.Prime) (u : R) (e : u^(q^2)=1) (ne : u^q≠1)
    (zero : ∀ i ∈ range q, i≠0 → ∑ t ∈ T, w t * (u^q)^(i*j t)=0) :
    ∃ C a : R, ∑ t ∈ T, w t=q*C ∧
      (u-1)*(∑ t ∈ T, w t*u^j t)=(u^q-1)*(C+(u-1)*a) := by
  classical
  let z := u^q
  have root : z^q=1 := by unfold z; rwa [← pow_mul,← pow_two]
  have prim : IsPrimitiveRoot z q := by
    have d := orderOf_dvd_of_pow_eq_one root
    have m := (hq.eq_one_or_self_of_dvd _ d).resolve_left (fun h => ne (orderOf_eq_one_iff.mp h))
    rw [← m]
    exact IsPrimitiveRoot.orderOf z
  let W := ∑ t ∈ T, w t
  have eq (b : ℕ) (hb : b∈range q) : W=q*(∑ t ∈ T with j t%q=b, w t) := by
    have step (i : ℕ) : (∑ t ∈ T,w t*z^(i*(j t+(q-b)))) =
        (∑ t ∈ T,w t*z^(i*j t))*z^(i*(q-b)) := by
      rw [sum_mul]
      exact sum_congr rfl fun t _ => by rw [mul_add,pow_add,mul_assoc]
    have s : ∑ i ∈ range q, ∑ t ∈ T,w t*z^(i*(j t+(q-b)))=W := by
      rw [sum_eq_single_of_mem 0 (mem_range.mpr hq.pos)]
      · simp [W]
      · intro i hi ni
        rw [step,zero i hi ni,zero_mul]
    rw [← s,sum_comm,sum_filter,Finset.mul_sum]
    apply sum_congr rfl
    intro t _
    simp_rw [mul_comm _ (j t+(q-b)),pow_mul]
    rw [← Finset.mul_sum]
    have test : z^(j t+(q-b))=1 ↔ j t%q=b := by
      rw [prim.pow_eq_one_iff_dvd]
      have h := mem_range.mp hb
      have u : q∣j t+(q-b) ↔ b ≡ j t+q [MOD q] := by
        rw [Nat.modEq_iff_dvd' (by omega),Nat.add_sub_assoc h.le]
      simpa [Nat.ModEq,Nat.mod_eq_of_lt h,eq_comm] using u
    split
    · rename_i h
      rw [test.mpr h]
      simp [mul_comm]
    · rename_i h
      rw [geom (by rw [← pow_mul,mul_comm,pow_mul,root,one_pow]) (mt test.mp h),mul_zero,mul_zero]
  let C := ∑ t ∈ T with j t%q=0, w t
  have initial : W=q*C := eq 0 (mem_range.mpr hq.pos)
  have same (b : ℕ) (hb : b∈range q) : (∑ t ∈ T with j t%q=b, w t)=C :=
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr hq.ne_zero : (q:R)≠0) ((eq b hb).symm.trans initial)
  have reduced : ∑ t ∈ T,w t*u^(j t%q)=C*(∑ i ∈ range q,u^i) := by
    rw [← sum_fiberwise_of_maps_to (g:=fun t => j t%q) (s:=T) (t:=range q)
      (fun t _ => mem_range.mpr (Nat.mod_lt _ hq.pos)),Finset.mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [← same i hi,sum_mul]
    exact sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2]
  have dvd : u^q-1 ∣ (∑ t ∈ T,w t*u^j t)-∑ t ∈ T,w t*u^(j t%q) := by
    rw [← sum_sub_distrib]
    apply dvd_sum
    intro t _
    rw [← mul_sub]
    apply dvd_mul_of_dvd_right
    have E : u^(j t)=u^(j t%q)*(u^q)^(j t/q) := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
    rw [E,← mul_sub_one]
    exact dvd_mul_of_dvd_right (by simpa using sub_dvd_pow_sub_pow (u^q) 1 (j t/q)) _
  obtain ⟨a,ha⟩ := dvd
  refine ⟨C,a,initial,?_⟩
  rw [reduced] at ha
  linear_combination (u-1)*ha + C * geom_sum_mul u q

private def cc : R →+* R :=
  let f : ℂ →ₐ[ℤ] ℂ := { starRingEnd ℂ with commutes' := by intro n; simp }
  (f.toRingHom.comp R.val.toRingHom).codRestrict R (fun x => IsIntegral.map (A:=ℤ) f x.property)

private lemma norm {x : R} : R.val (x*cc x)=(‖R.val x‖:ℂ)^2 := by
  rw [map_mul]
  change R.val x * (starRingEnd ℂ) (R.val x)=_
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]

private lemma nonzero {x : R} (e : x*cc x=1) (h : x≠1) : cc x≠1 := by
  intro t
  exact h (by rwa [t,mul_one] at e)

private lemma applyTrap {q k n : ℕ} (hq : q.Prime) (odd : 2<q) (nk : ¬q∣k)
    {u A C a : R} (inv : u*cc u=1) (e : u^(q^2)=1) (ne : u^q≠1)
    (base : (q:R)*(C*cc C)=k*n) (power : (q:R) ∣ A*cc A)
    (m : (u-1)*A=(u^q-1)*(C+(u-1)*a)) : q^2∣n := by
  refine trap hq odd nk inv e ne ?_ ?_ base power m (b:=cc a) ?_
  · rw [← map_pow,e,map_one]
  · rw [← map_pow]
    exact nonzero (by rw [map_pow,← mul_pow,inv,one_pow]) ne
  · simpa only [map_mul,map_add,map_sub,map_one,map_pow] using congrArg cc m

variable {N : ℕ} [NeZero N]
private def wave (y t : ZMod N) : R :=
  ⟨chi N y t,by
    apply IsIntegral.of_pow (NeZero.pos N)
    rw [← chi_nsmul_right,nsmul_eq_mul,ZMod.natCast_self,zero_mul,chi_zero_right]
    exact isIntegral_one⟩

private def total (T : Finset (ZMod N)) (y : ZMod N) := ∑ t ∈ T, wave y t

private lemma normTotal {S T : Finset (ZMod N)} (hd : IsFormallyDual S T) (sz : S.card=T.card)
    (y : ZMod N) : (total T y)*cc (total T y)=(S.card:R)*nu S y := by
  have v := (isFormallyDual_symm hd).2.2 y
  rw [← sz,pow_two (S.card:ℝ),mul_assoc] at v
  have e := mul_left_cancel₀ (by exact_mod_cast hd.1.card_pos.ne' : (S.card:ℝ)≠0) v
  apply (show Function.Injective R.val from fun _ _ h => Subtype.ext h)
  rw [norm,total,map_sum,map_mul,map_natCast,map_natCast]
  change ((‖∑ t∈T,chi N y t‖:ℝ):ℂ)^2=_
  exact_mod_cast e

private lemma shifted (y : ZMod N) (T : Finset (ZMod N)) (m j : ℕ) :
    ∑ t ∈ T, wave y t*(wave (m:ZMod N) 1)^(j*t.val) =
      total T (y+((j*m:ℕ):ZMod N)) := by
  apply sum_congr rfl
  intro t _
  apply (show Function.Injective R.val from fun _ _ h => Subtype.ext h)
  rw [map_mul,map_pow]
  change chi N y t * (chi N (m:ZMod N) 1)^(j*t.val) = chi N (y+((j*m:ℕ):ZMod N)) t
  rw [chi_add_left,Nat.cast_mul,← nsmul_eq_mul,chi_nsmul_left,mul_comm j,pow_mul,
    ← chi_nsmul_right,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]

theorem solve :
    ∀ (N q : ℕ) [NeZero N], q.Prime → 2<q → q^2∣N →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → S.card=T.card → q∣S.card → ¬ q^2∣S.card →
    ∀ y : ZMod N, (∀ i : ℕ, 0 < i → i<q → nu S (y+((i*(N/q):ℕ):ZMod N))=0) → q^2∣nu S y := by
  intro N q _ hq odd div S T hd sz ds nd y zero
  obtain ⟨k,ek⟩ := ds
  have nk : ¬q∣k := fun t => nd (by rw [ek,pow_two];exact Nat.mul_dvd_mul_left q t)
  obtain ⟨m,em⟩ := div
  have mp : 0 < m := Nat.pos_of_ne_zero fun z => NeZero.ne N (by rw [em,z,mul_zero])
  have d : N/q=q*m := Nat.div_eq_of_eq_mul_right hq.pos (by rw [em,pow_two,mul_assoc])
  let u := wave (m:ZMod N) 1
  have unit : u*cc u=1 := by
    apply (show Function.Injective R.val from fun _ _ h => Subtype.ext h)
    rw [norm,map_one]
    change ((‖chi N (m:ZMod N) 1‖:ℝ):ℂ)^2=_
    rw [norm_chi,Complex.ofReal_one,one_pow]
  have lift (i : ℕ) : R.val (u^i)=chi N 1 ((i*m:ℕ):ZMod N) := by
    rw [map_pow,Nat.cast_mul,← nsmul_eq_mul,chi_nsmul_right,chi_symm]
    rfl
  have root : u^(q^2)=1 := by
    apply (show Function.Injective R.val from fun _ _ h => Subtype.ext h)
    rw [lift,← em,ZMod.natCast_self,chi_zero_right,map_one]
  have ne : u^q≠1 := by
    have low : q*m<N := by
      conv => rhs; rw [em,pow_two,mul_assoc]
      exact lt_mul_of_one_lt_left (Nat.mul_pos hq.pos mp) hq.one_lt
    intro h
    apply chi_one_ne_one (x:=((q*m:ℕ):ZMod N))
    · rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (Nat.mul_pos hq.pos mp) low
    · rw [← lift,h,map_one]
  have vanish (i : ℕ) (hi : i∈range q) (ni : i≠0) :
      ∑ t ∈ T,wave y t*(u^q)^(i*t.val)=0 := by
    simp_rw [← pow_mul,← mul_assoc q i, show u = wave (m:ZMod N) 1 from rfl]
    rw [shifted,show q*i*m=i*(N/q) by rw [d];ring]
    let t := y+((i*(N/q):ℕ):ZMod N)
    have z := normTotal hd sz t
    rw [show nu S t=0 from zero i (Nat.pos_of_ne_zero ni) (mem_range.mp hi),Nat.cast_zero,mul_zero] at z
    apply (show Function.Injective R.val from fun _ _ h => Subtype.ext h)
    rw [map_zero]
    have w := congrArg R.val z
    rw [norm,map_zero] at w
    exact norm_eq_zero.mp (Complex.ofReal_eq_zero.mp (eq_zero_of_pow_eq_zero w))
  obtain ⟨C,a,c,t⟩ := eval T (wave y) ZMod.val hq u root ne vanish
  refine applyTrap hq odd nk unit root ne (n:=nu S y) ?_ ?_ t
  · have e := normTotal hd sz y
    change total T y=_ at c
    rw [c,map_mul,map_natCast,ek,Nat.cast_mul] at e
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hq.ne_zero : (q:R)≠0)
    linear_combination e
  · have h := shifted y T m 1
    simp only [one_mul] at h
    unfold u
    rw [h,normTotal hd sz,ek,Nat.cast_mul,mul_assoc]
    exact dvd_mul_right _ _


private lemma orbit_size (y : ZMod N) :
    N.totient ≤ (univ.image fun u : (ZMod N)ˣ => ↑u*y).card * y.val.gcd N := by
  let g := y.val.gcd N
  have gp : 0<g := Nat.gcd_pos_of_pos_right _ (NeZero.pos N)
  let A := univ.image fun u : (ZMod N)ˣ => ↑u*y
  let f (u : (ZMod N)ˣ) := (↑u*y,(u:ZMod N).val*g/N)
  have h : (univ : Finset (ZMod N)ˣ).card ≤ (A ×ˢ range g).card := by
    apply card_le_card_of_injOn f
    · intro u _
      refine mem_product.mpr ⟨mem_image_of_mem _ (mem_univ _),mem_range.mpr ?_⟩
      change (u:ZMod N).val*g/N < g
      rw [Nat.div_lt_iff_lt_mul (NeZero.pos N),mul_comm g]
      exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt _) gp
    · intro u _ v _ h
      have e : (u:ZMod N)*y=↑v*y := congrArg Prod.fst h
      have d : (u:ZMod N).val*g/N=(v:ZMod N).val*g/N := congrArg Prod.snd h
      have m : (u:ZMod N).val*g%N=(v:ZMod N).val*g%N := by
        have z : ((u:ZMod N).val:ZMod N)*(g:ZMod N)=(v:ZMod N).val*(g:ZMod N) := by
          simp only [ZMod.natCast_zmod_val,g,← ZMod.mul_inv_eq_gcd,← mul_assoc,e]
        rw [← Nat.cast_mul,← Nat.cast_mul] at z
        simpa only [ZMod.val_natCast] using congrArg ZMod.val z
      apply Units.ext
      apply ZMod.val_injective N
      apply Nat.eq_of_mul_eq_mul_right gp
      exact (Nat.mod_add_div _ _).symm.trans (by rw [m,d,Nat.mod_add_div])
  rwa [card_product,card_range,card_univ,ZMod.card_units_eq_totient] at h

private lemma small {S : Finset (ZMod N)}
    (inv : ∀ (u : (ZMod N)ˣ) (z : ZMod N), nu S (↑u*z)=nu S z) (un : nu S 1=1)
    (size : S.card^2=N) (dense : N<2*N.totient) (y : ZMod N) (ne : ¬IsUnit y) :
    nu S y < y.val.gcd N := by
  let A := univ.image fun u : (ZMod N)ˣ => ↑u*y
  let B := univ.image fun u : (ZMod N)ˣ => (u:ZMod N)
  have dis : Disjoint A B := by
    rw [disjoint_left]
    intro t ht hb
    obtain ⟨u,_,rfl⟩ := mem_image.mp ht
    obtain ⟨v,_,e⟩ := mem_image.mp hb
    have unit : IsUnit ((u:ZMod N)*y) := e ▸ v.isUnit
    exact ne (isUnit_of_mul_isUnit_right unit)
  have sa : ∑ x ∈ A,nu S x=A.card*nu S y := by
    rw [← smul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact inv _ _
  have sb : ∑ x ∈ B,nu S x=N.totient := by
    unfold B
    rw [sum_image (fun _ _ _ _ => Units.ext)]
    have t (u : (ZMod N)ˣ) : nu S u=1 := by simpa using (inv u 1).trans un
    simp [t,ZMod.card_units_eq_totient]
  have both : ∑ x ∈ A∪B,nu S x ≤ ∑ x,nu S x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [sum_union dis,sa,sb,sum_nu_eq,size] at both
  by_contra! h
  have enough : N.totient ≤ A.card*nu S y :=
    (orbit_size y).trans (Nat.mul_le_mul_left _ h)
  omega

theorem exclude :
    ∀ (N q m : ℕ) [NeZero N], q.Prime → 2<q → ¬ q∣m → N=m*q^2 → N<2*N.totient →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → S.card=T.card → q∣S.card → ¬ q^2∣S.card →
    (∀ (u : (ZMod N)ˣ) (z : ZMod N), nu S (↑u*z)=nu S z) → nu S 1=1 →
    nu S q=0 → nu S ((q^2:ℕ):ZMod N)=0 := by
  intro N q m _ hq odd co en den S T hd sz ds nd inv one zero
  have div : q^2∣N := ⟨m,en.trans (mul_comm ..)⟩
  have eq : N/q=m*q := Nat.div_eq_of_eq_mul_left hq.pos (by rw [en,pow_two,mul_assoc])
  have d := solve N q hq odd div S T hd sz ds nd ((q^2:ℕ):ZMod N) (by
    intro i pos lt
    have c := hq.coprime_iff_not_dvd.mpr co
    have ci := hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos lt)
    have cp : (q+i*m).Coprime N := by
      rw [en]
      apply Nat.Coprime.mul_right
      · simpa [Nat.coprime_add_mul_right_right] using c
      · apply Nat.Coprime.pow_right
        exact (by simpa using ci.mul_right c : q.Coprime (q+i*m)).symm
    have unit := (ZMod.isUnit_iff_coprime _ _).mpr cp
    have e : ((q^2:ℕ):ZMod N)+((i*(N/q):ℕ):ZMod N)=(unit.unit:ZMod N)*(q:ZMod N) := by
      rw [unit.unit_spec,eq,← Nat.cast_mul,← Nat.cast_add]
      congr 1
      ring
    rw [e,inv,zero])
  have ne : ¬IsUnit ((q^2:ℕ):ZMod N) := by
    rw [ZMod.isUnit_iff_coprime,Nat.coprime_iff_gcd_eq_one,Nat.gcd_eq_left div]
    exact (one_lt_pow₀ hq.one_lt (by decide : 2≠0)).ne'
  have ss : S.card^2=N := by simpa only [pow_two,sz] using card_mul_card_eq hd
  have low := small inv one ss den _ ne
  rw [ZMod.val_natCast,← Nat.gcd_rec N (q^2),Nat.gcd_eq_right div] at low
  exact Nat.eq_zero_of_dvd_of_lt d low

end
end QJump

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1.H2 := QJump.exclude
