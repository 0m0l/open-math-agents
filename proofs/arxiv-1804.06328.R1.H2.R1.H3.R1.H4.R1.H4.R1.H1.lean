import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1
import Mathlib

/-!
# Counting ordered differences in one residue class

Let D count differences equal to 1 modulo q. Translation by p²q
preserves the weight on this class, so q^r divides D. The Fourier
identity at a character of order q gives p dividing D. At equality
qD=N every row population modulo q is the same. Summing the selected
differences therefore gives zero. The affine map y ↦ y + 2d(1−y),
with p² dividing d and d congruent to 1 modulo q, preserves each
weight, so 2dD also vanishes modulo N, impossible for odd q.
Consequently D is at most (p−1)p q^r, and unit differences alone
attain that bound. The directed moment step adapts the argument
of Codex 4e1cd5b1 for prime powers.
-/

namespace SquarePair
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset
variable {N p q r : ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime]
    {S T : Finset (ZMod N)}

private def mass (S : Finset (ZMod N)) (g : ZMod N →+* ZMod q) (i : ZMod q) :=
  ∑ y : ZMod N with g y = i, nu S y

private lemma vanish (g : ZMod N →+* ZMod q) (x : ZMod N) :
    g x = 0 ↔ q ∣ x.val := by
  rw [← ZMod.natCast_eq_zero_iff x.val q, ← map_natCast g, ZMod.natCast_zmod_val]

private lemma regular (f : ZMod N →+* ZMod p) (g : ZMod N →+* ZMod q)
    (e : N = p^2*q^(r+1)) {x : ZMod N} (a : f x ≠ 0) (b : g x ≠ 0) : IsUnit x := by
  have hp := Fact.out (p:=p.Prime)
  have hq := Fact.out (p:=q.Prime)
  have cop : x.val.Coprime N := by
    apply (congrArg (Nat.Coprime x.val) e).mpr
    rw [Nat.coprime_mul_iff_right]
    exact ⟨(hp.coprime_iff_not_dvd.mpr (mt (vanish f x).mpr a)).symm.pow_right _,
      (hq.coprime_iff_not_dvd.mpr (mt (vanish g x).mpr b)).symm.pow_right _⟩
  simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime x.val N).mpr cop

omit [NeZero N] in
private lemma lift (f : ZMod N →+* ZMod p) (g : ZMod N →+* ZMod q)
    (lt : p ≠ q) (i : ZMod p) (j : ZMod q) : ∃ x, f x = i ∧ g x = j := by
  have nz : (p : ZMod q) ≠ 0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact fun h => lt.symm ((Nat.prime_dvd_prime_iff_eq
      (Fact.out (p:=q.Prime)) (Fact.out (p:=p.Prime))).mp h)
  let k := (j - g (i.val:ZMod N)) / (p:ZMod q)
  refine ⟨i.val + (p:ZMod N)*k.val,?_,?_⟩
  · simp
  · rw [map_add,map_mul,map_natCast g p,map_natCast g k.val,ZMod.natCast_zmod_val]
    rw [show (p:ZMod q)*k = j - g (i.val:ZMod N) by unfold k; field_simp]
    abel

private lemma spread (f : ZMod N →+* ZMod p) (g : ZMod N →+* ZMod q)
    (lt : p ≠ q) (e : N=p^2*q^(r+1))
    (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y)
    (i : ZMod q) (hi : i ≠ 0) : mass S g 1 = mass S g i := by
  obtain ⟨x,a,b⟩ := lift f g lt 1 i
  obtain ⟨u,rfl⟩ := regular f g e (x:=x) (by rw [a]; exact one_ne_zero) (by rwa [b])
  unfold mass
  refine sum_bij' (fun y _ => ↑u*y) (fun y _ => ↑u⁻¹*y) ?_ ?_ ?_ ?_ ?_
  · intro y h
    simp [b,(mem_filter.mp h).2]
  · intro y h
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [map_mul,(mem_filter.mp h).2,← b,← map_mul,Units.inv_mul,map_one]
  · intros; simp
  · intros; simp
  · exact fun y _ => (us u y).symm

private lemma h_ann (g : ZMod N →+* ZMod q) (d : ℕ) (e : N=d*q)
    (x : ZMod N) : x * (d:ZMod N) = 0 ↔ g x = 0 := by
  rw [vanish]
  conv => lhs; lhs; lhs; rw [← ZMod.natCast_zmod_val x]
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  conv => lhs; lhs; rw [e,Nat.mul_comm d q]
  have pos : 0 < d := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at e; exact NeZero.ne N e)
  exact ⟨Nat.dvd_of_mul_dvd_mul_right pos,fun h => Nat.mul_dvd_mul_right h _⟩

private lemma count_formula (g : ZMod N →+* ZMod q) (d : ℕ) (e : N=d*q)
    (ht : IsFormallyDual S T) (sz : S.card = T.card)
    (same : ∀ i : ZMod q, i ≠ 0 → mass S g 1 = mass S g i) :
    S.card ^ 2 = q * mass S g 1 + S.card * nu T (d:ZMod N) := by
  let h := (d:ZMod N)
  let c (i : ZMod q) := chi N h (i.val:ZMod N)
  have reduce (y : ZMod N) (i : ZMod q) (a : g y = i) : chi N h y = c i := by
    have z : ((i.val:ZMod N)-y)*h = 0 := (h_ann g d e _).mpr (by simp [a])
    have u : chi N h ((i.val:ZMod N)-y) = 1 := by
      rw [chi_eq_exp_of_intCast h _ 0 (by rw [Int.cast_zero,z])]
      simp
    unfold c
    conv => rhs; arg 3; rw [← sub_add_cancel (i.val:ZMod N) y]
    rw [chi_add_right,u,one_mul]
  have nc : chi N h 1 ≠ 1 := by
    rw [chi_symm]
    apply chi_one_ne_one
    intro hz
    exact one_ne_zero (show (1:ZMod q) = 0 by
      simpa only [map_one] using (h_ann g d e 1).mp (by rw [one_mul]; exact hz))
  have ortho : ∑ i, c i = 0 := by
    have eq : chi N h 1 * ∑ i, c i = ∑ i, c i := by
      rw [mul_sum]
      refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft (1:ZMod q)) c)
      refine sum_congr rfl fun i _ => ?_
      unfold c
      rw [← chi_add_right]
      exact reduce _ _ (by simp)
    exact (mul_eq_zero.mp (show (chi N h 1 - 1) * (∑ i, c i) = 0 by
      rw [sub_mul,one_mul,eq,sub_self])).resolve_left (sub_ne_zero.mpr nc)
  have all : ∑ i, mass S g i = S.card ^ 2 := (sum_fiberwise univ g (nu S)).trans (sum_nu_eq S)
  have ident : (∑ i, (mass S g i : ℂ) * c i) + q * (mass S g 1 : ℂ) = (S.card:ℂ)^2 := by
    have z : ∑ i, (mass S g i : ℂ) * (c i - 1) =
        ∑ i : ZMod q, (mass S g 1 : ℂ) * (c i - 1) := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i=0
      · simp [hi,c,chi_zero_right]
      · rw [same i hi]
    rw [← mul_sum,sum_sub_distrib,ortho,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at z
    simp_rw [mul_sub,mul_one] at z
    rw [sum_sub_distrib,← Nat.cast_sum,all,Nat.cast_pow] at z
    linear_combination z
  have E : ((‖∑ s ∈ S, chi N h s‖ : ℝ) : ℂ)^2 = ∑ i, (mass S g i : ℂ) * c i := by
    rw [norm_sq_sum_chi_eq,← sum_fiberwise univ g]
    refine sum_congr rfl fun i _ => ?_
    rw [mass,Nat.cast_sum,sum_mul]
    exact sum_congr rfl fun y hy => by rw [reduce y i (mem_filter.mp hy).2]
  have A := ht.2.2 h
  rw [← sz,sq (S.card:ℝ),mul_assoc] at A
  have B := mul_left_cancel₀ (by exact_mod_cast ht.1.card_pos.ne' : (S.card:ℝ) ≠ 0) A
  have C : ((‖∑ s ∈ S, chi N h s‖ : ℝ) : ℂ)^2 = (S.card:ℂ)*nu T h := by exact_mod_cast B
  rw [← E,C,add_comm] at ident
  exact_mod_cast ident.symm

private lemma factor (g : ZMod N →+* ZMod q) {x : ZMod N} (a : g x = 0) :
    ∃ k : ZMod N, x = (q:ZMod N)*k := by
  obtain ⟨k,hk⟩ := (vanish g x).mp a
  exact ⟨k,by rw [← Nat.cast_mul,← hk,ZMod.natCast_zmod_val]⟩

private lemma flat (f : ZMod N →+* ZMod p) (g : ZMod N →+* ZMod q) (lt : p ≠ q) (e : N=p^2*q^(r+1))
    (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y)
    {y t : ZMod N} (a : g y = 1) (b : g t = 0)
    (c : ∃ k : ZMod N, t = (p:ZMod N)^2*k) : nu S (y+t) = nu S y := by
  have nz : (q:ZMod p) ≠ 0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact fun h => lt ((Nat.prime_dvd_prime_iff_eq
      (Fact.out (p:=p.Prime)) (Fact.out (p:=q.Prime))).mp h)
  obtain ⟨k,hk⟩ := c
  have ft : f t = 0 := by simp [hk]
  have liftY : ∃ z : ZMod N, IsUnit z ∧ t*z=t*y := by
    by_cases h : f y=0
    · refine ⟨y+(q:ZMod N)^(r+1),regular f g e (by simp [h,nz]) (by simp [a]),?_⟩
      have zero : (p:ZMod N)^2 * (q:ZMod N)^(r+1) = 0 := by
        rw [← Nat.cast_pow,← Nat.cast_pow,← Nat.cast_mul,← e,ZMod.natCast_self]
      rw [hk]
      linear_combination k*zero
    · exact ⟨y,regular f g e h (by rw [a];exact one_ne_zero),rfl⟩
  obtain ⟨_,⟨u,rfl⟩,eq⟩ := liftY
  have unit := regular f g e (x:=1+t*↑u⁻¹) (by simp [ft]) (by simp [b])
  have idn : y+t=(1+t*↑u⁻¹)*y := by
    calc
      _ = y + ↑u⁻¹*(t*↑u) := by rw [mul_left_comm,Units.inv_mul,mul_one]
      _ = _ := by rw [eq]; ring
  rw [idn,← unit.unit_spec,us]

private lemma shift_sum (f : ZMod N →+* ZMod p) (g : ZMod N →+* ZMod q) (lt : p ≠ q) (e : N=p^2*q^(r+1))
    (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) :
    q^r ∣ mass S g 1 := by
  let d := p^2*q
  have eq : N=q^r*d := by unfold d; rw [e,pow_succ]; ring
  have z : g (d:ZMod N)=0 := by simp [d]
  have m : (∑ y : ZMod N with g y = 1, (nu S y:ZMod N)*y) =
      ∑ y : ZMod N with g y = 1, (nu S y:ZMod N)*(y+d) := by
    symm
    refine sum_bij' (fun y _ => y+d) (fun y _ => y-d) ?_ ?_ ?_ ?_ ?_
    · intro y h; simp [(mem_filter.mp h).2,z]
    · intro y h; simp [(mem_filter.mp h).2,z]
    · intros; abel
    · intros; abel
    · intro y h
      rw [flat f g lt e us (mem_filter.mp h).2 z ⟨q,by simp [d]⟩]
  simp_rw [mul_add] at m
  rw [sum_add_distrib,eq_comm,add_eq_left,← sum_mul,← Nat.cast_sum] at m
  rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff] at m
  have pos : 0 < d := Nat.mul_pos (pow_pos (NeZero.pos p) 2) (NeZero.pos q)
  apply Nat.dvd_of_mul_dvd_mul_right pos
  exact (congrArg (fun n => n ∣ mass S g 1 * d) eq).mp m

-- Adapted from the directed first moment argument by Codex 4e1cd5b1.
private lemma differences {R : Type} [AddCommMonoid R] (f : ZMod N → R) :
    ∑ s ∈ S, ∑ t ∈ S, f (s-t) = ∑ y : ZMod N, nu S y • f y := by
  rw [← sum_product']
  rw [← sum_fiberwise (S ×ˢ S) (fun u => u.1-u.2)]
  refine sum_congr rfl fun y _ => ?_
  have h : (∑ u ∈ S ×ˢ S with u.1-u.2=y, f (u.1-u.2)) =
      ∑ u ∈ S ×ˢ S with u.1-u.2=y, f y := by
    refine sum_congr rfl fun u hu => ?_
    rw [(mem_filter.mp hu).2]
  rw [h,sum_const]
  unfold nu
  congr 2
  ext u
  simp [eq_comm]

private def pop (S : Finset (ZMod N)) (a : ZMod N →+* ZMod q) (x : ZMod q) : ℤ :=
  ∑ s ∈ S, if a s=x then 1 else 0

omit [NeZero N] in
private lemma corr (a : ZMod N →+* ZMod q) (b : ZMod q) (S : Finset (ZMod N)) :
    ∑ x, pop S a x * pop S a (x-b) =
      ∑ s ∈ S, ∑ t ∈ S, if a (s-t)=b then (1:ℤ) else 0 := by
  unfold pop
  simp only [sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  simp only [sum_ite_eq,mem_univ,if_true]
  refine sum_congr rfl fun t _ => ?_
  have e : a t=a s-b ↔ a (s-t)=b := by
    rw [map_sub]
    constructor <;> intro i <;> linear_combination -i
  simp only [e]

private lemma equi (a : ZMod N →+* ZMod q) (same : mass S a 0 = mass S a 1)
    (x : ZMod q) : pop S a x=pop S a (x-1) := by
  have E (b : ZMod q) : (∑ z, pop S a z * pop S a (z-b)) =
      (mass S a b : ℤ) := by
    rw [corr,differences (fun y => if a y=b then (1:ℤ) else 0),mass, sum_filter]
    simp
  have h : (∑ z, pop S a z * pop S a z) = ∑ z, pop S a z * pop S a (z-1) := by
    have e := E 0
    simp only [sub_zero] at e
    rw [e,E,same]
  have sh : (∑ z, pop S a (z-1) * pop S a (z-1)) = ∑ z, pop S a z * pop S a z := by
    simpa only [sub_eq_add_neg,Equiv.coe_addRight] using
      Equiv.sum_comp (Equiv.addRight (-1)) (fun z => pop S a z * pop S a z)
  have ss : ∑ z, (pop S a z-pop S a (z-1))^2 = 0 := by
    simp_rw [sub_sq, pow_two]
    rw [sum_add_distrib,sum_sub_distrib]
    simp_rw [mul_assoc]
    rw [← mul_sum,sh,h]
    ring
  have t := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp ss x (mem_univ _)
  nlinarith

private lemma first (a : ZMod N →+* ZMod q) (same : mass S a 0 = mass S a 1) :
    (∑ y : ZMod N with a y=1, (nu S y:ZMod N)*y) = 0 := by
  let f (z : ZMod N) := if a z=1 then z else 0
  have eq : (∑ s ∈ S, ∑ t ∈ S, f (s-t)) =
      ∑ y : ZMod N with a y=1, (nu S y:ZMod N)*y := by
    rw [differences f,sum_filter]
    simp [f,nsmul_eq_mul]
  rw [← eq]
  have e (s t : ZMod N) :
      f (s-t) = (if a t=a s-1 then s else 0) - (if a s=a t+1 then t else 0) := by
    have e1 : a t=a s-1 ↔ a (s-t)=1 := by rw [map_sub]; constructor <;> intro i <;> linear_combination -i
    have e2 : a s=a t+1 ↔ a (s-t)=1 := by rw [map_sub]; constructor <;> intro i <;> linear_combination i
    unfold f
    simp only [e1,e2]
    split <;> simp
  simp_rw [e, sum_sub_distrib]
  rw [sub_eq_zero]
  conv => rhs; rw [sum_comm]
  apply sum_congr rfl
  intro s _
  have sh : pop S a (a s-1) = pop S a (a s+1) :=
    (equi a same (a s)).symm.trans (by simpa using (equi a same (a s+1)).symm)
  have he := congrArg (fun z : ℤ => (z:ZMod N)*s) sh
  simpa only [pop, Int.cast_sum, apply_ite (Int.cast (R:=ZMod N)), Int.cast_one, Int.cast_zero, Finset.sum_mul, ite_mul, one_mul, zero_mul] using he

private lemma unequal (f : ZMod N →+* ZMod p) (g : ZMod N →+* ZMod q)
    (lt : p ≠ q) (large : 2 < q) (e : N=p^2*q^(r+1))
    (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y)
    (same : ∀ i : ZMod q, i ≠ 0 → mass S g 1 = mass S g i)
    (sz : S.card^2=N) : mass S g 1 * q ≠ N := by
  intro full
  have bal : mass S g 0 = mass S g 1 := by
    have eq : ∑ i, mass S g i = N := (sum_fiberwise univ g (nu S)).trans ((sum_nu_eq S).trans sz)
    have con : ∑ _i : ZMod q, mass S g 1 = N := by
      rw [sum_const,card_univ,ZMod.card,smul_eq_mul,mul_comm,full]
    rw [← add_sum_erase _ _ (mem_univ (0:ZMod q))] at eq con
    have rest : (∑ i ∈ univ.erase 0, mass S g i) = ∑ _i ∈ (univ : Finset (ZMod q)).erase 0, mass S g 1 :=
      sum_congr rfl fun i hi => (same i (mem_erase.mp hi).1).symm
    rw [rest] at eq
    exact add_right_cancel (eq.trans con.symm)
  obtain ⟨c,hf,hg⟩ := lift f g lt 0 1
  obtain ⟨l,hl⟩ := factor f hf
  let d := c^2
  have gd : g d = 1 := by simp [d,hg]
  have dp : d=(p:ZMod N)^2*l^2 := by rw [← mul_pow,← hl]
  let R (y : ZMod N) := y + 2*d*(1-y)
  let A := univ.filter (fun y => g y = 1)
  have ok (y) (hy : y ∈ A) : R y ∈ A := by simp [A,R,gd,(mem_filter.mp hy).2]
  have unit := regular f g e (x:=1-2*d) (by simp [d,hf]) (by
    rw [map_sub,map_one,map_mul,map_ofNat,gd,mul_one,show (1:ZMod q)-2= -1 by ring]
    simp)
  have inj : Function.Injective R := by
    intro x y he
    apply sub_eq_zero.mp
    apply unit.mul_right_inj.mp
    unfold R at he
    linear_combination he
  let V : A → A := fun x => ⟨R x, ok _ x.property⟩
  have bij : Function.Surjective V := Finite.surjective_of_injective (by
    intro x y h
    exact Subtype.ext (inj (congrArg Subtype.val h)))
  have idn : (∑ y ∈ A, (nu S y:ZMod N)*y) =
      ∑ y ∈ A, (nu S y:ZMod N)*R y := by
    symm
    refine sum_bij (fun y _ => R y) ok (fun _ _ _ _ h => inj h) ?_ ?_
    · intro y hy
      obtain ⟨x,hx⟩ := bij ⟨y,hy⟩
      exact ⟨x,x.property,congrArg Subtype.val hx⟩
    intro y hy
    have b : nu S (R y) = nu S y := flat f g lt e us (mem_filter.mp hy).2
      (by simp [(mem_filter.mp hy).2]) ⟨2*l^2*(1-y),by rw [dp]; ring⟩
    rw [b]
  have z : (∑ y ∈ A, (nu S y:ZMod N)*y)=0 := first g bal
  have form (y : ZMod N) : (nu S y:ZMod N)*R y =
      (1-2*d)*((nu S y:ZMod N)*y)+2*d*(nu S y:ZMod N) := by unfold R; ring
  simp_rw [form] at idn
  rw [sum_add_distrib,← mul_sum,← mul_sum,z,mul_zero,zero_add,← Nat.cast_sum] at idn
  have v := (h_ann g (mass S g 1) full.symm _).mp idn.symm
  rw [map_mul,map_ofNat,gd,mul_one] at v
  have dv := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using v)
  have := Nat.le_of_dvd (by decide : 0<2) dv
  omega

private def cell (f : ZMod N →+* ZMod p) (g : ZMod N →+* ZMod q)
    (i : ZMod p) (j : ZMod q) := univ.filter (fun y => f y = i ∧ g y = j)

private lemma cells (f : ZMod N →+* ZMod p) (g : ZMod N →+* ZMod q)
    (lt : p ≠ q) (e : N=p^2*q^(r+1)) (i : ZMod p) (j : ZMod q) :
    (cell f g i j).card = p*q^r := by
  have eq (z : ZMod p × ZMod q) :
      (univ.filter (fun y => (f y,g y)=z)).card = (cell f g i j).card := by
    obtain ⟨x,a,b⟩ := lift f g lt (i-z.1) (j-z.2)
    refine card_bij' (fun y _ => y+x) (fun y _ => y-x) ?_ ?_ ?_ ?_
    · intro y h
      obtain ⟨u,v⟩ := Prod.mk.inj (show (f y,g y)=(z.1,z.2) from (mem_filter.mp h).2)
      simp [cell,a,b,u,v]
    · intro y h
      obtain ⟨u,v⟩ := (mem_filter.mp h).2
      simp [a,b,u,v]
    · intros; abel
    · intros; abel
  have num := card_eq_sum_card_fiberwise (s:=univ) (t:=univ)
      (f:=fun y => (f y,g y)) (fun _ _ => mem_univ _)
  simp_rw [eq] at num
  rw [card_univ,ZMod.card,sum_const,card_univ,Fintype.card_prod,ZMod.card,ZMod.card,smul_eq_mul] at num
  have pos := Nat.mul_pos (NeZero.pos p) (NeZero.pos q)
  exact Nat.eq_of_mul_eq_mul_left pos (by rw [← num,e,pow_succ]; ring)

private lemma bound (f : ZMod N →+* ZMod p) (g : ZMod N →+* ZMod q)
    (lt : p ≠ q) (large : 2 < q) (e : N=p^2*q^(r+1))
    (ht : IsFormallyDual S T) (sz : S.card = T.card) (sc : p ∣ S.card)
    (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) :
    mass S g 1 ≤ (p-1)*(p*q^r) := by
  have same := spread f g lt e us
  have E := count_formula g (p^2*q^r) (by rw [e,pow_succ]; ring) ht sz same
  have sq : S.card^2=N := by rw [pow_two]; exact (congrArg (S.card * ·) sz).trans (card_mul_card_eq ht)
  have pd : p ∣ mass S g 1 := by
    have d : p ∣ q * mass S g 1 := by
      apply (Nat.dvd_add_left (dvd_mul_of_dvd_left sc (nu T (↑(p^2*q^r) : ZMod N)))).mp
      rw [← E]
      exact dvd_pow sc (by decide)
    exact ((Fact.out (p:=p.Prime)).dvd_mul.mp d).resolve_left (fun h => lt
      ((Nat.prime_dvd_prime_iff_eq (Fact.out (p:=p.Prime)) (Fact.out (p:=q.Prime))).mp h))
  have cp := (Nat.coprime_primes (Fact.out (p:=p.Prime)) (Fact.out (p:=q.Prime))).mpr lt
  obtain ⟨k,hk⟩ := (cp.pow_right r).mul_dvd_of_dvd_of_dvd pd (shift_sum f g lt e us)
  have L : mass S g 1 * q < N := by
    apply lt_of_le_of_ne _ (unequal f g lt large e us same sq)
    rw [mul_comm]
    omega
  have kp : k<p := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (p*q^r*q))
    calc
      _ = mass S g 1 * q := by rw [hk]; ring
      _ < N := L
      _ = _ := by rw [e,pow_succ]; ring
  rw [hk,mul_comm]
  exact Nat.mul_le_mul_right _ (by omega)

private lemma forced (f : ZMod N →+* ZMod p) (g : ZMod N →+* ZMod q)
    (lt : p ≠ q) (large : 2 < q) (e : N=p^2*q^(r+1))
    (ht : IsFormallyDual S T) (sz : S.card = T.card) (sc : p ∣ S.card)
    (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) (one : nu S 1=1)
    (j : ZMod q) (jn : j ≠ 0) :
    mass S g j = (p-1)*(p*q^r) ∧ (∀ y : ZMod N, f y=0 → g y=j → nu S y=0) := by
  let F (i : ZMod p) := ∑ y ∈ cell f g i j, nu S y
  have all : mass S g j = ∑ i, F i := by
    rw [mass,← sum_fiberwise _ f]
    apply sum_congr rfl
    intro i _
    unfold F cell
    rw [filter_filter]
    simp only [and_comm]
  have val (i : ZMod p) (hi : i ∈ univ.erase 0) : F i=p*q^r := by
    have h : F i=∑ _y ∈ cell f g i j, 1 := by
      apply sum_congr rfl
      intro y hy
      obtain ⟨a,b⟩ := (mem_filter.mp hy).2
      obtain ⟨u,rfl⟩ := regular f g e (x:=y) (by rw [a];exact (mem_erase.mp hi).1) (by rwa [b])
      simpa only [mul_one,one] using us u 1
    rw [h,sum_const,cells f g lt e,smul_eq_mul,mul_one]
  rw [← add_sum_erase _ _ (mem_univ (0:ZMod p)),sum_congr rfl val,
      sum_const,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,smul_eq_mul] at all
  have upper := bound f g lt large e ht sz sc us
  rw [spread f g lt e us j jn] at upper
  have z : F 0=0 := by omega
  refine ⟨by omega,fun y a b => ?_⟩
  exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp z y (by simp [cell,a,b])

theorem exclude :
  ∀ (N p q r : ℕ) [NeZero N], p.Prime → q.Prime → p ≠ q → 2 < q →
    N=p^2*q^(r+1) → ∀ S T : Finset (ZMod N), IsFormallyDual S T →
    S.card = T.card → p ∣ S.card →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) → nu S 1 = 1 →
    ∀ y : ZMod N, p ∣ y.val → ¬ q ∣ y.val → nu S y = 0 := by
  intro N p q r _ hp hq lt large e S T ht sz sc us one y py qy
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact q.Prime := ⟨hq⟩
  have pd : p ∣ N := by rw [e]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
  have qd : q ∣ N := by rw [e]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  let f := ZMod.castHom pd (ZMod p)
  let g := ZMod.castHom qd (ZMod q)
  exact (forced f g lt large e ht sz sc us one (g y) (mt (vanish g y).mp qy)).2 y
    ((vanish f y).mpr py) rfl

end SquarePair

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1.H1 := SquarePair.exclude
