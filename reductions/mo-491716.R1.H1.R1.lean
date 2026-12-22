import OMAReductions.R_mo_491716_R1
import Mathlib
import Mathlib.Tactic.ComputeDegree

/-! Prime support of the Bell period. We distinguish simple prime factors
of Q(p) from repeated ones by the Fermat quotient to base p. For either
case the residual test is an explicit binomial sum modulo p. Evaluating
ratios of split monic polynomials with j distinct poles gives a lower
bound on the cofactor for every j ≤ p. The case j=0 recovers the positive
multiset bound in the parent reduction. See Montgomery, Nahm and Wagstaff,
The period of the Bell numbers modulo a prime, for the period conjecture.
-/

-- Credit: @nixhound
open Finset Polynomial OMA.S_mo_491716 OMA.BellProjective
namespace OMA.R_mo_491716_R1_H1_R1

/-- The scalar test for simple prime factors of the projective exponent. -/
def H1 : Prop := ∀ p ℓ : ℕ, p.Prime → 13 < p → ¬(Q p).Prime → ℓ.Prime → ℓ ∣ Q p →
  ¬ℓ^2 ∣ p^(ℓ-1)-1 →
  let u := Q p / ℓ
  let B := fun n : ℕ => ∑ j ∈ range (n+1),
    if (p-1)*(j+1) ≤ n then (j.choose (n-(p-1)*(j+1)) : ZMod p) else 0
  (∀ j ≤ p, p.choose j * ((p-j)+(p-j)-1).choose (p-j) ≤ u) →
  (∀ t v : ℕ, (p.digits (u*t+v)).sum<p → (p.digits v).sum<p →
    (p.digits (u*t+v)).sum=(p.digits v).sum) →
  ∃ i < p, B (u+i) ≠ (if p-1=i then 1 else 0)

/-- The scalar test when the base-p Fermat quotient vanishes modulo ℓ. -/
def H2 : Prop := ∀ p ℓ : ℕ, p.Prime → 13 < p → ¬(Q p).Prime → ℓ.Prime → ℓ ∣ Q p →
  ℓ^2 ∣ p^(ℓ-1)-1 →
  let u := Q p / ℓ^(padicValNat ℓ (p^(ℓ-1)-1))
  let B := fun n : ℕ => ∑ j ∈ range (n+1),
    if (p-1)*(j+1) ≤ n then (j.choose (n-(p-1)*(j+1)) : ZMod p) else 0
  (∀ j ≤ p, p.choose j * ((p-j)+(p-j)-1).choose (p-j) ≤ u) →
  (∀ t v : ℕ, (p.digits (u*t+v)).sum<p → (p.digits v).sum<p →
    (p.digits (u*t+v)).sum=(p.digits v).sum) →
  ∃ i < p, B (u+i) ≠ (if p-1=i then 1 else 0)

theorem signed_packing {α G : Type*} [Fintype α] [DecidableEq α] [AddCommGroup G]
    [Fintype G] (n j : ℕ) (hj : j ≤ n) (w : α → G)
    (uniq : ∀ s t : Multiset α, s.card=n → t.card=n →
      (s.map w).sum=(t.map w).sum → s=t) :
    (Fintype.card α).choose j * (Fintype.card α-j+(n-j)-1).choose (n-j) ≤ Fintype.card G := by
  classical
  let U := (univ : Finset α).powersetCard j
  let T := (b : ↥U) × Sym (↥(b.valᶜ) : Type _) (n-j)
  let value (z : T) := (z.2.val.map fun x => x.val).map w
  let f (z : T) := (value z).sum - (z.1.val.val.map w).sum
  have inject : Function.Injective f := by
    rintro ⟨b,s⟩ ⟨c,t⟩ eq
    let S := s.val.map fun x => x.val
    let R := t.val.map fun x => x.val
    have hb := (Finset.mem_powersetCard.mp b.property).2
    have hc := (Finset.mem_powersetCard.mp c.property).2
    change (S.map w).sum - (b.val.val.map w).sum = (R.map w).sum - (c.val.val.map w).sum at eq
    have hs : (S+c.val.val).card=n := by
      rw [Multiset.card_add,Multiset.card_map,s.property,show c.val.val.card=j from hc]; omega
    have ht : (R+b.val.val).card=n := by
      rw [Multiset.card_add,Multiset.card_map,t.property,show b.val.val.card=j from hb]; omega
    have cross := uniq _ _ hs ht (by simpa only [Multiset.map_add,Multiset.sum_add] using sub_eq_sub_iff_add_eq_add.mp eq)
    have sub : b.val ⊆ c.val := by
      intro x hx
      have mem : x ∈ S+c.val.val := cross ▸ Multiset.mem_add.mpr (Or.inr hx)
      rcases Multiset.mem_add.mp mem with inS | inC
      · obtain ⟨y,_,rfl⟩ := Multiset.mem_map.mp inS
        exact (Finset.mem_compl.mp y.property hx).elim
      · exact inC
    have same : b=c := Subtype.ext (Finset.eq_of_subset_of_card_le sub (hc.trans hb.symm).le)
    subst c
    have rest : S=R := add_right_cancel cross
    have st : s=t := Subtype.ext (Multiset.map_injective Subtype.val_injective rest)
    subst t; rfl
  have bound := Fintype.card_le_of_injective f inject
  have each (b : ↥U) : Fintype.card (Sym (↥(b.valᶜ) : Type _) (n-j)) =
      (Fintype.card α-j+(n-j)-1).choose (n-j) := by
    rw [Sym.card_sym_eq_choose,Fintype.card_coe,Finset.card_compl,(Finset.mem_powersetCard.mp b.property).2]
  change Fintype.card ((b : ↥U) × Sym (↥(b.valᶜ) : Type _) (n-j)) ≤ Fintype.card G at bound
  rw [Fintype.card_sigma] at bound
  simp_rw [each] at bound
  simpa [U,Finset.card_powersetCard] using bound


theorem signed_artin_cofactor_bound {p u : ℕ} [Fact p.Prime] (j : ℕ) (hj : j ≤ p) (hu : 0 < u)
    (irred : Irreducible (X^p-X-1 : (ZMod p)[X]))
    (deg : (X^p-X-1 : (ZMod p)[X]).natDegree=p)
    (dv : (X^p-X-1 : (ZMod p)[X]) ∣ X^u-1) :
    p.choose j * ((p-j)+(p-j)-1).choose (p-j) ≤ u := by
  classical
  let A := (X^p-X-1 : (ZMod p)[X])
  let : Fact (Irreducible A) := ⟨irred⟩
  let E := AdjoinRoot A
  let : NeZero u := ⟨hu.ne'⟩
  let θ := AdjoinRoot.root A
  have atRoot : aeval θ A=0 := by simp [θ,AdjoinRoot.aeval_eq]
  have su : θ^p=θ+1 := by
    change aeval θ (X^p-X-1 : (ZMod p)[X])=0 at atRoot
    simp only [map_sub,map_pow,aeval_X,map_one] at atRoot
    linear_combination atRoot
  have order : θ^u=1 := by
    have ev := (irred.dvd_iff_aeval_eq_zero atRoot).mpr dv
    apply sub_eq_zero.mp
    simpa using ev
  let w (a : ZMod p) := p^(-a).val
  let r (a : ZMod p) : ZMod u := w a
  let poly (s : Multiset (ZMod p)) := (s.map fun a => X-C a).prod
  let : CharP E p := charP_of_injective_algebraMap (algebraMap (ZMod p) E).injective p
  have term (a : ZMod p) : θ^(w a)=θ-algebraMap (ZMod p) E a := by
    have cast := congrArg (algebraMap (ZMod p) E) (ZMod.natCast_zmod_val (-a))
    rw [map_natCast,map_neg] at cast
    dsimp only [w]
    rw [frob_iter su,cast,sub_eq_add_neg]
  have eval (s : Multiset (ZMod p)) : aeval θ (poly s)=θ^(s.map w).sum := by
    induction s using Multiset.induction_on with
    | empty => simp [poly]
    | cons a s ih =>
      simp only [poly,Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons]
      change aeval θ ((X-C a)*poly s) = θ^(w a+(s.map w).sum)
      rw [map_mul,map_sub,aeval_X,aeval_C,ih,pow_add,term]
  have cast (s : Multiset (ZMod p)) : (((s.map w).sum : ℕ) : ZMod u)=(s.map r).sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [r,ih]
  have uniq (s t : Multiset (ZMod p)) (hs : s.card=p) (ht : t.card=p)
      (eq : (s.map r).sum=(t.map r).sum) : s=t := by
    rw [←cast,←cast] at eq
    have powers := pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).mp eq) order
    have van : aeval θ (poly s-poly t)=0 := by rw [map_sub,eval,eval,powers,sub_self]
    have divides := (irred.dvd_iff_aeval_eq_zero atRoot).mp van
    have mon (m : Multiset (ZMod p)) (card : m.card=p) : IsMonicOfDegree (poly m) p :=
      ⟨(natDegree_multiset_prod_X_sub_C_eq_card _).trans card,monic_multisetProd_X_sub_C _⟩
    have same : poly s=poly t := by
      by_contra h
      have upper := (mon s hs).natDegree_sub_lt (Fact.out : p.Prime).ne_zero (mon t ht)
      have lower := natDegree_le_of_dvd divides (sub_ne_zero.mpr h)
      rw [deg] at lower
      omega
    simpa only [poly,roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots same
  simpa only [ZMod.card] using signed_packing p j hj r uniq


theorem power_period_coeff_criterion {K : Type*} [Field K] (f : K[X])
    (hf : f.Monic) (d : ℕ) (hd : f.natDegree=d) (hpos : 0<d) (u : ℕ) :
    ¬ f ∣ X^u-1 ↔ ∃ i < d,
      ((X^(u+i) %ₘ f).coeff (d-1)) ≠ ((X^i %ₘ f).coeff (d-1)) := by
  have shift (i : ℕ) : (X^u-1 : K[X])*X^i=X^(u+i)-X^i := by rw [pow_add]; ring
  have rem (i : ℕ) : (((X^u-1) %ₘ f) * X^i) %ₘ f = (X^(u+i)-X^i) %ₘ f := by
    apply modByMonic_eq_of_dvd_sub hf
    rw [←shift,←sub_mul]
    exact dvd_mul_of_dvd_left (dvd_modByMonic_sub _ _) _
  constructor
  · intro hn
    let r : K[X] := (X^u-1) %ₘ f
    have nz : r ≠ 0 := fun h => hn ((modByMonic_eq_zero_iff_dvd hf).mp h)
    have nf : f≠1 := by rintro rfl; simp at hd; omega
    have low : r.natDegree < d := hd ▸ natDegree_modByMonic_lt _ hf nf
    let i := d-1-r.natDegree
    have sum : r.natDegree+i=d-1 := by dsimp [i]; omega
    have pn : (r*X^i).natDegree=d-1 := by rw [natDegree_mul nz (pow_ne_zero i X_ne_zero),natDegree_X_pow,sum]
    have self : (r*X^i) %ₘ f = r*X^i := by
      apply (modByMonic_eq_self_iff hf).mpr
      rw [degree_eq_natDegree (mul_ne_zero nz (pow_ne_zero _ X_ne_zero)),degree_eq_natDegree hf.ne_zero,pn,hd]
      exact_mod_cast (show d-1<d by omega)
    have coef : (r*X^i).coeff (d-1) ≠ 0 := by
      rw [←pn,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (mul_ne_zero nz (pow_ne_zero _ X_ne_zero))
    refine ⟨i,by dsimp [i]; omega,?_⟩
    intro eq
    apply coef
    rw [←self]
    change (((((X^u-1) %ₘ f)*X^i) %ₘ f).coeff (d-1))=0
    rw [rem,sub_modByMonic,coeff_sub,eq,sub_self]
  · rintro ⟨i,_,different⟩ div
    apply different
    have z := (modByMonic_eq_zero_iff_dvd hf).mpr div
    have h := rem i
    rw [z,zero_mul,zero_modByMonic,sub_modByMonic] at h
    exact congrArg (fun q : K[X] => q.coeff (d-1)) (sub_eq_zero.mp h.symm)

theorem artin_power_coeff_rec {K : Type*} [Field K] (p n : ℕ)
    (hf : (X^p-X-1 : K[X]).Monic) (i : ℕ) :
    ((X^(n+p) %ₘ (X^p-X-1 : K[X])).coeff i) =
      ((X^(n+1) %ₘ (X^p-X-1 : K[X])).coeff i) + ((X^n %ₘ (X^p-X-1 : K[X])).coeff i) := by
  let f : K[X] := X^p-X-1
  have h : X^(n+p) %ₘ f = (X^(n+1)+X^n) %ₘ f := by
    apply modByMonic_eq_of_dvd_sub hf
    refine ⟨X^n,?_⟩
    rw [pow_add,pow_succ]
    ring
  rw [add_modByMonic] at h
  exact congrArg (fun q : K[X] => q.coeff i) h

theorem artin_power_coeff_init {K : Type*} [Field K] (p n : ℕ) (hn : n<p)
    (hf : (X^p-X-1 : K[X]).Monic) (hd : (X^p-X-1 : K[X]).natDegree=p) :
    ((X^n %ₘ (X^p-X-1 : K[X])).coeff (p-1)) = if p-1=n then 1 else 0 := by
  have h : (X^n %ₘ (X^p-X-1 : K[X])) = X^n := by
    apply (modByMonic_eq_self_iff hf).mpr
    rw [degree_X_pow,degree_eq_natDegree hf.ne_zero,hd]
    exact_mod_cast hn
  rw [h,coeff_X_pow]

theorem artin_scalar_sequence (p : ℕ) (hp : p.Prime) :
    ∃ B : ℕ → ZMod p,
      (∀ j < p, B j = if p-1=j then 1 else 0) ∧
      (∀ j, B (j+p) = B (j+1) + B j) ∧
      (∀ u, (X^p-X-1 : (ZMod p)[X]) ∣ X^u-1 ↔ ∀ j, B (u+j) = B j) := by
  let : Fact p.Prime := ⟨hp⟩
  let f := (X^p-X-1 : (ZMod p)[X])
  have low : (X : (ZMod p)[X]).degree < (X^p : (ZMod p)[X]).degree := by
    rw [degree_X,degree_X_pow]
    exact_mod_cast hp.one_lt
  have deg : (X^p-X : (ZMod p)[X]).degree = p := by rw [degree_sub_eq_left_of_degree_lt low,degree_X_pow]
  have const : (1 : (ZMod p)[X]).degree < (X^p-X : (ZMod p)[X]).degree := by
    rw [degree_one,deg]
    exact_mod_cast hp.pos
  have mon : f.Monic := ((monic_X.pow p).sub_of_left low).sub_of_left const
  have fd : f.natDegree=p := natDegree_eq_of_degree_eq_some (by dsimp [f]; rw [degree_sub_eq_left_of_degree_lt const,deg])
  let B (n : ℕ) := (X^n %ₘ f).coeff (p-1)
  refine ⟨B,fun j hj => artin_power_coeff_init p j hj mon fd,fun n => artin_power_coeff_rec p n mon _,?_⟩
  intro u
  constructor
  · intro h j
    have div : f ∣ X^(u+j)-X^j := by
      simpa only [sub_mul,one_mul,←pow_add] using dvd_mul_of_dvd_left h (X^j)
    exact congrArg (fun q : (ZMod p)[X] => q.coeff (p-1)) (modByMonic_eq_of_dvd_sub mon div)
  · intro h
    by_contra hn
    obtain ⟨j,_,diff⟩ := (power_period_coeff_criterion f mon p fd hp.pos u).mp hn
    exact diff (h j)

theorem artin_scalar_sequence_unique {K : Type*} [Add K] {p : ℕ} (hp : 1<p)
    {B C : ℕ → K} (init : ∀ j < p, B j=C j)
    (rb : ∀ j, B (j+p)=B (j+1)+B j) (rc : ∀ j, C (j+p)=C (j+1)+C j) : B=C := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<p
    · exact init n small
    · let j := n-p
      have eq : n=j+p := by dsimp [j]; omega
      have a : B (j+1)=C (j+1) := ih _ (by omega)
      have b : B j=C j := ih _ (by omega)
      rw [eq,rb,rc,a,b]

theorem artin_binomial_sequence (p : ℕ) (hp : 1<p) :
    let B (n : ℕ) := ∑ j ∈ range (n+1),
      if (p-1)*(j+1) ≤ n then (j.choose (n-(p-1)*(j+1)) : ZMod p) else 0
    (∀ n < p, B n = if p-1=n then 1 else 0) ∧
    (∀ n, B (n+p) = B (n+1)+B n) := by
  intro B
  let lev (j n : ℕ) : ZMod p := if (p-1)*(j+1) ≤ n then j.choose (n-(p-1)*(j+1)) else 0
  have lb (j : ℕ) : j+1 ≤ (p-1)*(j+1) := by
    simpa using Nat.mul_le_mul_right (j+1) (show 1≤p-1 by omega)
  have van (j n : ℕ) (h : n≤j) : lev j n=0 := by
    dsimp [lev]
    rw [if_neg (by have := lb j; omega)]
  have padded (n m : ℕ) (h : n+1≤ m) : B n = ∑ j ∈ range m,lev j n := by
    change (∑ j ∈ range (n+1), lev j n) = _
    apply sum_subset (range_mono h)
    intro j _ hj
    exact van j n (by simp only [mem_range] at hj; omega)
  have step (j n : ℕ) : lev (j+1) (n+p) = lev j (n+1) + lev j n := by
    let k := (p-1)*(j+1)
    have shift : (p-1)*(j+1+1)=k+(p-1) := by simp [k,Nat.mul_add]
    change (if (p-1)*(j+1+1)≤n+p then ((j+1).choose (n+p-(p-1)*(j+1+1)) : ZMod p) else 0) =
      (if k≤n+1 then (j.choose (n+1-k) : ZMod p) else 0) + (if k≤n then (j.choose (n-k) : ZMod p) else 0)
    rw [shift]
    rcases lt_trichotomy k (n+1) with l | e | g
    · rw [if_pos (by omega),if_pos (by omega),if_pos (by omega)]
      rw [show n+p-(k+(p-1))=n-k+1 by omega,show n+1-k=n-k+1 by omega,Nat.choose_succ_succ]
      push_cast
      abel
    · rw [e]
      simp [show n+p-(n+1+(p-1))=0 by omega,show n+1+(p-1)≤n+p by omega]
    · simp [show ¬k+(p-1)≤n+p by omega,show ¬k≤n+1 by omega,show ¬k≤n by omega]
  constructor
  · intro n hn
    change (∑ j ∈ range (n+1),lev j n)=_
    rw [sum_eq_single 0]
    · by_cases eq : p-1=n
      · simp [lev,eq]
      · simp [lev,eq,show ¬p-1≤n by omega]
    · intro j _ hj
      have big : p-1 < (p-1)*(j+1) := by
        simpa using Nat.mul_lt_mul_of_pos_left (show 1<j+1 by omega) (show 0<p-1 by omega)
      simp [lev,show ¬(p-1)*(j+1)≤n by omega]
    · simp
  · intro n
    change (∑ j ∈ range (n+p+1),lev j (n+p))=_
    rw [Finset.sum_range_succ',show lev 0 (n+p)=0 by simp [lev,show n+p-(p-1)=n+1 by omega],add_zero]
    simp_rw [step]
    rw [sum_add_distrib,←padded (n+1) (n+p) (by omega),←padded n (n+p) (by omega)]

theorem bell_factor_valuation {p ℓ : ℕ} [Fact p.Prime] (prime : ℓ.Prime) (d : ℓ ∣ Q p) :
    padicValNat ℓ (Q p) = padicValNat ℓ (p^(ℓ-1)-1) := by
  let : Fact ℓ.Prime := ⟨prime⟩
  have hp : p.Prime := Fact.out
  have ppos := hp.pos
  have pone := hp.one_lt
  have ell := prime.one_lt
  obtain ⟨m, hm⟩ := index_congruence prime d
  have mp : 0 < m := by
    by_contra! h
    have hz : m = 0 := Nat.le_zero.mp h
    rw [hz,mul_zero] at hm
    omega
  have pl : p < ℓ := by have := Nat.le_mul_of_pos_right p mp; omega
  have ml : m < ℓ := by have := Nat.le_mul_of_pos_left m ppos; omega
  have ellNotP : ¬ ℓ ∣ p := fun dvd => (Nat.le_of_dvd ppos dvd).not_gt pl
  have hnot : ¬ℓ ∣ p-1 := fun dvd => by have := Nat.le_of_dvd (by omega : 0 < p-1) dvd; omega
  have mn : ¬ℓ ∣ m := fun dvd => (Nat.le_of_dvd mp dvd).not_gt ml
  have base : ℓ ∣ p^p-1 := (sub_mul_Q p) ▸ d.mul_left (p-1)
  have exp := padicValNat.pow_sub_pow (p:=ℓ) (x:=p^p) (y:=1)
    (prime.odd_of_ne_two (by omega)) (Nat.one_lt_pow hp.ne_zero pone) base
    (fun dvd => ellNotP (prime.dvd_of_dvd_pow dvd)) mp.ne'
  rw [one_pow,padicValNat.eq_zero_of_not_dvd mn,add_zero,←pow_mul,←hm,←sub_mul_Q p,
    padicValNat.mul (by omega) (by have := one_lt_Q p; omega),padicValNat.eq_zero_of_not_dvd hnot,
    zero_add] at exp
  exact exp.symm

set_option maxHeartbeats 1800000 in
lemma bell_13_support_53 (e : ℕ) (he : (476218721057 : ℕ) = e) : ¬ (X^13-X-1 : (ZMod 13)[X]) ∣ X^e-1 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let E := AlgebraicClosure (ZMod 13)
  let : CharP E 13 := charP_of_injective_algebraMap (algebraMap (ZMod 13) E).injective 13
  obtain ⟨x,hart⟩ := IsAlgClosed.exists_aeval_eq_zero E (X^13-X-1 : (ZMod 13)[X])
    (degree_pos_of_irreducible (artin_irreducible 13)).ne'
  have orbit : x^13 = x+1 := by
    have h := hart
    simp only [map_sub,map_pow,aeval_X,map_one] at h
    linear_combination h
  intro hdiv
  have reduce_eval (n : ℕ) (hdiv : (X^13-X-1 : (ZMod 13)[X]) ∣ X^n-1) : x^n=1 := by
    have h := ((artin_irreducible 13).dvd_iff_aeval_eq_zero hart).mpr hdiv
    change aeval x (X^n-1 : (ZMod 13)[X]) = 0 at h
    simpa only [map_sub,map_pow,aeval_X,map_one,sub_eq_zero] using h
  have one := reduce_eval e hdiv
  have expansion : x^e = x * (x+1)^10 * (x+2)^12 * (x+3) * (x+4)^6 * (x+5)^2 * (x+6)^4 * (x+7)^10 * (x+8)^11 * (x+9)^5 * (x+10)^3 := by
    conv_lhs => rw [←he,show (476218721057 : ℕ) = 13^0*1 + 13^1*10 + 13^2*12 + 13^3*1 + 13^4*6 + 13^5*2 + 13^6*4 + 13^7*10 + 13^8*11 + 13^9*5 + 13^10*3 by decide]
    simp only [pow_add,pow_mul,frob_iter orbit]
    norm_num
  rw [expansion] at one
  let R : (ZMod 13)[X] := 10 + 4*X + 11*X^2 + 5*X^3 + 10*X^4 + 6*X^5 + 12*X^6 + 6*X^7 + 2*X^8 + 2*X^9 + 9*X^10 + 10*X^11 + 12*X^12
  have char13 : (13:E)=0 := CharP.cast_eq_zero E 13
  have certificate : x * (x+1)^10 * (x+2)^12 * (x+3) * (x+4)^6 * (x+5)^2 * (x+6)^4 * (x+7)^10 * (x+8)^11 * (x+9)^5 * (x+10)^3 = 10 + 4*x + 11*x^2 + 5*x^3 + 10*x^4 + 6*x^5 + 12*x^6 + 6*x^7 + 2*x^8 + 2*x^9 + 9*x^10 + 10*x^11 + 12*x^12 + (x^13-x-1)*(10 + 12*x + 12*x^2 + 11*x^3 + 3*x^4 + 2*x^5 + x^6 + 10*x^8 + 2*x^10 + 8*x^11 + 4*x^13 + 12*x^14 + 11*x^15 + 6*x^16 + 3*x^17 + 11*x^18 + 5*x^19 + 7*x^20 + 5*x^21 + 9*x^22 + 4*x^23 + 8*x^24 + 10*x^25 + 3*x^26 + 12*x^27 + 12*x^28 + 9*x^29 + 5*x^30 + 9*x^31 + 8*x^32 + x^33 + 11*x^34 + x^35 + 4*x^36 + 8*x^37 + 12*x^38 + 11*x^39 + 12*x^40 + 8*x^42 + x^43 + 10*x^44 + 2*x^45 + 12*x^46 + 12*x^47 + 10*x^48 + 10*x^49 + x^50 + 3*x^51 + x^52) + 13*(17973208516131928854729012696741415386*x + 405459893227612707723210175713116160001*x^2 + 4446295925423909748078334287196354087386*x^3 + 31593370704195155167807875629452281068308*x^4 + 163596662666918295924875042961430831935803*x^5 + 658331342202112934240099147494808653740819*x^6 + 2143964479858218201083471902830732375127591*x^7 + 5810465652522150861879741341751262025250344*x^8 + 13374030486263158929498804566972934079542824*x^9 + 26551781334620030526767040249817277271759005*x^10 + 46023735913220744576263269959592244347404288*x^11 + 70335157992489824802278978271916723698320620*x^12 + 95531981111374368235986054301277572306446178*x^13 + 116095258355080690100729903868995489387068180*x^14 + 126946785092784806078722745353686284522447479*x^15 + 125505751317611862671178960327080062975858846*x^16 + 112653031658864174478446156162894667365079198*x^17 + 92134701097976760235762074405958733959770428*x^18 + 68876202897308202378722076111109921239244171*x^19 + 47192932353514372505583983504432441840218428*x^20 + 29709731773766208607618772546793917487750538*x^21 + 17221149157082187819370920587892475491798726*x^22 + 9208434681486461880235875244110345847988855*x^23 + 4549797661005961263992881629413842758056724*x^24 + 2080257708342389328577933709903689496971738*x^25 + 881291180806133026516630103185049083794669*x^26 + 346327051212187136097940399402151880033359*x^27 + 126368880622131424153562139892187940465665*x^28 + 42849088998075617825562626869500023863179*x^29 + 13511210298808060026971014379406214200439*x^30 + 3964119813729163718236097292196922040655*x^31 + 1082667155625911361120691203322110609468*x^32 + 275348765501163701782004120945120786314*x^33 + 65223609365702847527484184203737661275*x^34 + 14391397493791216215771700518051127107*x^35 + 2957804343487844846961396600495111759*x^36 + 566166417043231417739542446328603271*x^37 + 100905114735867007093046985636390112*x^38 + 16738132986311820088347866917606108*x^39 + 2582837673329706870502480987879659*x^40 + 370503558994050625334876689684107*x^41 + 49366741072265856063654284889367*x^42 + 6103682401507044536787222170072*x^43 + 699444576938125727547019252232*x^44 + 74185401077625979317754068699*x^45 + 7270898011095475508011487963*x^46 + 657280609962558485073527497*x^47 + 54684926508159278770020425*x^48 + 4176879238184907678085775*x^49 + 292041847703881916268495*x^50 + 18628823676777291621972*x^51 + 1079862065804897411139*x^52 + 56623169786353238578*x^53 + 2671161914856258242*x^54 + 112633441990309376*x^55 + 4212036392462207*x^56 + 138357863752831*x^57 + 3944532174050*x^58 + 96119106192*x^59 + 1961860310*x^60 + 32621739*x^61 + 424388*x^62 + 4051*x^63 + 25*x^64) := by ring
  rw [orbit,add_sub_cancel_left,sub_self,zero_mul,add_zero,char13,zero_mul,add_zero] at certificate
  let f := R-1
  have van : aeval x f = 0 := by
    dsimp [f,R]
    simp only [map_sub,map_add,map_mul,map_pow,map_one,map_ofNat,aeval_X]
    linear_combination one-certificate
  have divides := ((artin_irreducible 13).dvd_iff_aeval_eq_zero hart).mp van
  have fd : f.natDegree = 12 := by dsimp [f,R]; compute_degree!
  have nz : f ≠ 0 := fun h => by rw [h,natDegree_zero] at fd; contradiction
  have large := natDegree_le_of_dvd divides nz
  rw [fd,trinomial_degree (by decide : 1 < 13)] at large
  omega


lemma thirteen_cofactor (ℓ k u : ℕ) (hl : ℓ.Prime) (hq : Q 13=ℓ^(k+1)*u)
    (digits : ∀ t v : ℕ, (Nat.digits 13 (u*t+v)).sum<13 → (Nat.digits 13 v).sum<13 →
      (Nat.digits 13 (u*t+v)).sum=(Nat.digits 13 v).sum) : u=476218721057 := by
  have p53 : Nat.Prime 53 := by norm_num
  have p264031 : Nat.Prime 264031 := by norm_num
  have p1803647 : Nat.Prime 1803647 := by norm_num
  have eq : Q 13 = 53*264031*1803647 := by decide
  have divides : ℓ ∣ 53*264031*1803647 := eq ▸ hq ▸ dvd_mul_of_dvd_left
    (dvd_pow_self ℓ (show k+1 ≠ 0 by omega)) u
  have factors : ℓ=53 ∨ ℓ=264031 ∨ ℓ=1803647 := by
    rcases hl.dvd_mul.mp divides with h | h
    · rcases hl.dvd_mul.mp h with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hl p53).mp h)
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hl p264031).mp h))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hl p1803647).mp h))
  have simple : ¬ ℓ^2 ∣ Q 13 := by rcases factors with rfl | rfl | rfl <;> decide
  have k0 : k=0 := by
    by_contra! h
    apply simple
    rw [hq]
    exact dvd_mul_of_dvd_left (pow_dvd_pow ℓ (show 2≤k+1 by omega)) _
  subst k
  simp only [zero_add,pow_one] at hq
  rw [eq] at hq
  rcases factors with rfl | rfl | rfl
  · omega
  · have u0 : u=95593291 := by omega
    subst u
    have h := digits 17 6375694 (by decide) (by decide)
    exact False.elim ((by decide : (Nat.digits 13 (95593291*17+6375694)).sum ≠
      (Nat.digits 13 6375694).sum) h)
  · have u0 : u=13993643 := by omega
    subst u
    have h := digits 1 487799 (by decide) (by decide)
    exact False.elim ((by decide : (Nat.digits 13 (13993643*1+487799)).sum ≠
      (Nat.digits 13 487799).sum) h)

theorem main : H1 → H2 → OMA.R_mo_491716_R1.H1 := by
  intro simple repeated p ℓ k u hp hp11 composite hℓ _ eq co _ digits dv
  let : Fact p.Prime := ⟨hp⟩
  let : Fact ℓ.Prime := ⟨hℓ⟩
  have greater : 13 < p := by
    by_contra! h
    have not12 : p ≠ 12 := fun h => (by decide : ¬Nat.Prime 12) (h ▸ hp)
    have allowed : p = 13 := by omega
    subst p
    exact bell_13_support_53 u (thirteen_cofactor ℓ k u hℓ eq digits).symm dv
  have d : ℓ ∣ Q p := eq ▸ ((dvd_pow_self ℓ (Nat.succ_ne_zero k)).trans (dvd_mul_right _ _))
  have uPos : 0 < u := by
    have qpos := one_lt_Q p
    rw [eq] at qpos
    by_contra! h
    simp [show u=0 by omega] at qpos
  have pack := fun j (hj : j ≤ p) => signed_artin_cofactor_bound j hj uPos
    (artin_irreducible p) (trinomial_degree hp.one_lt) dv
  have val : padicValNat ℓ (p^(ℓ-1)-1) = k+1 := by
    rw [← bell_factor_valuation hℓ d,eq,padicValNat.mul (pow_ne_zero _ hℓ.ne_zero) uPos.ne',
      padicValNat.prime_pow,padicValNat.eq_zero_of_not_dvd co,Nat.add_zero]
  have nonzero : p^(ℓ-1)-1 ≠ 0 := by
    have powbig := Nat.one_lt_pow (by have := hℓ.one_lt; omega : ℓ-1 ≠ 0) hp.one_lt
    omega
  let B := fun n : ℕ => ∑ j ∈ range (n+1),
    if (p-1)*(j+1) ≤ n then (j.choose (n-(p-1)*(j+1)) : ZMod p) else 0
  obtain ⟨B',init,rec,period⟩ := artin_scalar_sequence p hp
  obtain ⟨binit,brec⟩ := artin_binomial_sequence p hp.one_lt
  have same : B=B' := artin_scalar_sequence_unique hp.one_lt (fun n hn => (binit n hn).trans (init n hn).symm) brec rec
  have allEq (i : ℕ) (hi : i < p) : B (u+i) = (if p-1=i then 1 else 0) := by
    rw [same,(period u).mp dv i,init i hi]
  have witness : ∃ i < p, B (u+i) ≠ (if p-1=i then 1 else 0) := by
    cases k with
    | zero =>
      have ordinary : ¬ℓ^2 ∣ p^(ℓ-1)-1 := by rw [padicValNat_dvd_iff_le nonzero,val]; decide
      have quo : Q p/ℓ = u := by rw [eq]; simp [hℓ.pos]
      have test := simple p ℓ hp greater composite hℓ d ordinary
      dsimp only at test
      rw [quo] at test
      exact test pack digits
    | succ k =>
      have exceptional : ℓ^2 ∣ p^(ℓ-1)-1 := (padicValNat_dvd_iff_le nonzero).mpr (by omega)
      have quo : Q p / ℓ^(padicValNat ℓ (p^(ℓ-1)-1)) = u := by
        rw [val,eq,Nat.mul_div_cancel_left _ (pow_pos hℓ.pos _)]
      have test := repeated p ℓ hp greater composite hℓ d exceptional
      dsimp only at test
      rw [quo] at test
      exact test pack digits
  obtain ⟨i,hi,miss⟩ := witness
  exact miss (allEq i hi)


end OMA.R_mo_491716_R1_H1_R1
