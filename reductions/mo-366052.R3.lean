import OMAStatements.S_mo_366052

/-!
# Order witnesses for the cyclic element-order equation

A support with n primes at least 13 has at most (n+1)^n assignments of their
exponents to check. For each such base p choose a different large prime,
7 or 11 and take a = orderOf(p mod q) / 4. All divisors d > 1 of 2*a+1
require distinct witnesses of order 2*d. A separate product test excludes
every terminal proper part except 3 at exponent one.

The height bound, normalization, small-prime valuations and local ratio
comparisons below are from @masmt555, adapted from the merged reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-366052.R1.lean (via LTS Wiki)
Original question: https://mathoverflow.net/questions/366052
-/

namespace OrderHeight366052
open scoped BigOperators

/- Among 2k base and power events there is an empty interval. Approximate each
factor by its exact value for a completed pair, by p/(p+1) for an open pair,
and by 1 if unseen. The error across a gap starting at t and ending at T is at
most k/T. With an open pair the approximant has odd numerator and even denominator.
With only unseen and completed pairs it strictly exceeds the answer until all
pairs are complete. Its nonzero rational gap is at least 1/(11(t+1)^k). -/
set_option maxHeartbeats 2000000 in
theorem bounded_support (s₀ : Finset ℕ) (a₀ : ℕ→ℕ)
    (hs₀ : (∀ p∈s₀, Nat.Prime p ∧ Odd p ∧ 0<a₀ p) ∧ ∀ p∉s₀, a₀ p=0)
    (e₀ : 11*(∏ p∈s₀,(p^(2*a₀ p+1)+1)/(p+1))=7*∏ p∈s₀,p^(2*a₀ p)) :
    ∀ p∈s₀,p^(2*a₀ p+1)<(fun t : ℕ => t+11*s₀.card*(t+1)^s₀.card+1)^[2*s₀.card] 2 := by
  classical
  let Atom := {z : ℕ×ℕ×ℕ // 1<z.1 ∧ 1<z.2.1 ∧ z.2.2*(z.1+1)=z.1*z.2.1+1 ∧ Odd z.1 ∧ Odd z.2.1 ∧ Odd z.2.2}
  let base (a : Atom) := a.1.1
  let square (a : Atom) := a.1.2.1
  let total (a : Atom) := a.1.2.2
  have p_gt (a : Atom) : 1<base a := a.2.1
  have q_gt (a : Atom) : 1<square a := a.2.2.1
  have bal (a : Atom) : total a*(base a+1)=base a*square a+1 := a.2.2.2.1
  have po (a : Atom) : Odd (base a) := a.2.2.2.2.1
  have qo (a : Atom) : Odd (square a) := a.2.2.2.2.2.1
  have fo (a : Atom) : Odd (total a) := a.2.2.2.2.2.2
  let x (a : Atom) := (base a)*(square a)
  let val (a : Atom) : ℚ := (total a) / ((square a):ℚ)
  let num (a : Atom) (t : ℕ) : ℕ := if (x a)<t then (total a) else if (base a)<t then (base a) else 1
  let den (a : Atom) (t : ℕ) : ℕ := if (x a)<t then (square a) else if (base a)<t then (base a)+1 else 1
  let approx (a : Atom) (t : ℕ) : ℚ := (num a) t / ((den a) t:ℚ)
  have fq (a : Atom) : (total a) < (square a) := by
    have h := (bal a)
    have hq := (q_gt a)
    by_contra! h'
    nlinarith [Nat.mul_le_mul_right ((base a)+1) h']
  have fp (a : Atom) : 0 < (total a) := by
    have h := (bal a)
    by_contra! H
    simp [Nat.eq_zero_of_le_zero H] at h
  have pqx (a : Atom) : (base a) ≤ (x a) ∧ (square a) ≤ (x a) := by
    have hp := (p_gt a)
    have hq := (q_gt a)
    dsimp only [x]
    constructor <;> nlinarith
  have val_mem (a : Atom) : 0<(val a) ∧ (val a)<1 := by
    have hq : (0:ℚ)<(square a) := by exact_mod_cast (lt_trans Nat.zero_lt_one (q_gt a))
    exact ⟨div_pos (by exact_mod_cast (fp a)) hq,(div_lt_one hq).mpr (by exact_mod_cast (fq a))⟩
  have den_pos (a : Atom) (t : ℕ) : 0<(den a) t := by
    dsimp only [den]
    split_ifs <;> first | exact lt_trans Nat.zero_lt_one (q_gt a) | omega
  have den_bound (a : Atom) (t : ℕ) : (den a) t ≤ t+1 := by
    have h := (pqx a)
    dsimp only [den]
    split_ifs <;> omega
  have approx_mem (a : Atom) (t : ℕ) : 0 ≤ (approx a) t ∧ (approx a) t ≤ 1 := by
    have h : (0:ℚ)<(den a) t := by exact_mod_cast (den_pos a) t
    refine ⟨div_nonneg (Nat.cast_nonneg _) h.le,(div_le_one h).mpr ?_⟩
    exact_mod_cast (show (num a) t ≤ (den a) t by
      dsimp only [num,den]
      split_ifs <;> first | exact (fq a).le | omega)
  have local_error (a : Atom) (t T : ℕ) (hT : 0<T)
      (hp : (base a)<t ∨ T≤(base a)) (hx : (x a)<t ∨ T≤(x a)) :
      |(val a)-(approx a) t| ≤ 1/(T:ℚ) := by
    have hq : (0:ℚ)<(square a) := by exact_mod_cast (lt_trans Nat.zero_lt_one (q_gt a))
    have hP : (0:ℚ)<(base a) := by exact_mod_cast (lt_trans Nat.zero_lt_one (p_gt a))
    have hU : (0:ℚ)<T := by exact_mod_cast hT
    have hb : ((total a):ℚ)*((base a)+1)=(base a)*(square a)+1 := by exact_mod_cast (bal a)
    by_cases ex : (x a)<t
    · simp [val,approx,num,den,ex]
    by_cases ep : (base a)<t
    · simp only [approx,num,den,ex,ep,if_true,if_false,Nat.cast_add,Nat.cast_one,val]
      have he : ((total a):ℚ)/(square a)-(base a)/((base a)+1) = 1/((square a)*((base a)+1)) := by
        field_simp
        linarith
      rw [he,abs_of_pos (by positivity)]
      apply one_div_le_one_div_of_le hU
      have hl : (T:ℚ) ≤ (base a)*(square a) := by exact_mod_cast (hx.resolve_left ex)
      nlinarith
    · simp only [approx,num,den,ex,ep,if_false,Nat.cast_one,div_one]
      rw [abs_of_nonpos (sub_nonpos.mpr (val_mem a).2.le)]
      have hpT : (T:ℚ)≤(base a) := by exact_mod_cast hp.resolve_left ep
      apply le_trans _ (one_div_le_one_div_of_le hU hpT)
      dsimp only [val]
      field_simp
      have hn : (0:ℚ)≤(total a) := by positivity
      have hfq : ((total a):ℚ)<(square a) := by exact_mod_cast (fq a)
      nlinarith
  have prod_error {ι : Type} (s : Finset ι) (u v : ι→ℚ) (e : ℚ)
      (hu : ∀ i∈s, 0≤u i ∧ u i≤1) (hv : ∀ i∈s, 0≤v i ∧ v i≤1)
      (hd : ∀ i∈s, |u i-v i|≤e) :
      |∏ i∈s, u i - ∏ i∈s, v i|≤ s.card*e := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hl : ∀ i∈s, 0≤u i ∧ u i≤1 := fun i hi => hu _ (Finset.mem_insert_of_mem hi)
      have hr : ∀ i∈s, 0≤v i ∧ v i≤1 := fun i hi => hv _ (Finset.mem_insert_of_mem hi)
      have H := ih hl hr (fun i hi => hd _ (Finset.mem_insert_of_mem hi))
      have Ua := hu a (Finset.mem_insert_self ..)
      have Da := hd a (Finset.mem_insert_self ..)
      have v0 := Finset.prod_nonneg (fun i hi => (hr i hi).1)
      have v1 := Finset.prod_le_one (fun i hi => (hr i hi).1) (fun i hi => (hr i hi).2)
      rw [Finset.prod_insert ha,Finset.prod_insert ha,Finset.card_insert_of_notMem ha,Nat.cast_add_one]
      calc
        _ = |u a*((∏ i∈s,u i)-(∏ i∈s,v i)) + (u a-v a)*(∏ i∈s,v i)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ s.card*e + e := by
          rw [abs_mul,abs_mul,abs_of_nonneg Ua.1,abs_of_nonneg v0]
          exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) Ua.2).trans H)
            ((mul_le_of_le_one_right (abs_nonneg _) v1).trans Da)
        _ = _ := by ring
  have odd_product {ι : Type} (s : Finset ι) {g : ι→ℕ} (hg : ∀ i∈s, Odd (g i)) : Odd (∏ i∈s,g i) := by
    exact s.prod_induction g Odd (fun _ _ => Odd.mul) (by decide) hg
  have empty_window {ι : Type} (s : Finset ι) (u : ι→Atom) (t T : ℕ)
      (heq : (∏ i∈s, (val (u i))) = 7/11)
      (hgap : 11*s.card*(t+1)^s.card < T)
      (hp : ∀ i∈s,(base (u i))<t ∨ T≤(base (u i)))
      (hx : ∀ i∈s,(x (u i))<t ∨ T≤(x (u i))) :
      ∀ i∈s, (x (u i))<t := by
    classical
    let N := ∏ i∈s, (num (u i)) t
    let D := ∏ i∈s, (den (u i)) t
    have dpos : 0<D := Finset.prod_pos (fun i _ => (den_pos (u i)) _)
    have db : D ≤ (t+1)^s.card := by
      simpa [D] using (Finset.prod_le_prod' (s:=s) (fun i _ => (den_bound (u i)) t))
    have hn : Odd N := odd_product s (fun i _ => by
      unfold num
      split_ifs <;> first | exact (fo (u i)) | exact (po (u i)) | decide)
    have hd : (0:ℚ)<D := by exact_mod_cast dpos
    have ht : (0:ℚ)<T := by exact_mod_cast (show 0<T by omega)
    have ha : (∏ i∈s,(approx (u i)) t) = (N:ℚ)/(D:ℚ) := by
      simp [approx,Finset.prod_div_distrib,N,D]
    have herr := prod_error s (fun i => (val (u i))) (fun i => (approx (u i)) t) (1/(T:ℚ))
      (fun i _ => ⟨(val_mem (u i)).1.le,(val_mem (u i)).2.le⟩)
      (fun i _ => (approx_mem (u i)) _) (fun i hi => (local_error (u i)) t T (by omega) (hp i hi) (hx i hi))
    rw [heq,ha] at herr
    have hg : (11:ℚ)*s.card*D<T := by
      exact_mod_cast (Nat.mul_le_mul_left (11*s.card) db).trans_lt hgap
    have herr' : |(7:ℚ)*D-11*N|<1 := by
      have E : (7:ℚ)*D-11*N = (7/11-(N:ℚ)/D)*(11*D) := by field_simp
      rw [E,abs_mul,abs_of_pos (by positivity : (0:ℚ)<11*D)]
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right herr (by positivity))
      field_simp
      linarith
    have E : 7*D=11*N := by
      rcases lt_trichotomy (7*D) (11*N) with h|h|h
      · have H : (7:ℚ)*D+1≤11*N := by exact_mod_cast h
        have := (abs_lt.mp herr').1
        linarith
      · exact h
      · have H : (11:ℚ)*N+1≤7*D := by exact_mod_cast h
        have := (abs_lt.mp herr').2
        linarith
    have hcomplete (i) (hi : i∈s) (hbase : (base (u i))<t) : (x (u i))<t := by
      by_contra hn'
      have evenDen : 2 ∣ (den (u i)) t := by
        simp only [den,hn',hbase,if_false,if_true]
        obtain ⟨j,hj⟩ := (po (u i))
        exact ⟨j+1, by omega⟩
      have h2 : 2 ∣ D := evenDen.trans (Finset.dvd_prod_of_mem _ hi)
      have oddL : Odd (11*N) := (by decide : Odd 11).mul hn
      exact oddL.not_two_dvd_nat (E ▸ (dvd_mul_of_dvd_right h2 7))
    have V (i) (hi : i∈s) : (val (u i)) ≤ (approx (u i)) t := by
      by_cases H : (x (u i))<t
      · simp [approx,num,den,val,H]
      · have hP : ¬(base (u i))<t := fun h => H (hcomplete i hi h)
        simpa [approx,num,den,H,hP] using (val_mem (u i)).2.le
    intro i hi
    by_contra H
    have hP : ¬(base (u i))<t := fun h => H (hcomplete i hi h)
    have strict : (val (u i))<(approx (u i)) t := by
      simpa [approx,num,den,H,hP] using (val_mem (u i)).2
    have inequality := Finset.prod_lt_prod (fun j (_ : j∈s) => (val_mem (u j)).1) V ⟨i,hi,strict⟩
    rw [heq,ha] at inequality
    have E' : (7:ℚ)*D=11*N := by exact_mod_cast E
    field_simp at inequality
    linarith
  let horizon (k j : ℕ) := (fun t : ℕ => t+11*k*(t+1)^k+1)^[j] 2
  have horizon_mono (k : ℕ) : StrictMono (horizon k) :=
    strictMono_nat_of_lt_succ (fun j => by simp [horizon, Function.iterate_succ_apply'])
  have height_bound {ι : Type} (s : Finset ι) (u : ι → Atom)
      (heq : (∏ i∈s, (val (u i))) = 7/11) :
      ∀ i∈s, (x (u i)) < horizon s.card (2*s.card) := by
    classical
    let b := horizon s.card
    let events := (s.image (fun i => (base (u i)))) ∪ (s.image (fun i => (x (u i))))
    have ce : events.card ≤ 2*s.card := by
      dsimp [events]
      exact (Finset.card_union_le ..).trans (by
        have h₁ := Finset.card_image_le (s:=s) (f:=fun i => (base (u i)))
        have h₂ := Finset.card_image_le (s:=s) (f:=fun i => (x (u i)))
        omega)
    have void : ∃ j ∈ Finset.range (2*s.card+1), ∀ e∈events, ¬(b j≤e ∧ e<b (j+1)) := by
      by_contra! h
      choose f hm he using h
      have cc := Finset.card_le_card_of_injective (s:=Finset.range (2*s.card+1)) (t:=events)
        (f:=fun j => ⟨f j.1 j.2, hm j.1 j.2⟩) (by
          intro i j hij
          have E := congrArg Subtype.val hij
          have hi := he i.1 i.2
          have hj := he j.1 j.2
          apply Subtype.ext
          dsimp at E
          rcases lt_trichotomy i.1 j.1 with hlt|H|hlt
          · have H := (horizon_mono s.card).monotone (Nat.succ_le_of_lt hlt)
            change b (i.1+1)≤b j.1 at H
            omega
          · exact H
          · have H := (horizon_mono s.card).monotone (Nat.succ_le_of_lt hlt)
            change b (j.1+1)≤b i.1 at H
            omega)
      rw [Finset.card_range] at cc
      omega
    obtain ⟨j,hj,hfree⟩ := void
    have hp (i) (hi : i∈s) : (base (u i))<b j ∨ b (j+1)≤(base (u i)) := by
      have hf := hfree (base (u i)) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
      omega
    have hx (i) (hi : i∈s) : (x (u i))<b j ∨ b (j+1)≤(x (u i)) := by
      have hf := hfree (x (u i)) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))
      omega
    have bound := empty_window s u (b j) (b (j+1)) heq
      (by dsimp only [b,horizon]; rw [Function.iterate_succ_apply']; omega) hp hx
    have hj' := Finset.mem_range.mp hj
    exact fun i hi => (bound i hi).trans_le ((horizon_mono _).monotone (by omega))
  let numerator (p a : ℕ) := (p^(2*a+1)+1)/(p+1)
  have num_spec (p a : ℕ) : numerator p a*(p+1) = p*p^(2*a)+1 := by
    have h : Odd (2*a+1) := ⟨a,rfl⟩
    have hd : p+1 ∣ p^(2*a+1)+1 := by
      simpa only [one_pow] using h.nat_add_dvd_pow_add_pow p 1
    simpa [numerator,pow_succ,mul_comm] using Nat.div_mul_cancel hd
  have num_odd (p a : ℕ) (hp : Odd p) : Odd (numerator p a) := by
    induction a with
    | zero => simp [numerator]
    | succ a ih =>
      have h := num_spec p (a+1)
      have g := num_spec p a
      have rr : p^(2*(a+1))=p^(2*a)*p^2 := by rw [show 2*(a+1)=2*a+2 by omega,pow_add]
      rw [rr] at h
      have e : numerator p (a+1)+p = p^2*numerator p a+1 := by
        apply Nat.eq_of_mul_eq_mul_right (show 0<p+1 by omega)
        nlinarith only [h,congrArg (fun x : ℕ => p^2*x) g]
      have oddR : Odd (p^2*numerator p a) := hp.pow.mul ih
      obtain ⟨u,hu⟩ := hp
      obtain ⟨v,hv⟩ := oddR
      rw [Nat.odd_iff]
      omega
  let atom (p a : ℕ) (hp : 1<p) (ho : Odd p) (ha : 0<a) : Atom :=
    ⟨(p,p^(2*a),numerator p a),hp,one_lt_pow₀ hp (by omega),num_spec p a,ho,ho.pow,num_odd p a ho⟩
  let F (s : Finset ℕ) (a : ℕ→ℕ) := ∏ p∈s, numerator p (a p)
  let U (s : Finset ℕ) (a : ℕ→ℕ) := ∏ p∈s, p^(2*a p)
  let valid (s : Finset ℕ) (a : ℕ→ℕ) : Prop :=
    (∀ p∈s, Nat.Prime p ∧ Odd p ∧ 0<a p) ∧ ∀ p∉s, a p=0
  have set_height (s : Finset ℕ) (a : ℕ→ℕ) (hs : valid s a)
      (eq : 11*F s a=7*U s a) : ∀ p∈s, p^(2*a p+1)<horizon s.card (2*s.card) := by
    classical
    let z (i : s) := atom i.1 (a i) (hs.1 i i.2).1.one_lt (hs.1 i i.2).2.1 (hs.1 i i.2).2.2
    have uz : 0<U s a := Finset.prod_pos (fun j hj => pow_pos (hs.1 j hj).1.pos _)
    have H : (∏ i : s,(val (z i))) = 7/11 := by
      change (∏ i : s, (numerator i (a i):ℚ)/((i:ℕ)^(2*a i):ℕ))=_
      rw [Finset.prod_div_distrib]
      simp only [← Nat.cast_prod]
      rw [← Finset.prod_subtype s (p:=fun p => p∈s) (fun _ => Iff.rfl) (fun p => numerator p (a p)),
        ← Finset.prod_subtype s (p:=fun p => p∈s) (fun _ => Iff.rfl) (fun p => p^(2*a p))]
      change (F s a:ℚ)/(U s a:ℚ) = 7/11
      rw [div_eq_div_iff (by exact_mod_cast uz.ne') (by norm_num)]
      exact_mod_cast (by simpa only [Nat.mul_comm] using eq)
    intro p hp
    have h := height_bound (Finset.univ : Finset s) z H ⟨p,hp⟩ (Finset.mem_univ _)
    change p*p^(2*a p) < horizon (Finset.univ : Finset s).card (2*(Finset.univ : Finset s).card) at h
    rw [pow_succ,Nat.mul_comm (p^(2*a p)) p]
    simpa only [Finset.card_univ,Fintype.card_coe] using h
  exact set_height s₀ a₀ hs₀ e₀
end OrderHeight366052

namespace OMA.R_mo_366052_R3
open scoped BigOperators

section Orders
open Polynomial Finset

/-- The cyclotomic factor of index d*r divides the geometric sum of length r. -/
lemma block_dvd {p d r : ℕ} (hp : 1 < p) (hd : 0 < d) (hr : 1 < r) :
    (cyclotomic (d*r) ℤ).eval (p:ℤ) ∣ ∑ i ∈ range r, ((p:ℤ)^d)^i := by
  have h : d ∈ (d*r).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, by nlinarith⟩
  have H := eval_dvd (x := (p:ℤ))
    (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ h)
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, pow_mul] at H
  have hn : (p:ℤ)^d - 1 ≠ 0 :=
    sub_ne_zero.mpr (one_lt_pow₀ (by exact_mod_cast hp : (1:ℤ) < p) hd.ne').ne'
  apply (mul_dvd_mul_iff_left hn).mp
  rw [mul_geom_sum]
  exact H

/-- An odd prime dividing the index can occur at most once. -/
lemma index_prime_once {p d q : ℕ} (hp : 1 < p) (hd : 0 < d)
    (hq : q.Prime) (ho : Odd q) :
    ¬ (q:ℤ)^2 ∣ (cyclotomic (d*q) ℤ).eval (p:ℤ) := by
  intro h
  letI : Fact q.Prime := ⟨hq⟩
  let x := (p:ℤ)^d
  have hG : (q:ℤ)^2 ∣ ∑ i ∈ range q, x^i :=
    h.trans (block_dvd hp hd hq.one_lt)
  have h₁ : (q:ℤ) ∣ x^q - 1 := by
    rw [← mul_geom_sum]
    exact dvd_mul_of_dvd_right ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hG) _
  have h₂ : (q:ℤ) ∣ x - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, Int.cast_one,
      ZMod.pow_card] at h₁
    rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one]
  obtain ⟨k,hk⟩ := h₂
  have hx : x = 1 + (q:ℤ)*k := eq_add_of_sub_eq' hk
  rw [hx] at hG
  have he := odd_sq_dvd_geom_sum₂_sub (1:ℤ) k ho
  simp only [one_pow, mul_one] at he
  have hq' := dvd_sub hG he
  rw [sub_sub_cancel] at hq'
  have hle := Nat.le_of_dvd hq.pos (show q^2 ∣ q by exact_mod_cast hq')
  nlinarith [hq.one_lt]

/-- For odd m > 1 and odd p > 1 there is a prime of exact order 2*m.
Euler at base 2 bounds m by the cyclotomic degree contribution. -/
lemma full_order_prime {p m : ℕ} (hp : 1 < p) (po : Odd p) (hm : 1 < m) (mo : Odd m) :
    ∃ q : ℕ, q.Prime ∧ IsPrimitiveRoot (p:ZMod q) (2*m) := by
  let C := (cyclotomic (2*m) ℤ).eval (p:ℤ)
  have hm2 : m ≤ 2 ^ m.totient := by
    by_contra! h
    have he := (Nat.ModEq.pow_totient mo.coprime_two_left).eq_of_lt_of_lt h hm
    exact (one_lt_pow₀ (by decide : 1 < (2:ℕ))
      (Nat.totient_pos.mpr (by omega : 0 < m)).ne').ne' he
  have hsize : m < C.natAbs := by
    have hi := sub_one_pow_totient_lt_natAbs_cyclotomic_eval
      (by omega : 1 < 2*m) hp.ne'
    rw [Nat.totient_two_mul_of_odd mo] at hi
    have hp3 : 2 ≤ p-1 := by
      obtain ⟨k,hk⟩ := po
      omega
    exact (hm2.trans (Nat.pow_le_pow_left hp3 _)).trans_lt hi
  have nodouble : ¬ (2:ℤ) ∣ C := by
    intro h
    have hg := h.trans (block_dvd hp (by decide : 0 < 2) hm)
    have hx : (2:ℤ) ∣ (p:ℤ)^2 - 1 := by
      obtain ⟨k,hk⟩ := po
      rw [hk]
      refine ⟨2*(k:ℤ)*(k+1), ?_⟩
      push_cast
      ring
    have hv := (dvd_geom_sum₂_iff_of_dvd_sub (n := m) hx).mp
      (by simpa only [one_pow, mul_one] using hg)
    simp only [one_pow, mul_one] at hv
    exact mo.not_two_dvd_nat (by exact_mod_cast hv)
  have hnd : ¬ C.natAbs ∣ m := fun h => hsize.not_ge (Nat.le_of_dvd (by omega) h)
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at hnd
  push Not at hnd
  obtain ⟨q,k,hq,hk,hnk⟩ := hnd
  have hk0 : k ≠ 0 := by
    intro h
    simp [h] at hnk
  have hqC : (q:ℤ) ∣ C := Int.dvd_natAbs.mp
    (Int.natCast_dvd_natCast.mpr ((dvd_pow_self q hk0).trans hk))
  have hq2 : q ≠ 2 := by
    intro h
    subst q
    exact nodouble hqC
  have hqn : ¬q ∣ 2*m := by
    intro H
    have hqm : q ∣ m := (hq.dvd_mul.mp H).resolve_left
      (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
    have hkt : 2 ≤ k := by
      by_contra! hl
      have h1 : k = 1 := by omega
      exact hnk (by simpa only [h1, pow_one] using hqm)
    have hs : (q:ℤ)^2 ∣ C := by
      apply Int.dvd_natAbs.mp
      exact_mod_cast (pow_dvd_pow q hkt).trans hk
    have hrep : 2*m = (2*m/q)*q := (Nat.div_mul_cancel H).symm
    have hpos : 0 < 2*m/q := Nat.div_pos (Nat.le_of_dvd (by omega) H) hq.pos
    unfold C at hs
    rw [hrep] at hs
    exact index_prime_once hp hpos hq (hq.odd_of_ne_two hq2) hs
  letI : Fact q.Prime := ⟨hq⟩
  letI : NeZero ((2*m:ℕ):ZMod q) := NeZero.of_not_dvd (ZMod q) hqn
  have hroot : IsRoot (cyclotomic (2*m) (ZMod q)) (Nat.castRingHom (ZMod q) p) := by
    have he : ((p:ℤ):ZMod q) = ↑(Int.castRingHom (ZMod q) p) := by simp
    rw [IsRoot.def, ← map_cyclotomic_int (2*m) (ZMod q), eval_map, Nat.coe_castRingHom,
      ← Int.cast_natCast, he, eval₂_hom, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hqC
  exact ⟨q,hq,isRoot_cyclotomic_iff.mp hroot⟩

/-- The order witness survives division by p+1 and recovers the whole exponent. -/
lemma quotient_witness {p m : ℕ} (hp : 1 < p) (po : Odd p) (hm : 1 < m) (mo : Odd m) :
    ∃ q : ℕ, q.Prime ∧ q ∣ (p^m+1)/(p+1) ∧
      orderOf (p:ZMod q) = 2*m ∧ 2*m ∣ q-1 := by
  obtain ⟨q,hq,hr⟩ := full_order_prime hp po hm mo
  letI : Fact q.Prime := ⟨hq⟩
  have hpm : (p:ZMod q)^m = -1 := by
    have he : ((p:ZMod q)^m)^2 = 1 := by
      rw [← pow_mul, mul_comm m 2]
      exact hr.pow_eq_one
    apply (sq_eq_one_iff.mp he).resolve_left
    intro h
    have := Nat.le_of_dvd (by omega : 0 < m) (hr.dvd_of_pow_eq_one m h)
    omega
  have hnot : ¬q ∣ p+1 := by
    intro h
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
    rw [Nat.cast_add, Nat.cast_one] at hz
    have he : (p:ZMod q)^2 = 1 := by
      rw [eq_neg_of_add_eq_zero_left hz]
      ring
    have := Nat.le_of_dvd (by decide : 0 < 2) (hr.dvd_of_pow_eq_one 2 he)
    omega
  have hd : p+1 ∣ p^m+1 := by
    simpa only [one_pow] using mo.nat_add_dvd_pow_add_pow p 1
  have hpow : q ∣ p^m+1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one, hpm, neg_add_cancel]
  have hn : (p:ZMod q) ≠ 0 := by
    intro h
    have he := hr.pow_eq_one
    rw [h, zero_pow (by omega : 2*m ≠ 0)] at he
    exact zero_ne_one he
  refine ⟨q,hq,?_,hr.eq_orderOf.symm,?_⟩
  · have hqf : q ∣ ((p^m+1)/(p+1))*(p+1) := by rwa [Nat.div_mul_cancel hd]
    exact (hq.dvd_mul.mp hqf).resolve_right hnot
  · rw [hr.eq_orderOf]
    exact ZMod.orderOf_dvd_card_sub_one hn


/-- Every nontrivial divisor of an odd index has a separate order witness. -/
lemma support_orders (s : Finset ℕ) (e : ℕ → ℕ)
    (hs : ∀ p∈s, p.Prime ∧ Odd p ∧ 0 < e p)
    (eq : 11 * (∏ p∈s, (p^(2*e p+1)+1)/(p+1)) = 7 * ∏ p∈s, p^(2*e p))
    (p : ℕ) (hp : p ∈ s) (d : ℕ) (hd : 1 < d) (hdv : d ∣ 2*e p+1) :
    ∃ q ∈ insert 7 s, orderOf (p:ZMod q) = 2*d ∧ 2*d ∣ q-1 ∧
      q ∣ (p^(2*e p+1)+1)/(p+1) := by
  have ho : Odd (2*e p+1) := ⟨e p,rfl⟩
  have od := Odd.of_dvd_nat ho hdv
  obtain ⟨q,hq,hqd,hord,hmod⟩ := quotient_witness (hs p hp).1.one_lt (hs p hp).2.1 hd od
  have hsmall : p+1 ∣ p^d+1 := by
    simpa only [one_pow] using od.nat_add_dvd_pow_add_pow p 1
  have hbig : p+1 ∣ p^(2*e p+1)+1 := by
    simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow p 1
  have hqf : q ∣ (p^(2*e p+1)+1)/(p+1) := by
    apply hqd.trans
    apply Nat.dvd_of_mul_dvd_mul_left (show 0 < p+1 by omega)
    rw [Nat.mul_div_cancel' hsmall, Nat.mul_div_cancel' hbig]
    obtain ⟨b,hb⟩ := hdv
    have ob : Odd b := Odd.of_dvd_nat ho ⟨d, hb.trans (mul_comm _ _)⟩
    rw [hb,pow_mul]
    simpa only [one_pow] using ob.nat_add_dvd_pow_add_pow (p^d) 1
  refine ⟨q,?_,hord,hmod,hqf⟩
  have hprod : q ∣ ∏ i∈s, (i^(2*e i+1)+1)/(i+1) :=
    hqf.trans (Finset.dvd_prod_of_mem (fun i => (i^(2*e i+1)+1)/(i+1)) hp)
  have hr := dvd_mul_of_dvd_right hprod 11
  rw [eq] at hr
  rcases hq.dvd_mul.mp hr with h|h
  · have h7 : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).mp h
    exact Finset.mem_insert.mpr (Or.inl h7)
  · obtain ⟨i,hi,hqi⟩ := ((Nat.prime_iff.mp hq).dvd_finsetProd_iff _).mp h
    have hEq : q = i := (Nat.prime_dvd_prime_iff_eq hq (hs i hi).1).mp
      (hq.dvd_of_dvd_pow hqi)
    exact Finset.mem_insert.mpr (Or.inr (hEq.symm ▸ hi))

end Orders

section Cuts
open Finset

set_option maxHeartbeats 650000 in
/-- If the numerator on a proper nonempty part divides seven times its own
square denominator, that part must consist of 3 with exponent one. -/
lemma only_terminal_part (s : Finset ℕ) (e : ℕ → ℕ)
    (hs : ∀ p∈s, p.Prime ∧ Odd p ∧ 0 < e p)
    (eq : 11 * (∏ p∈s, (p^(2*e p+1)+1)/(p+1)) = 7 * ∏ p∈s, p^(2*e p))
    (t : Finset ℕ) (ht : t ⊂ s) (htn : t.Nonempty)
    (hdiv : (∏ p∈t, (p^(2*e p+1)+1)/(p+1)) ∣ 7 * ∏ p∈t, p^(2*e p)) :
    t = {3} ∧ e 3 = 1 := by
  let N (p : ℕ) := p^(2*e p)
  let Q (p : ℕ) := (p^(2*e p+1)+1)/(p+1)
  let U (v : Finset ℕ) := ∏ p∈v, N p
  let F (v : Finset ℕ) := ∏ p∈v, Q p
  have bal (p : ℕ) : Q p * (p+1) = p*N p+1 := by
    have ho : Odd (2*e p+1) := ⟨e p,rfl⟩
    have hd : p+1 ∣ p^(2*e p+1)+1 := by
      simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow p 1
    simpa only [Q,N,pow_succ'] using Nat.div_mul_cancel hd
  have pos (p : ℕ) : 0 < Q p := by
    by_contra! h
    have he := bal p
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at he
    omega
  have lt (p : ℕ) (hp : p∈s) : Q p < N p := by
    have hN : 1 < N p := one_lt_pow₀ (hs p hp).1.one_lt
      (by have := (hs p hp).2.2; omega)
    apply (mul_lt_mul_iff_left₀ (show 0 < p+1 by omega)).mp
    rw [bal]
    nlinarith
  have strict {v : Finset ℕ} (hv : v ⊆ s) (hv' : v.Nonempty) : F v < U v :=
    Finset.prod_lt_prod_of_nonempty (fun p _ => pos p) (fun p h => lt p (hv h)) hv'
  let c := s \ t
  obtain ⟨j,hj,hjt⟩ := (Finset.ssubset_iff_of_subset ht.1).mp ht
  have cl : F c < U c := strict (Finset.sdiff_subset)
    ⟨j, Finset.mem_sdiff.mpr ⟨hj,hjt⟩⟩
  have fp : 0 < F t := Finset.prod_pos (fun p _ => pos p)
  have tl := strict ht.1 htn
  have hf : F c * F t = F s := Finset.prod_sdiff (f := Q) ht.1
  have hu : U c * U t = U s := Finset.prod_sdiff (f := N) ht.1
  change 11 * F s = 7 * U s at eq
  change F t ∣ 7 * U t at hdiv
  obtain ⟨r,hr⟩ := hdiv
  have hc : 11 * F c = U c * r := by
    apply Nat.eq_of_mul_eq_mul_right fp
    calc
      _ = 11 * F s := by rw [mul_assoc, hf]
      _ = 7 * U s := eq
      _ = U c * (7 * U t) := by rw [← hu]; ring
      _ = _ := by rw [hr]; ring
  have lo : 7 < r := by
    apply (mul_lt_mul_iff_right₀ fp).mp
    rw [← hr, mul_comm (F t)]
    exact Nat.mul_lt_mul_of_pos_left tl (by decide)
  have hi : r < 11 := by
    apply (mul_lt_mul_iff_right₀ (show 0 < U c from (Nat.zero_le _).trans_lt cl)).mp
    rw [← hc, mul_comm (U c)]
    exact Nat.mul_lt_mul_of_pos_left cl (by decide)
  have ou : Odd (U t) := t.prod_induction N Odd (fun _ _ => Odd.mul) (by decide)
    (fun p hp => (hs p (ht.1 hp)).2.1.pow)
  have orr : Odd r := by
    have H : Odd (7 * U t) := (by decide : Odd 7).mul ou
    rw [hr] at H
    exact (Nat.odd_mul.mp H).2
  have er : r = 9 := by rw [Nat.odd_iff] at orr; omega
  rw [er] at hr
  have h3 : 3 ∈ t := by
    have h : 3 ∣ 7 * U t := by
      rw [hr]
      exact dvd_mul_of_dvd_right (by decide : 3 ∣ 9) (F t)
    have h' := (Nat.prime_three.dvd_mul.mp h).resolve_left (by decide : ¬3 ∣ 7)
    obtain ⟨p,hp,hpd⟩ := ((Nat.prime_iff.mp Nat.prime_three).dvd_finsetProd_iff N).mp h'
    have h3p : 3 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hs p (ht.1 hp)).1).mp
      (Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ p^(2*e p) from hpd))
    exact h3p.symm ▸ hp
  have he3 := (hs 3 (ht.1 h3)).2.2
  have hn3 : 9 ≤ N 3 := Nat.pow_le_pow_right (by decide : 0 < 3)
    (by omega : 2 ≤ 2*e 3)
  have hq3 := bal 3
  have hu3 : 9 * Q 3 ≤ 7 * N 3 := by omega
  have he : t = {3} := by
    by_contra h
    have hne : (t.erase 3).Nonempty := by
      by_contra ht0
      have H := Finset.insert_erase h3
      rw [Finset.not_nonempty_iff_eq_empty.mp ht0, Finset.insert_empty] at H
      exact h H.symm
    have ht' := strict ((Finset.erase_subset 3 t).trans ht.1) hne
    have hf' : Q 3 * F (t.erase 3) = F t := Finset.mul_prod_erase t Q h3
    have hu' : N 3 * U (t.erase 3) = U t := Finset.mul_prod_erase t N h3
    have hx : F t * 9 < 7 * U t := by
      calc
        _ = (9 * Q 3) * F (t.erase 3) := by rw [← hf']; ring
        _ ≤ (7 * N 3) * F (t.erase 3) := Nat.mul_le_mul_right _ hu3
        _ < (7 * N 3) * U (t.erase 3) := Nat.mul_lt_mul_of_pos_left ht' (by omega)
        _ = 7 * U t := by rw [mul_assoc, hu']
    exact hx.ne hr.symm
  refine ⟨he,?_⟩
  rw [he] at hr
  simp only [U,F,Finset.prod_singleton] at hr
  by_contra h
  have hl : 81 ≤ N 3 := Nat.pow_le_pow_right (by decide : 0 < 3)
    (by omega : 4 ≤ 2*e 3)
  omega

/-- A nonempty proper set of vertices with no outgoing edge is exceptional. -/
lemma closed_part (s : Finset ℕ) (e : ℕ → ℕ)
    (hs : ∀ p∈s, p.Prime ∧ Odd p ∧ 0 < e p)
    (eq : 11 * (∏ p∈s, (p^(2*e p+1)+1)/(p+1)) = 7 * ∏ p∈s, p^(2*e p))
    (t : Finset ℕ) (ht : t ⊂ s) (htn : t.Nonempty)
    (hcut : ∀ p∈t, ∀ q∈s \ t, ¬ q ∣ (p^(2*e p+1)+1)/(p+1)) :
    t = {3} ∧ e 3 = 1 := by
  apply only_terminal_part s e hs eq t ht htn
  have hc : Nat.Coprime (∏ p∈t, (p^(2*e p+1)+1)/(p+1)) (∏ q∈s \ t, q^(2*e q)) := by
    refine Nat.Coprime.prod_left (fun p hp => Nat.Coprime.prod_right (fun q hq => ?_))
    have prime := (hs q (Finset.mem_sdiff.mp hq).1).1
    exact (prime.coprime_iff_not_dvd.mpr (hcut p hp q hq)).symm.pow_right _
  apply hc.dvd_of_dvd_mul_left
  rw [mul_left_comm _ 7, Finset.prod_sdiff ht.1, ← eq]
  exact dvd_mul_of_dvd_right (Finset.prod_dvd_prod_of_subset _ _ _ ht.1) 11

end Cuts

/-- No 3. The choices w on s are order witnesses. Compute 5, 7 and 11 by valuation. -/
def H1 : Prop :=
    ∀ (s : Finset ℕ) (w : ℕ → ℕ),
    let e (p : ℕ) := orderOf (p:ZMod (w p)) / 4
    let f (p a : ℕ) := (p^(2*a+1)+1)/(p+1)
    let L := ∏ p∈s, f p (e p)
    let b := L.factorization 5 / 2
    let c := ((f 5 b).factorization 7 + L.factorization 7 - 1) / 2
    let d := (1 + (f 7 c).factorization 11 + L.factorization 11) / 2
    let g (p : ℕ) := if p ∈ s then e p else
      if p = 3 then 0 else if p = 5 then b else if p = 7 then c else if p = 11 then d else 0
    let S := (s ∪ {3,5,7,11}).filter (fun p => 0 < g p)
    (∀ p∈s, 13 ≤ p ∧ 0 < e p ∧ w p ∈ insert 7 (insert 11 s) ∧ w p ≠ p ∧
      orderOf (p:ZMod (w p)) = 4*e p+2) →
    (∀ p∈S, p.Prime ∧ Odd p ∧
      p^(2*g p+1) < (fun t : ℕ => t+11*S.card*(t+1)^S.card+1)^[2*S.card] 2 ∧
      ∀ d : ℕ, 1 < d → d ∣ 2*g p+1 →
        ∃ q ∈ insert 7 S, orderOf (p:ZMod q) = 2*d ∧ 2*d ∣ q-1 ∧ q ∣ f p (g p)) →
    (∀ t ⊂ S, t.Nonempty → (∀ p∈t, ∀ q∈S \ t, ¬ q ∣ f p (g p)) →
      t = {3} ∧ g 3 = 1) →
    11 * (∏ p∈S, f p (g p)) ≠ 7 * ∏ p∈S, p^(2*g p)

/-- With 3. The local ratios preclude 5 and 7. Compute 11 first and then 3. -/
def H2 : Prop :=
    ∀ (s : Finset ℕ) (w : ℕ → ℕ),
    let e (p : ℕ) := orderOf (p:ZMod (w p)) / 4
    let f (p a : ℕ) := (p^(2*a+1)+1)/(p+1)
    let L := ∏ p∈s, f p (e p)
    let d := (1 + L.factorization 11) / 2
    let a := ((f 11 d).factorization 3 + L.factorization 3) / 2
    let g (p : ℕ) := if p ∈ s then e p else
      if p = 3 then a else if p = 5 then 0 else if p = 7 then 0 else if p = 11 then d else 0
    0 < a →
    let S := (s ∪ {3,5,7,11}).filter (fun p => 0 < g p)
    (∀ p∈s, 13 ≤ p ∧ 0 < e p ∧ w p ∈ insert 7 (insert 11 s) ∧ w p ≠ p ∧
      orderOf (p:ZMod (w p)) = 4*e p+2) →
    (∀ p∈S, p.Prime ∧ Odd p ∧
      p^(2*g p+1) < (fun t : ℕ => t+11*S.card*(t+1)^S.card+1)^[2*S.card] 2 ∧
      ∀ d : ℕ, 1 < d → d ∣ 2*g p+1 →
        ∃ q ∈ insert 7 S, orderOf (p:ZMod q) = 2*d ∧ 2*d ∣ q-1 ∧ q ∣ f p (g p)) →
    (∀ t ⊂ S, t.Nonempty → (∀ p∈t, ∀ q∈S \ t, ¬ q ∣ f p (g p)) →
      t = {3} ∧ g 3 = 1) →
    11 * (∏ p∈S, f p (g p)) ≠ 7 * ∏ p∈S, p^(2*g p)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-366052.R1.lean (via LTS Wiki)
-- The initial local lemmas follow the support and valuation argument in R1.
set_option maxHeartbeats 3200000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_366052.main := by
  classical
  intro withoutThree withThree
  let numerator (p a : ℕ) := (p^(2*a+1)+1)/(p+1)
  have num_spec (p a : ℕ) : numerator p a*(p+1) = p*p^(2*a)+1 := by
    have h : Odd (2*a+1) := ⟨a,rfl⟩
    have hd : p+1 ∣ p^(2*a+1)+1 := by
      simpa only [one_pow] using h.nat_add_dvd_pow_add_pow p 1
    simpa [numerator,pow_succ,mul_comm] using Nat.div_mul_cancel hd
  let horizon (k j : ℕ) := (fun t : ℕ => t+11*k*(t+1)^k+1)^[j] 2
  have step (k j : ℕ) : horizon k (j+1)=horizon k j+11*k*(horizon k j+1)^k+1 := Function.iterate_succ_apply' _ _ _
  have horizon_mono (k : ℕ) : StrictMono (horizon k) :=
    strictMono_nat_of_lt_succ (fun j => by rw [step]; omega)
  let F (s : Finset ℕ) (a : ℕ→ℕ) := ∏ p∈s, numerator p (a p)
  let U (s : Finset ℕ) (a : ℕ→ℕ) := ∏ p∈s, p^(2*a p)
  let small : Finset ℕ := {3,5,7,11}
  let valid (s : Finset ℕ) (a : ℕ→ℕ) : Prop :=
    (∀ p∈s, Nat.Prime p ∧ Odd p ∧ 0<a p) ∧ ∀ p∉s, a p=0
  have to_support {k : ℕ} (p a : Fin k→ℕ) (pi : Function.Injective p)
      (hp : ∀ i,(p i).Prime ∧ Odd (p i))
      (eq : 11 * ∏ i, (p i^(2*a i+1)+1)/(p i+1) = 7 * ∏ i, p i^(2*a i)) :
      ∃ s b, valid s b ∧ 11*F s b = 7*U s b := by
    classical
    let t := Finset.univ.filter (fun i : Fin k => 0<a i)
    let b (x : ℕ) := if h : ∃ i, p i=x then a h.choose else 0
    have E (i) : b (p i)=a i := by
      have H : ∃ j,p j=p i := ⟨i,rfl⟩
      simp only [b,dif_pos H,pi H.choose_spec]
    refine ⟨t.image p,b,⟨?_,?_⟩,?_⟩
    · intro q hq
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
      exact ⟨(hp i).1,(hp i).2,E i ▸ (Finset.mem_filter.mp hi).2⟩
    · intro q hq
      by_cases H : ∃ i,p i=q
      · obtain ⟨i,rfl⟩ := H
        rw [E]
        by_contra! v
        exact hq (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.pos_of_ne_zero v⟩))
      · simp [b,H]
    · have full (g : ℕ→ℕ→ℕ) (h0 : ∀ j,g j 0=1) :
          (∏ j∈t.image p,g j (b j)) = ∏ i,g (p i) (a i) := by
        rw [Finset.prod_image (fun i _ j _ he => pi he)]
        simp only [E]
        apply Finset.prod_subset (Finset.filter_subset ..)
        intro i _ hi
        have z : a i=0 := by simpa [t] using hi
        rw [z,h0]
      dsimp only [F,U]
      rw [full numerator (by intro j; simp [numerator]),full (fun p a => p^(2*a)) (by simp)]
      exact eq
  have separate (s : Finset ℕ) (g : ℕ→ℕ) (one : ∀ p∉s,g p=1) :
      (∏ p∈s,g p)=g 3*g 5*g 7*g 11*∏ p∈s\small,g p := by
    classical
    let t := s\small
    have hs : s⊆small∪t := by dsimp [t]; grind
    have h := Finset.prod_subset (f:=g) hs (fun p _ hn => one p hn)
    have hj : Disjoint small t := by rw [Finset.disjoint_left]; intro x hx ht; exact (Finset.mem_sdiff.mp ht).2 hx
    rw [h,Finset.prod_union hj]
    simp [small,mul_assoc,t]
  have horizon_le {k K : ℕ} (h : k≤K) (j : ℕ) : horizon k j≤horizon K j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [step]
      have hp : (horizon k j+1)^k≤(horizon K j+1)^K :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) h)
      exact Nat.succ_le_succ (Nat.add_le_add ih (Nat.mul_le_mul (Nat.mul_le_mul_left 11 h) hp))
  have set_height (s : Finset ℕ) (a : ℕ→ℕ) (hs : valid s a) (eq : 11*F s a=7*U s a) :
      ∀ p∈s,p^(2*a p+1)<horizon s.card (2*s.card) := OrderHeight366052.bounded_support s a hs eq
  have never_dvd (q b t : ℕ) (period : ((b:ZMod q)^2)^t=1)
      (inside : ∀ j : Fin t, (b:ZMod q)*((b:ZMod q)^2)^j.val+1≠0) (ht : 0<t) (a : ℕ) :
      ¬q∣numerator b a := by
    intro h
    have H := congrArg (fun n : ℕ => (n:ZMod q)) (num_spec b a)
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,(ZMod.natCast_eq_zero_iff ..).mpr h,
      zero_mul] at H
    have e : ((b:ZMod q)^2)^a=((b:ZMod q)^2)^(a%t) := by
      conv_lhs => rw [← Nat.mod_add_div a t,pow_add,pow_mul,period,one_pow,mul_one]
    apply inside ⟨a%t,Nat.mod_lt _ ht⟩
    rw [← e,← pow_mul]
    exact H.symm
  have no5_3 (a : ℕ) : ¬5∣numerator 3 a := never_dvd 5 3 2 (by decide) (by decide) (by decide) a
  have no5_7 (a : ℕ) : ¬5∣numerator 7 a := never_dvd 5 7 2 (by decide) (by decide) (by decide) a
  have no5_11 (a : ℕ) : ¬5∣numerator 11 a := never_dvd 5 11 1 (by decide) (by decide) (by decide) a
  have no11_3 (a : ℕ) : ¬11∣numerator 3 a := never_dvd 11 3 5 (by decide) (by decide) (by decide) a
  have no11_5 (a : ℕ) : ¬11∣numerator 5 a := never_dvd 11 5 5 (by decide) (by decide) (by decide) a
  have no7_11 (a : ℕ) : ¬7∣numerator 11 a := never_dvd 7 11 3 (by decide) (by decide) (by decide) a
  have no3_7 (a : ℕ) : ¬3∣numerator 7 a := never_dvd 3 7 1 (by decide) (by decide) (by decide) a
  have no_self (p a : ℕ) (hp : p.Prime) : ¬p∣numerator p a := by
    intro h
    have nd := dvd_mul_of_dvd_left h (p+1)
    rw [num_spec] at nd
    have H := Nat.dvd_sub nd (dvd_mul_right p (p^(2*a)))
    simp only [Nat.add_sub_cancel_left] at H
    exact hp.not_dvd_one H
  have fpos (p a : ℕ) (hp : p.Prime) : 0<numerator p a := Nat.pos_of_ne_zero
    (fun h => no_self _ _ hp (h ▸ dvd_zero _))
  have upper_by_first (p a : ℕ) (hp : 1<p) (ha : 0<a) :
      p^2*numerator p a ≤ numerator p 1*p^(2*a) := by
    have h := num_spec p a
    have h' := num_spec p 1
    norm_num at h'
    have hQ : p^2≤p^(2*a) := Nat.pow_le_pow_right (by omega) (by omega)
    apply Nat.le_of_mul_le_mul_right (c:=p+1) _ (by omega)
    nlinarith only [congrArg (fun x : ℕ => p^2*x) h,
      congrArg (fun x : ℕ => x*p^(2*a)) h',hQ]
  let lhs (a b c d L : ℕ) := 11*numerator 3 a*numerator 5 b*numerator 7 c*numerator 11 d*L
  let rhs (a b c d U : ℕ) := 7*3^(2*a)*5^(2*b)*7^(2*c)*11^(2*d)*U
  let only_large (s : Finset ℕ) (a : ℕ→ℕ) : Prop :=
    ∀ p∈s, 13≤p ∧ p.Prime ∧ 0<a p ∧ p^(2*a p+1)<horizon (s.card+4) (2*(s.card+4))
  have large_data (s : Finset ℕ) (a : ℕ→ℕ) (hs : valid s a)
      (eq : 11*F s a=7*U s a) :
      let t := s\small
      only_large t a ∧ lhs (a 3) (a 5) (a 7) (a 11) (F t a) =
                       rhs (a 3) (a 5) (a 7) (a 11) (U t a) := by
    classical
    let t := s\small
    have sub : s⊆t∪small := by dsimp [t]; grind
    have card : s.card≤t.card+4 := calc
      s.card≤(t∪small).card := Finset.card_le_card sub
      _≤t.card+small.card := Finset.card_union_le ..
      _=_ := by rfl
    constructor
    · intro p hp
      have H := Finset.mem_sdiff.mp hp
      have ⟨P,O,A⟩ := hs.1 p H.1
      have minimum : 13≤p := by
        by_contra! Hlt
        have notsmall := H.2
        simp only [small,Finset.mem_insert,Finset.mem_singleton] at notsmall
        interval_cases p <;> contradiction
      have bound := set_height s a hs eq p H.1
      exact ⟨minimum,P,A,(bound.trans_le (horizon_le card _)).trans_le
        ((horizon_mono _).monotone (Nat.mul_le_mul_left 2 card))⟩
    · have hf := separate s (fun p => numerator p (a p)) (fun p hp => by simp [hs.2 p hp,numerator])
      have hu := separate s (fun p => p^(2*a p)) (fun p hp => by simp [hs.2 p hp])
      dsimp only [F,U] at eq
      rw [hf,hu] at eq
      simpa only [lhs,rhs,F,U,mul_assoc] using eq
  have big_pos (s : Finset ℕ) (a : ℕ→ℕ) (h : only_large s a) :
      0<F s a ∧ 0<U s a ∧ F s a≤U s a := by
    refine ⟨Finset.prod_pos (fun p hp => fpos p _ (h p hp).2.1),
      Finset.prod_pos (fun p hp => pow_pos (h p hp).2.1.pos _),Finset.prod_le_prod' ?_⟩
    intro p hp
    have H := h p hp
    have hs := num_spec p (a p)
    by_contra! hn
    nlinarith [Nat.mul_le_mul_right (p+1) hn.le]
  have big_coprime (s : Finset ℕ) (a : ℕ→ℕ) (hs : only_large s a) (q : ℕ)
      (hq : q.Prime) (hQ : q<13) : ¬q∣U s a := by
    intro H
    obtain ⟨p,hp,h⟩ := ((Nat.prime_iff.mp hq).dvd_finsetProd_iff _).mp H
    have P := hs p hp
    have he : q=p := (Nat.prime_dvd_prime_iff_eq hq P.2.1).mp (hq.dvd_of_dvd_pow h)
    omega
  let v (q n : ℕ) : ℕ := n.factorization q
  have v_mul {a b : ℕ} (q : ℕ) (ha : a≠0) (hb : b≠0) : v q (a*b) = v q a + v q b := by
    simp [v,Nat.factorization_mul ha hb]
  have val3 (a b c d L U : ℕ) (l : 0<L) (u : ¬3∣U) (E : lhs a b c d L=rhs a b c d U) :
      v 3 (numerator 5 b)+v 3 (numerator 11 d)+v 3 L=2*a := by
    have hu : 0<U := Nat.pos_of_ne_zero (fun h => u (h ▸ dvd_zero _))
    have pos3 := fpos 3 a (by decide)
    have pos5 := fpos 5 b (by decide)
    have pos7 := fpos 7 c (by decide)
    have pos11 := fpos 11 d (by decide)
    have Z := congrArg (v 3) E
    dsimp only [lhs,rhs] at Z
    simp (disch := positivity) only [v_mul] at Z
    dsimp only [v] at Z
    have e3 : (3^(2*a):ℕ).factorization 3 = 2*a := by rw [Nat.Prime.factorization_pow (by decide : Nat.Prime 3)]; simp
    have e5 : (5^(2*b):ℕ).factorization 3 = 0 := by rw [Nat.Prime.factorization_pow (by decide : Nat.Prime 5)]; simp
    have e7 : (7^(2*c):ℕ).factorization 3 = 0 := by rw [Nat.Prime.factorization_pow (by decide : Nat.Prime 7)]; simp
    have e11 : (11^(2*d):ℕ).factorization 3 = 0 := by rw [Nat.Prime.factorization_pow (by decide : Nat.Prime 11)]; simp
    have c7 : (7:ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3∣7)
    have c11 : (11:ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3∣11)
    simp only [Nat.factorization_eq_zero_of_not_dvd u,
      Nat.factorization_eq_zero_of_not_dvd (no_self 3 a (by decide)),
      e3,
      e5,
      Nat.factorization_eq_zero_of_not_dvd (no3_7 c),
      e7,
      e11,
      c7,
      c11] at Z
    dsimp only [v]
    omega
  have val5 (a b c d L U : ℕ) (l : 0<L) (u : ¬5∣U) (E : lhs a b c d L=rhs a b c d U) :
      v 5 L=2*b := by
    have hu : 0<U := Nat.pos_of_ne_zero (fun h => u (h ▸ dvd_zero _))
    have pos3 := fpos 3 a (by decide)
    have pos5 := fpos 5 b (by decide)
    have pos7 := fpos 7 c (by decide)
    have pos11 := fpos 11 d (by decide)
    have Z := congrArg (v 5) E
    dsimp only [lhs,rhs] at Z
    simp (disch := positivity) only [v_mul] at Z
    dsimp only [v] at Z
    have e3 : (3^(2*a):ℕ).factorization 5 = 0 := by rw [Nat.Prime.factorization_pow (by decide : Nat.Prime 3)]; simp
    have e5 : (5^(2*b):ℕ).factorization 5 = 2*b := by rw [Nat.Prime.factorization_pow (by decide : Nat.Prime 5)]; simp
    have e7 : (7^(2*c):ℕ).factorization 5 = 0 := by rw [Nat.Prime.factorization_pow (by decide : Nat.Prime 7)]; simp
    have e11 : (11^(2*d):ℕ).factorization 5 = 0 := by rw [Nat.Prime.factorization_pow (by decide : Nat.Prime 11)]; simp
    have c7 : (7:ℕ).factorization 5 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide : ¬5∣7)
    have c11 : (11:ℕ).factorization 5 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide : ¬5∣11)
    simp only [Nat.factorization_eq_zero_of_not_dvd u,
      Nat.factorization_eq_zero_of_not_dvd (no5_3 a),
      e3,
      Nat.factorization_eq_zero_of_not_dvd (no_self 5 b (by decide)),
      e5,
      Nat.factorization_eq_zero_of_not_dvd (no5_7 c),
      e7,
      Nat.factorization_eq_zero_of_not_dvd (no5_11 d),
      e11,
      c7,
      c11] at Z
    dsimp only [v]
    omega
  have val7 (a b c d L U : ℕ) (l : 0<L) (u : ¬7∣U) (E : lhs a b c d L=rhs a b c d U) :
      v 7 (numerator 3 a)+v 7 (numerator 5 b)+v 7 L=1+2*c := by
    have hu : 0<U := Nat.pos_of_ne_zero (fun h => u (h ▸ dvd_zero _))
    have pos3 := fpos 3 a (by decide)
    have pos5 := fpos 5 b (by decide)
    have pos7 := fpos 7 c (by decide)
    have pos11 := fpos 11 d (by decide)
    have Z := congrArg (v 7) E
    dsimp only [lhs,rhs] at Z
    simp (disch := positivity) only [v_mul] at Z
    dsimp only [v] at Z
    have e3 : (3^(2*a):ℕ).factorization 7 = 0 := by rw [Nat.Prime.factorization_pow (by decide : Nat.Prime 3)]; simp
    have e5 : (5^(2*b):ℕ).factorization 7 = 0 := by rw [Nat.Prime.factorization_pow (by decide : Nat.Prime 5)]; simp
    have e7 : (7^(2*c):ℕ).factorization 7 = 2*c := by rw [Nat.Prime.factorization_pow (by decide : Nat.Prime 7)]; simp
    have e11 : (11^(2*d):ℕ).factorization 7 = 0 := by rw [Nat.Prime.factorization_pow (by decide : Nat.Prime 11)]; simp
    have c7 : (7:ℕ).factorization 7 = 1 := (by decide : Nat.Prime 7).factorization_self
    have c11 : (11:ℕ).factorization 7 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide : ¬7∣11)
    simp only [Nat.factorization_eq_zero_of_not_dvd u,
      e3,
      e5,
      Nat.factorization_eq_zero_of_not_dvd (no_self 7 c (by decide)),
      e7,
      Nat.factorization_eq_zero_of_not_dvd (no7_11 d),
      e11,
      c7,
      c11] at Z
    dsimp only [v]
    omega
  have val11 (a b c d L U : ℕ) (l : 0<L) (u : ¬11∣U) (E : lhs a b c d L=rhs a b c d U) :
      1+v 11 (numerator 7 c)+v 11 L=2*d := by
    have hu : 0<U := Nat.pos_of_ne_zero (fun h => u (h ▸ dvd_zero _))
    have pos3 := fpos 3 a (by decide)
    have pos5 := fpos 5 b (by decide)
    have pos7 := fpos 7 c (by decide)
    have pos11 := fpos 11 d (by decide)
    have Z := congrArg (v 11) E
    dsimp only [lhs,rhs] at Z
    simp (disch := positivity) only [v_mul] at Z
    dsimp only [v] at Z
    have e3 : (3^(2*a):ℕ).factorization 11 = 0 := by rw [Nat.Prime.factorization_pow (by decide : Nat.Prime 3)]; simp
    have e5 : (5^(2*b):ℕ).factorization 11 = 0 := by rw [Nat.Prime.factorization_pow (by decide : Nat.Prime 5)]; simp
    have e7 : (7^(2*c):ℕ).factorization 11 = 0 := by rw [Nat.Prime.factorization_pow (by decide : Nat.Prime 7)]; simp
    have e11 : (11^(2*d):ℕ).factorization 11 = 2*d := by rw [Nat.Prime.factorization_pow (by decide : Nat.Prime 11)]; simp
    have c7 : (7:ℕ).factorization 11 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide : ¬11∣7)
    have c11 : (11:ℕ).factorization 11 = 1 := (by decide : Nat.Prime 11).factorization_self
    simp only [Nat.factorization_eq_zero_of_not_dvd u,
      Nat.factorization_eq_zero_of_not_dvd (no11_3 a),
      e3,
      Nat.factorization_eq_zero_of_not_dvd (no11_5 b),
      e5,
      e7,
      Nat.factorization_eq_zero_of_not_dvd (no_self 11 d (by decide)),
      e11,
      c7,
      c11] at Z
    dsimp only [v]
    omega
  let ratio (p a : ℕ) : ℚ := (numerator p a:ℚ)/(p^(2*a):ℕ)
  have r0 (p a : ℕ) : 0≤ratio p a := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have r1 (p a : ℕ) (hp : 1<p) : ratio p a≤1 := by
    have hq : (0:ℚ)<(p^(2*a):ℕ) := by exact_mod_cast pow_pos (by omega : 0<p) _
    apply (div_le_one hq).mpr
    have h := num_spec p a
    have H : 1≤p^(2*a) := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast (show numerator p a≤p^(2*a) by
      by_contra! hn
      nlinarith [Nat.mul_le_mul_right (p+1) (Nat.succ_le_of_lt hn)])
  have rfirst (p a : ℕ) (hp : 1<p) (ha : 0<a) : ratio p a≤ratio p 1 := by
    dsimp only [ratio]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by simpa [Nat.mul_comm] using upper_by_first p a hp ha)
  have no_simultaneous (a b c d L U : ℕ) (s : 0<U) (leq : L≤U)
      (hd : 0<d) (h : lhs a b c d L=rhs a b c d U) (ha : 0<a) : b=0 ∧ c=0 := by
    have H : ratio 3 a*ratio 5 b*ratio 7 c*ratio 11 d*((L:ℚ)/U) = 7/11 := by
      dsimp only [ratio]
      simp only [div_mul_div_comm]
      apply (div_eq_div_iff (by positivity) (by norm_num)).mpr
      dsimp only [lhs,rhs] at h
      exact_mod_cast (by simpa only [mul_left_comm,mul_comm,mul_assoc] using h)
    have Ule : (L:ℚ)/U≤1 := (div_le_one (by exact_mod_cast s)).mpr (by exact_mod_cast leq)
    have B : (a' b' c' d' : ℚ) → 0≤a' → 0≤b' → 0≤c' → 0≤d' →
        ratio 3 a≤a' → ratio 5 b≤b' → ratio 7 c≤c' → ratio 11 d≤d' →
        (7:ℚ)/11≤a'*b'*c'*d' := by
      intro A B C D a0 b0 c0 d0 a1 b1 c1 d1
      rw [← H]
      calc
        _ ≤ A*B*C*D*1 := by
          gcongr
        _ = _ := mul_one _
    constructor
    · by_contra! hv
      have P := B _ _ _ _ (r0 3 1) (r0 5 1) (by norm_num : (0:ℚ)≤1) (r0 11 1)
        (rfirst 3 a (by decide) ha) (rfirst 5 b (by decide) (Nat.pos_of_ne_zero hv))
        (r1 7 c (by decide)) (rfirst 11 d (by decide) hd)
      norm_num [ratio,numerator] at P
    · by_contra! hv
      have P := B _ _ _ _ (r0 3 1) (by norm_num : (0:ℚ)≤1) (r0 7 1) (r0 11 1)
        (rfirst 3 a (by decide) ha) (r1 5 b (by decide))
        (rfirst 7 c (by decide) (Nat.pos_of_ne_zero hv)) (rfirst 11 d (by decide) hd)
      norm_num [ratio,numerator] at P
  let guess5 (L : ℕ) := v 5 L/2
  let guess7 (L : ℕ) := (v 7 (numerator 5 (guess5 L))+v 7 L-1)/2
  let guess11 (L : ℕ) := (1+v 11 L)/2
  let guess3 (L : ℕ) := (v 3 (numerator 11 (guess11 L))+v 3 L)/2
  let fromSeven (L : ℕ) := (1 + v 11 (numerator 7 (guess7 L)) + v 11 L) / 2
  rintro ⟨k,p,A,pi,hp,E⟩
  obtain ⟨s,f,hs,eq⟩ := to_support p A pi hp E
  let t := s\small
  obtain ⟨large,h⟩ := large_data s f hs eq
  let L := F t f
  let B := U t f
  let a := f 3
  let b := f 5
  let c := f 7
  let d := f 11
  change lhs a b c d L=rhs a b c d B at h
  obtain ⟨lpos,bpos,lf⟩ := big_pos t f large
  have cop (q : ℕ) (hq : q.Prime) (m : q<13) : ¬q∣B := big_coprime t f large q hq m
  have v11 := val11 a b c d L B lpos (cop 11 (by decide) (by decide)) h
  have dpos : 0<d := by omega
  -- Give each large prime its full-index witness. It cannot be 3 or 5.
  have pick (x : ℕ) : ∃ q : ℕ, x ∈ t →
      q ∈ insert 7 (insert 11 t) ∧ q ≠ x ∧ orderOf (x:ZMod q) = 4*f x+2 := by
    by_cases hx : x ∈ t
    · have xs : x ∈ s := (Finset.mem_sdiff.mp hx).1
      have fx := (hs.1 x xs).2.2
      obtain ⟨q,hqs,ho,hd,hqf⟩ :=
        support_orders s f hs.1 eq x xs (2*f x+1) (by omega) (dvd_refl _)
      have hne : q ≠ x := by
        intro heq
        rw [heq] at hqf
        exact no_self x (f x) (hs.1 x xs).1 hqf
      refine ⟨q, fun _ => ⟨?_, hne, by rw [ho]; omega⟩⟩
      rcases Finset.mem_insert.mp hqs with h7 | hq
      · exact Finset.mem_insert.mpr (Or.inl h7)
      have hq2 := (hs.1 q hq).1.two_le
      have hlo := Nat.le_of_dvd (show 0 < q-1 by omega) hd
      by_cases h11 : q = 11
      · simp [h11]
      by_cases h7 : q = 7
      · simp [h7]
      have hn : q ∉ small := by
        simp only [small, Finset.mem_insert, Finset.mem_singleton]
        omega
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hq,hn⟩))
    · exact ⟨7, fun h => (hx h).elim⟩
  choose w hw using pick
  let e (x : ℕ) := orderOf (x:ZMod (w x)) / 4
  have we (x : ℕ) (hx : x ∈ t) : e x = f x := by
    unfold e
    rw [(hw x hx).2.2]
    omega
  have labels : ∀ x∈t, 13 ≤ x ∧ 0 < e x ∧ w x ∈ insert 7 (insert 11 t) ∧ w x ≠ x ∧
      orderOf (x:ZMod (w x)) = 4*e x+2 := by
    intro x hx
    rw [we x hx]
    exact ⟨(large x hx).1,(large x hx).2.2.1,hw x hx⟩
  have L' : F t e = L := by
    unfold L F
    apply Finset.prod_congr rfl
    intro x hx
    rw [we x hx]
  let fill (i j k l x : ℕ) := if x ∈ t then e x else
    if x = 3 then i else if x = 5 then j else if x = 7 then k else if x = 11 then l else 0
  have filled : fill a b c d = f := by
    funext x
    by_cases hx : x ∈ t
    · simp only [fill, if_pos hx, we x hx]
    simp only [fill, if_neg hx]
    by_cases h3 : x = 3
    · subst x; simp [a]
    by_cases h5 : x = 5
    · subst x; simp [b]
    by_cases h7 : x = 7
    · subst x; simp [c]
    by_cases h11 : x = 11
    · subst x; simp [d]
    have hn : x ∉ s := fun hxs => hx (Finset.mem_sdiff.mpr
      ⟨hxs, by simp [small,h3,h5,h7,h11]⟩)
    simp [h3,h5,h7,h11,hs.2 x hn]
  let test (g : ℕ → ℕ) : Prop :=
    let S := (t ∪ small).filter (fun x => 0 < g x)
    (∀ x∈S, x.Prime ∧ Odd x ∧ x^(2*g x+1) < horizon S.card (2*S.card) ∧
      ∀ m : ℕ, 1 < m → m ∣ 2*g x+1 →
        ∃ q ∈ insert 7 S, orderOf (x:ZMod q) = 2*m ∧ 2*m ∣ q-1 ∧
          q ∣ numerator x (g x)) →
    (∀ u ⊂ S, u.Nonempty → (∀ p∈u, ∀ q∈S \ u, ¬ q ∣ numerator p (g p)) →
      u = {3} ∧ g 3 = 1) →
    11 * F S g ≠ 7 * U S g
  have reject (g : ℕ → ℕ) (hg : g = f) (H : test g) : False := by
    have restored : (t ∪ small).filter (fun x => 0 < f x) = s := by
      ext x
      rw [Finset.mem_filter]
      constructor
      · intro hx
        by_contra hn
        have hv := hx.2
        rw [hs.2 x hn] at hv
        omega
      · intro hx
        refine ⟨?_,(hs.1 x hx).2.2⟩
        by_cases hm : x ∈ small
        · exact Finset.mem_union_right _ hm
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,hm⟩)
    rw [hg] at H
    dsimp only [test] at H
    rw [restored] at H
    have spec (x : ℕ) (hx : x ∈ s) :
        x.Prime ∧ Odd x ∧ x^(2*f x+1) < horizon s.card (2*s.card) ∧
        ∀ m : ℕ, 1 < m → m ∣ 2*f x+1 →
          ∃ q ∈ insert 7 s, orderOf (x:ZMod q) = 2*m ∧ 2*m ∣ q-1 ∧
            q ∣ numerator x (f x) :=
      ⟨(hs.1 x hx).1,(hs.1 x hx).2.1,set_height s f hs eq x hx,
        support_orders s f hs.1 eq x hx⟩
    exact H spec (closed_part s f hs.1 eq) eq
  by_cases ha : a=0
  · have v5 := val5 a b c d L B lpos (cop 5 (by decide) (by decide)) h
    have v7 := val7 a b c d L B lpos (cop 7 (by decide) (by decide)) h
    have b' : guess5 L=b := by unfold guess5; omega
    have c' : guess7 L=c := by
      simp only [ha,show numerator 3 0=1 by decide,v,Nat.factorization_one,Finsupp.zero_apply,zero_add] at v7
      unfold guess7
      rw [b']
      change (Nat.factorization (numerator 5 b) 7+Nat.factorization L 7-1)/2=c
      omega
    have d' : fromSeven L = d := by
      unfold fromSeven
      rw [c']
      omega
    have X : test (fill 0 (guess5 (F t e)) (guess7 (F t e)) (fromSeven (F t e))) :=
      withoutThree t w labels
    rw [L',b',c',d'] at X
    rw [ha] at filled
    exact reject _ filled X
  · have Apos := Nat.pos_of_ne_zero ha
    obtain ⟨b0,c0⟩ := no_simultaneous a b c d L B bpos lf dpos h Apos
    have v3 := val3 a b c d L B lpos (cop 3 (by decide) (by decide)) h
    have d' : guess11 L=d := by
      simp only [c0,show numerator 7 0=1 by decide,v,Nat.factorization_one,Finsupp.zero_apply,add_zero] at v11
      unfold guess11 v
      omega
    have a' : guess3 L=a := by
      simp only [b0,show numerator 5 0=1 by decide,v,Nat.factorization_one,Finsupp.zero_apply,zero_add] at v3
      unfold guess3
      rw [d']
      unfold v
      omega
    have X : 0 < guess3 (F t e) →
        test (fill (guess3 (F t e)) 0 0 (guess11 (F t e))) :=
      fun hx => withThree t w hx labels
    rw [L',a',d'] at X
    rw [b0,c0] at filled
    exact reject _ filled (X Apos)
end OMA.R_mo_366052_R3
