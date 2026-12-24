import OMAStatements.S_mo_366052
import Mathlib

/-!
# Eliminating the four smallest odd primes from the cyclic element-order equation

Write L and U for the products of the numerator and square denominator factors
at primes at least 13. For an active prime p, the local normalized factor is
(p^(2a+1)+1)/((p+1)p^(2a)). At 11 the exponent is forced by its valuation in
the other numerators X. The 11-free part of X must equal 84Y−121X. If 3 is
absent, we recover the exponents at 5 and 7 successively from L. If 3 is
present, comparing the local factors excludes 5 and 7; we recover the exponent
at 3 after determining the one at 11. Both hypotheses have a finite search for
each number of large primes. Source: https://mathoverflow.net/questions/366052 .
-/

namespace CyclicHeight366052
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
end CyclicHeight366052

namespace OMA.R_mo_366052_R1
open scoped BigOperators

/-- Search the remaining primes at least 13 when 3 is absent; recover 5 and 7 first. -/
def H1 : Prop := ∀ (s : Finset ℕ) (e : ℕ→ℕ),
    (∀ p∈s, 13≤p ∧ p.Prime ∧ 0<e p ∧ p^(2*e p+1)<(fun t : ℕ => t+11*(s.card+4)*(t+1)^(s.card+4)+1)^[2*(s.card+4)] 2) →
    let f (p a : ℕ) := (p^(2*a+1)+1)/(p+1)
    let L := ∏ p∈s, f p (e p)
    let U := ∏ p∈s, p^(2*e p)
    let b := (L.factorization 5)/2
    let c := ((f 5 b).factorization 7 + L.factorization 7 - 1)/2
    let X := f 5 b * f 7 c * L
    let Y := 5^(2*b)*7^(2*c)*U
    ¬(Odd (X.factorization 11) ∧ 84*Y=121*X+X/11^(X.factorization 11))

/-- Search the remaining primes at least 13 when 3 is present; recover 11 and 3 first. -/
def H2 : Prop := ∀ (s : Finset ℕ) (e : ℕ→ℕ),
    (∀ p∈s, 13≤p ∧ p.Prime ∧ 0<e p ∧ p^(2*e p+1)<(fun t : ℕ => t+11*(s.card+4)*(t+1)^(s.card+4)+1)^[2*(s.card+4)] 2) →
    let f (p a : ℕ) := (p^(2*a+1)+1)/(p+1)
    let L := ∏ p∈s, f p (e p)
    let U := ∏ p∈s, p^(2*e p)
    let d := (1+L.factorization 11)/2
    let a := ((f 11 d).factorization 3+L.factorization 3)/2
    let X := f 3 a * L
    let Y := 3^(2*a)*U
    0<a → ¬(Odd (X.factorization 11) ∧ 84*Y=121*X+X/11^(X.factorization 11))

set_option maxHeartbeats 2000000 in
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
      ∀ p∈s,p^(2*a p+1)<horizon s.card (2*s.card) := CyclicHeight366052.bounded_support s a hs eq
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
  have numerator_mod (p a : ℕ) (hp : 1<p) : numerator p a % p = 1 := by
    have h := congrArg (fun n : ℕ => n%p) (num_spec p a)
    simpa [Nat.mul_mod,Nat.add_mod,Nat.mod_eq_of_lt hp] using h
  have strip_eleven (a L U : ℕ) (hL : 0<L) (hU : ¬11∣U)
      (heq : 11*numerator 11 a*L=7*11^(2*a)*U) :
      L.factorization 11+1=2*a ∧ 84*U=121*L+L/11^(L.factorization 11) := by
    have hp : Nat.Prime 11 := by decide
    have nf : ¬11∣numerator 11 a := by
      intro h
      have hz := Nat.mod_eq_zero_of_dvd h
      have hm := numerator_mod 11 a (by decide)
      omega
    have fnz : numerator 11 a ≠0 := fun h => nf (h ▸ dvd_zero _)
    have unz : U≠0 := fun h => hU (h ▸ dvd_zero _)
    have hV := congrArg (fun n : ℕ => n.factorization 11) heq
    simp only [Nat.factorization_mul (mul_ne_zero (by decide : 11≠0) fnz) hL.ne',
      Nat.factorization_mul (by decide : 11≠0) fnz,
      Nat.factorization_mul (show 7*11^(2*a)≠0 by positivity) unz,
      Nat.factorization_mul (by decide : 7≠0) (show 11^(2*a)≠0 by positivity),
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nf,
      Nat.factorization_eq_zero_of_not_dvd hU,hp.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬11∣7),
      Nat.Prime.factorization_pow hp, Finsupp.single_eq_same] at hV
    have first : L.factorization 11+1=2*a := by omega
    refine ⟨first,?_⟩
    let d := 11^(L.factorization 11)
    have hd : d ∣ L := Nat.ordProj_dvd _ _
    have hx : d*(L/d)=L := Nat.mul_div_cancel' hd
    have hpos : 0<d := by dsimp [d]; positivity
    have hp2 : 11^(2*a)=d*11 := by rw [← first,pow_succ]
    have hs := num_spec 11 a
    rw [hp2] at hs heq
    apply Nat.eq_of_mul_eq_mul_left hpos
    change d*(84*U)=d*(121*L+(L/d))
    nlinarith only [heq,congrArg (fun z : ℕ => z*L) hs,hx]
  let lifts (X Y : ℕ) : Prop := Odd (v 11 X) ∧ 84*Y=121*X+X/11^(v 11 X)
  let guess5 (L : ℕ) := v 5 L/2
  let guess7 (L : ℕ) := (v 7 (numerator 5 (guess5 L))+v 7 L-1)/2
  let guess11 (L : ℕ) := (1+v 11 L)/2
  let guess3 (L : ℕ) := (v 3 (numerator 11 (guess11 L))+v 3 L)/2
  have lift_from (a b c d L U : ℕ) (l : 0<L) (u : ¬11∣U)
      (eq : lhs a b c d L=rhs a b c d U) :
      lifts (numerator 3 a*numerator 5 b*numerator 7 c*L) (3^(2*a)*5^(2*b)*7^(2*c)*U) := by
    let X := numerator 3 a*numerator 5 b*numerator 7 c*L
    let Y := 3^(2*a)*5^(2*b)*7^(2*c)*U
    have f3 := fpos 3 a (by decide)
    have f5 := fpos 5 b (by decide)
    have f7 := fpos 7 c (by decide)
    have x : 0<X := by dsimp [X]; positivity
    have y : ¬11∣Y := by
      have hp : Nat.Prime 11 := by decide
      dsimp [Y]
      have h3 : ¬11∣3^(2*a) := fun h => (by decide : ¬11∣3) (hp.dvd_of_dvd_pow h)
      have h5 : ¬11∣5^(2*b) := fun h => (by decide : ¬11∣5) (hp.dvd_of_dvd_pow h)
      have h7 : ¬11∣7^(2*c) := fun h => (by decide : ¬11∣7) (hp.dvd_of_dvd_pow h)
      simp only [hp.dvd_mul,h3,h5,h7,u,or_self,not_false_eq_true]
    have e : 11*numerator 11 d*X = 7*11^(2*d)*Y := by
      simpa only [X,Y,lhs,rhs,mul_left_comm,mul_comm,mul_assoc] using eq
    obtain ⟨h,H⟩ := strip_eleven d X Y x y e
    refine ⟨?_,H⟩
    change Odd (X.factorization 11)
    rw [Nat.odd_iff]
    omega
  have h1 : ∀ (s : Finset ℕ) (e : ℕ→ℕ), only_large s e →
      let L := F s e
      let U' := U s e
      let b := guess5 L
      let c := guess7 L
      ¬lifts (numerator 5 b*numerator 7 c*L) (5^(2*b)*7^(2*c)*U') := withoutThree
  have h2 : ∀ (s : Finset ℕ) (e : ℕ→ℕ), only_large s e →
      let L := F s e
      let U' := U s e
      let a := guess3 L
      0<a → ¬lifts (numerator 3 a*L) (3^(2*a)*U') := withThree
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
  have el := lift_from a b c d L B lpos (cop 11 (by decide) (by decide)) h
  have v11 := val11 a b c d L B lpos (cop 11 (by decide) (by decide)) h
  have dpos : 0<d := by omega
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
    have x := h1 t f large
    change ¬lifts (numerator 5 (guess5 L)*numerator 7 (guess7 L)*L)
      (5^(2*guess5 L)*7^(2*guess7 L)*B) at x
    rw [b',c'] at x
    apply x
    simpa [ha,numerator] using el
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
    have x := h2 t f large
    change 0<guess3 L → ¬lifts (numerator 3 (guess3 L)*L) (3^(2*guess3 L)*B) at x
    rw [a'] at x
    apply x Apos
    simpa [b0,c0,numerator] using el
end OMA.R_mo_366052_R1
