import OMAStatements.S_oeis_a269304
import Mathlib.Tactic

namespace OMA.R_oeis_a269304_R3
open OMA.S_oeis_a269304

/-- Adjacent meeting for eligible multiples of four other than powers of two. -/
def H1 : Prop :=
  ∀ m : ℕ, 4≤m → 4∣m → (¬ ∃ e : ℕ, m=2^e) →
    (∃ d : ℕ, d∣m ∧ max 1 (m.primeFactors.sup id)<d ∧ (d-1).Prime) →
    ∃ i j : ℕ, (step^[i]) m=(step^[j]) (m+1)

/-- Adjacent meeting for eligible residues two modulo four having
a prime divisor at least seven congruent to three modulo four. -/
def H2 : Prop :=
  ∀ m : ℕ, 4≤m → m%4=2 →
    (∃ p : ℕ, p.Prime ∧ p∣m ∧ p%4=3 ∧ 7≤p) →
    (∃ d : ℕ, d∣m ∧ max 1 (m.primeFactors.sup id)<d ∧ (d-1).Prime) →
    ∃ i j : ℕ, (step^[i]) m=(step^[j]) (m+1)

lemma odd_nonpower {n : ℕ} (hn : 1<n) (ho : n%2=1) : ¬ ∃ e : ℕ, n=2^e := by
  rintro ⟨(_|e),rfl⟩
  · simp at hn
  · rw [pow_succ] at ho; omega

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 100000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a269304.main := by
  intro hOne hTwo
  let gpf (n : ℕ) : ℕ := max 1 (n.primeFactors.sup id)

  have gpf_split {n : ℕ} (hn : 1 < n) :
      ∃ k, n = k * gpf n ∧ (gpf n).Prime ∧ 0 < k ∧
        step n = k * (gpf n + 1) + 1 ∧
        ∀ r, r.Prime → r ∣ k → r ≤ gpf n := by
    have hm : n.primeFactors.sup id ∈ n.primeFactors :=
      by simpa using Finset.sup_mem_of_nonempty (f := id) (Nat.nonempty_primeFactors.mpr hn)
    have hmax : gpf n = n.primeFactors.sup id :=
      max_eq_right (Nat.prime_of_mem_primeFactors hm).one_lt.le
    rw [← hmax] at hm
    have hp := Nat.prime_of_mem_primeFactors hm
    have hd := Nat.dvd_of_mem_primeFactors hm
    let k := n / gpf n
    have hk : k * gpf n = n := Nat.div_mul_cancel hd
    refine ⟨k,hk.symm,hp,?_,?_,?_⟩
    · exact Nat.pos_of_ne_zero (fun e => by rw [e, Nat.zero_mul] at hk; omega)
    · change n + k + 1 = _
      rw [Nat.mul_add, Nat.mul_one,hk]
    · intro r hr hdr
      have hdn : r ∣ n := hk ▸ dvd_mul_of_dvd_left hdr _
      exact hmax ▸ Finset.le_sup (f := id) (hr.mem_primeFactors hdn (by omega))

  have no_even_predecessor {n m : ℕ} (hn : 4 < n) (he : 2 ∣ n) (hm : 0 < m) :
      step m ≠ n := by
    intro h
    by_cases hm1 : m = 1
    · subst m
      norm_num [step] at h
      omega
    obtain ⟨k,_,hp,hk,hs,hpr⟩ := gpf_split (n := m) (by omega)
    have even : 2 ∣ k * (gpf m + 1) + 1 := by rwa [← hs, h]
    rcases hp.eq_two_or_odd with h2 | ho
    · rw [h2] at hs hpr
      by_cases hk1 : k = 1
      · simp [hk1] at hs
        omega
      obtain ⟨r,hr,hrk⟩ := Nat.exists_prime_and_dvd hk1
      have hr2 : r = 2 := le_antisymm (hpr _ hr hrk) hr.two_le
      rw [hr2] at hrk
      obtain ⟨u,hu⟩ := hrk
      rw [hu] at hs
      omega
    · have hdiv : 2 ∣ gpf m + 1 := by omega
      have := dvd_mul_of_dvd_right hdiv k
      omega

  let meets (a b : ℕ) : Prop := ∃ i j : ℕ, (step^[i]) a = (step^[j]) b

  have meets_trans {a b c : ℕ} (hab : meets a b) (hbc : meets b c) : meets a c := by
    obtain ⟨i,j,hij⟩ := hab
    obtain ⟨k,l,hkl⟩ := hbc
    refine ⟨k+i,j+l,?_⟩
    calc
      (step^[k+i]) a = (step^[k]) ((step^[j]) b) := by rw [Function.iterate_add_apply, hij]
      _ = (step^[j]) ((step^[k]) b) := by
        rw [← Function.iterate_add_apply, Nat.add_comm k j, Function.iterate_add_apply]
      _ = (step^[j+l]) c := by rw [hkl, Function.iterate_add_apply]

  let adjacentAux (n : ℕ) : ℕ := n + n / gpf n

  have aux_at_factor {n p k : ℕ} (hp : gpf n = p) (hp0 : 0<p)
      (he : n=k*p) : adjacentAux n = k*(p+1) := by
    unfold adjacentAux
    rw [hp,he,Nat.mul_div_cancel _ hp0,Nat.mul_add,Nat.mul_one]

  have adjacentAux_hits_power (n : ℕ) (hn : 0<n) :
      ∃ i b, (adjacentAux^[i]) n = 2^b := by
    suffices aux : ∀ d a : ℕ, 0<d → ∃ i b, (adjacentAux^[i]) (2^a*d)=2^b by
      simpa using aux n 0 hn
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro a hd
      by_cases h1 : d=1
      · exact ⟨0,a,by simp [h1]⟩
      by_cases he : 2∣d
      · obtain ⟨e,he⟩ := he
        have epos : 0<e := by omega
        have elt : e<d := by omega
        simpa [pow_succ,he,Nat.mul_assoc] using ih e elt (a+1) epos
      let N := 2^a*d
      have hpow : 0<(2:ℕ)^a := pow_pos (by decide) _
      have hN : 1<N := by exact (show 1<d by omega).trans_le (Nat.le_mul_of_pos_left _ hpow)
      obtain ⟨k,hk,hp,_,_,_⟩ := gpf_split hN
      obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd h1
      have hqn : q∣N := dvd_mul_of_dvd_right hqd _
      have hqle : q≤gpf N := (Finset.le_sup (f:=id) (hq.mem_primeFactors hqn (by omega))).trans (le_max_right _ _)
      have hq2 : q≠2 := by rintro rfl; exact he hqd
      have hPL : 2<gpf N := by have := hq.two_le; omega
      have hpd : gpf N ∣ d := by
        have hpn : gpf N∣2^a*d := ⟨k, hk.trans (Nat.mul_comm _ _)⟩
        rcases hp.dvd_mul.mp hpn with hh | hh
        · have : gpf N∣2 := hp.dvd_of_dvd_pow hh
          have := Nat.le_of_dvd (by decide : 0<2) this
          omega
        · exact hh
      obtain ⟨s,hs⟩ := hpd
      have hs0 : 0<s := by by_contra! h; simp [show s=0 by omega] at hs; omega
      have hpo : 2∣gpf N+1 := by
        rcases hp.eq_two_or_odd with h | h <;> omega
      obtain ⟨u,hu⟩ := hpo
      have hu1 : u<gpf N := by omega
      have hu0 : 0<u := by omega
      have hh : s*u<d := calc
        s*u < s*gpf N := Nat.mul_lt_mul_of_pos_left hu1 hs0
        _ = d := (Nat.mul_comm _ _).trans hs.symm
      have hfac : N = (2^a*s)*gpf N := calc
        N = 2^a*(gpf N*s) := congrArg (fun m : ℕ => 2^a*m) hs
        _ = _ := by ac_rfl
      have hstep : adjacentAux N=2^(a+1)*(s*u) := by
        rw [aux_at_factor rfl hp.pos hfac,hu,pow_succ]; ring
      obtain ⟨t,b,h⟩ := ih _ hh (a+1) (Nat.mul_pos hs0 hu0)
      refine ⟨t+1,b,?_⟩
      change (adjacentAux^[t+1]) N=_
      rw [Function.iterate_succ_apply,hstep,h]

  have adjacentAux_image_iff_divisor {m : ℕ} (hm : 4≤m) (heven : 2∣m) :
      (∃ n : ℕ, 1<n ∧ adjacentAux n=m) ↔
      ∃ d : ℕ, d∣m ∧ gpf m<d ∧ (d-1).Prime := by
    constructor
    · rintro ⟨n,hn,hmn⟩
      obtain ⟨k,hk,hp,_,_,hpr⟩ := gpf_split hn
      have em : m=k*(gpf n+1) := hmn.symm.trans (aux_at_factor rfl hp.pos hk)
      obtain ⟨u,hu,hr,_,_,_⟩ := gpf_split (n:=m) (by omega)
      have hd : gpf m ∣ k*(gpf n+1) := ⟨u, em.symm.trans (hu.trans (Nat.mul_comm _ _))⟩
      have bound : gpf m ≤ gpf n+1 := by
        rcases hr.dvd_mul.mp hd with h | h
        · exact (hpr _ hr h).trans (Nat.le_succ _)
        · exact Nat.le_of_dvd (by omega) h
      rcases hp.eq_two_or_odd with h2 | ho
      · rw [h2] at em bound
        have ek : 2∣k := by rw [em] at heven; omega
        obtain ⟨a,ha⟩ := ek
        refine ⟨6, ⟨a,?_⟩,by omega,by decide⟩
        rw [em,ha]; ring
      · have hneq : gpf m≠gpf n+1 := by
          intro h
          have evenr : 2∣gpf m := by omega
          have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp evenr
          have hmin := hp.two_le
          omega
        exact ⟨gpf n+1, ⟨k,em.trans (Nat.mul_comm _ _)⟩,by omega,by simpa using hp⟩
    · rintro ⟨d,⟨k,hk⟩,hbound,hp⟩
      have hp2 := hp.two_le
      have kd : 0<k := by by_contra! e; simp [show k=0 by omega] at hk; omega
      have hb : k.primeFactors.sup id ≤ d-1 := by
        refine Finset.sup_le fun r hr => ?_
        have hprime := Nat.prime_of_mem_primeFactors hr
        have hd : r∣m := hk ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hr) _
        have hle : r ≤ gpf m := (Finset.le_sup (f:=id) (hprime.mem_primeFactors hd (by omega))).trans (le_max_right _ _)
        exact show id r ≤ d-1 by simpa using (show r≤d-1 by omega)
      have hg : gpf (k*(d-1))=d-1 := by
        simp [gpf,Nat.primeFactors_mul kd.ne' hp.ne_zero,hp.primeFactors,hb,max_eq_right hp.one_lt.le]
      refine ⟨k*(d-1), hp.one_lt.trans_le (Nat.le_mul_of_pos_left _ kd),?_⟩
      rw [aux_at_factor hg hp.pos rfl,show d-1+1=d by omega,hk,Nat.mul_comm]

  have iter_lower (a N : ℕ) : N ≤ (step^[N]) a := by
    induction N with
    | zero => omega
    | succ N ih =>
      rw [Function.iterate_succ_apply']
      let m := (step^[N]) a
      change N+1 ≤ m + m / gpf m + 1
      exact Nat.succ_le_succ (ih.trans (Nat.le_add_right m _))

  have start_le_iterate (a i : ℕ) : a ≤ (step^[i]) a := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      let m := (step^[i]) a
      change a ≤ m + m / gpf m + 1
      exact ih.trans ((Nat.le_add_right m _).trans (Nat.le_succ _))

  let primeWeightStep (n : ℕ) (rec : (m : ℕ) → m<n → ℕ) : ℕ :=
    if hn : n≤2 then if n=2 then 1 else 0
    else 1 + (((n+1)/2).primeFactorsList.attach.map (fun p =>
      rec p.1 (lt_of_le_of_lt (Nat.le_of_mem_primeFactorsList p.2) (by omega)))).sum
  let primeSlopeWeight (n : ℕ) : ℕ := Nat.strongRecOn (motive := fun _ => ℕ) n primeWeightStep
  have primeSlope_eq (n : ℕ) : primeSlopeWeight n =
      (if hn : n≤2 then if n=2 then 1 else 0
       else 1 + (((n+1)/2).primeFactorsList.attach.map (fun p => primeSlopeWeight p.1)).sum) :=
    Nat.strongRecOn_eq primeWeightStep n

  let slopeWeight (n : ℕ) : ℕ := (n.primeFactorsList.map primeSlopeWeight).sum

  have slopeWeight_mul {a b : ℕ} (ha : 0<a) (hb : 0<b) :
      slopeWeight (a*b) = slopeWeight a + slopeWeight b := by
    calc
      _ = ((a.primeFactorsList ++ b.primeFactorsList).map primeSlopeWeight).sum :=
        ((Nat.perm_primeFactorsList_mul ha.ne' hb.ne').map primeSlopeWeight).sum_eq
      _ = _ := by rw [List.map_append]; exact List.sum_append_nat

  have slopeWeight_prime {p : ℕ} (hp : p.Prime) : slopeWeight p = primeSlopeWeight p := by
    simp [slopeWeight, Nat.primeFactorsList_prime hp]

  have slopeWeight_two : slopeWeight 2 = 1 := by
    rw [slopeWeight_prime (by decide), primeSlope_eq]
    decide

  have slopeWeight_prime_succ {p : ℕ} (hp : p.Prime) (hne : p ≠ 2) :
      slopeWeight p = slopeWeight (p+1) := by
    rcases hp.eq_two_or_odd with h2 | ho
    · contradiction
    have hlarge : ¬ p ≤ 2 := by have := hp.two_le; omega
    have he : p+1 = 2*((p+1)/2) := by omega
    calc
      slopeWeight p = 1 + slopeWeight ((p+1)/2) := by
        rw [slopeWeight_prime hp, primeSlope_eq]
        simp only [dif_neg hlarge, List.attach_map_val, slopeWeight]
      _ = slopeWeight (2*((p+1)/2)) := by
        rw [slopeWeight_mul (by decide) (by omega), slopeWeight_two]
      _ = slopeWeight (p+1) := congrArg slopeWeight he.symm

  have slopeWeight_three : slopeWeight 3 = 2 := by
    rw [slopeWeight_prime_succ (by decide) (by decide)]
    change slopeWeight (2*2) = 2
    rw [slopeWeight_mul (by decide) (by decide), slopeWeight_two]

  have slopeWeight_cubic_bound {n : ℕ} (hn : 0 < n) : 5^slopeWeight n ≤ n^3 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hp : n.Prime
      · by_cases hs : n < 7
        · interval_cases n <;> first | exact False.elim ((by decide : ¬ Nat.Prime _) hp) | decide +kernel
        · let k := (n+1)/2
          have ho := hp.eq_two_or_odd.resolve_left (by omega)
          have he : n+1 = 2*k := by dsimp [k]; omega
          have hk : 0 < k := by omega
          have hb := ih k (by omega) hk
          rw [slopeWeight_prime_succ hp (by omega), he, slopeWeight_mul (by decide) hk,
            slopeWeight_two, pow_add]
          have hk4 : 4 ≤ k := by omega
          obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hk4
          have hn' : n = 7+2*a := by omega
          rw [ha] at hb
          rw [ha, hn']
          nlinarith only [hb, Nat.zero_le a, Nat.zero_le (a^2), Nat.zero_le (a^3)]
      · by_cases h1 : n = 1
        · subst n; decide +kernel
        obtain ⟨a,b,ha,hb,hab⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp hp
        have hz : 0 < a*b := hab ▸ hn
        have ha0 := Nat.pos_of_mul_pos_right hz
        have hb0 := Nat.pos_of_mul_pos_left hz
        rw [←hab, slopeWeight_mul ha0 hb0, pow_add, mul_pow]
        exact Nat.mul_le_mul (ih a ha ha0) (ih b hb hb0)

  let NonPowerBridge : Prop := ∀ n : ℕ, 4 ≤ n →
    (¬ ∃ e : ℕ, n=2^e) →
    (¬ ∃ e : ℕ, adjacentAux n=2^e) → meets (adjacentAux n) (adjacentAux n+1)

  have transfer_swap {x y : ℕ} (h : meets x y) : meets y x := by
    obtain ⟨i,j,e⟩ := h
    exact ⟨j,i,e.symm⟩

  have transfer_step (n : ℕ) : meets n (step n) := ⟨1,0,rfl⟩

  have weight_pow_two (e : ℕ) : slopeWeight (2^e)=e := by
    induction e with
    | zero => simp [slopeWeight]
    | succ e ih =>
      rw [pow_succ,slopeWeight_mul (pow_pos (by decide) _) (by decide),ih,slopeWeight_two]

  have transfer_weight {n : ℕ} (hn : 1<n) (hnp : ¬ ∃ e : ℕ, n=2^e) :
      slopeWeight (adjacentAux n)=slopeWeight n := by
    obtain ⟨k,hk,hp,hk0,hs,_⟩ := gpf_split hn
    have hne : gpf n≠2 := by
      intro hg
      obtain ⟨j,u,hu,h⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=n) (by omega) 2 (by decide)
      by_cases h1 : u=1
      · exact hnp ⟨j,by simpa [h1] using h⟩
      obtain ⟨p,hp',hd⟩ := Nat.exists_prime_and_dvd h1
      have hdm : p ∣ n := h ▸ dvd_mul_of_dvd_right hd _
      have hin := hp'.mem_primeFactors hdm (show n≠0 by omega)
      have hle : p ≤ gpf n := (Finset.le_sup (f:=id) hin).trans (le_max_right _ _)
      have heq : p=2 := by have := hp'.two_le; omega
      exact hu (heq ▸ hd)
    have ha : adjacentAux n=k*(gpf n+1) := Nat.add_right_cancel (show adjacentAux n+1=_ from hs)
    rw [ha,slopeWeight_mul hk0 (by omega),←slopeWeight_prime_succ hp hne]
    conv_rhs => rw [hk,slopeWeight_mul hk0 hp.pos]

  have firstHitTransfer (i n : ℕ) (hn : 1<n)
      (hnp : ¬ ∃ e : ℕ, n=2^e) (hit : ∃ e : ℕ, (adjacentAux^[i]) n=2^e) :
      (∃ j, (adjacentAux^[j]) n=2^slopeWeight n ∧
        ∀ k<j, ¬ ∃ e : ℕ, (adjacentAux^[k]) n=2^e) ∧
        (NonPowerBridge → meets n (2^slopeWeight n+1)) := by
    induction i generalizing n with
    | zero => exact False.elim (hnp hit)
    | succ i ih =>
      have hw := transfer_weight hn hnp
      have hnext : step n=adjacentAux n+1 := rfl
      by_cases hp : ∃ e : ℕ, adjacentAux n=2^e
      · obtain ⟨e,he⟩ := hp
        rw [he,weight_pow_two] at hw
        rw [←hw]
        refine ⟨⟨1,he,?_⟩,
          fun _ => ⟨1,0,by simp [hnext,he]⟩⟩
        intro k hk
        have e0 : k=0 := by omega
        subst k
        exact hnp
      have h4 : 4≤n := by
        by_contra! h
        interval_cases n
        · exact hnp ⟨1,rfl⟩
        · exact hp ⟨2,by norm_num [adjacentAux,gpf,(by decide : Nat.Prime 3).primeFactors]⟩
      have haux : n≤adjacentAux n := Nat.le_add_right _ _
      rw [Function.iterate_succ_apply] at hit
      obtain ⟨⟨j,hj,hmin⟩,hm⟩ := ih _ (lt_of_lt_of_le hn haux) hp hit
      rw [hw] at hj hm
      refine ⟨⟨j+1,by rwa [Function.iterate_succ_apply],?_⟩,?_⟩
      · intro k hk
        cases k with
        | zero => exact hnp
        | succ k => rw [Function.iterate_succ_apply]; exact hmin _ (by omega)
      · intro bridge
        exact meets_trans (transfer_step n) (meets_trans (transfer_swap (bridge n h4 hnp hp)) (hm bridge))

  have firstAuxPower_height {n : ℕ} (hn : 1<n) (hnp : ¬ ∃ e : ℕ, n=2^e) :
      ∃ j, (adjacentAux^[j]) n=2^slopeWeight n ∧
        ∀ k<j, ¬ ∃ e : ℕ, (adjacentAux^[k]) n=2^e := by
    obtain ⟨i,e,he⟩ := adjacentAux_hits_power n (by omega)
    exact (firstHitTransfer i n hn hnp ⟨e,he⟩).1

  have odd_weight_ge_two {n : ℕ} (hn : 1<n) (ho : n%2=1) : 2≤slopeWeight n := by
    obtain ⟨j,hj,_⟩ := firstAuxPower_height hn (odd_nonpower hn ho)
    have mono (k : ℕ) : n≤(adjacentAux^[k]) n := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (Nat.le_add_right _ _)
    have hh : 2≤slopeWeight n := by
      have := mono j
      rw [hj] at this
      by_contra! h
      interval_cases h' : slopeWeight n <;> simp at this <;> omega
    exact hh

  have meets_flip {a b : ℕ} (h : meets a b) : meets b a := by
    obtain ⟨i,j,e⟩ := h
    exact ⟨j,i,e.symm⟩

  have meets_last_aux_successor (x j : ℕ)
      (bridge : ∀ t : ℕ, t<j →
        let m := (adjacentAux^[t+1]) x
        meets m (m+1)) :
      meets x ((adjacentAux^[j+1]) x+1) := by
    induction j generalizing x with
    | zero => exact ⟨1,0,rfl⟩
    | succ j ih =>
      have hb := bridge 0 (Nat.zero_lt_succ _)
      have he : meets x (adjacentAux x+1) := ⟨1,0,rfl⟩
      have tail := ih (adjacentAux x) (fun t ht => by
        simpa only [Function.iterate_succ_apply (f := adjacentAux) (t+1)]
          using bridge (t+1) (by omega))
      rw [Function.iterate_succ_apply]
      exact meets_trans (meets_trans he (meets_flip hb)) tail

  have cone_aux_even {n : ℕ} (hn : 4 ≤ n) : 2 ∣ adjacentAux n := by
    have he : step n = adjacentAux n + 1 := rfl
    have hx : n ≤ adjacentAux n := Nat.le_add_right _ _
    by_contra h
    exact no_even_predecessor (by omega : 4 < step n) (by omega) (by omega : 0<n) rfl

  have cone_aux_four {n : ℕ} (hn : 1<n) (heven : 2∣n)
      (hnp : ¬ ∃ e : ℕ, n=2^e) : 4∣adjacentAux n := by
    obtain ⟨k,hk,hp,_,hs,_⟩ := gpf_split hn
    have hne : gpf n≠2 := by
      intro hg
      obtain ⟨j,u,hu,h⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=n) (by omega) 2 (by decide)
      by_cases h1 : u=1
      · exact hnp ⟨j,by simpa [h1] using h⟩
      obtain ⟨p,hp',hd⟩ := Nat.exists_prime_and_dvd h1
      have hdm : p ∣ n := h ▸ dvd_mul_of_dvd_right hd _
      have hin := hp'.mem_primeFactors hdm (show n≠0 by omega)
      have hle : p ≤ gpf n := (Finset.le_sup (f:=id) hin).trans (le_max_right _ _)
      have heq : p=2 := by have := hp'.two_le; omega
      exact hu (heq ▸ hd)
    have ho := hp.eq_two_or_odd.resolve_left hne
    have hk2 : 2∣k := by
      rw [hk] at heven
      rcases (Nat.prime_two.dvd_mul.mp heven) with hk'|hp'
      · exact hk'
      · omega
    have hd : 2 ∣ gpf n+1 := by omega
    have hv : adjacentAux n = k*(gpf n+1) := Nat.add_right_cancel hs
    rw [hv]
    exact Nat.mul_dvd_mul hk2 hd

  have factor_avoiding_two_mod_four (D : ℕ → Prop)
      (hd2 : ∀ m, D m → m%4=2)
      (hb : ∀ n : ℕ, 4≤n → (¬ ∃ e : ℕ, adjacentAux n=2^e) →
        ¬D (adjacentAux n) → meets (adjacentAux n) (adjacentAux n+1))
      {z : ℕ} (hz : 1<z) (ho : z%2=1) (hc : ¬D (adjacentAux z)) :
      meets z (2^slopeWeight z+1) := by
    by_cases h3 : z=3
    · subst z
      rw [slopeWeight_three]
      exact ⟨1,0,by decide +kernel⟩
    have hz4 : 4 ≤ z := by omega
    have hnp : ¬ ∃ e : ℕ, z=2^e := by
      rintro ⟨(_|e),rfl⟩
      · simp at hz
      · rw [pow_succ] at ho; omega
    obtain ⟨j,hit,prior⟩ := firstAuxPower_height hz hnp
    cases j with
    | zero => exact False.elim (hnp ⟨_,hit⟩)
    | succ j =>
      rw [←hit]
      apply meets_last_aux_successor
      intro t ht
      have mono (k : ℕ) : z ≤ (adjacentAux^[k]) z := by
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (Nat.le_add_right _ _)
      rw [Function.iterate_succ_apply']
      apply hb _ (hz4.trans (mono t))
      · simpa only [Function.iterate_succ_apply'] using prior (t+1) (by omega)
      · cases t with
        | zero => exact hc
        | succ t =>
          have he : 2 ∣ (adjacentAux^[t+1]) z := by
            rw [Function.iterate_succ_apply']
            exact cone_aux_even (hz4.trans (mono t))
          have hd := cone_aux_four (hz.trans_le (mono (t+1))) he (prior (t+1) (by omega))
          intro bad
          have hm := hd2 _ bad
          omega

  have cone_prime_bound {p : ℕ} (hp : p.Prime) (h7 : 7≤p) :
      3*5^slopeWeight p ≤ 2*p^3 := by
    by_cases small : p<47
    · interval_cases p <;> first | exact False.elim ((by decide : ¬ Nat.Prime _) hp) | decide +kernel
    let u := (p+1)/2
    have ho := hp.eq_two_or_odd.resolve_left (by omega)
    have he : p+1=2*u := by dsimp [u]; omega
    have hu : 24≤u := by omega
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hu
    have hb := slopeWeight_cubic_bound (n:=u) (by omega)
    rw [slopeWeight_prime_succ hp (by omega),he,slopeWeight_mul (by decide) (by omega),
      slopeWeight_two,pow_add]
    have e : p=47+2*a := by omega
    rw [ha] at hb
    rw [ha,e]
    nlinarith only [hb,Nat.zero_le a,Nat.zero_le (a^2),Nat.zero_le (a^3)]

  have three_mod_four_factor (n : ℕ) (hn : n%4=3) :
      ∃ p : ℕ, p.Prime ∧ p∣n ∧ p%4=3 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hp : n.Prime
      · exact ⟨n,hp,dvd_refl _,hn⟩
      obtain ⟨a,b,ha,hb,hab⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp hp
      have h : a%4=3 ∨ b%4=3 := by
        rw [←hab,Nat.mul_mod] at hn
        have h1 := Nat.mod_lt a (by decide : 0<4)
        have h2 := Nat.mod_lt b (by decide : 0<4)
        interval_cases x : a%4 <;> interval_cases y : b%4 <;> simp_all
      rcases h with h|h
      · obtain ⟨p,hp,hpa,hm⟩ := ih _ ha h
        exact ⟨p,hp,hab ▸ dvd_mul_of_dvd_left hpa b,hm⟩
      · obtain ⟨p,hp,hpb,hm⟩ := ih _ hb h
        exact ⟨p,hp,hab ▸ dvd_mul_of_dvd_right hpb a,hm⟩

  let restrictedThree (m : ℕ) : Prop :=
    m%4=2 ∧ ∀ p : ℕ, p.Prime → p∣m → p%4=3 → p=3

  have restrictedThree_complement {m : ℕ} (he : 2∣m) :
      (¬ restrictedThree m) ↔
      m%4=0 ∨ (m%4=2 ∧ ∃ p : ℕ, p.Prime ∧ p∣m ∧ p%4=3 ∧ 7≤p) := by
    constructor
    · intro h
      by_cases h4 : m%4=2
      · refine Or.inr ⟨h4,?_⟩
        by_contra! hno
        apply h
        refine ⟨h4,fun p hp hd hp4 => ?_⟩
        have := hno p hp hd hp4
        omega
      · exact Or.inl (by omega)
    · rintro (h | ⟨_,p,hp,hd,h4,h7⟩) hm
      · have := hm.1
        omega
      · have := hm.2 p hp hd h4
        omega

  have restrictedThree_forces_three {y : ℕ} (hy : 1<y) (hy4 : y%4=3)
      (hm : restrictedThree (adjacentAux y)) : 3∣y ∧ 3∣adjacentAux y := by
    obtain ⟨k,hk,_,_,hs,_⟩ := gpf_split hy
    have hv : adjacentAux y=k*(gpf y+1) := Nat.add_right_cancel hs
    have e : adjacentAux y=y+k := by rw [hv,Nat.mul_add,Nat.mul_one,←hk]
    have hm4 := hm.1
    obtain ⟨q,hq,hqk,hq4⟩ := three_mod_four_factor k (by omega)
    have hky : k∣y := ⟨_,hk⟩
    have hkm : k∣adjacentAux y := ⟨_,hv⟩
    obtain rfl := hm.2 q hq (hqk.trans hkm) hq4
    exact ⟨hqk.trans hky,hqk.trans hkm⟩

  have restrictedThree_avoids {y : ℕ} (hy : 1<y) (hy4 : y%4=3) (hy3 : y%3=1) :
      ¬ restrictedThree (adjacentAux y) := by
    intro hm
    have := (restrictedThree_forces_three hy hy4 hm).1
    omega

  have restrictedThree_transition {m : ℕ} (hm : restrictedThree m)
      (hn : restrictedThree (adjacentAux (m+1))) :
      m%12=2 ∧ (adjacentAux (m+1))%12=6 := by
    have h := hm.1
    have h' := hn.1
    obtain ⟨s,t⟩ := restrictedThree_forces_three (by omega : 1<m+1) (by omega) hn
    omega

  have restrictedThree_escape_bounded (n : ℕ) :
      ∃ h : ℕ, h≤2 ∧ ¬restrictedThree (adjacentAux ((step^[h]) n)) := by
    let v := fun j : ℕ => adjacentAux ((step^[j]) n)
    have recu (j : ℕ) : v (j+1)=adjacentAux (v j+1) := by
      change adjacentAux ((step^[j+1]) n) = _
      rw [Function.iterate_succ_apply']; rfl
    by_contra! hfail
    have allc (j : ℕ) (hj : j≤2) : restrictedThree (v j) := hfail j hj
    have both (j : ℕ) (hj : j<2) : v j%12=2 ∧ v (j+1)%12=6 := by
      rw [recu]
      exact restrictedThree_transition (allc j (by omega)) (recu j ▸ allc (j+1) (by omega))
    have h0 : v 1%12=6 := (both 0 (by decide)).2
    have h1 : v 1%12=2 := (both 1 (by decide)).1
    omega

  have restrictedThree_escape {n : ℕ} (hn : 5≤n) (ho : n%2=1) :
      ∃ z : ℕ, 1<z ∧ z%2=1 ∧ (¬ restrictedThree (adjacentAux z)) ∧ meets n z := by
    obtain ⟨h,_,hout⟩ := restrictedThree_escape_bounded n
    have lo := hn.trans (start_le_iterate n h)
    refine ⟨_,by omega,?_,hout,⟨h,0,rfl⟩⟩
    cases h with
    | zero => exact ho
    | succ h =>
      rw [Function.iterate_succ_apply'] at lo ⊢
      by_contra! he
      exact no_even_predecessor (m := (step^[h]) n) (n := step ((step^[h]) n)) (by omega) (by omega) (by have := start_le_iterate n h; omega) rfl

  have small_representatives {h : ℕ} (lo : 2≤h) (hi : h≤16) :
      meets 5 (2^h+1) := by
    interval_cases h
    · exact ⟨0,0,by decide +kernel⟩
    · exact ⟨2,0,by decide +kernel⟩
    · exact ⟨5,1,by decide +kernel⟩
    · exact ⟨9,0,by decide +kernel⟩
    · exact ⟨17,2,by decide +kernel⟩
    · exact ⟨25,1,by decide +kernel⟩
    · exact ⟨42,3,by decide +kernel⟩
    · exact ⟨61,1,by decide +kernel⟩
    · exact ⟨109,14,by decide +kernel⟩
    · exact ⟨148,7,by decide +kernel⟩
    · exact ⟨236,25,by decide +kernel⟩
    · exact ⟨266,15,by decide +kernel⟩
    · exact ⟨387,42,by decide +kernel⟩
    · exact ⟨473,42,by decide +kernel⟩
    · exact ⟨674,16,by decide +kernel⟩

  have output_bound {y : ℕ} (hy : 31<y) (h31 : 31∣y)
      (h30 : y%30=1) : (3*31^3)*5^slopeWeight y ≤ (2*5^slopeWeight 31)*y^3 := by
    obtain ⟨v,hv⟩ := h31
    have hv1 : 1<v := by omega
    obtain ⟨q,hq,hqv⟩ := Nat.exists_prime_and_dvd (by omega : v≠1)
    have hqy : q∣y := hv ▸ dvd_mul_of_dvd_right hqv 31
    have hq7 : 7≤q := by
      have h2 := hq.two_le
      have hdiv := Nat.dvd_iff_mod_eq_zero.mp hqy
      by_contra! hl
      interval_cases q <;> first | exact False.elim ((by decide : ¬Nat.Prime _) hq) | omega
    have hb := cone_prime_bound hq hq7
    obtain ⟨w,hw⟩ := hqv
    have hw0 : 0<w := by by_contra! hz; simp [show w=0 by omega] at hw; omega
    have h := Nat.mul_le_mul hb (slopeWeight_cubic_bound hw0)
    have hvb : 3*5^slopeWeight v≤2*v^3 := by
      rw [hw,slopeWeight_mul hq.pos hw0,pow_add,mul_pow]
      nlinarith only [h]
    rw [hv,slopeWeight_mul (by decide) (by omega),pow_add,mul_pow]
    have h' := Nat.mul_le_mul_left (31^3*5^slopeWeight 31) hvb
    convert h' using 1 <;> ring

  have scale_seed {b p H : ℕ} (hb : 0<b) (hp : 5≤p)
      (hg : gpf b=p) (hw : slopeWeight b=H) (k : ℕ) :
      gpf (b*125^k)=p ∧ slopeWeight (b*125^k)=H+9*k := by
    induction k with
    | zero => simpa using And.intro hg hw
    | succ k ih =>
      rw [pow_succ,←mul_assoc]
      have hpos : 0<b*125^k := by positivity
      have hi := ih.1
      unfold gpf at hi ⊢
      rw [Nat.primeFactors_mul hpos.ne' (by decide),Finset.sup_union,
        slopeWeight_mul hpos (by decide),ih.2,
        show (125:ℕ).primeFactors.sup id=5 by decide +kernel,
        show slopeWeight 125=9 by decide +kernel]
      omega

  let WitnessAt (h : ℕ) : Prop := ∃ n : ℕ, 1<n ∧ n%2=1 ∧ slopeWeight n=h ∧
      slopeWeight (step n)<h ∧ ¬restrictedThree (adjacentAux n) ∧
        ¬restrictedThree (adjacentAux (step n))

  have seed_moduli {c x : ℕ} (h30 : 30∣c) (h4 : c%4=2)
      (h31 : 31∣c+1) (hx4 : x%4=1) (hx31 : x%31=1) :
      (c*x+1)%4=3 ∧ (c*x+1)%30=1 ∧ 31∣c*x+1 := by
    have hm4 : (c*x)%4=2 := by rw [Nat.mul_mod,h4,hx4]
    have hm30 := dvd_mul_of_dvd_left h30 x
    have hc31 : c%31=30 := by clear * - h31; omega
    have hm31 : (c*x)%31=30 := by rw [Nat.mul_mod,hc31,hx31]
    exact ⟨by clear * - hm4; omega,by clear * - hm30; omega,by clear * - hm31; omega⟩

  have restricted_seed {b c p H q : ℕ} (hb : 1<b) (hbo : b%2=1)
      (hgp : gpf b=p) (hp : 5≤p) (hw : slopeWeight b=H)
      (hc : adjacentAux b=c) (hc31 : 31<c) (hd31 : 31∣c+1)
      (hc30 : 30∣c) (hc4 : c%4=2) (hq : q.Prime) (hqc : q∣c)
      (hq4 : q%4=3) (hqn : q≠3)
      (hcub : (2*5^slopeWeight 31)*(c+1)^3 < (3*31^3)*5^H) (k : ℕ) :
      WitnessAt (H+9*k) := by
    let x := (125:ℕ)^k
    let n := b*x
    let m := c*x
    let y := m+1
    have hx : 0<x := by dsimp [x]; positivity
    obtain ⟨g,w⟩ := scale_seed (by omega : 0<b) hp hgp hw k
    have hv : adjacentAux n=m := by
      obtain ⟨s,hs,_,_,_,_⟩ := gpf_split hb
      rw [hgp] at hs
      have hc' : c=b+s := by
        rw [←hc]; change b+b/gpf b=b+s; rw [hgp,hs,Nat.mul_div_cancel _ (by omega)]
      unfold adjacentAux
      rw [show gpf n=p from g]
      change b*x+b*x/p=c*x
      rw [hc',hs, show s*p*x=s*x*p by ring,Nat.mul_div_cancel _ (by omega)]
      ring
    have ht : step n=y := congrArg (·+1) hv
    have hx4 : x%4=1 := by
      change 125^k%4=1
      rw [Nat.pow_mod]
      simp
    have hx31 : x%31=1 := by
      change 125^k%31=1
      rw [Nat.pow_mod]
      simp
    obtain ⟨hy4,hy30,hy31⟩ := seed_moduli hc30 hc4 hd31 hx4 hx31
    change y%4=3 at hy4
    change y%30=1 at hy30
    change 31∣y at hy31
    have hcy : c≤m := Nat.le_mul_of_pos_right c hx
    have hybig : 31<y := by exact Nat.lt_succ_of_lt (hc31.trans_le hcy)
    have hyb := output_bound hybig hy31 hy30
    have hle : y≤(c+1)*x := by
      change c*x+1≤(c+1)*x
      rw [Nat.add_mul,one_mul]
      exact Nat.add_le_add_left hx _
    have hstrict : (2*5^slopeWeight 31)*y^3 < (3*31^3)*5^(H+9*k) := by
      calc
        _ ≤ (2*5^slopeWeight 31)*((c+1)*x)^3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle _)
        _ = ((2*5^slopeWeight 31)*(c+1)^3)*x^3 := by ring
        _ < ((3*31^3)*5^H)*x^3 := Nat.mul_lt_mul_of_pos_right hcub (by positivity)
        _ = _ := by
          dsimp [x]
          rw [show (125:ℕ)=5^3 by decide,←pow_mul,←pow_mul,pow_add]
          rw [show 3*(k*3)=9*k by ring]
          ring
    have hn : 1<n := hb.trans_le (Nat.le_mul_of_pos_right b hx)
    have hox : x%2=1 := Nat.odd_iff.mp ((show Odd (125:ℕ) by decide).pow)
    have hno : n%2=1 := by dsimp [n]; rw [Nat.mul_mod,hbo,hox]
    refine ⟨n,hn,hno,w,?_,?_,?_⟩
    · rw [ht]
      by_contra! h
      have hpow := Nat.pow_le_pow_right (n:=5) (by decide) h
      have hle' := Nat.mul_le_mul_left (3*31^3) hpow
      exact (not_lt_of_ge hle') (hyb.trans_lt hstrict)
    · rw [hv]
      exact fun h => hqn (h.2 q hq (dvd_mul_of_dvd_left hqc _) hq4)
    · rw [ht]
      exact restrictedThree_avoids (by clear * - hybig; omega) hy4 (by clear * - hy30; omega)

  have restricted_height_witness (h : ℕ) (hh : 17≤h) :
      ∃ n : ℕ, 1<n ∧ n%2=1 ∧ slopeWeight n=h ∧ slopeWeight (step n)<h ∧
        ¬restrictedThree (adjacentAux n) ∧ ¬restrictedThree (adjacentAux (step n)) := by
    let k := (h-17)/9
    have ha : h=17+9*k ∨ h=18+9*k ∨ h=19+9*k ∨ h=20+9*k ∨ h=21+9*k ∨ h=22+9*k ∨ h=23+9*k ∨ h=24+9*k ∨ h=25+9*k := by dsimp [k]; omega
    rcases ha with he|he|he|he|he|he|he|he|he
    · rw [he]
      apply restricted_seed (b:=18285) (c:=18630) (p:=53) (q:=23) <;> decide +kernel
    · rw [he]
      apply restricted_seed (b:=31575) (c:=31650) (p:=421) (q:=211) <;> decide +kernel
    · rw [he]
      apply restricted_seed (b:=50125) (c:=50250) (p:=401) (q:=67) <;> decide +kernel
    · rw [he]
      apply restricted_seed (b:=96375) (c:=96750) (p:=257) (q:=43) <;> decide +kernel
    · rw [he]
      apply restricted_seed (b:=163455) (c:=163710) (p:=641) (q:=107) <;> decide +kernel
    · rw [he]
      apply restricted_seed (b:=219375) (c:=236250) (p:=13) (q:=7) <;> decide +kernel
    · rw [he]
      apply restricted_seed (b:=474525) (c:=487350) (p:=37) (q:=19) <;> decide +kernel
    · rw [he]
      apply restricted_seed (b:=694375) (c:=701250) (p:=101) (q:=11) <;> decide +kernel
    · rw [he]
      apply restricted_seed (b:=1407825) (c:=1408050) (p:=6257) (q:=7) <;> decide +kernel

  have restricted_meets_symm {x y : ℕ} (h : meets x y) : meets y x := by
    obtain ⟨i,j,e⟩ := h
    exact ⟨j,i,e.symm⟩

  have restricted_step_odd {n : ℕ} (hn : 1<n) (ho : n%2=1) : step n%2=1 := by
    by_cases h : 4<step n
    · by_contra h'
      exact no_even_predecessor h (by omega) (by omega) rfl
    have hle : n<step n := Nat.lt_succ_of_le (Nat.le_add_right _ _)
    have h3 : n=3 := by omega
    subst n
    decide +kernel

  let RestrictedBridge : Prop := ∀ n : ℕ, 4≤n →
    (¬ ∃ e : ℕ, adjacentAux n=2^e) → ¬restrictedThree (adjacentAux n) →
    meets (adjacentAux n) (adjacentAux n+1)

  have restrictedFactor (hb : RestrictedBridge) {z : ℕ} (hz : 1<z)
      (ho : z%2=1) (hc : ¬restrictedThree (adjacentAux z)) :
      meets z (2^slopeWeight z+1) :=
    factor_avoiding_two_mod_four restrictedThree (fun _ hm => hm.1) hb hz ho hc

  have restricted_global (hb : RestrictedBridge) :
      ∀ a b : ℕ, 1≤a → 1≤b →
        ∃ i j : ℕ, ∀ k : ℕ, (step^[i+k]) a=(step^[j+k]) b := by
    have rep (h : ℕ) (hh : 2≤h) : meets 5 (2^h+1) := by
      induction h using Nat.strong_induction_on with
      | h h ih =>
        by_cases sm : h≤16
        · exact small_representatives hh sm
        obtain ⟨n,hn,ho,wh,drop,safe,ysafe⟩ := restricted_height_witness h (by omega)
        have ny : n<step n := Nat.lt_succ_of_le (Nat.le_add_right _ _)
        have yo := restricted_step_odd hn ho
        have yn := hn.trans ny
        have a := restrictedFactor hb hn ho safe
        have b := restrictedFactor hb yn yo ysafe
        have ey : meets n (step n) := ⟨1,0,rfl⟩
        rw [←wh]
        exact meets_trans (ih _ drop (odd_weight_ge_two yn yo))
          (meets_trans (restricted_meets_symm b) (meets_trans (restricted_meets_symm ey) a))
    have join (n : ℕ) (hn : 1≤n) : meets n 5 := by
      let x := (step^[5]) n
      have hx : 5≤x := iter_lower n 5
      have hxy : x<step x := Nat.lt_succ_of_le (Nat.le_add_right _ _)
      have yo : step x%2=1 := by
        by_contra he
        exact no_even_predecessor (by omega : 4<step x) (by omega) (by omega : 0<x) rfl
      obtain ⟨z,hz,zo,safe,hmeet⟩ := restrictedThree_escape (by omega : 5≤step x) yo
      have first : meets n (step x) := ⟨6,0,by
        change (step^[5+1]) n=step ((step^[5]) n)
        rw [Function.iterate_succ_apply']⟩
      exact meets_trans first (meets_trans hmeet
        (meets_trans (restrictedFactor hb hz zo safe) (restricted_meets_symm (rep _ (odd_weight_ge_two hz zo)))))
    intro a b ha hb'
    obtain ⟨i,j,e⟩ := meets_trans (join a ha) (restricted_meets_symm (join b hb'))
    exact ⟨i,j,fun k => by rw [Nat.add_comm i k,Nat.add_comm j k,Function.iterate_add_apply,Function.iterate_add_apply,e]⟩

  have restricted_divisor_iff :
      (∀ a b : ℕ, 1≤a → 1≤b →
        ∃ i j : ℕ, ∀ k : ℕ, (step^[i+k]) a=(step^[j+k]) b) ↔
      (∀ m : ℕ, 4≤m → 2∣m → (¬ ∃ e : ℕ, m=2^e) → ¬restrictedThree m →
        (∃ d : ℕ, d∣m ∧ gpf m<d ∧ (d-1).Prime) → meets m (m+1)) := by
    constructor
    · intro all m hm _ _ _ _
      obtain ⟨i,j,h⟩ := all m (m+1) (by omega) (by omega)
      exact ⟨i,j,by simpa using h 0⟩
    · intro tests
      apply restricted_global
      intro n hn np safe
      have hle : n≤adjacentAux n := Nat.le_add_right _ _
      have hm := hn.trans hle
      have he : step n=adjacentAux n+1 := rfl
      have even : 2∣adjacentAux n := by
        by_contra h
        exact no_even_predecessor (by omega : 4<step n) (by omega) (by omega : 0<n) rfl
      exact tests _ hm even np safe ((adjacentAux_image_iff_divisor hm even).mp ⟨n,by omega,rfl⟩)
  apply restricted_divisor_iff.mpr
  intro m hm even nonpower outside eligible
  rcases (restrictedThree_complement even).mp outside with h4 | ⟨h4, hp⟩
  · exact hOne m hm (Nat.dvd_iff_mod_eq_zero.mpr h4) nonpower eligible
  · exact hTwo m hm h4 hp eligible

end OMA.R_oeis_a269304_R3
