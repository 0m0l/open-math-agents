import OMAReductions.R_oeis_a117339_R2_H2_R1_H1_R2

/-!
# Forty remaining odd multipliers

Track a common divisor through each update, and use the remaining
multiplicities as a schedule of guaranteed divisors. Coprime pairs
have a smooth return within ten times the starting maximum via a
strict potential on the admissible residue pairs modulo six. The
finite multiplier check leaves thirteen prime powers and twenty-seven
mixed multipliers.

Credit: @pRizz. The weighted-box argument is adapted from the earlier reduction.
-/

namespace SmoothReturn

open OMA.S_oeis_a117339

theorem largest_mem {n : ℕ} (hn : 1 < n) :
    n.primeFactorsList.getLastD 1 ∈ n.primeFactorsList := by
  have h : n.primeFactorsList ≠ [] := (Nat.primeFactorsList_ne_nil n).mpr (by omega)
  have he (l : List ℕ) (hl : l ≠ []) : l.getLastD 1 = l.getLast hl := by
    cases l <;> first | contradiction | rfl
  rw [he _ h]
  exact List.getLast_mem h

theorem largest_ge {n p : ℕ} (hp : p ∈ n.primeFactorsList) :
    p ≤ n.primeFactorsList.getLastD 1 := by
  have h : n.primeFactorsList ≠ [] := fun hn => by simp [hn] at hp
  have he (l : List ℕ) (hl : l ≠ []) : l.getLastD 1 = l.getLast hl := by
    cases l <;> first | contradiction | rfl
  rw [he _ h]
  exact (List.isChain_iff_pairwise.mp (Nat.isChain_primeFactorsList n)).rel_getLast hp

theorem positive_reduce {n : ℕ} (hn : 1 < n) : 0 < reduceSum n := by
  by_cases hp : n.Prime
  · simp [reduceSum, hp]
    omega
  · have hm := largest_mem hn
    have hprime := Nat.prime_of_mem_primeFactorsList hm
    have hd := Nat.dvd_of_mem_primeFactorsList hm
    rw [reduceSum,if_neg hp]
    exact Nat.div_pos (Nat.le_of_dvd (by omega) hd) hprime.pos 

theorem positive_term {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) : 0 < term a b n := by
  induction n using Nat.twoStepInduction with
  | zero => exact ha
  | one => exact hb
  | more n h₁ h₂ =>
    change 0 < reduceSum (term a b n+term a b (n+1))
    exact positive_reduce (by omega)

theorem shift (a b i n : ℕ) :
    term (term a b i) (term a b (i+1)) n = term a b (i+n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [term]
  | one => rfl
  | more n h₁ h₂ =>
    change reduceSum (_+_) = reduceSum (_+_)
    rw [h₁,h₂]
    simp [Nat.add_assoc]

theorem step_factor {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ d : ℕ, (d=1 ∨ d.Prime) ∧ d*reduceSum (a+b)=a+b := by
  by_cases hp : (a+b).Prime
  · exact ⟨1,Or.inl rfl,by simp [reduceSum,hp]⟩
  · have hm := largest_mem (show 1<a+b by omega)
    have hd := Nat.dvd_of_mem_primeFactorsList hm
    exact ⟨_,Or.inr (Nat.prime_of_mem_primeFactorsList hm),
      by rw [reduceSum,if_neg hp]; exact Nat.mul_div_cancel' hd⟩

theorem gcd_step {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    b.gcd (reduceSum (a+b)) ∣ a.gcd b ∧
    (a.gcd b=b.gcd (reduceSum (a+b)) ∨
      ∃ d : ℕ, d.Prime ∧ a.gcd b=d*b.gcd (reduceSum (a+b))) := by
  let z := reduceSum (a+b)
  let g := a.gcd b
  let h := b.gcd z
  obtain ⟨d,hd,he⟩ := step_factor ha hb
  change d*z=a+b at he
  have hy : h ∣ b := Nat.gcd_dvd_left _ _
  have hz : h ∣ z := Nat.gcd_dvd_right _ _
  have hsum : h∣a+b := he ▸ dvd_mul_of_dvd_right hz _
  have hx : h ∣ a := by simpa only [Nat.add_sub_cancel] using Nat.dvd_sub hsum hy
  have hprev : h∣g := Nat.dvd_gcd hx hy
  have hg1 : g ∣ d*b := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  have hg2 : g ∣ d*z := he.symm ▸ dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hmul : g ∣ d*h := by
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd hg1 hg2
  obtain ⟨u,hu⟩ := hprev
  have hpos : 0<h := Nat.gcd_pos_of_pos_left _ hb
  have hud : u∣d := by
    have hl : h*u∣h*d := by rw [←hu,mul_comm h d]; exact hmul
    exact Nat.dvd_of_mul_dvd_mul_left hpos hl
  refine ⟨Nat.dvd_gcd hx hy,?_⟩
  rcases hd with rfl|hd
  · left
    simpa [Nat.dvd_one.mp hud] using hu
  · rcases (Nat.dvd_prime hd).mp hud with h₁|h₁
    · left
      simpa [h₁] using hu
    · right
      exact ⟨d,hd,by change g=d*h; rw [hu,h₁,mul_comm]⟩

theorem coprime_step {a b : ℕ} (ha : 0<a) (hb : 0<b) (h : a.Coprime b) :
    b.Coprime (reduceSum (a+b)) := by
  have hd := (gcd_step ha hb).1
  rw [h.gcd_eq_one] at hd
  exact Nat.dvd_one.mp hd



theorem budget_step (p : ℕ) {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    (fun (p k : ℕ) => (k.primeFactorsList.filter (fun q => p≤q)).length) p (a.gcd b) ≤ (fun (p k : ℕ) => (k.primeFactorsList.filter (fun q => p≤q)).length) p (b.gcd (reduceSum (a+b)))+1 := by
  rcases (gcd_step ha hb).2 with h | ⟨d,hd,he⟩
  · rw [h]
    omega
  · have hpos := Nat.gcd_pos_of_pos_left (reduceSum (a+b)) hb
    have perm := Nat.perm_primeFactorsList_mul hd.ne_zero hpos.ne'
    have hen := (perm.filter (fun q => p≤q)).length_eq
    rw [Nat.primeFactorsList_prime hd] at hen
    rw [he]
    change ((d*(b.gcd (reduceSum (a+b)))).primeFactorsList.filter (fun q => p≤q)).length ≤
      ((b.gcd (reduceSum (a+b))).primeFactorsList.filter (fun q => p≤q)).length+1
    rw [hen,List.filter_append,List.length_append]
    have hle : ([d].filter (fun q => p≤q)).length ≤ 1 := List.length_filter_le _ _
    omega

theorem large_factor_step {p a b : ℕ} (hp : 3≤p) (ha : 0<a) (hb : 0<b)
    (hav : 0 < (fun (p k : ℕ) => (k.primeFactorsList.filter (fun q => p≤q)).length) p (a.gcd b)) :
    p*reduceSum (a+b) ≤ a+b := by
  have hn : a.gcd b ≠ 0 := (Nat.gcd_pos_of_pos_left _ ha).ne'
  have hu : (a.gcd b).primeFactorsList.filter (fun q => p≤q) ≠ [] := by
    intro he
    change 0 < ((a.gcd b).primeFactorsList.filter (fun q => p≤q)).length at hav
    rw [he] at hav
    contradiction
  let r := ((a.gcd b).primeFactorsList.filter (fun q => p≤q)).getLast hu
  have hr := List.mem_filter.mp (List.getLast_mem hu)
  have hrp : p≤r := by simpa only [decide_eq_true_eq] using hr.2
  have hrdiv := (Nat.dvd_of_mem_primeFactorsList hr.1).trans
    (Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))
  have hra := (Nat.dvd_of_mem_primeFactorsList hr.1).trans (Nat.gcd_dvd_left a b)
  have hproper : r<a+b := (Nat.le_of_dvd ha hra).trans_lt (by omega)
  have hcomp : ¬(a+b).Prime := Nat.not_prime_of_dvd_of_lt hrdiv (by omega) hproper
  rw [reduceSum,if_neg hcomp]
  have hrn := (Nat.mem_primeFactorsList (by omega : a+b≠0)).mpr
    ⟨Nat.prime_of_mem_primeFactorsList hr.1,hrdiv⟩
  exact (Nat.mul_le_mul_right _ (hrp.trans (largest_ge hrn))).trans (Nat.mul_div_le _ _)

end SmoothReturn

namespace SmoothReturn

open OMA.S_oeis_a117339

private theorem weighted_box {v w : ℕ×ℕ} {a b c d : ℕ} (ha : 0<a) (hb : 0<b)
    (hv : 0<v.1) (_hw : 0<v.2) (hfit : w.1<v.2 ∧ w.2*(v.1+v.2)<d*v.1*v.2) (hc : d*c ≤ a+b) :
    max (w.1*b) (w.2*c) < max (v.1*a) (v.2*b) := by
  let m := max (v.1*a) (v.2*b)
  have h₁ : v.1*a≤ m := le_max_left _ _
  have h₂ : v.2*b≤ m := le_max_right _ _
  have mp : 0< m := lt_of_lt_of_le (Nat.mul_pos hv ha) h₁
  apply max_lt
  · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hfit.1 hb) h₂
  · have big : d*(v.1*v.2)*(w.2*c) < d*(v.1*v.2)*m := calc
      _ = w.2*(v.1*v.2)*(d*c) := by ring
      _ ≤ w.2*(v.1*v.2)*(a+b) := Nat.mul_le_mul_left _ hc
      _ = w.2*(v.2*(v.1*a)+v.1*(v.2*b)) := by ring
      _ ≤ w.2*(v.2*m+v.1*m) := Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₂))
      _ = (w.2*(v.1+v.2))*m := by ring
      _ < (d*v.1*v.2)*m := Nat.mul_lt_mul_of_pos_right hfit.2 mp
      _ = _ := by ring
    exact Nat.lt_of_mul_lt_mul_left big

private theorem primeRes (p : ℕ) (hp : p.Prime) (h : 7<p) : p%6=1 ∨ p%6=5 := by
  have nd2 : ¬2∣p := fun hd => by rcases (Nat.dvd_prime hp).mp hd with h'|h' <;> omega
  have nd3 : ¬3∣p := fun hd => by rcases (Nat.dvd_prime hp).mp hd with h'|h' <;> omega
  omega

set_option maxHeartbeats 2000000 in
/-- Every positive coprime pair has a coprime smooth return with total at
most ten times the starting maximum. -/
theorem coprime_entry (a b : ℕ) (ha : 0<a) (hb : 0<b) (hc : a.Coprime b) :
    ∃ i : ℕ, let x := term a b i; let y := term a b (i+1);
      x.Coprime y ∧ (∀ p ∈ (x+y).primeFactorsList, p≤7) ∧ x+y≤10*max a b := by
  let res (a : ℕ) : Fin 6 := ⟨a%6,Nat.mod_lt _ (by decide)⟩

  let admissible (i j : Fin 6) : Prop :=
    ¬(i.val%2=0 ∧ j.val%2=0) ∧ ¬(i.val%3=0 ∧ j.val%3=0)

  have admissible_of_coprime {a b : ℕ} (h : a.Coprime b) :
      admissible (res a) (res b) := by
    change ¬((a%6)%2=0 ∧ (b%6)%2=0) ∧ ¬((a%6)%3=0 ∧ (b%6)%3=0)
    constructor
    · rintro ⟨ha,hb⟩
      have hd : 2 ∣ a.gcd b := Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
        (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
      rw [h.gcd_eq_one] at hd
      exact (by decide : ¬2 ∣ (1:ℕ)) hd
    · rintro ⟨ha,hb⟩
      have hd : 3 ∣ a.gcd b := Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
        (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
      rw [h.gcd_eq_one] at hd
      exact (by decide : ¬3 ∣ (1:ℕ)) hd

  let weight (i j : Fin 6) : ℕ×ℕ :=
    ([(1,1),(99900,24962),(1,1),(1,1),(1,1),(99900,24962),
      (33277,100000),(24956,19968),(19964,100000),(16636,100000),(19964,100000),(24956,33288),
      (1,1),(99900,16638),(1,1),(99900,100000),(1,1),(99900,49950),
      (1,1),(99900,49950),(99900,100000),(1,1),(99900,100000),(99900,49950),
      (1,1),(99900,49950),(1,1),(99900,100000),(1,1),(99900,16638),
      (33277,100000),(24956,33288),(19964,100000),(16636,100000),(19964,100000),(24956,19968)] : List (ℕ×ℕ))[6*i.val+j.val]!

  have weights_pos : ∀ i j : Fin 6,
      0 < (weight i j).1 ∧ 0 < (weight i j).2 := by decide

  have weights_bound : ∀ i j : Fin 6, admissible i j →
      let v := weight i j
      v.1≤100000 ∧ v.2≤100000 ∧ 100000*(v.1+v.2)≤10*(v.1*v.2) := by decide

  let fit (i j k : Fin 6) (d : ℕ) : Prop :=
    let v := weight i j
    let w := weight j k
    w.1 < v.2 ∧ w.2*(v.1+v.2) < d*v.1*v.2

  have table : ∀ i j k : Fin 6, admissible i j →
      ((i.val+j.val)%6=k.val → (k.val=1 ∨ k.val=5) → fit i j k 1) ∧
      ((i.val+j.val)%6=k.val → fit i j k 13) ∧
      ((i.val+j.val)%6=(5*k.val)%6 → fit i j k 11) := by decide

  let score (a b : ℕ) : ℕ :=
    let v := weight (res a) (res b)
    max (v.1*a) (v.2*b)

  have decrease {a b : ℕ} (ha : 0<a) (hb : 0<b) (hcop : a.Coprime b)
      (hrough : ∃ p ∈ (a+b).primeFactorsList, 7 < p) :
      score b (reduceSum (a+b)) < score a b := by
    let n := a+b
    let i := res a
    let j := res b
    have valid := admissible_of_coprime hcop
    have sumres : (i.val+j.val)%6=n%6 := (Nat.add_mod a b 6).symm
    have hv := weights_pos i j
    obtain ⟨p,hp,hp7⟩ := hrough
    have hN : 7<n := hp7.trans_le (Nat.le_of_dvd (by dsimp [n]; omega) (Nat.dvd_of_mem_primeFactorsList hp))
    by_cases hprime : n.Prime
    · have eq : reduceSum (a+b)=n := if_pos hprime
      rw [eq]
      exact weighted_box ha hb hv.1 hv.2 ((table i j (res n) valid).1 sumres (primeRes n hprime hN))
        (by simp [n])
    · let q := n.primeFactorsList.getLastD 1
      let c := n/q
      have hm : q ∈ n.primeFactorsList := largest_mem (by omega)
      have hq := Nat.prime_of_mem_primeFactorsList hm
      have hd := Nat.dvd_of_mem_primeFactorsList hm
      have hpq : 7<q := hp7.trans_le (largest_ge hp)
      have hprod : c*q=n := Nat.div_mul_cancel hd
      have eq : reduceSum (a+b)=c := if_neg hprime
      rw [eq]
      rcases primeRes q hq hpq with hq1 | hq5
      · have hq13 : 13≤q := by omega
        have he : (i.val+j.val)%6=(res c).val := by
          rw [sumres,← hprod,Nat.mul_mod,hq1]
          simp [res]
        exact weighted_box ha hb hv.1 hv.2 ((table i j (res c) valid).2.1 he) (by
          calc
            13*c = c*13 := Nat.mul_comm _ _
            _ ≤ c*q := Nat.mul_le_mul_left c hq13
            _ = a+b := hprod)
      · have hq11 : 11≤q := by omega
        have he : (i.val+j.val)%6=(5*(res c).val)%6 := by
          rw [sumres,← hprod,Nat.mul_mod,hq5]
          simp [res,Nat.mul_comm]
        exact weighted_box ha hb hv.1 hv.2 ((table i j (res c) valid).2.2 he) (by
          calc
            11*c = c*11 := Nat.mul_comm _ _
            _ ≤ c*q := Nat.mul_le_mul_left c hq11
            _ = a+b := hprod)

  have reach (m : ℕ) {a b : ℕ} (hm : score a b=m)
      (ha : 0<a) (hb : 0<b) (hc : a.Coprime b) :
      ∃ i : ℕ, ∃ x y : ℕ, x=term a b i ∧ y=term a b (i+1) ∧ x.Coprime y ∧
        (∀ p ∈ (x+y).primeFactorsList, p≤7) ∧ (score x y ≤ m) := by
    induction m using Nat.strong_induction_on generalizing a b with
    | h m ih =>
      by_cases ok : ∀ p ∈ (a+b).primeFactorsList, p≤7
      · exact ⟨0,a,b,rfl,rfl,hc,ok,hm.le⟩
      have hbad : ∃ p ∈ (a+b).primeFactorsList, 7<p := by
        push Not at ok
        exact ok
      let c := reduceSum (a+b)
      have hpos : 0<c := positive_reduce (by omega)
      have hd : score b c < m := (decrease ha hb hc hbad).trans_eq hm
      obtain ⟨i,x,y,hx,hy,hxy,hs,hw⟩ := ih _ hd rfl hb hpos (coprime_step ha hb hc)
      have lift (j : ℕ) : term b c j=term a b (1+j) := shift a b 1 j
      exact ⟨1+i,x,y,hx.trans (lift i),
        by simpa only [Nat.add_assoc] using hy.trans (lift (i+1)),
        hxy,hs,hw.trans hd.le⟩
  obtain ⟨i,x,y,hx,hy,hxy,hs,hw⟩ := reach (score a b) rfl ha hb hc
  refine ⟨i,?_⟩
  rw [← hx,← hy]
  refine ⟨hxy,hs,?_⟩
  let v := weight (res x) (res y)
  have hw' := weights_bound (res a) (res b) (admissible_of_coprime hc)
  have hv := weights_bound (res x) (res y) (admissible_of_coprime hxy)
  have hscore : score a b ≤ 100000*max a b :=
    max_le (Nat.mul_le_mul hw'.1 (le_max_left _ _)) (Nat.mul_le_mul hw'.2.1 (le_max_right _ _))
  have hx' : v.1*x ≤ score a b := (le_max_left _ _).trans hw
  have hy' : v.2*y ≤ score a b := (le_max_right _ _).trans hw
  have hsum : v.1*v.2*(x+y) ≤ v.1*v.2*(10*max a b) := calc
    _ = v.2*(v.1*x)+v.1*(v.2*y) := by ring
    _ ≤ v.2*score a b+v.1*score a b :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hx') (Nat.mul_le_mul_left _ hy')
    _ = (v.1+v.2)*score a b := by ring
    _ ≤ (v.1+v.2)*(100000*max a b) := Nat.mul_le_mul_left _ hscore
    _ = (100000*(v.1+v.2))*max a b := by ring
    _ ≤ _ := by
      convert Nat.mul_le_mul_right (max a b) hv.2.2 using 1; ring
  have hp := weights_pos (res x) (res y)
  exact Nat.le_of_mul_le_mul_left hsum (Nat.mul_pos hp.1 hp.2)

end SmoothReturn

namespace SmoothReturn

open OMA.S_oeis_a117339

private theorem odd_step {a b : ℕ} (ha : 0<a) (hb : 0<b) (ho : Odd (a.gcd b)) :
    Odd (b.gcd (reduceSum (a+b))) := by
  apply Nat.not_even_iff_odd.mp
  intro he
  have hd := (even_iff_two_dvd.mp he).trans (gcd_step ha hb).1
  exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd)

private theorem odd_at {a b : ℕ} (ha : 0<a) (hb : 0<b) (ho : Odd (a.gcd b)) (n : ℕ) :
    Odd ((term a b n).gcd (term a b (n+1))) := by
  induction n with
  | zero => exact ho
  | succ n ih => exact odd_step (positive_term ha hb n) (positive_term ha hb (n+1)) ih

private theorem has_odd_factor {g : ℕ} (ho : Odd g) (h : 1<g) : 0<(fun (p k : ℕ) => (k.primeFactorsList.filter (fun q => p≤q)).length) 3 g := by
  have hm := largest_mem h
  have hp := Nat.prime_of_mem_primeFactorsList hm
  have hne : g.primeFactorsList.getLastD 1 ≠ 2 := by
    intro he
    have hd := Nat.dvd_of_mem_primeFactorsList hm
    rw [he] at hd
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd)
  have h3 : 3≤g.primeFactorsList.getLastD 1 := by have := hp.two_le; omega
  have hf : g.primeFactorsList.getLastD 1 ∈ g.primeFactorsList.filter (fun p => 3≤p) :=
    List.mem_filter.mpr ⟨hm,decide_eq_true h3⟩
  exact List.length_pos_of_mem hf

private theorem smaller_third {a b : ℕ} (ha : 0<a) (hb : 0<b) (hodd : Odd (a.gcd b))
    (hcop : ¬a.Coprime b) : reduceSum (a+b) < max a b := by
  have hg : 1<a.gcd b := by
    have h := Nat.gcd_pos_of_pos_left b ha
    change a.gcd b≠1 at hcop
    omega
  have h := large_factor_step (by decide : 3≤(3:ℕ)) ha hb (has_odd_factor hodd hg)
  have h₁ : a ≤ max a b := le_max_left _ _
  have h₂ : b ≤ max a b := le_max_right _ _
  omega

/-- An odd common divisor is eventually exhausted, without increasing the
maximum before the first coprime pair. -/
theorem reaches_coprime (M : ℕ) {a b : ℕ} (hm : max a b=M)
    (ha : 0<a) (hb : 0<b) (ho : Odd (a.gcd b)) :
    ∃ i, (term a b i).Coprime (term a b (i+1)) ∧ max (term a b i) (term a b (i+1))≤M := by
  induction M using Nat.strong_induction_on generalizing a b with
  | h M ih =>
    by_cases hc : a.Coprime b
    · exact ⟨0,hc,hm.le⟩
    let c := reduceSum (a+b)
    have hcl : c<M := (smaller_third ha hb ho hc).trans_eq hm
    have hcp : 0<c := positive_reduce (by omega)
    have hoc := odd_step ha hb ho
    have hbM : b≤M := (le_max_right _ _).trans_eq hm
    have hbc : max b c≤M := max_le hbM hcl.le
    by_cases hcc : b.Coprime c
    · exact ⟨1,hcc,hbc⟩
    let d := reduceSum (b+c)
    have hdl : d<M := (smaller_third hb hcp hoc hcc).trans_le hbc
    have hdp : 0<d := positive_reduce (by omega)
    have hot := odd_step hb hcp hoc
    obtain ⟨i,hi,hmax⟩ := ih _ (max_lt hcl hdl) rfl hcp hdp hot
    have lift (j : ℕ) : term c d j=term a b (2+j) := shift a b 2 j
    refine ⟨2+i,?_,?_⟩
    · simpa only [lift,Nat.add_assoc] using hi
    · have hlt := hmax.trans (max_lt hcl hdl).le
      simpa only [lift,Nat.add_assoc] using hlt





set_option maxHeartbeats 700000 in
theorem scheduled_linear (ps : List ℕ) {a b : ℕ} (ha : 0<a) (hb : 0<b)
    (hps : (fun (ps : List ℕ) (g : ℕ) => ∀ i : ℕ, ∀ hi : i<ps.length, 3≤ps[i] ∧ i<(fun (p k : ℕ) => (k.primeFactorsList.filter (fun q => p≤q)).length) ps[i] g) ps (a.gcd b)) (c d : ℕ) :
    ps.prod*(c*term a b ps.length+d*term a b (ps.length+1)) ≤
      ((fun (ps : List ℕ) (c d : ℕ) => ps.foldr (fun p w => (w.2,p*w.1+w.2)) (c,d)) ps c d).1*a+((fun (ps : List ℕ) (c d : ℕ) => ps.foldr (fun p w => (w.2,p*w.1+w.2)) (c,d)) ps c d).2*b := by
  induction ps generalizing a b with
  | nil => simp [term]
  | cons p ps ih =>
    obtain ⟨hp,hp0⟩ := hps 0 (by simp)
    let z := reduceSum (a+b)
    have hz : 0<z := positive_reduce (by omega)
    have hstep : p*z≤a+b := large_factor_step hp ha hb hp0
    have htail : (fun (ps : List ℕ) (g : ℕ) => ∀ i : ℕ, ∀ hi : i<ps.length, 3≤ps[i] ∧ i<(fun (p k : ℕ) => (k.primeFactorsList.filter (fun q => p≤q)).length) ps[i] g) ps (b.gcd z) := by
      intro i hi
      have h := hps (i+1) (by simp; omega)
      simp only [List.getElem_cons_succ] at h
      have hb0 := budget_step ps[i] ha hb
      change (fun (p k : ℕ) => (k.primeFactorsList.filter (fun q => p≤q)).length) ps[i] (a.gcd b) ≤ (fun (p k : ℕ) => (k.primeFactorsList.filter (fun q => p≤q)).length) ps[i] (b.gcd z)+1 at hb0
      dsimp only at h hb0 ⊢
      exact ⟨h.1,by omega⟩
    have hrec := ih hb hz htail
    let F := c*term b z ps.length+d*term b z (ps.length+1)
    let w := (fun (ps : List ℕ) (c d : ℕ) => ps.foldr (fun p w => (w.2,p*w.1+w.2)) (c,d)) ps c d
    have hrec' : ps.prod*F≤w.1*b+w.2*z := hrec
    have L (i : ℕ) : term b z i=term a b (1+i) := shift a b 1 i
    have h₁ : term a b (p::ps).length=term b z ps.length := by
      rw [L,List.length_cons,Nat.add_comm]
    have h₂ : term a b ((p::ps).length+1)=term b z (ps.length+1) := by
      rw [L,List.length_cons,Nat.add_comm 1]
    rw [h₁,h₂]
    change (p*ps.prod)*F ≤ w.2*a+(p*w.1+w.2)*b
    calc
      _ = p*(ps.prod*F) := by ring
      _ ≤ p*(w.1*b+w.2*z) := Nat.mul_le_mul_left _ hrec'
      _ = p*w.1*b+w.2*(p*z) := by ring
      _ ≤ p*w.1*b+w.2*(a+b) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hstep) _
      _ = _ := by ring



private theorem result_after_schedule {a b : ℕ} (ha : 0<a) (hb : 0<b) (ho : Odd (a.gcd b))
    (ps : List ℕ) (hps : (fun (ps : List ℕ) (g : ℕ) => ∀ i : ℕ, ∀ hi : i<ps.length, 3≤ps[i] ∧ i<(fun (p k : ℕ) => (k.primeFactorsList.filter (fun q => p≤q)).length) ps[i] g) ps (a.gcd b)) (hsmall : (fun ps : List ℕ => 10*((fun (ps : List ℕ) (c d : ℕ) => ps.foldr (fun p w => (w.2,p*w.1+w.2)) (c,d)) ps 1 0).1≤ps.prod ∧ 10*((fun (ps : List ℕ) (c d : ℕ) => ps.foldr (fun p w => (w.2,p*w.1+w.2)) (c,d)) ps 1 0).2≤ps.prod ∧ 10*((fun (ps : List ℕ) (c d : ℕ) => ps.foldr (fun p w => (w.2,p*w.1+w.2)) (c,d)) ps 0 1).1≤ps.prod ∧ 10*((fun (ps : List ℕ) (c d : ℕ) => ps.foldr (fun p w => (w.2,p*w.1+w.2)) (c,d)) ps 0 1).2≤ps.prod) ps) :
    ∃ i : ℕ, let x:=term a b i; let y:=term a b (i+1);
      x.Coprime y ∧ (∀ p ∈ (x+y).primeFactorsList, p≤7) ∧ x+y≤a+b := by
  let x := term a b ps.length
  let y := term a b (ps.length+1)
  have hx' := scheduled_linear ps ha hb hps 1 0
  have hy' := scheduled_linear ps ha hb hps 0 1
  have hd0 : 0<ps.prod := by
    apply List.prod_pos
    intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hp
    exact (by have := (hps i hi).1; omega)
  have hxx : 10*x≤a+b := by
    have hrec : ps.prod*x≤((fun (ps : List ℕ) (c d : ℕ) => ps.foldr (fun p w => (w.2,p*w.1+w.2)) (c,d)) ps 1 0).1*a+((fun (ps : List ℕ) (c d : ℕ) => ps.foldr (fun p w => (w.2,p*w.1+w.2)) (c,d)) ps 1 0).2*b := by
      simpa only [one_mul,zero_mul,add_zero] using hx'
    have hmul : ps.prod*(10*x)≤ps.prod*(a+b) := calc
      _ = 10*(ps.prod*x) := by ring
      _ ≤ 10*(((fun (ps : List ℕ) (c d : ℕ) => ps.foldr (fun p w => (w.2,p*w.1+w.2)) (c,d)) ps 1 0).1*a+((fun (ps : List ℕ) (c d : ℕ) => ps.foldr (fun p w => (w.2,p*w.1+w.2)) (c,d)) ps 1 0).2*b) := Nat.mul_le_mul_left _ hrec
      _ = (10*((fun (ps : List ℕ) (c d : ℕ) => ps.foldr (fun p w => (w.2,p*w.1+w.2)) (c,d)) ps 1 0).1)*a+(10*((fun (ps : List ℕ) (c d : ℕ) => ps.foldr (fun p w => (w.2,p*w.1+w.2)) (c,d)) ps 1 0).2)*b := by ring
      _ ≤ ps.prod*a+ps.prod*b := Nat.add_le_add (Nat.mul_le_mul_right _ hsmall.1)
        (Nat.mul_le_mul_right _ hsmall.2.1)
      _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left hmul hd0
  have hyy : 10*y≤a+b := by
    have hrec : ps.prod*y≤((fun (ps : List ℕ) (c d : ℕ) => ps.foldr (fun p w => (w.2,p*w.1+w.2)) (c,d)) ps 0 1).1*a+((fun (ps : List ℕ) (c d : ℕ) => ps.foldr (fun p w => (w.2,p*w.1+w.2)) (c,d)) ps 0 1).2*b := by
      simpa only [one_mul,zero_mul,zero_add] using hy'
    have hmul : ps.prod*(10*y)≤ps.prod*(a+b) := calc
      _ = 10*(ps.prod*y) := by ring
      _ ≤ 10*(((fun (ps : List ℕ) (c d : ℕ) => ps.foldr (fun p w => (w.2,p*w.1+w.2)) (c,d)) ps 0 1).1*a+((fun (ps : List ℕ) (c d : ℕ) => ps.foldr (fun p w => (w.2,p*w.1+w.2)) (c,d)) ps 0 1).2*b) := Nat.mul_le_mul_left _ hrec
      _ = (10*((fun (ps : List ℕ) (c d : ℕ) => ps.foldr (fun p w => (w.2,p*w.1+w.2)) (c,d)) ps 0 1).1)*a+(10*((fun (ps : List ℕ) (c d : ℕ) => ps.foldr (fun p w => (w.2,p*w.1+w.2)) (c,d)) ps 0 1).2)*b := by ring
      _ ≤ ps.prod*a+ps.prod*b := Nat.add_le_add (Nat.mul_le_mul_right _ hsmall.2.2.1)
        (Nat.mul_le_mul_right _ hsmall.2.2.2)
      _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left hmul hd0
  have hm : 10*max x y≤a+b := by
    rw [← Nat.mul_max_mul_left]
    exact max_le hxx hyy
  have hx : 0<x := positive_term ha hb _
  have hy : 0<y := positive_term ha hb _
  obtain ⟨i,hi,hiM⟩ := reaches_coprime (max x y) rfl hx hy (odd_at ha hb ho ps.length)
  obtain ⟨j,hcop,hsm,hbound⟩ := coprime_entry _ _ (positive_term hx hy _)
    (positive_term hx hy _) hi
  have bound := hbound.trans ((Nat.mul_le_mul_left 10 hiM).trans hm)
  have lift (t : ℕ) : term (term x y i) (term x y (i+1)) t=term a b (ps.length+i+t) := by
    rw [shift,show term x y (i+t)=term a b (ps.length+(i+t)) from shift _ _ _ _]
    rw [Nat.add_assoc]
  exact ⟨ps.length+i+j,by simpa only [lift,Nat.add_assoc] using hcop,
    by simpa only [lift,Nat.add_assoc] using hsm,by simpa only [lift,Nat.add_assoc] using bound⟩

theorem scheduled_transfer (u v k : ℕ) (hu : 0<u) (hv : 0<v) (hk : 0<k)
    (ho : Odd k) (hc : u.Coprime v) (ps : List ℕ) (hps : (fun (ps : List ℕ) (g : ℕ) => ∀ i : ℕ, ∀ hi : i<ps.length, 3≤ps[i] ∧ i<(fun (p k : ℕ) => (k.primeFactorsList.filter (fun q => p≤q)).length) ps[i] g) ps k)
    (hsmall : (fun ps : List ℕ => 10*((fun (ps : List ℕ) (c d : ℕ) => ps.foldr (fun p w => (w.2,p*w.1+w.2)) (c,d)) ps 1 0).1≤ps.prod ∧ 10*((fun (ps : List ℕ) (c d : ℕ) => ps.foldr (fun p w => (w.2,p*w.1+w.2)) (c,d)) ps 1 0).2≤ps.prod ∧ 10*((fun (ps : List ℕ) (c d : ℕ) => ps.foldr (fun p w => (w.2,p*w.1+w.2)) (c,d)) ps 0 1).1≤ps.prod ∧ 10*((fun (ps : List ℕ) (c d : ℕ) => ps.foldr (fun p w => (w.2,p*w.1+w.2)) (c,d)) ps 0 1).2≤ps.prod) ps) :
    ∃ i : ℕ, let x:=term (k*u) (k*v) i; let y:=term (k*u) (k*v) (i+1);
      x.Coprime y ∧ (∀ p ∈ (x+y).primeFactorsList, p≤7) ∧ x+y≤k*(u+v) := by
  have hg : (k*u).gcd (k*v)=k := by rw [Nat.gcd_mul_left,hc.gcd_eq_one,mul_one]
  have hs : (fun (ps : List ℕ) (g : ℕ) => ∀ i : ℕ, ∀ hi : i<ps.length, 3≤ps[i] ∧ i<(fun (p k : ℕ) => (k.primeFactorsList.filter (fun q => p≤q)).length) ps[i] g) ps ((k*u).gcd (k*v)) := hg.symm ▸ hps
  simpa only [Nat.mul_add] using result_after_schedule (Nat.mul_pos hk hu)
    (Nat.mul_pos hk hv) (hg.symm ▸ ho) ps hs hsmall

end SmoothReturn

namespace SmoothReturn

open OMA.S_oeis_a117339





private theorem factor_list (a b c : ℕ) :
    (3^a*5^b*7^c : ℕ).primeFactorsList.Perm
      ((List.replicate a 3 ++ List.replicate b 5) ++ List.replicate c 7) := by
  have h := Nat.perm_primeFactorsList_mul
    (a := 3^a*5^b) (b := 7^c) (by positivity) (by positivity)
  have h' := Nat.perm_primeFactorsList_mul
    (a := 3^a) (b := 5^b) (by positivity) (by positivity)
  have h'' := h.trans (h'.append_right (7^c : ℕ).primeFactorsList)
  simpa only [Nat.Prime.primeFactorsList_pow (by decide : Nat.Prime 3),
    Nat.Prime.primeFactorsList_pow (by decide : Nat.Prime 5),
    Nat.Prime.primeFactorsList_pow (by decide : Nat.Prime 7),List.append_assoc] using h''

private theorem schedule_feasible (a b c : ℕ) :
    (fun (ps : List ℕ) (g : ℕ) => ∀ i : ℕ, ∀ hi : i<ps.length, 3≤ps[i] ∧ i<(fun (p k : ℕ) => (k.primeFactorsList.filter (fun q => p≤q)).length) ps[i] g) ((fun (a b c : ℕ) => List.replicate c 7 ++ List.replicate b 5 ++ List.replicate a 3) a b c) (3^a*5^b*7^c) := by
  have h := factor_list a b c
  have h3 : (fun (p k : ℕ) => (k.primeFactorsList.filter (fun q => p≤q)).length) 3 (3^a*5^b*7^c) = a+b+c := by
    have hp := (h.filter fun q => 3≤q).length_eq
    simpa [Nat.add_assoc] using hp
  have h5 : (fun (p k : ℕ) => (k.primeFactorsList.filter (fun q => p≤q)).length) 5 (3^a*5^b*7^c) = b+c := by
    have hp := (h.filter fun q => 5≤q).length_eq
    simpa using hp
  have h7 : (fun (p k : ℕ) => (k.primeFactorsList.filter (fun q => p≤q)).length) 7 (3^a*5^b*7^c) = c := by
    have hp := (h.filter fun q => 7≤q).length_eq
    simpa using hp
  intro i hi
  have len : ((fun (a b c : ℕ) => List.replicate c 7 ++ List.replicate b 5 ++ List.replicate a 3) a b c).length=c+b+a := by simp [Nat.add_assoc]
  by_cases hiC : i<c
  · have hv : ((fun (a b c : ℕ) => List.replicate c 7 ++ List.replicate b 5 ++ List.replicate a 3) a b c)[i]=7 := by
      simp [hiC]
    rw [hv,h7]
    exact ⟨by decide,hiC⟩
  · by_cases hiB : i<c+b
    · have hiB' : i-c<b := by omega
      have hv : ((fun (a b c : ℕ) => List.replicate c 7 ++ List.replicate b 5 ++ List.replicate a 3) a b c)[i]=5 := by
        simp [List.getElem_append,hiC,hiB']
      rw [hv,h5]
      exact ⟨by decide,by omega⟩
    · have hb' : ¬i-c<b := by omega
      have hv : ((fun (a b c : ℕ) => List.replicate c 7 ++ List.replicate b 5 ++ List.replicate a 3) a b c)[i]=3 := by
        simp [List.getElem_append,hiC,hb']
      rw [hv,h3]
      exact ⟨by decide,by omega⟩

private theorem list_counts (l : List ℕ) (h : ∀ p ∈ l, p=3 ∨ p=5 ∨ p=7) :
    l.prod=3^(l.count 3)*5^(l.count 5)*7^(l.count 7) ∧
    l.count 3+l.count 5+l.count 7=l.length := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have ht := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    have hp := h p (List.mem_cons_self)
    have hlen := ht.2
    rcases hp with rfl|rfl|rfl
    · constructor
      · simp [ht.1,pow_succ]; ring
      · simp; omega
    · constructor
      · simp [ht.1,pow_succ]; ring
      · simp; omega
    · constructor
      · simp [ht.1,pow_succ]; ring
      · simp; omega


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem table : ∀ a b c : Fin 18,
    (a:ℕ)+(b:ℕ)+(c:ℕ)<18 → 1<(3^(a:ℕ)*5^(b:ℕ)*7^(c:ℕ):ℕ) →
    (3^(a:ℕ)*5^(b:ℕ)*7^(c:ℕ):ℕ) ∈ ([3,5,7,9,25,27,49,81,125,243,343,729,2187] : List ℕ) ∨
      (3^(a:ℕ)*5^(b:ℕ)*7^(c:ℕ):ℕ) ∈ ([15,21,35,45,63,75,105,135,147,175,189,225,245,315,375,405,441,525,567,675,945,1125,1215,1575,1701,3645,5103] : List ℕ) ∨
        (fun ps : List ℕ => 10*((fun (ps : List ℕ) (c d : ℕ) => ps.foldr (fun p w => (w.2,p*w.1+w.2)) (c,d)) ps 1 0).1≤ps.prod ∧ 10*((fun (ps : List ℕ) (c d : ℕ) => ps.foldr (fun p w => (w.2,p*w.1+w.2)) (c,d)) ps 1 0).2≤ps.prod ∧ 10*((fun (ps : List ℕ) (c d : ℕ) => ps.foldr (fun p w => (w.2,p*w.1+w.2)) (c,d)) ps 0 1).1≤ps.prod ∧ 10*((fun (ps : List ℕ) (c d : ℕ) => ps.foldr (fun p w => (w.2,p*w.1+w.2)) (c,d)) ps 0 1).2≤ps.prod) ((fun (a b c : ℕ) => List.replicate c 7 ++ List.replicate b 5 ++ List.replicate a 3) a b c) := by decide

theorem multiplier_coverage (k : ℕ) (hk : 1<k) (ho : Odd k)
    (hcount : k.primeFactorsList.length<18) (hsm : ∀ p ∈ k.primeFactorsList, p≤7) :
    k∈([3,5,7,9,25,27,49,81,125,243,343,729,2187] : List ℕ) ∨ k∈([15,21,35,45,63,75,105,135,147,175,189,225,245,315,375,405,441,525,567,675,945,1125,1215,1575,1701,3645,5103] : List ℕ) ∨
      ∃ ps : List ℕ, (fun (ps : List ℕ) (g : ℕ) => ∀ i : ℕ, ∀ hi : i<ps.length, 3≤ps[i] ∧ i<(fun (p k : ℕ) => (k.primeFactorsList.filter (fun q => p≤q)).length) ps[i] g) ps k ∧ (fun ps : List ℕ => 10*((fun (ps : List ℕ) (c d : ℕ) => ps.foldr (fun p w => (w.2,p*w.1+w.2)) (c,d)) ps 1 0).1≤ps.prod ∧ 10*((fun (ps : List ℕ) (c d : ℕ) => ps.foldr (fun p w => (w.2,p*w.1+w.2)) (c,d)) ps 1 0).2≤ps.prod ∧ 10*((fun (ps : List ℕ) (c d : ℕ) => ps.foldr (fun p w => (w.2,p*w.1+w.2)) (c,d)) ps 0 1).1≤ps.prod ∧ 10*((fun (ps : List ℕ) (c d : ℕ) => ps.foldr (fun p w => (w.2,p*w.1+w.2)) (c,d)) ps 0 1).2≤ps.prod) ps := by
  let l := k.primeFactorsList
  have hPrime (p : ℕ) (hp : p ∈ l) : p=3 ∨ p=5 ∨ p=7 := by
    have hpl := hsm p hp
    have hpr := Nat.prime_of_mem_primeFactorsList hp
    have hplow := hpr.two_le
    have hp2 : p≠2 := by
      intro he
      have hd := Nat.dvd_of_mem_primeFactorsList hp
      rw [he] at hd
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd)
    interval_cases p <;> norm_num at *
  obtain ⟨hp,hl⟩ := list_counts l hPrime
  let a := l.count 3
  let b := l.count 5
  let c := l.count 7
  have he : k=3^a*5^b*7^c := (Nat.prod_primeFactorsList (by omega : k≠0)).symm.trans hp
  have hn : a+b+c<18 := by
    change l.count 3+l.count 5+l.count 7<18
    rwa [hl]
  let ai : Fin 18 := ⟨a,by omega⟩
  let bi : Fin 18 := ⟨b,by omega⟩
  let ci : Fin 18 := ⟨c,by omega⟩
  have tableResult := table ai bi ci hn (he ▸ hk)
  change (3^a*5^b*7^c : ℕ) ∈ ([3,5,7,9,25,27,49,81,125,243,343,729,2187] : List ℕ) ∨ (3^a*5^b*7^c : ℕ) ∈ ([15,21,35,45,63,75,105,135,147,175,189,225,245,315,375,405,441,525,567,675,945,1125,1215,1575,1701,3645,5103] : List ℕ) ∨
    (fun ps : List ℕ => 10*((fun (ps : List ℕ) (c d : ℕ) => ps.foldr (fun p w => (w.2,p*w.1+w.2)) (c,d)) ps 1 0).1≤ps.prod ∧ 10*((fun (ps : List ℕ) (c d : ℕ) => ps.foldr (fun p w => (w.2,p*w.1+w.2)) (c,d)) ps 1 0).2≤ps.prod ∧ 10*((fun (ps : List ℕ) (c d : ℕ) => ps.foldr (fun p w => (w.2,p*w.1+w.2)) (c,d)) ps 0 1).1≤ps.prod ∧ 10*((fun (ps : List ℕ) (c d : ℕ) => ps.foldr (fun p w => (w.2,p*w.1+w.2)) (c,d)) ps 0 1).2≤ps.prod) ((fun (a b c : ℕ) => List.replicate c 7 ++ List.replicate b 5 ++ List.replicate a 3) a b c) at tableResult
  rcases tableResult with h | h | h
  · exact Or.inl (he.symm ▸ h)
  · exact Or.inr (Or.inl (he.symm ▸ h))
  · exact Or.inr (Or.inr ⟨(fun (a b c : ℕ) => List.replicate c 7 ++ List.replicate b 5 ++ List.replicate a 3) a b c,he.symm ▸ schedule_feasible a b c,h⟩)

end SmoothReturn

namespace OMA.R_oeis_a117339_R2_H2_R1_H1_R2_H2_R1

open OMA.S_oeis_a117339 SmoothReturn

/-- The remaining prime-power multipliers. -/
def H1 : Prop :=
  ∀ u v k : ℕ, 0<u → 0<v → u.Coprime v → 128<u+v →
    k ∈ ([3,5,7,9,25,27,49,81,125,243,343,729,2187] : List ℕ) →
    (∀ p ∈ (k*(u+v)).primeFactorsList, p≤7) → ∃ i : ℕ,
      let x := term (k*u) (k*v) i
      let y := term (k*u) (k*v) (i+1)
      (∀ p ∈ (x+y).primeFactorsList, p≤7) ∧
        (2*(x+y)≤k*(u+v) ∨ x.Coprime y ∧ x+y≤k*(u+v))

/-- The remaining multipliers with at least two different prime factors. -/
def H2 : Prop :=
  ∀ u v k : ℕ, 0<u → 0<v → u.Coprime v → 128<u+v →
    k ∈ ([15,21,35,45,63,75,105,135,147,175,189,225,245,315,375,405,441,525,
           567,675,945,1125,1215,1575,1701,3645,5103] : List ℕ) →
    (∀ p ∈ (k*(u+v)).primeFactorsList, p≤7) → ∃ i : ℕ,
      let x := term (k*u) (k*v) i
      let y := term (k*u) (k*v) (i+1)
      (∀ p ∈ (x+y).primeFactorsList, p≤7) ∧
        (2*(x+y)≤k*(u+v) ∨ x.Coprime y ∧ x+y≤k*(u+v))

theorem main : H1 → H2 → OMA.R_oeis_a117339_R2_H2_R1_H1_R2.H2 := by
  intro h₁ h₂ u v k hu hv hc hsmall hk ho hlen hsm
  have hkSm : ∀ p ∈ k.primeFactorsList, p≤7 :=
    fun p hp => hsm p (Nat.mem_primeFactorsList_mul_left hp (by omega))
  rcases multiplier_coverage k hk ho hlen hkSm with h|h|⟨ps,hps,hcoeff⟩
  · exact h₁ u v k hu hv hc hsmall h hsm
  · exact h₂ u v k hu hv hc hsmall h hsm
  · obtain ⟨i,hcop,hret,hle⟩ := scheduled_transfer u v k hu hv (by omega) ho hc ps hps hcoeff
    exact ⟨i,hret,Or.inr ⟨hcop,hle⟩⟩

end OMA.R_oeis_a117339_R2_H2_R1_H1_R2_H2_R1
