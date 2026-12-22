import OMAReductions.R_oeis_a332541_R2_H1_R1

/-!
Uses the recurrence and normalized coefficient rows from the parent
reduction by @Deldor14, with the Gregory identities from @longvvy
(PR #222496) and the weighted diagonal observation by @ilpoli (note #1952698).
The first formula divides the diagonal numerator by three before taking residues.
The second adds the next coefficient row for primes at least five.
-/

namespace OMA.R_oeis_a332541_R2_H1_R1_H1_R1
open Finset OMA.S_oeis_a332541
open private OMA.R_oeis_a332541_R2_H1_R1.gregoryIdentities from OMAReductions.R_oeis_a332541_R2_H1_R1 in
set_option maxHeartbeats 6500000 in
theorem valuationBands :
  (∀ {n t : ℕ}, 0 < n → n+2=2*t → 3 ∣ n+3 → (n+3)/3%3 ≠ 1 → padicValNat 3 (a n) = t-1) ∧
  (∀ {p t n : ℕ}, p.Prime → 5 ≤ p → 0 < t → n = (p-1)*t → ¬ p ∣ t*(t+1)*(3*t+1) →
    padicValNat p (a n) = t + padicValNat p (n+1)) := by
  obtain ⟨gregory_recurrence, sum_gregory_prod⟩ := OMA.R_oeis_a332541_R2_H1_R1.gregoryIdentities
  let b (n : ℕ) : ℚ := if n = 0 then 1 else -g n

  have conv_zero (n : ℕ) (hn : 0 < n) :
      ∑ i ∈ Icc 0 n, b (n-i) / ((i:ℚ)+1) = 0 := by
    have eqn : ∑ i ∈ Icc 0 n, b (n-i) / ((i:ℚ)+1) =
        ∑ j ∈ Icc 0 n, b j / ((n+1-j : ℕ):ℚ) := by
      refine sum_bij (fun i _ => n-i) ?_ ?_ ?_ ?_
      · intro i hi; simp
      · intro i hi j hj h
        have := (mem_Icc.mp hi).2
        have := (mem_Icc.mp hj).2
        omega
      · intro j hj; have := (mem_Icc.mp hj).2
        exact ⟨n-j, by simp, by omega⟩
      · intro i hi; have := (mem_Icc.mp hi).2
        rw [show n+1-(n-i) = i+1 by omega]; push_cast; rfl
    rw [eqn, show Icc 0 n = insert 0 (Icc 1 n) by ext; simp; omega,
      sum_insert (by simp)]
    simp only [b, ite_true, Nat.sub_zero]
    have h : (∑ x ∈ Icc 1 n, (if x=0 then (1:ℚ) else -g x) / ((n+1-x : ℕ):ℚ)) =
        -∑ x ∈ Icc 1 n, g x / ((n+1-x : ℕ):ℚ) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro x hx; have := (mem_Icc.mp hx).1
      simp [show x ≠ 0 by omega, neg_div]
    rw [h, gregory_recurrence n hn]; ring

  let vGroup (p : ℕ) [hp : Fact p.Prime] (k : ℤ) : AddSubgroup ℚ := {
    carrier := {x | x = 0 ∨ k ≤ padicValRat p x}
    zero_mem' := Or.inl rfl
    add_mem' := by
      rintro x y (rfl|hx) hy
      · simpa using hy
      rcases hy with rfl|hy
      · simpa using (Or.inr hx : x=0 ∨ k ≤ padicValRat p x)
      by_cases h : x+y=0
      · exact Or.inl h
      · exact Or.inr ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add h))
    neg_mem' := by
      rintro x (rfl|hx)
      · exact Or.inl (neg_zero)
      · exact Or.inr (by simpa using hx)

  }

  let res (p : ℕ) [Fact p.Prime] := QuotientAddGroup.mk' (vGroup p 1)

  have res_zero {p : ℕ} [Fact p.Prime] {x : ℚ} :
      res p x = 0 ↔ x=0 ∨ 1 ≤ padicValRat p x := QuotientAddGroup.eq_zero_iff x

  have valInput {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (i : ℕ) :
      padicValNat p (i+1) ≤ i/(p-1) ∧
      (p-1 ≤ i → i ≠ p-1 → padicValNat p (i+1) < i/(p-1)) := by
    let v := padicValNat p (i+1)
    have hw : 0 < p-1 := by omega
    have hv : p^v ∣ i+1 := (padicValNat_dvd_iff_le (by omega : i+1≠0)).mpr le_rfl
    have hpow := Nat.le_of_dvd (by omega : 0 < i+1) hv
    change v ≤ _ ∧ (_ → _ → v < _)
    rcases v with _|v
    · exact ⟨Nat.zero_le _, fun h _ => (Nat.le_div_iff_mul_le hw).mpr (by simpa using h)⟩
    cases v with
    | zero =>
      change p^1 ∣ i+1 at hv
      change p^1 ≤ i+1 at hpow
      simp only [pow_one] at hv hpow
      refine ⟨(Nat.le_div_iff_mul_le hw).mpr (by omega), fun _ hne => ?_⟩
      obtain ⟨c,hc⟩ := hv
      have hc2 : 2 ≤ c := by
        by_contra! h
        interval_cases c <;> simp_all <;> omega
      apply (Nat.le_div_iff_mul_le hw).mpr
      have he := Nat.mul_le_mul_left p hc2
      omega
    | succ v =>
      have hbound : ∀ u : ℕ, (u+3)*(p-1) < p^(u+2) := by
        intro u
        induction u with
        | zero => simp only [Nat.zero_add, pow_two]; nlinarith [Nat.sub_add_cancel (by omega : 1≤p), Nat.mul_self_le_mul_self hp3]
        | succ u ih =>
          rw [show u+1+2 = (u+2)+1 by omega, pow_succ]
          have h1 := Nat.mul_le_mul_left (p^(u+2)) hp3
          have h2 : p-1 ≤ (u+3)*(p-1) := Nat.le_mul_of_pos_left _ (by omega)
          nlinarith
      change p^(v+2) ≤ i+1 at hpow
      have hlt : v+3 ≤ i/(p-1) := (Nat.le_div_iff_mul_le hw).mpr (by have := hbound v; omega)
      omega

  let c (p n : ℕ) : ℚ := (p:ℚ)^(n/(p-1))*b n

  have termVal {p : ℕ} [hp : Fact p.Prime] (_hp3 : 3 ≤ p) {n i : ℕ}
      (_hi : i ≤ n) {k : ℤ} (hc : c p (n-i) ∈ vGroup p 0)
      (hk : k + padicValNat p (i+1) + ((n-i)/(p-1):ℕ) ≤ (n/(p-1):ℕ)) :
      (p:ℚ)^(n/(p-1))*b (n-i)/((i:ℚ)+1) ∈ vGroup p k := by
    change _ = 0 ∨ _
    by_cases hb : b (n-i) = 0
    · exact Or.inl (by simp [hb])
    have hp0 : (p:ℚ)≠0 := by exact_mod_cast hp.out.ne_zero
    have hg (j : ℕ) : padicValRat p ((p:ℚ)^j*b (n-i)) = j+padicValRat p (b (n-i)) := by
      rw [padicValRat.mul (pow_ne_zero _ hp0) hb, padicValRat.pow, padicValRat.self hp.out.one_lt, mul_one]
    change c p (n-i) = 0 ∨ _ at hc
    rcases hc with h|h
    · exact False.elim ((mul_ne_zero (pow_ne_zero _ hp0) hb) h)
    · unfold c at h; rw [hg] at h
      right
      rw [padicValRat.div (mul_ne_zero (pow_ne_zero _ hp0) hb) (by positivity), hg,
        ← Nat.cast_one (R:=ℚ), ← Nat.cast_add, padicValRat.of_nat]
      omega

  have normalizedIntegral {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (n : ℕ) :
      c p n ∈ vGroup p 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n=0
      · subst n; simpa [c,b,vGroup]
      have h := congrArg (fun x : ℚ => (p:ℚ)^(n/(p-1))*x) (conv_zero n (by omega))
      simp only [mul_zero, mul_sum, ← mul_div_assoc] at h
      rw [show Icc 0 n = insert 0 (Icc 1 n) by ext; simp; omega, sum_insert (by simp)] at h
      simp only [Nat.sub_zero, Nat.cast_zero, zero_add, div_one] at h
      change c p n + _ = 0 at h
      rw [eq_neg_of_add_eq_zero_left h]
      apply AddSubgroup.neg_mem
      apply AddSubgroup.sum_mem
      intro i hi
      obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
      apply termVal hp3 hi2 (ih _ (by omega))
      have h1 := (valInput hp3 i).1
      have h2 := @Nat.div_add_div_le_add_div (n-i) i (p-1)
      rw [Nat.sub_add_cancel hi2] at h2
      omega

  have smallRows {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (t r : ℕ) (hr : r < p-1) :
      let w := p-1
      let n := w*(t+1)+r
      ∑ i ∈ insert w (Icc 0 r), res p ((p:ℚ)^(t+1)*b (n-i)/((i:ℚ)+1)) = 0 := by
    intro w n
    have hw : 1 < w := by dsimp [w]; omega
    have hdiv : n/w = t+1 := by simp [n, Nat.mul_add_div hw.bot_lt, Nat.div_eq_of_lt (by omega : r<w)]
    have hn : w ≤ n := by dsimp [n]; rw [Nat.mul_succ]; omega
    have eqn := congrArg (fun x : ℚ => res p ((p:ℚ)^(t+1)*x)) (conv_zero n (by omega))
    simp only [mul_zero, map_zero, mul_sum, ← mul_div_assoc, map_sum] at eqn
    rw [← eqn]
    apply sum_subset
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact mem_Icc.mpr ⟨by omega,hn⟩
      · exact mem_Icc.mpr ⟨by omega, by have := (mem_Icc.mp hi).2; omega⟩
    intro i hi hskip
    have hi2 := (mem_Icc.mp hi).2
    have hne : i ≠ w := fun e => hskip (mem_insert.mpr (Or.inl e))
    have hir : r < i := by
      by_contra! h
      exact hskip (mem_insert_of_mem (mem_Icc.mpr ⟨by omega,h⟩))
    apply res_zero.mpr
    rw [← hdiv]
    apply termVal hp3 hi2 (normalizedIntegral hp3 _)
    have he := @Nat.div_add_div_le_add_div (n-i) i w
    rw [Nat.sub_add_cancel hi2] at he
    by_cases h : w ≤ i
    · have hs := (valInput hp3 i).2 h hne
      change 1 + (padicValNat p (i+1):ℤ) + (↑((n-i)/w):ℤ) ≤ ↑(n/w)
      change padicValNat p (i+1) < i/w at hs
      omega
    · have hs := (valInput hp3 i).1
      rw [show i/(p-1) = 0 from Nat.div_eq_of_lt (by exact Nat.lt_of_not_ge h)] at hs
      have hj : (n-i)/w < t+1 := (Nat.div_lt_iff_lt_mul hw.bot_lt).mpr (by
        dsimp [n] at *; rw [Nat.mul_comm (t+1)]; omega)
      change 1 + (padicValNat p (i+1):ℤ) + (↑((n-i)/w):ℤ) ≤ ↑(n/w)
      omega

  have rowRec {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (t r : ℕ) (hr : r ≤ 1) :
      let w := p-1
      res p (c p (w*(t+1)+r)) + res p (c p (w*t+r)) +
        (if r=1 then res p (c p (w*(t+1))/2) else 0) = 0 := by
    intro w
    have hw : 1 < w := by dsimp [w]; omega
    have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have hwcast : (w:ℚ)+1 = p := by exact_mod_cast (show w+1=p by dsimp [w]; omega)
    have hdiv (j r : ℕ) (hr : r < w) : (w*j+r)/(p-1)=j := by
      change (w*j+r)/w=j
      simp [Nat.mul_add_div hw.bot_lt, Nat.div_eq_of_lt hr]
    have hwterm : (p:ℚ)^(t+1)*b (w*(t+1)+r-w)/((w:ℚ)+1) = c p (w*t+r) := by
      unfold c
      rw [hdiv _ _ (by omega),hwcast,pow_succ,
        show w*(t+1)+r-w = w*t+r by rw [Nat.mul_succ]; omega]
      field_simp
    have h := smallRows hp3 t r (by omega)
    change ∑ i ∈ insert w (Icc 0 r), _ = 0 at h
    rw [sum_insert (by simp; omega), hwterm] at h
    interval_cases r
    · simp only [Icc_self, sum_singleton, Nat.add_zero, Nat.sub_zero, Nat.cast_zero,
        zero_add, div_one] at h
      simp only [if_false, zero_ne_one, add_zero]
      rw [add_comm]
      convert h using 2
      unfold c
      rw [show w*(t+1)/(p-1)=t+1 by simpa using hdiv (t+1) 0 (by omega)]
    · rw [show Icc 0 1 = {0,1} by decide, sum_pair (by decide : (0:ℕ)≠1)] at h
      simp only [Nat.sub_zero, Nat.cast_zero, zero_add, div_one, Nat.add_sub_cancel,
        Nat.cast_one, one_add_one_eq_two] at h
      simp only [ite_true]
      unfold c
      rw [hdiv _ _ (by omega),hdiv _ _ (by omega),show w*(t+1)/(p-1)=t+1 by simpa using hdiv (t+1) 0 (by omega)]
      unfold c at h
      rw [hdiv _ _ (by omega)] at h
      abel_nf at h ⊢
      exact h


  /- ## Exact denominator exponents -/

  have twiceRec {p : ℕ} [Fact p.Prime] {x y z : ℚ}
      (h : res p x + res p y + res p (z/2) = 0) :
      res p (2*x) = - res p (2*y) - res p z := by
    have hz : res p z = res p (z/2) + res p (z/2) := by
      rw [← map_add]; congr 1; ring
    have hh : res p x = -res p (z/2) - res p y :=
      eq_sub_of_add_eq (eq_neg_of_add_eq_zero_left h)
    rw [two_mul,two_mul,map_add,map_add,hz,hh]
    abel

  have coeffRows {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (t : ℕ) :
      res p (c p ((p-1)*t)) = res p ((-1:ℚ)^t) ∧
      res p (2*c p ((p-1)*t+1)) = res p (-((t:ℚ)+1)*(-1:ℚ)^t) := by
    induction t with
    | zero =>
      have h1 : g 1 = 1/2 := by simpa using gregory_recurrence 1 le_rfl
      norm_num [c,b, h1,Nat.div_eq_of_lt (by omega : 1 < p-1)]
    | succ t ih =>
      have h0 := rowRec hp3 t 0 (by decide)
      simp only [if_false, zero_ne_one, add_zero] at h0
      have h0' := eq_neg_of_add_eq_zero_left h0
      rw [ih.1, ← map_neg] at h0'
      have hA : res p (c p ((p-1)*(t+1))) = res p ((-1:ℚ)^(t+1)) := by
        simpa [pow_succ] using h0'
      refine ⟨hA,?_⟩
      have h1 := rowRec hp3 t 1 le_rfl
      simp only [ite_true] at h1
      rw [twiceRec h1, ih.2, hA, ← map_neg, ← map_sub]
      congr 1
      push_cast
      rw [pow_succ]
      ring

  have intMultiple {p : ℕ} [Fact p.Prime] (k : ℕ) (x : ℚ) :
      res p ((k:ℚ)*x) = k • res p x := by rw [← nsmul_eq_mul, map_nsmul]

  have unitRes {p : ℕ} [Fact p.Prime] {x y : ℚ} (hy : y ≠ 0)
      (hyv : padicValRat p y = 0) (h : res p x = res p y) :
      x ≠ 0 ∧ padicValRat p x = 0 := by
    have hres : res p x ≠ 0 := by
      rw [h]; intro hz
      rcases res_zero.mp hz with hy'|hy' <;> simp_all
    have hx : x ≠ 0 := by intro he; simp [he] at hres
    refine ⟨hx,?_⟩
    have hdiff : res p (x-y)=0 := by rw [map_sub,h,sub_self]
    rcases res_zero.mp hdiff with he|he
    · simpa [sub_eq_zero.mp he] using hyv
    · have hm := padicValRat.min_le_padicValRat_add (p:=p)
          (q:=x-y) (r:=y) (by simpa using hx)
      simp only [sub_add_cancel,hyv, min_eq_right (by omega : 0 ≤ padicValRat p (x-y))] at hm
      have hu : ¬ 1 ≤ padicValRat p x := fun hle => hres (res_zero.mpr (Or.inr hle))
      omega

  let raw (n : ℕ) : ℚ := 2*(∑ k ∈ Icc 1 n, g k * g (n+2-k))/((n:ℚ)+1)

  have den_exact {p : ℕ} [hp : Fact p.Prime] {x : ℚ} {e : ℕ} (he : 0 < e)
      (h : padicValRat p x = -(e:ℤ)) : padicValNat p x.den = e := by
    rw [padicValRat_def, padicValInt] at h
    have hd : p ∣ x.den := dvd_of_one_le_padicValNat (by omega)
    have hc := x.reduced
    have hnum : ¬p ∣ x.num.natAbs := by
      intro hpnum
      exact hp.out.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hpnum hd)
    rw [padicValNat.eq_zero_of_not_dvd hnum] at h
    omega

  have secondRowRec {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) (j : ℕ) :
      let w := p-1
      res p (24*c p (w*(j+1)+2)) + res p (24*c p (w*j+2)) +
        res p (6*(2*c p (w*(j+1)+1))) + res p (8*c p (w*(j+1))) = 0 := by
    intro w
    have hw : 2 < w := by dsimp [w]; omega
    have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have hwcast : (w:ℚ)+1 = p := by exact_mod_cast (show w+1=p by dsimp [w]; omega)
    have hdiv (j r : ℕ) (hr : r < w) : (w*j+r)/(p-1)=j := by
      change (w*j+r)/w=j
      simp [Nat.mul_add_div (by omega : 0 < w), Nat.div_eq_of_lt hr]
    have hconst : (p:ℚ)^(j+1)*b (w*(j+1)+2-w)/((w:ℚ)+1) = c p (w*j+2) := by
      unfold c
      rw [hdiv _ _ (by omega),hwcast,pow_succ,
        show w*(j+1)+2-w = w*j+2 by rw [Nat.mul_succ]; omega]
      field_simp
    have hh := smallRows (p:=p) (by omega : 3 ≤ p) j 2 (by omega)
    change ∑ i ∈ insert w (Icc 0 2),
      res p ((p:ℚ)^(j+1)*b (w*(j+1)+2-i)/((i:ℚ)+1)) = 0 at hh
    rw [sum_insert (by simp; omega),hconst,
      show Icc 0 2 = ({0,1,2}:Finset ℕ) by decide,
      sum_insert (by decide : (0:ℕ) ∉ ({1,2}:Finset ℕ)),sum_pair (by decide : (1:ℕ) ≠ 2)] at hh
    norm_num only [Nat.sub_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add, div_one,
      Nat.add_sub_cancel, show w*(j+1)+2-1=w*(j+1)+1 by omega] at hh
    have hh' : res p (c p (w*(j+1)+2)) + res p (c p (w*j+2)) +
          res p (c p (w*(j+1)+1)/2) + res p (c p (w*(j+1))/3) = 0 := by
      unfold c at hh ⊢
      rw [hdiv _ _ (by omega)] at hh
      rw [hdiv _ _ (by omega),hdiv _ _ (by omega),hdiv _ _ (by omega),
        show (w*(j+1))/(p-1)=j+1 by simpa using hdiv (j+1) 0 (by omega)]
      rw [← hh]
      abel
    have hscaled := congrArg (fun r => (24:ℕ) • r) hh'
    simp only [nsmul_add, smul_zero, ← intMultiple] at hscaled
    simpa only [Nat.cast_ofNat, show ∀ x:ℚ, 24*(x/2)=6*(2*x) by intro x; ring,
      show ∀ x:ℚ, 24*(x/3)=8*x by intro x; ring] using hscaled

  have secondRow {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) (j : ℕ) :
      res p (24 * c p ((p-1)*j+2)) =
        res p (((j:ℚ)+1)*(3*(j:ℚ)-2)*(-1:ℚ)^j) := by
    have h1 : g 1 = 1/2 := by simpa using gregory_recurrence 1 le_rfl
    have h2 : g 2 = 1/12 := by
      have hh := gregory_recurrence 2 (by decide)
      rw [show Icc 1 2 = ({1,2}:Finset ℕ) by decide, sum_pair (by decide : (1:ℕ) ≠ 2)] at hh
      norm_num [h1] at hh
      linarith
    induction j with
    | zero => norm_num [c,b,h2,Nat.div_eq_of_lt (by omega : 2 < p-1)]
    | succ j ih =>
      obtain ⟨h0,h1⟩ := coeffRows (p:=p) (by omega : 3 ≤ p) (j+1)
      have hr := secondRowRec (p:=p) hp5 j
      dsimp only at hr
      have ha := congrArg (fun e => (6:ℕ) • e) h1
      simp only [← intMultiple, Nat.cast_ofNat] at ha
      have hb := congrArg (fun e => (8:ℕ) • e) h0
      simp only [← intMultiple, Nat.cast_ofNat] at hb
      rw [ih,ha,hb] at hr
      simp only [add_assoc] at hr
      rw [← map_add,← map_add] at hr
      have hres := eq_neg_of_add_eq_zero_left hr
      rw [← map_neg] at hres
      rw [hres]
      congr 1
      push_cast
      rw [pow_succ]
      ring

  have evenSecondBand {p t n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (ht : 0 < t)
      (hn : n = (p-1)*t) (hunit : ¬ p ∣ t*(t+1)*(3*t+1)) :
      padicValNat p (a n) = t + padicValNat p (n+1) := by
    let : Fact p.Prime := ⟨hp⟩
    have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hw : 2 < p-1 := by omega
    have hn0 : 0 < n := by rw [hn]; positivity
    have hdiv (r : ℕ) (hr : r ≤ 2) : (n+r)/(p-1)=t := by
      rw [hn,Nat.mul_add_div (by omega : 0 < p-1),Nat.div_eq_of_lt (by omega : r<p-1),add_zero]
    have h1 := (coeffRows (p:=p) (by omega : 3 ≤ p) t).2
    rw [← hn] at h1
    have h2 := secondRow (p:=p) hp5 t
    rw [← hn] at h2
    let D := (t+1)*((n+3)*(3*t-2)+6*(2*n+1))
    have hD : ¬ p ∣ D := by
      have hsum : D+t*(t+1)*(3*t+1)=p*(t*(t+1)*(3*t+10)) := by
        have ha := Nat.sub_add_cancel (by omega : 2 ≤ 3*t)
        have hb := Nat.sub_add_cancel (by omega : 1 ≤ p)
        dsimp [D]
        rw [hn]
        nlinarith [congrArg (fun a : ℕ => a*t) hb,
          congrArg (fun a : ℕ => a*(t+1)*t*(3*t-2)) hb,
          congrArg (fun a : ℕ => a*(t+1)*t) hb,
          congrArg (fun a : ℕ => a*(t+1)*t*p) ha,
          congrArg (fun a : ℕ => a*(t+1)*t) ha,
          congrArg (fun a : ℕ => a*(t+1)) ha]
      intro hd
      exact hunit ((Nat.dvd_add_right hd).mp (hsum ▸ dvd_mul_right p _))
    have hs : 12 * (p:ℚ)^t *((n:ℚ)+1) * raw n =
        -((n+3:ℕ):ℚ)*(24*c p (n+2)) + ((6*(2*n+1):ℕ):ℚ)*(2*c p (n+1)) := by
      unfold raw
      rw [sum_gregory_prod n hn0]
      simp only [c,hdiv 1 (by decide),hdiv 2 (by decide),b,Nat.succ_ne_zero,if_false]
      push_cast
      field_simp
      ring
    have hres : res p (12 * (p:ℚ)^t *((n:ℚ)+1) * raw n) =
        res p (-((D:ℕ):ℚ)*(-1:ℚ)^t) := by
      rw [hs,neg_mul,map_add,map_neg,intMultiple,intMultiple,h2,h1,← intMultiple,← intMultiple,
        ← map_neg,← map_add]
      congr 1
      have ht3 : 2 ≤ 3*t := by omega
      push_cast [D,Nat.cast_sub ht3]
      ring
    have hD0 : (D:ℚ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by intro h; exact hD (h ▸ dvd_zero p))
    have hvD : padicValRat p (-((D:ℕ):ℚ)*(-1:ℚ)^t) = 0 := by
      rw [neg_mul,padicValRat.neg,padicValRat.mul hD0 (by positivity),padicValRat.of_nat,
        padicValNat.eq_zero_of_not_dvd hD]
      simp
    obtain ⟨hsc,hv⟩ := unitRes (mul_ne_zero (neg_ne_zero.mpr hD0) (pow_ne_zero _ (by norm_num))) hvD hres
    have hraw : raw n ≠ 0 := fun h => hsc (by simp [h])
    have hnq : (n:ℚ)+1 ≠ 0 := by positivity
    have h12 : padicValRat p (12:ℚ) = 0 := by
      change padicValRat p ((12:ℕ):ℚ) = 0
      have hd : ¬p ∣ 12 := by
        intro hd
        have h2 := Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p)
        have h3 := Nat.not_dvd_of_pos_of_lt (by decide : 0<3) (by omega : 3<p)
        have hsplit : p ∣ (2:ℕ)*(2*3) := hd
        exact (hp.dvd_mul.mp hsplit).elim h2 (fun hc => (hp.dvd_mul.mp hc).elim h2 h3)
      rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd hd]
      rfl
    rw [padicValRat.mul (by positivity) hraw, padicValRat.mul (by positivity) hnq,
      padicValRat.mul (by norm_num) (pow_ne_zero _ hp0), h12,
      padicValRat.pow, padicValRat.self hp.one_lt,
      ← Nat.cast_one (R:=ℚ), ← Nat.cast_add, padicValRat.of_nat] at hv
    have ha : a n = (raw n).den := by simp [a,raw,hn0.ne']
    rw [ha]
    apply den_exact (by omega)
    omega
  refine ⟨?_,evenSecondBand⟩
  intro n t hn0 hn hdiv hnc
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let d := (n+3)/3
  have hd : 3*d = n+3 := Nat.mul_div_cancel' hdiv
  have ht2 : 2 ≤ t := by omega
  have ht1 : t-1+1=t := by omega
  have hn3 : n%3=0 := by omega
  have ht3 : t%3=1 := by omega
  have hidx : (3-1)*(t-1)+1 = n+1 := by omega
  have e0 : (n+2)/(3-1) = t := by omega
  have e1 : (n+1)/(3-1) = t-1 := by omega
  have h0 := (coeffRows (p:=3) (by decide) t).1
  rw [show (3-1)*t=n+2 by omega] at h0
  have h1 := (coeffRows (p:=3) (by decide) (t-1)).2
  rw [hidx] at h1
  have h1' : res 3 (2*c 3 (n+1)) = res 3 ((t:ℚ)*(-1:ℚ)^t) := by
    rw [h1]
    congr 1
    have htq : ((t-1:ℕ):ℚ)+1=(t:ℚ) := by exact_mod_cast ht1
    rw [htq, show (-1:ℚ)^t = (-1:ℚ)^(t-1)*(-1) by rw [← pow_succ,ht1]]
    ring
  have hsc : 2 * (3:ℚ)^(t-1) * ((n:ℚ)+1) * raw n =
      -((4*d:ℕ):ℚ)*c 3 (n+2)+((2*n+1:ℕ):ℚ)*(2*c 3 (n+1)) := by
    have hv : (3:ℚ)^t = (3:ℚ)^(t-1)*3 := by rw [← pow_succ,ht1]
    have hdq : 3*(d:ℚ) = (n:ℚ)+3 := by exact_mod_cast hd
    unfold raw
    rw [sum_gregory_prod n hn0]
    simp only [c,e0,e1,b,Nat.succ_ne_zero,if_false]
    push_cast
    rw [← hdq, hv]
    field_simp
    ring
  let B : ℤ := (((2*n+1)*t:ℕ):ℤ) - ((4*d:ℕ):ℤ)
  have hres : res 3 (2 * (3:ℚ)^(t-1) * ((n:ℚ)+1) * raw n) =
      res 3 ((B:ℚ)*(-1:ℚ)^t) := by
    rw [hsc,neg_mul,map_add,map_neg,intMultiple,intMultiple,h0,h1',← intMultiple,← intMultiple,
      ← map_neg,← map_add]
    congr 1
    push_cast [B]
    ring
  have hm0 : ((2*n+1)*t)%3 = 1 := by
    have hm : (2*n+1)%3 = 1 := by omega
    rw [Nat.mul_mod,hm,ht3]
  have hm1 : (4*d)%3 ≠ 1 := by omega
  have hMod : B%3 ≠ 0 := by
    change (((((2*n+1)*t:ℕ):ℤ) - ((4*d:ℕ):ℤ)) % 3 ≠ 0)
    have hcast0 : ((((2*n+1)*t:ℕ):ℤ) % 3) = 1 := by exact_mod_cast hm0
    have hcast1 : (((4*d:ℕ):ℤ) % 3) ≠ 1 := by exact_mod_cast hm1
    rw [Int.sub_emod,hcast0]
    have hr := Int.emod_nonneg ((4*d:ℕ):ℤ) (by decide : (3:ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos ((4*d:ℕ):ℤ) (by decide : (0:ℤ) < 3)
    omega
  have hB : ¬ (3:ℤ) ∣ B := fun h => hMod (Int.emod_eq_zero_of_dvd h)
  have hBz : (B:ℚ) ≠ 0 := by exact_mod_cast (show B ≠ 0 by omega)
  have hBy : padicValRat 3 ((B:ℚ)*(-1:ℚ)^t) = 0 := by
    rw [padicValRat.mul hBz (by positivity),padicValRat.of_int,padicValInt.eq_zero_of_not_dvd hB]
    simp
  obtain ⟨hs,hv⟩ := unitRes (mul_ne_zero hBz (pow_ne_zero _ (by norm_num))) hBy hres
  have hraw : raw n ≠ 0 := fun h => hs (by simp [h])
  have hnq : (n:ℚ)+1 ≠ 0 := by positivity
  have h3v : padicValRat 3 (3:ℚ) = 1 := padicValRat.self (by decide : 1 < (3:ℕ))
  have h2v : padicValRat 3 (2:ℚ) = 0 := by
    change padicValRat 3 ((2:ℕ):ℚ) = 0
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)]
    rfl
  rw [padicValRat.mul (by positivity) hraw,padicValRat.mul (by positivity) hnq,
    padicValRat.mul (by norm_num) (by positivity),padicValRat.pow,h3v,h2v,
    ← Nat.cast_one (R:=ℚ), ← Nat.cast_add,padicValRat.of_nat,
    padicValNat.eq_zero_of_not_dvd (by omega : ¬ 3 ∣ n+1)] at hv
  have ha : a n = (raw n).den := by simp [a,raw,hn0.ne']
  rw [ha]
  apply den_exact (by omega : 0 < t-1)
  omega


/-- The remaining multiples of four after both odd-prime tests have even exponents. -/
def H1 : Prop := ∀ k : ℕ, 0 < k → let n := 4*k
  (∀ p t : ℕ, p.Prime → 3 ≤ p → 0 < t → n+2=(p-1)*t → ¬ p ∣ n+3 →
    Even (t+padicValNat p (n+1))) →
  (∀ p t : ℕ, p.Prime → 5 ≤ p → 0 < t → n=(p-1)*t → ¬ p ∣ t*(t+1)*(3*t+1) →
    Even (t+padicValNat p (n+1))) →
  ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ Odd (padicValNat p (a n))

/-- The remaining indices 4k+2 after the cancellation at three and both tests. -/
def H2 : Prop := ∀ k : ℕ, k%9 ≠ 1 → k%9 ≠ 7 → let n := 4*k+2
  (∀ p t : ℕ, p.Prime → 3 ≤ p → 0 < t → n+2=(p-1)*t → ¬ p ∣ n+3 →
    Even (t+padicValNat p (n+1))) →
  (∀ p t : ℕ, p.Prime → 5 ≤ p → 0 < t → n=(p-1)*t → ¬ p ∣ t*(t+1)*(3*t+1) →
    Even (t+padicValNat p (n+1))) →
  ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ Odd (padicValNat p (a n))

theorem main : H1 → H2 → OMA.R_oeis_a332541_R2_H1_R1.H1 := by
  intro h4 h2 n hn he hdiag
  by_cases h : ∃ p t : ℕ, p.Prime ∧ 5 ≤ p ∧ 0 < t ∧ n=(p-1)*t ∧
      (¬ p ∣ t*(t+1)*(3*t+1)) ∧ Odd (t+padicValNat p (n+1))
  · obtain ⟨p,t,hp,h5,ht,hn',hu,ho⟩ := h
    exact ⟨p,hp,by omega,by rwa [valuationBands.2 hp h5 ht hn' hu]⟩
  have hnew (p t : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (ht : 0 < t) (hn' : n=(p-1)*t)
      (hu : ¬ p ∣ t*(t+1)*(3*t+1)) : Even (t+padicValNat p (n+1)) :=
    Nat.not_odd_iff_even.mp fun ho => h ⟨p,t,hp,h5,ht,hn',hu,ho⟩
  obtain ⟨i,hi⟩ := he
  rcases Nat.even_or_odd i with ⟨k,hk⟩ | ⟨k,hk⟩
  · have hn' : n=4*k := by omega
    rw [hn'] at hdiag hnew ⊢
    exact h4 k (by omega) hdiag hnew
  · have hn' : n=4*k+2 := by omega
    rw [hn'] at hdiag hnew ⊢
    by_cases hbad : k%9=1 ∨ k%9=7
    · refine ⟨3,by decide,by decide,?_⟩
      rw [valuationBands.1 (n:=4*k+2) (t:=2*k+2) (by omega) (by omega) (by omega) (by omega)]
      exact Nat.odd_iff.mpr (by omega)
    · exact h2 k (not_or.mp hbad).1 (not_or.mp hbad).2 hdiag hnew

end OMA.R_oeis_a332541_R2_H1_R1_H1_R1
