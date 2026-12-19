import OMAReductions.R_oeis_a362809_R1

/-!
The absence of a zero-width leg makes all upper diagonals reachable from
the first square. The reflected odd/even divisor pairs account for the area:
an odd divisor d pairs with 2n/d, and their signed distance is its contribution
to twice the upper area, with the diagonal counted only once.

The diagonal profile and reachability lemmas are from the merged first
reduction by @Air-crypto, https://github.com/lefttosolve2/open-math-agents/pull/175414.
The divisor-pair interpretation follows Hartmut F. W. Hoft,
Theorem 2 of https://oeis.org/A384149/a384149.pdf.
-/

namespace A362809Upper
open Finset OMA.S_oeis_a362809 OMA.R_oeis_a362809_R1

private def bd (n t : ℕ) : ℕ :=
  ((Icc 1 (2 * rowLen n)).filter (fun p => p % 2 = 1)).sup
    (fun p => min (px n p) (py n p - t))

private def height (n k : ℕ) : ℕ :=
  if k = 0 then n else if k ≤ rowLen n then (A235791 n k).toNat else 0

-- The cutoff calculation is from the first reduction.
private theorem cutoff (n k : ℕ) : k ≤ rowLen n ↔ k*(k+1) ≤ 2*n := by
  unfold rowLen
  have hz : 1 ≤ Nat.sqrt (8*n+1) := Nat.le_sqrt.mpr (by omega)
  have haux : k ≤ (Nat.sqrt (8*n+1)-1)/2 ↔ 2*k+1 ≤ Nat.sqrt (8*n+1) := by omega
  rw [haux, Nat.le_sqrt]
  constructor <;> intro h <;> nlinarith

private theorem ht_one {n : ℕ} (hn : 1 ≤ n) : height n 1 = n := by
  have hr := (cutoff n 1).2 (by omega)
  simp [height, hr, A235791]

private theorem ht_after {n p : ℕ} (hp : rowLen n < p) : height n p = 0 := by
  simp [height, show p ≠ 0 by omega, not_le.mpr hp]

private theorem ht_le {n p : ℕ} (hp : 1 ≤ p) : height n p ≤ n := by
  unfold height
  rw [if_neg (by omega : p ≠ 0)]
  split_ifs with h
  · have hq : (0 : ℚ) < p := by positivity
    have hc : ((n : ℚ) + 1) / p - ((p : ℚ) + 1) / 2 ≤ n := by
      have hh : ((n : ℚ) + 1) / p ≤ (n : ℚ) + 1 := by
        apply (div_le_iff₀ hq).2
        nlinarith [show (1 : ℚ) ≤ p by exact_mod_cast hp]
      linarith [show (1 : ℚ) ≤ p by exact_mod_cast hp]
    have hb : A235791 n p ≤ (n : ℤ) := by
      unfold A235791
      exact Int.ceil_le.mpr (by exact_mod_cast hc)
    omega
  · omega

private theorem ht_lt {n p : ℕ} (hn : 2 ≤ n) (hp : 2 ≤ p) : height n p < n := by
  unfold height
  rw [if_neg (by omega : p ≠ 0)]
  split_ifs with h
  · have hq : (0 : ℚ) < p := by positivity
    have hc : ((n : ℚ) + 1) / p - ((p : ℚ) + 1) / 2 ≤ (n : ℚ) - 1 := by
      have hh : ((n : ℚ) + 1) / p ≤ ((n : ℚ) + 1) / 2 := by
        apply (div_le_iff₀ hq).2
        nlinarith [show (2 : ℚ) ≤ p by exact_mod_cast hp]
      linarith [show (2 : ℚ) ≤ p by exact_mod_cast hp,
        show (2 : ℚ) ≤ n by exact_mod_cast hn]
    have hb : A235791 n p ≤ (n : ℤ) - 1 := by
      unfold A235791
      exact Int.ceil_le.mpr (by exact_mod_cast hc)
    omega
  · omega

private theorem delta_sum {n : ℕ} (hn : 1 ≤ n) (t : ℕ) :
    (bd n t : ℤ) - bd (n-1) t =
      ∑ p ∈ Icc 1 (rowLen n), if t < height n p then
        (-1 : ℤ) ^ (p+1) * A237048 n p else 0 := boundary_width_sum hn t

private theorem delta_band {n p t : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hpr : p ≤ rowLen n) (hl : height n (p+1) ≤ t) (hu : t < height n p) :
    (bd n t : ℤ) - bd (n-1) t = A249223 n p := boundary_width_band hn hp hpr hl hu

private theorem all_positive {n : ℕ} (h : ¬ ∃ j, 2 ≤ j ∧ j ≤ rowLen n ∧ A249223 n j = 0 ∧
    ∀ p ∈ Icc 1 (j-1), 0 < A249223 n p) :
    ∀ j ∈ Icc 1 (rowLen n), 0 < A249223 n j := by
  intro j hj
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases h1 : j = 1
    · subst j
      simp [A249223,A237048]
    · have h2 : 2 ≤ j := by omega
      have hp := ih (j-1) (by omega) (mem_Icc.mpr ⟨by omega,by omega⟩) (by omega) (by omega)
      have hs : A249223 n j = A249223 n (j-1) + (-1 : ℤ)^(j+1) * A237048 n j := by
        unfold A249223
        rw [show j = (j-1)+1 by omega, sum_Icc_succ_top (by omega)]
        simp only [show j-1+1=j by omega]
      have hlow : (-1 : ℤ)^(j+1) * A237048 n j ≥ -1 := by
        unfold A237048
        split_ifs <;> simp
        all_goals rcases neg_one_pow_eq_or ℤ (j+1) with e | e <;> simp [e]
      have hle : 0 ≤ A249223 n j := by omega
      refine lt_of_le_of_ne hle ?_
      intro hz
      apply h ⟨j,h2,hu,hz.symm,?_⟩
      intro p hp
      obtain ⟨hp0,hp1⟩ := mem_Icc.mp hp
      exact ih p (by omega) (mem_Icc.mpr ⟨hp0,by omega⟩) hp0 (by omega)

private theorem active_band {n t : ℕ} (hn : 1 ≤ n) (ht : t < n) :
    ∃ p ∈ Icc 1 (rowLen n), height n (p+1) ≤ t ∧ t < height n p := by
  have hr := (cutoff n 1).2 (by omega)
  have hx : ∃ p, p ∈ Icc 1 (rowLen n) ∧ height n (p+1) ≤ t :=
    ⟨rowLen n, mem_Icc.mpr ⟨hr,le_rfl⟩, by rw [ht_after (by omega)]; omega⟩
  let p := Nat.find hx
  have hp := Nat.find_spec hx
  refine ⟨p,hp.1,hp.2,?_⟩
  by_contra! h
  by_cases h1 : p=1
  · rw [h1,ht_one hn] at h
    omega
  · have hpL := (mem_Icc.mp hp.1).1
    apply Nat.find_min hx (show p-1 < Nat.find hx by omega)
    refine ⟨mem_Icc.mpr ⟨by omega, (Nat.sub_le p 1).trans (mem_Icc.mp hp.1).2⟩,?_⟩
    simpa [show p-1+1=p by omega] using h

private theorem bd_zero {n t : ℕ} (h : n ≤ t) : bd n t = 0 := by
  apply le_antisymm _ (Nat.zero_le _)
  unfold bd
  apply Finset.sup_le
  intro p hp
  have hh : py n p ≤ t := (Nat.sub_le _ _).trans h
  simp [Nat.sub_eq_zero_of_le hh]

private theorem top {n : ℕ} (hn : 2 ≤ n) : bd n (n-1)=1 := by
  have hr := (cutoff n 1).2 (by omega)
  have h := delta_band (n := n) (p := 1) (t := n-1) (by omega) (by decide) hr
    (show height n 2 ≤ n-1 from by have := ht_lt hn (p := 2) le_rfl; omega)
    (by rw [ht_one (by omega)]; omega)
  rw [bd_zero le_rfl] at h
  have hW : A249223 n 1 = 1 := by simp [A249223,A237048]
  omega

private theorem first_finite (n : ℕ) : (firstPart n).Finite := by
  let M := (Icc 1 (2 * rowLen n)).sup (px n)
  apply (Set.finite_Icc (a := 0) (b := M)).prod
    (Set.finite_Icc (a := 0) (b := n)) |>.subset
  rintro ⟨i,j⟩ ⟨⟨⟨_,p,hp,_,_,hi,hj⟩,_⟩,_,_⟩
  exact ⟨⟨Nat.zero_le _, hi.trans (Finset.le_sup (f := px n) hp)⟩,
    ⟨Nat.zero_le _, hj.trans (Nat.sub_le _ _)⟩⟩

private theorem upper_lower_bound {n : ℕ} (hn : 2 ≤ n)
    (wide : ∀ t < n, bd (n-1) t < bd n t) :
    (∑ t ∈ range n, (bd n t - bd (n-1) t)) ≤ (firstPart n).ncard := by
  let lower := bd (n-1)
  let upper := bd n
  let rows : Finset (Σ _ : ℕ, ℕ) := (range n).sigma (fun t => Ioc (lower t) (upper t))
  let pt : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2, x.2+x.1)
  have he : Function.Injective pt := by
    rintro ⟨t,i⟩ ⟨u,j⟩ h
    change (i,i+t) = (j,j+u) at h
    obtain ⟨e₁,e₂⟩ := Prod.ext_iff.mp h
    change i=j at e₁
    change i+t=j+u at e₂
    have e₃ : t = u := by omega
    subst u
    subst j
    rfl
  have htL : lower (n-1) = 0 := bd_zero le_rfl
  have htU : upper (n-1) = 1 := top hn
  have hOrigin : (1,1+(n-1)) ∈ srs n := (srs_diagonal _ _ _).mpr (by
    change lower (n-1) < 1 ∧ 1 ≤ upper (n-1)
    omega)
  have hsub : pt '' (rows : Set (Σ _ : ℕ, ℕ)) ⊆ firstPart n := by
    rintro _ ⟨⟨t,i⟩,hi,rfl⟩
    obtain ⟨ht,hi⟩ := mem_sigma.mp hi
    obtain ⟨hlo,hup⟩ := mem_Ioc.mp hi
    change t ∈ range n at ht
    have htt : t ≤ n-1 := by have := mem_range.mp ht; omega
    have hreach := GridStripeComponent.upper_reachable
      (srs n) (n-1) 0 lower upper htL htU
      (fun t _ _ i => srs_diagonal n i t)
      (fun t _ ht => wide t (by omega))
      (fun t _ _ => ⟨(boundary_step (n-1) t).1,(boundary_step n t).2⟩)
      hOrigin t (Nat.zero_le _) htt i hlo hup
    have heq : 1 + (n-1) = n := by omega
    obtain ⟨hs,hr⟩ := hreach
    have hroot : ((1,n) : ℕ × ℕ) ∈ srs n := by simpa only [heq] using hOrigin
    refine ⟨hs,hroot,?_⟩
    have eqRoot : (⟨(1,1+(n-1)),hOrigin⟩ : srs n) = ⟨(1,n),hroot⟩ :=
      Subtype.ext (congrArg (fun y : ℕ => ((1 : ℕ),y)) heq)
    exact eqRoot ▸ hr
  have hc := Set.ncard_le_ncard hsub (first_finite n)
  rw [Set.ncard_image_of_injective _ he, Set.ncard_coe_finset, card_sigma] at hc
  simpa [lower,upper,rows,Nat.card_Ioc] using hc

private def signed (n p : ℕ) : ℤ := (-1 : ℤ)^(p+1) * A237048 n p

private theorem double_upper_sum {n : ℕ} (hn : 1 ≤ n)
    (wide : ∀ t < n, bd (n-1) t < bd n t) :
    (2 : ℤ) * (∑ t ∈ range n, (bd n t - bd (n-1) t) : ℕ) -
      A249223 n (rowLen n) =
    ∑ p ∈ Icc 1 (rowLen n), signed n p * (2 * (height n p : ℤ) - 1) := by
  have hsum : ((∑ t ∈ range n, (bd n t-bd (n-1) t) : ℕ) : ℤ) =
      ∑ p ∈ Icc 1 (rowLen n), signed n p * (height n p : ℤ) := by
    push_cast
    calc
      _ = ∑ t ∈ range n, ((bd n t : ℤ) - bd (n-1) t) := by
        apply sum_congr rfl
        intro t ht
        rw [Int.ofNat_sub (wide t (mem_range.mp ht)).le]
      _ = ∑ p ∈ Icc 1 (rowLen n), ∑ t ∈ range n,
            if t < height n p then signed n p else 0 := by
        rw [sum_comm]
        exact sum_congr rfl (fun t _ => delta_sum hn t)
      _ = _ := by
        apply sum_congr rfl
        intro p hp
        rw [← sum_filter]
        have hset : (range n).filter (fun t => t < height n p) = range (height n p) := by
          ext t
          simp only [mem_filter,mem_range]
          have h := ht_le (n := n) (mem_Icc.mp hp).1
          omega
        rw [hset, sum_const, card_range, nsmul_eq_mul, mul_comm]
  rw [hsum,A249223, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  unfold signed
  ring

private def oddDivs (n : ℕ) : Finset ℕ := n.divisors.filter (fun d => d % 2 = 1)
private def partner (n d : ℕ) : ℕ := 2 * (n/d)
private def labels (n : ℕ) : Finset ℕ :=
  (Icc 1 (rowLen n)).filter (fun p => A237048 n p = 1)

private theorem div_facts {n d : ℕ} (hd : d ∈ oddDivs n) :
    d ∣ n ∧ 0 < d ∧ d % 2 = 1 := by
  obtain ⟨hd,ho⟩ := mem_filter.mp hd
  exact ⟨Nat.dvd_of_mem_divisors hd, Nat.pos_of_mem_divisors hd, ho⟩

private theorem partner_prod {n d : ℕ} (hd : d ∣ n) :
    d * partner n d = 2*n := by
  unfold partner
  rw [← Nat.mul_assoc, Nat.mul_comm d 2, Nat.mul_assoc, Nat.mul_comm d (n/d),
    Nat.div_mul_cancel hd]

private theorem left_of_product {n p q : ℕ} (hp : 0 < p) (hr : p ≤ rowLen n)
    (heq : p*q = 2*n) : p < q := by
  have hh := (cutoff n p).mp hr
  have hlt : p*(p+1) ≤ p*q := heq.symm ▸ hh
  have := Nat.le_of_mul_le_mul_left hlt hp
  omega

private theorem label_of_pair {n p q : ℕ} (hp : 0 < p) (hpq : p < q)
    (hprod : p*q=2*n) (hpar : p%2 ≠ q%2) : p ∈ labels n := by
  have hr : p ≤ rowLen n := (cutoff n p).mpr (hprod ▸ Nat.mul_le_mul_left p (by omega))
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨hp,hr⟩,?_⟩
  by_cases ho : p%2=1
  · have hq : q=2*(q/2) := by omega
    have hh : p*(q/2)=n := by
      have hh' : p*q=2*(p*(q/2)) := by
        calc
          p*q = p*(2*(q/2)) := congrArg (p * ·) hq
          _ = _ := by ring
      omega
    have hd : p ∣ n := ⟨q/2,hh.symm⟩
    simp [A237048,ho,hd]
  · have hq : q=2*(q/2)+1 := by omega
    have hh : p*q = 2*(p*(q/2)) + 2*(p/2) := by
      calc
        p*q = p*(2*(q/2)+1) := congrArg (p * ·) hq
        _ = 2*(p*(q/2))+p := by ring
        _ = _ := by
          have : p=2*(p/2) := by omega
          omega
    have hd : p ∣ n-p/2 := ⟨q/2,by omega⟩
    simp [A237048,ho,hd]

private theorem paired_height {n p q : ℕ} (hp : 0 < p) (hpq : p < q)
    (hprod : p*q=2*n) (hpar : p%2 ≠ q%2) :
    2*(height n p : ℤ)-1 = (q : ℤ)-p := by
  have hr : p ≤ rowLen n := (mem_Icc.mp (mem_filter.mp
    (label_of_pair hp hpq hprod hpar)).1).2
  let z : ℤ := ((q:ℤ)-p+1)/2
  have hz : 2*z=(q:ℤ)-p+1 := by dsimp [z]; omega
  have hz0 : 0 ≤ z := by omega
  have hp0 : (0 : ℚ) < p := by positivity
  have hpp : (1 : ℚ) ≤ p := by exact_mod_cast hp
  have hpqR : (p : ℚ)*q = 2*(n : ℚ) := by exact_mod_cast hprod
  have hzR : (2 : ℚ)*z=(q : ℚ)-p+1 := by exact_mod_cast hz
  have he : (((n : ℚ)+1)/p - ((p : ℚ)+1)/2) = (z : ℚ)-1+1/p := by
    field_simp [hp0.ne']
    linear_combination -hpqR - (p : ℚ)*hzR
  have hceil : A235791 n p = z := by
    unfold A235791
    rw [he, Int.ceil_eq_iff]
    have h₁ : (0 : ℚ) < 1 / p := by positivity
    have h₂ : (1 : ℚ) / p ≤ 1 := (div_le_iff₀ hp0).2 (by simpa using hpp)
    exact ⟨by linarith,by linarith⟩
  simp only [height, show p ≠ 0 by omega, if_false, hr, if_true, hceil,
    Int.toNat_of_nonneg hz0]
  omega

private theorem pair_to_label {n d : ℕ} (hn : 0 < n) (hd : d ∈ oddDivs n) :
    min d (partner n d) ∈ labels n := by
  obtain ⟨hdn,hd0,ho⟩ := div_facts hd
  have hprod := partner_prod hdn
  have hE : partner n d % 2 = 0 := by simp [partner]
  have hE0 : 0 < partner n d := by
    by_contra! h
    simp [show partner n d = 0 by omega] at hprod
    omega
  rcases lt_or_gt_of_ne (show d ≠ partner n d by omega) with h | h
  · rw [min_eq_left h.le]
    exact label_of_pair hd0 h hprod (by omega)
  · rw [min_eq_right h.le]
    exact label_of_pair hE0 h (by rwa [mul_comm]) (by omega)

private theorem label_inj {n d e : ℕ} (hn : 0 < n) (hd : d ∈ oddDivs n)
    (he : e ∈ oddDivs n) (eq : min d (partner n d) = min e (partner n e)) : d=e := by
  obtain ⟨hdn,hd0,ho⟩ := div_facts hd
  obtain ⟨hen,he0,ho'⟩ := div_facts he
  have hE : ∀ a, partner n a % 2 = 0 := by intro a; simp [partner]
  have x := hE d
  have y := hE e
  by_cases h : d ≤ partner n d <;> by_cases k : e ≤ partner n e
  · simpa [min_eq_left h,min_eq_left k] using eq
  · rw [min_eq_left h,min_eq_right (by omega)] at eq
    omega
  · rw [min_eq_right (by omega),min_eq_left k] at eq
    omega
  · rw [min_eq_right (by omega),min_eq_right (by omega)] at eq
    have eq' : n/d=n/e := by unfold partner at eq; omega
    rw [← Nat.div_div_self hdn hn.ne', ← Nat.div_div_self hen hn.ne', eq']

private theorem label_onto {n p : ℕ} (hn : 0 < n) (hp : p ∈ labels n) :
    ∃ d ∈ oddDivs n, min d (partner n d) = p := by
  obtain ⟨hm,hmark⟩ := mem_filter.mp hp
  obtain ⟨hp0,hr⟩ := mem_Icc.mp hm
  by_cases ho : p%2=1
  · have hd : p ∣ n := by simpa [A237048,ho] using hmark
    have hprod := partner_prod hd
    refine ⟨p,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hn.ne'⟩,ho⟩,?_⟩
    exact min_eq_left (left_of_product hp0 hr hprod).le
  · have hd : p ∣ n-p/2 := by simpa [A237048,ho] using hmark
    let d := 2*((n-p/2)/p)+1
    have hq : p*((n-p/2)/p)=n-p/2 := by rw [mul_comm,Nat.div_mul_cancel hd]
    have hpn : p/2 ≤ n := by
      have hc := (cutoff n p).mp hr
      have hh : p+1 ≤ p*(p+1) := by
        simpa using Nat.mul_le_mul_right (p+1) (show 1 ≤ p by omega)
      omega
    have hp2 : 2*(p/2)=p := by omega
    have hprod : p*d=2*n := by
      dsimp [d]
      rw [mul_add,mul_one,← mul_assoc,mul_comm p 2,mul_assoc,hq,← hp2]
      omega
    have hhalf : (p/2)*d=n := by
      rw [← hp2, mul_assoc] at hprod
      omega
    have hdiv : d ∣ n := ⟨p/2,by rw [mul_comm,hhalf]⟩
    have hd0 : 0 < d := by dsimp [d]; omega
    have hpart : partner n d=p := by
      unfold partner
      rw [Nat.div_eq_of_eq_mul_left hd0 hhalf.symm,hp2]
    refine ⟨d,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv,hn.ne'⟩,by simp [d]⟩,?_⟩
    rw [hpart,min_eq_right (left_of_product hp0 hr hprod).le]

private theorem marker_sum {n : ℕ} (hn : 0 < n) :
    (∑ p ∈ Icc 1 (rowLen n), signed n p*(2*(height n p : ℤ)-1)) =
    ∑ d ∈ oddDivs n, ((partner n d : ℤ)-d) := by
  have hf : (∑ p ∈ labels n, signed n p*(2*(height n p : ℤ)-1)) =
      ∑ p ∈ Icc 1 (rowLen n), signed n p*(2*(height n p : ℤ)-1) := by
    unfold labels
    rw [sum_filter]
    apply sum_congr rfl
    intro p hp
    by_cases h : A237048 n p = 1
    · simp [h]
    · have h0 : A237048 n p = 0 := by unfold A237048 at *; split_ifs at * <;> omega
      simp [h0,signed]
  rw [← hf]
  symm
  apply Finset.sum_bij (fun d _ => min d (partner n d))
    (fun d hd => pair_to_label hn hd)
    (fun d hd e he eq => label_inj hn hd he eq)
    (fun p hp => by
      obtain ⟨d,hd,he⟩ := label_onto hn hp
      exact ⟨d,hd,he⟩)
  intro d hd
  obtain ⟨hdn,hd0,ho⟩ := div_facts hd
  have he0 : 0 < partner n d := by
    have := partner_prod hdn
    by_contra! h
    simp [show partner n d = 0 by omega] at this
    omega
  have hE : partner n d % 2 = 0 := by simp [partner]
  have hmark := (mem_filter.mp (pair_to_label hn hd)).2
  rcases lt_or_gt_of_ne (show d ≠ partner n d by omega) with h | h
  · rw [min_eq_left h.le] at hmark ⊢
    have hEven : Even (d+1) := ⟨(d+1)/2,by omega⟩
    rw [signed,hmark,hEven.neg_one_pow,one_mul,
      paired_height hd0 h (partner_prod hdn) (by omega)]
    simp
  · rw [min_eq_right h.le] at hmark ⊢
    have hOdd : Odd (partner n d+1) := Nat.odd_iff.mpr (by omega)
    rw [signed,hmark,hOdd.neg_one_pow,mul_one,
      paired_height he0 h (by rw [mul_comm]; exact partner_prod hdn) (by omega)]
    ring

private theorem divisor_pair_sum {n : ℕ} (hn : 0 < n) :
    (∑ d ∈ oddDivs n, ((partner n d : ℤ)-d)) = (ArithmeticFunction.sigma 1 n : ℤ) := by
  let V := n.divisors.filter (fun d => 2*d ∣ n)
  let T := n.divisors.filter (fun d => ¬ 2*d ∣ n)
  let E := n.divisors.filter (fun d => 2 ∣ d)
  let S : ℤ := ∑ d ∈ n.divisors, (d : ℤ)
  have hVE : (∑ d ∈ V, 2*(d : ℤ)) = ∑ d ∈ E, (d : ℤ) := by
    refine sum_bij (fun d _ => 2*d) ?_ ?_ ?_ (by intro d hd; simp)
    · intro d hd
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hn.ne'⟩,
        dvd_mul_right 2 d⟩
    · intro d _ e _ h
      omega
    · intro e he
      obtain ⟨he,⟨d,rfl⟩⟩ := mem_filter.mp he
      have h := Nat.dvd_of_mem_divisors he
      exact ⟨d,mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨(dvd_mul_left d 2).trans h,hn.ne'⟩,h⟩,rfl⟩
  have hVT : (∑ d ∈ V, (d : ℤ)) + ∑ d ∈ T, (d : ℤ) = S :=
    sum_filter_add_sum_filter_not _ _ _
  have hEO : (∑ d ∈ E, (d : ℤ)) + ∑ d ∈ oddDivs n, (d : ℤ) = S := by
    have hset : n.divisors.filter (fun d => ¬ 2 ∣ d) = oddDivs n := by
      ext d
      unfold oddDivs
      rw [mem_filter,mem_filter]
      have hp : (¬ 2 ∣ d) ↔ d % 2 = 1 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
      rw [hp]
    have hs := sum_filter_add_sum_filter_not n.divisors (fun d => 2 ∣ d) (fun d => (d : ℤ))
    rw [hset] at hs
    exact hs
  have hOT : (∑ d ∈ oddDivs n, (partner n d : ℤ)) = ∑ d ∈ T, 2*(d : ℤ) := by
    refine sum_bij (fun d _ => n/d) ?_ ?_ ?_ (by intro d hd; simp [partner])
    · intro d hd
      obtain ⟨hdn,hd0,ho⟩ := div_facts hd
      have hd' := Nat.div_dvd_of_dvd hdn
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd',hn.ne'⟩,?_⟩
      intro h
      have h2 : 2 ∣ n/(n/d) := (Nat.dvd_div_iff_mul_dvd hd').mpr (by simpa only [mul_comm] using h)
      rw [Nat.div_div_self hdn hn.ne'] at h2
      have := Nat.dvd_iff_mod_eq_zero.mp h2
      omega
    · intro d hd e he eq
      rw [← Nat.div_div_self (div_facts hd).1 hn.ne',
        ← Nat.div_div_self (div_facts he).1 hn.ne', eq]
    · intro e he
      obtain ⟨hd,hh⟩ := mem_filter.mp he
      have hdvd := Nat.dvd_of_mem_divisors hd
      have h2 : ¬ 2 ∣ n/e := fun h =>
        hh (by simpa only [mul_comm] using (Nat.dvd_div_iff_mul_dvd hdvd).mp h)
      refine ⟨n/e, mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨Nat.div_dvd_of_dvd hdvd,hn.ne'⟩,?_⟩,Nat.div_div_self hdvd hn.ne'⟩
      rw [Nat.dvd_iff_mod_eq_zero] at h2
      omega
  rw [← mul_sum] at hVE hOT
  rw [ArithmeticFunction.sigma_one_apply, Nat.cast_sum, sum_sub_distrib, hOT]
  change 2 * (∑ d ∈ T, (d : ℤ)) - (∑ d ∈ oddDivs n, (d : ℤ)) = S
  linarith

theorem upper_exceeds_half {n : ℕ} (hn : 2 ≤ n)
    (h : ¬ ∃ j, 2 ≤ j ∧ j ≤ rowLen n ∧ A249223 n j = 0 ∧
      ∀ p ∈ Icc 1 (j-1), 0 < A249223 n p) :
    ArithmeticFunction.sigma 1 n < 2*(firstPart n).ncard := by
  have hw := all_positive h
  have wide (t : ℕ) (ht : t < n) : bd (n-1) t < bd n t := by
    obtain ⟨p,hp,hlo,hhi⟩ := active_band (by omega) ht
    obtain ⟨hp0,hpr⟩ := mem_Icc.mp hp
    have he := delta_band (by omega : 1 ≤ n) hp0 hpr hlo hhi
    have hpos := hw p hp
    omega
  have harea := upper_lower_bound hn wide
  have hcalc := double_upper_sum (by omega : 1 ≤ n) wide
  rw [marker_sum (by omega), divisor_pair_sum (by omega)] at hcalc
  have hlast := hw (rowLen n) (mem_Icc.mpr
    ⟨(cutoff n 1).mpr (by omega), le_rfl⟩)
  omega

end A362809Upper

theorem OMA.solution : OMA.R_oeis_a362809_R1.H2 := by
  intro n hn he hcut harea
  have hge : 2 ≤ n := by omega
  have hlt := A362809Upper.upper_exceeds_half hge hcut
  omega
