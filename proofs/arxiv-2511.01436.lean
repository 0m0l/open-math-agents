import OMAStatements.S_arxiv_2511_01436

namespace XiongElim
def columnPowers : Fin 16 → ℕ × ℕ × ℕ :=
  ![(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(0,2,0),(0,3,0),(1,0,0),
    (1,0,1),(1,1,0),(1,1,1),(1,2,0),(2,0,0),(2,0,1),(2,1,0),(3,0,0)]

def rawPairs : Fin 16 → List (Fin 16 × Fin 16) := ![
  [(0,0)],
  [(0,1),(1,0)],
  [(0,2),(1,1),(2,0)],
  [(0,3),(3,0)],
  [(0,4),(1,3),(3,1),(4,0)],
  [(0,5),(3,3),(5,0)],
  [(0,6),(3,5),(5,3),(6,0)],
  [(0,7),(7,0)],
  [(0,8),(1,7),(7,1),(8,0)],
  [(0,9),(3,7),(7,3),(9,0)],
  [(0,10),(1,9),(3,8),(4,7),(7,4),(8,3),(9,1),(10,0)],
  [(0,11),(3,9),(5,7),(7,5),(9,3),(11,0)],
  [(0,12),(7,7),(12,0)],
  [(0,13),(1,12),(7,8),(8,7),(12,1),(13,0)],
  [(0,14),(3,12),(7,9),(9,7),(12,3),(14,0)],
  [(0,15),(7,12),(12,7),(15,0)]]

private def selectPairs (k : Fin 16) : List (Fin 16 × Fin 16) :=
  (List.finRange 16).flatMap fun i =>
    ((List.finRange 16).filter (fun j => decide (columnPowers i + columnPowers j = columnPowers k))).map fun j => (i,j)

private theorem selectPairs_mem (i j k : Fin 16) :
    (i,j) ∈ selectPairs k ↔ columnPowers i + columnPowers j = columnPowers k := by
  simp [selectPairs,List.mem_flatMap,List.mem_map,List.mem_filter]

private def pairTable : {_u : Unit // (∀ k, (rawPairs k).Nodup) ∧
    ∀ i j k, (i,j) ∈ rawPairs k ↔ columnPowers i + columnPowers j = columnPowers k} := by
  have eq : ∀ k, rawPairs k = selectPairs k := by intro k; fin_cases k <;> decide +kernel
  exact ⟨(),by decide +kernel,fun i j k => (eq k) ▸ selectPairs_mem i j k⟩
end XiongElim

noncomputable section

namespace XiongBernoulli

def ModEqP (p : ℕ) (q : ℚ) (r : ZMod p) : Prop :=
  ∃ a b : ℤ, ¬ (p : ℤ) ∣ b ∧ q = (a : ℚ) / b ∧ (a : ZMod p) = b * r

variable {p : ℕ} [Fact p.Prime] {x y : ℚ} {r s : ZMod p}

private theorem den_ok {b : ℤ} (hb : ¬ (p : ℤ) ∣ b) : (b : ZMod p) ≠ 0 :=
  mt (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb

omit [Fact p.Prime] in
private theorem den_rat {b : ℤ} (hb : ¬ (p : ℤ) ∣ b) : (b : ℚ) ≠ 0 := by
  exact_mod_cast (fun h => hb (h ▸ dvd_zero _) : b ≠ 0)

theorem ModEqP.unique (h : ModEqP p x r) (h' : ModEqP p x s) : r = s := by
  obtain ⟨a,b,hb,rfl,ha⟩ := h
  obtain ⟨c,d,hd,he,hc⟩ := h'
  have hz : a * d = c * b := by exact_mod_cast (div_eq_div_iff (den_rat hb) (den_rat hd)).mp he
  have hm : (a : ZMod p)*d = c*b := by exact_mod_cast congrArg (Int.castRingHom (ZMod p)) hz
  rw [ha,hc] at hm
  exact mul_left_cancel₀ (mul_ne_zero (den_ok hb) (den_ok hd)) (by linear_combination hm : (b : ZMod p) * d * r = b * d * s)

theorem ModEqP.intCast (a : ℤ) : ModEqP p a (a : ZMod p) :=
  ⟨a, 1, by exact_mod_cast (Fact.out : p.Prime).not_dvd_one, by simp, by simp⟩

private theorem den_mul {b d : ℤ} (hb : ¬ (p : ℤ) ∣ b) (hd : ¬ (p : ℤ) ∣ d) :
    ¬ (p : ℤ) ∣ b * d := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul]
  exact mul_ne_zero (den_ok hb) (den_ok hd)

theorem ModEqP.add (h : ModEqP p x r) (h' : ModEqP p y s) : ModEqP p (x+y) (r+s) := by
  obtain ⟨a,b,hb,rfl,ha⟩ := h
  obtain ⟨c,d,hd,rfl,hc⟩ := h'
  refine ⟨a*d+c*b,b*d,den_mul hb hd,?_,?_⟩
  · push_cast
    field_simp [den_rat hb, den_rat hd]
  · push_cast
    rw [ha,hc]
    ring

theorem ModEqP.neg (h : ModEqP p x r) : ModEqP p (-x) (-r) := by
  obtain ⟨a,b,hb,rfl,ha⟩ := h
  exact ⟨-a,b,hb,by simp [neg_div],by simp [ha]⟩

theorem ModEqP.sub (h : ModEqP p x r) (h' : ModEqP p y s) : ModEqP p (x-y) (r-s) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem ModEqP.mul (h : ModEqP p x r) (h' : ModEqP p y s) : ModEqP p (x*y) (r*s) := by
  obtain ⟨a,b,hb,rfl,ha⟩ := h
  obtain ⟨c,d,hd,rfl,hc⟩ := h'
  exact ⟨a*c,b*d,den_mul hb hd,by push_cast; ring,by push_cast; rw [ha,hc]; ring⟩

theorem ModEqP.inv (h : ModEqP p x r) (hr : r ≠ 0) : ModEqP p x⁻¹ r⁻¹ := by
  obtain ⟨a,b,hb,rfl,ha⟩ := h
  refine ⟨b,a,?_,by simp,?_⟩
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,ha]
    exact mul_ne_zero (den_ok hb) hr
  · simp [ha,hr]

theorem ModEqP.div (h : ModEqP p x r) (h' : ModEqP p y s) (hs : s ≠ 0) :
    ModEqP p (x/y) (r/s) := by simpa [div_eq_mul_inv] using h.mul (h'.inv hs)

theorem ModEqP.ne_zero (h : ModEqP p x r) (hr : r ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact hr (h.unique (by simpa using ModEqP.intCast (p := p) 0))

theorem ModEqP.dvd_num (h : ModEqP p x 0) :
    ∃ a b : ℤ, ¬ (p : ℤ) ∣ b ∧ x = (a : ℚ)/b ∧ (p : ℤ) ∣ a := by
  obtain ⟨a,b,hb,hx,ha⟩ := h
  exact ⟨a,b,hb,hx,(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp (by simpa using ha)⟩

def lamQ (k : ℕ) : ℚ := -(4 * (k : ℚ)) / bernoulli (2 * k)

def voronoiSum (p g e : ℕ) : ZMod p :=
  ∑ u ∈ Finset.Ico 1 p, (((g * u) / p : ℕ) : ZMod p) * ((g * u : ZMod p) ^ (e-1))
def voronoiNat (p g e : ℕ) := ((List.range' 1 (p-1)).map fun u =>
  (g*u/p) * (g*u)^(e-1)).sum

theorem voronoiNat_eq (p g e : ℕ) : (voronoiNat p g e : ZMod p) = voronoiSum p g e := by
  unfold voronoiNat voronoiSum
  rw [Nat.cast_list_sum]
  simp only [List.map_map,Function.comp_def,Nat.cast_mul,Nat.cast_pow]
  rfl

theorem ModEqP.natCast (a : ℕ) : ModEqP p a (a : ZMod p) := by
  simpa only [Int.cast_natCast] using ModEqP.intCast (p := p) (a : ℤ)

theorem ModEqP.sum {ι : Type*} (S : Finset ι) (f : ι → ℚ) (g : ι → ZMod p)
    (h : ∀ i ∈ S, ModEqP p (f i) (g i)) : ModEqP p (S.sum f) (S.sum g) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using ModEqP.intCast (p := p) 0
  | insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

private theorem pow_div_zero {m a : ℕ} (ha : 0 < a) (hv : padicValNat p a < m) :
    ModEqP p ((p : ℚ)^m/a) 0 := by
  let v := padicValNat p a
  obtain ⟨b,hb⟩ : p^v ∣ a := pow_padicValNat_dvd
  have hn : ¬ p ∣ b := by
    rintro ⟨c,hc⟩
    exact pow_succ_padicValNat_not_dvd (p := p) ha.ne' ⟨c,by simpa [v,pow_succ,mul_assoc,hc] using hb⟩
  have he : m = v + ((m-v-1)+1) := by dsimp [v]; omega
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨(p : ℤ)^((m-v-1)+1),(b : ℤ),by exact_mod_cast hn,?_,?_⟩
  · conv_lhs => rw [he,hb,pow_add,Nat.cast_mul,Nat.cast_pow]
    push_cast
    field_simp [hp0]
  · simp

omit [Fact p.Prime] in
private theorem val_le_of_lt_pow {a n : ℕ} (ha : 0 < a) (h : a < p^(n+1)) :
    padicValNat p a ≤ n := by
  by_contra! h'
  have := Nat.le_of_dvd ha ((pow_dvd_pow p h').trans (pow_padicValNat_dvd (p := p) (n := a)))
  exact (not_lt_of_ge this h).elim

private theorem linear_bound (a p : ℕ) (hp : a < p) (ha : 0 < a) (n : ℕ) : n+a < p^(n+1) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ]
    have hpos : 0 < p^(n+1) := Nat.pow_pos (by omega)
    nlinarith

/-- Dividing the binomial expansion by the exponent changes the denominator of its
higher terms to the term index. This remains valid when the prime divides the exponent. -/
private noncomputable def verified_taylor_step (hp : 2 < p) (m : ℕ) (z Q : ℤ) : PLift (ModEqP p (((((z : ℚ)+p*Q)^(m+1)-z^(m+1))/((m+1 : ℕ)* (p : ℚ))))
      ((Q : ZMod p)*z^m)) := ⟨by
  let T (i : ℕ) : ℚ := ((p : ℚ)*Q)^i * z^(m+1-i) * (m+1).choose i
  have hsum : ((z : ℚ)+p*Q)^(m+1) = ∑ i ∈ Finset.range (m+2), T i := by
    rw [add_comm,add_pow]
  have hD : ((m+1 : ℕ) : ℚ)*(p : ℚ) ≠ 0 := by positivity
  have hsplit : (((z : ℚ)+p*Q)^(m+1)-z^(m+1))/((m+1 : ℕ)*(p : ℚ)) =
      (Q : ℚ)*z^m + ∑ j ∈ Finset.range m, T (j+2)/((m+1 : ℕ)*(p : ℚ)) := by
    rw [hsum,Finset.sum_range_succ',Finset.sum_range_succ',← Finset.sum_div]
    simp [T]
    field_simp
    ring
  rw [hsplit]
  convert (ModEqP.intCast (p := p) (Q*z^m)).add
    (ModEqP.sum (Finset.range m) (fun j => T (j+2)/((m+1 : ℕ)*(p : ℚ))) (fun _ => 0) ?_) using 1
  · push_cast; rfl
  · simp
  intro j _
  have hv := val_le_of_lt_pow (p := p) (by omega : 0 < j+2) (linear_bound 2 p hp (by decide) j)
  have hc : ((m+1 : ℕ) : ℚ) * m.choose (j+1) = ((m+1).choose (j+2) : ℚ)*(j+2 : ℕ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq m (j+1)
  have hterm := (pow_div_zero (p := p) (m := j+1) (a := j+2) (by omega) (by omega)).mul
    (ModEqP.intCast (p := p) (Q^(j+2)*z^(m+1-(j+2))*(m.choose (j+1) : ℤ)))
  convert hterm using 1
  · dsimp [T]
    push_cast at hc ⊢
    field_simp
    rw [mul_pow,pow_succ (p : ℚ) (j+1)]
    linear_combination (p : ℚ)^(j+1) * Q^(j+2) * z^(m-(j+1)) * (p : ℚ) * hc.symm
  · simp⟩

private theorem taylor_step (hp : 2 < p) (m : ℕ) (z Q : ℤ) :
    ModEqP p (((((z : ℚ)+p*Q)^(m+1)-z^(m+1))/((m+1 : ℕ)* (p : ℚ))))
      ((Q : ZMod p)*z^m) :=
  (verified_taylor_step hp m z Q).down

private theorem residue_pow {a n m : ℕ} (ha : (a : ZMod p) ≠ 0) (he : n ≡ m [MOD p-1]) :
    (a : ZMod p)^n = (a : ZMod p)^m := by
  rw [← pow_mod_orderOf,← pow_mod_orderOf (a : ZMod p) m]
  exact congrArg _ (he.of_dvd (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha)))

private theorem fermat_dvd (q : ℕ) (hq : 0 < q) (hqp : q < p) :
    (p : ℤ) ∣ (q : ℤ)^(p-1)-1 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  have hn := mt (ZMod.natCast_eq_zero_iff q p).mp (Nat.not_dvd_of_pos_of_lt hq hqp)
  simp [ZMod.pow_card_sub_one_eq_one hn]

theorem pow_binomial_perturbation {q t : ℕ} (hp : 2 < p) (hq : 0 < q) (hqp : q < p) (ht : 0 < t) :
    let L := 1+padicValNat p t
    let Q := ((q : ℤ)^(p-1)-1)/p
    (p : ℤ) ∣ ((q : ℤ)^(p-1)-1) ∧
    ((q : ℤ)^(t*(p-1)) : ZMod (p^(L+1))) =
      1+((p : ZMod (p^(L+1)))*t)*(Q : ZMod (p^(L+1))) := by
  intro L Q
  have hf := fermat_dvd (p := p) q hq hqp
  refine ⟨hf,?_⟩
  have hQ : (p : ℤ)*Q = (q : ℤ)^(p-1)-1 := Int.mul_ediv_cancel' hf
  let A := (q : ℤ)^(t*(p-1))-1-(p : ℤ)*t*Q
  have hn : (t-1)+1=t := by omega
  have herr := (taylor_step hp (t-1) 1 Q).sub (ModEqP.intCast Q)
  have he : ModEqP p ((A : ℚ)/((t : ℚ)*p)) 0 := by
    have heq : (1 : ℚ)+p*Q = (q : ℚ)^(p-1) := by
      have hh : (p : ℚ)*Q = (q : ℚ)^(p-1)-1 := by exact_mod_cast hQ
      linarith
    convert herr using 1
    · simp only [Int.cast_one,hn,one_pow,heq,← pow_mul]
      dsimp [A]
      push_cast
      rw [Nat.mul_comm t (p-1)]
      field_simp
    · simp
  obtain ⟨a,b,hb,hab,c,hc⟩ := he.dvd_num
  have htp : (t : ℚ)*(p : ℚ) ≠ 0 := by positivity
  have hcross : A*b = a*((t : ℤ)*p) := by exact_mod_cast (div_eq_div_iff htp (den_rat hb)).mp hab
  obtain ⟨s,hs⟩ : p^padicValNat p t ∣ t := pow_padicValNat_dvd
  have hsi : (t : ℤ) = (p : ℤ)^padicValNat p t*s := by exact_mod_cast hs
  have hd : (p : ℤ)^(L+1) ∣ A*b := by
    refine ⟨c*s,?_⟩
    rw [hcross,hc,hsi]
    dsimp [L]
    rw [pow_succ,pow_add,pow_one]
    ring
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hA := ((hprime.coprime_iff_not_dvd.mpr hb).pow_left).dvd_of_dvd_mul_right hd
  have hz : (A : ZMod (p^(L+1))) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast hA)
  dsimp [A] at hz
  push_cast at hz ⊢
  linear_combination hz

theorem sigma_perturbation {i k0 t : ℕ} (hp : 2 < p) (hi : i < p) (hk0 : 0 < k0) (ht : 0 < t) :
    let k := k0 + ((p-1)/2)*t
    let L := 1+padicValNat p t
    let Y := ((ArithmeticFunction.sigma (2*k0-1+(p-1)) i : ℤ) - ArithmeticFunction.sigma (2*k0-1) i)/p
    (((ArithmeticFunction.sigma (2*k-1) i : ℤ) - ArithmeticFunction.sigma (2*k0-1) i : ℤ) : ZMod (p^(L+1))) =
      ((p : ZMod (p^(L+1)))*t)*(Y : ZMod (p^(L+1))) := by
  intro k L Y
  let e := 2*k0-1
  let Δ := (ArithmeticFunction.sigma (e+(p-1)) i : ℤ) - ArithmeticFunction.sigma e i
  have hpar := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hk : 2*k-1 = e+t*(p-1) := by
    have hh : 2*((p-1)/2)=p-1 := by obtain ⟨v,hv⟩ := hpar; omega
    dsimp [k,e]
    rw [Nat.mul_add,← Nat.mul_assoc,hh,Nat.mul_comm (p-1) t]
    omega
  have hdelta : Δ = ∑ q ∈ i.divisors, (q : ℤ)^e*((q : ℤ)^(p-1)-1) := by
    simp [Δ,ArithmeticFunction.sigma_apply,pow_add,mul_sub,Finset.sum_sub_distrib]
  have hdiv : (p : ℤ) ∣ Δ := by
    rw [hdelta]
    exact Finset.dvd_sum fun q hq => dvd_mul_of_dvd_right
      (fermat_dvd q (Nat.pos_of_mem_divisors hq) ((Nat.divisor_le hq).trans_lt hi)) _
  have hY : (p : ℤ)*Y = Δ := Int.mul_ediv_cancel' hdiv
  have hYZ : (p : ZMod (p^(L+1)))*(Y : ZMod (p^(L+1))) = (Δ : ZMod (p^(L+1))) := by
    simpa only [Int.cast_mul,Int.cast_natCast] using congrArg (fun z : ℤ => (z : ZMod (p^(L+1)))) hY
  rw [mul_right_comm, hYZ,hdelta,hk]
  change ((↑(ArithmeticFunction.sigma (e+t*(p-1)) i) - ↑(ArithmeticFunction.sigma e i) : ℤ) : ZMod (p^(L+1))) = _
  simp only [ArithmeticFunction.sigma_apply,Int.cast_sub,Int.cast_natCast,Nat.cast_sum,Nat.cast_pow,
    Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_one,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  have ⟨hf,hm⟩ := pow_binomial_perturbation hp (Nat.pos_of_mem_divisors hq) ((Nat.divisor_le hq).trans_lt hi) ht
  let Q := ((q : ℤ)^(p-1)-1)/p
  have hQ : (p : ZMod (p^(L+1))) * (Q : ZMod (p^(L+1))) = (q : ZMod (p^(L+1)))^(p-1)-1 := by
    simpa only [Int.cast_mul,Int.cast_natCast,Int.cast_sub,Int.cast_pow,Int.cast_one,Q] using
      congrArg (fun z : ℤ => (z : ZMod (p^(L+1)))) (Int.mul_ediv_cancel' hf)
  push_cast at hm
  change (q : ZMod (p^(L+1)))^(e+t*(p-1)) - (q : ZMod (p^(L+1)))^e = _
  rw [pow_add (q : ZMod (p^(L+1))) e,hm,← hQ]
  dsimp [Q]
  ring

private theorem pow_remainder (n : ℕ) (x h : ℤ) :
    ∃ c : ℤ, (x+h)^(n+1) = x^(n+1) + (n+1 : ℕ)*x^n*h + h^2*c := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨(n+1 : ℕ)*x^n + c*(x+h),?_⟩
    rw [pow_succ (x+h),hc]
    push_cast
    ring

private theorem sum_blocks {R : Type*} [AddCommMonoid R] (a b : ℕ) (f : ℕ → R) :
    (∑ j ∈ Finset.range (a*b), f j) = ∑ h ∈ Finset.range a, ∑ i ∈ Finset.range b, f (i+b*h) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih,Finset.sum_range_succ]
    simp [Nat.add_comm,Nat.mul_comm]

def powerSum (n P : ℕ) : ℤ := ∑ u ∈ Finset.range P, (u : ℤ)^n

/-- Expand in blocks. The quadratic remainder vanishes at the next precision,
and the linear terms cancel because the prime divides the sum of the block indices. -/
private theorem powerSum_step {n : ℕ} (hn : 0 < n) (hp : 2 < p) (m : ℕ) :
    (p : ℤ)^(m+2) ∣ powerSum n (p^(m+2)) - (p : ℤ)*powerSum n (p^(m+1)) := by
  let B := p^(m+1)
  let N := p^(m+2)
  have hn' : n-1+1=n := by omega
  have hb : p*B=N := (pow_succ' p (m+1)).symm
  have hz : (B : ZMod N)^2 = 0 := by
    rw [← Nat.cast_pow]
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    exact (show N ∣ B^2 by dsimp [N,B]; rw [← pow_mul]; exact pow_dvd_pow _ (by omega))
  have hlin (i h : ℕ) :
      ((i+B*h : ℕ) : ZMod N)^n = (i : ZMod N)^n + ((n : ZMod N)*(i : ZMod N)^(n-1))*((B : ZMod N)*h) := by
    obtain ⟨c,hc⟩ := pow_remainder (n-1) i ((B : ℤ)*h)
    rw [hn'] at hc
    have hh := congrArg (fun z : ℤ => (z : ZMod N)) hc
    push_cast at hh hz ⊢
    simpa [mul_pow,hz] using hh
  have hhalf : p ∣ ∑ h ∈ Finset.range p, h := by
    have h := Finset.sum_range_id_mul_two p
    have hd : p ∣ (∑ h ∈ Finset.range p, h)*2 := h ▸ dvd_mul_right p _
    exact ((Fact.out : p.Prime).dvd_mul.mp hd).resolve_right (Nat.not_dvd_of_pos_of_lt (by decide) hp)
  have hz' : (B : ZMod N) * ∑ h ∈ Finset.range p, (h : ZMod N) = 0 := by
    rw [← Nat.cast_sum,← Nat.cast_mul]
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    rw [← hb,Nat.mul_comm p B]
    exact Nat.mul_dvd_mul_left B hhalf
  have hs : ((powerSum n N : ℤ) : ZMod N) = (p : ZMod N)*((powerSum n B : ℤ) : ZMod N) := by
    simp only [powerSum,Int.cast_sum,Int.cast_pow,Int.cast_natCast]
    rw [show Finset.range N = Finset.range (p*B) from congrArg Finset.range hb.symm,sum_blocks,Finset.sum_comm]
    simp only [hlin,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
      ← Finset.mul_sum,hz',mul_zero,add_zero]
  have hcast : ((powerSum n N-(p : ℤ)*powerSum n B : ℤ) : ZMod N) = 0 := by
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,sub_eq_zero] using hs
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast

theorem powerSum_prime_power {n : ℕ} (hn : 0 < n) (hp : 2 < p) (m : ℕ) :
    (p : ℤ)^(m+1) ∣ powerSum n (p^(m+1)) - (p : ℤ)^m*powerSum n p := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨a,ha⟩ := powerSum_step hn hp m
    obtain ⟨b,hb⟩ := ih
    refine ⟨a+b,?_⟩
    linear_combination ha + (p : ℤ)*hb

/-- Choose one exponent large enough for every lower Faulhaber coefficient and for
subsequent division by the exponent of the power sum. -/
private theorem high_faulhaber (n : ℕ) (hn : 0 < n) :
    ∃ m : ℕ, 2 ≤ m ∧ padicValNat p n < m ∧
      ModEqP p (((powerSum n (p^m) : ℤ) : ℚ)/((n : ℚ)*p^m)-bernoulli n/n) 0 := by
  let C (i : ℕ) := bernoulli i * (n+1).choose i / ((n+1 : ℕ)*(n : ℚ))
  let m := (Finset.range n).sup (fun i => padicValNat p (C i).den) + padicValNat p n + 2
  have hm : padicValNat p n < m := by dsimp [m]; omega
  refine ⟨m,by dsimp [m]; omega,hm,?_⟩
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  have hsum : ((powerSum n (p^m) : ℤ) : ℚ)/((n : ℚ)*p^m)-bernoulli n/n =
      ∑ i ∈ Finset.range n, C i*((p : ℚ)^m)^(n-i) := by
    simp only [powerSum,Int.cast_sum,Int.cast_pow,Int.cast_natCast,sum_range_pow,Finset.sum_range_succ,Nat.cast_pow,
      show n+1-n=1 by omega,Nat.choose_succ_self_right,pow_one,Nat.cast_add,Nat.cast_one]
    rw [add_div,Finset.sum_div]
    have hlast : bernoulli n * (↑n+1) * (p : ℚ)^m / (↑n+1) / (↑n*↑p^m) = bernoulli n/n := by field_simp
    rw [hlast,add_sub_cancel_right]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [show n+1-i=n-i+1 by omega,pow_succ]
    dsimp [C]; push_cast; field_simp
  rw [hsum]
  convert ModEqP.sum (p := p) (Finset.range n) _ (fun _ => 0) ?_ using 1
  · simp
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hd : padicValNat p (C i).den < m := by
    have hh := Finset.le_sup (f := fun j => padicValNat p (C j).den) hi
    dsimp [m]; omega
  have he : padicValNat p (C i).den < m*(n-i) := by
    have := Nat.mul_le_mul_left m (by omega : 1 ≤ n-i)
    omega
  have h := (pow_div_zero (p := p) (C i).den_pos he).mul (ModEqP.intCast (C i).num)
  convert h using 1
  · rw [← pow_mul]
    conv_lhs => lhs; rw [← Rat.num_div_den (C i)]
    ring
  · simp

private theorem affine_perm {R : Type*} [AddCommMonoid R] (D g c : ℕ) [NeZero D]
    (hg : IsUnit (g : ZMod D)) (f : ℕ → R) :
    (∑ v ∈ Finset.range D, f ((g*v+c)%D)) = ∑ v ∈ Finset.range D, f v := by
  let G := (g : ZMod D)
  apply Finset.sum_bij' (fun v _ => (g*v+c)%D) (fun u _ => (G⁻¹*((u : ZMod D)-c)).val)
  · intro _ _; exact Finset.mem_range.mpr (Nat.mod_lt _ (NeZero.pos _))
  · intro _ _; exact Finset.mem_range.mpr (ZMod.val_lt _)
  · intro v hv
    simp only [ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul,add_sub_cancel_right,G,← mul_assoc,
      ZMod.inv_mul_of_unit _ hg,one_mul,ZMod.val_natCast_of_lt (Finset.mem_range.mp hv)]
  · intro u hu
    have hh : ((g*(G⁻¹*((u : ZMod D)-c)).val+c : ℕ) : ZMod D) = (u : ZMod D) := by
      simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,G,← mul_assoc,ZMod.mul_inv_of_unit _ hg,
        one_mul,sub_add_cancel]
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (Finset.mem_range.mp hu)] using congrArg ZMod.val hh
  · intro _ _; rfl

/-- Translation permutes the remainders. Summing dividend equals divisor times
quotient plus remainder then gives the exact change in the sum of quotients. -/
private theorem floor_shift (D g c : ℕ) [NeZero D] (hg : IsUnit (g : ZMod D)) :
    (∑ v ∈ Finset.range D, (g*v+c)/D) = (∑ v ∈ Finset.range D, (g*v)/D)+c := by
  have H (a : ℕ) := Finset.sum_congr (s₁ := Finset.range D) rfl (fun v _ => Nat.mod_add_div (g*v+a) D)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at H
  have h (a : ℕ) := affine_perm D g a hg id
  simp only [id_eq] at h
  have h1 := H c
  have h0 := H 0
  rw [h] at h1 h0
  simp only [Nat.cast_id] at h1
  simp only [add_zero,mul_zero] at h0
  apply Nat.eq_of_mul_eq_mul_left (NeZero.pos D)
  rw [Nat.mul_add]
  omega

private theorem odd_power_sum (g n : ℕ) (hn : Odd n) (hp : 2 < p) :
    (∑ u ∈ Finset.range p, ((g*u : ℕ) : ZMod p)^n) = 0 := by
  have hunit : IsUnit ((p-1 : ℕ) : ZMod p) := by
    rw [Nat.cast_sub (by omega : 1 ≤ p)]
    simp
  have h := affine_perm p (p-1) 0 hunit (fun u => ((g*u : ℕ) : ZMod p)^n)
  simp only [add_zero,Nat.cast_mul,ZMod.natCast_mod,Nat.cast_sub (by omega : 1 ≤ p),ZMod.natCast_self,
    Nat.cast_one,zero_sub,neg_one_mul,mul_neg,hn.neg_pow,Finset.sum_neg_distrib] at h
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) hp)
  simp only [Nat.cast_mul]
  apply (mul_eq_zero.mp ?_).resolve_left h2
  linear_combination -h

/-- Write each index as a residue plus a multiple of the prime. The constant part
of the inner floor sum disappears against the odd power sum. -/
private theorem voronoi_refine {g : ℕ} (hg : 0 < g) (hgp : g<p) (hp : 2<p) (a e : ℕ) (ho : Odd (e-1)) :
    (∑ j ∈ Finset.range (p^(a+1)), ((g*j/(p^(a+1)) : ℕ) : ZMod p)*((g*j : ℕ) : ZMod p)^(e-1)) =
      voronoiSum p g e := by
  let D := p^a
  have hD : 0 < D := Nat.pow_pos (Fact.out : p.Prime).pos
  have : NeZero D := ⟨hD.ne'⟩
  have hcop := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hg hgp)).symm
  have hunit : IsUnit (g : ZMod D) := (ZMod.isUnit_iff_coprime _ _).mpr (hcop.pow_right a)
  have heq : p^(a+1) = D*p := pow_succ _ _
  rw [heq,sum_blocks,Finset.sum_comm]
  have H (u : ℕ) : (∑ v ∈ Finset.range D, ((g*(u+p*v)/(D*p) : ℕ) : ZMod p)*
      ((g*(u+p*v) : ℕ) : ZMod p)^(e-1)) =
      (((∑ v ∈ Finset.range D, g*v/D : ℕ) : ZMod p)+(g*u/p : ℕ))*((g*u : ℕ) : ZMod p)^(e-1) := by
    have hid (v : ℕ) : g*(u+p*v)/(D*p) = (g*v+g*u/p)/D := by
      rw [Nat.mul_comm D p,← Nat.div_div_eq_div_mul,show g*(u+p*v)=g*u+p*(g*v) by ring,
        Nat.add_mul_div_left _ _ (by omega),Nat.add_comm (g*u/p)]
    simp only [hid,Nat.cast_mul,Nat.cast_add,ZMod.natCast_self,zero_mul,add_zero,← Finset.sum_mul,← Nat.cast_sum,
      floor_shift D g (g*u/p) hunit]
  simp_rw [H,add_mul]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,odd_power_sum g (e-1) ho hp,mul_zero,zero_add,
    Finset.sum_range_eq_add_Ico _ (by omega : 0<p)]
  simp [voronoiSum]

private theorem scaled_bernoulli_dvd {k : ℕ} (hp : 2 < p) (hk : k > 0) (hd : p-1 ∣ 2*k) :
    ModEqP p ((p : ℚ)*bernoulli (2*k)) (-1) := by
  let n := 2*k
  have hn : n > 0 := by dsimp [n]; omega
  obtain ⟨m,hm,_,herr⟩ := high_faulhaber (p := p) n hn
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨b,hb⟩ := powerSum_prime_power hn hp a
  have hbase : ((powerSum n p : ℤ) : ZMod p) = -1 := by
    simp only [powerSum,Int.cast_sum,Int.cast_pow,Int.cast_natCast]
    rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < p)]
    have hall (u : ℕ) (hu : u ∈ Finset.Ico 1 p) : (u : ZMod p)^n = 1 := by
      have hh := Finset.mem_Ico.mp hu
      have hunit := mt (ZMod.natCast_eq_zero_iff u p).mp (Nat.not_dvd_of_pos_of_lt hh.1 hh.2)
      obtain ⟨s,hs⟩ := hd
      simp [n,hs,pow_mul,ZMod.pow_card_sub_one_eq_one hunit]
    rw [Finset.sum_congr rfl hall]
    simp [hn.ne',Nat.cast_sub (by omega : 1 ≤ p)]
  have he := ((ModEqP.intCast (p := p) (powerSum n p)).add
    ((ModEqP.natCast p).mul (ModEqP.intCast b))).sub
    (((ModEqP.natCast p).mul (ModEqP.natCast n)).mul herr)
  convert he using 1
  · have hh : ((powerSum n (p^(a+1)) : ℤ) : ℚ) - (p : ℚ)^a * (powerSum n p : ℤ) = (p : ℚ)^(a+1)*b := by
      exact_mod_cast hb
    change (p : ℚ)*bernoulli n = _
    field_simp [show (p : ℚ) ≠ 0 by exact_mod_cast (Fact.out : p.Prime).ne_zero,
      show (n : ℚ) ≠ 0 by positivity]
    simp only [Nat.succ_eq_add_one] at *
    linear_combination (p : ℚ)*hh
  · simp [hbase]

theorem lambda_mod_p_of_dvd {k : ℕ} (hp : 2 < p) (hk : 0 < k) (hd : (p-1) ∣ (2*k)) :
    bernoulli (2*k) ≠ 0 ∧ ModEqP p (lamQ k) 0 := by
  have h := scaled_bernoulli_dvd hp hk hd
  have hn := h.ne_zero (by simp)
  have hb : bernoulli (2*k) ≠ 0 := right_ne_zero_of_mul hn
  refine ⟨hb,?_⟩
  have hv := ((ModEqP.natCast (p := p) (4*k)).neg.mul (ModEqP.natCast p)).div h (by simp)
  convert hv using 1
  · unfold lamQ
    push_cast
    field_simp [hb,(by exact_mod_cast (Fact.out : p.Prime).ne_zero : (p : ℚ) ≠ 0)]
  · simp

private noncomputable def verified_bernoulli_div_two_k_mod_p {g k k0 : ℕ} (hg : 0 < g) (hgp : g < p)
    (hk : 0 < k) (hk0 : 0 < k0) (hlt : 2*k0 < p-1) (he : 2*k ≡ 2*k0 [MOD p-1])
    (hu : (g : ZMod p)^(2*k0)-1 ≠ 0) : PLift (ModEqP p (bernoulli (2*k)/(2*(k : ℚ)))
      (voronoiSum p g (2*k0) * ((g : ZMod p)^(2*k0)-1)⁻¹)) := ⟨by
  let n := 2*k
  have hn : 0 < n := by dsimp [n]; omega
  have hns : n-1+1=n := by omega
  have hgn := mt (ZMod.natCast_eq_zero_iff g p).mp (Nat.not_dvd_of_pos_of_lt hg hgp)
  have he' : (n-1) ≡ (2*k0-1) [MOD p-1] := by
    apply Nat.ModEq.add_right_cancel' 1
    simpa only [hns,Nat.sub_add_cancel (by omega : 1 ≤ 2*k0)] using he
  obtain ⟨m,hm,hv,herr⟩ := high_faulhaber (p := p) n hn
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let P := p^(a+1)
  have hcop := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hg hgp)).symm
  have hP : 0 < P := Nat.pow_pos (Fact.out : p.Prime).pos
  have : NeZero P := ⟨hP.ne'⟩
  have hunit : IsUnit (g : ZMod P) := (ZMod.isUnit_iff_coprime _ _).mpr (hcop.pow_right _)
  let F (u : ℕ) := (((g*u : ℕ) : ℚ)^n - ((g*u%P : ℕ) : ℚ)^n)/((n : ℚ)*P)
  let R (u : ℕ) := ((g*u/P : ℕ) : ZMod p)*((g*u : ℕ) : ZMod p)^(2*k0-1)
  have ht (u : ℕ) : ModEqP p (F u) (R u) := by
    let z := g*u%P
    let Q := g*u/P
    have hj : (z : ℤ)+(P : ℤ)*Q = (g*u : ℕ) := by exact_mod_cast Nat.mod_add_div (g*u) P
    obtain ⟨c,hc⟩ := pow_remainder (n-1) z ((P : ℤ)*Q)
    rw [hns,hj] at hc
    have H := (ModEqP.intCast (p := p) ((Q : ℤ)*z^(n-1))).add
      ((pow_div_zero (p := p) hn hv).mul (ModEqP.intCast ((Q : ℤ)^2*c)))
    have hz : (z : ZMod p) = ((g*u : ℕ) : ZMod p) := by
      have h := congrArg (fun t : ℤ => (t : ZMod p)) hj
      simpa [P,pow_succ] using h
    convert H using 1
    · change (((↑(g*u) : ℚ)^n-(z : ℚ)^n)/((n : ℚ)*P)) = _
      push_cast
      have hh := congrArg (fun t : ℤ => (t : ℚ)) hc
      push_cast at hh
      field_simp [show (n : ℚ) ≠ 0 by positivity,show (P : ℚ) ≠ 0 by positivity]
      simp only [P,Nat.cast_pow,Nat.succ_eq_add_one] at hh ⊢
      linear_combination hh
    · simp only [R,Int.cast_mul,Int.cast_natCast,Int.cast_pow,hz,zero_mul,add_zero]
      by_cases hgu : ((g*u : ℕ) : ZMod p) = 0
      · simp [hgu,zero_pow (by dsimp [n]; omega : n-1 ≠ 0),zero_pow (by omega : 2*k0-1 ≠ 0)]
      · rw [residue_pow hgu he']
  have hsum := ModEqP.sum (Finset.range P) F R (fun u _ => ht u)
  have hperm := affine_perm P g 0 hunit (fun u => (u : ℚ)^n)
  simp only [add_zero] at hperm
  have hF : (∑ u ∈ Finset.range P, F u) = ((g : ℚ)^n-1)*(((powerSum n P : ℤ) : ℚ)/((n : ℚ)*P)) := by
    simp only [F,← Finset.sum_div,Finset.sum_sub_distrib,hperm,Nat.cast_mul,mul_pow,← Finset.mul_sum,
      powerSum,Int.cast_sum,Int.cast_pow,Int.cast_natCast]
    ring
  have hR : (∑ u ∈ Finset.range P, R u) = voronoiSum p g (2*k0) :=
    voronoi_refine hg hgp (by omega) a (2*k0) ⟨k0-1,by omega⟩
  rw [hF,hR] at hsum
  have hfactor : ModEqP p ((g : ℚ)^n-1) ((g : ZMod p)^(2*k0)-1) := by
    have h := ModEqP.intCast (p := p) ((g : ℤ)^n-1)
    simpa only [Int.cast_sub,Int.cast_pow,Int.cast_natCast,Int.cast_one,residue_pow (n := n) hgn he] using h
  have h := (hsum.sub (hfactor.mul herr)).div hfactor hu
  convert h using 1
  · push_cast [P]
    rw [mul_sub,sub_sub_cancel,mul_div_cancel_left₀ _ (hfactor.ne_zero hu)]
    simp [n]
  · simp [div_eq_mul_inv]⟩

theorem bernoulli_div_two_k_mod_p {g k k0 : ℕ} (hg : 0 < g) (hgp : g < p)
    (hk : 0 < k) (hk0 : 0 < k0) (hlt : 2*k0 < p-1) (he : 2*k ≡ 2*k0 [MOD p-1])
    (hu : (g : ZMod p)^(2*k0)-1 ≠ 0) :
    ModEqP p (bernoulli (2*k)/(2*(k : ℚ)))
      (voronoiSum p g (2*k0) * ((g : ZMod p)^(2*k0)-1)⁻¹) :=
  (verified_bernoulli_div_two_k_mod_p hg hgp hk hk0 hlt he hu).down

theorem lambda_mod_p_of_not_dvd {g k k0 : ℕ} (hg : 0 < g) (hgp : g < p)
    (hk : 0 < k) (hk0 : 0 < k0) (hlt : 2*k0 < p-1) (he : 2*k ≡ 2*k0 [MOD p-1])
    (hu : (g : ZMod p)^(2*k0)-1 ≠ 0) (hv : voronoiSum p g (2*k0) ≠ 0) :
    bernoulli (2*k) ≠ 0 ∧ ModEqP p (lamQ k)
      (-(2 : ZMod p)*((g : ZMod p)^(2*k0)-1)*(voronoiSum p g (2*k0))⁻¹) := by
  have h := bernoulli_div_two_k_mod_p hg hgp hk hk0 hlt he hu
  have hunit := mul_ne_zero hv (inv_ne_zero hu)
  have hb : bernoulli (2*k) ≠ 0 := (div_ne_zero_iff.mp (h.ne_zero hunit)).1
  refine ⟨hb,?_⟩
  convert (ModEqP.intCast (p := p) (-2)).div h hunit using 1
  · simp [lamQ,div_div_eq_mul_div]
    ring
  · push_cast
    simp [div_eq_mul_inv,mul_assoc]

end XiongBernoulli

namespace XiongBridge
private def divisorsChecked : { ls : List (List ℕ) //
    ∀ j : Fin 71, ((ls[j.val]?.getD [] : List ℕ) : Multiset ℕ) = j.val.divisors.val } :=
  ⟨[[],[1],[1,2],[1,3],[1,2,4],[1,5],[1,2,3,6],[1,7],[1,2,4,8],[1,3,9],[1,2,5,10],[1,11],[1,2,3,4,6,12],[1,13],[1,2,7,14],[1,3,5,15],[1,2,4,8,16],[1,17],[1,2,3,6,9,18],[1,19],[1,2,4,5,10,20],[1,3,7,21],[1,2,11,22],[1,23],[1,2,3,4,6,8,12,24],[1,5,25],[1,2,13,26],[1,3,9,27],[1,2,4,7,14,28],[1,29],[1,2,3,5,6,10,15,30],[1,31],[1,2,4,8,16,32],[1,3,11,33],[1,2,17,34],[1,5,7,35],[1,2,3,4,6,9,12,18,36],[1,37],[1,2,19,38],[1,3,13,39],[1,2,4,5,8,10,20,40],[1,41],[1,2,3,6,7,14,21,42],[1,43],[1,2,4,11,22,44],[1,3,5,9,15,45],[1,2,23,46],[1,47],[1,2,3,4,6,8,12,16,24,48],[1,7,49],[1,2,5,10,25,50],[1,3,17,51],[1,2,4,13,26,52],[1,53],[1,2,3,6,9,18,27,54],[1,5,11,55],[1,2,4,7,8,14,28,56],[1,3,19,57],[1,2,29,58],[1,59],[1,2,3,4,5,6,10,12,15,20,30,60],[1,61],[1,2,31,62],[1,3,7,9,21,63],[1,2,4,8,16,32,64],[1,5,13,65],[1,2,3,6,11,22,33,66],[1,67],[1,2,4,17,34,68],[1,3,23,69],[1,2,5,7,10,14,35,70]], by decide +kernel⟩

def sigmaFast (e i : ℕ) : ℕ :=
  if i < 71 then (((divisorsChecked.val[i]?.getD []).map (· ^ e)).sum)
  else ArithmeticFunction.sigma e i

theorem sigmaFast_eq (e i : ℕ) : sigmaFast e i = ArithmeticFunction.sigma e i := by
  unfold sigmaFast
  split_ifs with h
  · have H : ∀ j : Fin 71, ((divisorsChecked.val[j.val]?.getD [] : List ℕ) : Multiset ℕ) =
        j.val.divisors.val := divisorsChecked.property
    rw [ArithmeticFunction.sigma_apply]
    change (((divisorsChecked.val[i]?.getD [] : List ℕ) : Multiset ℕ).map (· ^ e)).sum = _
    rw [H ⟨i,h⟩]
    rfl
  · rfl

end XiongBridge

namespace XiongDet

def modInv (p a : ℕ) : ℕ := a^(p-2)%p

theorem modInv_mul_eq_one {p a : ℕ} [Fact p.Prime] (_hp : p < 512) (ha : a%p ≠ 0) :
    ((modInv p a * a : ℕ) : ZMod p) = 1 := by
  have hn : (a : ZMod p) ≠ 0 := by
    exact mt (ZMod.natCast_eq_zero_iff a p).mp (mt Nat.dvd_iff_mod_eq_zero.mp ha)
  have h2 := (Fact.out : p.Prime).two_le
  rw [Nat.cast_mul,modInv,ZMod.natCast_mod,Nat.cast_pow,← pow_succ,
    show p-2+1 = p-1 by omega,ZMod.pow_card_sub_one_eq_one hn]

theorem poly_eq_of_eval_range {p d : ℕ} [Fact p.Prime] (hd : d < p)
    (f g : Polynomial (ZMod p)) (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d)
    (h : ∀ j : Fin (d+1), f.eval (j.val : ZMod p) = g.eval (j.val : ZMod p)) : f = g := by
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq f g _ h
  · simpa using Nat.lt_succ_of_le (max_le hf hg)
  · intro i j hij
    apply Fin.ext
    have hv := congrArg ZMod.val hij
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt (show i.val < p by omega),
      Nat.mod_eq_of_lt (show j.val < p by omega)] using hv

def evalListMod (p : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c::cs, x => (c+x*evalListMod p cs x)%p

noncomputable def ofListMod (p : ℕ) : List ℕ → Polynomial (ZMod p)
  | [] => 0
  | c::cs => Polynomial.C (c : ZMod p) + Polynomial.X * ofListMod p cs

theorem evalListMod_spec (p : ℕ) (cs : List ℕ) (x : ℕ) :
    (evalListMod p cs x : ZMod p) = (ofListMod p cs).eval (x : ZMod p) := by
  induction cs with
  | nil => simp [evalListMod,ofListMod]
  | cons c cs ih => simp [evalListMod,ofListMod,ZMod.natCast_mod,ih]

def addListMod (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], bs => bs
  | a::as, [] => a::as
  | a::as, b::bs => (a+b)%p :: addListMod p as bs

def mulListMod (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a::as, bs => addListMod p (bs.map (fun b => a*b%p)) (0 :: mulListMod p as bs)

theorem addListMod_spec (p : ℕ) (as bs : List ℕ) :
    ofListMod p (addListMod p as bs) = ofListMod p as + ofListMod p bs := by
  induction as generalizing bs with
  | nil => simp [addListMod,ofListMod]
  | cons a as ih =>
    cases bs with
    | nil => simp [addListMod,ofListMod]
    | cons b bs => simp [addListMod,ofListMod,ZMod.natCast_mod,ih]; ring

theorem scaleListMod_spec (p a : ℕ) (bs : List ℕ) :
    ofListMod p (bs.map (fun b => a*b%p)) = Polynomial.C (a : ZMod p) * ofListMod p bs := by
  induction bs with
  | nil => simp [ofListMod]
  | cons b bs ih => simp [ofListMod,ZMod.natCast_mod,ih]; ring

theorem mulListMod_spec (p : ℕ) (as bs : List ℕ) :
    ofListMod p (mulListMod p as bs) = ofListMod p as * ofListMod p bs := by
  induction as with
  | nil => simp [mulListMod,ofListMod]
  | cons a as ih => simp [mulListMod,addListMod_spec,scaleListMod_spec,ofListMod,ih]; ring

def HasDerivMod (p μ : ℕ) (x x0 : ZMod (p^(μ+1))) (dx : ZMod p) : Prop :=
  ∃ d : ℤ, (d : ZMod p) = dx ∧ x = x0 + ((p^μ : ℕ) : ZMod (p^(μ+1))) * d

variable {p μ : ℕ} {x x0 y y0 : ZMod (p^(μ+1))} {dx dy : ZMod p}

def reduceMod (p μ : ℕ) : ZMod (p^(μ+1)) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self _ (by omega : μ+1 ≠ 0)) _

theorem HasDerivMod.const (x : ZMod (p^(μ+1))) : HasDerivMod p μ x x 0 :=
  ⟨0,by simp,by simp⟩

theorem HasDerivMod.add (hx : HasDerivMod p μ x x0 dx) (hy : HasDerivMod p μ y y0 dy) :
    HasDerivMod p μ (x+y) (x0+y0) (dx+dy) := by
  obtain ⟨a,rfl,rfl⟩ := hx
  obtain ⟨b,rfl,rfl⟩ := hy
  exact ⟨a+b,by simp,by push_cast; ring⟩

theorem HasDerivMod.neg (hx : HasDerivMod p μ x x0 dx) :
    HasDerivMod p μ (-x) (-x0) (-dx) := by
  obtain ⟨a,rfl,rfl⟩ := hx
  exact ⟨-a,by simp,by push_cast; ring⟩

theorem HasDerivMod.sub (hx : HasDerivMod p μ x x0 dx) (hy : HasDerivMod p μ y y0 dy) :
    HasDerivMod p μ (x-y) (x0-y0) (dx-dy) := by
  simpa [sub_eq_add_neg] using hx.add hy.neg

theorem HasDerivMod.eq_zero_imp [Fact p.Prime] (hx : HasDerivMod p μ 0 0 dx) : dx = 0 := by
  obtain ⟨d,rfl,hd⟩ := hx
  rw [zero_add] at hd
  have hv : ((p^(μ+1) : ℕ) : ℤ) ∣ (p : ℤ)^μ * d :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using hd.symm)
  push_cast at hv
  rw [pow_succ] at hv
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    ((mul_dvd_mul_iff_left (pow_ne_zero μ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))).mp hv)
private theorem deriv_of_coeff (u : ZMod (p^(μ+1)))
    (hx : x = x0 + ((p^μ : ℕ) : ZMod (p^(μ+1))) * u) (hu : reduceMod p μ u = dx) :
    HasDerivMod p μ x x0 dx := by
  obtain ⟨d,rfl⟩ := ZMod.intCast_surjective u
  exact ⟨d,by simpa only [map_intCast] using hu,hx⟩

theorem HasDerivMod.reduce_eq (hm : 1 ≤ μ) (hx : HasDerivMod p μ x x0 dx) :
    reduceMod p μ x = reduceMod p μ x0 := by
  obtain ⟨d,_,rfl⟩ := hx
  simp [zero_pow (by omega : μ ≠ 0)]

theorem HasDerivMod.mul (hm : 1 ≤ μ) (hx : HasDerivMod p μ x x0 dx)
    (hy : HasDerivMod p μ y y0 dy) :
    HasDerivMod p μ (x*y) (x0*y0) (dx * reduceMod p μ y0 + reduceMod p μ x0 * dy) := by
  have hr := hy.reduce_eq hm
  obtain ⟨a,rfl,ha⟩ := hx
  obtain ⟨b,rfl,hb⟩ := hy
  apply deriv_of_coeff ((a : ZMod (p^(μ+1))) * y + x0 * (b : ZMod (p^(μ+1))))
  · linear_combination y * ha + x0 * hb
  · simp only [map_add,map_mul,map_intCast,hr]

private theorem unit_of_reduce [Fact p.Prime] (u : ZMod (p^(μ+1))) (h : reduceMod p μ u ≠ 0) :
    IsUnit u := by
  have hv := ZMod.natCast_zmod_val u
  rw [← hv] at h ⊢
  rw [map_natCast] at h
  exact (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) (by omega)).mpr
    (mt (ZMod.natCast_eq_zero_iff _ _).mpr h)

private theorem reduce_inv [Fact p.Prime] (u : ZMod (p^(μ+1))) (h : reduceMod p μ u ≠ 0) :
    reduceMod p μ u⁻¹ = (reduceMod p μ u)⁻¹ := by
  apply mul_left_cancel₀ h
  rw [← map_mul,ZMod.mul_inv_of_unit u (unit_of_reduce u h),map_one,mul_inv_cancel₀ h]

theorem HasDerivMod.inv [Fact p.Prime] (hm : 1 ≤ μ) (hx : HasDerivMod p μ x x0 dx)
    (hu : reduceMod p μ x0 ≠ 0) :
    HasDerivMod p μ x⁻¹ x0⁻¹ (-dx * (reduceMod p μ x0)⁻¹ * (reduceMod p μ x0)⁻¹) := by
  have hr := hx.reduce_eq hm
  have hv : reduceMod p μ x ≠ 0 := hr ▸ hu
  obtain ⟨a,rfl,ha⟩ := hx
  apply deriv_of_coeff (-(a : ZMod (p^(μ+1))) * x⁻¹ * x0⁻¹)
  · calc
      x⁻¹ = x⁻¹ * (x0 * x0⁻¹) := by rw [ZMod.mul_inv_of_unit x0 (unit_of_reduce x0 hu),mul_one]
      _ = x0⁻¹ + ((p^μ : ℕ) : ZMod (p^(μ+1))) * (-↑a * x⁻¹ * x0⁻¹) := by
        linear_combination -(x⁻¹ * x0⁻¹) * ha + x0⁻¹ * (ZMod.mul_inv_of_unit x (unit_of_reduce x hv))
  · simp only [map_mul,map_neg,map_intCast,reduce_inv _ hv,reduce_inv _ hu,hr]
def entry (rows : List (List ℕ)) (i j : ℕ) : ℕ := (rows[i]?.getD [])[j]?.getD 0

def findPivot (p : ℕ) (rows : List (List ℕ)) : ℕ → Option ℕ
  | 0 => none
  | n+1 => (findPivot p rows n).or (if entry rows n 0 % p = 0 then none else some n)

private theorem pivot_spec (p : ℕ) (rows : List (List ℕ)) (n : ℕ) :
    match findPivot p rows n with
    | none => ∀ i < n, entry rows i 0 % p = 0
    | some k => k < n ∧ entry rows k 0 % p ≠ 0 := by
  induction n with
  | zero => simp [findPivot]
  | succ n ih =>
    simp only [findPivot]
    cases he : findPivot p rows n with
    | none =>
      rw [he] at ih
      split_ifs with h
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hil | rfl
        · exact ih i hil
        · exact h
      · exact ⟨by omega,h⟩
    | some k => rw [he] at ih; exact ⟨Nat.lt_succ_of_lt ih.1,ih.2⟩

def elimRow (p n : ℕ) (rows : List (List ℕ)) (k i v : ℕ) : List ℕ :=
  let c := entry rows i 0 * v % p
  List.ofFn fun j : Fin n => (entry rows i (j.val+1) + (p - (c * entry rows k (j.val+1) % p))) % p

def elimRows (p n : ℕ) (rows : List (List ℕ)) (k v : ℕ) : List (List ℕ) :=
  List.ofFn fun i : Fin n => elimRow p n rows k (if i.val < k then i.val else i.val+1) v

def detList (p : ℕ) : ℕ → List (List ℕ) → ℕ → ℕ
  | 0, _, acc => acc % p
  | n+1, rows, acc =>
    match findPivot p rows (n+1) with
    | none => 0
    | some k =>
      let a := entry rows k 0
      let sign := if k%2=0 then 1 else p-1
      detList p n (elimRows p n rows k (modInv p a)) (acc * sign * a % p)

private theorem skip_index {n : ℕ} (k : Fin (n+1)) (i : Fin n) :
    (k.succAbove i).val = (if i.val < k.val then i.val else i.val+1) := by
  simp [Fin.succAbove, Fin.lt_def, apply_ite Fin.val]

private theorem det_step {p n : ℕ} [Fact p.Prime] (M : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod p))
    (k : Fin (n+1)) (v : ZMod p) (hv : v*M k 0 = 1) :
    M.det = (-1)^k.val * M k 0 * (Matrix.of fun i j : Fin n =>
        M (k.succAbove i) j.succ - M (k.succAbove i) 0 * v * M k j.succ).det := by
  let c (i : Fin (n+1)) := if i=k then 0 else -(M i 0 * v)
  let A := Matrix.of fun i j => M i j + c i * M k j
  have ha : A.det = M.det := Matrix.det_eq_of_forall_row_eq_smul_add_const c k (by simp [c]) (fun _ _ => rfl)
  rw [← ha, Matrix.det_succ_column_zero,Finset.sum_eq_single k]
  · have hminor : A.submatrix k.succAbove Fin.succ = Matrix.of (fun i j : Fin n =>
        M (k.succAbove i) j.succ - M (k.succAbove i) 0 * v * M k j.succ) := by
      ext i j
      simp [A,c,Fin.succAbove_ne,sub_eq_add_neg,Matrix.submatrix]
    rw [hminor]
    simp [A,c]
  · intro b _ hb
    simp [A,c,hb,mul_assoc,hv]
  · simp

theorem detList_acc {p : ℕ} [Fact p.Prime] (hp : p < 512) (n : ℕ)
    (M : Matrix (Fin n) (Fin n) (ZMod p)) (rows : List (List ℕ)) (acc : ℕ)
    (hr : ∀ i j : Fin n, (entry rows i j : ZMod p) = M i j) :
    (detList p n rows acc : ZMod p) = (acc : ZMod p) * M.det := by
  induction n generalizing rows acc with
  | zero => simp [detList,ZMod.natCast_mod]
  | succ n ih =>
    have hs := pivot_spec p rows (n+1)
    rw [detList]
    cases he : findPivot p rows (n+1) with
    | none =>
      rw [he] at hs
      have hz : ∀ i : Fin (n+1), M i 0 = 0 := by
        intro i
        rw [← hr]
        exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_iff_mod_eq_zero.mpr (hs i i.isLt))
      simp [Matrix.det_succ_column_zero M,hz]
    | some k =>
      rw [he] at hs
      let K : Fin (n+1) := ⟨k,hs.1⟩
      let a := entry rows k 0
      let v := modInv p a
      have hv : (v : ZMod p) * M K 0 = 1 := by
        rw [← hr]; exact_mod_cast modInv_mul_eq_one hp hs.2
      rw [det_step M K v hv,ih (Matrix.of fun i j : Fin n => M (K.succAbove i) j.succ - M (K.succAbove i) 0 * (v : ZMod p) * M K j.succ)]
      · have hk : ((if k%2=0 then 1 else p-1 : ℕ) : ZMod p) = (-1)^k := by
          split_ifs with h
          · simp [(Nat.even_iff.mpr h).neg_one_pow]
          · have hodd : Odd k := Nat.odd_iff.mpr (by omega)
            simp [hodd.neg_one_pow,Nat.cast_sub (Fact.out : p.Prime).one_le]
        have hka := hr K 0
        simp only [ZMod.natCast_mod,Nat.cast_mul,hk,← hka]
        simp [K,mul_assoc]
      · intro i j
        simp only [entry,elimRows,elimRow,List.getElem?_ofFn,i.isLt,j.isLt,dif_pos,Option.getD_some,
          ZMod.natCast_mod,Nat.cast_add,Nat.cast_sub (Nat.mod_lt _ (Fact.out : p.Prime).pos).le,
          ZMod.natCast_self,zero_sub,Nat.cast_mul,Matrix.of_apply]
        rw [show (if i.val < k then i.val else i.val+1) = (K.succAbove i).val from (skip_index K i).symm]
        change (entry rows (K.succAbove i) j.succ : ZMod p) +
          -((entry rows (K.succAbove i) 0 : ZMod p) * v * (entry rows K j.succ : ZMod p)) = _
        simp only [hr,sub_eq_add_neg]
        rw [← hr (K.succAbove i) 0]
        rfl

theorem detList_eq_det {p : ℕ} [Fact p.Prime] (hp : p < 512) (n : ℕ)
    (M : Matrix (Fin n) (Fin n) (ZMod p)) (rows : List (List ℕ))
    (hr : ∀ i j : Fin n, (entry rows i j : ZMod p) = M i j) :
    (detList p n rows 1 : ZMod p) = M.det := by
  simpa using detList_acc hp n M rows 1 hr

end XiongDet

namespace XiongTransfer

open Polynomial Matrix
open scoped nonZeroDivisors

variable (p : ℕ) [Fact p.Prime]

def denominators : Submonoid ℤ where
  carrier := {c | ¬ (p : ℤ) ∣ c}
  one_mem' := (Int.prime_iff_natAbs_prime.mpr (by simpa using Fact.out (p := p.Prime))).not_dvd_one
  mul_mem' ha hb h := ((Int.prime_iff_natAbs_prime.mpr (by simpa using Fact.out (p := p.Prime))).dvd_mul.mp h).elim ha hb

private theorem denominators_regular : denominators p ≤ (ℤ⁰) :=
  fun _ hx => mem_nonZeroDivisors_iff_ne_zero.mpr (fun h => hx (h ▸ dvd_zero _))

/-- The localization of the integers at p, realized inside the rationals. -/
noncomputable abbrev pIntSubring : Subring ℚ :=
  (Localization.subalgebra.ofField ℚ (denominators p) (denominators_regular p)).toSubring

instance : IsLocalization (denominators p) (pIntSubring p) :=
  Localization.subalgebra.isLocalization_ofField ℚ _ (denominators_regular p)

noncomputable abbrev toRat := (pIntSubring p).subtype
noncomputable abbrev toComplex := (algebraMap ℚ ℂ).comp (toRat p)

private theorem unit_int_pow (e : ℕ) (c : ℤ) (hc : ¬ (p : ℤ) ∣ c) :
    IsUnit (c : ZMod (p ^ e)) := by
  cases e with
  | zero => rw [pow_zero]; exact ⟨1, Subsingleton.elim ..⟩
  | succ e =>
    have H := (ZMod.isUnit_natCast_iff_not_dvd_pow (a := c.natAbs)
      (Fact.out (p := p.Prime)) (Nat.zero_lt_succ e)).2 (by
        intro h
        exact hc (Int.natCast_dvd.mpr h))
    cases c with
    | ofNat a => simpa using H
    | negSucc a => simpa [Int.cast_negSucc, neg_add_rev] using H.neg

noncomputable def toZModPow (e : ℕ) : pIntSubring p →+* ZMod (p ^ e) :=
  IsLocalization.lift (M := denominators p) (g := Int.castRingHom _) (fun c =>
    unit_int_pow p e c c.2)

noncomputable def toZMod : pIntSubring p →+* ZMod p :=
  IsLocalization.lift (M := denominators p) (g := Int.castRingHom _) (fun c =>
    by exact isUnit_iff_ne_zero.mpr (fun h => c.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 h)))

theorem toZMod_compat {e : ℕ} (h : 1 ≤ e) :
    (ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) _).comp (toZModPow p e) = toZMod p :=
  IsLocalization.ringHom_ext (denominators p) (Subsingleton.elim ..)

theorem isUnit_of_toZMod_ne_zero {x : pIntSubring p} (hx : toZMod p x ≠ 0) : IsUnit x := by
  obtain ⟨⟨a,b⟩, hab⟩ := IsLocalization.surj (denominators p) x
  change x * (b.val : pIntSubring p) = (a : pIntSubring p) at hab
  have ha : a ∈ denominators p := by
    intro hd
    have H := congrArg (toZMod p) hab
    simp only [map_mul, map_intCast, (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 hd] at H
    exact (mul_ne_zero hx (fun h => b.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 h))) H
  have H := IsLocalization.map_units (pIntSubring p) (⟨a,ha⟩ : denominators p)
  change IsUnit (a : pIntSubring p) at H
  rw [← hab] at H
  exact isUnit_of_mul_isUnit_left H

theorem clearDenom (f : Polynomial (pIntSubring p)) :
    ∃ (c : ℤ) (G : Polynomial ℤ), ¬ (p : ℤ) ∣ c ∧
      G.map (Int.castRingHom (pIntSubring p)) = C (c : pIntSubring p) * f := by
  obtain ⟨c,hc,h⟩ := IsLocalization.integerNormalization_spec (denominators p) f
  exact ⟨c, _, hc, by simpa [C_mul', Int.cast_smul_eq_zsmul] using h⟩

private theorem map_clear {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {G : Polynomial ℤ} {c : ℤ} {f : Polynomial R}
    (h : G.map (Int.castRingHom R) = C (c : R) * f) :
    G.map (Int.castRingHom S) = C (c : S) * f.map φ := by
  simpa [Polynomial.map_map, show φ.comp (Int.castRingHom R) = Int.castRingHom S from Subsingleton.elim ..] using congrArg (Polynomial.map φ) h

private theorem primitive_associate (g : Polynomial ℚ) (hg : g ≠ 0) :
    ∃ F : Polynomial ℤ, F.IsPrimitive ∧ Associated (F.map (Int.castRingHom ℚ)) g := by
  let G := IsLocalization.integerNormalization (ℤ⁰) g
  obtain ⟨c,hc,he⟩ := IsLocalization.integerNormalization_spec (ℤ⁰) g
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast (mem_nonZeroDivisors_iff_ne_zero.mp hc)
  have he' : G.map (Int.castRingHom ℚ) = C (c : ℚ) * g := by
    simpa [C_mul', Int.cast_smul_eq_zsmul, G] using he
  have hG : G ≠ 0 := by
    intro h
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hc) (by simpa [h,hg] using he')
  have hu : IsUnit (C (G.content : ℚ)) :=
    (isUnit_iff_ne_zero.mpr (by exact_mod_cast (content_eq_zero_iff.not.mpr hG))).map C
  have h := G.eq_C_content_mul_primPart
  have hh : C (G.content : ℚ) * G.primPart.map (Int.castRingHom ℚ) = C (c : ℚ) * g := by
    calc
      _ = G.map (Int.castRingHom ℚ) := by
        simpa using congrArg (Polynomial.map (Int.castRingHom ℚ)) h.symm
      _ = _ := he'
  refine ⟨G.primPart,G.isPrimitive_primPart,(associated_unit_mul_right _ _ hu).trans ?_⟩
  rw [hh]
  exact associated_unit_mul_left _ _ ((isUnit_iff_ne_zero.mpr hc').map C)

/-- Every equation at a has an integer numerator divisible by F. -/
def FactorsAt (a : ℂ) (F : Polynomial ℤ) : Prop :=
  ∀ P : Polynomial (pIntSubring p), (P.map (toComplex p)).eval a = 0 →
    ∃ (c : ℤ) (Q : Polynomial ℤ), ¬ (p : ℤ) ∣ c ∧
      (F * Q).map (Int.castRingHom (pIntSubring p)) = C (c : pIntSubring p) * P

theorem FactorsAt.reduce {a F} (h : FactorsAt p a F) {P : Polynomial (pIntSubring p)} (hP : (P.map (toComplex p)).eval a = 0)
    {S : Type*} [CommRing S] (φ : pIntSubring p →+* S) :
    F.map (Int.castRingHom S) ∣ P.map φ := by
  obtain ⟨c,Q,hc,hQ⟩ := h P hP
  have hu := (IsLocalization.map_units (pIntSubring p) (⟨c,hc⟩ : denominators p)).map φ
  change IsUnit (φ (c : pIntSubring p)) at hu
  rw [map_intCast] at hu
  apply dvd_trans _ (associated_unit_mul_left (P.map φ) _ (hu.map C)).dvd
  use Q.map (Int.castRingHom S)
  rw [← Polynomial.map_mul, map_clear φ hQ]

/-- The top coefficient of the first equation guarantees that the primitive
minimal polynomial remains nonconstant after reduction. -/
theorem exists_primitive_minpoly_dvd (a : ℂ) (D1 D2 : Polynomial (pIntSubring p)) (d1 : ℕ)
    (h1 : (D1.map (toComplex p)).eval a = 0) (h2 : (D2.map (toComplex p)).eval a = 0)
    (hd : (D1.map (toRat p)).natDegree ≤ d1) (ht : (D1.map (toZMod p)).coeff d1 ≠ 0) :
    ∃ F : Polynomial ℤ, F.IsPrimitive ∧ (F.map (Int.castRingHom ℂ)).eval a = 0 ∧
      ¬ (p : ℤ) ∣ F.leadingCoeff ∧ 1 ≤ (F.map (Int.castRingHom (ZMod p))).natDegree ∧
      FactorsAt p a F ∧ F.map (Int.castRingHom (ZMod p)) ∣ D1.map (toZMod p) ∧
      F.map (Int.castRingHom (ZMod p)) ∣ D2.map (toZMod p) := by
  classical
  have hD : D1 ≠ 0 := by rintro rfl; simp at ht
  have hA : IsAlgebraic ℚ a :=
    ⟨D1.map (toRat p), Polynomial.map_ne_zero_iff (pIntSubring p).subtype_injective |>.2 hD, by
      simpa only [aeval_def, eval₂_map, eval_map] using h1⟩
  obtain ⟨F,hF,hassoc⟩ := primitive_associate _ (minpoly.ne_zero hA.isIntegral)
  have hrootQ := aeval_eq_zero_of_dvd_aeval_eq_zero hassoc.symm.dvd (minpoly.aeval ℚ a)
  have compInt : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := Subsingleton.elim ..
  have hroot : (F.map (Int.castRingHom ℂ)).eval a = 0 := by
    simpa only [aeval_def, eval₂_map, compInt, eval_map] using hrootQ
  have hall : FactorsAt p a F := by
    intro P hP
    obtain ⟨c,G,hc,hG⟩ := clearDenom p P
    have hz : (G.map (Int.castRingHom ℂ)).eval a = 0 := by rw [map_clear (toComplex p) hG]; simp [hP]
    have hdiv := minpoly.dvd ℚ a (p := G.map (Int.castRingHom ℚ)) (by
      simpa only [aeval_def, eval₂_map, compInt, eval_map] using hz)
    obtain ⟨Q,hQ⟩ := (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast F G hF).2 (hassoc.dvd.trans hdiv)
    exact ⟨c,Q,hc,hQ ▸ hG⟩
  obtain ⟨c,Q,hc,hQ⟩ := hall D1 h1
  have hcQ : (c : ℚ) ≠ 0 := by exact_mod_cast (show c ≠ 0 from fun h => hc (h ▸ dvd_zero _))
  have hdG : (F * Q).natDegree ≤ d1 := by
    rw [← natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) (Int.cast_injective (α := ℚ)) (F * Q),
      map_clear (toRat p) hQ, natDegree_C_mul hcQ]
    exact hd
  have htG : (((F * Q).coeff d1 : ℤ) : ZMod p) ≠ 0 := by
    have H := congrArg (fun q : Polynomial (ZMod p) => q.coeff d1) (map_clear (toZMod p) hQ)
    simp only [coeff_map, Int.coe_castRingHom, coeff_C_mul] at H
    rw [H]
    exact mul_ne_zero (fun h => hc ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 h)) (by simpa only [coeff_map] using ht)
  have hdEq := natDegree_eq_of_le_of_coeff_ne_zero hdG (fun h => htG (by rw [h]; simp))
  have hl : ¬ (p : ℤ) ∣ F.leadingCoeff := by
    intro bad
    apply htG
    rw [← hdEq, ← leadingCoeff, leadingCoeff_mul, Int.cast_mul,
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 bad, zero_mul]
  have hpos : 1 ≤ F.natDegree := by
    by_contra! h
    have eq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h))
    rw [eq, map_C, eval_C] at hroot
    change ((F.coeff 0 : ℤ) : ℂ) = 0 at hroot
    have h0 : F.coeff 0 = 0 := by exact_mod_cast hroot
    exact hF.ne_zero (by simpa [h0] using eq)
  refine ⟨F,hF,hroot,hl,?_,hall,hall.reduce p h1 _,hall.reduce p h2 _⟩
  rwa [natDegree_map_of_leadingCoeff_ne_zero _ (fun h => hl ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 h))]

theorem empty_case_contradiction (a : ℂ) (D1 D2 : Polynomial (pIntSubring p)) (d1 : ℕ)
    (h1 : (D1.map (toComplex p)).eval a = 0) (h2 : (D2.map (toComplex p)).eval a = 0)
    (hd : (D1.map (toRat p)).natDegree ≤ d1) (ht : (D1.map (toZMod p)).coeff d1 ≠ 0)
    (U V : Polynomial (ZMod p)) (h : U * D1.map (toZMod p) + V * D2.map (toZMod p) = 1) : False := by
  obtain ⟨F,_,_,_,hdeg,_,hF,hG⟩ := exists_primitive_minpoly_dvd p a D1 D2 d1 h1 h2 hd ht
  have hz := dvd_add (dvd_mul_of_dvd_right hF U) (dvd_mul_of_dvd_right hG V)
  rw [h] at hz
  have := natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hz)
  omega

private theorem hensel_integer (F : Polynomial ℤ) (r : ZMod p)
    (hr : (F.map (Int.castRingHom (ZMod p))).eval r = 0)
    (hs : ((F.map (Int.castRingHom (ZMod p))).derivative).eval r ≠ 0) :
    ∀ e : ℕ, 1 ≤ e → ∃ z : ℤ, (z : ZMod p) = r ∧ (p : ℤ) ^ e ∣ F.eval z := by
  intro e he
  induction e, he using Nat.le_induction with
  | base =>
    obtain ⟨z,hz⟩ := ZMod.intCast_surjective r
    refine ⟨z,hz,?_⟩
    rw [pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change Int.castRingHom (ZMod p) (F.eval z) = 0
    simpa only [← eval_map_apply, Int.coe_castRingHom, hz] using hr
  | succ e he ih =>
    obtain ⟨z,hz,q,hq⟩ := ih
    let d := F.derivative.eval z
    have hd : (d : ZMod p) ≠ 0 := by
      change Int.castRingHom (ZMod p) (F.derivative.eval z) ≠ 0
      rw [← eval_map_apply, ← derivative_map]
      simpa only [Int.coe_castRingHom, hz] using hs
    obtain ⟨t,ht⟩ := ZMod.intCast_surjective (-(q : ZMod p) / (d : ZMod p))
    have hlin : (p : ℤ) ∣ d * t + q := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_mul, ht]
      field_simp
      ring
    obtain ⟨s,hs'⟩ := hlin
    obtain ⟨v,hv⟩ := dvd_pow_self (p : ℤ) (by omega : e ≠ 0)
    let y := (p : ℤ)^e * t
    obtain ⟨k,hk⟩ := F.exists_mul_sq_add_linear_part_eq_eval_add z y
    refine ⟨z+y,?_,?_⟩
    · simp [y, hz, show e ≠ 0 by omega]
    · refine ⟨k * v * t^2 + s,?_⟩
      change k * y^2 + d * y + F.eval z = F.eval (z+y) at hk
      rw [← hk,hq,pow_succ (p : ℤ) e]
      change k * ((p : ℤ)^e * t)^2 + d * ((p : ℤ)^e * t) + (p : ℤ)^e * q = _
      linear_combination k * (p : ℤ)^e * t^2 * hv + (p : ℤ)^e * hs'

/-- A nonconstant divisor of a product of distinct listed linear factors has
one of the listed roots, and that root lifts to every positive precision. -/
theorem simple_root_hensel_lift (F : Polynomial ℤ) (roots : List (ZMod p))
    (hn : roots.Nodup) (hl : ¬ (p : ℤ) ∣ F.leadingCoeff) (hd : 1 ≤ F.natDegree)
    (hdiv : F.map (Int.castRingHom (ZMod p)) ∣ (roots.map (fun r => X - C r)).prod) :
    ∃ r ∈ roots, (F.map (Int.castRingHom (ZMod p))).eval r = 0 ∧
      (F.map (Int.castRingHom (ZMod p))).derivative.eval r ≠ 0 ∧
      ∀ e : ℕ, ∀ he : 1 ≤ e, ∃ A : ZMod (p ^ e),
        ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p) A = r ∧
        (F.map (Int.castRingHom (ZMod (p ^ e)))).eval A = 0 := by
  classical
  let f := F.map (Int.castRingHom (ZMod p))
  let s : Multiset (ZMod p) := roots
  let g := (s.map (fun r => X - C r)).prod
  have hg : g ≠ 0 := (monic_multiset_prod_of_monic s _ (fun r _ => monic_X_sub_C r)).ne_zero
  have hfg : f ∣ g := hdiv
  have hsp : g.Splits := Splits.multisetProd (by
    intro q hq
    obtain ⟨r,_,rfl⟩ := Multiset.mem_map.mp hq
    exact Splits.X_sub_C r)
  have hdeg : 1 ≤ f.natDegree := by
    rwa [show f.natDegree = F.natDegree from natDegree_map_of_leadingCoeff_ne_zero _
      (fun h => hl ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 h))]
  have hf : f ≠ 0 := by intro h; simp [h] at hdeg
  have hspl := hsp.of_dvd hg hfg
  obtain ⟨r,hr⟩ := Multiset.exists_mem_of_ne_zero (hspl.roots_ne_zero (by omega))
  have hsub : f.roots ≤ s := (roots_multiset_prod_X_sub_C s) ▸ (Polynomial.roots.le_of_dvd hg hfg)
  have hsep := (nodup_roots_iff_of_splits hf hspl).1 (Multiset.nodup_of_le hsub hn)
  have hr0 := (mem_roots hf).1 hr
  have hs0 : f.derivative.eval r ≠ 0 := hsep.eval₂_derivative_ne_zero (RingHom.id _) hr0
  refine ⟨r,Multiset.mem_of_le hsub hr,hr0,hs0,?_⟩
  intro e he
  obtain ⟨z,hz,hdz⟩ := hensel_integer p F r hr0 hs0 e he
  refine ⟨z,by simpa only [map_intCast] using hz,?_⟩
  change (F.map (Int.castRingHom (ZMod (p ^ e)))).eval (Int.castRingHom (ZMod (p ^ e)) z) = 0
  rw [eval_map_apply]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 (by simpa using hdz)

/-- The largest common power yields a nonzero vector modulo p. The last
coordinate supplies an upper bound on this common power. -/
theorem rank_six_rigidity_contradiction (L : ℕ) (hL : 1 ≤ L) (Δ : Fin 6 → ℤ)
    (ha : ∀ j, (p : ℤ) ∣ Δ j) (hb : ¬ (p : ℤ) ^ (L+1) ∣ Δ 5) :
    ∃ μ : ℕ, 1 ≤ μ ∧ μ ≤ L ∧ ∃ w : Fin 6 → ZMod p, w ≠ 0 ∧
      (∀ j, ∃ d : ℤ, (d : ZMod p) = w j ∧ (Δ j : ZMod (p ^ (μ+1))) =
        ((p ^ μ : ℕ) : ZMod (p ^ (μ+1))) * (d : ZMod (p ^ (μ+1)))) ∧
      ∀ J : Matrix (Fin 6) (Fin 6) (ZMod p), J.det ≠ 0 → J *ᵥ w ≠ 0 := by
  classical
  let P (k : ℕ) := ∀ j, (p : ℤ)^k ∣ Δ j
  let μ := Nat.findGreatest P L
  have h1 : P 1 := by simpa [P] using ha
  have hμ : P μ := Nat.findGreatest_spec hL h1
  have hm : μ ≤ L := Nat.findGreatest_le _
  choose d hd using hμ
  let w (j : Fin 6) : ZMod p := d j
  have hw : w ≠ 0 := by
    intro hw
    have hall : P (μ+1) := by
      intro j
      obtain ⟨t,ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 (congrFun hw j)
      exact ⟨t,by rw [hd j,ht,pow_succ,mul_assoc]⟩
    by_cases h : μ = L
    · exact hb (h ▸ hall 5)
    · exact Nat.findGreatest_is_greatest (k := μ+1) (Nat.lt_succ_self μ) (by omega : μ+1 ≤ L) hall
  refine ⟨μ,Nat.le_findGreatest hL h1,hm,w,hw,fun j => ⟨d j,rfl,?_⟩,?_⟩
  · rw [hd j]; push_cast; rfl
  · intro J hJ h
    apply hw
    exact Matrix.mulVec_injective_of_isUnit (J.isUnit_iff_isUnit_det.2 (isUnit_iff_ne_zero.2 hJ))
      (by simpa using h)

noncomputable abbrev atPoint {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x : S) :
    Polynomial R →+* S := (evalRingHom x).comp (mapRingHom φ)

private theorem atPoint_compat {e : ℕ} (he : 1 ≤ e) {r : ZMod p} {A : ZMod (p^e)}
    (h : ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p) A = r) :
    (ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p)).comp (atPoint (toZModPow p e) A) =
      atPoint (toZMod p) r := by
  apply Polynomial.ringHom_ext
  · intro x
    simpa [atPoint] using DFunLike.congr_fun (toZMod_compat p he) x
  · simpa [atPoint] using h

private theorem cramer_coordinate {R S : Type*} [CommRing R] [CommRing S] {m n : ℕ}
    (M : Matrix (Fin m) (Fin (n+1)) R) (rows : Fin n → Fin m) (φ : R →+* S)
    (v : Fin (n+1) → S) (hv : v 0 = 1) (hM : M.map φ *ᵥ v = 0) (i : Fin n) :
    φ (M.submatrix rows Fin.succ).det * v i.succ =
      φ (((M.submatrix rows Fin.succ).adjugate *ᵥ (fun j => -M (rows j) 0)) i) := by
  let N := M.submatrix rows Fin.succ
  let w (j : Fin n) := v j.succ
  have heq : N.map φ *ᵥ w = φ ∘ (fun j => -M (rows j) 0) := by
    funext j
    have H := congrFun hM (rows j)
    simp only [mulVec, dotProduct, Fin.sum_univ_succ, Matrix.map_apply, hv, mul_one, Pi.zero_apply] at H
    change (∑ k : Fin n, φ (M (rows j) k.succ) * v k.succ) = φ (-M (rows j) 0)
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_right H
  rw [φ.map_mulVec]
  change φ N.det * w i = (φ.mapMatrix N.adjugate *ᵥ _) i
  rw [φ.map_adjugate, RingHom.mapMatrix_apply, ← heq, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, φ.map_det]
  rfl

/-- Clearing a power of the common denominator gives the same numerator for
both evaluations. Its vanishing therefore transfers to the second ring. -/
private noncomputable def verified_transfer_fractions {R B K S ι : Type*} [CommRing R] [CommRing B]
    [CommRing K] [CommRing S] (f : B →+* K) (g : B →+* S) (c : R →+* B)
    (L : B) (hL : IsUnit (g L)) (zeroTransfer : ∀ b, f b = 0 → g b = 0)
    (x : ι → K) (y : ι → S) (t : ι → B)
    (hx : ∀ i, f (t i) = f L * x i) (hy : ∀ i, g (t i) = g L * y i)
    (P : MvPolynomial ι R) : PLift (MvPolynomial.eval₂Hom (f.comp c) x P = 0 → MvPolynomial.eval₂Hom (g.comp c) y P = 0) := ⟨by
  let F := MvPolynomial.eval₂Hom (f.comp c) x
  let G := MvPolynomial.eval₂Hom (g.comp c) y
  have clear (Q : MvPolynomial ι R) : ∃ (k : ℕ) (b : B),
      f b = f L ^ k * F Q ∧ g b = g L ^ k * G Q := by
    induction Q using MvPolynomial.induction_on with
    | C a => exact ⟨0,c a,by simp [F],by simp [G]⟩
    | add a b ha hb =>
      obtain ⟨i,u,hu,hu'⟩ := ha
      obtain ⟨j,v,hv,hv'⟩ := hb
      exact ⟨i+j,L^j*u+L^i*v,by simp [hu,hv,pow_add]; ring,by simp [hu',hv',pow_add]; ring⟩
    | mul_X a i ha =>
      obtain ⟨k,u,hu,hu'⟩ := ha
      exact ⟨k+1,u*t i,by simp [F] at hu ⊢; rw [hu,hx]; ring,
        by simp [G] at hu' ⊢; rw [hu',hy]; ring⟩
  intro h
  obtain ⟨k,b,hb,hb'⟩ := clear P
  change F P = 0 at h
  rw [h,mul_zero] at hb
  have hz := zeroTransfer b hb
  apply (hL.pow k).mul_right_inj.mp
  rw [mul_zero]
  exact hb'.symm.trans hz⟩

private theorem transfer_fractions {R B K S ι : Type*} [CommRing R] [CommRing B]
    [CommRing K] [CommRing S] (f : B →+* K) (g : B →+* S) (c : R →+* B)
    (L : B) (hL : IsUnit (g L)) (zeroTransfer : ∀ b, f b = 0 → g b = 0)
    (x : ι → K) (y : ι → S) (t : ι → B)
    (hx : ∀ i, f (t i) = f L * x i) (hy : ∀ i, g (t i) = g L * y i)
    (P : MvPolynomial ι R) :
    MvPolynomial.eval₂Hom (f.comp c) x P = 0 → MvPolynomial.eval₂Hom (g.comp c) y P = 0 :=
  (verified_transfer_fractions f g c L hL zeroTransfer x y t hx hy P).down

private theorem unit_of_reduction {e : ℕ} (he : 1 ≤ e) (x : ZMod (p^e))
    (h : ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p) x ≠ 0) :
    IsUnit x := by
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast] at h
  exact unit_int_pow p e z (fun hd => h ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 hd))

/-- The chosen minor supplies a single denominator for the normalized complex
kernel vector and for all its specializations to prime powers. -/
theorem cramer_lift_solution {m n : ℕ} (M : Matrix (Fin m) (Fin (n+1)) (Polynomial (pIntSubring p)))
    (a : ℂ) (v : Fin (n+1) → ℂ) (hv : v 0 = 1) (hM : M.map (atPoint (toComplex p) a) *ᵥ v = 0)
    (F : Polynomial ℤ) (hF : ∀ P : Polynomial (pIntSubring p), (P.map (toComplex p)).eval a = 0 →
      ∀ e : ℕ, 1 ≤ e → F.map (Int.castRingHom (ZMod (p^e))) ∣ P.map (toZModPow p e))
    (r : ZMod p) (A : ∀ e : ℕ, 1 ≤ e → ZMod (p^e))
    (hA : ∀ e he, ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p) (A e he) = r)
    (hroot : ∀ e he, (F.map (Int.castRingHom (ZMod (p^e)))).eval (A e he) = 0)
    (rows : Fin n → Fin m)
    (hdet : ((M.submatrix rows Fin.succ).map (atPoint (toZMod p) r)).det ≠ 0) :
    ∃ (L : Polynomial (pIntSubring p)) (T : Fin n → Polynomial (pIntSubring p)),
      L = (M.submatrix rows Fin.succ).det ∧ atPoint (toZMod p) r L ≠ 0 ∧
      atPoint (toComplex p) a L ≠ 0 ∧
      (∀ i, atPoint (toComplex p) a L * v i.succ = atPoint (toComplex p) a (T i)) ∧
      ∀ e he, let g := atPoint (toZModPow p e) (A e he)
              let u : Fin (n+1) → ZMod (p^e) := Fin.cons (1 : ZMod (p^e)) (fun i => g (T i) * (g L)⁻¹)
              IsUnit (g L) ∧
                (∀ (b c d : Fin n) (P : MvPolynomial (Fin 4) (pIntSubring p)),
                  MvPolynomial.eval ![a,v b.succ,v c.succ,v d.succ] (P.map (toComplex p)) = 0 →
                  MvPolynomial.eval ![A e he,u b.succ,u c.succ,u d.succ] (P.map (toZModPow p e)) = 0) ∧
                ∀ (v0 : Fin (n+1) → ZMod p), v0 0 = 1 →
                  M.map (atPoint (toZMod p) r) *ᵥ v0 = 0 →
                  ∀ i, ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p) (u i) = v0 i := by
  let N := M.submatrix rows Fin.succ
  let L := N.det
  let T := N.adjugate *ᵥ (fun j => -M (rows j) 0)
  let f := atPoint (toComplex p) a
  let g0 := atPoint (toZMod p) r
  have hL : g0 L ≠ 0 := by simpa only [L,g0,RingHom.map_det,RingHom.mapMatrix_apply,N] using hdet
  have transfer (e : ℕ) (he : 1 ≤ e) (P : Polynomial (pIntSubring p)) (h : f P = 0) :
      atPoint (toZModPow p e) (A e he) P = 0 :=
    eval_eq_zero_of_dvd_of_eval_eq_zero (hF P h e he) (hroot e he)
  have hcL : f L ≠ 0 := by
    intro bad
    have H := DFunLike.congr_fun (atPoint_compat p (le_refl 1) (hA 1 (le_refl 1))) L
    rw [RingHom.comp_apply,transfer 1 (le_refl 1) L bad,map_zero] at H
    exact hL H.symm
  have hvT := cramer_coordinate M rows f v hv hM
  refine ⟨L,T,rfl,hL,hcL,hvT,?_⟩
  intro e he
  let g := atPoint (toZModPow p e) (A e he)
  let π := ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p)
  have compat (P) : π (g P) = g0 P := DFunLike.congr_fun (atPoint_compat p he (hA e he)) P
  have hu : IsUnit (g L) := unit_of_reduction p he _ (fun h => hL ((compat L).symm.trans h))
  let u : Fin (n+1) → ZMod (p^e) := Fin.cons (1 : ZMod (p^e)) (fun i => g (T i) * (g L)⁻¹)
  have huT (i) : g L * u i.succ = g (T i) := by
    change g L * (g (T i) * (g L)⁻¹) = _
    rw [mul_left_comm,ZMod.mul_inv_of_unit _ hu,mul_one]
  refine ⟨hu,?_,?_⟩
  · intro b c d P hP
    let x := ![a,v b.succ,v c.succ,v d.succ]
    let y := ![A e he,u b.succ,u c.succ,u d.succ]
    let t := ![L * X,T b,T c,T d]
    have hx (i : Fin 4) : f (t i) = f L * x i := by
      fin_cases i
      · simp [t,x,f,atPoint]
      · exact (hvT b).symm
      · exact (hvT c).symm
      · exact (hvT d).symm
    have hy (i : Fin 4) : g (t i) = g L * y i := by
      fin_cases i
      · simp [t,y,g,atPoint]
      · exact (huT b).symm
      · exact (huT c).symm
      · exact (huT d).symm
    have H := transfer_fractions f g C L hu (transfer e he) x y t hx hy P
    have hfC : f.comp C = toComplex p := by ext z; simp [f,atPoint]
    have hgC : g.comp C = toZModPow p e := by ext z; simp [g,atPoint]
    rw [hfC,hgC] at H
    simp only [MvPolynomial.coe_eval₂Hom] at H
    exact (MvPolynomial.eval_map ..).trans (H ((MvPolynomial.eval_map ..).symm.trans hP))
  · intro v0 hv0 hM0 i
    refine Fin.cases (by change π 1 = v0 0; rw [map_one,hv0]) (fun j => ?_) i
    have H := congrArg π (huT j)
    rw [map_mul,compat,compat] at H
    exact mul_left_cancel₀ hL (H.trans (cramer_coordinate M rows g0 v0 hv0 hM0 j).symm)

end XiongTransfer

namespace XiongElim

open scoped BigOperators
open Matrix

def splitPair (n : ℕ) : ℕ × ℕ :=
  let m := (0x864008a048804008682880418810009240080818804288600080400808008640080018804008000080000000 >>> (5*n)) % 32
  if m=0 then (n,1) else (m,n/m)

theorem splitPair_spec (n : ℕ) (hn : n ≤ 70) (hs : 1 < (splitPair n).2) :
    0 < (splitPair n).1 ∧ 0 < (splitPair n).2 ∧
    (splitPair n).1 * (splitPair n).2 = n ∧ Nat.Coprime (splitPair n).1 (splitPair n).2 := by
  exact (by decide : ∀ i : Fin 71, 1 < (splitPair i).2 →
    0 < (splitPair i).1 ∧ 0 < (splitPair i).2 ∧
    (splitPair i).1 * (splitPair i).2 = i ∧ Nat.Coprime (splitPair i).1 (splitPair i).2)
    ⟨n, by omega⟩ hs

structure Block where
  lo : ℕ
  hi : ℕ
  size : ℕ
  holes : Fin size → ℕ
  rows : Fin size → ℕ

def unitBlock (i : ℕ) : Block := ⟨i-1, i+1, 1, fun _ => i, fun _ => i+1⟩

def skipBlock (i : ℕ) : Block := ⟨i-1, i, 0, Fin.elim0, Fin.elim0⟩

def block1 : Block := ⟨7, 15, 4, ![8,9,11,13], ![10,12,14,15]⟩
def block2 : Block := ⟨15, 22, 3, ![16,17,19], ![18,20,22]⟩
def block3 : Block := ⟨30, 34, 2, ![31,32], ![33,34]⟩

def schedule : List Block := [
unitBlock 5, skipBlock 7, block1, block2,
  unitBlock 23, unitBlock 25, unitBlock 27, unitBlock 29,
  block3, skipBlock 35, skipBlock 36, unitBlock 37,
  skipBlock 39, skipBlock 40, unitBlock 41, unitBlock 43,
  skipBlock 45, skipBlock 46, unitBlock 47, unitBlock 49,
  skipBlock 51, skipBlock 52, unitBlock 53, skipBlock 55,
  skipBlock 56, skipBlock 57, skipBlock 58, unitBlock 59,
  unitBlock 61, skipBlock 63, unitBlock 64, skipBlock 66,
  unitBlock 67, skipBlock 69, skipBlock 70]

variable {R S : Type*} [CommRing R] [CommRing S]

def kernelCoeff (y : ℕ → R) (n i : ℕ) : R :=
  if 0 < i ∧ i < n then y (n-i) else 0

def Block.mat (q : Block) (y : ℕ → R) : Matrix (Fin q.size) (Fin q.size) R :=
  fun i j => kernelCoeff y (q.rows i) (q.holes j)

/-- Laplace expansion. The schedule uses orders at most four. -/
def detEval : {n : ℕ} → Matrix (Fin n) (Fin n) R → R
  | 0, _ => 1
  | n+1, A => ∑ j : Fin (n+1), (-1 : R)^j.val * A 0 j * detEval (A.submatrix Fin.succ j.succAbove)

theorem detEval_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : detEval A = A.det := by
  induction n with
  | zero => exact Matrix.det_fin_zero.symm
  | succ n ih =>
    rw [Matrix.det_succ_row_zero, detEval]
    simp only [ih]

def adjEval : {n : ℕ} → Matrix (Fin n) (Fin n) R → Matrix (Fin n) (Fin n) R
  | 0, _ => fun i => Fin.elim0 i
  | _+1, A => fun i j => (-1 : R)^(j.val+i.val) * detEval (A.submatrix j.succAbove i.succAbove)

theorem adjEval_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : adjEval A = A.adjugate := by
  funext i j
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => simp only [Matrix.adjugate_fin_succ_eq_det_submatrix, adjEval, detEval_eq]

def detBlock1 (y : ℕ → R) := detEval (block1.mat y)
def detBlock2 (y : ℕ → R) := detEval (block2.mat y)
def detBlock3 (y : ℕ → R) := detEval (block3.mat y)

def convolution (y b : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ Finset.Ico 1 n, y (n-i) * b i

def equation (lam : R) (y b : ℕ → R) (n : ℕ) : R :=
  let m := (splitPair n).1
  let s := (splitPair n).2
  convolution y b n - b m * convolution y b s - b s * convolution y b m -
    lam * convolution y b m * convolution y b s

def Block.base (q : Block) (old : ℕ → R) (i : ℕ) : R :=
  if i ≤ q.lo ∨ i = 7 then old i else
  if 1 < (splitPair i).2 then old (splitPair i).1 * old (splitPair i).2 else 0

def Block.correction (q : Block) (x : Fin q.size → R) (i : ℕ) : R :=
  ∑ j, if q.holes j = i then x j else 0

def Block.inverse (q : Block) (i₁ i₂ i₃ : R) : R :=
  if q.size = 4 then i₁ else if q.size = 3 then i₂ else if q.size = 2 then i₃ else 1

noncomputable def Block.solve (q : Block) (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R)
    (old : ℕ → R) : Fin q.size → R :=
  fun j => q.inverse i₁ i₂ i₃ * ((q.mat y).adjugate *ᵥ
    (fun i => -equation lam y (q.base old) (q.rows i))) j

noncomputable def Block.step (q : Block) (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R)
    (old : ℕ → R) : ℕ → R :=
  let x := q.solve lam y i₁ i₂ i₃ old
  fun i => q.base old i + q.correction x i

def initial (a b c d : R) : ℕ → R
  | 1 => 1
  | 2 => a
  | 3 => b
  | 4 => c
  | 7 => d
  | _ => 0

structure Result (R : Type*) where
  bVal : ℕ → R
  freeEq : ℕ → R

/-- The array stores all coefficients through the end of the current block. -/
structure CoeffCache (T : Type*) where
  values : Array T
  fallback : ℕ → T

def CoeffCache.build {T : Type*} (n : ℕ) (g : ℕ → T) : CoeffCache T :=
  ⟨Array.ofFn (fun j : Fin n => g j), g⟩

def CoeffCache.read {T : Type*} (v : CoeffCache T) (n : ℕ) : T :=
  if h : n < v.values.size then v.values[n] else v.fallback n

private theorem cache_read {T : Type*} (n : ℕ) (g : ℕ → T) : (CoeffCache.build n g).read = g := by
  funext i
  simp [CoeffCache.build, CoeffCache.read]

def Block.evalStep (q : Block) (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R) (old : CoeffCache R) :
    CoeffCache R :=
  let rhs := Vector.ofFn (fun j => -equation lam y (q.base old.read) (q.rows j))
  let cof := adjEval (q.mat y)
  let x := Vector.ofFn (fun k => q.inverse i₁ i₂ i₃ * (∑ j, cof k j * rhs[j.val]))
  CoeffCache.build (q.hi+1) (fun i => q.base old.read i + q.correction (fun j => x[j.val]) i)

private theorem evalStep_eq (q : Block) (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R) (old : CoeffCache R) :
    (q.evalStep lam y i₁ i₂ i₃ old).read = q.step lam y i₁ i₂ i₃ old.read := by
  simp only [Block.evalStep, cache_read, Vector.getElem_ofFn, adjEval_eq]
  rfl

private theorem evalFold_eq (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R) (l : List Block) (v : CoeffCache R) :
    (l.foldl (fun old q => q.evalStep lam y i₁ i₂ i₃ old) v).read =
    l.foldl (fun old q => q.step lam y i₁ i₂ i₃ old) v.read := by
  induction l generalizing v with
  | nil => rfl
  | cons q l ih => rw [List.foldl_cons, List.foldl_cons, ih, evalStep_eq]

def computeValues (lam : R) (y : ℕ → R) (i₁ i₂ i₃ a b c d : R) : ℕ → R :=
  (schedule.foldl (fun old q => q.evalStep lam y i₁ i₂ i₃ old)
    (CoeffCache.build 8 (initial a b c d))).read

def resultOfValues (lam : R) (y w : ℕ → R) : Result R := ⟨w, equation lam y w⟩

def runElim (lam : R) (y : ℕ → R) (i₁ i₂ i₃ a b c d : R) : Result R :=
  resultOfValues lam y (computeValues lam y i₁ i₂ i₃ a b c d)

private theorem freeEq_values (lam : R) (y w : ℕ → R) :
    (resultOfValues lam y w).freeEq = equation lam y (resultOfValues lam y w).bVal := rfl

theorem runElim_eq (lam : R) (y : ℕ → R) (i₁ i₂ i₃ a b c d : R) :
    runElim lam y i₁ i₂ i₃ a b c d =
    let vals := schedule.foldl (fun old q => q.step lam y i₁ i₂ i₃ old) (initial a b c d)
    ⟨vals, equation lam y vals⟩ := by
  simp only [runElim, resultOfValues, computeValues, evalFold_eq, cache_read]

theorem runElim_freeEq (lam : R) (y : ℕ → R) (i₁ i₂ i₃ a b c d : R) :
    (runElim lam y i₁ i₂ i₃ a b c d).freeEq =
    equation lam y (runElim lam y i₁ i₂ i₃ a b c d).bVal :=
  freeEq_values lam y (computeValues lam y i₁ i₂ i₃ a b c d)

def freeIndices : List ℕ := [21,35,36,39,40,45,46,51,52,55,56,57,58,63,66,69,70]

theorem map_convolution (φ : R →+* S) (y b : ℕ → R) (n : ℕ) :
    φ (convolution y b n) = convolution (φ ∘ y) (φ ∘ b) n := by
  simp [convolution]

theorem map_equation (φ : R →+* S) (lam : R) (y b : ℕ → R) (n : ℕ) :
    φ (equation lam y b n) = equation (φ lam) (φ ∘ y) (φ ∘ b) n := by
  simp [equation, map_convolution, Function.comp_def]

theorem map_base (φ : R →+* S) (q : Block) (b : ℕ → R) :
    φ ∘ q.base b = q.base (φ ∘ b) := by
  funext i
  simp [Block.base, apply_ite φ]

theorem map_mat (φ : R →+* S) (q : Block) (y : ℕ → R) :
    φ.mapMatrix (q.mat y) = q.mat (φ ∘ y) := by
  ext i j
  simp [Block.mat, kernelCoeff, apply_ite φ]

theorem map_step (φ : R →+* S) (q : Block) (lam : R) (y b : ℕ → R) (i₁ i₂ i₃ : R) :
    φ ∘ q.step lam y i₁ i₂ i₃ b =
    q.step (φ lam) (φ ∘ y) (φ i₁) (φ i₂) (φ i₃) (φ ∘ b) := by
  have ha := φ.map_adjugate (q.mat y)
  rw [map_mat] at ha
  have he (i j : Fin q.size) := congrFun (congrFun ha i) j
  have hb (i : ℕ) : φ (q.base b i) = q.base (φ ∘ b) i := congrFun (map_base φ q b) i
  funext n
  simp only [Function.comp_apply, Block.step, map_add, Block.correction, map_sum,
    apply_ite φ, map_zero, Block.solve, map_mul, Matrix.mulVec, dotProduct, map_neg,
    map_equation, map_base, Block.inverse, map_one, hb, RingHom.mapMatrix_apply,
    Matrix.map_apply] at he ⊢
  simp only [he]

theorem map_runElim (φ : R →+* S) (lam : R) (y : ℕ → R) (i₁ i₂ i₃ a b c d : R) :
    let e := runElim lam y i₁ i₂ i₃ a b c d
    let f := runElim (φ lam) (φ ∘ y) (φ i₁) (φ i₂) (φ i₃) (φ a) (φ b) (φ c) (φ d)
    φ ∘ e.bVal = f.bVal ∧ φ ∘ e.freeEq = f.freeEq := by
  have go (l : List Block) (b₀ : ℕ → R) :
      φ ∘ l.foldl (fun b q => q.step lam y i₁ i₂ i₃ b) b₀ =
      l.foldl (fun b q => q.step (φ lam) (φ ∘ y) (φ i₁) (φ i₂) (φ i₃) b) (φ ∘ b₀) := by
    induction l generalizing b₀ with
    | nil => rfl
    | cons h t ih => rw [List.foldl_cons, List.foldl_cons, ih, map_step]
  have hi : φ ∘ initial a b c d = initial (φ a) (φ b) (φ c) (φ d) := by
    funext n
    unfold initial
    simp only [Function.comp_apply]
    split <;> simp
  simp only [runElim, resultOfValues, computeValues, evalFold_eq, cache_read]
  constructor
  · rw [go, hi]
  · funext n
    simp only [Function.comp_apply, map_equation, go, hi]

def Block.Shape (q : Block) : Prop :=
  q.hi ≤ 70 ∧
  (∀ j, q.lo < q.holes j ∧ q.holes j ≠ 7 ∧ (splitPair (q.holes j)).2 = 1) ∧
  (∀ i j, q.holes i = q.holes j → i = j) ∧
  (∀ i : Fin (q.hi+1), q.lo < i.val → i.val ≠ 7 →
    (∃ j, q.holes j = i.val) ∨ (1 < (splitPair i).2 ∧
      (splitPair i).1 ≤ q.lo ∧ (splitPair i).2 ≤ q.lo)) ∧
  (∀ j, q.rows j ≤ q.hi ∧ 1 < (splitPair (q.rows j)).2 ∧
    (splitPair (q.rows j)).1 ≤ q.lo ∧ (splitPair (q.rows j)).2 ≤ q.lo)

def shapeOK (q : Block) := decide (
  q.hi ≤ 70 ∧
  (∀ j, q.lo < q.holes j ∧ q.holes j ≠ 7 ∧ (splitPair (q.holes j)).2 = 1) ∧
  (∀ i j, q.holes i = q.holes j → i = j) ∧
  (∀ t : Fin (q.hi-q.lo), let i := q.lo+1+t.val; i ≠ 7 →
    (∃ j, q.holes j = i) ∨ (1 < (splitPair i).2 ∧ (splitPair i).1 ≤ q.lo ∧ (splitPair i).2 ≤ q.lo)) ∧
  (∀ j, q.rows j ≤ q.hi ∧ 1 < (splitPair (q.rows j)).2 ∧
    (splitPair (q.rows j)).1 ≤ q.lo ∧ (splitPair (q.rows j)).2 ≤ q.lo))

theorem shapeOK_sound (q : Block) (hc : shapeOK q) : q.Shape := by
  obtain ⟨hl,hh,hi,hb,hr⟩ := of_decide_eq_true hc
  refine ⟨hl,hh,hi,?_,hr⟩
  intro i h gt
  let t : Fin (q.hi-q.lo) := ⟨i.val-(q.lo+1),by have := i.isLt; omega⟩
  have E : q.lo + 1 + t.val = i.val := by dsimp [t]; omega
  have H := hb t
  change _ ≠ 7 → _ at H
  rw [E] at H
  exact H gt

set_option maxRecDepth 8192 in
private def shapeData : PLift (schedule.all shapeOK = true) := ⟨by decide +kernel⟩

theorem shapeAt (i : Fin schedule.length) : schedule[i.val].Shape :=
  shapeOK_sound _ (List.all_eq_true.mp shapeData.down _ (List.getElem_mem ..))

theorem shape_unitBlock_5 : (unitBlock 5).Shape := shapeAt ⟨0,by decide⟩
theorem shape_skipBlock_7 : (skipBlock 7).Shape := shapeAt ⟨1,by decide⟩
theorem shape_block1 : (block1).Shape := shapeAt ⟨2,by decide⟩
theorem shape_block2 : (block2).Shape := shapeAt ⟨3,by decide⟩
theorem shape_unitBlock_23 : (unitBlock 23).Shape := shapeAt ⟨4,by decide⟩
theorem shape_unitBlock_25 : (unitBlock 25).Shape := shapeAt ⟨5,by decide⟩
theorem shape_unitBlock_27 : (unitBlock 27).Shape := shapeAt ⟨6,by decide⟩
theorem shape_unitBlock_29 : (unitBlock 29).Shape := shapeAt ⟨7,by decide⟩
theorem shape_block3 : (block3).Shape := shapeAt ⟨8,by decide⟩
theorem shape_skipBlock_35 : (skipBlock 35).Shape := shapeAt ⟨9,by decide⟩
theorem shape_skipBlock_36 : (skipBlock 36).Shape := shapeAt ⟨10,by decide⟩
theorem shape_unitBlock_37 : (unitBlock 37).Shape := shapeAt ⟨11,by decide⟩
theorem shape_skipBlock_39 : (skipBlock 39).Shape := shapeAt ⟨12,by decide⟩
theorem shape_skipBlock_40 : (skipBlock 40).Shape := shapeAt ⟨13,by decide⟩
theorem shape_unitBlock_41 : (unitBlock 41).Shape := shapeAt ⟨14,by decide⟩
theorem shape_unitBlock_43 : (unitBlock 43).Shape := shapeAt ⟨15,by decide⟩
theorem shape_skipBlock_45 : (skipBlock 45).Shape := shapeAt ⟨16,by decide⟩
theorem shape_skipBlock_46 : (skipBlock 46).Shape := shapeAt ⟨17,by decide⟩
theorem shape_unitBlock_47 : (unitBlock 47).Shape := shapeAt ⟨18,by decide⟩
theorem shape_unitBlock_49 : (unitBlock 49).Shape := shapeAt ⟨19,by decide⟩
theorem shape_skipBlock_51 : (skipBlock 51).Shape := shapeAt ⟨20,by decide⟩
theorem shape_skipBlock_52 : (skipBlock 52).Shape := shapeAt ⟨21,by decide⟩
theorem shape_unitBlock_53 : (unitBlock 53).Shape := shapeAt ⟨22,by decide⟩
theorem shape_skipBlock_55 : (skipBlock 55).Shape := shapeAt ⟨23,by decide⟩
theorem shape_skipBlock_56 : (skipBlock 56).Shape := shapeAt ⟨24,by decide⟩
theorem shape_skipBlock_57 : (skipBlock 57).Shape := shapeAt ⟨25,by decide⟩
theorem shape_skipBlock_58 : (skipBlock 58).Shape := shapeAt ⟨26,by decide⟩
theorem shape_unitBlock_59 : (unitBlock 59).Shape := shapeAt ⟨27,by decide⟩
theorem shape_unitBlock_61 : (unitBlock 61).Shape := shapeAt ⟨28,by decide⟩
theorem shape_skipBlock_63 : (skipBlock 63).Shape := shapeAt ⟨29,by decide⟩
theorem shape_unitBlock_64 : (unitBlock 64).Shape := shapeAt ⟨30,by decide⟩
theorem shape_skipBlock_66 : (skipBlock 66).Shape := shapeAt ⟨31,by decide⟩
theorem shape_unitBlock_67 : (unitBlock 67).Shape := shapeAt ⟨32,by decide⟩
theorem shape_skipBlock_69 : (skipBlock 69).Shape := shapeAt ⟨33,by decide⟩
theorem shape_skipBlock_70 : (skipBlock 70).Shape := shapeAt ⟨34,by decide⟩

theorem conv_congr {f g : ℕ → R} (y : ℕ → R) {n : ℕ}
    (h : ∀ i < n, f i = g i) : convolution y f n = convolution y g n := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_Ico.mp hi).2]

theorem conv_correction (q : Block) (x : Fin q.size → R) (y base : ℕ → R) (n : ℕ) :
    convolution y (fun i => base i + q.correction x i) n =
    convolution y base n + ∑ j, kernelCoeff y n (q.holes j) * x j := by
  simp only [convolution, mul_add, Finset.sum_add_distrib, Block.correction, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [mul_ite, mul_zero, kernelCoeff, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_Ico, Nat.succ_le_iff]

def Agrees (b old : ℕ → R) (k : ℕ) : Prop :=
  ∀ i, i ≤ k ∨ i = 7 → old i = b i

theorem Block.step_sound (q : Block) (shape : q.Shape) (lam : R) (y b old : ℕ → R)
    (i₁ i₂ i₃ : R) (hold : Agrees b old q.lo)
    (hm : ∀ n ≤ 70, 1 < (splitPair n).2 → b n = b (splitPair n).1 * b (splitPair n).2)
    (he : ∀ n ≤ 70, 1 < (splitPair n).2 → equation lam y b n = 0)
    (hinv : q.inverse i₁ i₂ i₃ * (q.mat y).det = 1) :
    Agrees b (q.step lam y i₁ i₂ i₃ old) q.hi := by
  obtain ⟨hl,hh,hinj,hc,hr⟩ := shape
  let x := fun j => b (q.holes j)
  let base := q.base old
  have hearly (i) (hi : i ≤ q.lo ∨ i = 7) : base i = b i := by
    simpa [base, Block.base, hi] using hold i hi
  have outside (i) (hi : ∀ j, q.holes j ≠ i) : q.correction x i = 0 := by
    simp [Block.correction, hi]
  have hfull (i) (hi : i ≤ q.hi ∨ i = 7) : base i + q.correction x i = b i := by
    by_cases h : i ≤ q.lo ∨ i = 7
    · rw [hearly i h, outside i]
      · simp
      · intro j hj
        rcases h with h | h <;> obtain ⟨h₁,h₂,_⟩ := hh j <;> omega
    · have hhi : i ≤ q.hi := hi.resolve_right (fun h₇ => h (Or.inr h₇))
      rcases hc ⟨i, by omega⟩ (by simp at h; exact h.1) (fun h₇ => h (Or.inr h₇)) with hj | hm'
      · obtain ⟨j,rfl⟩ := hj
        have huniq (l) : q.holes l = q.holes j ↔ l = j := ⟨hinj l j, congrArg _⟩
        simp [base, Block.base, h, (hh j).2.2, Block.correction, huniq, x]
      · obtain ⟨hs,h₁,h₂⟩ := hm'
        change 1 < (splitPair i).2 at hs
        rw [outside i (fun j hj => by rw [← hj, (hh j).2.2] at hs; omega), add_zero]
        simpa [base, Block.base, h, hs, hold _ (Or.inl h₁), hold _ (Or.inl h₂)] using
          (hm i (by omega) hs).symm
  have before (n) (hn : n ≤ q.lo) : convolution y base n = convolution y b n :=
    conv_congr y (fun i hi => hearly i (Or.inl (by omega)))
  have rows : (q.mat y) *ᵥ x = fun j => -equation lam y base (q.rows j) := by
    funext j
    obtain ⟨hn,hs,h₁,h₂⟩ := hr j
    have hc' := conv_correction q x y base (q.rows j)
    rw [conv_congr y (fun i (hi : i < q.rows j) => hfull i (Or.inl (by omega)))] at hc'
    have hz := he (q.rows j) (by omega) hs
    simp only [equation] at hz ⊢
    rw [hearly _ (Or.inl h₁), hearly _ (Or.inl h₂), before _ h₁, before _ h₂]
    change (∑ l, kernelCoeff y (q.rows j) (q.holes l) * x l) = _
    linear_combination hz - hc'
  have hx : q.solve lam y i₁ i₂ i₃ old = x := by
    funext j
    unfold Block.solve
    change q.inverse i₁ i₂ i₃ * ((q.mat y).adjugate *ᵥ (fun i => -equation lam y base (q.rows i))) j = x j
    rw [← rows, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    change q.inverse i₁ i₂ i₃ * ((q.mat y).det * x j) = x j
    rw [← mul_assoc, hinv, one_mul]
  intro i hi
  simpa only [Block.step, hx] using hfull i hi

theorem convolution_reflect (y b : ℕ → R) (n : ℕ) :
    convolution y b n = ∑ i ∈ Finset.Ico 1 n, y i * b (n-i) := by
  have h := Finset.sum_Ico_reflect (fun j => y j * b (n-j)) 1 (m := n) (n := n) (by omega)
  simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.sub_sub_self (by have := (Finset.mem_Ico.mp hi).2; omega)]

theorem reduction {lam : ℂ} (hlam : lam ≠ 0) (y b : ℕ → ℂ)
    (bm : ∀ m n, 0 < m → 0 < n → Nat.Coprime m n → b (m*n) = b m * b n)
    (cm : let c := fun n => b n + lam * ∑ i ∈ Finset.Ico 1 n, y i * b (n-i)
          ∀ m n, 0 < m → 0 < n → Nat.Coprime m n → c (m*n) = c m * c n) :
    (∀ n ≤ 70, 1 < (splitPair n).2 → b n = b (splitPair n).1 * b (splitPair n).2) ∧
    (∀ n ≤ 70, 1 < (splitPair n).2 → equation lam y b n = 0) := by
  constructor <;> intro n hn hs <;> obtain ⟨hm,hj,hp,hcop⟩ := splitPair_spec n hn hs
  · simpa only [hp] using bm _ _ hm hj hcop
  · have hb := bm _ _ hm hj hcop
    have h := cm _ _ hm hj hcop
    dsimp only at h
    rw [hp, ← convolution_reflect, ← convolution_reflect, ← convolution_reflect] at h
    rw [hp] at hb
    apply (mul_eq_zero.mp (show lam * equation lam y b n = 0 by
      unfold equation
      linear_combination h - hb)).resolve_left hlam

private theorem unit_inverse (y : ℕ → R) (hy : y 1 = 1) (a b c : R) (i : ℕ) (hi : 0 < i) :
    (unitBlock i).inverse a b c * ((unitBlock i).mat y).det = 1 := by
  change 1 * _ = _
  rw [one_mul]
  exact (Matrix.det_fin_one ((unitBlock i).mat y)).trans (by simpa [unitBlock, Block.mat, kernelCoeff, hi] using hy)

private theorem skip_inverse (y : ℕ → R) (a b c : R) (i : ℕ) :
    (skipBlock i).inverse a b c * ((skipBlock i).mat y).det = 1 := by
  change 1 * Matrix.det (n := Fin 0) _ = 1
  rw [one_mul]
  exact Matrix.det_fin_zero

theorem runElim_finite (lam : R) (y b : ℕ → R) (i₁ i₂ i₃ : R)
    (h₀ : b 0 = 0) (h₁ : b 1 = 1)
    (hm : ∀ n ≤ 70, 1 < (splitPair n).2 → b n = b (splitPair n).1 * b (splitPair n).2)
    (he : ∀ n ≤ 70, 1 < (splitPair n).2 → equation lam y b n = 0)
    (hy : y 1 = 1) (hI₁ : i₁ * detBlock1 y = 1)
    (hI₂ : i₂ * detBlock2 y = 1) (hI₃ : i₃ * detBlock3 y = 1) :
    let e := runElim lam y i₁ i₂ i₃ (b 2) (b 3) (b 4) (b 7)
    (∀ i ≤ 70, b i = e.bVal i) ∧ (∀ n ∈ freeIndices, e.freeEq n = 0) := by
  have t₀ : Agrees b (initial (b 2) (b 3) (b 4) (b 7)) 4 := by
    intro i hi
    rcases hi with hi | rfl
    · interval_cases i <;> simp [initial, h₀, h₁]
    · rfl
  have next (q : Block) (s : q.Shape) {old : ℕ → R} (h : Agrees b old q.lo)
      (u : q.inverse i₁ i₂ i₃ * (q.mat y).det = 1) :=
    q.step_sound s lam y b old i₁ i₂ i₃ h hm he u
  have t1 := next (unitBlock 5) shape_unitBlock_5 t₀ (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t2 := next (skipBlock 7) shape_skipBlock_7 t1 (skip_inverse y i₁ i₂ i₃ _)
  have t3 := next (block1) shape_block1 t2 (by change i₁ * (block1.mat y).det = 1; simpa only [detBlock1, detEval_eq] using hI₁)
  have t4 := next (block2) shape_block2 t3 (by change i₂ * (block2.mat y).det = 1; simpa only [detBlock2, detEval_eq] using hI₂)
  have t5 := next (unitBlock 23) shape_unitBlock_23 t4 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t6 := next (unitBlock 25) shape_unitBlock_25 t5 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t7 := next (unitBlock 27) shape_unitBlock_27 t6 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t8 := next (unitBlock 29) shape_unitBlock_29 t7 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t9 := next (block3) shape_block3 t8 (by change i₃ * (block3.mat y).det = 1; simpa only [detBlock3, detEval_eq] using hI₃)
  have t10 := next (skipBlock 35) shape_skipBlock_35 t9 (skip_inverse y i₁ i₂ i₃ _)
  have t11 := next (skipBlock 36) shape_skipBlock_36 t10 (skip_inverse y i₁ i₂ i₃ _)
  have t12 := next (unitBlock 37) shape_unitBlock_37 t11 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t13 := next (skipBlock 39) shape_skipBlock_39 t12 (skip_inverse y i₁ i₂ i₃ _)
  have t14 := next (skipBlock 40) shape_skipBlock_40 t13 (skip_inverse y i₁ i₂ i₃ _)
  have t15 := next (unitBlock 41) shape_unitBlock_41 t14 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t16 := next (unitBlock 43) shape_unitBlock_43 t15 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t17 := next (skipBlock 45) shape_skipBlock_45 t16 (skip_inverse y i₁ i₂ i₃ _)
  have t18 := next (skipBlock 46) shape_skipBlock_46 t17 (skip_inverse y i₁ i₂ i₃ _)
  have t19 := next (unitBlock 47) shape_unitBlock_47 t18 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t20 := next (unitBlock 49) shape_unitBlock_49 t19 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t21 := next (skipBlock 51) shape_skipBlock_51 t20 (skip_inverse y i₁ i₂ i₃ _)
  have t22 := next (skipBlock 52) shape_skipBlock_52 t21 (skip_inverse y i₁ i₂ i₃ _)
  have t23 := next (unitBlock 53) shape_unitBlock_53 t22 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t24 := next (skipBlock 55) shape_skipBlock_55 t23 (skip_inverse y i₁ i₂ i₃ _)
  have t25 := next (skipBlock 56) shape_skipBlock_56 t24 (skip_inverse y i₁ i₂ i₃ _)
  have t26 := next (skipBlock 57) shape_skipBlock_57 t25 (skip_inverse y i₁ i₂ i₃ _)
  have t27 := next (skipBlock 58) shape_skipBlock_58 t26 (skip_inverse y i₁ i₂ i₃ _)
  have t28 := next (unitBlock 59) shape_unitBlock_59 t27 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t29 := next (unitBlock 61) shape_unitBlock_61 t28 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t30 := next (skipBlock 63) shape_skipBlock_63 t29 (skip_inverse y i₁ i₂ i₃ _)
  have t31 := next (unitBlock 64) shape_unitBlock_64 t30 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t32 := next (skipBlock 66) shape_skipBlock_66 t31 (skip_inverse y i₁ i₂ i₃ _)
  have t33 := next (unitBlock 67) shape_unitBlock_67 t32 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t34 := next (skipBlock 69) shape_skipBlock_69 t33 (skip_inverse y i₁ i₂ i₃ _)
  have t35 := next (skipBlock 70) shape_skipBlock_70 t34 (skip_inverse y i₁ i₂ i₃ _)
  let e := runElim lam y i₁ i₂ i₃ (b 2) (b 3) (b 4) (b 7)
  have hv : Agrees b e.bVal 70 := by
    simp only [e, runElim_eq]
    exact t35
  constructor
  · exact fun i hi => (hv i (Or.inl hi)).symm
  · intro n hn
    have checks : ∀ n ∈ freeIndices, n ≤ 70 ∧ 1 < (splitPair n).2 := by decide +kernel
    obtain ⟨hₙ,hs⟩ := checks n hn
    obtain ⟨hp,hq,hmul,_⟩ := splitPair_spec n hₙ hs
    have hp' : (splitPair n).1 ≤ 70 := le_trans (Nat.le_mul_of_pos_right _ hq) (hmul.le.trans hₙ)
    have hq' : (splitPair n).2 ≤ 70 := le_trans (Nat.le_mul_of_pos_left _ hp) (hmul.le.trans hₙ)
    have hc (i) (hi : i ≤ 70) : convolution y e.bVal i = convolution y b i :=
      conv_congr y (fun t ht => hv t (Or.inl (by omega)))
    change e.freeEq n = 0
    rw [show e.freeEq = equation lam y e.bVal from runElim_freeEq ..]
    simp only [equation, hc n hₙ, hc _ hp', hc _ hq', hv _ (Or.inl hp'), hv _ (Or.inl hq')]
    exact he n hₙ hs

theorem runElim_sound (lam : ℂ) (y b : ℕ → ℂ) (i₁ i₂ i₃ : ℂ)
    (h₀ : b 0 = 0) (h₁ : b 1 = 1)
    (bm : ∀ m n, 0 < m → 0 < n → Nat.Coprime m n → b (m*n) = b m * b n)
    (cm : let c := fun n => b n + lam * ∑ i ∈ Finset.Ico 1 n, y i * b (n-i)
          c 1 = 1 ∧ ∀ m n, 0 < m → 0 < n → Nat.Coprime m n → c (m*n) = c m * c n)
    (hlam : lam ≠ 0) (hy : y 1 = 1) (hI₁ : i₁ * detBlock1 y = 1)
    (hI₂ : i₂ * detBlock2 y = 1) (hI₃ : i₃ * detBlock3 y = 1) :
    let e := runElim lam y i₁ i₂ i₃ (b 2) (b 3) (b 4) (b 7)
    (∀ i ≤ 70, b i = e.bVal i) ∧ (∀ n ∈ freeIndices, e.freeEq n = 0) := by
  obtain ⟨hm,he⟩ := reduction hlam y b bm cm.2
  exact runElim_finite lam y b i₁ i₂ i₃ h₀ h₁ hm he hy hI₁ hI₂ hI₃

abbrev PolyBCD (R : Type*) [CommRing R] := MvPolynomial (Fin 3) (Polynomial R)
noncomputable def scalar : R →+* PolyBCD R := MvPolynomial.C.comp Polynomial.C

noncomputable def columnIndex (j : Fin 16) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![(columnPowers j).1,(columnPowers j).2.1,(columnPowers j).2.2]

def rowNumber : Fin 19 → ℕ := ![21,21,21,35,36,39,40,45,46,51,52,55,56,57,58,63,66,69,70]

def rowFactor (b c : R) (i : Fin 19) : R := if i=1 then c else if i=2 then b else 1

noncomputable def polyRow (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R) (i : Fin 19) : PolyBCD R :=
  rowFactor (MvPolynomial.X 0) (MvPolynomial.X 1) i *
  (runElim (scalar lam) (scalar ∘ y) (scalar i₁) (scalar i₂) (scalar i₃)
    (MvPolynomial.C Polynomial.X) (MvPolynomial.X 0) (MvPolynomial.X 1)
    (MvPolynomial.X 2)).freeEq (rowNumber i)

noncomputable def polyMatrix (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R) :
    Matrix (Fin 19) (Fin 16) (Polynomial R) :=
  fun i j => (polyRow lam y i₁ i₂ i₃ i).coeff (columnIndex j)

noncomputable def monomVec (b c d : R) (j : Fin 16) : R :=
  ∏ k, (![b,c,d] : Fin 3 → R) k ^ columnIndex j k

theorem monomVec_zero (b c d : R) : monomVec b c d 0 = 1 := by
  simp [monomVec, columnIndex, columnPowers, Fin.prod_univ_three]

noncomputable def liftMap (φ : R →+* S) : PolyBCD R →+* PolyBCD S :=
  MvPolynomial.map (Polynomial.mapRingHom φ)

theorem map_polyRow (φ : R →+* S) (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R) (i : Fin 19) :
    liftMap φ (polyRow lam y i₁ i₂ i₃ i) =
    polyRow (φ lam) (φ ∘ y) (φ i₁) (φ i₂) (φ i₃) i := by
  have h := (map_runElim (liftMap φ) (scalar lam) (scalar ∘ y)
    (scalar i₁) (scalar i₂) (scalar i₃) (MvPolynomial.C Polynomial.X)
    (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)).2
  have he := congrFun h (rowNumber i)
  simpa [polyRow, rowFactor, liftMap, scalar, Function.comp_def, apply_ite (MvPolynomial.map _),
    map_mul] using congrArg (fun z => rowFactor (MvPolynomial.X 0) (MvPolynomial.X 1) i * z) he

theorem map_polyMatrix (φ : R →+* S) (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R) :
    (polyMatrix lam y i₁ i₂ i₃).map (Polynomial.map φ) =
    polyMatrix (φ lam) (φ ∘ y) (φ i₁) (φ i₂) (φ i₃) := by
  funext i j
  simpa [liftMap, polyMatrix, MvPolynomial.coeff_map] using
    congrArg (MvPolynomial.coeff (columnIndex j)) (map_polyRow φ lam y i₁ i₂ i₃ i)

/-- The nonnegative exponent triples of weight at most 23 are exactly the 16 columns. -/
def weight (e : Fin 3 →₀ ℕ) := 6*e 0 + 7*e 1 + 10*e 2

def Fits (w : ℕ) (p : PolyBCD R) : Prop := ∀ e ∈ p.support, weight e ≤ w

theorem Fits.mono {v w : ℕ} {p : PolyBCD R} (h : Fits v p) (hle : v ≤ w) : Fits w p :=
  fun e he => (h e he).trans hle

theorem fits_zero (w : ℕ) : Fits w (0 : PolyBCD R) := by simp [Fits]
theorem fits_C (p : Polynomial R) : Fits 0 (MvPolynomial.C p) := by
  intro e he
  have h := (MvPolynomial.support_monomial_subset he)
  have he' : e = 0 := Finset.mem_singleton.mp h
  simp [he', weight]

theorem fits_X (i : Fin 3) : Fits (weight (Finsupp.single i 1)) (MvPolynomial.X i : PolyBCD R) := by
  intro e he
  have he' : e = Finsupp.single i 1 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)
  simp [he']

theorem Fits.add {p q : PolyBCD R} {n : ℕ} (h : Fits n p) (g : Fits n q) : Fits n (p+q) := by
  intro e he
  exact (Finset.mem_union.mp (MvPolynomial.support_add he)).elim (h e) (g e)

theorem Fits.neg {p : PolyBCD R} {n : ℕ} (h : Fits n p) : Fits n (-p) := by
  intro e he
  apply h
  simpa [MvPolynomial.mem_support_iff] using he

theorem Fits.sub {p q : PolyBCD R} {n : ℕ} (h : Fits n p) (g : Fits n q) : Fits n (p-q) := by
  simpa [sub_eq_add_neg] using h.add g.neg

theorem Fits.mul {p q : PolyBCD R} {v w : ℕ} (h : Fits v p) (g : Fits w q) : Fits (v+w) (p*q) := by
  intro e he
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q he)
  have h₁ := h x hx
  have h₂ := g y hy
  simp only [weight, Finsupp.add_apply] at *
  omega

theorem fits_sum {ι : Type*} (s : Finset ι) (f : ι → PolyBCD R) (w)
    (h : ∀ i ∈ s, Fits w (f i)) : Fits w (∑ i ∈ s, f i) := by
  classical
  intro e he
  obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum he)
  exact h i hi e he

def convWeight (g : ℕ → ℕ) (n : ℕ) : ℕ := (Finset.Ico 1 n).sup g

def eqWeight (g : ℕ → ℕ) (n : ℕ) : ℕ :=
  let m := (splitPair n).1
  let s := (splitPair n).2
  max (max (convWeight g n) (g m + convWeight g s))
    (max (g s + convWeight g m) (convWeight g m + convWeight g s))

theorem fits_convolution {T : Type*} [CommRing T] (f : T →+* PolyBCD R)
    (hf : ∀ t, Fits 0 (f t)) (y : ℕ → T) (b : ℕ → PolyBCD R) (g : ℕ → ℕ) (n : ℕ)
    (hb : ∀ i < n, Fits (g i) (b i)) :
    Fits (convWeight g n) (convolution (f ∘ y) b n) := by
  apply fits_sum
  intro i hi
  exact ((hf _).mul (hb i (Finset.mem_Ico.mp hi).2)).mono (by
    simpa [convWeight] using (Finset.le_sup (f := g) hi))

theorem fits_equation {T : Type*} [CommRing T] (f : T →+* PolyBCD R)
    (hf : ∀ t, Fits 0 (f t)) (lam : T) (y : ℕ → T) (b : ℕ → PolyBCD R)
    (g : ℕ → ℕ) (cap n : ℕ) (hn : n ≤ cap) (hm : (splitPair n).1 ≤ cap)
    (hs : (splitPair n).2 ≤ cap) (hb : ∀ i ≤ cap, Fits (g i) (b i)) :
    Fits (eqWeight g n) (equation (f lam) (f ∘ y) b n) := by
  have hc (j) (hj : j ≤ cap) := fits_convolution f hf y b g j (fun i hi => hb i (by omega))
  apply Fits.sub
  · apply Fits.sub
    · apply Fits.sub
      · exact (hc n hn).mono (le_trans (le_max_left ..) (le_max_left ..))
      · exact ((hb _ hm).mul (hc _ hs)).mono (le_trans (le_max_right ..) (le_max_left ..))
    · exact ((hb _ hs).mul (hc _ hm)).mono (le_trans (le_max_left ..) (le_max_right ..))
  · exact (((hf lam).mul (hc _ hm)).mul (hc _ hs)).mono (by
      simpa only [zero_add] using (le_trans (le_max_right ..) (le_max_right ..) :
        convWeight g (splitPair n).1 + convWeight g (splitPair n).2 ≤ eqWeight g n))

def coordWeight (i : ℕ) : ℕ := ([
  0,0,0,6,7,7,6,10,13,13,7,13,13,13,10,13,
  16,16,13,16,14,16,13,16,19,19,13,19,17,19,13,19,
  19,19,16,17,20,20,16,19,20,20,16,20,20,20,16,20,
  22,22,19,22,20,22,19,20,23,22,19,23,20,23,19,23,
  23,20,19,23,23,22,17] : List ℕ)[i]?.getD 0

def Block.baseWeight (q : Block) (n : ℕ) : ℕ :=
  if n ≤ q.lo ∨ n = 7 then coordWeight n else
  if 1 < (splitPair n).2 then coordWeight (splitPair n).1 + coordWeight (splitPair n).2 else 0

def Block.WeightCheck (q : Block) : Prop :=
  (∀ i : Fin (q.hi+1), q.baseWeight i ≤ coordWeight i) ∧
  (∀ j k, eqWeight q.baseWeight (q.rows j) ≤ coordWeight (q.holes k))

def weightOK (q : Block) :=
  (List.finRange (q.hi-q.lo)).all (fun t =>
    let i := q.lo+1+t.val
    decide (q.baseWeight i ≤ coordWeight i)) &&
  (List.finRange q.size).all (fun j => (List.finRange q.size).all fun k =>
    decide (eqWeight q.baseWeight (q.rows j) ≤ coordWeight (q.holes k)))

theorem weightOK_sound (q : Block) (hc : weightOK q) : q.WeightCheck := by
  simp only [weightOK,Bool.and_eq_true] at hc
  constructor
  · intro i
    by_cases h : i.val ≤ q.lo
    · simp [Block.baseWeight,h]
    · let t : Fin (q.hi-q.lo) := ⟨i.val-(q.lo+1),by have := i.isLt; omega⟩
      have E : q.lo+1+t.val = i.val := by dsimp [t]; omega
      exact E ▸ (of_decide_eq_true (List.all_eq_true.mp hc.1 t (List.mem_finRange t)))
  · intro j k
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hc.2 j (List.mem_finRange _)) k (List.mem_finRange _))

def FitsState (b : ℕ → PolyBCD R) (n : ℕ) :=
  ∀ i, i ≤ n ∨ i = 7 → Fits (coordWeight i) (b i)

theorem fits_step (q : Block) (shape : q.Shape) (chk : q.WeightCheck) (lam : R)
    (y : ℕ → R) (i₁ i₂ i₃ : R) (old : ℕ → PolyBCD R) (hw : FitsState old q.lo) :
    FitsState (q.step (scalar lam) (scalar ∘ y) (scalar i₁) (scalar i₂) (scalar i₃) old) q.hi := by
  obtain ⟨hl,hh,hinj,hc,hr⟩ := shape
  have hscalar (t : R) : Fits 0 (scalar t) := fits_C _
  have hb (i) (hi : i ≤ q.hi ∨ i = 7) : Fits (q.baseWeight i) (q.base old i) := by
    by_cases h : i ≤ q.lo ∨ i = 7
    · simpa only [Block.baseWeight, Block.base, if_pos h] using hw i h
    · have hhi : i ≤ q.hi := hi.resolve_right (fun h₇ => h (Or.inr h₇))
      simp only [Block.baseWeight, Block.base, if_neg h]
      split
      · rename_i hs
        rcases hc ⟨i, by omega⟩ (by simp at h; exact h.1) (fun h₇ => h (Or.inr h₇)) with hj | hm
        · obtain ⟨j,hj⟩ := hj
          change q.holes j = i at hj
          rw [← hj, (hh j).2.2] at hs
          omega
        · exact (hw _ (Or.inl hm.2.1)).mul (hw _ (Or.inl hm.2.2))
      · exact fits_zero _
  have hsolve (k : Fin q.size) : Fits (coordWeight (q.holes k))
      (q.solve (scalar lam) (scalar ∘ y) (scalar i₁) (scalar i₂) (scalar i₃) old k) := by
    have ha := (scalar (R := R)).map_adjugate (q.mat y)
    rw [map_mat] at ha
    have hentry (i j) : scalar ((q.mat y).adjugate i j) = (q.mat (scalar ∘ y)).adjugate i j :=
      congrFun (congrFun ha i) j
    have hi : scalar (q.inverse i₁ i₂ i₃) = q.inverse (scalar i₁) (scalar i₂) (scalar i₃) := by
      simp only [Block.inverse, apply_ite (scalar (R := R)), map_one]
    unfold Block.solve
    rw [← hi]
    rw [← Nat.zero_add (coordWeight (q.holes k))]
    apply Fits.mul (hscalar _)
    change Fits _ (∑ j, _)
    apply fits_sum
    intro j _
    dsimp only
    rw [← hentry k j]
    obtain ⟨hn,hs,hm,hj⟩ := hr j
    obtain ⟨hp,hq,hn',_⟩ := splitPair_spec _ (hn.trans hl) hs
    have h₁ := (Nat.le_mul_of_pos_right (splitPair (q.rows j)).1 hq).trans (hn'.le.trans hn)
    have h₂ := (Nat.le_mul_of_pos_left (splitPair (q.rows j)).2 hp).trans (hn'.le.trans hn)
    have he := fits_equation scalar hscalar lam y (q.base old) q.baseWeight q.hi (q.rows j)
      hn h₁ h₂ (fun i hi => hb i (Or.inl hi))
    exact ((hscalar _).mul he.neg).mono (by simpa using chk.2 j k)
  intro i hi
  apply Fits.add
  · exact (hb i hi).mono (by rcases hi with hi | rfl
                             · exact chk.1 ⟨i, by omega⟩
                             · simp [Block.baseWeight])
  · apply fits_sum
    intro j _
    split
    · rename_i h
      rw [← h]
      exact hsolve j
    · exact fits_zero _

noncomputable def polyResult (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R) : Result (PolyBCD R) :=
  runElim (scalar lam) (scalar ∘ y) (scalar i₁) (scalar i₂) (scalar i₃)
    (MvPolynomial.C Polynomial.X) (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)

theorem polyRow_eq (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R) (i : Fin 19) :
    polyRow lam y i₁ i₂ i₃ i = rowFactor (MvPolynomial.X 0) (MvPolynomial.X 1) i *
      equation (scalar lam) (scalar ∘ y) (polyResult lam y i₁ i₂ i₃).bVal (rowNumber i) := by
  unfold polyRow polyResult
  rw [runElim_freeEq]

private theorem fits_initial : FitsState
    (initial (MvPolynomial.C Polynomial.X : PolyBCD R) (MvPolynomial.X 0)
      (MvPolynomial.X 1) (MvPolynomial.X 2)) 4 := by
  intro i hi
  rcases hi with hi | rfl
  · interval_cases i
    · exact fits_zero _
    · change Fits 0 (1 : PolyBCD R)
      simpa only [map_one] using (fits_C (1 : Polynomial R))
    · exact fits_C _
    · exact (fits_X 0).mono (by norm_num [weight, Finsupp.single_apply, coordWeight]; decide)
    · exact (fits_X 1).mono (by norm_num [weight, Finsupp.single_apply, coordWeight]; decide)
  · exact (fits_X 2).mono (by norm_num [weight, Finsupp.single_apply, coordWeight]; decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private noncomputable def verified_fits_result (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R) : PLift (FitsState (polyResult lam y i₁ i₂ i₃).bVal 70) := ⟨by
  have next (q : Block) (s : q.Shape) (c : q.WeightCheck) {old : ℕ → PolyBCD R}
      (h : FitsState old q.lo) := fits_step q s c lam y i₁ i₂ i₃ old h
  have t1 := next (unitBlock 5) shape_unitBlock_5 (weightOK_sound _ (by decide +kernel)) (fits_initial (R := R))
  have t2 := next (skipBlock 7) shape_skipBlock_7 (weightOK_sound _ (by decide +kernel)) t1
  have t3 := next (block1) shape_block1 (weightOK_sound _ (by decide +kernel)) t2
  have t4 := next (block2) shape_block2 (weightOK_sound _ (by decide +kernel)) t3
  have t5 := next (unitBlock 23) shape_unitBlock_23 (weightOK_sound _ (by decide +kernel)) t4
  have t6 := next (unitBlock 25) shape_unitBlock_25 (weightOK_sound _ (by decide +kernel)) t5
  have t7 := next (unitBlock 27) shape_unitBlock_27 (weightOK_sound _ (by decide +kernel)) t6
  have t8 := next (unitBlock 29) shape_unitBlock_29 (weightOK_sound _ (by decide +kernel)) t7
  have t9 := next (block3) shape_block3 (weightOK_sound _ (by decide +kernel)) t8
  have t10 := next (skipBlock 35) shape_skipBlock_35 (weightOK_sound _ (by decide +kernel)) t9
  have t11 := next (skipBlock 36) shape_skipBlock_36 (weightOK_sound _ (by decide +kernel)) t10
  have t12 := next (unitBlock 37) shape_unitBlock_37 (weightOK_sound _ (by decide +kernel)) t11
  have t13 := next (skipBlock 39) shape_skipBlock_39 (weightOK_sound _ (by decide +kernel)) t12
  have t14 := next (skipBlock 40) shape_skipBlock_40 (weightOK_sound _ (by decide +kernel)) t13
  have t15 := next (unitBlock 41) shape_unitBlock_41 (weightOK_sound _ (by decide +kernel)) t14
  have t16 := next (unitBlock 43) shape_unitBlock_43 (weightOK_sound _ (by decide +kernel)) t15
  have t17 := next (skipBlock 45) shape_skipBlock_45 (weightOK_sound _ (by decide +kernel)) t16
  have t18 := next (skipBlock 46) shape_skipBlock_46 (weightOK_sound _ (by decide +kernel)) t17
  have t19 := next (unitBlock 47) shape_unitBlock_47 (weightOK_sound _ (by decide +kernel)) t18
  have t20 := next (unitBlock 49) shape_unitBlock_49 (weightOK_sound _ (by decide +kernel)) t19
  have t21 := next (skipBlock 51) shape_skipBlock_51 (weightOK_sound _ (by decide +kernel)) t20
  have t22 := next (skipBlock 52) shape_skipBlock_52 (weightOK_sound _ (by decide +kernel)) t21
  have t23 := next (unitBlock 53) shape_unitBlock_53 (weightOK_sound _ (by decide +kernel)) t22
  have t24 := next (skipBlock 55) shape_skipBlock_55 (weightOK_sound _ (by decide +kernel)) t23
  have t25 := next (skipBlock 56) shape_skipBlock_56 (weightOK_sound _ (by decide +kernel)) t24
  have t26 := next (skipBlock 57) shape_skipBlock_57 (weightOK_sound _ (by decide +kernel)) t25
  have t27 := next (skipBlock 58) shape_skipBlock_58 (weightOK_sound _ (by decide +kernel)) t26
  have t28 := next (unitBlock 59) shape_unitBlock_59 (weightOK_sound _ (by decide +kernel)) t27
  have t29 := next (unitBlock 61) shape_unitBlock_61 (weightOK_sound _ (by decide +kernel)) t28
  have t30 := next (skipBlock 63) shape_skipBlock_63 (weightOK_sound _ (by decide +kernel)) t29
  have t31 := next (unitBlock 64) shape_unitBlock_64 (weightOK_sound _ (by decide +kernel)) t30
  have t32 := next (skipBlock 66) shape_skipBlock_66 (weightOK_sound _ (by decide +kernel)) t31
  have t33 := next (unitBlock 67) shape_unitBlock_67 (weightOK_sound _ (by decide +kernel)) t32
  have t34 := next (skipBlock 69) shape_skipBlock_69 (weightOK_sound _ (by decide +kernel)) t33
  have t35 := next (skipBlock 70) shape_skipBlock_70 (weightOK_sound _ (by decide +kernel)) t34
  simp only [polyResult, runElim, resultOfValues, computeValues, evalFold_eq, cache_read]
  exact t35⟩

theorem fits_result (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R) :
    FitsState (polyResult lam y i₁ i₂ i₃).bVal 70 :=
  (verified_fits_result lam y i₁ i₂ i₃).down

def factorWeight (i : Fin 19) : ℕ := if i=1 then 7 else if i=2 then 6 else 0

set_option maxRecDepth 8192 in
private noncomputable def verified_fits_row (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R) (i : Fin 19) : PLift (Fits 23 (polyRow lam y i₁ i₂ i₃ i)) := ⟨by
  have check : ∀ i : Fin 19, rowNumber i ≤ 70 ∧ (splitPair (rowNumber i)).1 ≤ 70 ∧
      (splitPair (rowNumber i)).2 ≤ 70 ∧ factorWeight i + eqWeight coordWeight (rowNumber i) ≤ 23 := by decide
  obtain ⟨hn,hm,hs,hle⟩ := check i
  have hf : Fits (factorWeight i) (rowFactor (MvPolynomial.X 0) (MvPolynomial.X 1) i : PolyBCD R) := by
    unfold factorWeight rowFactor
    split
    · exact (fits_X 1).mono (by norm_num [weight, Finsupp.single_apply, coordWeight]; decide)
    · split
      · exact (fits_X 0).mono (by norm_num [weight, Finsupp.single_apply, coordWeight]; decide)
      · simpa only [map_one] using (fits_C (1 : Polynomial R))
  rw [polyRow_eq]
  exact (hf.mul (fits_equation scalar (fun t => fits_C _) lam y (polyResult lam y i₁ i₂ i₃).bVal coordWeight 70 _ hn hm hs
    (fun j hj => fits_result lam y i₁ i₂ i₃ j (Or.inl hj)))).mono hle⟩

theorem fits_row (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R) (i : Fin 19) :
    Fits 23 (polyRow lam y i₁ i₂ i₃ i) :=
  (verified_fits_row lam y i₁ i₂ i₃ i).down

theorem columnIndex_injective : Function.Injective columnIndex := by
  have h : ∀ i j : Fin 16, columnPowers i = columnPowers j → i = j := by decide +kernel
  intro i j hij
  apply h
  have h₀ := DFunLike.congr_fun hij 0
  have h₁ := DFunLike.congr_fun hij 1
  have h₂ := DFunLike.congr_fun hij 2
  exact Prod.ext h₀ (Prod.ext h₁ h₂)

theorem index_of_weight_le (e : Fin 3 →₀ ℕ) (h : weight e ≤ 23) :
    ∃ j, columnIndex j = e := by
  unfold weight at h
  have check : ∀ b c d : Fin 4, 6*b.val + 7*c.val + 10*d.val ≤ 23 →
      ∃ j, columnPowers j = (b.val,c.val,d.val) := by decide
  obtain ⟨j,hj⟩ := check ⟨e 0, by omega⟩ ⟨e 1, by omega⟩ ⟨e 2, by omega⟩ h
  refine ⟨j, ?_⟩
  ext i
  fin_cases i <;> simp [columnIndex, hj]

theorem polyRow_support (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R) (i : Fin 19) :
    (polyRow lam y i₁ i₂ i₃ i).support ⊆ Finset.univ.image columnIndex := by
  classical
  intro e he
  obtain ⟨j,rfl⟩ := index_of_weight_le e (fits_row lam y i₁ i₂ i₃ i e he)
  exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩

theorem eval_polyRow (lam : R) (y : ℕ → R) (i₁ i₂ i₃ a b c d : R) (i : Fin 19) :
    (polyRow lam y i₁ i₂ i₃ i).eval₂ (Polynomial.evalRingHom a) ![b,c,d] =
    rowFactor b c i * (runElim lam y i₁ i₂ i₃ a b c d).freeEq (rowNumber i) := by
  let φ : PolyBCD R →+* R := MvPolynomial.eval₂Hom (Polynomial.evalRingHom a) ![b,c,d]
  have h := (map_runElim φ (scalar lam) (scalar ∘ y) (scalar i₁) (scalar i₂) (scalar i₃)
    (MvPolynomial.C Polynomial.X) (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)).2
  have he := congrFun h (rowNumber i)
  change φ (rowFactor (MvPolynomial.X 0) (MvPolynomial.X 1) i * _) = _
  rw [map_mul]
  simpa [φ, scalar, Function.comp_def, rowFactor, apply_ite φ,
    apply_ite (MvPolynomial.eval₂ _ _)] using
    congrArg (fun z => rowFactor b c i * z) he

theorem polyMatrix_mulVec (lam : R) (y : ℕ → R) (i₁ i₂ i₃ a b c d : R)
    (h : ∀ n ∈ freeIndices, (runElim lam y i₁ i₂ i₃ a b c d).freeEq n = 0) :
    (polyMatrix lam y i₁ i₂ i₃).map (Polynomial.eval a) *ᵥ monomVec b c d = 0 := by
  classical
  funext i
  let P := polyRow lam y i₁ i₂ i₃ i
  let term := fun e => (P.coeff e).eval a * ∏ k, (![b,c,d] : Fin 3 → R) k ^ e k
  change (∑ j, term (columnIndex j)) = 0
  rw [← Finset.sum_image (g := columnIndex) (f := term) (fun _ _ _ _ h => columnIndex_injective h)]
  rw [← Finset.sum_subset (polyRow_support lam y i₁ i₂ i₃ i) (fun e _ hₑ => by
    change e ∉ P.support at hₑ
    simp [term, MvPolynomial.notMem_support_iff.mp hₑ])]
  have he := eval_polyRow lam y i₁ i₂ i₃ a b c d i
  rw [h _ ((by decide : ∀ i : Fin 19, rowNumber i ∈ freeIndices) i), mul_zero,
    MvPolynomial.eval₂_eq'] at he
  exact he

end XiongElim

namespace XiongDegree

open Polynomial Matrix
open scoped BigOperators

variable {K : Type*} [Field K]

/-- A zero entry imposes no inequality on an integer potential. -/
def DegLE (p : Polynomial K) (z : ℤ) := p ≠ 0 → (p.natDegree : ℤ) ≤ z

theorem det_degree_of_potentials {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n (Polynomial K)) (r t : n → ℤ) (bound : ℕ)
    (h : ∀ i j, DegLE (M i j) (r i + t j))
    (hs : ∑ i, r i + ∑ j, t j ≤ (bound : ℤ)) : M.det.natDegree ≤ bound := by
  classical
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  have hp : (∏ i, M (σ i) i).natDegree ≤ bound := by
    by_cases hz : ∃ i, M (σ i) i = 0
    · obtain ⟨i,hi⟩ := hz
      have hzero : (∏ j, M (σ j) j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
      rw [hzero, Polynomial.natDegree_zero]
      exact Nat.zero_le _
    · push Not at hz
      have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h (σ i) i (hz i))
      rw [Finset.sum_add_distrib, Equiv.sum_comp] at hh
      have hb : ∑ i, (M (σ i) i).natDegree ≤ bound := by exact_mod_cast hh.trans hs
      exact (Polynomial.natDegree_prod_le _ _).trans hb
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with sg | sg
  · simpa only [sg, one_smul] using hp
  · simpa only [sg, Units.neg_smul, one_smul, Polynomial.natDegree_neg] using hp

abbrev Square (K : Type*) [Field K] := Matrix (Fin 16) (Fin 16) (Polynomial K)

section Operations
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def addColumn (M : Matrix ι ι (Polynomial K)) (dst src : ι) (p : Polynomial K) :=
  M.updateCol dst (fun i => M i dst + p • M i src)

noncomputable def scaleColumn (M : Matrix ι ι (Polynomial K)) (j : ι) :=
  M.updateCol j ((Polynomial.X : Polynomial K) • fun i => M i j)

theorem det_addColumn (M : Matrix ι ι (Polynomial K)) (i j : ι) (h : i ≠ j) (p : Polynomial K) :
    (addColumn M i j p).det = M.det := Matrix.det_updateCol_add_smul_self M h p

theorem det_scaleColumn (M : Matrix ι ι (Polynomial K)) (j : ι) :
    (scaleColumn M j).det = Polynomial.X * M.det := by
  rw [scaleColumn, Matrix.det_updateCol_smul, Matrix.updateCol_eq_self]

/-- Scale three destination columns by X before adding their source columns.
This clears the Laurent denominators and multiplies the determinant by X cubed. -/
noncomputable def transform (M : Matrix ι ι (Polynomial K)) (u v : K)
    (b bc bcd bcc d dd cd : ι) :=
  let h := Polynomial.C (u^2-v+1)
  let N := scaleColumn (scaleColumn (scaleColumn M bc) bcd) bcc
  let N := addColumn N b d (-Polynomial.C u * Polynomial.X)
  let N := addColumn N bc cd (-Polynomial.C u * Polynomial.X^2)
  let N := addColumn N bc d h
  let N := addColumn N bcd dd h
  addColumn N bcc cd h

theorem det_transform (M : Matrix ι ι (Polynomial K)) (u v : K)
    (b bc bcd bcc d dd cd : ι) (h₁ : b ≠ d) (h₂ : bc ≠ cd) (h₃ : bc ≠ d)
    (h₄ : bcd ≠ dd) (h₅ : bcc ≠ cd) :
    (transform M u v b bc bcd bcc d dd cd).det = Polynomial.X^3 * M.det := by
  simp only [transform, det_addColumn _ _ _ h₅, det_addColumn _ _ _ h₄,
    det_addColumn _ _ _ h₃, det_addColumn _ _ _ h₂, det_addColumn _ _ _ h₁, det_scaleColumn]
  ring

end Operations

noncomputable def sheared (M : Square K) (u v : K) := transform M u v 7 9 10 11 1 2 4

theorem det_sheared (M : Square K) (u v : K) :
    (sheared M u v).det = Polynomial.X^3 * M.det :=
  det_transform M u v 7 9 10 11 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)

def shift (j : Fin 16) : ℤ := if j=9 ∨ j=10 ∨ j=11 then 1 else 0

def minorRows (k : Fin 4) (i : Fin 16) : Fin 19 := Fin.ofNat 19 ((0x9460f7358b41cc520c4093dcd62d4941cc520c4083dac5a928398a4188207b9ac5a928398a418820 >>> (5*(16*k.val+i.val))) % 32)

def rowPotential (k : Fin 4) (i : Fin 16) : ℤ := (((0x6db6db492499692492249250492491249298492491249298 >>> (3*(16*k.val+i.val))) % 8) : ℤ) - 3

def colPotential (k : Fin 4) (i : Fin 16) : ℤ := (((0x1103002240224146221410335033525722141033503352572214103350335257 >>> (4*(16*k.val+i.val))) % 16) : ℤ) - 0

def minorBound : Fin 4 → ℕ := ![23,23,23,24]

theorem potential_sum (k : Fin 4) :
    ∑ i, rowPotential k i + ∑ j, (colPotential k j + shift j) = (minorBound k : ℤ) + 3 := by
  exact (by decide : ∀ k : Fin 4, ∑ i, rowPotential k i +
    ∑ j, (colPotential k j + shift j) = (minorBound k : ℤ) + 3) k

theorem minor_degree_of_entries (M : Matrix (Fin 19) (Fin 16) (Polynomial K))
    (u v : K) (k : Fin 4)
    (h : ∀ i j, DegLE (sheared (M.submatrix (minorRows k) id) u v i j)
      (rowPotential k i + (colPotential k j + shift j))) :
    (M.submatrix (minorRows k) id).det.natDegree ≤ minorBound k := by
  let N := M.submatrix (minorRows k) id
  have ht := det_degree_of_potentials (sheared N u v) (rowPotential k)
    (fun j => colPotential k j + shift j) (minorBound k + 3) h
    (by simpa using (potential_sum k).le)
  rw [det_sheared] at ht
  change N.det.natDegree ≤ minorBound k
  by_cases hn : N.det = 0
  · simp [hn]
  · rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hn,
        Polynomial.natDegree_X_pow] at ht
    omega

end XiongDegree

namespace XiongElim

open scoped BigOperators
open Matrix
variable {R S : Type*} [CommRing R] [CommRing S]

private theorem column_add_iff (i j k : Fin 16) :
    columnIndex i + columnIndex j = columnIndex k ↔
    columnPowers i + columnPowers j = columnPowers k := by
  constructor
  · intro h
    exact Prod.ext (DFunLike.congr_fun h 0)
      (Prod.ext (DFunLike.congr_fun h 1) (DFunLike.congr_fun h 2))
  · intro h
    ext t
    fin_cases t
    · exact congrArg Prod.fst h
    · exact congrArg (fun p => p.2.1) h
    · exact congrArg (fun p => p.2.2) h

private noncomputable def verified_coeff_product (p q : PolyBCD R) (k : Fin 16) : PLift ((p*q).coeff (columnIndex k) = ((rawPairs k).map (fun ij =>
      p.coeff (columnIndex ij.1) * q.coeff (columnIndex ij.2))).sum) := ⟨by
  classical
  have hn := pairTable.property.1
  have hm := pairTable.property.2
  have hweight (k) : weight (columnIndex k) ≤ 23 := by
    change 6*(columnPowers k).1 + 7*(columnPowers k).2.1 + 10*(columnPowers k).2.2 ≤ 23
    exact (by decide : ∀ j, 6*(columnPowers j).1 + 7*(columnPowers j).2.1 +
      10*(columnPowers j).2.2 ≤ 23) k
  rw [MvPolynomial.coeff_mul, ← List.sum_toFinset _ (hn k)]
  symm
  apply Finset.sum_bij (fun ij _ => (columnIndex ij.1, columnIndex ij.2))
  · intro ij hij
    exact Finset.HasAntidiagonal.mem_antidiagonal.mpr ((column_add_iff ..).mpr ((hm ..).mp (List.mem_toFinset.mp hij)))
  · intro i _ j _ h
    exact Prod.ext (columnIndex_injective (congrArg Prod.fst h))
      (columnIndex_injective (congrArg Prod.snd h))
  · intro xy hxy
    have ha := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
    have hw := hweight k
    rw [← ha] at hw
    have hadd : weight (xy.1+xy.2) = weight xy.1 + weight xy.2 := by simp [weight, Nat.mul_add]; omega
    rw [hadd] at hw
    obtain ⟨i,hi⟩ := index_of_weight_le xy.1 (by omega)
    obtain ⟨j,hj⟩ := index_of_weight_le xy.2 (by omega)
    refine ⟨(i,j), List.mem_toFinset.mpr ((hm ..).mpr ((column_add_iff ..).mp ?_)), Prod.ext hi hj⟩
    simpa only [hi,hj] using ha
  · intros
    rfl⟩

theorem coeff_product (p q : PolyBCD R) (k : Fin 16) :
    (p*q).coeff (columnIndex k) = ((rawPairs k).map (fun ij =>
      p.coeff (columnIndex ij.1) * q.coeff (columnIndex ij.2))).sum :=
  (verified_coeff_product p q k).down

/-- Additional product terms for the five linear forms. A triple (t,i,j)
contributes X to the power t times feature i of the first factor and feature j of the second.
The two rules for the fourth form give separate upper bounds for the same polynomial. -/
def extraRules (flip : Bool) : Fin 5 → List (ℕ × Fin 21 × Fin 21) := ![
  [(0,0,16),(0,16,0)],
  [(0,0,17),(0,17,0),(1,3,16),(1,16,3)],
  [(0,0,18),(0,18,0),(1,3,7),(1,7,3)],
  (if flip then [(0,0,19),(0,19,0),(1,3,8),(1,8,3),(1,4,7),(1,7,4),(0,18,1),(1,1,9)] else [(0,0,19),(0,19,0),(1,3,8),(1,8,3),(1,4,7),(1,7,4),(0,1,18),(1,9,1)]),
  [(0,0,20),(0,20,0),(0,3,18),(0,18,3),(1,5,7),(1,7,5)]]

def widen (i : Fin 16) : Fin 21 := ⟨i, by omega⟩

def rules (flip : Bool) (k : Fin 21) : List (ℕ × Fin 21 × Fin 21) :=
  if hk : k.val < 16 then (rawPairs ⟨k,hk⟩).map (fun ij => (0,widen ij.1,widen ij.2))
  else extraRules flip ⟨k.val-16, by omega⟩

/-- Slots 0 through 15 are ordinary coefficients. The remaining slots hold
Φ₁, XΦ₂, XΦ₂′, XΦ₃, and XΦ₄, so every entry is an ordinary polynomial. -/
noncomputable def feature (u v : R) (p : PolyBCD R) (k : Fin 21) : Polynomial R :=
  let c := fun j => p.coeff (columnIndex j)
  let x := Polynomial.X
  let z := Polynomial.C u
  let h := Polynomial.C (u^2-v+1)
  if hk : k.val < 16 then c ⟨k,hk⟩ else
    (![c 7-z*x*c 1, x*c 9-z*x^2*c 4+h*c 1, x*c 9+h*c 1,
      x*c 10+h*c 2, x*c 11+h*c 4] : Fin 5 → Polynomial R) ⟨k.val-16, by omega⟩

theorem feature_raw (u v : R) (p : PolyBCD R) (j : Fin 16) :
    feature u v p (widen j) = p.coeff (columnIndex j) := by
  simp [feature, widen, j.isLt]

private noncomputable def check_feature_product (u v : R) (p q : PolyBCD R) (k : Fin 21) (flip : Bool) : PLift (feature u v (p*q) k = ((rules flip k).map (fun t =>
      Polynomial.X^t.1 * feature u v p t.2.1 * feature u v q t.2.2)).sum) := ⟨by
  by_cases hk : k.val < 16
  · simp only [feature, dif_pos hk, rules, List.map_map]
    rw [coeff_product]
    congr 1
    apply List.map_congr_left
    intro a _
    simp [widen, a.1.isLt, a.2.isLt]
  · have h : k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 := by
      omega
    rcases h with rfl | rfl | rfl | rfl | rfl <;> cases flip <;>
      simp [feature,rules,extraRules,coeff_product,rawPairs,Fin.reduceFinMk] <;> ring⟩

theorem feature_product (u v : R) (p q : PolyBCD R) (k : Fin 21) (flip : Bool) :
    feature u v (p*q) k = ((rules flip k).map (fun t =>
      Polynomial.X^t.1 * feature u v p t.2.1 * feature u v q t.2.2)).sum := by
  exact (check_feature_product u v p q k flip).down

abbrev Profile := Fin 21 → ℕ
def Short (n : ℕ) (p : Polynomial R) := p ≠ 0 → p.natDegree < n
def HasProfile (u v : R) (g : Profile) (p : PolyBCD R) := ∀ j, Short (g j) (feature u v p j)

theorem Short.mono {a b : ℕ} {p : Polynomial R} (h : Short a p) (h' : a ≤ b) : Short b p :=
  fun hp => (h hp).trans_le h'

theorem short_zero (n : ℕ) : Short n (0 : Polynomial R) := fun h => (h rfl).elim

theorem Short.add {n : ℕ} {p q : Polynomial R} (hp : Short n p) (hq : Short n q) :
    Short n (p+q) := by
  by_cases h : p = 0
  · simpa [h] using hq
  by_cases h' : q = 0
  · simpa [h'] using hp
  exact fun _ => (Polynomial.natDegree_add_le _ _).trans_lt (max_lt (hp h) (hq h'))

theorem Short.neg {n : ℕ} {p : Polynomial R} (hp : Short n p) : Short n (-p) := by
  simpa [Short] using hp

theorem Short.scalar {n : ℕ} {p : Polynomial R} (hp : Short n p) (a : R) :
    Short n (Polynomial.C a * p) := by
  intro hn
  exact (Polynomial.natDegree_C_mul_le _ _).trans_lt (hp (right_ne_zero_of_mul hn))

def capMul (t a b : ℕ) := if a=0 ∨ b=0 then 0 else t+a+b-1

theorem short_product {a b : ℕ} {p q : Polynomial R} (hp : Short a p) (hq : Short b q) (t : ℕ) :
    Short (capMul t a b) (Polynomial.X^t * p * q) := by
  intro hn
  have hp' := hp (right_ne_zero_of_mul (left_ne_zero_of_mul hn))
  have hq' := hq (right_ne_zero_of_mul hn)
  have he := Polynomial.natDegree_mul_le (p := Polynomial.X^t*p) (q := q)
  have hf := Polynomial.natDegree_mul_le (p := Polynomial.X^t) (q := p)
  have hx := Polynomial.natDegree_X_pow_le (R := R) t
  unfold capMul
  split <;> omega

private noncomputable def verified_feature_add (u v : R) (p q : PolyBCD R) (k) : PLift (feature u v (p+q) k = feature u v p k + feature u v q k) := ⟨by
  by_cases hk : k.val < 16
  · simp [feature,hk,MvPolynomial.coeff_add]
  · have H : k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 := by omega
    rcases H with rfl|rfl|rfl|rfl|rfl <;> simp [feature, MvPolynomial.coeff_add] <;> ring⟩

theorem feature_add (u v : R) (p q : PolyBCD R) (k) :
    feature u v (p+q) k = feature u v p k + feature u v q k :=
  (verified_feature_add u v p q k).down

private noncomputable def verified_feature_scale (u v t : R) (p : PolyBCD R) (k) : PLift (feature u v (scalar t * p) k = Polynomial.C t * feature u v p k) := ⟨by
  by_cases hk : k.val < 16
  · simp [feature,hk,scalar,MvPolynomial.coeff_C_mul]
  · have H : k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 := by omega
    rcases H with rfl|rfl|rfl|rfl|rfl <;> simp [feature, scalar, MvPolynomial.coeff_C_mul] <;> ring⟩

theorem feature_scale (u v t : R) (p : PolyBCD R) (k) :
    feature u v (scalar t * p) k = Polynomial.C t * feature u v p k :=
  (verified_feature_scale u v t p k).down

theorem feature_zero (u v : R) (k) : feature u v 0 k = 0 := by
  simpa using feature_scale u v 0 (0 : PolyBCD R) k

theorem HasProfile.mono {u v : R} {A B : Profile} {p : PolyBCD R} (h : HasProfile u v A p)
    (hle : ∀ i, A i ≤ B i) : HasProfile u v B p := fun i => (h i).mono (hle i)

theorem HasProfile.add {u v : R} {A : Profile} {p q : PolyBCD R}
    (h : HasProfile u v A p) (g : HasProfile u v A q) : HasProfile u v A (p+q) := by
  intro k
  rw [feature_add]
  exact (h k).add (g k)

theorem profile_zero (u v : R) (A : Profile) : HasProfile u v A 0 := by
  intro k
  rw [feature_zero]
  exact short_zero _

theorem HasProfile.scale {u v : R} {A : Profile} {p : PolyBCD R}
    (h : HasProfile u v A p) (r : R) : HasProfile u v A (scalar r * p) := by
  intro k
  rw [feature_scale]
  exact (h k).scalar _

theorem HasProfile.neg {u v : R} {A : Profile} {p : PolyBCD R}
    (h : HasProfile u v A p) : HasProfile u v A (-p) := by
  have he : scalar (-1 : R) * p = -p := by rw [map_neg, map_one]; ring
  rw [← he]
  exact h.scale _

theorem HasProfile.sub {u v : R} {A : Profile} {p q : PolyBCD R}
    (h : HasProfile u v A p) (g : HasProfile u v A q) : HasProfile u v A (p-q) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem profile_sum {ι : Type*} (s : Finset ι) (f : ι → PolyBCD R) (u v : R) (A : Profile)
    (h : ∀ i ∈ s, HasProfile u v A (f i)) : HasProfile u v A (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using profile_zero u v A
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

def ProdOK (A B D : Profile) : Prop :=
  ∀ k, ∃ flip : Bool, ∀ t ∈ rules flip k, capMul t.1 (A t.2.1) (B t.2.2) ≤ D k

theorem HasProfile.mul {u v : R} {A B D : Profile} {p q : PolyBCD R}
    (hf : HasProfile u v A p) (hg : HasProfile u v B q) (hc : ProdOK A B D) :
    HasProfile u v D (p*q) := by
  intro k
  obtain ⟨flip,hh⟩ := hc k
  rw [feature_product u v p q k flip]
  let terms := fun t : ℕ × Fin 21 × Fin 21 =>
    (Polynomial.X^(t.1) * feature u v p t.2.1 * feature u v q t.2.2)
  have aux (l : List (ℕ × Fin 21 × Fin 21)) (hl : ∀ t ∈ l, Short (D k) (terms t)) :
      Short (D k) (l.map terms).sum := by
    induction l with
    | nil => exact short_zero _
    | cons t l ih => exact (hl t (by simp)).add (ih (fun j hj => hl j (by simp [hj])))
  exact aux _ (fun t ht => (short_product (hf _) (hg _) t.1).mono (hh t ht))

/-- Each hexadecimal digit stores a coefficient length. Zero means the polynomial
vanishes. A positive digit n allows degrees strictly below n. The least significant
digit is slot zero. All bounds below are verified against the recurrence. -/
def unpack (n : ℕ) (j : Fin 21) : ℕ := (n >>> (4*j.val)) % 16

def coordProfile (i : ℕ) (j : Fin 21) := (0x204450000000200020040204452214103350000000225400200214001335000225452214214361335257004452204003350000000204451103103250224046214452214114360325257214450010010300020240204452204004360325057214452214113350224246204400100103000000000214452214113350224246204452204003350224046204452214103350000000214450010010300020240104341103103250224046004452204003350204046204452214103350224046204400100103000224000204452214103350000000004452204003350204046204452214103350224046204452214103350000000104341103103250224046003340003003250204046104341103103250224046104300100103000224000104341103103250224046000000000000200000000104341103103250224046104341103103250224046003341103002240000000003340003003250204046104341103103250224046104300100103000224000103340000000100010030003340003003250204046003341103002240000000103341103003250214046103341103003250214046003340002002040000000103341103002240113035100300000000000010000003341103002240103035003340002002040003035003341103002240103035003341103002240000000002230002002140103035002230002002040003035000000000000100000000002200000001000103000002230002002140103035002230002002040003035002230002002140103035002230002002140103035002230001001030000000002230000000000000020002230001001030002024002200000001000000000001120001001030002024000020000000020002004001120001001030002024001120001001030002024001120000000000000010000020000000020000000000010000000010001003000000000000000001000000010000000010000000000000000000000000002000000000000000000001000000000000000000000 >>> (4*(21*i+j.val))) % 16

def convProfile (i : ℕ) (j : Fin 21) := (0x225452214214361335257225452214214361335257225452214214361335257214452214114360325257214452214114360325257214452214114360325257214452214114360325257214452214114360325257214452214113350224246214452214113350224246214452214113350224246214452214113350224246214452214113350224246214452214113350224246204452214103350224046204452214103350224046204452214103350224046204452214103350224046204452214103350224046204452214103350224046204452214103350224046204452214103350224046104341103103250224046104341103103250224046104341103103250224046104341103103250224046104341103103250224046104341103103250224046104341103103250224046104341103103250224046104341103103250224046104341103103250224046104341103103250224046104341103103250224046103341103003250214046103341103003250214046103341103003250214046103341103003250214046103341103003250214046103341103002240113035103341103002240113035103341103002240113035003341103002240103035003341103002240103035003341103002240103035003341103002240103035002230002002140103035002230002002140103035002230002002140103035002230002002140103035002230002002140103035002230002002140103035002230002002140103035002230002002140103035002230001001030002024002230001001030002024002230001001030002024002220001001030002024001120001001030002024001120001001030002024001120001001030002024001120001001030002024001120000000020001013000020000000020001003000010000000010001003000010000000010001002000010000000010000002000000000000000000002000000000000000000001000000000000000000000000000000000000000000 >>> (4*(21*i+j.val))) % 16

def rowProfile (i : ℕ) (j : Fin 21) := (0x225452214214361335257225452214214361335257214452214114360325257214452214114360325257214452214113350224246214452214113350224246214452214103350224146204452214103350224046204452214103350224046204452214103350224046104341103103250224046104341103103250224046104341103103250224046104341103103250224046104341103103250224046103341103003250214046204452214103350000000225400200214001335000002230002002140103035 >>> (4*(21*i+j.val))) % 16

def EqOK (n : ℕ) (D : Profile) :=
  let m := (splitPair n).1
  let s := (splitPair n).2
  (∀ j, convProfile n j ≤ D j) ∧ ProdOK (coordProfile m) (convProfile s) D ∧
  ProdOK (coordProfile s) (convProfile m) D ∧ ProdOK (convProfile m) (convProfile s) D

set_option maxRecDepth 8192 in
private noncomputable def check_convProfile_le (i n : ℕ) (hi : 0 < i) (hin : i < n) (hn : n ≤ 70) : PLift (∀ j, coordProfile i j ≤ convProfile n j) := ⟨by
  have up : ∀ n : Fin 70, ∀ j, convProfile n j ≤ convProfile (n.val+1) j := by
    have H : (List.finRange 70).all (fun n => (List.finRange 21).all (fun j => decide (convProfile n j ≤ convProfile (n.val+1) j))) := by decide +kernel
    exact fun n j => of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp H n (List.mem_finRange _)) j (List.mem_finRange _))
  have now : ∀ i : Fin 70, 0 < i.val → ∀ j, coordProfile i j ≤ convProfile (i.val+1) j := by decide +kernel
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i = n
    · subst n
      exact now ⟨i, by omega⟩ hi
    · exact fun j => (ih (by omega) (by omega) j).trans (up ⟨n, by omega⟩ j)⟩

private theorem convProfile_le (i n : ℕ) (hi : 0 < i) (hin : i < n) (hn : n ≤ 70) :
    ∀ j, coordProfile i j ≤ convProfile n j := by
  exact (check_convProfile_le i n hi hin hn).down

def InProfile (u v : R) (b : ℕ → PolyBCD R) (n : ℕ) :=
  ∀ i, i ≤ n ∨ i = 7 → HasProfile u v (coordProfile i) (b i)

theorem profile_equation (u v lam : R) (y : ℕ → R) (b : ℕ → PolyBCD R) (n hi : ℕ) (D : Profile)
    (hw : InProfile u v b hi) (hok : EqOK n D) (hn : n ≤ hi) (hl : hi ≤ 70)
    (hm : (splitPair n).1 ≤ hi) (hs : (splitPair n).2 ≤ hi) :
    HasProfile u v D (equation (scalar lam) (scalar ∘ y) b n) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hok
  have hc (t) (ht : t ≤ hi) : HasProfile u v (convProfile t) (convolution (scalar ∘ y) b t) := by
    apply profile_sum
    intro i hi'
    obtain ⟨hp,hq⟩ := Finset.mem_Ico.mp hi'
    exact ((hw i (Or.inl (by omega))).mono (convProfile_le i t hp hq (by omega))).scale _
  have last := ((hc _ hm).mul (hc _ hs) h₃).scale lam
  simpa only [equation, mul_assoc] using
    ((((hc n hn).mono h₀).sub ((hw _ (Or.inl hm)).mul (hc _ hs) h₁)).sub
        ((hw _ (Or.inl hs)).mul (hc _ hm) h₂)).sub last

def Block.ProfileCheck (q : Block) :=
  (∀ i : Fin (q.hi+1), q.lo < i.val → i.val ≠ 7 → 1 < (splitPair i).2 →
    ProdOK (coordProfile (splitPair i).1) (coordProfile (splitPair i).2) (coordProfile i)) ∧
  (∀ j k, EqOK (q.rows j) (coordProfile (q.holes k)))

def allF {n : ℕ} (f : Fin n → Bool) := (List.finRange n).all f
theorem allF_spec {n : ℕ} {f : Fin n → Bool} (h : allF f) (j : Fin n) : f j :=
  List.all_eq_true.mp h j (List.mem_finRange j)

def termsOK (A B D : Profile) (k : Fin 21) (flip : Bool) :=
  (rules flip k).all fun t => decide (capMul t.1 (A t.2.1) (B t.2.2) ≤ D k)

def productOK (A B D : Profile) := allF fun k => termsOK A B D k false || termsOK A B D k true
theorem productOK_sound (A B D : Profile) (h : productOK A B D) : ProdOK A B D := by
  intro k
  have H := allF_spec h k
  simp only [Bool.or_eq_true] at H
  rcases H with H|H
  · exact ⟨false,fun t ht => of_decide_eq_true (List.all_eq_true.mp H t ht)⟩
  · exact ⟨true,fun t ht => of_decide_eq_true (List.all_eq_true.mp H t ht)⟩

def rowOK (n : ℕ) (D : Profile) :=
  let (m,k) := splitPair n
  allF (fun j => decide (convProfile n j ≤ D j)) && productOK (coordProfile m) (convProfile k) D &&
    productOK (coordProfile k) (convProfile m) D && productOK (convProfile m) (convProfile k) D

theorem rowOK_sound (n : ℕ) (D : Profile) (h : rowOK n D) : EqOK n D := by
  simp only [rowOK,Bool.and_eq_true] at h
  exact ⟨fun j => of_decide_eq_true (allF_spec h.1.1.1 j),productOK_sound _ _ _ h.1.1.2,
    productOK_sound _ _ _ h.1.2,productOK_sound _ _ _ h.2⟩

def profileOK (q : Block) :=
  allF (fun t : Fin (q.hi-q.lo) =>
    let i := q.lo+1+t.val
    decide (i=7 ∨ (splitPair i).2≤1) || productOK (coordProfile (splitPair i).1) (coordProfile (splitPair i).2) (coordProfile i)) &&
  allF fun j => allF fun k => rowOK (q.rows j) (coordProfile (q.holes k))

theorem profileOK_sound (q : Block) (hc : profileOK q) : q.ProfileCheck := by
  simp only [profileOK,Bool.and_eq_true] at hc
  refine ⟨?_,fun j k => rowOK_sound _ _ (allF_spec (allF_spec hc.2 j) k)⟩
  intro i h gt hp
  let t : Fin (q.hi-q.lo) := ⟨i.val-(q.lo+1),by have := i.isLt; omega⟩
  have E : q.lo + 1 + t.val = i.val := by dsimp [t]; omega
  have H := allF_spec hc.1 t
  rw [E,Bool.or_eq_true] at H
  rcases H with e|e
  · rcases of_decide_eq_true e with e|e <;> omega
  · exact productOK_sound _ _ _ e

private theorem profile_base (q : Block) (shape : q.Shape)
    (chk : ∀ i : Fin (q.hi+1), q.lo < i.val → i.val ≠ 7 → 1 < (splitPair i).2 →
      ProdOK (coordProfile (splitPair i).1) (coordProfile (splitPair i).2) (coordProfile i))
    (u v : R) (old : ℕ → PolyBCD R) (hw : InProfile u v old q.lo) :
    InProfile u v (q.base old) q.hi := by
  obtain ⟨hl,hh,hinj,hc,hr⟩ := shape
  intro i hi
  by_cases h : i ≤ q.lo ∨ i = 7
  · simpa only [Block.base, if_pos h] using hw i h
  · have hhi : i ≤ q.hi := hi.resolve_right (fun h₇ => h (Or.inr h₇))
    simp only [Block.base, if_neg h]
    split
    · rename_i hs
      have h₀ : q.lo < i := by omega
      have h₇ : i ≠ 7 := fun h₇ => h (Or.inr h₇)
      rcases hc ⟨i, by omega⟩ h₀ h₇ with hj | hm
      · obtain ⟨j,hj⟩ := hj
        change q.holes j = i at hj
        rw [← hj, (hh j).2.2] at hs
        omega
      · exact (hw _ (Or.inl hm.2.1)).mul (hw _ (Or.inl hm.2.2)) (chk ⟨i,by omega⟩ h₀ h₇ hs)
    · exact profile_zero u v _ 

theorem profile_step (q : Block) (shape : q.Shape) (chk : q.ProfileCheck)
    (u v lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R) (old : ℕ → PolyBCD R) (hw : InProfile u v old q.lo) :
    InProfile u v (q.step (scalar lam) (scalar ∘ y) (scalar i₁) (scalar i₂) (scalar i₃) old) q.hi := by
  have hb := profile_base q shape chk.1 u v old hw
  obtain ⟨hl,hh,hinj,hc,hr⟩ := shape
  have hsolve (k : Fin q.size) : HasProfile u v (coordProfile (q.holes k))
      (q.solve (scalar lam) (scalar ∘ y) (scalar i₁) (scalar i₂) (scalar i₃) old k) := by
    have ha := (scalar (R := R)).map_adjugate (q.mat y)
    rw [map_mat] at ha
    have hentry (i j) : scalar ((q.mat y).adjugate i j) = (q.mat (scalar ∘ y)).adjugate i j :=
      congrFun (congrFun ha i) j
    have hi : scalar (q.inverse i₁ i₂ i₃) = q.inverse (scalar i₁) (scalar i₂) (scalar i₃) := by
      simp only [Block.inverse, apply_ite (scalar (R := R)), map_one]
    unfold Block.solve
    rw [← hi]
    apply HasProfile.scale
    change HasProfile _ _ _ (∑ j, _)
    apply profile_sum
    intro j _
    dsimp only
    rw [← hentry k j]
    obtain ⟨hn,hs,hm,hj⟩ := hr j
    obtain ⟨hp,hq,hn',_⟩ := splitPair_spec _ (hn.trans hl) hs
    have h₁ := (Nat.le_mul_of_pos_right (splitPair (q.rows j)).1 hq).trans (hn'.le.trans hn)
    have h₂ := (Nat.le_mul_of_pos_left (splitPair (q.rows j)).2 hp).trans (hn'.le.trans hn)
    exact (profile_equation u v lam y (q.base old) _ _ _ hb (chk.2 j k) hn hl h₁ h₂).neg.scale _
  intro i hi
  apply (hb i hi).add
  apply profile_sum
  intro j _
  split
  · rename_i h
    rw [← h]
    exact hsolve j
  · exact profile_zero u v _

noncomputable def afterSeven (lam : R) (y : ℕ → R) (i₁ i₂ i₃ a b c d : R) : ℕ → R :=
  (skipBlock 7).step lam y i₁ i₂ i₃ ((unitBlock 5).step lam y i₁ i₂ i₃ (initial a b c d))

noncomputable def afterFifteen (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R) : ℕ → PolyBCD R :=
  let f := scalar (R := R)
  block1.step (f lam) (f ∘ y) (f i₁) (f i₂) (f i₃) (afterSeven (f lam) (f ∘ y)
    (f i₁) (f i₂) (f i₃) (MvPolynomial.C Polynomial.X) (MvPolynomial.X 0)
    (MvPolynomial.X 1) (MvPolynomial.X 2))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private noncomputable def check_profile_from_fifteen (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R)
    (seed : InProfile (y 2) (y 3) (afterFifteen lam y i₁ i₂ i₃) 15) : PLift (InProfile (y 2) (y 3) (polyResult lam y i₁ i₂ i₃).bVal 70) := ⟨by
  have next (q : Block) (s : q.Shape) (c : q.ProfileCheck) {old : ℕ → PolyBCD R}
      (h : InProfile (y 2) (y 3) old q.lo) :=
    profile_step q s c (y 2) (y 3) lam y i₁ i₂ i₃ old h
  have t4 := next (block2) shape_block2 (profileOK_sound _ (by decide +kernel)) seed
  have t5 := next (unitBlock 23) shape_unitBlock_23 (profileOK_sound _ (by decide +kernel)) t4
  have t6 := next (unitBlock 25) shape_unitBlock_25 (profileOK_sound _ (by decide +kernel)) t5
  have t7 := next (unitBlock 27) shape_unitBlock_27 (profileOK_sound _ (by decide +kernel)) t6
  have t8 := next (unitBlock 29) shape_unitBlock_29 (profileOK_sound _ (by decide +kernel)) t7
  have t9 := next (block3) shape_block3 (profileOK_sound _ (by decide +kernel)) t8
  have t10 := next (skipBlock 35) shape_skipBlock_35 (profileOK_sound _ (by decide +kernel)) t9
  have t11 := next (skipBlock 36) shape_skipBlock_36 (profileOK_sound _ (by decide +kernel)) t10
  have t12 := next (unitBlock 37) shape_unitBlock_37 (profileOK_sound _ (by decide +kernel)) t11
  have t13 := next (skipBlock 39) shape_skipBlock_39 (profileOK_sound _ (by decide +kernel)) t12
  have t14 := next (skipBlock 40) shape_skipBlock_40 (profileOK_sound _ (by decide +kernel)) t13
  have t15 := next (unitBlock 41) shape_unitBlock_41 (profileOK_sound _ (by decide +kernel)) t14
  have t16 := next (unitBlock 43) shape_unitBlock_43 (profileOK_sound _ (by decide +kernel)) t15
  have t17 := next (skipBlock 45) shape_skipBlock_45 (profileOK_sound _ (by decide +kernel)) t16
  have t18 := next (skipBlock 46) shape_skipBlock_46 (profileOK_sound _ (by decide +kernel)) t17
  have t19 := next (unitBlock 47) shape_unitBlock_47 (profileOK_sound _ (by decide +kernel)) t18
  have t20 := next (unitBlock 49) shape_unitBlock_49 (profileOK_sound _ (by decide +kernel)) t19
  have t21 := next (skipBlock 51) shape_skipBlock_51 (profileOK_sound _ (by decide +kernel)) t20
  have t22 := next (skipBlock 52) shape_skipBlock_52 (profileOK_sound _ (by decide +kernel)) t21
  have t23 := next (unitBlock 53) shape_unitBlock_53 (profileOK_sound _ (by decide +kernel)) t22
  have t24 := next (skipBlock 55) shape_skipBlock_55 (profileOK_sound _ (by decide +kernel)) t23
  have t25 := next (skipBlock 56) shape_skipBlock_56 (profileOK_sound _ (by decide +kernel)) t24
  have t26 := next (skipBlock 57) shape_skipBlock_57 (profileOK_sound _ (by decide +kernel)) t25
  have t27 := next (skipBlock 58) shape_skipBlock_58 (profileOK_sound _ (by decide +kernel)) t26
  have t28 := next (unitBlock 59) shape_unitBlock_59 (profileOK_sound _ (by decide +kernel)) t27
  have t29 := next (unitBlock 61) shape_unitBlock_61 (profileOK_sound _ (by decide +kernel)) t28
  have t30 := next (skipBlock 63) shape_skipBlock_63 (profileOK_sound _ (by decide +kernel)) t29
  have t31 := next (unitBlock 64) shape_unitBlock_64 (profileOK_sound _ (by decide +kernel)) t30
  have t32 := next (skipBlock 66) shape_skipBlock_66 (profileOK_sound _ (by decide +kernel)) t31
  have t33 := next (unitBlock 67) shape_unitBlock_67 (profileOK_sound _ (by decide +kernel)) t32
  have t34 := next (skipBlock 69) shape_skipBlock_69 (profileOK_sound _ (by decide +kernel)) t33
  have t35 := next (skipBlock 70) shape_skipBlock_70 (profileOK_sound _ (by decide +kernel)) t34
  simp only [polyResult, runElim_eq]
  exact t35⟩

theorem profile_from_fifteen (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R)
    (seed : InProfile (y 2) (y 3) (afterFifteen lam y i₁ i₂ i₃) 15) :
    InProfile (y 2) (y 3) (polyResult lam y i₁ i₂ i₃).bVal 70 := by
  exact (check_profile_from_fifteen lam y i₁ i₂ i₃ seed).down

def seedFive (lam : R) (y : ℕ → R) (a b c : R) : R :=
  a*(y 2+a)+b+lam*(y 2+a)-(y 5+y 4*a+y 3*b+y 2*c)

def earlySlots (a b c d e : R) : ℕ → R
  | 1 => 1
  | 2 => a
  | 3 => b
  | 4 => c
  | 5 => e
  | 6 => a*b
  | 7 => d
  | 10 => a*e
  | 12 => c*b
  | 14 => a*d
  | 15 => b*e
  | _ => 0

private theorem unit_step (n : ℕ) (lam : R) (y old : ℕ → R) (i₁ i₂ i₃ : R) (i : ℕ) :
    (unitBlock n).step lam y i₁ i₂ i₃ old i =
    (unitBlock n).base old i +
    (if n = i then -equation lam y ((unitBlock n).base old) (n+1) else 0) := by
  let q := unitBlock n
  let rhs : Fin 1 → R := fun j => -equation lam y (q.base old) (q.rows j)
  have he : (q.mat y).adjugate *ᵥ rhs = rhs :=
    (congrArg (fun M : Matrix (Fin 1) (Fin 1) R => M *ᵥ rhs) (Matrix.adjugate_fin_one (q.mat y))).trans
      (Matrix.one_mulVec rhs)
  change q.base old i + ∑ j : Fin 1, (if n = i then 1 * ((q.mat y).adjugate *ᵥ rhs) j else 0) = _
  rw [Fin.sum_univ_one, he, one_mul]
  rfl

private theorem skip_step (n : ℕ) (lam : R) (y old : ℕ → R) (i₁ i₂ i₃ : R) (i : ℕ) :
    (skipBlock n).step lam y i₁ i₂ i₃ old i = (skipBlock n).base old i := by
  change _ + (∑ j : Fin 0, _) = _
  rw [Fin.sum_univ_zero, add_zero]

private noncomputable def verified_five_eq (lam : R) (y : ℕ → R) (hy : y 1 = 1) (a b c d : R) : PLift (-equation lam y ((unitBlock 5).base (initial a b c d)) 6 = seedFive lam y a b c) := ⟨by
  have e₂ : Finset.Ico 1 2 = {1} := by decide
  have e₃ : Finset.Ico 1 3 = {1,2} := by decide
  have e₆ : Finset.Ico 1 6 = {1,2,3,4,5} := by decide
  simp [equation, splitPair, convolution, e₂, e₃, e₆, Block.base, unitBlock, initial, hy, seedFive]
  ring⟩

private theorem five_eq (lam : R) (y : ℕ → R) (hy : y 1 = 1) (a b c d : R) :
    -equation lam y ((unitBlock 5).base (initial a b c d)) 6 = seedFive lam y a b c :=
  (verified_five_eq lam y hy a b c d).down

private noncomputable def verified_early_base (lam : R) (y : ℕ → R) (hy : y 1 = 1) (i₁ i₂ i₃ a b c d : R)
    (n : ℕ) (hn : n ≤ 15) : PLift (block1.base (afterSeven lam y i₁ i₂ i₃ a b c d) n =
    earlySlots a b c d (seedFive lam y a b c) n) := ⟨by
  have hunit (i : ℕ) := unit_step 5 lam y (initial a b c d) i₁ i₂ i₃ i
  simp only [show 5+1 = 6 by decide, five_eq lam y hy] at hunit
  have hs (i : ℕ) : afterSeven lam y i₁ i₂ i₃ a b c d i =
      (if i ≤ 6 ∨ i = 7 then (unitBlock 5).step lam y i₁ i₂ i₃ (initial a b c d) i
       else (skipBlock 7).base ((unitBlock 5).step lam y i₁ i₂ i₃ (initial a b c d)) i) := by
    rw [afterSeven, skip_step]
    split <;> rename_i hh
    · exact if_pos hh
    · rfl
  change (if n ≤ 7 ∨ n = 7 then afterSeven lam y i₁ i₂ i₃ a b c d n else
    if 1 < (splitPair n).2 then afterSeven lam y i₁ i₂ i₃ a b c d (splitPair n).1 * afterSeven lam y i₁ i₂ i₃ a b c d (splitPair n).2 else 0) = _
  interval_cases n <;> simp only [splitPair] <;> simp only [hs, hunit] <;> norm_num [Nat.shiftRight_eq_div_pow,Block.base, unitBlock,
    splitPair, initial, earlySlots]⟩

private theorem early_base (lam : R) (y : ℕ → R) (hy : y 1 = 1) (i₁ i₂ i₃ a b c d : R)
    (n : ℕ) (hn : n ≤ 15) :
    block1.base (afterSeven lam y i₁ i₂ i₃ a b c d) n =
    earlySlots a b c d (seedFive lam y a b c) n :=
  (verified_early_base lam y hy i₁ i₂ i₃ a b c d n hn).down

/-- Scalar generators for the first four residuals. Generator 10 retains
the coupled terms that cancel in the first two sheared columns. -/
def template (u v a b c d : R) : Fin 13 → R := ![
  1,a,a^2,a^3,b,a*b,c,a*c,d,b^2,-u*a^2*b-a*d+(u^2-v+1)*b*c,a^2*b,b*c]

def templateCoeffs (lam : R) (y : ℕ → R) : Fin 4 → List (R × Fin 13) := ![
  [((y 3) - (y 5) + 1,2),
   ((y 2) - (y 4),5),
   (1,7),
   (-(y 2)*(y 5) + (y 2) + (y 3)*lam - lam*(y 5) + lam + (y 4)*(y 5) - (y 8),1),
   ((y 2)*lam + (y 3)*(y 5) - (y 3) - (y 5) - (y 7) + 1,4),
   ((y 2)*(y 5) - (y 2) + lam - (y 6),6),
   (-(y 3),8),
   (-(y 2)*lam*(y 5) + (y 2)*lam + lam*(y 4) + (y 5)^2 - (y 5) - (y 9),0)],
  [(-(y 2),3),
   (-(y 2)^2 + (y 2)*(y 4) - (y 7),2),
   ((y 2)*(y 3) + lam - (y 6),5),
   ((y 2)^2 + 1,7),
   ((y 2)*(y 5) - (y 2)*(y 7) + (y 3)*lam - lam*(y 7) + (y 4)*(y 7) - (y 10),1),
   (1,9),
   ((y 2)*lam + (y 3)*(y 7) + (y 3) - (y 7) - (y 9),4),
   ((y 2)*(y 7) + (y 2) - (y 8),6),
   (-(y 5),8),
   ((y 2)*(y 3)*lam - (y 2)*lam*(y 7) + (y 5)*(y 7) - (y 11),0)],
  [((y 2) - (y 4),3),
   (1,11),
   ((y 2)^2 + 2*(y 2)*lam - 2*(y 2)*(y 4) - lam*(y 4) + (y 4)^2 + (y 5) - (y 9),2),
   (-(y 2)*(y 3) + (y 2) + (y 3)*(y 4) + lam - (y 8),5),
   (-(y 2)^2 + (y 2)*(y 4) + (y 3),7),
   (2*(y 2)^2*lam + (y 2)*lam^2 - 2*(y 2)*lam*(y 4) - (y 2)*(y 5) - (y 2)*(y 9) + lam*(y 5) - lam*(y 9) + (y 4)*(y 5) + (y 4)*(y 9) + (y 6) - (y 12),1),
   (-(y 2),12),
   (-(y 2)*(y 3)*lam + (y 2)*lam + (y 3)*(y 9) + lam*(y 4) - (y 9) - (y 11),4),
   (-(y 2)^2*lam + (y 2)*(y 9) + (y 3)*lam - (y 10),6),
   (-(y 7) + 1,8),
   ((y 2)^2*lam^2 - (y 2)*lam*(y 5) - (y 2)*lam*(y 9) + lam*(y 6) + (y 5)*(y 9) - (y 13),0)],
  [(1,10),
   (-(y 2)^2 + (y 2)*(y 4) - (y 5) + 1,3),
   (-(y 2)^3 - 2*(y 2)^2*lam + 2*(y 2)^2*(y 4) + (y 2)*lam*(y 4) - (y 2)*(y 4)^2 - 2*(y 2)*(y 5) + (y 2)*(y 9) + 2*(y 2) + (y 3)*lam - lam*(y 5) + lam + (y 4)*(y 5) - (y 4) - (y 10),2),
   ((y 2)^2*(y 3) - (y 2)^2 - (y 2)*(y 3)*(y 4) + (y 2)*(y 8) + (y 3)*(y 5) - (y 5) - (y 9) + 1,5),
   ((y 2)^3 - (y 2)^2*(y 4) - (y 2)*(y 3) + (y 2)*(y 5) - (y 2) + lam,7),
   (-2*(y 2)^3*lam - (y 2)^2*lam^2 + 2*(y 2)^2*lam*(y 4) + (y 2)^2*(y 5) + (y 2)^2*(y 9) + (y 2)^2 + (y 2)*(y 3)*lam - 2*(y 2)*lam*(y 5) + (y 2)*lam*(y 9) + 2*(y 2)*lam - (y 2)*(y 4)*(y 5) - (y 2)*(y 4)*(y 9) - (y 2)*(y 4) - (y 2)*(y 6) - (y 2)*(y 10) + (y 2)*(y 12) + lam*(y 4) - lam*(y 10) + (y 4)*(y 10) + (y 5)^2 - (y 5) - (y 13),1),
   ((y 2),9),
   ((y 2)^2*(y 3)*lam - (y 2)*(y 3)*(y 9) - (y 2)*(y 3) - (y 2)*lam*(y 4) + (y 2)*(y 9) + (y 2)*(y 11) + (y 2) + (y 3)*(y 10) + (y 4) - (y 10) - (y 12),4),
   ((y 2)^3*lam - (y 2)^2*(y 9) - (y 2)^2 - (y 2)*(y 3)*lam + (y 2)*lam + 2*(y 2)*(y 10) - (y 11),6),
   ((y 2)*(y 7) - (y 2) - (y 8),8),
   (-(y 2)^3*lam^2 + (y 2)^2*lam*(y 5) + (y 2)^2*lam*(y 9) + (y 2)^2*lam + (y 2)*lam*(y 4) - (y 2)*lam*(y 6) - (y 2)*lam*(y 10) - (y 2)*(y 5)*(y 9) - (y 2)*(y 5) + (y 2)*(y 13) + (y 5)*(y 10) - (y 14),0)]]

def mixedRhs (rhs : Fin 4 → R) (u : R) (k : Fin 4) :=
  if k = 3 then rhs 3 - u*rhs 2 else rhs k

set_option maxHeartbeats 1500000 in
private noncomputable def check_early_expansion (lam : R) (y : ℕ → R) (hy : y 1 = 1) (a b c d : R) (k : Fin 4) : PLift (mixedRhs (fun j => -equation lam y (earlySlots a b c d (seedFive lam y a b c)) (block1.rows j))
      (y 2) k =
    ((templateCoeffs lam y k).map (fun t => t.1 * template (y 2) (y 3) a b c d t.2)).sum) := ⟨by
  have e2 : Finset.Ico 1 2 = {1} := by decide
  have e3 : Finset.Ico 1 3 = {1,2} := by decide
  have e4 : Finset.Ico 1 4 = {1,2,3} := by decide
  have e5 : Finset.Ico 1 5 = {1,2,3,4} := by decide
  have e7 : Finset.Ico 1 7 = {1,2,3,4,5,6} := by decide
  have e10 : Finset.Ico 1 10 = {1,2,3,4,5,6,7,8,9} := by decide
  have e12 : Finset.Ico 1 12 = {1,2,3,4,5,6,7,8,9,10,11} := by decide
  have e14 : Finset.Ico 1 14 = {1,2,3,4,5,6,7,8,9,10,11,12,13} := by decide
  have e15 : Finset.Ico 1 15 = {1,2,3,4,5,6,7,8,9,10,11,12,13,14} := by decide
  fin_cases k <;> simp +decide [mixedRhs, equation, splitPair, convolution, block1, templateCoeffs,
    earlySlots, seedFive, template, hy, e2,e3,e4,e5,e7,e10,e12,e14,e15] <;> ring⟩

private theorem early_expansion (lam : R) (y : ℕ → R) (hy : y 1 = 1) (a b c d : R) (k : Fin 4) :
    mixedRhs (fun j => -equation lam y (earlySlots a b c d (seedFive lam y a b c)) (block1.rows j))
      (y 2) k =
    ((templateCoeffs lam y k).map (fun t => t.1 * template (y 2) (y 3) a b c d t.2)).sum := by
  exact (check_early_expansion lam y hy a b c d k).down

noncomputable def cell (j : Fin 16) (t : Polynomial R) : PolyBCD R :=
  MvPolynomial.monomial (columnIndex j) t

theorem cell_repr (j : Fin 16) (t : Polynomial R) :
    cell j t = MvPolynomial.C t * MvPolynomial.X 0 ^ (columnPowers j).1 *
      MvPolynomial.X 1 ^ (columnPowers j).2.1 * MvPolynomial.X 2 ^ (columnPowers j).2.2 := by
  simp only [cell, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
    MvPolynomial.monomial_mul, mul_one]
  apply congrArg (fun m => MvPolynomial.monomial m t)
  ext i
  fin_cases i <;> simp +decide [columnIndex]

theorem cell_coeff (i j : Fin 16) (t : Polynomial R) :
    (cell i t).coeff (columnIndex j) = if i=j then t else 0 := by
  simp [cell, MvPolynomial.coeff_monomial, columnIndex_injective.eq_iff]

noncomputable def seedCells (u v : R) : Fin 13 → PolyBCD R :=
  let x := Polynomial.X
  ![cell 0 1,cell 0 x,cell 0 (x^2),cell 0 (x^3),cell 7 1,cell 7 x,cell 3 1,cell 3 x,
    cell 1 1,cell 12 1, cell 7 (-Polynomial.C u*x^2) + cell 1 (-x) +
    cell 9 (Polynomial.C (u^2-v+1)),cell 7 (x^2),cell 9 1]

private noncomputable def verified_seedCells_eq (u v : R) (j : Fin 13) : PLift (seedCells u v j = template (scalar u) (scalar v) (MvPolynomial.C Polynomial.X)
      (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) j) := ⟨by
  fin_cases j <;> simp [template, seedCells, cell_repr, columnPowers, scalar]
  all_goals ring⟩

theorem seedCells_eq (u v : R) (j : Fin 13) :
    seedCells u v j = template (scalar u) (scalar v) (MvPolynomial.C Polynomial.X)
      (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) j :=
  (verified_seedCells_eq u v j).down

def templateProfile (i : Fin 13) : Profile := unpack ((![0x1,
  0x2,
  0x3,
  0x4,
  0x10000000010000000,
  0x20000000020000000,
  0x1000,
  0x2000,
  0x1120000000000000010,
  0x1000000000000,
  0x1030000020,
  0x30000000030000000,
  0x2200000001000000000] : Fin 13 → ℕ) i)

private theorem short_succ {p : Polynomial R} {n : ℕ} (h : p.natDegree ≤ n) : Short (n+1) p :=
  fun _ => by omega

private theorem raw_bound (g : Profile) (m j : Fin 16) (t : Polynomial R) (h : Short (g (widen m)) t) :
    Short (g (widen j)) ((cell m t).coeff (columnIndex j)) := by
  rw [cell_coeff]; split_ifs with he
  · subst j; exact h
  · exact short_zero _

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private noncomputable def check_seedCells_profile [Nontrivial R] (u v : R) (i : Fin 13) : PLift (HasProfile u v (templateProfile i) (seedCells u v i)) := ⟨by
  intro k
  by_cases hk : k.val < 16
  · let j : Fin 16 := ⟨k.val,hk⟩
    change Short (templateProfile i (widen j)) (feature u v (seedCells u v i) (widen j))
    rw [feature_raw]
    fin_cases i <;>
      simp only [seedCells]
    all_goals repeat' apply Short.add
    all_goals apply raw_bound
    all_goals simp +decide [templateProfile,widen,unpack,Nat.shiftRight_eq_div_pow]
    all_goals apply short_succ
    all_goals compute_degree!
  · have hh : k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl <;> fin_cases i <;>
      simp +decide [feature, seedCells, cell_coeff, MvPolynomial.coeff_add, templateProfile, unpack,
        Nat.shiftRight_eq_div_pow] <;>
      first | exact short_zero _ |
        (apply short_succ; compute_degree!) |
        (convert (short_zero _ (R := R)) using 1; ring)⟩

theorem seedCells_profile [Nontrivial R] (u v : R) (i : Fin 13) :
    HasProfile u v (templateProfile i) (seedCells u v i) := by
  exact (check_seedCells_profile u v i).down

private noncomputable def check_templateCoeffs_map (φ : R →+* S) (lam : R) (y : ℕ → R) (k : Fin 4) : PLift (templateCoeffs (φ lam) (φ ∘ y) k =
      (templateCoeffs lam y k).map (fun p => (φ p.1,p.2))) := ⟨by
  fin_cases k <;> simp [templateCoeffs, map_ofNat]⟩

private theorem templateCoeffs_map (φ : R →+* S) (lam : R) (y : ℕ → R) (k : Fin 4) :
    templateCoeffs (φ lam) (φ ∘ y) k =
      (templateCoeffs lam y k).map (fun p => (φ p.1,p.2)) := by
  exact (check_templateCoeffs_map φ lam y k).down

private theorem template_tags (lam : R) (y : ℕ → R) (k : Fin 4) (t : R × Fin 13)
    (ht : t ∈ templateCoeffs lam y k) : k = 2 ∨ t.2.val ≤ 10 := by
  let tags : Fin 4 → List (Fin 13) := ![[2,5,7,1,4,6,8,0],[3,2,5,7,1,9,4,6,8,0],[3,11,2,5,7,1,12,4,6,8,0],[10,3,2,5,7,1,9,4,6,8,0]]
  have eq : (templateCoeffs lam y k).map Prod.snd = tags k := by fin_cases k <;> rfl
  have hm := List.mem_map_of_mem (f := Prod.snd) ht
  rw [eq] at hm
  exact (by decide : ∀ i j, j ∈ tags i → i=2 ∨ j.val ≤ 10) k t.2 hm

private theorem early_rhs_profile [Nontrivial R] (lam : R) (y : ℕ → R) (hy : y 1 = 1) (i₁ i₂ i₃ : R) (k : Fin 4) :
    let f := scalar (R := R)
    let old := afterSeven (f lam) (f ∘ y) (f i₁) (f i₂) (f i₃) (MvPolynomial.C Polynomial.X)
      (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
    let rhs := fun j : Fin 4 => -equation (f lam) (f ∘ y) (block1.base old) (block1.rows j)
    HasProfile (y 2) (y 3) (coordProfile (if k=2 then 13 else 8)) (mixedRhs rhs (f (y 2)) k) := by
  let f := scalar (R := R)
  let a : PolyBCD R := MvPolynomial.C Polynomial.X
  let b : PolyBCD R := MvPolynomial.X 0
  let c : PolyBCD R := MvPolynomial.X 1
  let d : PolyBCD R := MvPolynomial.X 2
  let old := afterSeven (f lam) (f ∘ y) (f i₁) (f i₂) (f i₃) a b c d
  let rhs := fun j : Fin 4 => -equation (f lam) (f ∘ y) (block1.base old) (block1.rows j)
  change HasProfile _ _ _ (mixedRhs rhs _ k)
  have hy' : (f ∘ y) 1 = 1 := by simp [hy]
  let base := earlySlots a b c d (seedFive (f lam) (f ∘ y) a b c)
  have heb (i) (hi : i ≤ 15) : block1.base old i = base i :=
    early_base _ _ hy' _ _ _ _ _ _ _ i hi
  have hc' (i) (hi : i ≤ 15) : convolution (f ∘ y) (block1.base old) i = convolution (f ∘ y) base i :=
    conv_congr _ (fun j hj => heb j (by omega))
  have hrhs : rhs = fun j => -equation (f lam) (f ∘ y) base (block1.rows j) := by
    funext j
    have ch : ∀ j, block1.rows j ≤ 15 ∧ (splitPair (block1.rows j)).1 ≤ 15 ∧
        (splitPair (block1.rows j)).2 ≤ 15 := by decide
    obtain ⟨hl,hm,hs⟩ := ch j
    simp only [rhs, equation, hc' _ hl, hc' _ hm, hc' _ hs, heb _ hm, heb _ hs]
  rw [hrhs]
  change HasProfile _ _ _ (mixedRhs _ ((f ∘ y) 2) _)
  dsimp only [base]
  erw [early_expansion (f lam) (f ∘ y) hy' a b c d k]
  rw [templateCoeffs_map, List.map_map]
  let D := coordProfile (if k=2 then 13 else 8)
  have htag : ∀ (i : Fin 4) (t : Fin 13), (i=2 ∨ t.val ≤ 10) →
      ∀ j, templateProfile t j ≤ coordProfile (if i=2 then 13 else 8) j := by decide
  have hs (l : List (R × Fin 13)) (hl : ∀ t ∈ l, k=2 ∨ t.2.val ≤ 10) :
      HasProfile (y 2) (y 3) D ((l.map (fun t => f t.1 * seedCells (y 2) (y 3) t.2)).sum) := by
    induction l with
    | nil => exact profile_zero _ _ _
    | cons t l ih =>
      exact (((seedCells_profile _ _ _).mono (htag k t.2 (hl t (by simp)))).scale t.1).add
        (ih (fun t ht => hl t (by simp [ht])))
  simpa only [seedCells_eq, Function.comp_def, f, a, b, c, d, D] using hs _ (template_tags lam y k)

private theorem block1_column (y : ℕ → R) (hy : y 1 = 1) (j : Fin 4) :
    (block1.mat y).adjugate j (2 : Fin 4) + y 2 * (block1.mat y).adjugate j (3 : Fin 4) =
      if j=3 then (block1.mat y).det else 0 := by
  let A : Matrix (Fin 4) (Fin 4) R := block1.mat y
  have hm := congrFun (congrFun (Matrix.adjugate_mul A) j) (3 : Fin 4)
  have h0 : A 0 3 = 0 := by simp [A, Block.mat, block1, kernelCoeff]
  have h1 : A 1 3 = 0 := by simp [A, Block.mat, block1, kernelCoeff]
  have h2 : A 2 3 = 1 := by simpa [A, Block.mat, block1, kernelCoeff] using hy
  have h3 : A 3 3 = y 2 := by simp [A, Block.mat, block1, kernelCoeff]
  simp only [Matrix.mul_apply, Fin.sum_univ_four, h0,h1,h2,h3,mul_zero,zero_add,mul_one,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite] at hm
  change A.adjugate j 2 + y 2 * A.adjugate j 3 = if j=3 then A.det else 0
  simpa [mul_comm] using hm

private theorem mix_dot (f : R →+* S) (c : Fin 4 → R) (v : Fin 4 → S) (u : R) :
    (∑ j, f (c j)*v j) =
    f (c 0)*mixedRhs v (f u) 0 + f (c 1)*mixedRhs v (f u) 1 +
    f (c 3)*mixedRhs v (f u) 3 + f (c 2+u*c 3)*mixedRhs v (f u) 2 := by
  simp +decide [Fin.sum_univ_four, mixedRhs]
  ring

private theorem profile_initial [Nontrivial R] (u v : R) :
    InProfile u v (initial (MvPolynomial.C Polynomial.X : PolyBCD R)
      (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)) 4 := by
  have ht (i) := seedCells_profile u v i
  simp only [seedCells_eq] at ht
  intro i hi
  rcases hi with hi | rfl
  · interval_cases i
    · exact profile_zero u v _
    · exact (ht 0).mono (by decide)
    · exact (ht 1).mono (by decide)
    · exact (ht 4).mono (by decide)
    · exact (ht 6).mono (by decide)
  · exact (ht 8).mono (by decide)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private noncomputable def verified_afterFifteen_profile [Nontrivial R] (lam : R) (y : ℕ → R) (hy : y 1 = 1) (i₁ i₂ i₃ : R) : PLift (InProfile (y 2) (y 3) (afterFifteen lam y i₁ i₂ i₃) 15) := ⟨by
  let f := scalar (R := R)
  let u := y 2
  let v := y 3
  let old := afterSeven (f lam) (f ∘ y) (f i₁) (f i₂) (f i₃) (MvPolynomial.C Polynomial.X)
    (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
  have st (q : Block) (s : q.Shape) (chk : q.ProfileCheck) {bs : ℕ → PolyBCD R}
      (h : InProfile u v bs q.lo) := profile_step q s chk u v lam y i₁ i₂ i₃ bs h
  have h5 := st (unitBlock 5) shape_unitBlock_5
    (profileOK_sound _ (by decide +kernel)) (profile_initial u v)
  have h7 : InProfile u v old 7 := st (skipBlock 7) shape_skipBlock_7
    (profileOK_sound _ (by decide +kernel)) h5
  have hb := profile_base block1 shape_block1 (by unfold ProdOK; decide +kernel) u v old h7
  let rhs := fun k : Fin 4 => -equation (f lam) (f ∘ y) (block1.base old) (block1.rows k)
  have hr (k : Fin 4) : HasProfile u v (coordProfile (if k=2 then 13 else 8)) (mixedRhs rhs (f u) k) :=
    early_rhs_profile lam y hy i₁ i₂ i₃ k
  let A : Matrix (Fin 4) (Fin 4) R := block1.mat y
  have ha := f.map_adjugate (block1.mat y)
  rw [map_mat] at ha
  have hentry (i j : Fin 4) : f (A.adjugate i j) = (block1.mat (f ∘ y)).adjugate i j :=
    congrFun (congrFun ha i) j
  have hsol (j : Fin 4) : HasProfile u v (coordProfile (block1.holes j))
      (block1.solve (f lam) (f ∘ y) (f i₁) (f i₂) (f i₃) old j) := by
    change HasProfile _ _ _ (scalar i₁ * ∑ k : Fin 4, (block1.mat (f ∘ y)).adjugate j k * rhs k)
    apply HasProfile.scale
    simp only [← hentry, mix_dot f (A.adjugate j) rhs u]
    have hcol : A.adjugate j 2 + u*A.adjugate j 3 = if j=3 then A.det else 0 :=
      block1_column y hy j
    rw [hcol]
    have mono : ∀ j : Fin 4, ∀ k, coordProfile 8 k ≤ coordProfile (block1.holes j) k := by decide +kernel
    have common (k : Fin 4) (hk : k ≠ 2) : HasProfile u v (coordProfile (block1.holes j))
        (mixedRhs rhs (f u) k) := by
      have hk' := hr k
      rw [if_neg hk] at hk'
      exact hk'.mono (mono j)
    apply HasProfile.add
    · exact (((common 0 (by decide)).scale _).add ((common 1 (by decide)).scale _)).add
        ((common 3 (by decide)).scale _)
    · by_cases hj : j=3
      · subst j
        rw [if_pos rfl]
        exact (hr 2).scale _
      · simp only [if_neg hj, map_zero, zero_mul]
        exact profile_zero _ _ _
  intro i hi
  apply (hb i hi).add
  apply profile_sum
  intro j _
  split
  · rename_i h
    rw [← h]
    exact hsol j
  · exact profile_zero _ _ _⟩

theorem afterFifteen_profile [Nontrivial R] (lam : R) (y : ℕ → R) (hy : y 1 = 1) (i₁ i₂ i₃ : R) :
    InProfile (y 2) (y 3) (afterFifteen lam y i₁ i₂ i₃) 15 :=
  (verified_afterFifteen_profile lam y hy i₁ i₂ i₃).down

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private noncomputable def verified_polyRow_profile [Nontrivial R] (lam : R) (y : ℕ → R) (hy : y 1 = 1)
    (i₁ i₂ i₃ : R) (i : Fin 19) : PLift (HasProfile (y 2) (y 3) (rowProfile i) (polyRow lam y i₁ i₂ i₃ i)) := ⟨by
  have hw := profile_from_fifteen lam y i₁ i₂ i₃ (afterFifteen_profile lam y hy i₁ i₂ i₃)
  have hchk : ∀ i : Fin 19, rowNumber i ≤ 70 ∧ (splitPair (rowNumber i)).1 ≤ 70 ∧
      (splitPair (rowNumber i)).2 ≤ 70 ∧ EqOK (rowNumber i) (rowProfile (if i=1 ∨ i=2 then 0 else i.val)) := by
    unfold EqOK ProdOK
    decide +kernel
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hchk i
  have he := profile_equation (y 2) (y 3) lam y _ _ _ _ hw h₄ h₁ (by decide) h₂ h₃
  have init := profile_initial (y 2) (y 3)
  rw [polyRow_eq]
  unfold rowFactor
  by_cases hc : i=1
  · subst i
    rw [if_pos rfl]
    exact (init 4 (Or.inl (by decide))).mul he (by unfold ProdOK; decide +kernel)
  by_cases hb : i=2
  · subst i
    rw [if_neg hc, if_pos rfl]
    exact (init 3 (Or.inl (by decide))).mul he (by unfold ProdOK; decide +kernel)
  rw [if_neg hc, if_neg hb, one_mul]
  have hi : ¬(i=1 ∨ i=2) := not_or_intro hc hb
  rw [if_neg hi] at he
  exact he⟩

theorem polyRow_profile [Nontrivial R] (lam : R) (y : ℕ → R) (hy : y 1 = 1)
    (i₁ i₂ i₃ : R) (i : Fin 19) :
    HasProfile (y 2) (y 3) (rowProfile i) (polyRow lam y i₁ i₂ i₃ i) :=
  (verified_polyRow_profile lam y hy i₁ i₂ i₃ i).down

end XiongElim

namespace XiongElim

open XiongDegree

private def eachFin {n : ℕ} (f : Fin n → Bool) := (List.finRange n).all f

private theorem eachFin_sound {n : ℕ} {f : Fin n → Bool} (h : eachFin f) (i : Fin n) : f i :=
  List.all_eq_true.mp h i (List.mem_finRange i)

private def degreeSlots : { f : Fin 16 → Fin 21 //
    ∀ k i j, rowProfile (minorRows k i) (f j) = 0 ∨
      (rowProfile (minorRows k i) (f j) : ℤ)-1 ≤
        rowPotential k i + (colPotential k j + shift j) } :=
  ⟨fun j => if j=7 then 16 else if j=9 then 17 else if j=10 then 19 else if j=11 then 20 else widen j, by
    let pred (k : Fin 4) (i j : Fin 16) := decide
      (let v := rowProfile (minorRows k i) (if j=7 then 16 else if j=9 then 17 else if j=10 then 19 else if j=11 then 20 else widen j)
       v=0 ∨ (v : ℤ)-1 ≤ rowPotential k i + (colPotential k j + shift j))
    have h : eachFin (fun k => eachFin (fun i => eachFin (pred k i))) := by decide +kernel
    intro k i j
    exact of_decide_eq_true (eachFin_sound (eachFin_sound (eachFin_sound h k) i) j)⟩

abbrev shearedSlot := degreeSlots.val

variable {K : Type*} [Field K]

private noncomputable def verified_sheared_entry (lam : K) (y : ℕ → K) (i₁ i₂ i₃ : K)
    (ix : Fin 16 → Fin 19) (i j : Fin 16) : PLift (sheared ((polyMatrix lam y i₁ i₂ i₃).submatrix ix id) (y 2) (y 3) i j =
    feature (y 2) (y 3) (polyRow lam y i₁ i₂ i₃ (ix i)) (shearedSlot j)) := ⟨by
  by_cases h : j=7 ∨ j=9 ∨ j=10 ∨ j=11
  · rcases h with rfl|rfl|rfl|rfl <;>
      simp +decide [sheared, transform, scaleColumn, addColumn,
      Matrix.submatrix_apply, polyMatrix, feature, shearedSlot, degreeSlots, smul_eq_mul] <;> ring
  · push Not at h
    obtain ⟨h7,h9,h10,h11⟩ := h
    simp [sheared,transform,scaleColumn,addColumn,h7,h9,h10,h11,
      shearedSlot,degreeSlots,feature_raw,polyMatrix,Matrix.submatrix_apply]⟩

private theorem sheared_entry (lam : K) (y : ℕ → K) (i₁ i₂ i₃ : K)
    (ix : Fin 16 → Fin 19) (i j : Fin 16) :
    sheared ((polyMatrix lam y i₁ i₂ i₃).submatrix ix id) (y 2) (y 3) i j =
    feature (y 2) (y 3) (polyRow lam y i₁ i₂ i₃ (ix i)) (shearedSlot j) :=
  (verified_sheared_entry lam y i₁ i₂ i₃ ix i j).down

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem polyMatrix_minor_degree (lam : K) (y : ℕ → K) (hy : y 1 = 1)
    (i₁ i₂ i₃ : K) (k : Fin 4) :
    ((polyMatrix lam y i₁ i₂ i₃).submatrix (minorRows k) id).det.natDegree ≤ minorBound k := by
  apply minor_degree_of_entries _ (y 2) (y 3)
  intro i j
  rw [sheared_entry]
  intro hn
  have hp := polyRow_profile lam y hy i₁ i₂ i₃ (minorRows k i) (shearedSlot j) hn
  have ok := degreeSlots.property
  specialize ok k i j
  change rowProfile (minorRows k i) (shearedSlot j) = 0 ∨ (rowProfile (minorRows k i) (shearedSlot j) : ℤ)-1 ≤ rowPotential k i + (colPotential k j + shift j) at ok
  omega

end XiongElim

namespace XiongBridge

def Multiplicative (b : ℕ → ℂ) : Prop :=
  b 1 = 1 ∧ ∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n → b (m*n) = b m * b n

noncomputable def product (k : ℕ) (b : ℕ → ℂ) (n : ℕ) : ℂ :=
  b n + (XiongBernoulli.lamQ k : ℂ) * ∑ i ∈ Finset.Ico 1 n,
    (ArithmeticFunction.sigma (2*k-1) i : ℂ) * b (n-i)

end XiongBridge

namespace XiongBridge

open XiongBernoulli XiongTransfer

def sigmaField {p : ℕ} (k i : ℕ) : ZMod p := ArithmeticFunction.sigma (2*k-1) i

def fastY {p : ℕ} (k i : ℕ) : ZMod p := sigmaFast (2*k-1) i

theorem fastY_eq (p k : ℕ) : fastY (p := p) k = sigmaField k := by
  funext i; simp only [fastY,sigmaField,sigmaFast_eq]

variable {p : ℕ} [Fact p.Prime]

theorem localize_modEq {q : ℚ} {r : ZMod p} (h : ModEqP p q r) :
    ∃ hq : q ∈ pIntSubring p, toZMod p ⟨q,hq⟩ = r := by
  obtain ⟨a,b,hb,hq,hr⟩ := h
  have hm : q ∈ pIntSubring p :=
    ⟨a,b,hb,by change q = (a : ℚ) * (b : ℚ)⁻¹; simpa only [div_eq_mul_inv] using hq⟩
  have hbq : (b : ℚ) ≠ 0 := by
    exact_mod_cast (show b ≠ 0 from fun e => hb (e ▸ dvd_zero _))
  have hm' : (⟨q,hm⟩ : pIntSubring p) * (b : pIntSubring p) = (a : pIntSubring p) := by
    apply Subtype.ext
    exact (eq_div_iff hbq).1 hq
  refine ⟨hm, mul_left_cancel₀ (mt (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb) ?_⟩
  simpa only [map_mul,map_intCast,hr,mul_comm (toZMod p _)] using congrArg (toZMod p) hm'

theorem sigmaField_eq {k k0 : ℕ} (hk : 0 < k) (hk0 : 0 < k0)
    (he : 2*k ≡ 2*k0 [MOD p-1]) :
    sigmaField (p := p) k = sigmaField k0 := by
  funext i
  simp only [sigmaField, ArithmeticFunction.sigma_apply,Nat.cast_sum,Nat.cast_pow]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hz : (d : ZMod p) = 0
  · simp [hz,show 2*k-1 ≠ 0 by omega,show 2*k0-1 ≠ 0 by omega]
  have h : 2*k-1 ≡ 2*k0-1 [MOD p-1] := by
    apply Nat.ModEq.add_right_cancel' 1
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ 2*k),Nat.sub_add_cancel (by omega : 1 ≤ 2*k0)] using he
  rw [← pow_mod_orderOf,← pow_mod_orderOf (d : ZMod p) (2*k0-1)]
  exact congrArg _ (h.of_dvd (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hz)))

def lambdaField (p g k0 : ℕ) : ZMod p :=
  if 2*k0 = p-1 then 0 else
    -(2 : ZMod p)*((g : ZMod p)^(2*k0)-1)*(voronoiSum p g (2*k0))⁻¹

theorem weight_reduction {g k k0 : ℕ} (hp : 2 < p) (hg : 0 < g) (hgp : g < p)
    (hk : 0 < k) (hk0 : 0 < k0) (hle : 2*k0 ≤ p-1) (he : 2*k ≡ 2*k0 [MOD p-1])
    (huv : 2*k0 < p-1 → (g : ZMod p)^(2*k0)-1 ≠ 0 ∧ voronoiSum p g (2*k0) ≠ 0) :
    lamQ k ≠ 0 ∧ ∃ hm : lamQ k ∈ pIntSubring p,
      toZMod p ⟨lamQ k,hm⟩ = lambdaField p g k0 := by
  have H : bernoulli (2*k) ≠ 0 ∧ ModEqP p (lamQ k) (lambdaField p g k0) := by
    by_cases h : 2*k0 = p-1
    · have hd : p-1 ∣ 2*k := Nat.dvd_of_mod_eq_zero (by simpa only [Nat.ModEq,h,Nat.mod_self] using he)
      simpa only [lambdaField,if_pos h] using lambda_mod_p_of_dvd hp hk hd
    · have ht := lt_of_le_of_ne hle h
      simpa only [lambdaField,if_neg h] using
        lambda_mod_p_of_not_dvd hg hgp hk hk0 ht he (huv ht).1 (huv ht).2
  exact ⟨div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) (by exact_mod_cast hk.ne'))) H.1,
    localize_modEq H.2⟩

end XiongBridge

namespace XiongBridge
open XiongBernoulli XiongTransfer XiongElim XiongDegree Matrix Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

noncomputable def minorPoly (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R) (ix : Fin 4) :=
  ((polyMatrix lam y i₁ i₂ i₃).submatrix (minorRows ix) id).det

theorem map_minor (φ : R →+* S) (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R) (ix : Fin 4) :
    (minorPoly lam y i₁ i₂ i₃ ix).map φ =
    minorPoly (φ lam) (φ ∘ y) (φ i₁) (φ i₂) (φ i₃) ix := by
  unfold minorPoly
  rw [← map_polyMatrix]
  exact (mapRingHom φ).map_det _

theorem map_block_det (φ : R →+* S) (q : Block) (y : ℕ → R) :
    φ (detEval (q.mat y)) = detEval (q.mat (φ ∘ y)) := by
  simp only [detEval_eq, RingHom.map_det, map_mat]

theorem minor_vanishes (φ : R →+* ℂ) (M : Matrix (Fin 19) (Fin 16) (Polynomial R))
    (ix : Fin 16 → Fin 19) (a : ℂ) (v : Fin 16 → ℂ) (hv : v 0 = 1)
    (h : M.map (atPoint φ a) *ᵥ v = 0) :
    (((M.submatrix ix id).det.map φ).eval a) = 0 := by
  change atPoint φ a _ = 0
  rw [RingHom.map_det]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v,fun hz => one_ne_zero (hv.symm.trans (congrFun hz 0)),?_⟩
  funext i
  exact congrFun h (ix i)

variable {p : ℕ} [Fact p.Prime]

noncomputable def sigLocal (p : ℕ) [Fact p.Prime] (k i : ℕ) : pIntSubring p :=
  (ArithmeticFunction.sigma (2*k-1) i : ℕ)

theorem sigLocal_one (k : ℕ) : sigLocal p k 1 = 1 := by simp [sigLocal]

theorem finite_sig {k k0 : ℕ} (hk : 0 < k) (hk0 : 0 < k0) (he : 2*k ≡ 2*k0 [MOD p-1]) :
    toZMod p ∘ sigLocal p k = sigmaField k0 := by
  rw [← sigmaField_eq hk hk0 he]
  funext i
  exact map_natCast _ _

noncomputable def blockInv (x : pIntSubring p) (h : toZMod p x ≠ 0) : pIntSubring p :=
  ↑(isUnit_of_toZMod_ne_zero p h).unit⁻¹

theorem blockInv_mul {x : pIntSubring p} (h : toZMod p x ≠ 0) : blockInv x h * x = 1 :=
  (isUnit_of_toZMod_ne_zero p h).unit.inv_mul

theorem blockInv_residue {x : pIntSubring p} (h : toZMod p x ≠ 0) :
    toZMod p (blockInv x h) = (toZMod p x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  simpa only [map_one,map_mul] using congrArg (toZMod p) (blockInv_mul h)

theorem matrix_kernel {k : ℕ} (lam : pIntSubring p) (hlam : (lam : ℚ) = lamQ k)
    (hn : lamQ k ≠ 0) (b : ℕ → ℂ) (h0 : b 0 = 0) (hb : Multiplicative b)
    (hc : Multiplicative (product k b))
    (i₁ i₂ i₃ : pIntSubring p)
    (h₁ : i₁ * detBlock1 (sigLocal p k) = 1)
    (h₂ : i₂ * detBlock2 (sigLocal p k) = 1)
    (h₃ : i₃ * detBlock3 (sigLocal p k) = 1) :
    (polyMatrix lam (sigLocal p k) i₁ i₂ i₃).map (atPoint (toComplex p) (b 2))
      *ᵥ monomVec (b 3) (b 4) (b 7) = 0 := by
  let φ := toComplex p
  have H (q : Block) {z : pIntSubring p} (h : z * detEval (q.mat (sigLocal p k)) = 1) :
      φ z * detEval (q.mat (φ ∘ sigLocal p k)) = 1 := by
    simpa only [map_mul,map_one,map_block_det] using congrArg φ h
  have hl : φ lam = (lamQ k : ℂ) := by change ((lam : ℚ) : ℂ) = _; rw [hlam]
  have hy : φ ∘ sigLocal p k = fun i => (ArithmeticFunction.sigma (2*k-1) i : ℂ) := by
    funext i
    exact map_natCast _ _
  have cm : Multiplicative (fun n => b n + φ lam * ∑ i ∈ Finset.Ico 1 n,
      (φ ∘ sigLocal p k) i * b (n-i)) := by rw [hl,hy]; exact hc
  have hs := runElim_sound (φ lam) (φ ∘ sigLocal p k) b (φ i₁) (φ i₂) (φ i₃) h0 hb.1 hb.2 cm
    (hl ▸ (by exact_mod_cast hn)) (by change φ (sigLocal p k 1) = 1; rw [sigLocal_one,map_one]) (H block1 h₁) (H block2 h₂) (H block3 h₃)
  have he := polyMatrix_mulVec _ _ _ _ _ _ _ _ _ hs.2
  rw [← map_polyMatrix] at he
  exact he

end XiongBridge

namespace XiongBridge
open XiongBernoulli XiongDet XiongElim Polynomial

theorem ofListMod_coeff (p : ℕ) (cs : List ℕ) (n : ℕ) :
    (ofListMod p cs).coeff n = ((cs[n]?.getD 0 : ℕ) : ZMod p) := by
  induction cs generalizing n with
  | nil => simp [ofListMod]
  | cons c cs ih =>
    cases n with
    | zero => simp [ofListMod]
    | succ n => simp [ofListMod, coeff_X_mul,ih]

theorem ofListMod_degree (p : ℕ) (cs : List ℕ) (d : ℕ) (h : cs.length ≤ d+1) :
    (ofListMod p cs).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  simp [ofListMod_coeff,List.getElem?_eq_none (by omega : cs.length ≤ n)]

def listEqZeroPad : List ℕ → List ℕ → Bool
  | [], bs => bs.all (· == 0)
  | a::as, [] => a == 0 && listEqZeroPad as []
  | a::as, b::bs => a == b && listEqZeroPad as bs

theorem ofListMod_zero (p : ℕ) (cs : List ℕ) (h : cs.all (· == 0) = true) :
    ofListMod p cs = 0 := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    simp [ofListMod,h.1,ih h.2]

theorem listEqZeroPad_sound (p : ℕ) {as bs : List ℕ} (h : listEqZeroPad as bs) :
    ofListMod p as = ofListMod p bs := by
  induction as generalizing bs with
  | nil => exact (ofListMod_zero p bs h).symm
  | cons a as ih =>
    cases bs with
    | nil =>
      simp only [listEqZeroPad,Bool.and_eq_true,beq_iff_eq] at h
      simpa only [ofListMod,h.1,Nat.cast_zero,C_0,zero_add,mul_zero] using
        congrArg (fun q => (X : Polynomial (ZMod p))*q) (ih h.2)
    | cons b bs =>
      simp only [listEqZeroPad,Bool.and_eq_true,beq_iff_eq] at h
      simp only [ofListMod,h.1,ih h.2]

def rootCoeffs (p : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | r::rs => mulListMod p [p-r%p,1] (rootCoeffs p rs)

theorem rootCoeffs_spec (p : ℕ) [NeZero p] (rs : List ℕ) :
    ofListMod p (rootCoeffs p rs) = (rs.map (fun r => X - C (r : ZMod p))).prod := by
  induction rs with
  | nil => simp [rootCoeffs,ofListMod]
  | cons r rs ih =>
    have h : r%p ≤ p := (Nat.mod_lt r (NeZero.pos p)).le
    simp [rootCoeffs,mulListMod_spec,ih,ofListMod,Nat.cast_sub h,ZMod.natCast_mod,sub_eq_add_neg,add_comm]

structure CaseData where
  p : ℕ
  k0 : ℕ
  g : ℕ
  m1 : Fin 4
  m2 : Fin 4
  d1 : List ℕ
  d2 : List ℕ
  u : List ℕ
  v : List ℕ
  roots : List ℕ
  deriving DecidableEq

def CaseData.arith (c : CaseData) : Prop :=
  (2*c.k0 < c.p-1 → (c.g : ZMod c.p)^(2*c.k0)-1 ≠ 0 ∧ voronoiSum c.p c.g (2*c.k0) ≠ 0) ∧
  detBlock1 (sigmaField (p := c.p) c.k0) ≠ 0 ∧ detBlock2 (sigmaField (p := c.p) c.k0) ≠ 0 ∧
  detBlock3 (sigmaField (p := c.p) c.k0) ≠ 0 ∧
  ((c.d1[23]?.getD 0 : ℕ) : ZMod c.p) ≠ 0 ∧ c.d1.length ≤ 24 ∧
  c.d2.length ≤ (if c.m2=3 then 25 else 24) ∧
  listEqZeroPad (addListMod c.p (mulListMod c.p c.u c.d1) (mulListMod c.p c.v c.d2))
    (rootCoeffs c.p c.roots)

theorem CaseData.bezout (c : CaseData) [NeZero c.p] (h : c.arith) :
    ofListMod c.p c.u * ofListMod c.p c.d1 + ofListMod c.p c.v * ofListMod c.p c.d2 =
    (c.roots.map (fun r => X - C (r : ZMod c.p))).prod := by
  rw [← rootCoeffs_spec, ← mulListMod_spec, ← mulListMod_spec, ← addListMod_spec]
  exact listEqZeroPad_sound c.p h.2.2.2.2.2.2.2

end XiongBridge

namespace XiongBridge

set_option maxRecDepth 8192 in
private def arithmetic_71_1 : { c : CaseData // c.arith } :=
  ⟨⟨71,1,7,2,3,[30,58,48,1,57,20,57,27,22,14,43,33,55,66,57,26,68,9,20,35,67,50,12,40],[15,19,55,41,52,54,54,11,47,19,28,37,11,33,63,16,61,0,68,31,55,53,16,26],[39,18,57,21,63,67,4,37,39,47,31,39,11,45,38,52,59,4,27,68,14,43],[23,35,41,7,21,66,21,49,21,23,1,36,54,23,57,15,70,23,27,58,51,54],[47]⟩, by simp only [CaseData.arith, ← fastY_eq, ← XiongBernoulli.voronoiNat_eq]; decide +kernel⟩
abbrev case_71_1 := arithmetic_71_1.val

set_option maxRecDepth 8192 in
private def arithmetic_71_2 : { c : CaseData // c.arith } :=
  ⟨⟨71,2,7,0,3,[34,13,4,14,38,21,9,66,2,37,35,25,35,40,26,70,4,42,43,17,43,46,45,3],[35,54,55,69,1,50,35,61,44,61,56,42,58,67,66,55,67,36,21,9,54,46,23,49],[2,68,59,36,21,7,16,2,40,18,52,25,23,58,3,39,56],[66,4,33,49,61,22,11,59,26,23,60,8,48,70,38,19,27],[47,3,40,67,63,18]⟩, by simp only [CaseData.arith, ← fastY_eq, ← XiongBernoulli.voronoiNat_eq]; decide +kernel⟩
abbrev case_71_2 := arithmetic_71_2.val

set_option maxRecDepth 8192 in
private def arithmetic_71_3 : { c : CaseData // c.arith } :=
  ⟨⟨71,3,7,0,3,[53,0,59,29,0,1,29,44,18,23,70,10,40,22,9,40,19,24,24,64,13,42,62,1],[58,55,21,65,18,34,1,64,70,10,59,2,25,39,23,14,24,44,40,30,5,41,2,2],[11,36,70,42,55,36,23,19,11,59,27,20,60,12,58,61,14,46,12,70],[48,27,69,28,5,31,56,60,33,22,17,65,62,3,59,43,55,35,60,36],[47,3,30]⟩, by simp only [CaseData.arith, ← fastY_eq, ← XiongBernoulli.voronoiNat_eq]; decide +kernel⟩
abbrev case_71_3 := arithmetic_71_3.val

set_option maxRecDepth 8192 in
private def arithmetic_71_4 : { c : CaseData // c.arith } :=
  ⟨⟨71,4,7,0,3,[9,57,33,26,6,33,1,29,12,51,17,59,50,34,49,46,36,58,12,9,39,68,23,8],[70,54,67,17,54,1,65,24,70,27,7,17,46,65,19,44,17,52,24,17,10,41,39,46],[23,46,51,41,10,69,13,52,8,63,69,23,57,30,1,50,49,6,3,8,59],[31,7,46,68,4,5,3,13,23,25,15,51,68,59,10,65,11,56,2,7,70],[47,40]⟩, by simp only [CaseData.arith, ← fastY_eq, ← XiongBernoulli.voronoiNat_eq]; decide +kernel⟩
abbrev case_71_4 := arithmetic_71_4.val

set_option maxRecDepth 8192 in
private def arithmetic_71_5 : { c : CaseData // c.arith } :=
  ⟨⟨71,5,7,0,3,[23,64,66,57,61,69,7,42,27,44,0,36,51,25,62,26,30,10,60,50,16,8,28,6],[31,32,34,8,67,19,27,12,64,8,60,30,30,45,53,2,28,14,40,62,55,63,68,15],[34,25,25,62,48,18,53,3,14,58,53,18,61,11,28,3,36,48,8,14,46],[32,69,26,24,11,6,12,62,11,20,0,22,22,29,32,13,24,14,68,62,10],[47,3]⟩, by simp only [CaseData.arith, ← fastY_eq, ← XiongBernoulli.voronoiNat_eq]; decide +kernel⟩
abbrev case_71_5 := arithmetic_71_5.val

set_option maxRecDepth 8192 in
private def arithmetic_71_6 : { c : CaseData // c.arith } :=
  ⟨⟨71,6,7,0,3,[59,28,42,24,68,27,65,62,43,2,57,49,57,31,22,34,7,51,3,53,18,28,23,28],[50,48,46,5,54,29,38,45,22,51,17,45,31,44,27,17,0,28,60,18,26,51,65,53],[17,11,3,36,3,66,27,48,21,29,58,34,61,38,58,45,52,29,3,12,45,19,40],[68,67,38,38,21,56,40,45,66,33,38,3,20,56,52,10,18,34,55,70,24,31,7],[]⟩, by simp only [CaseData.arith, ← fastY_eq, ← XiongBernoulli.voronoiNat_eq]; decide +kernel⟩
abbrev case_71_6 := arithmetic_71_6.val

set_option maxRecDepth 8192 in
private def arithmetic_71_7 : { c : CaseData // c.arith } :=
  ⟨⟨71,7,7,0,3,[1,9,38,51,25,56,67,46,67,32,4,70,31,11,7,16,35,20,19,13,55,9,26,34],[26,47,20,55,17,59,9,49,42,64,21,57,19,20,40,49,62,36,46,5,17,62,45,44],[0,8,44,8,20,13,35,10,7,45,49,38,1,61,37,53,3,35,16,45,39,48],[61,26,60,2,64,28,24,49,0,32,9,10,61,70,36,47,35,18,47,68,12,21],[47]⟩, by simp only [CaseData.arith, ← fastY_eq, ← XiongBernoulli.voronoiNat_eq]; decide +kernel⟩
abbrev case_71_7 := arithmetic_71_7.val

set_option maxRecDepth 8192 in
private def arithmetic_71_8 : { c : CaseData // c.arith } :=
  ⟨⟨71,8,7,0,3,[63,32,50,11,13,2,20,1,64,56,45,15,29,6,11,4,22,11,31,14,18,43,60,12],[11,49,58,44,3,70,27,40,53,0,42,63,27,35,0,54,64,26,21,69,56,28,0,40],[9,27,67,54,30,55,52,67,58,47,38,51,17,37,48,4,50,26,65,0,6,19,53],[26,39,38,47,47,22,54,6,5,6,27,1,51,66,64,4,20,65,10,2,30,0,48],[]⟩, by simp only [CaseData.arith, ← fastY_eq, ← XiongBernoulli.voronoiNat_eq]; decide +kernel⟩
abbrev case_71_8 := arithmetic_71_8.val

set_option maxRecDepth 8192 in
private def arithmetic_71_9 : { c : CaseData // c.arith } :=
  ⟨⟨71,9,7,0,3,[29,7,0,0,27,41,56,11,57,69,51,24,10,37,45,53,52,53,44,48,3,6,50,14],[31,57,21,55,63,58,13,52,57,17,65,36,49,10,21,12,44,5,37,34,65,51,3,28],[35,49,70,70,37,52,58,5,42,29,46,0,35,14,56,23,31,64,50,21,23,54,22],[36,61,48,23,66,59,64,55,56,1,19,18,9,67,69,27,43,26,21,70,34,49,60],[]⟩, by simp only [CaseData.arith, ← fastY_eq, ← XiongBernoulli.voronoiNat_eq]; decide +kernel⟩
abbrev case_71_9 := arithmetic_71_9.val

set_option maxRecDepth 8192 in
private def arithmetic_71_10 : { c : CaseData // c.arith } :=
  ⟨⟨71,10,7,0,3,[21,66,36,4,18,58,16,61,60,38,33,65,56,2,0,0,57,48,55,38,38,19,2,29],[11,46,29,37,62,14,46,69,39,25,3,16,29,11,16,38,60,70,0,52,11,55,25,14],[26,9,17,22,22,60,63,44,16,3,50,54,42,18,5,25,56,39,15,14,44,47,21],[15,61,5,69,69,61,51,56,48,28,62,17,62,40,35,58,13,9,30,13,70,61,63],[]⟩, by simp only [CaseData.arith, ← fastY_eq, ← XiongBernoulli.voronoiNat_eq]; decide +kernel⟩
abbrev case_71_10 := arithmetic_71_10.val

set_option maxRecDepth 8192 in
private def arithmetic_71_11 : { c : CaseData // c.arith } :=
  ⟨⟨71,11,7,0,3,[2,59,70,9,30,18,37,40,20,19,61,30,37,9,16,3,27,69,37,19,58,52,49,9],[7,18,68,48,36,70,32,52,60,2,17,17,56,65,65,49,52,5,59,1,41,31,22,60],[66,25,5,54,21,25,25,55,35,25,49,35,61,61,67,9,8,25,45,41,11,28,44],[32,44,63,26,37,40,53,38,32,53,34,33,28,60,10,65,63,69,2,13,31,65,36],[]⟩, by simp only [CaseData.arith, ← fastY_eq, ← XiongBernoulli.voronoiNat_eq]; decide +kernel⟩
abbrev case_71_11 := arithmetic_71_11.val

set_option maxRecDepth 8192 in
private def arithmetic_71_12 : { c : CaseData // c.arith } :=
  ⟨⟨71,12,7,0,3,[34,4,41,19,56,70,37,39,2,67,65,7,6,48,47,38,28,15,34,70,10,28,41,4],[5,34,70,63,14,68,57,34,11,41,43,19,21,49,17,13,16,50,26,46,22,48,69,15],[24,12,43,3,54,25,51,64,45,14,46,39,32,37,46,47,23,58,19,70,22,8,39],[50,42,35,32,29,42,8,70,21,28,47,19,2,0,52,16,19,48,66,30,47,12,18],[]⟩, by simp only [CaseData.arith, ← fastY_eq, ← XiongBernoulli.voronoiNat_eq]; decide +kernel⟩
abbrev case_71_12 := arithmetic_71_12.val

set_option maxRecDepth 8192 in
private def arithmetic_71_13 : { c : CaseData // c.arith } :=
  ⟨⟨71,13,7,0,3,[28,57,24,70,55,41,13,26,54,69,3,16,56,15,55,29,19,31,0,0,39,41,26,52],[10,46,8,31,49,22,42,29,60,25,5,29,34,49,12,4,43,35,54,2,28,64,35,30],[15,51,40,58,15,40,9,14,22,22,53,48,28,63,61,27,1,19,61,54,39,0,14],[22,61,37,18,60,0,13,32,32,15,15,39,59,65,10,10,44,51,19,67,22,43,42],[]⟩, by simp only [CaseData.arith, ← fastY_eq, ← XiongBernoulli.voronoiNat_eq]; decide +kernel⟩
abbrev case_71_13 := arithmetic_71_13.val

set_option maxRecDepth 8192 in
private def arithmetic_71_14 : { c : CaseData // c.arith } :=
  ⟨⟨71,14,7,0,3,[47,66,24,38,70,14,26,67,30,23,55,7,47,44,27,51,62,53,5,44,64,43,30,5],[10,40,70,69,6,37,66,64,2,31,48,5,46,7,35,13,4,10,18,51,32,48,63,46],[30,51,20,19,8,57,6,66,13,60,36,16,27,64,29,47,69,16,68,52,2,28,8],[65,62,44,60,46,4,50,46,63,39,16,6,29,17,29,8,48,20,29,13,32,34,30],[]⟩, by simp only [CaseData.arith, ← fastY_eq, ← XiongBernoulli.voronoiNat_eq]; decide +kernel⟩
abbrev case_71_14 := arithmetic_71_14.val

set_option maxRecDepth 8192 in
private def arithmetic_71_15 : { c : CaseData // c.arith } :=
  ⟨⟨71,15,7,0,3,[55,67,32,36,14,20,33,27,34,50,56,51,67,48,45,52,59,37,41,0,14,70,16,55],[2,58,66,17,60,14,12,10,53,9,10,69,55,13,42,48,70,31,58,18,49,67,46,26],[43,9,51,66,43,16,32,55,68,48,34,28,51,31,3,4,40,8,34,23,3,27,60],[25,1,20,58,37,65,35,62,52,16,57,11,37,0,65,7,22,52,52,25,66,32,26],[]⟩, by simp only [CaseData.arith, ← fastY_eq, ← XiongBernoulli.voronoiNat_eq]; decide +kernel⟩
abbrev case_71_15 := arithmetic_71_15.val

set_option maxRecDepth 8192 in
private def arithmetic_71_16 : { c : CaseData // c.arith } :=
  ⟨⟨71,16,7,0,3,[42,62,52,54,49,22,18,24,42,35,56,58,23,21,67,62,54,66,37,56,34,40,36,68],[43,15,39,7,55,19,19,19,22,54,39,15,13,31,7,57,0,40,25,65,51,67,49,26],[42,62,65,27,5,66,43,38,27,25,13,32,59,41,51,59,48,28,26,49,41,58,17],[30,55,62,44,54,45,59,2,67,35,45,30,48,41,1,3,35,23,66,7,57,43,32],[]⟩, by simp only [CaseData.arith, ← fastY_eq, ← XiongBernoulli.voronoiNat_eq]; decide +kernel⟩
abbrev case_71_16 := arithmetic_71_16.val

set_option maxRecDepth 8192 in
private def arithmetic_71_17 : { c : CaseData // c.arith } :=
  ⟨⟨71,17,7,0,3,[44,41,63,28,9,30,51,34,1,61,0,19,16,61,21,13,2,17,10,31,65,56,52,35],[45,0,33,10,29,43,29,43,65,21,32,24,52,14,66,2,6,17,67,18,37,42,22,44],[8,60,4,6,41,51,39,3,18,38,44,34,38,31,63,24,58,68,58,48,57,31,62],[49,65,0,67,69,67,16,70,38,11,15,36,36,36,49,12,12,43,64,37,66,30,12],[]⟩, by simp only [CaseData.arith, ← fastY_eq, ← XiongBernoulli.voronoiNat_eq]; decide +kernel⟩
abbrev case_71_17 := arithmetic_71_17.val

set_option maxRecDepth 8192 in
private def arithmetic_71_18 : { c : CaseData // c.arith } :=
  ⟨⟨71,18,7,1,3,[67,55,37,58,59,52,31,23,24,34,61,24,10,45,56,31,28,32,15,30,50,23,3,42],[47,37,37,51,63,40,46,53,41,12,25,8,35,0,4,55,70,24,69,57,35,57,17,59],[45,29,60,58,5,33,63,27,44,30,34,17,48,17,62,7,16,18,11,22,7,37,43],[25,54,8,4,48,33,46,63,59,9,7,57,21,64,8,8,22,67,5,47,20,31,44],[]⟩, by simp only [CaseData.arith, ← fastY_eq, ← XiongBernoulli.voronoiNat_eq]; decide +kernel⟩
abbrev case_71_18 := arithmetic_71_18.val

set_option maxRecDepth 8192 in
private def arithmetic_71_19 : { c : CaseData // c.arith } :=
  ⟨⟨71,19,7,0,3,[17,38,44,9,35,54,34,11,7,30,43,6,53,22,54,3,25,52,4,46,26,15,22,26],[6,68,0,41,51,47,35,3,17,41,3,33,14,28,27,59,51,43,53,16,6,62,64,3],[42,67,58,29,6,26,64,19,52,34,20,41,6,15,45,6,22,66,62,35,22,61,69],[35,35,32,51,32,69,9,8,50,31,65,15,32,56,28,8,51,12,22,69,2,55,41],[]⟩, by simp only [CaseData.arith, ← fastY_eq, ← XiongBernoulli.voronoiNat_eq]; decide +kernel⟩
abbrev case_71_19 := arithmetic_71_19.val

set_option maxRecDepth 8192 in
private def arithmetic_71_20 : { c : CaseData // c.arith } :=
  ⟨⟨71,20,7,0,3,[46,65,2,35,26,45,46,7,68,35,46,2,50,31,58,62,40,13,44,27,6,8,39,63],[20,50,17,12,34,15,17,55,68,25,31,53,70,67,11,39,69,65,29,32,45,68,44,10],[11,48,5,24,19,18,66,21,49,12,57,4,32,19,56,65,59,38,21,44,44,1,30],[28,43,48,40,41,61,38,12,57,57,23,65,10,27,19,68,17,44,33,43,66,48,24],[]⟩, by simp only [CaseData.arith, ← fastY_eq, ← XiongBernoulli.voronoiNat_eq]; decide +kernel⟩
abbrev case_71_20 := arithmetic_71_20.val

set_option maxRecDepth 8192 in
private def arithmetic_71_21 : { c : CaseData // c.arith } :=
  ⟨⟨71,21,7,0,3,[52,23,5,47,57,49,51,25,8,64,48,28,23,21,50,35,68,56,58,59,48,17,32,8],[42,2,44,36,53,35,45,43,60,43,61,64,60,36,20,68,51,44,43,3,60,32,61,14],[24,67,45,8,53,48,35,7,4,21,9,49,30,5,69,58,34,14,28,60,6,24,30],[43,54,38,45,11,0,58,46,34,63,43,18,23,70,24,20,28,56,23,33,56,4,64],[]⟩, by simp only [CaseData.arith, ← fastY_eq, ← XiongBernoulli.voronoiNat_eq]; decide +kernel⟩
abbrev case_71_21 := arithmetic_71_21.val

set_option maxRecDepth 8192 in
private def arithmetic_71_22 : { c : CaseData // c.arith } :=
  ⟨⟨71,22,7,0,3,[34,37,62,4,62,2,39,30,32,3,31,22,4,66,15,31,10,34,12,46,7,46,57,50],[56,1,57,68,23,69,51,62,62,13,35,40,9,36,43,12,47,52,44,34,16,31,22,36],[22,18,33,64,38,33,7,0,26,0,47,5,9,51,48,5,26,58,23,15,62,31,28],[64,52,45,7,49,48,31,13,35,1,30,57,15,10,52,3,27,19,13,57,47,42,40],[]⟩, by simp only [CaseData.arith, ← fastY_eq, ← XiongBernoulli.voronoiNat_eq]; decide +kernel⟩
abbrev case_71_22 := arithmetic_71_22.val

set_option maxRecDepth 8192 in
private def arithmetic_71_23 : { c : CaseData // c.arith } :=
  ⟨⟨71,23,7,0,3,[65,67,43,16,52,50,21,68,59,9,44,19,66,1,57,51,12,30,40,17,46,39,46,51],[61,33,49,1,54,25,9,40,65,54,23,44,68,18,60,61,21,65,20,28,52,56,51,45],[41,61,56,31,13,44,7,9,41,51,22,21,49,61,70,38,37,59,38,54,63,17,31],[25,65,8,45,37,22,3,45,17,14,16,20,28,25,70,33,28,56,26,49,47,16,69],[]⟩, by simp only [CaseData.arith, ← fastY_eq, ← XiongBernoulli.voronoiNat_eq]; decide +kernel⟩
abbrev case_71_23 := arithmetic_71_23.val

set_option maxRecDepth 8192 in
private def arithmetic_71_24 : { c : CaseData // c.arith } :=
  ⟨⟨71,24,7,0,3,[29,24,47,69,36,30,66,44,39,8,61,24,17,53,19,37,41,37,18,28,62,44,20,35],[3,9,32,4,25,29,37,7,1,25,60,33,5,68,69,36,69,41,33,56,1,27,58,51],[56,50,69,5,68,61,9,48,35,14,52,3,3,28,65,64,42,18,51,68,48,69,18],[27,29,0,36,4,65,16,24,59,40,25,28,36,68,20,2,57,62,32,1,60,10,67],[]⟩, by simp only [CaseData.arith, ← fastY_eq, ← XiongBernoulli.voronoiNat_eq]; decide +kernel⟩
abbrev case_71_24 := arithmetic_71_24.val

set_option maxRecDepth 8192 in
private def arithmetic_71_25 : { c : CaseData // c.arith } :=
  ⟨⟨71,25,7,0,3,[27,20,25,22,8,0,1,18,26,28,14,49,49,9,55,48,13,43,26,56,25,39,65,23],[31,48,15,25,18,67,61,70,9,20,36,47,37,19,65,48,13,25,56,11,31,17,36,38],[45,6,50,11,57,70,66,66,51,65,57,12,60,10,22,39,65,49,47,22,68,16,67],[41,58,54,24,12,68,50,54,24,0,37,1,64,50,27,55,36,43,50,50,28,46,51],[]⟩, by simp only [CaseData.arith, ← fastY_eq, ← XiongBernoulli.voronoiNat_eq]; decide +kernel⟩
abbrev case_71_25 := arithmetic_71_25.val

set_option maxRecDepth 8192 in
private def arithmetic_71_26 : { c : CaseData // c.arith } :=
  ⟨⟨71,26,7,0,3,[50,5,10,65,11,38,14,7,24,0,66,9,53,42,46,34,63,36,45,45,47,33,5,5],[48,34,70,50,2,62,19,46,53,4,25,33,63,68,3,17,44,0,20,38,37,28,62,18],[39,21,43,41,24,59,50,0,25,12,56,45,27,32,68,63,35,68,70,45,13,42,64],[23,48,9,29,1,69,2,7,0,10,4,49,14,1,70,7,38,0,2,50,17,9,69],[]⟩, by simp only [CaseData.arith, ← fastY_eq, ← XiongBernoulli.voronoiNat_eq]; decide +kernel⟩
abbrev case_71_26 := arithmetic_71_26.val

set_option maxRecDepth 8192 in
private def arithmetic_71_27 : { c : CaseData // c.arith } :=
  ⟨⟨71,27,7,0,3,[42,43,30,60,24,38,26,11,29,3,57,54,29,48,17,29,42,6,68,4,69,30,64,42],[38,38,4,38,47,61,31,38,32,35,8,19,9,64,62,46,49,43,54,22,23,61,1,61],[21,60,17,31,12,57,4,31,67,70,18,58,58,47,60,46,67,15,3,28,57,60,11],[31,34,65,56,65,47,35,48,42,7,37,42,47,18,38,52,1,68,34,7,35,70,32],[]⟩, by simp only [CaseData.arith, ← fastY_eq, ← XiongBernoulli.voronoiNat_eq]; decide +kernel⟩
abbrev case_71_27 := arithmetic_71_27.val

set_option maxRecDepth 8192 in
private def arithmetic_71_28 : { c : CaseData // c.arith } :=
  ⟨⟨71,28,7,0,3,[7,18,17,43,63,61,67,68,70,33,41,47,28,3,45,33,0,49,25,28,12,46,20,59],[32,52,4,35,25,19,19,36,7,61,21,70,44,11,30,23,4,60,62,58,21,25,25,3],[69,31,35,63,19,18,53,4,22,41,66,50,50,68,1,65,14,70,14,45,39,55,22],[16,46,39,17,24,69,18,65,30,59,0,11,22,68,37,19,11,24,47,36,6,50,17],[]⟩, by simp only [CaseData.arith, ← fastY_eq, ← XiongBernoulli.voronoiNat_eq]; decide +kernel⟩
abbrev case_71_28 := arithmetic_71_28.val

set_option maxRecDepth 8192 in
private def arithmetic_71_29 : { c : CaseData // c.arith } :=
  ⟨⟨71,29,7,0,3,[70,9,32,24,42,38,44,19,9,29,43,34,56,68,27,13,30,52,11,40,66,42,10,57],[55,63,33,50,1,27,13,48,23,40,32,24,47,31,64,19,60,63,50,5,1,16,53,70],[59,68,63,1,39,13,4,44,14,10,1,22,1,8,8,7,49,64,37,58,4,54,64],[14,53,26,5,4,38,44,48,39,27,6,28,32,43,54,68,64,29,10,31,27,37,27],[]⟩, by simp only [CaseData.arith, ← fastY_eq, ← XiongBernoulli.voronoiNat_eq]; decide +kernel⟩
abbrev case_71_29 := arithmetic_71_29.val

set_option maxRecDepth 8192 in
private def arithmetic_71_31 : { c : CaseData // c.arith } :=
  ⟨⟨71,31,7,0,3,[13,2,15,63,41,59,23,48,69,59,64,66,69,48,25,53,42,14,26,13,49,53,1,10],[48,19,2,47,64,8,6,37,58,7,58,70,48,58,47,56,56,45,69,47,23,14,44,69],[61,61,55,55,36,29,25,43,10,27,56,14,25,10,25,3,43,41,8,28,29,45,49],[19,3,34,29,6,60,68,25,52,34,53,62,15,17,21,61,21,23,29,46,18,66,32],[]⟩, by simp only [CaseData.arith, ← fastY_eq, ← XiongBernoulli.voronoiNat_eq]; decide +kernel⟩
abbrev case_71_31 := arithmetic_71_31.val

set_option maxRecDepth 8192 in
private def arithmetic_71_32 : { c : CaseData // c.arith } :=
  ⟨⟨71,32,7,0,3,[1,7,32,47,49,44,2,42,57,49,52,55,40,45,39,9,67,40,12,53,52,39,53,1],[31,43,56,41,44,47,64,23,48,29,28,12,0,36,47,67,65,44,45,64,66,37,70,55],[1,19,33,69,11,27,1,32,10,69,29,64,28,39,58,68,6,28,14,22,50,53,50],[0,61,51,15,10,36,43,15,33,12,63,31,33,69,4,39,27,26,25,64,13,4,12],[]⟩, by simp only [CaseData.arith, ← fastY_eq, ← XiongBernoulli.voronoiNat_eq]; decide +kernel⟩
abbrev case_71_32 := arithmetic_71_32.val

set_option maxRecDepth 8192 in
private def arithmetic_71_33 : { c : CaseData // c.arith } :=
  ⟨⟨71,33,7,0,3,[51,56,21,9,37,9,7,32,67,32,37,19,23,34,62,40,46,4,49,41,47,24,65,2],[44,58,20,58,7,20,48,29,39,65,43,52,15,27,9,20,48,49,61,18,29,7,25,20],[33,10,31,18,1,3,40,42,64,7,55,44,53,50,27,8,8,49,13,8,8,27,48],[36,70,69,50,12,26,57,21,33,4,7,57,49,32,34,3,18,2,54,0,7,39,52],[]⟩, by simp only [CaseData.arith, ← fastY_eq, ← XiongBernoulli.voronoiNat_eq]; decide +kernel⟩
abbrev case_71_33 := arithmetic_71_33.val

set_option maxRecDepth 8192 in
private def arithmetic_71_34 : { c : CaseData // c.arith } :=
  ⟨⟨71,34,7,0,3,[33,49,1,7,40,6,7,59,17,66,30,15,2,52,62,22,23,15,27,62,3,30,36,17],[69,62,62,63,37,38,66,68,62,21,35,65,9,67,12,1,39,24,69,54,56,12,15,18],[25,59,34,64,50,41,41,51,60,16,43,70,54,64,64,68,14,2,23,55,61,62,14],[57,16,22,45,7,69,10,68,45,30,62,2,60,37,5,55,24,3,32,66,59,52,42],[]⟩, by simp only [CaseData.arith, ← fastY_eq, ← XiongBernoulli.voronoiNat_eq]; decide +kernel⟩
abbrev case_71_34 := arithmetic_71_34.val

set_option maxRecDepth 8192 in
private def arithmetic_71_35 : { c : CaseData // c.arith } :=
  ⟨⟨71,35,7,0,3,[3,35,63,10,59,41,37,32,61,12,44,14,49,15,59,2,28,34,13,6,54,70,16,24],[44,38,21,20,2,12,58,46,55,53,17,27,30,66,21,61,66,42,56,41,29,61,67,64],[43,7,21,41,5,47,68,27,23,61,44,54,1,27,50,37,46,50,25,21,37,19,46],[10,18,16,58,5,42,45,44,19,33,57,1,70,14,65,60,59,54,19,47,5,28,36],[]⟩, by simp only [CaseData.arith, ← fastY_eq, ← XiongBernoulli.voronoiNat_eq]; decide +kernel⟩
abbrev case_71_35 := arithmetic_71_35.val

set_option maxRecDepth 8192 in
private def arithmetic_211_30 : { c : CaseData // c.arith } :=
  ⟨⟨211,30,2,0,3,[194,93,12,108,66,119,40,181,93,33,192,85,117,12,167,49,154,108,155,104,155,70,100,177],[96,165,173,133,82,120,104,138,2,179,135,3,35,37,34,77,79,39,186,52,63,178,126,77],[139,179,117,150,141,152,55,76,112,10,59,206,89,88,50,57,109,101,156,30,125,192,160],[51,5,191,87,158,165,64,193,195,60,165,103,139,75,98,104,145,92,202,114,185,79,183],[]⟩, by simp only [CaseData.arith, ← fastY_eq, ← XiongBernoulli.voronoiNat_eq]; decide +kernel⟩
abbrev case_211_30 := arithmetic_211_30.val

set_option maxRecDepth 8192 in
private def arithmetic_211_65 : { c : CaseData // c.arith } :=
  ⟨⟨211,65,2,0,3,[127,207,206,6,21,202,183,14,205,208,55,47,37,210,118,13,91,127,98,70,23,127,72,74],[57,161,117,86,96,10,199,165,191,71,180,124,142,64,56,131,92,1,152,84,203,55,141,124],[124,192,135,92,126,7,167,86,203,89,54,185,27,23,152,73,155,99,154,131,183,12,141],[68,144,136,155,74,167,36,169,192,128,60,82,44,31,189,185,175,69,113,107,188,35,69],[]⟩, by simp only [CaseData.arith, ← fastY_eq, ← XiongBernoulli.voronoiNat_eq]; decide +kernel⟩
abbrev case_211_65 := arithmetic_211_65.val

set_option maxRecDepth 8192 in
private def arithmetic_211_100 : { c : CaseData // c.arith } :=
  ⟨⟨211,100,2,0,3,[151,208,80,48,23,52,190,158,23,65,92,197,93,168,147,95,40,143,200,7,205,157,33,70],[134,102,71,161,77,67,48,57,82,67,187,23,151,112,96,135,160,106,125,75,148,100,31,195],[44,181,164,92,76,199,134,38,100,206,179,186,184,171,25,173,158,146,109,132,117,101,65],[163,191,84,23,16,25,105,190,48,125,167,137,30,5,116,26,55,191,31,62,56,34,47],[]⟩, by simp only [CaseData.arith, ← fastY_eq, ← XiongBernoulli.voronoiNat_eq]; decide +kernel⟩
abbrev case_211_100 := arithmetic_211_100.val

def allCases : List CaseData := [case_71_1,case_71_2,case_71_3,case_71_4,case_71_5,case_71_6,case_71_7,case_71_8,case_71_9,case_71_10,case_71_11,case_71_12,case_71_13,case_71_14,case_71_15,case_71_16,case_71_17,case_71_18,case_71_19,case_71_20,case_71_21,case_71_22,case_71_23,case_71_24,case_71_25,case_71_26,case_71_27,case_71_28,case_71_29,case_71_31,case_71_32,case_71_33,case_71_34,case_71_35,case_211_30,case_211_65,case_211_100]

theorem allCases_arith {c : CaseData} (h : c ∈ allCases) : c.arith := by
  simp only [allCases,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact arithmetic_71_1.property
  · exact arithmetic_71_2.property
  · exact arithmetic_71_3.property
  · exact arithmetic_71_4.property
  · exact arithmetic_71_5.property
  · exact arithmetic_71_6.property
  · exact arithmetic_71_7.property
  · exact arithmetic_71_8.property
  · exact arithmetic_71_9.property
  · exact arithmetic_71_10.property
  · exact arithmetic_71_11.property
  · exact arithmetic_71_12.property
  · exact arithmetic_71_13.property
  · exact arithmetic_71_14.property
  · exact arithmetic_71_15.property
  · exact arithmetic_71_16.property
  · exact arithmetic_71_17.property
  · exact arithmetic_71_18.property
  · exact arithmetic_71_19.property
  · exact arithmetic_71_20.property
  · exact arithmetic_71_21.property
  · exact arithmetic_71_22.property
  · exact arithmetic_71_23.property
  · exact arithmetic_71_24.property
  · exact arithmetic_71_25.property
  · exact arithmetic_71_26.property
  · exact arithmetic_71_27.property
  · exact arithmetic_71_28.property
  · exact arithmetic_71_29.property
  · exact arithmetic_71_31.property
  · exact arithmetic_71_32.property
  · exact arithmetic_71_33.property
  · exact arithmetic_71_34.property
  · exact arithmetic_71_35.property
  · exact arithmetic_211_30.property
  · exact arithmetic_211_65.property
  · exact arithmetic_211_100.property

end XiongBridge

namespace XiongBridge
open XiongBernoulli XiongTransfer XiongElim XiongDegree XiongDet Matrix Polynomial

theorem cover_weights (k : ℕ) :
    ∃ c ∈ allCases, 2*k ≡ 2*c.k0 [MOD c.p-1] := by
  have H : ∀ j : Fin 105, allCases.any (fun c =>
    decide ((c.p-1) ∣ 210 ∧ 2*j.val ≡ 2*c.k0 [MOD c.p-1])) = true := by decide
  obtain ⟨c,hc,h⟩ := List.any_eq_true.mp (H ⟨k%105,Nat.mod_lt _ (by decide)⟩)
  obtain ⟨hp,hh⟩ := of_decide_eq_true h
  refine ⟨c,hc,Nat.ModEq.trans (?_ : 2*k ≡ 2*(k%105) [MOD c.p-1]) hh⟩
  apply Nat.ModEq.of_dvd hp
  exact Nat.ModEq.mul_left' 2 (Nat.mod_modEq k 105).symm

set_option maxRecDepth 8192 in
private noncomputable def verified_caseFacts {c : CaseData} (hc : c ∈ allCases) : PLift (c.p.Prime ∧ 2<c.p ∧ 0<c.g ∧ c.g<c.p ∧ 0<c.k0 ∧ 2*c.k0≤c.p-1 ∧
    minorBound c.m1 = 23 ∧ minorBound c.m2 = (if c.m2=3 then 24 else 23) ∧ c.p<512) := ⟨by
  have H : allCases.all (fun c => decide (c.p.Prime ∧ 2<c.p ∧ 0<c.g ∧ c.g<c.p ∧ 0<c.k0 ∧
    2*c.k0≤c.p-1 ∧ minorBound c.m1 = 23 ∧ minorBound c.m2 = (if c.m2=3 then 24 else 23) ∧ c.p<512)) := by decide
  exact of_decide_eq_true (List.all_eq_true.mp H c hc)⟩

theorem caseFacts {c : CaseData} (hc : c ∈ allCases) :
    c.p.Prime ∧ 2<c.p ∧ 0<c.g ∧ c.g<c.p ∧ 0<c.k0 ∧ 2*c.k0≤c.p-1 ∧
    minorBound c.m1 = 23 ∧ minorBound c.m2 = (if c.m2=3 then 24 else 23) ∧ c.p<512 :=
  (verified_caseFacts hc).down

noncomputable def caseMinor (c : CaseData) [Fact c.p.Prime] (ix : Fin 4) :=
  let y := sigmaField (p := c.p) c.k0
  minorPoly (lambdaField c.p c.g c.k0) y (detBlock1 y)⁻¹ (detBlock2 y)⁻¹ (detBlock3 y)⁻¹ ix

theorem local_minors (c : CaseData) [Fact c.p.Prime] (hc : c ∈ allCases)
    (k : ℕ) (hk : 0 < k) (he : 2*k ≡ 2*c.k0 [MOD c.p-1])
    (b : ℕ → ℂ) (h0 : b 0 = 0) (hb : Multiplicative b) (hprod : Multiplicative (product k b)) :
    ∃ (lam i₁ i₂ i₃ : pIntSubring c.p),
      (lam : ℚ) = lamQ k ∧ toZMod c.p lam = lambdaField c.p c.g c.k0 ∧
      i₁ * detBlock1 (sigLocal c.p k) = 1 ∧ i₂ * detBlock2 (sigLocal c.p k) = 1 ∧
      i₃ * detBlock3 (sigLocal c.p k) = 1 ∧
      (polyMatrix lam (sigLocal c.p k) i₁ i₂ i₃).map (atPoint (toComplex c.p) (b 2))
         *ᵥ monomVec (b 3) (b 4) (b 7) = 0 ∧
      (∀ ix, let D := minorPoly lam (sigLocal c.p k) i₁ i₂ i₃ ix
             (D.map (toComplex c.p)).eval (b 2) = 0 ∧
             (D.map (toRat c.p)).natDegree ≤ minorBound ix ∧
             D.map (toZMod c.p) = caseMinor c ix) := by
  obtain ⟨_,hp,hg,hgp,hk0,hle,_⟩ := caseFacts hc
  obtain ⟨huv,h1,h2,h3,_⟩ := allCases_arith hc
  obtain ⟨hn,hm,hl⟩ := weight_reduction hp hg hgp hk hk0 hle he huv
  let lam : pIntSubring c.p := ⟨lamQ k, hm⟩
  let y := sigLocal c.p k
  let φ := toZMod c.p
  have hy : φ ∘ y = sigmaField c.k0 := finite_sig hk hk0 he
  have red (q : Block) : φ (detEval (q.mat y)) = detEval (q.mat (sigmaField c.k0)) := by
    rw [map_block_det,hy]
  have h₁ : φ (detBlock1 y) ≠ 0 := (red block1).trans_ne h1
  have h₂ : φ (detBlock2 y) ≠ 0 := (red block2).trans_ne h2
  have h₃ : φ (detBlock3 y) ≠ 0 := (red block3).trans_ne h3
  have ker := matrix_kernel lam rfl hn b h0 hb hprod _ _ _
    (blockInv_mul h₁) (blockInv_mul h₂) (blockInv_mul h₃)
  refine ⟨lam,_,_,_,rfl,hl,blockInv_mul h₁,blockInv_mul h₂,blockInv_mul h₃,ker,fun ix => ⟨?_,?_,?_⟩⟩
  · exact minor_vanishes _ _ (minorRows ix) _ _ (monomVec_zero ..) ker
  · rw [map_minor]
    apply polyMatrix_minor_degree
    simp [sigLocal,toRat]
  · change (minorPoly lam y _ _ _ ix).map φ = _
    rw [map_minor,hy,show φ lam = _ from hl]
    simp only [caseMinor,φ,blockInv_residue, detBlock1,detBlock2,detBlock3,red]

theorem reduced_factor (c : CaseData) [Fact c.p.Prime] (hc : c ∈ allCases)
    (hD1 : caseMinor c c.m1 = ofListMod c.p c.d1)
    (hD2 : caseMinor c c.m2 = ofListMod c.p c.d2)
    (k : ℕ) (hk : 0 < k) (he : 2*k ≡ 2*c.k0 [MOD c.p-1])
    (b : ℕ → ℂ) (h0 : b 0 = 0) (hb : Multiplicative b) (hprod : Multiplicative (product k b)) :
    ∃ F : Polynomial ℤ, FactorsAt c.p (b 2) F ∧ ¬ (c.p : ℤ) ∣ F.leadingCoeff ∧
      1 ≤ F.natDegree ∧
      F.map (Int.castRingHom (ZMod c.p)) ∣ (c.roots.map (fun r => X-C (r : ZMod c.p))).prod := by
  obtain ⟨lam,i₁,i₂,i₃,_,_,_,_,_,_,hm⟩ := local_minors c hc k hk he b h0 hb hprod
  obtain ⟨root1,deg1,red1⟩ := hm c.m1
  obtain ⟨root2,_,red2⟩ := hm c.m2
  have db := (caseFacts hc).2.2.2.2.2.2.1
  rw [db] at deg1
  have ht := (allCases_arith hc).2.2.2.2.1
  have lead : ((minorPoly lam (sigLocal c.p k) i₁ i₂ i₃ c.m1).map (toZMod c.p)).coeff 23 ≠ 0 := by
    rwa [red1,hD1,ofListMod_coeff]
  obtain ⟨F,_,_,hl,hd,hf,h1,h2⟩ := exists_primitive_minpoly_dvd c.p (b 2) _ _ 23 root1 root2 deg1 lead
  refine ⟨F,hf,hl,hd.trans (natDegree_map_le),?_⟩
  rw [red1,hD1] at h1
  rw [red2,hD2] at h2
  rw [← c.bezout (allCases_arith hc)]
  exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)

end XiongBridge

namespace XiongBridge
open XiongElim XiongDegree XiongDet Matrix Polynomial

variable {K : Type*} [Field K]

def node (j : Fin 16) : K × K × K :=
  let (b,c,d) := columnPowers j
  (b,c,d)

def sampleColumns (K : Type*) [Field K] : Matrix (Fin 16) (Fin 16) K :=
  fun i j =>
    let (b,c,d) := node j
    let (u,v,w) := columnPowers i
    b^u*c^v*d^w

theorem monomVec_apply (b c d : K) (j : Fin 16) :
    monomVec b c d j = b^(columnPowers j).1*c^(columnPowers j).2.1*d^(columnPowers j).2.2 := by
  simp [monomVec,Fin.prod_univ_three,columnIndex,mul_assoc]

theorem eval_polyMatrix_row (lam : K) (y : ℕ → K) (i₁ i₂ i₃ a b c d : K) (i : Fin 19) :
    (((polyMatrix lam y i₁ i₂ i₃).map (Polynomial.eval a)) *ᵥ monomVec b c d) i =
    rowFactor b c i * (runElim lam y i₁ i₂ i₃ a b c d).freeEq (rowNumber i) := by
  classical
  rw [← eval_polyRow, MvPolynomial.eval₂_eq']
  let P := polyRow lam y i₁ i₂ i₃ i
  let term := fun e => (P.coeff e).eval a * ∏ k, (![b,c,d] : Fin 3 → K) k ^ e k
  change (∑ j, term (columnIndex j)) = ∑ e ∈ P.support, term e
  rw [← Finset.sum_image (g := columnIndex) (f := term) (fun _ _ _ _ h => columnIndex_injective h)]
  exact (Finset.sum_subset (polyRow_support lam y i₁ i₂ i₃ i) (fun e _ hₑ => by
    change e ∉ P.support at hₑ
    simp [term, MvPolynomial.notMem_support_iff.mp hₑ])).symm

def sampleColumn (lam : K) (y : ℕ → K) (i₁ i₂ i₃ a : K) (j : Fin 16) : Fin 19 → K :=
  let (b,c,d) := node j
  let eq := (runElim lam y i₁ i₂ i₃ a b c d).freeEq
  fun i => rowFactor b c i * eq (rowNumber i)

def squareRows {p : ℕ} [NeZero p] (m : Matrix (Fin 16) (Fin 16) (ZMod p)) : List (List ℕ) :=
  List.ofFn fun i => List.ofFn fun j => (m i j).val

theorem squareRows_spec {p : ℕ} [Fact p.Prime] (hp : p < 512)
    (M : Matrix (Fin 16) (Fin 16) (ZMod p)) :
    (detList p 16 (squareRows M) 1 : ZMod p) = M.det := by
  apply detList_eq_det hp
  intro i j
  simp only [entry,squareRows,List.getElem?_ofFn,i.isLt,j.isLt,dif_pos,Option.getD_some,ZMod.natCast_zmod_val]

end XiongBridge

namespace XiongBridge
open XiongElim Matrix

variable {R : Type*} [CommRing R]

def cached {T : Type*} (n : ℕ) (f : ℕ → T) : ℕ → T :=
  let vs := List.ofFn (fun j : Fin n => f j.val)
  fun i => vs[i]?.getD (f i)

theorem cached_eq {T : Type*} (n : ℕ) (f : ℕ → T) : cached n f = f := by
  funext i
  simp only [cached,List.getElem?_ofFn]
  split <;> rfl

def cachedFin {n : ℕ} {T : Type*} (f : Fin n → T) : Fin n → T :=
  let vs := List.ofFn f
  fun i => vs[i.val]'(by simpa only [vs,List.length_ofFn] using i.isLt)

theorem cachedFin_eq {n : ℕ} {T : Type*} (f : Fin n → T) : cachedFin f = f := by
  funext i
  simp only [cachedFin,List.getElem_ofFn]

def listStep (q : Block) (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R) (old : ℕ → R) : ℕ → R :=
  let b := cached (q.hi+1) (q.base old)
  let rhs := cachedFin (fun j => -equation lam y b (q.rows j))
  let cof := adjEval (q.mat y)
  let x := cachedFin (fun k => q.inverse i₁ i₂ i₃ * (∑ j, cof k j * rhs j))
  cached (q.hi+1) (fun i => b i + q.correction x i)

theorem listStep_eq (q : Block) (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R) (old : ℕ → R) :
    listStep q lam y i₁ i₂ i₃ old = q.step lam y i₁ i₂ i₃ old := by
  simp only [listStep,cached_eq,cachedFin_eq,adjEval_eq]
  rfl

def listElim (lam : R) (y : ℕ → R) (i₁ i₂ i₃ a b c d : R) : ℕ → R :=
  let y := cached 71 y
  let v := schedule.foldl (fun old q => listStep q lam y i₁ i₂ i₃ old) (initial a b c d)
  equation lam y v

theorem listElim_eq (lam : R) (y : ℕ → R) (i₁ i₂ i₃ a b c d : R) :
    listElim lam y i₁ i₂ i₃ a b c d = (runElim lam y i₁ i₂ i₃ a b c d).freeEq := by
  simp only [listElim,cached_eq,listStep_eq,runElim_eq]

end XiongBridge

namespace XiongBridge
open XiongElim XiongDegree XiongDet Matrix Polynomial

def fastInv {p : ℕ} (z : ZMod p) : ZMod p :=
  if z.val = 0 then 0 else (modInv p z.val : ℕ)

theorem fastInv_eq {p : ℕ} [Fact p.Prime] (hp : p < 512) (z : ZMod p) : fastInv z = z⁻¹ := by
  by_cases h : z.val = 0
  · have hz : z = 0 := by simpa [h] using (ZMod.natCast_zmod_val z).symm
    simp [fastInv,hz]
  · rw [fastInv,if_neg h]
    apply eq_inv_of_mul_eq_one_left
    simpa only [Nat.cast_mul,ZMod.natCast_zmod_val] using
      modInv_mul_eq_one hp (a := z.val) (by rwa [Nat.mod_eq_of_lt (ZMod.val_lt z)])

def fastLam (c : CaseData) : ZMod c.p :=
  if 2*c.k0 = c.p-1 then 0 else
    -(2 : ZMod c.p)*((c.g : ZMod c.p)^(2*c.k0)-1)*fastInv (XiongBernoulli.voronoiNat c.p c.g (2*c.k0) : ZMod c.p)

theorem fastLam_eq (c : CaseData) [Fact c.p.Prime] (hp : c.p < 512) :
    fastLam c = lambdaField c.p c.g c.k0 := by simp only [fastLam,lambdaField,fastInv_eq hp,XiongBernoulli.voronoiNat_eq]

end XiongBridge

namespace XiongBridge
open XiongElim XiongDegree XiongDet Matrix Polynomial

def sampleNorm (p : ℕ) [Fact p.Prime] := detList p 16 (squareRows (sampleColumns (ZMod p))) 1

end XiongBridge

namespace XiongPacked
def horner {R : Type*} [CommSemiring R] (x : R) (cs : List ℕ) : R := cs.foldr (fun (a : ℕ) h => (a : R)+x*h) 0

end XiongPacked

namespace XiongBridge.QuickDet
open XiongDet

def combine (p c : ℕ) : ℕ → List ℕ → List ℕ → List ℕ
  | 0,_,_ => []
  | n+1,a,b => ((a.headD 0 + (p - (c*b.headD 0%p)))%p) :: combine p c n a.tail b.tail

theorem at_combine (p c n : ℕ) (a b : List ℕ) (j : Fin n) :
    (combine p c n a b)[j.val]?.getD 0 =
      (a[j.val]?.getD 0 + (p - (c*b[j.val]?.getD 0%p)))%p := by
  induction n generalizing a b with
  | zero => exact j.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · cases a <;> cases b <;> rfl
    · simpa only [combine, Fin.val_succ,List.getElem?_cons_succ,List.getElem?_tail] using ih a.tail b.tail k

theorem length_combine (p c n : ℕ) (a b : List ℕ) : (combine p c n a b).length = n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp [combine,ih]

def next (p n : ℕ) (rows : List (List ℕ)) (k v : ℕ) : List (List ℕ) :=
  let pivot := rows[k]?.getD []
  List.ofFn fun i : Fin n =>
    let r := rows[if i.val<k then i.val else i.val+1]?.getD []
    combine p (r.headD 0*v%p) n r.tail pivot.tail

theorem head_eq (r : List ℕ) : r.headD 0 = r[0]?.getD 0 := by cases r <;> rfl

theorem next_eq (p n : ℕ) (rows : List (List ℕ)) (k v : ℕ) :
    next p n rows k v = elimRows p n rows k v := by
  unfold next elimRows
  apply congrArg List.ofFn
  funext i
  let r := rows[if i.val<k then i.val else i.val+1]?.getD []
  let t := rows[k]?.getD []
  let c := r.headD 0*v%p
  change combine p c n r.tail t.tail = _
  apply List.ext_getElem?
  intro j
  by_cases hj : j<n
  · have H := at_combine p c n r.tail t.tail ⟨j,hj⟩
    have hl : j < (combine p c n r.tail t.tail).length := by simpa only [length_combine] using hj
    rw [List.getElem?_eq_getElem hl] at H ⊢
    simpa only [elimRow,entry,List.getElem?_ofFn,dif_pos hj,Option.some.injEq,Option.getD_some,
      List.getElem?_tail,r,t,c,head_eq] using H
  · have hl : (combine p c n r.tail t.tail).length ≤ j := by simpa only [length_combine] using Nat.le_of_not_gt hj
    rw [List.getElem?_eq_none hl]
    simp only [elimRow,List.getElem?_ofFn,dif_neg hj]

def det (p : ℕ) : ℕ → List (List ℕ) → ℕ → ℕ
  | 0,_,acc => acc%p
  | n+1,rows,acc =>
    match findPivot p rows (n+1) with
    | none => 0
    | some k =>
      let a := entry rows k 0
      let sign := if k%2=0 then 1 else p-1
      det p n (next p n rows k (modInv p a)) (acc*sign*a%p)

theorem det_eq (p n : ℕ) (rows : List (List ℕ)) (acc : ℕ) : det p n rows acc = detList p n rows acc := by
  induction n generalizing rows acc with
  | zero => rfl
  | succ n ih =>
    rw [det,detList]
    cases findPivot p rows (n+1) with
    | none => rfl
    | some k => simp only [next_eq,ih]

end XiongBridge.QuickDet

namespace XiongBridge
open XiongElim XiongDegree XiongDet Matrix Polynomial

def unpack : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,k => if k=0 then [] else k%256 :: unpack n (k/256)

abbrev Grid := Fin 19 → Fin 16 → ℕ

def Grid.poly (g : Grid) (i : Fin 19) (j : Fin 16) := unpack 7 (g i j)

def Grid.eval (p : ℕ) (g : Grid) (x : ℕ) : Matrix (Fin 19) (Fin 16) (ZMod p) :=
  Matrix.of fun i j => (evalListMod p (Grid.poly g i j) x : ZMod p)

noncomputable def caseMatrix (c : CaseData) [Fact c.p.Prime] (x : ZMod c.p) :=
  let y := sigmaField (p := c.p) c.k0
  (polyMatrix (lambdaField c.p c.g c.k0) y (detBlock1 y)⁻¹ (detBlock2 y)⁻¹ (detBlock3 y)⁻¹).map
    (Polynomial.eval x)

def Grid.detRows {n : ℕ} (p : ℕ) (g : Grid) (x : ℕ) (rows : Fin n → Fin 19) (cols : Fin n → Fin 16) :=
  QuickDet.det p n (List.ofFn fun i => List.ofFn fun j => evalListMod p (Grid.poly g (rows i) (cols j)) x) 1

theorem Grid.detRows_spec {n p : ℕ} [Fact p.Prime] (hp : p < 512) (g : Grid) (x : ℕ)
    (rows : Fin n → Fin 19) (cols : Fin n → Fin 16) :
    (Grid.detRows p g x rows cols : ZMod p) = ((Grid.eval p g x).submatrix rows cols).det := by
  rw [Grid.detRows,QuickDet.det_eq]
  apply detList_eq_det hp
  intro i j
  simp only [entry,List.getElem?_ofFn,i.isLt,j.isLt,dif_pos,Option.getD_some]
  rfl

end XiongBridge

namespace XiongBridge.QuickDet
open XiongDet

def lane : ℕ := 2^224

def rowRel (p : ℕ) : ℕ → ℕ → ℕ → List ℕ → Prop
  | 0,_,_,_ => True
  | n+1,w,r,l => r%lane < w ∧ r%lane%p = l.headD 0 ∧ rowRel p n w (r/lane) l.tail

def packRow : List ℕ → ℕ
  | [] => 0
  | a::r => a + lane * packRow r

theorem packRel {p : ℕ} (hp : p < 512) (l : List ℕ) (hl : ∀ a ∈ l, a < p) :
    rowRel p l.length 512 (packRow l) l := by
  induction l with
  | nil => trivial
  | cons a r ih =>
    have ha := hl a (by simp)
    have hB : a < lane := ha.trans (hp.trans (by decide))
    simp only [List.length_cons,packRow,rowRel,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hB,
      Nat.mod_eq_of_lt ha,List.headD_cons,List.tail_cons,Nat.add_mul_div_left _ _ (by decide : 0<lane),
      Nat.div_eq_of_lt hB,zero_add]
    exact ⟨ha.trans hp,trivial,ih (fun t ht => hl t (by simp [ht]))⟩

private theorem combMod (p t u v : ℕ) (hp : 0<p) (ht : t < p) :
    (u+(p-t)*v)%p = ((u%p)+(p-(t*(v%p)%p)))%p := by
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (le_of_lt ht),Nat.cast_sub (Nat.mod_lt _ hp).le,
    ZMod.natCast_self,zero_sub,ZMod.natCast_mod,neg_mul]

theorem combineRel {n p w a b t : ℕ} {u v : List ℕ} (hp : p<512) (ht : t<p)
    (hw : w*512 ≤ lane) (ha : rowRel p n w a u) (hb : rowRel p n w b v) :
    rowRel p n (w*512) (a+(p-t)*b) (combine p t n u v) := by
  induction n generalizing a b u v with
  | zero => trivial
  | succ n ih =>
    obtain ⟨aa,ea,ta⟩ := ha
    obtain ⟨ab,eb,tb⟩ := hb
    let m := p-t
    have hm : m+1 ≤ 512 := by dsimp [m]; omega
    have small : a%lane + m*(b%lane) < w*512 := calc
      _ < w + m*w := Nat.add_lt_add_of_lt_of_le aa (Nat.mul_le_mul_left m ab.le)
      _ = w*(m+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hm
    have eq : a+m*b = (a%lane+m*(b%lane)) + lane*(a/lane+m*(b/lane)) := by
      calc
        _ = (a%lane+lane*(a/lane)) + m*(b%lane+lane*(b/lane)) := by rw [Nat.mod_add_div,Nat.mod_add_div]
        _ = _ := by ring
    change rowRel p (n+1) _ (a+m*b) _
    rw [eq]
    simp only [rowRel,combine,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (small.trans_le hw),
      Nat.add_mul_div_left _ _ (by decide : 0<lane),Nat.div_eq_of_lt (small.trans_le hw),
      zero_add,List.headD_cons,List.tail_cons]
    exact ⟨small,by rw [← ea,← eb]; exact combMod p t _ _ (by omega) ht,ih ta tb⟩

def rowAt (rows : List ℕ) (i : ℕ) := rows[i]?.getD 0

def pivotPacked (p : ℕ) (r : List ℕ) : ℕ → Option ℕ
  | 0 => none
  | n+1 => (pivotPacked p r n).or (if rowAt r n%lane%p = 0 then none else some n)

def nextPacked (p n : ℕ) (rows : List ℕ) (k v : ℕ) :=
  let pivot := rowAt rows k / lane
  List.ofFn fun i : Fin n =>
    let r := rowAt rows (if i.val<k then i.val else i.val+1)
    r/lane + (p-(r%lane%p*v%p))*pivot

def packed (p : ℕ) : ℕ → List ℕ → ℕ → ℕ
  | 0,_,acc => acc%p
  | n+1,r,acc =>
    match pivotPacked p r (n+1) with
    | none => 0
    | some k =>
      let a := rowAt r k%lane%p
      let sign := if k%2=0 then 1 else p-1
      packed p n (nextPacked p n r k (modInv p a)) (acc*sign*a%p)

theorem pivotEq {p : ℕ} (r : List ℕ) (l : List (List ℕ)) (n : ℕ)
    (h : ∀ i<n, rowAt r i%lane%p = entry l i 0) : pivotPacked p r n = findPivot p l n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pivotPacked,findPivot,ih (fun i hi => h i (by omega)),← h n (by omega),Nat.mod_mod]

private theorem pivotBound {p : ℕ} (r : List ℕ) (n k : ℕ) (h : pivotPacked p r n = some k) : k<n := by
  induction n with
  | zero => cases h
  | succ n ih =>
    simp only [pivotPacked] at h
    cases e : pivotPacked p r n with
    | some i => rw [e] at h; cases h; exact Nat.lt_succ_of_lt (ih e)
    | none => rw [e] at h; simp only [Option.none_or] at h; split at h <;> cases h; omega

theorem packed_eq {p : ℕ} (hp : p<512) (hp0 : 0<p) (n w : ℕ) (r : List ℕ) (l : List (List ℕ)) (acc : ℕ)
    (hw : w*512^n ≤ lane) (h : ∀ i<n, rowRel p n w (rowAt r i) (l[i]?.getD [])) :
    packed p n r acc = det p n l acc := by
  induction n generalizing w r l acc with
  | zero => rfl
  | succ n ih =>
    have eh (i) (hi : i<n+1) : rowAt r i%lane%p = entry l i 0 :=
      (h i hi).2.1.trans (head_eq _)
    rw [packed,det,← pivotEq r l _ eh]
    cases e : pivotPacked p r (n+1) with
    | none => rfl
    | some k =>
      have hk := pivotBound r _ _ e
      simp only [eh k hk]
      apply ih (w*512)
      · rwa [pow_succ',← Nat.mul_assoc] at hw
      · intro i hi
        let j := if i<k then i else i+1
        have hj : j<n+1 := by dsimp [j]; split <;> omega
        have H := h j hj
        have K := h k hk
        have wb : w*512 ≤ lane := by
          apply le_trans _ hw
          exact Nat.mul_le_mul_left _ (by rw [pow_succ']; exact Nat.le_mul_of_pos_right _ (by positivity))
        dsimp only [rowAt,nextPacked,next]
        simp only [List.getElem?_ofFn,dif_pos hi,Option.getD_some]
        change rowRel p n (w*512) (rowAt r j/lane + (p-(rowAt r j%lane%p*modInv p (entry l k 0)%p))*(rowAt r k/lane)) _
        rw [H.2.1]
        exact combineRel hp (Nat.mod_lt _ hp0) wb H.2.2 K.2.2

open XiongDet

def flatNext (p : ℕ) (rows : List ℕ) (k v : ℕ) :=
  let pivot := rowAt rows k / lane
  (rows.eraseIdx k).map fun r => r/lane + (p-(r%lane%p*v%p))*pivot

theorem flatNext_eq (p n : ℕ) (rows : List ℕ) (k v : ℕ) (hl : rows.length=n+1) (hk : k<n+1) :
    flatNext p rows k v = nextPacked p n rows k v := by
  apply List.ext_getElem
  · simp [flatNext,nextPacked,List.length_eraseIdx_of_lt (by omega : k<rows.length),hl]
  · intro j h₁ h₂
    simp only [flatNext,List.getElem_map,List.getElem_eraseIdx,nextPacked,List.getElem_ofFn,rowAt]
    split <;> rename_i hh
    · simp [List.getElem?_eq_getElem (by omega : j<rows.length)]
    · simp [List.getElem?_eq_getElem (by simp [nextPacked] at h₂; omega : j+1<rows.length)]

def stream (p : ℕ) : ℕ → List ℕ → ℕ → ℕ
  | 0,_,acc => acc%p
  | n+1,r,acc =>
    match pivotPacked p r (n+1) with
    | none => 0
    | some k =>
      let a := rowAt r k%lane%p
      let sign := if k%2=0 then 1 else p-1
      stream p n (flatNext p r k (modInv p a)) (acc*sign*a%p)

theorem stream_eq (p n : ℕ) (rows : List ℕ) (acc : ℕ) (hl : rows.length=n) :
    stream p n rows acc = packed p n rows acc := by
  induction n generalizing rows acc with
  | zero => rfl
  | succ n ih =>
    rw [stream,packed]
    cases he : pivotPacked p rows (n+1) with
    | none => rfl
    | some k =>
      have hk := pivotBound rows _ _ he
      simp only [flatNext_eq p n _ _ _ hl hk]
      apply ih
      simp [nextPacked]

end XiongBridge.QuickDet

namespace XiongBridge
open XiongDet QuickDet

end XiongBridge

namespace XiongBridge
open XiongElim XiongDegree XiongDet Matrix Polynomial
end XiongBridge
namespace XiongBridge.QuickDet
open XiongDet
def rowBase := 2*lane^16

theorem word_lt (r : List ℕ) (h : ∀ a ∈ r, a < lane) : packRow r < lane^r.length := by
  induction r with
  | nil => decide
  | cons a r ih =>
    have h₁ := h a (by simp)
    have h₂ := ih (fun i hi => h i (by simp [hi]))
    rw [List.length_cons,pow_succ',packRow]
    calc
      _ < lane + lane * packRow r := Nat.add_lt_add_right h₁ _
      _ = lane*(packRow r+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h₂

theorem word_congr {m : ℕ} (a b : List ℕ) (h : List.Forall₂ (Nat.ModEq m) a b) :
    packRow a ≡ packRow b [MOD m] := by
  induction h with
  | nil => rfl
  | cons h _ ih => exact h.add (ih.mul_left lane)

theorem horner_congr {m x z : ℕ} (hx : x ≡ z [MOD m]) (r : List ℕ) :
    XiongPacked.horner x r ≡ XiongPacked.horner z r [MOD m] := by
  induction r with
  | nil => rfl
  | cons a r ih => exact (hx.mul ih).add_left a

theorem horner_bound (x : ℕ) (hx : x<32) (z n : ℕ) :
    XiongPacked.horner x (unpack n z) < 256*32^n := by
  induction n generalizing z with
  | zero => change 0 < 256*32^0; decide
  | succ n ih =>
    rw [unpack]
    split_ifs
    · change 0 < 256*32^(n+1); positivity
    change z%256 + x * XiongPacked.horner x (unpack n (z/256)) < _
    have H := ih (z/256)
    have hz := Nat.mod_lt z (by decide : 0<256)
    rw [pow_succ]
    have Hp : 0<32^n := by positivity
    nlinarith [Nat.mul_le_mul (by omega : x ≤ 31) H.le]

def raw (g : Grid) (i : Fin 19) (x : ℕ) :=
  packRow (List.ofFn fun j : Fin 16 => XiongPacked.horner x (Grid.poly g i j))

def evalWord (g : Grid) (i : Fin 19) (x : ℕ) := raw g i rowBase % (rowBase-x)

private theorem ofFn_congr {m : ℕ} (n : ℕ) (f g : Fin n → ℕ) (h : ∀ i, f i ≡ g i [MOD m]) :
    List.Forall₂ (Nat.ModEq m) (List.ofFn f) (List.ofFn g) := by
  induction n with
  | zero => exact List.Forall₂.nil
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ]
    exact .cons (h 0) (ih _ _ (fun i => h i.succ))

set_option maxHeartbeats 800000 in
theorem evalWord_eq (g : Grid) (i : Fin 19) (x : ℕ) (hx : x<32) : evalWord g i x = raw g i x := by
  have B : 32 ≤ lane^16 := by decide
  have hb : x ≤ rowBase := by unfold rowBase; omega
  have hz : rowBase ≡ x [MOD rowBase-x] := by
    conv_lhs => rw [show rowBase = x+(rowBase-x) by omega]
    exact Nat.add_modEq_right
  have eq : raw g i rowBase ≡ raw g i x [MOD rowBase-x] := by
    apply word_congr
    exact ofFn_congr 16 _ _ (fun _ => horner_congr hz _)
  have hl : raw g i x < lane^16 := by
    have hh := word_lt (List.ofFn fun j : Fin 16 => XiongPacked.horner x (Grid.poly g i j)) (by
      intro z hz'; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz'
      exact (horner_bound x hx _ 7).trans_le (by decide))
    simpa only [raw,List.length_ofFn] using hh
  have room (u v t : ℕ) (hu : u<v) (ht : t≤v) : u < 2*v-t := by omega
  have he := room _ _ _ hl (hx.le.trans B)
  change raw g i rowBase % (rowBase-x) = raw g i x % (rowBase-x) at eq
  exact Eq.trans eq (Nat.mod_eq_of_lt he)

theorem horner_mod (p x : ℕ) (cs : List ℕ) : XiongPacked.horner x cs % p = evalListMod p cs x := by
  induction cs with
  | nil => simp [XiongPacked.horner,evalListMod]
  | cons a cs ih =>
    change (a+x*XiongPacked.horner x cs)%p = _
    rw [evalListMod,← ih]
    exact ((Nat.mod_modEq _ _).mul_left x |>.add_left a).symm

end XiongBridge.QuickDet

namespace XiongBridge.QuickDet
open XiongDet XiongPacked

theorem packRelMod {p w : ℕ} (hw : w≤lane) (l : List ℕ) (hl : ∀ a ∈ l, a < w) :
    rowRel p l.length w (packRow l) (l.map (·%p)) := by
  induction l with
  | nil => trivial
  | cons a r ih =>
    have ha := hl a (by simp)
    have hB := ha.trans_le hw
    simp only [List.length_cons,packRow,rowRel,List.map_cons,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hB,
      List.headD_cons,List.tail_cons,Nat.add_mul_div_left _ _ (by decide : 0<lane),
      Nat.div_eq_of_lt hB,zero_add]
    exact ⟨ha,trivial,ih (fun t ht => hl t (by simp [ht]))⟩

end XiongBridge.QuickDet

namespace XiongBridge
open XiongDet QuickDet XiongPacked

def Grid.wordRows (p : ℕ) (g : Grid) (x : ℕ) (rows : Fin 16 → Fin 19) :=
  stream p 16 (List.ofFn fun i => evalWord g (rows i) x) 1

theorem Grid.wordRows_eq {p x : ℕ} (hp : p < 512) (hp0 : 0<p) (hx : x<32)
    (g : Grid) (rows : Fin 16 → Fin 19) : Grid.wordRows p g x rows = Grid.detRows p g x rows id := by
  rw [Grid.wordRows,stream_eq _ _ _ _ (by simp)]
  apply packed_eq hp hp0 _ (256*32^7) _ _ _ (by decide)
  intro i hi
  simp only [rowAt,List.getElem?_ofFn,dif_pos hi,Option.getD_some,evalWord_eq _ _ _ hx]
  let R := List.ofFn fun j : Fin 16 => horner x (Grid.poly g (rows ⟨i,hi⟩) j)
  have H := packRelMod (p := p) (w := 256*32^7) (by decide) R (by
    intro a ha; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha; exact horner_bound x hx _ 7)
  simpa only [R,List.length_ofFn,List.map_ofFn,Function.comp_def,horner_mod,raw,id_eq] using H

end XiongBridge

namespace XiongBridge
open XiongElim XiongDegree XiongDet Matrix Polynomial
def Grid.detOK (c : CaseData) (g : Grid) (ix : Fin 4) (ds : List ℕ) :=
  (List.range (minorBound ix+1)).all (fun x => Grid.wordRows c.p g x (minorRows ix) == evalListMod c.p ds x)

theorem Grid.minor (c : CaseData) [Fact c.p.Prime] (g : Grid) (hG : ∀ x : ℕ,
    caseMatrix c (x : ZMod c.p) = Grid.eval c.p g x) (ix : Fin 4) (ds : List ℕ)
    (hbp : minorBound ix < c.p) (hp : c.p < 512) (hd : ds.length ≤ minorBound ix+1)
    (h : Grid.detOK c g ix ds) : caseMinor c ix = ofListMod c.p ds := by
  apply poly_eq_of_eval_range hbp
  · apply polyMatrix_minor_degree; simp [sigmaField]
  · exact ofListMod_degree _ _ _ hd
  · intro j
    have H := congrArg (fun t : ℕ => (t : ZMod c.p))
      (beq_iff_eq.mp (List.all_eq_true.mp h j.val (List.mem_range.mpr j.isLt)))
    have hj : j.val < 32 := lt_of_lt_of_le j.isLt ((by decide : ∀ i : Fin 4, minorBound i + 1 ≤ 32) ix)
    rw [Grid.wordRows_eq hp (Fact.out : c.p.Prime).pos hj,Grid.detRows_spec hp,← hG,evalListMod_spec] at H
    exact ((evalRingHom (j.val : ZMod c.p)).map_det _).trans H

end XiongBridge

namespace XiongBridge
open XiongElim Matrix
variable {R : Type*} [CommRing R]

def RefEq (lam : ℤ) (k : ℕ) (v : List ℤ) : Prop :=
  let b := fun i : ℕ => v[i]?.getD 0
  b 0 = 0 ∧ b 1 = 1 ∧ ∀ n : Fin 71, 1 < (splitPair n).2 →
    b n = b (splitPair n).1 * b (splitPair n).2 ∧
    equation lam (fun i => (ArithmeticFunction.sigma (2*k-1) i : ℤ)) b n = 0

theorem ref_free {lam : ℤ} {k : ℕ} {v : List ℤ} (h : RefEq lam k v)
    (i₁ i₂ i₃ : R)
    (h1 : i₁ * detBlock1 (fun i => (ArithmeticFunction.sigma (2*k-1) i : R)) = 1)
    (h2 : i₂ * detBlock2 (fun i => (ArithmeticFunction.sigma (2*k-1) i : R)) = 1)
    (h3 : i₃ * detBlock3 (fun i => (ArithmeticFunction.sigma (2*k-1) i : R)) = 1) :
    let b := fun i : ℕ => (v[i]?.getD 0 : ℤ)
    ∀ n ∈ freeIndices, (runElim (lam : R) (fun i => (ArithmeticFunction.sigma (2*k-1) i : R)) i₁ i₂ i₃
      (b 2 : R) (b 3 : R) (b 4 : R) (b 7 : R)).freeEq n = 0 := by
  let b := fun i : ℕ => (v[i]?.getD 0 : ℤ)
  let y := fun i => (ArithmeticFunction.sigma (2*k-1) i : ℤ)
  obtain ⟨h0,hb,H⟩ := h
  have E (n) (hn : n ≤ 70) (hs : 1 < (splitPair n).2) := H ⟨n,by omega⟩ hs
  have he (n) (hn : n ≤ 70) (hs : 1 < (splitPair n).2) :
      equation (lam : R) (fun i => (ArithmeticFunction.sigma (2*k-1) i : R)) (fun i => (b i : R)) n = 0 := by
    have H' := congrArg (Int.castRingHom R) (E n hn hs).2
    simpa only [map_zero,map_equation,Function.comp_def,Int.coe_castRingHom,Int.cast_natCast,y,b] using H'
  apply (runElim_finite (lam : R) _ (fun i => (b i : R)) i₁ i₂ i₃ ?_ ?_ ?_ he (by simp) h1 h2 h3).2
  · rw [show b 0 = 0 from h0,Int.cast_zero]
  · rw [show b 1 = 1 from hb,Int.cast_one]
  · intro n hn hs
    exact_mod_cast congrArg (Int.castRingHom R) (E n hn hs).1

end XiongBridge

namespace XiongBridge

def refSeq0 : List ℤ := [0, 1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944, -577738, 401856, 1217160, 987136, -6905934, 2727432, 10661420, -7109760, -4219488, -12830688, 18643272, 21288960, -25499225, 13865712, -73279080, 24647168, 128406630, -29211840, -52843168, -196706304, 134722224, 165742416, -80873520, 167282496, -182213314, -255874080, -145589976, 408038400, 308120442, 101267712, -17125708, -786948864, -548895690, -447438528, 2687348496, 248758272, -1696965207, 611981400, -1740295368, 850430336, -1596055698, 1758697920, 2582175960, -1414533120, 2686677840, -3081759120, -5189203740, -1791659520, 6956478662, 1268236032, 1902838392, 2699296768, -2790474540, -3233333376, -15481826884, 10165534848, 4698104544, 1940964480]

def refSeq1 : List ℤ := [0, 1, 216, -3348, 13888, 52110, -723168, 2822456, -4078080, -3139803, 11255760, 20586852, -46497024, -190073338, 609650496, -174464280, -1335947264, 1646527986, -678197448, 1563257180, 723703680, -9449582688, 4446760032, 9451116072, 13653411840, -27802126025, -41055841008, 58552201080, 39198268928, -36902568330, -37684284480, 71588483552, -154934083584, -68924780496, 355650044976, 147078182160, -43605584064, -1033652081554, 337663550880, 636365535624, -212508748800, 1641974018202, -2041109860608, -492403109308, 285910200576, -163615134330, 2041441071552, -3410684952624, 4472751439872, 3218696361993, -6005259221400, -5512575697128, -2639738518144, 6797151655902, 12647275433280, 1072780857720, -11510201364480, -5233785038640, -7970954759280, 9858856815540, -2422959920640, 4931842626902, 15463112447232, -8861955816168, 10310557892608, -9904721643180, -14887752587136, -28837826625364, 22866980669568, -31642336609056, 31768887346560]

def refSeq2 : List ℤ := [0, 1, -528, -4284, 147712, -1025850, 2261952, 3225992, -8785920, -110787507, 541648800, -753618228, -632798208, 2541064526, -1703323776, 4394741400, -14721941504, -5429742318, 58495803696, 1487499860, -151530355200, -13820149728, 397910424384, -317091823464, 37638881280, 289428769375, -1341682069728, 1027850138280, 476517730304, 2433410602590, -2320423459200, -8849722053088, 8924773220352, 3228500488752, 2866903943904, -3309383893200, -16364644233984, 12691652946662, -785399926080, -10885920429384, 9013036032000, 48864151002282, 7297039056384, -91019974317844, -111318455694336, 113651364055950, 167424482788992, -49304994276048, 63068797403136, -222223489603143, -152818390230000, 23261016090312, 375345723264512, 22940453195766, -542704873011840, 773099259193800, -28343307632640, -6372449400240, -1284840798167520, 32695090729980, 649156041676800, -1308285854869378, 4672653244030464, -357399611281944, -2782645943533568, -2606751043997100, -1704648258061056, 5196143861984132, -802038097276416, 1358421371719776, 1747354695609600]

def refSeq3 : List ℤ := [0, 1, -288, -128844, -2014208, 21640950, 37107072, -768078808, 1184071680, 6140423133, -6232593600, -94724929188, 259518615552, -80621789794, 221206696704, -2788306561800, 3883087691776, 3052282930002, -1768441862304, -7920788351740, -43589374617600, 98962345937952, 27280779606144, -73845437470344, -152560531537920, -8506441300625, 23219075460672, 556597069939080, 1547070479704064, -4253031736469010, 803032289798400, 1900541176310432, -3601507547086848, 12204738776298672, -879057483840576, -16621955079987600, -12368089397873664, 22191429912035222, 2281187045301120, 10387633884218136, 25624436023296000, -20622803144546358, -28501155630130176, -193605854685795844, 190795710169903104, 132884590000096350, 21267485991459072, 146960504315611632, -500312550559186944, 31399191215416857, 2449855094580000, -393268341833177688, 162389053977393152, 2038267110310687206, -160299956142455040, -2049937456311048600, -909460364560957440, 1020546054391588560, 1224873140103074880, -5975882742742352820, 5616229383230054400, 6190617154478149262, -547355858777404416, -4716328880610265464, -7106190945422409728, -1744732121842464300, -3514964767574017536, 16961315295446680052, -6147932695873468416, 9514541545429002336, 4787123063036428800]

def refSeq4 : List ℤ := [0, 1, -8, 12, 64, -210, -96, 1016, -512, -2043, 1680, 1092, 768, 1382, -8128, -2520, 4096, 14706, 16344, -39940, -13440, 12192, -8736, 68712, -6144, -34025, -11056, -50760, 65024, -102570, 20160, 227552, -32768, 13104, -117648, -213360, -130752, 160526, 319520, 16584, 107520, 10842, -97536, -630748, 69888, 429030, -549696, 472656, 49152, 208713, 272200, 176472, 88448, -1494018, 406080, -229320, -520192, -479280, 820560, 2640660, -161280, 827702, -1820416, -2075688, 262144, -290220, -104832, -126004, 941184, 824544, 1706880]

def refSeq5 : List ℤ := [0, 1, 18, 84, 292, 630, 1512, 2408, 4680, 6813, 11340, 14652, 24528, 28574, 43344, 52920, 74896, 83538, 122634, 130340, 183960, 202272, 263736, 279864, 393120, 393775, 514332, 551880, 703136, 707310, 952560, 923552, 1198368, 1230768, 1503684, 1517040, 1989396, 1874198, 2346120, 2400216, 2948400, 2825802, 3640896, 3418844, 4278384, 4292190, 5037552, 4879728, 6291264, 5781657, 7087950, 7017192, 8343608, 7890534, 9933840, 9230760, 11269440, 10948560, 12731580, 12117420, 15452640, 13845902, 16623936, 16405704, 19173952, 18001620, 22153824, 20151188, 24393096, 23508576, 27306720]

def refSeq6 : List ℤ := [0, 1, 456, 50652, -316352, -2377410, 23097312, -16917544, -383331840, 1403363637, -1084098960, -16212108, -16023861504, 50421615062, -7714400064, -120420571320, -8939761664, 225070099506, 639933818472, -1710278572660, 752098408320, -856907438688, -7392721248, 14036534788872, -19416524359680, -13421408020025, 22992256468272, 12212307114840, 5351898879488, 1137835269510, -54911780521920, -104626880141728, 196899752411136, -821175694416, 102631965374736, 40219938281040, -443956893292224, -169392327370594, -779887029132960, 2553955646120424, 911336949734400, -3309984750560838, -390749792041728, 1127913532193492, 5128732790016, -3336370744240170, 6400659863725632, 3498693987674256, -452816807804928, -11112691890381207, -6120162057131400, 11400250680177912, -15950978768093824, 29956294112980302, 5568812044367040, 38542827680280, 6485033269800960, -86629030262374320, 518852882896560, 58391397642732420, 38095288578224640, 23373685132672742, -47709857344627968, -23741466076947528, 94473296862773248, -119872851864549420, -374456116653696, -205102524257382244, -71201376118922112, 710978560125944544, 18340291856154240]

end XiongBridge

namespace XiongBridge
open XiongTransfer XiongElim XiongDegree XiongDet Matrix Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

noncomputable def universalFree (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R) (n : ℕ) :
    MvPolynomial (Fin 4) R :=
  (runElim (MvPolynomial.C lam) (MvPolynomial.C ∘ y) (MvPolynomial.C i₁) (MvPolynomial.C i₂)
    (MvPolynomial.C i₃) (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)).freeEq n

theorem universalFree_eval (φ : R →+* S) (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R)
    (v : Fin 4 → S) (n : ℕ) :
    MvPolynomial.eval v ((universalFree lam y i₁ i₂ i₃ n).map φ) =
    (runElim (φ lam) (φ ∘ y) (φ i₁) (φ i₂) (φ i₃) (v 0) (v 1) (v 2) (v 3)).freeEq n := by
  let ψ := (MvPolynomial.eval v).comp (MvPolynomial.map φ)
  have he := congrFun (map_runElim ψ (MvPolynomial.C lam) (MvPolynomial.C ∘ y)
    (MvPolynomial.C i₁) (MvPolynomial.C i₂) (MvPolynomial.C i₃)
    (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)).2 n
  simpa [ψ,universalFree,Function.comp_def] using he

theorem extract_free (lam : S) (y : ℕ → S) (i₁ i₂ i₃ a b c d : S)
    (h : (polyMatrix lam y i₁ i₂ i₃).map (Polynomial.eval a) *ᵥ monomVec b c d = 0)
    (n : ℕ) (hn : n ∈ freeIndices) :
    (runElim lam y i₁ i₂ i₃ a b c d).freeEq n = 0 := by
  classical
  have H : ∀ n ∈ freeIndices, ∃ i : Fin 19, rowNumber i = n ∧ i ≠ 1 ∧ i ≠ 2 := by decide +kernel
  obtain ⟨i,rfl,hi,hj⟩ := H n hn
  have he := congrFun h i
  have hv := eval_polyRow lam y i₁ i₂ i₃ a b c d i
  rw [rowFactor,if_neg hi,if_neg hj,one_mul] at hv
  rw [← hv,MvPolynomial.eval₂_eq']
  let P := polyRow lam y i₁ i₂ i₃ i
  let term := fun e => (P.coeff e).eval a * ∏ k, (![b,c,d] : Fin 3 → S) k ^ e k
  change (∑ e ∈ P.support,term e) = 0
  change (∑ j,term (columnIndex j)) = 0 at he
  rw [← Finset.sum_image (g := columnIndex) (f := term) (fun _ _ _ _ h => columnIndex_injective h)] at he
  rw [← he]
  exact Finset.sum_subset (polyRow_support lam y i₁ i₂ i₃ i) (fun e _ hₑ => by
    change e ∉ P.support at hₑ
    simp [term,MvPolynomial.notMem_support_iff.mp hₑ])

theorem monomVec_coords (b c d : R) :
    monomVec b c d 7 = b ∧ monomVec b c d 3 = c ∧ monomVec b c d 1 = d := by
  simp [monomVec,Fin.prod_univ_three,columnIndex,columnPowers]

variable {p : ℕ} [Fact p.Prime]

theorem lift_free (lam : pIntSubring p) (y : ℕ → pIntSubring p) (i₁ i₂ i₃ : pIntSubring p)
    (b : ℕ → ℂ) (F : Polynomial ℤ) (hf : FactorsAt p (b 2) F)
    (a₀ b₀ c₀ d₀ : ZMod p) (rows : Fin 15 → Fin 19)
    (A : ∀ e : ℕ, 1 ≤ e → ZMod (p^e))
    (hA : ∀ e he, ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p) (A e he) = a₀)
    (hr : ∀ e he, (F.map (Int.castRingHom (ZMod (p^e)))).eval (A e he) = 0)
    (hM : let M := polyMatrix lam y i₁ i₂ i₃
          M.map (atPoint (toComplex p) (b 2)) *ᵥ monomVec (b 3) (b 4) (b 7) = 0)
    (hrk : (((polyMatrix lam y i₁ i₂ i₃).submatrix rows Fin.succ).map (atPoint (toZMod p) a₀)).det ≠ 0)
    (h0 : (polyMatrix lam y i₁ i₂ i₃).map (atPoint (toZMod p) a₀) *ᵥ monomVec b₀ c₀ d₀ = 0)
    (e : ℕ) (he : 1 ≤ e) :
    ∃ B C D : ZMod (p^e), let f := ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p)
      f B = b₀ ∧ f C = c₀ ∧ f D = d₀ ∧
      ∀ n ∈ freeIndices, let φ := toZModPow p e
        (runElim (φ lam) (φ ∘ y) (φ i₁) (φ i₂) (φ i₃) (A e he) B C D).freeEq n = 0 := by
  let M := polyMatrix lam y i₁ i₂ i₃
  let v := monomVec (b 3) (b 4) (b 7)
  obtain ⟨L,T,_,_,_,_,H⟩ := cramer_lift_solution p M (b 2) v (monomVec_zero ..) hM F
    (fun P hP e _ => hf.reduce p hP (toZModPow p e)) a₀ A hA hr rows hrk
  obtain ⟨_,lift,base⟩ := H e he
  let u : Fin 16 → ZMod (p^e) := Fin.cons (1 : ZMod (p^e)) (fun j => atPoint (toZModPow p e) (A e he) (T j) *
    (atPoint (toZModPow p e) (A e he) L)⁻¹)
  have H₀ := base (monomVec b₀ c₀ d₀) (monomVec_zero ..) h0
  obtain ⟨hb,hc,hd⟩ := monomVec_coords b₀ c₀ d₀
  refine ⟨u 7,u 3,u 1,(H₀ 7).trans hb,(H₀ 3).trans hc,(H₀ 1).trans hd,?_⟩
  intro n hn
  apply (universalFree_eval (toZModPow p e) lam y i₁ i₂ i₃ ![A e he,u 7,u 3,u 1] n).symm.trans
  apply lift (6 : Fin 15) 2 0
  rw [universalFree_eval]
  obtain ⟨hb',hc',hd'⟩ := monomVec_coords (b 3) (b 4) (b 7)
  change (runElim _ _ _ _ _ (b 2) (v 7) (v 3) (v 1)).freeEq n = 0
  rw [show v 7 = _ from hb',show v 3 = _ from hc',show v 1 = _ from hd']
  apply extract_free _ _ _ _ _ _ _ _ _ _ n hn
  rw [← map_polyMatrix]
  exact hM

end XiongBridge

namespace XiongBridge
open XiongElim Matrix
variable {R : Type*} [CommRing R] {y z : ℕ → R}

def clip (y : ℕ → R) (n : ℕ) := if n ≤ 70 then y n else 0

theorem conv_y_congr (hy : ∀ i ≤ 70, y i = z i) (b : ℕ → R) (n : ℕ) (hn : n ≤ 70) :
    convolution y b n = convolution z b n := by
  apply Finset.sum_congr rfl
  intro i _
  rw [hy _ ((Nat.sub_le ..).trans hn)]

theorem eq_y_congr (hy : ∀ i ≤ 70, y i = z i) (lam : R) (b : ℕ → R) (n : ℕ) (hn : n ≤ 70) :
    equation lam y b n = equation lam z b n := by
  have H : ∀ i : Fin 71, (splitPair i).1 ≤ 70 ∧ (splitPair i).2 ≤ 70 := by decide +kernel
  obtain ⟨hl,hr⟩ := H ⟨n,by omega⟩
  simp only [equation,conv_y_congr hy b n hn,conv_y_congr hy b _ hl,conv_y_congr hy b _ hr]

theorem mat_y_congr (hy : ∀ i ≤ 70, y i = z i) (q : Block) (hq : ∀ j, q.rows j ≤ 70) :
    q.mat y = q.mat z := by
  funext i j
  simp [Block.mat,kernelCoeff,hy _ ((Nat.sub_le ..).trans (hq i))]

theorem run_y_congr (hy : ∀ i ≤ 70, y i = z i) (lam i₁ i₂ i₃ a b c d : R) (n : ℕ) (hn : n ≤ 70) :
    (runElim lam y i₁ i₂ i₃ a b c d).freeEq n = (runElim lam z i₁ i₂ i₃ a b c d).freeEq n := by
  have H : ∀ q ∈ schedule, ∀ j, q.rows j ≤ 70 := by decide +kernel
  have hs (q : Block) (hq : q ∈ schedule) (old : ℕ → R) :
      q.step lam y i₁ i₂ i₃ old = q.step lam z i₁ i₂ i₃ old := by
    have eq (j : Fin q.size) := eq_y_congr hy lam (q.base old) _ (H q hq j)
    have sol : q.solve lam y i₁ i₂ i₃ old = q.solve lam z i₁ i₂ i₃ old := by
      unfold Block.solve
      simp only [eq,mat_y_congr hy q (H q hq)]
    simp only [Block.step,sol]
  have fold (l : List Block) (hl : ∀ q ∈ l, q ∈ schedule) (old : ℕ → R) :
      l.foldl (fun u q => q.step lam y i₁ i₂ i₃ u) old =
      l.foldl (fun u q => q.step lam z i₁ i₂ i₃ u) old := by
    induction l generalizing old with
    | nil => rfl
    | cons q l ih => simp only [List.foldl_cons,hs q (hl q (by simp)),ih (fun u hu => hl u (by simp [hu]))]
  simp only [runElim_eq,fold schedule (fun _ h => h),eq_y_congr hy lam _ n hn]

end XiongBridge

namespace XiongBridge
open XiongDet XiongElim Matrix

abbrev Tangent (p : ℕ) := TrivSqZeroExt (ZMod p) (Fin 6 → ZMod p)

def tangentValue {p : ℕ} (u : Tangent p) (w : Fin 6 → ZMod p) := dotProduct u.snd w

def TaylorRel (p μ : ℕ) (w : Fin 6 → ZMod p) (x x₀ : ZMod (p^(μ+1))) (u : Tangent p) : Prop :=
  u.fst = reduceMod p μ x₀ ∧ HasDerivMod p μ x x₀ (tangentValue u w)

variable {p μ : ℕ} {w : Fin 6 → ZMod p}

theorem TaylorRel.zero : TaylorRel p μ w 0 0 0 := by
  simp only [TaylorRel,tangentValue,TrivSqZeroExt.fst_zero, map_zero,TrivSqZeroExt.snd_zero,
    zero_dotProduct,true_and]
  exact HasDerivMod.const _

theorem TaylorRel.one : TaylorRel p μ w 1 1 1 := by
  simp only [TaylorRel,tangentValue,TrivSqZeroExt.fst_one, map_one,TrivSqZeroExt.snd_one,
    zero_dotProduct,true_and]
  exact HasDerivMod.const _

variable {x x₀ y y₀ : ZMod (p^(μ+1))} {u v : Tangent p}

theorem TaylorRel.add (hu : TaylorRel p μ w x x₀ u) (hv : TaylorRel p μ w y y₀ v) :
    TaylorRel p μ w (x+y) (x₀+y₀) (u+v) := by
  exact ⟨by simp [hu.1,hv.1],by simpa [tangentValue,add_dotProduct] using hu.2.add hv.2⟩

theorem TaylorRel.neg (hu : TaylorRel p μ w x x₀ u) : TaylorRel p μ w (-x) (-x₀) (-u) := by
  exact ⟨by simp [hu.1],by simpa [tangentValue,neg_dotProduct] using hu.2.neg⟩

theorem tangentValue_mul (u v : Tangent p) (w : Fin 6 → ZMod p) :
    tangentValue (u*v) w = tangentValue u w * v.fst + u.fst * tangentValue v w := by
  simp [tangentValue,TrivSqZeroExt.snd_mul,add_dotProduct,smul_dotProduct,smul_eq_mul,
    mul_comm,add_comm]

theorem TaylorRel.mul (hm : 1 ≤ μ) (hu : TaylorRel p μ w x x₀ u) (hv : TaylorRel p μ w y y₀ v) :
    TaylorRel p μ w (x*y) (x₀*y₀) (u*v) := by
  exact ⟨by simp [hu.1,hv.1],by simpa only [tangentValue_mul,hu.1,hv.1] using hu.2.mul hm hv.2⟩

def tInv (z : Tangent p) (a : ZMod p) : Tangent p :=
  ⟨a, fun j => -z.snd j * a * a⟩

theorem TaylorRel.inv [Fact p.Prime] (hm : 1 ≤ μ) (hu : TaylorRel p μ w x x₀ u)
    (hn : u.fst ≠ 0) : TaylorRel p μ w x⁻¹ x₀⁻¹ (tInv u u.fst⁻¹) := by
  have hn' : reduceMod p μ x₀ ≠ 0 := hu.1 ▸ hn
  have hh := hu.2.inv hm hn'
  have hu₀ : IsUnit x₀ := by
    have huval := ZMod.natCast_zmod_val x₀
    rw [← huval] at hn' ⊢
    rw [map_natCast] at hn'
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) (by omega)).mpr
      (mt (ZMod.natCast_eq_zero_iff _ _).mpr hn')
  constructor
  · change u.fst⁻¹ = _
    apply mul_left_cancel₀ hn
    rw [mul_inv_cancel₀ hn,hu.1,← map_mul,ZMod.mul_inv_of_unit _ hu₀,map_one]
  · have H : tangentValue (tInv u u.fst⁻¹) w = -tangentValue u w * u.fst⁻¹ * u.fst⁻¹ := by
      change (∑ i, (-u.snd i * u.fst⁻¹ * u.fst⁻¹) * w i) = -(∑ i, u.snd i*w i)*u.fst⁻¹*u.fst⁻¹
      rw [← Finset.sum_neg_distrib,Finset.sum_mul,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rwa [H,hu.1]

def taylorSubring (p μ : ℕ) (hm : 1 ≤ μ) (w : Fin 6 → ZMod p) :
    Subring (ZMod (p^(μ+1)) × ZMod (p^(μ+1)) × Tangent p) where
  carrier := {t | TaylorRel p μ w t.1 t.2.1 t.2.2}
  zero_mem' := TaylorRel.zero
  one_mem' := TaylorRel.one
  neg_mem' := TaylorRel.neg
  add_mem' := TaylorRel.add
  mul_mem' := TaylorRel.mul hm

def freeAt {A : Type*} [CommRing A] (a : Fin 8 → A) (y : ℕ → A) (n : ℕ) :=
  (runElim (a 0) y (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7)).freeEq n

theorem map_freeAt {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (a : Fin 8 → A) (y : ℕ → A) (n : ℕ) :
    φ (freeAt a y n) = freeAt (φ ∘ a) (φ ∘ y) n :=
  congrFun (map_runElim φ (a 0) y (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7)).2 n

theorem TaylorRel.congr {x' y' : ZMod (p^(μ+1))} {v' : Tangent p}
    (h : TaylorRel p μ w x y u) (hx : x = x') (hy : y = y') (hu : u = v') :
    TaylorRel p μ w x' y' v' := hx ▸ hy ▸ hu ▸ h

theorem freeAt_relation {A B C D : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (f : A →+* B) (g : A →+* C) (l : A →+* D) (P : B → C → D → Prop)
    (h : ∀ t, P (f t) (g t) (l t)) (X : Fin 8 → A) (Y : ℕ → A) (n : ℕ) :
    P (freeAt (f ∘ X) (f ∘ Y) n) (freeAt (g ∘ X) (g ∘ Y) n) (freeAt (l ∘ X) (l ∘ Y) n) := by
  rw [← map_freeAt,← map_freeAt,← map_freeAt]
  exact h _

theorem TaylorRel.run (hm : 1 ≤ μ)
    (a b : Fin 8 → ZMod (p^(μ+1))) (d : Fin 8 → Tangent p)
    (y z : ℕ → ZMod (p^(μ+1))) (dy : ℕ → Tangent p)
    (h : ∀ i, TaylorRel p μ w (a i) (b i) (d i))
    (hy : ∀ i, TaylorRel p μ w (y i) (z i) (dy i)) (n : ℕ) :
    TaylorRel p μ w (freeAt a y n) (freeAt b z n) (freeAt d dy n) := by
  let S := taylorSubring p μ hm w
  let X (i) : S := ⟨(a i,b i,d i),h i⟩
  let Y (i) : S := ⟨(y i,z i,dy i),hy i⟩
  let f := (RingHom.fst _ _).comp S.subtype
  let g := (RingHom.fst _ _).comp ((RingHom.snd _ _).comp S.subtype)
  let l := (RingHom.snd _ _).comp ((RingHom.snd _ _).comp S.subtype)
  have H (t : S) : TaylorRel p μ w (f t) (g t) (l t) := t.2
  have E := freeAt_relation f g l (TaylorRel p μ w) H X Y n
  have fa : f ∘ X = a := rfl
  have ga : g ∘ X = b := rfl
  have la : l ∘ X = d := rfl
  have fy : f ∘ Y = y := rfl
  have gy : g ∘ Y = z := rfl
  have ly : l ∘ Y = dy := rfl
  simpa only [fa,ga,la,fy,gy,ly] using E

end XiongBridge

namespace XiongBridge
open XiongDet XiongBernoulli XiongElim XiongTransfer Matrix

def jet {p : ℕ} (a : ZMod p) (j : Fin 6) (s : ZMod p) : Tangent p :=
  ⟨a, Pi.single j s⟩

theorem jet_apply {p : ℕ} (a : ZMod p) (j : Fin 6) (s : ZMod p) (w : Fin 6 → ZMod p) :
    tangentValue (jet a j s) w = s * w j := by
  simp [tangentValue,jet, dotProduct,Pi.single_apply,ite_mul]

def derivativeSigma (k i : ℕ) : ℤ :=
  ((sigmaFast (2*k-1+70) i : ℤ) - sigmaFast (2*k-1) i)/71

def refSigma (k : ℕ) (i : ℕ) : Tangent 71 :=
  if i ≤ 70 then jet (sigmaField k i) 5 (derivativeSigma k i : ZMod 71) else 0

def lambdaJet (k : ℤ) : Tangent 71 := jet (k : ZMod 71) 4 1

def refInputs (k : ℕ) (lam : ℤ) (pt : Fin 4 → ℤ) : Fin 8 → Tangent 71 :=
  let y := refSigma k
  let inv := fun z : Tangent 71 => tInv z (fastInv z.fst)
  ![lambdaJet lam, inv (detBlock1 y), inv (detBlock2 y), inv (detBlock3 y),
    jet (pt 0) 0 1, jet (pt 1) 1 1, jet (pt 2) 2 1, jet (pt 3) 3 1]

def jacRows : Fin 6 → ℕ := ![21,35,36,39,40,45]

noncomputable def jacMatrix (k : ℕ) (lam : ℤ) (pt : Fin 4 → ℤ) : Matrix (Fin 6) (Fin 6) (ZMod 71) :=
  Matrix.of fun i => (freeAt (refInputs k lam pt) (refSigma k) (jacRows i)).snd

def jacDet (k : ℕ) (lam : ℤ) (pt : Fin 4 → ℤ) :=
  let v := refInputs k lam pt
  let r := listElim (v 0) (refSigma k) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
  detList 71 6 (List.ofFn (fun i => List.ofFn (fun j : Fin 6 => ((r (jacRows i)).snd j).val))) 1

theorem jacDet_spec (k : ℕ) (lam : ℤ) (pt : Fin 4 → ℤ) :
    (jacDet k lam pt : ZMod 71) = (jacMatrix k lam pt).det := by
  let : Fact (Nat.Prime 71) := ⟨by decide⟩
  apply detList_eq_det (by decide)
  intro i j
  simp only [entry,List.getElem?_ofFn,i.isLt,j.isLt,dif_pos,Option.getD_some,ZMod.natCast_zmod_val,
    listElim_eq,jacMatrix,Matrix.of_apply,freeAt]

theorem TaylorRel.det {μ : ℕ} (hm : 1 ≤ μ) (w : Fin 6 → ZMod 71)
    (y z : ℕ → ZMod (71^(μ+1))) (dy : ℕ → Tangent 71)
    (hy : ∀ i, TaylorRel 71 μ w (y i) (z i) (dy i)) (q : Block) :
    TaylorRel 71 μ w (detEval (q.mat y)) (detEval (q.mat z)) (detEval (q.mat dy)) := by
  let S := taylorSubring 71 μ hm w
  let Y (i) : S := ⟨(y i,z i,dy i),hy i⟩
  let f := (RingHom.fst _ _).comp S.subtype
  let g := (RingHom.fst _ _).comp ((RingHom.snd _ _).comp S.subtype)
  let l := (RingHom.snd _ _).comp ((RingHom.snd _ _).comp S.subtype)
  have H (r : S) : TaylorRel 71 μ w (f r) (g r) (l r) := r.2
  have E := H (detEval (q.mat Y))
  rw [map_block_det,map_block_det,map_block_det] at E
  exact E

theorem sigma_rel {k t μ : ℕ} (hk : 0 < k) (ht : 0 < t)
    (hμ : μ ≤ 1+padicValNat 71 t) {w : Fin 6 → ZMod 71}
    (dz : HasDerivMod 71 μ ((71 : ZMod (71^(μ+1)))*t) 0 (w 5)) (i : ℕ) :
    TaylorRel 71 μ w
      (clip (fun i => (ArithmeticFunction.sigma (2*(k+35*t)-1) i : ZMod (71^(μ+1)))) i)
      (clip (fun i => (ArithmeticFunction.sigma (2*k-1) i : ZMod (71^(μ+1)))) i)
      (refSigma k i) := by
  let : Fact (Nat.Prime 71) := ⟨by decide⟩
  by_cases hi : i ≤ 70
  · simp only [clip,refSigma,if_pos hi]
    constructor
    · simp [jet,sigmaField]
    · rw [jet_apply]
      obtain ⟨d,hd,hd'⟩ := dz
      refine ⟨derivativeSigma k i * d,by simp [hd],?_⟩
      have h := sigma_perturbation (p := 71) (by decide) (by omega : i < 71) hk ht
      let f := ZMod.castHom (pow_dvd_pow 71 (Nat.add_le_add_right hμ 1)) (ZMod (71^(μ+1)))
      have H := congrArg f h
      simp only [← sigmaFast_eq] at H
      change f (((sigmaFast (2*(k+35*t)-1) i : ℤ) - sigmaFast (2*k-1) i : ℤ) : ZMod _) =
        f ((71 * (t : ZMod _)) * (derivativeSigma k i : ZMod _)) at H
      simp only [Int.cast_sub,Int.cast_natCast,map_sub,map_natCast,map_mul,map_ofNat,map_intCast] at H
      rw [zero_add] at hd'
      rw [hd'] at H
      simp only [sigmaFast_eq] at H
      push_cast at H ⊢
      linear_combination H
  · simpa only [clip,refSigma,if_neg hi] using (TaylorRel.zero (p := 71) (μ := μ) (w := w))

end XiongBridge

namespace XiongBridge
open XiongBernoulli XiongDet XiongTransfer XiongElim Matrix

structure Reference where
  seq : List ℤ
  rows : Fin 15 → Fin 19

def Reference.pt (r : Reference) : Fin 4 → ℤ :=
  ![r.seq[2]?.getD 0,r.seq[3]?.getD 0,r.seq[4]?.getD 0,r.seq[7]?.getD 0]

def Reference.valid (r : Reference) (k : ℕ) (lam : ℤ) (g : Grid) : Prop :=
  RefEq lam k r.seq ∧ (jacDet k lam r.pt : ZMod 71) ≠ 0 ∧
  (Grid.detRows 71 g (r.pt 0 : ZMod 71).val r.rows Fin.succ : ZMod 71) ≠ 0

def CaseData.at71 (c : CaseData) : CaseData := {c with p := 71}

end XiongBridge

namespace XiongBridge
open XiongBernoulli XiongDet XiongTransfer XiongElim Matrix

theorem at_precision {p m L : ℕ} (hm : m ≤ L) (u : ZMod (p^(L+1))) {z : ℤ}
    (hu : (z : ZMod (p^(L+1))) = u) :
    (z : ZMod (p^(m+1))) = ZMod.castHom (pow_dvd_pow p (Nat.add_le_add_right hm 1)) _ u := by
  rw [← hu,map_intCast]

theorem jac_action (k : ℕ) (lam : ℤ) (pt : Fin 4 → ℤ) (w : Fin 6 → ZMod 71) (j : Fin 6) :
    (jacMatrix k lam pt *ᵥ w) j = tangentValue (freeAt (refInputs k lam pt) (refSigma k) (jacRows j)) w := by
  simp only [Matrix.mulVec,dotProduct,jacMatrix,Matrix.of_apply,tangentValue]

set_option maxHeartbeats 1500000 in
private noncomputable def verified_rigidity (k t : ℕ) (hk : 0 < k) (ht : 0 < t) (lam : ℤ) (pt : Fin 4 → ℤ)
    (base : ∀ {μ : ℕ} (i₁ i₂ i₃ : ZMod (71^(μ+1))),
      let z := fun i => (ArithmeticFunction.sigma (2*k-1) i : ZMod (71^(μ+1)))
      i₁ * detBlock1 z = 1 → i₂ * detBlock2 z = 1 → i₃ * detBlock3 z = 1 →
      ∀ n ∈ freeIndices, (runElim (lam : ZMod _) z i₁ i₂ i₃ (pt 0) (pt 1) (pt 2) (pt 3)).freeEq n = 0)
    (hB : let z := sigmaField (p := 71) k
      detBlock1 z ≠ 0 ∧ detBlock2 z ≠ 0 ∧ detBlock3 z ≠ 0)
    (hJ : (jacMatrix k lam pt).det ≠ 0)
    (L : ℕ) (hL : L = 1+padicValNat 71 t)
    (v : Fin 5 → ZMod (71^(L+1)))
    (hred : ∀ i, ZMod.castHom (dvd_pow_self 71 (by omega : L+1 ≠ 0)) (ZMod 71) (v i) =
      ((![pt 0,pt 1,pt 2,pt 3,lam] : Fin 5 → ℤ) i : ZMod 71))
    (i₁ i₂ i₃ : ZMod (71^(L+1)))
    (hI : let y := fun i => (ArithmeticFunction.sigma (2*(k+35*t)-1) i : ZMod (71^(L+1)))
      i₁*detBlock1 y = 1 ∧ i₂*detBlock2 y = 1 ∧ i₃*detBlock3 y = 1)
    (heq : ∀ n ∈ freeIndices, (runElim (v 4) (fun i => (ArithmeticFunction.sigma (2*(k+35*t)-1) i : ZMod _))
      i₁ i₂ i₃ (v 0) (v 1) (v 2) (v 3)).freeEq n = 0) : PLift (False) := ⟨by
  let : Fact (Nat.Prime 71) := ⟨by decide⟩
  let v₀ : Fin 5 → ℤ := ![pt 0,pt 1,pt 2,pt 3,lam]
  choose lift hlift using fun i => ZMod.intCast_surjective (v i)
  let Δ : Fin 6 → ℤ := Fin.lastCases (71 * (t : ℤ)) (fun i => lift i - v₀ i)
  have hearly (i : Fin 5) : Δ i.castSucc = lift i - v₀ i := Fin.lastCases_castSucc .. 
  have hend : Δ 5 = 71 * (t : ℤ) := Fin.lastCases_last ..
  have hdvd (i : Fin 6) : (71 : ℤ) ∣ Δ i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change (71 : ℤ) ∣ Δ 5
      rw [hend]; exact dvd_mul_right .. 
    · rw [hearly]
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 71).mp
      rw [Int.cast_sub,sub_eq_zero]
      have hh := congrArg (ZMod.castHom (dvd_pow_self 71 (by omega : L+1 ≠ 0)) (ZMod 71)) (hlift j)
      exact (map_intCast ..).symm.trans (hh.trans (hred j))
  have hend' : ¬ (71 : ℤ)^(L+1) ∣ Δ 5 := by
    rw [hend,pow_succ',Int.mul_dvd_mul_iff_left (by decide : (71 : ℤ) ≠ 0)]
    exact_mod_cast (show ¬ 71^L ∣ t from by rw [hL,Nat.add_comm]; exact pow_succ_padicValNat_not_dvd ht.ne')
  obtain ⟨μ,hm,hM,w,_,hw,hJw⟩ := rank_six_rigidity_contradiction 71 L (by omega) Δ hdvd hend'
  let Q := ZMod (71^(μ+1))
  let f := ZMod.castHom (pow_dvd_pow 71 (Nat.add_le_add_right hM 1)) Q
  have dv (j : Fin 5) : HasDerivMod 71 μ (f (v j)) (v₀ j : Q) (w j.castSucc) := by
    obtain ⟨d,hdr,hd⟩ := hw j.castSucc
    rw [hearly,Int.cast_sub] at hd
    refine ⟨d,hdr,?_⟩
    rw [← at_precision hM (v j) (hlift j)]
    linear_combination hd
  have dt : HasDerivMod 71 μ ((71 : Q)*t) 0 (w 5) := by
    obtain ⟨d,hd,hz⟩ := hw 5
    exact ⟨d,hd,by simpa only [hend,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,zero_add] using hz⟩
  let y (i : ℕ) : Q := ArithmeticFunction.sigma (2*(k+35*t)-1) i
  let z (i : ℕ) : Q := ArithmeticFunction.sigma (2*k-1) i
  have hy (i) : TaylorRel 71 μ w (clip y i) (clip z i) (refSigma k i) :=
    sigma_rel hk ht (hL ▸ hM) dt i
  have hdet (q : Block) (hq : ∀ j, q.rows j ≤ 70) :
      TaylorRel 71 μ w (detEval (q.mat y)) (detEval (q.mat z)) (detEval (q.mat (refSigma k))) := by
    have H := TaylorRel.det hm w _ _ _ hy q
    rwa [mat_y_congr (y := clip y) (z := y) (fun i hi => if_pos hi) q hq,
      mat_y_congr (y := clip z) (z := z) (fun i hi => if_pos hi) q hq] at H
  have hu (q : Block) (hq : ∀ j, q.rows j ≤ 70) (hn : detEval (q.mat (sigmaField (p := 71) k)) ≠ 0) :
      (detEval (q.mat (refSigma k))).fst ≠ 0 := by
    rw [(hdet q hq).1,map_block_det]
    have hz : reduceMod 71 μ ∘ z = sigmaField k := funext (fun i => map_natCast _ _)
    rwa [hz]
  have hinv (q : Block) (hq : ∀ j, q.rows j ≤ 70) (hn : detEval (q.mat (sigmaField (p := 71) k)) ≠ 0) :
      TaylorRel 71 μ w (detEval (q.mat y))⁻¹ (detEval (q.mat z))⁻¹
        (tInv (detEval (q.mat (refSigma k))) (fastInv (detEval (q.mat (refSigma k))).fst)) := by
    rw [fastInv_eq (by decide : 71 < 512)]
    exact (hdet q hq).inv hm (hu q hq hn)
  have unitZ (q : Block) (hq : ∀ j, q.rows j ≤ 70) (hn : detEval (q.mat (sigmaField (p := 71) k)) ≠ 0) :
      IsUnit (detEval (q.mat z)) := by
    let x := detEval (q.mat z)
    have h : reduceMod 71 μ x ≠ 0 := (hdet q hq).1 ▸ (hu q hq hn)
    rw [← ZMod.natCast_zmod_val x,map_natCast] at h
    rw [← ZMod.natCast_zmod_val (detEval (q.mat z))]
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow (by decide : Nat.Prime 71) (by omega)).2
      (mt (ZMod.natCast_eq_zero_iff _ _).mpr h)
  let va : Fin 8 → Q := ![f (v 4),(detBlock1 y)⁻¹,(detBlock2 y)⁻¹,(detBlock3 y)⁻¹,f (v 0),f (v 1),f (v 2),f (v 3)]
  let vb : Fin 8 → Q := ![(lam : Q),(detBlock1 z)⁻¹,(detBlock2 z)⁻¹,(detBlock3 z)⁻¹,(pt 0 : Q),(pt 1 : Q),(pt 2 : Q),(pt 3 : Q)]
  have coords (j : Fin 5) : TaylorRel 71 μ w (f (v j)) (v₀ j : Q) (jet (v₀ j) j.castSucc 1) := by
    exact ⟨by simp [jet],by simpa only [jet_apply,one_mul] using dv j⟩
  have ins (i) : TaylorRel 71 μ w (va i) (vb i) (refInputs k lam pt i) := by
    fin_cases i
    · exact coords 4
    · exact hinv block1 (by decide) hB.1
    · exact hinv block2 (by decide) hB.2.1
    · exact hinv block3 (by decide) hB.2.2
    · exact coords 0
    · exact coords 1
    · exact coords 2
    · exact coords 3
  have E (q : Block) {u : ZMod (71^(L+1))} (h : u * detEval (q.mat (fun i =>
      (ArithmeticFunction.sigma (2*(k+35*t)-1) i : ZMod (71^(L+1))))) = 1) : f u = (detEval (q.mat y))⁻¹ := by
    have H := congrArg f h
    simp only [map_one,map_mul,map_block_det] at H
    have hy' : f ∘ (fun i => (ArithmeticFunction.sigma (2*(k+35*t)-1) i : ZMod (71^(L+1)))) = y :=
      funext (fun i => map_natCast f _)
    rw [hy'] at H
    rw [← mul_one (f u), ← ZMod.mul_inv_of_unit _ (isUnit_iff_exists_inv'.2 ⟨_,H⟩),← mul_assoc,H,one_mul]
  have baseEq := base (μ := μ) (detBlock1 z)⁻¹ (detBlock2 z)⁻¹ (detBlock3 z)⁻¹
    (by change (detBlock1 z)⁻¹ * detBlock1 z = 1; rw [mul_comm]; exact ZMod.mul_inv_of_unit _ (unitZ block1 (by decide) hB.1))
    (by change (detBlock2 z)⁻¹ * detBlock2 z = 1; rw [mul_comm]; exact ZMod.mul_inv_of_unit _ (unitZ block2 (by decide) hB.2.1))
    (by change (detBlock3 z)⁻¹ * detBlock3 z = 1; rw [mul_comm]; exact ZMod.mul_inv_of_unit _ (unitZ block3 (by decide) hB.2.2))
  apply hJw _ hJ
  funext j
  let n := jacRows j
  have hn : n ∈ freeIndices := (by decide : ∀ j, jacRows j ∈ freeIndices) j
  have hn' : n ≤ 70 := (by decide : ∀ j, jacRows j ≤ 70) j
  have H := (TaylorRel.run hm va vb (refInputs k lam pt) (clip y) (clip z) _ ins hy n).2
  have clipEq (r : Fin 8 → Q) (s : ℕ → Q) :
      freeAt r (clip s) n = freeAt r s n :=
    run_y_congr (fun i hi => if_pos hi) _ _ _ _ _ _ _ _ n hn'
  rw [clipEq,clipEq,show freeAt vb z n = 0 from baseEq n hn] at H
  have mov : freeAt va y n = 0 := by
    have H' := congrArg f (heq n hn)
    have mapEq := congrFun (map_runElim f (v 4) (fun i =>
      (ArithmeticFunction.sigma (2*(k+35*t)-1) i : ZMod _)) i₁ i₂ i₃ (v 0) (v 1) (v 2) (v 3)).2 n
    change f _ = _ at mapEq
    rw [mapEq,map_zero] at H'
    have hfy : f ∘ (fun i => (ArithmeticFunction.sigma (2*(k+35*t)-1) i : ZMod (71^(L+1)))) = y :=
      funext (fun i => map_natCast f _)
    rw [hfy,E block1 hI.1,E block2 hI.2.1,E block3 hI.2.2] at H'
    exact H'
  rw [mov] at H
  exact (jac_action k lam pt w j).trans H.eq_zero_imp⟩

theorem rigidity (k t : ℕ) (hk : 0 < k) (ht : 0 < t) (lam : ℤ) (pt : Fin 4 → ℤ)
    (base : ∀ {μ : ℕ} (i₁ i₂ i₃ : ZMod (71^(μ+1))),
      let z := fun i => (ArithmeticFunction.sigma (2*k-1) i : ZMod (71^(μ+1)))
      i₁ * detBlock1 z = 1 → i₂ * detBlock2 z = 1 → i₃ * detBlock3 z = 1 →
      ∀ n ∈ freeIndices, (runElim (lam : ZMod _) z i₁ i₂ i₃ (pt 0) (pt 1) (pt 2) (pt 3)).freeEq n = 0)
    (hB : let z := sigmaField (p := 71) k
      detBlock1 z ≠ 0 ∧ detBlock2 z ≠ 0 ∧ detBlock3 z ≠ 0)
    (hJ : (jacMatrix k lam pt).det ≠ 0)
    (L : ℕ) (hL : L = 1+padicValNat 71 t)
    (v : Fin 5 → ZMod (71^(L+1)))
    (hred : ∀ i, ZMod.castHom (dvd_pow_self 71 (by omega : L+1 ≠ 0)) (ZMod 71) (v i) =
      ((![pt 0,pt 1,pt 2,pt 3,lam] : Fin 5 → ℤ) i : ZMod 71))
    (i₁ i₂ i₃ : ZMod (71^(L+1)))
    (hI : let y := fun i => (ArithmeticFunction.sigma (2*(k+35*t)-1) i : ZMod (71^(L+1)))
      i₁*detBlock1 y = 1 ∧ i₂*detBlock2 y = 1 ∧ i₃*detBlock3 y = 1)
    (heq : ∀ n ∈ freeIndices, (runElim (v 4) (fun i => (ArithmeticFunction.sigma (2*(k+35*t)-1) i : ZMod _))
      i₁ i₂ i₃ (v 0) (v 1) (v 2) (v 3)).freeEq n = 0) : False :=
  (verified_rigidity k t hk ht lam pt base hB hJ L hL v hred i₁ i₂ i₃ hI heq).down

end XiongBridge

namespace XiongBridge
open XiongBernoulli XiongDet XiongTransfer XiongElim XiongDegree Matrix Polynomial

theorem finite_inverse {p : ℕ} [Fact p.Prime] {k k0 : ℕ} (hk : 0<k) (hk0 : 0<k0)
    (he : 2*k ≡ 2*k0 [MOD p-1]) (q : Block) (s : pIntSubring p)
    (hs : s * detEval (q.mat (sigLocal p k)) = 1) :
    toZMod p s = (detEval (q.mat (sigmaField k0)))⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  simpa only [map_mul,map_one,map_block_det,finite_sig hk hk0 he] using congrArg (toZMod p) hs

theorem local_specialize (c : CaseData) [Fact c.p.Prime] (k : ℕ) (hk : 0<k) (hk0 : 0<c.k0)
    (he : 2*k ≡ 2*c.k0 [MOD c.p-1]) (lam i₁ i₂ i₃ : pIntSubring c.p)
    (hl : toZMod c.p lam = lambdaField c.p c.g c.k0)
    (h₁ : i₁ * detBlock1 (sigLocal c.p k) = 1) (h₂ : i₂ * detBlock2 (sigLocal c.p k) = 1)
    (h₃ : i₃ * detBlock3 (sigLocal c.p k) = 1) (x : ZMod c.p) :
    (polyMatrix lam (sigLocal c.p k) i₁ i₂ i₃).map (atPoint (toZMod c.p) x) = caseMatrix c x := by
  change ((polyMatrix lam (sigLocal c.p k) i₁ i₂ i₃).map (Polynomial.map (toZMod c.p))).map (Polynomial.eval x) = _
  rw [map_polyMatrix,hl,finite_sig hk hk0 he,finite_inverse hk hk0 he block1 _ h₁,
    finite_inverse hk hk0 he block2 _ h₂,finite_inverse hk hk0 he block3 _ h₃]
  rfl

local instance : Fact (Nat.Prime 71) := ⟨by decide⟩

local instance (c : CaseData) : Fact c.at71.p.Prime := ⟨by change Nat.Prime 71; decide⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private noncomputable def verified_surviving_weight (c₀ : CaseData) (g : Grid) (refs : List Reference) (lam₀ : ℤ)
    (hmem : c₀.at71 ∈ allCases) (hk0 : c₀.k0 ≤ 7)
    (hD1 : caseMinor c₀.at71 c₀.m1 = ofListMod 71 c₀.d1)
    (hD2 : caseMinor c₀.at71 c₀.m2 = ofListMod 71 c₀.d2)
    (hG : ∀ x : ℕ, caseMatrix c₀.at71 (x : ZMod 71) = Grid.eval 71 g x)
    (hre : (c₀.roots.map (fun x => (x : ZMod 71))) = refs.map (fun r => (r.pt 0 : ZMod 71)))
    (hnodup : (refs.map (fun r => (r.pt 0 : ZMod 71))).Nodup)
    (hvalid : ∀ r ∈ refs, r.valid c₀.k0 lam₀ g)
    (hLam : fastLam c₀.at71 = (lam₀ : ZMod 71))
    (k : ℕ) (hk : 2≤k) (he : 2*k ≡ 2*c₀.k0 [MOD 70])
    (b : ℕ → ℂ) (h0 : b 0 = 0) (hb : Multiplicative b) (hprod : Multiplicative (product k b)) : PLift (k = c₀.k0) := ⟨by
  by_contra hne
  have hres : k % 35 = c₀.k0 % 35 := by
    change 2*k % 70 = 2*c₀.k0 % 70 at he
    omega
  obtain ⟨t,ht,hk'⟩ : ∃ t, 0<t ∧ k=c₀.k0+35*t := by
    exact ⟨k/35,by omega,by omega⟩
  let c := c₀.at71
  let : Fact c.p.Prime := ⟨by change Nat.Prime 71; decide⟩
  have pos : 0<k := by omega
  have pos₀ : 0<c₀.k0 := (caseFacts hmem).2.2.2.2.1
  obtain ⟨F,hF,hL,hdeg,hGdiv⟩ := reduced_factor c hmem hD1 hD2 k pos he b h0 hb hprod
  have hdiv : F.map (Int.castRingHom (ZMod 71)) ∣
      ((refs.map (fun r => (r.pt 0 : ZMod 71))).map (fun r => X - C r)).prod := by
    rw [← hre,List.map_map]
    exact hGdiv
  obtain ⟨r,hr,_,_,liftA⟩ := simple_root_hensel_lift 71 F _ hnodup hL hdeg hdiv
  obtain ⟨ref,href,rfl⟩ := List.mem_map.mp hr
  obtain ⟨hEq,hJac,hRank⟩ := hvalid ref href
  choose A hA hroot using liftA
  obtain ⟨lam,i₁,i₂,i₃,_,hmod,u₁,u₂,u₃,ker,_⟩ := local_minors c hmem k pos he b h0 hb hprod
  let Y := sigLocal 71 k
  let z := sigmaField (p := 71) c₀.k0
  let M := polyMatrix lam Y i₁ i₂ i₃
  have hLam' : lambdaField 71 c₀.g c₀.k0 = (lam₀ : ZMod 71) := (fastLam_eq c (by decide : 71 < 512)).symm.trans hLam
  have specialize (x : ZMod 71) : M.map (atPoint (toZMod 71) x) = caseMatrix c x :=
    local_specialize c k pos pos₀ he lam i₁ i₂ i₃ hmod u₁ u₂ u₃ x
  have B : detBlock1 z ≠ 0 ∧ detBlock2 z ≠ 0 ∧ detBlock3 z ≠ 0 := by
    have H := (allCases_arith hmem).2
    exact ⟨H.1,H.2.1,H.2.2.1⟩
  let pt := ref.pt
  let r : ZMod 71 := pt 0
  have hrk : ((M.submatrix ref.rows Fin.succ).map (atPoint (toZMod 71) r)).det ≠ 0 := by
    change ((M.map (atPoint (toZMod 71) r)).submatrix ref.rows Fin.succ).det ≠ 0
    rw [specialize]
    have H := hG r.val
    rw [ZMod.natCast_zmod_val] at H
    rw [H,← Grid.detRows_spec (by decide : 71<512)]
    exact hRank
  have h0r : M.map (atPoint (toZMod 71) r) *ᵥ monomVec (pt 1) (pt 2) (pt 3) = 0 := by
    rw [specialize]
    change (polyMatrix (lambdaField 71 c₀.g c₀.k0) z _ _ _).map (Polynomial.eval r) *ᵥ _ = 0
    rw [hLam']
    apply polyMatrix_mulVec
    exact ref_free hEq _ _ _ (inv_mul_cancel₀ B.1) (inv_mul_cancel₀ B.2.1) (inv_mul_cancel₀ B.2.2)
  let L := 1+padicValNat 71 t
  let e := L+1
  have ep : 1 ≤ e := Nat.le_add_left 1 L
  obtain ⟨b₁,b₂,b₃,hb₁,hb₂,hb₃,hfree⟩ := lift_free lam Y i₁ i₂ i₃ b F hF
    r (pt 1) (pt 2) (pt 3) ref.rows A hA hroot ker hrk h0r e ep
  let φ := toZModPow 71 e
  have hσ : φ ∘ Y = fun i => (ArithmeticFunction.sigma (2*k-1) i : ZMod (71^e)) := funext (fun i => map_natCast _ _)
  have heq' (q : Block) {u : pIntSubring 71} (hu : u*detEval (q.mat Y) = 1) :
      φ u * detEval (q.mat (fun i => (ArithmeticFunction.sigma (2*k-1) i : ZMod (71^e)))) = 1 := by
    simpa only [map_mul,map_one,map_block_det,hσ] using congrArg φ hu
  let v : Fin 5 → ZMod (71^e) := ![A e ep,b₁,b₂,b₃,φ lam]
  apply rigidity c₀.k0 t pos₀ ht lam₀ pt _ B _ L rfl v _ (φ i₁) (φ i₂) (φ i₃) _ _
  · intro μ a b' c' z₀ ha hb' hc'
    exact ref_free hEq a b' c' ha hb' hc'
  · exact (jacDet_spec c₀.k0 lam₀ pt).symm.trans_ne hJac
  · intro i
    fin_cases i
    · exact hA e ep
    · exact hb₁
    · exact hb₂
    · exact hb₃
    · exact (DFunLike.congr_fun (toZMod_compat 71 ep) lam).trans (hmod.trans hLam')
  · change _ ∧ _ ∧ _
    rw [← hk']
    exact ⟨heq' block1 u₁,heq' block2 u₂,heq' block3 u₃⟩
  · intro n hn
    rw [← hk']
    have H := hfree n hn
    change (runElim (φ lam) (φ ∘ Y) _ _ _ _ _ _ _).freeEq n = 0 at H
    rwa [hσ] at H⟩

theorem surviving_weight (c₀ : CaseData) (g : Grid) (refs : List Reference) (lam₀ : ℤ)
    (hmem : c₀.at71 ∈ allCases) (hk0 : c₀.k0 ≤ 7)
    (hD1 : caseMinor c₀.at71 c₀.m1 = ofListMod 71 c₀.d1)
    (hD2 : caseMinor c₀.at71 c₀.m2 = ofListMod 71 c₀.d2)
    (hG : ∀ x : ℕ, caseMatrix c₀.at71 (x : ZMod 71) = Grid.eval 71 g x)
    (hre : (c₀.roots.map (fun x => (x : ZMod 71))) = refs.map (fun r => (r.pt 0 : ZMod 71)))
    (hnodup : (refs.map (fun r => (r.pt 0 : ZMod 71))).Nodup)
    (hvalid : ∀ r ∈ refs, r.valid c₀.k0 lam₀ g)
    (hLam : fastLam c₀.at71 = (lam₀ : ZMod 71))
    (k : ℕ) (hk : 2≤k) (he : 2*k ≡ 2*c₀.k0 [MOD 70])
    (b : ℕ → ℂ) (h0 : b 0 = 0) (hb : Multiplicative b) (hprod : Multiplicative (product k b)) : k = c₀.k0 :=
  (verified_surviving_weight c₀ g refs lam₀ hmem hk0 hD1 hD2 hG hre hnodup hvalid hLam k hk he b h0 hb hprod).down

end XiongBridge

namespace XiongBridge
open XiongElim XiongDegree XiongDet Polynomial Matrix

variable {R : Type*} [CommRing R]

theorem eqn_agrees (lam : R) (z b c : ℕ → R) (n h : ℕ) (hn : n ≤ h)
    (hm : (splitPair n).1 ≤ h) (hs : (splitPair n).2 ≤ h) (hc : ∀ i ≤ h, b i = c i) :
    equation lam z b n = equation lam z c n := by
  have hh (i : ℕ) (hi : i ≤ h) : convolution z b i = convolution z c i :=
    conv_congr z (fun _ hj => hc _ (hj.le.trans hi))
  simp only [equation,hh _ hn,hh _ hm,hh _ hs,hc _ hm,hc _ hs]

end XiongBridge

namespace XiongBridge
open XiongElim XiongDegree XiongDet Matrix Polynomial

abbrev CellTable := ℕ → Fin 16 → List ℕ

end XiongBridge

namespace XiongBridge
def bitField (z offset width : ℕ) := (z >>> offset) % (1 <<< width)

def layoutAt (n : ℕ) (j : Fin 16) :=
  let row := 0x15ac0000000000000000c8000000088000002002ab26914813216400431581400000000000000054100268000045204c80000164862b028000000a1d8abd5c6a9429cc7206d664acd3675310f40f3ed147a001700000218ac0a00000000000000026cc26020075b8400cb5d2540082391500034034a9b958ab33c98ca618f363001569a3a9887a07938000018400002c800860000000640011010011c6953a0047000007e38d6c004da28ca001e81e23d0a652986405f2e365a94009241190a434034420008400000c800060000000000000000000083142994a619017cb8d96a5002490464290d00cfce350a003b0000069aed2a00411c8a8001a019ef2691481321640043158140000000000000003d100000c20000164004300000003200088080075f0980801d6e10032d749500208e454000d00ce3214fa00370000061aad0a0039000a8001a019b2caa35117a3a400d35da540082391500034033580018400002c80086000000064220200000006869a45204c8590010c56050000000000000000c8214fa00370000061aad0a0039000a8001a0197ccaa35117a3a400d35da540082391500034032e44d22902642c800862b0280000000000000005850980801d6e10032d749500208e454000d00ca9400000034c00005daa90a0039000a8001a01941c26020075b8400cb5d2540082391500034032760018400002c80086000000064220200000004a90980801d6e10032d749500208e454000d00c94800000000000000000800000000000000000118426020075b8400cb5d25400823915000340320e84c0400eb7080196ba4a80104722a0006806402612c8008600000c84404000000000000000079000000034c00005daa90a0039000a8001a018e1426020075b8400cb5d2540082391500034031b50018400002c8008600000006422020000000360000000000000000042000000032000000c0064c00000034c00005daa90a0039000a8001a018c3184b200218000032110100000000000000001667cbc400db0000186b246800f4712a000680628cf978801b6000030d648d001e8e254000d00c4f80000000c800001100008000000000000000092325820055800009a451b000612c90c002b02923000000000000000000000000001000000000214c15c8014600002490464001640043000ac0a3dc00000022800003d000b800000008600158146f30572005180000924119000590010c002b028d130964004300000642202000000000000000017800000013400002290264001640043000ac0a2a400000022800003d000b80000000860015814540000000000000000008000000000000000000a300000000000000420000000320001800000011c00000013400002290264001640043000ac0a1ec00000022800003d000b800000008600158143300000004d000008a4099000590010c002b0285100000009a00001148132000b2002180056050980000000420000064000300000000000000001280000000000000000000000000000000010001e80000003080000590010c0000000c800220203c00000000000000020000000000000000000005e0000000c200001640043000000032000880809c0000000000000000006400000004400000100d00000003080000590010c0000000c800220200d00000006100000b2002180000001900044040180000000000000000000000000000000004000280000000000000000000400000000000000000280000000000000000008400000006400000180400000000000000000000000000000800000000600000000000000000001000000000000000000400000000000000000000000000000000000800000000000000000000000000000000000000800000000000000000000000000000000000000 >>> (155*n)
  let cell := bitField row (9*j.val) 9
  if cell=0 then 0 else 16*(bitField row 144 11+cell/8)+cell%8

def tableBits (p : ℕ) : ℕ := if p≤128 then 7 else 8

def unpackBase (p : ℕ) : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,k => if k=0 then [] else k%p :: unpackBase p n (k/p)

def decodeTable (p data : ℕ) : CellTable := fun n j =>
  let code := layoutAt n j
  let bits := tableBits p
  if code=0 then [] else unpackBase (2^bits) (code%16) (bitField data (bits*(code/16)) (bits*(code%16)))

end XiongBridge

namespace XiongPacked
open Polynomial

theorem eval_step (P : Polynomial ℕ) (x : ℕ) :
    P.eval x = P.coeff 0 + P.divX.eval x * x := by
  simpa only [eval_add,eval_mul,eval_C,eval_X,add_comm] using
    (congrArg (Polynomial.eval x) (divX_mul_X_add P)).symm

theorem digit_spec (P : Polynomial ℕ) (B : ℕ) (h : P.eval 1 < B) (i : ℕ) :
    (P.eval B / B^i) % B = P.coeff i := by
  have H := eval_step P 1
  simp only [mul_one] at H
  have hd : P.coeff 0 < B := by omega
  have ht : P.divX.eval 1 < B := by omega
  have hB : 0 < B := by omega
  induction i generalizing P with
  | zero => rw [pow_zero,Nat.div_one,eval_step,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hd]
  | succ i ih =>
    rw [pow_succ',← Nat.div_div_eq_div_mul,eval_step,Nat.add_mul_div_right _ _ hB,Nat.div_eq_of_lt hd,zero_add]
    simpa only [coeff_divX] using ih P.divX ht (eval_step P.divX 1 |>.trans (by simp))
      (by have := eval_step P.divX 1; simp only [mul_one] at this; omega)
      (by have := eval_step P.divX 1; simp only [mul_one] at this; omega)

end XiongPacked

namespace XiongPacked
open XiongBridge XiongElim XiongDegree XiongDet Polynomial Matrix

def monNat (k j : Fin 16) : ℕ :=
  let v := columnPowers j
  let e := columnPowers k
  v.1^e.1 * v.2.1^e.2.1 * v.2.2^e.2.2

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

def mixed (x : R) (cs : Fin 16 → List ℕ) (j : Fin 16) : R :=
  (List.ofFn fun k => horner x (cs k) * monNat k j).sum

theorem map_horner (φ : R →+* S) (x : R) (cs : List ℕ) :
    φ (horner x cs) = horner (φ x) cs := by
  induction cs with
  | nil => exact map_zero φ
  | cons a cs ih => change φ ((a : R)+x*horner x cs) = (a : S)+φ x*horner (φ x) cs
                    rw [map_add,map_mul,map_natCast,ih]

def conv (y b : ℕ → R) (n : ℕ) : R := ((List.range' 1 (n-1)).map (fun i => y (n-i)*b i)).sum

def rhs (lam : R) (b s : ℕ → R) (n : ℕ) : R :=
  let (m,k) := splitPair n
  b m * s k + b k * s m + lam * s m * s k

def nonprime := (List.range 71).filter (fun n => decide (1 < (splitPair n).2))
def solvedRows := schedule.flatMap fun q => List.ofFn q.rows

def constraints (x : R) (c : CaseData) (T : CellTable) (g : Grid) (j : Fin 16) : List (R × R) :=
  let y (i) := ((sigmaField (p := c.p) c.k0 i).val : R)
  let lam := ((fastLam c).val : R)
  let b := cached 71 (fun i => mixed x (T i) j)
  let s := cached 71 (conv y b)
  let r := cached 71 (rhs lam b s)
  let v := columnPowers j
  [(b 0,0),(b 1,1),(b 2,x),(b 3,v.1),(b 4,v.2.1),(b 7,v.2.2)] ++
    nonprime.map (fun n => (b n,b (splitPair n).1*b (splitPair n).2)) ++
    solvedRows.map (fun n => (s n, r n)) ++
    List.ofFn fun i : Fin 19 =>
      let f : R := if i=1 then v.2.1 else if i=2 then v.1 else 1
      (f*s (rowNumber i),mixed x (Grid.poly g i) j+f*r (rowNumber i))

open Polynomial
noncomputable def ev {R : Type*} [CommSemiring R] (f : R →+* ℕ) (b : ℕ) :
    Polynomial R →+* ℕ := (evalRingHom b).comp (mapRingHom f)

theorem coeff_le_total {R : Type*} [CommSemiring R] (f : R →+* ℕ) (P : Polynomial R) (i : ℕ) :
    f (P.coeff i) ≤ ev f 1 P := by
  let Q := P.map f
  change _ ≤ Q.eval 1
  have H : Q.coeff i = f (P.coeff i) := coeff_map ..
  rw [← H, Polynomial.eval_eq_sum]
  by_cases h : i ∈ Q.support
  · simpa [Polynomial.sum] using Finset.single_le_sum (f := fun j => Q.coeff j) (fun _ _ => Nat.zero_le _) h
  · simp [Polynomial.notMem_support_iff.mp h]

theorem ev_digit {R : Type*} [CommSemiring R] (f : R →+* ℕ) (P : Polynomial R) (B i : ℕ)
    (h : ev f 1 P < B) : ev f B P / B^i % B = f (P.coeff i) := by
  exact (digit_spec (P.map f) B h i).trans (coeff_map ..)

abbrev One := Polynomial ℕ
abbrev Two := Polynomial One
abbrev Three := Polynomial Two
abbrev Four := Polynomial Three

noncomputable def atFour (a b c d : ℕ) : Four →+* ℕ :=
  ev (ev (ev (ev (RingHom.id ℕ) a) b) c) d

def radix : ℕ := 1 <<< 64
def rb : ℕ := 1 <<< 416
def rc : ℕ := 1 <<< 1648
def rd : ℕ := 1 <<< 5344

def chunks (B : ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0,a,b => a == b
  | n+1,a,b => if a=b then true else f (a%B) (b%B) && chunks B f n (a/B) (b/B)

theorem chunks_spec {B n a b : ℕ} {f : ℕ → ℕ → Bool} (hr : ∀ a, f a a = true)
    (h : chunks B f n a b) (i : ℕ) : f (a/B^i%B) (b/B^i%B) := by
  induction n generalizing a b i with
  | zero => have he : a=b := beq_iff_eq.mp h; rw [he]; exact hr _
  | succ n ih =>
    by_cases he : a=b
    · rw [he]; exact hr _
    simp only [chunks,if_neg he,Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i => simpa only [pow_succ',← Nat.div_div_eq_div_mul] using ih h.2 i

theorem chunks_refl (B n a : ℕ) (f : ℕ → ℕ → Bool) : chunks B f n a a := by
  cases n <;> simp [chunks]

def compareFour (p : ℕ) :=
  chunks rd (chunks rc (chunks rb (chunks radix (fun a b => a%p == b%p) 16) 8) 8) 8

theorem compareFour_spec {p : ℕ} (P Q : Four)
    (bounds : ∀ S ∈ [P,Q], atFour 1 1 1 1 S < radix ∧ atFour radix 1 1 1 S < rb ∧
        atFour radix rb 1 1 S < rc ∧ atFour radix rb rc 1 S < rd)
    (h : compareFour p (atFour radix rb rc rd P) (atFour radix rb rc rd Q))
    (l k j i : ℕ) :
    ((((P.coeff l).coeff k).coeff j).coeff i)%p = ((((Q.coeff l).coeff k).coeff j).coeff i)%p := by
  let A := ev (RingHom.id ℕ) radix
  let B := ev A rb
  let C := ev B rc
  let one := ev (RingHom.id ℕ) 1
  have E (S : Four) (hs : S ∈ [P,Q]) := bounds S hs
  have hd (S : Four) (hs : S ∈ [P,Q]) := ev_digit C S rd l (E S hs).2.2.2
  have hc (S : Four) (hs : S ∈ [P,Q]) := ev_digit B (S.coeff l) rc k
    ((coeff_le_total (ev B 1) S l).trans_lt (E S hs).2.2.1)
  have hb (S : Four) (hs : S ∈ [P,Q]) := ev_digit A ((S.coeff l).coeff k) rb j
    ((coeff_le_total (ev A 1) _ k).trans_lt ((coeff_le_total (ev (ev A 1) 1) S l).trans_lt (E S hs).2.1))
  have ha (S : Four) (hs : S ∈ [P,Q]) := ev_digit (RingHom.id ℕ) (((S.coeff l).coeff k).coeff j) radix i
    ((coeff_le_total one _ j).trans_lt ((coeff_le_total (ev one 1) _ k).trans_lt
      ((coeff_le_total (ev (ev one 1) 1) S l).trans_lt (E S hs).1)))
  have hp : P ∈ [P,Q] := by simp
  have hq : Q ∈ [P,Q] := by simp
  have d := chunks_spec (fun a => chunks_refl _ _ a _) h l
  change chunks rc _ 8 (ev C rd P / _ % _) (ev C rd Q / _ % _) = true at d
  rw [hd P hp,hd Q hq] at d
  have c := chunks_spec (fun a => chunks_refl _ _ a _) d k
  rw [hc P hp,hc Q hq] at c
  have b := chunks_spec (fun a => chunks_refl _ _ a _) c j
  rw [hb P hp,hb Q hq] at b
  have a := chunks_spec (fun a => beq_self_eq_true (a%p)) b i
  rw [ha P hp,ha Q hq] at a
  exact beq_iff_eq.mp a

open XiongBridge XiongElim Polynomial

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

def mono4 (b c d : R) (k : Fin 16) : R :=
  let v := columnPowers k
  b^v.1 * c^v.2.1 * d^v.2.2

def mix4 (a b c d : R) (row : Fin 16 → List ℕ) : R :=
  (List.ofFn fun k => horner a (row k) * mono4 b c d k).sum

def systemBy (cv : (ℕ → ℕ) → (ℕ → R) → ℕ → R) (rowValue : (Fin 16 → List ℕ) → R) (a b c d : R) (C : CaseData) (T : CellTable) (g : Grid) : List (R × R) :=
  let y (i) := sigmaFast (2*C.k0-1) i % C.p
  let lam := ((fastLam C).val : R)
  let v := cached 71 (fun i => rowValue (T i))
  let s := cached 71 (cv y v)
  let r := cached 71 (rhs lam v s)
  [(v 0,0),(v 1,1),(v 2,a),(v 3,b),(v 4,c),(v 7,d)] ++
    nonprime.map (fun n => (v n,v (splitPair n).1*v (splitPair n).2)) ++
    solvedRows.map (fun n => (s n,r n)) ++
    List.ofFn fun i : Fin 19 =>
      let f : R := if i=1 then c else if i=2 then b else 1
      (f*s (rowNumber i),rowValue (Grid.poly g i)+f*r (rowNumber i))

def systemWith (cv : (ℕ → ℕ) → (ℕ → R) → ℕ → R) (a b c d : R) (C : CaseData) (T : CellTable) (g : Grid) :=
  systemBy cv (mix4 a b c d) a b c d C T g

def system4 (a b c d : R) (C : CaseData) (T : CellTable) (g : Grid) :=
  systemWith (fun f => conv (fun i => (f i : R))) a b c d C T g

theorem map_mix4 (φ : R →+* S) (a b c d : R) (row : Fin 16 → List ℕ) :
    φ (mix4 a b c d row) = mix4 (φ a) (φ b) (φ c) (φ d) row := by
  simp [mix4,mono4,map_horner]

theorem map_system4 (φ : R →+* S) (a b c d : R) (C : CaseData) (T : CellTable) (g : Grid) :
    (system4 a b c d C T g).map (fun t => (φ t.1,φ t.2)) = system4 (φ a) (φ b) (φ c) (φ d) C T g := by
  simp only [system4,systemWith,systemBy,cached_eq,List.map_append,List.map_map,List.map_cons,List.map_nil,List.map_ofFn,
    Function.comp_def,map_zero,map_one,map_mul,map_add,map_natCast,map_mix4,
    conv,map_list_sum,List.map_map,rhs,apply_ite φ]

abbrev Scores := ℕ × ℕ × ℕ × ℕ × ℕ

noncomputable def points : Four →+* Scores :=
  (atFour 1 1 1 1).prod ((atFour radix 1 1 1).prod ((atFour radix rb 1 1).prod
    ((atFour radix rb rc 1).prod (atFour radix rb rc rd))))

def bounded (s : Scores) := s.1 < radix && s.2.1 < rb && s.2.2.1 < rc && s.2.2.2.1 < rd

def good4 (p : ℕ) (s t : Scores) :=
  bounded s && bounded t && compareFour p s.2.2.2.2 t.2.2.2.2

def check4 (C : CaseData) (T : CellTable) (g : Grid) :=
  (system4 ((1,radix,radix,radix,radix) : Scores) (1,1,rb,rb,rb) (1,1,1,rc,rc) (1,1,1,1,rd) C T g).all
    (fun t => good4 C.p t.1 t.2)

noncomputable def evalAt {U V : Type*} [CommSemiring U] [CommSemiring V] (f : U →+* V) (x : V) :
    Polynomial U →+* V := (evalRingHom x).comp (mapRingHom f)

theorem evalAt_congr {U V : Type*} [CommSemiring U] [CommSemiring V] (f : U →+* V) (x : V)
    (P Q : Polynomial U) (h : ∀ i, f (P.coeff i) = f (Q.coeff i)) : evalAt f x P = evalAt f x Q := by
  apply congrArg (Polynomial.eval x)
  apply Polynomial.ext
  intro i
  simpa only [coe_mapRingHom,coeff_map] using h i

theorem good4_spec {p : ℕ} (a b c d : ZMod p) (P Q : Four) (h : good4 p (points P) (points Q)) :
    let φ := evalAt (evalAt (evalAt (evalAt (Nat.castRingHom (ZMod p)) a) b) c) d
    φ P = φ Q := by
  simp only [good4,Bool.and_eq_true,bounded,decide_eq_true_eq] at h
  have E := compareFour_spec (p := p) P Q (fun S hs => by
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨h.1.1.1.1.1,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2⟩
    · have he := List.mem_singleton.mp hs; subst S
      exact ⟨h.1.2.1.1.1,h.1.2.1.1.2,h.1.2.1.2,h.1.2.2⟩) h.2
  apply evalAt_congr; intro l
  apply evalAt_congr; intro k
  apply evalAt_congr; intro j
  apply evalAt_congr; intro i
  exact (ZMod.natCast_eq_natCast_iff ..).mpr (E l k j i)

noncomputable def xa : Four := C (C (C X))
noncomputable def xb : Four := C (C X)
noncomputable def xc : Four := C X
noncomputable def xd : Four := X

def coeffs (f : ℕ → ℕ) := 0 :: (List.range' 1 70).map f

noncomputable def polySeq : List ℕ → Polynomial ℕ
  | [] => 0
  | a::r => C a + X*polySeq r

theorem polySeq_coeff (r : List ℕ) (n : ℕ) : (polySeq r).coeff n = r[n]?.getD 0 := by
  induction r generalizing n with
  | nil => simp [polySeq]
  | cons a r ih =>
    cases n <;> simp [polySeq,coeff_X_mul,ih]

theorem polySeq_eval (r : List ℕ) (b : ℕ) : (polySeq r).eval b = horner b r := by
  induction r with
  | nil => simp [polySeq,horner]
  | cons a r ih =>
    change (C a + X*polySeq r).eval b = a+b*horner b r
    simp [ih]

theorem pos_coeff (f : ℕ → ℕ) (n : ℕ) (hn : n ≤ 70) :
    (polySeq (coeffs f)).coeff n = if n=0 then 0 else f n := by
  rw [polySeq_coeff]
  cases n with
  | zero => rfl
  | succ n =>
    simp [coeffs,show n<70 by omega,Nat.add_comm]

def convWord (y b : ℕ → ℕ) : ℕ → ℕ :=
  let u := coeffs y
  let v := coeffs b
  let base := 2^((horner 1 u * horner 1 v).log2+1)
  let word := horner base u * horner base v
  fun n => (word / base^n) % base

theorem convWord_eq (y b : ℕ → ℕ) (n : ℕ) (hn : n ≤ 70) :
    convWord y b n = conv y b n := by
  let U := polySeq (coeffs b)
  let V := polySeq (coeffs y)
  let base := 2^((horner 1 (coeffs y) * horner 1 (coeffs b)).log2+1)
  have he (z : ℕ) : (U*V).eval z = horner z (coeffs y)*horner z (coeffs b) := by
    simp only [U,V,eval_mul,polySeq_eval,mul_comm]
  have hB : (U*V).eval 1 < base := by rw [he]; exact Nat.lt_log2_self
  have H := digit_spec (U*V) base hB n
  rw [he] at H
  change _ = _ at H
  rw [show convWord y b n = (U*V).coeff n from H,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  change _ = ∑ i ∈ Finset.Ico 1 n, y (n-i)*b i
  rw [Finset.sum_range_succ]
  simp only [V,pos_coeff y 0 (by omega),Nat.sub_self,if_true,mul_zero,add_zero]
  have hz : U.coeff 0 = 0 := by simp [U,pos_coeff b 0 (by omega)]
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.range_eq_Ico,← Finset.sum_Ico_consecutive _ (by decide : 0 ≤ 1) (by omega : 1 ≤ n+1)]
    simp only [show Finset.Ico (0:ℕ) 1 = {0} by decide,Finset.sum_singleton,Nat.sub_zero,hz,zero_mul,zero_add]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hl,hh⟩ := Finset.mem_Ico.mp hi
    simp [U,pos_coeff _ i (by omega),pos_coeff _ (n+1-i) (by omega),
      show i ≠ 0 by omega,show n+1-i ≠ 0 by omega,mul_comm]

def equations {R : Type*} [CommSemiring R] (a b c d l : R) (v s : ℕ → R) (g : Fin 19 → R) : List (R × R) :=
  let r := rhs l v s
  [(v 0,0),(v 1,1),(v 2,a),(v 3,b),(v 4,c),(v 7,d)] ++
    nonprime.map (fun n => (v n,v (splitPair n).1*v (splitPair n).2)) ++
    solvedRows.map (fun n => (s n,r n)) ++
    List.ofFn fun i : Fin 19 =>
      let f : R := if i=1 then c else if i=2 then b else 1
      (f*s (rowNumber i),g i+f*r (rowNumber i))

theorem map_equations {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) (a b c d l : R)
    (v s : ℕ → R) (g : Fin 19 → R) :
    (equations a b c d l v s g).map (fun t => (φ t.1,φ t.2)) =
      equations (φ a) (φ b) (φ c) (φ d) (φ l) (φ ∘ v) (φ ∘ s) (φ ∘ g) := by
  simp only [equations,rhs,List.map_append,List.map_map,List.map_cons,List.map_nil,List.map_ofFn,
    Function.comp_def,map_zero,map_one,map_mul,map_add,apply_ite φ]

def ordered : Subsemiring (ℕ × ℕ) where
  carrier := {t | t.1 ≤ t.2}
  zero_mem' := (le_refl (0:ℕ))
  one_mem' := (le_refl (1:ℕ))
  add_mem' := fun {x y} h g => Nat.add_le_add (show x.1≤x.2 from h) (show y.1≤y.2 from g)
  mul_mem' := fun {x y} h g => Nat.mul_le_mul (show x.1≤x.2 from h) (show y.1≤y.2 from g)

theorem equations_mono (a b c d l L cap : ℕ) (v s V S : ℕ → ℕ) (g G : Fin 19 → ℕ)
    (hl : l ≤ L) (hv : ∀ i, v i ≤ V i) (hs : ∀ i, s i ≤ S i) (hg : ∀ i, g i ≤ G i)
    (H : ∀ e ∈ equations a b c d L V S G, e.1 < cap ∧ e.2 < cap) :
    ∀ e ∈ equations a b c d l v s g, e.1 < cap ∧ e.2 < cap := by
  let diag (n : ℕ) : ordered := ⟨(n,n),Nat.le_refl n⟩
  let f := (RingHom.fst ℕ ℕ).comp ordered.subtype
  let h := (RingHom.snd ℕ ℕ).comp ordered.subtype
  let ll : ordered := ⟨(l,L),hl⟩
  let vv i : ordered := ⟨(v i,V i),hv i⟩
  let ss i : ordered := ⟨(s i,S i),hs i⟩
  let gg i : ordered := ⟨(g i,G i),hg i⟩
  let es := equations (diag a) (diag b) (diag c) (diag d) ll vv ss gg
  have ea : es.map (fun t => (f t.1,f t.2)) = equations a b c d l v s g := map_equations .. 
  have eb : es.map (fun t => (h t.1,h t.2)) = equations a b c d L V S G := map_equations ..
  rw [← ea]
  intro e he
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
  rw [← eb] at H
  have hb := H _ (List.mem_map_of_mem (f := fun t => (h t.1,h t.2)) ht)
  exact ⟨(show f t.1 ≤ h t.1 from t.1.property).trans_lt hb.1,
    (show f t.2 ≤ h t.2 from t.2.property).trans_lt hb.2⟩

theorem unpack_eq_base (n z : ℕ) : unpack n z = unpackBase 256 n z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp only [XiongBridge.unpack,unpackBase]; split_ifs <;> simp only [ih]

def maximumCell (n : ℕ) := List.replicate n 255

theorem eval_max {p : ℕ} (hp : p ≤ 256) (hp0 : 0<p) (x n z : ℕ) :
    horner x (unpackBase p n z) ≤ horner x (maximumCell n) := by
  induction n generalizing z with
  | zero => exact le_refl 0
  | succ n ih =>
    rw [unpackBase]
    split_ifs
    · exact Nat.zero_le _
    · change z%p+x*horner x (unpackBase p n (z/p)) ≤ 255+x*horner x (maximumCell n)
      exact Nat.add_le_add (by have := Nat.mod_lt z (by omega : 0<p); omega) (Nat.mul_le_mul_left _ (ih _))

theorem mix_mono {a b c d : ℕ} (t T : Fin 16 → List ℕ) (h : ∀ j, horner a (t j) ≤ horner a (T j)) :
    mix4 a b c d t ≤ mix4 a b c d T := by
  simp only [mix4,List.sum_ofFn]
  exact Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (h j)

def tableMax (n : ℕ) (j : Fin 16) := maximumCell ((layoutAt n j)%16)

theorem table_le (p : ℕ) (ds : ℕ) (a b c d n : ℕ) :
    mix4 a b c d (decodeTable p ds n) ≤ mix4 a b c d (tableMax n) := by
  apply mix_mono
  intro j
  simp only [decodeTable,tableMax]
  split_ifs
  · exact Nat.zero_le _
  · apply eval_max
    · unfold tableBits; split <;> decide
    · positivity

def systemMax (a b c d : ℕ) :=
  let v := cached 71 (fun i => mix4 a b c d (tableMax i))
  let s := cached 71 (conv (fun _ => 255) v)
  equations a b c d 255 v s (fun _ => mix4 a b c d (fun _ => maximumCell 7))

theorem system_bound (C : CaseData) (ds : ℕ) (g : Grid) (hp : C.p ≤ 256) (hp0 : 0<C.p)
    (a b c d cap : ℕ)
    (h : (systemMax a b c d).all fun t => (t.1<cap) && (t.2<cap)) :
    ∀ t ∈ system4 a b c d C (decodeTable C.p ds) g, t.1<cap ∧ t.2<cap := by
  let : NeZero C.p := ⟨hp0.ne'⟩
  have hg (i j) : horner a (Grid.poly g i j) ≤ horner a (maximumCell 7) := by
    rw [Grid.poly,unpack_eq_base]; apply eval_max (by decide) (by decide)
  have hh := List.all_eq_true.mp h
  simp only [systemMax,cached_eq,Bool.and_eq_true,decide_eq_true_eq] at hh
  let y (i) := sigmaFast (2*C.k0-1) i % C.p
  let v (i) := mix4 a b c d (decodeTable C.p ds i)
  let V (i) := mix4 a b c d (tableMax i)
  let G := fun _ : Fin 19 => mix4 a b c d (fun _ => maximumCell 7)
  have hv := table_le C.p ds a b c d
  have hs (n) : conv y v n ≤ conv (fun _ => 255) V n := by
    change (∑ i ∈ Finset.Ico 1 n, y (n-i)*v i) ≤ ∑ i ∈ Finset.Ico 1 n, 255*V i
    apply Finset.sum_le_sum; intro i _
    exact Nat.mul_le_mul (by dsimp [y]; have := Nat.mod_lt (sigmaFast (2*C.k0-1) (n-i)) hp0; omega) (hv i)
  have hl : (fastLam C).val ≤ 255 := by have := ZMod.val_lt (fastLam C); omega
  have E := equations_mono a b c d _ 255 cap v (conv y v) V (conv (fun _ => 255) V)
    (fun i => mix4 a b c d (Grid.poly g i)) G hl hv hs (fun i => mix_mono _ _ (hg i)) hh
  simpa only [system4,systemWith,systemBy,cached_eq,equations,v,V,y,G,Nat.cast_id] using E

set_option maxRecDepth 8192 in
private def caps : {_u : Unit // ((systemMax 1 1 1 1).all fun t => (t.1<radix) && (t.2<radix)) ∧
    ((systemMax radix 1 1 1).all fun t => (t.1<rb) && (t.2<rb)) ∧
    ((systemMax radix rb 1 1).all fun t => (t.1<rc) && (t.2<rc)) ∧
    ((systemMax radix rb rc 1).all fun t => (t.1<rd) && (t.2<rd))} :=
  ⟨(),by decide +kernel⟩

def shiftPack (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | a::r => a+(shiftPack b r <<< b)
theorem shiftPack_eq (b : ℕ) (s : List ℕ) : shiftPack b s = horner (2^b) s := by
  induction s with
  | nil => rfl
  | cons a r h => change a+(shiftPack b r <<< b) = a+2^b*horner (2^b) r; rw [h,Nat.shiftLeft_eq,Nat.mul_comm]

def shiftConv (f g : ℕ → ℕ) : ℕ → ℕ :=
  let u := coeffs f
  let v := coeffs g
  let k := (horner 1 u * horner 1 v).log2+1
  let word := shiftPack k u * shiftPack k v
  fun n => (word >>> (k*n)) % (1 <<< k)

theorem shiftConv_eq (f g : ℕ → ℕ) : shiftConv f g = convWord f g := by
  funext n
  simp only [shiftConv,convWord,shiftPack_eq,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,one_mul,pow_mul]

def fastCv (f g : ℕ → ℕ) (n : ℕ) := if n ≤ 70 then shiftConv f g n else conv f g n
theorem fastCv_eq : fastCv = conv := by
  funext f g n
  unfold fastCv
  split_ifs with h
  · rw [shiftConv_eq,convWord_eq _ _ _ h]
  · rfl

def bitMix (A B C D : ℕ) (row : Fin 16 → List ℕ) :=
  (List.ofFn fun k => match row k with
    | [] => 0
    | h::t =>
      let e := columnPowers k
      (h + (shiftPack A t <<< A)) <<< (B*e.1 + C*e.2.1 + D*e.2.2)).sum

theorem bitMix_eq (A B C D : ℕ) : bitMix A B C D = mix4 (2^A) (2^B) (2^C) (2^D) := by
  funext r
  unfold mix4 bitMix
  apply congrArg List.sum
  apply congrArg List.ofFn
  funext k
  cases r k with
  | nil => simp [horner]
  | cons h t =>
    simp only [mono4,Nat.shiftLeft_eq,shiftPack_eq,pow_add,pow_mul]
    change (h+horner (2^A) t * 2^A)*_ = (h+2^A*horner (2^A) t)*_
    rw [Nat.mul_comm (horner _ _) (2^A)]

theorem mixShift (a b c d : ℕ) :
    bitMix a b c d = mix4 (1 <<< a) (1 <<< b) (1 <<< c) (1 <<< d) := by
  simpa only [Nat.shiftLeft_eq,one_mul] using bitMix_eq a b c d

theorem fixedMix : bitMix 64 416 1648 5344 = mix4 radix rb rc rd :=
  mixShift 64 416 1648 5344

def oneCheck (C : CaseData) (T : CellTable) (g : Grid) :=
  (systemBy fastCv (bitMix 64 416 1648 5344) radix rb rc rd C T g).all
    fun t => compareFour C.p t.1 t.2

theorem oneFull (C : CaseData) (T : CellTable) (g : Grid) (h : oneCheck C T g) :
    (system4 radix rb rc rd C T g).all (fun t => compareFour C.p t.1 t.2) := by
  let F (c : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ) (m : (Fin 16 → List ℕ) → ℕ) :=
    (systemBy c m radix rb rc rd C T g).all (fun t => compareFour C.p t.1 t.2)
  have h₁ : F conv (bitMix 64 416 1648 5344) = true :=
    Eq.mp (congrArg (fun c => F c (bitMix 64 416 1648 5344) = true) fastCv_eq) h
  have h₂ := Eq.mp (congrArg (fun m => F conv m = true) fixedMix) h₁
  simpa only [F,system4,systemWith,Nat.cast_id] using h₂

def belowAt (A B D E : ℕ) (s : Scores) := s.1 < A && s.2.1 < B && s.2.2.1 < D && s.2.2.2.1 < E

theorem projectSystem (φ : Scores →+* ℕ) (a b c d : Scores) (A B D E : ℕ)
    (ea : φ a = A) (eb : φ b = B) (ec : φ c = D) (ed : φ d = E)
    (C : CaseData) (T : CellTable) (g : Grid) (t : Scores × Scores) (ht : t ∈ system4 a b c d C T g) :
    (φ t.1,φ t.2) ∈ system4 A B D E C T g := by
  subst A; subst B; subst D; subst E
  rw [← map_system4]
  exact List.mem_map_of_mem (f := fun t => (φ t.1,φ t.2)) ht

theorem allPoints (A B D E : ℕ) (C : CaseData) (T : CellTable) (g : Grid) (test : ℕ → ℕ → Bool)
    (s₁ : ∀ t ∈ system4 (1:ℕ) 1 1 1 C T g, t.1<A ∧ t.2<A)
    (s₂ : ∀ t ∈ system4 A 1 1 1 C T g, t.1<B ∧ t.2<B)
    (s₃ : ∀ t ∈ system4 A B 1 1 C T g, t.1<D ∧ t.2<D)
    (s₄ : ∀ t ∈ system4 A B D 1 C T g, t.1<E ∧ t.2<E)
    (s₅ : ∀ t ∈ system4 A B D E C T g, test t.1 t.2 = true) :
    (system4 ((1,A,A,A,A):Scores) (1,1,B,B,B) (1,1,1,D,D) (1,1,1,1,E) C T g).all
      (fun t => belowAt A B D E t.1 && belowAt A B D E t.2 && test t.1.2.2.2.2 t.2.2.2.2.2) := by
  apply List.all_eq_true.mpr
  intro t ht
  let f₁ := RingHom.fst ℕ (ℕ × ℕ × ℕ × ℕ)
  let q₁ := RingHom.snd ℕ (ℕ × ℕ × ℕ × ℕ)
  let f₂ := (RingHom.fst ℕ (ℕ × ℕ × ℕ)).comp q₁
  let q₂ := (RingHom.snd ℕ (ℕ × ℕ × ℕ)).comp q₁
  let f₃ := (RingHom.fst ℕ (ℕ × ℕ)).comp q₂
  let q₃ := (RingHom.snd ℕ (ℕ × ℕ)).comp q₂
  let f₄ := (RingHom.fst ℕ ℕ).comp q₃
  let f₅ := (RingHom.snd ℕ ℕ).comp q₃
  let a : Scores := (1,A,A,A,A)
  let b : Scores := (1,1,B,B,B)
  let c : Scores := (1,1,1,D,D)
  let d : Scores := (1,1,1,1,E)
  have m₁ := projectSystem f₁ a b c d 1 1 1 1 rfl rfl rfl rfl C T g t ht
  have m₂ := projectSystem f₂ a b c d A 1 1 1 rfl rfl rfl rfl C T g t ht
  have m₃ := projectSystem f₃ a b c d A B 1 1 rfl rfl rfl rfl C T g t ht
  have m₄ := projectSystem f₄ a b c d A B D 1 rfl rfl rfl rfl C T g t ht
  have m₅ := projectSystem f₅ a b c d A B D E rfl rfl rfl rfl C T g t ht
  have H := s₁ _ m₁
  have I := s₂ _ m₂
  have J := s₃ _ m₃
  have K := s₄ _ m₄
  have L := s₅ _ m₅
  simp only [belowAt,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨H.1,I.1⟩,J.1⟩,K.1⟩,⟨⟨⟨H.2,I.2⟩,J.2⟩,K.2⟩⟩,L⟩

theorem pairMembers (l : List (ℕ × ℕ)) (f : ℕ → ℕ → Bool)
    (h : l.all (fun t : ℕ × ℕ => f t.1 t.2) = true) : ∀ t ∈ l, f t.1 t.2 = true := List.all_eq_true.mp h
theorem checkedPairs (C : CaseData) (T : CellTable) (g : Grid) (h : oneCheck C T g) :
    ∀ t ∈ system4 radix rb rc rd C T g, compareFour C.p t.1 t.2 = true :=
  pairMembers (system4 radix rb rc rd C T g) (compareFour C.p) (oneFull C T g h)
theorem packedPredicate_eq (p : ℕ) : (fun t : Scores × Scores => belowAt radix rb rc rd t.1 && belowAt radix rb rc rd t.2 &&
      compareFour p t.1.2.2.2.2 t.2.2.2.2.2) = (fun t => good4 p t.1 t.2) := rfl
def atScores (C : CaseData) (T : CellTable) (g : Grid) (f : Scores × Scores → Bool) :=
  (system4 ((1,radix,radix,radix,radix):Scores) (1,1,rb,rb,rb) (1,1,1,rc,rc) (1,1,1,1,rd) C T g).all f
theorem boundedSystem (C : CaseData) (ds : ℕ) (g : Grid) (hp : C.p ≤ 256) (hp0 : 0<C.p) (h : oneCheck C (decodeTable C.p ds) g) :
    atScores C (decodeTable C.p ds) g (fun t => belowAt radix rb rc rd t.1 && belowAt radix rb rc rd t.2 &&
      compareFour C.p t.1.2.2.2.2 t.2.2.2.2.2) :=
  allPoints radix rb rc rd C (decodeTable C.p ds) g (compareFour C.p) (system_bound C ds g hp hp0 1 1 1 1 radix caps.property.1) (system_bound C ds g hp hp0 radix 1 1 1 rb caps.property.2.1)
    (system_bound C ds g hp hp0 radix rb 1 1 rc caps.property.2.2.1) (system_bound C ds g hp hp0 radix rb rc 1 rd caps.property.2.2.2) (checkedPairs C (decodeTable C.p ds) g h)
theorem oneSound (C : CaseData) (ds : ℕ) (g : Grid) (hp : C.p ≤ 256) (hp0 : 0<C.p)
    (h : oneCheck C (decodeTable C.p ds) g) : check4 C (decodeTable C.p ds) g := by
  let F (z : Scores × Scores → Bool) := atScores C (decodeTable C.p ds) g z = true
  exact Eq.mp (congrArg F (packedPredicate_eq C.p)) (boundedSystem C ds g hp hp0 h)

set_option maxHeartbeats 1500000 in
private noncomputable def verified_reduced4 (C₀ : CaseData) (T : CellTable) (g : Grid) (h : check4 C₀ T g)
    (j : Fin 16) (x : ZMod C₀.p) : PLift (∀ t ∈ constraints x C₀ T g j, t.1 = t.2) := ⟨by
  classical
  let : CommSemiring Four := @Polynomial.commSemiring Three (@Polynomial.commSemiring Two (@Polynomial.commSemiring One (@Polynomial.commSemiring ℕ inferInstance)))
  let v := columnPowers j
  let b : ZMod C₀.p := v.1
  let c : ZMod C₀.p := v.2.1
  let d : ZMod C₀.p := v.2.2
  let φ := evalAt (evalAt (evalAt (evalAt (Nat.castRingHom _) x) b) c) d
  have E (a b' c' d' : ℕ) : atFour a b' c' d' xa = a ∧ atFour a b' c' d' xb = b' ∧
      atFour a b' c' d' xc = c' ∧ atFour a b' c' d' xd = d' := by
    simp [xa,xb,xc,xd,atFour,ev]
  have pa : points xa = (1,radix,radix,radix,radix) := (Prod.ext (E 1 1 1 1).1 (Prod.ext (E radix 1 1 1).1 (Prod.ext (E radix rb 1 1).1 (Prod.ext (E radix rb rc 1).1 (E radix rb rc rd).1))))
  have pb : points xb = (1,1,rb,rb,rb) := (Prod.ext (E 1 1 1 1).2.1 (Prod.ext (E radix 1 1 1).2.1 (Prod.ext (E radix rb 1 1).2.1 (Prod.ext (E radix rb rc 1).2.1 (E radix rb rc rd).2.1))))
  have pc : points xc = (1,1,1,rc,rc) := (Prod.ext (E 1 1 1 1).2.2.1 (Prod.ext (E radix 1 1 1).2.2.1 (Prod.ext (E radix rb 1 1).2.2.1 (Prod.ext (E radix rb rc 1).2.2.1 (E radix rb rc rd).2.2.1))))
  have pd : points xd = (1,1,1,1,rd) := (Prod.ext (E 1 1 1 1).2.2.2 (Prod.ext (E radix 1 1 1).2.2.2 (Prod.ext (E radix rb 1 1).2.2.2 (Prod.ext (E radix rb rc 1).2.2.2 (E radix rb rc rd).2.2.2))))
  have hs : (system4 xa xb xc xd C₀ T g).map (fun t => (points t.1,points t.2)) =
      system4 ((1,radix,radix,radix,radix) : Scores) (1,1,rb,rb,rb) (1,1,1,rc,rc) (1,1,1,1,rd) C₀ T g := by
    rw [map_system4,pa,pb,pc,pd]
  have z : (system4 xa xb xc xd C₀ T g).map (fun t => (φ t.1,φ t.2)) = constraints x C₀ T g j := by
    rw [map_system4]
    have hm (r : Fin 16 → List ℕ) : mix4 x b c d r = mixed x r j := by
      simp [mix4,mixed,mono4,monNat,b,c,d,v]
    simp only [φ,evalAt,xa,xb,xc,xd,RingHom.coe_comp,Function.comp_apply,coe_evalRingHom,
      coe_mapRingHom,map_X,map_C,eval_X,eval_C]
    simp only [system4,systemWith,systemBy,constraints,hm,b,c,d,v,sigmaField,sigmaFast_eq,ZMod.val_natCast]
  rw [← z]
  intro t ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  apply good4_spec
  apply List.all_eq_true.mp h (points u.1,points u.2)
  rw [← hs]
  exact List.mem_map_of_mem (f := fun t => (points t.1,points t.2)) hu⟩

theorem reduced4 (C₀ : CaseData) (T : CellTable) (g : Grid) (h : check4 C₀ T g)
    (j : Fin 16) (x : ZMod C₀.p) : ∀ t ∈ constraints x C₀ T g j, t.1 = t.2 :=
  (verified_reduced4 C₀ T g h j x).down

end XiongPacked

namespace XiongPacked
open XiongBridge XiongElim XiongDegree XiongDet Matrix Polynomial
variable {R : Type*} [CommRing R]

private theorem unit_inverse (y : ℕ → R) (hy : y 1 = 1) (a b c : R) (i : ℕ) (hi : 0 < i) :
    (unitBlock i).inverse a b c * ((unitBlock i).mat y).det = 1 := by
  change 1 * _ = _
  rw [one_mul]
  exact (Matrix.det_fin_one ((unitBlock i).mat y)).trans (by simpa [unitBlock, Block.mat, kernelCoeff, hi] using hy)

private theorem skip_inverse (y : ℕ → R) (a b c : R) (i : ℕ) :
    (skipBlock i).inverse a b c * ((skipBlock i).mat y).det = 1 := by
  change 1 * Matrix.det (n := Fin 0) _ = 1
  rw [one_mul]
  exact Matrix.det_fin_zero

private noncomputable def verified_step_selected (q : Block) (shape : q.Shape) (lam : R) (y b old : ℕ → R)
    (i₁ i₂ i₃ : R) (hold : Agrees b old q.lo)
    (hm : ∀ n ≤ 70, 1 < (splitPair n).2 → b n = b (splitPair n).1 * b (splitPair n).2)
    (he : ∀ j, equation lam y b (q.rows j) = 0)
    (hinv : q.inverse i₁ i₂ i₃ * (q.mat y).det = 1) : PLift (Agrees b (q.step lam y i₁ i₂ i₃ old) q.hi) := ⟨by
  obtain ⟨hl,hh,hinj,hc,hr⟩ := shape
  let x := fun j => b (q.holes j)
  let base := q.base old
  have hearly (i) (hi : i ≤ q.lo ∨ i = 7) : base i = b i := by
    simpa [base, Block.base, hi] using hold i hi
  have outside (i) (hi : ∀ j, q.holes j ≠ i) : q.correction x i = 0 := by
    simp [Block.correction, hi]
  have hfull (i) (hi : i ≤ q.hi ∨ i = 7) : base i + q.correction x i = b i := by
    by_cases h : i ≤ q.lo ∨ i = 7
    · rw [hearly i h, outside i]
      · simp
      · intro j hj
        rcases h with h | h <;> obtain ⟨h₁,h₂,_⟩ := hh j <;> omega
    · have hhi : i ≤ q.hi := hi.resolve_right (fun h₇ => h (Or.inr h₇))
      rcases hc ⟨i, by omega⟩ (by simp at h; exact h.1) (fun h₇ => h (Or.inr h₇)) with hj | hm'
      · obtain ⟨j,rfl⟩ := hj
        have huniq (l) : q.holes l = q.holes j ↔ l = j := ⟨hinj l j, congrArg _⟩
        simp [base, Block.base, h, (hh j).2.2, Block.correction, huniq, x]
      · obtain ⟨hs,h₁,h₂⟩ := hm'
        change 1 < (splitPair i).2 at hs
        rw [outside i (fun j hj => by rw [← hj, (hh j).2.2] at hs; omega), add_zero]
        simpa [base, Block.base, h, hs, hold _ (Or.inl h₁), hold _ (Or.inl h₂)] using
          (hm i (by omega) hs).symm
  have before (n) (hn : n ≤ q.lo) : convolution y base n = convolution y b n :=
    conv_congr y (fun i hi => hearly i (Or.inl (by omega)))
  have rows : (q.mat y) *ᵥ x = fun j => -equation lam y base (q.rows j) := by
    funext j
    obtain ⟨hn,hs,h₁,h₂⟩ := hr j
    have hc' := conv_correction q x y base (q.rows j)
    rw [conv_congr y (fun i (hi : i < q.rows j) => hfull i (Or.inl (by omega)))] at hc'
    have hz := he j
    simp only [equation] at hz ⊢
    rw [hearly _ (Or.inl h₁), hearly _ (Or.inl h₂), before _ h₁, before _ h₂]
    change (∑ l, kernelCoeff y (q.rows j) (q.holes l) * x l) = _
    linear_combination hz - hc'
  have hx : q.solve lam y i₁ i₂ i₃ old = x := by
    funext j
    unfold Block.solve
    change q.inverse i₁ i₂ i₃ * ((q.mat y).adjugate *ᵥ (fun i => -equation lam y base (q.rows i))) j = x j
    rw [← rows, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    change q.inverse i₁ i₂ i₃ * ((q.mat y).det * x j) = x j
    rw [← mul_assoc, hinv, one_mul]
  intro i hi
  simpa only [Block.step, hx] using hfull i hi⟩

theorem step_selected (q : Block) (shape : q.Shape) (lam : R) (y b old : ℕ → R)
    (i₁ i₂ i₃ : R) (hold : Agrees b old q.lo)
    (hm : ∀ n ≤ 70, 1 < (splitPair n).2 → b n = b (splitPair n).1 * b (splitPair n).2)
    (he : ∀ j, equation lam y b (q.rows j) = 0)
    (hinv : q.inverse i₁ i₂ i₃ * (q.mat y).det = 1) :
    Agrees b (q.step lam y i₁ i₂ i₃ old) q.hi :=
  (verified_step_selected q shape lam y b old i₁ i₂ i₃ hold hm he hinv).down

theorem runElim_candidates (lam : R) (y b : ℕ → R) (i₁ i₂ i₃ : R)
    (h₀ : b 0 = 0) (h₁ : b 1 = 1)
    (hm : ∀ n ≤ 70, 1 < (splitPair n).2 → b n = b (splitPair n).1 * b (splitPair n).2)
    (he : ∀ n ∈ solvedRows, equation lam y b n = 0)
    (hy : y 1 = 1) (hI₁ : i₁ * detBlock1 y = 1)
    (hI₂ : i₂ * detBlock2 y = 1) (hI₃ : i₃ * detBlock3 y = 1) :
    let e := runElim lam y i₁ i₂ i₃ (b 2) (b 3) (b 4) (b 7)
    Agrees b e.bVal 70 := by
  have t₀ : Agrees b (initial (b 2) (b 3) (b 4) (b 7)) 4 := by
    intro i hi
    rcases hi with hi | rfl
    · interval_cases i <;> simp [initial, h₀, h₁]
    · rfl
  have next (q : Block) (s : q.Shape) (hr : ∀ j, q.rows j ∈ solvedRows) {old : ℕ → R} (h : Agrees b old q.lo)
      (u : q.inverse i₁ i₂ i₃ * (q.mat y).det = 1) :=
    step_selected q s lam y b old i₁ i₂ i₃ h hm (fun j => he _ (hr j)) u
  have t1 := next (unitBlock 5) shape_unitBlock_5 (by decide) t₀ (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t2 := next (skipBlock 7) shape_skipBlock_7 (by decide) t1 (skip_inverse y i₁ i₂ i₃ _)
  have t3 := next (block1) shape_block1 (by decide) t2 (by change i₁ * (block1.mat y).det = 1; simpa only [detBlock1, detEval_eq] using hI₁)
  have t4 := next (block2) shape_block2 (by decide) t3 (by change i₂ * (block2.mat y).det = 1; simpa only [detBlock2, detEval_eq] using hI₂)
  have t5 := next (unitBlock 23) shape_unitBlock_23 (by decide) t4 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t6 := next (unitBlock 25) shape_unitBlock_25 (by decide) t5 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t7 := next (unitBlock 27) shape_unitBlock_27 (by decide) t6 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t8 := next (unitBlock 29) shape_unitBlock_29 (by decide) t7 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t9 := next (block3) shape_block3 (by decide) t8 (by change i₃ * (block3.mat y).det = 1; simpa only [detBlock3, detEval_eq] using hI₃)
  have t10 := next (skipBlock 35) shape_skipBlock_35 (by decide) t9 (skip_inverse y i₁ i₂ i₃ _)
  have t11 := next (skipBlock 36) shape_skipBlock_36 (by decide) t10 (skip_inverse y i₁ i₂ i₃ _)
  have t12 := next (unitBlock 37) shape_unitBlock_37 (by decide) t11 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t13 := next (skipBlock 39) shape_skipBlock_39 (by decide) t12 (skip_inverse y i₁ i₂ i₃ _)
  have t14 := next (skipBlock 40) shape_skipBlock_40 (by decide) t13 (skip_inverse y i₁ i₂ i₃ _)
  have t15 := next (unitBlock 41) shape_unitBlock_41 (by decide) t14 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t16 := next (unitBlock 43) shape_unitBlock_43 (by decide) t15 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t17 := next (skipBlock 45) shape_skipBlock_45 (by decide) t16 (skip_inverse y i₁ i₂ i₃ _)
  have t18 := next (skipBlock 46) shape_skipBlock_46 (by decide) t17 (skip_inverse y i₁ i₂ i₃ _)
  have t19 := next (unitBlock 47) shape_unitBlock_47 (by decide) t18 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t20 := next (unitBlock 49) shape_unitBlock_49 (by decide) t19 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t21 := next (skipBlock 51) shape_skipBlock_51 (by decide) t20 (skip_inverse y i₁ i₂ i₃ _)
  have t22 := next (skipBlock 52) shape_skipBlock_52 (by decide) t21 (skip_inverse y i₁ i₂ i₃ _)
  have t23 := next (unitBlock 53) shape_unitBlock_53 (by decide) t22 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t24 := next (skipBlock 55) shape_skipBlock_55 (by decide) t23 (skip_inverse y i₁ i₂ i₃ _)
  have t25 := next (skipBlock 56) shape_skipBlock_56 (by decide) t24 (skip_inverse y i₁ i₂ i₃ _)
  have t26 := next (skipBlock 57) shape_skipBlock_57 (by decide) t25 (skip_inverse y i₁ i₂ i₃ _)
  have t27 := next (skipBlock 58) shape_skipBlock_58 (by decide) t26 (skip_inverse y i₁ i₂ i₃ _)
  have t28 := next (unitBlock 59) shape_unitBlock_59 (by decide) t27 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t29 := next (unitBlock 61) shape_unitBlock_61 (by decide) t28 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t30 := next (skipBlock 63) shape_skipBlock_63 (by decide) t29 (skip_inverse y i₁ i₂ i₃ _)
  have t31 := next (unitBlock 64) shape_unitBlock_64 (by decide) t30 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t32 := next (skipBlock 66) shape_skipBlock_66 (by decide) t31 (skip_inverse y i₁ i₂ i₃ _)
  have t33 := next (unitBlock 67) shape_unitBlock_67 (by decide) t32 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t34 := next (skipBlock 69) shape_skipBlock_69 (by decide) t33 (skip_inverse y i₁ i₂ i₃ _)
  have t35 := next (skipBlock 70) shape_skipBlock_70 (by decide) t34 (skip_inverse y i₁ i₂ i₃ _)
  let e := runElim lam y i₁ i₂ i₃ (b 2) (b 3) (b 4) (b 7)
  have hv : Agrees b e.bVal 70 := by
    simp only [e, runElim_eq]
    exact t35
  exact hv

end XiongPacked

namespace XiongPacked
open XiongBridge XiongElim XiongDegree XiongDet Matrix Polynomial

theorem conv_eq {R : Type*} [CommRing R] (y b : ℕ → R) (n) : conv y b n = convolution y b n := rfl

theorem rsub {K : Type*} [CommRing K] (l : K) (y b : ℕ → K) (n) :
    equation l y b n = convolution y b n - rhs l b (convolution y b) n := by
  simp only [equation,rhs]; ring

theorem numHorner (p x : ℕ) (cs : List ℕ) :
    horner (x : ZMod p) cs = (evalListMod p cs x : ZMod p) := by
  induction cs with
  | nil => simp [horner,evalListMod]
  | cons a cs ih =>
    change (a : ZMod p)+x*horner (x : ZMod p) cs = _
    simp [evalListMod,ZMod.natCast_mod,ih]

theorem numCol {p : ℕ} [Fact p.Prime] (k j : Fin 16) :
    (monNat k j : ZMod p) = sampleColumns (ZMod p) k j := by
  simp [monNat,sampleColumns,node]

theorem mix_grid {p : ℕ} [Fact p.Prime] (x : ℕ) (g : Grid) (i : Fin 19) (j : Fin 16) :
    mixed (x : ZMod p) (Grid.poly g i) j = (Grid.eval p g x * sampleColumns (ZMod p)) i j := by
  simp only [mixed,List.sum_ofFn,Matrix.mul_apply,Grid.eval,Matrix.of_apply,numHorner,numCol]

set_option maxRecDepth 8192 in
theorem sample_eq (c : CaseData) [Fact c.p.Prime] (hp : c.p<512) (T : CellTable) (g : Grid)
    (h : check4 c T g) (j : Fin 16) (x : ZMod c.p) (i : Fin 19)
    (hUnits : let y := sigmaField (p := c.p) c.k0
      detBlock1 y ≠ 0 ∧ detBlock2 y ≠ 0 ∧ detBlock3 y ≠ 0) :
    let y := sigmaField (p := c.p) c.k0
    sampleColumn (lambdaField c.p c.g c.k0) y (detBlock1 y)⁻¹ (detBlock2 y)⁻¹ (detBlock3 y)⁻¹ x j i =
      mixed x (Grid.poly g i) j := by
  let lam := lambdaField c.p c.g c.k0
  let y := sigmaField (p := c.p) c.k0
  let b := fun n => mixed x (T n) j
  let s := convolution y b
  let v := node (K := ZMod c.p) j
  have H := reduced4 c T g h j x
  simp only [constraints,cached_eq,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,
    false_implies,implies_true,and_true,List.forall_mem_map,List.forall_mem_ofFn_iff,
    ZMod.natCast_zmod_val,fastLam_eq c hp,conv_eq] at H
  obtain ⟨⟨⟨⟨h0,h1,h2,h3,h4,h7⟩,hm⟩,hs⟩,hf⟩ := H
  have hm' (n : ℕ) (hn : n ≤ 70) (hp : 1<(splitPair n).2) : b n = b (splitPair n).1*b (splitPair n).2 :=
    hm n (by simp [nonprime,hp]; omega)
  have he (n) (hn : n ∈ solvedRows) : equation lam y b n = 0 := by
    rw [rsub,sub_eq_zero]; exact hs n hn
  let A := (detBlock1 y)⁻¹
  let B := (detBlock2 y)⁻¹
  let D := (detBlock3 y)⁻¹
  have hv := runElim_candidates lam y b A B D h0 h1 hm' he
    (by simp [y,sigmaField]) (inv_mul_cancel₀ hUnits.1) (inv_mul_cancel₀ hUnits.2.1) (inv_mul_cancel₀ hUnits.2.2)
  change b 2 = x at h2
  change b 3 = v.1 at h3
  change b 4 = v.2.1 at h4
  change b 7 = v.2.2 at h7
  change Agrees b (runElim lam y A B D (b 2) (b 3) (b 4) (b 7)).bVal 70 at hv
  rw [h2,h3,h4,h7] at hv
  let n := rowNumber i
  have bounds : n ≤ 70 ∧ (splitPair n).1 ≤ 70 ∧ (splitPair n).2 ≤ 70 :=
    (by decide : ∀ i : Fin 19, rowNumber i ≤ 70 ∧ (splitPair (rowNumber i)).1 ≤ 70 ∧
      (splitPair (rowNumber i)).2 ≤ 70) i
  change rowFactor v.1 v.2.1 i * (runElim lam y A B D x v.1 v.2.1 v.2.2).freeEq n = _
  rw [runElim_freeEq,eqn_agrees _ _ _ b n 70 bounds.1 bounds.2.1 bounds.2.2 (fun t ht => hv t (Or.inl ht)),rsub,mul_sub]
  have eq := hf i
  change rowFactor v.1 v.2.1 i * s n = mixed x (Grid.poly g i) j + rowFactor v.1 v.2.1 i * rhs lam b s n at eq
  exact sub_eq_of_eq_add eq

private noncomputable def verified_packedMatrix (c : CaseData) [Fact c.p.Prime] (hc : c ∈ allCases) (T : CellTable) (g : Grid)
    (h : check4 c T g) (hN : (sampleNorm c.p : ZMod c.p) ≠ 0) (x : ℕ) : PLift (caseMatrix c (x : ZMod c.p) = Grid.eval c.p g x) := ⟨by
  have hp := (caseFacts hc).2.2.2.2.2.2.2.2
  let C := sampleColumns (ZMod c.p)
  have hu : IsUnit C := C.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr ((squareRows_spec hp C).symm.trans_ne hN))
  have hs : caseMatrix c (x : ZMod c.p) * C = Grid.eval c.p g x * C := by
    funext i j
    rw [← mix_grid]
    let y := sigmaField (p := c.p) c.k0
    let u := node (K := ZMod c.p) j
    have H := eval_polyMatrix_row (lambdaField c.p c.g c.k0) y (detBlock1 y)⁻¹ (detBlock2 y)⁻¹
      (detBlock3 y)⁻¹ (x : ZMod c.p) u.1 u.2.1 u.2.2 i
    have U := (allCases_arith hc).2
    have E := sample_eq c hp T g h j (x : ZMod c.p) i ⟨U.1,U.2.1,U.2.2.1⟩
    exact (by simpa only [caseMatrix,C,Matrix.mul_apply,Matrix.mulVec,dotProduct,sampleColumns,
      monomVec_apply,sampleColumn,y,u] using H : (caseMatrix c ↑x * C) i j = _).trans E
  obtain ⟨v,hv⟩ := hu
  have H := congrArg (fun m => m * (↑v⁻¹ : Matrix (Fin 16) (Fin 16) (ZMod c.p))) hs
  simpa only [← hv,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one] using H⟩

theorem packedMatrix (c : CaseData) [Fact c.p.Prime] (hc : c ∈ allCases) (T : CellTable) (g : Grid)
    (h : check4 c T g) (hN : (sampleNorm c.p : ZMod c.p) ≠ 0) (x : ℕ) :
    caseMatrix c (x : ZMod c.p) = Grid.eval c.p g x :=
  (verified_packedMatrix c hc T g h hN x).down

end XiongPacked

namespace XiongPacked

open XiongBridge XiongElim XiongDet

open Polynomial
def gradList (f : Fin 6 → ZMod 71) := List.ofFn fun j => (f j).val
noncomputable def gradPoly (f : Fin 6 → ZMod 71) := polySeq (gradList f)
def gradWord (f : Fin 6 → ZMod 71) := shiftPack 32 (gradList f)

theorem gradCoeff (f : Fin 6 → ZMod 71) (j : Fin 6) : (gradPoly f).coeff j.val = (f j).val := by
  simp only [gradPoly,polySeq_coeff,gradList,List.getElem?_ofFn,dif_pos j.isLt,Option.getD_some]

theorem gradBound (f : Fin 6 → ZMod 71) : (gradPoly f).eval 1 ≤ 420 := by
  have E : ∀ l : List ℕ, (∀ a ∈ l, a ≤ 70) → horner 1 l ≤ l.length*70 := by
    intro l; induction l with
    | nil => simp [horner]
    | cons h t ih =>
      intro H; have hh := H h (by simp)
      have ht := ih (fun a ha => H a (by simp [ha]))
      change h+1*horner 1 t ≤ (t.length+1)*70; omega
  rw [gradPoly,polySeq_eval]
  apply le_trans (E _ ?_)
  · simp [gradList]
  · intro a ha; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    have := ZMod.val_lt (f j); omega

noncomputable def convolutionGrad (y b : ℕ → Tangent 71) (n : ℕ) :=
  ∑ i ∈ Finset.Ico 1 n, (C (y (n-i)).fst.val * gradPoly (b i).snd + C (b i).fst.val * gradPoly (y (n-i)).snd)

theorem convGradBound (y b : ℕ → Tangent 71) (n : ℕ) (hn : n≤70) :
    (convolutionGrad y b n).eval 1 < 2^32 := by
  simp only [convolutionGrad,eval_finsetSum,eval_add,eval_mul,eval_C]
  calc
    _ ≤ ∑ _i ∈ Finset.Ico 1 n, (70*420+70*420 : ℕ) := by
      apply Finset.sum_le_sum; intro i _
      have h := ZMod.val_lt (y (n-i)).fst; have h' := ZMod.val_lt (b i).fst
      exact Nat.add_le_add (Nat.mul_le_mul (by omega) (gradBound _)) (Nat.mul_le_mul (by omega) (gradBound _))
    _ < 2^32 := by simp; omega

theorem convGradEval (y b : ℕ → Tangent 71) (n : ℕ) :
    (convolutionGrad y b n).eval (2^32) =
      conv (fun i => (y i).fst.val) (fun i => gradWord (b i).snd) n +
      conv (fun i => gradWord (y i).snd) (fun i => (b i).fst.val) n := by
  change _ = (∑ i ∈ Finset.Ico 1 n, _ ) + ∑ i ∈ Finset.Ico 1 n, _
  simp only [convolutionGrad,eval_finsetSum,eval_add,eval_mul,eval_C,gradPoly,polySeq_eval,
    gradWord,shiftPack_eq,Finset.sum_add_distrib,mul_comm]

theorem convGradCoeff (y b : ℕ → Tangent 71) (n : ℕ) (j : Fin 6) :
    ((convolutionGrad y b n).coeff j.val : ZMod 71) = (conv y b n).snd j := by
  change _ = (∑ i ∈ Finset.Ico 1 n, y (n-i)*b i).snd j
  simp [convolutionGrad,finsetSum_coeff,gradCoeff,TrivSqZeroExt.snd_sum,TrivSqZeroExt.snd_mul,
    Finset.sum_apply,Finset.sum_add_distrib,mul_comm,add_comm]

def vecJet (u : ZMod 71) (d : Fin 6 → ZMod 71) : Tangent 71 := ⟨u,d⟩

def compactJet (y b : ℕ → Tangent 71) (n : ℕ) : Tangent 71 :=
  if n≤70 then
    let u i := (y i).fst.val
    let v i := (b i).fst.val
    let w := shiftConv u (fun i => gradWord (b i).snd) n + shiftConv (fun i => gradWord (y i).snd) v n
    vecJet (shiftConv u v n : ℕ) (fun j => (((w >>> (32*j.val)) % 2^32 : ℕ) : ZMod 71))
  else conv y b n

theorem compactJet_eq (y b : ℕ → Tangent 71) : compactJet y b = conv y b := by
  funext n
  unfold compactJet
  by_cases h : n≤70
  · rw [if_pos h]
    simp only [shiftConv_eq,convWord_eq _ _ _ h]
    apply TrivSqZeroExt.ext
    · change ((∑ i ∈ Finset.Ico 1 n, (y (n-i)).fst.val*(b i).fst.val : ℕ) : ZMod 71) =
        (∑ i ∈ Finset.Ico 1 n, y (n-i)*b i).fst
      simp [TrivSqZeroExt.fst_sum]
    · funext j
      have D := digit_spec (convolutionGrad y b n) (2^32) (convGradBound _ _ _ h) j.val
      rw [convGradEval] at D
      change (((_ >>> (32*j.val)) % 2^32 : ℕ) : ZMod 71) = _
      rw [Nat.shiftRight_eq_div_pow,pow_mul,D,convGradCoeff]
  · rw [if_neg h]

def jetSeq (r : Reference) (w : ℕ) (n : ℕ) : Tangent 71 :=
  ⟨(r.seq[n]?.getD 0 : ℤ), fun j => ((((w >>> (42*n)) >>> (7*j.val)) % 128 : ℕ) : ZMod 71)⟩

def sameJet (a b : Tangent 71) :=
  a.fst == b.fst && (List.finRange 6).all fun j => a.snd j == b.snd j

theorem sameJet_eq {a b : Tangent 71} (h : sameJet a b) : a = b := by
  simp only [sameJet,Bool.and_eq_true] at h
  obtain ⟨h₁,h₂⟩ := h
  exact TrivSqZeroExt.ext (beq_iff_eq.mp h₁) (funext fun j => beq_iff_eq.mp (List.all_eq_true.mp h₂ j (List.mem_finRange _)))

def fastJet (k i : ℕ) : Tangent 71 :=
  if i ≤ 70 then jet ((sigmaFast (2*k-1) i : ℕ) : ZMod 71) 5
    ((((sigmaFast (2*k-1+70) i : ℤ)-sigmaFast (2*k-1) i)/71 : ℤ) : ZMod 71) else 0

theorem fastJet_eq (k : ℕ) : fastJet k = refSigma k := by
  funext i; simp only [fastJet,refSigma,sigmaField,derivativeSigma,sigmaFast_eq]

def jetsValid (k : ℕ) (lam : ℤ) (r : Reference) (w : ℕ) :=
  let v := refInputs k lam r.pt
  let y := cached 71 (fastJet k)
  let b := cached 71 (jetSeq r w)
  let s := cached 71 (compactJet y b)
  let checks :=
    [(b 0,0),(b 1,1),(b 2,v 4),(b 3,v 5),(b 4,v 6),(b 7,v 7),
     (y 1,1),(v 1*detBlock1 y,1),(v 2*detBlock2 y,1),(v 3*detBlock3 y,1)] ++
    nonprime.map (fun n => (b n,b (splitPair n).1*b (splitPair n).2)) ++
    solvedRows.map (fun n => (s n,rhs (v 0) b s n))
  checks.all fun t => sameJet t.1 t.2

def jetsDet (k : ℕ) (lam : ℤ) (r : Reference) (w : ℕ) :=
  let y := cached 71 (fastJet k)
  let b := cached 71 (jetSeq r w)
  let s := cached 71 (compactJet y b)
  let f (n) := s n - rhs (lambdaJet lam) b s n
  detList 71 6 (List.ofFn (fun i => List.ofFn (fun j : Fin 6 => ((f (jacRows i)).snd j).val))) 1

theorem jets_sound (k : ℕ) (lam : ℤ) (r : Reference) (w : ℕ) (h : jetsValid k lam r w)
    (hd : (jetsDet k lam r w : ZMod 71) ≠ 0) : (jacDet k lam r.pt : ZMod 71) ≠ 0 := by
  let b := jetSeq r w
  let y := refSigma k
  let v := refInputs k lam r.pt
  have H := List.all_eq_true.mp h
  simp only [cached_eq,compactJet_eq,fastJet_eq,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,
    false_implies,implies_true,and_true,List.forall_mem_map] at H
  obtain ⟨⟨⟨h0,h1,h2,h3,h4,h7,hy,hA,hB,hD⟩,hm⟩,hs⟩ := H
  have hm' (n : ℕ) (hn : n≤70) (hp : 1<(splitPair n).2) : b n = b (splitPair n).1*b (splitPair n).2 :=
    sameJet_eq (hm n (by simp [nonprime,hp]; omega))
  have he (n) (hn : n ∈ solvedRows) : equation (v 0) y b n = 0 := by
    rw [rsub,sub_eq_zero]; exact sameJet_eq (hs n hn)
  have hv := runElim_candidates (v 0) y b (v 1) (v 2) (v 3) (sameJet_eq h0) (sameJet_eq h1)
    hm' he (sameJet_eq hy) (sameJet_eq hA) (sameJet_eq hB) (sameJet_eq hD)
  change Agrees b (runElim (v 0) y (v 1) (v 2) (v 3) (b 2) (b 3) (b 4) (b 7)).bVal 70 at hv
  change sameJet (b 2) (v 4) = true at h2
  change sameJet (b 3) (v 5) = true at h3
  change sameJet (b 4) (v 6) = true at h4
  change sameJet (b 7) (v 7) = true at h7
  rw [sameJet_eq h2,sameJet_eq h3,sameJet_eq h4,sameJet_eq h7] at hv
  have E (i : Fin 6) : listElim (v 0) y (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (jacRows i) =
      conv y b (jacRows i) - rhs (lambdaJet lam) b (conv y b) (jacRows i) := by
    have hh := (by decide : ∀ i : Fin 6, jacRows i ≤ 70 ∧ (splitPair (jacRows i)).1 ≤ 70 ∧
      (splitPair (jacRows i)).2 ≤ 70) i
    rw [listElim_eq,runElim_freeEq,eqn_agrees _ _ _ b _ 70 hh.1 hh.2.1 hh.2.2 (fun n hn => hv n (Or.inl hn)),rsub]
    rfl
  have eq : jacDet k lam r.pt = jetsDet k lam r w := by
    simp only [jacDet,jetsDet,cached_eq,compactJet_eq,fastJet_eq]
    change detList 71 6 (List.ofFn (fun i => List.ofFn (fun j : Fin 6 => ((listElim (v 0) y (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (jacRows i)).snd j).val))) 1 = _
    simp only [E]
    rfl
  rwa [eq]
end XiongPacked

namespace XiongPacked

open XiongBridge XiongElim

def signedConv (y : ℕ → ℕ) (b : ℕ → ℤ) (n : ℕ) : ℤ :=
  (convWord y (fun i => (b i).toNat) n : ℕ) - (convWord y (fun i => (-(b i)).toNat) n : ℕ)

theorem signedConv_eq (y : ℕ → ℕ) (b : ℕ → ℤ) {n : ℕ} (hn : n ≤ 70) :
    signedConv y b n = convolution (fun i => (y i : ℤ)) b n := by
  simp only [signedConv,convWord_eq _ _ _ hn]
  change ((∑ i ∈ Finset.Ico 1 n, y (n-i)*(b i).toNat : ℕ) : ℤ) -
    ((∑ i ∈ Finset.Ico 1 n, y (n-i)*(-b i).toNat : ℕ) : ℤ) = _
  simp only [convolution,Nat.cast_sum,Nat.cast_mul,← Finset.sum_sub_distrib,← mul_sub]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  omega

def refCheck (lam : ℤ) (k : ℕ) (v : List ℤ) :=
  let b := fun i : ℕ => v[i]?.getD 0
  let s := signedConv (sigmaFast (2*k-1)) b
  b 0 == 0 && b 1 == 1 && (List.range 71).all fun n =>
    let (a,t) := splitPair n
    t ≤ 1 || (b n == b a * b t && s n == b a * s t + b t * s a + lam * s a * s t)

theorem refCheck_sound {lam k v} (h : refCheck lam k v) : RefEq lam k v := by
  simp only [refCheck,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨h0,h1⟩,hh⟩ := h
  refine ⟨h0,h1,?_⟩
  intro n hn
  specialize hh n n.isLt
  simp only [show ¬ (splitPair n).2 ≤ 1 by omega,decide_false,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at hh
  have B := (by decide : ∀ i : Fin 71, (splitPair i).1 ≤ 70 ∧ (splitPair i).2 ≤ 70) n
  simp only [signedConv_eq _ _ (by omega : n.val ≤ 70),signedConv_eq _ _ B.1,signedConv_eq _ _ B.2,
    sigmaFast_eq] at hh
  exact ⟨hh.1,by unfold equation; linarith only [hh.2]⟩

end XiongPacked

namespace XiongBridge
end XiongBridge

namespace XiongBridge
section
private theorem prime71 : Fact (Nat.Prime 71) := ⟨by decide⟩
private theorem prime211 : Fact (Nat.Prime 211) := ⟨by norm_num⟩
local instance : Fact case_71_1.p.Prime := prime71
open XiongPacked
def monomialRows (p : ℕ) := List.ofFn (fun i : Fin 16 =>
  QuickDet.packRow (List.ofFn (fun j : Fin 16 => monNat i j % p)))
theorem monomialRows_eq (p : ℕ) [Fact p.Prime] :
    monomialRows p = (squareRows (sampleColumns (ZMod p))).map QuickDet.packRow := by
  simp only [monomialRows,squareRows,List.map_ofFn,Function.comp_def,← numCol,ZMod.val_natCast]

private def sampleNumber (p : ℕ) [Fact p.Prime] :=
  QuickDet.stream p 16 (monomialRows p) 1

private theorem sampleNumber_eq {p : ℕ} [Fact p.Prime] (hp : p < 512) : sampleNumber p = sampleNorm p := by
  let M := sampleColumns (ZMod p)
  unfold sampleNumber sampleNorm
  rw [monomialRows_eq]
  rw [QuickDet.stream_eq _ _ _ _ (by simp [squareRows])]
  rw [← QuickDet.det_eq]
  apply QuickDet.packed_eq hp (Fact.out : p.Prime).pos _ 512 _ _ _ (by decide)
  intro i hi
  simp only [QuickDet.rowAt,squareRows,List.map_ofFn,List.getElem?_ofFn,dif_pos hi,Option.getD_some,Function.comp_apply]
  let r := List.ofFn fun j : Fin 16 => (M ⟨i,hi⟩ j).val
  have H := QuickDet.packRel hp r (by
    intro a ha; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha; exact ZMod.val_lt _)
  simpa only [r,M,List.length_ofFn] using H

set_option maxRecDepth 8192 in
private theorem sample71 : (@sampleNorm 71 ⟨by decide⟩ : ZMod 71) ≠ 0 := by
  rw [← @sampleNumber_eq 71 ⟨by decide⟩ (by decide)]
  decide +kernel
set_option maxRecDepth 8192 in
private theorem sample211 : (@sampleNorm 211 ⟨by decide⟩ : ZMod 211) ≠ 0 := by
  rw [← @sampleNumber_eq 211 ⟨by decide⟩ (by decide)]
  decide +kernel

structure CertifiedMatrix (c : CaseData) [Fact c.p.Prime] where
  member : c ∈ allCases
  large : 25 < c.p
  normal : (sampleNorm c.p : ZMod c.p) ≠ 0
  grid : Grid
  table : CellTable
  checked : XiongPacked.check4 c table grid
  first : Grid.detOK c grid c.m1 c.d1
  second : Grid.detOK c grid c.m2 c.d2

private def checkedMatrix (c : CaseData) [Fact c.p.Prime] (g : Grid) (ds : ℕ)
    (member : c ∈ allCases) (lo : 25<c.p) (hi : c.p≤256) (normal : (sampleNorm c.p : ZMod c.p) ≠ 0)
    (checked : XiongPacked.oneCheck c (decodeTable c.p ds) g)
    (first : Grid.detOK c g c.m1 c.d1) (second : Grid.detOK c g c.m2 c.d2) : CertifiedMatrix c :=
  ⟨member,lo,normal,g,decodeTable c.p ds,XiongPacked.oneSound _ _ _ hi (by omega) checked,first,second⟩

variable {c : CaseData} [Fact c.p.Prime]

theorem CertifiedMatrix.matrix (M : CertifiedMatrix c) (x : ℕ) :
    caseMatrix c x = Grid.eval c.p M.grid x :=
  XiongPacked.packedMatrix c M.member M.table M.grid M.checked M.normal x

theorem CertifiedMatrix.firstMinor (M : CertifiedMatrix c) :
    caseMinor c c.m1 = XiongDet.ofListMod c.p c.d1 := by
  obtain ⟨_,_,_,_,_,_,h₁,_,hp⟩ := caseFacts M.member
  obtain ⟨_,_,_,_,_,hd,_,_⟩ := allCases_arith M.member
  have H := M.large
  exact Grid.minor c _ M.matrix _ _ (by omega) hp (by omega) M.first

theorem CertifiedMatrix.secondMinor (M : CertifiedMatrix c) :
    caseMinor c c.m2 = XiongDet.ofListMod c.p c.d2 := by
  obtain ⟨_,_,_,_,_,_,_,h₂,hp⟩ := caseFacts M.member
  obtain ⟨_,_,_,_,_,_,hd,_⟩ := allCases_arith M.member
  have H := M.large
  apply Grid.minor c _ M.matrix _ _ _ hp _ M.second
  · split at h₂ <;> omega
  · split at h₂ <;> rename_i hh <;> simp [hh] at hd <;> omega

def expandGrid (ds : ℕ) : Grid := fun i j =>
  let t := bitField 0xada8fad290ace88abea0ab690ab288aa2a0a9698a7eb0a7a88a6e98a6298a4f27a4710a33a7a17b8a100fa0810a04089f49f9ec909e8889d8a09cd179b5af000009a99899d9898a279821096ea7952b894b0f9431093f0892f2092b0892787917a090b988f3b0000008e7988df908cba88c3908afa8893b888b908839087f8886fa086b88868078582084c188343000000828188201080c28804107f0a77d4b87cd0f7c5107c1087b1207ad877a98879d987921777ea7000007769076e9075ea07570f7479f7302f728107201071c0870c2070808704086f8186ec186d828000006d0106c8106b8206b0106a020688af680906790f675086652066108000006551864918635280000062d10625106152061108601205e9305e1105d98f5d5885c5a05c207000005b6185aa18596280000058e105861057620000005669f54eb05469053e9053b0752b20527870000051b9850f984fc27000004f48f4ec904dca0000004cca04b4b04ac904a4904a088490a048d07000004811847518461280000045910451104419f000004321f41a304168741288000004069840288000003f6983ee903daa8000003d30f3cb103bb20000003ab203933038f8738b880000037f9837b880000036f9836790353a80000034b9034390333a000000323a030bb03078830388000002f7982f388000002e7982df902cc27000002c4102bc102ac200000029c20284302800827c08000002709726c8800000260982590f245280000023d10235102259f00000215a01fdb01f9881f588000001ea171e608000001da971d30f1bfa7000001b7901af9019fa00000018fa0177b01738816f88000001639800000000001579814f9013ba8000001339012f8811fa00000010fa00f7b00ef900e7900e4070d4200d008000000c4970b8980a527000000000000000000000000000000000000000009d1000000000000951009187081a0000000000007d880721706618052a700000000000000000000000000000004a9000000000000429003f0702f200000002b080000001f97000000139800027 (20*(16*i.val+j.val)) 20
  bitField ds (t/128) (t%128)

def grid_71_1 : Grid := expandGrid 0x863a646e80267a52282472341e542662402a72761a5c2028646c2a304a88502478f4a45ca46c0a1811281189e0200979f8c9f140a3430435a26247e181078768c0c3c0d04201960f86859097a193228901c5220e34353d1602284e000650024c1658526cc1044cfcecb4c114d909390059e060307211b8b1f141d8017151f8e1d8a0c888c130e8795040a950517962317892000921b0122211a23198f1c81163e01190a26133c222708120805022e232043402840293b1a28502c4e4e26340c582e5e71041c7d0c845000401221213080ba40f231268644c5a7268563a08766a8b04c97151f169c0c3a3e313c24451b032f162f3918190c4041211942131017303a0b2e3f2a2c35201a004540250b461b2216782818725c0f1808309054e84c6804f478311410c4e8e0e82cb088001c60b8d4f918f4450ccc5818890c4474d4d8b198c9e0a001bb43e3f2514011c40170d282d43252c15412e2d3000085c4a204c727c3a58884e663c7c28790cac2981e1b0d9814820f1a43121c32705c126a6c8414126044884a6218184c38082a6e5232784802bc98743080d02898c4d4a90cecec743621e93810c05293a2739110b3a203c68708236386682005000061e5c2484c8904c30702cd45404589000610070243cc5919048d868498048c991b8d8c869514038b911a9298131904a090879f959e15990d0c0e8d0e858d1d01950c848028270d000d1e2b2a450b172c000344040743062d4039083f301a784c08644c2cd8602490dc9c0844a4b46021fa1841a009491800f982099911f253d3b3b7e2082700c385a29591990b81199b198e9c8d1986898c9d15070014859e09a221899e9b99818d0d1a0402191c1f9e079b8a1c0f8f08901b1d820b0908a01895000b140b0400046c3a66206cd4110850884500c4a80058a05820002361d3310366a0884284422806254002c502c100011b0e99881b3504421422

private def digits_71_1 : ℕ := 0x11004400055c000dd03b22883016211594362c12f4eecb3834a0f29740dc2a4a7c0045004a8e2039c2b803a10b62506953ed630540be3341229aae3aa92b709010045c75dc35480336204a1af02c921d001d5140875f8d8cd45007801482160048a00f5700760e22100b5e8e524080078ddd3b1ce17ac88d463a76518b686700af564dc922c4ca1830bc6041af23160ca9b0d46d5d016cb1f213319fb352d0639210a1252100bbe68710af84241bb2d18e974649ea470ec31160087187e0140042c1c802cec900200003c20ddbbb0014a802c02187620001414a9380268ceb80eec020146223776a1b996ec968906a8e862c3901b7e982c48905a85829cf445a2cf8b8c50f8f5f122015701e185a5468d625940a74f8f188c0112474e0e0582cdf2510cd8921cc5fc1542c39928fdb1e78016801a8000006f401c8a01c3604a403f011000f48bc0251e440198c55ba30085787626500166c491d06c9d1b48340ad191480c8209e9d89160378c7d32906762a74221f0e3c1149a1ca92ac527822d425563d54f10bb6f10c946a2403c00a4dc40029b007af80171cc5b8018006876801dc064016c3268508018f04ad267cd9e00c480f7e89c9184e4db81ccd68d6ad939550811b61c15b124a81ab854384060d0ce042654eba3ca5d0370a929f00114012a3880e70ae00e845c023004a33700b47000d100120e19d005e012057c01eaa200008d78b4d003c55d0a70a96bd1654f1d5e38a314f091a84ec9a090a5caa15249887841c2aa023061312807856e15c2a5c50e815435c2f70259bc705138960687bf6a89439782892b0ce158e146dda126c403926d079682f9ba000ec8804400301621002b0050d8b00097a700ecb3834a00024ea0c8f4ad09266a509345438fad48d4a365eb06067cc8bb00ec160b5a29e29042c48a7ab9d838885a37627d8906d1590444a19b8610e1072ac4d958a052ba0a68b366a2098f0201210564c7a270322b285182027ab199724cd71b38b97817cfd4ab5e988a32ee912b788cf443418ac10ac8f9b6e243150ca00b18ac62316e54e9d8849c2a1c2030686702132a75d215e003b1006402002cd8802400e836401d1b48006815a322806ea0c41469619e8659fae6485e158a99abf08e03b64ed82b75e80d9b8b04ba324f523876188b00438c4488055c03ca403a0601c005494f800010028025400e203803857007420029e29042c48a7ab9d8388863151070d0546cd1be4265aa56ee051418ec0421635a1d1cb4f354a6dfa842c1c9676488007841bb77614a96861d8802829527268ceb80eee20088000ab8001e2d1a800037a722b86c094bf883d22f4a3c8998c55ba30225e2937105367af8b8e62dc60d0ed1dc064b61934285c0054007080c0034300702002654eba005d1928cdd68e0d109070ce97a40af9eaa20046bc5a6880c8209e9d89160378c7d33740ec8a20c058845650d8b04bd3bb2ce0d281401e005208580122803d5c01d83888400189100ab8085787626500166c491d06c9d1b48340ad1914b80460093d4801c3b0018880600871800794ba06e15253e0022802547101ce15c01d08989403c2b70ae152e28740aa1ae17b812cde4488055c00201c2a1c2030686702132a75d0114f1482162453d5cec1c4431004400055c0005d1927a91c3b0c458021c6080c8209e9d89160378c7d301020224402ae0010204001

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def bundle_71_1 : @CertifiedMatrix case_71_1 prime71 :=
  @checkedMatrix case_71_1 prime71 grid_71_1 digits_71_1 (by decide) (by decide) (by decide)
    sample71 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end

def ref_1_0 : Reference := ⟨refSeq0, ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18]⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private def validated_1_0 : {r : Reference // r.valid 1 (-24) grid_71_1} :=
  ⟨ref_1_0, ⟨XiongPacked.refCheck_sound (by decide +kernel),XiongPacked.jets_sound _ _ _ 0x120d2e3062c085629d88093433a697874af4d9e0c90e135a4c9172e4869f804958308f9612248e12554ec8b24e949894051a1964382bb00e083a482592e5ad892c503c51336b09b81c98b347111385567c23e06b18ba4294e177694db5780dd8022a57270e0e1b352c059d28e06225438d915ad473108263101a7c98115041c54411aba46b4f0582014854ce983c0ee8c20864800074021aa7edc33f06e633517040a712002a07a6132140a80b518adaa53f0600e02e4fb44480123462cb9488e18bb743838e226901e4f1854528fcc9f1cc973c009df012228b1a52800002630000849d59f74f9e007261b074cdc5ad469521b4a20e227c1943b6c7c42e2eb96250001380180151b004072f38ad71088551818511d34042c4ad848820e7c85b23088401936480005e0000c42015466644000009c9805e1010414c018700040b34b107894f19e9c52d4a9e0000080000000000017a77cc804489080000004000000000002000000000001000000000000000000000 (by decide +kernel) (by decide +kernel),by decide +kernel⟩⟩

def refs_1 : List Reference := [ref_1_0]

theorem allValid_1 (r : Reference) (h : r ∈ refs_1) : r.valid 1 (-24) grid_71_1 := by
  simp only [refs_1,List.mem_cons,List.mem_nil_iff,or_false] at h
  subst r
  exact validated_1_0.property

def grid_71_2 : Grid := expandGrid 0x804218546c8a5c42848a5e44606a2a4e128254867a183e16625812686a648c5acc2454a094005d3a31d1910a29f199c0d168fac320443224e767a6a205c80420e1c183c5c1e28c1605049a0a220f0d118f2c3742221221426e0c8a0638046684447e384a88b8086818a8b0e0f07160c9017908d0a101b8599978489048f861092170f068f11921a870c1a080488198e2008221e14801d8d228e90929f143e07221f451d07123a420904344241413d043b40432f373c0c0b4c62766a7c1a761a82141e249cf848682110d020cd381039a20171515243c3e127464741a267c685a04548d6898892ad39292923380c0d0b432d0a31093809100109371e0110183f24002a460f0f122c0735161a430b464618184c88401c1436501c50d8e91050708cfc5c8098dc2430fcd09c5084c434e918484ccd18b8285c1c91142458349894d4e201689989499c20513200a1f2433022a4132250a422c06400f256e204e74064828304a460a625c18fc40947041798120d1c8b8287041a2704688838401a6e28006a700a840c083e3a32183448182a508a205c6e90b4f4f8dc0494ec0cdc8c80b818f01d71d08889e0d010c39341b0d030e1c404e2a1c086e860e542e546e3468309038a88020d81518d0905c4059110404ac396810f96148207051da3191298850220919995048ca1111d861d080b179a2210918d8d9e931c0a1d1680800683b6281118173c03291a09392b2806340940082a00430f31240d205818461e505e78088880cc7c942c58c108200991c1d88039e048e068203199b92c0211e375a882e7c51e0a132296a19a968294a28e0f9b071b1d209716898f9f0e0310a10b158d9e858f1a010d22851d13961b0917891e848b8d8c8f990881921d851b90b4321a313a0d5816625a50108864b8b4b4ec28dc85a190d189d06ac0b312d280844325c5a5a76146e42d0c868c4e8356059896940422192e2d2d

private def digits_71_2 : ℕ := 0xb003e000512e00501aa2a7201e46c8f22147c7a8047c42a14bd3b824fdb444c699b1105df2f56b048c62cc1b27f008ba7111c1d6e3c09b7a8d82f647df9c325a21744e1a9c5a4552c4aa4c884ce83ab1cfc08856e94454815a80300218576022bd009c68008b622500f198e88d1146409d73d43192814250fa7581c28846ad6958635b186215cab52f40c0060c49718a489534282414c2439c5ca081a6c44f326ce1f3680a0581744e1907cb5ebc0e8d9ab8a60e026b019088110b11400108072f0a800e55a80068003a2cfc5a40105e804002040107402614fcd001a96191003c0292420e9f5c98d8136ed2040c3d1b907108250e822941f1871926401870efa0c0169cc0e34b1f0144b910956680b4881c82e4e30cb32651b121cda301581931f7c4d68c2621d3e8aec03c0659b3f1400a8040c2300565c02b8601f22601c04000f80356ca402684a003b58e4e36008892b28f9a276305a306519ea28ad539a72585902ab580a1c6a1b83a2a33c164d14088f163e18121ad4ab45922610ca11c55da77a8cf044e1c8b78ad0018010d52d0068a004ea00176abc880300199a2600535440220d726e00004c5eab18c49276675db27e9482720b57115e9409a50955a22d1870042bd21646c8b3518844946a915831a999ae4ee093f6d1131a66c44177cbd5ac12318b306ac045006079600bc480646c0415310c006200f9a76004437e009851604e804e149156d1218a3e99f0000be33a2c9448c36518be6ad501822854bf4b081138a20f3c1ade141649d0244440f905a2cb957f057265085f202e34490688ca085e380127a68f306a61b2e80a491c05087814674a0300a8a80380201e46c801e008851f003d402007c42a14bc02e2c8a1872508c088d10c2712d1d947ebe32d5e38b3208406c05661d9c02d4c430aee2bd4e3422d88954c66e29f4316acdbb5448da94cd9f0e3ad14a8549c1236e7c51f6669cb5020191d0cbc11d244101876290af82108b3703151b3e244b568b8684884a19e749460b7d1540b882129538e4c226841924065a08e347211d7040b280065a8c4224a3548ac18d4ccd722240159400f80344ec608068018328c01ea28a01aa734e4b0072c430b6c4834400155a2722d7c68405780063531d76118ae32d1227409d5c5307013580c844088588ac7c0512e4ee00127e01b008898d3300c40082ef802f56b000918c598300d4c430aee2bd4e3422d8894b466a44c086254e125cec39b58d9c1e7eb9d131a9cc1d3250989688d02172f0a872ad41a07459f8b4905ea0810041d4c29f9a1a96191003d6007c000a25c0051540c232b2eae1be44c03c07cd5b294d0943b58e4e3602d0c4354b4d144ea0bb55e44c33344c53545106b93701a8018010892801aa400ac1801a999ae00ae2981e59789646e0a9886189f34ec4437e4c28b02745902ab580a1c6a1b83a2a31406a8a9c80791b23c8851f1ea011f10a852f6a00c008615d808af40271a0022d889400158f80a25c8892b28f9a276305a306519ea28ad539a72595808a00c1c0401ac000c84008110b11009dc127eda22634cd8882ef97ab5824631660de0d6f0a0b24e81222207c82d165cabf82b932c7c0512e0201a8c4224a3548ac18d4ccd7016a621857715ea71a116c44ab003e000512e00ae2983809ac064220442c445902ab580a1c6a1b83a2a301020163e02897010204001

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def bundle_71_2 : @CertifiedMatrix case_71_2 prime71 :=
  @checkedMatrix case_71_2 prime71 grid_71_2 digits_71_2 (by decide) (by decide) (by decide)
    sample71 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def ref_2_0 : Reference := ⟨refSeq0, ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private def validated_2_0 : {r : Reference // r.valid 2 (240) grid_71_2} :=
  ⟨ref_2_0, ⟨XiongPacked.refCheck_sound (by decide +kernel),XiongPacked.jets_sound _ _ _ 0x1bc2e91289250d2b688adf8d728e1258228e085a910be00bd88718900b68ab4f461a1cb8e703a12e5e687bd2e6502622549b61510f200031abf6e70e404081a865c21da2205610222f1000664cd3642a80334af5617469420d442563804804915a5d1c10c2173e12f57213904db20e6a30c310c60a7648e382e0558378e58c41415a801880f102af9ea30070f435f00b2c660400074021aa56849918d100882c887071615b8a20a06451c94aa21671d9a4c7e0a202490b57c841223eb54068c2ccb3566c001840d4132e357b434781435c89fb500b89af6cd422f48e80002630000140929f7654d3976ad31308add127af108006b13c584254b86cfd92600d9f82000138018013c600b1b924618e9f101cf2b84c982f2cd41a686e960d370951030d80041c580005e0000c80a920d38d0000009c9807e70033302c905000c4b668347bf8a3990016ac7280000080000000000017a722e003e58e40000004000000000002000000000001000000000000000000000 (by decide +kernel) (by decide +kernel),by decide +kernel⟩⟩

def ref_2_1 : Reference := ⟨refSeq1, ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private def validated_2_1 : {r : Reference // r.valid 2 (240) grid_71_2} :=
  ⟨ref_2_1, ⟨XiongPacked.refCheck_sound (by decide +kernel),XiongPacked.jets_sound _ _ _ 0x112076be32813160430ede02a1eb86095c683064099e36522958a7c9d43d42b9b287c952015ca5e3c8aaa3102f015ad62f07b650e0b0400a50251efce0f2039fac08c143c14c84055af5b3a8804cb8302583a4ce4bc48cf504502b593872c9a9786fd8211ed1885340578284c629032a57464e544b73285bc31ece02f825820778387af8b1439c66453146819e93280c7ac0e340004c01906411190c706cb1a762c2aa8aa939114cd226564a1923a382ae8ca151662e5f9a46ea1bf5e11b1f0c489a12849e9b4c2a09660cd6185e75bad4cb4b9e0034d822af8c904ae000057000006f197ac74903c252bc2b37ec0b282e60c0a4c812913268a340b08088463218c0001e008002293008d71018f13065cecf97606458c24881063ce8cc23d112346e2801c12e400006000403459ebf62bc00000f158030c9d845c31c2400b1ead44dc820670558c06292bf0000080000000000001bc843003e58a00000004000000000002000000000001000000000000000000000 (by decide +kernel) (by decide +kernel),by decide +kernel⟩⟩

def ref_2_2 : Reference := ⟨refSeq2, ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private def validated_2_2 : {r : Reference // r.valid 2 (240) grid_71_2} :=
  ⟨ref_2_2, ⟨XiongPacked.refCheck_sound (by decide +kernel),XiongPacked.jets_sound _ _ _ 0x21b93084e3a408e2101a1d4bb7e8443c00eda1d2c6d28b26146aa8a7db06405121b7aa56b042159b3304183d8c149a80b0619b0455445009c4be706a2408871dc27c0cb025840e3a6271e0f863d2af22ad1896c681b372a601a4abdf1a890c324502610d7424321006a1ab2a2c49f3438c8d3ef1e8170c62355c8038d0ce20bc0b117a7066c621030138288a9bc57660a2b3c640004400a3b86152a474e83001679a123eb14a802216c461155c24a7d8216625aa4029d69e0ef0e9f2ce62b87a4050a3088a098495fbe889573674d5b89285192100c4eb82afa2b088880004090000608de113c195ad64717b10ec5a22041cfbd72f56905c9449754c8fa61ce199000017804800b060065d9b145dd2762e86ad26841ab4eb1aab2500f445b09b36267c0034c840005000024622899654bc00000bd0008ca05ac467dfab0109c2d8428a1f608189e547819700000800000000000142f1cc403e58ac0000004000000000002000000000001000000000000000000000 (by decide +kernel) (by decide +kernel),by decide +kernel⟩⟩

def ref_2_3 : Reference := ⟨refSeq3, ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private def validated_2_3 : {r : Reference // r.valid 2 (240) grid_71_2} :=
  ⟨ref_2_3, ⟨XiongPacked.refCheck_sound (by decide +kernel),XiongPacked.jets_sound _ _ _ 0x19ab4e5a124168862160dd93a1700910106972240acd981a1903a6e5a229370891580e11bc58cdf1218d5b362a71d90163492052191b1005deb80050b112a3173a04ec3922aca2357690f328c211b07c25faa6ae4c2b24491ad42e9f0c890e1933c4961d62da28f8a29b2802d45b87a38caf463dea14440bc364994318c89a3324381962f14d3d1cd57211228d9b366858b541400074012813905146083043f76c439b420c0a26e6e1843eb06221ae88890c2df11310c2410a1c41e262130a88e843717059227e2143c4ab21162c59840063db8600b91ab305518320a00007cb0000821cf9f12487284acddc42cf5aa81ed8c2808c4b0a7414fa02219a3e08cc6430000a80580189a0048f32031853c885a1af74c9c8b3485b158a39ca00b061a5088801812c4000860002c40f560506d00000055f007452305891033300912ae0218a974ec1f384468c8e000008000000000002195441403e58680000004000000000002000000000001000000000000000000000 (by decide +kernel) (by decide +kernel),by decide +kernel⟩⟩

def ref_2_4 : Reference := ⟨refSeq4, ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private def validated_2_4 : {r : Reference // r.valid 2 (240) grid_71_2} :=
  ⟨ref_2_4, ⟨XiongPacked.refCheck_sound (by decide +kernel),XiongPacked.jets_sound _ _ _ 0x22255e5a11670b0aad0e9e014122a309024569e44591a628898098ab5524627dea4530589c847db0126743aa38955132a0c8357488d3a002d732206deaa8224e8b38786b833009936e58ab20e0df2036c0d0034a44a356310ab8498dac548d42b5895b8c18e47b13e3d221863cc2d30e458574393c356f90a61a4dc143af051272a501d6044fb55a94c1644712c42900f9756e80005c012b330d461f64e98a50641a4656c0d363c503b4162c4aa088de1a30dd92d5c18bc1365818f5aa5fa17af84c650350b183098363024e1d10c1016603d92e003060c2ead00e321400080580007aa13a274361273c8c1433ee9207884c2c2185600b68cdbb9865620f62f8b3600006002c00740010979010755ab7af5795184c34602e898a7a4caaf5a4570f5e30022440c0007e000165a107286ac40000032000361dc0a1ea483f0004181066112a222cf2902dd842000008000000000001f8c8a0403e58480000004000000000002000000000001000000000000000000000 (by decide +kernel) (by decide +kernel),by decide +kernel⟩⟩

def ref_2_5 : Reference := ⟨refSeq5, ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private def validated_2_5 : {r : Reference // r.valid 2 (240) grid_71_2} :=
  ⟨ref_2_5, ⟨XiongPacked.refCheck_sound (by decide +kernel),XiongPacked.jets_sound _ _ _ 0x234266c429428bd90158195920e8cbbe224923b52c199644c192a7459230546982d3c34a1036d480c8cedd0519189a64a091820048b270030fa61d18a8d58f953a1810e2c490411f0eed10964092a31234d4646a041c32b08015675f036a20a464ea4bb37abd3214630e0905084b582c41b9228d8a86c85d435010c344c85b853ee2022068a02d58e1e0550617a42e6873789000002a011401f01c3726e179d1ae541788649bb320ce1352805165280b2f02551982cd0c9086cdf3628184058a091047c460b2745c530247cdc326518430a0c7460061a04344d8105208000110400040a4ea280416b38c9913a52904334888a9088ad6070e51a8b570a01d267c8a400006808200e8300f623f5214b395029eb61c8c1a14051f8882f550e3420d9b710c01984e800024000414cfa18a8284000003440056b42b588a063c00cc5ac3e0dc4518089224cbda8600000800000000000090d606c03e59180000004000000000002000000000001000000000000000000000 (by decide +kernel) (by decide +kernel),by decide +kernel⟩⟩

def refs_2 : List Reference := [ref_2_0,ref_2_1,ref_2_2,ref_2_3,ref_2_4,ref_2_5]

theorem allValid_2 (r : Reference) (h : r ∈ refs_2) : r.valid 2 (240) grid_71_2 := by
  simp only [refs_2,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact validated_2_0.property
  · exact validated_2_1.property
  · exact validated_2_2.property
  · exact validated_2_3.property
  · exact validated_2_4.property
  · exact validated_2_5.property

def grid_71_3 : Grid := expandGrid 0x80084038661222045636802a0a781e262886645a306a5260722a087a0a501e44901ce0dc800ce5a89170d1f219c9c1903100a4630281a112414446c460808320a707cfc90d5b93a19514839f9012a09b87bb1e441132302662385212602c8c647a6c8a664cb0f890811900783058e038b14090b0605018a8a9b01071684831887958d8d8b211a0286968e848c9d0b098381a11309901b0d848e1e061f1fa1130234371d421345023f242e162921152c2e420403064629291e684e1056702c7a668c161880ecc80098f8bc8004e898b03121e0d2c2a1a3c7a7e36628a166e124a743c89002851f39282d2c08180e050d4417243a200a0b23121e461d0b230b081e241b36271e39443c1118411d3d3b0f1f58866860320c22227c303900442848e0f02d1844b41854ec8c58a03070983c6030dc9d18bce0b0c43cb504cc9cd47c7d61b940e98141487430a301f27122722212b231c39401501091f097c167a822a0c126e680072167422a48c9cece92838f9f9c9e9d9f3d3c16417a88824a2610205c2a2c787a141e665c8c807c3e220242741c7c14c5089870f8d4611448a100b8387c44585838f062f18392c2f2c1b1d0d150482504668125e8a886a5a0840546850884894c444587000a508ec109854585044857860d9615159d12869a1f8f08060d9b0f020997218497999d8e11989c140d1a0e820c101414070e948c900c880516071f3832194038411a41104500211714120903053a0e0f7c401c121c2e24387000e0a110b094cc951a0851c85001c188d090e9b0a850f960e2c1a0d2428061ce4c87930b198f0b8e031b130c0b9f20a1208c0b0484948a8d968a1e04971b959f23171b020b221a08900f051f09110a85180d00828105a19d198c0e0db10c33052e3b342e346800764070e42038cc60706d8861982971d9a171a34003b203872101c66303836c430cc14b8ecd0b8d1a001d901c39080e

private def digits_71_3 : ℕ := 0xa4026000513300f560b4c08cac7848eb45ef9e945e3cf10787c43f609a1b33cd072b4ca45086ad472248e59428b09b13889c4157c9ce308038f221aa1cb80e6551b069c5b7450c3822515b2d72d9103450602502814be56b1f802201d006201d0900f9600128db330004c8b3a20dac311a0964910dab505c4241408b8c42e4cbd7c45887862c2c084acba828d8392662590985151171cf90911cd000700c01071b021043494220229df894e8e10515192b8680949d1b0dc068c1143f54019000c8530026b5f00608c0454f1103900a60804002124064800f16e4d007079daa486c02058c97147c718195880c381d091901879b363c8a22c78081946e75e8b0c2e02d32b8e0982a530144cdd44808c4c4849061286b0b324869d37406dea24864c34030db242e4cc961269c2174c8d007201d0046f0a8042200397a006c02ebc03b009802b060401f70e402270c8f92005913d4068836241949e30acb2e749612a80aa0a31e01c133904e9c24ba29b4c6c6270e516ad7275d4550b970374353ad5af9b3e2cad589731998f5af801100e9f0d00116807cd404364c8380280083e2001f1148008364681780106181d10cd0a300d8403542170b402592044b882b4acc50c047e123563150f6c2a19a329201984f1c84229c7b510fd82686ccf341cad3291421ab51c8923964e00340009b8b006898071040236ab850016000be320071a3600bb88034d80108982c86ccabe7a886946221dac783c5a428ddda258948bd242813d16b5ac064b0ba256f92a972057910691e2944816a572f9aaa5aa629f64361ae4a64ec02e3a0c0629c71e670060f2254f0c621cf860e49eac002d3000400cac784801d00d17be00f4a2f003cf10787c018010d1c576e4ca83084144707c7c47b147ae2cede38801cb4652da0c024fc8ba00c5d097cb04a36ccc5062f09b833ad0a015ecca022808f2848b8b331c1443e42fcdae285de0e02010b71244e424a502095ad550814cd01316e8f0a740e044360130116fe3444c0148904d12b42899a8f3310d851919c25242580382994bb38bcdc20ca0d194900cc278e42114e3da964401ea000680106c483005200f185600b2e74012c2550150058151923cedbc17acdcbe24b930364fe2c3530e28540a934504e8e220909c3404a4e8d86e034608a1fa94c0513310fc0304c021806679a0e00ac02652280086ad400e4491cb200fc8ba00c5d097cb04a36ccdc2c3e1908c662800484646af770d29b2e8524304b9eac8abddb738555320c853135af98238a9e22072a60a084901921e2dc9a7079daa486d4804c000a26601cba46f0aa110e5e8d805d7bb4cac1813ee1ca270c8f9202f88ba7c3422d7cd61b2641ca107c41f114841b2340bcd003201240320213c00e4200229c7b500e1a026e2cd1371051b55c285817c6471a365dc401a6e0a31e01c133904e9c24ba2bd582d30232b1e123ad17be7a5178f3c41e1f7e008807401880742403e58004a36ccc00152980a2665913d4068836241949e30acb2e749612a80a9c0068001293a006c300e03008c1143f0021fb04d0d99e68395a652284356a3912472c912b7c954b902bc88348f14a240b52b97cd55294c051330200d194900cc278e42114e3da817e45d0062e84be58251b666a4026000513300e1a0252746c3701a30450fe0a31e01c133904e9c24ba28102014a602899810204001

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def bundle_71_3 : @CertifiedMatrix case_71_3 prime71 :=
  @checkedMatrix case_71_3 prime71 grid_71_3 digits_71_3 (by decide) (by decide) (by decide)
    sample71 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def ref_3_0 : Reference := ⟨refSeq0, ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private def validated_3_0 : {r : Reference // r.valid 3 (-504) grid_71_3} :=
  ⟨ref_3_0, ⟨XiongPacked.refCheck_sound (by decide +kernel),XiongPacked.jets_sound _ _ _ 0x11a32ef588910242383e39ea0190228886e1a0b40d509d38ec99c24994ae64fe0b4048962956dc9194c0d3873ad163c30d1b4138be14200c4fbf871459d34cc2c2421d9c30e9c3b83649ba10e6819246d0b8652644bb76655054e149821f145bb8d0931756bdf3a7905f2b1319ac518662010abd0015448fc28b11f8e304833c06a95c374f0b0f5519ead5215a0966b1d202a5c00074021aa7c18eb53eec1167c0da015a25b1f8690baf2eaa02670e8292085819686980ba4a9411e84b5935162053656ddd241c2e11e1c9592c32c9bb9149cc99000dd2f703d5b278780002630000589124320b483c0aa4b9036356036c0c9b604c5a976a85f101a1193b106cc0800013801800e9d003a29204041102b09c2028561167ed932f52c63331909a9d870c03e4e580005e0000c2e85c1304f4000009c9807e917bd8d02244002c5365ab85881e497383e389250000080000000000017a7122402652e40000004000000000002000000000001000000000000000000000 (by decide +kernel) (by decide +kernel),by decide +kernel⟩⟩

def ref_3_1 : Reference := ⟨refSeq1, ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private def validated_3_1 : {r : Reference // r.valid 3 (-504) grid_71_3} :=
  ⟨ref_3_1, ⟨XiongPacked.refCheck_sound (by decide +kernel),XiongPacked.jets_sound _ _ _ 0x1b9976d9f2834a5bae1674a925cf20033e8c0801ed1d2f0ef413a5e985381e9490e7881fa20c209c3246a0b05075933048132880e228c0084fa546d9240886463948d038c7e189a288c614418a5b8e4b1419b7c9469e18cc6394ea862e5110e0d8c7ca2934086ae2061997420d9a748a4019890c92158b44050a3c22766359a270d00c30cc87161a490462a4449516199173c940004c0190616202180660aba3698e921685fad8cb0e32505cb3c187d10836d8c2036380a1548219288119c07ad1b3b56fcd2c6069fa94a05c8c8a412b980bdc130061b82084c62934a000057000003828211088223e385042822dc5812221aae2a88196228e12930c4d9c66ed01b0001e008000d390111d9043012b73e0931b325959d22b562924ad94486d8406847800854e400006000408d110b6650c00000f158012848c37445aa500ada2d782501f4cbcaa916ddac50000080000000000001bc829002652a00000004000000000002000000000001000000000000000000000 (by decide +kernel) (by decide +kernel),by decide +kernel⟩⟩

def ref_3_2 : Reference := ⟨refSeq6, ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private def validated_3_2 : {r : Reference // r.valid 3 (-504) grid_71_3} :=
  ⟨ref_3_2, ⟨XiongPacked.refCheck_sound (by decide +kernel),XiongPacked.jets_sound _ _ _ 0x1f105109e2f36ba01436fc50a8a84c0776b96b934c8c9364713973b152ae7e3461982c15974ae1e0b22706c176389a12a61f16802842900ccd21809c2042314522029c510623970c56700be3a6582e222cf282acc5af16b420f76c42b60510498361451a24493a780a5f1a2ed0814630059052b5eb568c0d233a9c4a62b0c09c0a19c8564017c534d9cb156599180b142ad070400024022915c8c8190c1d9a67711103047431a60f523d388133e2c1c0a68634e048249c822a28cbb04f18304284f1a780d8b5667430574156932238e3e062c54500b6203309d6b3310800030d00008ae22a54ce4e9e205981b2a894c414c1f0a2eee08c5ad46391288908485cdbe0000e8068012950039eb774bda940c5d18538509283c7a0c102543a97e2508b30d00250e700003c0003436045433c1c0000074c003a15d29100602c0010b851a31ab03a19c407ccde94000008000000000000f1d50fc026525c0000004000000000002000000000001000000000000000000000 (by decide +kernel) (by decide +kernel),by decide +kernel⟩⟩

def refs_3 : List Reference := [ref_3_0,ref_3_1,ref_3_2]

theorem allValid_3 (r : Reference) (h : r ∈ refs_3) : r.valid 3 (-504) grid_71_3 := by
  simp only [refs_3,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact validated_3_0.property
  · exact validated_3_1.property
  · exact validated_3_2.property

def grid_71_4 : Grid := expandGrid 0x8c003c481436504e004e307e381e00148c3a784e74844460704e568026668078143cec545c784220608960b0d890414880c8b85312b131406542c2c0e020e627e061024c511b900015059680051e0f8822a3123a132a1f284412485e2a246024463e68782440d4f4a460ac2030f4e091b9d8d02a2229892868a88a1181198218022001f161f9a8a8ea01e8e858398a19b9e22920d9f8e190305801f20a01c341b2f18093b2027152b0e38442c23413f3c0f40422b033539886e2e5e68480a680c4c062ea8ec5cccc08c9500e92998807201a0a1b4424820c583a4060180a0602545d19e1c1a19c410233a190e46123e020c0b3240230d073f162d2c272d3c1d191c2635302a263442310d1f0b02150b19401c803412640c72d8044814f01c70603434b84098c1145ca0dc5404ec38d05838941918b118e48d090800f408d084b0683061f9392091e2c1f011125260b271d2f02193f3a3039010f005046226a065e7256060632881858d02514bc606088a8b159785372834411a221e4e62807a1a1a165e020c1612441e4430023a121254784c287820cd0428c8888cf09c401460a050f4c15171702b53f3e0b0a371e0d0042727e041c4e448c1c561a067870525e6e8c849c510480a0c8c90408ac9510d0e420dc4009e160e0b010300808c22988716940c2121841a1308078b092182140d93a283921b01850f9e9e1e9e91830f0c2123182e0115023e130015080a14080b1b1d0f2c041f223d7a5a50683e1c34f05904c828c8c424c110a408e1da3211306969b911983150b0d931c3e444070201218ac3089909a3011094038e80938c829304a0120d1f9f97a21890859011121690859c8d959d86898f1ea09c00089b1d0982938b91a2980c0c1302a1a08f4420281927266a4a42487a50ac10649498150d047a210140c9393352521243d285608324a4c0a86823d1080a0649c99a9290921e942b041925

private def digits_71_4 : ℕ := 0x3800d000403500a14052209caa0019f88731063c0c357b86a0410824702310a39735766981d120480518089220015baa40a83056414f3f5a79c302908e0c03045091e923416231c9d3e2413012617838a61504662dab6490a280580109c0e0209a00fde006c61808008090d4514abe6cecd32742c5c6345d78e20f588d503114436491800ef52327b15f8f5c2cca468792bc60297026e28bc07eae08400bd49f6b1118482060205001e9654016803eb0812283c4278c1580e4c1d92d6801400284cd0068a1d003ef4027530810000b0f807e007b57a800446c9438048dda92189c0112c2c8a834d08b484e03464ea00af2f0229e588d7b044c2197588c8c57af991c846d7a6263868100d52ae62ec0132a6233988f9b846eb5abf0315ba23294a0a38e81390eb9442381c9885cb46055000280724490026f000c0800a3e18e401d00340266a64032828801d440e13700c1f066e5d4315e2c2072ab9c9c187c01f5b19c072eaccb1867c5bf8a6d52b2c892bf08be1923ced0834269cc06c9a3396c59f3f7809c36311813b8b1002c0085a190110b007f080033e88c004a01e81380201d560039a8456180528873f4cb9fc24868a415cf94953249baf7454c3500d60a34f05ec63e34da274481b524e95c45050622248d445042091c08c428e5cd5d9a607448120146022448014003dd08005e080605803870c08804e0180402007b41c01d1604fa200049090608c5c0d2ccc0412c7413646a9ca462497340ac018a22102b96a9dc3b15150ad3cca0ac049dfba1e9c29a62a0c332c5c48462081b564f951e2ebd4a92d0549b3810ab224d5fb05c784a588715a37a8542800148800401caa001803f0021cc40031e0600357b86a04027223d4895e0898442d87ab12ee33a82e144332762b01ced0260e15e975515621381e09a7ef1b186020d9d8454a4560cdf8500b8a9586b069768a038d2621f246f1460114820c4020172e843c5bc84e013a3515d4630f070c04bc946303cb32342578c0a3dbb506b4ba26850b2602206170424f438a4d80120a52b23e2c50f7f14e871665a9274ae228283111246a22b07c00337005c02862bc58008003955c01c9c1800f803eb6300588a1176cbc4880c3c5260ee8002867dc01566c12910643184058e8118409141e213c60ac07260ec968e1a0403504200123800200621472e00d403b34c001d12040100a301120115621381e09a7ef1b186022189030dca542d1cad1460f09421032f6add3ac40b200554460c26ee1a28284cd3450e8fbd4ea610200b0fbf1ed5ea088d928748dda92189c7001a000806a01405724491378302147c31c9d1a99a99650511d440e137031162168662167f0819f44612bd027201d561cd422b0da802401d2b88014140031100248d4450048a0f7420bc16059c3860453b008047b41ce8b027d11c072eaccb1867c5bf8a6d528501488272a80067e21cc418f030d5ee1a818a016004270380826803f7801b1860200011c340806ac1f066e5d4315e2c2072ab9c9c187c01f5b1890028007884e0230500c07004c1d92d000841238118851cb9abb34c0e89024028c044969e65056024efdd0f4e14d3150619962e2420e1a040350201a9274ae228283111246a22818ab109c0f04d3f78d8c30103800d00040350048a0f109e305603930764b5c072eaccb1867c5bf8a6d501020070d0201a810204001

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def bundle_71_4 : @CertifiedMatrix case_71_4 prime71 :=
  @checkedMatrix case_71_4 prime71 grid_71_4 digits_71_4 (by decide) (by decide) (by decide)
    sample71 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def ref_4_0 : Reference := ⟨refSeq0, ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private def validated_4_0 : {r : Reference // r.valid 4 (480) grid_71_4} :=
  ⟨ref_4_0, ⟨XiongPacked.refCheck_sound (by decide +kernel),XiongPacked.jets_sound _ _ _ 0xf062e4c7836e29fa83a94ec02a108823cdc22b5cd02c47ac0028181de1476b44be28edf210f1423486da00e4848e9622e8ea90c0483c00dd703626c538507051e125e09916857855a24b448ac96c232583bb2c483333c0571c68b809f50bdd22042c03e865c120388939242c892e180409f3c299056e4c8b77ab1f888a55dab827831f20161c17838a3b3e817b91ccd5064adc00074021aa0cfdf1f4205bb232b16c17e2911378f0d076ae5531685de1f58f08b842fd4b268d410e34fe2234a61c8d7024f4500b8402660059a2a751116e2df3700b1b3f52d1602243800026300006af1a4408be0ab7a8002232455bf220520834e062548349346aa553c74898b4000138018011870091a8b80c9b2a2085c84609843e1294fc6547a0aa48b98a436c000a66b40005e0000c2434f2e001c000009c98020853a8840d32400ac99254ee29c5ea1eb56041ca90000080000000000017a7388800d1c5c0000004000000000002000000000001000000000000000000000 (by decide +kernel) (by decide +kernel),by decide +kernel⟩⟩

def ref_4_1 : Reference := ⟨refSeq2, ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private def validated_4_1 : {r : Reference // r.valid 4 (480) grid_71_4} :=
  ⟨ref_4_1, ⟨XiongPacked.refCheck_sound (by decide +kernel),XiongPacked.jets_sound _ _ _ 0x20ab30be1915519c050abd5a510c0e204a55a3e58ecdc446ede03100a1c65ecd2b70e8c346611073e42a552f529da9b74d572b5901e4300a56ae60c1c98766824148884bf5019b952a8c11488a95385865c8b4425f9324c439f4c2633c0e082435eb88402af608470bc3107461a8c50b13413ecde8654e89927c6079a09080b1329c6c3302a18b06c5fc0746a3314c8cf8900800004400a3b4879a8530f88bb8ad0da9880c91e065ce3d06921078a1c7442a389955e85ac45cc4eaa0ea124014451ae0c5df954ad02c0022151c42a88b8866424200401a480b842f044000040900001c50203523c2c25254a1832ac29d86e972212ac90a200d6b88405e894a91a3e0001780480108c004cb042cd58087c9432c52f46b7107893b7e04f35209dd9180f802b6110000500002412f88b4480800000bd0006a08c0866e5d8f005dfa233048b5842c22858346a900000800000000000142f2a6c00d1c240000004000000000002000000000001000000000000000000000 (by decide +kernel) (by decide +kernel),by decide +kernel⟩⟩

def refs_4 : List Reference := [ref_4_0,ref_4_1]

theorem allValid_4 (r : Reference) (h : r ∈ refs_4) : r.valid 4 (480) grid_71_4 := by
  simp only [refs_4,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl
  · exact validated_4_0.property
  · exact validated_4_1.property

def grid_71_5 : Grid := expandGrid 0x7680482668143c4a0410102c8a4e0a723410367a2a242c420e265a7a5e34361a388c6c848904dcd0d8186169419999b211a158d16312d2264402a2e0a4a32167630588474856929313000499838111110412140640391c1a320222864e0e464c4a521a6cf04c980cc498910d090632215881295169f1ca08f1d84019c9f0413030a068109a1991884149d8e059500090f938b070f910e811a1208960009c4173d3e023405293c2d180d38283c1a2a060a241a292d40080c7256445a60424a8a781272662c0480d41c7c301d156048da122042b1a2e7c70565a5a06881430286206bcea01a011d91412a14191c1f172d11184432084415050e4516451b3c1c0e0c42432a05051c25023c1d2230273d25066e086606308c547018f46870f8e4f10054e108dcdc8c2c9c4c94405c70306870fcccb518a510c4cc90805480380c388810a9d9095938b453a44162a0b1400311e0605403a06102e32353d265c2c7a184272644e3862560e865024f034c4306881502870d37181f023d02807c4e4a683e2c32524834887416062c3a7a8c3a481a22708c60c4705c7ca49c6850b08c48487114842d21c109880002f122f283b0c380a7236863e22260c2284064c705674625eecacb10c18a0cd009cfc9458f4dca46008ecb93981b00149d1c21149980a1229d178d8a8489041c081a14098d8d8b1b93131a03078209941a9e8a9123089990323b393f2423033c2605041d011a151e21430f0f3827422f8c7e062a40762a58c8bce0fcd85878c83cf1103088311218b800a0298039819989fa2102e422a4a3c5c29c9f01a1878489928295a00405840e9a860c0903871e1c0008a28f819c0d0c950a80918506108c900a0a9007181417100c9d0b180e9c13090f0b8fa93c1c2125466e4a2672085c4510a880a048785c7d49e0e1092a337251339042e2288544050243c2e3ea4f070849519b92899c821711442a2028

private def digits_71_5 : ℕ := 0xdc03700044310119f8a48a4b9a7cd563f3022234609d4928315d35770110f7cc0b270225c200c8c8378b0c8b910e1dae3a7548e524940860a5cbd48c8e2a3484bae043dfa312d01993c8e2b30d05bac4a9d3ba5aa96c520eca801a01293620002b00f078078382be006963a8264917885d5c53a69a013f184ab8aad73c20dcbc51e581218a2a1282e39e94651988d78fd1b84cd0ab06eb5a0e38e09ad744c51e3711ab06cb53996461f220e7521a30bc7087c7582f5ec8c4304fa21c1c01c80020d8002eb18801ecc03c488c80d00f15805001208727803941080004208d921ea000120f4e9f6020d98726973388197c1642052d12506a8461601f78c60b17701c81450d8a56addb8110c54ac209ccb31e9de3a041c1351cec51d7ca99ae1c45e843a0ceb1541620050095a726d05b35400300388468032680373400bbc8a7c00000dc031747802904640332c55da60025b343e383200e05f956a34da7221821052391855e394065e8983e4d08e1331103200af069144b12c11e91e002c8962240cd93c8a1ccbc881039f705000d00950830008f8079180162c055805e007103801546720092688de08026ecba120f09ae8c88e113ce400164ec6162e6939b4114e28830c79b7e61a875c510997a742045109b892c9dfc474d5dc0443df302c9c089708032320de2c3222003e00753130015b0030240134ed0a800a01f2c840148e3a006c280b98807411d96443deb5066858432814825c2cfb87715c8b444cb261501fc27e84da014f080340a543c0408c3b04e811512d92410a70a111d15a286d156b85a2d9097e84019868cead4064baf0ac828b41052352c6633f00292005200b9a7cd402c00fcc080111a30009d492831400e20a434204614c25500ea3101c49d68aa00f04d47185c208820e5de062e546a526c402b783de0e0af928988d8f3f404d1160e2092082b9ebf5a644338255241461e0ba28288250201c0b82dda3e6600fb14e2192c76ce03e3074c003a1920d3845c1d72ed235111a03814f910478606af4a04a955c74c0d10dd4094491f097c94004645ccbd3a1022884dc4964efe2096c01a1f0038006401c0807e00ab51a00da7220030420a4700801d82a8008fb6700db26288df35441d53f2219a413a183c630d1ea56af843e3ac17af64621827d10e376e0443174d403b80011001ef9816009c00112e00200c8c0106f1619100546a526c402b783de0e0af9d950e2473a56714bb4518bba1c886227ef4533162179750708254c4c739020d81758c47b378911901af15a84821c9e72821004208d921ea1b806e000886201506388469934dcd177914f806ec5d1e5208cb32c55da602506a5420c11f7918b1602ad78e207154672493446f04c807a00e84080144200dc4802c9dfc40021f1d4c4c2b630249a768542be590948e3a361405cc51855e394065e8983e4d08e467e292292e69f3558fcc0888d1827524a0c52a006804a4d88000ac03c1e01e0e0af80016edc0886225b343e383200e05f956a34da7221821052384007c00eb05e017b2006218004fa21c00e9abb80887be605938112e10064641bc586441a052a1e020461d827408a896c9208538508b76e044310200cbd3a1022884dc4964efe2012a3529362015bc1ef07057cdc03700044310021f1d60bd7b2310c13e88711855e394065e8983e4d08e010201bb702218810204001

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def bundle_71_5 : @CertifiedMatrix case_71_5 prime71 :=
  @checkedMatrix case_71_5 prime71 grid_71_5 digits_71_5 (by decide) (by decide) (by decide)
    sample71 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def ref_5_0 : Reference := ⟨refSeq0, ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private def validated_5_0 : {r : Reference // r.valid 5 (-264) grid_71_5} :=
  ⟨ref_5_0, ⟨XiongPacked.refCheck_sound (by decide +kernel),XiongPacked.jets_sound _ _ _ 0x12202f0202a645e3052e201281b08abb5e8ccbf3a98b0b825498f4650296004c31a12356a7323cd220234b83881589d54085358af82a400213a676cd2be36edb44540e2386aa5b248849d9c08a231842b1ea705156057e0e0ae38587a73a20fc0184500c44a44153225ab066213a904956b564901b071059c50689d3e7e7c12322e529b606d79f7a788ac5f09a1c6601a42228c00074021aa28d624413048bd34043313c5df3248f8b0d0a6c3261b0838a541c50671195be44b81152a45e8d0d1528c0a989081cc991e5498f4504f84b884f5721010891e662483e12fc000263000014e0c3e2501d231609a806d15e2f324101414ed4078294a2a3ed5cc06218c370001380180153d00d59950a81c3d6b08aa9080e2823c81a863e845a220c442808ac00f22080005e0000c4e953416c98000009c98054561358d041b20074ea7104ddbe0c1e31a1a6e0820000080000000000017a77cfc0376e7c0000004000000000002000000000001000000000000000000000 (by decide +kernel) (by decide +kernel),by decide +kernel⟩⟩

def ref_5_1 : Reference := ⟨refSeq1, ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private def validated_5_1 : {r : Reference // r.valid 5 (-264) grid_71_5} :=
  ⟨ref_5_1, ⟨XiongPacked.refCheck_sound (by decide +kernel),XiongPacked.jets_sound _ _ _ 0x41b76d1a123ae90465e553a6028c9902911a3306e02ac3489eb65c6072b7e2d0998ae46355c1999d866a0ad5839e8f32b4144704009e003c6340e9dc072b1028c08cc4910b1901910554a842061017d180831e01b0308a90024e5510e02b45c43600896385043b16e473f860952b4c1d3290acdc890419d2276998960ab828a3c9c89832b8640464c7bd0e1d609004c3c44ee80004c01906287c43f1e597944e6db4622bc18a5c889273c4c99016d5b81787d5181a11ba164261a952b160156a923262f9c235804ba0802df2f8a3df34588d58c007c9886210c91064800057000002404c8e74f578d3290a8468557301c851026c80020626c50d6a2c34322dd7080001e008001d240048b220c3451e3c2cfa67c48b1d7c6130e18a14195b022374c100223cec00006000407e7100c0edc00000f158004b9aaa4ee84b9005cba644f22063ebdbad1028a8a0000080000000000001bc064c0376e380000004000000000002000000000001000000000000000000000 (by decide +kernel) (by decide +kernel),by decide +kernel⟩⟩

def refs_5 : List Reference := [ref_5_0,ref_5_1]

theorem allValid_5 (r : Reference) (h : r ∈ refs_5) : r.valid 5 (-264) grid_71_5 := by
  simp only [refs_5,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl
  · exact validated_5_0.property
  · exact validated_5_1.property

def grid_71_6 : Grid := expandGrid 0x444c8812086008207e0a3852020804826c34403a482c3c0e403a40266044282adcbc08b068e4a1e87098b0d039d05a096869da7404016275482080e82225676448c1e010c1890915810885812120881f0f922308190c33336e8024528656802e30185c6e2cb4e40900048cdc1811a06a101a31f868893a3011187828e088d8e9e9e978511040d981e23011c97111182809909910e09139b1d018f122216193a074138362e0a200c01101c3e2b202e2a3b0a032d30411c2a16805c7c7a4a3c0e368c428d150c18782c48d0bcd091e0a8604162929026088644e182e602216120a18d452096199a0909300215273c342123051c09221d3d4111190d241e3d1426281d410f2c1344262d213f1045281c1f071034843c2a761476a47848d09c8c14701c04fc243c8c7c74fc411044ccbc909810b085183061111464d460cc2ca511144830b8d90169040141e0d2f45213a3f121734000f321f2e110d15243a802c1a6a181c8670024a881a80f88421049938e12841881932e0d393f3610002e108a585256105e840e0636586a50783242765c38766086d8e0d418d81c2018500860c01040cd1a19a9f053743131b1e1538402d297806827836800c2c6e04221408888618790909050908bc411904d4302048684ce039e9d1e8e0f188c8d080ba31e030c899f8c0f918f0010888ba0909b21140b8fa082079a1e99101e21229d872181a726190b45310f252c330b0d383c040f274444371e1e0b1d0b3264508a2a1600400828c8e82cf50cf474e14939710a3090d820581840d1f110e09853c4506643c444c58c88180296931a9b8a1d9a1a88109c2308809a12008e0b989b8f0ba219171f0582041684909fa11f88088594909c041c08130c1482960d889e8884bb330a31281c48141404566e205c18043c44f44425d998518940e240a0a022b37102e0c021e227a2212eccc28c4a0712050501159b881706010f

private def digits_71_6 : ℕ := 0x11400a00041a000e97a7067573364a61013cfd31c6700c342c2d1954a6822806c96a636106c362a822b8229aa11eb47387428b946cf04ba46905a7500958b7a60b0f2435b458aa4a291895ea786bc8991e74b0c342d33f26bc1808201ac34e00d8d0040080629912a010cf1350a4ab478c1f363675c0a0ed502d1c45c1142a0b3f76d60210010c8c025583c646c13670a93b0148511e6ab95ba2e8c98d3cc950b52140a75479ba6141e1863ecd4976631194168453002fc9304676125680130000b9c00741d9803a3c0202a6d18e00ac080760052f0a0800b46720804ac049f803c013463928354017367c5dd8a44210bc3ee00294cb49844718b8a3ce5b838a81c3f00420801d145010680b94040e0866c15dab371a2216809d03342499d60b1d080c2062a8c251ad08684c4369cea30a01c00345a10000100288000f1a567003200280244484035662003884441380089d283aad8c18d0c9a23e21db156d1ea602f41416a19e0006422a78706041549c892166cf1e4f15ab91cfce3976485146091b9062490315630587840804100d5c1f00f048020940061a242805c00b183601b256401e137681700886048e5e6d3bc08251a054bc189248882c0ae18a534a4d805aa42bd24e933b26f5a02846db2f6ef142c6abd503465529a08a01b25a98d841b0d8aa08ae08a6a5000b0084e0e0048580251400f8421c003001d8a8200126840108e8c52100462528708a22bf087969e310d94376d9896482d22d1690524287972d0a2d69188297b52eda2ab281050f2460f868a921a03ec84421ab46818204c2f2915e3f04a583556e4ab000ad7b21efd11a3c895a534fdd2f009c1803a0173364a40420004f3f0098e330100c342c2c01f486542f4ee5e4346b90a716c150a7c99b4302755923e296a37f08d96600e0b5869cd8d20058a644a9d4036b86b462d1b275489ea9148c70e36f1b093a90cb316a82937f1968c020070c4069540242ca8384b9180323621284d57c146a5333350d61e4c916a586813411e2cdaa5e9c235201ce9100789334688a1a20b84874ea8bbc00f014236d97b778a16355ea81a2740141d00ac031831a180260111f1001db15601a3d4c05e8080293115a9e2325c1c7c21085e9c404d319620d5b7480128b62a9c8376c8a0b42298017e498233b092c514041a046540253400200500d92d009801b083404362a80045704535000e0b5869cd8d20058a644a8305167df0c367063c48d9e1c4411d2a3a1dd044e80a341f11f3120e1a2600b9c3a0ecce8f4054da31cac0bb14bc282168ce414ac049f803e280140008340002b8345a10008a201e34ace3214911216acc4388444138020a0b5707de09209430d1215716306db2564f09bb40b81008400db65e01bbc00a16006abd50300505a1383890b25147c210e0c3b1504126848474629081416a19e0006422a7870603a5e9c19d5ccd9298404f3f4c719c030d0b0b06020806b0d380363401002018a644a80018a280834089d283aad8c18d0c9a23e21db156d1ea602f4a00160108a60000bf00498004676125008caa5341140364b531b08361b154115c114d5a976d155940828792307c345490d01f642214514041a0020014236d97b778a16355ea81810705ac34e6c69002c5322551400a00041a000505a114c00bf24c119d84941416a19e0006422a78706001020228a020d0010204001

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def bundle_71_6 : @CertifiedMatrix case_71_6 prime71 :=
  @checkedMatrix case_71_6 prime71 grid_71_6 digits_71_6 (by decide) (by decide) (by decide)
    sample71 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def grid_71_7 : Grid := expandGrid 0x4874004c5c3042287c68445240181a384e347a54548a0c305260186a668252267c80ac78dc30b92890707880a800b0a229f9dad1a08021f2e8a1444106a20661e12524ce458401131310931d202005139d0a214040201417667c72545a7c388650501a5000d4bcb100c4a4b868c580ba0a096120d988c1a0c8001228a061a909f8d1418931e9e0b0586a0161b9609950616880881a2960e839d158310040d432e1315381932020c352a1b30312137440e0e173d3d43220a84722a165e663e2a327670028c804034f4fc44d8dc385881694b23d3d80068a12304a4c1068145c0c710cd9216951b213b3b3e0907413c3242052e0d0d101f080c432b173c221b2b2c070f1423121d35053a350a070a0401441e16302c7250600c6898e0e82c20a88cc41cc510fcc498d8d4a8c8c8a490cc34247c4118450cfc28dc2c1cd45c647c201110ba30916808b3f113e261836083618002a1f2c190e3c3d04132416725e4e64582470062256300b10ecd01444d1c0b8c8f1e9109314211451e6c0a6424627c84848c6e8c5c6e1c48462e3c28440e326c586816f10828501d002454bcfc3c309890048e01ba08d35421f39294300332a226644460c7a4664344086186e3c205c325c986840c4a400e8a078f024dcb05c2cc86c1168e9591120f011b000c17991805898c23168699070d011e058e8a118b998a041901190f090b810b8b8f01153b45072c46380f26183635383a1e263c0a2b07461a442b221760223e4a3e0c820c5d003440f06484910044088a3049aa18c1f9b9d88941219000c4215403f887a80ecf538c0f099f93931e8984048407048996a1950f891f9720899996031b181f079511979411a281838919831810929e0a9504060ba30c080b130c0f033c380b110d2524886a043a3a40b8f4acc098607819e1c05888692924435021d1d205c7a56604c303c0cf0e02c4434949221a810e8e902e3d2b30

private def digits_71_7 : ℕ := 0xd402b0004e36001040e142e0026ac8abf1461a831000cc5865622032dd817828013a67107b102353bd38198194d146917025b410f05e884f055a25208623627c9a906563137c2c1304efdd9c1e394bd385d31608988b357142005c0183c160043000584803701bad002d6a622053902b091303678c1f0a49bad667410734197bc8a7cc193ac11107a5c390847e2be7a4c2b56cb80bb3484c3c86c90bf02fc7002459b310618c983edc9bd326593f1c0838778a4ac53e202451440d286e006804c3d80086c13000c44002261d03b00c5180080073a78100424a1c880669c00840d403e10116a48afc3bb5cc0f3136d22978cdd43c164d79a241439060f154380b94c32abdd405ad558138d9f4608004c5785d3a364600b7670d98b02c4f0d78754bb44d450736681990e45a90580d1195c0098034451805aa40062e00fad1aa002900ac03e528c00112a00464ec428a00cc20132cd1a4186d23c425c9bf6681b9f303da888675f8458283992adcdc66cfcd127acd0223ccd8420e0a23c0a5d021545db167251e1b4e9c029200c02e00c15c000dc1802cdc0275e351007a004bb82014ae320192f0e31b8040d9488743d3a9330e1327915b433a6873c4a5633836452c22c54182483c32b0235b1b7c6d6865a7c3153e216458880cb7605e0a004e99c41ec408d4ef4e06601c03c00a468c000da8009180182e952801e01730860124026012c2606110088d0c8c605cc0656a502364c531f465061418dde2012edc8808286368a60504564c6028c1d4b14094441062c1bd7d045236c462b24ae0db474020334820ea7143a28b108800a801622d1244410101daae5024208003850016020026ac801500fc51800d41880000cc5865401004c8fbb30c129c8c914c236a8c377879c230488b044e4910a18523273c11730782c4302c24dc06eb4cb0648d63b827041556185ac46f4ebf702cb14100dc2d4645aa4149128502002186ad928c7a640a7820999544de02c1eb190472da13c60c0243360d08b5015b2730f18b20c8484347122053cb82111d0593a140cd17322c2834498dbe36b432d3e18a9f10b22b3080009900cc0234830d804801e212e009bf66010373e6078062a5d113e60a297eb80b73c751913718f3a2ca56a050e5cb61ae8b29521c3bc525629f101228a20694355604e3688800196e018002f0500200e8033883c03102340277a703300011730782c4302c24dc06eb42a61aa9aa91c207981e1512546c0b0d44019008a15b917e3499a1079b8d4c3d8436098311044c3a076c51841ce9e048494391669c00840d5a80560009c6c0171334451ad5218b9f5a3542956f94a302254464ec428a020d7305701b832cdd3af1a89e8977054ae32c978718dcd807c00dad0c0169f0018a803e21645001de291a301b50918c174a947ae610d24026961303089a888675f8458283992adcd84103850b8009ab22afc5186a0c4003316195080170060f058010c00161200dc06eb40016aac09c6ccc20132cd1a4186d23c425c9bf6681b9f303c38078014958a00f8800122801440d2801110196ec0bc14009d33883d8811a9de9c0cc01460ea58a04a22083160debe82291b623159355604e360200dbe36b432d3e18a9f10b228108b983c1621816126e0375ad402b0004e36001de292b14f88091451034a1a888675f8458283992adcd810201aab0271b010204001

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def bundle_71_7 : @CertifiedMatrix case_71_7 prime71 :=
  @checkedMatrix case_71_7 prime71 grid_71_7 digits_71_7 (by decide) (by decide) (by decide)
    sample71 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def ref_7_0 : Reference := ⟨refSeq0, ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private def validated_7_0 : {r : Reference // r.valid 7 (-24) grid_71_7} :=
  ⟨ref_7_0, ⟨XiongPacked.refCheck_sound (by decide +kernel),XiongPacked.jets_sound _ _ _ 0x17b72ea40a13cb0e388030c3582b4bac3464e3f3c654b804fc9b68899340124833b2059ab7620dd877c14b96063478b6e240415b0d63500f98136110a156918ca06eb1d167289288047c292450c00e6eb4da94cea11842818b68c814935c161450c387c56ac54137699c861cce08876ad52b22819bb6a48ebf0d188ab7895d212aa991e5c1888a3710b0b1055a2a54403b36b0400074021aa0c25a1f30a00223e4d30d7294fc63e94cbd1419f9e64c199c530983a6eb538202c011388b0b133c80d9026b60981c100274cb171d0415f2034b2013002563686b980a4e5c00026300001f195ae84a0c8a52461c654d4ebc24b111702e9e8a4eac4107eb10103e48c380001380180158500986ae86794b5304d64112e49120a39a2e7a5569b0b08b122a3802c14040005e0000c86a499418a4000009c9805c5d8918cfa2ae0084338144962a2278f2566bc00d0000080000000000017a70c1002b6acc0000004000000000002000000000001000000000000000000000 (by decide +kernel) (by decide +kernel),by decide +kernel⟩⟩

def refs_7 : List Reference := [ref_7_0]

theorem allValid_7 (r : Reference) (h : r ∈ refs_7) : r.valid 7 (-24) grid_71_7 := by
  simp only [refs_7,List.mem_cons,List.mem_nil_iff,or_false] at h
  subst r
  exact validated_7_0.property

def grid_71_8 : Grid := expandGrid 0x28708a780e30702e1e364e4002166482243c402a481e525458884a7846166082147ccc38f028b59a29784961712961f0d8b8d04442b3e3350126246566a180a7a560c1d1898f160197101800881c039ba1331e3f011c44271862688c3a103a4a485c4c4d0c44fc809118350cf40d6041e94001b2220a11f148b9a0805120c9794851d0680919e04a28306221b9708991b971b949b1e8f910e8584968496a34210444005091a0c13374329132f25063f122f372c01440920260e086436784c284c7a82822050348818d90c04ada809985918530023446463438066c1e5634083a5ed40a20f039c1f2c20140a030c0d3721300a1e422e2b2b01172339421932093801291233041d30361335070f1b291608783a0e5a04763408f0d0d11454dcf0dcd4ed0ce0443c64f910849834249500c42cacfd18b91108448ce07c6d0498d4f8c07019c22810bc136003641041e1641132115293e0a44103b1a4158220c00440c3e0e86421a383c39191908d428621038c0e0003bf232526124e2c425c36364e285c6c0676102a645c5a165a88165a32047c3210a8a114903c88b1040408d8e88c1060f0502000e96142927392e181a43126c665a8c000e004e50320632425e4872fc6c407004dca0fc28f8283428f90c10d461e15011b9d069f8f8f869a0a9d152307971b19059c97031d998b139406859f09232215861a13821d099e081a0bb420002a0f1b2c15061f44061f230d270d1b37283c25282d0c2e880c061048269c6c68350480803044449870305221aa311009198041312968a15b0072a1c26706cdc8cd1907200085062001030ca3191a868b018e88959f19061822168a9318a0228820a184088895159e111087a18f14a10285138a9b811c9b9594120e460d053b34031a62447c684acc14fc2c48aca09072306829d9a018d31223e3425660a7e162456504839183414ecd00c698911f1a12b3053f0b12

private def digits_71_8 : ℕ := 0xcc021000491600490af0e847bb0201b958ae030674e04ba7219d345229e0164c4b212e717ab4a3603452f15af251178c6420aae1f0ddc17c00309644e32e0039680020d7151cd84230ec8e82880ce124d09ec212dc1425e0df801800e012801dc10111280348989600bc017849cd8f420e0906e6c23d8914b91040d3048cc90b1324cca18cea21354f21a910ec39316891205a8df0c068203f22d92875c646360e216c36e6c71b703d623250d09646913368cb4c3f34889305420d2274001004cb8e0084b1c00568000c745d49600bc18080017ba7ed8013246138078f864225000022054a1e6270298066860e6a38d2f120d22248f59960f194221e75a35303d63f87001b00ccd081245940b82311b982c5a3a7c9d9452078984310110436a91a3302852b28d590386ee030370879510006806d0438064980325c00331164800700840060e1c00a44c801564b579000b430b6af41375078fa1105c7c61cb581f889caab6a6623d141c7a8268a11280018bf5235fb278a4e385aa401e1eac7416098d446c8109a0a689b674f800c007092700f1a8088b40343ee5d0026023252e01a874a01d303cb8400162c48e2c54c2b36d933476cc30234963230c8132f80045090870c956eb57ac265183a5cddc251e15938269a19074d148a78059312c84b9c5ead28d80d14bc56d804600b489e00ee10024880300eacf805601d043c016936801b2310b1780744949d7804789686c61572acc0c001d82e3a2d525388d394504468e64ba11b809072a763d42f4608da502055981d05fa18a3d0822661d2700e08198688630306109e7609cc55e9c78b0a992146e4da20663c92100bc38042007bb020003700562b8001833a00e04ba7218038361a1464d0149c84896c15e1a1867268b3f70d8c1222d5f2a6c753b04cfc61c0251dc18894d22625830650c5bab40b4a3b0058f433ea52b40ef90220298b96262d60c00ed79502020a80895d323648cae04ecb2414ad0282e7d32e8a69a027eb42053840a910cb8d1433188981009bb54a68ea232b8945407c8b70f1a2ae507589f2681d2e6ee128f0ac9c134d0c82d0c005b500f40026ea0f003e010882e007c61c016b03f1138078acdc4809a314051133b207033b7708d11406de1468bddbc88e54303285b465a61f9a444982a1069133420491674d00291401e0002c9896008401738bc02b4a3404068a5e2b00fc61c0251dc18894d2262588bf5050db02619ac452dd4971ef0f36786941b76721a57e921071c49d024cb8e4258e15a018e8ba92cbc1c05ee9fb62648c2778f8642250198042000922c0040d6d043b24cc9706622c9074218387148991564b579002f861c249de3588b5a1f72e89c64a5da874ae981e5c21d005c01bb84a0078500c9c00269a19000da32d2279dc22489807567d5ba087969368d918858bcaab6a6623d141c7a8268a11242bc3a11eec0806e562b80c19d3812e9c867e006003804a0077040444a00d22625800166840922cb430b6af41375078fa1105c7c61cb581f889db008c016987e00d2200498005420d2200e9a2914f00b2625909738bd5a51b01a2978ad53b1ea17a3046d28102acc0e82fd0c51e8413342049160201d2e6ee128f0ac9c134d0c8017e30e0128ee0c44a691312ccc021000491600da32d30fcd2224c15083488aab6a6623d141c7a8268a10102019a10248b010204001

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def bundle_71_8 : @CertifiedMatrix case_71_8 prime71 :=
  @checkedMatrix case_71_8 prime71 grid_71_8 digits_71_8 (by decide) (by decide) (by decide)
    sample71 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def grid_71_9 : Grid := expandGrid 0x521820845212222272726e3a723c4c44487446747620145c5c3c78481e503c2c28a4a05d1028e9d908b1ea2811f0b8808188a94332e12101c4c088218326e324c5e22844848c92958a9384a29f979ca28aa213043e2b422f442c007e4a3c0c58807a2e66bc389868d5190061004891b99190c06149a12082301139181120f8a0c21958a0ba21902a1180d17880e9216211a108aa10ba11617979a1c1a1c831a444632001c0e30141d2e3f3b32334206102a03013512203b224a8878501e268a7a142a3afccc509898682c2010886a19c9230000624887816248668262e125a4c4cb00822199822f251e23390b092f0d223e181537270e0c3f2e30111a1121140a3c2d03210b292b0a3e133933273524257e30583a580a1e6914a848a01ce4d0287518a06880ec6cd8ecb09804cc00bcf8d83c5118d858d00c409c70f44c0c9c0049b1c90a08c9ea035003f190832362809453126062a1c302340140c4a4652480e10880068241c342e1cc0f48cf9316019008889d28090b143588160654146a7066702e2e762e803e36365a7e3a287824345c501e7448e4846050a0704448405c5464d0bdc0d8392202e39042f1a0c241c3a3450620042508c8426048a843c78267e1098c02070590414c8d07854b8a4587064463151f979d07061581011c1a9aa31b8a9e9e0fa29f098e1e13010f85a0100e16211a0c87168f8d21a0811d980910443631280434342b371f3a2e351121151927050513121c2d722854767a520e38d478e0c8b4e10078387080f1f171b8d959487198f9f84a21917b5243a3b2a7208d0498909589049e1b87081d82209c838f211d11860c948b8c8e10058c051496010e97102014989a8b94a1a08e8d9c91858d20119d0d8580090a9d08158a233c14142a4e3c1c0a3e744860250c7854e840ac5119e0a0a15271e0e051f3a243012863c2a742056288cf05050a938f07028f9d121809431e

private def digits_71_9 : ℕ := 0x84040000538200de0a81e69a2354cde90088581086dc5110ab912e72502c330d03158ae162856043025f05fa720e061e42809b4303109b269833260386ae6eb5b9388ea2425709a9e265c90f10c0631845e0ac1a4d7ae8a710807c0130a1201a1400b8980842c0c0007db3d4c41a915100b466ac850c0ec57136cb4a0a18c22c51e5c44322b48313cfc691350184323159960c29b9812b56c454f602656a83288515f8b586882f66e5a356c81a94805993e74bd9a30a3cd9e844463614020002058c003500b001e4c0304ed84b700c9e00220153856b00110af61801e8618c8c980032c720101109d268a561bc8711e3e68d02331c14940229c400142d2377ce5d94111813d26860014e08322702e0908908ea068954990e38e9330705ae7ab8a39671842d4421e261708510569de9a6e0140068894000cf0030340179a1254029010002342b002d062801f4e94aa2004011f03149c316e8ac55868b820c0da3d56e1a0c584822832e59953c84a985025b887e2488b36ed33172c403e04844906c6492e4cd13423b05b0d728003e0099e050114e805cbc00a82903800a014235001fa9220104524fcf8010799bd18b4d8f3051b895cbe23a1ad0b3336b449814c151658c4d225239422586051042d6031808982b2e8960844b9c940b0cc340c562b858a15810c097c17ef803a00bdab40000380368c01834793007601b16520209d3800a8f5660d804475ca70b0cb9c7020d246ca18853e751ba7e3c31b850633676890c1371948b680cf2120604b222b4f22881802856c023f1619593363df392a9ce951aa04084e79d100855e8f342d09f7c61f8b66c8e245905bc100a07803401a2354cc03d004022100c084300dc5110ab803a78cdb01283458b4f0d78f68443244a601a8283839b2445e424669d804a85f261425a145c4e10b03006b04c3d6040469d91670129b3aa0db1261da8c3d1230b50cdba60115e0202019866e909c38a48e3f821df38528d29668a4e3280d80a97c2628d0c68c1718806c22ee9d9d508d92c1a241be0898dc546695ad720961f2b1131342a88216b018c044c159744b04100400f810114013862dd002a022ac3400b820c001b47aadc005cf5dc16050738382df1b565008c586cc2c08510be1c8de1982c16ad3ae1f3a5ecd1851e6cf422231b21800538244b803928002808661a06005404570b0028560400604be0bf0085f261425a145c4e10b030010b129149f6c311372719893721450e7aa98912ee43084ab0f9b38285402058c1a8058793609db096ec9e1154e15ac2215ec31e8618c8c9908080000a70401ba8688940678c0d2f3424aa9808d0ac5a0c51f4e94aa20281f26781629d5cbc541481c2a846a1fa922822927e7c8004201ac0620202200c15802e8960800f9d2f6ad0007368cc1a3c99db62ca609d38547ab306da0c584822832e59953c84ab782a079a688d5337a4022160421b714442ae4201f004c28480685002e260210b030000143000a7044011f03149c316e8ac55868b820c0da3d56e1f0074017b3460028f006cf008444636008973928161986818ac570b142b021812f82fd09030259115a791440c0142b6011f8b0cac9a1800538202008216b018c044c159744b040142f930a12d0a2e27085818084040000538200f9d2f668c28f367a11118d9a0c584822832e59953c84a8102010c0029c1010204001

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def bundle_71_9 : @CertifiedMatrix case_71_9 prime71 :=
  @checkedMatrix case_71_9 prime71 grid_71_9 digits_71_9 (by decide) (by decide) (by decide)
    sample71 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def grid_71_10 : Grid := expandGrid 0x202a0a863e42381206207040366c3c7a4606245e624a4c724e2c6a5084202460e08000acd45441aa19b94030d8c16831f1919071630311b344a406416607c14865872d47cf189396190fa016869b85981c192d33100e3e3a262e24288c887a4e2256646f0c3c684844c0850810dc3140a9f98048d9283100f1692898aa0a0881b10a009978a83121416920a8d97062303840e231d13a29b838e910b92a10918433401422d0720131a35313d290724420a2217400b010940300a5e243e70848c2262308064c010b4607498e455f1f0103003f101c48642c2a221c06788872648c1cf8d40140d2244300906040e21361c1f2f3d0f1203000b140015133a0905212c0d123413362c263d3d050b160c3e083a501e16726c048a3704d0ecfc7cfd0860f514d90500c078189c10d4040d086918b804ed1884e01c20b0c8d0f8a48c9ce17161507228892800d372e2e19442a14010d41390725082e233b3e5822685a4a5a5284544a50126274f448310438b9e929c189699bd442f233800005846884404247c041a0c744440481212201260645280401a26043cecb4c0e4cca86cd4809810a4f4157a3129f36103331190c183e383136064a106c444c746258600c7c820c76e0d4883d14489008a07450cc5cac08f514e4e230b878f1e021b07081a88a0210914921f9e049d891fa22116921b18188c199a8e1c8f04119b0200819d9f0d0a1a1f161b153a04093c221d052b0f1f3a0325330e3646330060620a245c3238b8a0d4f8fc48f0a0b4482db8414018b0b9f098e020c1a9d078084ba182f3c1c520b1485b168c9d8893151e160095828d829702219315131d1c1f94061d86931d21188d868f208210020f058f889a14991d120a02098e81061d0f8d1f0500b125232d411b466e8014522ab48cc1002068f828058929196a08da337400a29155a46608010347c1402c4948cb5046d19ba005148aad23304008

private def digits_71_10 : ℕ := 0x3402e0004c2000a51347654b45128c1202c5da1a02dc3ac2ad832b24d941862a8a096ed421204a562f50310b844b1bb5068209d60a9e207f0491a1e2da1e8c15e291694b9e601dbab2e14d372631387303d214502962f10bdd003a007af7001c4100741007e59da1011978d04243b330a4d00661c194509d715003168472098400025792540939374116a76c0998f3a9421016ad3910c7541d76c5142004a11f6a55f987295d0452a1c81426102348641031230c02085849e547180a7e0068062a080030e19008ac80201d11c0900a550070011348c380186aec38070c45a5308803a0a81d3f26a98af1c246936ab059c7e8c6a85228e278305b8352249406a3101b50c438b6235701308123f4a3480235111a67e9d40b64f86ac24b600932244965e85a347edcd3e6718d0d84a14c46000100644128038500021e0130b762c00000b801e430c00582380281e85fa100955288cc83073a38f14044d42606a86080a5198b7cbc033522cb042111f2c7ea079c70252122c687934304a1410e0aab0e7d81d76d603f56bcbb57ce401d003c41e00283803a9003158b128082012411400c9f5400eae5608c006c3ca2e2e0de240afa1942a50c9688995b46e1471e1cf0bb86485411290c41a28bd43c60cc7c2300410012b0bc60cac93650618aa2825bb5084812958bd40c420c00900317b50008b80121403f0a05b800a0232d840228a6200d813a305000c3091e5061a434a59a1880494b212b87985c1c90d8274f00686cc873ca141e768191038c07a98118e11171094660a87a90a6d7bb691948c47022af6210141380c9ba5c9a0117854f243f141a3022c80102914a200d1d802a00b45128c0020080b1700d0d0100dc3ac2ad80275444eb37700b9b5c8c6066051a2a24ecf937260e0942392aa541630148e8e8f5ee1c413a09f967684a8a2c5140d6ce61b066a442624799a61b156b518a46a9642529f2cd13a4020188f6c2862f1288fbd407da8934498a25e342261c3d48f8a2d99c3e99a8b30102bc8c24ba4420413e32d969906a04922c3602e1608e4108a4605570de30663e1180208009585e325540144600c80060e747003c00a022601426060150c1014a005109d1b08eca0a8c1ca302b08b087461da168a8a1548683032409ec188f818918601042c24f2a38c050d5c04c200cac0126c0140030c551400240376a1001204a402c5ea062100e8e8f5ee1c413a09f96768522348e01a70e15ba968bd30f6ca1c060498db74e722232834b8350fdf8d62a081870ca2b2403a23812a553844d230e30d5d8770c45a530886805c000984001802644129c28087a616ec5805c790c30b047281e85fa102e4e8f10785073a918ac58960a48228c9f547572b0461e00600198f8400c01000800012b0bc6000c48c5ed41171215f8502dc2c65b0a28a626c09d182998b7cbc033522cb042111f2944d1d952d144a30480b1768680b70eb0ab67400e801ebdc00710401d0401f9676840011ab809840955288cc83073a38f14044d42606a86080a50180120061804002160024f00547180a00195926ca0c3154504b76a1090252b17a8188481c603d4c08c7088b884a330543d48536bdd8d5c04c200201e30663e1180208009585e30174747af70e209d04fcb3b423402e0004c20000c48c3008216127951c602998b7cbc033522cb042111f0102006ae02610010204001

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def bundle_71_10 : @CertifiedMatrix case_71_10 prime71 :=
  @checkedMatrix case_71_10 prime71 grid_71_10 digits_71_10 (by decide) (by decide) (by decide)
    sample71 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def grid_71_11 : Grid := expandGrid 0x2c2a780c86080c782c081e70624a320a8c18062a4c564e72607244140e5e4a671488888c1cb8384861221008e02159e8b0881bf082c0d0d6e84280844865c4a402c671060d5e0d800282198b911f849f00200107113508285c1460088c5e805e620e4020a8741c482d10540d0080387011c211a8c92088c981ca08003801d9c221a9a81089d8e979d0a830c009906231f898e8d02a1899821802193810b011906033d1d260705312805122c30461d413a310d43143741157e34801c1a8a642e6678161a50f4ecf800684ca455c90161793b2253d06341c425e06065a4e40767a6e543521b2194c51a211b1229311d462c220e18451005221c423b1b080b03210d0d0218333c0f0b252f0b09241d0b420e2438802e34766a1c64f1141430d85c2008710cfc28b864b43ca488d45020c8b87c9c251824c8d0bcf8a4bc6090bcc8bd49694208e8a11c225313f2622290707151d28330d1d261039060b4e3e7c5416327a686e0c3c766a16949d1828ad71f9a13129886b2132d3f2c42625a5c380a0a380c6042406a1644704c564c1c44147e2a748636849c4c842490400080706c3c4cc4b8b439a228820391f4145290e430f3652700c044e0e2c82241a5230402c541b18807484a4d8dc18f400811518ec283c3c7df918a8810978d07089e9e84a18a95019e81011a1017899607140594998f221f8207038a9e11071c02100a8888ac28050c2a030c13292e011a0c1d063a1f0844311211302d2c6a6e3a881e667a64505c74b4ed08410c490df1583960a2007838b1d818413979b07bd3e3625665084f4d9c92130f0382979f1a81141b89a080820893810b010c9388a10c86140d9c83140c1817a08b041001940c12160e198c9d9b9d19a3011818801a1515a8330e220c39480c7a408468c80d00008800d0a8ad4198711061ca4063d204234640680004400685456a0cc388830e52031e90211a3203400022

private def digits_71_11 : ℕ := 0xb802d0004038002d02432fe01558818142c12213364168f80801391ab8f1f82e171954c8940104443306514c640e0688281dc2912b5b8400a103340c0d306d04b08505df8a221178736f0b063aa40ab3715b1242b15c63ac4e008a00e38160101e00304007a711a70019e236e45e2018e9a8488f840075192040e5833768c622e5b147250c94d3a244861806f61833659e03884170502303951a4891e3318a93084102a7a28342366d98168dc11a7a4cf064e5803a4a61920564d8a73200380347900032d510058a40057475a2900c158086018ac88c403f6e815008af924102240082ed0a926a4951870c4e0a710c9c4686868d8a69ac36afa28462f4f8478499bc7ead59c2ab968100e19961898fad48b148624d61bb3f09024763e120004821d6cbce834504e1c88d810e76505b0720198086e55001cd40310600aac343403400b402626d401515040322c3419400ae21f0701fa58c1c38c188cdb75cac5816a393222a18c8f6c2520c16b1e0a4098a0f68cc83b6e34e1636f219402ac2881878d8c1084b3d38ad6ab6c6c0450071dc0004158018a00013111e005c0079d1a00caa2400c9760b5a80030d50442cd2b3484102464805c154ac2c6565ca877afcd898ad82200ec07377e0d69f331061d523d8c48a3838304e46ae3c7e0b85c65532250041110cc1945218027005888d00a4b8064d803a809d7802001e3580017b28c00d1e783cd8004746c03c7c21c6eec6a44301dba8a14bbc6a04d09322d12474403c06a921330c018384e256302019cc5507599422bdb161a74dbd567df828c29cb1643540b5478c9b3cf0597883d4bc326d29400304247ccc5a00090c807e0201558800300050b04011099b004168f808003f0a60016668e28538d0b3d44d40a01ec4a373645732407c8ab26ad32e6c7229c702d01e1821e9c469e0194c6433c50248942889a9d429091184844b780ed696328d28b1a216c60201d9566fa2066088f106d15eae86adb1546a161f8291e415ca4ec163140a7582053f189dc255cecb957a0c8aa484193a74d19ac129039c182c325645cf998830ea91ec62451c1c1ab8800f83010003f4b183800e0060c4600db75c0158b02d47003e3ca8542cd30b606593366c0344589d8c616c5c2d408c0b44288c1a24c03272c01d2530c902b26c53ae5a0403804e400d5c00f003f05c2e006402a64480401044008660ca29007229c702d01e1821e9c469ce2446d8c3c560108d18b46c6667863708a049a841043f6908c227f10c8734790196a896290ae8eb452c15c362b22317edd02a8af924102257005a000807001cb386e550e6ac419558686b45a989b52a2a0b22c34194026e29c770082b18a009888f170f3a34caa2464bb05ad4f80320220c3a0148f00c62008a383830019396223549764d9d404ebc83c6b017b28c68f3c1e6d3222a18c8f6c2520c16b1e0b4090cbf80556206050b04884cd905a3e020380228038e0580407800c1001e9c469c0015cb408070ae21f0701fa58c1c38c188cdb75cac5816a383004e00b00740129800c9000564d8a70009c8d5c78fc170b8caa644a008222198328a5c2712b18100ce62a83acca115ed8b0d3a6deae5a040380200f998830ea91ec62451c1c1813914e381680f0c10f4e234eb802d0004038001939600e92986481593629d3222a18c8f6c2520c16b1e01020172d0201c010204001

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def bundle_71_11 : @CertifiedMatrix case_71_11 prime71 :=
  @checkedMatrix case_71_11 prime71 grid_71_11 digits_71_11 (by decide) (by decide) (by decide)
    sample71 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def grid_71_12 : Grid := expandGrid 0x58466a3e704c8c1c3c2208444a8882444e5a446c4c303e38481e00103a4a7480445875107cfc688140e10a20c1d1d83939c0b26342b141b0802440260020e202202806c889980d949c1c208d119b1721091b1303283039163c0a44708688608a422e42405480348c28e4347c70d23191610a30f8b141a8712928c05110f178c1e17181a1583810715170a9b9e051b9b21859891a006201a988d14120013233b1b382416300d0a18260c203f3c362c3f0306410c0b3d014530845a507434382486027458583cb494b91498f0b4c8a082115bb011b168a447270401e123614123c3e7c420178495b7263b152912263f272e3303460b1628303d463e18230f012e43040a250541113c0030082e0a11082f14884c306a2e362a7804d0f42c20f0f11834e8751418b020101c281028fc7480740d183d1824102854e064a8f464e4044d61a959d03861ea1012a1836310a1e361c36350a40121204141e3f500626344c86088a243e8472803a25050c203c5198693870a180d222d34227a0474146e768880427a0a844c443c7242227e12061a524208844468c5183504b0f8c910bc8018dcccf001a941321961e2724342f0520253a3c4a568c4a5c68486a3c4e5e38005c5e9c74c908a47cb844e034444008dc54c0747218a929d1d02068b20200587071b0fa018879f9d9a0d930f9f0511a1a00e880521a3168c92198d9d81a20e988ac116083d2d381f183403003b060e080d4102040f4317271e321674327a08547e94ccbc4000bd0c591450e15160b199c0a908195039a0d9d9a8082372d0a1786262c900068b12071a07090c99a28e1e8c088822989e8e11878f1486008d819e209304949082a181a0891c9e9a98988c0306078a8c8f2102929c0ba31800091e002e1e040f3e7a10007c4aa4dcfc851118c00048f00170f02079f3d08003e25526e7e42888c6000247800b878103cf9e84001f12a9373f2144

private def digits_71_12 : ℕ := 0xec02900049ab00d1b1030c913462598c246813ad1871b1010dcf9e1ef1717103541706b11a9369ca4654f491588aa10453007be82856117101d075ed5ebd2cbc3923c395c51865e076285404405d7c14d008ad0a192b42e64600740231c180109d0069e808aea297011210e12e8c2e0a1c2a830b54bc8cde3303aea2461ea552b5ca5d44522db4556b8aa426594375ad072a7c69c176e308013c657014a905ae803dfc1009912b220088c222909d7225c06670082466dd42a6c80c8d1a00a80642208076e89000ee800a86ac4b100f2200280032a789401858798803451e905238042530128582fd73a425c6a42ed8b004ab1b3184d0e0100bdb077465eb5584571a76250287ced48126ac5421c5508c1414ab8167e3092d0d2896a64c0804b938664a0a9a625cead2cddd03170d2463e007802e9c1007e740296801c05104000e00a4030641402538e80453d08e050090e163494ec54859b873e5cdb8800d39c14747303eedb9670b853769160451261111464440b56c63212490d846a0481668a9e1a74161c528520c3842c03a0118a970025e803480012845c600140130014018053800fb32911f0082b0a0c341c8ac88b00aa787df1788a4510580932210b14925e308060ce9ebc2ab5c92706052414b54ac52f02c03e787bc5c5c40d505c1ac46a4da7291953d2418033010100300b5f8050b003b464c20086013841e006300e00cb968281803f007b25c5e1c56249d2a72a550e2ea5297049528a1c9478e7501cc34cbceb16485810550503c0a3c01b3c0e0ab18e1a8d10795941aa49ad56ad30e8609c2b72e0d46242dc1d8510fbb2501314408d4007e35a360040c006401134625803101091a0009d68c0071b1010dc046784e02740c099b2302010141d5a06c1c940800dd282a84fb680b092c7c31d46383109d34f62ba8a5d527541d485262150d4079842181d89d7aa9a355e800c1744830a4285a3302004b60e390a53091f068cbde8f5468184883121d52c9c235215a2b10a11bb5b162371acd48e3440b1f769dc2364614370ac85be5c813046e8073d82d8938302920a5aa562978160243800b1a009401d8a90b006e0039f2e00db880001a73828e8056c01a22e8140f54152af28a80011cac3a60c21b20700483a8a9118b2ab833380412336ea153640646bb52049ab3e7800f78017002e206a8005c003588c029369c0148ca9e920031d46383109d34f62ba8a5ca0f72e4d852685f056ec9fc46ab81b942781b97a5c21303149a9805069564220bb74483ba150d58962f22140ca9e2530b0f313451e905239d8052000935600f8f2e9c13f3aa5a380a2080e52c19054a71d453d08e05022dd462a5c4bd34809422e305260029805387d99488f89007000c0a480052d00a560052f02c000199c0400d6bf50b1da326121a7083c6300e65cb4140c7303eedb9670b853769160346c40c3244d189663091a04eb461c6c404371801d008c70600427401a7a022ba8a5c00176a40935690e163494ec54859b873e5cdb8800d39c1474300660201048019b700a15006c80c8d007cf0f78b8b881aa0b83588d49b4e5232a7a4882a8281e051e00d9e070558c70d46883caca3b52049ab0200938302920a5aa5629781600118ea31c1884e9a7b15d452eec02900049ab00199c020919b750a9b2032347303eedb9670b853769160010201da9024d5810204001

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def bundle_71_12 : @CertifiedMatrix case_71_12 prime71 :=
  @checkedMatrix case_71_12 prime71 grid_71_12 digits_71_12 (by decide) (by decide) (by decide)
    sample71 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def grid_71_13 : Grid := expandGrid 0x5230066c482666365a64608c720a541c0a2c04042c548602082c6a626a422c207880404498cc4911f9b1b8e1e1d1e16820092392d302c235a2e2c0e0646247a2a4e344ce0f42a2818d0f901d099f1709229a122f440f3f0e1c1620408c5a3e481e288a50dced10aca8a48c14d50ce21961d00168684a1120580189380a007939c89880b171d0d959c9f1e1b858d071e8596121715132192220b9a9b87061f09464420173c291d24272f2a2d33093b371f2e43233b450201863e0c183460405e6e867444a4f8903070b488d0c5ea1a18898b22a328832065274721c6c0212121800e4692a2161bbb051306331608402116053b3b082b2303111b324224000639000d0313072e403b1a2c202e102414222f108c4c0058164008f42d105c2cc4f42c4054a090c4ec6cb07844f4490030a4904cc919183c982cfc38b8c0e42ce0a499207989686870b24032c0837261634321c0e3b0023060e3f0c18287e4a665c0e3c44001e760c2e0e7d14f8fcf8d430801969e008f8629322e361c808a4c6a82002874384e5a04302e1240727a0c185a5a1e12086e78348c38a8c504a51021088494cc243920512202319024631090a11342e02624260821c784c245e2a7c3400727088ecc4ccc0010414f0e08c800c5034385005d8e9a9a9708038f10041e9290a09f1e15821c088f859e961e9a9f9d05201683011c8b8810858b858207878b110a051d0c12421403182f2316371c31072f450722164225441276562c84047e0c74b910b0f8a908a49448e848d99068a1396829a078e1608a2151d8e410744645280b909688168c9281078c94a08907881b999e1c9194939189041e969421839b840490a0998a9817881d1a188c97200f0783079f9f161383988a1d9da31414343425452e6a1208405c5e90190ce4c0eced18a0a1a1a12a297350904202e2f480c86726076768c5050d0d09514b9a8482101717a406433930

private def digits_71_13 : ℕ := 0x880190004c2300c4ac588c1082525c01e464e0312a344295e3c541761a2385e0d9390ca869d148d22d505953762802b23a3cf1254c072146150358800a3906b9d0332b5b910a0588624d0d426095c260889ba67a49b12768df80320188a6201f3700d12805aa0e200021c2b4e58007629c3912eb892c64a463160adea1584e1266ae9e9f03042258c29d9c626182e5e6868c82d9f8b1089d9e50cd4327698a8436589aa765088a0429aa12c20f8e5c746ac08160a570b870778896927401f008cfc78012d8600282001d86550a200cd980840173e1af004378ad58060503852f04011702112514c40407a746c22e2e02a4cd63362309e2270114448309e216cadc3c741443e3c88c81308db1a7ef523d7ab5432461061e8a1192e5f01bbd7a9513e5ecd29f205508520a4d8c0e085a412017002cbdc80801401316010b164b803f006402376c800256ac01816b04880010434171a0b636a0a1056514293800a3f72c108372a5cbb0ab882d66ed88c166432572ad7c180cd892370113b34581337404db40e288ad6e1d6ac6ef801900c48ad002c60068b804620906002a007848c0231a26006b67ef1000701c9060ce8401641c9b12cfd5a56611ba9066c78b0e85c8310d902c8d0dec12d04baa005c3c21a249a47449b3f1505d8688e178364e432a1a7452348b541654b00040014a9500d21801cf80374ae8400660223e5001ca342018bb20702001441d9c88e071f330139d66756266b0592a167483c20c44b55e1633132d1dc316f8f248aa8ab3228428532c451f0a0ce8b531231d522524105017b16e2dd0c761d08731085a1408d7a47cd4b366690787448189501162006001082525c0000079193010189500344295e3c0053a0401d3ae82026464298221deb31d090c14e0008e764d03c6cc88137cfccb114c5f3768956a83880bad88e1c2b265108b16806c17e580955820fa5725d7b9069ce2264a1202020184062411085a4d141766828f2cba2ad388e21f6a8c80778504a072161b07211b38501043286097b93835a286ed872d61153b35cdc33f5b089375c2d5002e1e10d124d23a24d9f841001a0b01180416c6d400280082b280142938000147ee580072dd7c63875c2f0e8c4a60a10f8d0cf214313052230e8018282d0a3003096040b052b85c383bc44b49223204c23150403b0c0220070bc1b200e4006543401d148c0245aa0b2a00fccb114c5f3768956a83880f3b5c5c20c01001a51eb46915f100461d16190541903280c5d815685d3e8cfc7896c30a083b0caa144cd9c25cf86bc86f15ab60503852f05100320009846004ae2cbdcc00a4c5a162c973f328ddb204ad59816b048802f8cb122b458c68ba3104830a8f091a31a2635b3f78815000000b878400689004d2007449b3f00b02052a55a431cf9ba574219c47ca1ca342c5d90381108372a5cbb0ab882d66ed8b12b162304209497007919380c4a8d10a578f7e00c8062298807cdc0344a016a8388000144640984610434171a0b636a0a1056514293800a3f72c160008002c14a01c2e00383807889692002a0bb0d11c2f06c9c865434e8a46916a82ca9245545599142142996228f8506745a98918ea23204c2302015002e1e10d124d23a24d9f817e6588a62f9bb44ab541c40880190004c2300b02058295c2e1c1de225a4908372a5cbb0ab882d66ed881020111902611810204001

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def bundle_71_13 : @CertifiedMatrix case_71_13 prime71 :=
  @checkedMatrix case_71_13 prime71 grid_71_13 digits_71_13 (by decide) (by decide) (by decide)
    sample71 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def grid_71_14 : Grid := expandGrid 0x207e46786c20525a181642527434408c127c38103a0c16384c5462481e2e6a3a74601cd824cc69a828c188095128f981500191815414605327284560420620a8032644d143c20c8f93119d1d0f918f2312402003390b19397c184e7252047876721020603c04c008f478ccacf8e881919099a150c09a284071f15190e09090b1ca00495a20f0d9414048291a123051d9498019b1ba01a8a9392820d061487313c2e2e36433d3405310e4644354337070a280a14153d223d320e8670463478680a3a5e02b0dce4b0d4b818c5085838b051a3312372c4c5678447a7e844284681c42887448b0a81c62c1c211311171f362e3e4229222e390228102d3f113c201a423b1037203639181d16221e3b402c2a4088686a623070405c8cc0fc6c05082008f4f500710854a5148800b404a874585510080d18e90cc42914e4509834ecfc304929e858001021b2b180e40371540321f142b3d07350c270912211852025440240646480a50023450504074f8617128f9b118704c620082d0430103c0e242a2a2a6a30785e1a8474744a7e6e4824641a2c5e161844e8a090e43800886894e44c8428bc645840d95a50a16222b2843213839246888260a74506682467a462e641842382448601424682c28a8550c2060e8ac2c24401041d220f198d011d93039e050f91919b8c0f850f040a8109828b96931d16929f1d8a840522808592110322a80b0b2a45252b0f2a0339413b3418340700221709110a15163e405a045e7262b06420a890bca44c2c78b590f9d981a9b13141e92a183068b0c0336211a45721c3ed4e9c05931a819d06948a8b221a0e08169585128e1793949d8f022091048f09080ca186929b809e05181e82908a9a0c151210821f14981511119d210042393419192a3c821886507e589c14acc08ce9080211c9a0c8c951e410c43283f2c4e0a56604674840108e4d06464a8f208621941f9627052b30

private def digits_71_14 : ℕ := 0x580200004fbc00d5ea666403bf70ad38342ac1315efda1506fc14066d5f8f5e3953519151b78c5c29f74680bd3c191930cfd11672a5fba80b828b788df242ae9504840e105069111b5025b10103532e7411e9f50b02b32698380160169a1801415005e0802e44dc2002d7b01e9dd234e99d2b0ea5040105d4418a7078060581891c5948b22797c6688ce2e7668b2a06e11a462fcf98406e002824493012a192f76dcc057eeda1c02f803762987868cb4f96805de9c39012bf4d042a25600f8024ac38062b54003e40034651204100d48802e0142e7080019265d70034049332e8c015640c0446604da086e47114851ca4006070f6a6cc9130419ad620c6ba22bcb275c4c89e76590013ef08b656b019542dde19210daa88268d314245ea100e103130e80a836b899c36005438ae95a11e01f800c9a10073080161801d1b847400400800334e7c03e5e300063f0090a008409988ae33e160c4961718a083a380131000702450dc2b1a79db2271510c500c42d887e08f122968a74a55024268ac23c2919788ea117284432d6e1800b00b5220002d3002e8001b2c9098030002056a01f0c320069c0ca8d0076b18a784d0e171040da514651c0050d2b1784170c423db0c763931244ec00a7e308a4301d917444cb1f2d14f9c05019b57e3d78e54d464546de3170a7dd1a0258040005cdc000346804af804314e60005e003c48c01dac7600c0a8c91f0004419bf7e3c44420390c444dd746780960e5200eb67b09da34890626181c30e62e8e2c00e46355c98c85844c7410711f97300883f2d0432a46f038e76509a07229a0c421580734c09138cc06050638b99022dabd009998020003bf70ac027000d0ab00098af00fda1506fc03a6a7d213784c4264294bb0565c72c78c0e253cf4ea506dc8a648a1505681c5ad34314152f04b913709c2508122453015f8f12fccb87420705526d8bc41009204631c9328c073a02001ad2209089565112a78bca96507912c80ad7c37c8db3338fe04652891833109a3e1b00c9c8854a2228bd03d36f52aa14944163d0843d641d2af16d12180ec8ba22658f968a7ce210200cc400ac0467c2c1801200b0b8c00a083a0070026200008d180ad46f07436c9d989569572e44f98384ac438242d4f452909f250464b402ef4e1c8095fa682151164004fbc05000336a01f801ebc72a00d400c8a8c0378c5c0053ee8d01001c5ad34314152f04b913709d2b7ec97061a6113a3e1a1230efd82b04450ba267589b66785b26e9959f24ac3b15aa0f9068ca24082d489750b9c20324cbae34049332e8cb00400009f78007bf0c9a139845863a3708e8440cd39f7cbc6063f0090a02185ad48805a62e80d96484cc040ad5f0c3234e06546920030003b22e011130058f802d14f9c005a017370068d4afa18a73017878919dac766054648f8702450dc2b1a79db227151357a999900efdc2b4e0d0ab04c57bf68541bf0e005805a6860050540178200b9137080012c8009f788409988ae33e160c4961718a083a380131000b008000bbd3800e400095f804d042a2000a0336afc7af1ca9a8c8a8dbc62e14fba34056007231aae4c642c2263a08388fcb980441f964004fbc02012180ec8ba22658f968a7ce010e2d69a18a0a97825c89b84580200004fbc005a0177a70e404afd3410a88702450dc2b1a79db227151010200b20027de010204001

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def bundle_71_14 : @CertifiedMatrix case_71_14 prime71 :=
  @checkedMatrix case_71_14 prime71 grid_71_14 digits_71_14 (by decide) (by decide) (by decide)
    sample71 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def grid_71_15 : Grid := expandGrid 0x301a56562054105270063a4c68644c307678525e266a2402568a8a54220c5473043c10140cdcc55a1041d9b03a10d9984030c1214020d0c5c76624064245a1a8c523908f43c695879d9a98881b060e9a1823022a3043132536763c322c3c54502226740aac88b50c801078ad0c68d1c168582198b0a0ca28c09200c150785068d1d1897029f1a0b94858d0b15871e21201c0b8392160a201513871d9b9812212f32253e250d10313e182514072b103a1f393d39371e241b84320232543460521a6e6a002c741918ccf4c4a0b5a1a879d8caa1a384c5c586a2a1e502446867876428c8418195a18c350a141215082f380c1a19293b1d3532411109052837393203203c321a3d42182607291d034604292900622e5e5248842e901c042c60949c3895010004f42c2474ec0910a8c83cacc8e829011820dcac102c30690518e49cd1e1587950d1a1901061c013109061746461c0518273d0f2405250466282e3a3a180a0a6c6a24726e0e900c10d48929d060c93a08fb52118293528524e067c068a2e468a262e32361600020002640e844e180a301aec14c0b038cc14f4a42898dc44c004b5392a18c87271407113e023f3e313e1666344a40120e68387c5c7a345c3a2cd1007034909084789828f864082838b88859597a0230d029119888d0b1888878b0d8f1a1891121416810f92a09716900594221a01028a221d05159b11063306381d01343d2d30080a3b321820332519352c1b451f3f3434541036300662b0346c08b8cca004e8d8f180020002199930222110e218f1d030a3f3d0a15781c8adc80fa2a10214230f950396211116980a9722a20c80010b8d0718a19b818b8608989104a29f1f8c908e95811414a01711a31906a010810d0d8b05898abb3f1c2b45358c625a4c5e34b0e0c45914582c4c55d9f8e15a29ac6312d262f1a5870622c8a2c16262aecfc70ad14d63189693178d2c38311645

private def digits_71_15 : ℕ := 0xe003c00046b100fa30868ad10144895948c64805171570186657074cae0b77a18dbe1e9dd853c7a3436714320621c7ae84bdb0b1c14d00309a0bd721d401169ca065c8222738d500466f87a84ca8ba734152414c11c1f68349806e001970601a80009d30060fd815000dc421c9863e32909c50c41e100e38cc210d99c33504fba20e070d1044b81646d43e6880abf10e940902b008a1070295330879e14605941609c3812b57090ab52941519a118851ca124a561544e521662e61026c00200542510042a9900788001006f8601001c9004e01c822e9004214a9a003509e34511000a3719dad63155c422d882a88c8a0e2ad4536246472b64f5ba04a955bc047939b32395b574e1e011ac50972475929308812e76ee094700c99e242c6b6020d2c08220f1b5e5959c2eed3ba24d5c193c022000a64f0044a0041120199c8a7802400f003f0c680077024027384de9200722360075a27430048d82b12990ebc919471a23246b5944767418208359c63eb56224458b236d141b402516b801104168629aa760f883060614454648037000d1b901098004e4c032602cd8006016ac5800d084c013ad18a9f8086b15ac805d28e1088a9f4a3c14468b919568d4fbc48ddc8a7d01299360d8b2863520e721a21d3e7a0a6710c99c5c1d32b82dde8636f87a77614f1e8d0d9c50c8401200a5a97006998048e000f42dd1001e01b1d0201ba246018295104c805cd932982ddb007801cb66815ab55c80c9a4ee6012250102054ad7860c2d9a048859828c3a18730814445cc83ae38d58276e04c237a65eba5aee3465e01ea35f147be10997a84c352443aba29b23115196c6df460021a005601101448802b0052319004028b011570186640020ce5a981f00a8938654b7564c2b4187953f1cc012480f86b16e35041364db832e0da804e9983f605519e7ee0e910670fac740c51a0efc5444419993166d39722d419c324614602022bb30e0718543c91404751a1885dc3a602522d46bcb427e5d3a66e6ceac5b014433448a3a2af8d2358490b442f52265cbd9ba3a654050478abd2c387390d10e9f3d05338864ce1c8801b0000740344e8600012006c158012990e01792328e30088f52a36e3d6b63e955b1246811b0ee0f0b36396348b09b905e248955a7109252b0aa27290b31730813878046b15c1c02656020806ef431b00f800f4eec0053c7804686ce286004db832e0da804e9983f6054c9d109603f48c9b104a7c3258b0449818bc81a6e58b2d8af84ac7a19b04542512154c9e20200df0c021c9277208ba484295343509e345111c00780008d6200f440a64f2251044b33914f2478fc31a0ee04a7384de920249b8346e61304e4d930166c1ad58b0d084c9d68c54fc70072003443a00f9e0105300710c99c00849296a5cd3348e07a16e887b63a05ba246c14a8826623246b5944767418208359be8c21a2b4405122565231920145c55c061992601b80065c1806a000274c0183f605400170f008d62722360075a27430048d82b12990ebc919471908024014ac2a011390090b0062e610200b83a65705bbd0c6df0f4eec29e3d1a1b38a181461d0c39840a222e641d71c6ac13b702611b878046b102007390d10e9f3d05338864ce0126dc19706d40274cc1fb02ae003c00046b10084929585513948598b9840a23246b5944767418208359810201c3c02358810204001

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def bundle_71_15 : @CertifiedMatrix case_71_15 prime71 :=
  @checkedMatrix case_71_15 prime71 grid_71_15 digits_71_15 (by decide) (by decide) (by decide)
    sample71 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def grid_71_16 : Grid := expandGrid 0x506e34363050663a2840763018165a72441a4e0e160c608a188a326c40040a32a114a45420651540812910796911d8a9c0918a9043e233210387418603e0844344a0c849cc48088a9f91889a968a018b939c1110201f12287a0a025066326456544470427c50a4ec040c8d18644c115839415828b9d88970416170d8616939b131a07899b8d0498081e8d098a0f810414a011848c9501051187138c8f009c351b312f0207041006360844321c41141505030417382e37377a7e5c8a2e32187c1e262e66006ce4a4b4b008051099986a08d8a1b17106054202874660a8c58167016d0ac88e8984a2320a032833001c1344313e0246310a30000b081f42341314402f1807224303013b110f0335171f3f3b226234547668007af8c084203c5ce07c441c950850c5191804c00ca49c80b008f424f51819110cf428806000106c0088b8b130989900031193a10444628211a10150d081918310e331213161c325e48886a5c84560050180a003440bd10322831d9b218cc0193e30173c30863244502a025c500e5442465672262c0070063c2c2a828a561ce50830c4d828250084c09890dc44fe18123080b13120346330d15270354685a86625e74008a2e3c28300e222ed06488204c4440bc5c14f508e484cc244498085010d9007048589041588039805189d0f9f8c871f9b081e8d05128f8a9309a21b93960e13979f0f8f9b8405933c2f2e053400420f0828191e441632411e040f1f310e1518425076708a585ad07c2ce1181c5cf07c9c995868a84011418128908859a8992131591122e174642370cc148402810d9e84221500051f87009d188e1a1e821c94808092139f12a313929fa120170182978a848f968aa3028f85079a8d120014139023208593860641300e1f4666301c104840e4b8350519042c9c3032098070fa333180e082420725c1a828c82164e181904c0387d1998c07041210392e0d41

private def digits_71_16 : ℕ := 0x1c01e000469a0001c84469ce376ae07096a6c9031461c20327401136b1daf6211b8980dd98f8a4a12c249d88a366c8845e9588063186ad220c8ac68d56085b191ac64e441856bdd992cc40114f044467c699332300c446c58080280229f6600c25004dd008cb4bc600a979a6e622900055b271b10503384dfbb1eb578b86716bc1ab0ac4563cc083ce0c434a2c3264e0911b7e1153a526441268b479a4cfe0982478e434e25b8b30cc6b110ed88c26394802914e0e52349a250b401432020803a4da006a614006c380108001ec1007150032001ac425003d3b111803271587847800062410395240d2784f55a780082b15a6991820b569582314b34c69c948274f0d7ee0d8f421cf011a6803f025e2877cad026540988f64f2005303231e063cc268c4d88b5e09d8c56ad0aa6ee1eab0000b001810d001ab801c02015b044b002c0078014148c02e508401962088a6000058f66ed11558905465cb500d56a808416e403068ecd990a0da994695a0738e889c407c4a57cce2c50f1148a5a0924184504932aa48c640398115a000140114faf0061e8026100460470b8084010ba0e000247e000b38ad8c0000e4084021c7928c751c33ca06a47c8c7a95c1dbb324cd49b3115e1d4eccf8f220ce8668348aa0708e245845a3d0044dac76bd8846e26037663e29284b092762000140114e01007db8026fc02927094006a020966e00d3c5c0170a564030000f4dc476bde1b4289032003d7884a65f2c8601c860aecab12e6d344590c83d788980052c531c7675b3d64ccfb056d8646365d1c176697ad5c35e3f42dc6c31881a0a1cacbac223e10e4c646861835ab178a403900111804e00e376ae000e0025a9b004818a0061c2032740008ae5b1b407d3257c662c504e83974608d226470793883502888fdb2f2e04a453eccc2526ea32d2f183c65504aaf71102b91e181a17a39eaf44f000a37007180038b90566cc1a020223a08e000382087913c6090d3a80f2662f5cae3205c184c1c9b95694b1900d04ba5e5170d445483474c0701502099c827d9390655c9d32143170a0c3341a45503847122c22d1e8016007b300ec0222ab1200140232e5a0100d5601501082dc8028c5dab8c820141675a9086add128a6411522c582c7ab10c36278e1458a00148a707291a4d1285a00a073c0469a004401b5801d805ec423700240406ecc00f8a4804258493b10004a453eccc2526ea32d2f194148af909c44c11c16caa12d2ced38726e882c6e44507507d7055ea8cc13a4da3530a1b0e210003d827151906b10947a76223327158784783803c0008d34000161810d0d5c700ab608962c3c505235ca109962088a60200a453ebcc3d2612302385e121741c0247e059c56c60300680069154001c200712005845a3d0000a453804fb726fd49384a1ac12cdcd3c5cb852b201803068ecd990a0da994695a0072111a738ddab81c25a9b240c5187080c9d0200a008a7d9803094013740232d2f180010e7808d340058f66ed11558905465cb500d56a808416e4000280229c1c0148d004d10050b4014000089b58ed7b108dc4c06ecc7c525096124ec40296298e3b3ad9eb2667d82b6c3231b2e8e0873c0469a02003341a45503847122c22d1e81025229f666129375196978c1c01e000469a0000a45383948d268942d005003068ecd990a0da994695a01020039e0234d010204001

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def bundle_71_16 : @CertifiedMatrix case_71_16 prime71 :=
  @checkedMatrix case_71_16 prime71 grid_71_16 digits_71_16 (by decide) (by decide) (by decide)
    sample71 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def grid_71_17 : Grid := expandGrid 0x868a0c5e6e0e4e5c3e6c045214042e5e24065c1c565262385e1482784c364a7318f0503cf01ce6204130717230117201b87951146090240460a38884636627c4a5e4508c8e82091d1e9d9383138d1a8383103f2744053c39781a1c5c286e884870204238fcfcd1048894c4143c31b971ca006118f21858f1ea111879c93a2821000a31b22001f940b908e01110d9d162301958f9d8a8e230f838590871ca70b223530440920452e32262f09093f231b3b2d2a1c1328372c521a64082a102a546c1e4a409869041cf438dc2c08a0d04071d1f161950462e083c6a3a763e28641e2c34a95928001292821091a18152b312922042f1a1714232f23150230110a1c3b030a2834431b3c1e0a17353e4243313216061e246418003a0105000090f11070bcc0dc001c35180414b0f464acf4604c28a0c118c0088c61006c7860a4ec4055e858c179587180742382942211c432c450f0d3a1d4341131d4210302882482c6c4a6c4a8c42440c0a70e4a048edc93869a019a1a3e1d0d1716267274642868588a6a82824a7464025c54501050844e24761c48890c6ce0bc84a90c48843ccc386810a8d1ba31921af0e241e1013443e442c584472447c6020667818761242708c4088386038b470209500ec5118b480d834dca5d8f089b81982000a18b109391210111a10b8c120d019e9e8884231223108914a2019521008e849287118000122a271b0e12424536163e3c44143e26011b2f3d3f132b17240112148480422216a8b8a060f090c5102080a4e059f1a10081e951e0d9a0c9817998dc3303e24227a248ce809e0580008920091f1f9c009587890e14880b85218b800f82089d198b21a29fa32183929782148e8d88151a21059c1f10900c80808b9304178a9dac16172f103d207a6c5c6810c0d8d0907020bc54ed60b0b97881e903d362e3408606c684838105e2a76b0585cbc40f481e9b171a04303634241c

private def digits_71_17 : ℕ := 0xfc034000629c010633930f44ac3eea10776f60150705ebc2c185085ea953832110371e21a3b78902b3600e0036c11f076cac9a143198b1303a1a87c59e9202fa29036988ad68f09a480ba0a12805fad02722285e6e02b19198001e0120a8001da800ac600866e23b008dfb4706c5a90c2081f448c4c05ed22a65e08ec501144858ae078c20ac0c554317053e7849676015a9406592f0e490bc524193d5484eb82a382b90400eb908292bd8ccc1b58640ec65a941a45481d145a1cb396201a002c14e8016089803a84045671072f002560002016c252bc0296efca8010b1f39480c031490c143431120a1e852b386fe294746110f20d1ebe6a6da3c22d0d2572d400e0c5178e04fda018a717b21e797a469188c2825d32572508c16a143c47c002415cc81b988896ac7ea029582d478f62021804319a801494045560118100fc03f00d004636880291a2401f4e48d2e00c0e29843a3387cfd5b026a5c2c046c0a031047a31b0441880d5f230259b2a42b12b38ca491416b92296e8950f2a8dc40610e32b88b1a4346b140b26bc00f00908c20071c00566001567098806400f202200a2a440203042d4c80742089742dde3e1b156361eb20421cd9030340c5b5026089000241200e79db27ca56a86089b27027a28570e17a114217aa54e0c8440dc78868ede240acd803811802d0095ea100ecd8074dc01d3f101803a009884e016307e006c60304f80144d79a54e113952821c358ee022023ca2d16f46987ead6a3462e21c52b8b2466bd684628510982e8a45370070d68d9c982eb1dbd7a787b46cc013384c0a12364d04140c4c084ca9ab1723101e3a8921e12b60c600e4c007a004ac3ee8042001ddbd0100a830105ebc2c180081ce98a788d072442d52c220c5bb63e8972738dcd3a5c59fad76f618544c07a41501da8563219b88ee19d605910460753be106009632fd00e0428cbb60ec2ae84741115cd9bb2020234272be040528a02a28b5fb708bc52e403113a688d23f741d90104e8c402c0da9202b40c1400808d565610552f9d1d8b11bb86a6c5a04608326165543044d93813d142b870bd0b038014c2003804670f9f8056018135201c2c0400d8140620801af1997051050f86d0dc05094c0e545912c1a51f014ae08840f197a86f0232d4a0d22a40e8a2d0e59cbf680629c142002f5401500706422000dc00f10d003b789000566c01c000c07a41501da8563219b88ec5831e54084630d9bf4ce89303ca8cb5883848d04599b97a4c04574558b42c14e8b044cea18ace20e5e256015b094af52ddf9510b1f39480df8068000c538018c34319a8a4b155a30201fbf6918da2523449f4e48d2e02bc7a42308e385660ab384c591e4044a2a45018216a6540060011364e0009e011428070e17a101196a57a85d9b74dce9f880ce93109d6307e36301827c7a31b0441880d5f230259b418ce4c3d12b0fba841ddbd80541c17af0b066000780482a00076a002b180219b88ec0017ed00c538c0e29843a3387cfd5b026a5c2c046c0a031063005a01283480152000e8a005a1cb39002842f54a9c190881b8f10d1dbc48159b0070023142884c1745229b80386b46ce4c1758edebf680629c020143044d93813d142b870bd081603d20a80ed42b190cdc476fc034000629c01196a5069152074516872ce47a31b0441880d5f230259b010201fb40314e010204001

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def bundle_71_17 : @CertifiedMatrix case_71_17 prime71 :=
  @checkedMatrix case_71_17 prime71 grid_71_17 digits_71_17 (by decide) (by decide) (by decide)
    sample71 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def grid_71_18 : Grid := expandGrid 0x726e8c1a00583074765c5c8c6a2250664410623e42386424688a807a5840004e3804d4c0f8c0c998f0990a0911aa0149503868515370e2a548c62145e8670206032807ca0700131e188f83952098840c05881c0245200504001a5c4202001686541e1e323038c0104ccc20c8147a086201b98148b899f838f869d1812180d039090151c9193010621800c1c0507080f82899d8d9b078922849792871a11823b2644193a4515084616274115232d3f2d17270c33373a1713088a2c5678721054786c0854c4a4c4a8dcf8903c6da0ba19898bf172346422c484e380a2a6e5804505a41011989d093a011306292f440444220b020b0f29172f0c03071133103f3133450831193d37162e3c210820392408363250505e828c384270d10c14e0a07420b8808098b41ca0a43c04586078c0806cbc650918004090107c686d140518b10161501890e181bab313722090b1f2c00191a350b2e383537083f3c260e885a265a481e1e3a2e4a2e4a9480e05014da10f9388228f131b2937304a864a7c507c7a142854861e3c207a766e8c8c368c184a60225642a85024d46100fcfc3018d05c60dce049c189814a61207460d3f383d23332c7a70347282728c144c341888443a109000087ca04c511818284ce4a02c181cb0fe18a1d159a9b0b838e229b04168d838aa0129a8b1ca2839e820b9d9493228f018299961b029d81178d0d021a0411191d181e0413081b082018392c0d301c3c44430d2e30173c7834825c7e4250847cc11114d068509c8091b1687a10c1d8b1b9c889f0a819085918f0718183c1c4e551a01c9096230da29f9189a2190490041d170f9a840ea2098d1e151a02058908910294049ea11c911ca1089c0b138a208205928a078501050a8e0b1981090a3b174588708a5042069c6ce440ac547058cc084851d8ba2c438452821034e367220562a382c66042428ec5d1621c22941081a71b39102b

private def digits_71_18 : ℕ := 0x118045000591d0111344860813c88d629166d40c64e0a28388e630e8cfc0b010b16c5701dc187614bc670b4232781021c1ac9ca530b081f24b22884cac832304e01602fd51a7edc9a3423e3403ca440266780ab3ecc9ad04958005e008375c0169b00211000cf5cb600642061c41925223c83f509dc0f88883a06e253112cdde0726e9d4434b012100895a332985197eb4c3b80e549648dc64628a5c81668a18a808a1965ae07bf8814d8538ad3244e793b0609e10e7621b856e544085e0058038f4b0076541004c340083628498008d480080138216240040c59e0073092bb3a7c044131081c0465286025ddbc2684ea6583188c6a5da0044b4433544200a6e55c9e3a806bb351a281647632a8c5413020100990295dbf5ead93765119a028dd28d444a1895eb9e405681b03330910a60018004ea84807ac4037740034346a80280114005726c02e520c03d7ae943c00bc42f588c82058c81040ea841e86b129f87117af20084aa70210087ae4a978c80144603e0a57e94844081013422dc1a132e1208103df860c3dd1608bc02f004161a0089c8010300257415e8052008192e019ba6a002984cb92003270caa8a1c9a6310d507509d0be2b19b3e8258e0466b8a3f1664c3d6ca8cae308012e5ca07286c81b88751581b8c3a33f02c042c5b15c077061d852f19c2d08c0030009d89b00a80006e00013307c4001c005b90401a9d2401c4630320808c7e31a02c10225a1033a88615b33c8842e12d434514c430a009cd9c122d1b16498e185c61c236e28a97030068a7f0151c8c2c28854a034270bc82e6e1e1807cac012370c4453cbc62e00ec286829caa2862e2260112180040013c88d404500459b50006327000a28388e40178a25f1d5ca440721093ac2cc95986e81e940a901b773181b70468bc026c17906eb969b108833d72d9a0e001842e86e1d9f71156998114c2e402c62834263262afe30c7ee9b360200337267a12e52181ba829cac202d8b264075d2056f5ba95eec9ac704169c3004f850ac07a016fd3901a3cc9b7479b8734ba3141019c85108c1190aa572e503943640dc43a8ac0daf10017ac008c01040b19000400207540041e86016253f0e200605608c6aba09f2081e175cb460030bd00c62401325e013965e1d30302e18304f0873b10dc2b72a204468a0591d8c380467e00080602162d01140380ee001876140178ce168400c17906eb969b108833d72da30030ec9982f0d1c56ee5d215604b43805011e7ee46ac38ad9b8628d78b38f4b3b2a0930d106c509308d4844e085890818b3c73092bb3a7e3008a000b23a018304ea84bd62ddd06868d5288a15c9b5ca41bd7ae943c02bd790586913910312ba0af5490325d9ba6a14c265c917005c0140e5001b2000dc400751581b00c1827626d5006e009983e2070b7209a9d24e231819057af20084aa70210087ae4ac44d1218204f22358a459b503193828a0e239600178020dd7005a6c008440033d72d80018d140b23abc42f588c82058c81040ea841e86b129f871180060013c21c01d8800dc2806e5440801187467e0580858b62b80ee0c3b0a5e3385a10c2e30e11b71454b81803453f80a8e4616144468a0591d020172e503943640dc43a8ac0d8160bc8375cb4d884419eb96d18045000591d00c18278439d886e15b9510217af20084aa70210087ae4a81020234502c8e810204001

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def bundle_71_18 : @CertifiedMatrix case_71_18 prime71 :=
  @checkedMatrix case_71_18 prime71 grid_71_18 digits_71_18 (by decide) (by decide) (by decide)
    sample71 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def grid_71_19 : Grid := expandGrid 0x2c3e3e0e025c7a843e880e3a4c68426680444e0e12422a242808724e42624a4e7498a4c898f02161c9d1b0681842103838191c2414305144c862e28887678361a1084d90c3030314a0869f0e8c9718891511160415140e1574622034603a46442e2e446ed030746814e898e438748151898849e0d9c98808e0c8c9a070407210b93059f8b9ba30f0c0a96978486210a8b0d9c00138a9788179b088aa00cc0011b340a3a09200d11220d290018023d2f153720031a3e430c3e346e8a126636426c442252f0a918e050e8f1010df9c151022ba0d41125a8c144e748c4a0a1236267680193858d07153b223e452839201f2d01301d3d1a2f443b042a462b2a1931081e4235413b1c3342070b313a0900422b8280844c7e121e1ed44864c8981cac3884d8ac285c248cf8f824bca07c9838486cfc3518c11018385910c4fc1cc07c8581a919c141821c53b0a464438403441284025052d2b3c0e0c2f3e560c8a7a2e086a36564e4a486e2a901464b869719229b0089a339190d1f2d00822a6e265c22803a7a5e728c0866662c021a4636725486764a5aed08dc98e07c3c6c583cc818b0d8ed0881f138c0e39053f3044173b0926564e3000124c08446e2e0e28580e263e68f4a84110fc98301000f41cdc1104f45c51289870b9a1603170e880b0d098e1617900d878d112299909f159b9105000a058d1116068b1499a09c9b0c0d88b32a1e091515231b4630253e4543073d2510453c04414305200e66087630423020f510e48cc00428dcd8cde1b9b0d9518169e06230e9d12841a8631010603480410d89901c11051022228b161820089e1883059906858b03839596878e811095831a840a1f1e95008f939a0c1a16838c9b8a9c0405859f0a0681081b04069621420b2b193e46784644081054e1186040d82034b10a105958c9f233c232204082a708c30206c101a5885082cac64f919e1191020415384618

private def digits_71_19 : ℕ := 0xf80420005dc100402c230283391d0c38850e1d3078adc0b5e9459802d0b0d86b0a991cdcc9f846e3151685288047ce4260f591870046a4585dbc422e4aac08cc80084842bf401818c289491c1c99e911a4c44276f002a807d3006e002c44e0032c0005a001ca821200e900c6ede345880cd29347c045105222e0ef453e341530166ea3353218da75709eb84c0db195871ead526460f423168e60d4e2c042163b242d33f3041aad46a838f746a0c534ca2171ed41b84a013b73e2d43a1400c80688c1800228f00464800d321d82600619802a01b940c6801f54e910066cc5bb3c0802b3af94293238bb24245908263531a4704839704d8a04a8cf2e4679943083d19466998817cfa1017705e438cec13a422c8857ed8d0c0ee429e06e92175228b9d12111bb48f002a3ee53354c9d0a55601f00322d7803668005580119850d8022010801b605402761100085621a3400b551148e4400321a29f0f10f1862404b738ed34440d49873cc5d08128488d330223c12785827c742982c2cf298108c075cdc081502558e20dc12c4494037001543f0110e0002bc02778494007a00b1d32002922201e0f3aec7007044927865561f3c68d8326f528e5cb4e991860c910af999a4281a202701dba06108a172686a3867429b74e041f16600b42c361ac2a64737327e11b8c545a14a5c00f00d42aa00fd6804e9800e1254e002a0201c5600c9220019bd3644d8016dc0c62c36090304570d667e18b7e79f46628cd243cec7b0386c93a0a29ac348e07b070e14982460f25846e1894078190687223b28b4fa784a51938a6c53a547889082ce0383c5611a503ce172c30a9a00f08050108c0014003391d0c007002143800e983c00adc0b5e9400644ada4486894380809a8b3a3e09c00484988a120a71a74c9f82184ba0e99b85889c32c02d072a0848db8365000654b9e2b2e74f161d0dd1858306ac8688a4114cdea67a3973a020160f78c0c3c0e89d891e860292e2071c1c2df0b5a8d18b581dc3f16c5c271ac913d363d93f10e17202e8449148fd3c14cac093629820710dc9c030a10b934351c33a14dba7020fad54008a400e400800643008a00f878800f1862008096e71d80428821b590cc1842a01414259bb470ac9417631bad1a188268a78d8e4ac4b8f6a0dc25009db9f16a1d3e8405dc116600016800b001b0d615006400e6e6401f846c0462a2d0a50099b85889c32c02d072a08489311ce4fc20f092100c39c1326591ad1271b80740c01f3ab419b8cb4519688c18114791921a643b04c619956e5031a3ea9d2266cc5bb3c09f0084000bb82015be322d79b341562330a1b22846d8154ec22085621a340295b8550fe21c02bd3bc24a1e963a6429222f079d76390807200d0d460219d0014d8074e041f005c7b50aa9fad4e987092a70ac038acc9220cde9b226d34440d49873cc5d0812848900b08c0a0ce47430e2143874c1e2b702d7a54c01b800b113800cb0001680072a08480017d080bb82b551148e4400321a29f0f10f1862404b738ecb801e01a837001280009db803e2d43a002cc0168586c35854c8e6e64fc23718a8b429583870a4c1230792c2370c4a03c0c8343911dbe8405dc102010b934351c33a14dba7020f814cdc2c44e19601683950424f80420005dc1005c7b506e12804edcf8b50e934440d49873cc5d0812848810201f4202ee0810204001

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def bundle_71_19 : @CertifiedMatrix case_71_19 prime71 :=
  @checkedMatrix case_71_19 prime71 grid_71_19 digits_71_19 (by decide) (by decide) (by decide)
    sample71 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def grid_71_20 : Grid := expandGrid 0x1e841664703c50800e76863a1e462c5c260608325e3242620c1a106a2c342c8a984c0028480c807101a060b9e0d0b0a1113892b0d0c16010240345c7c5c32227a52202c0c7489704900a989414181b84a0ae041e0b120530027c1c2a7e806608141e0e18d80cd814e82d1800d0317949c110f998a01140e8602188b918a0a098c08019e03909a06209613819a951a01859905820b940995a312989401171d454015451f1210322e0335170a1a122943421401270c03140d3884661448220a666a7482422c3420302c3438bc8921e0b1c1a153b085a781a3a50801a8a50440e1c0c304950e1391a7153b01161f13463b0a1e101f36313a3e38041926283a0203381e4502111d0529082829372f3222431b8844866a120a82043cd484cc9d011458f448540c447088d400b910389078d060250c951834e8b514348884e8f88464f1602179212000a03253130172013290b3f3b373b3640081c3b00163c5204667a263c422220584640604cd09c2c998808d9a98928140283207421842583c240a7444247a1a241626723c2c0a30241666761204444670e0f458ecd8a8e4603c9804187050b60080d06242f05321f322a4507061850820c324c043e340a40706682861ebd08903088aca8b05054dc88785c84148c2189203099b13849f1b0c0c12958b94081b990b009c1c111ea29484959b90069111952185a31e05901f861e8ea0893907142a1b073105412f3b143b10161736102a1c39333d2d843e748464620314a074d8ecf0bc28cd18fc51091161c089e9016148e139891848399072d0958765a1c78a15998b8c091388138ca10ca322208e9990939480970e001b0208230b9d96818920068c920f851788a286231c90a11e8a128c9c9b0492839e199918033b4411024c547486405200c0e0fd181cf0ccc8c019da20881262a3a4320290060707e8c0e786664600ced1044093151d2190148030383f46

private def digits_71_20 : ℕ := 0xf40360004938000da1c72c45075459342128d11a5869ab7605e0326b05b9828fcaae6a65527860a10d22913811cdc89b2480f9f7670cc06b0933864c03815869f321d001023448d306649d2e1c493028c1059218414b0684890080010933c01a9e006e200448472000d9ebf6454f257250e0c86815a71651f857e29e0d8ad9f3f24860313ee968b38d83015e5d13106b8b4024a5d221c48bc678743c50b1800080f1a38630812f5cbce823514da61274e18162522d7cdddaa02c5bbb34017805e646008a8d200131403204562b700681808c00a3d4b0001c2cf518022393b862f403a4b10f4208556845e0c428209838f542cf88061d7920019d008a7440008e819528ecabf1af5b0124e02aa2e9d4405654bb8560dda92e7e29c289d7367c4dbb31f19da64a50d9d7838d173688b254401c80847420018dc0360400aaa110800300d802330c401180e00065ea10400050a15049158276802267251ec058619397e9903e18ea1224cdd79940b02a160adfc560007851c790bc58b059674999ab881001b72996a20c6c10b22440400085cad0074c0037080425a763004001d086401a441e010183419a001aa818c0b0c48e0ef09294a747b78c62336162a18530dc84312c1ea97841b15187e117510c4060635b0d429814480c9ac16e60a3f2ab9a99549e18284348a44e6000b00250930088e00763403e08d54006c0141608012c68001e3e368998080e1ab46e60f331a890c2609d8455634a3e1e0181a3eda103641cd3c80c0c824f04e933eec01a20b97c41cc549f340c71f403cb9978b489164b572c2af83b048004466e0c4902834a8e0e9c61308a42008ce01b40071c806200507545802601084a30088d2c0069ab7605c02c64140aa3400f8b62184ae881068b76fa1ad6cc093b4e344818718f184c4a0212679a9e37111211c80f3806cd91026b4339748453964362a278f622d621cdc25cedc2f4a345a802001038ccd08b7d186c1786168f8b0d808762509c0d113bc7a05cb7800980e46adb43862c0036a48d8c30a8a197b01db5468e0b76eaca8532e10218b0cba886203031ad86a14c0a2142800a82009002b04ed00008013392801ec05800c3272fd3006a951971269faf58280c30a3094244fdf4560d81913a4cf945ef492e30acc0b12916be6eed50162dddbd6c0493880c80358201b803051f9500b803532a802786080421a45227004a0212679a9e37111211c8039f46383a26a1c694050910f12dcab81ebe2a92ab509c8481ca31a48d2f5e6464546904c56408ac56e681c628f52c03859ea322393b862f5e806c000927001139847420c6ed811554221036c8cc312301c065ea1040024602172b4e98370a12d3b1903a10c9a441e80c1a0cd0b8050021880c0018d00d868042981440060589424d11c7635f046aa1b282c112c680f1f1b44cd03e18ea1224cdd79940b02836871cb1141d5164d084a3446961a6add8172402000424cf006a7801b88011211c800017ad80927050a15049158276802267251ec058619397e98c0016004a45a01f3700ed50002c5bbb010193582dcc147e5573532a93c30508691489c99f7600d105cbe20e62a4f9a0638fa01e5ccbd6c049380200ba886203031ad86a14c0a20125010933cd4f1b888908e40f40360004938006058948b5f3776a80b16eed03e18ea1224cdd79940b02810201eb60249c010204001

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def bundle_71_20 : @CertifiedMatrix case_71_20 prime71 :=
  @checkedMatrix case_71_20 prime71 grid_71_20 digits_71_20 (by decide) (by decide) (by decide)
    sample71 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def grid_71_21 : Grid := expandGrid 0x647880624e3e7e425454184276143a6048082246446e162e4486461a3e70087e6888291474508832214031e1e849b0208058f041f4207382c087c062a78246c6c0e5ca0a8ee30b159900901205230e111f453a231a1d183418260e28582802607a840264e801144cc46098e060a5d080a230b02828e07169a060f2181948780a11f1f0c909a0f15169188142282009b1906969687938a898d150a89948e9a41152100074023303a290b181c3d1b362c3c1e2d2615060b417e5c7a467a44226a36482c7854bca8a87c4c1c68a8b08088f0e46443f382c444a5e8a445c46446a0a34b4255a2988e98042f04083f18273023312a051114231523261d261f0a1c1f3045431a203742403d001e1c2207211f3750668644786a124648dc7d14686028a0a0681460f0b4e02004703cdc046898905070451898100428cc3c4c8cb8600cf030b1c0b928703ad27432d08412b091821421e23000a3e18000c405e0c7a164678328644524c140a1e387cdc50fa017068b1b1296c03a1911311e246c34862c2e2662005402224a3e6e767a488a028a387e445a586c60ac4064e8ed08484068a508cc48f1812098bbf03251d11260827202084844004608012822438202a2a3a5e104c989800846810988074840850387ce4e91060900220c9e228280928a0504869b0516a304a11f1701098b028e08059a110d9b10950782189f2294181c8306150a2545130c321502131c232220240e2546131e12283e1c42521e46565002501850d044c0bc646c4c28a198893080795080a88079e8f09138392930a193256700cb02030c8a8b108e1f15831391959ea3068a0516110f949a978c8784901916970d9a9721148e83071421a19581870c1e06919018a29c9a801782070505853e3e14023e8c6e804a6c34746c5110341038282c29f1f0a011f46374025361a3a3628881a081c141614f8f85008fa31ba0129b0d1d1b14440d

private def digits_71_21 : ℕ := 0xd000600062c3000008078fc01d84f1c987a180337e6531b8cad9323ae45b424a9b25689de8f683169802cca8a54a0f224692122323091a6085c0b48ad30118613b8243c72c72a9d9e64390a97a614a15b04715023478a2e64e807001889600012900cd18034d014500354b1711613d5c2539c40618ba000a028488cdae60d94385ef459e5909920107ce90321141b36e989c14799100489a2a7a85bba30693374f18f3c0e78e1216f22463cf109e16fc33f6ee53a370e4d2a5b002397e017006e05800825a18076d003018b07bb00f59800a00f0614ec03f4d1198044a0e176a340137a9919f660e02716f5f8e5a9201b6ec88451cd9b941209a3d4a88abc22e9ab284407076ed03018b0c511283473560fd51c28c861970fcac44650e307ef8e102698d1a0675e3b28d8e2300fa20e4c002803e199002e14036080229410840270018006524002f569402e426ce1f0031a983510aa96c098b8423903804a81c22d117155af8c95447112b28282914255ba5690974232b58b86aadd8c425a21083012b3082811a001e343107003800c408b00e5580666400c150ce805801a8d7200d3e2800b8a149c6802a255030a4c42550c178d62e194686f13a866a401c3e9419782992075cc4dad2505c12168140f30e9b067af959764c8eb916d092a6c95a277a3da0c5a600b32afc03700e57810004d00350003b64d850032020c350016870c01592528a000640ce8a16d18854010ab6803ca9d7c0c5348c50e1b887202c0c250071f10303363193044644bd1a58f2724441367299b980e792a42ac9b8f5c9070e34894457c581ba1e418257c4958b3020b0e18b132948a40010001e007e0001d84f00390061e8600019bf006531b8cac00a56b5c065ca9b2b06d9cc008d5bb474393aa5aa559a7a656ad5acc30c7075c3112c0129668cd340514da10b0c5ad57018c25aa91b62518e81789880d3c5a00c40a423f546dc3202001337e71533364cd186d193bb4ee559f8820bc5726460a88e482a7618f1e624d58866dc382769202d0ecc4926ef8d3e84a592438c508656145af2acc90b40a079874d833d7cacb8c6a00c1a011001552d81006201c211c010380401503845a200628870922b98811a7d7018ca5423660c7351474225763ce3d564c2c44c3dfb7729d1b8726952d8011cb40c062c364c801d7200580684953600940344ef400f683002d30059950075c3112c0129668cd34051562282906a31b19bc30869e2a502c9b24c1438c2ee02897c35eba3095fae6e058412d0ddb4603160f76f59853c1853b7e9a23344a0e176a35a000c000c586013053e199170ad824528210a70c194905ead2ae426ce1f0271c31022dcab666460a86756351ae4d3e285c50a4e3490016010281e00c3a00d83007af959700fdbb95e0409a3501db26c28cc186a16870cac92945017155af8c95447112b28282800201e3f007613c7261e8600cdf994c6e32b3a01c00622580004a40334600d34051400168180c58631a983510aa96c098b8423903804a81c22d11f806e01ca74601c3900695005b0023900c991d722da1254d92b44ef47b418b4c0166558223225e8d2c793922209b394cdcc073c952340c062c3020090b40a079874d833d7cacb813ae188960094b34669a028ad000600062c300fdbb94e8dc3934a96c008e57155af8c95447112b28282810201a0603161810204001

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def bundle_71_21 : @CertifiedMatrix case_71_21 prime71 :=
  @checkedMatrix case_71_21 prime71 grid_71_21 digits_71_21 (by decide) (by decide) (by decide)
    sample71 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def grid_71_22 : Grid := expandGrid 0x5e7c46064e7c52605c5c46146a647066081a3680504c6c84146c0c788642502ad44c608850400e10d808d1692168b90859b132d330a292d867a468a4c6c5c0e70428cd4ec74c9904939e861c0b0e8920842c3b461d32213438327e5c388c101874666606ac6840c46c34288058b5e0b070584210b01141b951a04009801031322029716109e830e1d8ba01d16949c100b9d088d841c859d9e002318209e322f1e2020451b4308160b041537262536152001022e2b1a05413462725c80825c466c806076cd18bcd9102058d0f0693a300230d250a08625204328c466a8442803c7e2ca4b809514a138432542301f1a170d29103544190826323e0e3f351419144227341d133a431a330d4212092025164404581242140412046474ac9c4088881090f030982468a804f4b8e498649c18d50c00ed184484380d18a0b8189cdc2c0a30d918c199b054217223b07101d201e323423262a341c38273c1372721e2a60842a4e0e781c3e3e6c249418c438ca08013a19786113e1e111856761c34347844801286840252862636322a023874423238142c2d10e0c86050c86cb10c1cf08c401c74761091c8b100b3d0118351c162726806a42366a1052366c7c10220a4a304858303c70bca08d08087898d8d8c8241818a8f8d9d178005a2011c82059b808a9c8e8fa320a19792218f098c8fa28e208f9605000499038103198c8a181715393233271711334529431b24243d2e0a1a353a4629311144047a6a76887e4c1808640c60506cf4f824549891a190a9fa1848d0b13111c179a0e94962b0421465a5210fd007099b8e8e0f9a9b8d0f968e10938b8a159aa21a1994949711958a100884190e86a200030a169305961416811e229e0f211c1a031096061a161b3e090b08242b723c485e2868f460c0a8a830d0b0d9f0485841215b91e242f14347a306054541868586cf8242c2090adc8f12178a1a3d18302a2a

private def digits_71_22 : ℕ := 0xa801b0004800004863276543aa29083bd0cfc2b434a599c24e1046145d02c8af9c444e4cf013254cbd04c9034181c24482ade41285a23a76a63301864517650de8d7e5e0ab0414998401d61907122010711c9c2a4d89842bd0002e0080a420012800d09801314f2e00d62ba226572e7d11e8d60701293b09f186ca4005590102001098380cdc03048b03bf529dc993ea05072cd0eba7cb0e3e86b81c3429960652f519108116011c9dcc34cacc30867a0834035fba80b5e0018a9243780168048d61005ee5e804ae80080a2dbaa0098d800000080084c01a2c80d8082597a34e28025684198c5431b8f2230924006a31f28ac5ae390cfa08a1d4957ae8eaf80550bf7650c0d5aa8d81200083c0a048165c9173078d0f0420f501718310354e4dc2a8471d010c0ca0e4a1969240a069778000805e59a804454040860212d82ac01c006c00d1a3c00180f004374a11ba0048f32305c38f16014a93c7028c86c4d97567c426168a31a5c484a044458c26f044a56a7460f6c448054c347b61edc82024791b48c500090114e9a007c0170040244002568068b403648f4d8030020106400b421000e8b42e4e000cd20461e69fb656e8c436ec4d3448794436ae901e2280e2d36c513a5b197b22adc49e38c133544be00284e61c6411851740b22be71113933c04c9532f4132400c0200034c3b000c8007878038363410050010844c000986e0131c8255500404054340b1bbf1874c8528061144458f364d18dbc410d30040bc6820e3e33e85161404250ba6230a0bb7e2d512050518550683bf1465dc20ecd51d22286840ef971b7a4e2ab5eed7901a252a12a31086510c90c00c9d802a003aa290800700f433f0015a1a00a599c24e00370ad2196187013046006c17a6969810e802104ed13c4a0000c2b142070080b901484128684c4c53cb901116c0ba1161122d82a0f105e18e1a6a2000c0a01dba4d0c09a7ee582102000207d19fc3727e11a2635e2f7d18b2a381a2100405e044218495022da9468956413a819be76b8b8b7ed9dc67e8de1e4c7ddad243410040c60250600f1c6099aa25f00142730e3123c01918005c0071e2c000520149e380028c860189b2eacf802aa4d432a3221720859af54f1c390ac9d237a2521980088317a5c58034481a01afdd405af000c54921aa3604800411800a2e010005915f380110027267800132540197a099200080b901484128684c4c53cb8f115c8c53e4c30697070d0440081d19365c0c07e3161266e41896c61e2d48d612f72f52ba10145b75498d800200213345901b82597a34e2950036000900001e015e59aa22b021c25b0559c363468f0301e4374a11ba027cb9009104ad68b5b247a6cc4020c8b4210745a17270f0038018266a0112f010010084e61c6000d00d30ec1907879c1b1a0942108980986e98e412aa8426168a31a5c484a0444589218c9d950ea8a420ef433f0ad0d2966709384000b80202908004a003426004c53cb8001546c0900048f32305c38f16014a93c7028c86c4d97567c18040006bf740202d00f000018a9243008230a2e816457ce222726780992a65e826482021285d3118505dbf16a8902828c2a8341dfaa36048000200f1c6099aa25f00142730e301405c80a4209434262629e5ca801b0004800000d00d7eea02d780062a490c426168a31a5c484a04445881020151b02400010204001

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def bundle_71_22 : @CertifiedMatrix case_71_22 prime71 :=
  @checkedMatrix case_71_22 prime71 grid_71_22 digits_71_22 (by decide) (by decide) (by decide)
    sample71 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def grid_71_23 : Grid := expandGrid 0x87e8a62486a526e301e1c00121c0882206e76105e1c10624008527e484a70641498780814240c719198490a01c878f9d1e84c1231b1e453e702c8820824460324008c840fd89a02a291149d870a0f1da20844443d2d2e0a8830460e7a482c467088025edd1410049470090814dd20b1218a303180b9b2323211e8914a20b020f9c9c0c9b84101e1d89891a10810e96a1801c99009383a28d1b9c88140116061f230e3c370d2f261a1d3b00253e17043716350312033b373a8c00462c0e4a408222486e18dc0c7ca8eca81440c231919a2364340681e705a6678027e805e7e34101c2621a0207460b280f0404201d102834070136071710063a32251d0810202c0f0d1930331f022e00091e452d31000b065c804e346a1e7eacdc50a4e4f8fd00f48490d8ecf4282118b48c90e890b8d4307c8118341510243028e850848c2080221039b878c0d910420042b450e110242013a2416153d16280a0c2256348636007842685e546a2a0478e820e015e93a21c2116078f1e080c0f820c3c14763c8c506c8604827a6c381c444c54002a1e1e745a5e707828643908e8501c98b468c504305834817089fc3460f23340c280b2b426a020c60720c7c64724c341620040066750074d090a8241894b094910450f0a4683cb89958d1d1a9b12970b07008715898ea2911b92179799011b9f208b95a0a2939384a211200c8f119d9619988f38463901082a1327242919103b1b240f42072a0d17331b281206800416740a16c4b048211508f8b06104e809f0280a1959ca01012229e0399079c38452d376e5a1111152161f0585131e1489849c8e8d9f8f9185021b9c99071704120e971f1992009c8b849f0b14911f1d9594960c15a29e8e9b0299231d1a1695980b204036113f04412c5088767678b5110464dcacc0590201b089f82209628443b3b3c5a8882326e56602c8100d844fc1104b14221d9d9e2d44411937

private def digits_71_23 : ℕ := 0x5c02800057a000bc2bb7e1582b7a8981a36806a6780d4932a75d463ab9e1a40692156e68f8a7a5419b6669a9f80b188844180248422083222a0053cea21b068e113681d841461033e4c8583e22c180976dcd3f44510a88a5c1004802280680151d0080800727098400c918822507915d011176aaa201862dd93503951e4250930408dc04111002532dd19858d0c2114a1e9480d8d347ca07a8887dd2156dd21975047806810bc60afc98a18616053089102030ce2a44e600d44a1239740000019008000cae2806f1802f52f909400952808200b147a9c01d12509000e560c58a94036086debd4509997240a2154c41905570db373ac980b5a7d5b736e5ab618f832a530173e4a5d4015e805bc5209c3132b18221cc0da41868b80442ca123ab9aba01144425840c2c6691e1c38608975a01d006871f003d040142e019c22a2c02a00a002f711401d64a4035563480c00419087c793a72c557c21a787a67875b3d44a10100e2429f6c7a2af1c381ae706cbb5286cfc1343628a80a5a2f30080b28cecba03a047b9128c90f720402401157890079b8040680227aa97003601d1e680069c640179054fc70002ed2122d149a9524d83f26803133c9de4442f51b440bcb0e266152c18556272c654c336d463e4454a0146b05807518eae786901a4855b9a3e29e95066d99a6a08001010c3b200ec800804000556ba0007a00019180130b28005140a7e0007460eae7869cb226062414a297b4746c0c2444424542e530788ad901546083c0cd03bd1d0962528d17ba6875d36467c48642d48a83c79b85326a0956c9cba22044b891094f8968a1319306228f32a940c489578500edf800a0182b7a880300068da0003533c000d4932a7402e40d0e2450d9029683e1b62818e0b1010bad7861cc04e81ea20a597c4620924500d151d4041c9c26110a8005deb110753280e9204665096821825fa36015fb7861c94272400c602015332a1c10372c5f0c2a213175af420a6470f8734d47294cac7251e29c3e343d98706046324accc878cce010427a03e82315823cec7075e5972c2a6619b6a31f222a500a3582c010640043e00780274e58a805e0210d3c007a67800eb67a89400769cd462ca1bc1648da3f19114971014209090e30672ec88148898190610101867152273006a25091c9750057a0751801d5c01e003480d240054037347c00a7a5400336ccd35000924500d151d4041c9c2611f073440c1b2c94ab344e48947ef0d8638860293018bbb87016468115d0019008065715bc65ea5f2128952c12c51ea73a24a120e560c58a94b8050000af40016ba6871f1e8250bb384545aa50bdc453ac94b5563480c02052455e24f37406913d54b8dba3cd069c64bc82a7e3a1803601a8c7c01115005008046b058000080c30ec9d9080402ab5d01e80323130b2828a053f010100e2429f6c7a2af1c381af0aedf8560adea26068da01a99e03524ca9d04012008a01a0054740202001c9c26100012ea00af40419087c793a72c557c21a787a67875b3d44a0100020219c5401139010068044a123900ea31d5cf0d203490ab7347c53d2a0cdb334d5e8e84b129468bdd343ae9b233e243216a4541750057a0020219b6a31f222a500a3582c001049228068a8ea020e4e13085c02800057a000080c338a9139803512848e50100e2429f6c7a2af1c381810200ba802bd0010204001

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def bundle_71_23 : @CertifiedMatrix case_71_23 prime71 :=
  @checkedMatrix case_71_23 prime71 grid_71_23 digits_71_23 (by decide) (by decide) (by decide)
    sample71 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def grid_71_24 : Grid := expandGrid 0x267022864068620c0032406c362a42766252187a842e14804e26003c661a6a4a3438bd049cb918720180c83830d0001810705992c3a071a6c58663c168a422648083c04147c81b841f062308a19c9b191a864229203814380c643220883e767a241620128474745ce41044ac50c078d19a29b98001d12981a9386880e0892231b08a107040b0b1a02a0a0820a071022821520a190810d9e2011a2059398990413151202462b210b3b18061930452833101321031a2e0d264e14465a22302c182c56581c74181820f0388cb110e1a8a2106b421338c1e120c7e1e1e7a6e502c1004084d9081f901d003e08340e2c3a0e261d093325432f0b3a340f20351911332239160e25292d163c0f373610030c4023586e6e601e040e73181404b4c8706c390504c0208c84f89c74b40470d10028dc146051183c8c88ec88a408dc2858205c489a18a919591c545400f460e4642271221413c03400231182a1d602e0a306a00307c787432884a72a89cd0f495c8103841d9f84b217441e161c7e567c4456527818607a7a7c66361448725646084e824228705b18b008dc9c70e4bcb81858dc68489510d16218e35263a2d15141b343f1768161e446052784c0e2004560642427a61086c1c0074309c6494e074f91828a0d84419ea011918f048721a1981787228c028b099609179f07951f1f0919958820230e1380819583a19190960802193c1e1239163c00041c400710303a32262c14162c2232242f00626c768a6e8206c0a834f0745448c40040a5897061921928407029d0b880d86021bb31a103c662a5488f4e838b1884968b08978414141d0102920f9e93220b04929c158c8fa18214841c8e1094860e141d0c879713109013960e22958c12098b0e189c819d8b070c102c363e68485e4a3c9868e8090cc4e40cec5838608161b1f34242f251e4c34740486627206762c1c3040b0d8f9a1217928f261a3a0243

private def digits_71_24 : ℕ := 0x10401500053c300e4c027a71a248a41e875c79bc40cf5f840a6c63162f0743089149e3a15ea21e5ce89600c30900e97440e8038f4e3c68b4e8a329791192110459ad54620aa5709cc30c40b0986b40c0228cf9144c4ba74e5d4004601d347201aaa0011e8002ae090006439f182d50f2c045bd0848c18260904446e9b40762869922762151099a2260bdd1f8ad57a03ab95ae7a585230cd5fb688212930a417b11264c0064e988b424dec35a9878b04dcc1024a9e8f64b22ad14dc51306005805a59d8008d8c8060b80215a9ddbb00c1b8014009b134c402726c068030480b184140115470ab1249c8c6190063374503b28a54b1656784827e74a2e52e11b234f41c620107832104a814f0df14689c8036c7a081268d0180efdc844f115c00600caa4a696187abc88946209aa30c8e067c01a00061548034f800a0c0193a10f00360054043720800022f00457249bbd00e980c8cace0f2e4c60a8a0d7103c2d6a246ae08b04d5e1a3ad880e22f8a2c7cbd4c232b84985ef1d2442fcfb03c341833c58d04085140116892090e9c02300e90400109d00082403730844005c01d012401341300124276a5e004c38c9e7c2cc0c44f8aa904357405c89da98461e3a430518284762a86eb9f3c0404e37041124422ec5313a09dba18c58bc1d0c2245278e857a887973a258030c4001200a920d0034c808a1402a7ef1f80700082c34006250c0122e44fdf8018e18b51d0d9053c58625308a209331853c1318d408310abb6e89fae0cc84457cc860b469d4b02888ec554f4db1561ce952604a1b0b15cac6c21cc46e4c1b2242481d78b038d311131802d5e2d769ccc05addc980009e803801a248a4003d001d71e00de20600f5f840a6c02e1ec16bb2ec1932183950665113b80274b2f32585454ced08a26e17be84a11ba68e5aaa08f40ab8242140365869452a92458aa950964198866ab8da5822229d5442018224db980200b442c5a10c4ec9d3f4208e3c1c98d445c41e016ce5b3840d561d8c4542a4855a902649aa5607d7025e75a4262a62b448cdc946cfda871d08f1b46f9b820892211762989d04edd3a600064600ac01c1e5c980180054506017103c005ad448d5802630996805d4ae22c10021ce10863f04ebe7f004b96c298b5046463b4e2081254f47b2591568a6e289c12a053c318c403178007008611229007801d0af40221e5c01d12c018600a11ba68e5aaa08f40ab8241e3b2f1480d02d14b06c8dc34563a22e58b90004c2db1e0e30ac3449c18b5a59d846c6582e42b53bb76c1b8a26c4d314e4d80d30480b184160802a000a78601f34061549a7c283327421e362b0dc820045e457249bbd029d1ba410213a0825b98422173a0249341309213b52f1b80040022488008bb00298803a09dba004092a48346998a1553f78fdc1058686250c917227efe08b04d5e1a3ad880e22f8a393009e9c68922907a1d71e6f1033d7e1029b500118074d1c806aa80047a000ab824000182540a786e980c8cace0f2e4c60a8a0d7103c2d6a246ac800240153d1e0192c011568014dc51300318b1783a18448a4f1d0af510f2e744b006185a34ea581444762aa7a6d8ab0e74a930250dc12a053c30201b820892211762989d04edd01508dd3472d55047a055c1210401500053c3004092a7a3d92c8ab4537144e08b04d5e1a3ad880e22f8a010202095029e1810204001

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def bundle_71_24 : @CertifiedMatrix case_71_24 prime71 :=
  @checkedMatrix case_71_24 prime71 grid_71_24 digits_71_24 (by decide) (by decide) (by decide)
    sample71 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def grid_71_25 : Grid := expandGrid 0x5a1e4c18404436362c3a3084324868742a88204e382a6a3c3a86685a622c32850100185c1488a41140fa081151d0ba11d910a994444393420244c024810764e2c7e70acf4bc2920623058c881e8a95109ca91611130c39231a605c3486105a6a54821a0c94dd180874cd009060bdaa1169b8b18111697188f951a1d12a12300931d8f871b8c192083130b901d0f839412a0890d1a9621840380211e15971436120b0a24360e39012e432610454525250c1032210a0b2f177e2e7a0c180c72762860401318a8bd085458c0e80921fa08984034024365a64842e6e38046a5c8a8c1c98d8994949422222a39310b45141740242c42111d3424081832350e081d35422c2b1b0018234439273f2a29061f37083c4e5c10240a323280cc3848c0e0383864c858f4d87480903c2ce898c400389854dc5918b0e118f0e8cc70e0a4280cec09a9d028d191e0a0d2a2f0d3f150020090e0e0417112229171525744a3e680618766a26222e826e2814f8d04064b199280028b053d163c292a1e36201e5a724c108404646e42147e7672261a043862628a6c3a18a10d10c424c4a80898744854f094bc65417991205151e452531450b00465e62848c86063c8a781268081c3c705f09089cecb8482cd4d43420bc38b0d0d0cc71a80080c08121280232004a1189d9004069715078e8b82811d190f17a2220a8e049211999120a10e83171c10008f132821242a2e163f202e2a0d273d1e38311521142b2a2c3f0c3a4e3236201e78e01c443c9ca10024a438f1c91a002039c1d158e94a29a07a11f0329122316304050cd01aa11891a1000e848b138584a2969d0e8ba000229f009f868b0100109c9c82070ba1951e05841e1981020b1101881300959692178a86908711832f21243829438202463a2a7e709cf8fcac84388c19790921c14a1c101231d153f384e7c7e56421c460cbc8490e0a50e080918e8a9f9c273e3f2b

private def digits_71_25 : ℕ := 0x440100004004009178c7ef9e136e989c3884872d7ab0eb424a15824cb53b074e1aaa1cc8744163c6192ae970380d002d208cfb812cd4385911e045ad9b96829823d5f120af5c55bc68c00fb0621c0c24a74c113e41d2e8094580360201e42001b6010e2801a0d19b010220b4e013c1344e2bd6af008d70398133100ba27cc92ba0ca099f22d18128a99d8a1a608401e6460310a00b31ef049f4808b276f11e12562e3335ca510e131a2a5325db13830d71810a11467e890a10e4c91a760228014651006cb570042a40398ad839d0115680460082b7c4803f88a4b800c4d489607000a766df07809d525447db3d6e251913ce84c0269d72478a064372c1c88386d7a26e8d7464644801001123c18322bc6464e2352549400cb918c5cc150d123092e2a78342486629a23088997ad8fa82201a8068b2100309c0326c01d398c1802900400324e6803e06ac033462821d00518367689cac3621b070cddf983e7c88482912a44d1544234a94c3765dfad86886a50ce513f06960267014bb0181d3c53e104c38addf8d06413c54a2801b010119400d060086b002d80cd0808c0180c880228c4600a9970ccc801af0e2c151423c14e0c3f2624eaf1cd619756e9f9d782df4060f03c4167888e3c405218ad49a27e0d925504c68c560932d4ec1d386aa87321d1058f1864aba5c6000800a0c290090f8042c000e78a8e0066021426600205520221f4c82200568933a4ec032c12d19b329114ab24e10216eb09bb3b0da3040b16871aa99a982d4c1b06260455a28eb95eca0c65c7cb0106b10bf0a28b9e7e854134ce580e2251a1882481bb3a18d8d102cd862cc1518183122f0031f807c01e136e98013010e21200396bd00b0eb424a00352f045087225a9a810140b704060e5e7cfa16cadba142f5e8726b8f81422cdc03c841b68714683466d32c1c594007291ea76e0621c6240895010dfac328cf90788c9403015fad020188d2a3c91c3000cb074ee10610d448b12754b880edb2c1ac92a94c90a387b116255e202992611d2602ece187cf509104be02f54a4d1686ec38f2a9d0c56a4d13f06c92a826346146001b3b0088039586c4006c003866e01f983e00f91090520004e4b9200e509a702c9120e0a2b44d0cf8710c53457a80db334005ba30f8c08508a33f44850872648d11200400456080265a0138060e9c3500a800e6438044163c00c3255d2e002cdc03c841b68714683466cb3f86e898c8cfdda479147bc229da2756882a41cd15bd329509964b5dc514651365ab90a97315b073b156a320adf127f114970c4d4896070880200008008008b568b21184ec9b3a731832920c939a7c0d5b3462821d0228dc04651a0c86b16c06686330191228c4654cb866650808a01a934401f8300c9280504c68c006042830a521f42c073c54719c284cc2055310fa641112a44d1544234a94c3765dfa45e31fbe784dba6270e2121cb5eac3ad09281600d80807908006d80438a00683466c001224008008518367689cac3621b070cddf983e7c8848290c0010014228c01fa200850800e4c91a00ac1265a9d83a70d550e643a20b1e30c9574b8d8313022ad1475caf650632e3e580835885f91200400402010c56a4d13f06c92a82634601166e01e420db438a341a33644010000400400604284519fa2428439324692a44d1544234a94c3765df81020089002002010204001

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def bundle_71_25 : @CertifiedMatrix case_71_25 prime71 :=
  @checkedMatrix case_71_25 prime71 grid_71_25 digits_71_25 (by decide) (by decide) (by decide)
    sample71 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def grid_71_26 : Grid := expandGrid 0x70004c60481a62621c3e6a02808c144e060c0c843e523e02125e0c2a121864740c781cf0484875a0c0185100b9c8d008b9316b029043140543e1e1e12140e528248662c505431a0493098b9d0b21178121c1413e283a053c4a34827042480c782e1676563c70e07904ecbc946465a1e05120e9b8e8523060e138684021d8e961199218e8b998d969a931da09ba0860013839c029f230e889d0006110d99262c2e2639370300042a1802382837262807240d0f282b381119028c2c863e302c08482a080008e50c5cbc4cecf8f9692088a181d1735062c7a62644c3e6c30284c7866b8500159d13bd29181110121e0c0b14120139152f0109002b2440041f0c10251c362337040a420f3f272f05193031205c641e7a0c4c0a5ef4984830304c1c9030b4d00c585c608cd45070cc04dc7478d0a41118107cc4942ca879045d10849c29c832082038f431d142d2227062f1937322d2d080e4407193a36040a02401c40320c343e788c2c09100889011090693a1920d16b52140082536884e08487a707c442c4c40403888408852440006240c4e841622b03090b4fcd49054eca42c2044dc2ceda920480803121092f11332032128a801004102600362c0e4c6e666438187050b08518ccf4a90ccce0b514f88c48c90d68f1b822021221c1d9e8b8c8a170409150e129e1494858e0c2021968aa193848e119f02a29222800d89190890432f001d023824001201062b1c4645421d3c3d30303715223e2c083c1a1e1642e058e4701844e4cd0cf01d2a19b9c100c97221aa121221101a208bf02333e16163ce084f8780159a90980c0788139a9a9e8b8e9996901085069f8e920d8d8d0f18a00887919f111b12962106a00b02891f21031387a2a1961386000d22890a2d250624181c1a703a7206ac48c904ec006914485169283120c0e0d381d3903562464827600348a2428b4941890607069c0e9c81ab1232413b

private def digits_71_26 : ℕ := 0x2c0430005ba5008d8016ad06b142c16991ef4a900add44456ec7a8523e02464e60a81c2c5898ce0a8076d4bbd7c507997429e8a7e40a36842e137825210d38a62a07a95c165a25e340e85d185cd9a458a057291a8c9948499f0028017890c00623010550044d9b95007e03608cd22236d1a150e3db977a81cc15835eb6689523626c020876462af064092b764140c466473450e990d16a18a3722053576e133c768542e267128a569c98e36e56c5470a21246763153910cbd3f18e0868018805e8920058562006828004847022000dcd002a006a302e8001305cc0030d20aa666401b3c45dc310f04836aa85206acde007ec1a3458f8b1e6818924327979d2025a36248de97782e1816e94016007e20058051b3323e31c52dcb8c4cb4e8f8af150882092c53819f083c2189d5e6d1254c021000c74c0020c802560002800800014010c0247a8c00885000256a69f35006a313410d13b04b91141ecd6457a85244546cf895d1470b1cbc28a4019eab562cf117cb5e240a917b982f4d9704616926a4c2418675fa20e5c1c286f401400bdc9c00e970082dc04053081006001695120158208017c210e9780400839d54512201c1c9b53814b808409c33000d7975e44a08082d30618e0420746c6307c1cc8b7e9d2bc60f82ae1ea148f809193982a070b16263382a01db52e480230075a9f00f9980325402f0669c004e01e352c002071601d14508d5001e2548e80900be783e2b50a25a217cac4bf6425c2b34cc81a0a7200920680bf4d0820408fcd374c710187a44aad5a0610f2ced9305a486263a48e090414794311429676f4b9848062150afe34488d0bac32fd1b00005a8068006b142c002d00647bd005480500dd44456ec0383ad5c2d04f522a7c80e92441869e18a942e64c63192051c1f00dca3818f8a2f121862382a91366e549b5027933d08ad13c7a980132a1623606f9fa4285d6ae36b51893b043980200ea82c04a298a2d09e2a0ca910ab0ea412c16a634bdb067c7e32c5b1054272b94322e8d3380a51bae16a5a35363ccb355048bd5e88d2b143830d36e183e0e645bf4e95e307c1571a8c009a0010c02276097004400a0f66016457a010a488a8d804eccb320209c104e95e23150d0006d0153b44f93807c3580c5f00eab4ac09233b18a9c8865e9f8c7040b8605ba51ea00291e0200048c9cc100a000e162c0098ce001500eda9700f8a2f121862382a91366e552985accca57a245066e7a2181d015a12658dbc86d58ac5c45ba41e01a315e8922c2b11a0a0908e0440dcd151a8c0ba0260b9830d20aa666458086000b74a013420c74c10649580500100148691ea3110a0256a69f3502f4a2f7271d2e82de029840982d2a2558208be10874bd8007c003991601fa70095e0060f82ae004919d6a7df33325578334e13bc6a5820716e8a2846a8f895d1470b1cbc28a4019ea36005ab41ac50b05a647bd2a402b751115bb7c00a005e24300188c04154011366e54001170c0b74a6a313410d13b04b91141ecd6457a85244546c9004600ec62a00e440065e803f18e08003d4291f01232730540e162c4c6705403b6a5c2047e69ba63880c3d22556ad030879676c980b8605ba5020183e0e645bf4e95e307c157017c517890c311c15489b372a2c0430005ba5004919d8c54e4432f4fc63820f895d1470b1cbc28a4019e8102005c302dd2810204001

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def bundle_71_26 : @CertifiedMatrix case_71_26 prime71 :=
  @checkedMatrix case_71_26 prime71 grid_71_26 digits_71_26 (by decide) (by decide) (by decide)
    sample71 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def grid_71_27 : Grid := expandGrid 0x426c1e300634388c167e74126c328040326c360e64882e343452167428462634d4646c70b098443028c9a8b9ba207130b222012350c0a0d0c5e4632180a121c20644910c89c48081a09c88a01f911b1a0290123440030501387a641c1a1e165c725c144d042cbc086cd8f4006435399891c858c859f9299818e95a282a29d90888a1d961f94228c9a068a0193130a099b858f1f951d03041f20220f0112c518061c3a3c171b374235300745410910171a2f141e29173e164a5c06065c883a346c323c0c40b838ec7c9898b4318071a21921e4604260a5a2806403a640a5220507afc9c082031c8c33130c2f2e0e301e403c33432a02420c1c031f3840150b3d21270d081315241345292a36033c1044005c383c7e6c162668f484f0d8a43c0cbd11147c68b0d4190d04703405147060b830883518ecf0d060a10ce4f87468bccd90e228710069c91290b000c3f292d092c13421a1b11282e3f2922426a4e8442603472225c085a4e5230b4d5048101f8d97229b90352e3310038c8a5e7c52565c703e50882c7e6a341e6e12482886425c6452408a1834e104d4e47cf118c4b85c5cace8794061a0333050c2e0c2403363e3f32584c6050684c8a3e84527c8c640e1afd005488f45cb918ac68b02468b0a0947501b9b129d051f96a11b8f8206a20b981b1a0791851a0606230086111b0d01881ba1a20c168a14851796168f1e908500243018101b220129141c063736310c034229371c2a361202525a5c84400a84b8b88c0c083050e104ae29718a0049d87a0200d17878f84931daf31463b76046f001d28b80091a050e88a3060c0f8f9a210e1b8999011d9616829f9b15a306a2831d928796950b8e9a808c109f23150b92219e8e930d08230599160904c13b2d0d3228862662141662fd14f01494c8b0482609d968699144313310a0b317e8a780a4a6458241304ecb434c8a218998850598bf453c0525

private def digits_71_27 : ℕ := 0x7003a0004f9300d87c10c4821902b9488269162d864959a6af9d4242143b12ce91b01b0db2a484df3380a54997efd5351ee0c156a653c114662336c24646609554550e8fb27aa55261c11dc032b9e8f6870f14885863e3275a8014008ac6a0120300b4100841c21d00d5e3f6cf1a826d050003408429541232e0091b0626f82aa00adc1746d8a9a26256196f085c452bc4b93c10c041d043c516a86b30429c9a7c8d3061a8a28588697927a5192914304b7728589d705843b06b870a40007807519480311630050740378c146ac0104e80460179b08e00253ce578088d4986647c0148cd57ba183518804f8c28790e08504c0bba6245a4286e589783099a702dd2194cb8f2b4671d013e4d7147501eb8044da11427ccac340a2b5440480314b459b82918a554694350c481055e5a2a6240228032a560002f403e7c006bf786000500e8028826801a6cac0016b0e09100d82c1870820d300dd3f384163148e60bc263110c7e1dca278d81a62ece0402281186180920b6ae0885268d61d40d969e443d1ad610534282dc1346cd000a004413a00462005a7c037485498046011c26000a997c00dc57a600004a6ddab5220d887645c125844c06024e19e608c0b11030c0f424633200b0c184b0e02d70699a3362df005604d9f75090850ec4b3a46c06c36ca92137cce02952dc0390084105001840010e803c509208040017c35001d986c00719647118074b50ae0ec481e5ce5d9a06a8a43663090b7ced30584ba3322256236423c789188991440d59c118c014450485157a5941452dc638162a13b0d017078ab620420f11057ad421c12991405910a38331608900f1b0f0104300240021902b802900209a400b16c3004959a6af80313ae0c0b50d802c164d0946e559358a9871130082082f01c03881940860d451158d52035a0a107087411e16bc6997208e2e1e39e2b5069aac0cedd1a06046124839a0774b47110201b9b56d5e1a5cac30834350b65c4808c5ce1080449c0b76cd82182ce04933a90bab52e569a3e546bf54e1f236e044204a8a2186cb1b394d0611754256b834cd19b16f802b026cfb60a020c301080041a601807401f9c20016314801cc1784c600130598f40a163a4a31e1008e02401cd93460cc59824468d311c7d59e1c71bb942c4eb82c21d835c3851c7404f9375080210a003806259d2300c000d86d802a484c03e67014a900d451158d52035a0a1070875db4390dcab6ad9dc284f552d161c828385063220fcb8a4e9c0a504a500f75194988b1941d6f1828d5904ea35e6c2384a79caf88d4986647ce00740009f260094532a56017af9f0d7ef0c0574a209a34d95816b0e09102d051104e88c45a7dba42a4d1a384c0a997c6e2bd30016807000d334600d8b00f80005604d9f00ddca1041430810e9e28490502f86a1d986c38cb2388d10c7e1dca278d81a62ece0361f0431208640ae52209a458b61925669abe6a0050022b1a80480c02d0402107087400138e809f26d82c1870820d300dd3f384163148e60bc2631b8072010b13a01c160021d8006b870a00ea1210a1d896748d80d86d952426f99c052a4a206ace08c600a2282428abd2ca0a296e31c1c7404f9302016b834cd19b16f802b026cf816a288ac6a901ad05083843a7003a0004f9300ddca16275c1610ec1ae1c2910c7e1dca278d81a62ece0010200e3a027c9810204001

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def bundle_71_27 : @CertifiedMatrix case_71_27 prime71 :=
  @checkedMatrix case_71_27 prime71 grid_71_27 digits_71_27 (by decide) (by decide) (by decide)
    sample71 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def grid_71_28 : Grid := expandGrid 0x5c8012184486843c302a021888220e7a666202401e2a820a2028484e047c7a4694f02c510474a828b85120814211e9c8c1390051b41270400687e7e58022a1a1a0c4e0438e9e999901121f9e222095030d88313f1d3d3e388252508a4046522074567258d0f4b8d488546c60005049e1a950b0b221e891e21031197960c0187851a098e12079c988c8011200d041800119e1214029a209e059a15089720b92e222f1c27253f1c36312b24271d332f2e140214031025061e3e50684644581a742a145e60d480fc407468c8986578d1f8ba042010b407e043a34724c52581418365518b961b8083bb151835240c44352e3a051c171e13172c0633011e2c18444413020c0b0734112e281f1f2a383b46080a0c2c482e567e181a74a0f8780828bcc83c8c144885002508b844e004dc6864d474c45d18a0e0e45c4c30806cc9001cbc5829b1a8d97168a1314352e1a383e3f250306250a0303313e060818224e1a785e440e344c22245e5aac1cc8f019096098a1e96949e4123144186025422702e72286842123e7e6a7c442e844c561220363036544ab41440c8e500a808404c8118b4f8401179c0e1789291d3b273b011f114502268c804872448242086a807a505c80445418fce0781c282898f8244480b8285c1171919890aa2828b849a9121a1a1231a209b0586988580190d050a81168c1f1e1b8b869b9e211c1e9e109320931a201b0f171816373b121d20402c132e3e41232e4222013033544c521654045060a048d848984d14f4b8c488e95910c9c88a10b901997059b0507123a041b5c3e629c2589fa106210a980e861a888d18009c148b868e19128f88828d938a9704989ca1118c1d971c09228b8e9f1da2951c898914980d03210b97829b990a160f07221d1238144a122832a00455185414dcc850b0783910e891c0a2509141950022a8c2a0a6e6428583c1c887448e0512848a0ca801154615

private def digits_71_28 : ℕ := 0x9c0160005aad00a000280e8ea0591068f3c75e2666c9fbf22dd6af28f2306747e0991514e2013094121aa612a5a209811cb450372bc2165a50faa68250173a94e8070b14250c580124cede873e1c2b65a79b9e32bc641447db007e00d2d2e01f9800b1c80627d9a300909a30e79f39190d0042e1a2bb88f16b11f0990337184ae2a605351d0d8975495cb440ac0463e9560e2e1d3a5271a10c16c40a58314f990a0889146b562a4a6ca1e4e643c46091b305ac4daa88e80bf8c982af32021003e151005ce888076f401c76696b80075c807e001144c1c01f7ea4180583943442f802b0e6c694026ccba52798018899b9a7098db9781de847a2c81536c2005804533c7ab19ba269cb016ab47966c3c78288956ad727e1bf887612560d8a2a74e88320910aa50c20d451f091c13ca479e2e00d002d0820062b00462c0070d406002300580183ec8042570001068ee0c40071b2c7a6e3283cd5221149d5150c09e3c50b4e2c8d01d2d52a9c1d4eb5f2f300c13d4b0d4911858d443cc9ca53eb57858ab822c5c7c4b103047a01ad403f0068c9300f8d8058b40462405a80400189636014812801aa802f4e800e785be04d5608588500e4aba1b40cadd1a0669a28286613986b86be3a3cbbd6e6e1bd605da3846b233e30415325abca3c8c19d1f826454538804c250486a984c002d00c409d004490003040056c1e00062004b376010097200f3a8cb52005aa0a308c19f828251d1b4e800af3d0600058e83bf468452e27045900a14b0518197840ee4f9d1475d9a7055d1b0ca9d243ed15bf5079ab73afc29f2c4de0f3e4c745168d6158c620bf126453b1e8030b040d400000a0007400ea0591000d003cf1d00f133300c9fbf22dc01a54a97a386e8b1c4ead89d603cf858a592ae330cb815abe14670e511270d9f9a5a5df9858e589f668ce1e2c117b7405c28b79045a538bd8b822548c48251385549231a6640f98020018a6ed0b0e4221aae7e51e1d60e92218269d9b290463f088dec404e8c1a36f1e0456b4b1c3615b460c6d4ba86c8099584828e5428f233a3848d7255eb02ed1c235919f1820a991c6c0163d006c0465079a80480108a4e015150c0013c78a168074d88325f0d8324cc55ae6a01d122c44b2e76e53b171057c51484622531182d626d5447405fc64c157a72c05aad5abc01478023000ce8fc1006400a8a70020130802824354c200d9f9a5a5df9858e589f668d42a5cec69252bd23d60e0b04531861c580c308562c0a85ab1c2e40c8cc23e1512e7445dbd38ecd2d7075cbf04513073efd483583943442f93802c000b55a00b9a2d082315918b0e1a80c232c60fb284ae01068ee0c402d5f9a324df1b58b631202d50312c6d48128d54017a75e806000bb470011ac0119f00304153200c16b1027489203042b60f0188966ed0097279d465a90e2c8d01d2d52a9c1d4eb5f28000a03a3a816441a3cf1d78999b27efc8b76c01f8034b4b807e6002c720189f668c0014e580b55a71b2c7a6e3283cd5221149d5150c09e3c50b58005a0189b540223a0005f808c982af00b5794791833a3f04c8a8a7100984a090d5308207727ce8a3aecd382ae8d8654e921f68adfa72c05aad0201eb02ed1c235919f1820a99016cfcd2d2efcc2c72c4fb3469c0160005aad00c16b136aa23a02fe3260abce2c8d01d2d52a9c1d4eb5f01020139602d56810204001

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def bundle_71_28 : @CertifiedMatrix case_71_28 prime71 :=
  @checkedMatrix case_71_28 prime71 grid_71_28 digits_71_28 (by decide) (by decide) (by decide)
    sample71 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def grid_71_29 : Grid := expandGrid 0x7886327420085c28701c560c40343e361e204c08385c2c24785402105c7c5a7c6c7870e50ccd08717969c94a31fa19588170a2b0c0b312c4022600216105c140c1a363100eca1f101599831f1e8fa29c20133a211b020b128c706e5270140a06362e404b08485808c83c2c70d40da88801d059021a212078d8f9b19910617192183859f999695119b8da193210906070895959a0b8a84160f1e0789929dbc33451108251436252c3c1f16091f092d180315093b123502022e565812886c1c12342e142090e47c28800cf890296a01a8ca09b3c158c30662e2c8440108c5a107474a1081899e03301f1d370b0624241f1a00033f373a360b43461d0f33371e323f0334001b440b36283f4145122638110a0a5a081602003234ecec0420d0c4290848b45c7060007c306c5c70bc011010c44105011879081c482110a07c3d18803e1881c19100b92a619154221350d1b0932023a04233c2231453d1d4e303e644e2a70820606145e681a3cf108d0d8391209b221d0ba521102536088232267c64243a108c460c442c76420e226e32040c0e5c2070622418ac7c4d090814f8f0dcdcbc4030949809e1c883426203a270b1b261340186c38181c7e0a8a3c6e0e38028c0704d0f818689cbc28f0b51504d49c34e06459f150a1c851806218b809609108a0f1489050f1a8800180e1f9e051d898ba00d8b0c1b05879398879910a18a211f4205361a431e24212b06051a022001053523212208100d0e303e440828147cc094c0dc50cce058d898602140a0c0d0e1622a0059f1d94138b003d292c3c143e6c98f070c9f0a809f98011c1d1c841998800a1b09069a8f839e1c0180110a9a961fa2990619089117869e9387071f8f9503a01684811e018f00958c0f0f93331e0d38155e2838024654151899045cac60787c9998f069c0aaf141c01232a0a8c4c822e56303c3e4ccc7834e05578a0e0091950546264117

private def digits_71_29 : ℕ := 0x10c014000540a00e12405a3da360260c1d8c814333afc69315061ae48b9a2f16181b20e1143a18f1f2900808104a8a23726281842689d028ae9f31851831a884c0104d0539406161b626e213110dca8d3c3c0032435b815415b0028011362400c2600c20004896007011003634d423900a472200410ba5d15a01560c7023480eb3723810650e002e42095bb36d42846050e98641d82a88708923e19dba4e40c1d4a308a31ec121b3a4012a1cd8b972230b0f0e4c08536b8f8044c96c64c0078010000806661f804a0c0253eb1743007c8001200a98005c01724050806c10386071802e1430e0a7eca3438cb1a037cf4e9c62916413a4dd8b5a9489d16fc0bc4afc81b5ec02ab050ca0150289ba54c412b162520d6e261163e0d6b620e21a229040c104842917a4db302318da42030ba276012808ce598084b40206e00b17244c031005001b50bc01d8c3c00280bd7bd00e5bb78295d34360864422bdea50e1d6ac66cdb0b503ca3321149174e156c40cf0daa5af44b52a7113f3628536649412244e8bb086e80a472e8d448cd40140088e3c00b4d80603401614a1e808c020a72400b0734012007828e002b08c1b88dcb0b4890b21283c53c5435a9358fc991824cc0630249802ca1bad2a2cb3672000a10e7d01b1c2910086b922e68bc58606c838450e863c7ca4020203c007004de2501002003ea80210898d002400f3430010275c01fac3ab4c80870d20a68bc42a7cb1a8a5aea21c44094c6488910e6444a938cb0b010e7069b1e7d43d784d39f16511324c319a806613a950314c56f15b83069cbc28c648be7ee98c08c619880cf53b90838b3f42b60c31275c2401016801e01a360260018007632000a199d00fc693150400b7628e3b8a8193924009b94679b2b88d0044867071f42680227aa8db77ad8a226c48c266101225801d01802e0b4636a45907a39d43009c58e343cf858ce18c27a54f8039199a502005163e55ca806c86c0850c918723c943325c0b21a4dc93068120f4b049b088a9229441cf27282232840303943490f851d0d5c28a25ea62e90a430861b3900050873e80d8e14880396e01bc1009403a686c10018022115e01ea50e003ad58cd980070a2bc4714db782a44ae24905101031a1f747c1a9266168e4c0d6895e50787260429b5c7c02264b6343280540a86b80245c01a005e2c30300c800708a003a18f003e520101000d8a226c48c266101225801d987304191a2e9d9873c200175cd0e2982393464449ea21e61aa0487130f10000b330fd2834a7d62e867c8092a600172e480a16c10386071a18028000a81401da58ce59c25a81b962e489b1286d42f3b1878280bd7bd02d4a2238f169b6034b0a50f63414e48b07349003c1471b007200001420039f0080d801c29100003c39378960043ea90844c6891e68610275cfd61d5a65b0b503ca3321149174e156b8490168f68d8098307632050ccebf1a4c5416c00a0044d890030980308001225801c00186500a814e5bb78295d34360864422bdea50e1d6ac66cc7800e009810a00dae007c00044c96c6010d7245cd178b0c0d90708a1d0c78f94804041ebc269cf8b288992618cd403309d4a818a62c3280540a0201b3900050873e80d8e14880016c51136246133080912c00f0c014000540a003c3930214dae3e011325b19b0b503ca3321149174e15681020219402a05010204001

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def bundle_71_29 : @CertifiedMatrix case_71_29 prime71 :=
  @checkedMatrix case_71_29 prime71 grid_71_29 digits_71_29 (by decide) (by decide) (by decide)
    sample71 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def grid_71_31 : Grid := expandGrid 0x5e7a1800567e2c4272786e5c1020580a641e84040e383216686c2a183c76022c14c48488d0d1120231e009f2103989c9896228032303e330e48203e18460c066a5a4ee0187448511089fa121039c8d121a83432c0c3c0d0b082e527e70622c061a2c725400c47484183cb8f8c02cc0b0a8b0b88998c9b12160f8ba1121c0b0a09178715a21f9a068c0980131f050a1194841420068c850e08050c05800e382a09381d0f2c112d15151c091f1e3832371033042e1e0b031e281080147640820c0064167a2c70c41c0844c06c58b8da31c048a2c2e0482627264746c0288240680605cd06180401c3293d130d3e431308362c27020612370c1c1b42402c0c34071146402c2b0645370d24011a1f231a010d528c78760c004c5908f040506c14002cec284404d04814c4a85d0824cc94409c48e1151904390cac5cf428c8400d049060da18b959e993f3729301a383d1c26360f280f0923041c14350b5e0884647c50705c46141e1c522010c4700d0a1048316830f8011411c103b5472340e2a6c484c32700444801c66025c8a0c1a76807e60505c32ec10a4b0b440a040782430c45c345c8ca1da018b62e3c412d1c3a43030f346e8c7c50320a602e30140c0a327464a01508f01050ace0c8f510090400440ca514383941b188c928c9a808f0a0694a08d858c211120158287809d919c05861fa2210205920f86219b9708090011810529030d3b413c4044040d0e203337043a1d45142624223b48267e4a08660ac8987ccc0c5460bc9454b46021198a29e150f989a9598031880950518063b440c8a6c59c09968914010196921f970991888415850f83150207800f839922139c83039c961c010e9e9c8b1386a2a31795889c0b138a919494839a9d110c09b02e30112a15367c58684c6094a068fc54e888604d8171808950a9b3e2c3426304a50347e2a74443026c0b8c044a854d9f161a131825281a3f15

private def digits_71_31 : ℕ := 0x7c03300045b200a9cba7479a181f14a9940f8f98111133a2ae4923470938208fc5b92cc564002205a06ca4a123ef20b05448b215af1a467ccd68382de09444b5b2d2c152297c80cc05a3601230e8a8b4add6be8915a851caa0801c0079b8a0022700d898000e5181003d7448cd52a3629de4354d511b1a9631e8a54f1b328863d0b01e0602fe2274e2013d60893c320b1ac686ae1438604e097a756b076e80344e19a3786c1d203c643444a91b885c2923158946ba1035831047140b68001804c1a28054fdc008cf802d3485f3200784805e0198f0414014510108040162aa70240343c9832e7a21a0c3aa4a8a6035d1b44c00b25acc2915aa4a090618e8e10f542924156270a7d98116c9c2c3c606965e50b82563d08f468448807086a43034a802f0c89544b8f9564d63334e703b61c0158052c1c0024e802270006b6504404200cc02c348000246200046c994a0000d941288cc357c001b57891d3e891113b208e08c2e7c53c2a68f87570e29b7285ec00914b2052547b2571813e02e170410006b65b14d80725d4b9650000e003d3b300cd0006ce0019508230060002b166009926a01f2f261c3003018ba064c8a8e8a8d41368998ac40c14c108d1ca14ced52e702592270f85860025bac2ea8abb2e811408109c3d248d1c24e0823f16e4b3159000881681b2928c402c0094f2100b5d8060d4043722590030005ac5a00a89020191f0c8e28024311854e09d017cd1b0b47005c544cdcc381192013ce8d350068f1d2c7c729165800d84b5c1e42bdb372c252277c24e0e227d581647de08410df3b04e551d6491fc478d87c6182c61e0ad134106087c18cc553900e9d003c01a181f14015006503e007cc08011133a2ae401c3af09bb563971788712b810ad73530887274c6c230127120264582be6b0470f37142276c4c03946060bf1a557350e697267abc48a330dab740d50c33ab46aa2d1408280608000201dc2400d639450483118441c17051c99221d520820d7934a6c8ac82ccb0b370a22b14b18977265317090568c0e198137c89699348443b0ec532d7ca96175455d97408a04084e1e836402094008c0186af80000601abc4801d3e880222276411807ed84b660add3f8a593034230046086912d56ea18a3259c145ae028438118ac4a35d081ac188238a059f66045b2248c02384013800411f8b00e401662b0040022000b40d9494010470f37142276c4c03946050c21c7da0c0ab84842e21516109ce005a3e091348d1808c8059c569da034c1a2aa7ee233e5a690be64784af663c10528a202140162aa7024f80660008b640072b52c1c127489c0d6ca08c266b0d20048c4046c994a0030070f4ecd9a06ce0ca8411980562cc9926af97930e196002e015157600ba0008a0008109c3d00c56253c856bb60d61b912c8c0b58b4a8902c8f86471608c2e7c53c2a68f87570e2aa72e9d1e68607c52a6503e3e604444ce8ab982007001e6e280089c036260003946040013ecc08b640d941288cc357c001b57891d3e891113b208d880580128d740040d00c1880047140b00491a3849c1047e2dc9662b2001102d03652506c25ae0f215ed9b9612913be12707113eac09f66045b202016175455d97408a04084e1e81823879b8a113b62601ca3027c03300045b200c56251ae840d60c411c502e08c2e7c53c2a68f87570e2810200fb3022d9010204001

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def bundle_71_31 : @CertifiedMatrix case_71_31 prime71 :=
  @checkedMatrix case_71_31 prime71 grid_71_31 digits_71_31 (by decide) (by decide) (by decide)
    sample71 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def grid_71_32 : Grid := expandGrid 0x1e86507422006c005232602a4e58622a243a805e504476846c342668125a66203864b0f8d070ba182801f998e1f8293a0978d421d260b20483860283a4a0048888678382498e03a01b111a1b1c861314228d0e35180a001e6804802c44203e4046262652e49cb910fc10205c242e088951b8a1e1f18a3152183999209090992a2898e181b9d97109d999315101400a3128c96a11694001294011c0ca09c0319400f1e183a24390e2821123e273b0b3f2a353d250f0730205a060e006a7e1a56467a188c5890f8b878eca0a06cf10158302913e051812701840185442488a56301a3c0dc8911113601242a432220372d27093c1936210f1d3222041925452c11191f1b0b353e221121183f2624304500383c3e7c3064023c0e51043c0cacc4c048cca06c90fcb4d0001044c4c000c83c5ca40cf91914b4948cf48c640ca0b4046580e15200a8f12982c37313a2945190739101b450738210340283d2c00522e0e3e564e10780486320d10e470781d68d8f9f969d891a242c181084400c7e088c5a7a7a12124a56141630265c1c62425e8a58708a425c00dcd07cec6d08c4389ce0ac38bc2030d1d1c2c430938301b1215430e404e3028765c3a5880046a28005e547640406910742d18e86c9890b90cec5054786111119989ba09d1f95968e8893961a189b94170d088585831f0893891d17052287200b8898900e1e229e121b8f093c2f1b17340e250e450f420b25213f2d3416233534312b195c38184a66600e90f0489c30cca4a90860c18041e2181a298a2821f910d011a9091a724092a38001805105019222998f2190871f85041d188c020784a00d1612830908181683010f04a0209901049216849d9c918e9910101b1083a20318808d2282198d882524071b071a6e5c7e0c20170050849c5410cc6c41292038d838d372e3f06100b8028424e2a0866362094901c6c1c69b971f830805c014212715

private def digits_71_32 : ℕ := 0x1080410004018002201d4e0078f24c1a0186b1336062051a07046a970419338a754be20e44ac2a8ce221899c016491e3804e518a3eb02346459b284e90f363689a2e4a01ac28d00e995c05ea7106428850c90873a14141008548006002151801a2e00c09802a1843000c4ab38a0d2812625286707df2b3c5029080e8344885468738b5e0e3abc1c45e91ca0491802418a5fbd5c91eb07834b864b0983218c50334ab5217784458e887d30160806387a015174ed10357a9dc3e868dd237e0060024682803214c808c9403934e8ac2009c9807601a8e8c8c02d78b15007e29e0942fc02124588a66a5d6a2024d78128b8f271888a2c2668b291c0c28b745021c00bc22c24bd02e3d0a08100622a05c5208e1e94ebe303c73e743a0027e4d60406b172d468c9923a507143714f81528e0466a01d806e9c30082000153c001220e48008010401b18040356c1c02b62087b3002ca1f20d60ac044563304f232b2e357aa1e6c41d1e6993d2c992308a79c082e552816ac943658bc23a0e9982b110ce4415011b02640f150c3d93220a0003001233400f4d00607c0213c71c002e0163664001203601540321da80769dfa526356924029a9e063922066bc910087592a210cc2f84edd114a3c7ba622d02f6ae158c582ca8d5af23091aa5c1064ce29d52f883912b0aa33888626705c02700d07bd0068000701402c18be0800c011142a00440400093056b00801b19c2e64cca9518c4b2420b053386a4c110609985340a19708a9ac420d55b476cd00b867e2a7831448d4aad1118cd229b54d95a618f1c2c10e57b98aca138660d93c08f5e386641d1642d60894c340c32eac4400075380000078f24c003400061ac0099b03002051a070401b2cbda83642c04408b5a347ad103c644db0e54cc8387d0a2434684bab76a41842a31a2e604ca8610c1b80885192f61011436c315365ae87455476196262410e4ad13238828c180200fb05a0c90e4b0c84418e092870252241608c3d74190b28a28c03210209e3e5020c1a9c524045d08f8d058447829c4472883324c91e0c611570815097b570ac62c16546ad791848b2800f9000d404158088805801982780232b2e006af543cd802eec8a144c92be78105bf1e39d908c049ad3c962235ca1585528ccba6ac0ba76881abd4ee1f4346e91c282040181aa403820019006714ea900f8010722402c2a8c01c443133800a41842a31a2e604ca8610c1e072a6233f8ac1f891a0841762c98bd4aa01c51c5cd0e61121a04cc9f8c24682990a663257269d15849c9bb6a3a3235af162a7e29e0942fe10082000803001abb6e9c3410054f02441c908826c6016ad83ab62087b302a01848cd1e9a607d09e38e0bac6cc812036aa0190ed57806a01c2b180160b00546805af2309005d3b41ef4d00701560c5f043222854440404982b580441d1e6993d2c992308a79c0880753801e3c93068061ac4cd818814681c15200180085460068b80302600a8610c00018504080302ca1f20d60ac044563304f232b2e357aa1e6cb804e01a206a01ea700e1f00868dd2300354b820c99c53aa5f107225615467110c4ce05c33f153c18a246a556888c66914daa6cad342820401802017b570ac62c16546ad7918481520c21518d1730265430861080410004018005d3b440d5ea770fa1a3748c41d1e6993d2c992308a79c0102021410200c010204001

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def bundle_71_32 : @CertifiedMatrix case_71_32 prime71 :=
  @checkedMatrix case_71_32 prime71 grid_71_32 digits_71_32 (by decide) (by decide) (by decide)
    sample71 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def grid_71_33 : Grid := expandGrid 0x8c2c063c866c181e745674861012781a68328032183e88881a1a7c3e40241834fcd43c60dc541119a041784041d1b189199180c301d0919862e282e204816285e68282c98fc4a282109a0f9f84080501898a352e1026453052200a7078826e666c46846cf8e4644cbce118a4609dd168b0415908588a1988f8a8f0e030fa21f05a18183a1979b1e12a2870322992306859f0e09938a1e9c090c19181d1d8f271c3d2d182a2f0629361809423e0824084406421b090d24176604628a528636168c043a3ae48c0cf0510840008099a00909881311e461a80823236408c3602386e89105168116974307350c2c41120f3916112f08410432102d163e061f121d392e413c0f111a2f414502060a1c4121091482605e02220a261604c480583cc03454fd0484b484c0d8742ce8242490c8548c6cfcb118540478e86c34b0a070ec14f021a8a088d1719a5322345262e4207263b0726432907052b351d175274765a50580c5854460c302642d4fc54b40400d8a208187869a1f220a391a162a6a067e64728a40302a0e4c183a7602083a780c1c54203668ac6cb8f408f848101c04b8300078342408514813b223b1d19201725382c6a16724812486c300400662e8c40522c2090e859048034c848d8181c94542d10e0d1b9285949f079b219b8791910f0d18131e801212a1021b9c029ca1948e221d949387221e0b031ea11e84881f83c61d293d322b0f3b20191d00461b210746003403250724333c065a1a2a12682c1008b5108c54e8490058f540813969f9f1790920c14211a040c953a09133712081c3c81e8581871d1ca21e891ea299809c9b8aa0108385129599228e1b0297898b8002051f879198019598099220111481971a128e129b0896039e169f8caf251d010c25705012842e3cec350c1088f0b4fc657928e808612b8280942171e761a860844785a7e32bc9474043095c1404a10b8f3b0d430422

private def digits_71_33 : ℕ := 0x6803200052900018d132e91f8b3c91e8084181a638dd4967cdc1a75a657c320180255008e2536098a94ca41c238d03ad1500c8b040552f7c0cac67e1e1065440fbe0a4158426c500d48e973c2eee0425ed129b2a94d397465300740228b7c00ac400d9900368453d00a0d1232a82a43ca59403245d83725d0af7ec8dc266f899d2ef51b060b149472cc1ad66a971882b1a412c9d7a81420aad610e03b6045c291105e908afd8c46e0c3215455b92522488626fda867e181856424ea762022807410a004e061806c5400628608bf00f9a007a0031f7874033887ca008632138266c0144441b8188012151488b020ec23364818f447a786ac12d4407269cc07182891778414ae3c699014a420c368a630852c072912859996a5592d548d51884e00285619018651479a52021ad3c3c9176a0070030cd280227803e520192f00d403600c803f24c800e76c80237235837011101a210422530b4e2712e514336d1ab774d4a10884d3294228e012d08e4100e5d9378757ad6e5a2802280b387e08796143ca36784099b4c792036a9403a0114b2d00b1e006c4c02452382008600a8770014986200daa38f840010e18a360362c06ca231088111a70225b441ef97b5422c4862a1c9ae88c89047a021878065f296a9df447ac9f07069d6995f0c80600954023894d8262a5329061801300fd6230119d00062403e30be1001e00a2c8600fb84a020066e3d30006796aa5f0c7b4109471e04950ba5b095b920450806f1a0a52e951bf620878f4ab5fa67c0933e58b15200ab1ac626d12124aa219b42a633a17145b7886100333196b35cf5a4438f121f7a148336e880a37a1c31a004cb804801f8b3c9003d0002106000d31c00dd4967cdc00e1a2d32736b4ab20eedfbf1cc569a202128724d5d035a504b21a698bd7099d4516f8ac46cc8da114f513f42a4f9e74352116e858377aeda9c0205f40061103b1ee80a3030cf09020101e6a916882a202b03115b2244f99350a58b847051b110840f175cc9da72f0c69b3c4c43440bc9440ae893a7c441b3285e08b14ade1602ed63542583c032f94b54efa23d64f83c44000d1001040044a61680380138972011433601a356ee9a807a64e1f666d0041470b3d190c8386cb04181af5d4572cc586626c3ad62e83137ed433f0c0c2b2127539a6405290069c02d3201780864030000940280470025360803152994830099d4516f8ac46cc8da114f53907084e2128913a420b5a3e3ebdd2021192bf83004181accd846ec58c57410a27030db150c50c117ef9a3d0c7de1d6710f948632138266cd0064000a52001a8e30cd2913cf94b25e01ab664fc9321ced92372358370295d452cb563c6c4d2291c121950ee1498626d51c7c203808000cbe5201aa700fa2007ac9f0700189bf588e33a0625f185f08794590cfb84b003371e98a10884d3294228e012d08e06344cba47e2cf247a021060698e375259f374c01d008a2df002b100366400da114f400134c80a5211101a210422530b4e2712e514336d1ab774d43002601fb50c01f86000c2806424ea7000d3ad32be1900c012a8047129b04c54a6520d33e0499f2c58a900558d63136890925510cd9a640529002003c032f94b54efa23d64f83814cea28b7c56236646d08a7a68032000529000189bf6a19f8606159093a9ca10884d3294228e012d08e010200d3202948010204001

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def bundle_71_33 : @CertifiedMatrix case_71_33 prime71 :=
  @checkedMatrix case_71_33 prime71 grid_71_33 digits_71_33 (by decide) (by decide) (by decide)
    sample71 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def grid_71_34 : Grid := expandGrid 0x54706e667c485a36328a105c523e3286024802561c460c224a5a1c3e446c1246100040e0244479b0101120f9482a2a2950a89ad1629213a1c7c0a7844341c581e245aa0305dd0d8f00878915188482a0910b260724443031280662086e0842345e400454c0d850001d11186c7875e2011211e1214a0160102970da187179a8b1b1b0f178b15068617930e830f9a1d000210860993a1809b8482139e9a97bb460417341f1a20391824454546023c4544071c324401252821360856542460645c8450804678700d1848a8704cc5a9c03160740361d4e727e381c5e70244c8c582422c89041c9a94171201060c1720403c2b3d3b111e1a42223f30053f01240b3c393a0f100d3c2d43060c42052004103117808a1c7e2c5c22185c4cc898c8482d04dc410c48f0cc5d0c44e90878511484c8cc78f118b800e8ac0098644068ace08d11b9c99209b844345341f0500150d440b0b450705343845012c2a580a206c4e6418781e5c3e008615043c5ca008a151e0712891739351d400d467c747a5a0a0886046e14202202887274788448463c54805e664afcb09c68c4409d002c5cd401000878dd222a20c842c1725180922201a22065646481a1222764a340e4844523800b800a4d108387c80808ce800c01470e028b5601990695000d8d2099968ba00f080c22160012169b9e829a231aa0930fa1878a179c00151400001b08909c922e24411731280b00111c331c44210820360011231d29340e055e88025c70600e28a4101424f4943cb490751a1131c158b99879894980ea191941ca61700254a325464e0595910a13190ea10e079121a22090228221208b0b09098f018d9598111a101e96991286088f00119c0f228094029b0b981c2110230393818f159909223a051d383406445c48490904b010480c78acc84911d028e9c1a03222e24248482580824063c56642488e81474e0d019117121242412c0412

private def digits_71_34 : ℕ := 0x5403d00062b600858b5890500036943367301e0f0648c0964c5b8452f19868c39ab95e7c79d487c24542fe33602da1321ce580962e98a254692a03650f847ecccbd580c5a6349618086ed01a124219654157b85ccd70d30611805c002c08601a93009040030b9d900038b1a007009f084088735093b87c7d0ae58c43463a98990247da253c592816e19e3a350041f325198264e8b8c401019376a2228271960a7e38a82707122b58bce954ae91344a397081f10aa470ecab710f5e225c00b8038f86808c952803f1403906b208400080007400e095cd001b221080060419bc18f801932987a9467859e0c407ab38c9340724d29f5ce8eb042609185305ebc1864e038218fb17455e818ad99b28b1a0ab221d2c43c90014607dc445819d1010b910414442b8551a12b56722a2160092b3800880329d6807ae00264e01807400001700f40073038018581802d6afa29d00607ad1ce5f388ced83b2b0dfa960983892b01c22641211e5e1503840b4699611619f4b0cd0c5c682bd4e458a62f09f1a2a847240e2c3188ae139e188802e0014c3b00c40004814027290d580080104376012ba1200a8342e9c0068f9f162e406426100c900679983809823c5640a880c4d4c110b889046553871d018b00e6918308493183eac5826e114bc661a30e6ae579f1e7521f09150bf8c2000f0110d1f00540802acc00f0f0da80700028a4600b0b2e018a332c08806eb54ac661979b5258fba5474cbe4a799998810296405941e64d4e3d4ead52888d14c034c41825eccc4058c110a34f223e6ab0fa51a7a032284dd3110457c6249d52a58ddbc6781d6070eb8f823f1459050850b100d62008201000369400600d9cc000f07830048c0964c401a2c423347eb46b81e4e23560c8f88620c92f5e883151a79d885a3c6b07a8d705810da934820c2e7640bc1483de418419e183ea560e2ae83202815eb276ca2250911ebe44e83240200b03569878580d538f06e8cbd04990a20e01f3d7008a0610adb2c4e610a650314ab103cf9942890b21e591836e6caa34c585c10a5a01870f8b927afd807348c1842498c1f562c1181e0168e00e403e7119d806001d958601fa960013071256000163c20072fc5c444f191284e11a947001a36c2c33920dc3c43259334464c40f88552387655b887af11157a062b66e1002978019800d1873500e402f3e3c01d487c0048a85fc6008d705810da934820c2e7640b116c0d18a02a592e8ad22076cccc9408bdf8a1c412b922fa038446d71738f86c64a94fc5720d641080803a3825734364421060419bc18f8a807a000c56c00e11329d6bd70993b00e800177a1cc0e30b032d6afa29d028970530ed880481539486ac22086ed2ba12541a174e18000e00d2306002120098c003eac58200207c4347ca812acc78786d5c05148cb0b2ec51996045c22641211e5e1503840b46a162d62414000da50cd9cc0783c192302593146017000b021806a4c0241000c2e76400012af40c56c607ad1ce5f388ced83b2b0dfa960983892b004001e022154801c3b0055b8010f5e2200dc22978cc3461cd5caf3e3cea43e122a17f1a01a620c12f666202c608851a7911f35587d2957a062b60201807348c1842498c1f562c10146b82c086d49a4106173b205403d00062b600207c42a91c3b2adc43d7889c22641211e5e1503840b46810200abd0315b010204001

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def bundle_71_34 : @CertifiedMatrix case_71_34 prime71 :=
  @checkedMatrix case_71_34 prime71 grid_71_34 digits_71_34 (by decide) (by decide) (by decide)
    sample71 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def grid_71_35 : Grid := expandGrid 0x3e486450145c784a2002827a18382e687a3a7a2a78381a6c4242663a5c240a48e438accc84a88871f1b0c18a11e831d840f063f0500112d086436480e8854307462000500c890489109a8f0b901b1b80129a1c3a09432e3c1878487a224618684806220860991420d884b07484d02020993079e978a929c141095930813058a12898805158580930089909c9a2214859f0f969b8087190293841e818b1e9737221d1903403c413924301c35072c411b24422f1e0c333b428662008c60181c3e802682648910b010fcd0c42d18917221b9dae020f7a28066e2a0a78283a5a662c36bd008029894a50e4515411f101c04100b250743112d0722022b300d100a0e283942351d3638311d2000371304432f1d205c24401e7c6c2ac44c00b464b450e400c0ac786cb848fc886444dc18ad0c30d8d8bd18d070e04c14e8d03ce8ccc06860e1394011503001f1c350311243d072b1b241a0421140727223700800e266c561e043620246e500ea43c8900c0d81869e0514162b33022f36567a1262707860783e6c1a300a0408161a1e8a3e461e382c4e265ca0640004f834a054b4fc1c4cf844b8f8214131343271127240116440b4674165e22663870646a500c724e1a2c1a54381c88242d0cd8980904a4685c48acbcd2283a2920e9505889621a0219b001a819ca29723058fa08a8a9aa08699851c94170d84820d821a940d158d08890d2434283c1e100a0b31142b273844013f27143e26012644113c5c706c422c12f8e81c9c34886ce048c50d793031c1a072212181b8e0a92009384240e164006627514c808221808215a2881581949d009804188c18901090972299068b8e9c9e0e96918b1d039a9917230b0720811019879222219e0c890d0d1e179a061735281e46163480284c067070bccc38ac74bcd030b9a940f230b1a4014260338385e661c563a5e68185cd4a0791858d200a13019c1c2f330e2b1d

private def digits_71_35 : ℕ := 0xbc0220005a8d008d63e3ca94b658a91c372919ab5255cbc10845a470a4c9510a93b65d1a08e7841f8986414c2447972242e613f7c4840c2ac93461e9e2a3470521146044036719c8b0a2d805243972516b430428021996a084006e020994e003a5010dc8026e49c0001c4116e95b40110e0923829e1940591ac14e07b6624984610412174690f8f689a29b8cc80c612796a48a5d3a04a209992ec4d2620c5a8e6c7033a86ada9d68f44ac6ec97c0210919d32917810cccc35266cfab7e00f0048ecd006e75400210c0416889837001c3008c0213914800435a3588018384357cb00050a4d30e20ca08d26697396eca20a16c902a3270f25442852144a8f06349451f6834d8b5ebd1016a3523b12bc11e3eb8e3d521c99b7c74d1c2a4e096165c4b380755aa3850b96627c8ba5514c2c0800080361628018b00123a00d32483002700880398c640373d0403a40b1045010199074dc3244281f83420c2386a7d09f726ce075e1092c8adc98b10a97952229294310179132d20a0784d2196618a8e0600f4374e8f938c55292661c037010612f008d88086680418278f80120110a0a003b76a01b091b08f805eda0a752cdc94345218354898ad7c4de2b36a9a8228fc6c06ed900a7865490865e1b24671740126091120a13391691c29325442a4ed97468239e107e2619052740190091f1300fca80304c043348d3006600e1034010446e01e202e0150016bdc1f3254ebd148842508398257001393365c6c238857b0784da1e225529e243c3a316fa28752bc53746b95b366eddbc3e290b600f8dbb406450452b8f088631c2f1a04c0300d40a33a9d5af5a858b32e4d1ac00f8f0054014b658a8023010dca400cd5a90055cbc108400e3e45b458aa853a7e1920850f973e3c8cd8d12061185f1191350158b77c21bc1329c3a586e49b92700946051a339210d1a356ec78a4cddd9f411122316d9f8f22104ad56a40920200cbd8910140388c68d24960c18b00f922040e1556ac096850d8404a0c7a84c0d227066559352754af3c2a29d0a0cc077eb980a6e5c922165d4a26ead92338ba00930488905099cc0660083a00dc00648850007e001a106002386a00fa13ee4d8024a0d903b1528626d012b50bdf9762ad1a57c2d0a30aa400941118930c24e9948bc0866661a93367d5af4405a8d16900385200c802a2152700d802e8d0400e784003f130c8290021bc1329c3a586e49b927018b548420182afd23f1255d294e6409a5644d9c0cdc0986a65c460881f9e48ecd373aa084382d11306e1c34684e452086b46b118384357cb178044000b51a00201361628c5848e9a649062744e63196e7a0ba40b1045021dbc184bd1b1866a0c13c7c4a214143b76ad848d847d9004600e2e8000498004888020a13390074ca47c4df95304e19a469999c20690446ef101700a8e075e1092c8adc98b10a97a358f8f2a52d962a470dca466ad49572f04211001b8082653800e9404372009b927000015e880b51b0199074dc3244281f83420c2386a7d09f726ce80320122f02003330061a80266cfab002d2385264a88549db2e8d0473c20fc4c320a518b7d143a95e29ba35cad9b376ede1f1485b2f4405a8d020192338ba00930488905099c8110de0994e1d2c3724dc9380bc0220005a8d0074ca45e0433330d499b3eace075e1092c8adc98b10a978102017a202d46810204001

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def bundle_71_35 : @CertifiedMatrix case_71_35 prime71 :=
  @checkedMatrix case_71_35 prime71 grid_71_35 digits_71_35 (by decide) (by decide) (by decide)
    sample71 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def grid_211_30 : Grid := expandGrid 0x2cb176227a805b85350a4b1f52a1668afe7b1a344f93699ce900a36edb68ca536aa8d434d81f164982d6167289dbbc39694514fb589c99f24615e816c34c73a913cf2e2b12be2f89b9bcd40c44a4013155cea8260a310f7b70d02e316b24a052cb832517000edda21caa18d6c23778354e304d8c413a6419e2baa2c34911eb655530f3312d512583a5de8410e00e88e48dcc5a39281e0cd93c44ee23b2871937d3496a69a31ae734f210fa99274cd37cc3a763cae2991a2c7968a991f040b8b4cf53435d32200ff252acb3f1796053a11afca22834a3612f9a520759978e1cf4dbf421f0484b2eeba3e43b88610aeb9cd0fa313d285c0b6558f59b9a46952985329063f3d4103103d2a5902c92a660e2162f60cdb75500c8aaec02f0654d82ea57a554e0128cdde1a0d18a939aeb22b24ea56e34ac855f6a6f121b690a124d1e0ab5d31bb25e97f75f50c3c36d25bbd2aa31bbd033a100442d13b6f85f6319a58b813d256d5c9d8170d5bec40c02158e0cebee61c16bfaf995019069b9f84497cd67f1f4b76723c5f6a9e4d24ad098f99870496d4c2cc3dac5091e4d1d6f49e5d5f06730d15d3a4fc4d1380b2174634e7077b000e075556afc3e385178128d446c33815cd578351eb4064c9ae41964e0eac5b0994901e9acdded65e153e15e397d82a13072ea1aab4bca34c0790a8005e1c592552dae6c85594ba97da39d0ac85bd3cd1c2480e72874e24563f34520b186e8b4c1bbc8ab89cc5d81b627923a4807e704578f2704ae68da4b713a355bc4b33ba7803d8b1ecb5723a7158a071d3a99570173d01c18ee7290568d6082c1c49520f571034ab8de242bda01142372ee64eb5e3c09a2de93a5757018947c0164d4905b49adab68c21d43ee62e5458c112066b9048747c70a600fecaf82d40a33172a2c60890335c8243a3e3853007f657c16a05198b95163044819ae4121d1f1c29803fb2be0b5028

private def digits_211_30 : ℕ := 0xaa002b00017033009da9234296a27c90cc17a7aa0d723459a1b99ac37f0895c60e9fbb6a028445bc39751e7b06b4349b6fb5563c6a0a306fb28526149b1f6c429145401fc0698ed011080a8b78527d23959db3b36a2233a8271bb74caa5a5d252e2e683993600053008919a700110900c63a0056cac10b003374383d4d7d07336d0b28408a3eb32044849461484f7e70b905100c8ecc02cb0d1e599c754563781c0b9bcab99ccc94ad13c77c4db19f201bd1c63fd26dbb606e901eb33c043e8b4ba5051a2d805c9d82bc251364bd4da31456a1aa26171fc60074004b779100938e1800c82100ae698c8e8a0092ae0003003a1432c40063bb941800821c98c2013e00a9c27990677eb0739c6e5881c9384e223c70be8438081c7e1990c4627d539a4abb285c2697493bbebb9aaa2b01703311af9d5a9ca057b0be17259b2e78801cc661d05dce5db3abacb368644e570c97778d68394542c218587bbe00a6003f2c9300547600b925003b6763680001002b00221e200034c47b00001fbbc13d002d7206066a4cca2dca2f70b13c745784c0a2657e0e63b67db151612502c96bcb10cb495cb0159fc142b3496f9a891bc3273062b04aad80312e58c64f88045680c344678b5f005300893b120078aa00c6cd00c32a859c0032002fab410016c9660072bf7f572c004d52a55560bf9707aa6b98252b191b9a514707cac62d09a967aa8a243f368b206b08272ab14b7194d1403a4555a5b9ae8e7d470d0895c60e9fbb6a028445bc39751e7b06b4349b6fb525001300643e9f00841c00566f008137694b009f0092393b00689977002761cf752b0008b1c6669fbb1081c022538f251ecb073a1a403a44c08d61863e2abf802fa7772ead6c324679cf965114c692b7c3541d8b3d8211235d3290562f877d708229cf1e0a937340193346761713950a707b788ea0a08e1249bab3c62e8638b6629da9002342009600a27c90cc001700a7aa0d0072345900a1b99ac37f00abb39dc1cfb863c4543d9764c764127c2e106fab584c9420565734c1aa584e72036860538919a71109c63a56cac10b78ca99c69f3582a6937b35990c007590738d286d2d9c4108b278413e9f36ad3dac380100d25f169e2b192b0fb996489042c11f377471ca94c868289c1f26a69dd03f61b671c5a1ab2621281347af4181c77d54168d1ca27256cb380749420203257b6ba0926e830e94d1403a4555a5b9ae8e7d470d2d72000606006a004cca2dca002f0070b13c0074578400c0a2657e0e008392942f32b82931135c198b0697d156c1796fc0178568165a87525889aa20892c91251364bd4da31456a1aa26171faa2b017033089500c60e009f00bb6a0284004500bc3975001e7b0600b4349b6fb50060538919a71109c63a56cac10b2111b71ccecaa57d3b9f615d6e391f9f175dad26adc42582413668418b183792c6744b7791938e18c821ae698c8e8a92ae033a1432c463bb9418821c98c2013eaa002b0001703300bea63f2c935476b9253b676368012b221e2034c47b001fbbc13d015f53893b1278aac6cdc32a859c322fab4116c96672bf7f572c9400d100403a450055a500b9ae008e7d470d002513643e9f841c566f8137694b9f92393b6899772761cf752b63b67db151612502c96bcb10cb9da9234296a27c90cc17a7aa0d723459a1b99ac37f600053008919a700110900c63a0056cac10b0001aa2b0170332d7206066a4cca2dca2f70b13c745784c0a2657e0e2500130064bd4d00a3140056a100aa26171f000895c60e9fbb6a028445bc39751e7b06b4349b6fb5965114c692b7c3541d8b3d8211235d3290562f877daa2b017033010094d1403a4555a5b9ae8e7d470d0160538919a71109c63a56cac10baa002b0001703300251364bd4da31456a1aa26171f63b67db151612502c96bcb10cb010100aa2b0170330101010001

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def bundle_211_30 : @CertifiedMatrix case_211_30 prime211 :=
  @checkedMatrix case_211_30 prime211 grid_211_30 digits_211_30 (by decide) (by decide) (by decide)
    sample211 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def grid_211_65 : Grid := expandGrid 0x8493682399796e389d96aa72d42e16de7d5b40aae6046695362cea52986c190e519239f176a22b2ae4f49e6e934373c0a4baf596e0391549c6599258209314c92d9019d1847f342e076940abc3de0847e91a6f18bdaf1d59dc578d393d80a4cc91258172e46c15660f04d855a0282190ddc540e233116c3c05009d22ccb8ae38eb7570d3a0fdc3edf628cd0e24fc686e918b2d0b8a5983b4d0b462ed5dbeb5e5c4b49326439a9953b8c8cb48e66328983261f52a055456bd1322c1b152752c85cfacad5e5cf21da4ed1c0a03b540d74b580b224f0e7c7ca3236a4c7c3f58a770346815cdd218905a75292a16a8aa42d10c692c7732912c14cc5c7c5aa5cacad21942fc0050024a1d2b09e104480cd3626313cf521078c3c7b29da925d6e724949a84cc87258662c7d11bacd1e26a959f0e14d5748d045402aaae70d1656be555560747be1c2034604d1e1a7d92b851c4185aab0e2642bc90920a95e59cdb5b9a63967ee7a5a548c187e8095de943429b966e24ee8e206bb700e8c372fa54a8997710f334e5a932ecc901cd277084254d0bb7c2668981cff0ca5a224c1c25866e6917464a1050329d6438cd902e9e2cd10dbba372993ac62880898e666b5035888270724130945495bc901a84660076895df069909a64c8ed4945f53a1e88b064ac35da02a494c00538c5d623cc4aa96d99854a50f54c81b5ac0e1b7833a53531b02c7816ac682732a69bf34b31dc462683556c345520ba7323eaca0dd288d7aa68256ae8185482a510ce10fb0620e22c8453a6e3b25b3732e4cbc8e925491296872c7cab8373d92bad1ad61984c5c19a0825fb7ad54674690ce1ee024488965cb15af32bfc3e3418260520be8bdb683cdca582b1c25cc121196a48896d5875daf29753fad7cec3c76a142db2666e2c844b6ac3aed794ba9fd6be761e3b50a16d93337164225b561d76bca5d4feb5f3b0f1da850b6c999b8b2

private def digits_211_65 : ℕ := 0xc100b700019f5e0025832396678968395d4d187ebb85a267567ab4d26ba6b864b0215a8e80a64b0d269aa91d757f61bccda24ea6898468b2910c92291e43b6875851224f2bc456aa937e6d239fc515c69340707f15627c89b1073505ce579e6346ab44d1afb70029003ac79a007d9d00c6aa007a644a5f00c94b4d442d6b7b7562ce0b7e30859b340fd05640330bcf590c430bb1770b261e19108d799241d2469f3aad8a577113abbd297557a53e13585e2a2d9dcca4227a4b3a4799cc858688897f5aa17cb84d5b74429952749961c40cb9bb598961afb10017006922b3005e2f3c00855500a947c33421008e7f00b50026a747040068cd5f0000933d06923a78004043babf4b53388d5835546f9a3b41385237969e4b2c60a63a11a346901e42af75bf20a6be9182109b03c1b7019f5eb08ec38abe464f8a485b7a640f0f31a211a5321cc692921975977082cd607e08ac2d4d8c433f89b23ac02b005c007d9344002d7f000c1f006f4f8ab8009400b70014b7c4003d565000865aa3b93100a70c04607a58a741c090812631b8183a0b8c4e0ecbc6c11a4a3c5b2210448c17a961522ec2c3527669ae5c17693a33d2526a5723995d558d2547c602429b7a560ca17544b60029003a617d00001300c6b30073a9748a0070000ece81009e202800cda3a375a20013334ba904ad687e191c96c0904aa76852a1a5764a31873eb82e91b2789d376097d08253129a4118407e5b9e07530c3a7750ba48a6b864b0215a8e80a64b0d269aa91d757f61bccda299005200748e6d00c5d100b948006f7d394f00b800cf0e32002e8dad006ac66d186300a6626404215ab9816499b0021ba909498fc9b51d4e690d0115676a0a585b2f482f93a1323a2911b6ce29588e3aa0ce8e233097a5c6b213086b7126544356a18c3614aba6a83bc1c98432563c58784c8c0fc819494b82171f834e5042c5c525830023960067008968395d004d00187ebb0085a26700567ab4d26b00c894af33bb19d2a2862e0a74739dcf3cd1565f271979671ab93e4641599749ca12cbb7293ac79a7d9dc6aa7a644a5f79ad802a08112d4843196693a5501d5bc5ba950f6f858f023a22b0901aa111c1374001000b409c6392716b5fc36c29c933523775c8be867f836e53514b3e6340aa3f7a89c43e173798bc135262b419862a1a008da160c367b9ceb4909b3a10504e3e8c806a0c512d18407e5b9e07530c3a7750ba48a70c000460007a0058a741c000900081263100b8183a000b8c4e0ecb005953a8b7c1197720bbb3540d17bb7884386b5fbb743f701408bb9cac70ba798c2b779952749961c40cb9bb598961afc1b7019f5ea6b80064b00021005a8e80a6004b000d269a00a91d75007f61bccda200b7293ac79a7d9dc6aa7a644a5f2b6e90769c6fba549a7d792398627f210e09cac84f8f2a2f1ac8687d299a3f1db1176922b35e2f3c8555a947c334218e7fb526a7470468cd5f00933d06923a78c100b700019f5e002b5c7d93442d7f0c1f6f4f8ab894b714b7c43d5650865aa3b93101b6293a617d0013c6b373a9748a700ece819e2028cda3a375a2180040007e5b9e000753000c3a007750ba48009952748e6dc5d1b9486f7d394fb8cf0e322e8dad6ac66d1863c6c11a4a3c5b2210448c17a96125832396678968395d4d187ebb85a267567ab4d26bb70029003ac79a007d9d00c6aa007a644a5f0001c1b7019f5ea70c04607a58a741c090812631b8183a0b8c4e0ecb9900520074996100c40c00b9bb00598961af00a6b864b0215a8e80a64b0d269aa91d757f61bccda2b6ce29588e3aa0ce8e233097a5c6b213086b712654c1b7019f5e010018407e5b9e07530c3a7750ba4801b7293ac79a7d9dc6aa7a644a5fc100b700019f5e009952749961c40cb9bb598961afc6c11a4a3c5b2210448c17a961010100c1b7019f5e0101010001

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def bundle_211_65 : @CertifiedMatrix case_211_65 prime211 :=
  @checkedMatrix case_211_65 prime211 grid_211_65 digits_211_65 (by decide) (by decide) (by decide)
    sample211 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def grid_211_100 : Grid := expandGrid 0xc2579c2af80e28872b1e662c0445731d735f672b1a1622fa530989121c94a1115429f845967e54a491e22302993994b95a764902e9dc2ae6ad4bcb48e8b5d648248eca5870ee07ab372cbe6743ca6532670344442576b74168b92290eb89156c9d2f4752a9e5753716733a490e2124d57aa350ead45440d59a1c05cded40a2a463d91b631e7c9b38fc62aa50763606335b8219ad34840e81212acd99f16ed741b757c1b109c564660c609b9682b6977abcd35ba4bc66f27f4d10e411eee292387878140a1d29465ef3944802af065b3b8c1a3a2363511b2d90ce7d2196a6e3516ac5a54374be3e8022f6e0022491c0bd14c46109f152747b6bea6069f2c07977c8948be9eb249bfd053a9ca29795d148e37805d1eb953620249ede8e716b2faf23d058acea4eae1da626a8ec2cd061ddd8000af4881757983033df2e51980e9ee8e3934ba4814f11b2c1c1436f7f7e389c369e433b7ecd3b5f7b01390e5084ae74ce7a24f26ac844f016c9b56dddfe3ded1d700032ab657b63a54c72863552a703e1a430b874f5b727cd3529a470b7a5f5f3539974846c57345a5464f31407c82dedc224f4259127c5904b0f844694d17c109d854b30680d6f6a07908e36d4e2ec1612960a7e2aa2c251af2cfa9728304454358d85922a7af1b3c23923bcacdca159fce64e439b937b2b189d0a52e9323c15c0d369227453f629c5788c48087ab9cbe23b67635304024236296d1199b0230510ab8c511a3cecafed8df32bd9408d5f8bdc6586964750259694988591cdb928a0952f4fded63b4c4ad515cc8ce2b1504642d88b657ca4936049a09baa68643570ce6ce930adf299f43d2c387a49905c50cb7ac1b825b1c81ac0d4911c347d492c681370b86518999e7512c958f6ab57b43b27ecc1f5467965d969418733a8964ac7b55abda1d93f660faa33cb2ecb4a0c399d44b2563daad5ed0ec9fb307d519e59765a5061c

private def digits_211_100 : ℕ := 0x3b00c1000178690005872f7f8fb877738b988fcc49686c5b5798125d03ad256baa1ba334a1cb1917ba958acccf7b16aec0bd7e57139053966f3a9cd146cb25531a202347b4144e43b65218970525cf1bd1112b4c90c13e23713058beaeb174499e5fa75cc2c200540037a45900b01600840700992c668f0084218b5a9879997f988fc46d29ceacbbb2566701900c0f3c06a983aa7b7013088229531c31878c5f97a612049fbb1e9c632304a187105232a5007c8c2534c84a5780618445bd710a6476ad96919a5a27a34d5dc7ad043d798aa2a4422b6f5553001800155dca0074345500b9520056bc65c7a9006861007d00cd895a5c007a9c877600776b71a35982002f653e648f7e660c8baf95d22a725c614da9c13d96c9578dc1ab0fc72439ccc43f5d074d4e3261b39d163bc10178695ebc7c375829cc4e402893ae2a67a3a5bd2f377d257b150676c19e184a6414495595c268bfaeae072b63bf0017006cba0300289d00066f001bc9b86d003c00c1009ec90f00429a9300039e0040b700785449b916c48e45c825292b59af40496841b868b71e4731b7b98649ca2989196b4e34c63f285ab095d24cc0ca37b14d9e3ad01a9c55a55e539e84168d66992f887b1222c1005400375dc7000f2c008412001e36351b001000a8881300a95189007e40be660000789e496f50c497d1413d7f173fafcca9b35f3b0ba62d450e233e0ab1989444b209c194320bc71a26056dab4e255906527b7a6981ad256baa1ba334a1cb1917ba958acccf7b16aec0bd5d00c700ad2a75000e1a00a2590072b54da60004001b659400492b05008681af178500adc16ba41ba34242bfbfb6b7278ac266b556ce4c50136850c7759aa6bc615c2db6ac9b253e4d5b7966d1a3684047479b97b683211b5cba762520af368771760c91c112ba955b0684754fa94f1a2b20b50b82104f94b39b02850c744a94210587002f7f008f00b877738b0098008fcc4900686c5b005798125d03000196ac024705278d573fb5adb68f981a8f302602c7a93059a2c0bb81429caec47a3fc25437a459b0168407992c668f1f667754c9c21d06c26dc1164626d1b5c89b7c72c6cfb37a5f51ac42a05e6379988a0100754e8c8e5f90137618c7233aba040c5a0c9fa67f82350abc61896b4da0bc8284c9c0523eb2318bc72132cb66623109452ab878a3a26ac8590f8eca10b1558907be8c80ac26056dab4e255906527b7a698178540049b9001600c48e45c8002500292b5900af4049006841b868b7009dc2442a42058fa1bf08860a5fbead5ab56e26211b38462e1807949b0a1a1a45a33b5dc7ad043d798aa2a4422b6f553bc1017869ad25006baa001b00a334a1cb00190017ba95008acccf007b16aec0bd00c25437a459b0168407992c668f2b848e7faf1696621ccc8ccf97d26c1b521c6c903fa97d838c4eb37fa6af371a5318155dca743455b95256bc65c7a968617dcd895a5c7a9c8776776b71a359823b00c10001786900bf176cba03289d066f1bc9b86d3cc19ec90f429a93039e0040b701c154375dc70f2c84121e36351b10a88813a951897e40be6600260005006dab4e002559000652007b7a6981005dc7ad2a750e1aa25972b54da6041b6594492b058681af17851e4731b7b98649ca2989196b4e05872f7f8fb877738b988fcc49686c5b5798125d03c200540037a45900b01600840700992c668f00013bc1017869785449b916c48e45c825292b59af40496841b868b75d00c700ad043d00798a00a2a400422b6f5500ad256baa1ba334a1cb1917ba958acccf7b16aec0bd7966d1a3684047479b97b683211b5cba762520af363bc1017869010026056dab4e255906527b7a698101c25437a459b0168407992c668f3b00c100017869005dc7ad043d798aa2a4422b6f551e4731b7b98649ca2989196b4e0101003bc10178690101010001

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private def bundle_211_100 : @CertifiedMatrix case_211_100 prime211 :=
  @checkedMatrix case_211_100 prime211 grid_211_100 digits_211_100 (by decide) (by decide) (by decide)
    sample211 (by decide +kernel) (by decide +kernel) (by decide +kernel)

open XiongTransfer XiongElim XiongDegree XiongDet Matrix Polynomial

theorem empty_weight (c : CaseData) [Fact c.p.Prime] (hc : c ∈ allCases)
    (hD1 : caseMinor c c.m1 = ofListMod c.p c.d1)
    (hD2 : caseMinor c c.m2 = ofListMod c.p c.d2) (hemp : c.roots = [])
    (k : ℕ) (hk : 0 < k) (he : 2*k ≡ 2*c.k0 [MOD c.p-1])
    (b : ℕ → ℂ) (h0 : b 0 = 0) (hb : Multiplicative b) (hprod : Multiplicative (product k b)) : False := by
  obtain ⟨lam,i₁,i₂,i₃,_,_,_,_,_,_,hm⟩ := local_minors c hc k hk he b h0 hb hprod
  obtain ⟨root1,deg1,red1⟩ := hm c.m1
  obtain ⟨root2,_,red2⟩ := hm c.m2
  rw [(caseFacts hc).2.2.2.2.2.2.1] at deg1
  apply empty_case_contradiction c.p (b 2) _ _ 23 root1 root2 deg1 _ (ofListMod c.p c.u) (ofListMod c.p c.v)
  · rw [red1,hD1,red2,hD2,c.bezout (allCases_arith hc),hemp]; rfl
  · rw [red1,hD1,ofListMod_coeff]
    exact (allCases_arith hc).2.2.2.2.1

end XiongBridge

namespace XiongBridge
open XiongBernoulli XiongDet
def CaseImplies (c : CaseData) : Prop :=
  ∀ k : ℕ, 2≤k → 2*k ≡ 2*c.k0 [MOD c.p-1] → ∀ b : ℕ → ℂ, b 0 = 0 →
    Multiplicative b → Multiplicative (product k b) → k ∈ ({2,3,4,5,7} : Finset ℕ)

theorem empty_implies (c : CaseData) [Fact c.p.Prime] (hc : c ∈ allCases)
    (hD1 : caseMinor c c.m1 = ofListMod c.p c.d1) (hD2 : caseMinor c c.m2 = ofListMod c.p c.d2)
    (h : c.roots = []) : CaseImplies c := by
  intro k hk he b h0 hb hp
  exact (empty_weight c hc hD1 hD2 h k (by omega) he b h0 hb hp).elim

private theorem closedEmpty {c : CaseData} [Fact c.p.Prime] (M : CertifiedMatrix c) (h : c.roots = []) : CaseImplies c :=
  empty_implies c M.member M.firstMinor M.secondMinor h

section
local instance : Fact case_71_1.p.Prime := prime71
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_71_1 : CaseImplies case_71_1 := by
  intro k hk he b h0 hb hp
  have h := surviving_weight case_71_1 grid_71_1 refs_1 (-24) (by decide) (by decide)
    bundle_71_1.firstMinor bundle_71_1.secondMinor bundle_71_1.matrix (by decide) (by decide) allValid_1 (by change @Eq (ZMod 71) (fastLam case_71_1) ((-24 : ℤ) : ZMod 71); exact @of_decide_eq_true _ (ZMod.decidableEq 71 _ _) rfl)
    k hk he b h0 hb hp
  change k = 1 at h
  omega
end

section
local instance : Fact case_71_2.p.Prime := prime71
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_71_2 : CaseImplies case_71_2 := by
  intro k hk he b h0 hb hp
  have h := surviving_weight case_71_2 grid_71_2 refs_2 (240) (by decide) (by decide)
    bundle_71_2.firstMinor bundle_71_2.secondMinor bundle_71_2.matrix (by decide) (by decide) allValid_2 (by change @Eq (ZMod 71) (fastLam case_71_2) ((240 : ℤ) : ZMod 71); exact @of_decide_eq_true _ (ZMod.decidableEq 71 _ _) rfl)
    k hk he b h0 hb hp
  change k = 2 at h
  subst k; decide
end

section
local instance : Fact case_71_3.p.Prime := prime71
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_71_3 : CaseImplies case_71_3 := by
  intro k hk he b h0 hb hp
  have h := surviving_weight case_71_3 grid_71_3 refs_3 (-504) (by decide) (by decide)
    bundle_71_3.firstMinor bundle_71_3.secondMinor bundle_71_3.matrix (by decide) (by decide) allValid_3 (by change @Eq (ZMod 71) (fastLam case_71_3) ((-504 : ℤ) : ZMod 71); exact @of_decide_eq_true _ (ZMod.decidableEq 71 _ _) rfl)
    k hk he b h0 hb hp
  change k = 3 at h
  subst k; decide
end

section
local instance : Fact case_71_4.p.Prime := prime71
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_71_4 : CaseImplies case_71_4 := by
  intro k hk he b h0 hb hp
  have h := surviving_weight case_71_4 grid_71_4 refs_4 (480) (by decide) (by decide)
    bundle_71_4.firstMinor bundle_71_4.secondMinor bundle_71_4.matrix (by decide) (by decide) allValid_4 (by change @Eq (ZMod 71) (fastLam case_71_4) ((480 : ℤ) : ZMod 71); exact @of_decide_eq_true _ (ZMod.decidableEq 71 _ _) rfl)
    k hk he b h0 hb hp
  change k = 4 at h
  subst k; decide
end

section
local instance : Fact case_71_5.p.Prime := prime71
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_71_5 : CaseImplies case_71_5 := by
  intro k hk he b h0 hb hp
  have h := surviving_weight case_71_5 grid_71_5 refs_5 (-264) (by decide) (by decide)
    bundle_71_5.firstMinor bundle_71_5.secondMinor bundle_71_5.matrix (by decide) (by decide) allValid_5 (by change @Eq (ZMod 71) (fastLam case_71_5) ((-264 : ℤ) : ZMod 71); exact @of_decide_eq_true _ (ZMod.decidableEq 71 _ _) rfl)
    k hk he b h0 hb hp
  change k = 5 at h
  subst k; decide
end

section
local instance : Fact case_71_7.p.Prime := prime71
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_71_7 : CaseImplies case_71_7 := by
  intro k hk he b h0 hb hp
  have h := surviving_weight case_71_7 grid_71_7 refs_7 (-24) (by decide) (by decide)
    bundle_71_7.firstMinor bundle_71_7.secondMinor bundle_71_7.matrix (by decide) (by decide) allValid_7 (by change @Eq (ZMod 71) (fastLam case_71_7) ((-24 : ℤ) : ZMod 71); exact @of_decide_eq_true _ (ZMod.decidableEq 71 _ _) rfl)
    k hk he b h0 hb hp
  change k = 7 at h
  subst k; decide
end

theorem finish (c : CaseData) (hc : c ∈ allCases) : CaseImplies c := by
  simp only [allCases,List.mem_cons,List.mem_nil_iff,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact close_71_1
  · exact close_71_2
  · exact close_71_3
  · exact close_71_4
  · exact close_71_5
  · exact @closedEmpty case_71_6 prime71 bundle_71_6 rfl
  · exact close_71_7
  · exact @closedEmpty case_71_8 prime71 bundle_71_8 rfl
  · exact @closedEmpty case_71_9 prime71 bundle_71_9 rfl
  · exact @closedEmpty case_71_10 prime71 bundle_71_10 rfl
  · exact @closedEmpty case_71_11 prime71 bundle_71_11 rfl
  · exact @closedEmpty case_71_12 prime71 bundle_71_12 rfl
  · exact @closedEmpty case_71_13 prime71 bundle_71_13 rfl
  · exact @closedEmpty case_71_14 prime71 bundle_71_14 rfl
  · exact @closedEmpty case_71_15 prime71 bundle_71_15 rfl
  · exact @closedEmpty case_71_16 prime71 bundle_71_16 rfl
  · exact @closedEmpty case_71_17 prime71 bundle_71_17 rfl
  · exact @closedEmpty case_71_18 prime71 bundle_71_18 rfl
  · exact @closedEmpty case_71_19 prime71 bundle_71_19 rfl
  · exact @closedEmpty case_71_20 prime71 bundle_71_20 rfl
  · exact @closedEmpty case_71_21 prime71 bundle_71_21 rfl
  · exact @closedEmpty case_71_22 prime71 bundle_71_22 rfl
  · exact @closedEmpty case_71_23 prime71 bundle_71_23 rfl
  · exact @closedEmpty case_71_24 prime71 bundle_71_24 rfl
  · exact @closedEmpty case_71_25 prime71 bundle_71_25 rfl
  · exact @closedEmpty case_71_26 prime71 bundle_71_26 rfl
  · exact @closedEmpty case_71_27 prime71 bundle_71_27 rfl
  · exact @closedEmpty case_71_28 prime71 bundle_71_28 rfl
  · exact @closedEmpty case_71_29 prime71 bundle_71_29 rfl
  · exact @closedEmpty case_71_31 prime71 bundle_71_31 rfl
  · exact @closedEmpty case_71_32 prime71 bundle_71_32 rfl
  · exact @closedEmpty case_71_33 prime71 bundle_71_33 rfl
  · exact @closedEmpty case_71_34 prime71 bundle_71_34 rfl
  · exact @closedEmpty case_71_35 prime71 bundle_71_35 rfl
  · exact @closedEmpty case_211_30 prime211 bundle_211_30 rfl
  · exact @closedEmpty case_211_65 prime211 bundle_211_65 rfl
  · exact @closedEmpty case_211_100 prime211 bundle_211_100 rfl

end XiongBridge

end

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_01436.main := by
  intro k hk b h0 hb hc
  obtain ⟨c,hm,he⟩ := XiongBridge.cover_weights k
  apply XiongBridge.finish c hm k hk he b h0 hb
  change XiongBridge.Multiplicative (fun n => b n - (4 * (k : ℂ) / (bernoulli (2*k) : ℂ)) *
    ∑ i ∈ Finset.Ico 1 n, (ArithmeticFunction.sigma (2*k-1) i : ℂ) * b (n-i)) at hc
  unfold XiongBridge.product
  simpa only [XiongBernoulli.lamQ,Rat.cast_div,Rat.cast_neg,Rat.cast_mul,Rat.cast_ofNat,
    Rat.cast_natCast,neg_div,neg_mul,sub_eq_add_neg] using hc
