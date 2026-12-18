import OMAStatements.S_oeis_a375351

-- Reduction oeis-a375351.R3
-- Credit: @para1lel
/-
Sun's A375351. Earlier LTS reductions by @accorneroluca and @faddat use
finite searches and divisor parametrizations. Here the tail is approached
through multiplicative characters of a single small prime field.

Write X = 4^k, P = primes up to X and N = #P. The two unreduced products
of shifts have only 2^o(N) possible pairs of values. For each shift this
uses a sieve for large factors of p+h and a divisor count. In particular,
even on primes in (X/1024, X] some exact product has multiplicity at least
2^((1-o(1)) times the number of primes there). This does not identify the
product. We also give simultaneous real and modular approximation via
Dirichlet primes. These two auxiliary conclusions are unconditional.

For the lift, a nonzero difference of cross products has only O_n(kN)
distinct prime factors. Thus more than 3/4 of primes in the indicated pool
separate every false equality simultaneously. Orthogonality now tests
all subsets at once. Characters with mean real part below 1/2 on the
individual ratios cost at most 1/4 of the principal term in total. The
remaining nonprincipal set has size at most 4q/N by its second moment.
H1 asks for a stronger large-deviation estimate. H2 asks for a one-sided
bound on the signed mean of the target-twisted products on this same set.
These estimates are open. Neither is used to check 1 through 20000.
-/
namespace OMA.R_oeis_a375351_R3
open Finset
private def factor (p : ℕ) : ℚ := ((p : ℚ) + 4) / (p + 2)
private def weight (s : Finset ℕ) : ℚ := ∏ p ∈ s, factor p
private def good (n : ℕ) : Prop := ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime) ∧ weight s = (2 * (n : ℚ) + 1) / (2 * n - 1)

private theorem arch_lower (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    1 + ∑ p ∈ s, (1 : ℝ) / p ≤ (weight s : ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp [weight]
  | @insert p s hp ih =>
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hs p (mem_insert_self ..)).two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hf : 1 + (1 : ℝ) / p ≤ (factor p : ℝ) := by
      unfold factor
      push_cast
      field_simp
      linarith
    have hw := ih (fun q hq => hs q (mem_insert_of_mem hq))
    have h1 : (1 : ℝ) ≤ weight s := by
      exact le_trans (le_add_of_nonneg_right (sum_nonneg fun q _ => by positivity)) hw
    rw [sum_insert hp, show weight (insert p s) = factor p * weight s from prod_insert hp,
      Rat.cast_mul]
    nlinarith [mul_le_mul_of_nonneg_right hf (zero_le_one.trans h1),
      mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 / p by positivity)]

private theorem arch_large (a : ℚ) (W : ℕ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ W < p) ∧ a < weight s := by
  by_contra h
  apply not_summable_one_div_on_primes
  rw [← summable_nat_add_iff (W + 1)]
  refine summable_of_sum_le (c := (a : ℝ))
    (fun _ => Set.indicator_nonneg (fun _ _ => by positivity) _) ?_
  intro u
  let v := u.image (fun n => n + (W + 1))
  let t := v.filter (· ∈ {p : ℕ | p.Prime})
  have ht : ∀ p ∈ t, p.Prime ∧ W < p := by
    intro p hp
    obtain ⟨hv, hprime⟩ := mem_filter.mp hp
    obtain ⟨n, _, rfl⟩ := mem_image.mp hv
    exact ⟨hprime, by omega⟩
  have hb : weight t ≤ a := le_of_not_gt (fun hlt => h ⟨t, ht, hlt⟩)
  have hr : (weight t : ℝ) ≤ a := by exact_mod_cast hb
  have hl := arch_lower t (fun p hp => (ht p hp).1)
  calc
    _ = ∑ p ∈ v, Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) p :=
      (sum_image (fun _ _ _ _ hxy => Nat.add_right_cancel hxy)).symm
    _ = ∑ p ∈ t, (1 : ℝ) / p := by rw [sum_indicator_eq_sum_filter]
    _ ≤ (a : ℝ) := by linarith

private theorem arch_step {a b : ℚ} (hab : a < b) :
    ∃ N : ℕ, ∀ p : ℕ, N < p → factor p * a < b := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * a / (b - a))
  refine ⟨N, fun p hp => ?_⟩
  have hnp : (N : ℚ) < p := by exact_mod_cast hp
  have h := (div_lt_iff₀ (sub_pos.mpr hab)).mp (hN.trans hnp)
  unfold factor
  field_simp
  linarith

private theorem arch_cross {a b : ℚ} (ha : 1 < a) (hab : a < b) (W : ℕ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ W < p) ∧ a < weight s ∧ weight s < b := by
  obtain ⟨N, hN⟩ := arch_step hab
  obtain ⟨s, hs, hgt⟩ := arch_large a (max W N)
  induction s using Finset.induction_on with
  | empty => exact (ha.not_ge (by simpa [weight] using hgt.le)).elim
  | @insert p s hp ih =>
    by_cases h : a < weight s
    · exact ih (fun q hq => hs q (mem_insert_of_mem hq)) h
    refine ⟨insert p s, fun q hq => ⟨(hs q hq).1, (le_max_left ..).trans_lt (hs q hq).2⟩,
      hgt, ?_⟩
    rw [show weight (insert p s) = factor p * weight s from prod_insert hp]
    exact (mul_le_mul_of_nonneg_left (le_of_not_gt h) (show 0 ≤ factor p by
      unfold factor; positivity)).trans_lt (hN p ((le_max_right ..).trans_lt
        (hs p (mem_insert_self ..)).2))

private theorem rat_dense {a b : ℚ} (ha : 1 < a) (hab : a < b) (W : ℕ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ W < p) ∧ Even s.card ∧ a < weight s ∧ weight s < b := by
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  obtain ⟨s, hs, hsa, hsc⟩ := arch_cross ha hac W
  by_cases he : Even s.card
  · exact ⟨s, hs, he, hsa, hsc.trans hcb⟩
  obtain ⟨N, hN⟩ := arch_step hcb
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (max (max W N) (s.sup id) + 1)
  have hps : p ∉ s := by
    intro h
    have hle : p ≤ s.sup id := Finset.le_sup (f := id) h
    omega
  have hf : 1 < factor p := by
    unfold factor
    rw [lt_div_iff₀ (by positivity)]
    linarith
  refine ⟨insert p s, ?_, ?_, ?_⟩
  · intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact ⟨hprime, by omega⟩
    · exact hs q hq
  · rwa [card_insert_of_notMem hps, Nat.even_add_one]
  · rw [show weight (insert p s) = factor p * weight s from prod_insert hps]
    exact ⟨hsa.trans (lt_mul_of_one_lt_left (by linarith : 0 < weight s) hf),
      (mul_lt_mul_of_pos_left hsc (zero_lt_one.trans hf)).trans (hN p (by omega))⟩

/- Two new primes suffice to realize every finite local condition on an odd
ratio A/B congruent to 1 modulo 4. We cancel the common factors *before*
reducing modulo M, so this also controls valuations at primes dividing AB. -/
private def shields (M D : ℕ) : Prop := ∀ l : ℕ, l.Prime → l ∣ M → l ≠ 2 → l ∣ D

private lemma rat_unit {M D a : ℕ} (sd : shields M D) (oa : Odd a)
    (ha : ∀ l : ℕ, l.Prime → l ∣ D → l ≠ 2 → ¬ l ∣ a) : a.Coprime M := by
  refine Nat.coprime_of_dvd fun l hl da dm => ?_
  by_cases eq : l = 2
  · exact oa.not_two_dvd_nat (eq ▸ da)
  · exact ha l hl (sd l hl dm eq) eq da

private lemma rat_shift {M D a h : ℕ} (pos : 0 < M) (two : 2 ∣ M)
    (sd : shields M D) (od : Odd D) (ca : a.Coprime M) (sh : h = 2 ∨ h = 4)
    (W : ℕ) : ∃ p u : ℕ, W < p ∧ p.Prime ∧ p + h = D*u ∧ u ≡ a [MOD M] := by
  let b := a + M * 4
  have bb : b ≡ a [MOD M] := by simp [b, Nat.ModEq, Nat.add_mod]
  have bo : Odd b := Nat.coprime_two_right.mp (by
    rw [Nat.coprime_two_right, Nat.odd_iff]
    have e : b%2 = a%2 := bb.of_dvd two
    rw [e, ← Nat.odd_iff, ← Nat.coprime_two_right]
    exact Nat.Coprime.of_dvd_right two ca)
  have dp := od.pos
  have ge : h ≤ D*b := by
    have : b ≤ D*b := Nat.le_mul_of_pos_left b dp
    unfold b at *
    omega
  have odd : Odd (D*b-h) := by
    have eb := Nat.odd_iff.mp (od.mul bo)
    rw [Nat.odd_iff]
    omega
  have cd : (D*b-h).Coprime D := by
    refine Nat.coprime_of_dvd fun l hl dx dl => ?_
    have e := (Nat.dvd_sub_iff_right ge (dvd_mul_of_dvd_left dl b)).mp dx
    have h2 : l ∣ 2 := by
      rcases sh with rfl | rfl
      · exact e
      · exact hl.dvd_of_dvd_pow (show l ∣ 2^2 from e)
    have : l = 2 := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp h2
    exact od.not_two_dvd_nat (this ▸ dl)
  have cm := rat_unit sd odd (fun l hl dl _ da => hl.not_dvd_one (by
    rw [← cd.gcd_eq_one]; exact Nat.dvd_gcd da dl))
  obtain ⟨p,wp,pp,ep⟩ := Nat.forall_exists_prime_gt_and_modEq W
    (Nat.mul_ne_zero dp.ne' pos.ne') (cd.mul_right cm)
  have e : p+h ≡ D*b [MOD D*M] := by simpa only [Nat.sub_add_cancel ge] using ep.add_right h
  obtain ⟨u,hu⟩ := (e.dvd_iff (dvd_mul_right D M)).mpr (dvd_mul_right D b)
  rw [hu] at e
  exact ⟨p,u,wp,pp,hu,(Nat.ModEq.mul_left_cancel' dp.ne' e).trans bb⟩

private lemma rat_correct {A B M : ℕ} (oa : Odd A) (ob : Odd B) (ab : B < A)
    (four : A ≡ B [MOD 4]) (pos : 0 < M) (two : 2 ∣ M) (W : ℕ) :
    ∃ p q U V : ℕ, W < p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ 0 < U ∧ 0 < V ∧
      U.Coprime M ∧ V.Coprime M ∧ U ≡ V [MOD M] ∧
      (p+4)*(q+4)*B*V = (p+2)*(q+2)*A*U := by
  obtain ⟨k,K,ok,eK⟩ := Nat.exists_eq_two_pow_mul_odd pos.ne'
  have sk : shields M K := by
    intro l hl dl ne
    rw [eK] at dl
    exact (hl.dvd_mul.mp dl).resolve_left fun d => ne
      ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp (hl.dvd_of_dvd_pow d))
  obtain ⟨c,ec⟩ := (Nat.modEq_iff_dvd' ab.le).mp four.symm
  have eA : A = B + 4*c := by omega
  have cp : 0 < c := by omega
  have kp := ok.pos
  have kc := Nat.mul_pos kp cp
  let t := 2*(K*c)-1
  have et : t + 1 = 2*(K*c) := by unfold t; omega
  have ct : t.Coprime M := by
    refine rat_unit sk (by rw [Nat.odd_iff]; omega) ?_
    intro l hl dl _ dt
    apply hl.not_dvd_one
    apply (Nat.dvd_add_iff_right dt).mpr
    rw [et]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left dl c) 2
  have : NeZero M := ⟨pos.ne'⟩
  obtain ⟨z,hz⟩ := ((ZMod.isUnit_iff_coprime t M).mpr ct).exists_right_inv
  have cz : z.val.Coprime M := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact isUnit_of_mul_isUnit_right (show IsUnit ((t : ZMod M) * z) by rw [hz]; exact isUnit_one)
  obtain ⟨p,u,wp,pp,eu,mu⟩ := rat_shift pos two
    (D:=K*A) (fun l hl dm ne => dvd_mul_of_dvd_left (sk l hl dm ne) A)
    (ok.mul oa) (Nat.coprime_one_left M) (Or.inr rfl) (max W 2)
  obtain ⟨q,v,pq,qp,ev,mv⟩ := rat_shift pos two
    (D:=K*B) (fun l hl dm ne => dvd_mul_of_dvd_left (sk l hl dm ne) B)
    (ok.mul ob) cz (Or.inl rfl) p
  have up : 0 < u := Nat.pos_of_ne_zero fun h => by simp [h] at eu
  have vp : 0 < v := Nat.pos_of_ne_zero fun h => by simp [h] at ev
  have pu := pp.odd_of_ne_two (by omega)
  have qu := qp.odd_of_ne_two (by omega)
  have cu : u.Coprime M := by rw [← ZMod.isUnit_iff_coprime, (ZMod.natCast_eq_natCast_iff _ _ _).mpr mu]; simp
  have cv : v.Coprime M := by rw [← ZMod.isUnit_iff_coprime, (ZMod.natCast_eq_natCast_iff _ _ _).mpr mv, ZMod.isUnit_iff_coprime]; exact cz
  have sp : (p+2).Coprime M := by
    refine rat_unit sk (pu.add_even (by decide)) ?_
    intro l hl dl ne da
    have e : l ∣ p+2+2 := by rw [show p+2+2=p+4 by omega, eu]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dl A) u
    exact ne ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp ((Nat.dvd_add_iff_right da).mpr e))
  have sq : (q+4).Coprime M := by
    refine rat_unit sk (qu.add_even (by decide)) ?_
    intro l hl dl ne da
    have e : l ∣ q+2 := by rw [ev]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dl B) v
    exact ne ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp ((Nat.dvd_add_iff_right e).mpr da))
  refine ⟨p,q,u*(q+4),v*(p+2),by omega,pq,pp,qp,by positivity,by positivity,cu.mul_left sq,cv.mul_left sp,?_,?_⟩
  · have eq : (u : ZMod M) = 1 := by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr mu
    have iz : (v : ZMod M) = z := by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr mv
    have ef : K*A = K*B + 2*(t+1) := by rw [eA,et];ring
    have e1 : (p : ZMod M)+4 = (K*B+2*(t+1) : ℕ) * (u : ZMod M) := by
      rw [← ef]
      simpa using congrArg (fun x : ℕ => (x : ZMod M)) eu
    have e2 : (q : ZMod M)+2 = (K*B : ℕ) * (v : ZMod M) := by
      simpa using congrArg (fun x : ℕ => (x : ZMod M)) ev
    push_cast at e1 e2
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [eq,iz] at *
    linear_combination e2 - z * e1 - 2 * hz
  · rw [eu,ev];ring


private def shifted (s : Finset ℕ) (h : ℕ) := ∏ p ∈ s, (p+h)

private lemma weight_eq (s : Finset ℕ) : weight s = (shifted s 4 : ℚ) / shifted s 2 := by
  simp [weight, factor, shifted, prod_div_distrib]

private lemma rat_residue {s : Finset ℕ} (hs : ∀ p ∈ s, Odd p) :
    Odd (shifted s 2) ∧ Odd (shifted s 4) ∧
    (shifted s 4 : ZMod 4) = (-1)^s.card * (shifted s 2 : ZMod 4) := by
  unfold shifted
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s np ih =>
    obtain ⟨a,b,c⟩ := ih (fun t ht => hs t (mem_insert_of_mem ht))
    have h := hs p (mem_insert_self ..)
    have hm : ((p+4 : ℕ) : ZMod 4) = -1 * ((p+2 : ℕ) : ZMod 4) := by
      obtain ⟨k,rfl⟩ := h
      push_cast
      have h4 : (4 : ZMod 4) = 0 := by decide
      linear_combination (k+2 : ZMod 4) * h4
    rw [prod_insert np,prod_insert np,card_insert_of_notMem np,Nat.cast_mul,Nat.cast_mul,c,hm,pow_succ]
    exact ⟨(h.add_even (by decide)).mul a,(h.add_even (by decide)).mul b,by ring⟩

private lemma rat_more {s : Finset ℕ} {p : ℕ} (hp : s.sup id < p) (hs : 0 < weight s) :
    weight (insert p s) = factor p * weight s ∧ weight s < weight (insert p s) := by
  have np : p ∉ s := fun h => hp.not_ge (Finset.le_sup (f:=id) h)
  have e : weight (insert p s) = factor p * weight s := prod_insert np
  rw [e]
  refine ⟨rfl, lt_mul_of_one_lt_left hs ?_⟩
  unfold factor
  rw [lt_div_iff₀ (by positivity)]
  linarith

/-- The residual ratio has a presentation by two units agreeing modulo M.
This holds on every open interval immediately below the desired rational,
even after forbidding all primes up to an arbitrary cutoff. -/
theorem local_product (n M W : ℕ) (hn : 0 < n) (hm : 0 < M) (a : ℚ) (ha : 1 < a)
    (ht : a < (2*(n:ℚ)+1)/(2*n-1)) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ W < p) ∧ a < weight s ∧
      weight s < (2*(n:ℚ)+1)/(2*n-1) ∧ ∃ U V : ℕ, 0 < U ∧ 0 < V ∧
        U.Coprime M ∧ V.Coprime M ∧ U ≡ V [MOD M] ∧
        weight s = (2*(n:ℚ)+1)/(2*n-1) * (U:ℚ)/V := by
  let b : ℚ := (2*(n:ℚ)+1)/(2*n-1)
  obtain ⟨s,hs,ev,lo,hi⟩ := rat_dense ha ht (max W 2)
  obtain ⟨N,bN⟩ := arch_step hi
  obtain ⟨r,r0,rp⟩ := Nat.exists_infinite_primes (max (max (max W 2) N) (s.sup id)+1)
  let t := insert r s
  have ht' : ∀ p ∈ t, p.Prime ∧ max W 2 < p := by
    intro p hp
    rcases mem_insert.mp hp with h | h
    · exact h ▸ (show r.Prime ∧ max W 2 < r from ⟨rp,by omega⟩)
    exact hs p h
  obtain ⟨we,wl⟩ := rat_more (s:=s) (p:=r) (by omega) (by linarith)
  have tw : weight t < b := we.trans_lt (bN r (by omega))
  have lot : a < weight t := lo.trans wl
  have te : Odd t.card := by
    have nr : r ∉ s := fun h => (show s.sup id < r by omega).not_ge (le_sup (f:=id) h)
    rw [show t = insert r s from rfl,card_insert_of_notMem nr]
    obtain ⟨i,ei⟩ := ev
    exact ⟨i,by omega⟩
  obtain ⟨od,ou,co⟩ := rat_residue (s:=t) (fun p hp =>
    (ht' p hp).1.odd_of_ne_two (by have := (ht' p hp).2; omega))
  rw [te.neg_one_pow] at co
  let A := (2*n+1) * shifted t 2
  let B := (2*n-1) * shifted t 4
  have oa : Odd A := (show Odd (2*n+1) from ⟨n,rfl⟩).mul od
  have ob : Odd B := (show Odd (2*n-1) by rw [Nat.odd_iff];omega).mul ou
  have ny : 1 ≤ 2*n := by omega
  have nyq : 0 < 2*(n:ℚ)-1 := by
    have : (1:ℚ) ≤ n := by exact_mod_cast hn
    linarith
  have ab : B < A := by
    have pd := od.pos
    have mid := tw
    rw [weight_eq] at mid
    unfold b at mid
    rw [div_lt_div_iff₀ (by positivity) nyq,mul_comm] at mid
    unfold B A
    have v : (↑(2*n-1 : ℕ) : ℚ) * shifted t 4 < ↑(2*n+1 : ℕ) * (shifted t 2 : ℚ) := by
      rw [Nat.cast_sub ny]; push_cast; exact mid
    exact_mod_cast v
  have mo : A ≡ B [MOD 4] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    unfold A B
    rw [Nat.cast_mul,Nat.cast_mul,co,Nat.cast_sub ny]
    push_cast
    have h4 : (4 : ZMod 4) = 0 := by decide
    linear_combination (n : ZMod 4) * (shifted t 2 : ZMod 4) * h4
  obtain ⟨c,bc,cb⟩ := exists_between tw
  obtain ⟨L,bl⟩ := arch_step bc
  obtain ⟨J,bj⟩ := arch_step cb
  obtain ⟨p,q,U,V,wp,pq,pp,qp,up,vp,uc,vc,uv,eq⟩ := rat_correct oa ob ab mo
    (show 0 < 2*M by omega) (dvd_mul_right ..) (max (max W (t.sup id)) (max L J))
  have tp : t.sup id < p := by omega
  have tq : (insert p t).sup id < q := by
    rw [sup_insert]
    exact max_lt pq (tp.trans pq)
  obtain ⟨wp',lw⟩ := rat_more tp (by linarith : 0 < weight t)
  obtain ⟨wq',lq⟩ := rat_more tq (by linarith : 0 < weight (insert p t))
  have dm : M ∣ 2*M := dvd_mul_left ..
  refine ⟨insert q (insert p t),?_,lot.trans (lw.trans lq),?_,U,V,up,vp,
    Nat.Coprime.of_dvd_right dm uc,Nat.Coprime.of_dvd_right dm vc,uv.of_dvd dm,?_⟩
  · intro i hi
    simp only [mem_insert] at hi
    rcases hi with rfl | rfl | h
    · exact ⟨qp,by omega⟩
    · exact ⟨pp,by omega⟩
    exact ⟨(ht' i h).1,(le_max_left ..).trans_lt (ht' i h).2⟩
  · rw [wq',wp']
    exact (mul_lt_mul_of_pos_left (bl p (by omega)) (by unfold factor; positivity : 0 < factor q)).trans
      (bj q (by omega))
  · have ep := congrArg (fun x : ℕ => (x:ℚ)) eq
    unfold A B at ep
    rw [wq',wp', weight_eq]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub ny,Nat.cast_ofNat,Nat.cast_one] at ep
    have pd := od.pos
    unfold factor
    field_simp
    linear_combination ep

-- Brun–Titchmarsh adapted from @julianibarz, with Selberg core by @senamakel.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4bf6e5b29d4083161e47677d25499497c136347c/proofs/mo-115253.lean#L990-L2009 (via LTS Wiki)
section

open scoped Classical
open Finset

namespace HilbertDB.BrunTitchmarsh

variable {ι : Type*} [DecidableEq ι]
/-- The Selberg function `h(p) = g(p)/(1 - g(p))` attached to a local density `g`. -/
private noncomputable def hFun (g : ι → ℝ) (p : ι) : ℝ := g p / (1 - g p)

/-- Selberg's normaliser `G = Σ_{S ∈ D} Π_{p ∈ S} h(p)` for a support family `D`. -/
private noncomputable def selbergG (g : ι → ℝ) (D : Finset (Finset ι)) : ℝ :=
  ∑ S ∈ D, ∏ p ∈ S, hFun g p

/-- The optimal Selberg weights
`λ_S = (-1)^{|S|} (Π_{p∈S} g(p)⁻¹) G⁻¹ Σ_{T ∈ D, S ⊆ T} Π_{p∈T} h(p)`. -/
private noncomputable def selbergWeight (g : ι → ℝ) (D : Finset (Finset ι)) (S : Finset ι) : ℝ :=
  (-1) ^ S.card * (∏ p ∈ S, (g p)⁻¹) / selbergG g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p

/-- Inclusion-exclusion over an interval `[U, T]` of the subset lattice. -/
theorem sum_interval_neg_one_pow {U T : Finset ι} (hUT : U ⊆ T) :
    ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card = if T = U then (-1) ^ U.card else 0 := by
  have h1 : ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card
      = ∑ V ∈ (T \ U).powerset, (-1 : ℝ) ^ U.card * (-1) ^ V.card := by
    refine Finset.sum_nbij' (fun S => S \ U) (fun V => U ∪ V) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS ⊢
      exact sdiff_subset_sdiff hS.1 le_rfl
    · intro V hV
      simp only [mem_filter, mem_powerset] at hV ⊢
      refine ⟨union_subset hUT (hV.trans sdiff_subset), subset_union_left⟩
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS
      exact union_sdiff_of_subset hS.2
    · intro V hV
      simp only [mem_powerset] at hV
      have : Disjoint U V := by
        rw [disjoint_iff_ne]; intro a ha b hb hab; subst hab
        have := hV hb; simp at this; exact this.2 ha
      exact union_sdiff_cancel_left this
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS
      rw [← pow_add, add_comm, card_sdiff_add_card_eq_card hS.2]
  have h2 : ∑ V ∈ (T \ U).powerset, ((-1 : ℝ)) ^ V.card = if T \ U = ∅ then 1 else 0 := by
    have := congrArg (Int.cast : ℤ → ℝ) (sum_powerset_neg_one_pow_card (x := T \ U))
    push_cast at this
    rw [this]
  rw [h1, ← mul_sum, h2]
  have : T \ U = ∅ ↔ T = U := by
    constructor
    · intro h; exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp h) hUT
    · intro h; subst h; simp
  by_cases hT : T = U
  · simp [hT]
  · rw [if_neg (by rwa [this]), if_neg hT, mul_zero]

section Abstract

variable {Q : Finset ι} {g : ι → ℝ} {D : Finset (Finset ι)}

omit [DecidableEq ι] in
theorem hFun_pos (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {p : ι} (hp : p ∈ Q) :
    0 < hFun g p := div_pos (hg0 p hp) (by linarith [hg1 p hp])

omit [DecidableEq ι] in
theorem prod_hFun_pos (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S : Finset ι}
    (hS : S ⊆ Q) : 0 < ∏ p ∈ S, hFun g p :=
  prod_pos fun _ hp => hFun_pos hg0 hg1 (hS hp)

omit [DecidableEq ι] in
/-- `G ≥ 1`, since the empty set contributes `1`. -/
theorem one_le_selbergG (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : 1 ≤ selbergG g D := by
  unfold selbergG
  have := single_le_sum (f := fun S => ∏ p ∈ S, hFun g p)
    (fun S hS => (prod_hFun_pos hg0 hg1 (hDQ S hS)).le) hemp
  simpa using this

theorem selbergWeight_mul_prod (hg0 : ∀ p ∈ Q, 0 < g p) {S : Finset ι} (hS : S ⊆ Q) :
    selbergWeight g D S * ∏ p ∈ S, g p
      = (-1) ^ S.card / selbergG g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p := by
  unfold selbergWeight
  have h : (∏ p ∈ S, (g p)⁻¹) * ∏ p ∈ S, g p = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun p hp => inv_mul_cancel₀ (hg0 p (hS hp)).ne'
  calc _ = (-1) ^ S.card / selbergG g D * (∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p) *
        ((∏ p ∈ S, (g p)⁻¹) * ∏ p ∈ S, g p) := by ring
    _ = _ := by rw [h, mul_one]

/-- The diagonalising variables `y_U = Σ_{S ∈ D, U ⊆ S} λ_S g(S)` of the Selberg weights. -/
theorem selbergY (hg0 : ∀ p ∈ Q, 0 < g p) (hDQ : ∀ S ∈ D, S ⊆ Q)
    (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (U : Finset ι) :
    ∑ S ∈ D with U ⊆ S, selbergWeight g D S * ∏ p ∈ S, g p
      = if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / selbergG g D else 0 := by
  set G := selbergG g D
  set hS : Finset ι → ℝ := fun T => ∏ p ∈ T, hFun g p
  have e1 : ∑ S ∈ D with U ⊆ S, selbergWeight g D S * ∏ p ∈ S, g p
      = ∑ S ∈ D, ∑ T ∈ D, if U ⊆ S ∧ S ⊆ T then (-1) ^ S.card / G * hS T else 0 := by
    rw [sum_filter]
    refine sum_congr rfl fun S hSD => ?_
    by_cases hU : U ⊆ S
    · rw [if_pos hU, selbergWeight_mul_prod hg0 (hDQ S hSD), mul_sum, sum_filter]
      refine sum_congr rfl fun T _ => ?_
      by_cases hST : S ⊆ T <;> simp [hU, hST, hS, G]
    · rw [if_neg hU]; symm
      exact sum_eq_zero fun T _ => by simp [hU]
  rw [e1, sum_comm]
  have e2 : ∀ T ∈ D, (∑ S ∈ D, if U ⊆ S ∧ S ⊆ T then (-1) ^ S.card / G * hS T else 0)
      = if T = U then (-1) ^ U.card / G * hS U else 0 := by
    intro T hT
    rw [← sum_filter]
    by_cases hUT : U ⊆ T
    · have hf : D.filter (fun S => U ⊆ S ∧ S ⊆ T) = T.powerset.filter (fun S => U ⊆ S) := by
        ext S; simp only [mem_filter, mem_powerset]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h2, h1⟩
        · rintro ⟨h2, h1⟩; exact ⟨hdown T hT S h2, h1, h2⟩
      rw [hf, ← sum_mul, ← sum_div, sum_interval_neg_one_pow hUT]
      by_cases hTU : T = U
      · subst hTU; simp
      · simp [hTU]
    · have hTU : T ≠ U := by rintro rfl; exact hUT le_rfl
      rw [if_neg hTU]
      refine sum_eq_zero fun S hS' => ?_
      simp only [mem_filter] at hS'
      exact absurd (hS'.2.1.trans hS'.2.2) hUT
  rw [sum_congr rfl e2, sum_ite_eq']
  split_ifs <;> ring

theorem prod_union_eq (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S₁ S₂ : Finset ι}
    (h₁ : S₁ ⊆ Q) (_h₂ : S₂ ⊆ Q) :
    ∏ p ∈ S₁ ∪ S₂, g p = (∏ p ∈ S₁, g p) * (∏ p ∈ S₂, g p) *
      ∑ U ∈ Q.powerset, if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, hFun g p)⁻¹ else 0 := by
  have hinv : (∏ p ∈ S₁ ∩ S₂, g p)⁻¹ = ∑ U ∈ (S₁ ∩ S₂).powerset, (∏ p ∈ U, hFun g p)⁻¹ := by
    rw [← prod_inv_distrib]
    have : ∀ p ∈ S₁ ∩ S₂, (g p)⁻¹ = 1 + (hFun g p)⁻¹ := by
      intro p hp
      have hp' : p ∈ Q := h₁ (mem_inter.mp hp).1
      have a := hg0 p hp'; have b := hg1 p hp'
      unfold hFun; rw [inv_div]; field_simp; ring
    rw [prod_congr rfl this, prod_one_add]
    exact sum_congr rfl fun U _ => by rw [prod_inv_distrib]
  have hsum : ∑ U ∈ Q.powerset, (if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, hFun g p)⁻¹ else 0)
      = ∑ U ∈ (S₁ ∩ S₂).powerset, (∏ p ∈ U, hFun g p)⁻¹ := by
    rw [← sum_filter]
    congr 1
    ext U; simp only [mem_filter, mem_powerset, subset_inter_iff]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨h.1.trans h₁, h⟩
  have hne : (∏ p ∈ S₁ ∩ S₂, g p) ≠ 0 :=
    (prod_pos fun p hp => hg0 p (h₁ (mem_inter.mp hp).1)).ne'
  rw [hsum, ← hinv, ← prod_union_inter (s₁ := S₁) (s₂ := S₂)]
  field_simp

/-- The Selberg quadratic form evaluated at the optimal weights equals `1 / G`. -/
theorem selberg_mainTerm (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D) :
    ∑ S₁ ∈ D, ∑ S₂ ∈ D, selbergWeight g D S₁ * selbergWeight g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
      = 1 / selbergG g D := by
  set G := selbergG g D with hG
  set a : Finset ι → ℝ := fun S => selbergWeight g D S * ∏ p ∈ S, g p
  set w : Finset ι → ℝ := fun U => (∏ p ∈ U, hFun g p)⁻¹
  have hG1 : 1 ≤ G := one_le_selbergG hg0 hg1 hDQ hemp
  have e1 : ∀ S₁ ∈ D, ∀ S₂ ∈ D,
      selbergWeight g D S₁ * selbergWeight g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
        = ∑ U ∈ Q.powerset, w U * ((if U ⊆ S₁ then a S₁ else 0) * (if U ⊆ S₂ then a S₂ else 0)) := by
    intro S₁ h₁ S₂ h₂
    rw [prod_union_eq hg0 hg1 (hDQ _ h₁) (hDQ _ h₂), mul_sum, mul_sum]
    refine sum_congr rfl fun U _ => ?_
    by_cases u1 : U ⊆ S₁ <;> by_cases u2 : U ⊆ S₂ <;> simp [u1, u2, a, w]
    ring
  rw [sum_congr rfl fun S₁ h₁ => sum_congr rfl fun S₂ h₂ => e1 S₁ h₁ S₂ h₂]
  have eswap : ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∑ U ∈ Q.powerset,
      w U * ((if U ⊆ S₁ then a S₁ else 0) * (if U ⊆ S₂ then a S₂ else 0))
      = ∑ U ∈ Q.powerset, w U * ((∑ S ∈ D with U ⊆ S, a S) * (∑ S ∈ D with U ⊆ S, a S)) := by
    simp_rw [sum_filter, sum_mul_sum, mul_sum]
    conv_lhs => arg 2; ext S₁; rw [sum_comm]
    rw [sum_comm]
  rw [eswap]
  have hy : ∀ U, ∑ S ∈ D with U ⊆ S, a S
      = if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0 :=
    selbergY hg0 hDQ hdown
  simp_rw [hy]
  have e3 : ∀ U ∈ Q.powerset, w U * ((if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0) *
      (if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0))
      = if U ∈ D then (∏ p ∈ U, hFun g p) / G ^ 2 else 0 := by
    intro U hU
    split_ifs with hUD
    · have hpos := prod_hFun_pos hg0 hg1 (hDQ U hUD)
      simp only [w]
      field_simp
      rw [← pow_mul, mul_comm (U.card) 2, pow_mul]; simp
    · simp
  rw [sum_congr rfl e3, ← sum_filter]
  have : Q.powerset.filter (fun U => U ∈ D) = D := by
    ext U; simp only [mem_filter, mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨hDQ U h, h⟩⟩
  rw [this, ← sum_div]
  change G / G ^ 2 = 1 / G
  field_simp

/-- The optimal Selberg weights satisfy `|λ_S| ≤ 1`. -/
theorem abs_selbergWeight_le (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    {S : Finset ι} (hS : S ∈ D) : |selbergWeight g D S| ≤ 1 := by
  set G := selbergG g D with hG
  set hp : Finset ι → ℝ := fun T => ∏ p ∈ T, hFun g p
  have hG1 : 1 ≤ G := one_le_selbergG hg0 hg1 hDQ hemp
  have hSQ := hDQ S hS
  have hnn : ∀ T ⊆ Q, 0 ≤ hp T := fun T hT => (prod_hFun_pos hg0 hg1 hT).le
  have hginv : 0 < ∏ p ∈ S, (g p)⁻¹ := prod_pos fun p h => inv_pos.mpr (hg0 p (hSQ h))
  have habs : |selbergWeight g D S|
      = (∏ p ∈ S, (g p)⁻¹) * (∑ T ∈ D with S ⊆ T, hp T) / G := by
    unfold selbergWeight
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hginv, abs_of_pos (by linarith : (0:ℝ) < G),
      abs_of_nonneg (sum_nonneg fun T hT => hnn T (hDQ T (mem_filter.mp hT).1))]
    ring
  rw [habs, div_le_one (by linarith)]
  have key : ∀ T ∈ D.filter (fun T => S ⊆ T),
      (∏ p ∈ S, (g p)⁻¹) * hp T = ∑ W ∈ S.powerset, hp (W ∪ (T \ S)) := by
    intro T hT
    have hST := (mem_filter.mp hT).2
    have h1 : hp T = hp S * hp (T \ S) := by
      simp only [hp]; rw [mul_comm, prod_sdiff hST]
    have h2 : (∏ p ∈ S, (g p)⁻¹) * hp S = ∏ p ∈ S, (1 + hFun g p) := by
      simp only [hp]; rw [← prod_mul_distrib]
      refine prod_congr rfl fun p h => ?_
      have a := hg0 p (hSQ h); have b := hg1 p (hSQ h)
      have c : 1 - g p ≠ 0 := by linarith
      unfold hFun; field_simp; ring
    rw [h1, ← mul_assoc, h2, prod_one_add, sum_mul]
    refine sum_congr rfl fun W hW => ?_
    simp only [hp]
    rw [prod_union]
    exact disjoint_of_subset_left (mem_powerset.mp hW) disjoint_sdiff
  rw [mul_sum, sum_congr rfl key, sum_comm, ← sum_product']
  rw [← sum_image (s := S.powerset ×ˢ D.filter (fun T => S ⊆ T)) (g := fun x => x.1 ∪ (x.2 \ S))
    (f := hp)]
  · apply sum_le_sum_of_subset_of_nonneg
    · intro U hU
      simp only [mem_image, mem_product, mem_powerset, mem_filter] at hU
      obtain ⟨⟨W, T⟩, ⟨hW, hT, _⟩, rfl⟩ := hU
      exact hdown T hT _ (union_subset (hW.trans (by assumption)) sdiff_subset)
    · intro U hU _
      exact hnn U (hDQ U hU)
  · intro x hx y hy hxy
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powerset, mem_filter] at hx hy
    simp only at hxy
    have e1 : x.1 = (x.1 ∪ (x.2 \ S)) ∩ S := by
      rw [union_inter_distrib_right, sdiff_inter_self, union_empty, inter_eq_left.mpr hx.1]
    have e2 : y.1 = (y.1 ∪ (y.2 \ S)) ∩ S := by
      rw [union_inter_distrib_right, sdiff_inter_self, union_empty, inter_eq_left.mpr hy.1]
    have f1 : x.2 = S ∪ (x.1 ∪ (x.2 \ S)) := by
      rw [← union_assoc, union_eq_left.mpr hx.1, union_sdiff_of_subset hx.2.2]
    have f2 : y.2 = S ∪ (y.1 ∪ (y.2 \ S)) := by
      rw [← union_assoc, union_eq_left.mpr hy.1, union_sdiff_of_subset hy.2.2]
    exact Prod.ext (by rw [e1, e2, hxy]) (by rw [f1, f2, hxy])

theorem selbergWeight_empty (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : selbergWeight g D ∅ = 1 := by
  have hG1 : 1 ≤ selbergG g D := one_le_selbergG hg0 hg1 hDQ hemp
  unfold selbergWeight
  simp only [card_empty, pow_zero, prod_empty, one_mul, empty_subset, filter_true_of_mem,
    implies_true]
  change 1 / selbergG g D * selbergG g D = 1
  field_simp

/-- **Selberg's upper-bound sieve, abstract form.**

`A` is a finite family of objects, `E a` is the set of primes dividing `a`, `Q` is the finite
set of sieving primes, and `D` is any down-closed family of subsets of `Q` containing `∅` (the
support of the Selberg weights; for the classical sieve, the sets of primes with product `< z`).
If for every `S ⊆ Q` the number of `a` divisible by all of `S` is `X * Π_{p∈S} g p + r S`, with
`0 < g p < 1`, then the number of `a` free of all primes of `Q` is at most
`X / G + Σ_{S₁, S₂ ∈ D} |r (S₁ ∪ S₂)|`, where `G = selbergG g D`. -/
theorem selberg_sieve_abstract {α : Type*} (A : Finset α) (E : α → Finset ι)
    (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    (X : ℝ) (r : Finset ι → ℝ)
    (hr : ∀ S ⊆ Q, ((A.filter (fun a => S ⊆ E a)).card : ℝ) = X * ∏ p ∈ S, g p + r S) :
    ((A.filter (fun a => Disjoint Q (E a))).card : ℝ)
      ≤ X / selbergG g D + ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
  set lam := selbergWeight g D
  have step1 : ((A.filter (fun a => Disjoint Q (E a))).card : ℝ)
      ≤ ∑ a ∈ A, (∑ S ∈ D, if S ⊆ E a then lam S else 0) ^ 2 := by
    rw [card_filter]; push_cast
    refine sum_le_sum fun a _ => ?_
    split_ifs with hd
    · have : (∑ S ∈ D, if S ⊆ E a then lam S else 0) = lam ∅ := by
        have e := sum_ite_eq' D ∅ lam
        rw [if_pos hemp] at e
        rw [← e]
        refine sum_congr rfl fun S hS => ?_
        by_cases hS0 : S = ∅
        · subst hS0; simp
        · have : ¬ S ⊆ E a := by
            intro h
            apply hS0
            exact subset_empty.mp fun x hx =>
              (disjoint_left.mp hd (hDQ S hS hx) (h hx)).elim
          simp [this, hS0]
      have e1 : lam ∅ = 1 := selbergWeight_empty hg0 hg1 hDQ hemp
      rw [this, e1]; norm_num
    · positivity
  have step2 : ∑ a ∈ A, (∑ S ∈ D, if S ⊆ E a then lam S else 0) ^ 2
      = ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ *
          ((A.filter (fun a => S₁ ∪ S₂ ⊆ E a)).card : ℝ) := by
    simp_rw [sq, sum_mul_sum, card_filter]
    push_cast
    rw [sum_comm]
    refine sum_congr rfl fun S₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun S₂ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    by_cases h1 : S₁ ⊆ E a <;> by_cases h2 : S₂ ⊆ E a <;> simp [h1, h2, union_subset_iff]
  have step3 : ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ *
          ((A.filter (fun a => S₁ ∪ S₂ ⊆ E a)).card : ℝ)
      = X * (∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * ∏ p ∈ S₁ ∪ S₂, g p)
        + ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * r (S₁ ∪ S₂) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S₁ h₁ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S₂ h₂ => ?_
    rw [hr _ (union_subset (hDQ _ h₁) (hDQ _ h₂))]; ring
  have step4 : ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * r (S₁ ∪ S₂)
      ≤ ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
    refine sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => ?_
    have a1 := abs_selbergWeight_le hg0 hg1 hDQ hdown hemp h₁
    have a2 := abs_selbergWeight_le hg0 hg1 hDQ hdown hemp h₂
    calc lam S₁ * lam S₂ * r (S₁ ∪ S₂) ≤ |lam S₁ * lam S₂ * r (S₁ ∪ S₂)| := le_abs_self _
      _ = |lam S₁| * |lam S₂| * |r (S₁ ∪ S₂)| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * 1 * |r (S₁ ∪ S₂)| := by gcongr
      _ = _ := by ring
  rw [selberg_mainTerm hg0 hg1 hDQ hdown hemp] at step3
  calc _ ≤ _ := step1
    _ = _ := step2
    _ = _ := step3
    _ ≤ X / selbergG g D + ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
      rw [mul_one_div]; linarith

end Abstract
/-! ## Counting residue conditions -/


theorem count_periodic_mul (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hper : ∀ n, P n ↔ P (n % m)) (q : ℕ) :
    Nat.count P (m * q) = q * Nat.count P m := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hfun : (fun k => P (m * q + k)) = P := by
      funext k; apply propext
      rw [hper (m * q + k), hper k, Nat.mul_add_mod]
    rw [Nat.mul_succ, Nat.count_add, ih]
    have : Nat.count (fun k => P (m * q + k)) m = Nat.count P m := by
      simp_rw [hfun]
    rw [this]; ring

/-- Counting a periodic set in an initial segment: if `P` is `m`-periodic with `K` solutions
in `[0, m)`, then the number of solutions in `[0, N)` is `N K / m` up to an error of at most `K`. -/
theorem card_filter_range_periodic (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hm : 0 < m)
    (hper : ∀ n, P n ↔ P (n % m)) (N : ℕ) :
    |(((range N).filter P).card : ℝ) - N * ((range m).filter P).card / m|
      ≤ ((range m).filter P).card := by
  rw [← Nat.count_eq_card_filter_range, ← Nat.count_eq_card_filter_range]
  set K := Nat.count P m
  have hN : N = m * (N / m) + N % m := (Nat.div_add_mod N m).symm
  have hc : Nat.count P N = (N / m) * K + Nat.count P (N % m) := by
    conv_lhs => rw [hN]
    rw [Nat.count_add, count_periodic_mul P hper]
    congr 1
    congr 1
    funext k; apply propext
    rw [hper (m * (N / m) + k), hper k, Nat.mul_add_mod]
  have hle : Nat.count P (N % m) ≤ K := Nat.count_monotone P (Nat.mod_lt N hm).le
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsR : ((N % m : ℕ) : ℝ) < m := by exact_mod_cast Nat.mod_lt N hm
  have hNR : (N : ℝ) = m * ((N / m : ℕ) : ℝ) + ((N % m : ℕ) : ℝ) := by exact_mod_cast hN
  rw [hc, abs_le]
  push_cast
  have hleR : ((Nat.count P (N % m) : ℕ) : ℝ) ≤ K := by exact_mod_cast hle
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have e : (N : ℝ) * K / m = ((N / m : ℕ) : ℝ) * K + ((N % m : ℕ) : ℝ) * K / m := by
    rw [hNR]; field_simp
  have h2 : ((N % m : ℕ) : ℝ) * K / m ≤ K := by
    rw [div_le_iff₀ hmR]; nlinarith
  have h3 : 0 ≤ ((N % m : ℕ) : ℝ) * K / m := by positivity
  rw [e]
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.count P (N % m))]


theorem card_filter_range_mul (F : ℕ → Prop) [DecidablePred F] {p : ℕ} (hp : 0 < p) (m : ℕ) :
    ((range (p * m)).filter F).card
      = ∑ j ∈ range p, ((range m).filter (fun t => F (j + p * t))).card := by
  have : ((range (p * m)).filter F).card
      = ((range p ×ˢ range m).filter (fun x => F (x.1 + p * x.2))).card := by
    refine Finset.card_nbij' (fun r => (r % p, r / p)) (fun x => x.1 + p * x.2) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_product] at hr ⊢
      refine ⟨⟨Nat.mod_lt _ hp, ?_⟩, by rw [Nat.mod_add_div]; exact hr.2⟩
      exact Nat.div_lt_of_lt_mul hr.1
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_product] at hx ⊢
      refine ⟨?_, hx.2⟩
      calc x.1 + p * x.2 < p + p * x.2 := by omega
        _ = p * (x.2 + 1) := by ring
        _ ≤ p * m := Nat.mul_le_mul_left _ hx.1.2
    · intro r _
      simp only [Nat.mod_add_div]
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_product] at hx
      simp only
      refine Prod.ext ?_ ?_
      · simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx.1.1]
      · simp only [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hx.1.1, zero_add]
  rw [this, card_filter, sum_product]
  refine sum_congr rfl fun j _ => ?_
  rw [card_filter]

theorem card_filter_range_shift (P : ℕ → Prop) [DecidablePred P] {m p : ℕ} (hm : 0 < m) (hpm : Nat.Coprime p m)
    (hper : ∀ n, P n ↔ P (n % m)) (j : ℕ) :
    ((range m).filter (fun t => P (j + p * t))).card = ((range m).filter P).card := by
  set f : ℕ → ℕ := fun t => (j + p * t) % m
  have hinj : Set.InjOn f (range m) := by
    intro t ht t' ht' h
    simp only [coe_range, Set.mem_Iio] at ht ht'
    have h1 : j + p * t ≡ j + p * t' [MOD m] := h
    have h2 := Nat.ModEq.add_left_cancel' j h1
    have h3 := Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hpm) h2
    have := Nat.mod_eq_of_lt ht; have := Nat.mod_eq_of_lt ht'
    unfold Nat.ModEq at h3; omega
  have himg : (range m).image f = range m := by
    apply eq_of_subset_of_card_le
    · intro u hu
      simp only [mem_image, mem_range] at hu ⊢
      obtain ⟨t, _, rfl⟩ := hu
      exact Nat.mod_lt _ hm
    · rw [card_image_of_injOn hinj]
  have hfilt : (range m).filter (fun t => P (j + p * t)) = (range m).filter (fun t => P (f t)) := by
    refine filter_congr fun t _ => ?_
    simp only [f]; exact hper _
  have himg2 : (range m).filter P = ((range m).filter (fun t => P (f t))).image f := by
    ext u
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hu, hP⟩
      rw [← himg] at hu
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
      exact ⟨t, ⟨ht, hP⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hP⟩, rfl⟩
      exact ⟨mem_range.mpr (Nat.mod_lt _ hm), hP⟩
  rw [hfilt, himg2, card_image_of_injOn (hinj.mono (filter_subset _ _))]

/-- Chinese remainder count: if each condition `C p` is `p`-periodic, the number of residues
modulo `Π_{p∈S} p` satisfying all of them is `Π_{p∈S} ω(p)`. -/
theorem card_filter_range_prod (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (hSc : (S : Set ℕ).Pairwise Nat.Coprime) :
    ((range (∏ p ∈ S, p)).filter (fun r => ∀ p ∈ S, C p r)).card
      = ∏ p ∈ S, ((range p).filter (C p)).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hp := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, 0 < q := fun q hq => hS q (mem_insert_of_mem hq)
    have hSc' : (S : Set ℕ).Pairwise Nat.Coprime := hSc.mono (by simp)
    have hm : 0 < ∏ q ∈ S, q := prod_pos fun q hq => hS' q hq
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q hq =>
      hSc (by simp) (by simp [hq]) (fun h => hpS (h ▸ hq))
    rw [prod_insert hpS, prod_insert hpS, card_filter_range_mul (fun r => ∀ q ∈ insert p S, C q r) hp, ← ih hS' hSc']
    have hperS : ∀ n, (∀ q ∈ S, C q n) ↔ (∀ q ∈ S, C q (n % ∏ q ∈ S, q)) := by
      intro n
      refine forall₂_congr fun q hq => ?_
      have := Nat.mod_mod_of_dvd n (dvd_prod_of_mem (fun i : ℕ => i) hq)
      rw [hper q (n % ∏ q ∈ S, q), this, ← hper q n]
    have step : ∀ j ∈ range p,
        ((range (∏ q ∈ S, q)).filter (fun t => ∀ q ∈ insert p S, C q (j + p * t))).card
          = if C p j then ((range (∏ q ∈ S, q)).filter (fun r => ∀ q ∈ S, C q r)).card else 0 := by
      intro j hj
      have hj' : ∀ t, C p (j + p * t) ↔ C p j := by
        intro t
        rw [hper p, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hj)]
      simp_rw [forall_mem_insert, hj']
      split_ifs with hc
      · simp only [hc, true_and]
        convert card_filter_range_shift (fun n => ∀ q ∈ S, C q n) hm hcop hperS j using 2
      · simp [hc]
    rw [sum_congr rfl step, ← sum_filter, sum_const, smul_eq_mul]

/-- The number `ω(p)` of residues `r ∈ [0, p)` that are removed by the local condition `C p`. -/
private noncomputable def omega (C : ℕ → ℕ → Prop) (p : ℕ) : ℕ := ((range p).filter (C p)).card

/-- The classical Selberg support: sets of primes from `Q` whose product is `< z`. -/
private noncomputable def levelFamily (Q : Finset ℕ) (z : ℕ) : Finset (Finset ℕ) :=
  Q.powerset.filter (fun S => ∏ p ∈ S, p < z)

/-- The number of `n < N` meeting every condition `C p`, `p ∈ S`, is `N Π_{p∈S} ω(p)/p` up to an
error of at most `Π_{p∈S} ω(p)`. -/
theorem card_residue_error (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (hSc : (S : Set ℕ).Pairwise Nat.Coprime) (N : ℕ) :
    |(((range N).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
        - N * ∏ p ∈ S, ((omega C p : ℝ) / p)| ≤ ∏ p ∈ S, (omega C p : ℝ) := by
  have hm : 0 < ∏ p ∈ S, p := prod_pos fun p hp => hS p hp
  have hper' : ∀ n, (∀ p ∈ S, C p n) ↔ (∀ p ∈ S, C p (n % ∏ q ∈ S, q)) := by
    intro n
    refine forall₂_congr fun q hq => ?_
    have := Nat.mod_mod_of_dvd n (dvd_prod_of_mem (fun i : ℕ => i) hq)
    rw [hper q (n % ∏ q ∈ S, q), this, ← hper q n]
  have hcount := card_filter_range_periodic (fun n => ∀ p ∈ S, C p n) hm hper' N
  have hK := card_filter_range_prod C hper S hS hSc
  have hK' : (((range (∏ p ∈ S, p)).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
      = ∏ p ∈ S, (omega C p : ℝ) := by
    have e : ∏ i ∈ S, omega C i = ∏ p ∈ S, ((range p).filter (C p)).card := rfl
    rw [← Nat.cast_prod, e, ← hK]
  rw [hK'] at hcount
  convert hcount using 3
  rw [prod_div_distrib]; push_cast; ring

/-- **Selberg's sieve for residue conditions.** For each prime `p ∈ Q` let `C p` be a
`p`-periodic condition on `ℕ` holding for `ω(p)` residues, with `0 < ω(p) < p`. Then the number
of `n < N` satisfying no condition `C p`, `p ∈ Q`, is at most
`N / G + Σ_{S₁,S₂ ∈ D} Π_{p ∈ S₁ ∪ S₂} ω(p)`, with `G = selbergG (ω/p) D`, for any down-closed
support family `D ∋ ∅` of subsets of `Q`. -/
theorem selberg_residue (N : ℕ) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 0 < p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω0 : ∀ p ∈ Q, 0 < omega C p) (hω1 : ∀ p ∈ Q, omega C p < p)
    (D : Finset (Finset ℕ)) (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D)
    (hemp : ∅ ∈ D) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / selbergG (fun p => (omega C p : ℝ) / p) D
        + ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) := by
  set g : ℕ → ℝ := fun p => (omega C p : ℝ) / p
  have hg0 : ∀ p ∈ Q, 0 < g p := fun p hp =>
    div_pos (by exact_mod_cast hω0 p hp) (by exact_mod_cast hQ p hp)
  have hg1 : ∀ p ∈ Q, g p < 1 := fun p hp => by
    have : (0 : ℝ) < p := by exact_mod_cast hQ p hp
    simp only [g]; rw [div_lt_one this]; exact_mod_cast hω1 p hp
  set E : ℕ → Finset ℕ := fun n => Q.filter (fun p => C p n)
  set r : Finset ℕ → ℝ := fun S =>
    (((range N).filter (fun n => S ⊆ E n)).card : ℝ) - N * ∏ p ∈ S, g p
  have key := selberg_sieve_abstract (range N) E hg0 hg1 hDQ hdown hemp (N : ℝ) r
    (fun S _ => by simp only [r]; rw [add_sub_cancel])
  have hrem : ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)|
      ≤ ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) := by
    refine sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => ?_
    have hSQ : S₁ ∪ S₂ ⊆ Q := union_subset (hDQ _ h₁) (hDQ _ h₂)
    have hc : ((range N).filter (fun n => S₁ ∪ S₂ ⊆ E n)).card
        = ((range N).filter (fun n => ∀ p ∈ S₁ ∪ S₂, C p n)).card := by
      congr 1; ext n
      simp only [E, mem_filter, subset_iff]
      exact ⟨fun h => ⟨h.1, fun p hp => (h.2 hp).2⟩, fun h => ⟨h.1, fun p hp => ⟨hSQ hp, h.2 p hp⟩⟩⟩
    have := card_residue_error C hper (S₁ ∪ S₂) (fun p hp => hQ p (hSQ hp))
      (hQc.mono (by exact_mod_cast hSQ)) N
    simp only [r]; rw [hc]
    exact this
  have k2 := key.trans (add_le_add le_rfl hrem)
  have hc : ((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card
      = ((range N).filter (fun n => Disjoint Q (E n))).card := by
    congr 1; ext n
    simp only [E, disjoint_left, mem_filter, not_and]
    exact ⟨fun h => ⟨h.1, fun p hp _ => h.2 p hp⟩, fun h => ⟨h.1, fun p hp => h.2 hp hp⟩⟩
  have hc' : (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      = (((range N).filter (fun n => Disjoint Q (E n))).card : ℝ) := by
    exact_mod_cast hc
  rw [hc']
  exact k2

theorem levelFamily_subset {Q : Finset ℕ} {z : ℕ} : ∀ S ∈ levelFamily Q z, S ⊆ Q :=
  fun _ hS => mem_powerset.mp (mem_filter.mp hS).1

theorem levelFamily_down {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 0 < p) {z : ℕ} :
    ∀ S ∈ levelFamily Q z, ∀ T ⊆ S, T ∈ levelFamily Q z := by
  intro S hS T hT
  simp only [levelFamily, mem_filter, mem_powerset] at hS ⊢
  refine ⟨hT.trans hS.1, lt_of_le_of_lt ?_ hS.2⟩
  exact prod_le_prod_of_subset_of_one_le' hT fun p hp _ => hQ p (hS.1 hp)

theorem empty_mem_levelFamily {Q : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) : ∅ ∈ levelFamily Q z := by
  simp only [levelFamily, mem_filter, empty_mem_powerset, prod_empty, true_and]; omega

/-- Distinct subsets of a pairwise coprime family of numbers `≥ 2` have distinct products. -/
theorem prod_injOn {Q : Finset ℕ} (hQ2 : ∀ p ∈ Q, 2 ≤ p) (hQc : (Q : Set ℕ).Pairwise Nat.Coprime)
    {S T : Finset ℕ} (hS : S ⊆ Q) (hT : T ⊆ Q) (h : ∏ p ∈ S, p = ∏ p ∈ T, p) : S = T := by
  have key : ∀ {S T : Finset ℕ}, S ⊆ Q → T ⊆ Q → ∏ p ∈ S, p = ∏ p ∈ T, p → S ⊆ T := by
    intro S T hS hT h p hp
    by_contra hpT
    have hdvd : p ∣ ∏ q ∈ T, q := h ▸ dvd_prod_of_mem (fun i : ℕ => i) hp
    have hcop : Nat.Coprime p (∏ q ∈ T, q) := Nat.Coprime.prod_right fun q hq =>
      hQc (hS hp) (hT hq) (fun e => hpT (e ▸ hq))
    have := Nat.Coprime.eq_one_of_dvd hcop hdvd
    have := hQ2 p (hS hp)
    omega
  exact Subset.antisymm (key hS hT h) (key hT hS h.symm)

theorem card_levelFamily_le {Q : Finset ℕ} (hQ2 : ∀ p ∈ Q, 2 ≤ p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime) (z : ℕ) :
    (levelFamily Q z).card ≤ z := by
  have := card_le_card_of_injOn (s := levelFamily Q z) (t := range z) (fun S => ∏ p ∈ S, p)
    (fun S hS => by
      simp only [levelFamily, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hS
      simp only [coe_range, Set.mem_Iio]; exact hS.2)
    (fun S hS T hT h => by
      simp only [levelFamily, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hS hT
      exact prod_injOn hQ2 hQc hS.1 hT.1 h)
  simpa using this

/-- **Selberg's sieve at level `z`, with a crude explicit remainder.** With the classical support
`levelFamily Q z` (products of primes `< z`), the number of `n < N` meeting no condition `C p`,
`p ∈ Q`, is at most `N / G + z ^ 4`. -/
theorem selberg_residue_level (N z : ℕ) (hz : 2 ≤ z) (Q : Finset ℕ) (hQ2 : ∀ p ∈ Q, 2 ≤ p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω0 : ∀ p ∈ Q, 0 < omega C p) (hω1 : ∀ p ∈ Q, omega C p < p) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / selbergG (fun p => (omega C p : ℝ) / p) (levelFamily Q z) + (z : ℝ) ^ 4 := by
  have hQ : ∀ p ∈ Q, 0 < p := fun p hp => by have := hQ2 p hp; omega
  have key := selberg_residue N Q hQ hQc C hper hω0 hω1 (levelFamily Q z) levelFamily_subset
    (levelFamily_down hQ) (empty_mem_levelFamily hz)
  refine key.trans (add_le_add le_rfl ?_)
  have hterm : ∀ S₁ ∈ levelFamily Q z, ∀ S₂ ∈ levelFamily Q z,
      ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) ≤ (z : ℝ) ^ 2 := by
    intro S₁ h₁ S₂ h₂
    have h₁' := h₁; have h₂' := h₂
    simp only [levelFamily, mem_filter, mem_powerset] at h₁' h₂'
    have hSQ : S₁ ∪ S₂ ⊆ Q := union_subset h₁'.1 h₂'.1
    have a : ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) ≤ ∏ p ∈ S₁ ∪ S₂, (p : ℝ) :=
      prod_le_prod (fun p _ => by positivity)
        (fun p hp => by exact_mod_cast (hω1 p (hSQ hp)).le)
    have b : ∏ p ∈ S₁ ∪ S₂, p ≤ (∏ p ∈ S₁, p) * ∏ p ∈ S₂, p := by
      rw [← prod_union_inter]
      exact Nat.le_mul_of_pos_right _ (prod_pos fun p hp => hQ p (h₁'.1 (mem_inter.mp hp).1))
    have c : (∏ p ∈ S₁, p) * ∏ p ∈ S₂, p ≤ z * z :=
      Nat.mul_le_mul h₁'.2.le h₂'.2.le
    have : ((∏ p ∈ S₁ ∪ S₂, p : ℕ) : ℝ) ≤ (z : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast b.trans c
    push_cast at this
    linarith
  calc ∑ S₁ ∈ levelFamily Q z, ∑ S₂ ∈ levelFamily Q z, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ)
      ≤ ∑ S₁ ∈ levelFamily Q z, ∑ S₂ ∈ levelFamily Q z, (z : ℝ) ^ 2 :=
        sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => hterm S₁ h₁ S₂ h₂
    _ = ((levelFamily Q z).card : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
        simp only [sum_const, nsmul_eq_mul]; ring
    _ ≤ (z : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
        have h1 : ((levelFamily Q z).card : ℝ) ≤ z := by exact_mod_cast card_levelFamily_le hQ2 hQc z
        have h0 : (0 : ℝ) ≤ ((levelFamily Q z).card : ℝ) := Nat.cast_nonneg _
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 2) (by positivity)
    _ = (z : ℝ) ^ 4 := by ring

/-- `selbergG` only depends on `g` on the primes of `Q`. -/
theorem selbergG_congr {Q : Finset ℕ} {D : Finset (Finset ℕ)} (hDQ : ∀ S ∈ D, S ⊆ Q)
    {g g' : ℕ → ℝ} (h : ∀ p ∈ Q, g p = g' p) : selbergG g D = selbergG g' D := by
  unfold selbergG hFun
  exact sum_congr rfl fun S hS => prod_congr rfl fun p hp => by rw [h p (hDQ S hS hp)]

/-! ## Selberg's G ≥ log z for the one-dimensional prime sieve -/

theorem hFun_inv_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ hFun (fun p : ℕ => 1 / (p : ℝ)) p := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp
  unfold hFun
  apply div_nonneg (by positivity)
  rw [sub_nonneg, div_le_one (by linarith)]; linarith

/-- Truncated geometric series: `Σ_{1 ≤ k < K} p^{-k} ≤ 1/(p-1) = h(p)`. -/
theorem geom_le_hFun {p : ℕ} (hp : 2 ≤ p) (K : ℕ) :
    ∑ k ∈ Ico 1 K, (1 / (p : ℝ)) ^ k ≤ hFun (fun p : ℕ => 1 / (p : ℝ)) p := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have := geom_sum_Ico_le_of_lt_one (m := 1) (n := K) (x := 1 / (p : ℝ)) (by positivity)
    (by rw [div_lt_one (by linarith)]; linarith)
  simpa [hFun] using this

/-- For a set `S` of primes, the `m < z` with prime support exactly `S` contribute at most
`Π_{p∈S} 1/(p-1)` to the harmonic sum. -/
theorem sum_fiber_le_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (z : ℕ) :
    ∑ m ∈ (Ico 1 z).filter (fun m => m.primeFactors = S), 1 / (m : ℝ)
      ≤ ∏ p ∈ S, hFun (fun p : ℕ => 1 / (p : ℝ)) p := by
  set F := (Ico 1 z).filter (fun m => m.primeFactors = S)
  set φ : ℕ → ((a : ℕ) → a ∈ S → ℕ) := fun m => fun p _ => m.factorization p
  have hF : ∀ m ∈ F, m ≠ 0 ∧ m < z ∧ m.primeFactors = S := by
    intro m hm
    simp only [F, mem_filter, mem_Ico] at hm
    exact ⟨by omega, hm.1.2, hm.2⟩
  have hinj : Set.InjOn φ F := by
    intro m hm m' hm' h
    obtain ⟨h0, -, hpf⟩ := hF m hm
    obtain ⟨h0', -, hpf'⟩ := hF m' hm'
    refine Nat.eq_of_factorization_eq h0 h0' fun p => ?_
    by_cases hp : p ∈ S
    · exact congrFun (congrFun h p) hp
    · have a : p ∉ m.factorization.support := by rw [Nat.support_factorization, hpf]; exact hp
      have b : p ∉ m'.factorization.support := by rw [Nat.support_factorization, hpf']; exact hp
      rw [Finsupp.notMem_support_iff.mp a, Finsupp.notMem_support_iff.mp b]
  have himg : F.image φ ⊆ S.pi (fun _ => Ico 1 z) := by
    intro f hf
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hf
    obtain ⟨h0, hz, hpf⟩ := hF m hm
    rw [mem_pi]
    intro p hp
    simp only [φ, mem_Ico]
    have hp' : p ∈ m.factorization.support := by rw [Nat.support_factorization, hpf]; exact hp
    exact ⟨Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp'),
      (Nat.factorization_lt p h0).trans hz⟩
  have hterm : ∀ m ∈ F, ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (φ m x.1 x.2) = 1 / (m : ℝ) := by
    intro m hm
    obtain ⟨h0, -, hpf⟩ := hF m hm
    simp only [φ]
    rw [prod_attach S (fun p => (1 / (p : ℝ)) ^ m.factorization p)]
    have e : (m : ℝ) = ∏ p ∈ S, (p : ℝ) ^ m.factorization p := by
      conv_lhs => rw [Nat.prod_primeFactors_pow_factorization h0]
      rw [hpf]; push_cast; rfl
    rw [e]; simp only [div_pow, one_pow]; rw [prod_div_distrib, prod_const_one]
  have hnn : ∀ f ∈ S.pi (fun _ => Ico 1 z),
      0 ≤ ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (f x.1 x.2) := fun f _ =>
    prod_nonneg fun x _ => by positivity
  calc ∑ m ∈ F, 1 / (m : ℝ)
      = ∑ m ∈ F, ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (φ m x.1 x.2) :=
        (sum_congr rfl hterm).symm
    _ = ∑ f ∈ F.image φ, ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (f x.1 x.2) :=
        (sum_image (f := fun f => ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (f x.1 x.2)) hinj).symm
    _ ≤ ∑ f ∈ S.pi (fun _ => Ico 1 z), ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (f x.1 x.2) :=
        sum_le_sum_of_subset_of_nonneg himg fun f hf _ => hnn f hf
    _ = ∏ p ∈ S, ∑ k ∈ Ico 1 z, (1 / (p : ℝ)) ^ k :=
        (prod_sum S (fun _ => Ico 1 z) (fun p k => (1 / (p : ℝ)) ^ k)).symm
    _ ≤ ∏ p ∈ S, hFun (fun p : ℕ => 1 / (p : ℝ)) p :=
        prod_le_prod (fun p _ => sum_nonneg fun k _ => by positivity)
          (fun p hp => geom_le_hFun (hS p hp).two_le z)

/-- **Selberg's `G` dominates the harmonic sum** (one-dimensional prime case). If `Q` is a set
of primes containing every prime `< z`, then with `g(p) = 1/p`,
`Σ_{1 ≤ m < z} 1/m ≤ G = Σ_{S ⊆ Q, Π S < z} Π_{p∈S} 1/(p-1)`. -/
theorem harmonic_le_selbergG (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (z : ℕ) (hQz : ∀ p, p.Prime → p < z → p ∈ Q) :
    ∑ m ∈ Ico 1 z, 1 / (m : ℝ) ≤ selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z) := by
  have hmaps : ∀ m ∈ Ico 1 z, m.primeFactors ∈ levelFamily Q z := by
    intro m hm
    rw [mem_Ico] at hm
    have h0 : m ≠ 0 := by omega
    simp only [levelFamily, mem_filter, mem_powerset]
    refine ⟨fun p hp => ?_, ?_⟩
    · have hpp := Nat.prime_of_mem_primeFactors hp
      exact hQz p hpp (lt_of_le_of_lt (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp))
        hm.2)
    · exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)) hm.2
  rw [← sum_fiberwise_of_maps_to hmaps]
  unfold selbergG
  refine sum_le_sum fun S hS => ?_
  have hSQ : S ⊆ Q := mem_powerset.mp (mem_filter.mp hS).1
  exact sum_fiber_le_prod S (fun p hp => hQ p (hSQ hp)) z

/-- `log z ≤ Σ_{1 ≤ m < z} 1/m` for `z ≥ 1`. -/
theorem log_le_sum_Ico_inv (z : ℕ) (hz : 1 ≤ z) :
    Real.log z ≤ ∑ m ∈ Ico 1 z, 1 / (m : ℝ) := by
  obtain ⟨n, rfl⟩ : ∃ n, z = n + 1 := ⟨z - 1, by omega⟩
  have h := log_add_one_le_harmonic n
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  have e : Ico 1 (n + 1) = Icc 1 n := by ext; simp [mem_Ico, mem_Icc]
  rw [e]; simpa using h

/-- **`G ≥ log z`** for the one-dimensional prime sieve: `Q` a set of primes containing all
primes `< z`, `g(p) = 1/p`, support `levelFamily Q z`. -/
theorem log_le_selbergG (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (z : ℕ) (hz : 1 ≤ z) (hQz : ∀ p, p.Prime → p < z → p ∈ Q) :
    Real.log z ≤ selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z) :=
  (log_le_sum_Ico_inv z hz).trans (harmonic_le_selbergG Q hQ z hQz)

/-! ## Removing the primes dividing `q` from `G` -/

theorem selbergG_le_prod_mul (z q : ℕ) (hq : q ≠ 0) :
    selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily ((range z).filter Nat.Prime) z)
      ≤ (∏ p ∈ q.primeFactors, (1 + hFun (fun p : ℕ => 1 / (p : ℝ)) p)) *
        selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z) := by
  set g : ℕ → ℝ := fun p : ℕ => 1 / (p : ℝ)
  set P := q.primeFactors
  set LF := levelFamily ((range z).filter Nat.Prime) z
  set LFq := levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z
  set H : Finset ℕ → ℝ := fun S => ∏ p ∈ S, hFun g p
  have hH : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → 0 ≤ H S := fun S hS =>
    prod_nonneg fun p hp => hFun_inv_nonneg (hS p hp).two_le
  set ψ : Finset ℕ → Finset ℕ × Finset ℕ := fun S => (S ∩ P, S \ P)
  have hinj : Set.InjOn ψ LF := by
    intro S _ T _ h
    simp only [ψ, Prod.mk.injEq] at h
    rw [← sdiff_union_inter S P, ← sdiff_union_inter T P, h.1, h.2]
  have himg : LF.image ψ ⊆ P.powerset ×ˢ LFq := by
    intro x hx
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hx
    simp only [LF, levelFamily, mem_filter, mem_powerset] at hS
    simp only [ψ, mem_product, mem_powerset, LFq, levelFamily, mem_filter]
    refine ⟨inter_subset_right, ?_, ?_⟩
    · intro p hp
      rw [mem_sdiff] at hp
      have h1 := hS.1 hp.1
      rw [mem_filter] at h1 ⊢
      exact ⟨h1.1, h1.2, fun hd => hp.2 (Nat.mem_primeFactors.mpr ⟨h1.2, hd, hq⟩)⟩
    · refine lt_of_le_of_lt ?_ hS.2
      exact prod_le_prod_of_subset_of_one_le' sdiff_subset
        fun p hp _ => (mem_filter.mp (hS.1 hp)).2.one_lt.le
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hLFq : ∀ S ∈ LFq, ∀ p ∈ S, p.Prime := fun S hS p hp => by
    simp only [LFq, levelFamily, mem_filter, mem_powerset] at hS
    exact (mem_filter.mp (hS.1 hp)).2.1
  calc selbergG g LF = ∑ S ∈ LF, H (ψ S).1 * H (ψ S).2 := by
        unfold selbergG; refine sum_congr rfl fun S _ => ?_
        simp only [H, ψ]; rw [prod_inter_mul_prod_sdiff]
    _ = ∑ x ∈ LF.image ψ, H x.1 * H x.2 :=
        (sum_image (f := fun x => H x.1 * H x.2) hinj).symm
    _ ≤ ∑ x ∈ P.powerset ×ˢ LFq, H x.1 * H x.2 :=
        sum_le_sum_of_subset_of_nonneg himg fun x hx _ =>
          mul_nonneg (hH _ fun p hp => hPp p (mem_powerset.mp (mem_product.mp hx).1 hp))
            (hH _ (hLFq _ (mem_product.mp hx).2))
    _ = (∑ A ∈ P.powerset, H A) * ∑ B ∈ LFq, H B := by rw [sum_product, sum_mul_sum]
    _ = _ := by rw [prod_one_add]; rfl

/-- `φ(q)/q = Π_{p ∣ q} (1 - 1/p)` and `Π_{p∣q} (1 + h(p)) · φ(q)/q = 1` for `h(p) = 1/(p-1)`. -/
theorem prod_one_add_hFun_mul_totient (q : ℕ) (hq : q ≠ 0) :
    (∏ p ∈ q.primeFactors, (1 + hFun (fun p : ℕ => 1 / (p : ℝ)) p)) * ((Nat.totient q : ℝ) / q) = 1 := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors q)
  push_cast at h
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  rw [h, mul_div_cancel_left₀ _ hq0, ← prod_mul_distrib]
  refine prod_eq_one fun p hp => ?_
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (p : ℝ) ≠ 0 := by linarith
  unfold hFun
  field_simp
  ring

/-- **Selberg's `G` for primes not dividing `q`:** `(φ(q)/q) log z ≤ G_q`, where
`G_q = Σ_{S ⊆ {p < z prime, p ∤ q}, Π S < z} Π_{p∈S} 1/(p-1)`. -/
theorem totient_mul_log_le_selbergG (z q : ℕ) (hz : 1 ≤ z) (hq : q ≠ 0) :
    (Nat.totient q : ℝ) / q * Real.log z
      ≤ selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z) := by
  have hG := log_le_selbergG ((range z).filter Nat.Prime) (fun p hp => (mem_filter.mp hp).2) z hz
    (fun p hp hpz => mem_filter.mpr ⟨mem_range.mpr hpz, hp⟩)
  have hsplit := selbergG_le_prod_mul z q hq
  have hone := prod_one_add_hFun_mul_totient q hq
  have hr : 0 ≤ (Nat.totient q : ℝ) / q := by positivity
  calc (Nat.totient q : ℝ) / q * Real.log z
      ≤ (Nat.totient q : ℝ) / q * selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter Nat.Prime) z) := mul_le_mul_of_nonneg_left hG hr
    _ ≤ (Nat.totient q : ℝ) / q * ((∏ p ∈ q.primeFactors, (1 + hFun (fun p : ℕ => 1 / (p : ℝ)) p)) *
        selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z)) :=
        mul_le_mul_of_nonneg_left hsplit hr
    _ = _ := by rw [← mul_assoc, mul_comm ((Nat.totient q : ℝ) / q), hone, one_mul]

/-- **Selberg sieve on `r + q j`.** The number of `j < N` with `r + q j` a prime `≥ z` is at most
`N / G_q + z^4` (no coprimality assumption on `r, q` needed). -/
theorem sifted_count (r q N z : ℕ) (_hq : 1 ≤ q) (hz : 2 ≤ z) :
    (((range N).filter (fun j => (r + q * j).Prime ∧ z ≤ r + q * j)).card : ℝ)
      ≤ N / selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z) + (z : ℝ) ^ 4 := by
  set Q := (range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)
  have hQ2 : ∀ p ∈ Q, 2 ≤ p := fun p hp => (mem_filter.mp hp).2.1.two_le
  have hQc : (Q : Set ℕ).Pairwise Nat.Coprime := fun p hp p' hp' hne =>
    (Nat.coprime_primes (mem_filter.mp hp).2.1 (mem_filter.mp hp').2.1).mpr hne
  set C : ℕ → ℕ → Prop := fun ℓ j => ℓ ∣ r + q * j
  have hper : ∀ ℓ n, C ℓ n ↔ C ℓ (n % ℓ) := by
    intro ℓ n
    simp only [C]
    have e : r + q * n = (r + q * (n % ℓ)) + ℓ * (q * (n / ℓ)) := by
      conv_lhs => rw [← Nat.mod_add_div n ℓ]
      ring
    rw [e]
    exact Nat.dvd_add_left (dvd_mul_right _ _)
  have hω : ∀ ℓ ∈ Q, omega C ℓ = 1 := by
    intro ℓ hℓ
    have hℓp := (mem_filter.mp hℓ).2.1
    have hcop : Nat.Coprime q ℓ := ((Nat.Prime.coprime_iff_not_dvd hℓp).mpr (mem_filter.mp hℓ).2.2).symm
    have hP : ∀ n, ℓ ∣ n ↔ ℓ ∣ n % ℓ := fun n => (Nat.dvd_mod_iff (dvd_refl ℓ)).symm
    have := card_filter_range_shift (fun t => ℓ ∣ t) hℓp.pos hcop hP r
    unfold omega
    simp only [C]
    rw [this]
    have e : (range ℓ).filter (fun t => ℓ ∣ t) = {0} := by
      ext t
      simp only [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩; exact Nat.eq_zero_of_dvd_of_lt h2 h1
      · rintro rfl; exact ⟨hℓp.pos, dvd_zero ℓ⟩
    rw [e, card_singleton]
  have hω0 : ∀ p ∈ Q, 0 < omega C p := fun p hp => by rw [hω p hp]; omega
  have hω1 : ∀ p ∈ Q, omega C p < p := fun p hp => by rw [hω p hp]; have := hQ2 p hp; omega
  have key := selberg_residue_level N z hz Q hQ2 hQc C hper hω0 hω1
  have hG : selbergG (fun p => (omega C p : ℝ) / p) (levelFamily Q z)
      = selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z) :=
    selbergG_congr levelFamily_subset fun p hp => by rw [hω p hp]; simp
  rw [hG] at key
  refine le_trans ?_ key
  have hsub : (range N).filter (fun j => (r + q * j).Prime ∧ z ≤ r + q * j)
      ⊆ (range N).filter (fun n => ∀ p ∈ Q, ¬ C p n) := by
    intro j hj
    rw [mem_filter] at hj ⊢
    refine ⟨hj.1, fun ℓ hℓ hd => ?_⟩
    have hℓp := (mem_filter.mp hℓ).2.1
    have hℓz := mem_range.mp (mem_filter.mp hℓ).1
    rcases hj.2.1.eq_one_or_self_of_dvd ℓ hd with h | h
    · exact hℓp.one_lt.ne' h
    · omega
  have hcR : (((range N).filter (fun j => (r + q * j).Prime ∧ z ≤ r + q * j)).card : ℝ)
      ≤ (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  refine le_of_le_of_eq hcR ?_
  congr 2
  ext n; simp only [mem_filter]

/-- **Sieve form of Brun–Titchmarsh in progressions.** For `q ≥ 1`, `z ≥ 2` and any `a`,
`#{p ≤ x prime : p ≡ a (mod q)} ≤ z + (⌊x/q⌋ + 1) / ((φ(q)/q) log z) + z^4`. -/
theorem primes_AP_le_sieve (x q a z : ℕ) (hq : 1 ≤ q) (hz : 2 ≤ z) :
    (((range (x + 1)).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℝ)
      ≤ z + ((x / q : ℕ) + 1 : ℝ) / ((Nat.totient q : ℝ) / q * Real.log z) + (z : ℝ) ^ 4 := by
  set A := (range (x + 1)).filter (fun p => p.Prime ∧ p % q = a % q)
  set B := (range (x / q + 1)).filter
    (fun j => (a % q + q * j).Prime ∧ z ≤ a % q + q * j)
  have hsub : A ⊆ (range z).filter Nat.Prime ∪ B.image (fun j => a % q + q * j) := by
    intro p hp
    simp only [A, mem_filter, mem_range] at hp
    rw [mem_union]
    by_cases hpz : p < z
    · left; exact mem_filter.mpr ⟨mem_range.mpr hpz, hp.2.1⟩
    · right
      refine mem_image.mpr ⟨p / q, ?_, ?_⟩
      · have e : a % q + q * (p / q) = p := by rw [← hp.2.2]; exact Nat.mod_add_div p q
        simp only [B, mem_filter, mem_range, e]
        refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)), hp.2.1, by omega⟩
      · rw [← hp.2.2]; exact Nat.mod_add_div p q
  have hcard : (A.card : ℝ) ≤ z + B.card := by
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 : ((range z).filter Nat.Prime).card ≤ z := (card_filter_le _ _).trans (card_range z).le
    have h3 := card_image_le (s := B) (f := fun j => a % q + q * j)
    have : A.card ≤ z + B.card := by omega
    exact_mod_cast this
  have hB := sifted_count (a % q) q (x / q + 1) z hq hz
  have hGq := totient_mul_log_le_selbergG z q (by omega) (by omega)
  have hlog : 0 < Real.log z := Real.log_pos (by exact_mod_cast hz)
  have hpos : 0 < (Nat.totient q : ℝ) / q * Real.log z := by
    have : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
    have : (0 : ℝ) < q := by exact_mod_cast hq
    positivity
  have hdiv : ((x / q + 1 : ℕ) : ℝ) / selbergG (fun p : ℕ => 1 / (p : ℝ))
        (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z)
      ≤ ((x / q : ℕ) + 1 : ℝ) / ((Nat.totient q : ℝ) / q * Real.log z) := by
    push_cast
    exact div_le_div_of_nonneg_left (by positivity) hpos hGq
  linarith

/-! ## Choosing the level `z = ⌈t^{1/5}⌉` -/

theorem level_choice (t : ℝ) (ht : 1 < t) :
    2 ≤ ⌈t ^ (1 / 5 : ℝ)⌉₊ ∧ Real.log t / 5 ≤ Real.log ⌈t ^ (1 / 5 : ℝ)⌉₊ ∧
      (⌈t ^ (1 / 5 : ℝ)⌉₊ : ℝ) + (⌈t ^ (1 / 5 : ℝ)⌉₊ : ℝ) ^ 4 ≤ 160 * t / Real.log t := by
  set u := t ^ (1 / 5 : ℝ) with hu
  have hu1 : 1 < u := Real.one_lt_rpow ht (by norm_num)
  have hu5 : u ^ 5 = t := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hlogt : Real.log t = 5 * Real.log u := by
    rw [← hu5, Real.log_pow]; norm_num
  have hz2 : 1 < ⌈u⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hu1)
  have hzle : (⌈u⌉₊ : ℝ) ≤ 2 * u := by
    have := Nat.ceil_lt_add_one (show 0 ≤ u by linarith); linarith
  have hzge : u ≤ ⌈u⌉₊ := Nat.le_ceil u
  refine ⟨hz2, ?_, ?_⟩
  · rw [hlogt]
    have := Real.log_le_log (by linarith) hzge
    linarith
  · have hlpos : 0 < Real.log t := Real.log_pos ht
    have hlu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hz4 : (⌈u⌉₊ : ℝ) ^ 4 ≤ (2 * u) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hzle 4
    rw [le_div_iff₀ hlpos]
    have hu4 : 1 ≤ u ^ 3 := one_le_pow₀ hu1.le
    have h1 : (⌈u⌉₊ : ℝ) + (⌈u⌉₊ : ℝ) ^ 4 ≤ 32 * u ^ 4 := by nlinarith
    have h2 : Real.log t ≤ 5 * u := by linarith
    have h3 : 0 ≤ (⌈u⌉₊ : ℝ) + (⌈u⌉₊ : ℝ) ^ 4 := by positivity
    calc ((⌈u⌉₊ : ℝ) + (⌈u⌉₊ : ℝ) ^ 4) * Real.log t ≤ (32 * u ^ 4) * (5 * u) :=
          mul_le_mul h1 h2 hlpos.le (by positivity)
      _ = 160 * u ^ 5 := by ring
      _ = 160 * t := by rw [hu5]

/-- **Brun–Titchmarsh in arithmetic progressions.** For `1 ≤ q < x` and any `a`,
`#{p ≤ x prime : p ≡ a (mod q)} ≤ 170 x / (φ(q) log(x/q))`. -/
theorem brun_titchmarsh_AP (x q a : ℕ) (hq : 1 ≤ q) (hqx : q < x) :
    (((range (x + 1)).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℝ)
      ≤ 170 * x / (Nat.totient q * Real.log ((x : ℝ) / q)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hqxR : (q : ℝ) < x := by exact_mod_cast hqx
  set t : ℝ := (x : ℝ) / q with ht
  have ht1 : 1 < t := by rw [ht, lt_div_iff₀ hq0]; linarith
  obtain ⟨hz2, hlz, herr⟩ := level_choice t ht1
  set z := ⌈t ^ (1 / 5 : ℝ)⌉₊
  have h := primes_AP_le_sieve x q a z hq hz2
  have hL : 0 < Real.log t := Real.log_pos ht1
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hφq : (Nat.totient q : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hnum : ((x / q : ℕ) + 1 : ℝ) ≤ 2 * t := by
    have : ((x / q : ℕ) : ℝ) ≤ t := Nat.cast_div_le
    linarith
  have hden : (Nat.totient q : ℝ) / q * (Real.log t / 5)
      ≤ (Nat.totient q : ℝ) / q * Real.log z :=
    mul_le_mul_of_nonneg_left hlz (by positivity)
  have hmain : ((x / q : ℕ) + 1 : ℝ) / ((Nat.totient q : ℝ) / q * Real.log z)
      ≤ 10 * x / (Nat.totient q * Real.log t) := by
    calc ((x / q : ℕ) + 1 : ℝ) / ((Nat.totient q : ℝ) / q * Real.log z)
        ≤ (2 * t) / ((Nat.totient q : ℝ) / q * (Real.log t / 5)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 10 * x / (Nat.totient q * Real.log t) := by rw [ht]; field_simp; ring
  have herr' : 160 * t / Real.log t ≤ 160 * x / (Nat.totient q * Real.log t) := by
    have e : 160 * t / Real.log t = 160 * x / (q * Real.log t) := by rw [ht]; field_simp
    rw [e]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hφq hL.le)
  have e : 170 * (x : ℝ) / (Nat.totient q * Real.log t)
      = 10 * x / (Nat.totient q * Real.log t) + 160 * x / (Nat.totient q * Real.log t) := by ring
  linarith

end HilbertDB.BrunTitchmarsh

end

open Filter

private theorem poly_gap (C : ℕ) : ∀ᶠ k : ℕ in atTop, C*k^2 ≤ 2^k := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ) < 2)).const_mul (C:ℝ)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with k hk
  change (C:ℝ) * ((k:ℝ)^2 / 2^k) < 1 at hk
  rw [← mul_div_assoc,div_lt_one (by positivity)] at hk
  exact_mod_cast hk.le

private theorem prime_floor : ∀ᶠ k : ℕ in atTop,
    4^k ≤ 8 * (Nat.primesLE (4^k)).card * k := by
  filter_upwards [poly_gap 100, eventually_ge_atTop 2] with k hk hk2
  have big : 100*(k:ℝ) ≤ 2^k := by
    exact_mod_cast (show 100*k ≤ 2^k by nlinarith)
  have kr : (2:ℝ) ≤ k := by exact_mod_cast hk2
  have eq : (4:ℝ)^k = (2^k)^2 := by rw [← pow_mul,mul_comm,pow_mul];norm_num
  have lh : Real.log ((4:ℝ)^k) ≤ 2*k := by
    rw [eq,Real.log_pow,Real.log_pow]; push_cast
    nlinarith [Real.log_two_lt_d9]
  have lp : Real.log ((4:ℝ)^k+1) ≤ 3*k := by
    refine (Real.log_le_log (by positivity) (show (4:ℝ)^k+1 ≤ 2*4^k by
      linarith [one_le_pow₀ (n:=k) (by norm_num : (1:ℝ) ≤ 4)])).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_two_lt_d9]
  have low := Chebyshev.theta_ge (4^k)
  have hi : Chebyshev.theta (↑(4^k : ℕ)) ≤ (Nat.primesLE (4^k)).card * (2 * (k:ℝ)) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp => (Real.log_le_log ?_ ?_).trans lh
    · exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
    · exact_mod_cast (Nat.mem_primesLE.mp hp).1
  push_cast at low hi
  rw [eq,Real.sqrt_sq (by positivity)] at low
  rw [eq] at hi lh lp
  have hsmall : (3:ℝ)*k ≤ 2^k* k := by nlinarith
  have hct : (4:ℝ)^k ≤ 8 * (Nat.primesLE (4^k)).card * (k:ℝ) := by
    rw [eq]
    linarith only [low,hi,hsmall,lp,mul_le_mul_of_nonneg_left lh (by positivity : (0:ℝ) ≤ 2 * 2^k),
      mul_le_mul_of_nonneg_right big (by positivity : (0:ℝ) ≤ 2^k),
      mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le (by positivity : (0:ℝ) ≤ (2^k)^2),
      show (0:ℝ) ≤ (2^k)^2 by positivity]
  exact_mod_cast hct

private theorem prime_ceiling : ∀ᶠ k : ℕ in atTop,
    (Nat.primesLE (4^k)).card * k ≤ 4 * 4^k := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually
    (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num)))
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with k hk hk0
  have ke : k ≤ 4^k := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) k)
  have hc := hN (4^k) (hk.trans ke)
  rw [Nat.floor_natCast] at hc
  have kr : (0:ℝ) < k := by exact_mod_cast hk0
  have l4 : 1 ≤ Real.log 4 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]; norm_num; linarith [Real.log_two_gt_d9]
  have hlog : (k:ℝ) ≤ Real.log (↑(4^k : ℕ)) := by
    push_cast;rw [Real.log_pow];nlinarith
  have hu := (le_div_iff₀ (kr.trans_le hlog)).mp hc
  rw [Nat.primesLE_card_eq_primeCounting]
  have hu' : ((4^k : ℕ).primeCounting : ℝ) * k ≤ 4 * (↑(4^k : ℕ) : ℝ) := by
    refine (mul_le_mul_of_nonneg_left hlog (by positivity)).trans (hu.trans ?_)
    have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact_mod_cast hu'

private theorem small_factors (C : ℕ) : ∃ L : ℕ, 5 ≤ L ∧ ∀ᶠ k : ℕ in atTop,
    C * (Nat.primesLE (4^(k-L))).card * k ≤ 4^k := by
  let L := 8*C+5
  have hl : 8*C ≤ 4^L := (show 8*C ≤ L by omega).trans
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) L))
  obtain ⟨N,hN⟩ := eventually_atTop.mp prime_ceiling
  refine ⟨L,by omega,?_⟩
  filter_upwards [eventually_ge_atTop (N+2*L)] with k hk
  let c := (Nat.primesLE (4^(k-L))).card
  have b : c * (k-L) ≤ 4*4^(k-L) := hN _ (by omega)
  calc
    C * c * k ≤ C * c * (2*(k-L)) := Nat.mul_le_mul_left _ (by omega)
    _ = C * 2 * (c * (k-L)) := by ring
    _ ≤ C * 2 * (4 * 4^(k-L)) := Nat.mul_le_mul_left _ b
    _ = 8 * C * 4^(k-L) := by ring
    _ ≤ 4^L * 4^(k-L) := Nat.mul_le_mul_right _ hl
    _ = 4^k := by rw [← pow_add, Nat.add_sub_of_le (by omega)]

-- Writing v in blocks of D + 1 gives a uniform bound with C = D².
private theorem thin_exp (D v : ℕ) : (v + 1) ^ D ≤ 2 ^ (D * D + v) := by
  have hp (x : ℕ) : x + 1 ≤ 2 ^ x := Nat.lt_pow_self (by decide : 1 < 2)
  have hv : v + 1 ≤ (D + 1) * (v / (D + 1) + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.div_add_mod v (D + 1)
    have := Nat.mod_lt v (show 0 < D + 1 by omega)
    omega
  have he : v / (D + 1) * D ≤ v :=
    (Nat.mul_le_mul_left _ (Nat.le_succ D)).trans (Nat.div_mul_le_self v (D + 1))
  calc
    _ ≤ (2 ^ D * 2 ^ (v / (D + 1))) ^ D :=
      Nat.pow_le_pow_left (hv.trans (Nat.mul_le_mul (hp _) (hp _))) D
    _ = 2 ^ (D * D + v / (D + 1) * D) := by rw [mul_pow, pow_add, pow_mul, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.add_le_add le_rfl he)

private theorem thin_small_exp {k N v : ℕ} (hN : N ≤ 4 ^ k + 1)
    (hv : v ≤ (2 * k + 1) * N) : v + 1 ≤ 2 ^ (4 * k + 4) := by
  have hN' : N + 1 ≤ 2 ^ (2 * k + 2) := by
    rw [pow_add, pow_mul]
    change N + 1 ≤ 4 ^ k * 4
    have : 0 < 4 ^ k := by positivity
    omega
  have hk' : 2 * k + 2 ≤ 2 ^ (2 * k + 2) := (Nat.lt_pow_self (by decide : 1 < 2)).le
  calc
    _ ≤ (2 * k + 2) * (N + 1) := by nlinarith
    _ ≤ 2 ^ (2 * k + 2) * 2 ^ (2 * k + 2) := Nat.mul_le_mul hk' hN'
    _ = _ := by rw [← pow_add, show 2 * k + 2 + (2 * k + 2) = 4 * k + 4 by omega]

-- Each occurrence of a large prime accounts for at least k binary digits of the product.
private theorem thin_large_exp {k N z : ℕ} (hk : 4 ≤ k) (hz : z ≠ 0)
    (hsize : z ≤ 2 ^ ((2 * k + 1) * N)) (L : Finset ℕ) (hL : L ⊆ z.primeFactors)
    (hbig : ∀ q ∈ L, 2 ^ k ≤ q) : (∑ q ∈ L, z.factorization q) ≤ 3 * N := by
  have hb : (2 ^ k) ^ (∑ q ∈ L, z.factorization q) ≤ z := by
    calc
      _ = ∏ q ∈ L, (2 ^ k) ^ z.factorization q := (prod_pow_eq_pow_sum _ _ _).symm
      _ ≤ ∏ q ∈ L, q ^ z.factorization q :=
        prod_le_prod (fun _ _ => Nat.zero_le _) fun q hq => Nat.pow_le_pow_left (hbig q hq) _
      _ ≤ ∏ q ∈ z.primeFactors, q ^ z.factorization q :=
        prod_le_prod_of_subset_of_one_le hL (fun _ _ => Nat.zero_le _) fun _ hq _ =>
          Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hq).pos
      _ = z := (Nat.prod_primeFactors_pow_factorization hz).symm
  rw [← pow_mul] at hb
  apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
  calc
    _ ≤ (2 * k + 1) * N := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hb.trans hsize)
    _ ≤ 3 * k * N := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ac_rfl

private theorem thin_split {k N z : ℕ} (D : ℕ) (hk : 4 ≤ k) (hN : N ≤ 4 ^ k + 1)
    (hz : z ≠ 0) (hsize : z ≤ 2 ^ ((2 * k + 1) * N)) :
    z.divisors.card ^ D ≤ 2 ^ (D * (4 * k + 4) * 2 ^ k + D * D * z.primeFactors.card + 3 * N) := by
  let S := z.primeFactors.filter (· ≤ 2 ^ k)
  let L := z.primeFactors.filter (fun q => ¬q ≤ 2 ^ k)
  have hs : S.card ≤ 2 ^ k := by
    have sub : S ⊆ Icc 1 (2 ^ k) := by
      intro q hq
      obtain ⟨hq', hqk⟩ := mem_filter.mp hq
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hq').pos, hqk⟩
    simpa [Nat.card_Icc] using card_le_card sub
  have hsmall : (∏ q ∈ S, (z.factorization q + 1) ^ D) ≤ 2 ^ (D * (4 * k + 4) * 2 ^ k) := by
    calc
      _ ≤ ∏ _q ∈ S, (2 ^ (4 * k + 4)) ^ D := by
        refine prod_le_prod (fun _ _ => Nat.zero_le _) fun q hq => ?_
        have hq2 := (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).two_le
        exact Nat.pow_le_pow_left (thin_small_exp hN (Nat.factorization_le_of_le_pow
          (hsize.trans (Nat.pow_le_pow_left hq2 _)))) D
      _ = 2 ^ (D * (4 * k + 4) * S.card) := by
        rw [prod_const, Nat.mul_comm D (4 * k + 4), pow_mul, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hs)
  have hL : L ⊆ z.primeFactors := filter_subset _ _
  have he := thin_large_exp hk hz hsize L hL fun _ hq => le_of_not_ge (mem_filter.mp hq).2
  have hlarge : (∏ q ∈ L, (z.factorization q + 1) ^ D) ≤
      2 ^ (D * D * z.primeFactors.card + 3 * N) := by
    calc
      _ ≤ ∏ q ∈ L, 2 ^ (D * D + z.factorization q) :=
        prod_le_prod (fun _ _ => Nat.zero_le _) fun _ _ => thin_exp D _
      _ = 2 ^ (D * D * L.card + ∑ q ∈ L, z.factorization q) := by
        rw [prod_pow_eq_pow_sum, sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_comm L.card]
      _ ≤ _ := Nat.pow_le_pow_right (by decide)
        (Nat.add_le_add (Nat.mul_le_mul_left _ (card_le_card hL)) he)
  rw [Nat.card_divisors hz, ← prod_pow, ← prod_filter_mul_prod_filter_not _ (· ≤ 2 ^ k),
    Nat.add_assoc (D * (4 * k + 4) * 2 ^ k), pow_add]
  exact Nat.mul_le_mul hsmall hlarge

private theorem thin_divisors (D : ℕ) : ∃ C : ℕ, ∀ k : ℕ, 4 ≤ k → ∀ (P : Finset ℕ) (h : ℕ),
    (h = 2 ∨ h = 4) → (∀ p ∈ P, p ≤ 4 ^ k) → let z := ∏ p ∈ P, (p + h)
    z.divisors.card ^ D ≤ 2 ^ (D * (4 * k + 4) * 2 ^ k + C * z.primeFactors.card + 3 * P.card) := by
  refine ⟨D * D, ?_⟩
  intro k hk P h hh hP z
  have hsub : P ⊆ range (4 ^ k + 1) := fun p hp => mem_range.mpr (Nat.lt_succ_of_le (hP p hp))
  have hN : P.card ≤ 4 ^ k + 1 := by simpa using card_le_card hsub
  have hz : 0 < z := prod_pos fun p _ => show 0 < p + h by omega
  refine thin_split D hk hN hz.ne' ?_
  have h4 : 4 ≤ 4 ^ k := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 4) (show 1 ≤ k by omega)
  calc
    z ≤ ∏ _p ∈ P, 2 ^ (2 * k + 1) := by
      refine prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => ?_
      rw [pow_succ, pow_mul]
      change p + h ≤ 4 ^ k * 2
      have := hP p hp
      omega
    _ = _ := by rw [prod_const, pow_mul]

section
open scoped Classical
open Filter HilbertDB.BrunTitchmarsh

-- A finite block of primes past any cutoff can have arbitrarily large reciprocal sum.
private theorem shift_prime_block (L : ℕ) (A : ℝ) :
    ∃ S : Finset ℕ, (∀ l ∈ S, l.Prime ∧ L < l) ∧ A ≤ ∑ l ∈ S, (1 : ℝ) / l := by
  let f := {p : ℕ | p.Prime}.indicator (fun n : ℕ => (1 : ℝ) / n)
  have hf : Tendsto (fun n => ∑ i ∈ range n, f i) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg (f := f)
      (Set.indicator_nonneg fun _ _ => by positivity)).mp not_summable_one_div_on_primes
  obtain ⟨N, hN, hs⟩ := ((eventually_ge_atTop (L + 1)).and
    (hf.eventually_ge_atTop (A + ∑ i ∈ range (L + 1), f i))).exists
  refine ⟨((range N) \ (range (L + 1))).filter Nat.Prime, ?_, ?_⟩
  · intro l hl
    obtain ⟨hm, hp⟩ := mem_filter.mp hl
    have ht := (mem_sdiff.mp hm).2
    exact ⟨hp, Nat.lt_of_not_ge fun hle => ht (mem_range.mpr (Nat.lt_succ_of_le hle))⟩
  · have h : A ≤ ∑ l ∈ range N \ range (L + 1), f l := by
      rw [sum_sdiff_eq_sub (range_mono hN)]
      exact le_sub_iff_add_le.mpr hs
    rw [sum_filter]
    simpa only [f, Set.indicator_apply, Set.mem_ofPred_eq] using h

private theorem shift_totient (S : Finset ℕ) (hs : ∀ l ∈ S, l.Prime) :
    Nat.totient (∏ l ∈ S, l) = ∏ l ∈ S, (l - 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert l S hl ih =>
    have hlp := hs l (mem_insert_self _ _)
    have hs' : ∀ r ∈ S, r.Prime := fun r hr => hs r (mem_insert_of_mem hr)
    have hc : Nat.Coprime l (∏ r ∈ S, r) := Nat.Coprime.prod_right fun r hr =>
      (Nat.coprime_primes hlp (hs' r hr)).mpr (fun e => hl (e ▸ hr))
    rw [prod_insert hl, prod_insert hl, Nat.totient_mul hc, Nat.totient_prime hlp, ih hs']

-- The two prohibited residues are 0 and -h.
private def shift_allowed (h l n : ℕ) : Prop := n % l ≠ 0 ∧ n % l ≠ l - h

private theorem shift_local_count {h l : ℕ} (hpos : 0 < h) (hlt : h < l) :
    ((range l).filter (shift_allowed h l)).card = l - 2 := by
  have he : (range l).filter (shift_allowed h l) = ((range l).erase 0).erase (l - h) := by
    ext n
    simp only [mem_filter, mem_erase, mem_range, shift_allowed]
    by_cases hn : n < l
    · rw [Nat.mod_eq_of_lt hn]
      tauto
    · simp [hn]
  have h0 : 0 ∈ range l := mem_range.mpr (by omega)
  have h1 : l - h ∈ (range l).erase 0 := mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
  rw [he, card_erase_of_mem h1, card_erase_of_mem h0, card_range]
  omega

private theorem shift_density (S : Finset ℕ) (h : ℕ) (hh : h = 2 ∨ h = 4)
    (hs : ∀ l ∈ S, l.Prime ∧ 5 < l) {A : ℝ} (ha : 0 < A) (hsum : A ≤ ∑ l ∈ S, (1 : ℝ) / l) :
    (((range (∏ l ∈ S, l)).filter fun a => ∀ l ∈ S, shift_allowed h l a).card : ℝ) /
      Nat.totient (∏ l ∈ S, l) ≤ 1 / A := by
  have hper : ∀ l n, shift_allowed h l n ↔ shift_allowed h l (n % l) := by
    simp only [shift_allowed, Nat.mod_mod, implies_true]
  have hcop : (S : Set ℕ).Pairwise Nat.Coprime := fun l hl r hr hne =>
    (Nat.coprime_primes (hs l hl).1 (hs r hr).1).mpr hne
  rw [card_filter_range_prod (shift_allowed h) hper S (fun l hl => (hs l hl).1.pos) hcop,
    shift_totient S (fun l hl => (hs l hl).1), Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
  calc
    _ ≤ ∏ l ∈ S, Real.exp (-(1 / (l : ℝ))) := by
      refine prod_le_prod (fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
      intro l hl
      have h5 := (hs l hl).2
      have hr : (5 : ℝ) < l := by exact_mod_cast h5
      rw [shift_local_count (by omega) (by omega), Nat.cast_sub (by omega : 2 ≤ l),
        Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one, Nat.cast_two]
      refine le_trans ?_ (Real.one_sub_le_exp_neg _)
      have hp : 0 < (l : ℝ) - 1 := by linarith
      have hl0 : (0 : ℝ) < l := by linarith
      field_simp
      linarith
    _ = 1 / Real.exp (∑ l ∈ S, (1 : ℝ) / l) := by
      rw [← Real.exp_sum, sum_neg_distrib, Real.exp_neg, one_div]
    _ ≤ _ := one_div_le_one_div_of_le ha
      (by linarith [Real.add_one_le_exp (∑ l ∈ S, (1 : ℝ) / l)])

-- With x ≥ B(Q+h), the large factor q already implies p > Q. If l divides p+h
-- as well, the two distinct prime factors would give l*q > 2*x ≥ p+h.
private theorem shift_residues (S : Finset ℕ) (B h x : ℕ) (hh : h = 2 ∨ h = 4)
    (hs : ∀ l ∈ S, l.Prime ∧ max (2 * B) 5 < l) (hx : h ≤ x)
    (hbig : B * ((∏ l ∈ S, l) + h) ≤ x) {p : ℕ} (hp : p ∈ Nat.primesLE x)
    (hq : ∃ q ∈ (p + h).primeFactors, x < B * q) :
    ∀ l ∈ S, shift_allowed h l (p % (∏ r ∈ S, r)) := by
  let Q := ∏ r ∈ S, r
  have hQ : 0 < Q := prod_pos fun r hr => (hs r hr).1.pos
  obtain ⟨q, hqf, hqx⟩ := hq
  have hQq : Q + h < q := Nat.lt_of_mul_lt_mul_left (hbig.trans_lt hqx)
  have hqp := Nat.le_of_mem_primeFactors hqf
  obtain ⟨hpx, hpprime⟩ := Nat.mem_primesLE.mp hp
  intro l hl
  have hlQ : l ∣ Q := dvd_prod_of_mem (fun r : ℕ => r) hl
  have hle := Nat.le_of_dvd hQ hlQ
  obtain ⟨hlp, hll⟩ := hs l hl
  unfold shift_allowed
  rw [Nat.mod_mod_of_dvd p hlQ]
  constructor
  · intro h0
    rcases hpprime.eq_one_or_self_of_dvd l (Nat.dvd_iff_mod_eq_zero.mpr h0) with e | e <;> omega
  · intro he
    have hdiv : l ∣ p + h := by
      rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod p l h, he,
        Nat.sub_add_cancel (by omega : h ≤ l), Nat.mod_self]
    have hc := (Nat.coprime_primes hlp (Nat.prime_of_mem_primeFactors hqf)).mpr (by omega)
    have hu := Nat.le_of_dvd (by omega : 0 < p + h)
      (hc.mul_dvd_of_dvd_of_dvd hdiv (Nat.dvd_of_mem_primeFactors hqf))
    have hd := Nat.mul_lt_mul_of_pos_right (by omega : 2 * B < l) (Nat.pos_of_mem_primeFactors hqf)
    rw [mul_assoc] at hd
    omega

private theorem shift_AP_bound (x Q : ℕ) (hQ : 0 < Q) (hQx : Q < x) (R T : Finset ℕ)
    (ht : ∀ p ∈ T, p ∈ Nat.primesLE x ∧ p % Q ∈ R) :
    (T.card : ℝ) ≤ R.card * (170 * (x : ℝ) / (Nat.totient Q * Real.log ((x : ℝ) / Q))) := by
  let P := fun a : ℕ => (range (x + 1)).filter (fun p => p.Prime ∧ p % Q = a % Q)
  have hsub : T ⊆ R.biUnion P := by
    intro p hp
    obtain ⟨hpx, hr⟩ := ht p hp
    obtain ⟨hple, hpp⟩ := Nat.mem_primesLE.mp hpx
    exact mem_biUnion.mpr ⟨p % Q, hr, mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hple), hpp, (Nat.mod_mod p Q).symm⟩⟩
  calc
    _ ≤ ∑ a ∈ R, ((P a).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _a ∈ R, 170 * (x : ℝ) / (Nat.totient Q * Real.log ((x : ℝ) / Q)) :=
      sum_le_sum fun a _ => brun_titchmarsh_AP x Q a hQ hQx
    _ = _ := by rw [sum_const, nsmul_eq_mul]

private theorem shift_AP_scale {C P X L K : ℝ} (hp : 0 < P) (hx : 0 ≤ X) (hl : 0 < L)
    (hk : 0 ≤ K) (hlog : K ≤ 2 * L) {J : ℝ} (hj : 0 < J) (hd : C / P ≤ 1 / (340 * J)) :
    C * (170 * X / (P * L)) * K ≤ X / J := by
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < P * L)]
  calc
    _ ≤ (1 / (340 * J) * P) * (170 * X) * (2 * L) :=
      mul_le_mul (mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp hd) (by positivity))
        hlog hk (by positivity)
    _ = _ := by field_simp; ring

private theorem rare_shifts (B h J : ℕ) (hh : h = 2 ∨ h = 4) (hj : 0 < J) :
    ∀ᶠ k : ℕ in Filter.atTop, J * ((Nat.primesLE (4^k)).filter fun p =>
      ∃ q ∈ (p+h).primeFactors, 4^k < B*q).card * k ≤ 4^k := by
  have hj' : (0:ℝ) < J := by exact_mod_cast hj
  obtain ⟨S, hs, hsum⟩ := shift_prime_block (max (2 * B) 5) (340 * J)
  let Q := ∏ l ∈ S, l
  let R := (range Q).filter fun a => ∀ l ∈ S, shift_allowed h l a
  have hQ : 0 < Q := prod_pos fun l hl => (hs l hl).1.pos
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hd : (R.card : ℝ) / Nat.totient Q ≤ 1 / (340 * J) :=
    shift_density S h hh (fun l hl => ⟨(hs l hl).1, (le_max_right _ _).trans_lt (hs l hl).2⟩)
      (by positivity) hsum
  filter_upwards [eventually_ge_atTop (B * (Q + h) + Q + h)] with k hk
  have hk2 : k < 2 ^ k := Nat.lt_two_pow_self
  have hk4 : k < 4 ^ k := hk2.trans_le (Nat.pow_le_pow_left (by decide) k)
  let x : ℕ := 4 ^ k
  have hQx : Q < x := by unfold x; omega
  have hlog : (k : ℝ) ≤ 2 * Real.log ((x : ℝ) / Q) := by
    have hQ2 : (Q : ℝ) ≤ 2 ^ k := by exact_mod_cast (show Q ≤ 2 ^ k by omega)
    have hdiv : (2 : ℝ) ^ k ≤ (x : ℝ) / Q := by
      rw [le_div_iff₀ hQr]
      calc
        _ ≤ (2 : ℝ)^k * 2^k := mul_le_mul_of_nonneg_left hQ2 (by positivity)
        _ = _ := by rw [← mul_pow]; norm_num [x]
    have hle := Real.log_le_log (by positivity) hdiv
    rw [Real.log_pow] at hle
    have hc : 1 ≤ 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith only [hle, mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) k)]
  have hL : 0 < Real.log ((x : ℝ) / Q) :=
    Real.log_pos ((one_lt_div hQr).mpr (by exact_mod_cast hQx))
  have hP : (0 : ℝ) < Nat.totient Q := by exact_mod_cast Nat.totient_pos.mpr hQ
  let T := (Nat.primesLE x).filter fun p => ∃ q ∈ (p+h).primeFactors, x < B*q
  have hc := shift_AP_bound x Q hQ hQx R T (by
    intro p hp
    obtain ⟨hp', hq⟩ := mem_filter.mp hp
    exact ⟨hp', mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt p hQ),
      shift_residues S B h x hh hs (by unfold x; omega)
        (by change B * (Q + h) ≤ 4 ^ k; omega) hp' hq⟩⟩)
  have hb := (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) k)).trans
    (shift_AP_scale hP (Nat.cast_nonneg x) hL (Nat.cast_nonneg k) hlog hj' hd)
  rw [le_div_iff₀ hj',mul_comm _ (J:ℝ), ← mul_assoc] at hb
  change J * T.card * k ≤ x
  exact_mod_cast hb

end

private lemma one_giant {p h B X : ℕ} (hp : p ≤ X) (hh : 0 < h) (hX : h ≤ X)
    (hb : 2 * B^2 ≤ X) :
    (((p+h).primeFactors.filter (fun q => X < B*q)).card ≤ 1) := by
  apply card_le_one.mpr
  intro q hq r hr
  obtain ⟨hq,dq⟩ := mem_filter.mp hq
  obtain ⟨hr,dr⟩ := mem_filter.mp hr
  by_contra neq
  have cop := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq)
    (Nat.prime_of_mem_primeFactors hr)).mpr neq
  have small := Nat.le_of_dvd (by omega : 0 < p+h) (cop.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hr))
  have sm : q*r ≤ 2*X := by omega
  have lt := Nat.mul_lt_mul_of_pos_right dq (by omega : 0 < X)
  apply lt.not_ge
  calc
    B*q*X ≤ B*q*(B*r) := Nat.mul_le_mul_left _ dr.le
    _ = B^2*(q*r) := by ring
    _ ≤ B^2*(2*X) := Nat.mul_le_mul_left _ sm
    _ = 2*B^2*X := by ring
    _ ≤ X*X := Nat.mul_le_mul_right _ hb

private lemma shifted_support (h J : ℕ) (hh : h = 2 ∨ h = 4) : ∀ᶠ k : ℕ in atTop,
    J * (shifted (Nat.primesLE (4^k)) h).primeFactors.card * k ≤ 4^k := by
  classical
  obtain ⟨L,hl,small⟩ := small_factors (2*J)
  let B := 4^L
  filter_upwards [small, rare_shifts B h (2*J+1) hh (by omega),
    eventually_ge_atTop (L + 2*B^2 + h)] with k sm rare hk
  let X := 4^k
  let P := Nat.primesLE X
  let E := P.filter fun p => ∃ q ∈ (p+h).primeFactors, X < B*q
  let Q := Nat.primesLE (4^(k-L))
  let F := fun p : ℕ => (p+h).primeFactors.filter fun q => X < B*q
  have xl : k ≤ X := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) k)
  have sub : (shifted P h).primeFactors ⊆ Q ∪ E.biUnion F := by
    intro q hq
    obtain ⟨qp,dq,_⟩ := Nat.mem_primeFactors.mp hq
    by_cases large : X < B*q
    · obtain ⟨p,hp,div⟩ := (qp.prime.dvd_finsetProd_iff (fun p => p+h)).mp dq
      have hin := Nat.mem_primeFactors.mpr ⟨qp,div,by omega⟩
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨p,mem_filter.mpr ⟨hp,q,hin,large⟩,mem_filter.mpr ⟨hin,large⟩⟩)
    · refine mem_union_left _ (Nat.mem_primesLE.mpr ⟨?_,qp⟩)
      apply Nat.le_of_mul_le_mul_left _ (show 0 < B by unfold B; positivity)
      rwa [show B * 4^(k-L) = X by unfold B X; rw [← pow_add,Nat.add_sub_of_le (by omega)],
        ← not_lt]
  have lim : (E.biUnion F).card ≤ E.card := by
    apply card_biUnion_le.trans
    simpa only [sum_const,smul_eq_mul,mul_one] using
      (sum_le_sum (s:=E) (f:=fun p => (F p).card) (g:=fun _ => 1) fun p he =>
        one_giant (B:=B) (h:=h) (X:=X) (Nat.mem_primesLE.mp (mem_filter.mp he).1).1
          (by omega) (by omega) (by omega))
  have upper := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left lim _))
  change 2*J * Q.card * k ≤ X at sm
  change (2*J+1) * E.card * k ≤ X at rare
  change J * (shifted P h).primeFactors.card * k ≤ X
  have bound := Nat.mul_le_mul_right k (Nat.mul_le_mul_left J upper)
  linarith only [sm,rare,bound, Nat.zero_le (E.card * k)]

private lemma divisor_bound (h D : ℕ) (hh : h = 2 ∨ h = 4) : ∀ᶠ k : ℕ in atTop,
    let P := Nat.primesLE (4^k)
    (shifted P h).divisors.card ^ D ≤ 2^(5*P.card) := by
  obtain ⟨C,hC⟩ := thin_divisors D
  filter_upwards [shifted_support h (8*C) hh, poly_gap (64*D), prime_floor,
    eventually_ge_atTop 4] with k supp pol floor hk
  let P := Nat.primesLE (4^k)
  let z := shifted P h
  change 8*C*z.primeFactors.card*k ≤ 4^k at supp
  change 4^k ≤ 8*P.card*k at floor
  have small : C*z.primeFactors.card ≤ P.card := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 8*k)
    linarith only [supp, floor]
  have sub : D*(4*k+4)*2^k ≤ P.card := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 8*k)
    refine le_trans ?_ (show P.card * (8*k) ≥ 4^k by linarith only [floor])
    calc
      _ ≤ D*(8*k)*2^k*(8*k) := by gcongr; omega
      _ = (64*D*k^2)*2^k := by ring
      _ ≤ 2^k * 2^k := Nat.mul_le_mul_right _ pol
      _ = 4^k := by rw [← mul_pow]; norm_num
  exact (hC k hk P h hh (fun _ hp => (Nat.mem_primesLE.mp hp).1)).trans
    (Nat.pow_le_pow_right (by decide) (show D*(4*k+4)*2^k + C*z.primeFactors.card +
      3*P.card ≤ 5*P.card by omega))

private lemma rat_plenty (n D : ℕ) (hd : 0 < D) :
    ∀ᶠ k : ℕ in atTop, let N := (Nat.primesLE (4^k)).card
                       let Q := (Nat.primesLE (4^(N/D))) \ (Nat.primesLE (4^k + 2*n + 5))
                       2^(N/D) * ((2*k+2)*N + 2*n + 3) * 4 < Q.card := by
  have count (x : ℕ) : (Nat.primesLE x).card ≤ x := by
    have h : Nat.primesLE x ⊆ Ioc 0 x := fun p hp =>
      mem_Ioc.mpr ⟨(Nat.mem_primesLE.mp hp).2.pos, (Nat.mem_primesLE.mp hp).1⟩
    simpa using card_le_card h
  obtain ⟨L,hL⟩ := eventually_atTop.mp prime_floor
  filter_upwards [prime_floor, poly_gap (64*D), eventually_ge_atTop (L + 2*n + 200)]
      with k hk hgap hlarge
  let B := 4^k
  let N := (Nat.primesLE B).card
  let M := N/D
  let S := Nat.primesLE (4^M)
  let T := Nat.primesLE (B + 2*n + 5)
  let A := (2*k+2)*N + 2*n + 3
  change 2^M * A * 4 < (S \ T).card
  have hM : 8*k ≤ M := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 8*k by omega)
    calc
      8*k*D*(8*k) = 64*D*k^2 := by ring
      _ ≤ 2^k := hgap
      _ ≤ 4^k := Nat.pow_le_pow_left (by decide) k
      _ ≤ 8*N*k := hk
      _ = N*(8*k) := by ring
  have hB : k ≤ B := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) k)
  have hN : N ≤ B := count B
  have hT : T.card ≤ 2*B := (count _).trans (by omega)
  have hsq : B ≤ B^2 := by nlinarith
  have hA : A*4 + T.card ≤ 22*B^2 := by
    have h := Nat.mul_le_mul (show 2*k+2 ≤ 4*B by omega) hN
    unfold A
    nlinarith only [h, hsq, hT, show 2*n+3 ≤ B by omega]
  have hpow : B^4 ≤ 2^M := by
    calc
      B^4 = 2^(8*k) := by
        unfold B
        rw [show (4:ℕ) = 2^2 by decide, ← pow_mul, ← pow_mul]
        ring
      _ ≤ 2^M := Nat.pow_le_pow_right (by decide) hM
  have hsmall : (A*4 + T.card) * (8*M) < 2^M := by
    calc
      _ ≤ 22*B^2 * (8*B) := Nat.mul_le_mul hA
        (Nat.mul_le_mul_left _ ((Nat.div_le_self N D).trans hN))
      _ = 176 * B^3 := by ring
      _ < B * B^3 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = B^4 := by ring
      _ ≤ 2^M := hpow
  have htotal : 2^M * (A*4 + T.card) < S.card := by
    apply Nat.lt_of_mul_lt_mul_right (a := 8*M)
    calc
      _ = 2^M * ((A*4 + T.card) * (8*M)) := by rw [mul_assoc]
      _ < 2^M * 2^M := Nat.mul_lt_mul_of_pos_left hsmall (by positivity)
      _ = 4^M := by rw [← mul_pow]; rfl
      _ ≤ 8*S.card*M := hL M (by omega)
      _ = S.card*(8*M) := by ring
  have hcut : T.card ≤ 2^M*T.card := Nat.le_mul_of_pos_left _ (by positivity)
  have hunion : S.card ≤ (S \ T).card + T.card := card_le_card_sdiff_add_card
  rw [mul_add, ← mul_assoc] at htotal
  omega
private lemma rat_shell_size (D : ℕ) : ∀ᶠ k : ℕ in atTop,
    let R := Nat.primesLE (4^k)
    let P := R \ Nat.primesLE (4^(k-5))
    R.card ≤ 2*P.card ∧ D ≤ P.card := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp prime_ceiling
  filter_upwards [prime_floor, poly_gap (16*D), eventually_ge_atTop (L+10)] with k hk hg hl
  let R := Nat.primesLE (4^k)
  let T := Nat.primesLE (4^(k-5))
  change 4^k ≤ 8*R.card*k at hk
  have ht : T.card * (k-5) ≤ 4 * 4^(k-5) := hL _ (by omega)
  have half : 2*T.card ≤ R.card := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 8*k)
    calc
      _ ≤ 2*T.card * (8*(2*(k-5))) := by gcongr; omega
      _ = 32 * (T.card * (k-5)) := by ring
      _ ≤ 32 * (4 * 4^(k-5)) := Nat.mul_le_mul_left _ ht
      _ ≤ 4^5 * 4^(k-5) := by rw [← mul_assoc]; gcongr; norm_num
      _ = 4^k := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      _ ≤ R.card * (8*k) := by linarith only [hk]
  have big : 2*D ≤ R.card := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 8*k)
    calc
      _ = 16*D*k := by ring
      _ ≤ 16*D*k^2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ 2^k := hg
      _ ≤ 4^k := Nat.pow_le_pow_left (by decide) _
      _ ≤ R.card * (8*k) := by linarith only [hk]
  have hunion : R.card ≤ (R \ T).card + T.card := card_le_card_sdiff_add_card
  change R.card ≤ 2*(R \ T).card ∧ D ≤ (R \ T).card
  omega

theorem rat_crowd (D : ℕ) (hd : 0 < D) : ∀ᶠ k : ℕ in atTop,
    let P := (Nat.primesLE (4^k)) \ (Nat.primesLE (4^(k-5)))
    ∃ w : ℚ, 2^(P.card - P.card/D) ≤ (P.powerset.filter fun s => weight s = w).card := by
  filter_upwards [rat_shell_size D, divisor_bound 4 (40*D) (Or.inr rfl),
    divisor_bound 2 (40*D) (Or.inl rfl)] with k hs h4 h2
  let R := Nat.primesLE (4^k)
  let P := R \ Nat.primesLE (4^(k-5))
  let U := (shifted R 4).divisors ×ˢ (shifted R 2).divisors
  let W := U.image fun z => (z.1 : ℚ) / z.2
  obtain ⟨half,big⟩ : R.card ≤ 2*P.card ∧ D ≤ P.card := hs
  have hq : 1 ≤ P.card/D := (Nat.le_div_iff_mul_le hd).mpr (by simpa using big)
  have hround : P.card ≤ 2*(P.card/D)*D := by
    have hm := Nat.mod_add_div P.card D
    have hr := Nat.mod_lt P.card hd
    have h := Nat.mul_le_mul_left D hq
    linarith only [hm,hr,h]
  have hw : W.card ≤ 2^(P.card/D) := by
    refine card_image_le.trans ?_
    apply (Nat.pow_le_pow_iff_left (by positivity : 40*D ≠ 0)).mp
    calc
      U.card^(40*D) = (shifted R 4).divisors.card^(40*D) *
          (shifted R 2).divisors.card^(40*D) := by rw [card_product, mul_pow]
      _ ≤ 2^(5*R.card) * 2^(5*R.card) := Nat.mul_le_mul h4 h2
      _ ≤ (2^(P.card/D))^(40*D) := by
        rw [← pow_add, ← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by linarith only [half,hround])
  have maps : ∀ s ∈ P.powerset, weight s ∈ W := by
    intro s hs
    have sub : s ⊆ R := (mem_powerset.mp hs).trans sdiff_subset
    have div (h : ℕ) (hh : 0 < h) : shifted s h ∈ (shifted R h).divisors := by
      apply Nat.mem_divisors.mpr
      exact ⟨prod_dvd_prod_of_subset s R (fun p => p+h) sub,
        (prod_pos (s := R) (f := fun p => p+h) fun _ _ => by omega).ne'⟩
    exact mem_image.mpr ⟨(shifted s 4, shifted s 2),
      mem_product.mpr ⟨div 4 (by decide), div 2 (by decide)⟩, (weight_eq s).symm⟩
  have nonempty : W.Nonempty := ⟨weight ∅, maps ∅ (by simp)⟩
  have room : W.card • (2^(P.card - P.card/D) : ℕ) ≤ (P.powerset.card : ℕ) := by
    rw [smul_eq_mul, card_powerset]
    refine (Nat.mul_le_mul_right _ hw).trans ?_
    rw [← pow_add, Nat.add_sub_of_le (Nat.div_le_self _ _)]
  obtain ⟨w,_,hw⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to maps nonempty
    (M := ℕ) (by simpa using room : W.card • (2^(P.card - P.card/D) : ℕ) ≤ ↑P.powerset.card)
  exact ⟨w,by simpa using hw⟩

private def ratPool (n k : ℕ) :=
  Nat.primesLE (4^((Nat.primesLE (4^k)).card / 64)) \ Nat.primesLE (4^k + 2*n + 5)

private def ratPairs (P : Finset ℕ) :=
  (shifted P 4).divisors ×ˢ (shifted P 2).divisors

private def ratBad (n : ℕ) (P : Finset ℕ) :=
  (ratPairs P).biUnion fun z => (Nat.dist ((2*n-1)*z.1) ((2*n+1)*z.2)).primeFactors

private lemma rat_grow : ∀ᶠ k : ℕ in atTop, 128 ≤ (Nat.primesLE (4^k)).card := by
  filter_upwards [prime_floor,poly_gap 1024,eventually_ge_atTop 1] with k h b hk
  have h1 := b.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 4) k)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 8*k by omega)
  nlinarith only [h1,h,show k ≤ k^2 by nlinarith]

private lemma rat_pair_count : ∀ᶠ k : ℕ in atTop,
    let P := Nat.primesLE (4^k)
    (ratPairs P).card ≤ 2^(P.card/64) := by
  filter_upwards [rat_grow, divisor_bound 4 1280 (Or.inr rfl),
    divisor_bound 2 1280 (Or.inl rfl)] with k large top bot
  let P := Nat.primesLE (4^k)
  generalize hD : 1280 = D at top bot
  apply (Nat.pow_le_pow_iff_left (show D ≠ 0 by omega)).mp
  rw [ratPairs, card_product, mul_pow]
  refine (Nat.mul_le_mul top bot).trans ?_
  rw [← pow_add, ← pow_mul, ← hD]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private lemma rat_bits (a b L : ℕ) (h : a ≤ 2^L) (g : b ≤ 2^L) :
    (Nat.dist a b).primeFactors.card ≤ L := by
  by_cases eq : a = b
  · simp [Nat.dist_eq_zero eq]
  have hp : 0 < Nat.dist a b ∧ Nat.dist a b ≤ 2^L := by
    rcases le_total a b with r|r
    · rw [Nat.dist_eq_sub_of_le r]; omega
    · rw [Nat.dist_eq_sub_of_le_right r]; omega
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [← prod_const]
  exact (prod_le_prod (fun _ _ => Nat.zero_le _) fun _ hq =>
    (Nat.prime_of_mem_primeFactors hq).two_le).trans
    ((Nat.le_of_dvd hp.1 (Nat.prod_primeFactors_dvd _)).trans hp.2)

private lemma rat_height (n k h a d : ℕ) (ha : a ≤ 2*n+1) (hh : h ≤ 4)
    (hd : d ∈ (shifted (Nat.primesLE (4^k)) h).divisors) :
    a*d ≤ 2^((2*k+2)*(Nat.primesLE (4^k)).card + 2*n+3) := by
  let P := Nat.primesLE (4^k)
  have hs : d ≤ (2^(2*k+2))^P.card := by
    refine (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
      (Nat.mem_divisors.mp hd).1).trans ?_
    rw [← prod_const]
    refine prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => ?_
    have le := (Nat.mem_primesLE.mp hp).1
    rw [pow_add,pow_mul]
    change p+h ≤ 4^k*4
    have hp' := (Nat.mem_primesLE.mp hp).2.two_le
    omega
  have lt : a ≤ 2^(2*n+3) := (show a ≤ 2*n+3 by omega).trans Nat.lt_two_pow_self.le
  rw [mul_comm a,add_assoc,pow_add,pow_mul]
  exact Nat.mul_le_mul hs lt

/-- A short prime modulus can test all subset products at once. The exceptional
set is controlled by the number of pairs of divisors, not the number of subsets. -/
theorem rat_separation (n : ℕ) : ∀ᶠ k : ℕ in atTop,
    4 * (ratBad n (Nat.primesLE (4^k))).card < (ratPool n k).card := by
  filter_upwards [rat_pair_count,rat_plenty n 64 (by decide)] with k h many
  let P := Nat.primesLE (4^k)
  let L := (2*k+2)*P.card + 2*n+3
  rw [mul_comm]
  refine lt_of_le_of_lt (Nat.mul_le_mul_right 4 ?_) many
  refine le_trans (card_biUnion_le_card_mul _ _ L ?_) (Nat.mul_le_mul_right L h)
  intro z hz
  obtain ⟨u,v⟩ := mem_product.mp hz
  exact rat_bits _ _ L (rat_height n k 4 _ _ (by omega) le_rfl u)
    (rat_height n k 2 _ _ le_rfl (by decide) v)

private lemma rat_lift {P s : Finset ℕ} {q n : ℕ} (qp : q.Prime) (out : q ∉ ratBad n P)
    (hs : s ⊆ P) (hn : 0 < n)
    (h : (2*n-1)*shifted s 4 ≡ (2*n+1)*shifted s 2 [MOD q]) :
    weight s = (2*(n:ℚ)+1)/(2*n-1) := by
  have pos (t : Finset ℕ) (a : ℕ) (ha : 0 < a) : 0 < shifted t a :=
    prod_pos fun _ _ => by omega
  have hv (a : ℕ) (ha : 0 < a) : shifted s a ∈ (shifted P a).divisors :=
    Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_subset s P (fun i => i+a) hs,(pos P a ha).ne'⟩
  have eq : (2*n-1)*shifted s 4 = (2*n+1)*shifted s 2 := by
    by_contra ne
    apply out
    refine mem_biUnion.mpr ⟨(shifted s 4, shifted s 2),
      mem_product.mpr ⟨hv 4 (by decide),hv 2 (by decide)⟩, Nat.mem_primeFactors.mpr ⟨qp,?_⟩⟩
    change q ∣ Nat.dist ((2*n-1)*shifted s 4) ((2*n+1)*shifted s 2) ∧ _
    rcases le_total ((2*n-1)*shifted s 4) ((2*n+1)*shifted s 2) with r|r
    · rw [Nat.dist_eq_sub_of_le r]; exact ⟨(Nat.modEq_iff_dvd' r).mp h,by omega⟩
    · rw [Nat.dist_eq_sub_of_le_right r]; exact ⟨(Nat.modEq_iff_dvd' r).mp h.symm,by omega⟩
  have hn' : (1:ℚ) ≤ n := by exact_mod_cast hn
  rw [weight_eq, div_eq_div_iff (by exact_mod_cast (pos s 2 (by decide)).ne') (by linarith),mul_comm]
  have he := congrArg (fun x : ℕ => (x:ℚ)) eq
  push_cast [Nat.cast_sub (show 1 ≤ 2*n by omega)] at he
  exact he

private noncomputable def ratWave {q : ℕ} [NeZero q] (n : ℕ) (P : Finset ℕ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  χ ((↑(2*n-1 : ℕ) : ZMod q) * (↑(2*n+1 : ℕ) : ZMod q)⁻¹) *
    ∏ p ∈ P, (1 + χ ((↑(p+4 : ℕ) : ZMod q) * (↑(p+2 : ℕ) : ZMod q)⁻¹))

private lemma rat_cast_ne {a q : ℕ} (ha : 0 < a) (hq : a < q) : (a : ZMod q) ≠ 0 :=
  mt (ZMod.natCast_eq_zero_iff a q).mp (Nat.not_dvd_of_pos_of_lt ha hq)

private lemma rat_dc (n q : ℕ) [Fact q.Prime] (P : Finset ℕ) (hn : 0 < n)
    (hq : 2*n+1 < q) (lt : ∀ p ∈ P, p+4 < q) :
    ratWave n P (1 : DirichletCharacter ℂ q) = 2^P.card := by
  have dc (a b : ℕ) (ha : 0 < a) (haq : a < q) (hb : 0 < b) (hbq : b < q) :
      (1 : DirichletCharacter ℂ q) ((a : ZMod q) * (b : ZMod q)⁻¹) = 1 :=
    MulChar.one_apply (isUnit_iff_ne_zero.mpr
      (mul_ne_zero (rat_cast_ne ha haq) (inv_ne_zero (rat_cast_ne hb hbq))))
  rw [ratWave, dc _ _ (by omega) (by omega) (by omega) hq, one_mul, ← prod_const]
  refine prod_congr rfl fun p hp => ?_
  have hpq := lt p hp
  rw [dc _ _ (by omega) hpq (by omega) (by omega), one_add_one_eq_two]

private lemma rat_zero_spectrum (n q : ℕ) [Fact q.Prime] (P : Finset ℕ) (hn : 0 < n)
    (hq : 2*n+1 < q) (lt : ∀ p ∈ P, p+4 < q)
    (bad : ∀ s ∈ P.powerset, ¬ (2*n-1)*shifted s 4 ≡ (2*n+1)*shifted s 2 [MOD q]) :
    (∑ χ : DirichletCharacter ℂ q, ratWave n P χ) = 0 := by
  simp only [ratWave, prod_one_add, mul_sum, ← map_prod, ← map_mul]
  rw [sum_comm]
  refine sum_eq_zero fun s hs => DirichletCharacter.sum_characters_eq_zero ℂ ?_
  have hden : (↑(2*n+1 : ℕ) : ZMod q) * (∏ p ∈ s, (↑(p+2 : ℕ) : ZMod q)) ≠ 0 := by
    refine mul_ne_zero (rat_cast_ne (by omega) hq) (prod_ne_zero_iff.mpr fun p hp => ?_)
    have hpq := lt p (mem_powerset.mp hs hp)
    exact rat_cast_ne (by omega) (by omega)
  simp only [← div_eq_mul_inv, prod_div_distrib, div_mul_div_comm, Ne, div_eq_one_iff_eq hden]
  have h := bad s hs
  rw [← ZMod.natCast_eq_natCast_iff] at h
  simpa only [shifted, Nat.cast_mul, Nat.cast_prod] using h

private noncomputable def ratSum {q : ℕ} [NeZero q] (P : Finset ℕ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ p ∈ P, χ ((↑(p+4 : ℕ) : ZMod q) * (↑(p+2 : ℕ) : ZMod q)⁻¹)

private noncomputable def ratAligned (P : Finset ℕ) (q : ℕ) [NeZero q] :
    Finset (DirichletCharacter ℂ q) := by
  classical
  exact (univ.erase 1).filter fun χ => (P.card : ℝ) ≤ 2 * (ratSum P χ).re

private lemma rat_second_moment (P : Finset ℕ) (q : ℕ) [Fact q.Prime] (hq : 2 < q)
    (lt : ∀ p ∈ P, p+4 < q) :
    (∑ χ : DirichletCharacter ℂ q, Complex.normSq (ratSum P χ)) =
      (P.card : ℝ) * q.totient := by
  let r (p : ℕ) := (↑(p+4 : ℕ) : ZMod q) * (↑(p+2 : ℕ) : ZMod q)⁻¹
  have den (p : ℕ) (hp : p ∈ P) : (↑(p+2 : ℕ) : ZMod q) ≠ 0 := by
    have := lt p hp
    exact rat_cast_ne (by omega) (by omega)
  have diag (a : ℕ) (ha : a ∈ P) (b : ℕ) (hb : b ∈ P) :
      r a * (r b)⁻¹ = 1 ↔ a = b := by
    have hna := lt a ha
    have hnb := lt b hb
    have hr : r b ≠ 0 := mul_ne_zero (rat_cast_ne (by omega) hnb) (inv_ne_zero (den b hb))
    rw [mul_inv_eq_one₀ hr]
    refine ⟨fun e => ?_, congrArg r⟩
    simp only [r, ← div_eq_mul_inv, div_eq_div_iff (den a ha) (den b hb)] at e
    have hab : (a : ZMod q) = b := by
      apply mul_left_cancel₀ (rat_cast_ne (by decide) hq)
      push_cast at e ⊢
      linear_combination -e
    simpa only [ZMod.val_natCast_of_lt (show a < q by omega),
      ZMod.val_natCast_of_lt (show b < q by omega)] using congrArg ZMod.val hab
  have conj (χ : DirichletCharacter ℂ q) (x : ZMod q) :
      starRingEnd ℂ (χ x) = χ x⁻¹ := by
    rw [← Complex.star_def, ← MulChar.star_apply, MulChar.star_eq_inv, MulChar.inv_apply,
      Ring.inverse_eq_inv]
  change (∑ χ : DirichletCharacter ℂ q, Complex.normSq (∑ p ∈ P, χ (r p))) = _
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, ← Complex.mul_conj, map_sum, sum_mul_sum, conj, ← map_mul,
    Complex.ofReal_mul, Complex.ofReal_natCast]
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  simp only [DirichletCharacter.sum_characters_eq]
  rw [sum_eq_single_of_mem a ha]
  · rw [if_pos ((diag a ha a ha).mpr rfl)]
  · intro b hb hba
    exact if_neg (mt (diag a ha b hb).mp (Ne.symm hba))

theorem rat_aligned_bound (P : Finset ℕ) (q : ℕ) [Fact q.Prime] (hq : 2 < q)
    (lt : ∀ p ∈ P, p+4 < q) : P.card * (ratAligned P q).card ≤ 4 * q := by
  classical
  by_cases hP : P.card = 0
  · simp [hP]
  have hpos : 0 < (P.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hP
  suffices (P.card : ℝ) * (ratAligned P q).card ≤ 4 * (q : ℝ) by exact_mod_cast this
  apply (mul_le_mul_iff_left₀ hpos).mp
  calc
    _ = ∑ _χ ∈ ratAligned P q, (P.card : ℝ)^2 := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ χ ∈ ratAligned P q, 4 * Complex.normSq (ratSum P χ) := by
      refine sum_le_sum fun χ hχ => ?_
      have h := (mem_filter.mp (show χ ∈ ratAligned P q from hχ)).2
      have hs := pow_le_pow_left₀ hpos.le h 2
      rw [Complex.normSq_apply]
      nlinarith [sq_nonneg (ratSum P χ).im]
    _ ≤ ∑ χ : DirichletCharacter ℂ q, 4 * Complex.normSq (ratSum P χ) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
        mul_nonneg (by norm_num) (Complex.normSq_nonneg _)
    _ = 4 * ((P.card : ℝ) * q.totient) := by
      rw [← mul_sum, rat_second_moment P q hq lt]
    _ ≤ 4 * ((P.card : ℝ) * q) := by gcongr; exact Nat.totient_le q
    _ = _ := by ring

private lemma rat_unit_norm {q : ℕ} [Fact q.Prime] (χ : DirichletCharacter ℂ q)
    {x : ZMod q} (hx : x ≠ 0) : ‖χ x‖ = 1 := by
  have conj : starRingEnd ℂ (χ x) = χ x⁻¹ := by
    rw [← Complex.star_def, ← MulChar.star_apply, MulChar.star_eq_inv, MulChar.inv_apply,
      Ring.inverse_eq_inv]
  have e : ‖χ x‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.sq_norm, ← Complex.mul_conj, conj, ← map_mul, mul_inv_cancel₀ hx,
      map_one, Complex.ofReal_one]
  nlinarith [norm_nonneg (χ x)]

private lemma rat_envelope {z : ℂ} (hz : ‖z‖ = 1) :
    ‖1 + z‖ ≤ 2 * Real.exp ((z.re - 1)/4) := by
  have a : ‖1+z‖^2 = 2 + 2*z.re := by
    rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_eq_norm_sq z, hz,
      one_mul, Complex.conj_re, Complex.normSq_one]
    ring
  have b : ‖1+z‖ ≤ 2 * ((z.re-1)/4 + 1) := by
    nlinarith only [a,sq_nonneg (‖1+z‖-2)]
  exact b.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by norm_num))

private lemma rat_decay {N q : ℕ} (hN : 128 ≤ N) (hq : q ≤ 4^(N/64)) :
    4 * (q : ℝ) * Real.exp (-(N:ℝ)/8) ≤ 1 := by
  have a : (q:ℝ) ≤ 4^(N/64) := by exact_mod_cast hq
  have b : (4:ℝ)^(N/64+1) ≤ Real.exp ((N:ℝ)/8) := by
    conv_lhs => rw [← Real.exp_log (by norm_num : (0:ℝ) < 4), ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have aux : 24 * (((N/64 : ℕ):ℝ) + 1) ≤ (N:ℝ) := by exact_mod_cast (show 24*(N/64+1) ≤ N by omega)
    push_cast
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  rw [neg_div,Real.exp_neg,← div_eq_mul_inv,div_le_one (by positivity)]
  rw [pow_succ, mul_comm] at b
  exact (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 4)).trans b

private lemma rat_minor_bound (n q : ℕ) [Fact q.Prime] (P : Finset ℕ) (hn : 0 < n)
    (hq : 2*n+1 < q) (lt : ∀ p ∈ P, p+4 < q) (big : 128 ≤ P.card)
    (top : q ≤ 4^(P.card/64)) (χ : DirichletCharacter ℂ q)
    (low : 2*(ratSum P χ).re < (P.card:ℝ)) :
    4 * (q:ℝ) * ‖ratWave n P χ‖ ≤ 2^P.card := by
  let z (p : ℕ) := χ ((↑(p+4 : ℕ) : ZMod q) * (↑(p+2 : ℕ) : ZMod q)⁻¹)
  have norm (p : ℕ) (hp : p ∈ P) : ‖z p‖ = 1 := by
    have e := lt p hp
    exact rat_unit_norm χ (mul_ne_zero (rat_cast_ne (by omega) e)
      (inv_ne_zero (rat_cast_ne (by omega) (by omega))))
  have ct : (↑(2*n-1 : ℕ) : ZMod q) * (↑(2*n+1 : ℕ) : ZMod q)⁻¹ ≠ 0 :=
    mul_ne_zero (rat_cast_ne (by omega) (by omega)) (inv_ne_zero (rat_cast_ne (by omega) hq))
  have bound : ‖ratWave n P χ‖ ≤ 2^P.card * Real.exp (-(P.card:ℝ)/8) := by
    rw [ratWave,norm_mul,rat_unit_norm χ ct,one_mul,norm_prod]
    calc
      _ ≤ ∏ p ∈ P, (2 * Real.exp (((z p).re-1)/4)) :=
        prod_le_prod (fun _ _ => norm_nonneg _) fun p hp => rat_envelope (norm p hp)
      _ ≤ _ := by
        rw [prod_mul_distrib,prod_const,← Real.exp_sum,← sum_div,sum_sub_distrib,
          sum_const,nsmul_eq_mul,mul_one]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        change 2*(∑ p ∈ P, z p).re < (P.card:ℝ) at low
        rw [Complex.re_sum] at low
        linarith
  refine (mul_le_mul_of_nonneg_left bound (by positivity : (0:ℝ) ≤ 4*q)).trans ?_
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) (rat_decay big top)

private def ratSparse (P : Finset ℕ) (q : ℕ) [NeZero q] : Prop :=
  2^P.card.sqrt * (ratAligned P q).card ≤ q

private def ratDrift (n : ℕ) (P : Finset ℕ) (q : ℕ) [NeZero q] : Prop :=
  0 ≤ (4 * (q:ℝ)) * (∑ χ ∈ ratAligned P q, (ratWave n P χ).re) +
    2^P.card.sqrt * (ratAligned P q).card * (2:ℝ)^P.card

open scoped Classical in
private lemma rat_minor_sum (n q : ℕ) [Fact q.Prime] (P : Finset ℕ) (hn : 0 < n)
    (hq : 2*n+1 < q) (lt : ∀ p ∈ P, p+4 < q) (big : 128 ≤ P.card)
    (top : q ≤ 4^(P.card/64)) :
    let L := (univ.erase (1 : DirichletCharacter ℂ q)) \ ratAligned P q;
    -(2:ℝ)^P.card ≤ 4 * ∑ χ ∈ L, (ratWave n P χ).re := by
  classical
  intro L
  have size : L.card ≤ q := by
    have le := card_le_univ L
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] at le
    exact le.trans (Nat.totient_le q)
  have bound (χ : DirichletCharacter ℂ q) (hχ : χ ∈ L) :
      -(2:ℝ)^P.card ≤ 4 * q * (ratWave n P χ).re := by
    obtain ⟨hne,off⟩ := mem_sdiff.mp hχ
    have low : 2*(ratSum P χ).re < (P.card:ℝ) :=
      lt_of_not_ge fun h => off (mem_filter.mpr ⟨hne,h⟩)
    have a := rat_minor_bound n q P hn hq lt big top χ low
    have b := mul_le_mul_of_nonneg_left (neg_le_abs (ratWave n P χ).re |>.trans
      (Complex.abs_re_le_norm _)) (by positivity : (0:ℝ) ≤ 4*q)
    linarith only [b,a]
  have sum := sum_le_sum bound
  rw [sum_const,nsmul_eq_mul,← mul_sum] at sum
  have qr : 0 < (q:ℝ) := by exact_mod_cast (Fact.out : q.Prime).pos
  apply (mul_le_mul_iff_right₀ qr).mp
  have le : (L.card:ℝ) ≤ q := by exact_mod_cast size
  linarith only [sum,mul_le_mul_of_nonneg_right le (by positivity : (0:ℝ) ≤ 2^P.card)]

/-- Once the exceptional characters are sparse enough, only their mean signed
contribution is needed. No restriction on the sign of an individual phase. -/
theorem rat_hit (n q : ℕ) [Fact q.Prime] (P : Finset ℕ) (hn : 0 < n)
    (hq : 2*n+1 < q) (lt : ∀ p ∈ P, p+4 < q) (big : 128 ≤ P.card)
    (top : q ≤ 4^(P.card/64)) (sp : ratSparse P q) (dr : ratDrift n P q) :
    ∃ s ∈ P.powerset, (2*n-1)*shifted s 4 ≡ (2*n+1)*shifted s 2 [MOD q] := by
  classical
  by_contra! miss
  have eq := congrArg Complex.re (rat_zero_spectrum n q P hn hq lt miss)
  rw [Complex.re_sum,Complex.zero_re,← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ q)),
    rat_dc n q P hn hq lt] at eq
  have sub : ratAligned P q ⊆ univ.erase 1 := filter_subset _ _
  rw [← sum_sdiff sub] at eq
  have two : ((2:ℂ)^P.card).re = (2:ℝ)^P.card := by
    simpa using Complex.ofReal_re ((2:ℝ)^P.card)
  rw [two] at eq
  have mino := rat_minor_sum n q P hn hq lt big top
  have maj : -(2:ℝ)^P.card ≤ 4 * ∑ χ ∈ ratAligned P q, (ratWave n P χ).re := by
    have qr : 0 < (q:ℝ) := by exact_mod_cast (Fact.out : q.Prime).pos
    have a : (2:ℝ)^P.card.sqrt * (ratAligned P q).card ≤ q := by
      unfold ratSparse at sp
      exact_mod_cast sp
    apply (mul_le_mul_iff_right₀ qr).mp
    unfold ratDrift at dr
    linarith only [dr, mul_le_mul_of_nonneg_right a (by positivity : (0:ℝ) ≤ 2^P.card)]
  linarith only [eq,mino,maj,show (0:ℝ) < 2^P.card by positivity]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/43b4bbf60b0f3062992bcc27452504a493580090/proofs/Erdos442.erdos_442.variants.tao.R1.H2.R1.H2.lean#L403-L407 (via LTS Wiki)
lemma squarefree_product_of_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hne => ?_)
    (fun p hp => (hs p hp).squarefree)
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hne)

/-
Zhi-Wei Sun, OEIS A375351, https://oeis.org/A375351 (in particular the support at 1).
For 21 we use Daniel Weber's support, and for 54 and 75 Deyi Chen's, from their
answers to https://mathoverflow.net/questions/476951. We only certify existence.
The LTS notes of @faddat on oeis-a375351 give the previous verified range through
700 and the complementary divisor search for the last two factors. For a residual
ratio (A + 2D)/A the two denominators x,y satisfy (D*x-A)*(D*y-A)=A*(A+2D).
Our search also splits auxiliary composite factors into disjoint triples. The
search is external. The following checker reconstructs and verifies each support.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/43b4bbf60b0f3062992bcc27452504a493580090/proofs/oeis-a039986.R1.H2.lean#L194-L204 (via LTS Wiki)
private theorem rows_prime_of_coprime_factorial {n k : ℕ} (hn : 1 < n)
    (hb : n < (k + 1)^2) (hc : n.Coprime (Nat.factorial k)) : n.Prime := by
  by_contra hp
  have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hp
  have hm : n.minFac ≤ k := by nlinarith
  have hd := Nat.dvd_factorial (Nat.minFac_pos n) hm
  have hcop := hc.of_dvd (Nat.minFac_dvd n) hd
  have he : n.minFac = 1 := by simpa using hcop
  have hprime := Nat.minFac_prime (by omega : n ≠ 1)
  have := hprime.two_le
  omega

-- Fixed factorials can be shared by many primality checks.
private def rowsCut (p : ℕ) : ℕ :=
  if p < 256 then 15 else if p < 65536 then 255 else 5792

private def rowsPrime (p : ℕ) : Bool :=
  if p < 16 then decide p.Prime
  else decide (1 < p ∧ p < (rowsCut p + 1)^2 ∧ p.gcd (rowsCut p).factorial = 1)

private theorem rowsPrime_sound {p : ℕ} (h : rowsPrime p = true) : p.Prime := by
  unfold rowsPrime at h
  split at h
  · exact of_decide_eq_true h
  · obtain ⟨hn, hb, hc⟩ := of_decide_eq_true h
    exact rows_prime_of_coprime_factorial hn hb hc

-- The running target is b/a. Strict order prevents reusing a prime.
private def rowsTest (prev a b : ℕ) : List ℕ → Bool
  | [] => a == b
  | p :: ps => decide (prev < p) && rowsPrime p && rowsTest p (a * (p+4)) (b * (p+2)) ps

private theorem rowsTest_sound {prev a b : ℕ} {ps : List ℕ} (ha : 0 < a)
    (h : rowsTest prev a b ps = true) :
    (∀ p ∈ ps, prev < p ∧ p.Prime) ∧ weight ps.toFinset = (b : ℚ) / a := by
  induction ps generalizing prev a b with
  | nil =>
    simp only [rowsTest, beq_iff_eq] at h
    subst b
    simp [weight, ha.ne']
  | cons p ps ih =>
    simp only [rowsTest, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hlt, hp⟩, ht⟩ := h
    obtain ⟨hall, hw⟩ := ih (by positivity) ht
    constructor
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨hlt, rowsPrime_sound hp⟩
      · exact ⟨hlt.trans (hall q hq).1, (hall q hq).2⟩
    · have hnot : p ∉ ps.toFinset := fun hmem =>
        (lt_irrefl p) (hall p (List.mem_toFinset.mp hmem)).1
      rw [List.toFinset_cons, weight, prod_insert hnot]
      change factor p * weight ps.toFinset = _
      rw [hw, factor]
      push_cast
      field_simp

-- Each base-2^24 digit encodes (p-1)/2 in increasing order of p, low digit
-- first. Solve a*(p+4) = b*(p+2) for the final p. The checker tests the
-- resulting list independently, so truncated division cannot give a false proof.
private def rowsDecode (a b : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel+1, c =>
    if c = 0 then [2*a/(b-a)-2]
    else
      let p := 2*(c % 16777216)+1
      p :: rowsDecode (a*(p+4)) (b*(p+2)) fuel (c / 16777216)

private def rowsRange (i j : ℕ) : Prop := ∀ n : ℕ, 1 ≤ n → i ≤ n → n < j → good n

private def rowsCheck (i j : ℕ) : List ℕ → Bool
  | [] => i == j
  | c :: cs =>
    let a := 2*i-1
    let b := 2*i+1
    rowsTest 0 a b (rowsDecode a b 9 c) && rowsCheck (i+1) j cs

private theorem rowsChecked {i j : ℕ} (cs : List ℕ) (h : rowsCheck i j cs = true) :
    rowsRange i j := by
  induction cs generalizing i with
  | nil =>
    simp only [rowsCheck, beq_iff_eq] at h
    intro n hn hi hj
    omega
  | cons c cs ih =>
    simp only [rowsCheck, Bool.and_eq_true] at h
    intro n hn hi hj
    rcases hi.eq_or_lt with rfl | hlt
    · obtain ⟨hp, hw⟩ := rowsTest_sound (by omega) h.1
      refine ⟨_, fun p hmem => (hp p (List.mem_toFinset.mp hmem)).2, ?_⟩
      rw [hw, Nat.cast_sub (by omega : 1 ≤ 2*i)]
      push_cast
      rfl
    · exact ih h.2 n hn hlt hj

private theorem rowsJoin {i j k : ℕ} (h : rowsRange i j) (g : rowsRange j k) :
    rowsRange i k := by
  intro n hn hi hk
  rcases lt_or_ge n j with hj | hj
  · exact h n hn hi hj
  · exact g n hn hj hk

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB1 : rowsRange 1 257 :=
  rowsChecked [19938420808283549362298078206378377217,83886081,0,0,0,805306373,0,0,939524105,0,0,2617245707,
    0,2013265934,4110417934,0,0,3070230546,3204448276,0,864193104364268238667832,0,0,13522436119,
    0,6090129434,13522436122,0,7784628253,8657043486,0,0,9663676449,5419040804,0,22330474531,
    0,0,17850957863,11509170217,0,8136949804,0,5184159794,35836133420,0,13170114608,31692161072,
    55046045744,0,44879052850,0,0,5469372479,0,0,76755763256,0,8808038465,9663676481,
    17968398401,23404216383,34326183999,71403831359,0,74339844161,0,40768634948,5788139606,0,0,23504879690,
    31004295242,47160754250,2602024034236595722780896,0,0,69759664206,17297309782,0,39611007059,114655494225,0,31037849686,
    0,102424903766,128849018966,0,17297309792,196526003830607814720487549,0,0,35668361312,50985959519,82527125599,79020687456,
    0,0,4966056146,0,0,11072962679,49157242985,79171682409,7197425805,191142821993,0,41825599599,
    55197040751,83382763631,123748745327,215100686447,0,226576302193,0,0,48653926520,0,81184948344,123698413688,
    0,0,65565360253,89389006973,177519722621,269878296701,0,148713242752,115108479107,0,194833809539,75984011398,
    0,123161542791,311401906310,0,0,163007430794,110477967500,0,403055837324,0,0,95932121234,
    121198608530,184566153362,532005519506,0,49123688603,57227083931,26306674861,80077652123,102357794971,203423744156,0,420000825499,
    0,0,18622709946,0,75849793701,91100283045,182636773541,156330098853,246708961445,485884952741,0,239964520616,
    56874762416,0,125929783469,208373022893,227985588398,342490087598,0,0,134972702899,0,310143615155,124117844151,
    0,190404624567,566415589559,634514309303,0,313062850746,787438633146,0,92157247688,257496711359,0,857802277055,
    0,323531833538,94606721224,0,176898965704,336316072134,682832691398,0,877934936264,0,234394484940,91033174226,
    810171760844,0,293081186513,283300069586,45449478389,374316466386,0,0,206997291223,296252080343,401277452503,813460095191,
    0,0,412467855579,932729323739,0,32061260054,0,33722204411,174080393444,0,324387471588,540494790884,
    981802680548,0,1115711031820131058623447279,0,0,963851059433,0,89238012149,250987151599,332373426415,484442112239,48217719044,
    0,333598163187,32061260054,1009082433779,0,1024853016821,0,497276682489,598543958265,104622719236,0,1141203009787,
    0,778278273278,35483812128,0] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB257 : rowsRange 257 513 :=
  rowsChecked [227096396036,329168978181,419363291396,30551310639,706304016645,0,0,39241908520,74843160857,197451055377,244108493070,193659404566,
    412904063246,122054246681,16659775859,0,187418280214,232783872278,0,190152966425,442247414038,669796794646,332239208729,0,
    711840497945,1820898361625,0,706555674908,128849019176,0,0,709021925664,165238800680,0,372085096741,929625538853,
    300328943912,379131527464,0,746166681896,1697686487336,0,185874776373,13135621298952289029258740015,0,0,798612259119,1609186672943,
    0,971837014322,570760888628,0,895383241013,0,0,378493993275,444227125563,701723836731,342943072579,111132279114,
    0,345879085377,582421053760,360223605059,188173254986,0,0,426913038665,0,1195930288454,726336012617,0,
    967374274889,945278681418,0,0,378829537616,505413632336,641611071824,71303168363,2265930793296,0,2073663897938,0,
    78097940846,2361644810581,0,681926721881,1015575216473,3066338214233,0,108296929646,701723836766,28185723320,2211404841310,0,
    870083199330,1071745335650,19881001466,0,541702750567,787874840935,431023456619,474308673899,0,754051973483,1189169070443,603728118126,
    0,1150464033134,3449479496046,0,616160035187,783646982515,0,3105965998451,0,1347227222391,24209523194,2853804441975,
    0,1209654051196,981819457916,0,355643425154,0,763631763842,636947005826,2770253906304,0,2600636252546,0,
    242430771598,79607890349,670149116297,907127292297,1339375485321,2680495800713,0,669209592206,947392610702,1363987661198,3643692548494,0,
    107810390442,1067869798805,922881098132,372303200666,888234634699421286196577122,0,0,568797954459,1845007221146,1435861254554,1139299270986450325829845418,0,
    0,2065342398878,0,0,740714086819,1002958750115,253352739245,214765142456,0,803779641770,1098672767402,947174506922,
    1358702838186,442767507887,3227097498026,0,401028098630800711268434360,0,0,86973088214,0,429077299640,736603668921,866593538488,
    659193594296,1662806655414,3600726098358,0,138244260304,0,0,26910655079,0,311401906631,211292258768,698200621511,
    431275114951,514490106311,1215056314821,1643009540549,915532677575,200420622806,0,708166287819,0,1453812875723,585692611024,3953047634379,
    0,556466700758,1233729356240,194380825061,4082836177360,0,1270857335252,1878528098772,1485538591190,0,3812622336470,0,
    2321446601177,1014165930460,0,358965314021,4404858061276,0,587219337701,564318437861,1262502281699,1393918214627,40516977264,1338419184101,
    0,4764997779941,0,2043565572584,147857605124,0,2707389678059,519472939506,0,1790883922415,4123252490735,24914166504,
    0,2249724002802,4675139011058,0,731956380154,963851059706,1450188997112,929625539070,161900134931,0,5764231987706,0,
    2380183634429,4504766382589,0,0] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB513 : rowsRange 513 769 :=
  rowsChecked [1117798793731,2781561750019,1988183982596,2902877798916,0,0,671071863308,326079409589835611458503294,0,971149148685,1162996613645,79020687953,
    4637390275085,0,0,181093270058,1625645122066,1895724745235,1061091803670,0,0,3201327694358,4976894018070,0,
    622904476191,766483890719,713702769191,859849097761,863019991585,3212316770847,3309943390751,1267434783266,0,1145221107284585149009756724,0,0,
    5292121129508,0,199313326656,5229760217639,0,809316123185,5741935067690,0,686876000820,1152477299249,5835451269678,0,
    2694353781297,5850047447601,0,3431762756148,477496345151,0,617753870912,190756946516,754773393984,945882661439,957492494911,1230457799231,
    1431113302591,1975852728895,3710801412671,2843721335360,0,0,1596821865029,1942382182981,3365761188421,1284094558793,0,2710543794761,
    3172806427209,5894020530761,0,1606183551566,2339968647758,3038454481486,132019913345,0,1583165211220,2977200865876,0,362975068771,
    7187443221076,0,2405097800280,40265319198,713534997088,0,1276091826782,1063105069664,2169545687646,3358714757726,2757503222368,0,
    8313462850144,0,3205874319971,2819058827878,0,2828235965031,92761228010,0,0,3315949634154,1061578343024,0,
    1863411827312,469191623295,2217545302640,236239979147,261909119626,0,367857238661,2284486394485,390120604293,601966510721,0,842904109697,
    976819847806,1158466765438,1662957650558,1439334138497,3041038172798,2924402967167,1838917091969,0,0,1409873347205,0,3730413978245,
    183794402009,0,0,2028298306187,2524383806090,0,7366640665226,0,0,1695404786323,0,1470741086867,
    3576214586003,1999609266836,2688649527956,4288440959636,0,0,3749556781719,8231237714583,0,503148708520,659193594536,548715627176,
    706555675304,646157697704,708669604520,954472596136,880350855848,1080956027560,1173734032040,1335449617064,1661749691048,2689303839400,899258778286,4790666920616,
    9350412239528,0,7843533030059,2052608492206,0,49811555195,10092502057646,0,944070722235,47898952591,37933286369,0,
    1824203473595,441492439751,370189271766,2869541470907,2109734912699,3482597720763,52177142713,470097593036,0,2887526646464,4433865867968,5953629979328,
    89942655786,0,288400343786,1986992800455,3078619136711,3291874329287,2440212513482,1086240850639,0,431000945965616165766038820,0,0,
    853456978646,0,7906598585039,1596670870229,0,2987988615891,5173019673299,9189736841939,0,2687881292422391699290981275,0,0,
    427751899891,10233514558169,0,2095994372831,1614790263524,3069660103391,32900121751,1629638099684,0,2366443094756,3159418208996,5776898786021,
    10249385804516,0,0,5322756326120,0,0,9806416970474,0,917898265341,1375916262131,0,2122334601971,
    4262486606579,6004750156531,2582548957119383620361913091,823861969667,0,705733591811,4265506505465,3326150181625,1645593232125,2619057636093,0,4760803476221,
    1248778519299,13138321736445,0,2109147710211] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB769 : rowsRange 769 1025 :=
  rowsChecked [4190294246147,3698470159107,1630493737736,18677621588739,0,832334463761,1306290815761,0,10818888401672,0,9062901089035,1580665406225,
    0,3579385479953,2904991728401,6270115382033,0,11900163195665,0,4182912271125,2738343641879,11648756613909,0,215352345425,
    0,790206874406,2538275341086,2968040506142,3760176759582,5766681461534,6631295288096,0,115108479881,0,8667915092771,7247992193828,
    0,0,20849717412646,0,5337352504106,56322347596853236111027209005,0,0,5717020902189,14844749153069,0,1386989224764,
    470852567888,1386989224764,315814314844,0,1386989224764,1688459019068,1929899934524,2694102123324,2945659700028,3222668313404,6281440002876,569854919504,
    250534167404,0,627719537489,12569154683711,0,15582611112769,0,0,1136740270928,1005978649424,1450658759504,592554492764,
    1395998589776,1517247529808,2060829328208,42429580529,4274096440142,2684119679825,4217943098192,0,498216207212,0,0,3881677357910,
    1493943976796,1434200310621,1791991219036,0,2158556611421,6200540267356,4384490521436,6448926950236,3683091778533885561001739226,0,0,3200740492130,
    4479751553890,10097686217570,17171044369250,0,1539125019500,2717338567529,627971195771,0,7538607129449,3268017128300,0,3043940631407,
    15308119081836,0,4721540125121619171492234107,368863871891,0,381950100379,1436146467707,1484632621947,2694102123384,3660301992824,6112778650488,8839546012536,
    730396099471,0,3430454133629,1989240947588,0,17903571174269,0,0,872583005071,1582762558345,4623062532996,9321521873796,
    18174758093700,0,3494509544329,4684299371401,7400312537993,2541899219855,0,2901921497999,3996886500239,4867556901775,688117515170,3104338609043,
    0,6955179443091,284558361551,22557017244563,0,399213855673,140022645767,1211164001186,1530518307746,5723345912731,9549272581019,470198256581,
    0,3752408908706,2934737732514,3701523612578,3930733937573,365843973071,17250350269346,0,9757091955621,8378893992871,0,3378008556459,
    0,0,1433030498270809062708872173,0,0,7471364047792,7733357052848,681339519941,254275486704,0,572774155214,572774155214,
    7217742873526,2120874984380,3906927068089,0,9071457469369,4111340667836,0,1363987661766,20918738879420,0,1896932705222,1110718809039,
    2973493101510,3242364765125,6087797375942,210319180819,551131546593,26134922078822804336643408961,0,0,2837127889871,3207568819151,4575499125711,3273167733711,
    9115917091790,12160025494478,9400878105551,0,0,3071572706266,462229079030,1404437529569,2701786088410,2234557400029,1155866297316,5923615540186,
    5716416922586,314421806099,1539192128493,0,3722362989283725049535136740,5093998986209,0,3501153321956,10350887961569,23353314247649,0,130358969495,
    1779475416045,0,4483945858025,0,0,22931199493097,0,9916341289965,9627689288685,25624731190253,0,1342445716475,
    422970393652,0,1106675500034,6638828258293,1200007152642,85060486394,0,0,6072513332219,1295972828167,2053363467266,1556506215431,
    0,3016711209986,3962711311362,2067271779335] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB1025 : rowsRange 1025 1281 :=
  rowsChecked [9642587456514,3909309432839,3051188388871,0,4533002437639,6291204342791,14304858342407,23853006849031,0,2144262423569,864026625056,0,
    2365671343123,5101297075216,7048544650256,12120716477456,17553560510030035594013312031,0,0,13287806731284,0,0,1845242102816,2109248373791,
    2140202337312,2485007680544,0,4968924840991,1748118799400,6587741635615,2245848466473,619767137374,0,0,3427887219753,3086068220969,
    4323488564264,5715745834025,8455364543528,7983085913129,16071181386561488210813257281,0,0,4925136307246,23931792655404,0,8722181597826864080319158346598090832610383,0,
    0,321870890096,7776877151284,343110845550,97576289591,0,7834775323704,203188864161,652633703510,0,817234969682,4421316510785,
    1147293140045,1075436323919,5255613908033,6903723721793,11387636024385,567120233573,0,1953455146061,2522857079887,2332016247885,2701735756877,3405422527565,
    1484934612054,4257235338317,1936845702230,11455281759309,314119816391,23303385252941,0,7204517935475119610650428535,0,1539393455198,4733792158806,0,
    11809415234646,12298722739286,34001729356886,0,2645028766815,2399208997985,7759730836574,9334658434142,7208297301086,7787564237919,14030181762143,0,
    0,4346389464165,0,1568736806000,11126548989029,23227485127781,0,2326681093232,2434273379440,2739283166320,4959831590000,8622247511149,
    5643033379952,5774801634416,0,0,24997212980336,0,4252520940663,4142730839162,7825950508151,0,3280549708924,9807708816506,
    0,6399669044348,29448879473786,0,1714883134606,0,4559644656770,5108460946563,1278608409746,1278608409746,14474978911393651303892649105,0,
    0,2341981914258,558077314223,1005055902887,2522219545746,2561612448913,5884574958734,2989129467026,10581071365262,12187238139022,4912201073810,0,
    7913527575698,98146715078,0,0,13114850411669,8586159719575,0,1210073482410,0,3077830608033,3064626939041,0,
    2378774348966,8972471895201,6378462643361,12587290854561,3007651513511,6071338927268,0,5014978299047,10308810704039,0,2373768450401084222719657435,0,
    0,6587741635756,8791680615596,0,26620156970156,0,5493883929781,43001095128239,0,5202933449909,6408409973941,8669257270453,
    13640480588981,44595954058421,0,16632898389176,1926125061319,0,372303201560,106552100321,0,3155643335876,5847866410178,2926969881805,
    5041117201607,71655491239,9996620268740,0,94875158048,0,86117451332,268351571255,0,4456548664529,2574212138196,3134386603220,
    19864324408525,3321016354004,0,4550484296916,5649610048724,517342233865,0,601563858185,34263856579796,0,34374686868694,0,
    2283127440611,2968896144611,1481193293036,689291920656,3489593820387,3952477209827,4658881889507,329101870387,7003044840675,9190189827299,14958649672931,29243694122211,
    0,4696278303980,3918503347436,4739328640236,6814401823980,831210390793,67192751916,2115187508471,35591521567980,0,7042001536241,9737546499313,
    1138501879049,1104158917897,0,13119296374005,7228731950327,1426986108169,0,1473039566089,0,443908359488,27305506243835,0,
    0,1025691878680,1137679795486,0] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB1281 : rowsRange 1281 1537 :=
  rowsChecked [4493458539785,5369111774473,3593277015305,4227254453513,1531222951204,9604788389129,7192979703049,13336225776905,3177738929424,6439061947664,0,5741935068431,
    8652110955792,12351369643280,10359511450896,2805922268446,0,0,4643782395160,891675477299,6234581239064,982574433587,17587790415128,1023846384947,
    6373630805276,0,12774155486492,768312608066,11441323115806,0,501705868634,0,6451862963492,7503827961124,12930787575076,419614950771,
    2760875443511,0,2588103673139,2389125891379,3013439653169,3646678893875,3209884075315,1288574076226,0,1554627167554,13162564814128,7912386725171,
    8001557628211,0,0,47648769836339,0,10925172065591,3696943433026,9558164505914,0,17191864894778,6428693628223,0,
    8073833874752,5199007581506,0,367097884317639211413931750,0,0,34818427454786,0,3532711265612,9756085323081,0,6518200075595,
    7740364854800675017941058906,35174607750473,0,8255145248079,0,0,2887526647130,44362750756175,0,3197468935514,9750683059541,3319372186976,
    31294037689685,0,0,12035790210394,11508733969754,26675572114778,58928444474714,0,7839808488800,622585709969,2928630826355,0,
    2045612393848,0,2451000264051,9717027964263,11626493248871,12075568989543,5464943232364,2523477837171,0,5670346687859,16771595634028,20118163686764,
    43196985902444,0,5668853515635,8760810538354,9041174594931,828869781950802211729573318,26460655977843,0,0,26254984086902,4669099214209,0,
    24177864082809,0,0,4901950195073,1286560810390,1652488668561,1203429705131,5211842151816,19063212344705,1111406675359,0,891960690098,
    9280988120456,4288004752781,13132684592520,4108404655505,48266540483976,0,1166184285611,0,22616576361869,7565350012305,0,18398884922769,
    1793652164003,59794000199,0,2227276088747,15261159654806,0,2528561333667,0,2958125172131,3357926229419,3537811539363,7443295765919,
    9097193719199,12977948329375,6110111073699,652046501345,0,2278765364658,23321806636451,50009961661859,0,6356031505835,14501353096616,32877035128232,
    14889359771051,0,39817866328532179433518269867,43498455696811,0,6218324116914,56052426999214,0,5937926505911,3053017105853,2079888246221,0,
    3895971546557,2944736953798,2308393928134,2308393928134,0,4727400039878,12472736023997,14206040540605,20142373209533,46966071363005,0,4780399265225,
    9748384581060,321552123460,3504525542861,11659477255622,12891545667014,0,626226365957,0,626226365957,1915119207900,0,14808929797581,
    21781160075515143484478588434,0,0,2969751782875,2696065058273,3223641392604,3825960224219,4693661058524,5110323217883,1587309184496,8433319282139,8254692263387,
    7903931008476,13652291749339,13385299133916,4304120832493830152866760165,0,0,10135183295969,17026542208481,8966583092711,97978943468,0,15291308312037,
    12264463664615,3672129930736,0,5147803518448,0,5335003694576,6401111885296,612167058992,300379276944,280196286182,178408916734,0,
    2117284660739,0,4804793337338,4765836641789,2225162159621,0,6324557448701,15709446866426,3437383124483,8475480425981,79456897526,0,
    39466488038909,52356171433469,0,2270393533970] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB1537 : rowsRange 1537 1793 :=
  rowsChecked [7002776405509,10725523195397,23405155845635,2156895667736,0,626226366026,0,28599851681288,440485807829,0,648623949386,9925501650450,
    775258375748,11107540403730,1014484698678,10802362844690,15015373440530,860604073540,53844125943314,0,10219941791256,16321093830167,3211322627231810203682866735,33840010704160111730465180198,
    0,0,1075436324420,1278608410171,708669605465,12796620178976,26146032846368,32130650342944,2499905848880,0,3978616112687,4067233367599,
    3282227430960,3563833001520,1506610775620,1189437507146,6771732171772348489520907823,9575394706991,11290831488557,12913439933999,3104338609732,24058024429103,0,24088407967280,
    0,0,8766766450230,11782487803446,19055159281206,6401531315771,5043281462852,0,15240523679291,9546712486532062164344113765,0,6665218819652,
    0,9550279214657,16204106303041,22944034063937,9860775151172,20554539075140,0,38144242091588,8210282972746,0,17914040157768,242833426192,
    4722551424601,0,9165325993550,0,5054488643162,947996591741,948583794301,0,4344124540506,5321145714265,6521823954521,6521823954521,
    7613349627481,17147724039769,14498886846041,1440374326904,34225520641625,5425767973999028266822796899,0,0,8379948288657414552501093987,0,0,16757217560163,
    2492356101749,20884043597411,1657068848765,2608269887093,0,2179209365121,1925688854141,3472715941496,6950347605617,6067916375666,3756351555192,4221248210552,
    3947746035320,1617810163337,9540598761074,16744567539314,26096556836466,2130874205846,0,0,36701468624501,13110941320824,0,25125961336440,
    67253030618744,0,3031106061974,61669539579515,0,81591107847805,0,102307465459,5166382408203543769123915452,0,0,2518193014421,
    13954080310919,19457107822215,4512215467664,3785795569301,0,5867999069846,0,11262813537936,16182631466639,17587790415503,6339858269846,2845885597343,
    0,0,10449856759446,28266438067861,47676653569685,43406701102742,0,0,8588525307551,9705703343774,11316366411422,13763625354911,
    71907150596,22259859195551,9194348680391440738348435132,0,0,4961073104554,1795229222594,10920809989799,18665541994151,2312235910844,48700248295079,69633080034983,
    0,974672365278,4895759402684,0,1767580370651,2352987768514,2580134495938,4899165177532,15782478087860,5551765325500,17575106840244,556852578064,
    240081962915,0,7386270009020,1921293223633,10360098653884,24925121283772,18354676958908,1262619723494,7377713628866,0,10514583258818,1304193664742,
    17865554003650,0,2004390774494,0,0,5525693173805685155985098459,0,0,3233808385755,6123952277201,9657384961745,731956381459,
    1927450461926,11741450733265,13625112659665,20446477027025,790643083037,2899153258211,0,19390368057045,675048064805,1085989193528,0,10874085443291,
    17317794678491,27212409472731,37610676291291,4469450344166,0,3833946179306,7739581400806,0,4603416413933,32473559860963,45888806323939,266254419903,
    0,0,2815485282059,0,15585782007533,3178292578041,0,0,10086697142002,8654862419699,0,18012690188018,
    17279861393139,4744244365055,149166229684,0,0,19532034868985,17480584005369,22467393357561,40233039038201,2414409156371,0,13276716992255,
    2952202815248,21117800548095,330578266100,0] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB1793 : rowsRange 1793 2049 :=
  rowsChecked [0,23344455878404,5603858581259,43359758452484,2442678765341,0,6946354628368,5631289329424,5342033348378,9396247594771,45114202261259,574871308166,
    0,6705534469914,21124679206672,0,78476350588688,0,53308362327827,70962338858771,0,27441250699031,268854888446,88593146054423,
    0,28309515382607539700846561121,600305567612,0,30939954546461,79791348778781,0,5476167190316,12806317410085,17242867631909,4797763684142,27159645128485,
    47693665666853,6207905466158,0,20051356813099,26901192116011,153847073011,666827229142,12119339829534233498535069574,0,0,4508138604346,0,
    6799101003576,8351278696250,6876460746554,7391957485370,32665239553845,402485413846,0,118631696921,21801891530554,0,10027909777219,0,
    23734576482110,195035138324,840471414662,0,10296982767431,20922043991875,33162616899395,343312173053,0,20914192254791,1406853449606,94959045346,
    0,33582617724746,3985763207000,0,4790666921820,1411400075127,0,4347798751068,6632134149980,4182660613985,11856206890843,11309152208728,
    556164712410,16222074701656,22362703529816,2681670207351,347187709982,0,4263694567272,4076360173431,0,0,17583109572449,3833694521207,
    1172274415508,1039952512931,0,3765864236924,3290179831671,22958915454824,26808380557160,3627636754295,80552531068776,0,4778335668086,0,
    5197245974391,97141187938157,0,9588782925686,9651999475574,9615190263671,13127399769974,16323409086326,23635288917878,7917017237372,865838565311,0,
    0,2721281214356,1831753222061,4968666430343726945039026068,6115043575686,0,278082357369,9470704879494,11652464379781,4237404669844,354771011662,3648474056596,
    0,44506397280134,0,0,3787439736728,27807212111755,9170728257428,2781763078051,0,128026937885,16475746207634,15016094861204,
    24509633529748,4065287210915,84157719906194,0,7911128434595,0,28190101735320,37334439430040,1663762958294,0,12442235045795,12171685660577,
    9796199647139,13870580107169,2764801312703,14242195441571,22897477289891,23499141810083,0,123200147031971,0,28619430692775,43623597203424926176475350975,0,
    0,122615041623977,0,33332637206445,362689857651,0,0,1518589708250,870083201021,8628488636351,5294218282943,87023671052211,
    0,4734681352144,0,7673814714303,11218504910783,10035526633407,2489503975386,14010317539263,3047329630166,24212727138239,43294125983679,5678500415434,
    0,6698873915347,4936158939088,5949502785489,7018094004176,5943546873808,3840405407706,1513053227006,27378000594890,234193160469,5493078624221,0,
    20325781735376,33545976285136,18117463902161,6276205512665,2676613737135890178416576564,0,0,246524414223,0,2968896145406,108160748619734,0,
    27126090696666,52762096175066,0,0,41970739185629,3682095597566,0,6097813374956,8665432066024,2743007709182,4845025101812,5116094580724,
    8236119885804,3060164200446,34220084824040,39317422475240,101904813020,0,0,9245470754804,129289756346348,0,6862653097982,9236444612599,
    17506756462580,20508787607540,13666401388535,1024853018681,120130621147124,0,42531853174775,103699636553719,0,20930164164606,14776465885182,28078768130045,
    40343080798205,308969212286,0,0] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB2049 : rowsRange 2049 2305 :=
  rowsChecked [3850203301906,515748399251,0,378577881320,2582617524264,11187567724559,1965635405885,190488512975,0,973414074456,1070453491790,968213137496,
    19223250208783,34818427455503,16365234685970,28644395190290,0,0,104018742299,0,6879564531743,348177566044,0,2663399819321,
    15889382508575,15889382508575,1467419199566,15889382508575,429832276194,0,1011246696631,0,0,3937025394740,11047897401384,3274124036153,
    2863350679619,21868027316264,27321662703656,2417663936590,3468857182275,0,4211550980156,9509242144820,9518318618676,2211404843096,10699300407353,10265575819321,
    1894315460696,1599187454048,32910707001396,11312172107833,4877220579395,0,10899670698045,13022307289149,43908222421049,7382780348483,0,4433865869390,
    106132672210,0,0,15930369247299,30019237709891,28608357730371,9760313182281,0,0,18596184983625,10309179803726,32487820494921,
    15425350793797347350388148567,0,0,21502988650574,44967183517774,59401746516046,21702553634898,0,32261512628306,35585752012739482314531145828,0,0,
    16324499605592,20734508271704,3470864003924547989598636147,52415965431896,0,0,15483927529568,1089277528244,107709730205,1473039566995,0,659277482216,
    1537480853651,0,28683100227684,2140101675146,324387473861,0,1013427734721,11734907619443,7028244220019,11019543906419,4520369195146,9804756027507,
    10354327292019,1919279958166,626226366741,4238931396746,21471632033907,29537127630963,46652639414387,2722287847586,0,1583685306545,11721485846654,5617666230410,
    109119016124,0,0,2981445503126,33655195961470,1568686475456,1495739140276,0,878421477602,1446414125249,548447193419,0,
    48418877606021,125206853060741,0,1282131626189,30372129671306,609616922901,4340987201698,0,2166274132161,13007509784726,14375960184979,17954657798291,
    4259567372451,36580337125523,19094921283734,125776154331283,0,3356466612401,1022973970664,0,7018748315811,10574259816610,31771148159132,4694986459308,
    2405097801921,0,14375658195107,28850788501667,2482491099329,54677131495586,8344332929201,0,0,6798983563441,13163420453036,9032265894065,
    25409932495020,36719806122156,34863658829996,13597598025905,15367862749361,0,23826599512241,1679399323873,0,128163149514929,0,7182728825024,
    4803803482310,0,145542352516,10717705013440,0,711941163321,6263370942669,21481480259777,17948114684096,22470866241729,26675756665025,51858810865856,
    9086225586187107429320231117,0,0,193105758946,37618779687110,1394488641812,5469523413218,0,15284798752973,1774542915861,13981880158416,32280756095181,
    56824564811981,741032855883,0,19034003212501,46678627322066,0,51577337337561064630462187833,0,0,4441096849640,0,3554924300531,
    1121120684329,2602750183686,6527695980776,1285805836576,8504723114216,11694407420136,9152239765736,32812207966433,12396433246440,1106121853241,0,0,
    21558101805288,23789588973800,36402246977768,7460744071411,138464511133928,0,58347264936171,5991831701766,0,20667567180019,21115468515571,33642025847027,
    8367116388605,2079351376160,55399189317875,4623062534406,0,15631348926714,20500214450426,11129971542278,0,1581017729336,31351231219965,0,
    961267370332,14309975394566,0,2689303841056] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB2305 : rowsRange 2305 2561 :=
  rowsChecked [15123787811078,18188028872966,21476614867206,27020729780486,45462665038086,72650562996486,10582480652558,0,14399985158414,17072595667214,8157686401301,9294745438485,
    27770117687567,72155702233358,116702317975,0,0,20726052555029,0,6399661713907507897785387299,7760831975615359214201866670,0,0,10187612096800,
    1810781702492,0,2940374878521,17250165721379,0,28432096299296,43297380763936,61086564878624,172519021611296,0,4119494396216,369266526800,
    0,21072955050281,27078107859241,49248997476649,7836218165561,5587148474681,0,7727216593208,30495693867311,3825138141511,21892149627535032561491249740,9665622575416,
    0,14806916532536,8225499908414,16565336541497,30863467219256,33404460468536,46196634683705,40196615702841,6954629501364185414559074631,0,0,256624298731,
    2947756853596,0,10017356908871,0,16872527366471,9483824662859,17510732663111,24707806005575,35912318716231,1552983001475,5350965726579324605412936028,3945548220767,
    0,39401174337867,1077835467215,1637422729606,0,3512377280879,6997944568156,13422779435351,7801002789212,9409082165596,14053602756956,23519022811479,
    15060118276444,54801853319511,58186404989271,22494220126556,0,38525906979164,0,0,3739389790590,0,1006381304261,12927818008934,
    0,0,3795358583166,30669589711206,38864320203110,2969818892678,4723776162179,0,1280336464310,0,5459574524291,27085221398895,
    4413565438355,1228226431424,1904650226082,8550826903939,0,2678834858390,1745434446254,2150520326561,2195466488226,11090880629123,14644932512126,3319774841243,
    17052966324606,10019118516611,21772447517054,5799111821708,7700490488204,937829599724,11866088671622,0,31161766119811,56033569409411,1365984152060,7551980589051759135752718739,
    0,68173059590534,3037498182055,0,7056127953302,2705007315374,4495757019554,4495773796769,2966882879918,0,26830023166355,30725139073427,
    35251212519827,40331387079059,3602286381486,608006310470,0,16541580003739,7703694936484,0,1296694249964,18083456485793,3914543925686,16624140683681,
    0,15581906471332,13534163372455,15146906814887,2357718944206,50924731034704504602788628903,0,0,37231662205351,0,71526892177831,20092326775214,
    0,26842220202414,8430953695670,32781941868974,0,14241330379997711158179007020,8059237697984,0,27591306119604,5156477340101,23032114448822,11336668983941692010899966415,
    0,0,5676990466505,0,17236827834816,23003928725949,33296633301437,44752737143229,35600681929152,33006991444416,0,89662307699136,
    503148710564,0,834146404934,3762027756817587826841794581853044421429861,0,26461293513161,0,8152882438837676317689777056,5842181502314786963926813237,0,0,29153701136847,
    40275938380239,42329754831311,463286045387,0,0,3323700709884,7606974286316,4203850238444,4517500291574,42397115353559,718282951283,37690204134833480756514261469,
    0,5713044703724,43632438544861,48620875287005,6906408077804,12673861290476,0,4095586863609,838609144456,5076332579324,0,14869881424364,
    12708976003564,14869881424364,19007243553260,15502399244783,23503470332396,485297752797,3108969122333,0,16131897166325,0,13441905461750,15575564683766,
    0,19609897929206,31704458725877,48481355958773,21087299570169,717757219167447677138899108,0,0,4907587340816,5357132843533,0,24929953122815,
    5532454750736,0,71754240231935,191732809468415] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB2561 : rowsRange 2561 2817 :=
  rowsChecked [0,4543085546009,2199425911349,6436897688089,1506426227288,9875253889561,14264576248336,3137859488300,6404047899161,20972946065936,1251093777002,42663218776589,
    105306625411597,250987154474,0,1151521000051,1772261214800,0,9521992829478,19678567074329,20745631566361,29898609527321,476573600537,27289073406738554916796631590,
    0,514490108681,0,45527727082013,27289073714823618278985828902,193330654743069,0,5202463689274,19390015736358,11622064065068,217617271996,0,
    50333493496358,75551125539366,25578089095388879362029783770,0,2380183636568,15220776897077,49452354112044,1895238208106,4337262660166,0,27122550704693,9199266302534,
    26914446117429,7107986328134,6613310114384,72745320712757,98261654309429,6759892650566,0,1371512256970883964279458479,0,0,5491367348816,0,
    13549128649286,12263406701126,14756987537990,8467729353296,3205052238451,25768394492486,26123031284294,8674844084816,2160821537416,1338150750881,862030138077,0,
    31060465289804,2852646816371,66608735193676,77776539355724,7400312539742,0,9922334242409828004407544865,12620761401944,0,0,3587136555635,14147806825051,
    28883118197336,3951638350451,6399669045866,2443853171336,4451431615091,0,2580553927304,13365407471673002892439063141,0,5297657612915,6546637458035,0,
    33916735982181,3486557145761,54637705038437,12967580011121,1562797673160,3707513080456,0,2010850003631,2221034965664,849950542596,15958957623921,0,
    16818571840115,20557105990259,37259445275251,28660853639795,5084503083656,55893848754803,0,2435900770994,0,9061609245314,3958584117909,16662476622466,
    2653283158709,4377846745749,16702993599106,18670122175109,10191034649224,21823148264066,41640127367810,25565306292869,64076147329666,11626493250191,225670335874,0,
    16295256918671,6990965246625,0,97654520416904,21858866956943,0,1947432127181,2537365348706507575099656930,0,25855954782866,2821692852936,6377523120804,
    0,3443188042421,8491183901344,0,1227320462105,0,0,29388632492699,20767274175134,15496845986465,3188644121281,34356657005364104763013073572,
    0,9679132740789054989047696047,53681605053088,0,3532972374947704170543583669,0,0,122059363453604,10558875110066,0,4621703580360,23383261579951,
    17435486849711,1236396935975,31574737291951,41167865514671,36812500241071,77296174107311,7661483461313,5204393069256,0,83909752654514,1608029047556,0,
    0,837367630676,0,16892358036158,19970977172158,19890563975873,13579663182536,29004518132417,59598962690750,4026934495979,5493296728797,0,
    0,627132337166,0,30938796919496,32708021455560,51102275865287,52461280692936,109624023845576,0,0,7144980089565,5331816024806,
    0,2087857425165,0,14202685098714,13482674096858,945077357514,580172909541,9014532377314,33034808068826,5350942051076,17275633535709,45696841419482,
    15729143319264,103626202680026,15859502287586,0,3085078367006,29726106192610,0,52088474176226,169718320901,0,34828544117478,0,
    17450133359339,24823403020296779524447668987,608593513433,0,2474605808414,77658847185643,90377621080811,9132308433659,0,5862361926404,3343212612377,1088774212466,
    422970395726,7755200989955,15562981772027,18833851026171,18833851026171,10173787671299,1978620971834,10861703858948,3912211893026,12453995875076,110234244745979,14480901671684,
    0,9636597992204,8738664614669,43392524356355] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB2817 : rowsRange 2817 3073 :=
  rowsChecked [56561850387203,15273524464397,236407754426,2945906763307372640064244564,0,0,89198551894791,2036905020244,0,15117665280580607258082151186,0,0,
    89577985411853,0,0,40688204909330,8238468696874,106856085195538,1664400493415,0,32476328102681,32826049170201,39400805239577,75878163811097,
    36240648833822,2056953793374,0,17991450233639,1765718100896,0,43597709708066,0,3489845480276,239008222711,30980027765488424470676769591,0,
    61764230187815,10650529041206,8340188957495,1650861280124,0,623407795227,3289273862996,0,1776254192508,2499721300839,15778199898935,12744912800570,
    41803453565748,24166623349559,31373326814006,1183448042414,11152322070190927526374673236,0,403460106871024539928630222,0,0,1591419603859,13744415443785,0,
    2663030721394,7849723824975,8837633411919,5005230738273,8015314946900,7450442861396,1460456655836,9393747790676,21542700321611,8428437113697,32595161123659,56030549510985,
    41006200261451,9162272541530,0,9534911286113,0,66980350528335,3988967656306,40285383953236,0,22796948212567,66401117145940,14984154516860891481285596115,
    4817544022898,0,15539292343137,1382694259658,0,97237522713434,1121523338213,0,9454883965808,110562121878366,371179130135,0,
    7867021134706,21172443941737,0,23339926031209,17650436541296,39246102530921,14057528626034,7086377274236,0,8263852624772,0,8812299815804,
    4516046483007892693905836953,0,0,41797095000946,92929519520626,0,38496664292214,0,67967203150710,1427237768206,0,0,
    41925591698299,52755301403516,115007820848,17310094264890064640885656473,0,0,9672115358617,18942164732807,19969232341895,13594326469523,3326351510446,9201128573843,
    10752063772935709218689780654,0,11990407842707,173895847971,0,14027782622099,17398442757011,25544905198481,24030593682323,23433559673747,685147950353,42069556988819,
    6210673707950,96936824671123,0,5681033776046,0,6215304219566,248822894416,2120874986510,17580492327840,126466659971,0,28964856794016,
    11655148735406,9485686934446,5539299855314,848893578329,2167968631786,0,14841343380398,3007651515356,1316759800898,6755094367163,18764242357166,27780402121646,
    24943911766958,29010843143086,54482499013550,50396575828910,66701194431406,351063248984,3160827497439,0,6489913691082,2920477101029,0,4908325538777,
    9868626889670,4276009044953,6543617559501,35578519227323,32060655799229,11636257590218,121088012979131,805961606689552624758295825,0,1159725059189,0,9796551969743,
    4299463592933,7491949693916,19026453466058,20711808699338,24925121285066,14582387051474,1298892065896,0,99012820601802,8047007108060,10338204388313,0,
    4278441741311,13111780183001,0,4502820228084,0,119578013207506,8839395019748,0,41505674759129,58820936076249,38907957742556,71787274570713,
    1244282227801,15619772648426,0,16708026764260,68825340971999,0,21060623797221,8008704723956,0,44430698482661,8932793781236,3727461190670,
    6212679477757441244913470497,0,0,47104818940906,69392847080426,2562568752194,1484162862283,0,33862478466036,6405708844041,27605835189236,125460541344752,
    43488993348596,0,91320215407604,426913041816,6881342917646,0,61876973079546,65286623464441,23701726694399,24624373986856693236829786684,0,0,
    63290587745279,14122959768585,18911915412489,257630933195] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB3073 : rowsRange 3073 3329 :=
  rowsChecked [0,14907026181134,4489012579366,36397515803657,0,21261983943694,1188263103755,692295044405,31588041624590,7140181806113,0,48966502714382,
    67532841028622,151464873823246,6990663257126,0,4547313404994,18193431137306,21996373019674,27541226130461,6734458391611,5624310008894,626780015939,22071870491681,
    18442455354401,35251212520481,2756010052694,0,0,51062295759905,0,36013736987686,2968812260441,34126551845926,0,25881640700970,
    365038669394,0,3655184944211,0,85851631520810,4023411280985,5627631897671,0,24490373286963,38016936578099,38454989687859,18767966899259,
    12475302939711,2496281971829,13149075934271,3232550095986,0,25964671142971,19086700448831,38769814146110,1121640779039,0,20542258154562,58649808473151,
    0,10251399072846,12211855613665752998893063381,0,0,12163330608217,13623669820494,0,24720623799374,85814453210183,20151130917966,24065003752526,
    0,31001023614030,45094136712270,118883358240,686876003672,8197664649664955739201867025,0,0,27174945950806,82425724013651,167080183729235,1111725444392,
    0,264845135726,75511917186137,0,14522525944936,18362830687331,0,980460506385,41436670069856,0,12339491376236,60004266675299,
    30034588863592,0,17819349552236,1053827271962,0,17461390871666,15284060556410,34427937754220,1438881156323,0,33339431980146,23745796614204239369608367268,
    0,0,167671832251503,487814335991,0,1735737216287,7110234475658,0,3477094796476,163259094920,0,9177523031178,
    2667325689036,3234259117817929955981398488,8307171396761,0,311099920158,2135051734225,2405534010572,0,4944312667300,7413700758680,5318293589156,23459665022093,
    5835283500196,8730158566553,1507734850814,1022420323645,6405708844196,504373448201,1742079003921,0,485180313229,16677675611133956369063873689,0,265432338376,
    21099865705624,31161766120601,2492523875555,33074435853464,10831773306020,143042548916,77594724666521,703233789351,27389749520157780125209857512,0,0,891222494675,
    10453866515629,16731900742824,1807594032392,33280543952036,46027537124516,8083094899916,178056598079,0,3651242298581,0,6895368670412,10383972633788,
    4294933744856,0,1770600271121,78523561675949,13505574997180,1731509357912,0,2052004515080,7214286769361,2388068928776,7083810360529,600204905993,
    1473308003676,3645017951463,14602301607116,38895139949756,2618252332286,87992907599036,82666644835516,142761542028476,12307950210257,0,104631879339200,164265726826,
    10899049942225,0,23948787977419,427567353521,25791328947404,35667153259724,2863350680849,93569536756937,46737062366412,19496651721941,0,15086214632515478412334009845509723539901986,
    0,0,2538778660158,89224153926865,48282747276501,1971037670709,0,98782754639061,5746440285734439382662778480,0,0,2746698698015,
    4358552947970,0,1400461331812,0,36866472545507,30163689540835,5803591339262,51821766773987,57660942585059,106053916167395,8469490961662,2181121969470,
    0,7363268447486,1008377793959,4045892750615,0,6397706112287,13447492275454,8233552973064,3864145169695,14769087981464219694483377470,0,34436158590198,
    12593162882312,11247948926216,17627736968446,16970657303806,20845355339006,14531182988546,26971092748206721738611887412,0,12262634949896,34742275673342,15217622781192,14631913393419,
    82492463779070,168823420357886,24611924217096,0] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB3329 : rowsRange 3329 3585 :=
  rowsChecked [17335226207499,11566397263121,0,0,36159363222795,58088090504456,113207855287560,10926758350684397384100744479,15823850704154,0,168922909248779,16699923369238,
    0,60767512562961,85146401246480,30805116062999,1279681065867367966268460724,0,0,23201681771807,111984997567766,18943423024415,16411451708338496569748753725,0,
    0,684191649401,1707601825169,0,74687887445279,28434965204264,131449493486,6135109127486,0,15227588447541,45606814879014,8636340374846,
    13946497011006,71172272164136,8528529984830,0,14498886847806,0,10757232135486,18619941522741,28212532874549,11098732367166,13011133664574,14671859944766,
    46463593745716,95820569382196,26478204947773,12242418404676,148197259349301,0,0,7665593879893,48549001694525,58305187679549,59276588485949,77658612305214,
    117394391436606,35201116852749794545594535253,0,0,73956551822660,71784841874756,4956090273131,18556279516287742814418111944,0,0,6051961245034,583478021836,
    2111462968743,16035998600534,0,40031024581971,31607016656211,26537344634197,49779006508371,39582166945109,7262487711083,572153401036,11962171788644,125059481996629,
    0,4013822820492696816642428345,0,0,18652639437631754260927483288,0,12793398955370,27953368870406993498771295609,21466820379303810200995106338,0,26286860799335,28644126756199,
    29588566576487,66455726984548,27278679477611,2243264777672,1668074704379,0,718725322378671441733226161,19291869023601,0,128668428930411,633977442018,0,
    0,56328009551217,85345999785329,117797782818161,5483565944249,25124988259705,0,3258823216569,6936758062481,28267058826626,93961821621625,99310314196345,
    14063098662290,2025530068447,0,6383109934493,5736029490595,111998218014079,0,985795661402,0,5123946319285,7949263048099,0,
    16688296758680,15840627920274,11141849812387,27252574129554,4697385602489,10177646431651,25336699948434,46179287043473,34966050180498,23772778204568,77120852200849,89971092360593,
    90009948392850,18748781989553165235440850014,0,0,48585525693848,66267486621080,24693142719904,9053735662231004254448915586,0,0,65220504456605,17685618363815,
    0,736788221707,0,7892136627641,292611428740,0,45514791849383,1038677446348,0,30653634579884,38852945380979920872828571058,53894507924908,
    0,3696708554231,528230649696,0,5202279140831,0,58797431197106,80347781926322,120649221672370,36272861089209,94773989871029,0,
    333531058778,393425719336,0,99386533088697,431275118569,13434708037075,0,37218039107009,49616519171521,59561868266945,1003764059808,6116446965458999431326076752,
    0,7739581402591,0,43689984396744,65925147528648,11734320418271,121134485867976,3492664053273,8270345407976,0,7609994186231,76835723414990,
    12160277155295,14673738993119,20140567422038805642521611867,0,9199115308535,15494530731487,1636785196721,370189275263,0,23231830429151,13701633543656,21903578238440,
    15967815994856,5617666231817,41245359476191,50714017533407,71067028688351,8236119887351,188107538304479,24972802133480,0,32977899752936,3499643375138,0,
    51016259079656,11904038735351,97307936689640,1625645125241,6941740895753,0,5751330311702,11662993788599015625596086721,0,0,16698866404859,37272699276791,
    37272699276791,23725332237819,53972622642679,27870478994939,1402491375281,47196472872443,1819069648496,2887962857036,0,98723900165627,208087222849019,1430677098164,
    0,31709491891721,7753439383082,1742833979060] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB3585 : rowsRange 3585 3841 :=
  rowsChecked [66986692316676,29771471785481,8882025926174,46099360386569,13068092313110,0,80561389440521,118171713408521,9947630800418,9433660788258,0,26850927578643,
    301671125930,0,19969232342553,2355168808560,37315212742166,42814498934294,5669239393849,4723608391238,0,665367613384,0,0,
    9386349039161,25200888385058,0,46813298036258,41701632642594,67587031436834,287746036262,0,9768617905721,546333265928,98422614920741,0,
    2126512131749,49843766562346,0,1398565506821,0,1661177468766799830211104983,2859575807609,0,18061612551737,7491849031250,20282899172921,1742833979060,
    6399014735450,37424734408249,4085419871876,22721954057792,15029717962310,15019970399820,101451724492345,3139335884429,1160748470021,672011391184,0,9707649502802,
    1233729359616,72800584863296,36410920799814,14936269369828317794607828892,15486527999570,0,59714071170630,75760958180934,7455559913060,52533003105933459150218465764,0,0,
    55839624793676,40928874073682,31446710357586,4359106596493,1863327944396,0,72913545858641,20101252255323,136707533966930,4860018785791259422429810462,0,0,
    14960008629860,3746369113756,1293171035922,83043746319962,71553668615771,14056807206512,12792140708086890604791860877,0,0,1102011437021,13074736090745,53521416195684,
    1296694251300,17434866093680,142372562275940,1731962343149,6189467307661,0,24155902709360,12438393065092,35211265969776,22964703596156,7289213816461,23070500720249,
    80866432781936,113243674644080,3969405423273,24196369354361,731956383688,0,48709643538041,46962128719481,517342236836,3901038268081,12419938127501,67525022846588,
    186461987845,1927182028555,0,47438263559467633397284737239,2053178920760,0,15783098846861,22105341038221,65105748299396,81766110989956,32081493102221,436425724623,
    30989178900109,0,41622662286989,6197335821998,1748253019922,7681700007593,9680218754740,135351045721741,12005440229024,574535766108,0,21956359360154,
    4802387864580504188307148850541962784149602,0,0,58534884544154,14340174384805,52093691891356,27323038437029,11860451528366,150514025107098,27660193369765,33179712884389,0,
    5961716600524,0,12494932283075,1714601560775836662845411605,0,0,13291229286068,57831248105129,18733439389361,4845025103586,0,119282130226857,
    27087486324401,1238762524616,0,41062705925809,63288356376241,45956418506420,39335441206964,0,82607672921780,6373832134363,0,8231741034201,
    10799963705036,0,35924616416958,12380729773772,22776010247876,0,8462192873186,0,238927453621949,7153872015104,0,0,
    34489141038796,111384792665796,26826617392844,7926160821986,0,0,42030533185228,51193174822604,59112305987276,77246328999628,41356005215955,0,
    4767011049216,0,7315201724171,12912970174178,0,2128525397925,1082214322196,0,0,68762745179865,57036763041499,122451614764761,
    27360971722466,138736671133403,0,4543018438418,0,55864958389986,5991831703307,97415830965986,7349930561291,397217370626,4992295505687,0,
    10300724088572,14911186931459,1386569797544,2776981573469,53434996756205,83969294995181,22997265010652731240645398266,1080117170141,0,13009304948480,0,192451450499,
    29836449943290,0,36485847846650,15604169838341,48263705136892,11276956733195,3233741279044,29641649688320,36519788154624,31464678756101,578964951444,0,
    71639098199808,0,55061413629701,294876353351] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB3841 : rowsRange 3841 4097 :=
  rowsChecked [570089804014,0,33122838122251,128257118703365,0,67936148524811,0,156962616512265,1743723171770,24186568550070103924465995556,0,7301746396984,
    0,17266255073054,3881677360976,1590329085875,1718154694655,11752695837246123958140407671,88363096870677,0,434848666084,133522312400663,0,172486563896,
    0,20327576899366,31168711888676,27654908546852,124832888917790,2921349517175,1399807021021,0,62792941965092,7028244221776,62094154141478,828257603699,
    5918330720080,0,9066263888721816059602014065,0,0,7282335158109,273552511991,3377354248059,6037885161339,1825713426365,36971011379000,6895184121696,
    5213100445553,25514672656196,10428449034064,49973035011896,20928150900548,1764107489273,1945066541021,0,23945445421424376450287406916,0,30328441802564,12888257335138,
    46527481384772,53231354908484,58482405412676,23142676303696,9629450899299,2051870298050,18281612185424,196679309158,1883343163351,0,37471408623440,6695770132334,
    0,459678945750,42367570677584,0,12719159775086,13920475549536,151688866434896,2433635848146,45953398607702,0,28104118505315,14814449504101,
    3696943435685,15590156675249836732824162176,37088015683427,0,33633201033056,5171761385357,9166030638967,146233653989213,14584450649969,102223409319776,0,1215643521151,
    18562898988910,0,20153479729019,0,0,49522449321838,0,16570285821815,44840112885614,9495669378951,1019870187647,128413700460398,
    5716148490178,2982485692409,20479997906811,0,15985180413831,596933349951,0,33119667228539,103293879586679,25107086970752,19596627152781,12284717316093856963455094707,
    0,159750721376123,3108566470649,495112426031,0,3936488525762,32008998752135,0,1288574079068,0,27200665423757,83088474378119,
    5139448467406,6199751741378,265190490771335,0,0,6416010055603,16163086012316,136076475764621,42043795540392520585742127217,3971754233821,0,1907720458353,
    11698517839784,13751998746536,28424982761372,53064287391644,15729143320488,52258175717276,44439875620764,16357215178664,71444113395612,100968691666844,16419039219635,6539574251479,
    11733749993395,0,4361488961501,14878622355379,63536759836581,12019952521146,9307076693960,21163031924659,19804453673036102710922842035,0,0,30868382945203,
    13383017435074,0,37498436718515,19185753132986,15730082844610,53721820041139,10602797862856,3074139623516,98573022662579,163896136568755,19257039523778,9238709538781,
    0,77657454677946,27331947139010,8980105531351,19063094906824,3039863771161,40419517796290,0,8718699728861,17631352227764889304787062876,0,109207244246978,
    12461864390621,54475049930696,164383169246,0,82958484508616,43083739697100,12733403631581,9283913173359370166226393049,20542610477021,0,15712869421021,29678587116225905322975301597,
    0,0,348479559200,0,24248328392669,27658096218077,488804192866,0,31425118080989,152884645728215,48648557694941,10954414755827,
    0,93624163373021,96211612733405,0,28081642215408678207236345918,7596891181064,0,32874216558569,9300885901320,20626513334256,50266518851561,22287591935984,
    18442623127541,20633794646009,692647367513,24795936722931,9300885901320,43670506049520,0,57329760342000,6907599261731,116985396465648,11505546301448,342255211523,
    1224921321710,0,62275331297273,159285170409461,0,83300471279609,0,176071781650425,1572209692910,1472385257666,0,21314630848526,
    1786119196832,296889619721,3229379203164,343597388806] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB4097 : rowsRange 4097 4353 :=
  rowsChecked [0,44340269289480,48717847597064,446542386039,12841868333096,23231880761364,23115362996246,206544317636,62932276744206,0,32951207202836,32682838855700,
    42080025972756,13332303509193032938559639716,0,0,100014252625940,16682173075491,146716761831,621528748646,0,0,2549985841316,0,
    4217943101574,2311665488036,0,947291951469,41500540932131,56816310423587,59206963040291,44856403562536,40796904493096,1089831178554,434664117174,22250111635506,
    0,619884581423,44230748947589202653785100380,0,5835283501148,0,5919941333084,61140017090609,69813368000561,6739810324572,6604015538268,3823376535679,
    0,46455195806927272476692975675,0,0,208775682728,0,59051404693563,91443897045051,99896677896251,7318557167714,4949916258431,99766033715262,
    0,40866587509903638508513267780,1744176156910,0,10588923105372,100844724817988,15274329772130,2444792697035,3097164159771256813451743665,0,13709434949724,15274329772130,
    16998440374364,17142455996508,23601751265372,22078883369052,20706842644572,63227773849685,34767693156440,23766160232699504898426802303,3200589500634,0,2998340161739,652633707085,
    2267742736602,3718133059832,0,912412119680,3925952434351,0,5689237835930,7028244222086,13370031870071,0,13083963560054,122918071701602,
    18221969182835,12395220338276473922352322151,0,0,16435480891511,11487124918399,31583763435633,17189314760831,164433502509,38604709564531,6316806377626,15263172923519,
    5704186335404,16658819190918,19365604888703,156468594610289,2493513732359,225334794236,0,8915999789210,0,1513824981320,10113540690074,0,
    0,52552884293759,66496009080959,3327173595351,3612033945817,2740390465774,0,11483819806874,0,13741043224730,65241224319113,10239319478436,
    16662476624036,1167576797591,18524714045594,0,355022674829,1286627922305,0,2157046665551,30093342675098,37019363315866,35151857848474,18374457299108,
    32344526295194,1209972822521,47588925509786,5655263973584,64124130168986,67310123487386,99723453141146,40462098370720,183683386445978,46709027639456,11617191839061125286487658830,0,
    116763383566496,148210731454624,9638342824126,1642070020461,78049873760420,0,191019358359716,10905153765687564244380291787,10557549711554,0,45707411067055,1168549876257,
    0,106271348887724,162987616768172,167033969987,644496757451,0,0,788277498515,0,31912781418686,46934765080766,30971076284606,
    42402903494846,45771399368894,8658805068000,8400352055546,9840894152922,933786292799,0,10392579346656,168145000075454,6092957813948153593805673481,83159291007170,0,
    1223109382703,4678830002483,10967870083316,0,38067435999440,2857931641197,53236639731920,13528828219630,18458209161433,9521992831211,216358984334,0,
    0,12949762609390,17973783826656,11001088970996,9155427438836,0,42363376373978,25944135831776,68580628500698,168534567030999,21628113129710,117756762525914,
    0,703849845732647975906188883,0,0,28988697219310,24802832158955,9781049823506,6091488366869,41882373591275,0,41901751275755,31273972142318,
    0,978782786138,59200772247790,26215842844916,8641776193841,186588227178731,460115153966,126054253465838,0,18543772963079,25742839262091212111535411474,0,
    108310485274868,800625529547,42202432540922,0,20849717416199,0,119282583212282,78757285073149,7752231424319,0,32473559863559,0,
    16358892900626,31888957772048,0,82092226515204] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB4353 : rowsRange 4353 4609 :=
  rowsChecked [47197093630215,57920385454343,0,112485378035975,144225589006599,0,927461282432,36204410048786,0,70253501485328,16910863307047,71133147697426,
    30534449238296,1391552631298,0,1685288128982,464242349131,0,55037589983512,0,97927871598872,761954046901,0,24140932439921268489493418298,
    3569252045228,0,11386126078271,1006481969895,12007554158906,0,37874565124391,49053106704679,13272254255426,69803033235751,81762084458791,102331337150759,
    2577483698601,1399203041830,0,14382905954623,0,22094939164985,21339545014586,17481322205503,1991522652639,24983975760191,3227516932568,22426675056959,
    689291924289,418507658465,0,260197849139,0,47029237584191,18737767911761,2779145834929,5548393107841,15350223172498585661191754062,0,0,
    124259913437503,10719886053726,85562123882819,87340055793987,0,187305637712195,10009790386550,0,0,41272555344206,43850542354766,17112264931739219482749440385,
    3488822071780,0,92657124643150,11977321615730,2329432560100,5574817223081,52285183363726071403812755960,0,0,2157046665713,0,3943987941809,
    8521735213466,19620534686061,47831758934366,9883223069079,157260663755099,71536522301790,90577672606046,30447878803821,0,28258200457581,10043361595781,0,
    29011749114221,13498092360059,10381003067781,18421114737014,12769575309697,6501825515930,33960927170930,78435011531117,299221653303,56426357592432,12888022454661,319706633946,
    282243110849,31512477045115,0,389566961066,3366935597528,0,7030475592105,0,193728174100854,85277850734971,7922453057969,0,
    1201768764069,49179187483009,51434162753921,13354045053912468886814463832,0,89788388479361,14739975442839,11003337118129,3684125643242,16616322503063,0,3583445570020,
    2031385317996,0,0,32286376464794,46436062335379,10816355045801,29823095280023,52186117575059,12105751204265,29730787037594,47092387025303,85525700546964,
    17933652726193,19504151138729,3396966814201,3548733510164,0,0,16697876550065,35435829006760,0,377923575124,0,0,
    28561029206441,40887518237096,9724426719704,35240139559340,45546853110185,39612365935025,30599159264003979428438741720,0,59179700064684,99645824962985,83239385436588,631846736944,
    35158755960322408497467625927,0,0,4846988038649,344016819896,0,7398349607396,4634471043586,32904667206081,37616212775361,0,195178681864629,
    32781606326721,40691812012481,0,1737498825353,11490396475864,27093878444487,12799975625174,8370958373378,14956049207766,24317735735763,48052463210951,48052463210951,
    1143870591751,6024580829698,0,14991885341156,14103665971684,16325674013156,92758811349450,18783922033124,0,5484533148204534698545779247,10215915262466,0,
    33077304758744,13013834797546,12969459061226,17211511017956,19514922111460,28399766606303,111858245702102,164533486227926,0,1149155414881,33074435854820,0,
    31591212519908,0,106364797981151,106917741466079,56090024743396,208118931788255,88662553399780,8776681787924,0,162427123536356,5535977968166,0,
    94753605554666,0,108503557476842,141139252351466,78496164483566,78513277243886,31625891025401,0,214587068649966,7162797494831,47272289112569,0,
    3467934437990,3005554365056,0,92706852311545,89532200391161,100226920616441,21066495824396,223292061389305,0,23034933023252,0,36682392932876,
    39188984394753470082093945404,0,100166623302146,174101800948226] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB4609 : rowsRange 4609 4865 :=
  rowsChecked [83998990668293,3737812734566,14309975396911,0,15557696950831,3018640593536,0,46349458346516,6894680805951,43274043658772,14576510149337875704266625958,8292726215266,
    0,0,2652276527783,801682494473,97577596883476,136932382216724,10159996801613,7064902439546,4741140583059,0,14819147125311,18265606722095,
    11530980561471,17542676484655,71479832089121,36007848186406,140338979148320,103224103146017,48233506148902,0,6553728833812804753525052189,0,0,14812788560446,
    219505628287526,9468825834061,66013982888495,0,59592151142959,5411742683759,31271489114686,11538630971981,6592791581309,228463956988463,8443519832669,4135986401977,
    0,220778314338867,4741140583059,2110657663719,0,1642321679273,0,495498302918,26490150326861,139227236930108,48472396927554,986651301089,
    10103826682466,0,33686486816121339439682163367,0,0,8136345784943,22355891982941,0,68651294134861,968028591227,31555762262618,86927973814861,
    89198098911821,16450278396518,30076112474714,80486277845584,16257055199846,184339593695824,0,35475607786077,3696993768128,0,26624619713126,6060668621459,
    93291571843674,72853550535261,29692736311910,277428050336,0,33643485979650165461223477952,32013528601190,0,57174420099686,22566278271598,0,56747859382886,
    28019561337455,447330916079,39244072489583,0,6874028053150,4115089165945409695171745536,0,0,67857278833262,13651956208265,9886997942936,29414436259036142001138438787,
    0,0,13751196306151400310176750564,0,0,23751555027593,58541142446717,56186225300093,52465508553344,8944487502521,73315444068989,79679109206653,
    44776695009923,793981752456,8309665113736509694918267644,0,0,249577872176,0,21598618784403,32826049172108,0,24888345629331,1452470703014,
    0,120860631372425,53093194535571,29558199816856,10241354088627408306371039951,65112864596999865887361077907,0,68897080349331,18492099138209,0,31162739200670,112855063990931,
    611378533734,246030255788691,27563179190820141846212121280,3210337063721,0,146109099938456,244367298138776,9663978410688,7906900579032,0,42171981894311,35546457969319,
    76337943417509,27563179190820147466847916736,3278687441753,0,4715253338876,6277044376304,0,119678441624231,1924917105530,51294276001021150241862193849,0,13219708015311,
    0,27596087628473,26392758588089,19780069233344,21093490365131,13720491135695,4734933013250,13562869191374,1433378231246,1440424662241,1480757089230,30859272917696,
    17172487213771,28400236368591,65210287133376,63732885492416,2010497684364,7157495894768,0,6278973756155,119525668295360,62734557254342,23754021278415,3051490382671,
    28275044782799,0,57795160314571,59679493329611,564318443111,1370832770141,47831758934735,0,2657242583914,2017225348055,0,133722129044175,
    0,16480048448273153245965197165,10346941243555307150083363880,0,0,34019966194406,108710051451608,14153007764208,10109296055036,857584178381,0,19668785959664,
    1699750089683,0,111803635864286,33903230325479,15487735960322,486455383718,21419889813351418764959159042,0,19912609947012452398974112519,2807499330426,40906174501616,4940135142209,
    73408440177388,7387024986909,31646095148437226892652712700,0,0,16379931529986,16224960385799,568898623835,22855947784609217841423454978,0,29521860367100,18790498702087,
    2622631187366,0,28039509447426,41860462547714,41542718853890,38681230447362,48850823811842,45146481627911,65382807245570,198115114095356,61052540687106,8377856308016420930271057907,
    0,0,5225079378765,69447691801351] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB4865 : rowsRange 4865 5121 :=
  rowsChecked [60475035357959,14413182334506228607946331002,2576057635750,0,17564738523933,2042391172051,0,245199019324,0,5152132043609,328816662915,0,
    10981660955447,29115398755101,24323607761701,7372512695111,37263538918173,61904890368794,45799685755677,6849311280108208442707023859,0,0,120882357867290,160471319581466,
    42532054504229,3856259879820,8197414851407,0,12561151955801,38146037257001,0,19802304829436425515833496525,0,16022425834319,16686551929679,73590959510316,
    10752098308941,8543126164313,0,24273695544125,2880480220091,53972740084532,0,2570068169678,25048903586621,0,105181467382580,28331433005889,
    139044046508852,44549900604221,9646815318881,0,2886956225629,0,742777689623,32601502913351,0,36947204510535,198949277274941,21228882498383,
    2065862497338,14881944245081,0,71193042359111,50133498910554223506318433522,0,0,6228876989324,21929683587929,60615494210381,169718326715,1573249881199,
    0,99200205329231,91056829895503,124911926383439,33576326271833,19150940410724,0,17263587496826,0,21685491209061,1909079413871,415068330026,
    895903340331,12162978288506,304556808857,0,13082956927866,1219888157895,0,54886712480612,35984947286894,26703892058990,40687986807658,96011997418340,
    5332099608136125500591445431,416175626306,0,3377186477096,4571609760256741572861760822,0,0,174432312103786,24317484077946,18569313113959657763967605786,18288762371453858790716216326,0,
    33895697355642,9764574598043,582488168114,0,51205908730746,9002201125819,584753092304,817234974566,108336942945146,133825308922746,417937236079,49056482309449813714637165452,
    0,11461321561001,36584145556364,0,17925717103530,2654071690414,33741833507724,11307591930790,47956227744398615514177344422,227398393575,14785609470902,2798271861796,
    553329367016,519808489289,14434848215974,23066339971995,13413770073002,174283632415628,1091240465714,419698841714,0,0,9662602679266,14083482981307,
    53536918344603,17456022164411,10660746367931,24803285144486,14785609470902,12030455059385,30584781012053219211760112550,8928683365322,34665150813094,4630763279351,33257575945130,0,
    0,8035883815891,65128833749926,33353608729519,108658964829094,38895139951535,135816227591078,6494728754167,44526278284214,1731794572553,32830713238463,0,
    33188067939259,422215424176,0,0,49359139902393,54297681204155,591799523090,269626645746,0,7133085045761,9662602679266,107841276875705,
    1777260827856,97770081883067,0,0,66333018428351,14008438494184,0,123989380830143,0,13763189150711,1441582290185,21293290230745,
    0,43797945783251,16948528157666,3423642588271,25806982091744,91796201804749,70351916635085,17758314042344,79264376427470,214916145401,19295375463409,0,
    6208761107496,14627355887321181681273019832,0,0,3699728454731,19339180774376,7406805324816,14135123252230,0,42621527397344,16583774704625,4198585318239382359293039886,
    0,6052967879716,0,61827985138548701628081378310,7495976227864,0,9612069704744,26648074261495,77431448802280,0,246172098182,0,
    150104728146920,1851835553074,39745392481271,16160418436102,940530734651,0,16017845654534,19597684118534,7787044148264,20626915988486,215169355486193,63275018490871,
    7199942251568,1456396571969,0,22974316942349,38129243264001,45163174958086,238169366852,42848195383123197799587386374,0,75777315968003,45163174958086,95508714492931,
    76483972305923,7986256811104,2261753271566,71890706109446] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB5121 : rowsRange 5121 5377 :=
  rowsChecked [195764676465667,2835483727143,0,85372977550345,0,5164530406496,16357030630436,0,2382381454606,1148064896426,0,25092138472488,
    17273452500008,12714881586251,0,1520620912850197627638127863,0,0,90291855954968,23076909618216,23051240477736,71302916346910,55993639638047,6563850884190,
    2099668587794,0,106793623622687,2643099391286,58798370722856,604835420465,76473754981416,0,0,29106020291635,107931370525736,1297633777196,
    136801503155240,0,13869992907851,432785070896,85238894040110,0,177864678839342,27230411428928,2951196185808,8232932217986,0,0,
    6503452906626,0,18827609904203,310395280455,0,1670608065981,2382381454606,54605861884992,40383950099531,35707972228171,2346192999694,0,
    38610011165771,42842097456203,11378559554696,1031127701095,10488819917815424164242134785,0,87102020654155,63510335722571,4378685609134,88949359907915,203188874661,144873357317195,
    220990009250891,3654413194465,14728197837930,587856877712,0,28038838359134,3367321474273,7390730302979883977765033575,0,495615744191,5847967077550,261909131116,
    13145200399496,85297631073373,22103898199151,127990209975389,66088977044576,23381617415279,30714435212394,34669127013485,39448033105002,20904830571656,0,0,
    1312750048772,0,51423593108591,57686913717359,36339047208059,13506497746079,438069893530,92242492527727,116412320322669,6800610956462,6103047869681,0,
    4666571948085765716314169056,0,0,2595938637095,0,28262965187714,11003337118903,6354722886851,14287728809123,966552196739,774352410395,0,
    50436270724226,57966841566338,5717020906701,439831501216,0,119578768184450,205511064556673,220284854825,733768324961,1497198761788,0,0,
    65472649237649,17811363599523,50795705799824,16844140319924,7496076891377,0,385691425499,108826585994385,11023738213562,11667630986448,213912758785169,9097294386375,
    26233219612314158982351557806,0,0,32715202106531,4158652421390,59856258077859,252463554542,44254537716899,17252514534580,4158283322674,24355836794030,35845797057710,
    5196826547449,124719894369443,35988487279790,6208912102641,0,4223664133426,1506610779700,842988001042,0,25441976980666,78097604940974,48000890049716,
    19304284165328,1776086422988,1923105166790,62765058233524,10964430755065,30467608810691,2451000268316,0,28351817323715,800004774392,4119494399310,0,
    5766681466121,0,38629137192131,17256047488247527361157797170,0,6157154391305,18428832257249,0,4720252949814,92391893636291,148252926153923,151579797755075,
    12747798484209,1664757044594958673830221583,0,1337664214617,0,26674615817441,803041449845,3391910763954275313099216337,0,9161802781961,215925672383693,24830548120801,
    11166260663561,6105363125558,0,339621190829,34480886650081,0,804853389242,38495540221153,0,5518093456690,0,19400769934592,
    24523424404721,28630956643569,2000263583276,4031162357105,7975737496874,38452204672241,26513202222321,5230464865601,0,458152221176,0,60390226531569,
    6257666692406,51039948510449,137406841885931,20780511401216,72575199745265,5718312752449,71138133738884954993966717032,0,0,9293973689650,237469329003761,47379831067904,
    8257460507958,23837001389321,0,10170113463606,12690168747314,0,4482620462438,0,35276797777161,904895928142,0,2072707601909,
    43445204817161,59782102783241,47583439361289,25888133485847] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB5377 : rowsRange 5377 5633 :=
  rowsChecked [328313347430,0,83322969527561,130673474016521,124120964535561,2065040414206,12118686438706,78737169192206,2078093088260,9306405606721,0,45067058287895,
    15486880322866,12209031746870,14017800181046,0,18356639896879,2230698644996,18476395664690,0,1545785579111,38432592106794,21036183874133384565215991090,3093483754961,
    0,3208575456695,3339857171916,20251777439030,34485735265586,24968154846514,20474796971329,41885393491250,2274722059799,44532066424118,9652184028533,184210392356135,
    3178779121156,53616090027314,62418726163762,48846595953970,0,6889479869813,30936058168364099499727000910,0,7367529862517,32835696072001,1466966218511,96905635829045,
    0,819332126681,5170670867871,0,30101680952651,11054687500736082662075144053,0,0,2878466954756,212701553963,0,5927491081661,
    136905186350401,13351828591982,11203254424942,37068839327054,3835858785734,2041954965111,0,3562356610583,21749969710164819929789896034,0,0,6306152846745,
    14480499021176,30317872158045,4763387172279,7495036704153,0,5764131329463,6863324190122,0,52239100024162,64094686156125,60727582791004,16503629944181,
    17238069351797,30495693870449,21173953893749,101488718255453,21181704967541,22493398046069,77271410939234,32361890714997,38562662695617756353125163026,0,0,23662753224061,
    53747489183086,3193123640836,8725427393951,0,15083136619913,1751893677725,954472601776,0,5337553835468,129277592868206,27477791479177,61312436540789,
    9004264723882,5006572918268,20753313761318833575767840153,0,890098423940,9240638920106,0,56405419627901,30907633982318195412526175668,8299772646836,0,1353350911756,
    645486614993,0,17145207461300,9049059890615,215302022578,3743248553495,0,16671284663711,11549234173373,11097457300916,2309970990708,26666764080537,
    3081890698811,6686039348759,8782805472710,30338541688217,36629964133785,3422703064620,0,86426737710483,43063154054553,32487820498346,146690329810323,14963179525556,
    10171321423308,17625388160436,17514390099380,1485874140943,0,23966806709684,11074304742854,18943423026615,27176556565949,0,0,21441365939636,
    26858913535415,16043045033414,4178382427751,0,0,175777744164261,16449875744198,31319874606518,13697625495923524775501110175,2770992109159,0,422970399686,
    0,13309210780520987065942284950,28647398315453,0,34728182814141,77537665357239,509792492231,20645723248076,4751743784507,20488235521484,8563527259665,28432851277260,
    84580505753021,0,3077964830311,0,0,203808881776061,76245081527750,6378210989591,48797513987805744393843905996,280095629501,0,85792793826758,
    135871021979078,12257266243065,69978187371980,10647542699524,77317061744076,36202233050710001637042165409,119393547720140,0,4397207656027,11958849902084,16752889042436,280833830579,
    0,0,10626520847876,11302223222276,14445283644921,37770835255358127092711560730,0,0,1245842512004,0,3504693319284,1519948666697,
    127322644551134,46012437632486,8881925264919,30166659110389,31647785293301,329856851611,32855255898212119380569888315,0,6208844994107,4405864699495,24268259726844,7776038295099,
    31174500029945,19282557670916,4797109376615,0,54230069024249,4988772292199,54796249732597,81450196014581,70149415638521,25176645309956,78855784109561,8841341179451,
    158118633805301,35692285531652,4381269300849,13670511810112,0,50646120142340,0,64547570324996,50304619910660,41621655655947,0,4890608801399,
    1794155485006,0,850286090447,0] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB5633 : rowsRange 5633 5889 :=
  rowsChecked [6255720535655,9893692053051,7839657498191,79073619482123,20898790774316,0,9638493820480,208626291578379,0,16182631470651,11645870937659,1222706730983,
    0,2310608525057,42913820055068,78306581943831,59997522236956,122575917159959,0,134165232096794,77134441747996,17480332351035,25122018694715,6915669104231,
    0,9625608918614,18322213049915,0,14854026958427,0,67254339245612,855268923674,576532258805,0,1588970133396,1363081697492,
    21124947646016,27298963134011,46434602718779,15284060558951,25638438180419,81873132852788,12865373214321,3332642969474,0,0,52883798103611,7102298855069,
    25694490859081,61879825208891,48478285731392,80396939171387,9160544491121,0,164994020808251,183493434807867,4694869022386,20717110302311,6660690330568240208552138508,135520562714176,
    0,6049964758706,3944323487471,286638743921,14622400714343,0,50201372923471,1051814009263,0,96188661503567,17769940653671,88613480044111,
    670014905451,28249437659940042778974623909,0,22416642283109,31998697543271,38482152003175,28588980049511,824180742470,0,35946208695911,37782810531431,37513284556391,
    4316526024431,6044210173673,44036668790375,0,1608951797736,49454853920359,0,20645219931775,0,15209150289539,74560397383271,87511888041575,
    122538034206311,39923314857591,149847130773095,18966307149443,1442840582411,1250473023614,0,51104725341815,0,196499384309357,3746369115922,55503409387127,
    149209529456241,7132072464946835684776220399,0,7035458426564,7180136663598399976955188975,0,0,212658594780791,11864612279986,0,9875253892786,51624349275779,
    0,62271153772163,3912866207506,3766501775132,12875020113586,148427576972931,171470797936259,483116719661,0,3971519354642,1666715752435,762910349788,
    0,27924904285862,8386309527248,5773476239087,7624087049940,54464071016537618849271387812,10488041707247,17335477868216,41016165930653,34031379887272145607725168959,484442119484,0,
    0,5408689231631,6424767764225,2941213742996,76598577469085,87250767451805,121726990030493,136299260417693,166609582823069,8251873695471,30127702415026,128616167904929,
    7500673849106,7284851742486,0,182438382802596,1126973925475133694031174304,5345908889366,0,979705534806,52028260751026,0,2071046658030,0,
    49347798505144,42923836053176,83832577463986,97675458385586,56586009581240,182052271953586,194124032513714,78837379503800,4385245501355,0,19677360581279668671977887471,0,
    196700710901432,19799446918868,420453817990,1463728216196,5983677978399,0,4132479965001,2915561379720,23630184931508614713678239450,17938434234095,28277007718106,38263209334484,
    22507893561071,5426355640142,52824171878096,51564119070416,211241938116,0,7729028536082,1467519867135,101630217295568,2968694822804,129000617809616,13871989397266,
    101717324601044,4407877965665,10113976899356,0,443656707412,0,83951276267226,2647427913890,2338039273604,0,15310618892044,13871989397266,
    12330582677266,7799040319291074551618738080,0,0,2386777085934,16776024823555,23663524976396,51182487738095,46679415854831,58852124923631,10516932073244,0,
    0,27840447780608,22789750789906,11889190901532,20960799364876,426460061975,0,19195836241686,37263773800193,50919622317825,5917827405656,58611891967744,
    0,66323606411009,1166771493140,7984511981375,60393028327169,12551356196565031932710098850,2597096265704,17753280878364,25096349554450,25731232962326,128420042249984,56571094636300,
    2731381102568,24191839508252,46311843829516,24641049466652] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB5889 : rowsRange 5889 6145 :=
  rowsChecked [29286422926623250337981536117,0,0,7981937700093054733248370873,0,296637967346,2670093932564,0,5798054860661,119247250396943,101632314447634,109388287186706,
    10247104108366,0,104095511746326,2945508710501,0,720044563208,6085398239093,0,108170848507676,14574283659071,2167716976691,0,
    47085994907435,496102284541,0,15179221282769568355110098761,0,0,5028232304546,13407193405262,0,72515120535341,48835472660279,15765231114062,
    115021254235949,27387446171452,43848680085311,1094059039224,27357096187726,13432090793819,32256798234431,38368620582719,0,35192139945791,0,37143749597001,
    49435493013314,72045324932927,53588256626495,6278856316820,29073824814926,3050735409152,13543251249482936231149968475,87982237292351,0,153055169353535,169701455959871,213454354913087,
    7800334585765873604813133728,0,983602836975827328446772795,539236506766,0,102952379357001,369685962729,0,69785232611150,4132614182894,24548858664806,47443097950040,
    7701295798178,26829117200225,0,30315405907809,0,16783177689134093425191163784,45553664661345,0,9437318223764,8372472749503074231855880266,0,0,
    9936071301012,131741310261083,44604762101606,9643476653984,53370108360248837198741248017,0,28791615264629,1482703247665,0,1964024797391,1545668139263,13353590200226,
    1506023577974,0,0,6167824701394,39274137261941,24422408787845,1971037673657,0,22021337520005,2916047919236,0,16252089145236,
    7305068287961,11692176054226,32270488442760,27447793817480,704777296891,233523898226549,22259523655586,2988542269514,0,27707756779424,0,40408948152211,
    17050852399019,27870244116386,35498525441044426561530369952,27850765768595,59625823016840,42683435325331,136470992000901,149896036358021,173717921470341,33624191670176,4947684890641,0,
    6762209514817329831656400769684410361454536,0,0,10006317504488,69778890823571,0,19436119529387,4712384436241,2595938637986,3772340246629,3946437417011,218654117468051,
    45855033792418,47831758935970,15200040261566,3706108533156681384990875511,0,0,86143219537826,76703753836454,54556167772070,79864229009314,164954611128224,45525478938539,
    151304835962786,65086504834984,244416623155106,6226662397958,3957577488549,0,12831449683925,0,107084909647787,47147485553346480389853550561,0,0,
    235132693141,0,12504327526376,30350575100355278518450395093,0,23734224164825,12822993967073,23734224164825,4055908751461,25367838463961,82515599562686,5556966266984,
    24944045987794,13946497013736,94158769362878,32086777927637,0,373595054339,42877329610706,0,31909308536789,11319772190716,5366091880574,0,
    19260437219176344266406369267,0,0,37501909604309,714642300109,80889249798098,86377999898578,54733888821205,75865731897301,48936941262809,22755038730216,4803300169809,
    168430162417618,27476885510126,38765938612200,22535743739891,24381237499891,92826155096025,241944242510,0,48828627556328,6449044396098,0,59708786350056,
    57045973735405,36363793602542,0,77882118379495,70201257236456,76021105694695,42744554723310,123282724493288,37026829178867,4704180377714,0,228473972987879,
    48546132793331,5234340403301,95157819021294,19914078123151180328113019401,0,0,64810402191356,42961735784444,308264576005,888489650541088449197255482,0,0,
    59120996587516,56659527342086,5657780557931,1872488307035,0,12685437573194,2632194201876,0,11496436275251,2244724398419,34356657132663666156721150744,0,
    28852696721987962258851895635,0,54731489679377,41915300042894357964517284187] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB6145 : rowsRange 6145 6401 :=
  rowsChecked [8968596363338,0,5218737592511,31677687206868422990241994803,12206615828546,12896411064424,74823615125521,0,19718530406445,101855250094097,44440462825501,139886078203921,
    2995823581454,45144569026589,6882349553790,32437925058611,34479769675097072084558288962,12685437573194,0,4033460836559,142828718004251,0,5401273702616,39381981206579,
    27757283121203,26509276354611,9007989266536,5695613180111,0,26035957536824,0,43946155710515,103721950255146,18916378155082,981819464699,19875649034321,
    48631327496243,53271502788659,31885082237002,69818283726899,34324254562376,92478849947699,41205496813634,0,10314450646481941515491318901218479001575011,0,0,14856644204639,
    12571016960104,47638250526786,1766993172921,67459138721854,0,65340679657538,33595301304401,2600636258741,312056226939,0,51510012549194,161632269375554,
    145710758500418,0,3254075267348,0,1846752057781,10176893994102614635782871252,54670466143829409025692276817,0,140336143800394,33977788274783,590792892390,51834853005407,
    93970277341265,0,342808863488,0,194228504238161,40530968844383,9108820334804,13333340100740,217684389590,54834417899621,0,22466789382273,
    313465513718,0,55837678639211,133653661227103,137468716259423,63351791032421,23677869496446,25828550106043256814776097215,109650011756645,0,18665172899980,22986189833122131634974371186,
    0,155303333075048,11627046901921,3038152497484,0,6601247299796,0,33915326699646,43530822626701564970251853467,0,35555215677566,73522793683063,
    0,22558829189260,20071843196582679910994155702,61185751783553,0,408290337335,45465064183940,0,72788371052673,88807055562878,1898191002110,118263166015614,
    0,21268778719394,25509639493782,32279850129558,25585841608869,17565829044424,0,0,46416030341264,12014768363711,0,13794545768655,
    121457698936972,0,2319114574261,79452415465619,41503476947105,4556373104951,16581811771574,15343366221289304142905350348,18584055060671,0,30485627541680,274240383374,
    20717110302911,0,62362895468530568951245052065,1372376275678,0,1795229227935,20592791132351,0,91944948603041,100362161756325,105565598521506,166670064687266,
    21035239872703,0,53964744652958002472483297484,28357538355385,23377443309525394590965700815,1163818703654,0,0,42864797030591,5278464481591,0,11753698105611,
    98235683182771,46202540267711,134013733836979,14518298089697,69759412476089,46112933157055,1416819120818,0,2226823109112,0,11776028580077,6994891118874,
    0,78708815698111,29385676650701035463528945931,0,12393926515065382075856067331,241340263646,0,85524542920904,50047710402764,52517736028364,6058605025585,76001526683855,
    0,83053359667407,4093070285216,67828774344911,24654051809507,18433966086399,60178179299540,1596603767456,4796404734299,0,3726655887776,14376580946196,
    13526764624139,0,483519373289,15025003567364,0,15242922825995,11794466740494,12804455143691,63478760761141245525838802124,0,35729178630381,2565085338101,
    29074643146592111360517085501,0,15700034853131,5822365047131,155643625347299,13356761094449,34475165620479,23267314243844,8340759386423,80253695301869,0,3741335951776,
    0,21146170824971,21014301907211,35936981227786,28868303919371,32079509666569998499441547530,891876810401,0,40844272986924143815946148106,59206258399487,0,3015268375038,
    21315687815450,35436500097291,10882356615479,10110722119995,49910707656971,36680346114314,2752235182661,0,244293053681,73035096791300,56117170280714,14194866919729,
    0,8307490167141,8051151083867,22224694155569] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB6401 : rowsRange 6401 6657 :=
  rowsChecked [0,101951081552139,8081299741019,1826334186134,36038600825114,0,63164288866586,15835645090109,18815412869431,896087891405,23109779738464643304799610306,0,
    0,153570062113044,16895914809683,0,96153328687386,25593240361262,25018687822135,647197892129,27252658018609,0,31238723213629,29640894716221,
    10402092030326,1185796856960,323431179698,0,41888161732913,33869256464701,414531463644,44829694236977,35726846597429,539655937901,27362884327741,24574611691859,
    65671224367409,42864797030717,115851206334766,90814147467569,22869325125971,142927284148529,40224801429821,102158246615351,46775962480627407185248266740,0,93120846895415,0,
    21099865708883,5720544123317,0,103293879589181,19380603722075,25753194338651,0,29567326624091,0,34131987667291,6680391866150926350408495145,0,
    0,10298543053216,0,4415679371768,66917519857996,28813341759835,52119310702931,107060381358415,44472876407126,1917518355149,18780331710851,0,
    83766710114646,97934146279763,269173664759,23135223676858145756464290166,168093343029587,0,87509874776411,40982879934821,0,6798195038652,4894836660800,148913059273051,
    0,8379514755521,208618288847195,0,74522531207525,28460287271630439957697403254,0,15114342242706,0,42054860151158,49613012736374,204725488195940,
    112454843505000,42471203543414,43501643372918,15377459321269,545276305352,0,0,327340271297,0,0,70017362172278,101077676464502,
    5628672088568,101111247673718,128124494813558,1761255365574,196116612127094,5479505861189,42517961644434,2514149710595,1421248306084,0,19905093048736,0,
    95298344982915,3829986761285,0,1422976359327,33073429223834,0,39455213754770,8453686827509,43490050316693,23390308014517,10189390485984,1660273302359,
    0,4644789033640,1059883850879,16662476626361,95751514364306,15728237353401,18575297354165,10609340979710,55414322370976,127832202156437,987859262711,3088182155936,
    19792048167356,59199430072736,25371177130428,0,5536304455063436501643696722,988916228040,0,8508103645738062215427136150,0,3085481024153,178695151032736,0,
    167247184140707,7591119821381,7299951237641,1724093832095,33350253287868,0,49662841067955,2973576993458,0,112904556779951,119713824774575,2278111058679,
    42906219977153,23129992731088,20554790738396,3276422519449,103762400123321,331870119677,0,4523707865687,0,64713010452927,58692750509357114188191767004,970243185935,
    0,1214586559693,0,90202617944513,470533811584,11144529919588075124253797167,0,12219316181504,5755407178309,0,69083810765264,4003815496352,
    0,1659283446692,0,6971184913001,35533287856608,80418833439185,8081400404523,7012507196054,61902524783062,154059889711568,41760856218080,12962211305993,
    101555508353494,4003815496352,4923945130601,391664116766,14304640244258,0,0,101781497453020,24521260145144,19380645078607087643635227400,963700072586,0,
    133742563695072,9850792712747,22033484225033,777472974386,3887549389499,0,6777508731474,473553707476,7446399556171,0,18987765209613,40145965292024,
    778529939855,556097609837,0,6786719423076,1224166349966,279223216943,0,1892771961899,75138691242488,138181362063861,85503638510078,50906267654665,
    122204033391096,3410103376603,6875454118550,8857111763538,884461281238,12455421942326,0,334588028746,12827456707141,0,8592669284951,2789816146736,
    1451111750712,526217388291,22844209633841,0] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB6657 : rowsRange 6657 6913 :=
  rowsChecked [1005206904131,0,9849651862098,11254240385608,225037730716169,23636748540459,15763050076759,12856397404741,0,49573529162457418433829018407,0,28529068612145,
    70067694478687105294324996842,0,0,4914684107448,4590430853837,4864134355640,3661811948266,14598996499031,2128525400991,31260969802294,81021806582306,17538817727063,
    94877857618466,58318760450602,6282496973462,77154624739883,0,20077344725573,20508787612232,77154624739883,44106814331444,23906395388257040724800843728,19995555797579,0,
    7299347258006,6875454118550,87119032752694,11122472131229,17189314763351,9003006433984,11846103909682471853625449303,0,0,185608756533812,7551693363862,40199887264325,
    23698237037156,2812465388606,0,23158066136507261052633750275,72112349911621,0,562892382457,0,16797935868521,104427079866949,22127151422057,92339129293381,
    50602683931214,122587946424901,10418399484566,252044128204,5524787567453,0,43193462692439,25384095586916,54143213071907887941536455261,14834243180712144271688342148,0,11852935338635,
    12756036098738,0,1327581109450,1919883942907,0,46656330406500,981299372321,0,68518989011549,83254434601565,13352331028333017370256743090,0,
    11643824118440,19694606097023,20477783317134,10748004670139,0,7884201007821,7930304797376,16550438378134,15060588042902,566163939586,0,54864012909168,
    32361588726399,125428530420329,6883909835561,8774322363210482504395922289,31101686913668,0,26023726946966,15639636875944,15314242771616,16868584725149,0,23135797648032,
    1702317006039,39584566090382,2005548407915,9198041569997,14045197376178,0,19426741066397,50781294172804,76598577470084,27766258932374,16606776269480,8980222974758,
    2387817274363,0,73622970440331,19632194853554,15918071552690,56326734486158,12845692347289138943934601962,265549786869,0,73731519027854,47283815062166,14167587166928,
    3210957822894,0,67785757563542,49350029875865,72491246557846,9689345563361,6635456043784,42069506661032,0,79043470826141,26918647361869560671100738702,0,
    43860759681714,63876632681120,56584147311272,1649871428831,41551728220850,26759659526843,2526145420314,0,40785227553458,902019273643514081142906799,0,49955922254514,
    4686732073856,58130721413810,0,1523689987277,10923813116650,0,41859908901563,4691547134879,20743519697420107657544473347,8812299819779,80329796754098,24976526016120815886700387963,
    108214637042354,0,135508399233714,572774162801,192809873185458,4199924374511,57104660437694,2523108744184,46043693587149,39788325378765,40154572004045,0,
    25351799446235,48701489814221,50825804126928,678358540958947767102743057,0,0,64810989394637,80714833861325,0,13949118134154332223854520443898944785752082,0,0,
    79165223082701,0,11728431618824,4759545191327,3104053402577,8623673580336,4198840295624529339064786618,0,0,30194341518062,55953693088475,8798206958384,
    345275117628,0,0,13852611713816,1791152364929,0,20531722066691,147916240984795,42623758768874,22264389049091,156671783475934,70541364959978,
    1466496458021,961082826671,12500411056551912762289169282,50133497758174278237080788210,0,103284819892970,14425234873136,0,0,10967953972084,0,36152316795650,
    6385626520479,20535413054256,40553215433474,44032071834371,37796785953544,552222073388,28985744431896,0,179097971989235,25489488419909680703821847344,29009489169649323533513267992,0,
    13059988921136,64783021775624,25493483035416,309724200761,0,71235388054275,579065618898,20052419860715560720123567264,0,9980061162327,25144164621104,26095634094896,
    6125999102884,108575431072520,113752527608584,156242756508424] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB6913 : rowsRange 6913 7169 :=
  rowsChecked [38624389241624,5220230765476,27497370491696,0,0,12835811761027,2300256984224,20315715410774,1044935351919,0,78155234679581,5488011910052,
    12092614646615,36048029621031,7275590720385,71772359629597,7324194315167,191957942934296,0,6628577385375,9251342785393,159556005010205,50401743215408,35959882128176,
    48295665736496,0,19548453770997221317182233460,0,0,349351981262,0,21680541932375,67306684160816,85192840583984,24590533270341,6923621505956,
    83208683133744,18201937189718,1049465200346,0,0,11084287187876,0,99384301722422,18922736720732,0,2609779842286,13465158687652,
    66666113276741,0,7360131111854,272596221194,4868513209322,12795620635429688998566567012,0,0,81428737956677,8381058259871,114267286149959,2456519974265,
    7416452225966,4715253341210,163466706950983,14060229761921,40771084360535,9013827738527,49680843021143,29436145572721,432785073514,80468376558423,0,18082584075139,
    0,603023483363,48695953333085,40450371099505,6449497381841,15227588451231,139157024283478,19826139470720,16775974493092,12223929916358,18082584075139,784167084086,
    18732013329319,1807912803651,587118682679,0,0,3862635224164,10220948429744,58125604363121,3172907097248,0,0,1829639298371,
    75841086167921,21506677906085392804908899231,5083630672922,70811847236465,69450057390964,17534841527204,15361154573682304810525665210,0,15967463676836,0,29075015998367,47702658259843,
    51236208384899,19586644712351,55821505403779,18735704316831,3604735859819,18976776133535,0,147516205046651,40207003623186236117111282641,0,115957976537987,121597235043201,
    24548858665887,109086649621379,354066382450,2006857031014,0,29302263389087,23391885073316,23999790717860,9942498875861569425377339765,0,0,10992423048261358554783423525,
    0,32269632805796,2602750188761,57353248447391,36480865016740,61567735438239,2130639330605,51436159245215,21892505279441,355022680471,0,32556774857646,
    29823095282608,76407065549727,76341030427551,72455259429796,12390527671268,78596139916196,123155435756447,47283815062446,16951095073745,44834811288494,126883819690916,23772778208209,
    16802549603281,14272293772271,2611189128434,9530129783803,0,1425140620841,1305737174959,0,5193471106253,0,43273389349823,23398512073700,
    0,330024627737,3814383951141,7488023829541,4880257260644,16151197193464339376499596469,16188503497706,0,49829673704401,0,7751677778981,13206269467650,
    24898975435205728220139756569,4097851792565,11307440938010,23606734101476,79171682311110,595423404731,3136517315801,0,552289182632,8446036417573,3550948105421,3456106503376,
    0,14662867360793,65612336339921,2408704908611,88576704388049,5368205810869,133967579716561,0,16682022083609,142843968494545,173909685050321,11625704725536,
    46683442387946,22740023122946,9800075189289,15013024635941,18256314940427029235363748935,33573558033403,0,358545893831,45122420616105864826401594439,0,0,1745837104616,
    10165667503160,99819418819556,22740023122946,21641954335781,15895673969726,2412798549374,54147139247096,7665593883731,14585188850750,7784628231251,6944509140068,2036519149271,
    3991232584951,0,1366051266279,25211525143568,19265545575461,29649426535598437731324140570,967273619430,0,9267818011808,26965532744741,16469521865765,81959300635650,
    0,73099806514178,26720400841754,5482978745504,29962362952730,26541991926810,25954856475674,9009952201826,8529435958379,0,0,1081627123616,
    0,33927137860634,10173166918763,38456147319833] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB7169 : rowsRange 7169 7425 :=
  rowsChecked [30672441842731,3248085802300,23141082471467,0,1323823013589,11419745344264268452238205784,0,36717373430821,80420762819610,39052929670181,65971452648474,1003864727576,
    15781387574372,44849508129827,13779781819490,1566924873539,2669338959254,0,83903863856165,66452220550185,3980411280631,6337358470361,6648206728397,73488064846885,
    9051475811456,603409362644,0,0,9779690871959,2214089203136,32771036683326,73259156511791,362387877600,0,1451715731129,3988179131663,
    0,61298796665911,0,15115197881451,10037875449049,18750636039268,0,887179190444,0,61665580162110,174901654723639,2461771242921,
    0,35958875804876763027378019476,3108784577898,0,53165705665607,64859458772039,17572539931755,1818063019615,0,0,89227324824647,48115293887579,
    22352788200558,42898639198295302573341547647,29575982971603939658454540952,0,34863658835044,47793607547995,40498689481826,18498440928404,35036766149738,24714030357611,46512214121579,23416728472046298790639967422,
    0,39247360826466,5402330668279,3038521597356,3688655494556,0,16412747766926,36257006623850,55826488237154,78654625291362,8526804397072590292765383927,16424072387726,
    0,6937445932279,55385784327275,30518695435406,2410818837989,118034744220772,7915507293431,221300035427426,0,86513056488554,119545901620331,21325703814286,
    133807273417835,41225377919447987901681378199,157631725444203,0,245956167605354,0,1308773851080,1829907734166,0,53977504816256,8142734122182119022124867885,0,
    0,3688655494556,51653759736974,0,7180807249385318084469857662,0,0,45090613501076,6721724489000,39305846201486,152406578961535,38910826650772,
    10639841959123,29385461603486,4036346518956,1753386852055,7557028519205,85218207734926,4528690699611,13817143985524800930074074435,0,0,55439051988128,6491507531029,
    38587093490846,13943225457911,155738634722446,44724299766950,27048328305837,14688536501453,13717186026719,38540603825318,184912032308372,278686348161,1980147703482,0,
    15555599801591,613542798341,0,0,29403060378629212429386521857,0,70692393458854,29103772146893,0,38825833274549,97353168067750,57625039346861,
    37487615417534,20554622966989,307710930866,0,4631400815989,0,33736095702221,119435071331501,37033707838669,8244474944813,1049666527376,0,
    51734693027006,2476803628600,26603279097055,10990821317889,9468825836821,36581444426957,0,31001510157523,37094307142861,54354891513029,37449564691661,63730872229061,
    20022114131186,2058413416086,0,52792110619853,59896556952781,50794699168976,34183091068121,486891595394,72540571573453,0,1308773851080,0,
    46808533310685,61382196206803,0,134844273138893,51035435441369,25594036904101750689601953033,0,253014677920973,4327347330476,0,22805873695991,0,
    3059241459206,26732883090679,0,13780150918460,16212159372565,0,371380464511,495447975539,0,43820846685426,8050731654526,2496583966303,
    0,36564080008439,0,60315114937586,51354971361819212072299273493,1522834350269,0,29970565481489543483447319970,0,74030891670770,3491808419354,1967464128218,
    102955533475058,1893208170272,1117245153433,0,3214262935096,145527349976306,178109961739506,18457772956965,621176432753,483183833141,51354971626530970090852064533,0,
    120618636811517,10959515032914,19022091394349,0,621847521416,7089514618238,0,4240089030120,0,76598577470735,13559782186307,90928282869001,
    19188940807473,12029448428921,0,27612680297768] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB7425 : rowsRange 7425 7681 :=
  rowsChecked [3290834148905,6639250614940570159912337154,0,20810307738947,19098327063868,155568178208015,22314670366019,40022216547621,2618940202625,18712784427107555953942208161,0,0,
    26202639179059,182449506098453,19271065279811,23233340382524,0,66294078512421,1373483573507,53902359665971,0,2332754452157,0,374853348584,
    8786572197875090436275576443,0,10208197746041,9804756032904,18965719948626,113586131180840,6823008542136,29398296173891,55585768742204,65694813134131,10804543888790,43578248142140,
    5883568332239,2628821982881,0,79153294482748,12845072784776,0,9629450902928,85523922165052,29480482615843061392511868605,531082782401,0,61627160337731,
    44009925909842,2549784518333,0,6238691663333,0,4624958365204,5969467678208,0,1110316163331,19918833589625,15942985719161,4646013771309,
    627820209542,0,25511350771070,8979249896936,2387062300409,71496508644690,11581060554191,6912733093334,0,14885266136456,114508274081106,31140173847925,
    7738994204111,6314491125221,1721090711696,220324524203346,19563307605377,5110323224198,41999714138580335118616894837,3410657025659,2555421662951,396110080796,28336063520136,0,
    10816084667811982457496937984,0,54257768209776,28628238736776,6428794297901,62397502987634,42903451737461,2070408275118712687345807981,0,4575381691960,13405163363756,37544238521736,
    47800150662521,66661147221362,74597978348921,1961055231859,7375650037293,6187370159750,39478366313857,0,73924255686009,2726649929440,26910570585506,0,
    149212952010101,70438738730369,10154745535973,10609524074190558830295785059,50955894660488,0,38417010866918365722683907469,0,747525645186,4935101980259,0,18377946963411,
    868774585008,5669239397944,0,10813838466533,2370301861751,10260743986661,23843577851357374466272277233,0,103727587401101,1691327930366,0,117216469065104,
    9243155504634,5857848860216,770678203236,1016447640081,3171078381361,0,46214921854370,19530189381056,5352603000419,33894220963256,0,17478352641494,
    14734039156624510354217508325,0,0,31397637004728,106476836232610,20713838747091,4956056723055,0,19523394608591,17927562599891,7012641414701,30815786376655,
    2671083790112,0,7012641414701,7067821678179,22010029678031,1654401278211,128951947107756,0,130986436205999,28596076813775,67970004950456,17807823609317,
    30957620960741,277763602145,0,28802587695038467233556733413,892111692524,0,4971760197306,13897306217995,0,33851405508054,86418617540032,108130750963136,
    36765356269010,50099300343247,166260281187776,10339563347501,1057149166051,0,67651372064207,62808611888591,26144405462522,757239653324,0,23128801549835,
    1066510852564,0,26628562361856,9844467703430,7882130297250582039957090826,0,12917969788461,141330697166291,105739829910998,51820290383333,95561260735964,52345819897317,
    19584228793876,19728219667582945361649479560,0,2944787291953,0,7226718690915,30452959466096997395276509619,0,0,24220830539270,1666162106686,0,
    96970647543269,36487257136634,143392533126629,2949786902366,0,0,37588261936640,9165325999699,15858311472557524937301040795,33496013741579,0,61746362457594,
    1155463652231,40701022707220,0,479761279196,2355269476271,0,15527497965101,29900466414966371529451905892,0,55934315404808,47443097951750,85357626400256,
    6910711186538790801203275547,0,0,100847946046976,322055451116,124163075350016,136300048948736,95066802626054,195330264014336,10377865731679,11201811586721,0,
    107219899129352,15329996578387,386479959316,46331355101438818269452574331] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB7681 : rowsRange 7681 7937 :=
  rowsChecked [0,0,9445841051291,108332211772948,104530628845076,53869613880256937616503479853,16022761381459,0,1934849220662,0,1161201459821,1297986101651,
    0,54314575863341,562204518651,34255199542840,0,6379620277949,22515795631691,15115533426275,407183043606,0,84137553698345,17616328466054,
    86025946799661,8810387218109,307778041391,0,15148416769665,9960733810310,7789627842236,88911158189613,491673104035,108058206281266,0,59117121052216,
    191383306509869,190294280642093,1542010708211,44427836200092029330365882087,0,30810991611801911575080607327,0,1052518654721,699861575370,725111284954,0,163459928956472,
    205714857401912,10849825595104,37345892278436402605919838046,0,14936841353140458172480233094,2021755199701,0,23865103228536,12330683342491,0,47620785446495,29305937600104,
    32785431535199,37395659497059,40785428880991,4547548290866,5587718905604,22395403997360492330918878909,3901289930576,0,51643571461879498824237456986,0,23323580066321797658856922758,15117244702352,
    31189649858159,12964828552893,91979912322655,4033561501670,0,27204658404998,25122018696838,95597549854303,69323037089379,178883945045594,89242474651235,4298222083959,
    0,31216174636667,130186666319459,7167411232535,128378770300515,308365243559,25160874729094,0,6651260182331,83529832603246,1985080205450,13175550385847,
    0,49792025632379,11936334880445,38265071607430,0,38973187563148,187972834041455,14320847036093,6138280025948,0,56511216754310,53768628477574,
    75609141157505,39027578877645316403329245022,1176300954552,0,0,164602037935739,162581037719163,32565884886689,30952050925211,120223868919425,71742328413839,4331927510893,
    198007303708289,0,1440089121239,37690200301211,0,173839220743814,198831148899974,101777739357839,24238966709948,3537559887816,0,16560118832855,
    16543358394062,34742929989309,15339324710615,0,111317650251414,69376489299611,103158588120731,98361780739739,58774082487340638904636153604,0,0,5028805577320841106436404192,
    0,0,29022486535868,101052258983585,20172672868071,9869604520433123837725384678,2759919149147,0,26146032852701,32072171035681634622143209149,0,33788943933117,
    0,42106299096761,15649451548391,920649737156,0,31373916768306538278239084302,0,74086675914429,19564314238685,43749124087490,892178801669,77067500658365,
    62817403150013,1636919419256,1975852736801,104735713533629,119772008160953,26613110546135,9883223072621,16656604602116,109215129542333,124166346907325,12014768365326,2298629595434,
    9393747795806,67397851553480,38654756003543,26703892061927,0,27579864063748,0,0,33999509853834784114982526695,0,0,115838539538123,
    56507945197271,3302762750096,47164025741031,0,54880773349082,71407371296471,83330687049431,2423854735664,18336599671062076269550117878,0,2512958529668,26080964570722765217378346404,
    0,106650044210906,13363639754528,0,109421589962464,169579535933146,63056075824871,72950942277351,76147756900071,20261910880025,0,116076943777511,
    0,26017032838926,7818350436211,0,11001491627868,43507867721465,0,8739436371821,2254706843861,0,18113940692786,344906019472,
    9155075120996,0,1194554565542,82635506327289,0,82635506327289,63917015441156,16847445434207,150481443757817,797437863200,2020798898465,7573403082671,
    60706443501326,398676998066,32287936749337,35405395140377,60797996769044,45879645970208,10294264864669,60706443501326,14146565316444,40841699663639,0,31143311187744,
    208807485513476,78406943252238,60576654958361,66109696909079] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB7937 : rowsRange 7937 8193 :=
  rowsChecked [111462538288910,6376113840047,14374047588176,0,9869604520433130378172047334,0,2342267134628,6783150809228281101456256931,0,0,11534386339763,58859741781792,
    24406755647296,3600977764436,78537486769952,0,27230512637535157363916414829,5995545042509785826280349688,0,17190396804770931705248751469,4832828072159,0,3071337832776,32988049973051,
    0,12834318589811,0,6546637463496,2500056850730,25257729597278,14204446711661,7788462246330603906447450371,51951957974848,0,15495000498029,15794708684653,
    100116492984114,9980816138184,17013992857453,23148531556191,28977624260447,199580771688242,15363785891703,1204838999045,0,18200678899565,20922043998059,5415014244506,
    1116288853280,17606971054013152797604720436,0,0,7654437035976,172977089945408,31942779084639,34018489802596,6399820046354,27018280312691,12296323604399,2548677222902,
    0,24247455981421,8871892492229,42498635194606809828925909267,16059045247625715393153212357,0,15926242058159,9869604854665527998587871206,0,31029444222829,33074435858285,15234534219677,
    10699300413414,84755324346206,81693297876830,86372278869854,84755324346206,60414318616418,112842632077150,33517740236663,39606162324649706194443706309,0,45122557321069,16975354929053,
    44204625502071,672934143813,58548893523821,66739110944621,7443933306878,1391468749821,68363548106605,270570289635170,2864508313859,0,1212673958756,0,
    0,40643453663094738130143553426,0,0,2292354916820,0,27072386834333,5655263977526,1445457830972,2923111129571,28325203515825428326724411381,25235164241843,
    0,33810787868571,0,13435328798661,422584528443,0,555241974551,3107224297751,0,32193279696798,3231946121439,15049498304456,
    0,20955833311176,15379925573606,14438035890150,5958847701136,14601043320790,44778657947564,52748669781147967069110673799,0,23590174990259,51676660637595,21017925787606,
    56184212037531,2301498499471,0,0,3192888762696,18288088195061,47187866165167,47355286003631,8714102775859,60160915546031,11375858425845,45324957654959,
    26439046930376,41512033329071,58206940307375,62328699625391,18310754213846,163270765846432,57579556315055,29990213132229,62204632113071,6197822365790,63709548388271,41676097724357,
    0,7927465379556006818650005648,0,0,35996942999496,0,7472840450120,21496747532262,24847660883926,160324518944687,24847660883926,5958847701136,
    3147137294634,19650414911462,45488233521096,22769936900070,680165126765,0,29456900036973856375139481559,62550662193093,0,32313662707569896658810445798,2314601505236,0,
    0,21300454105080,2839342489954,5835753267344,4003815497951,27512671313894,140709352972229,7067570020446,3680250110211,0,2863115805063,0,
    6591365521519,6191145033866,43771051909087,57147610111974,1500990415620,38071613530086,0,2320590971348,47914218954726,0,71957278105574,40744811241454,
    78166357975014,1358702846888,70134769131494,69004186099686,13727957000286,11882882670643,89314750898150,574133120141,82445688905702,24750386585613,87652145569766,0,
    38926496571384,16299954544694,5457812922611,3719609459016,13570167283766,196809410486246,40657385168894,1189437515412,0,2766227382695,30611305668621,47805133496333,
    3424414343849,28114024000400940799832893750,6328533655741,0,3947746042145,10484686266506,0,153965601759224,5942791905469,31402418511893,1569777001217,0,
    6447383453877,17600574660702,40976605257746,12489345474641,27544124929370409694878769200,0,0,778060179916,8285528793311,0,18166000394312,7607712489625,
    23739106336816,7485753883988806566359867915,7213464690986,0] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB8193 : rowsRange 8193 8449 :=
  rowsChecked [57833076826136,26228257988656,146264373075981,26812021219382,18465675026513,28010501644342,32873948127283,155303333077010,175988231118866,5972454023411,23917481697352,17375927738459,
    688285296860,3992742535486,0,23549356023889,4184908767689,0,161855439904799,0,49745636630582,3996165087781,0,13643837965821042121471172954,
    60791822753840,0,29342218007090338879936405576,62128128008246,23307965440084,92778742685744,27731714646100,29850542809169,0,24631316541860267317243420930,0,0,
    11497610682512,12693624856730,125058844467254,41016165933128,37618779693140,122174287388726,35509564874836,62122776076360,33704739086417,29174988494948288975809290498,294171720905,0,
    4562312241521,0,43565396795476,6223608946931,0,18098002337936,691741403356,0,37784152711262,10657055383828,2814847754876,27053864788079,
    33355118682236,10385281261811,177310175076424,81430566674513,80090234888276,101837617242196,22151310614666,1247117583494,0,58935172145246,33939989209199,149054407319636,
    20020378924510057137717649562,0,19113594331290,22334266155152,28164013170832,91294395277406,131108037468251,114152764874846,1208261551262,11469928276181,0,5970088436010,
    21522752217232,0,5014978306394,26627002081424,5973695537450,0,104912729940079,1343536244021,0,11365371945725668500281762044,99402421117037,0,
    28557422108826,26844619350160,21002792739005,32496880197776,61598269972612,34102711427216,6580443554081,1531071965024,44407613038736,6707631628577,14341935997129,27476885512346,
    1253442594929,79526604316805,0,32529247607741303759413719288,0,23551788720300,3085078372914,22682645045420,67335121543306,8783862440195,0,106857611927690,
    82403578093706,24777095913644,59485130121292914173337936131,17740377345931540975954436580100536203748591,0,0,9939594518780,18258744844531,200480366010506,31076604977339,71126671696026,418943874290,
    4888712978844,0,0,698536175845,64176636644502702761200066732,0,24667339366589,0,19425549885698,16997232419035,7273107693934,3496539595253,
    66306241994924,0,20129572200671,1179371185667,72463916474540,14080328868083,65551166611628,78387448127660,699962239196,19345140613577748825393743311634071877069131,0,0,
    420202164472,21503793963227,0,15201013342457,0,38265071608009,49434738041021,25230550507733,358260684759,18931326656771,171431153377458,90556852084925,
    44976545210581,16843335016691,28402635514075,701623183589,39970207178975,0,122452873060541,134178385436861,20641243734275,31992859074783,6413862576497,0,
    1413061026956,3824701940216,0,16723545694467,47487809233109,52519245979861,62271556427999,7809039081841,0,22639510823170,0,76348680839381,
    3798462374411,22652999704835,77288406261973,91411483467989,65587606724831,133917063520469,4196384383519,67718044721375,754051983491,16573136471105516533782159763,0,109406842790111,
    26627538952451,30755338068227,117950187053279,35779342508291,3461156446829,8128309502321,6499761922502,35226667458819,27656082956547,34550092669186,0,40377910305020,
    52901682618611,174483851714789,43324274647289,1552311919925,0,2038683411284,16519031431486,0,0,63381268603138,16128709501241,65794436243715,
    2170434888644,8618623639928,0,28916689412393,80093338673411,203135360442611,5796947567148,22141646938433,83232238346498,74539006435587,87508012507394,125770231980284,
    76310982435075,27952083378480,48081466676383070938611065100,43619891611910603456206872979,0,163963497095426,31368847302945,17974333507556458783418884645,0,544236121334,0,31488166863146,
    2349061907351,0,25765659812168,11819884224881] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB8449 : rowsRange 8449 8705 :=
  rowsChecked [167322933272844,120069921186068,3232407975722175004531500331,0,0,64323829375265,13183704113555,184799591407889,12164387578255,16225010721122,21144576991560,28243836756036439368263541265,
    1845242110981,0,10081529766287,79374602740010,0,74329710666026,0,45606949101881,2131142648816,0,426309071279,3268923105952,
    0,5110021235237,96555914764586,105008108413226,43095299203400,37410557665601,2564984677381,7093591482836,5792770040361,35387409965402,0,6975463105041,
    183480331804976,8918113722836,202905378365744,26061609902434,9421263099008540413685408267,11427135872613546683229282772,0,0,6183628841554,997455832768,0,1480253777481,
    7269903245795,0,13694167687651,69445175222600,4135801856636,50191877022042,121883471126856,29816971600241,144128834806084,45520831652186,0,129561094267208,
    176470609633608,9031057940951,6622889910821,0,28047143084401,10218691776957877683968046044126847327810654,0,0,19832183607196763219069777434,0,8389715304971,324823694366,
    49560902705521,0,1572964672694,1286980249286,0,5006740693613,9584387301844,0,31497897648531,14616746795465,60751809093998,7299850576413,
    7873312596629,57983165800814,87596243886441,31754169622915,188354616369506,2297471968168,429731623853,0,113925517484398,9602355700195,98922374635886,754119092684,
    11995222909394,98219694498161,150985934643566,0,1004015724519,12890287382996,0,5595956519519,10188736176632,17406501788854855942386229797,0,81682325578119,
    58879606006163,2728126325609,430738257689,0,1881782887586,545846734199,0,15263407808983,15259901370836,6371634324050,3210957824798,12298722746891,
    9631598387749,0,9506943672852,187400915526023,3595944600468,86745269936527,15263407808983,1667386844487,95064638366099,156081040925071,95987922117017,49293319260543762294452003480,
    0,44775789044135,2159831688176,10183350690359,0,50253885612455,18255137743319,26096640729545,33997266624966,4467822961328,13116830130725,432432755309,
    0,7737366815369,23339872719602968247668842974,0,0,11261639139851,50579866919366,24267706081748,3121703035718,11740293112331,0,4549301668111001297845981665476692565568779,
    0,0,31910852043209,50372768965065,25948632130004,43295535276500,46184756421076,33374160822740,41599509733830,7956158489218,34335567567238778474291274280,24473143091678,
    0,47167632843209,27065304492718610108511167020,38611168797155,0,42966198526423,5699639714561,41872256934371,32039164191198,36812449915351,65433407332809,12767981478441,
    3428944192446,0,115939001508294,1913240167553,14835001598546,47618453414359,163738346856902,17564839191051,2173656114346,38749765378544,18039953170988,12453643559468,
    90602184122836,12788701340201,78849391993303,28474307781110,16589395075628,725211953224,0,0,30909352911352,16305692353106,0,3338749879146,
    15576822981157,102074444423651,11715194397266,8401711014524,17522963259945,24724168053951005714519433765,50122352239088,0,2179461031200,0,145837812359651,16482608095826,
    0,227451166794211,245870939349475,0,394751129579,2472894538757,14983060529764,0,33667023905311,76696355086838,1600848405938,18776019968556,
    0,108380999918069,19949603004978,97127078306296,0,43437822845451,27992281588261,22053902098988,40094442463764,3060399088742,36000717873701,26159974720037,
    49916880627107348416187869105,0,51182487740945,80284951257611,0,5912985892912787565523382149023737636202291,0,0,19696887800402,0,1730586617456,51974981464665384119309443624,
    11531618099933,0,108714346422801,59076117537311] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB8705 : rowsRange 8705 8961 :=
  rowsChecked [16979465347679,3512024966027,53955207897631,55373520183845,438321563876,0,0,42948582449708,90184347558434,68418879365673,2888784946221,68578011259429,
    0,139376034062877,73115157668393,5303881966406,2718747862021,25021120520786,0,3015771694064,87091803333160,0,104638925775401,93095815291436,
    121984436412968,153227488141861,25147452957266,5043986113428,46325500486226,1579340015026,0,101564232507959,0,15861112906370,48334231224092413577547227713,0,
    5719621378835,588863516083,0,21272671036029,47973610299986,0,0,1614488282646,733919324908,0,43173732688466,111989762302529,
    53127621386834,23581736051309,915213920924,0,62556953649746,16114734080664,17871989603497807970320788726,11315896656560,0,34226778940029,3028388160512,33934704386669,
    11129636004539,42141782909547,24738407654012,88699614274130,134653012877906,47055152894706035970105418377,0,13306429448880,143416860090962,170010089628242,20167975248583,61954480354767385285879675169,
    0,16169343918761,3551753413580,30198988808834,44935340368493,26689211998856,6980898923283,361683237453,19321354732460441562200943202,0,2195466495285,0,
    60008008000125,1327144904390,0,0,3628811166704,18715756208810,98342000403053,7622107341596,34172001329801,11712661037789,56511691690817825989606777520,0,
    0,60008008000125,443052733444,31973529175167970557256802992,22783582313958111148974809776,0,59726704419464,1370782443201,7182980490054,81640533533309,443421832119,69629053510280,
    0,2217964741976,0,76069642183305,25335928201904,15436062139095,9715350250241,85968602276489,116443525948040,1627977164271,5002949043140,37452517483168,
    42687881290400,116443525948040,26294595101360,8037813199694,444361356421,0,0,48069575975588,11706570908420,5933597991786,26909229911579479712649454711,0,
    48306638037668,105074999173784,6405541078000,42069556994736,17659431171014736533556047638,0,0,41310891287216,9632957342494,13711649547054,45610472317616,45866828178096,
    59833357181616,2227024438710,53986883281584,61671368303280,742576368449,34047036029072970867917464390,0,81862395437744,3714660181111,0,14118966797057,83656416699056,
    83332230554288,16623033393921,121069188948656,26621264274135,1051109369969,0,31451995185873,59787039777518895775533245262,171704991097520,0,8646155051846,29700135068381,
    5959116137361,11430547868820627165123384867950194084295799,0,0,39086802871020,16234405962500,25431826768641,954187393314,7757600138089,0,86109648331463,373947382229,
    974672374028,16676821148441,59155876422365,8853521441620,72237675717329,2436202767659,1441833952961,37324310134689626688369731684,0,18255137743646,265769606718151,0,
    0,6235772429239,9915519214466,7117029254039,6634298418071,9534307312519,16841565151722977126770549610,166554150904534,0,2209559356859,11299203326798,18283877114654,
    9213812155236,10929819362126,86750353433315,65555847455468,4900222149637,1815294780931,0,2461200819484,23116654846739,61596810355441,26743924387612152056904690598,0,
    0,10019756057450,47092538024704,45828324467457,663220137365,5023786345532,0,422215431884,449360967449,376531074356,29900466889994818720821683044,490817466980,
    0,16211169518405,75997265273601,104319739241211,82611179365121,160801964958455,94226817753857,4049432749205,13300876028891077818410083447,0,35961308193566,1439334147866,
    561449545676,138085882929921,0,22396761285440,69947334075161,166154165297921,10362464248711,13065743508324,0,10765369090946,31080521306083181800353440576,0,
    0,93805944513299,49147646321438,62669377774361] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB8961 : rowsRange 8961 9217 :=
  rowsChecked [751636068949,0,0,6767928943756,12841297912792,0,19887980290900,76888319992606,19075778487124,11286217761681,0,8140976300993,
    26458894377798,7691833451468,28211073262436,2838201640440,32573887619909,171873618895646,11576413941217717097303392032,0,0,56152905753404,26995563963236,32106491159366,
    6590509884421,1356874131680,0,1357041903500,6113919509509,0,36954687152999,0,20067781714799,11924949716383075805332415954838515334786468,0,0,
    83121844265791,270173676249902,78965926535996,2971832165649,17965428777867,40571083170648,76227129910085,110063167480640,156670441300796,131309330506560,1964326790849,0,
    1909213636349,13857309336516,40917717230441,120959365292870,39887763940202,15172525630359,37875504653161,30802716926831,1058977884480,13525170791372,46059095073647,8626274051041,
    10379719055981022948471353866,0,0,11815880794957339470218666977,0,0,39828573922159,21622660539271,25228412395500318375565861816,5133165338936976473046657005,0,0,
    60658628436836,81290829243236,63055488623471,69787950523236,106227795239780,3993161966894,61414525903721,0,86265575777124,5402733323573,879881104181,11380572824621,
    427399591681,0,178611667608419,16850716992452,16547116491724,0,1366554585114,273964152660836,107828190651247,188465027228521,27802430612375,5336765310071,
    9124960019456,10790283256816,2887828645254,20654549259614142191100348664026786850421498,0,0,16998440379397,8364197159966,0,9331656050857534998741787891,0,0,
    44488730878871,17083500864452,8121672635695753524917839091,7761895105581,0,1370027468781,326232982873,0,96432065356679,9470839104542,20564336976836,68801785766807,
    21729984390078,67734301844375,26547310306232,1371671636179,915213920924,0,105522615296913,28388743979960,95756547531671,9342543733805,28181042045880,0,
    15102111654917,23514291643361,46138770072494,6649565684859,0,156721611809687,1649552664394,1068725447926,0,12061274809463,52348034491310,184650509067164,
    21392528652155658599598662701,14207114290181,0,1680926058281,49680788233252207117501211653,0,10853415920670,49681296008132,0,597671559530,1796269418254,0,
    4680725833106,0,23694478943201,91443897050040,18891078116336,95580151882679,49828633519052,24714030359557,50982419440580,28451744628902973711319049185,0,0,
    11792587695164,0,92370150368196,43238056534994,2809260942836,97621150540739,7249166607494,0,130445538763715,120705492460484,80730034021324,207178703053758,
    9603462997094,35428195378166,104905599624140,122275101680588,0,0,37344807756784,32264448648176,45080983380961,32495001150454,358210354910,0,
    199588774421452,761870167286,0,30880858152534421422548723857,0,0,14598694511661,39246505190384,44420548273157,101080897692641,185598891533272,30481349354501,
    8525784380581630586361226719,0,82839399834597,30974096188421,8040665326741,8346787743238289183945532689,12462267049052,0,69411469796342,2350538303078,8413538952326,1077650926203,
    769822567646,0,65144688223222,54812271977477,39896320320517,2824041670181,9813248060186226447207113857,49368132494341,0,1695320910035,0,193829491713008,
    14338161124481,2387582396006,0,60918658507781,83292183340037,33264689488926,53742925784078,98283749909509,87483350000645,100465677181957,39837596860226954306154144813,0,
    3550226687384,0,126461017072645,26759659529261,125464299447301,129282508596229,44947671622701,0,182335706244101,218073424471045,56598122734616,255151004722181,
    17549571925141,58236556064313365827225134115,0,469728508048] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB9217 : rowsRange 9217 9473 :=
  rowsChecked [14145193212658001035160200332,0,1391921735816,3866913416707,0,4494700062320,0,92620600648734,1311374321939,90235669062686,0,35845128536636591640309412508,
    16876285469798,0,3123917628928,0,168353004004382,145777817035811,121111333315619,76001526686765,18232790492279,6292143875471,11480044938395,19452301625504485703925377143,
    1763805505444,0,30354865923152,12286290830498,1292449622372,13806575035550,153362175632428,0,9012384900314,10251399079094,13193183241374,838206500036,
    0,78375234315324,9979943724235,86310471607356,30016284927105,10984127210766,4193934910943,0,42768277530451186930417673536,0,0,7438514267570,
    192290735793212,22542538515575,8664593212700,7089900496174,21782530630818,30705163442748030092276934390,0,0,22889508119692,25305175565470,7122431518170,778127289681,
    9017317401902,0,22725393392789,30158555718785,5281652155911,20284560123023,7216434259387,19468885435541,4492284143030,2922188383874,4913425819103,8546917819800,
    49405025592443,23391885075596,5455950652953,4369223263660,0,811899825408,0,4960326770881220567246054873,1715638118756,0,32117731894421,30739148055692,
    41872256935041,49341708379255,8544988439825,28563864560789,7649051551029,8899776226577,49004737995916,58563976242299,49504128607366,0,11021053863155,29781387125909,
    8846424679694,2344028743465,4522231473652,62782439433345,47568776078476,19711110530913783124527693951,34238103561378,0,25041840383146,181365211407479,119414955451515,1623531202831,
    12110556445924353737922454936,544236131582,11958849905903,199196640552059,11426139743541,21615263120124415469846277205,2034992425201,0,54963099149474,12712247567603,148949096735878,183093080106118,
    0,10810466247950,1904985778256,10185951159671,0,145024486483084,7681096033607,1306290825617,3606161925689,9111135593781,0,8133325890973,
    100441736094878,1029785529176,9883122410924,0,113570645812382,4237404677753,80726611469474,59738616243382,1720184744036,0,164092497110174,915364916441,
    0,22562922833135,13934920738091,1223243606822,66676433610710033074915125348,13671468115253,0,3484694882045,8286334100918,436627062015,19428222725397124736473900295,18883763250416,
    0,11481252898101,842904120635,0,28853976179955,6049964762646,35087936660723,0,6699897333156,32223713567987,26210860016883,2361644820388,
    17948397750043608240409814390,15275453850897,2412798551972,0,17063871522080,16182228821336,15913843696967,11042008606016,40683423409370,8878855038306,0,13715256649003,
    6778800580012,0,788378168825,0,20029261338908721559434700178,11829799560536,0,15231516184045034304687848888,4169909937794,161549792584907,8616677483993,33866085573875,
    18342245049628,33152701572339,36227210290446,96696910488794,36099468567795,25665013294343,2158825056179,17218255463798,29653746066705,26719746532615,28919994524942,790206885383,
    0,5379496879602,25514622330129,15557696955701,5202279147008,1694263945509,70321096893683,17558379963736,699458924451,55054463734688530960356484450,0,75477742003442,
    74167944750323,8704707536444,9022199571899,0,44428752332046,52429118776583,53128829347079,115510964397298,38046531593486,27762786051356,214023857513711,49577780585735,
    605321966921,11039995340166,8844411413912,23173076624711,43682268226646353855196968817,9413117006764273040837584372,0,4405327832678,47053732324625,58122920011025,59488820274446,475885748859,
    0,0,32833339193649448231754542312,0,0,70003269313820,84166326625550,24929667917154,22449173308778,20487933535586,8523396163075,30352231900480,
    3594770196251,111545333851409,75195666670876,53015834797346] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB9473 : rowsRange 9473 9729 :=
  rowsChecked [49106928018731,8424611915366,0,9485334619673,8389866300916,220859398628625,6563985106435,4551265793859932420732629219,0,27140166788423,795424599682,67302120760619,
    566616929183,7698712110592,66591370782005,0,12530550318479,23085046572376,0,40606415988056,477781574333,796347346539,7486664877590,37437367657799,
    23073721951631,96814787208501,31799216448856,3594770196251,567120248077,0,26342510830954,26629619328389,12370102366288895926637439586,0,797437869539,0,
    125972464543029,106397261899070,26035957540202,186970428941621,1359709481556,5056300590694,1117463260182,29534040630674,0,30182110930310,25824989483957269983123219876,0,
    22080292660613,22126279009688,186540999320896,20383059158409,1415829269096,7830732023353,0,168954970514759,6235218781753,48585274041698,22042678142342,94237806830936,
    22467393365400,8725746165236,79181345989976,0,103566576461144,0,800122220291,6982590521141198106866493040,0,0,45051153491319,2030814898309,
    0,22900983735704,193317551744344,76241524761962,78706114569578,5773040035430,9775060362752,35414689719704,33684556096901,27589376746898,17153629627826,98162316420458,
    195592743560546,1443243239945,755981365646,61627261258293125227000898980,801967713980,0,35659402192271,44594829993350,51056306300306,20197838693871,51701927126418,43054849336713,
    57828189456551777869085287814,5619209742244,0,0,44146039465380,21949614925279,14502292628980,7229973472838,20792440006075,24905961711030,19388858115566,0,
    93600809493894,25693764252935711798790727225,0,71013106722191,11860451534438,127528651990405,114659856229766,71158229640594,20110597170698,976081663514,7241298093761,0,
    0,12664583497289,53393573815730,482932176989,44275677013426,67230834369956,76500078437784,36236873967026,158165073143183,89832512562584,3512024967008,39942088566194,
    0,805742589161,0,0,3708033181514,14026172016185,0,13384074405398,92658198390180,109886570505636,21074666333663,3065381922749,
    0,13392429458966,2466737301563,0,26440875648474,19532034876916,6705064715969,12109140207141,78605786817974,0,16883550004739,110700617803190,
    3234060052406,33442108548596,0,700197123671,23153485368957373415950394890,484878338006,0,1592736250434765353639750285,29187826001375,0,131861267359163,684191660296,
    23668038051316,201035171767734,82102427067842,38538975403069590782141801942,12135564322361,0,36007915300334,30157901407730,29949931038191,34162656421361,1457151552464,0,
    204115367962050,2753543809334,1500034116350,0,10113976903270,22956013004291,3128464254941,24361815692285984707845301817,0,108081929266646,97726276576726,87612299683286,
    61662157612511,7297183000236,1135213554758,0,29648461243926,78367483241951,34815491450378,43457905174004,12042199115366,50148944127491,32417943397901,2592834857060,
    22890581861910,100826471212517,53897074845172,70100510057966,85891611633137,34855672882691,48901071578634,45237162485248,71235388057076,3087695620127,11538362541680,0,
    18367679309375,30706352209822392393345810196,0,0,813107786321,21629757302384,0,46119493051911,0,117316629046772,213905058047471,9669598783169,
    3743164672056,1603644846662276549651220509,0,11696974341753,45099857749526,256580658406900,16085743052400,96075415299587,8023234759887226259187451042,0,1880300052181079979905263947,0,
    0,37702288437304617835266319993,0,0,195129910502915,0,58587296572950,24650309348004380622951819190,4077048047524,0,1663762967259,1262753951339,
    0,19718530410086,38442658440761,49916877906729108491523336113] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB9729 : rowsRange 9729 9985 :=
  rowsChecked [34825071240761,0,3721253627885,36735157282361,0,130477499360790,4687393689741074079256622517867547402201406178711448860351,0,0,10293207901868,5577149261655,0,
    55191772603961,8988913575659,0,1236950592489,1744595593760,0,6770344863719,25269943412339,21754697229926,51922228749881,57659281647161,0,
    701103092465,17898118938578744989972441299,0,71531136820793,68831900870201,91282584118841,73715782002233,23662753228409,45270884689481,90237682329145,45672883562086,217040736495152,
    108624487654969,3112894998818,0,622686385120,21656634402434,17211745904321,819650900156,0,0,241195397686841,31177771591280,18900087482016,
    11109197627555648291114854284,0,19371476919980,48734557709936,0,33094753068656,119657939871305,34517628757616,42815019034214,18814355908244,0,14944321939137,
    821093740840,0,5858486396797,12047389785858805433202911542,0,39930797500016,7204304332613,35806521599623,43591367927408,75647168437525400523806616826,661039100749,0,
    822167482565,1151068024004,0,26940441204340484240819889856,19483460224458869822172975892796901150436608,0,66891095746163,38667473135239,85438106707568,2125337734394,6302914848616,137997735437926,
    23526455125672,15554425399001,117024437053040,48471474185858,204696950154854,99519945516656,52877607315074,9928806770506,17299843065536,21585817773761,58501917320834,143046905702000,
    6872283228044,1373802343355,45323074314249012510954890945,11310611834756,16625346279894159396228317314,9071021270853,50369191549482797165298329281,0,133945433794169,28499473606337,205770306102904,40703388296876,
    12774507816734,42865686226592,27268076283584,9739660437380,26910654473920,0,30531347211208804794368010014,1045992320714,0,76535310591641,12410828105597,77493021189785,
    14416723804657644211483454036,0,0,90895684740759,51963752359596,495951297011,56616448884642857864082237214,0,496102291940,6383697143698,105957430404761,0,
    61982250116780,38724498892481,10944952411955,1052166335939,0,2009994373716,5794179327926,58364662916780,35342530913994,44210564638401,0,1141320461606,
    58776644232882,75592028399276,37811952559814,4473862760489,0,0,49480650086963125013285185282,123638669911724,0,28680617207513,0,54111789655745,
    5165872588781,44839592797901,92439457048256,58130721416897,2156694351269,0,36585907168996,80937316525766,25626761242365,25579382384386,85499712644801,29975616956156,
    12452653705011,0,528968857730,735093731984,68268236744409,0,23519022819074,57993265686233,154719787951809,396848284372,4288440969536,0,
    10473948850016,609616937531,0,17149754091333,60434904262361,13213248792499,15185746077572,12810545276812,45423892899581,698854946363,12452485932890,65038186456811,
    1920959546250908213104882417,0,0,20813143090971,20711808706331,22147435079451,2898029193536,0,737710979391,2832262507262,499793279573,0,
    10590214956950,1825914759934,0,24551777904411,76367806867179,127813042579172,76479274690294,28777723733786,60160915547906,29735736321819,16155888592714,691103871834,
    14937133577202341238991235292,0,0,86832008144637,53755961681666,64272507873021,21383484548924,10518358140818,29812945069854,1200091049282,783294673339,41799206061744644423243802835,
    115771933992701,0,872482353245,7519145568231,0,121434093397757,5475579996225,43050269157171,0,4054046484793,182110052689661,133627656546050,
    4422239266952,0,175790578738946,41208969701159,24661584783181,7083508377581,88190442546971,0,71209970575134,10116392822765,49960334665513,17914795140989,
    23992366537562020244206140070,0,0,5951046297829] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB9985 : rowsRange 9985 10241 :=
  rowsChecked [50474019465001,3518417086885,28650284001098,0,27300734082192428282115270525,106631119513371,0,2402665114141,109904119473950,19890916304747,563865466979,838525268891,
    0,0,9938716438074878029921710574973536142634978,0,3964422596819,1711661919896,67185384892211,117996861269801,7553857628161,22661673527147,0,705196734137,
    100862290569011,24934266472461089399424165728,31070414186336,0,0,2520189512360,384533808624,0,30346611533664,21386550598955180439581501330,4202038307036,34796533196669,
    14022229370855,127019564148540,4273291143371,4338671954191,0,3868574362001,0,35413934745448,92077824157514,5332722002066,6227081832548,27096378255236,
    0,13298376386535,4583300540636,2188755610261,0,41876619011965,38448832456555,118017396582221,26986504267651,176637240944458,85694546454368,2473196530208,
    82068604200800,0,36916586096509,126246923020119,130654012450649,38276564002676,35683548521339524717213656957,0,14875166255085,2192681478805,0,93630303840096,
    32562948876178,0,33917088311172,0,725329392917,59250164377460,0,2195063843622,39020693973340258140002723734,0,6361417001091,37220295101843884961108600888,
    99494679029611,28132203571121,24019704191174690405397571618,146760274028392,0,845001277844,0,0,18236666030061,20660621420477,4761625569801,578495199154,
    20947260155837,0,105539778389885,96991686174589,25594297329590,25507792076609632114464270370,9645708028004,0,126773425612669,0,1185108995591,2878466960126,
    0,12361855412238,15541792155623,91301794031500,38116744243108,3557541554549,5359146117395,65020919698034494473790040029,508349660345,0,76910633691026,238263226869636,
    28313498167229,18236666030061,99933923321750,176472002144140,1752430554173,42571900397491,0,231042396989324,144394552354706,30567248701376,18837760124954,14443965039480683472395220352178633196978177,
    0,0,32959360935872,215107481118614,12826768844826,4381504186769,253688098596758,2148708395774,2305441147694,0,11232849438779,4179791718756,
    10706481064042,6288536774867,14209851348892462710828056647,0,54573783852986,34515783264215,5853822331121,0,56020432857021,14816613771295,33471049246701,26430054344679,
    71023978358717,374316485111,21218188035846227416099858701,661794079241,0,37821012256727,177340374067121,104990660110269,65990664783357074308912392157,0,120732168234944,18207658223657,
    79918033545155,164327378134973,13118021314673,138109673023421,121244913510336,200591934498749,17765897349151,20626211350554,4894752778550,13810333132856,0,65020920388066273724528076765,
    0,1193917034631,11360742156499,0,15183296604216,4607040301457,8361781242076,0,1536105131480,43182775609325,0,490330930442,
    2379076348635,0,134051985893339,0,0,15593147213904,38300958074894,1537766075624,46537529338771492391266297912,0,6172924979471,83824943835111,
    7230476790029,3669781129851,3932243896796,231000705607645,114825766119399,6728670259471,25144617609289,0,5987385747857,0,136724210526189,2176491465549,
    0,36023367116831,172865655678957,22187585684589417921532411506,0,1540953746678,0,203119153653741,5211976378699,3156549315386,6185944099136,33342200227871,
    76532928227329,41643080165417,1885054446593,23516892113009,0,12580244433021,15245389080722,3143312091789,6723049003752335286690928012,0,0,55406940399651,
    63667202697236,50609965246490,1318521417475,15616081668232,22139264575588,17943987497096,82896459147290,61877476403231,631846746100,16406506645629,3824701942281,10385029605626,
    85335128156194,76040651155491,16276892587200035675074210082,0] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB10241 : rowsRange 10241 10497 :=
  rowsChecked [0,11788225620188,0,15984257673341,14399985166556,96249193703459,152840857200666,7255189629194,2579329199426,90621880576034,93981098649635,42073214429249,
    10493494307036,516050402523,0,0,75055543363643,23611683383396,21859940706429,183635621718051,975528014021,0,557825670725,35696899270756,
    42054860154953,13262691248348,12918221449436,0,64958125582401,31877381498980,5342100466062,60486812969033,0,21825950066834,20558796824923583511640217576133409210644033,0,
    0,3543599688326,41904016205924,165334514411576,3681491626574,2242409147273,0,20644129417355,115789097084993,616311044321,11816763664604,91938204166217,
    28935261792381,52410781280356,1867690028564,16940106000595,52410781280356,23546503899324,4195243534842,15703097046043393974113151196,18138368321756,0,49869150496868,3971016043112,
    0,54032013994097,83147563739236,4436818668041,51350545115261,979806204152,0,40569623554167,47828235724925,30746999793800,3902967655166,80098170513508,
    9701274167567,1591067290946,0,97036397455460,7096342948196,9520415779091,45237631823640678670882842835,3935967735799751399134386549888204769609371,0,0,1905153551990,3983934499511,
    18780046502108,7102533740900,69108456499319,236882277443684,25665013295268,51918235773064,17026542217436,16120018905308,0,4523707869705,9636094683446,12312614283529,
    18780046502108,87931251337341,89674269862024,1214251020111,16480443836636,0,20946119305466,2970758425355,103263361837192,27252876126407,32879374070132481658177202372,0,
    35625794436688534628552681668,11732793698575,19970020878547,20644532070611,103005781239944,29355765934276,0,26929126189276,26934310349011,41841041742835418504080926931,7868317393543250201647525260,0,
    0,70549871011994,100913947617426,53062542567588,16464371263763,29584771279098941490807725870,0,29648461244636,23483840997596,4884267018781,11522711850945034038636718414,939675103867,
    0,733613046374309216558932838487730175659402423690059612200,0,0,26414316816033696740167134139,0,19614343899426,34180092282713883870186449269,0,4805850311216,13285474707760,75871369046200,
    34720129755356,22805516915405135580391025161,0,0,42352471189724,5657025587846,31203910494437,11332103448896,34487832422611,18310989097229,687328999391,0,
    17897615272211,17620204005651,33479706290396,12765464897849,39052929673436,49739580057811,30041702410469,32988368742629,0,0,68131183667411,116810997311684,
    62401177200843,65840170936523,18086862268706,63586890164435,107366146123972,50684875516145,67523026364636,61289149769939,67282524973276,30588807424271,26461612288268,53067357628636,
    4647121070696,52535922534624,77120852207836,40596703509354297842431174897,585004765509,0,97134795827411,1924531236116,91854603299036,0,111273811388636,23962478192915,
    160716350826707,88161317300444,125596185143516,6828679244422,8929840998863,0,39520745564411,13486197320035,0,2277507083349,13770386581922,10563367546803202087584803406,
    0,196841136203996,34815491451151,69943357876465,19193893685919851426963532429,0,0,1820898373829,0,113687717226737,37452869806351,104381378734321,
    42278835988749,36672041396537,12754895251829,2244288195680,9124674808271,0,144228457916657,932729336444,14923014875596,0,107195018520826,10282151717327,
    6548550068765,6213190298144,0,73884275583251,38833232029986,41293275212066,0,57827137693986,57937062013218,42804801710393,55804968247139618743973325075,35152562497846,
    0,3692833024839,0,99188410951951,51774840908066,4965049313926,147932565219596,55354176055586,156435375728908,9431446202823,1723139681010238369080291726,0,
    0,9191666231796,5575991634626,814668068021] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB10497 : rowsRange 10497 10753 :=
  rowsChecked [72730120562977,191811628837139,42800926173494,32591252040021,12039330212361,0,6167069731469,62406847899958,47482524412214,5111782845111,0,0,
    27902296970708258336563801158,0,0,49672940955968,0,12669918652960,178842538879266,29109409294691,0,79235502844214,3451677322072,76772221659446,
    12918120786353,40776436296014,147700838312240,76512510355769,87652145572153,11399749183994,118429545670966,765393385025,33034573195619,27003852737582313642961938953,0,0,
    9366266718752,18557614172615,0,2760338582529,139568636504384,68361098635595,9320213260799,46626836064611,15031395691049,82246274918731,60712734959965,166186897647936,
    98537371085141,0,53231354915186,44532066429284,138584099137865,6603109575326,76282578610532,0,30982249916849,9738418924041,0,13245024840149,
    174114283202894,18478912252355,9027836717597,683302467848,531502219703,0,92334767221092,75958593792356,12263104719369,10860210694655,22067055438275,53231354915186,
    3447969557726,134236350720356,0,108367141939556,0,60680690477429,11177887279625,0,3227516939216,22267800384827315875915770377,9407169571426,0,
    17015704136143,18285370288583,0,26697881543048847759067064813,39248429383529035907354077639,0,27907976079811,121432080132469,139649116809586,25528401431610826473225595373,0,65925147535761,
    604835429067,8252460903046,0,888789808421,0,0,60723707259281,64558374857105,25089420569052,7292384717446,45908467254787099972874546233,10140115806824,
    3215319903239,12924102302486573928031463968,0,6655840365343,32875625851313,76605774899601,22314141541374872405476914214,0,9081272150612,55022054287778,0,55037589989795,
    14532088965641,16449036888564,19061903731199,9809722092166,23051576027612,70802619771299,914878380566,13947679469733186264880918498,0,32269632809423,15201164339741,16185785592329,
    10161791969870,16185785592329,36467896232391,30500727040463,60438091934126,18046412401151,487143260906,0,162547315517856,132256907667875,18342043724287,0,
    22267800655672132126180911625,18116625050121,0,12627304524341,9306254617355,91504446024113,10812244634216,18399421803017,66752499165635,57409133357511,121021273221553,56582486370759,
    14507023804976,9831364700806,24355836799487,13588142810025159060447308429,25208857569821,0,536434721918,0,0,2897676872953,0,99291607607751,
    37979942824439,92899119212999,45132221000156,90030785702348,3400741694474,22735661050376,3759757339624,0,4476748442946,1611619381334,0,16103157803573,
    6047733394223,79296085371356,148781861448140,41392629885428,8422632204973,14158544251464,59546886414386049361576471219,92697910061532,46427321412090,76426275465692,240955047291340,33511163570687,
    13450461850280,0,0,41435277568521,0,2386357660979,8433671613111,40736808512029,0,44693228366335,36795639147016,0,
    6178293689141,0,16437089706586305763758582406,34338347428381,0,90695096347117,78760153983476,51137390586377,23896812169776,411511573124,0,43669298096669,
    24573353405006,47323660954121,104440233208308,2865934380221,7971526421211,0,69959027796488,36939805764125,160728413645300,105675472513530,85977175435775,14412802960006,
    12622170696341,41567045823005,96287965850121,95936952936969,38994544962104,128818115258879,146435836226047,45915633101344,54774674237981,540243151735,0,16877510208131,
    39451791206954,20118063032966,67921099368989,5297707953083,14452061645446,0,407870917511,176460828518921,0,46862102465737712225654680247,0,0,
    70781899909664,1983956135906,0,91452755421728] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB10753 : rowsRange 10753 11009 :=
  rowsChecked [0,26064831130196,150648007961114,44423316515381,125580968208925,6316806384784,7039384300503,0,8254276348700297957799381928,0,0,2638569549122,
    22935964232296,0,180303867947552,106773239310890,18488072612486,228001207822880,61646135372344,37528618936910,75617311664694,15126824495783,20667567188621,7206116272984,
    12578466048715,86860177091126,35583461235348223134745508087,0,0,1818482454281,0,22978561583750,19359900641933,0,51218491648596,10679016762165,
    34562410050009316501881894240,0,5560321715107,5106078591991,11696974342875,33898753327548684018248592006,0,0,43947430783586,65795728091737,22285780003511,2177175820611485423661055386671343470661768,
    0,0,113434884581966,104557891824212,26890739919509,27736764590739,0,0,6346753715081,0,45886608517773,31126936627843,
    71695050222184,32991992621717,32173432253086,38169307261571,762205714525,23777022847682,13807833328347,41568304114299,51411496741510,121096921688674,73416661019240,15141465577905275247077111280,
    0,0,61938713242246,44509618514581,40512849455789,853423437359,143511282264674,0,12904631905070,218234754181730,33994599049911,31099429525932926130829929176,
    18726023867092,0,205292725873256,58396271192710,25874376174253,22736248253111,0,4374055103558,30952050928301,76056455293574,70503213574790,1128318120619,
    85369404009094,1274246346005,433338730805,0,105032821254790,77299680553606,15414906071806,1639234679864,6374939438101,0,74445792225941,74152190945933,
    42819079121581,121993093458566,140521867586182,1640308420625,0,5027728993526,184952196967046,166755695602310,1516903054154549769331150832613444800249694,0,0,248237533440646,
    144432435309197,27347449293531,51399014492845,3669781130486,0,127344404605589,547507683290,0,20627503196935,8215232260991,1351052440230,13694587120455,
    0,61551377656493,14794232965934,0,37490333330123,45188760218306,57925066304183,81541145307831,548245887788,647952874870,0,89596205476525,
    117548691499697,17490683898635,2129213271901,7384843955221,0,68586282429131,0,20961168468743,13119548042072,144815324932781,14156027669354,19626797734740147220043018215,
    2463214087850,0,6716557110231,0,189952998517427,166487629245111,76354720639700,56592837913304,184300838333111,43649920412379,21434218851083,3661170661024272422879114143,
    0,0,33904153078526,54698870077236921950720240631,29769852028300821567868250885,165519399332546,0,77949277579988,692311833141,21453864971054,0,10679953029623146268164372447,
    0,88497885031124,550359813805,1284346229242,0,39408606653177,110487362611928,26528486271791,43505552468747,0,8996429769750,22585001650982,
    3031408061861,7162378071026,5527773916256,0,47492842400510,29955467520821,173630176635611,34202116434698,28555643726630,40245437410059,10109111511971,15470431018608223493222840900,
    0,65002165775091,61228634352382,19675832396609,23189233085231,35125534403375,46752497412869,1734183975715164936091702245159520704676666,3487312129346,0,78079636548350,34507109444417,
    15852808186730,0,2740893789764,129561094269683,0,41074735196986,14369568074641,88079478041342,39593323801391,46153450138421,59445686053643,1973604593544,
    35563694468254657638287027222,0,53790791183132,24510438845261,9222519532496,39306181749562,82974926187275,43958839290670,553044164760,0,233157836155646,118204714199815,
    63192726252316,123200532917003,19759897267880585792833208330,1906361512271,0,34875033791303,147434818775819,0,30670680238918,5189025148265,0,41824592866101,
    67787754056501,25667479546712,28371346008909,0] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB11009 : rowsRange 11009 11265 :=
  rowsChecked [13434624158627,6464781429865,9425439960170,7943894346773,50365303106357,40350898053856642515385463287,0,41763145799706228870550139501,0,71274478971695,34514989337336277317812497465,0,
    0,92423082486575,12759928417341,26819218647945,6474159893726,2030764102027189198958637244,0,101570876287790,101589280893743,82209784474421,925347362460,87171646106426,
    0,107150877666101,0,141265584794421,18614984163440866601023318999,0,2396289773258,134682205236021,0,30081112091519,6306740055272,34219615071113,
    42967350925022287166896614422,1667923718327,0,0,177181477055290,71687718579032,28365658532741,71464749378392,73170723810136,22059094842968000100307059455,927293519461,0,
    0,2368204714172,40917801118591,30081112091519,3289525530339,144862871563085,0,29597861161891,3187281123771039362913941064,0,5012931489035,0,
    56137655266154,40917801118591,55864958397311,61481198562176,55864958397311,55864958397311,0,1672453566661,168497522944856,0,14911604922505497450742033360,0,
    0,48017700825983,270899357952856,5612918287631,2789715488374,72680510335871,0,36365471329169,6200187956456,1479649800615,50322521205641,18262838488016,
    60359960439680,54698869230430735219290024951,1207556911976,0,2047826997646,0,24985737374651,1173616604128,60713993251729,3869882985893,28871676144580,20445722061776,
    109694437829504,92236352072576,72491246562185,39065915239331,1161201464258,5558677548308,4494364520208,6631882501316,38379324451766,11747591203946,42163006090166,0,
    16971831716871,52205243607971,199509367860096,140599697091461,19265025485831,33893583432638,54650237627299,559838939003,0,234235940055941,43797073374139,2352249581391,
    1307012248479,1680473076719,0,70018771463075,44749297822660,54302244613046,21559292996594,10198313612591978050729571719038089260189822,0,0,4050558014382023524015419580,0,
    0,53924259445254846506501943908,0,9730718182506,37075046902736,4123287131496026418559594879,0,66841535851446,169910583962531,6605575826664,15308042579415525241781234884,5051435199884,
    0,935598241471,0,20402034191361,9757796609270,9721742372086,83621603978166,63265119939543,27783824681970,46199419710423,46851617205200,25907259517958,
    8653872573636,8049523698862,7172192742646,15980482800686,4352110505381,146764619328438,2265930805146,13849742814278,0,7378216955126,5597986565630,0,
    8406643518638,2247308095403,10065725631629,21556541533280,101438906706896,82277899971536,7130987900136,21536357681328785551641292295,0,0,96287546420180,11485413649615,
    34976955378695,120344782318544,24970117786646,0,133862806006736,134273948462039,1314763322147,3349067869793,0,45278954531831,131327852555223,0,
    52438916672513,2368087273373,153326943480791,7743909932278,18931326659654,0,11003337125060,7534748380427,25639377710141,54054428355575,1891849220336,56617399757831,
    152365659335650,1444149211889,10348119731396,22769936903252,14489961376888,0,49584223038474,3199918419875,9658802574039044647699899973,0,7720220503316,34458707176505,
    0,2071801639575,34091219037230,0,12998399765726,1570095772409,1067668485683,5465010351569,8781748514059,3580845109146,27532555045355212057471888445,0,
    35309815344189,194329419197431,66195680144406,1320048145281,1697233514939,0,0,11884996603126,135179565804551,113367591169031,75566426369046,149508499450890,
    19186357120106,31717992681570868282567701322,1118050465331,0,102057482660886,48527510088774,31157890591829,566482718499,0,132978025966614,15678912343181,17317610138856,
    4498894368263,29801452678225,148239470832659,5354129730981] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB11265 : rowsRange 11265 11521 :=
  rowsChecked [42003662269969007122680130621,12296021617886,0,62268855299129,13206269471933,25148610587754,6239866072485,0,0,5971329953189,10403484544232,0,
    34740916726880,58987567393862,58042691365949,84033048423481,58588034772029,128053107764266,14980202067279949776740691470,567892001328,0,5491283472086,0,0,
    77625477311549,43144724884565,110035401190461,1261462107167,16807191263705274543574626826,2842077180132,147939611651126,122621869960249,78204408704081,112018468121661,163099638246457,30903279561855,
    12812021673236,37298519420045,88766656031814,268342359239734,1511794946696,1603829039989452147074812411,948432813524,0,65081438121056,14013741243352459855706205710,0,0,
    38151573744764,69217340632163,76792840858709,12574489849064,8438688001361,15633110543592,18039802178756,0,0,24882540719300,0,37274460892287,
    176327718087761,1710202302986,0,142954312248405,97743640996963,33671167880333,125860761840736,8174748839333,10786558717265,10402774103286067290632629819,22884726615236,0,
    22026471353540,13759816936694,3614315655551,6617990966716,0,10465308585381,17862131461337,41352129686669,7042756521479,15798684888386,0,169643004144746,
    39068397690855433681393171570,0,0,45821429034146,52517736033421,33336915405990,553883027365,0,206896141184111,84038685568127,2477306949659,0,
    1715352908783,0,15737632599290,137626203991169,0,16335018929431,27269821115588,144319138770047,41643080166596,48206814553182358612087942766,0,0,
    96735011548301,30741362650358,26591033153938252964770622771,15353719565613,0,65562189245611,11368157687106,131992582630541,155420203166861,60149188275374,16870161788166,2482960871819,
    19290996616541,0,2682307752458,38238046687248839385802616040,25116901649654,0,13487673716027,81869206989995,0,44884611286101745156879298317,0,78194543701178,
    23301623655670,102990513974438,28718986702046,5164211646092,12381769969061,49461749361860,1130869852905928440384868395,37322354623654369957716708231,0,25207686473536650500024315502,0,79098047114426,
    42613270451359475587344250389,0,166755695602854,54385090505924,35407995612377,11443588050290,79098047114426,37094307146984,72522250857668,5285175373409,20815760338250,18433966091586,
    27358371261686,80043309018308,141595559079098,85038943186116,39560406904040,97654402985156,3258957442979,0,71524644039884,13983591868590927160367700789799382507602905,0,0,
    56882647543016,125643580779716,117362212744388,34342172634391,0,59295899069657,769000487854,0,76967810444505,82184786423006,127758684400844,2741162225711,
    31434834341591826087974809312,52840613555432,63494061829366,42722694016256,29088521661759,4802645864396,5187313872536,0,10140753341861,2383699616390774546384302628,0,17036591770961,
    4036346523471,7573637967500,31719860219151,961267382291,98261201333480,0,77885054397686,5228350942860,17631360855377,72636470144246,207335184149726,5008602967715,
    21954564205883,0,28077024910776199218129284846,36301046820116,0,98757672709370,31277428256051,55370030525719,17521453313373,35161521532226,109885563874550,1348133207750,
    5586158628566,0,0,11972489784741,146444560379126,153976439844086,56423086042388,0,152965226704118,24866250042690,200010855623926,4163534598051,
    2687844233324,232009620270326,31032229244226,7908007882512,109743007870223,0,77499245538589,174317807611136,34355778956625,65940750347543,0,6645136502496,
    113154486971659,134928125668619,0,5553810090642540576223803617,53108373837786291321683586970,0,124558598221071,0,193057538452747,17918316916849605168263606422,0,0,
    175856613862676,139222975524116,49282568695091,2125891383694] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB11521 : rowsRange 11521 11777 :=
  rowsChecked [0,0,14885266140581,90816160738598,139085217803549,34615439928654,58208131493186,0,62553624178835889154364026717,0,0,15672100793803,
    0,83240392076595,10072117751289,11453207652925780826324488322,0,135702276746541,202275444239654,12972327972305,63700119596351,0,112908281326907,23294929546661,
    0,60533269081424,60239013490001,38685709970807,7017158055193483785285939968,5232159371021,0,58727050784081,1799859745446,22939151904158,33398320016759,19462090665411,
    64555707280721,150642119159099,8211356724896,0,51789890071901,97178836020564,143756430945602,77656028622161,15070151060981,1872488313510,0,200061002722626,
    26978098883980,1992881615396,123277305458000,12412891704839,0,7462321139549,742492492790,33135270047141,210748424858954,35008764980626,8992101248685,51772743757196,
    0,81663350549874,4668864343874,582991498089,0,29982814383518,13130570673671,0,81663350549874,1989240959861,22328276692487,5173388783694,
    13964347977236,972508117266,41902905142288795801967668638,0,10311495069357,18216765429908496498877806922,28607233666469,0,47888887877063628571990306188,0,0,14991180705269,
    205788576492905,0,32745954749861,51139101863311,106444993080695,48926220627358,2272725578171,7857256803980,39319185071012918438144257631,15217622789729,0,11947357515401,
    43386769780133,238743374015858,47731364081061,35187358445009,59184162811301,3137322627260,62147858017700,66422021565861,11327825260100,2535540666785,0,2386106004019,
    39123796635089,2926634348732,2592381874599,118397148867983,71939628477854,26348970061319,976014555389,0,170135499320716,141755546611090,5995545164853454695670230737,30270711410136,
    0,140363440336274,114267286154654,185268531375503,39533645919804233578667060756,31206957001168673844955722336,0,0,56991281580841612297696718509,0,17956167757430,85871428644261,
    122185293245861,133945433795998,4497535414289,2463868400209,0,109720576732581,150514025115044,50163151767431947884095878127,7433831307406929614933603605,0,1729647096966,1388750845205,
    0,5997368192804,5284722388979,0,6460754898851,1923574936305,0,31417014693365,63259130473937,71223912443331,4903393046429,64300945255889,
    126676302310844,10776257506946,55840799206865,0,60025523416529,42072073580039,10780871241346,27202985056534579793396510642,34048032974779911122123238952,0,0,105955769462225,
    17060717407874,481724222936,65312611380696,100607780203985,105955769462225,28733465439803,105955769462225,37272699284999,128858682568145,2786745921919,28054441176590,2944250425604,
    0,49786807922190,103468714962392,33943260769799,30285710241300,2719771275746,48541602950663,31529942134292,1377409447436,0,38417744276999,54280165797369,
    90595641011690,97285623000548,8058650504949,53108371178204115082196037530,0,17463756467836,16198469168750,2131394310776,67564700970503,70869829299701,28519673376296,2645028778850,
    0,3737678524737,7358587612956,758934158846,927612287600,19266501881441,0,81287423471096,83934499057145,13189290929834,94583031606776,19493631831656,
    28733465439803,0,7562330124060,8151646613276,6894026501981,154891553091061,84341900193287,37368715292228,20714241404513,91953202998791,85330766081541,19907777408609,
    9996955823881,0,1587594409544,97601202433556,5575085666321,4535737135131,15579389898460,0,10691348016849,21859940707937,104054894112276,175786854198791,
    135957038771726,1068037585143,2132853928619,123320322240020,99057800326676,658639962551,0,17967240720012,4213476259977115300062191276178654506242345303071610932219,0,0,48021526031931,
    76508181835319,22301550587555,45708970657450750948308693805,0] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB11777 : rowsRange 11777 12033 :=
  rowsChecked [28736435007083,1304093013576,2568910549474,0,12847908138698,0,0,14827049201334,0,138540126055971,48055986433640,32269632810593,
    67574196874814,10597009731407,735429279641,0,52488711450180,11901505384181,44590316924513,3364469355521,28538950397558,0,10658192632479606388694200517,725883043799,
    0,8117823745996,0,35077232799339,26736272092832,0,41561861664353,27933997543082,160815906827831,18311794405034,6279057649691,53702442364520,
    0,18830327820035,0,0,64827061972577,0,48182385978984,74758435647073,70572151156321,56895146569313,17153629630166,21449469341354,
    1388750845905,89335151996513,68056575389294,66083574787688,28184615595683,85451394264671,71616197308001,69673345363553,0,21526644534998,3375324213631,0,
    0,43894330895996,1625812907234,0,68973668347499,15261243551516,8225499918431,22982252227311851794400816878,0,0,122128737250913,105024617197166,
    128706177674856,22347436273361,54679631310466,3380172829089,16093125029638,189435740171873,31149233548970,69076764339836,254006798593633,68918219648636,2984264086230,19507085882891848762620129486,
    0,138307023416942,171265008610926,14276320309005,21300454108881,101787637919356,55336358653610,80643715247756,55336358653610,82648844217989,34138616087506731879517664818,0,
    0,59309236956824,0,25305293008598,3865822900496,0,41412057902762,996566645820,1375916275391,0,3247733486131,19738142977781,
    0,4187828007172,1395931494674,0,99883843333784,42225232785120,13764749438772,20384820768540,90193944129187,64855851675299,2454171169446,0,
    61678498623149,65562189246125,28154450161379,9946295621678296070992442126,76800113293431433797295943517,0,100837275741856,28202416221941,19373238529816,83824675401398,21374072532739,0,
    1520871421391,141894529068704,0,156617140088483,4197340689032,84809816747693,0,7469489985004829915683501384,0,0,19500846034716,108507164585645,
    56464609652426,5004828094661,8201726603239,1133552614091,9402790719463,177082676031146,98112471314108,52233110564566,11006961004414,0,25708449509136,52491479690961,
    24196772015881,41012364578365148654165051550,1209654065234,0,27435764559619,0,3271456469550,156024921140924,0,187498626035388,56626962771689,18626359360212589455800808405,
    0,601211553506,38788940181251,0,47561897422595,1790179292338,0,96541821906641,107518567132886,22805272294004270824884809635,5580165483158329515019619795,0,
    0,28005262880605196608073649382,91864300531424,0,10951998844903,111678964379360,161564187438806,10678631028972206420440133850,21488755984946912248591298748,0,102093822111456,44893162450697,
    78236352524011,3120746738501,10269468143564,21089061187421,81649358352110,41853869109005,11050313330606,3009379578656,53672545365788,5157668532530,3416663274128,0,
    216632244842208,1005055918469,21646316416847,75393637822211,1005374683805,5027057906146,0,41102518267700,8694377593132669514339595007,0,13076917137306,0,
    152670736232181,37319910371106,72128103722761,1250171041766,845303267738,0,84293531479811,18410727283756989012166848520,8636340383791,0,4591467262800773364922209379,1404437542601,
    0,15106389847955,116770782326531,73817904918293,2779145843356,77981523390236,0,2177850422861,0,7458042949899,42056808088734936657481969490,0,
    116288504475413,159462170046221,95027258732316,11467361366094,19967000981411,15743034863513,0,53108371713514652907339788186,22805271741511417347188993955,0,105761237643036,176556307656469,
    205863235104528,7101542347256170035141423830,86588604296996,0] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB12033 : rowsRange 12033 12289 :=
  rowsChecked [147580545675036,98132620750628,46640123621213,4125282546446,0,18377946968039,20782524673946,0,1661749705199,1010089082915,0,17662616809379,
    60765985845071,1594355627504,0,606378938413,7344998068442,0,5863486009892,1415309178839,0,15983944733335960386712262479288536259377945,0,0,
    24330167660441,0,2215079064614,9509242155314,54349959016274,0,64888667909967,45714155515741,7544596607108,4459132367214,34735560365174511255886509457,0,
    5466822291753,0,24098591748003,25605068304275,109044605923151,34976217182109,110702698180431,877934953505,0,97761022193501,15476109357043,506185410380,
    1013427747906,34663489875848,148302804823890,38304128970653,6285047116024,0,15243577143323,30978877697946,608442533791,12208247400320907522764495779641110642575191,0,0,
    44186908766078,28971282476974,37538702045085,9538400956511,30468850331546,39593540969759960319697891225,12787661156525,0,186990108618589,13196891009051,0,12926224183323,
    34397654888346,222699255246685,36388271566746,58174174408580,272848803344221,36388271566746,609516279078,55472824528793,0,667733214358,2387884389359,0,
    54349959016349,70088715677576,183999771193196,15281129931837263054662284101,0,50773442441123,7293559124165,8746113708220,0,3918503358986,0,53394077134749,
    23251308785639,27472372445145,12821484023858,45671172288419,2646320625529,5671202337074,5496719290871,74908272963485,42682244149170,10059467731127,40526371893196,16723605166266871835709681861,
    3462867727062,0,72550554021786,92699000582051,5048868286997,78313125064611,30100137455586,89224153935770,119616282046361,70600806641571,875149934194,1345599846467,
    9093251084621,89512906600349,81020598628259,131549144035229,89895896887211,1917283481150,134426604351389,0,129970961657757,8207934173381,188678836072346,18755266555931,
    135717460127651,0,32291761958882,5399327551886,6737042092325,0,15203865473146,16868584730671,7205227081995,11768143294736,5515274891681,34149368868861,
    33301263822823,1626903426677,2656353399746,8234257625471,0,71108552306636,66133705109456,88937028661196,32946824167834409720587759603,8107788873281028409222247425,0,0,
    14332076138827031035187835050,3067562963747,0,115038350225341,7841922429476,25707979747355,16430649061484,2390132536424,0,49552111448034,84932575637456,1573467993851,
    90275833720780,29139004305416,24773589479471,5937456755078,0,16178453950586,5393338085807,0,49588886701898792222272270414,382546521235360731875371256923952485781372,0,0,
    1548956481290,6400860238190,28050632749083,1598633818211,68606062768103,67108998230003,32641050838435179165384716315,61576219352045473176257310815,0,17482578732522679478020747647,0,105444550914018,
    2900797436831,40289410494491,125444233900002,93340225777639,6541352644991,12032384446694,7756912275798,133592021741538,10629691748553,8005131186464,14361656578514895141576126736,0,
    45370038038555,0,162140619026410,54831481892872,5134012658186,0,13432812220572,41473714171931,28013689319502,52627626799121,19958813700191,65408040185864,
    48170591596571,50731486320253487795526447352,0,45237162487835,46251613630491,50706350354459,5551077470681,0,31045145639799402284240089259,2262088824032,82427888283671,0,
    114423968575496,13328558600389,17349923057834,28187367059564,0,42188490682418,4321726968486,0,8704707539241,86856200892443,105071593402395,187558118043656,
    745512387356,53417582014511,0,847769523731,0,15893576823032,23279746166981,11692629045496,139621400850459,117755856564251,24104430219461,7061026910829,
    9451864076678,38913482626973670931920073594,0,6324658123285] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB12289 : rowsRange 12289 12545 :=
  rowsChecked [16169343922403,15463744549052,164613681328155,218264198197271,58996627091534,31448723632293,8455146451316,213521530892315,724121436990,0,81425718063164,117253194395698,
    16549230424252,124888505397298,152956049567785,19234423845136,7638683234687,10847677534425412714140545422,0,20307360362684,12504394641839,21429839999224,60106792251470,2903381128175,
    0,20340965126309,48363865124966,80305956335694,0,38556743512196,1896932718101,80305956335694,10955270402345,40978400424044,173652238676025,3101520049156,
    23613428215973,51769975517286,7001115472354,1861499238005,17582606266565,5998760702534,0,20069744652560,30406246318555086311741469175,21958439743736,20348934303932,33844842533615327240297394364,
    0,155875234820174,43189234913901502620233642314,0,8721048547949,5590487151143,0,93937477890141,8077122220524,34688478873055376368212128365,0,4764947460744,
    805658710116,0,23209351094955611183734862021,70962523418740,55444638806166,28795373367484,27016871030981,0,12326807810354,26827758252227,180041270964319,109670530297964,
    54954291114149,192287917224031,100469921820780,5831508636196,740881879166,2282187929007,13070927671679,0,60204200767644,39778946920636,17642500927736,29132545077431,
    147100264312943,8318563135911,60976400791046624248051282453,0,37254160461995,8098714497527,40300198244549,45073098092732,20840322780581898968557964158,64863988625549,0,31550141903036,
    0,45688687702181,24551358476506,48705281470634,16327318188320,3533617247135,45113145307324,0,1217824569968,3119136126466,38888848502981,431895895868,
    6881342927354,0,21429839999224,18098505658671,0,51728502239429,87608457703580,29330896890115385061319664311,2541077148881,0,85091170660523,49477419282620,
    69329513099435,1457453545646,3123179435541,0,76343396020412,3540730787258,41086831571162,54634399936700,4374575198990,88840140239018,90108833312939,40104745694968771685543588206,
    88840140239018,0,2292707243736,67328830091461,0,6609122017862311364186361166,0,23923236286736,1876615510076,3962090566915,0,177917929730219,
    30995369701669,77946660335804,195448358842538,69303088984270,177917929730219,6114221503085,102193478774981,0,7305068295049,89188116476101,41503913160971,84836106645699,
    1461463300321,0,152134452523196,14132220801414,33323879510304,52425830445316,28368779096336,33354581815571,921673154486,35309999894776,0,13584008491406,
    9711592157666,22783023132975,48549285162200807070165385017,0,0,42441038115112,0,70369784377574,20301823881546,44967888171296,8575254540810,2072808273480,
    17780845850966,64239121215736,104827719790822,6486323376749,0,25740259111245,106911517126886,61749634019576,11704926745007,0,61603420582136,5002647057446,
    50453349937412,9005086814711,22771383561202788675027482052,3856998085531,0,11101987156616,0,27203601445247,27980021597307842313309926686,0,0,152194934386918,
    55377899041028,31863606023387556667627419820,3850471748535,0,964455054971,4570851849254,988513583063,35279113040175,2215750153944,30666452382058,18864133910894,58798370730256,
    16185785594338,70285478867216,4901996045733405208245973919,0,178913909158136,16245546037665,17577002676607,178631800271096,58033832997152,121006022734084,63202507370784,3253439926884922787027090164871316709804465811444132239982,
    0,0,20792507117951,0,122538034213136,745512387705,101062610530576,90532793561376,19382298227071,77348770689312,7355567714925,1891698226969,
    17623588390253413310725646558,0,30062422274413,10106477490773,84020733948201,23763181646241,100711245295904,30497455485311,187401838276880,0,72007710421289,3937344173039,
    235191167627536,72064937505074,19992233914766,30742960829447183670880255962] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB12545 : rowsRange 12545 12801 :=
  rowsChecked [0,27610935472568,105201885262121,21684434252207,1894734903206,0,178360563020064,12618530042378,912613457882,62130745258305,8636457824943,651979411901,
    0,189401195884840,9482063065820,0,16688149087117099574138779213,0,23771318595982,1896999828438,0,11726200254986,8069673137018,151768122011954,
    66060791329098,210175197720879,36907123749281,86197359620429,20040048980399,17734255522238,0,1235725859693,82500449743178,0,10877726110418,3588076090901,
    19545795671184859452221174288,36095089717646,0,36070300128206025663382042031,20146295560682352843291643145,0,0,125316089524554,57662133776767,138357925491018,1007941598843,145973942694221,
    0,1901663893369,5282491020191,0,66490975924590,34311990423950,13317183648284,46715956638079,125608801612118,49508473909631,15603867857459,26010573615535,
    7824910332581,9602657694317,24520656171448,38538691228046,49863427338623095214509666747,62110595821951,0,87391847068014,20017584288284,22599409501298166146390839837,1058222914983,0,
    97064717398382,30273529983407,10232306610863,0,47049873568161,57405996020110,0,52178302574817633265774509560,0,26041873210048049528776438822,40350898795987125394454098423,0,
    80153652769151,66749915476366,4026162754679,0,81872377885070,1342445731457,7842929062955,29855978631641,210611371782516,107495162917254,113798983725439,3405338654285,
    242382721266036,43772763189691,17181899239946,14212197790259,36023367119291,53675514933671,1768083700430,28337305039321,24610011623906,1061091819021,26529996222986,0,
    0,42126892016911235978016862690,0,0,12328233874019,88892871029153,68842118197671,12763324211652094517105931670,8465112117986,0,105583399154081,87606897422753,
    96676123521441,230262692655502,97849438122401,117535773045159,22318646571541,40350899055690880526858596855,0,17490096698000,0,84298715640239,8718330639371,0,
    67315408318911,9571905057455,84298715640239,0,1002908434547,18930739458596,40785932202466,1915119220715,0,3192385451414,1898191010066,0,
    72307435385279,48295867068898,40490686755296,1348519083083,1064698920620,135364886933939,1113487064504,28754319520256,0,21802914951731,11757120664313,20668624155187,
    11233151431343,28002951901706,20578782163565,20675133714995,1468944101323977141719683492,0,0,39444409233911,12733286199944,13187579654897,23951304969561075290684273407,55924483961314,
    0,30894320529936,245401361854911,18791807332937,949003239786,28095125926436,16113157026404,71592340107746,0,36876169785866,52014235005431,10108943741753,
    0,35845128058620329928123495068,1494581526640,0,52016661857840759333722272292,0,117149024661986,46525501682186,0,20273168396951,1068222137300,0,
    0,12032384447261,43636465086986,45621444620821,2604662797908,7884201014091,18867153810029,12205609202402,35321978827300,51017819370035,90893671477751,40677584941604,
    18032319541896,94718373409271,2780907451916,71759273406986,38300270211620,99541890118135,27500289733199,59711135166986,143355187048951,109251385111031,46123569918500,64302539092496,
    4878394995819,6055249589301,0,22485999301216,37816432079411,25729723019861,95234658677258,899678225873,13769004039376996727049435835,0,8441959560005,0,
    120115404222986,50793927422500,24026047066724,88016462819876,151119615504906,53604647973415,8932793791336,52533154296371,1929765730583,0,92258414113316,49670424375859,
    124518987215376,188088294846986,73950780469796,199751060435466,13946077590409,0,0,4752314217566,0,1788635789541,53597000828255807972281692768,0,
    1306945141979,66086611464755,216631691194901,81414208893491] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB12801 : rowsRange 12801 13057 :=
  rowsChecked [12588010366998941438112344473228090829455634,0,0,1711024388621,930934181849,0,7793033622485,163433286742561,33308075373165,35131070886500,50507238355555,0,
    184800296055332,6111402931378,231134000591396,15394991518577,42850653844068,0,26884398133896,34875637772909,0,1075520226845,0,41128506176156,
    7696061313986,25869460451996,29456093688495,522627077591,4089278641489,0,16808807510738,61275593781869,8084621636591,16020899115761,0,14524841210617,
    78606642459221,0,28301720564450,52775685730925,0,98724369936981,193040593465922,2083075930811,53231354917485,467077717454,502897072394,0,
    66978186277485,10378184504168,701723855196,4788553004309,0,28811580158623,97410697146980,11492611077047,1311642762515,7550502188015,3523819353776,0,
    43222957044375,110869379822176,53170285851269,9711592158107,11870652085084,1127177272896,1079295098681,0,31449059177201,21691850635153738420625356147,36417733535351782008917349322,0,
    24012223749689183402431886613,1319947484226,0,124797757436525,191577452458596,36756195914406,1944697452719,89674068537976,0,37228839612950185968509399832,0,102678826857096,
    4788553004309,2810351466133,0,15178364105576,19912290480881,42468133319334,27218684162768,97983974617736,45642852348591,54529055797926,23732378678016,1514529635027,
    7117029258296,0,41028086456262966164435515117,2920731799877388937038151096,0,0,25300092072674,42921806017208,1288674755036,9743301096351,2036519155836,8485513212885,
    181281996419720,512057432561,0,131782850654864,31270146945777,1780414954187,7187745223718,10618400682907,70433856565926,35229379624719617959540044703,127347474838172,78979818074790,
    503148730976,0,16073920529919161833776760616,8455968535598,0,0,109094350369445,24929953133312,104407467307685,6448926962836,147968837563046,50824025748167,
    16967134098331,9765178586231,0,651039890163,1567579192071,0,28624665195278,10927604773787,79617050292935,21888982070048,2500576950210,31560327747502758369263891359,
    57645414194856206630570177277,0,89650983088839,164003342987951,30888633053951,63800984220368,51508485829346,36185015595790,0,14528330871656,23690083316570,1265840963033,
    9781804807316,0,32713658610461,3696456906261,0,16309316236161,17221325697884,31488066204451,2630633928671,23819456474356939784257025035,0,0,
    48394724156283947722486068801,41140550298971482501691749524,0,2481081825253,0,186500247466695,161745683362505,2829980809535,0,14473519707023,14289540756448,49267737637625,
    1088858112304,36122570797859,20674580067227,1089176879066,534706673612,0,1364574879385,54197504455424,1940419263619,1089680195946,944456614799,0,
    59159198315261,38442658444067,62636376994574,52018613859096,34322895614768,11848002843659,34955122043912821123638641980,0,0,30146336445430780953077234412,0,58831136633624,
    5831005320401,120705240806129,90814147474169,1964175800684,54631581365006,0,10137674281640156397370881601,0,179846655259377,3711858390600,800625542661,0,
    16815283516373,194105393033969,75132248797976,2201086867696,655318076646,0,116450505274112,60229551141667,171034036679424,3278184134300,84578207281955,0,
    34273268609866,70612768797464,53984148599627,14994234160139,213182815679232,9839937860726,25585841615720,11700027798511,122456731824920,36840853746501,1811419249388,17865906336736,
    3719559132723,8475245556834,0,134107099050776,42675801699176,130225941787424,63988134064944,88960516764451,41257892256116402632993554437,53058706596508190106208712111,0,104280430228262,
    14235048358878,24281984239240530011271215816,0,3884123006685416017170021354] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB13057 : rowsRange 13057 13313 :=
  rowsChecked [0,0,12101573686423,1868118387461870558233086616830843037963686,0,57847421350730,64203234751294,179061179560739,36858973139810,20806952301495,39678703055771,31964623025051,
    31355542975361,59929113538901411724970177372,1682519898856,0,162390884758317,5045093414501,164384756216621,11188708586534,35321324516251,0,14993730843679,16459036111840,
    75272825090890,0,8746818352414,81535558497099,5927491089971,993395753399,0,30274536616859,4996473042809,0,1390915109060,50163151767431964748972831727,
    0,15363785896943,16950321087606756230117209144,0,9245923751039,47610652013467,82294509417308,80930622419804,16925073617903,23807924317893695780276942398,0,1099243211166,
    1539074702861,0,77181568955240,96155274851164,48722796884891,767792531810,1833078635096,910751187866,6854902036040,13065240196134,0,8182466360831,
    51104725349249,83457170486129,57736436816724800255593297122,0,21792395637743,117696968536936,55575702418316,619884597293,1896672447519629596721953897,0,0,188966900872034,
    137966445933416,807655196393,1101441024071,0,0,17994705024038,0,188809715135336,132114116785018,73379096834953,16894002213922,36655633281975,
    801162417548,15440877204518,81614377857932,26395409396693,17766870430758,63608177548975486011642491861,1896932719412,0,114082317349761,0,109371677750153,23157238936559,
    63919364256667,6630775207226,5001892083691,0,121026977477513,35101274551270,636292714814,0,33904840946645,0,94553973470099,50163151767431979728057152495,
    100058796143515,100506194162591,65208005440424,17895350350886,80203917308831,700968881192,0,33122586473429,7734900569371,15278208317259893409294783031784966549691273,0,46465523135426,
    125159893644191,31174852359179,1105467559376,0,34008339592160,5394378274303,42331080242144,83097383089069,28979251655663,10653532173479,0,19964987716646,
    66737299010498,66207105430485,28804651168769,12615023604995,49534394708966,1484934626535,0,3670284449891,22314141204360715346617840678,0,664310664785,7750755038771,
    0,21479165015078,18213506581158573092221499992,24145433736238,0,43648913781743,8355607229733,2496500086986,49342785420533466151876834335,0,19122584500083853763688426768408117273187903,113707547898818,
    0,66174121423829,35696765056008,36140220429323,0,603912688127,56107691160544,0,38117214008324,171910444889026,63984912839654,13089332278439,
    48145828426783,0,112879474848725,70106499527648,37669299453294903177536091429,7551693371036,0,61761612952584,116992744895456,67799934317551,41965169161250,62302527173615,
    26783818724405,147688758719445,63423412974575,26876730946616,0,6176347534832,105105701483494,178875657106389,2647797020936,0,35529194222630,10534917256431,
    49789811045384,0,38801908970534,0,72223834518529,37236192064543,38915356505126,19384299398163851376607639061,6004968273599,0,12331840976093,39135205143590,
    38447574168664,160801914631151,11348712895805,32266042487906,68742293763083,47353104970790,48650319311903,201107750007791,3962006681423,760393779934,0,47608001213489,
    62576515888162,2004206239706,6458540308030,100894821594116,76326031602726,1350834339557,11427146380565,0,7416939622439438690488956923,0,108545332753416,2566461078569,
    30143053575302,9173580395849,1114527254021,0,60219635807288,77373181539374,1114929906278,67716434113574,230816508556292,466305967595,20298552325271,13160601892066,
    0,32351170081920,10487001527603,0,89183737623590,245641175381003,79275751388198,108339174323234,92519316599846,88947833189414,1562797685991,6775747130981,
    102069897802790,122550499685414,175300784698399,124807471445030] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB13313 : rowsRange 13313 13569 :=
  rowsChecked [3350410049576,212865357198364,0,16632898401557,157250396107814,0,104804634342453,47341162242871113994351950413,25700279006429,0,23647804732637,37776753964136,
    0,15549039916253,143863134041137,98070209508408,134849994175541,51665168249950,19010112468245,2268581608111,3333397952479,2908061972604,3803143223161,0,
    20808663577817,47971580261495,26461293524135,24380497762708935756063192435,46304060434068751210822776017,0,0,55388331097110388227478402182,0,5171006420756,2463063095710,0,
    67862093902942,15902837847323,0,0,60020825797751,7841754658244,39211877020806,61114404874660739651389633669,0,0,34738333037716,0,
    8144163976748,4707519051869,0,21000259384634,3597645394431672985636059101,0,0,507024268796,11923083161267511527269743676,0,60020825797751,128096141325416,
    65974808097911,929508117374,149666020734046,18293926671619,42864276944023,3715918477285,6159989749320,59494948596697603500991853732,0,74231714952326,17669361251605,68207670998164,
    15400829990256,55758087533716,62844431250565,16397346288969,7412492809730,0,10110202033568,9211530458564,0,5917223433845,12810092295539,58576861148308,
    125488727078007,6401111897680,1991120010176,6138349432648888972459661860,14613475243337,0,14166983194031,121492947874944,93779184858246,2024271789086,78048514815124,0,
    43116790822066,37120697709789,26661626503289620186032788452,0,7645528340045,31814970258641,57139691271335,57736438703834965835031524578,5627262810236,0,1697082522749,1575967803746,
    0,22106901329225,110577556927636,7432407365171,1126103531992,0,31010670523618,45115376678109,20889378764059,1435861270130,9857634777977162645311956287760522167734203,0,
    0,3952477222871,37461191308506,225611461178516,80541206459570,130025705714852,6282496980671,4735335676249,0,0,116483724162215,37982509741298,
    14708764590120259205408670906154494231333022,16573305949014633434809646821,0,0,48510078563537,211368510764196,42929120883936,825522932111,0,17379820057929,26410274010389,46883326145757,
    11514706671023,1399807033496,9074292831786,14460366370208,24878732293476,0,7652222449224,69238160221573894242949936354,0,84782788654301,6552425608994,88887586206929,
    26536958768456,9163128190485,27145216734491,13309197694394,28128899976068370166775297341,39558343308565,0,1130381722085,0,0,626226385595,87850552931545,
    0,34759170340126,114670929196253,41400481625347,11697813206549,34494727861525,105844939175130,45938752107797,162854472791249,10184944530965,32063287104052242001973753235,0,
    556466724059,6112325678808,0,6717010097855,12906695505338,0,34035569014074,130616548930781,14269525538285,8801847621185,25878922802513,10439371011586,
    6117744719684,4244451112910,0,2946213362189,161590745773289,0,10048948418099,128775836677362,205121027847394,145965184988393,58271046055219,529086307466,
    0,803779660267,6124086507605,1587711852261,3402754963730,3013439666474,0,8725427402312,8567537022544,73545006724379,9376769259164,12109677082114,
    2042844167984,3906932067523777303093983191,0,0,28719091592770445804180616920,4746828068774,0,1520871423611,86987516163355,0,96533768844565,0,
    99405004813598,10224203216471,984587722551,4317197121531,738247855268,9304358794919,0,14218187257311,47055795926330,47510458479939,74800227693861,27380500411760,
    0,2158901313406984501964498777923081699990338387488633037204,0,0,19317269738912,73869629076797,78029254571322,92472508167461,26845407522713227188819211715,161011277509915,214421863413013,8875365381788,
    0,16160133232112,122225525011749,73072929420617] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB13569 : rowsRange 13569 13825 :=
  rowsChecked [9829955417816,12626532775436,10577783043656,6842419787501,0,11936334886556,38515219903844,13317888292453,2141208984641,2505861773936,8139567019676,8245766797016,
    34505851155859,47841555976444186549901342112,488300897938,3327106496786,22445733983711,137997030798644,15971825759795,49905070519664,886592002166,31894769834125490237141431724,0,113399820203331,
    25594297333232,221903411230004,88272583800136,54580858611290000645775439300,0,101524470510920,20302256495184426504797829160,0,5248080951321,4792076220383,12551639283301,54990580233584,
    21684887238084,36012124807930355709814781791,0,55932486694294,3102375688624,32194437330326,2954467752693,40420239226259,77064933750131,22697392223684,4061814340079,42719539901871,
    44276230665632,96098853074276,5581427455883,19724480664663519749822494259,0,0,12661513271021,38562279994771,52794560099756,12949376743001,108591973414244,0,
    10048713537215,12576553449032,0,131501681292644,45344436008342,30423568627130,13796240275021,10276058458087211488642087512,0,9819906153065781886021812133,14415386654259,0,
    2059621383209,0,0,19632547182071,40063320733103,15339626706509,48766384092612,21587680048621,7930153809905,33971813975228778771459880378,0,45037865940420,
    36879860774340,29704581035504,62130745259411,42383710369199,44046718350767,42664879732163,2130639338645,16337585845832,65724173268399,142792781215112,4049785076210,534857670161,
    74406114112928,0,60018275661228,49120165246383,829096479293,0,67130892498351,113911676286355,51929023526330,45208238568906,71507766162863,123405500167569,
    70415233856943,19047391442509,68005354550703,23181549123134,1409974026662,0,12167222933138,4361824516321,0,33146913437168,132447060637088,34677851174391,
    48752995874255,8651557320449,27792280401470,63168919385540,49573988939248,18670424176179,23358464865843,89847511397807,169967341286816,61126957273399542352596448719,10191391910866429424446644143978167557711156,0,
    50672829478366,85618965099962,66902772692420,689728147616,0,0,9125480118041,24147212121626,95374043788739,167741591926191,39759837672944,18067887240788,
    1150329834236,22430230296326340279820899913,0,60456999859679,0,14499927045779,930615412793,0,108215694013892,15006464751260,100659621803466,9901090813697,
    7489852553076,0,41682909279764,36075963692616,24493074429491,0,56881993233932,14821915375271,174755390961092,31105310799405,7497704290199,11753429677769,
    53793290991088,193910156572100,65671224374768,25571543711784859344991964200,0,0,14644932523676,164863007536591,0,10938426079010,195341890631119,115571278493151,
    5305559693591,63897872643608,20864816920211,560275151786,36949905651226,40278840849971,33841926387251,0,141488050681311,57314727516928684780920257650,33472643085904,44805115622963,
    38095101638228,97254635484656,4270019590369,28866206774849,0,0,692899042889,28119218009672,30724803540557,14394378010421894034594222690,0,0,
    49469064230451,92053899851266,1617759846111,693318483854,0,68712598091276,174393472857584,44498713327151,73135743317516,5801863297064,47950038316606,243350749853168,
    34619114141301,135712326301186,67590453999155,42793409984071,34625254602312,53367233590835,23414272255238255029602246031,0,0,44144630183486,160117353887234,48064442152499,
    1337966215490,4861466786111,118389582345740,28432096310951,40291284942233061443900552980,63213328676403,19590587365020,6520901220410,56416984713529229047825970973,171110373013004,0,2455479794679,
    2137333447973,0,151392748582421,154472105915924,52956124689982,5793776679011,2549432205811,70231020025409,0,2549985852409,95636305229363,53673904322125,
    23498772723391,84582737131070,21104664000191,2087253459371] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB13825 : rowsRange 13825 14081 :=
  rowsChecked [0,18325602055956,820993084316,0,40401767511674,6812992550906,58243665638984,45253771933301,100579477042750,84253853365819,151010798482995,1760433290884,
    34236174186175,0,22449173313215,14335644546841,79646309758536,114599760246334,129423235888702,87102020662856,32787253701718882726614939912,0,0,28840372095458096077802059411,
    1626349781093,0,7919080847325,0,89482875385421,106682206139976,6698471274946,28902093239964,171932590814785,187013126960705,2247542979800,1013427750765,
    8530543261646,12679901100006,196339078018625,168847311124040,34931002586771,1523522224129,120275509196372,0,24433785337350730875379136350,0,0,20247063049953,
    0,23405155858121,129655919097443,0,0,77536541292149,36204158400176,26106203748056,132516031772261,54729811965596,0,3493872024176,
    0,28056689222377744533140034659,47294267274899,0,170796571965029,1763218308761,0,68757812688531,13471852803961,38145533949656,25877144418008,43505816575256408150790655115,
    0,0,9094559709163,32321355768884157783906203352,0,9562342045646,0,3289525533416,27785972168408,0,10499768989646,3126585212387,
    34525849597631,0,73512919695678848523695049211,65348934055580,0,63730872235676,0,1478576063705,31060465301208,84038937228946,72956663314076,41947754411711,
    639715272654,4157696129772,700750779221,15624823431922404609864426527176817947726577,0,10505406134222,0,57060888688319,11487124928611,14985090578271,113444867028629,10505406134222,
    23298570205049,54848259110601,112467174766236,27961327630105,174036772468371,49817510229741,139140263851676,6247969470689,9122040788987,166992338237077,0,22981682149149,
    10799493953503,25504153351970,2573792722099,0,3620355455760,65763465508576,67645416158911,0,198368533952156,215822995830428,240456025781916,240049933268636,
    77228561938111,14285229012860,37126991573161283018127587673,0,0,18638396471161,55893228009176,66402123790028,113636529944255,29921745319709,67629259699928,67144280717016,
    61145385809618,14297509935071,1171905332380,0,0,1797326389778,0,60732028761816,9958790997824390691043694545,0,703569355336,10554882144281,
    110005739075282,0,37309072291595,10557902043176,0,13843602356134,95717691504344,114828517586648,7781960661266,95531665733336,4459686018323,1578484383961,
    0,37954777003796,3379115867166,101364919187160,165689604191948,84154951677665,4238931409421,0,40291284942233133590291429140,0,2020312366649,107263972882145,
    3994504149557,11513666484488,110680300599009,160979669235416,18365498275718,652633724414,0,55712503838489,34784000620349,7671513052479942728420964476,0,202456436848347,
    0,44733359470361,128462052407021,56385790293780,145761039824621,13880210241495,22507960678265,57674740886615118611923089342,25292693428516205850779465726,78781746263809,0,31773446649716,
    3059644120124,0,18510403090366,74854619428619,203549539579629,35084178569039,35754784541239449379649107942,0,4436969667059,58905778468637,19146091804625,706639583729,
    23096773851046,0,18015559104491,1492266271366,0,21139178714568533669457181135,10004857895011,14377335928799,5421322484336,0,0,96164200331033,
    129005785200404,19866505459671,12237484185028064264295827029,0,0,14311485356011,16685343979458,19420701276119,1179522188538,17976535300045,0,17883270756331,
    11808391837745,4349040278414,105760214234914,128249703184153,21464686278558,16044219447291,62398039865147,45021910808436,10004857895011,191688182085401,15821854226399,50849290544611430461511586671,
    0,24328355723202,692311840716,23964340467686] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB14081 : rowsRange 14081 14337 :=
  rowsChecked [1968571432761,18191099115479,0,46151789197181,71431681488704,46858193876831,29638126483358,76346113931072,31240585492414,502645419386,49194256987135678316982319281,0,
    0,12329995483289,53770477698445466283110578014,26681460930494,21712200546263,19098528397279,49179187492724,19547674653846977803523736298,23420121135071,0,25600169359358,32360062007246,
    1968659874441718996060869990238670702005351,1342848385859,0,140837262473024,27763943684006,27516361132282666833336612963,0,19803473459174,39381981214654,12469850355779,1070956824290,0,
    24869454493736,235361036941120,31336366618558,710666114420,14389902063709,25167166191565,64119432558461,50470966015868,86806238345054,32419520460734,1534259642730,71817070917497,
    58232039028604,52487352498045,3081890708864,9910905485576,3945179134667,28576128710590,69007457662841,56683854313355,154824310011742,69026516580220,14163528171305054948590787136809215499195499,0,
    0,12385544845411,0,2542352219766,8349432046898622731414168301,0,19382650550321,535713309560,32242941307137249076540618702,0,94213630867324,155190590191473,
    800273223641,5461839460976,0,0,33653635692478,11322708211850,11687690651904293456456453000865389203185324,13280334087900591800279122072,0,136192154679164,40633678968811,163759536486265,
    45218506225586,58099062814630,10664370256046,62893068400550,5467627600496,219475865515892,37942814848991,1854603804703,175648240842620,9432385730918,27243427589135042710066969200,0,
    0,44860178446286,97771491178406,48524842514411,12879549970634,63943137572774,38723290937303,58477254817726,151294014666635,57080350259132,159144644458379,30709234284529,
    92123424634790,7698913442111,9761806367204,21749664069681,6905653115309,28132582242525946755338493171,0,15743236192355,17386950375517,0,17865822451830,51695467902919,
    28768718254044906723110569353,71666579290061,0,1668141827208,4384798781668776554482818881577293913029946042422172618569,0,0,4089194756871,7867021146526,607050030209,64525608957911,42268518004703,
    158503100495782,4010677386009,41733928794106,0,39631475193835,0,52877858977751,68467734624206,0,5763980343896,35267117332552,48919274862587,
    0,5249389574768,60185913604055,112838521665486,121036775372743,11221122169106,21356154468424,851947048403,0,71400727525355,47049873569786,55460828821477,
    80351540033495,32249080723475,175330228713406,0,204901833521086,128326458947527,143815184758734,4731510471481,5496954174064,4541273619266,19838353291363,0,
    102897954076631,68612186454028,0,108525032323031,94260003092447,131449487374295,90849480292319,39412185967030669858557674569,35417676068963,0,1409386824555,0,
    109816408192991,90595641014251,201238696179671,115539921876971,11597267352086,619481946989,154775907743711,70459508930555,26093016856658,0,177409647196127,0,
    3794939165762,28496856365236,0,0,1580900303342,24780434585693,2786360049351,35440409196629,0,2795352636931,89857695168510,230951145715686,
    48969304520771,5059944872918214373789431699,0,0,3846780763211,27466375849695827995037546664,0,130675487291387,6118063487663,129616660412411,4077215825336,4556909984761,
    0,23132106668207,4557866285893,0,2159278046978,1679650996621,0,14559344685069855957117319582,0,90008673335315,72128103725096,5204846066342,
    25137841986560487660653139316,25479028717954336378864023720,0,0,40794286332737853462767745253,13528828229896,0,1768637350634,0,55491833116739,3603578240179,1681764925870,
    2963158351106,27254688069756,0,560694589836,1201601005211,0,92867510941736,1988536320494,1682821891789,0,4669811302584462406754259265,0,
    0,38883060365411,966216666005,0] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB14337 : rowsRange 14337 14593 :=
  rowsChecked [42727475525731,67514117666901,145944851003432,136778065393704,51410389448789,7084615678745,47698183191498541942192491725,14132808005900,0,1092280666123,56631257741411,4573787863874,
    97501545773123,0,60413261658236,1203865930865,0,7693796391446,15400326674696,722510828651,0,24617796253921,94830461991005,76369216157781,
    140418486384707,55658497980515,0,8769534704213,22277590429000206553343604950,0,60126287378556,94830461991005,76106484955229,15670188194111,148687338616904,11884241631695,
    46055907407996,94669048395869,723500688109,30147583424705,0,0,3618677734460,30158052407521,0,229251898947656,43240254355624,15203865475429,
    6516371372656,110572137887837,0,79414717069450,77006247049334,16175937370526,17510934002027,34044326721713,142233361725533,17976330912804826514817310909,12777326393708,0,
    12579137141099,0,160169833019491,110278956038268,6523619130101,4411501853801,5364598717304,47121847826606,0,7143429721260170091452971717,25475111991521,0,
    7229973478091,0,27041684535521,83820900530320,40245437413601,8090963425814,891675496409,10331208301007,27119279159521,30980685017594059504434034952,65239191344962355806873861525,0,
    31095697455378,23470989654301,0,95107118282890,29965634517242,43214601992406,69485943863471,39888686692616,10243204910561697340571275624,47691081988336,0,40756907620581,
    8268986464853,1695052481053,0,2179662364943,0,146399849101450,50732213595804407070860523983,27033092861868394766015675188,0,14637030455836,13105337743760,9035722013197,
    35623733836050,761870185751,46673821155291134041830473240,11437095270854,90519690557608,64731213740246,3636562246841,0,29658527578376,10852494241749192848130980839,15470430491234471320550914628,0,
    9944778684941,41477153503457,113202268485804,53616090036456,3477564571022,0,24508341696881,44594598002244687255253825800,0,32926785373627871572369894075,20965949979087,0,
    28809516562751,29949528389896,15294781208990,125400478922927,7041884109470,1699750102319,7042387425950,0,3060399095519,9959223867917,48666073118948,6544875862749,
    23390308022609,0,3405338655995,40093788158216,32493239548178,21460005435756,53712508696805,20985579321677,20662903126391,2187816092745,0,63962464925921,
    66112465156321,20183678728550,43204485331263,42992874305800,30987165645089,52293927975201,2129934696729,30894152759626,148039553530058,29343334021478,43066123630856,862684467134,
    37270687525452998143639566936,0,19714990422470,68394099423506,4624807378546,0,10165348727571526939514568677648348028618584,0,0,24106091166059,0,947073867391,
    54153200511066471888815405414,0,20705685027311,32034667903283,125469584275693,77346807757064,76754085492995,10477522401995,158191111387361,132078733637861,64116211333379,144930416638181,
    144930416638181,43371555404737601551204366876,0,731369198933,0,27180430993107498402591029732,27517704485264,88943253010699,14965461236192,731671198127,24898446994512011024727554691,0,
    25648336746871,51326939576609,126417849301239,78663081015564,98507943852296,1895238222338,43474866944358,153255774533879,96574755584264,8578811746690007404904465019,125077769173256,0,
    128575315392771,109706181884168,116483724163336,96080532355346,133796301125896,114154039949576,17857920383516,50074889500991,2198670951389,1037821823729,0,1648361489336,
    2269848000960125251860055973,0,0,2395115373290,15814203816431,0,10596321868371,135351045732626,51590039877959,2449322557276,0,15572762900964,
    200433389811986,0,34649749338476,15997310351844,52548840995191,39275898878310,2691333897950,2256518791184,0,2202445824082,7586321546009,0,
    7718618397462440704621953038,1713373201925,0,108712014395711] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB14593 : rowsRange 14593 14849 :=
  rowsChecked [191431574567201,48985377093977,4770584607785,64718949595466,0,46080318257521,48252934175078,41106802548519917506168639954,45316787157350,0,56596361132396,10215116830754014204524511614,
    0,0,22105559153124,68543450200409,2781679206060,1490571773481,3676827565529,0,93500347529561,1716191773418,30157675370745403405020183012,5149330259469,
    0,20884597258724,114262840195409,58965975120230,8906168351435,1226515171286,0,9731859036875,2163589791896,66987396970854,0,2699638619906,
    10826689821341,12899330308700,160144616864081,26594991159746,65761401911660,736536582610,21659822078436,0,14587202124365,1522633033445,51725180352926,131901566237017,
    19573373942300,13707807570509,30157675776153531465567582692,37270687688243217961377086040,0,26337477671396,119669264496998,32006146636226,9024446928664583658161738072311027510299442,0,22040224751917616058156989053,737442560675,
    0,18684114385421,41000332990087980977011834309,81877511715206,0,116969474898284,11560860793490,22381024262684,29269497493988,192390811892070,51725180352926,4030407392531,
    0,2050360362606,19462219173637409258283746596,0,34143480068595,57727564921286,0,1723003324787,54402152937941,3200321077153,0,22114014870038,
    20671795051036,89759347128720,60834034235846,28816814651891,6978415901740,4773789056159,0,17675216501333,100427324471696,849480798797,38848818067955,36779700795887,
    26538166729229,38695071660531,1728321700816,4278089432339,0,4587561829929616092912706120,0,0,108735737379230,23985446206005,35759377627620,34602035439808119436063293934,
    0,0,18500001217101,18009099876956,13239572249291,1365145306920,0,88932884691371,52326224116175,46151789197807,1445524948356,19302438681200,
    0,10615296899892,23916204058021493639877771226,0,28887497062982,5451269815406,7430034678520263476525415897,0,1234887002265,12711089945291,0,27239471135260,
    2717539909774,45177633598522226233963462727,65409332034035,0,63015558855140,19494688799435,81406088722886,75101445831119,21542784219716,49672957737455,55100420667876,21432104925899,
    37617622071821,0,63972514478558,62696472984036,46249046718962,579317295014,0,131675224816066,14955931777694,161023273220546,121750830463430,32147964443206,
    4041732013496,1044823636530503527222505210,16085675948702,0,17110881286859,67104669710861,6152188345925,80455743322596,167420157245894,43328183745101,3855806906169,6686240685161,
    182379125684687,180237027523023,7877667796078986822787547410,16246636559051,0,24172377946715,0,98029373766131,40585410918940,0,15611870591663,98066585631215,
    107141583092196,23243004066501,17103348316829,57597373725197,4257805778793,30852645927536,11984217062151,154751547226596,154488799246816,107030585031151,54666712857116,5704572223294,
    0,0,182104532990436,0,204690608372196,17950452760417118649785006828,26055033240176,0,62296588040726,46656277572085740213781937212,0,44573288053340,
    16136913566471,20198073580235,27120783045764430052452227029,26070887709341,0,68006361184790,60254129764892,1896932722121,84868268571149,41031515421466042690051259037,0,4024518589880,
    90966484597270,1739310779132,29176635603659,101905816631836,127398561462797,6710701866050,50951918467661,0,1525414136464758817362571955,0,30852645927536,49551692020301,
    1533336896815,0,54962008635972,2108493416426,3584016006885,23056927963823,7825950522343,30763810568879,2710543810631,19158674717387,53284993070465026024439570572,42550123575891,
    0,154086716488220,12348252174288869691102346126,0,0,69198298495576,146516937292316,6032600350136,56979754072688,16252391144261,0,1652740346070,
    39779953556080,64707373316696,1332027082641,37092092557936] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB14849 : rowsRange 14849 15105 :=
  rowsChecked [16017728224049,97363133741636,5232461364959,56165941656176,20185188678347,7610799504425,34462213618319,10465962900455,96413627202125,30801358567189754914594110400,3629163495366,0,
    13467354217954784682661256363340209802201952,2742655402330,0,36324602034819,20448389642984,72000328448604,107374769617476,31824248060661,26512346593995,3742241931041,8357200694416362397702831170,0,
    16252391144261,5650331483436,6738333940841,12063288081344,6567187576588882825430711604,0,13729970273093,1248157780322,0,0,1112715316799,28064423623355,
    891876823266,1248728207871,168189593926221,229516727302724,15603716864810,27063914347271,78302605752957,132412080142936,93060046273136,3248505241367,11745494056061,0,
    101218303097456,88457049291395,135207751531100,31748549262011,43380864640322403493694421662,3850303979926,0,29754644249291,86941932468851,30548340783852,5037493337823,106795385240189,
    49218647505611,750428116990,0,143218855393904,12403077037136,9147709930537,126110322932339,53301215247014,126379932793456,0,2196053705198,0,
    56326734494366,63836988127910,20340763802420,68716973085481237872111533116,47091066277436884254485138674,11389884185536,0,11217011751911,40490384767691,3757106544327,22525006330631,46845157980875,
    0,37093266963147,0,15986391232825348346834075800,4260053925634,0,11597804223548,2757050254058,0,0,64330825480879,101172987837085,
    77296174119590,53769349905092,3340947701561,15298405088297,86523978463901,634665328979,2995337052986,1254264686891,79974321109679,2942270718698,11107775298538,41400397740780,
    151747335043730,580659477121,752894372140,0,993093766752,0,121077443345054,31380708801311,0,33469623188249,5272995118751,101700731943599,
    154119784381086,27446703307542,32012169657085,80204487736011,42683435334380,1173616609924,0,75307100945099,72117534079706,8794801192011,632551412039,17472449728646072641504957812,
    0,32202440063769,142796572867247,141767122893493,5082590494221,77296912317131,110440721955515,86266934737608,11153677761566,80204487736011,199941565725359,5684590558723,
    0,754655976101,14340174396511,0,32388465834821,100172797328075,66629538953978,2688817316057,10164979645481,127446124870347,13898816175065,130649767819979,
    59741879365931440961728036409,2265729485171,0,0,1442186284411,27951731063609,17338669356348953554277387233,43570228640543,70150237731564,7776231332823476858521665607,59700632632086,0,
    13857309342704,77282332916460,111659133713128,105084864183016,7170582133991,46223310469913,31372500110542341098354792551,2268447392330,0,78945038908149,15480102337611,27314733726614,
    3277949255954,13982956196388040533402992446,0,8971196841161,28500849343322,30443432852366,2743158718655,135964789848818,0,12765464902697,66355969669904,1591872603874,
    10345821256832,4290001256215,28921722583958,4839778966317478902184820138,11492190575774426039792453661,0,0,2777149358354,19859350656301212881540627981,0,45413631610418046443297193671,38130837109573,
    0,55852627147577,497671343825534254185486324,0,164446580259573,0,757927545151,49423629093790082155409324852,0,30294702832538,57271425973044,186582925589245,
    79946118609686,2623419728234,60918490741556,0,2275242165389,0,0,119601719425822,40948906081121,153480907995911,76222331632426,120829106993936,
    96377455524633,10833434262831,758934166321,19366590640818602372199629825,3039578570837,0,10183350697161,13627970873960983788940970836,4374575202071,0,76911120235316,126312354167594,
    96040837462836,17808343710741,4810631823286,0,1063507743368,8090862763434,0,201745737202457,96040837462836,17927562607741,95369010625332,0,
    637500678734,6189618314918,0,107692714638146] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB15105 : rowsRange 15105 15361 :=
  rowsChecked [2280677983554,41308777364333,0,6265870761443,131274333240116,4676162437130,2281718170346,34226376293312,0,14041170852978,131109094439732,175587993860916,
    6847956270815,13950506777666,31783039111914539511873289194,7771290352948,6341972213681,0,19319702436855,19030983326780,19312941218870,820808537510,6344488795576,0,
    66313530164556950879009258480,130441394797381,0,8611426221356,17404163800130,16847613213881,74215935406672291475992099870,0,0,34053067652057,204432407018309,578897865104,
    52538439121806,22530140158954,27695089990592,4754931466310,21421635943445,2633033073056,48351349324686,0,3155341361309,19572065320011,47480108497856,209899329960783,
    56185570999190,10932017184184,0,5758376754701,914022748898,0,31283065404409,3744557186969,0,763111693285,0,3661811958164,
    24482823551991,6684630072743,12468910832969,2688649544552,48451744185308,763514355449,59908940076328561100541937642,0,16817397447740,5855063850508,0,5559482859326,
    33355118689310,2801140777949,909492904656,15607592402051,9192320548133,24707806018670,5858905833083,35349106223555912951104815508,0,22676018052171,45250651372519,120020529068930,
    44249252903911,20132139121724,79107643685786,16056852692093,17758314052722,27784579660793,4333638796099,0,0,114482286181280,51560240609804926651637710040,39326381521878,
    22188337937449,4097851801497,0,12258826534073,36987906046940,151797985459085,39429947276252,6378462658051,25879879105611,15055185788029,3563833016450,11280832281819,
    8933364219306,25268752235546,0,50007552576828563374383053995,0,24969027271721,71235388062656,15525535038739,37539993893909,5261016186614,15129122979017,51405393488201094558384143351,
    19667678674189,0,11496335621351,19671554210911,82596834851776,106391121443759,55029838920665,75594293328832,6139454438948,9280621647876539675507179312,0,0,
    104230652230584,13865597287655,675031310456,97976928189376,23572626029634,66740268579804,17927562607741,187414505077679,937762509311,3465269541686123151672525834803912051288388,0,0,
    5698645110848483078734634608,0,129550893726656,24309934341234,53993711614964,31776905086277144306706824827,4547900621239,0,54007871585321,1767731381741,9347027601888764709696454105,0,
    46315618712636,90892748733418,223676410641344,768245538010,12548669717944,0,26812675538034,89583370910684,14089841556711,3623308247402,0,35271999503426,
    83389726079993,104804919557095,7875694968333,2819226616805,90892748733418,0,13679071580947677676360975505,0,0,13691600780546,42715848916016,42904559041611,
    29059580968011,66420041858051,81140505394167,4113941151706,2308595270483,0,104619246107632,198251831639004,9134992801283,17071488384293,152676457266154,15803885829546,
    1984123915424,0,60903206698005,196875848268778,5592651415319,63571639680041,15435290393831,44506699283504,44228432378934,39801445170236,137294904310775,15797527264487,
    4647372734301,60258743499842,27886685797501,41784411438155,235592981953520,208817132420084,1284715337489,1113487068767,0,5396995522361,1285050878705,0,
    10538423696909,6587741650561,0,3239445545511,2930946097894,0,38064969759839,95815100021786,61338810334273,6944442039977,26534977323341094391298148744,0,
    21351993720009,10376523562424,771819067940,1495101623984,0,22706217041067,772020399064,0,73350676233291,89203786398761,106827094178857,11069791682009,
    52291923077326118782727371995,0,40845524876393,4995248308079,195446345579546,0,1655659581891,71342829354044,0,17672951577893,0,7710680413685633333805989490,
    30822580450970836800534236057,0,64813254327410,17463404150068] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB15361 : rowsRange 15361 15617 :=
  rowsChecked [59014746487903,263667958430750,907831956482,773245141145,0,2489738871746,23460420009169,89986695183426,98890464377922,106862326332476,100828786474064,115284723645500,
    258054536838185,10293677669859,75850850516078,165756394290236,175692264258620,3609304750471860074898805594,1214880768481250395201503445,0,6967544266412,15741558472120,0,12077682933371,
    147967679937611,20393226157391,18328101862871,0,11101550951864,6158249439256207551046369212,4906261954550,0,34126551858341,47358540790915,204020425702469,151655731444811,
    188333158317131,186725615811659,24850244582630,28143439424159011262154424814,29024382369076,42127241452448725592688311634,0,49255054064811,12845361603845060378560052664,0,39549686267065,23419617819914,
    10254922300941,0,88169622027392,123095406885998,100964883250290,42127240387439748082982468946,1810261624436,0,23301623659828,17463404150068,43567601476295525573800771990,3177047812335845350406179716191444008980951,
    0,0,5125372395429,45326299839659,29613715635458,3117139692052248049972446025,0,0,8233592846973036591042281083,6471576207166,0,2847848546929,
    8372065681235,8545240104761,16831590972979,0,0,180829464575090,104356129029269,35290890648795,16892519761599129847328688451,0,21089262517541,41196705561801,
    183692949470333,11142671908581,43684145937638,0,72484770561183,39463669480679,5271032184764,777674317262,29297096015186,950664188900,1815059908926,14422442850226176397989134458,
    0,39159381114122,7998000873264,12708976016824,45395119979751,38009839828243,29809405082893,25324771360043,54118005638131112613741870661,3834566952107,0,3293300408759,
    63586068085976,0,24657407261999,0,3226443203821,7528440151729,2282020161389,0,37210187382026,86821690162361,81806376320185,3482497073646,
    927545185771,4576338002050,53067055643867,31136096992525,19485226450421,51704969638559843537209277775,0,96773011946681,17491254328746,0,107860218363081,22106224261457346361273893280,
    0,237635574447269,42259206651146,61097168092379,68277246115046,49660911697196,15182675852803,14302996086200,14792957902264,225288868871342,107943768898761,6049360789430,
    2167784097131,17788341129419661233264528414837290431434560,2861689750228,0,12586418454008,35369080424271121456193093334,0,149494389816521,234347810536633,136905538682065,67935695551718,32540417080656,
    1683492980684,0,781080091526,1822592878396,0,108180226981080,34254260026676,12761589366431,1302331411595,781398858743,0,25833405066745545079927094797,
    38417391959333,121159685258459,15323258031376259133397286523,12864064601714,0,25309051936178315122161245286,9395705422506255503027357410,0,23763181649369,180486253067480,56573929995539,8654668973482055633866356377935782195776846,
    0,0,44790329957435514293615346490,24573168860600,125971290143975,16431018163724,0,140992636271846,183290078182631,22821979831736,15417573654130,20666862550421,
    77674416454922,28926504090998,188795370618086,91603247054099,66553638829356,217925701090535,77525384445194,11218823691899,5482609655782,0,0,691154217866,
    2947001893739,15040035962510,6328533663758,122973050649866,10431536053883,3918167818616,0,22207329746360,1306290840929,1654837497101,0,25081641309844708806929433538,
    0,0,148202779065610,124163729669386,0,5347083305511,95137887698213,160267442863373,7382327377721,14958649687565,182264134647050,36875918130574,
    18045657431513,0,21369936525201278238669684806,0,0,2354648729159,3300179067494,0,43971875192213,0,26257148362168,3925952446966,
    198636717751571,123710811946277,5583222620167,108123385773359,57747647249743,131906851061029,111138805136683,96385206598964,28021541060084,5383473086966,0,1018544805215,
    0,126222965161268,5080157798530,10284265651889] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB15617 : rowsRange 15617 15873 :=
  rowsChecked [0,26448964540423227028994545386,14650217348665,0,15162509639237,137428803271988,16162935029272,1308413684013486605854255508249355931924245,0,0,36965827231173,0,
    15183022628113416337894686437,9166030651289,0,26199568956920,39080662416837,32232866785903590477219774868,0,11804382084761,0,7608232591257,2441017836791,0,
    22304318832141,6096001450265,38683277278691,44357583388088,24240057237049,149666020736338,34810307296696,26396785130969,22090694540813,9394452447174,9989322194661,51433089023381,
    19548071491200494840559189613,775845600503,0,58144713620885,27507688488404,173016684182863,10429321461471,59741879788214865983046696505,0,0,1377174572175,3416243848039,
    0,10194759204581,4293289591146,0,71764960886144,0,41626974043562,13935826714271,54113215724984,85466661535118,68430505983374,16892861365883,
    20358077890235,8048533848221,9732513349399,0,62690718399893,63656784051605,69803385568679,30585183550968,38104463326661,1054531932631,57768786542008,13423635087062,
    3421897769871,60132159405496,0,80193968422286,17918760540337024828279117589,15008629014148,0,33603420499019024173147111350,0,0,2370368980314,0,
    36159363235341,68193695579559,64879104900536,110488637685134,28503969906189,80347177958843,18780046507643,241634792979834,26345581067789,18876230287071,13304047091372,58026333584824,
    102674280234410,8324535828401,46843966799321,15248979410661,11233403092901,127997961059741,39650617998836,7120669917530,16861789961857,125813349432746,144159788776861,71061676768696,
    30978055618061,11573594701661,29073824824856,39847297302040,43616835747299,4793837830466,729288828520,82082445409720,231776165313941,35109445058061,1740720064674,0,
    92463767240120,792102722878,91705957170616,0,43484452826361620325078155416,0,36159363235341,133923438869944,2977197194094783297163906656,0,43487147867640,1144894019801,
    2012192196404,24004505124421,115484338961848,1321306443026,161159806205368,129636390419896,2887878984669,792975138000,0,0,27647662330187415431086620274,0,
    61680780328451,51564622396920,182335706250680,49635494215171,4496210019011,4541646368164043743928796671,0,145662440127941,22659811262129,1852053670211,40141522702549371765487849038,0,
    0,6231724664513058040381986731,0,6785008156743,1159641196815,100004588961251,36856540446314,32155480636985,27629860175519,149535980535257,21700087398011,63658460040833169690399358623,
    0,15625342697237,24101645205151,0,79567389736436,30993725537861,8367720382481,37886023974542,0,76046640627213,9120681836696,79312040508941,
    188960156433881,91778686402061,2267793083531,1608146508068,99408125378040,0,57358298398235,33144396856946,0,37297093361225,9155427450806,12583297892179,
    618827640063,7161874760042,39843119775296,154659675192824,40591853370944,11408154574730,0,3404231361378,144316185984500,121334688398846,25100543868593,12016513204241,
    29811243343450286170386218619,27871250759327,0,112302674165261,28409296076411,0,185374563384824,23727979298679289593592824158,6369402962095,0,7702604431430,548916983822,
    0,1183347396569,0,147263456296461,36623572024991,155844582850061,47271886470779,45976349851265,35186033049211,104312088837659,33226185784946,62465282948714,
    0,38186554244714,14622283284539,37878574890649,797689536106,28286810248464777743165310070,0,141976099896859,165818721648152,152227817733659,7713811611719,7994309886104,
    89984765804101,39427799793266,38416938974838,29320701558431,74828904099291208565099871801,0,0,49790202735346678912029572731,0,0,15828380565425,13465158697019,
    28269021773541,9319156302083,42335761088123,0] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB15873 : rowsRange 15873 16129 :=
  rowsChecked [28493685472997,102530533047865,16423652966201,1166771507453,0,63911025983090,40029363650207,54439146700411,2907709654166,45122255339131,34373848022690,6662400262494,
    23533035056399438981374171203,0,0,30969214025445,67655130168946,59921588567666,19994851163906,212245791391289,69448698445421,127732713274949,7199942263181,19794181993007418742291841746,
    21349517465374762427767340857,0,1630091103206,12003695411351,0,54690469396091,1333973241901,43679397986006,15210408591431,11990558850974,81272357535346,88380796845674,
    646157724440,0,16720777461615,89855581240946,30500961926870,40838193233631,6064711942646,54710635609759,42247479377577,78826138779250,67514117668511,926957984136,
    78197915926139,110349470678651,67000164708506051983425159325,4804516794751109291667646378,0,0,145504247758442,112894238801531,5886034592064,4420377002583,0,92219490975355,
    109219978165889,2227762644796,133341504355958,1336808590874,136626097372795,0,50076047130326,31175171129111,14779354610962576992190356489,22215315701561,0,119566906703483,
    7223027712260,12424830264606856501316397305284518681284950,0,13931028430744,176890325253755,64917742829225,11895566254361,69244419063482,24176656138046,6660269556458,0,149151346081409,
    52657305698014,9549322928255,42392015093492,73632869007017,23382204628841,2945659716776,252005712936571,53526331932374,49932098617046,89934652260017,2556948400499,15752396554149,
    236006355779201,131906851061401,62969924828886,3420371043293,9915015905330,124522510433948,79037296819889,1876246415774,74094225669818,150389890498207,5093395022623,0,
    31929082193140880183801167798,37535132097384882514677483274,0,49076057947871,727879542800,10995854491730,826093362759,0,54993113595606,4713944728571,83260172418746,0,
    1061846799362,34077428170558,1162795307621,68436025687775,0,226160277470879,175732026261158,90823458832079,21208347197289,21745285218266,0,45378309209918,
    4027639153826,0,79887046033119,17642232496087,118161026334395,52100486676247,108885356592839,133477601132231,113415506902727,805960703505,0,0,
    23491877289821,182926784347835,104083566378710,16145990041526,9977997574316,161341620895431,143014458572495,97445224660703,4177627464506,8083094913251,0,806698902382,
    31260976433202622253573881956,0,0,1344794545961,0,125442472296150,64163363131318627655084949250,0,52467555385150,14131247726722,44580552589079,0,
    40682295157744152009519415685,28691186859862,0,6190775944354,8713314444711073094907740986,0,37192806186803,176852677181147,6731606278691,880350878729,0,168968979496670,
    11292509225112,51214901329721,166116517232351,42105443467070,36672477609790,41936258954630895014319767419,1347059471521,0,0,99202419932930,50935611014960,83994393722647,
    159630093205236,26685521018789,1563452001380,49870039695161,20218826997686,121597788700418,5236778690253903539149490140,0,0,21878496313276,37334439444389,81900462948144,
    121164735201026,142042789330685,51995595521875,31053669400766875086981447997,0,105036864569111,171350824075010,2911367088976,85384218296090,4588031722217,121718869868311,0,
    50530405737477075670044524444,29795714875334,82706406850361,22407532265398,0,30742961806523982398607081434,1415161658916195889326585414301914529100533735565394212269,0,0,61641269985080,772171391278,88329710223161,
    2805083424671,51258337541981,0,48241710219094,25842214256561,5134180435121,14105578586212,0,155577221136151,25573694914486,29461512732581,110374972047161,
    75848719810361,90945949286195,29288589967256,1679650999621,83478393667406,0,36428672210638505466249887734,0,106289619287856,11089404248426,1506359135480,92764347842361,
    27324598730673,2767972222735,0,36428672311675638578189189110] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB16129 : rowsRange 16129 16385 :=
  rowsChecked [811748843189,0,48126823268630337082697465782,0,139890205409084,124477564272446,145879419862841,21566440095751,6551922295278,95745290026830,141819669135161,163162015940414,
    56991867223931,179121829199673,34887314718629,29795714875334,161768533933886,191244340838201,29795714875334,19270712967320,9746308052609995393416065922,0,0,19697944772759,
    0,8374431269303,1355112533779,0,9574673302118,45081402818502,128096141328214,85801719316329,20478070423154518511363048314,0,0,42331080245174,
    0,31356264398810,41741394657206,22825284943877,31074591719456,4352681004548915564266931095,47861322632878125916933341200,0,10768512017217740305797759470,141877449867101,71717045157755,94174590287733,
    24825320272202165874977687563,0,25787419869174,105484950454133,0,30948058884153640208895594304,0,633507704858,7108337740304321342315974681,0,0,19283413319802,
    1720184756846,0,17944994136134,0,54470419431333,30686283055190,62380390236086,53231354920886,22347604049990,169843072450424,8968244052318,44468100044129257154561458166,
    703569357176,0,3493872026826,52656064184246,150895119581048,13740011154671556609720103076539411902519414,0,0,49842172739526,29443309453328,78603287019446,158022584254346,
    0,15505905697028,61751731175350,0,106686383669157,27817697886239,97047151656856,67217261608886,31721878259760399949968208396,0,0,82918554746789,
    121012129644441,120410901331877,42852465786887,19331060613250,128601722732453,78146007220150,50823472103386,82840406474684,6264075600794,19244104302714,0,1161201473759,
    139198044585886,86176941752240,1362226073561,96827856666550,0,20655756034149,179520053198748,88945434050486,233564599762841,5178505839581,0,22152820572290,
    15538436718764,0,2998994486939,20367708012674,0,128981626011580,0,208995960766373,146687913902006,119383330406326,26458894385304,4166705497851,
    193419372674993,25374029267066,20861058826370,84967421919194,1840880044961,28038202490655509302246129816,0,0,18869481742039822663728251032,0,27024370450562,213751512973238,
    34845187129415,27626722836551,120410968440794,18790146392221,20905333899394,5579162534795,975360254291,32874594841926599144804205410,4124034212031614306627814709040056158272231424697168860893,0,0,7151816605330721564115617071,
    144692297613271,0,24320683931832255862028652505,0,5920947979046,10658380792224,0,61498328104961,145700608294874,77907451985921,0,16926835228868,
    45112608440390,50483532152903,42383710371899,26525617373336,20511992070296,7345551499745967765352105210,0,34568999276867082868433633354,20339874734043207150881238993,0,0,25991447593075,
    25743966879874,207070439686106,41867626430591,0,129420635422710,36910210760790,60317631528991,16332452020451,119626734256129,0,36802584920216,20449429831871,
    82276239032336,142360801460214,35326122803342,39853224265867917728734535800,0,4464752739401,26753787510953,0,35042386526338,22041587630361,88891210088465,9673491104246,
    4548605264957,5050260800668,28776700330136,1717299072410,140603522301953,157606190530561,20255216779460,872247484703,182308460052481,146577469489157,11643555693038,39478466986136,
    0,63777731002439,8967673627118,0,190089229516805,3334874352000,90155641749535,164445003202577,16487490273551,57967948786830935166229168258,0,34063440505034191174000199016,
    32106709270697,0,16192530039331,0,0,88050772230203,32998938394766,5717775893306,10755202105891,51238808862842,16970304995744,39707291435130,
    22846944329939,18401602847082,47401020702850,31149233553668,39482090864762,1373483585564,1923105180356,0,1373802354170,12182121103757,82893640581191,35235005743279,
    27207074332868,59065094914178,124979454689339,127264561840178] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB16385 : rowsRange 16385 16641 :=
  rowsChecked [2590066624449,1374490225324,0,87353695682634,1118620898726,23372440289507,0,47025613717676,0,6631429522208,9626867221031,0,
    46869887598722,7978472194820,49249651802284,0,3227076387631068545816750789,0,0,53415719747711,16899605807450,129270378676310,6661544624934,52626215404402965101349454246,
    160503196303431,6465939063659,81220113285227,70027931828351,53694406082700,62773983723650,13785083429246,1875495546017068426816172342611179275848039,0,0,1377258466019,15151017247082,
    0,1137327495629,0,15550549868906,57984172441751,178394822099026,22103696883986,7619540435624,66596554948738,13377480966851,105512146321530,139468073877613,
    56795070480536,14684442870142,24329245334431791921542218222,0,85582675984506,78134028288130,111144257732738,78610316673176,76955378532504,82109121183878,67037862838424,53489304617151,
    0,105366587195514,92391893647511,95834528039064,120049872420994,49101727088851,3429732730379,5329098130397,104804634345602,26592206143748,27369683956030739618172258627,0,
    0,42248318238937,3589636376633,0,146349265797250,79179819270296,121735647084686,32715202117913,66083574792364,43468304034069328127267455322,31053669432465774990132789565,0,
    828861604484,22623252284360155642625808520,0,0,8906789110446,5858352186293,100824105631896,14945966113190,105311927025833,113073469800600,44721596619719627741669114130,0,
    4147428476199,172900032200846,128292736745624,129708482117784,4701563144441,0,0,162874857111704,161838981464216,214402099855502,8023720346426,5810285462456,
    0,48991767745239940353230913886,0,12242804294432,31073522245043589207197501349,0,830405109985,37455142882452159525172563174,0,209668559356061,60628999880931,646057065464,
    22419364761994561030597920335,1132864755690,22411055481308,0,41930272555268,25048685494661,5263281112137,36289202110846,0,831160083197,24427391631710,0,
    129134550335679,1385563188104,831378189194,0,8084755858154,19738142982541,17860738957806,21347061219704,32227177160941284903740260734,0,892313034236,0,
    15252502626875,5824009225181,9785965560674,16529668194771,23440035692906,84047963373789,2081951861404,22470966919607,0,0,28883118211434,4162511193451,
    53996839506724383797800879872,4912368862358,0,44095405834521,43026009309506,929860443482,0,11715580281431,73407282561305,58770185011481,1423479690014,204779527618766,
    17399960947773944368612787677,9165326009309,0,76243940688132,3055466596265,0,208059607564503,48292010826860736144631415929,0,67536347480345,25933230653829,76234763550979,
    92468901069060,66900004454695,88074176446744,13286296797761,18068239565330,10554630488744,51245905625434,45542977585469,25071083078036,2960591439781,55892842135874,0,
    0,33225011380574,22848638828960,2079535942480,34686539070091196723699416435,0,31504843424106,1119711424441,23095414899110,25321499804142,46896261382506,1881229249766,
    51101815537115808255679938910,15755651666796546512086133403,0,0,76341030437186,126010649493778,5991831716969,835253728431,0,23223525720566,33464103485816,8633270158301,
    0,24567514939868,0,734389103009,31915813349788152641016057097,2507321395479,0,125593668567321,31722930454934,48677649400154,743784343823,19602666963491,
    0,43674264158638,103626202693924,141340713173279,155623543030041,99841212432701,58132550140266,3067093206926,20870504399350,78440011153758,61078193062247,60089238504468502023115926585,
    0,8089403147291,56676807885176,21356154470894,10401941046044,1705739574695,16461770801738,55026668028266,92198351683901,84298715644254,110324791394621,18948707861027,
    133215037702461,101975039426882,40022216556941,18703995388670] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB16641 : rowsRange 16641 16897 :=
  rowsChecked [111393298727234,229682066768167,40488539275661,24305586318918213747414680378,0,0,43229181395374,10740907918058,59976584282494,15922853069600,61177413517679,0,
    76830186946949,3818645374535,1086593193932,16487490273879,0,11197264970470,28573461135836,0,83021432635754,101684776812906,118087458242906,27298963145189,
    35719721326612725946671713440,0,0,100236668191070,108633950011738,4246078506861,791112869459,109363205259610,0,839213146946,0,0,
    13149881254634,0,28119705791262548144081093185,1238208895769,0,114630412222826,122757933187439,56526551138740,142718911136106,18075185332823,78537084125600,33878332948974,
    10919451050751,0,132133158928746,145639405011306,143489388003690,155448372117866,3080934410204,3641326979146,0,30265862799854,104690566054264,21573150982721,
    142624136642927,47914973938103,0,45958377692059338666900737379,24382160257565,0,19890698207818,0,20903488406081,35042336195036,93358412284301,114514146115988,
    136773837537662,841192858853,0,60314812957097,101244710437264,10763909481370,10881048003386,205465212436856,37248288440814,12176131638114,75474302681515,1964091919443,
    188276233224581,132523162091926,116341184938388,22733228360426,39011389293046,0,9824167281530,0,192216244961669,1403749683953,6405342551465678266192382141,0,
    126442595697056,12449885471537,780073463032,46978368273721261958952412864,0,126442595697056,1689885101744,26124541248074,0,37377465659368936028590070052,95079150666158,0,
    47195483030006,60377475858926,2133139147646,30725600924841025383608370353,0,164439869374886,33128894710290,65941354332671,843357119496,10621336699799,68326151700956,40357066998879950065545265847,
    5794789724266219332903500821649805428152186,0,126841390121399,1406266267736,2343944866811,0,24607260238765261611446847047,0,13463564862446,79095866081774,185550136951214,1969729064096,
    13348213328116890205436265619,54875438203374,0,50575941059062,106655027053011,2116294824609,100500204700115,19196138242844,86434841117166,77425358684654,0,38015577637441,
    8892276818909,0,237778080121271,11548193997644,77269884223973,0,31268435673777,0,110163495240156,2921742910457025504455274374696316707606360592292184639158,0,0,
    83211048731118,10991408530280,7609876759625,13718527084761434428572451687,0,0,150905538232796,17927562609364,147971874243036,3215017920566,15508120290191,0,
    846007924270,0,0,28487041696376,0,5017645893101,250223116960211,0,251120698016211,2146141490171,55357911065331088770860073507,0,
    56714725104515112255780571795,0,52945124717698533799359431398,52216501125691,0,260549073977820,267455817597404,119804270756342,25562185745064,198837020934629,189538399961582,20345192989418,
    4414270097051,148270089257471,80224217743911,4192106203652,168497522950646,201194303668718,32996408057613365019529986914,1098672795041,0,4125483878253,7818199451101,30478061027963,
    25151714378474,14791313736486,120108307464722,20859850867460,136538117653010,55112047280699,47214407729751,251904613433846,0,1413816013961,79370676879931,13479553549445,
    1870458277328,0,11862183419289423612924151337,20083887850218,4557362972348,0,27989781791487,848776166366,20172505105130,24464855155412,18718172136203,89529935479361,
    32183570121743152866532556492,84062844764731,0,24973288686292,55215009055319,1927685361689,34749156882132903303741195007,0,0,36929840104101,89529935479361,0,
    147559960035875,35216299147943,34043423576055301322909434602,52945125138418063613697737446,0,0,5949452469725,0,180390891373091,30719401280230,21254383878916,25788678161151,
    20915568001796,73003471749719,4251849869366,36240319115914300241853041143] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB16897 : rowsRange 16897 17153 :=
  rowsChecked [0,24098289763046,91268323492426,0,30856454357716,4253611477216,133370696712763,23701676376936,11492677425155061666094793693,0,0,1025155030133,
    10252892259478,14657515439069,84829597090391,140943546139210,10292754924662,25918425808588994175152702491,0,0,25659376157471,124244864287319,179344496411201,39220064305829,
    6793262548271,208545811284545,124945782817367,2681670224606,725614619921,1712534343614,0,6460251588101,253623674094149,0,18273643021175,1420292019836,
    0,26422538158946,7671482697056,23014548718385,0,12332696617949,7642944652799,6804385842471,31457934328614,130810879427185,54132090094248,44063596233393,
    28372755301148,0,3582539615186,0,4557631407804,32978537300735,51602572460721,29293069484898,8248501486952,32360062010090,2662292540001,18491344176080,
    0,112569549341318,63062618948264,7990837003495,15939574451506462774349823767,21718693331819,0,65588261044913,3061858715957,1423211257906,0,854010653584,
    35967180227324,0,15090015290363,0,31341601112831,2562887535821,3892247021546,223948990071416,37311186223850,42250532831978,93925549294248,42098765620886114067497894634,
    59544537416404,0,26944789976278438497992328484,38657222263551,0,45688889033446,29164824445754,86360937480872,2238080634476,106227795247784,113776451928744,58850027782886,
    5204846069324,26324542440281,46508305040102,12020757840962,70323059835602,71191750525670,7129662506911,0,2029523063109,105144809177774,38657222263551,11125559149641,
    24249469256570,76137573139178,4211550996558,44599309517564,29393279796026,2568323353769,0,24489198895955,28829313680195,60664987009766,10562448671891,3646224519997935802136099183298799343952954269680560818537,
    0,0,39393674937120,7138470544736,0,9330967463173,150049044578993,143377098097335,7270456903133,19710309581722,76030064739050,5999465350735,
    53483020194365576578148092917,0,3630857996366,0,87156143964884,69447289160426,82469915214566,58019052274431,83528775647978,101593357763306,139190142517955,10006183298321,
    67184629924586,98956231066346,125047905731284,93214010786534,43370462331686,49513003762470,6247751370395,26600410203064,49285857035075,28025550816139,112209627726570,42471690093344,
    135330107769556,44347064075046,25191593821211,67489035731711,148848299229915,125059482010342,118697024832233,4110887700444,1431113324011,43222889939770,0,9640522304134512362269995372,
    0,0,56168961557306,5440532399791,1022739111956,1399203059129,43818481107770,0,11744235766902,29330896878365776246200099511,0,159489516913382,
    188098864497382,138667146363626,1905970318827524538300146666325354537428298429594844821764,0,0,4298675079071,63914784080689,1466563580783,33537671578576,987355964036,0,219540038370026,
    97004940182295,3973230643536,24919702258616,195275217978096,0,90504792392480,123453801775871,116647922778884,105859367584519,6980345284461,704123007358,17082494239774,
    73159164314426,4112431204514,19799446930462,23389955703739,1753739186600,12482707088971759214542041914452008625009559,0,0,1767580389965,0,104216391598886,89518359200544,
    118324016988966,2319114587600,5411340043951,670014929111,0,117687975953183,122311374029600,48737997046631,72356374528826,83903410881338,7041229801286,2185836383566,
    74153466020666,9802021356839,22559282185181,0,2586291752201,68353547162317656688588506073,0,0,19668785972297,1820596393157,0,6920081524235,
    4312516282442,0,65670603621209,55029838922600,38824155562946,4888947869528,0,12344390337728,3874614167861,43338149413831,81990841811801,4545434372345,
    39175218807695,0,2589747859361,0] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB17153 : rowsRange 17153 17409 :=
  rowsChecked [0,168313409782586,15829236204649,863439447236,52956246463553275353987302287,0,2590821600311,1761859360301,0,13030914016418,14685701162300,44059754251151,
    0,15263407817864,116794018775906,84971649778536,3709576693988,0,5393841408426,118956568363874,22760407450742,37056608748545,8109066044908,2747084591615,
    0,117226787062626,131683948970849,6156147771035,44677323572189,0,1024500719094,864848734109,0,0,124976585786219,108675440067447,
    39452445524930,6917138643748271050681501624,102210977416040,0,64220599174031,3071891491835,175745867465561,35072434521049,5548913215341,162786441184097,173860712366946,47062732535911191364702848147,
    15872588530844,1789340440103,0,54978517418936,40707626311807052246406939793,2275124727179,39741198189533,3637518551319,36750843986909,12415961941239,11261639148860,0,
    206488102519656,2599260539849,1749662322914,0,4332883822768,10436619552107,7222339847996,44778741842909,0,91451178369943,105367644160911,75340940592056,
    5490578835404,2057641676426,40830190502877,33277619650962842447287174772,32488895283657479805974105222,0,115764552024971,161115732460427,10119513392516,5329473984989329315361479594,13589880522319,0,
    0,70492744598456,80942181925826,43588767466461,54670923940829,67828774355933,0,878891264472,0,4725722335421,18461447177453,868069959251,
    1125348564350,3376702196701805878117031642574757434235557901908236591116,0,0,11131229849156,65498167395293,7089339768145834803023857166,1447471109651,0,0,868657161676,13594712360186,
    0,189430035923866,120743039878079,94012203615170,204215209182106,8731366540765,104234225779650,1448544851051,869160479521,0,2607867252866,19414409823409,
    0,22314670376054,1449132053698,0,43102886265258781232299263153,676356726137,735429292156,105312161907650,96938485629917,79138211775453,2520457956621,81730878850013,
    30366089888834,76015569224669,76222331634653,25708449514646,44958174168169,26096640738554,90797034718169,2854065327276671734690417846344181111358955,0,98270378476509,4932585409679,0,
    0,111506242946021,40585863906370,4353771457696,800625551921,3193123654288,0,132096165168080,0,2897525886622,20358581208241,0,
    17982742873338,15865173001739,26173044180086,3078786927680,173982850499545,68803950035969,11846140577158,34570175005817,0,4241850648825,14193877075535,19469472646336,
    36797652419720,176497738400729,120903748830181,7266380039906,14481661865524097958853756537,0,0,23587356427501,63087080129563,9206765733551,45488669738066,39993426855038,
    639715279853,11672244733481,0,3689746024874,55553892041801,0,39160795745889762312936507484,23671452754854419256919999888,0,9925501666821,16176858982998081973633697359,2956665572476,
    0,33230950515830,27489485210786,0,96244277986331,150486426600449,6847956272876,11935479252541,0,24003968255168,5140622886966,78219155883041,
    160956164359169,92080743400475,5717020919711,10776005854946,18349408929029,0,45406947918974,34666006463644,2039270625206,0,7750620825272,66366089722699835938214790640,
    7533971537369169822302144781942082460743796,18941745317114,0,116759709369371,57073558831210331112212546920,19529065317623,0,23856932734184,162942469293083,12536455906932,137917120922651,0,
    0,3207719833363,0,9883558626971,159459468919838,30626405172401,71039094637640,81972034552893,2245949148830,56705971188844568490247472284,32136011599102503995303806885,0,
    5544433698767,7878966527948,7602947770271,4271797980747,690097257041,47226420216950,17600725665084,273194497885211,39576764695702,27107954541785,904030984931324714056445579,63200801382283198609148101882,
    0,2628117351618,20930164180271,55342549451894] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB17409 : rowsRange 17409 17665 :=
  rowsChecked [592000878351,24827024917765,0,24890090472685,208207532278835,48597823407249,2750372924646,7620698064610,47422378099859,1577947520198,69704735540345,37117929473192,
    10534243596444450170347280061141188735957823,0,0,140020212057161,0,0,19422664213904,31871744361775,18794491692348,13744415458731,7311259092824,717813217936,
    72098156397686,17723618772346,1174992345903,16715324868212,0,8037309892314,59394968536214,0,3512477960816,73391551641012941424399763210,0,6838644918181,
    87919675065461,113755245528182,64687492318355,41275910800576,4781607242294,0,15344609543726,95581812835445,100494936654966,6341519230934,6909159557023,7940871812205838363749540830,
    9042576555439606204649723917,0,60634771244194,35371111918846396570538100597,0,53443402155176,14334302373341,5697290913821,12989893723853,41376775423213,52787966657786,115584717046910,
    13024253461997,110449630659729,0,26921391899951,171567686370425,5765389633539,37402017885169915633451681071,0,34424431330554,32899684386042,38430310417663,670602132446,
    3212177941609381096824169958551596394637906,0,0,24345904694588,86604660098204,24348689712521,97505991738530,54864197469445,99135730500764,1467167561685,5832666269737,0,
    14262881764823,58408250131658,35694080705786,27634893341997,2809596497504,9452585502444,96989438035106,102926458569896,33569346962784,167200409273491,26303503811936,19954871059883,
    14480499033629,159591472055452,12843126638121,92317302146240,172437467579548,109159261422769,1888544117061,137671955465378,0,34379770381628,0,9165627999977,
    170969897387164,201460071548060,24745554756968,17500666349085,4409387929051,10524397946516,12170695820921,46908273870140,43399347098367769210762849735,2065515245038493073949821708857142244832895522524706689116,0,0,
    882246706936,24534346384736,0,1134475371738,45710347093253,30946938633962997670530271154,47698183253581790744236018893,0,174133006582961,86618853623004,42614732637536,2059923378204,
    13737737535931240210298329063,0,0,3509307067220,5723715029271,0,72991610258664,4533707098483,1795519373199175853017158763,3895343395258769395412913382,0,59611545617711,
    10307418212024,55660259591471,0,16264722400986,0,3829533788804,4723457411408,0,33799815578961,60992478266660,30852645930329,55233598211375,
    7956863141801,0,28471237559656,3774202531046,134661065950439,234913504707786,20620619860614971168561055387,0,49352445805871,59281968839711779682693170669,7960956782646,0,
    105273825969413,0,2791865411617581342677782394758949257637115,16354311276392243202806022652,0,4923945142571,57779574293792,60530601510176,13213718562530,1475153519876,0,55425261126959,
    75246921073959,135891104318701,81791830476071,29048742888836,23317075478011,116959073027333,226408194393319,17253373863019103978491236313,3719945013956,2657242598795,5609797732661,2066869149758,
    10553086985942,0,115564785714437,23725332252116,149744705881338,143726986937597,3249243443008,42833675306336,46972010513786,843055131161,3840891964516,0,
    2257508653159,12047540967640555948292983512,0,177037897647365,68014498137391,79978599302439,13227509433990,71241058764079,64472156751164,101509270357295,162915927737612,12170695821215,
    58843144031922748857830624611,16263849985901,0,12125330229346,20844784928341,0,45255952975224,56297592472921,45852735325560,26176248069216344952102995590,0,64208385361253,
    140632915985703,29625392580011,4815480441819,36009760467151321348622535247,0,0,23601449289221,52571909670248,35171893782688581176317201052,86740387775804,0,100986156762428,
    8939454351609,70016405882219,20544019777140,9136536307544,157023903696175,14512627402374,840639212469,4996053617054,0,3258823232945,25895884572141,0,
    22258013718030,16297068873427,0,71616532858208] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB17665 : rowsRange 17665 17921 :=
  rowsChecked [0,3852887674083,139535266628924,173969915266364,889293137876,70656921685643390776512629035,0,66830009910632,40895822972375,94997898610027,2812029193571,6227769706787,
    25571544615224128541225404220,0,1483022030498,3346232527955,6822454904924,1125801549358,0,7423062460605,60213646345604,27961075975661,265427099862332,31544202774000,
    13750790801261,9607206452647167751876528482,9794287060823,0,37680536634926,2064201568521,49258761831851,6828243044703,50094293966681879114902685225,0,150552763712858,24825699308947554266142230132,
    1286879601630,0,891004419191,16335824242541,0,75565325999440968479699650274,36990036755933,24065003767367,10399021811649,4419308736756680058625609654,0,13213718562530,
    0,42666993665541,10402545027351,16346897204911,84097892369808,891759400013,53333633671673381433922048753,0,120369142842746,166839430694251,20692582024783,13381507500056,
    0,0,70012178023851,112959367955849,153258962208122,6246795069938,2280677986257,0,35149257393648,30249404352011,2536111099670,3273218083935,
    51980596692485,49516459869649,28063718983223,13393587095336,8340759398529,35004654568965,40253792470574,16108123866818,50621082523963519148933269080,24116644038265,0,46151789200876,
    20275433326196,1488910833491,6849466222781,20228876551796,7446315681921,1489246377914,0,0,11688350861128,36871378731386028343259325000,2482793109397,3277479497051,
    695264639411,0,17583260583608,8046570916139,0,11630733570146782188818978285147350307467278,0,0,824818298129,0,74240875316701,33549727119386912157199257616,
    0,32410309772861,11560860796831,91464684029393,25351799457414,83630244251081,15639938877224,18488072619864,55263293883885,154982603048363,46362141935150,22717776545413,
    38825833285196,0,54850423375359,0,98617750734281,205650432902571,60961624966634,20303971370656,101954235680209,2089652605439,16542596685393132152120431340,23002085231547841806803690186,
    0,0,21131646554540657316309518167,0,1161402807266,26955906841759014963443156596,0,67465732179437,4059834633221,118999450928596,139380412925393,15596116789041,
    70810135971323,0,48722796889655,115560792737245,59426929133127,57041863329356,58058193520174,87626325444101,1360800018539,2007159034486,11011490859326,33550321600116,
    18015559108322,1016598651645,3704090545175,56335592867363,65005219235339,179887725888977,10779529070516,59444041893440,24317333096162,6372422863510,21303507568472,6590677666064,
    115235448964589,63728825419319,67526197265939,234297093014996,0,23546034144979,897849523564,0,18856751941541,161937883153901,46908525528692,27640564041455,
    3093735427865,2894153667116,80529462412811,44016385148501,20497815324525,48216510842444,21862138529498,161784438736368,118972288615941,2096699036714,49425527359110,59102071899724,
    43786772170388,57604722148919,16972335040328,151314482873861,235779712370160,22835804260058,8211289622657,18882102314921,2475134263983657214634145609990326074764705,0,0,21284599646057,
    21330736989929,58909251356245,35080537917083,16411791476540,3498234105817,4497988406406,0,92469488272937,48541141455096417705143584512,0,26518671607514,26697147631330,
    0,57471745934927,3300179071421,64644357483310317887505319768,22197224016559241995726376921,4818735221912,0,102683608368681,237583833515531,79649581319759,9796400990622,25132353472344,
    64519770490444,16419676768169,5103713012696,26122007889626,54348868503138,12311725099004,21922133854061,0,7634550929750319899126811292,0,0,36947640731291,
    21676968396559,0,87422549378631,52579543303796,64798054172276,41166858897056,4694986476254,48287814010523,91803399243343,5042610391708,2103963570635,13869992921025,
    0,84069387880052,124157085894208,0] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB17921 : rowsRange 17921 18177 :=
  rowsChecked [0,17379820062573,38187560879791,49678896875163,33380250961634,103153789847125,0,4111340686365,745411738616,44756243597026,4742751210401,103188317357653,
    0,33998759806678,5115389954699,0,95766613870196,80944497182324,32615993271124493192073856930,10330218449120,0,92996712285830,18482922014552,95836994291316,
    20371617105773,173443865658956,63959528916635,11951063397295050258814879822,1505604163976,0,0,30524114487020,78615702161056,1506023595674,179842209302104,23148333216110874878046914466,
    0,209091590899285,49381386503864,22067743311668,1506610796501,15368517077249,0,36313109645066,118225853498996,34371230779146,50072409642193798793636370620,0,
    73259156522651,140100155491956,9145814108459,9760866846878,46717013608172,100420127049371,3998950116686,43125749860051,0,142662640354932,83492402644655,13746411948056,
    31496815354305844626455546738,41788860971016642625770899200,0,1134307599314,31784525825948499709354068559,0,92842512893585,31368962014430907718015418228,20622772029353,0,850588102150,23806970185631,
    0,48519205373706,43860759693026,32003260958552,9893692065981,0,1861197256736,1885406778340,0,47434642245338,37756034107151,3145870702209381086592524050,
    0,2718848536790,0,0,18467788965825,0,28705749485421,86731244193455,18502316476325,154163908462235,21459703449591,20855220357057,
    23298669937002045911527868277,20165195214629605827581862787,198611249940113,0,23917481707373,228569536022161,66460323956435,66256514336474,156341255554733,57960063583970,3326921953088,30903380231996,
    55699568608994,29429013603441042366486565110,1041965803511,0,6353548495472,40241595434767,0,919290801844,68812422530778,0,71984071329506,32959360944065,
    65682850989801,24517552392101,0,36023618783081,41771593647932,177927811516079,3077914513016,97805515376354,13020528920653,0,1514160551299,58475962976040,
    118428958475990,6966755740379,0,0,99933923329769,62917009491752,34841680693101,196033296484034,40816953280316,31647869192024,85937765762786,32053894596461,
    40643562335497274793442442935,26976354060155,0,22129114367909,41212490808035938454195947373,0,28596529809311,1094059057875,34868692010902,14536534935606,7485824599639636021751075137,58528492439356,
    0,190741427013331,56384934659900,37511002867544,19717104355549,0,24574611703736,1744595606225,31857768941421,22807786309604,37325279086424,46816636716860,
    140807667468009,133847085762281,80809876801290,57106036180776,910633757359,2732001874241,0,36903198550304343560082704560,0,68893305489224,9499645593948,13126074386681,
    33708010653599,41561442240344,116199249692411,25466740164611,32500487309228,0,29467921631180,19043226209645561805679925657,2734266798000,0,50744669521773,148463849326336,
    133351570687754,10636838848926,11011490859326,0,7726562298983,1760349410771,45208322459480,38001400891245,40268423634979591192330651501,0,29934596671491,30909906569174,
    13810802903376,8818742282699,0,11414949349655,36881924376513,31906926184351,19302438684696,5901687738014,0,161148179597066,23426949466108,0,
    66949648238408,2008417328516,2903381135168,0,6953501739599,32292516939679,64491551213400,32738321123231,913251003784,66409513440442895171995060127,74589673637720,0,
    7612410121176,38062235076521,0,52394926819181,16506498861185,75074686175063,0,50369530972076,13098442311886,0,14319253211385,20413694363740,
    0,24023782148258,64730382680975304350016493630,8634075466355,158774589409081,28954371049423,90287510669144,75074686175063,42778276939665,1117698154946,32864366187507342869975292365,0,
    0,39259490764703,55780736780201,10401622280546] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB18177 : rowsRange 18177 18433 :=
  rowsChecked [58245628577659,0,113516740626264,29680572844056,201053878372148,102540918146904,41530588940201,120576442124120,66207105435551,4081745677581,46880994117541,0,
    101393792780120,15563602544798,46693424842703,3267413168156,0,1807912818876,62487549462704190989721946270,0,47086162692005,153576001259351,192574002317126,13481063500094,
    16904219543714,116275854460781,82773498939253,19931986937948,50397163046821,5803591355285,22543729707086,10414926612857,15248274770169,114564242884461,109270091712365,122391720118121,
    57753032738719,12002923661591,26695486687361,20720758327010939735820486772,94005761165179,0,16382280354016,2845080309721,137873382721385,60604136048543,63899533592482,84078363690921,
    48739498102745807422683629744,3975025806670,0,4004788587875,27976533047892277709814909002,0,18902956394654,183480331814761,40516574005212,2741881563479917081617530247,0,0,
    79296303482783,0,16830399793461,41202814319392056806154979324,0,24326964501268300617360623915,65802522871756,88514930689951,3162924666671,5204091096167,29694145611913,0,
    7041632456209,0,17745831807312,114170045417381,45990140725211,31823123990606,13781660879342,2207277668135,113886023927711,72222391683000,128303776155551,37564320860163,
    23532611068523394657717078174,61581777979364,0,919240471901,0,0,146444560385951,8619445734293,75091144624070,52714187843269608970112748774,919559236646,0,
    5803339697031,133361603463071,57336404133891,22510770903174121308702135532,0,28722442815650,19934100867443,3918654361139,0,1533538233761,0,109945609537458,
    91113553676236,11965023931012,0,85430607300559,18354777639178,6687146659046,52250844088344,188731449427881,0,40706327885524473552685779262,0,9719980772036,
    119282130241473,40828462450717,1646599886885,3037347205091,0,23152658761956,44112410331968772854096353866,29647485696390336934506940574,0,62047177951261,111126423554006,4771020819686,
    49102599505949,31680735758525,64776159905831,210606791608248,35946208708682,2447376405386,12503721583001928200479600747,0,32061595338941,16779464165625,38304900728906,0,
    34590443893645605515078697360,18750384392429,0,26939444185246,205012630259654,4838280678695,922411374950,0,19285728577760,4612979444966,74730921019388,90727677708291,
    45220335275031524779390683210,88197254105099,7690424175326,16303762983248,0,27997834856606,49625136586463290904176248910,0,19479645353664832000373817251301152656487223,47696467478620,0,17542827493733,
    64119466025915784545058195836,5847916760009,0,23538199185680,33095474482516448023496640740,0,90798695663640,97346624964611,26541287295290,5234894064743,33095473923643669848858314980,0,
    9796053528736764129877971415,0,34663729376301475879375098216,36849617922583374265550129739,433536879133201547489498920,0,19149162039605,95199292311581,212839302186986,8240549088296,71454330734666,146381796820988,
    36672477612281,114910759503899,0,85517328730141,85998767720477,8937414027516126293120798681,5240615096663,0,1418245200872,175069175236611,127898740607000,1336187838826,
    925095718473,0,64912910993486,30514639393940504563349998071,0,195993299601411,16741715429747,137070240614429,134208165005336,12244709095355672024917772620,0,0,
    1278356774621,720044589533,0,203384032348178,0,0,3927462400291,195027267504152,176890325256216,50454792784030,123878449891382,35380731249501129750045818551,
    48739499064354996870057052336,0,87363745237066,39305376450809,25223537641781,926588893145,2144463770731,0,10635882547794,39939857205410,52068928735421,926857325831,
    30387040060753010515534434112,0,24145198860545,88695789078606,114455727851594,12877536709111,64597331560615,29982193633579,0,50264287496321,70021975918708,153043525978169,
    25661825632565,0,40871647004834,119678173202510] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB18433 : rowsRange 18433 18689 :=
  rowsChecked [150817122306122,36802249377981,32734482768427356573732456720,149390119422021,0,62719709431937,26100465944885,0,6972929756494,154489973655626,969471453794,49101727090846,
    0,1959914396483,103681684949084,67205920213121,70656921949779543864085858603,2352498949685370541809095322,0,0,91253022673025,70351396554928,94880021891201,8739273318271414642921196164,
    23596466456875,0,123424525535324,6422150532059,0,1474364988314,0,2168438413349,1548956492111,0,0,39410066278637,
    9404049017726,80078406961310,6900552846341,18903895918976,0,5268851150039,0,5804044340312,21762028882334,62876039530685,18816671173034,3814937611988,
    66148754278558,52404305283321,29830141725089,5892208610464,103889655318686,2077036139861,17184734595575,0,21819524401566,2811626541416,0,21126038178191,
    9121403259614,163098279299201,9899278879568,97366623406256,83604625442974,11191174842992,9658278918562938633542716261,0,115096080631966,53333632677961726252267098865,0,27898832505186,
    108119107586210,93784721344688,54956270831844,0,9764138404593,12335955610439109451509022161564123376151924,0,0,11740209236654,10169090067119,2174327219519,5473919061500,
    64161409157348,145705188477086,57924361668836,15772047753311367112251443738,0,29245103425845,131106493974704,36693835008323,6900552846341,0,45071739144464,56812505952466329228103668565,
    132742910068898,0,3419767066649,0,37994857777431,86855244597476,50129566451984,1721090726013,29700789389644,93613274974436,1762446563810,10619809975316,
    44933712988451,38676935493941,933249445082,12165746543296,0,3765864256394,31719105251651,6161248046183,59417759586867848278731422035,0,139532850710717,40164839672107,
    173157478582448,135412349683901,7199438949336,56310393489731,33562753517891,7161237228786,51969554475641970126646955273,0,34416201411062569784752228946,34566517573955,0,2747084591615,
    12602060551942432990632626940,106421421099236,11926687992464,4743841730065,7788570889179,2660212167266,0,225649612572861,59685717690634,214294373353666,221348823582909,98733664520441,
    47978274376051,6410842688615,34705002078104324498245307531,36621721721587975271571541002,0,6546637474919,1434082893029,26606651328926,135638590441700,7040742926343952528573696151975557964266113,0,29625392581000,
    117578739501284,38864739649935,63472998954999393349781178722,0,98524704295161,3560712458166,98733664520441,0,55729314613584,102658174109945,936101571956,936151903669,
    0,0,79589267228981,114029553010937,16519249545935,124547223275772,55256180345141,28880282864099,9053740747745,0,23290925308551025840609056481,16075408296538,
    0,147709696690425,69018161531171,61992282900803,61979079231806,50856204454259,23845222238724,2394914051308,53449601382827111998887578328,2520256631780,0,21560198973943,
    4036145205056,20308773917152398268388362827,1195812873692,0,208426625943800,127208291060000,1771271383562,6234581257418,71887535229246,86426737723691,82401648724291,12532328712911,
    74798466091331,0,4975031766491,0,48272076982643,856644678521,156080185297175,49284397418853,21902554843760,44114565417352,2553123197736,87967070701877,
    97236650314051,51626278668702,69062252054891,136127562402083,19229637510480720156887632720,22011734241755462309754467137,0,0,1100333737478,0,15338821405691,939171802529,
    7146171288910,0,44668767193480,48536402020811,13846135720655,37267414469021,48434228775311,6368463441416,170070537947435,0,0,76121131469171,
    145052923873598,225856811190563,7869487402646,13055777852126,69211300841826,19742471506564,4422239276702,0,7780689436925044048999296017893956318693561,0,0,108148450937186,
    18088180385471114633883437739,0,251023809595691,83924432734579] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB18689 : rowsRange 18689 18945 :=
  rowsChecked [4076007872069,4487318097566,0,77112698489209,11728918170418,221399004236085,95480746887516,3585475629381,154148204988752,73508465953139,51761922460062,0,
    62699023124864,6699981230108,11484172143716,1003545979579,19104316541579,0,145936965716304,169171212061008,13726547725415,1150917046070,25619925450397188804434741839,9731708046299,
    0,11258283707387,4151656337216,9222519540741,7222591507595,6594888748262,85315347827087,17415786395374927427277965936,69563647480508437615748336075,0,942342701987,18261009779350,
    0,67544752867754,198302901487964,44737922877899,26335011424880,7227607895534,34416202780803977391772813906,15525350492888,0,88526674741637,36527539243511,34054141397636,
    5553426288965,94271176722824,222895297022306,166116081027443,6866151192200479905008341836,36618622749218,0,943366107264,63210560440746,0,943550668010,0,
    92119045786014,8493650169422,9402941721914,0,126160486812061,27130591729643172052619774996,0,4719950974881,0,7326778019214,14507275439680655655536971927,0,
    32556422548022,17356868831940,17293132188517,4092566982786,53333635303977171627064447729,0,26076978981641547652295314350,22021863644839573239579565179,4093456176100,0,163990323874191,112832062441898,
    33834983035798438104770040616,21720552996324146923645740504,0,0,151590367414685,135646240852381,129555926895006,14808929815380,967374302649,0,14104533219856718493932080475,23006025894544,
    0,189775412642134690293355006511172736291611773278386990130,0,0,9081741921320,32064679561048262334157458462,0,94798954383819,47482021104132,59385103534574,22834710431131402906793694172,0,
    0,33366090992203,26178429667955,25117354642076,20502278064836,6893305089298,26525585963249535414551202451,24641049479824,0,94798954383819,8519034096779,17776181791637,
    23245805865824,55299476001445113292799363803,0,87725025806839,36205416696402,33991159728787,69335552903662,4155884195846,736603704401,0,27123372804764,7622811995366,
    29181373340716044663144860382,947291980886,0,37931775445616,14843641875511,0,108409772853751,7710993042856,58299723107726660281116412528,0,19475016224673154486830652918,28750527875780,
    0,12864618253230,17506756479794,5397398179406,72557181028859,46061192235659,13411622603816,11063147908116,12559356808085,92830332635643,8465112124646,24344143088468,
    2142920267786,5375218700096,0,0,48385004423732,6641059647134,0,13223717784455,42454192870699835640718054702,19880871027771147838147283808,128751476165111,59161161255506,
    31048134052484,7277000019731,62962207312466,0,59889627974219,18452085492560,18692519775000,26268942748512,4325602514411,23105246350095,5381208166046,8627498798249,
    119836785003008,42336046303856,138992288811511,36180838075019,7282788158837,13065353232572037844051185430,0,11083716775474,178435439741431,167437639109111,18500655532961,8396325539031,
    32781002361491,198967899998711,13079114959807,13141442317275,6653726445026,34536201145084,53244676033103,48921506237040,57270704556634,82046005299794,27837600735347237044191515152,0,
    0,72151256287819,67742958897743,32907737451179,951100404733,1062249459605,923736764603,56025320460959394048128339632,0,2219776694033,63293657991755,14848272386969,
    32229599612991716563471077163,55819817270790273661531081933,0,0,6490115035097,16663953034085,44102200609476,48921506237040,52357077420691,103840615516724,9002201140439,8568845651159,
    0,24581976902496,3705667604801,61516900485764,52239855012523,108256160664143,66989007587972,2412935774342028486389038955,0,136222034905654,17429594199336885196257513602,0,
    21912134634491,37615175172721073949595683668,58618099550876,0,1855711111835,18058928212871,4129862733909,12389688822851,0,61984280169072,58148589161092,85313988872836,
    0,6673808772655,47899975109336,112921317231183] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB18945 : rowsRange 18945 19201 :=
  rowsChecked [90583225879137,0,207979932568118,90602335128196,8081381267936181002786856560,0,66141321972380,59902512876188,74622556981904,26076979772089430966725004206,0,61516900485764,
    1446531590058,2608018249126,17767424084889,32126825155303,6680502881755,78575906605724,194205351692879,88128836618864,86012340488816,15682922105845,192150377613899,76809299315339,
    11138326613207,9654214085936,49267737643691,42801463053016,90707041733252,67893618297509,23913284993891760950290174858,43102050480922772703427972290,0,18785935314080,12417824214168,0,
    22384430041991,32420629057062824999724796897,0,955479257026,0,168003601713776,68181515324060,138579720292976,14548195101716,14974520937449,42145289358046,62015888444126,
    15487735974944,5238501166889,0,2960215465075075050943577002,0,0,8606007184739,0,118021154687632,80472252107460,207122214177392,43415173614302,
    41815270994954881459397086795,4145146778093,0,136039700122244,132909105171076,46845510306526,6888137707034,102985430485660,177066133703300,20734558620551,74971338525391,29669499882459,
    3509625835991,60695622208196,2871806415839,4155716424661,0,26014801480574,33329123271594262578910481701,2872427173841,0,20748718590869,9687684632006,0,
    3881509605926,172020285328019,8320425414011,29694464379809,153228259904156,45990211449110141584392870006,63550730626071749370579013137,0,201491176508051,120770084752037,37373245148053,72084633963215,
    42530366556292930256389557042,1852942867018,0,11912645463200,4480959533216,5218972488488,242303935466134,48254142139186,36735996152672,731956414258,11187047648941,84062962207463,
    25916923202439,54139360410796246017784171390,48271875656498,3183057326816,10884403449034,0,1598784823229,11831292743131,0,11613105048745,133583314373316,49393818422100,
    65384333986610,25495177546670,97732584819416,9789388115606,9742881672487,2239506700376,15769744198696,12661513276681,3070230549476,63865951034920249943625059240,17600910216187,0,
    15811284585512,0,27420514077641,14753715997926,26784540150779,17393946479636,22897599175266720526599474181,28248857455760565925163584615,0,118931217992414,118252596382424,13699620293771,
    7410009787921,0,35553504414620,832787493768,0,44995431669652940203401169790,3524020687701,0,20697984289895,723098043974,7326912237494,0,
    961334505513,0,175306237299416,10577128738400,15492584590439,196463195867867,185225682373336,8783610793795,10558309525705906556600618623,8931099299501,0,48416277154644,
    69876366461746,13789546171531,1175831216066,2494788818471,0,3756351575201,9377337995285190064703287330471711722230658,0,0,40358431968149,23804990475233,30285240486875,
    37121603685246,29199385512937,49942131395477,17521453321446,36710528338814,699458948336,3816833438171,0,27241333410821,49756038515582,167476042156796,4173500273481,
    6191799357626,0,21941175995552,22707788390910536993210387650,67668971375456,0,26871563570171,1588523831549925600161478433,0,31588746283977,18032319548519,76964320791380,
    20240301837437,3193979294710,0,25584314895383,0,65801231027024,53744318303111,82336016255824,144395005348632,25521215785979,950949409126,0,
    33931083061212657992729644027,0,27328323275756,4072361116759569207193007143,0,0,26689497222149,0,26906678283233,15115684433060,22192280587367,1393767253940,
    2707389699374,11974150737170,4825630658696,32546872792734586468279799539,0,21964915756115,19861455522968,58414289931164,47405366004641,11670902558114,18472956349600,91940569762640,
    5602063437785,29934747667416,0,32514848607335,21291049261235044451874787146,0,48432433613741,9981353021003,77858781285246,2452342462466,60071006456725,1946761058981,
    71176080608135,0,94374507596670,98249893497684] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB19201 : rowsRange 19201 19457 :=
  rowsChecked [147330951039827,25322087009423,1377728225807,156785684007760,57486342114204,10157782224311,65581634046855,16821340097696,7130836913840,90511083850631,62307308686229,74039699721086,
    24605934767207,6857368293497,48238671634448538742655307591,6125244141406,0,60486812978081,84891958004629,4787345051843,14510966459951,51672281795496,64180803619785,11111378927137211469751414462,
    0,0,13225227734771,0,35786868546385481023833001175,39594238387396383609869848852,0,0,184975181761376,22265211145319,146570943155045,54599352339416,
    111899165346674,169981903915872,60721593338843,107503501200254,40797575597088,110081186220926,20985361222871,60317782526894,9216278417433,136157258075006,38685709978634,11043820555739,
    22013854895264,2705007334961,55112397366696967687878234172,0,81724050525081,18227539234085,29802627091544,26780798831711,35350684650599,9886444310012,117932940086172,17587874319554,
    1246362625784,24060289371275,55882725477371,174767940324221,137361962847111,76607419075501,129514235513746,36632463952916,1109242441391,19691854646432,1069144894502,149626275515271,
    0,52347665402843,92644038429614,24969027275879,129093630708626,50133089668091,8577668242489782598016719196448505854979269,0,3558179099432,0,64381123578825,644206009607102263391219574608755925824091125385269396808,
    0,0,57663794727905,60847942552556,21682773314834,58357935262725,239182970637194,4207725793995,17456022179046,22032662154400,11766784347554,30755405188230,
    60539644431365,0,25528396434592,61599326948321,1619018145501,22991580712084,0,971585389052,47631512232783420315670695831,0,0,47617111247912,
    35028058786871,18517097205083,2946263700716,22900983745730,80477973138395,6219313991614,834632973758,0,56068197600261,62161179134986,52832728271892,1060924059386,
    0,65219078409211,24407175089312,44915694259283,8105660272601,29374796306247806391509079825,0,0,81348609985541,28432851291351,35380866862240,90696119766011,
    73237815905269,2919235605806,1824695132500224400958151942033932403401364,0,0,77542597872650,6597371777069,0,114679401696219,35114226568295,94043929332731,1622625247525,
    37971956878446,66848062196741,5517841813634,0,5025382030339958298684454027,35990737966356744166585683209,0,73053199420421,24036695252594352952822485313,61116898102295,0,12735295420685706231080592301270881362014842,
    0,0,3201394824299,49421735709821,2923312470638,2383287441338,0,2732857513466,15269447617946,0,13321528954314,29941726989527,
    15589556899171,0,42025416150116,242034157833179,45179599866963,19670078199355273204434231620,0,0,90848373001256,134916683615227,32186585599191,110783480482836,
    25465481874647,23348197215587,13332534808471,37377466444813600726454393124,0,79594619161665,190009856510965,99250167893015,161016075799547,46436481780839,29605478026470,45744471952518,
    0,37324440227031,17291832763535154920260917945,4881012248909,0,1295385651731,107625924545576,170413447465989,152511570791447,78446235503699,0,23173445733624,
    11663034043930,5049505829335,152636745600023,22832448818441,24126727146843,1628228838596,976937322618,0,5666940932247,61558122105959,40674011401355,68082714299495,
    6189618319501,0,32326630357109658476456468413,27784579665221,0,196520758496279,66278979030113,86876283227219,34871879683301,54581920514452213178549947951,0,76227129920615,
    32271276985549,27681501810895985057401438473,718064881894,0,10107198918650,30973777431767,0,3881677378341,3952376566694,0,1848010366411,72077067439204,
    215579004783656,118585221467219,103336762166367,89424993995879,20844600380741,701723873126,0,11115073392770,72971326606500,15150010617361,49927736544420,3589904815733,
    0,62097174056061,46754913340646,64459473177725] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB19457 : rowsRange 19457 19713 :=
  rowsChecked [86906985532526,31685114612966,643224115198202794976810676,0,3591565759460,0,0,22064975072581,103336762166367,13492757220911,728550640541,0,
    24497017081326,4619874882217,29726106209614,980007547476,21627140066659,100826471222375,52657461802913607287415262767,30476671668918939484449430106,6861965250720,0,7289280942033,24510858284351,
    0,187936041618524,24645378002254,59821864799401,3123917641006,47090359763271711693519998266,0,1271478119057,159884771347559,0,4635628688069,177713683909729,
    148929383517287,3010486884618,67702106377376,31801045175651,1635459818342,0,113067715218571,10385516154646,46568703020247,26719746542926,13071313555022,95442394172576,
    1636130906612,2945206736492,115423739661446,51921373121751,7528205275244,31971088155371781407085987242,0,1311290451395,0,13859154841166,97237472398496,1675641249821,
    59923182406850,121489877650571,169180707966074,71761907436746,1637473087151,0,0,16530507373160555105721798681,0,47502002769126,122341975674016,173346155154571,
    15616400445041,176231232326795,111277066177696,66119931022551,83099815791846,48978062232841,1675540586586,7346759684421,197644127325323,37697146080590,878891268806,1170798046561,
    0,76131080359106,57379924233446,61911030844631,63940922985702,0,32991992630591,6362255872906,36765375270694216783441712760,0,19352149577483,201076074630302,
    0,30115270511971,0,6233926947035,70545844489431,0,21719297314250,211722677800096,0,100598619851978,75043228896486,17215463441937423248220246022,
    24180162579863,41549782076771,740714121619,0,11490648150289,1568686503422,0,8866003701655,19636624051924,18061360910121,137840767814858,151590367415498,
    66785466404082,56165941660937,150768954920138,0,14746373635903383104768725467,0,0,33200919301518,62979739503881,118267796540631,124285448375511,165939064622285,
    124219513916631,5587416929441,43713623510371,0,86891298835691,27667179799950213280381816992,10608848398719625222550487517,4931343897131,0,169457985014989,41103088700771,129973562133719,
    0,1046646649610,198311826967757,1644435628529,22694691098094,0,92798304931058,131261398011110,4367176454988,0,127203761212646,27298375945640,
    124713670036710,1574569263790124761889140534,0,0,8977656074201,0,11938918584348,3079289928265092067361851174,0,0,49846450933091,101731333590281,
    22060462001711,11750646320369095561749483415,0,66583384837475,36978158488974,102540851039506,176166891703538,19828555402799,127864783523081,6258790781204,73009427664176,157697794133240,
    106548156189989,167301072571634,62727074630975,11312675442473,64686838009146,159170900806921,45460299468131,256729740758251,52460810947931,2307253101128,3962342233052,0,
    2747034261646,1141119151301,6696206356694,0,12218242453595,2308192623134,1425576846596,10257388556222,989318904071,0,7585717571909,0,
    1765634236803,80157226323263,0,21956577480288,10798554435504,14187065528086,85857084132666,54804967692969436219124502343,123243516153136,20790980398670,48823297163676728508704380206,0,
    0,84544166317381,163399514213669,57770413935971,25536768265823,11555223654215,7312695023464884878412785889054113728063909,7594190065794,0,24906965150444067797803751402,33951505802323986653571491372,12399386054441,
    0,24121070183731052746190638600,0,0,37424734424558,78778424380771,951016521776,35481666119037273236081506250,0,30031787085359,160441489706298,94414454148451,
    8555021226144,16854743535577,60865155976571,0,118771465342286,156046161104186,44652157750739,166285044370751,10380399104006,0,13735741640644,1388650194249,
    2314651851270,7067653918946,0,102589572074843] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB19713 : rowsRange 19713 19969 :=
  rowsChecked [25043115462219,21668865003089,43888542764504,1354927990496,91492618095989,50172029586896,21138843202820699383471820566,9364183699404206727854325857,0,23491877293655,0,33372399226431,
    2746950376121,1672591422707129733741570813,0,120010613738851,70383877246376,961468725386,38072704061024,0,58229119798730,15387492110235,10172428734425,16887257779924,
    33443450736206,165159511280995,44046080822831,161156333325659,163276956650851,128138721906023,205700596780379,14905818238775,122234081398139,114640830877070,16454925700833,30150519442991,
    2692122433568,16441185160916,0,5633621382071,0,26313050471224755772628946644,59594452442504602579432919511,0,0,47403403070939,12265201881119,4309798377915,
    4199227558415848777365609241,0,170636215340405,22540122607262,13882624113016132190318200286210413943618742,13595987431232,10535504465881,55978791816646,8326800756896,3648423746474,130355696782743,0,
    25207850946206,18909398847383,16529516212882172656205451037,1658864034047,0,10286631243801,43114274246161,37942814854703,10951411650521,9629853569289,0,1368769193555,
    806111708613,0,127811935292826,6310431052247,35348805602863,44159880678959,13675610097754316570449958263,0,180512123538839,17702395596761,62843189743112,87329788153307,
    3338246575724,44839810911791,9632722473570,24965881454046293292400796980,28647398329994,107043235057079,63074860031565894026371550932,46182390845041,0,78341646339536,112768913001926,159773387410856,
    21877254803241,36015866333425530068776537675,0,2034153578168,0,88095634509258,13540520548404982036146742654751007626527813,56629949124092,0,43555179482671,132895532404166,58193199779324,
    13498746687636,45412819947089,19310995066671,4216466724700,36283071544358324547585331419,54636904116396793699950939699,137377599212998,71919781039639,44022911487566,34741237345041610807269412630,0,10713997266972,
    7653229089156,2138021321786,0,102532848307667,0,45114202279471,2266518018964,78220095409646,0,9654113423454,1797645168164,118424327966168,
    60561404481041,53430047493679,86904888380924,54825106558580,56213790281309,121440200314338,17434866110359,12323536261081,0,10757232152621,202193638542794,0,
    95610233441809,241811339627974,10995133075481,61639592267311,0,20955833323514,3665754609734,16329432125273,0,6334070149690,18949681246164805698436748014,0,
    13000161382361,56801361940015,3718351181154,53816520001005275612375436958,3000621881381,5001539770316,1530518332277,0,24176454815444,12434366550370,118242781711868,57625104512584780640927370827,
    8919322925549333106988701094,0,149690280594926,94012203617839,1363283044703,0,106650044222984,67977521155631,854530752890,16061255429043318101916019534,0,48834919026352,
    167880003964412,9011864817878,59615932417867865145988894283,38538998324680811843550203695,0,70379750051375,18726087310451655848465813465,39061385399966,0,1669500790068,62518198292063,91125046070859,
    146401610714641,113130579447343,4609053578294,901272077156,28649109606100,4393701233771,5678970197153,0,100561978412591,13473691069505921139196086257929434607685002,0,0,
    29002907537106,72780066344543,3725934482903,13577237229037492906174694472953659809370601,0,0,35097348689581,25069539577641,0,7688746455706,16138087976921,16382045475110,
    2892912157865,0,56610597481731354223689354995,118590271409711,0,11036656685381,893638442441,0,135288282172979,153856482758182,6355712758694,0,
    1672705245649,2341914827524,0,23087126957895,0,62352691056236,181320651132463,187076880387631,49352445808286,39161478270755,2015463759320,0,
    39293498183446,21091158347801,64590788447860,22982537793344,70575791820446,43823010959126,51725180358356,35055036550931,36229022240468,112190937910880,7651853358134,14341789722254865826086984166101126215666589,
    20203425517529,0,148557684297291,1363283044703] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem rowsB19969 : rowsRange 19969 20001 :=
  rowsChecked [66515350100297468025990303664,0,7430947754594,138895048068683,1846903070672,57798348000944,48687615069908,6659229373026,23590374773876422071554167204,0,13295591378989,9050821513541,
    122195359583839,29166770605891,1303774260550,1400209697963,50838407844685017851390611222,1506526922546,0,206829200100939,30889189574156639432981106608,2347652635562,0,3835925911148,
    0,53252612142621487442859940000,19791645528004,0,26928438333411,155200237096544,157521683697248,42613038141278] (by decide +kernel)

private theorem rowsAll : rowsRange 1 20001 :=
  (rowsJoin (rowsJoin (rowsJoin (rowsJoin (rowsJoin (rowsJoin rowsB1 rowsB257) (rowsJoin rowsB513 rowsB769))
    (rowsJoin (rowsJoin rowsB1025 rowsB1281) (rowsJoin rowsB1537 (rowsJoin rowsB1793 rowsB2049))))
    (rowsJoin (rowsJoin (rowsJoin rowsB2305 rowsB2561) (rowsJoin rowsB2817 (rowsJoin rowsB3073 rowsB3329)))
    (rowsJoin (rowsJoin rowsB3585 rowsB3841) (rowsJoin rowsB4097 (rowsJoin rowsB4353 rowsB4609)))))
    (rowsJoin (rowsJoin (rowsJoin (rowsJoin rowsB4865 rowsB5121) (rowsJoin rowsB5377 (rowsJoin rowsB5633 rowsB5889)))
    (rowsJoin (rowsJoin rowsB6145 rowsB6401) (rowsJoin rowsB6657 (rowsJoin rowsB6913 rowsB7169))))
    (rowsJoin (rowsJoin (rowsJoin rowsB7425 rowsB7681) (rowsJoin rowsB7937 (rowsJoin rowsB8193 rowsB8449)))
    (rowsJoin (rowsJoin rowsB8705 rowsB8961) (rowsJoin rowsB9217 (rowsJoin rowsB9473 rowsB9729))))))
    (rowsJoin (rowsJoin (rowsJoin (rowsJoin (rowsJoin rowsB9985 rowsB10241) (rowsJoin rowsB10497 (rowsJoin rowsB10753 rowsB11009)))
    (rowsJoin (rowsJoin rowsB11265 rowsB11521) (rowsJoin rowsB11777 (rowsJoin rowsB12033 rowsB12289))))
    (rowsJoin (rowsJoin (rowsJoin rowsB12545 rowsB12801) (rowsJoin rowsB13057 (rowsJoin rowsB13313 rowsB13569)))
    (rowsJoin (rowsJoin rowsB13825 rowsB14081) (rowsJoin rowsB14337 (rowsJoin rowsB14593 rowsB14849)))))
    (rowsJoin (rowsJoin (rowsJoin (rowsJoin rowsB15105 rowsB15361) (rowsJoin rowsB15617 (rowsJoin rowsB15873 rowsB16129)))
    (rowsJoin (rowsJoin rowsB16385 rowsB16641) (rowsJoin rowsB16897 (rowsJoin rowsB17153 rowsB17409))))
    (rowsJoin (rowsJoin (rowsJoin rowsB17665 rowsB17921) (rowsJoin rowsB18177 (rowsJoin rowsB18433 rowsB18689)))
    (rowsJoin (rowsJoin rowsB18945 rowsB19201) (rowsJoin rowsB19457 (rowsJoin rowsB19713 rowsB19969)))))))

private theorem rowsGood : ∀ n : ℕ, 1 ≤ n → n ≤ 20000 → good n := by
  intro n hn hmax
  exact rowsAll n hn hn (Nat.lt_succ_of_le hmax)

private lemma rat_choose (n k : ℕ) (hn : 0 < n) (big : 128 ≤ (Nat.primesLE (4^k)).card)
    (sep : 4 * (ratBad n (Nat.primesLE (4^k))).card < (ratPool n k).card)
    (A B : Finset ℕ) (a : 4 * A.card ≤ (ratPool n k).card)
    (b : 4 * B.card ≤ (ratPool n k).card)
    (ha : ∀ q ∈ ratPool n k, q ∉ A → ∀ [NeZero q], ratSparse (Nat.primesLE (4^k)) q)
    (hb : ∀ q ∈ ratPool n k, q ∉ B → ∀ [NeZero q], ratDrift n (Nat.primesLE (4^k)) q) :
    good n := by
  let P := Nat.primesLE (4^k)
  have gap : (A ∪ B ∪ ratBad n P).card < (ratPool n k).card := by
    have ab := card_union_le A B
    have full := card_union_le (A ∪ B) (ratBad n P)
    change 4 * (ratBad n P).card < _ at sep
    omega
  obtain ⟨q,hq,out⟩ := exists_mem_notMem_of_card_lt_card gap
  simp only [mem_union,not_or] at out
  have ⟨top,hp⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hq).1
  have large : 4^k + 2*n + 5 < q := lt_of_not_ge fun h =>
    (mem_sdiff.mp hq).2 (Nat.mem_primesLE.mpr ⟨h,hp⟩)
  let : Fact q.Prime := ⟨hp⟩
  have hq' : 2*n+1 < q := lt_of_le_of_lt (by have := Nat.zero_le (4^k); omega) large
  have lt : ∀ p ∈ P, p + 4 < q := fun p h => by have := (Nat.mem_primesLE.mp h).1; omega
  obtain ⟨s,hs,hit⟩ := rat_hit n q P hn hq' lt big top (ha q hq out.1.1) (hb q hq out.1.2)
  exact ⟨s,fun p h => (Nat.mem_primesLE.mp (mem_powerset.mp hs h)).2,
    rat_lift hp out.2 (mem_powerset.mp hs) hn hit⟩

private lemma rat_singleton {n : ℕ} (hn : 2 ≤ n) (hp : (2*n-3).Prime) : good n := by
  refine ⟨{2*n-3},by simpa,?_⟩
  rw [weight_eq,shifted,shifted,prod_singleton,prod_singleton,
    show 2*n-3+4 = 2*n+1 by omega,show 2*n-3+2 = 2*n-1 by omega]
  push_cast [Nat.cast_sub (show 1 ≤ 2*n by omega)]
  rfl

private theorem rat_witness {n : ℕ} (hn : 0 < n) (h : good n) :
    ∃ m : ℕ, 1 < m ∧ Squarefree m ∧ ∏ p ∈ m.primeFactors, (((p:ℚ)+4)/(p+2)) =
      (2*(n:ℚ)+1)/(2*n-1) := by
  obtain ⟨s,hp,e⟩ := h
  have ne : s.Nonempty := by
    by_contra! hem
    rw [hem, weight,prod_empty] at e
    have : (1:ℚ) ≤ n := by exact_mod_cast hn
    rw [eq_div_iff (by linarith)] at e
    linarith
  refine ⟨∏ p ∈ s, p, ?_, squarefree_product_of_primes s hp, ?_⟩
  · obtain ⟨p,ps⟩ := ne
    exact (hp p ps).one_lt.trans_le (Nat.le_of_dvd (prod_pos fun q hq => (hp q hq).pos)
      (dvd_prod_of_mem id ps))
  · rw [Nat.primeFactors_prod hp]
    exact e

/-- A count of the nearly aligned nonprincipal characters. The cutoff parameter
only trims the small primes. No prescribed product occurs in this estimate. -/
def H1 : Prop := ∀ t : ℕ, ∀ᶠ k : ℕ in atTop,
  ∃ E : Finset ℕ, 4 * E.card ≤ (ratPool t k).card ∧
    ∀ q ∈ ratPool t k, q ∉ E → ∀ [NeZero q], ratSparse (Nat.primesLE (4^k)) q

/-- Lower bound for the signed mean on the aligned characters. The bound allows
negative bias and is stated without division to include empty sets. -/
def H2 : Prop := ∀ n : ℕ, 20000 < n → ¬(2*n-3).Prime → ∃ᶠ k : ℕ in atTop,
  ∃ E : Finset ℕ, 4 * E.card ≤ (ratPool n k).card ∧
    ∀ q ∈ ratPool n k, q ∉ E → ∀ [NeZero q], ratDrift n (Nat.primesLE (4^k)) q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a375351.main := by
  intro h1 h2 n hn
  apply rat_witness hn
  by_cases small : n ≤ 20000
  · exact rowsGood n hn small
  by_cases one : (2*n-3).Prime
  · exact rat_singleton (by omega) one
  obtain ⟨k,⟨B,b,hb⟩,⟨A,a,ha⟩,sep,big⟩ := ((h2 n (by omega) one).and_eventually
    ((h1 n).and ((rat_separation n).and rat_grow))).exists
  exact rat_choose n k hn big sep A B a b ha hb

end OMA.R_oeis_a375351_R3
