import FormalConjectures.ErdosProblems.«251»

/-!
Finite dyadic lag tests for the prime binary series (zero-based prime ranks).
H1 asks for disagreement at every lag in one common dyadic band, on unbounded
bands. Each comparison uses two finite weighted prime-gap words. H1 is open.
H2 is the unconditional prime-growth input used to bound the omitted digits.

The proof of H2 and the dyadic enclosure are from the merged R1 reduction by
Ico-NLE (#38493), which credits OrangeHeadz for the prime-growth estimates.
The bounded-gap iteration is from the R2 reduction by perturbedmuffin (#116453). The weighted gap-tail
recurrence follows the formulation used by Johan Land in his conditional proof.
-/

namespace OMA.R_Erdos251_erdos_251_R3

/-- Each sufficiently far search must reach a common dyad where every candidate
lag has an observed discrepancy larger than one quarter of the dyadic modulus. -/
def H1 : Prop := ∀ s : ℕ, ∃ j ≥ s,
  let N := 2^j
  let g (i : ℕ) := Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i
  let b := 6 + (((Finset.Ico N (4*N)).sup g).log2 + 1)
  let Q : ℕ := 2^b
  let w (n : ℕ) := ∑ i ∈ Finset.range b, 2^(b-1-i)*g (n+i)
  ∀ h : ℕ, 0 < h → 2*h ≤ N → ∃ n : ℕ, N ≤ n ∧ n ≤ 3*N ∧
    let r : ℤ := ((w n:ℤ) - w (n+h)) % (Q:ℤ)
    (Q:ℤ) < 4*min r ((Q:ℤ)-r)

/-- The polynomial majorant used for the part of each tail beyond the sampled gaps. -/
def H2 : Prop := ∀ n : ℕ, (Nat.nth Nat.Prime n:ℝ) ≤ 17*((n:ℝ)+2)^2

theorem pi_nth (n : ℕ) : Nat.primeCounting (Nat.nth Nat.Prime n) = n + 1 := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, if_pos (Nat.prime_nth_prime n)]
  have := Nat.primeCounting'_nth_eq n
  rw [Nat.primeCounting'] at this
  rw [this]

theorem log_le_two_sqrt (x : ℝ) (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx.le
  linarith

/-- A polynomial bound for the `n`-th prime, from Chebyshev's lower bound for `π`. -/
theorem nth_prime_le (n : ℕ) : (Nat.nth Nat.Prime n : ℝ) ≤ 17 * ((n : ℝ) + 2) ^ 2 := by
  set p : ℕ := Nat.nth Nat.Prime n with hp
  have hp2 : 2 ≤ p := by
    have := Nat.add_two_le_nth_prime n
    omega
  have hp2r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hpi := Chebyshev.pi_ge p
  rw [pi_nth n] at hpi
  rw [div_le_iff₀ hlogp] at hpi
  push_cast at hpi
  have hL : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlog1 : Real.log (p : ℝ) ≤ Real.log ((p : ℝ) + 1) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog2 : Real.log ((p : ℝ) + 1) ≤ 2 * Real.sqrt ((p : ℝ) + 1) :=
    log_le_two_sqrt _ (by linarith)
  set s : ℝ := Real.sqrt ((p : ℝ) + 1) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = (p : ℝ) + 1 := Real.sq_sqrt (by linarith)
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  -- p * log 2 ≤ 2 * (n + 2) * s
  have h1 : (p : ℝ) * Real.log 2 ≤ 2 * ((n : ℝ) + 2) * s := by
    have h2 : ((n : ℝ) + 1) * Real.log (p : ℝ) ≤ ((n : ℝ) + 1) * (2 * s) :=
      mul_le_mul_of_nonneg_left (hlog1.trans hlog2) (by linarith)
    nlinarith
  -- hence 0.69 * p ≤ 2 * (n + 2) * s
  have h3 : 0.69 * (p : ℝ) ≤ 2 * ((n : ℝ) + 2) * s := by
    have : 0.69 * (p : ℝ) ≤ (p : ℝ) * Real.log 2 := by nlinarith
    linarith
  -- square
  have h4 : (0.69 * (p : ℝ)) ^ 2 ≤ (2 * ((n : ℝ) + 2) * s) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h3 2
  have h5 : (2 * ((n : ℝ) + 2) * s) ^ 2 = 4 * ((n : ℝ) + 2) ^ 2 * ((p : ℝ) + 1) := by
    rw [← hs2]; ring
  rw [h5] at h4
  by_contra hcon
  rw [not_le] at hcon
  have hm : 0 < ((n : ℝ) + 2) ^ 2 := by positivity
  -- 4 (n+2)^2 (p+1) < (4/17) p (p+1) ≤ (6/17) p^2 < 0.4761 p^2
  have h6 : 4 * ((n : ℝ) + 2) ^ 2 * ((p : ℝ) + 1) ≤ 4 / 17 * (p : ℝ) * ((p : ℝ) + 1) := by
    have : 4 * ((n : ℝ) + 2) ^ 2 ≤ 4 / 17 * (p : ℝ) := by linarith
    exact mul_le_mul_of_nonneg_right this (by linarith)
  nlinarith

theorem polynomial_growth : H2 := nth_prime_le

private theorem enclosure (growth : H2) (n : ℕ) :
    let f := fun i : ℕ => (Nat.nth Nat.Prime i : ℝ) / 2 ^ i
    let e := 34 * (((n : ℝ) + 2)^2 + 2 * (n + 2) + 3) / 2 ^ n
    (∑ i ∈ Finset.range n, f i) ≤ ∑' i, f i ∧
      (∑' i, f i) ≤ (∑ i ∈ Finset.range n, f i) + e := by
  let f := fun i : ℕ => (Nat.nth Nat.Prime i : ℝ) / 2 ^ i
  let E := fun i : ℕ => 34 * (((i : ℝ) + 2)^2 + 2 * (i + 2) + 3) / 2 ^ i
  change _ ≤ ∑' i, f i ∧ (∑' i, f i) ≤ _ + E n
  have step (i : ℕ) : f i + E (i + 1) ≤ E i := by
    have hp := growth i
    dsimp [f, E]
    push_cast
    rw [pow_succ (2 : ℝ) i, ← div_div, div_right_comm, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have bound (a k : ℕ) :
      (∑ i ∈ Finset.range k, f (i + a)) + E (k + a) ≤ E a := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.succ_add]
      rw [add_assoc]
      exact (add_le_add (le_refl _) (step (k + a))).trans ih
  have blocks (a k : ℕ) : (∑ i ∈ Finset.range k, f (i + a)) ≤ E a := by
    have : 0 ≤ E (k + a) := by dsimp [E]; positivity
    linarith [bound a k]
  have nonneg (i : ℕ) : 0 ≤ f i := by dsimp [f]; positivity
  have conv : Summable f := by
    apply summable_of_sum_range_le (c := E 0) nonneg
    simpa using blocks 0
  have split := conv.sum_add_tsum_nat_add n
  have lo : 0 ≤ ∑' i, f (i + n) := tsum_nonneg fun i => nonneg (i + n)
  have hi := Real.tsum_le_of_sum_range_le (fun i => nonneg (i + n)) (blocks n)
  constructor <;> linarith

private theorem gap_orbit (growth : H2) :
    let p := Nat.nth Nat.Prime
    let X : ℝ := ∑' n:ℕ, (p n:ℝ)/2^n
    ∃ G : ℕ→ℝ, (∀ m, 0 < G m) ∧
      (∀ m, G (m+1) = 2*G m - ((p (m+1)-p m:ℕ):ℝ)) ∧
      (∀ m, G m ≤ 17*((m:ℝ)+2)^2+34*(m+2)+51) ∧
      (∀ n h:ℕ, ∃ z:ℤ, G (n+h)-G n=(2:ℝ)^n*((2:ℝ)^h-1)*(X/2)+z) := by
  let p (m : ℕ) := Nat.nth Nat.Prime m
  let X : ℝ := ∑' i : ℕ, (p i : ℝ)/2^i
  let P (m : ℕ) : ℝ := ∑ i ∈ Finset.range m, (p i : ℝ)/2^i
  let a : ℕ → ℕ := Nat.rec 0 (fun m v => 2*v+p m)
  let T (m : ℕ) : ℝ := (2:ℝ)^m*(X/2) - (Nat.cast (R := ℝ) (a m))
  let G (m : ℕ) : ℝ := T m - (p m:ℝ)

  have henc (m:ℕ) : P m ≤ X ∧ X ≤ P m +
      34*(((m:ℝ)+2)^2 + 2*(m+2)+3)/2^m :=
    enclosure growth m
  have hconv : Summable (fun i:ℕ => (p i:ℝ)/2^i) :=
    summable_of_sum_range_le (c := X) (fun i => by positivity) (fun m => (henc m).1)
  have hp : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have ha (m:ℕ) : (2:ℝ)^m*P m = 2*(Nat.cast (R := ℝ) (a m)) := by
    induction m with
    | zero => simp [P,a]
    | succ m ih =>
      have step : P (m+1) = P m + (p m:ℝ)/2^m := by
        simp [P,Finset.sum_range_succ]
      rw [step,show a (m+1)=2*a m+p m from rfl,pow_succ]
      push_cast
      calc
        _ = 2*((2:ℝ)^m*P m)+2*(p m:ℝ) := by field_simp
        _ = _ := by rw [ih]; ring
  have hrem (m:ℕ) : T m=((2:ℝ)^m/2)*(X-P m) := by
    dsimp only [T]
    linear_combination (1/2:ℝ)*ha m
  have htsum (m:ℕ) : T m=∑' j:ℕ, (p (j+m):ℝ)/2/2^j := by
    have hs := hconv.sum_add_tsum_nat_add m
    change P m+(∑' j:ℕ, (p (j+m):ℝ)/2^(j+m))=X at hs
    rw [hrem, show X-P m=_ from (eq_sub_of_add_eq' hs).symm, ← tsum_mul_left]
    congr 1
    funext j
    rw [pow_add]
    field_simp
  have hshift (m:ℕ) : Summable (fun j:ℕ => (p (j+m):ℝ)/2/2^j) := by
    have hs := (summable_nat_add_iff m).2 hconv
    have heq : (fun j:ℕ => (p (j+m):ℝ)/2/2^j) =
        (fun j:ℕ => ((2:ℝ)^m/2)*((p (j+m):ℝ)/2^(j+m))) := by
      funext j
      rw [pow_add]
      field_simp
    rw [heq]
    exact hs.mul_left ((2:ℝ)^m/2)
  have hnn (m:ℕ) : 0 ≤ G m := by
    have hs : Summable (fun j:ℕ => (p m:ℝ)/2/2^j) := by
      simpa only [div_eq_mul_inv,one_mul,one_div,inv_pow] using
        summable_geometric_two.mul_left ((p m:ℝ)/2)
    have hle := hs.tsum_le_tsum (g := fun j:ℕ => (p (j+m):ℝ)/2/2^j)
      (fun j => by gcongr; exact_mod_cast hp.monotone (Nat.le_add_left m j))
      (hshift m)
    rw [tsum_geometric_two', ← htsum] at hle
    exact sub_nonneg.mpr hle
  have hrec (m:ℕ) : G (m+1)=2*G m-((p (m+1)-p m:ℕ):ℝ) := by
    simp only [G,T,show a (m+1)=2*a m+p m from rfl,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat,Nat.cast_sub (hp.monotone (Nat.le_succ _)),pow_succ]
    ring
  have hpos (m:ℕ) : 0 < G m := by
    have hg : 0 < ((p (m+1)-p m:ℕ):ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt (hp (Nat.lt_succ_self m))
    linarith [hrec m,hnn (m+1)]
  have hbound (m:ℕ) : G m ≤ 17*((m:ℝ)+2)^2+34*(m+2)+51 := by
    have hh := mul_le_mul_of_nonneg_left (henc m).2 (show (0:ℝ) ≤ 2^m by positivity)
    have hp0 : (0:ℝ) ≤ p m := by positivity
    have hcancel : (2:ℝ)^m*(34*(((m:ℝ)+2)^2+2*(m+2)+3)/2^m)
        = 34*(((m:ℝ)+2)^2+2*(m+2)+3) := by field_simp
    rw [mul_add,hcancel] at hh
    dsimp only [G]
    rw [hrem]
    linarith only [hh,hp0]

  refine ⟨G,hpos,hrec,hbound,?_⟩
  intro n h
  refine ⟨(Nat.cast (R := ℤ) (a n))+(Nat.cast (R := ℤ) (p n))-
    ((Nat.cast (R := ℤ) (a (n+h)))+(Nat.cast (R := ℤ) (p (n+h)))),?_⟩
  dsimp only [G,T]
  push_cast
  rw [pow_add]
  ring

private theorem period_for_rat (r:ℚ) : ∃ h s:ℕ, 0<h ∧ ∀ n≥s, ∃ z:ℤ,
    (2:ℝ)^n*((2:ℝ)^h-1)*(r:ℝ)=z := by
  obtain ⟨u,d,odd,split⟩ := Nat.exists_eq_two_pow_mul_odd r.den_nz
  have dp : 0<d := by obtain ⟨b,hb⟩ := odd;omega
  let h:=d.totient
  refine ⟨h,u,Nat.totient_pos.mpr dp,?_⟩
  intro n un
  have per : (2:ℕ)^h ≡ 1 [MOD d] := Nat.ModEq.pow_totient odd.coprime_two_left
  have one : 1≤(2:ℕ)^h := Nat.succ_le_of_lt (by positivity)
  have dd : d∣(2:ℕ)^h-1 := (Nat.modEq_iff_dvd' one).mp per.symm
  have whole : r.den∣(2:ℕ)^n*((2:ℕ)^h-1) := by rw [split];exact Nat.mul_dvd_mul (pow_dvd_pow 2 un) dd
  obtain ⟨m,hm⟩ := whole
  have e := congrArg (fun a:ℕ => (a:ℝ)) hm
  push_cast [Nat.cast_sub one] at e
  refine ⟨(m:ℤ)*r.num,?_⟩
  change (2:ℝ)^n*((2:ℝ)^h-1)=(r.den:ℝ)*m at e
  rw [e,Rat.cast_def]
  push_cast
  field_simp [show (r.den:ℝ)≠0 by exact_mod_cast r.den_nz]

private theorem short_gap_run (T : ℕ → ℝ) (g : ℕ → ℕ)
    (hrec : ∀ n, T (n+1) = 2*T n - g n)
    (i r M : ℕ) (h : ∀ k < r, g (i+k) ≤ M) :
    (2:ℝ)^r*(T i-M) ≤ T (i+r)-M := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hlim := ih (fun k hk => h k (by omega))
    have hg : (g (i+r) : ℝ) ≤ M := by exact_mod_cast h r (by omega)
    rw [show i+(r+1) = (i+r)+1 by omega, hrec (i+r), pow_succ]
    linarith

private theorem room (j:ℕ) (hj:8≤j) : 8*j+62≤2^j := by
  induction j,hj using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ];omega

private theorem far_of_cross (v : ℤ) (q : ℕ) (hq : 0<q)
    (both : (q:ℤ)<4*min (v%(q:ℤ)) ((q:ℤ)-v%(q:ℤ))) (z : ℤ) : 1/4 < |(v:ℝ)/q-z| := by
  let r : ℤ := v%(q:ℤ)
  let a : ℤ := v/(q:ℤ)
  have qp : (0:ℤ)<q := by exact_mod_cast hq
  have qR : (0:ℝ)<q := by exact_mod_cast hq
  have low : 0≤r := Int.emod_nonneg _ qp.ne'
  have high : r<(q:ℤ) := Int.emod_lt_of_pos _ qp
  have rem : r+(q:ℤ)*a=v := Int.emod_add_mul_ediv ..
  have rr : (r:ℝ)+(q:ℝ)*(a:ℝ)=v := by exact_mod_cast rem
  have eq : (v:ℝ)/q-a=(r:ℝ)/q := by field_simp; linarith only [rr]
  have next : (v:ℝ)/q-((a+1:ℤ):ℝ)=-(((q:ℝ)-r)/q) := by
    push_cast; field_simp;linarith only [rr]
  have rlow : (0:ℝ)≤(r:ℝ)/q := div_nonneg (by exact_mod_cast low) qR.le
  have rhi : (0:ℝ)≤((q:ℝ)-r)/q := div_nonneg (by exact_mod_cast sub_nonneg.mpr high.le) qR.le
  have l : (q:ℤ)<4*r := by omega
  have u : (q:ℤ)<4*((q:ℤ)-r) := by omega
  have lr : (q:ℝ)<4*r := by exact_mod_cast l
  have ur : (q:ℝ)<4*((q:ℝ)-r) := by exact_mod_cast u
  by_cases zz : z≤a
  · have bound := (lt_div_iff₀ qR).mpr (show (1/4:ℝ)*q<r by linarith only [lr])
    have ord : (z:ℝ)≤a := by exact_mod_cast zz
    linarith only [bound,eq,ord,le_abs_self ((v:ℝ)/q-z)]
  · have ord : (a:ℝ)+1≤z := by exact_mod_cast (show a+1≤z by omega)
    have bound := (lt_div_iff₀ qR).mpr (show (1/4:ℝ)*q<(q:ℝ)-r by linarith only [ur])
    push_cast at next
    linarith only [bound,next,ord,neg_le_abs ((v:ℝ)/q-z)]

/-- An integer gap word is obtained by iterating the tail recurrence. -/
private theorem fold_identity (G : ℕ→ℝ) (g : ℕ→ℕ) (n b : ℕ)
    (st : ∀ i, G (i+1)=2*G i-(g i:ℝ)) :
    (2:ℝ)^b*G n-G (n+b)=((∑ i ∈ Finset.range b, 2^(b-1-i)*g (n+i):ℕ):ℝ) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have split : (∑ i ∈ Finset.range (b+1), 2^(b+1-1-i)*g (n+i)) =
        2*(∑ i ∈ Finset.range b, 2^(b-1-i)*g (n+i))+g (n+b) := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      simp only [show b+1-1-b=0 by omega, pow_zero, one_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      have h := Finset.mem_range.mp hi
      rw [show b+1-1-i=(b-1-i)+1 by omega,pow_succ]
      ring
    rw [split,←Nat.add_assoc,st,pow_succ]
    push_cast at ih ⊢
    linear_combination 2*ih

/-- Bound the terminal carry in both windows, uniformly on the enlarged dyad. -/
private theorem terminal_control (G : ℕ→ℝ) (g : ℕ→ℕ) (j s : ℕ)
    (pos : ∀ n, 0<G n) (st : ∀ n, G (n+1)=2*G n-(g n:ℝ))
    (bound : ∀ n, G n ≤ 17*((n:ℝ)+2)^2+34*(n+2)+51)
    (hj : 8≤j) (low : 2^j ≤ s) (high : 2*s ≤ 7*2^j) :
    let D := (Finset.Ico (2^j) (4*2^j)).sup g
    let b := 6+(D.log2+1)
    G (s+b) ≤ (2:ℝ)^b/64 := by
  let N : ℕ := 2^j
  let D := (Finset.Ico N (4*N)).sup g
  let b := 6+(D.log2+1)
  let T := 2*j+12
  let U (i : ℕ) := 17*((i:ℝ)+2)^2+34*(i+2)+51
  have umono {i v:ℕ} (h:i≤v) : U i≤U v := by dsimp [U];gcongr
  have poly : 2*U (4*N) ≤ (2:ℝ)^T := by
    dsimp [U,N,T];push_cast
    rw [pow_add,Nat.mul_comm 2 j,pow_mul]
    norm_num
    have h : (1:ℝ)≤2^j := one_le_pow₀ (by norm_num)
    nlinarith only [sq_nonneg ((2:ℝ)^j-1),h]
  have Dbound : D≤2^T := by
    apply Finset.sup_le
    intro i hi
    have ub : G i≤U (4*N) := (bound i).trans (umono (Finset.mem_Ico.mp hi).2.le)
    exact_mod_cast (show (g i:ℝ)≤(2:ℝ)^T by linarith only [st i,(pos (i+1)).le,ub,poly])
  have lg : D.log2≤T := by
    by_contra! ht
    by_cases z:D=0
    · simp [z] at ht
    · have p := Nat.log2_self_le z
      have bad := Nat.pow_lt_pow_right (by decide : 1<2) ht
      omega
  have end_le : s+b+T≤4*N := by
    have space := room j hj
    dsimp [N,b,T] at *
    omega
  have last : G (s+b+T)≤(2:ℝ)^T := by
    have cap : G (s+b+T)≤U (4*N) := (bound _).trans (umono end_le)
    have nn : 0≤U (4*N) := by dsimp [U];positivity
    linarith only [cap,nn,poly]
  have run := short_gap_run G g st (s+b) T D (fun i hi => Finset.le_sup (Finset.mem_Ico.mpr
    (show N ≤ s+b+i ∧ s+b+i<4*N by change N ≤ s at low;omega)))
  have cap : G (s+b)≤(D:ℝ)+1 := by
    have d0 : (0:ℝ)≤D := Nat.cast_nonneg _
    have sc : G (s+b)-(D:ℝ)≤1 := le_of_mul_le_mul_left
      (show (2:ℝ)^T*(G (s+b)-D)≤(2:ℝ)^T*1 by linarith only [run,last,d0]) (by positivity)
    linarith only [sc]
  have db : D+1 ≤ (2:ℕ)^(D.log2+1) := Nat.lt_log2_self
  have budget : (64:ℝ)*(D+1)≤(2:ℝ)^b := by
    change (64:ℝ)*(D+1)≤2^(6+(D.log2+1))
    rw [pow_add]; norm_num
    exact_mod_cast db
  change G (s+b)≤(2:ℝ)^b/64
  linarith only [budget,cap]

theorem main : H1 → H2 → type_of% @Erdos251.erdos_251 := by
  intro words growth
  by_contra rat
  obtain ⟨r,hr⟩ := exists_rat_of_not_irrational rat
  let X : ℝ := ∑' n : ℕ, (Nat.nth Nat.Prime n:ℝ)/2^n
  let g (i : ℕ) := Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i
  have xrat : X/2=((r/2:ℚ):ℝ) := by change X=(r:ℝ) at hr; rw [hr]; norm_num
  obtain ⟨H,u,hH,period⟩ := period_for_rat (r/2)
  obtain ⟨G,pos,st,bound,phase⟩ := gap_orbit growth
  change ∀ i, G (i+1)=2*G i-(g i:ℝ) at st
  obtain ⟨j,hj,allh⟩ := words (max 8 (max u (2*H)))
  let N : ℕ := 2^j
  let D := (Finset.Ico N (4*N)).sup g
  let b := 6+(D.log2+1)
  let Q : ℕ := 2^b
  let w (n : ℕ) := ∑ i ∈ Finset.range b, 2^(b-1-i)*g (n+i)
  have hN : j≤N := Nat.lt_two_pow_self.le
  have allowed : 2*H≤N := by omega
  obtain ⟨n,lo,hi,hit⟩ := allh H hH allowed
  change N≤n at lo
  change n≤3*N at hi
  let v : ℤ := (w n:ℤ) - w (n+H)
  change (Q:ℤ)<4*min (v%(Q:ℤ)) ((Q:ℤ)-v%(Q:ℤ)) at hit
  have ut : u≤n := by omega
  obtain ⟨p,hp⟩ := period n ut
  have ptrue : (2:ℝ)^n*((2:ℝ)^H-1)*(X/2)=p := by rwa [xrat]
  obtain ⟨z,hz⟩ := phase n H
  change G (n+H)-G n=(2:ℝ)^n*((2:ℝ)^H-1)*(X/2)+(z:ℝ) at hz
  rw [ptrue] at hz
  have diff : G (n+H)-G n=((p+z:ℤ):ℝ) := by simpa using hz
  have qpos : (0:ℝ)<Q := by dsimp [Q];positivity
  have me (i:ℕ) : (Q:ℝ)*G i-G (i+b)=(w i:ℝ) := by
    simpa [Q,w] using fold_identity G g i b st
  have right1 : G (n+b)≤(Q:ℝ)/64 := by
    simpa [b,D,N,Q] using terminal_control G g j n pos st bound (by omega) lo (by omega)
  have right2 : G (n+H+b)≤(Q:ℝ)/64 := by
    simpa [b,D,N,Q] using terminal_control G g j (n+H) pos st bound (by omega) (by omega) (by omega)
  have error : (v:ℝ)/(Q:ℝ)- (-(p+z:ℤ):ℤ)=(G (n+H+b)-G (n+b))/(Q:ℝ) := by
    dsimp only [v];push_cast
    field_simp
    push_cast at diff
    linear_combination -me n+me (n+H)-(Q:ℝ)*diff
  have far := far_of_cross v Q (by positivity) hit (-(p+z))
  rw [error] at far
  have upper : |(G (n+H+b)-G (n+b))/(Q:ℝ)|≤1/64 := by
    rw [abs_div,abs_of_pos qpos]
    apply (div_le_iff₀ qpos).mpr
    apply abs_le.mpr
    exact ⟨by linarith only [(pos (n+H+b)).le,right1],by linarith only [(pos (n+b)).le,right2]⟩
  linarith only [far,upper]

end OMA.R_Erdos251_erdos_251_R3
