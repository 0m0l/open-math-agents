import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H1_R1
-- Credit: @UlteriorAI

/- The normalized defect of the binary factor is controlled by the least
Mersenne prime in its support. Graham's prime chains motivate the weights.
We use the closure and uniqueness lemma of the parent reduction by
@intellicoins1. The finite-set charging argument in the antecedent reductions
by @strantalis and @zarnab222-dev motivates the summation over children. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H1_R1
  (ledger_data strict_edge)

/-- The loss in a finite product of factors in [0,1] is at most the sum
of their individual losses. -/
private lemma product_loss (S : Finset ℕ) (f : ℕ → ℝ)
    (h : ∀ r ∈ S, 0 ≤ f r ∧ f r ≤ 1) :
    1 - ∏ r ∈ S, f r ≤ ∑ r ∈ S, (1 - f r) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert r S hr ih =>
    have hr' := h r (mem_insert_self r S)
    have hs (p) (hp : p ∈ S) := h p (mem_insert_of_mem hp)
    have hp := Finset.prod_le_one (fun p hm => (hs p hm).1) (fun p hm => (hs p hm).2)
    have hi := ih hs
    rw [prod_insert hr, sum_insert hr]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr'.2) (sub_nonneg.mpr hp)]

/-- An injection from nonterminals to their chosen smaller divisors makes
the total reciprocal weight at most twice the terminal weight. -/
private lemma charge_children (U I : Finset ℕ) (sub : I ⊆ U) (child : ℕ → ℕ)
    (into : ∀ r ∈ I, child r ∈ U) (inj : Set.InjOn child I)
    (large : ∀ q ∈ U, 3 < q) (edge : ∀ r ∈ I, 2 * child r ≤ r+1) :
    (∑ r ∈ U, 1 / ((r:ℝ)-1)) ≤ 2 * ∑ r ∈ U \ I, 1 / ((r:ℝ)-1) := by
  let w (r : ℕ) : ℝ := 1 / ((r:ℝ)-1)
  change ∑ r ∈ U, w r ≤ 2 * ∑ r ∈ U \ I, w r
  have step (r : ℕ) (hr : r ∈ I) : 2*w r ≤ w (child r) := by
    have hq : (3:ℝ) < child r := by exact_mod_cast large _ (into r hr)
    have hp : (3:ℝ) < r := by exact_mod_cast large r (sub hr)
    have he : 2*(child r:ℝ) ≤ r+1 := by exact_mod_cast edge r hr
    dsimp [w]
    field_simp [show 0 < (r:ℝ)-1 by linarith, show 0 < (child r:ℝ)-1 by linarith]
    linarith
  have sum : 2 * ∑ r ∈ I, w r ≤ ∑ r ∈ U, w r := calc
    _ = ∑ r ∈ I, 2*w r := Finset.mul_sum ..
    _ ≤ ∑ r ∈ I, w (child r) := sum_le_sum step
    _ = ∑ q ∈ I.image child, w q := (sum_image inj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (by intro q hq; obtain ⟨r,hr,rfl⟩ := mem_image.mp hq; exact into r hr)
      (by
        intro q hq _
        have h : (3:ℝ) < q := by exact_mod_cast large q hq
        exact div_nonneg zero_le_one (by linarith))
  have parts := Finset.sum_sdiff (f := w) sub
  linarith

/-- If every terminal is 2^(m+2j)-1, summing over all j bounds the
terminal weight by 4/(3*(2^m-2)). -/
private lemma terminal_weight (T : Finset ℕ) (m : ℕ) (hm : 5 ≤ m)
    (form : ∀ r ∈ T, ∃ j : ℕ, r+1 = 2^(m+2*j)) :
    (∑ r ∈ T, 1 / ((r:ℝ)-1)) ≤ 4 / (3 * ((2:ℝ)^m-2)) := by
  classical
  let index (r : ℕ) := if h : r ∈ T then (form r h).choose else 0
  have spec (r : ℕ) (hr : r ∈ T) : r+1=2^(m+2*index r) := by
    simpa [index,hr] using (form r hr).choose_spec
  have inj : Set.InjOn index T := by
    intro r hr s hs eq
    have a := spec r hr
    rw [eq, ← spec s hs] at a
    omega
  have base : (32:ℝ) ≤ (2:ℝ)^m := by
    calc
      (32:ℝ) = 2^5 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm
  have basePos : 0 < (2:ℝ)^m-2 := by linarith
  have step (r : ℕ) (hr : r ∈ T) :
      1 / ((r:ℝ)-1) ≤ (1 / ((2:ℝ)^m-2)) * (1/4:ℝ)^(index r) := by
    have eq : (r:ℝ)+1 = (2:ℝ)^(m+2*index r) := by exact_mod_cast spec r hr
    rw [pow_add,pow_mul] at eq
    norm_num at eq
    have g : (1:ℝ) ≤ 4^(index r) := one_le_pow₀ (by norm_num)
    have den : 0 < ((2:ℝ)^m-2)*4^(index r) := by positivity
    calc
      _ ≤ 1 / (((2:ℝ)^m-2)*4^(index r)) :=
        one_div_le_one_div_of_le den (by nlinarith)
      _ = _ := by rw [one_div_pow, ← one_div_mul_one_div]
  have geom : (∑ j ∈ T.image index, (1/4:ℝ)^j) ≤ 4/3 := calc
    _ ≤ ∑' j : ℕ, (1/4:ℝ)^j := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _
      (fun _ _ => by positivity)
    _ = _ := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  calc
    _ ≤ ∑ r ∈ T, (1 / ((2:ℝ)^m-2)) * (1/4:ℝ)^(index r) := sum_le_sum step
    _ = (1 / ((2:ℝ)^m-2)) * ∑ j ∈ T.image index, (1/4:ℝ)^j := by
      rw [Finset.mul_sum, sum_image inj]
    _ ≤ (1 / ((2:ℝ)^m-2)) * (4/3) := mul_le_mul_of_nonneg_left geom (by positivity)
    _ = _ := by field_simp

/-- A terminal of the pure binary component is a Mersenne prime. -/
private lemma terminal_form {U : Finset ℕ} {r : ℕ} (hr : r ∈ U)
    (pr : ∀ q ∈ U, q.Prime ∧ 3 < q ∧ q ≠ 7 ∧ q % 3 = 1)
    (closure : ∀ p ∈ U, ∀ q : ℕ, q.Prime → 3 < q → q ∣ p+1 → q ∈ U)
    (terminal : ∀ q ∈ U, ¬ q ∣ r+1) :
    ∃ h : ℕ, h.Prime ∧ 5 ≤ h ∧ r+1 = 2^h := by
  let z := ordCompl[2] (r+1)
  have rn := pr r hr
  have nz : r+1 ≠ 0 := by omega
  have one : z=1 := by
    by_contra bad
    have pp := Nat.minFac_prime bad
    have dv := (Nat.minFac_dvd z).trans (Nat.ordCompl_dvd (r+1) 2)
    have n2 : z.minFac ≠ 2 := fun e => (show ¬2∣z from Nat.not_dvd_ordCompl Nat.prime_two nz)
      (by simpa only [←e] using Nat.minFac_dvd z)
    have n3 : z.minFac ≠ 3 := by intro eq; rw [eq] at dv; omega
    have gt : 3 < z.minFac := by have := pp.two_le; omega
    exact terminal _ (closure r hr _ pp gt dv) dv
  let h := (r+1).factorization 2
  have form := Nat.ordProj_mul_ordCompl_eq_self (r+1) 2
  change 2^h*z=r+1 at form
  rw [one,mul_one] at form
  have me : mersenne h = r := by unfold mersenne; omega
  have hp : h.Prime := Nat.Prime.of_mersenne (by simpa only [me] using rn.1)
  refine ⟨h,hp,?_,form.symm⟩
  by_contra! small
  interval_cases h <;> norm_num at form <;> omega

/-- The minimum prime is Mersenne. Its exponent m controls both sides of
the distance from F to the next power of two. -/
private theorem least_terminal_gap {F i : ℕ} {U : Finset ℕ} (non : U.Nonempty)
    (pr : ∀ q ∈ U, q.Prime ∧ 3 < q ∧ q ≠ 7 ∧ q % 3 = 1)
    (bal : F*(∏ r ∈ U, (r+1))=2^i*(∏ r ∈ U, r)) (low : F < 2^i) :
    ∃ m : ℕ, m.Prime ∧ 5 ≤ m ∧ 2^m-1 ∈ U ∧ (∀ q ∈ U, 2^m-1 ≤ q) ∧
      2^i ≤ 2^m*(2^i-F) ∧ 3*(2^m-2)*(2^i-F) ≤ 8*2^i := by
  classical
  have primes (r : ℕ) (hr : r ∈ U) := And.intro (pr r hr).1 (pr r hr).2.1
  have pos : 0 < F := by
    by_contra! bad
    have z : F=0 := by omega
    have h := Finset.prod_pos (fun r hr => (pr r hr).1.pos)
    simp [z, h.ne'] at bal
  have ledger := ledger_data pos.ne' primes (b:=0) (by simpa using bal)
  let p := U.min' non
  have pin : p ∈ U := U.min'_mem non
  have ple (r : ℕ) (hr : r ∈ U) : p ≤ r := U.min'_le r hr
  have bottom (q : ℕ) (hq : q ∈ U) (hd : q ∣ p+1) : False :=
    (not_lt_of_ge (ple q hq)) (strict_edge (pr p pin).1 (pr p pin).2.1 (pr q hq).1 (pr q hq).2.1 hd)
  obtain ⟨m,hm,m5,form⟩ := terminal_form pin pr ledger.2.1 bottom
  have pm : 2^m-1=p := by omega
  let I := U.filter (fun r => ∃ q ∈ U, q ∣ r+1)
  have sub : I ⊆ U := filter_subset ..
  have chooseChild (r : ℕ) (hr : r ∈ I) : ∃ q ∈ U, q ∣ r+1 := (mem_filter.mp hr).2
  let child (r : ℕ) := if h : r ∈ I then (chooseChild r h).choose else 0
  have cs (r : ℕ) (hr : r ∈ I) : child r ∈ U ∧ child r ∣ r+1 := by
    simpa [child,hr] using (chooseChild r hr).choose_spec
  have inj : Set.InjOn child I := by
    intro r hr t ht eq
    exact ledger.2.2.1 _ (cs r hr).1 r (sub hr) t (sub ht) (cs r hr).2 (eq ▸ (cs t ht).2)
  have double (r : ℕ) (hr : r ∈ I) : 2*child r ≤ r+1 := by
    obtain ⟨hq,hd⟩ := cs r hr
    have lt := strict_edge (pr r (sub hr)).1 (pr r (sub hr)).2.1 (pr _ hq).1 (pr _ hq).2.1 hd
    obtain ⟨k,hk⟩ := hd
    have k2 : 2 ≤ k := by
      by_contra! small
      interval_cases k <;> simp at hk
      omega
    nlinarith
  have charged := charge_children U I sub child (fun r h => (cs r h).1) inj
    (fun r h => (pr r h).2.1) double
  have grid (r : ℕ) (hr : r ∈ U \ I) : ∃ j : ℕ, r+1 = 2^(m+2*j) := by
    obtain ⟨ru,off⟩ := mem_sdiff.mp hr
    have terminal (q : ℕ) (hq : q ∈ U) (hd : q ∣ r+1) : False :=
      off (mem_filter.mpr ⟨ru,q,hq,hd⟩)
    obtain ⟨t,ht,t5,rt⟩ := terminal_form ru pr ledger.2.1 terminal
    have order : m ≤ t := (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
      (by rw [← form, ← rt]; exact Nat.add_le_add_right (ple r ru) 1)
    obtain ⟨a,ha⟩ := hm.odd_of_ne_two (by omega)
    obtain ⟨b,hb⟩ := ht.odd_of_ne_two (by omega)
    exact ⟨b-a,by rwa [show m+2*(b-a)=t by omega]⟩
  have wt := terminal_weight (U \ I) m m5 grid
  let f (r : ℕ) : ℝ := (r:ℝ)/((r:ℝ)+1)
  have values (r : ℕ) : 0 ≤ f r ∧ f r ≤ 1 := by
    dsimp [f]
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  have loss : 1 - ∏ r ∈ U, f r ≤ ∑ r ∈ U, 1 / ((r:ℝ)-1) := calc
    _ ≤ ∑ r ∈ U, (1-f r) := product_loss U f (fun r _ => values r)
    _ ≤ _ := sum_le_sum (fun r hr => by
      have h : (3:ℝ) < r := by exact_mod_cast (pr r hr).2.1
      calc
        1-f r = 1/((r:ℝ)+1) := by dsimp [f]; field_simp; ring
        _ ≤ _ := one_div_le_one_div_of_le (by linarith) (by linarith))
  have hn : 2 ≤ (2:ℕ)^m := by
    have h := Nat.pow_le_pow_right (n:=2) (by decide) m5
    omega
  have big : (2:ℝ) < (2:ℝ)^m := by
    calc
      (2:ℝ) < 2^5 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) m5
  have den : 0 < 3*((2:ℝ)^m-2) := by linarith
  have upper : (1-∏ r ∈ U, f r)*(3*((2:ℝ)^m-2)) ≤ 8 := by
    apply (le_div_iff₀ den).mp
    calc
      _ ≤ _ := loss.trans charged
      _ ≤ 2*(4/(3*((2:ℝ)^m-2))) := by linarith
      _ = _ := by ring
  have single : (∏ r ∈ U, f r) ≤ f p := by
    have h := Finset.prod_le_prod_of_subset_of_le_one (f:=f) (Finset.singleton_subset_iff.mpr pin)
      (fun r _ => (values r).1) (fun r _ _ => (values r).2)
    simpa using h
  have lower := (le_div_iff₀ (by positivity : 0 < (p:ℝ)+1)).mp single
  have eq : (F:ℝ) = (2:ℝ)^i * ∏ r ∈ U, f r := by
    simp only [f, Finset.prod_div_distrib, ← mul_div_assoc]
    apply (eq_div_iff (Finset.prod_ne_zero_iff.mpr (fun r _ => by positivity))).mpr
    have hb := congrArg (fun n : ℕ => (n:ℝ)) bal
    push_cast at hb
    exact hb
  have pm' : (p:ℝ)+1=(2:ℝ)^m := by exact_mod_cast form
  have pnon : 0 ≤ (2:ℝ)^i := by positivity
  refine ⟨m,hm,m5,pm ▸ pin,fun q hq => pm ▸ ple q hq,?_,?_⟩
  · have realLow : ((2^i:ℕ):ℝ) ≤ ((2^m*(2^i-F):ℕ):ℝ) := by
      push_cast [Nat.cast_sub low.le]
      rw [eq, ← pm']
      nlinarith only [mul_le_mul_of_nonneg_right lower pnon]
    exact_mod_cast realLow
  · have realHigh : ((3*(2^m-2)*(2^i-F):ℕ):ℝ) ≤ ((8*2^i:ℕ):ℝ) := by
      push_cast [Nat.cast_sub low.le, Nat.cast_sub hn]
      rw [eq]
      nlinarith only [mul_le_mul_of_nonneg_right upper pnon]
    exact_mod_cast realHigh

/-- The product 2^m D lies in [2^i, 2^(i+2)). Its two possible
binary orders, together with oddness, determine m exactly. -/
private lemma exponent_from_defect {m i D : ℕ} (pos : 0 < D) (m5 : 5 ≤ m)
    (odd : Odd m) (low : 2^i ≤ 2^m*D) (high : 3*(2^m-2)*D ≤ 8*2^i) :
    m = 2 * ((i-D.log2)/2) + 1 := by
  have b : 6 < (2:ℕ)^m := (by decide : 6 < (2:ℕ)^5).trans_le
    (Nat.pow_le_pow_right (by decide) m5)
  have price : 2*(2:ℕ)^m < 3*(2^m-2) := by omega
  have twice := Nat.mul_lt_mul_of_pos_right price pos
  rw [mul_assoc 2] at twice
  have up : 2^m*D < 4*2^i := by omega
  have left : i < m+(D.log2+1) := (pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp (calc
    2^i ≤ 2^m*D := low
    _ < 2^m*2^(D.log2+1) := Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (by positivity)
    _ = _ := (pow_add ..).symm)
  have right : m+D.log2 < i+2 := (pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp (calc
    2^(m+D.log2) = 2^m*2^D.log2 := pow_add ..
    _ ≤ 2^m*D := Nat.mul_le_mul_left _ (Nat.log2_self_le pos.ne')
    _ < 4*2^i := up
    _ = 2^(i+2) := by rw [pow_add]; ring)
  obtain ⟨k,hk⟩ := odd
  omega

/-- The binary ledger determines its least prime from F and i alone. -/
theorem least_prime_from_binary_defect {F i : ℕ} {U : Finset ℕ} (non : U.Nonempty)
    (pr : ∀ q ∈ U, q.Prime ∧ 3 < q ∧ q ≠ 7 ∧ q % 3 = 1)
    (bal : F*(∏ r ∈ U, (r+1))=2^i*(∏ r ∈ U, r)) (low : F < 2^i) :
    let D := 2^i-F
    let m := 2*((i-D.log2)/2)+1
    m.Prime ∧ 5 ≤ m ∧ 2^m-1 ∈ U ∧ (∀ q ∈ U, 2^m-1 ≤ q) ∧
      2^i ≤ 2^m*D ∧ 3*(2^m-2)*D ≤ 8*2^i := by
  obtain ⟨m,hp,h5,mem,least,lo,hi⟩ := least_terminal_gap non pr bal low
  have eq := exponent_from_defect (Nat.sub_pos_of_lt low) h5 (hp.odd_of_ne_two (by omega)) lo hi
  dsimp only
  rw [← eq]
  exact ⟨hp,h5,mem,least,lo,hi⟩

/-- The least prime of U is 31. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ a s F G : ℕ, 4≤a → 266<s → Odd s → (¬3∣s) → (¬5∣s) → (¬7∣s) →
    (∀d∈({502,503,508,509,512,514,521,523,524,526,538,541,542,547,548,554,556,557,562,563,566,569,571,586,587,593,596,599,601,604,607,613,614,617,619,622,626,628,631,634,641,643,647,652,653,659,661,662,668,673,674,677,683,691,692,694,698,701,706,709,716,718,719,724,727,733,734,739,743,746,751,757,758,761,766,769,772,773,778,787,788,794,796,797}:Finset ℕ),(3*s)%(2*d)≠d) →
    (∀d∈({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157}:Finset ℕ),a%(2*d)≠d) →
    4*G=3^s+1 → 7*F+3^s=3^(2*s)+1 →
    let i := F.log2+1
    i≤a-4 → F<2^i → 24*2^i<35*F →
    ∀ U V : Finset ℕ, Disjoint U V → 5∈V →
    (∀r∈U∪V,r.Prime ∧ 3<r ∧ r≠7 ∧ ¬7∣r+1) →
    (∀v : ℕ,v∣s → 1<v → ∃p∈V,∃q∈U,p∣G ∧ q∣F ∧
      orderOf (3:ZMod p)=2*v ∧ orderOf (3:ZMod q)=6*v ∧ 2*v∣p-1 ∧ 6*v∣q-1) →
    (∀q : ℕ,q.Prime → q∣F → 6∣q-1) →
    s.divisors.card≤F.primeFactors.card+1 →
    (∃ H : Finset ℕ, (∀h∈H,h.Prime ∧ 5≤h ∧ 2^h-1∈U) ∧
      F.primeFactors.card≤H.card ∧ H.card*(H.card+4) ≤ i) →
    (∀r∈U,r%3=1) →
    F*(∏r∈U,(r+1))=2^i*(∏r∈U,r) →
    (2^a+1)*G*(∏r∈V,(r+1))=2^(a-4-i)*3^(3*s)*(∏r∈V,r) →
    let D := 2^i-F
    4 ≤ i-D.log2 → i-D.log2 ≤ 5 → 31∈U → (∀ q∈U, 31≤q) →
    2^i ≤ 32*D → 45*D ≤ 4*2^i → a≤A

/-- The least prime of U is 127. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ a s F G : ℕ, 4≤a → 266<s → Odd s → (¬3∣s) → (¬5∣s) → (¬7∣s) →
    (∀d∈({502,503,508,509,512,514,521,523,524,526,538,541,542,547,548,554,556,557,562,563,566,569,571,586,587,593,596,599,601,604,607,613,614,617,619,622,626,628,631,634,641,643,647,652,653,659,661,662,668,673,674,677,683,691,692,694,698,701,706,709,716,718,719,724,727,733,734,739,743,746,751,757,758,761,766,769,772,773,778,787,788,794,796,797}:Finset ℕ),(3*s)%(2*d)≠d) →
    (∀d∈({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157}:Finset ℕ),a%(2*d)≠d) →
    4*G=3^s+1 → 7*F+3^s=3^(2*s)+1 →
    let i := F.log2+1
    i≤a-4 → F<2^i → 24*2^i<35*F →
    ∀ U V : Finset ℕ, Disjoint U V → 5∈V →
    (∀r∈U∪V,r.Prime ∧ 3<r ∧ r≠7 ∧ ¬7∣r+1) →
    (∀v : ℕ,v∣s → 1<v → ∃p∈V,∃q∈U,p∣G ∧ q∣F ∧
      orderOf (3:ZMod p)=2*v ∧ orderOf (3:ZMod q)=6*v ∧ 2*v∣p-1 ∧ 6*v∣q-1) →
    (∀q : ℕ,q.Prime → q∣F → 6∣q-1) →
    s.divisors.card≤F.primeFactors.card+1 →
    (∃ H : Finset ℕ, (∀h∈H,h.Prime ∧ 5≤h ∧ 2^h-1∈U) ∧
      F.primeFactors.card≤H.card ∧ H.card*(H.card+4) ≤ i) →
    (∀r∈U,r%3=1) →
    F*(∏r∈U,(r+1))=2^i*(∏r∈U,r) →
    (2^a+1)*G*(∏r∈V,(r+1))=2^(a-4-i)*3^(3*s)*(∏r∈V,r) →
    let D := 2^i-F
    6 ≤ i-D.log2 → i-D.log2 ≤ 7 → 127∈U → (∀ q∈U, 127≤q) →
    2^i ≤ 128*D → 189*D ≤ 4*2^i → a≤A

/-- All remaining least primes are at least 8191, with their exponent fixed by F. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ a s F G : ℕ, 4≤a → 266<s → Odd s → (¬3∣s) → (¬5∣s) → (¬7∣s) →
    (∀d∈({502,503,508,509,512,514,521,523,524,526,538,541,542,547,548,554,556,557,562,563,566,569,571,586,587,593,596,599,601,604,607,613,614,617,619,622,626,628,631,634,641,643,647,652,653,659,661,662,668,673,674,677,683,691,692,694,698,701,706,709,716,718,719,724,727,733,734,739,743,746,751,757,758,761,766,769,772,773,778,787,788,794,796,797}:Finset ℕ),(3*s)%(2*d)≠d) →
    (∀d∈({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157}:Finset ℕ),a%(2*d)≠d) →
    4*G=3^s+1 → 7*F+3^s=3^(2*s)+1 →
    let i := F.log2+1
    i≤a-4 → F<2^i → 24*2^i<35*F →
    ∀ U V : Finset ℕ, Disjoint U V → 5∈V →
    (∀r∈U∪V,r.Prime ∧ 3<r ∧ r≠7 ∧ ¬7∣r+1) →
    (∀v : ℕ,v∣s → 1<v → ∃p∈V,∃q∈U,p∣G ∧ q∣F ∧
      orderOf (3:ZMod p)=2*v ∧ orderOf (3:ZMod q)=6*v ∧ 2*v∣p-1 ∧ 6*v∣q-1) →
    (∀q : ℕ,q.Prime → q∣F → 6∣q-1) →
    s.divisors.card≤F.primeFactors.card+1 →
    (∃ H : Finset ℕ, (∀h∈H,h.Prime ∧ 5≤h ∧ 2^h-1∈U) ∧
      F.primeFactors.card≤H.card ∧ H.card*(H.card+4) ≤ i) →
    (∀r∈U,r%3=1) →
    F*(∏r∈U,(r+1))=2^i*(∏r∈U,r) →
    (2^a+1)*G*(∏r∈V,(r+1))=2^(a-4-i)*3^(3*s)*(∏r∈V,r) →
    let D := 2^i-F
    ∀ m : ℕ, m=2*((i-D.log2)/2)+1 → 13 ≤ m → m.Prime → (2^m-1).Prime →
    2^m-1∈U → (∀ q∈U, 2^m-1≤q) →
    2^i ≤ 2^m*D → 3*(2^m-2)*D ≤ 8*2^i → a≤A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H1_R1.H1 := by
  rintro ⟨A,ha⟩ ⟨B,hb⟩ ⟨C,hc⟩
  refine ⟨max (max A B) C, ?_⟩
  intro a s F G a4 sb os s3 s5 s7 se ae ge fe
  dsimp only
  intro cap low window U V dis five all forces high count pack mod3 bu bv
  let i := F.log2+1
  let D := 2^i-F
  let m := 2*((i-D.log2)/2)+1
  obtain ⟨_,_,q,qu,_⟩ := forces s (dvd_refl s) (by omega)
  have pr (r : ℕ) (hr : r ∈ U) : r.Prime ∧ 3 < r ∧ r ≠ 7 ∧ r%3=1 := by
    obtain ⟨hp,gt,ne,_⟩ := all r (Finset.mem_union_left V hr)
    exact ⟨hp,gt,ne,mod3 r hr⟩
  have fact := least_prime_from_binary_defect (F:=F) (i:=i) ⟨q,qu⟩ pr bu low
  change m.Prime ∧ 5 ≤ m ∧ 2^m-1∈U ∧ (∀ q∈U, 2^m-1≤q) ∧
    2^i ≤ 2^m*D ∧ 3*(2^m-2)*D ≤ 8*2^i at fact
  obtain ⟨prime,m5,mem,least,lo,hi⟩ := fact
  have formula : m=2*((i-D.log2)/2)+1 := rfl
  by_cases fiveM : m=5
  · rw [fiveM] at mem least lo hi formula
    norm_num at mem least lo hi
    exact (ha a s F G a4 sb os s3 s5 s7 se ae ge fe cap low window U V dis five all forces
      high count pack mod3 bu bv (by omega : 4 ≤ i-D.log2) (by omega : i-D.log2 ≤ 5)
      mem least lo (by omega : 45*D ≤ 4*2^i)).trans ((le_max_left A B).trans (le_max_left _ C))
  by_cases sevenM : m=7
  · rw [sevenM] at mem least lo hi formula
    norm_num at mem least lo hi
    exact (hb a s F G a4 sb os s3 s5 s7 se ae ge fe cap low window U V dis five all forces
      high count pack mod3 bu bv (by omega : 6 ≤ i-D.log2) (by omega : i-D.log2 ≤ 7)
      mem least lo (by omega : 189*D ≤ 4*2^i)).trans ((le_max_right A B).trans (le_max_left _ C))
  have mp := (pr _ mem).1
  have n9 : m ≠ 9 := by intro e; rw [e] at prime; norm_num at prime
  have n11 : m ≠ 11 := by
    intro e
    rw [e] at mp
    have div : 23 ∣ (2^11-1 : ℕ) := ⟨89, by decide⟩
    have bad := (Nat.dvd_prime mp).mp div
    norm_num at bad
  obtain ⟨k,hk⟩ := prime.odd_of_ne_two (by omega)
  have large : 13 ≤ m := by omega
  exact (hc a s F G a4 sb os s3 s5 s7 se ae ge fe cap low window U V dis five all forces
    high count pack mod3 bu bv m formula large prime mp mem least lo hi).trans (le_max_right _ C)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1
namespace Sol_0
-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1
-- Credit: @UlteriorAI
-- H1 := ∃ A : ℕ, ∀ a s F G : ℕ, 4≤a → 266<s → Odd s → (¬3∣s) → (¬5∣s) → (¬7∣s) →     (∀d∈({502,503,508,509,512,514,521,523,524,526,538,541,542,547,548,554,556,557,562,563,566,569,571,586,587,593,596,599,601,604,607,613,614,617,619,622,626,628,631,634,641,643,647,652,653,659,661,662,668,673,674,677,683,691,692,694,698,701,706,709,716,718,719,724,727,733,734,739,743,746,751,757,758,761,766,769,772,773,778,787,788,794,796,797}:Finset ℕ),(3*s)%(2*d)≠d) →     (∀d∈({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157}:Finset ℕ),a%(2*d)≠d) →     4*G=3^s+1 → 7*F+3^s=3^(2*s)+1 →     let i := F.log2+1     i≤a-4 → F<2^i → 24*2^i<35*F →     ∀ U V : Finset ℕ, Disjoint U V → 5∈V →     (∀r∈U∪V,r.Prime ∧ 3<r ∧ r≠7 ∧ ¬7∣r+1) →     (∀v : ℕ,v∣s → 1<v → ∃p∈V,∃q∈U,p∣G ∧ q∣F ∧       orderOf (3:ZMod p)=2*v ∧ orderOf (3:ZMod q)=6*v ∧ 2*v∣p-1 ∧ 6*v∣q-1) →     (∀q : ℕ,q.Prime → q∣F → 6∣q-1) →     s.divisors.card≤F.primeFactors.card+1 →     (∃ H : Finset ℕ, (∀h∈H,h.Prime ∧ 5≤h ∧ 2^h-1∈U) ∧       F.primeFactors.card≤H.card ∧ H.card*(H.card+4) ≤ i) →     (∀r∈U,r%3=1) →     F*(∏r∈U,(r+1))=2^i*(∏r∈U,r) →     (2^a+1)*G*(∏r∈V,(r+1))=2^(a-4-i)*3^(3*s)*(∏r∈V,r) →     let D := 2^i-F     4 ≤ i-D.log2 → i-D.log2 ≤ 5 → 31∈U → (∀ q∈U, 31≤q) →     2^i ≤ 32*D → 45*D ≤ 4*2^i → a≤A

/-
The Aurifeuillean factors of the sixth cyclotomic polynomial at an odd
power of three are almost equal. Removing the factor seven from one of
them puts their ratio strictly between 5 and 36/5. Each factor must attain at least nine tenths of its assigned power of
two, which rules out this interval for the ratio.

For the classical factorization see S. S. Wagstaff Jr., “Algebraic factors
of b^n − 1 and b^n + 1,” p. 16. We use the seed splitting lemmas of
@intellicoins1 from PR #65707.
-/

namespace UnitaryPerfectBinarySeed

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H1_R1 (split_seed complementary)

/-- Each of the two unnormalized factors lies within a factor 36/35
of the other. Dividing one of them by seven gives the stated gap. -/
private lemma ternary_factors {s F : ℕ} (hs : 9 ≤ s) (odd : Odd s)
    (seed : 7 * F + 3 ^ s = 3 ^ (2 * s) + 1) :
    ∃ L S : ℕ, F = L * S ∧ 5 * S < L ∧ 5 * L < 36 * S := by
  obtain ⟨k, hk⟩ := odd
  let t : ℕ := 3 ^ k
  have large : 81 ≤ t := Nat.pow_le_pow_right (n := 3) (by decide) (show 4 ≤ k by omega)
  have mass : 81 * t ≤ t * t := Nat.mul_le_mul_right t large
  have power : 3 ^ s = 3 * t * t := by
    rw [hk, show 2 * k + 1 = k + k + 1 by omega, pow_succ, pow_add]
    dsimp only [t]
    ring
  rw [show 2 * s = s + s by omega, pow_add, power] at seed
  let lo := 3 * t * t + 1 - 3 * t
  let hi := 3 * t * t + 1 + 3 * t
  have lo_eq : lo + 3 * t = 3 * t * t + 1 :=
    Nat.sub_add_cancel (by nlinarith only [mass])
  have hi_eq : hi = 3 * t * t + 1 + 3 * t := rfl
  have ordered : lo ≤ hi := by omega
  have close : 35 * hi < 36 * lo := by nlinarith only [lo_eq, hi_eq, mass, large]
  have product : lo * hi + (3 * t) * (3 * t) = (3 * t * t + 1) * (3 * t * t + 1) := by
    calc
      _ = (lo + 3 * t) * (lo + 3 * t) := by
        rw [show hi = lo + 3 * t + 3 * t by omega]
        ring
      _ = _ := by rw [lo_eq]
  have eq : 7 * F = lo * hi := by nlinarith only [seed, product]
  have divides : 7 ∣ lo * hi := ⟨F, eq.symm⟩
  rcases (show Nat.Prime 7 by decide).dvd_mul.mp divides with h | h
  · obtain ⟨z, hz⟩ := h
    refine ⟨hi, z, ?_, by omega, by omega⟩
    rw [hz] at eq
    nlinarith only [eq]
  · obtain ⟨z, hz⟩ := h
    refine ⟨lo, z, ?_, by omega, by omega⟩
    rw [hz] at eq
    nlinarith only [eq]

/-- Every seed factor is at most the power of two assigned to its subproduct. -/
private lemma seed_le_power {X j : ℕ} {T : Finset ℕ} (pos : ∀ r ∈ T, 0 < r)
    (bal : X * (∏ r ∈ T, (r + 1)) = 2 ^ j * (∏ r ∈ T, r)) : X ≤ 2 ^ j := by
  have cmp : (∏ r ∈ T, r) ≤ ∏ r ∈ T, (r + 1) :=
    Finset.prod_le_prod' (fun r _ => Nat.le_succ r)
  by_contra! h
  have strict := Nat.mul_lt_mul_of_pos_right h (Finset.prod_pos pos)
  have weak := Nat.mul_le_mul_left X cmp
  omega

/-- If both factors are at most their respective powers of two and
their product attains nine tenths, each attains nine tenths. -/
private lemma factor_lower {X Y m n : ℕ} (hy : Y ≤ 2 ^ n)
    (density : 9 * (2 ^ m * 2 ^ n) ≤ 10 * (X * Y)) : 9 * 2 ^ m ≤ 10 * X := by
  by_contra! h
  have strict := Nat.mul_lt_mul_of_pos_right h (show 0 < (2 : ℕ) ^ n by positivity)
  have weak := Nat.mul_le_mul_left (10 * X) hy
  nlinarith only [strict, weak, density]

/-- Split the given prime product and retain the density bound on both factors. -/
private lemma binary_factor_windows {L S i : ℕ} {U : Finset ℕ}
    (pr : ∀ r ∈ U, r.Prime ∧ 3 < r)
    (bal : L * S * (∏ r ∈ U, (r + 1)) = 2 ^ i * (∏ r ∈ U, r))
    (density : 9 * 2 ^ i ≤ 10 * (L * S)) :
    ∃ m n : ℕ, L ≤ 2 ^ m ∧ 9 * 2 ^ m ≤ 10 * L ∧ S ≤ 2 ^ n ∧ 9 * 2 ^ n ≤ 10 * S := by
  have full : L * S * (∏ r ∈ U, (r + 1)) = 2 ^ i * 3 ^ 0 * (∏ r ∈ U, r) := by
    simpa only [pow_zero, mul_one] using bal
  obtain ⟨T, sub, m, hm, j, hj, left⟩ := split_seed U pr L S i 0 full
  have zero : j = 0 := by omega
  subst j
  have pos (r : ℕ) (hr : r ∈ U) : 0 < r := (pr r hr).1.pos
  have right := complementary sub pos hm hj left full
  simp only [Nat.sub_self, pow_zero, mul_one] at left right
  have lmax := seed_le_power (fun r hr => pos r (sub hr)) left
  have smax := seed_le_power (fun r hr => pos r (Finset.mem_sdiff.mp hr).1) right
  have add : m + (i - m) = i := by omega
  rw [← add, pow_add] at density
  refine ⟨m, i - m, lmax, factor_lower smax density, smax, factor_lower lmax ?_⟩
  calc
    9 * (2 ^ (i - m) * 2 ^ m) = 9 * (2 ^ m * 2 ^ (i - m)) := by ring
    _ ≤ 10 * (L * S) := density
    _ = 10 * (S * L) := by ring

/-- The order-six seed cannot admit a pure binary product whose normalized
defect is at most one tenth, for any odd exponent at least nine. -/
theorem no_dense_binary_seed {s F i : ℕ} {U : Finset ℕ} (hs : 9 ≤ s) (odd : Odd s)
    (seed : 7 * F + 3 ^ s = 3 ^ (2 * s) + 1)
    (pr : ∀ r ∈ U, r.Prime ∧ 3 < r)
    (bal : F * (∏ r ∈ U, (r + 1)) = 2 ^ i * (∏ r ∈ U, r))
    (density : 9 * 2 ^ i ≤ 10 * F) : False := by
  obtain ⟨L, S, fac, apart, near⟩ := ternary_factors hs odd seed
  rw [fac] at bal density
  obtain ⟨m, n, lmax, lmin, smax, smin⟩ := binary_factor_windows pr bal density
  by_cases ex : m ≤ n + 2
  · have bound : (2 : ℕ) ^ m ≤ 4 * 2 ^ n := calc
      _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by decide) ex
      _ = _ := by rw [pow_add]; ring
    omega
  · have bound : 8 * (2 : ℕ) ^ n ≤ 2 ^ m := calc
      _ = 2 ^ (n + 3) := by rw [pow_add]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    omega

end UnitaryPerfectBinarySeed

theorem solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro a s F G _ hs odd _ _ _ _ _ _ seed
  dsimp only
  intro _ low _ U V _ _ allowed _ _ _ _ _ bal _ _ _ _ _ _ defect
  have pr (r : ℕ) (hr : r ∈ U) : r.Prime ∧ 3 < r := by
    obtain ⟨hp, gt, _, _⟩ := allowed r (Finset.mem_union_left V hr)
    exact ⟨hp, gt⟩
  exact (UnitaryPerfectBinarySeed.no_dense_binary_seed (by omega) odd seed pr bal (by omega)).elim
end Sol_0
namespace Sol_1
-- Credit: @UlteriorAI
/-
If `L*R = 7*F` with `L ≤ R`, the pure binary balance for `F`
implies `8*L*F ≤ 7*R*2^i`. The estimate tends to a normalized
upper bound of 7/8 when the two factors approach equality. For odd
`s`, the Aurifeuillean factors of `3^(2*s)-3^s+1` are close enough
to contradict the defect bound for the least prime 127.

The split and complement lemmas are due to @intellicoins1 in #65707.
OEIS A176007 and A176008 record the classical base-three factors.
The sibling H1 proof in #154513 independently uses the same factors
to obtain a nine-tenths obstruction.
-/

namespace OMA.TernarySeedBinaryGap

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H1_R1 (split_seed complementary)

/-- The two Aurifeuillean factors are within a factor of 36/35 for s ≥ 9. -/
private lemma seed_factors {s F : ℕ} (large : 9 ≤ s) (odd : Odd s)
    (seed : 7*F + 3^s = 3^(2*s) + 1) :
    ∃ L R : ℕ, 0 < L ∧ L ≤ R ∧ 35*R < 36*L ∧ L*R = 7*F := by
  obtain ⟨t,ht⟩ := odd
  have ht4 : 4 ≤ t := by omega
  have size : 81 ≤ (3:ℕ)^t := by
    exact Nat.pow_le_pow_right (n:=3) (by decide) ht4
  obtain ⟨x,hx⟩ : ∃ x, (3:ℕ)^t = x+1 := Nat.exists_eq_add_of_le' (by omega)
  have ternary : (3:ℕ)^s = 3*(x+1)^2 := calc
    _ = 3^(t*2)*3 := by rw [ht, Nat.mul_comm 2 t, pow_succ]
    _ = _ := by rw [pow_mul,hx]; ring
  let L := 3*x*(x+1)+1
  let R := L+6*(x+1)
  have Lpos : 0 < L := by dsimp [L]; positivity
  have ordered : L ≤ R := by dsimp [R]; omega
  have close : 35*R < 36*L := by
    have hx80 : 80 ≤ x := by omega
    have h := Nat.mul_le_mul_right (x+1) hx80
    dsimp [R,L]
    nlinarith only [h]
  have product : L*R = 7*F := by
    rw [Nat.mul_comm 2 s, pow_mul, ternary] at seed
    dsimp [R,L]
    nlinarith only [seed]
  exact ⟨L, R, Lpos, ordered, close, product⟩

private lemma seed_le_budget {d j : ℕ} {T : Finset ℕ}
    (positive : ∀ r ∈ T, 0 < r)
    (balance : d*(∏ r ∈ T, (r+1)) = 2^j*(∏ r ∈ T, r)) : d ≤ 2^j := by
  have le : d*(∏ r ∈ T, r) ≤ 2^j*(∏ r ∈ T, r) := calc
    _ ≤ d*(∏ r ∈ T, (r+1)) := Nat.mul_le_mul_left _ (Finset.prod_le_prod'
      (fun r _ => Nat.le_succ r))
    _ = _ := balance
  exact Nat.le_of_mul_le_mul_right le (Finset.prod_pos positive)

/-- The two binary exponents differ by at most two in the indicated
direction, or the second power is at least eight times the first. -/
private lemma split_budget_gap {d k F i : ℕ} {U : Finset ℕ} (fac : F = d*k)
    (pr : ∀ r ∈ U, r.Prime ∧ 3 < r)
    (balance : F*(∏ r ∈ U, (r+1)) = 2^i*(∏ r ∈ U, r)) :
    8*d^2 ≤ 2^i ∨ k^2 ≤ 4*2^i := by
  have full : d*k*(∏ r ∈ U, (r+1)) = 2^i*3^0*(∏ r ∈ U, r) := by
    simpa only [← fac, pow_zero, mul_one] using balance
  obtain ⟨T,sub,u,ui,b,hb,part⟩ := split_seed U pr d k i 0 full
  have bz : b = 0 := by omega
  subst b
  have remaining := complementary sub (fun r hr => (pr r hr).1.pos) ui (le_refl 0) part full
  have small : d ≤ 2^u := seed_le_budget (fun r hr => (pr r (sub hr)).1.pos)
    (by simpa using part)
  have big : k ≤ 2^(i-u) := seed_le_budget (T:=U \ T)
    (fun r hr => (pr r (Finset.mem_sdiff.mp hr).1).1.pos) (by simpa using remaining)
  have total : (2:ℕ)^u * 2^(i-u) = 2^i := by
    rw [←pow_add, show u+(i-u)=i by omega]
  by_cases gap : u+3 ≤ i-u
  · left
    have upper : 8*2^u ≤ (2:ℕ)^(i-u) := calc
      _ = 2^(u+3) := by rw [pow_add]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) gap
    have prod := Nat.mul_le_mul small (show 8*d ≤ 2^(i-u) by omega)
    rw [←total]
    nlinarith only [prod]
  · right
    have upper : (2:ℕ)^(i-u) ≤ 4*2^u := calc
      _ ≤ 2^(u+2) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := by rw [pow_add]; ring
    have prod := Nat.mul_le_mul (big.trans upper) big
    rw [←total]
    nlinarith only [prod]

/-- A factorization of seven times a seed bounds its fraction of the
binary budget by (7/8)(R/L), for any positive ordered factors L ≤ R. -/
theorem sevenfold_seed_bound {L R F i : ℕ} {U : Finset ℕ}
    (ordered : L ≤ R) (product : L*R = 7*F)
    (pr : ∀ r ∈ U, r.Prime ∧ 3 < r)
    (balance : F*(∏ r ∈ U, (r+1)) = 2^i*(∏ r ∈ U, r)) :
    8*L*F ≤ 7*R*2^i := by
  obtain ⟨d,k,fac,leDiv,leOther⟩ :
      ∃ d k : ℕ, F = d*k ∧ L ≤ 7*d ∧ L ≤ k := by
    have seven : 7 ∣ L*R := ⟨F, product⟩
    rcases (show Nat.Prime 7 by decide).dvd_mul.mp seven with h | h
    · obtain ⟨d,hd⟩ := h
      refine ⟨d,R,?_,hd.le,ordered⟩
      rw [hd] at product
      nlinarith only [product]
    · obtain ⟨d,hd⟩ := h
      refine ⟨d,L,?_,ordered.trans hd.le,le_rfl⟩
      rw [hd] at product
      nlinarith only [product]
  have square : 8*L^2 ≤ 49*2^i := by
    rcases split_budget_gap fac pr balance with h | h
    · nlinarith only [Nat.mul_le_mul leDiv leDiv, h]
    · nlinarith only [Nat.mul_le_mul leOther leOther, h, Nat.zero_le ((2:ℕ)^i)]
  have identity : 7*(8*L*F) = 8*L^2*R := calc
    _ = 8*L*(7*F) := by ring
    _ = _ := by rw [←product]; ring
  nlinarith only [Nat.mul_le_mul_right R square, identity]

end OMA.TernarySeedBinaryGap

theorem solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1.H2 := by
  refine ⟨0, ?_⟩
  intro a s F G _ hs odd _ _ _ _ _ _ seed
  dsimp only
  intro _ low _ U V _ _ primes _ _ _ _ _ balance _ _ _ _ _ _ defect
  have near : 9*2^(F.log2+1) ≤ 10*F := by omega
  obtain ⟨L,R,Lpos,ordered,close,product⟩ :=
    OMA.TernarySeedBinaryGap.seed_factors (by omega) odd seed
  have bound := OMA.TernarySeedBinaryGap.sevenfold_seed_bound ordered product
    (fun r hr => ⟨(primes r (Finset.mem_union_left V hr)).1,
      (primes r (Finset.mem_union_left V hr)).2.1⟩) balance
  exfalso
  nlinarith only [bound, Nat.mul_le_mul_left L near,
    Nat.mul_lt_mul_of_pos_right close (by positivity : 0 < (2:ℕ)^(F.log2+1))]
end Sol_1
namespace Sol_2
/-
Credit: @UlteriorAI. The Aurifeuillean factorization for base three is classical.
We use @intellicoins1's `split_seed` and `complementary` and the defect estimate
in the parent reduction. All factor and size identities are proved below.
-/

namespace Erdos1052.SevenDyadic

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H1_R1 (split_seed complementary)

/-- For odd s ≥ 9, removing 7 from the two Aurifeuillean factors gives
a factorization F = x*y with y/x between 5 and 36/5. -/
private lemma seed_factors {s F : ℕ} (large : 9 ≤ s) (odd : Odd s)
    (seed : 7 * F + 3 ^ s = 3 ^ (2 * s) + 1) :
    ∃ x y : ℕ, F = x * y ∧ 0 < x ∧ 5 * x ≤ y ∧ 5 * y < 36 * x := by
  obtain ⟨k, hk⟩ := odd
  let t := 3 ^ k
  have size : 81 ≤ t :=
    Nat.pow_le_pow_right (n := 3) (by decide) (show 4 ≤ k by omega)
  have square : 81 * t ≤ t ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul_right t size
  have base : 3 ^ s = 3 * t ^ 2 := by
    rw [show s = k * 2 + 1 by omega, pow_succ, pow_mul]
    exact Nat.mul_comm _ _
  have twice : 3 ^ (2 * s) = (3 ^ s) ^ 2 := by rw [Nat.mul_comm 2 s, pow_mul]
  rw [twice, base] at seed
  let L := 3 * t ^ 2 + 1 - 3 * t
  let R := 3 * t ^ 2 + 1 + 3 * t
  have sub : L + 3 * t = 3 * t ^ 2 + 1 := by dsimp [L]; omega
  have pos : 0 < L := by omega
  have order : L ≤ R := by dsimp [R]; omega
  have close : 35 * R < 36 * L := by dsimp [R]; omega
  have product : 7 * F = L * R := by
    have e := congrArg (fun z : ℕ => z * R) sub
    dsimp only [R] at e ⊢
    nlinarith only [e, seed]
  have divides : 7 ∣ L * R := by rw [← product]; exact dvd_mul_right _ _
  rcases (by decide : Nat.Prime 7).dvd_mul.mp divides with left | right
  · obtain ⟨x, hx⟩ := left
    refine ⟨x, R, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) ?_, ?_, ?_, ?_⟩
    · rw [product, hx, Nat.mul_assoc]
    all_goals omega
  · obtain ⟨x, hx⟩ := right
    refine ⟨x, L, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) ?_, ?_, ?_, ?_⟩
    · rw [product, hx]
      ring
    all_goals omega

/-- The product of the successors dominates the product of the primes. -/
private lemma seed_le_power {S : Finset ℕ} {d P : ℕ} (pos : ∀ r ∈ S, 0 < r)
    (eq : d * (∏ r ∈ S, (r + 1)) = P * (∏ r ∈ S, r)) : d ≤ P := by
  have mono : (∏ r ∈ S, r) ≤ ∏ r ∈ S, (r + 1) :=
    Finset.prod_le_prod' (fun r _ => Nat.le_succ r)
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left d mono).trans_eq eq)
    (Finset.prod_pos pos)

/-- A pair of powers of two cannot enclose factors in this ratio with the
specified bound on their combined excess. -/
private lemma dyadic_gap {x y j k : ℕ} (pos : 0 < x)
    (lower : 5 * x ≤ y) (upper : 5 * y < 36 * x)
    (left : x ≤ 2 ^ j) (right : y ≤ 2 ^ k)
    (price : 9 * (2 ^ j * 2 ^ k) ≤ 10 * (x * y)) : False := by
  have lp : 9 * 2 ^ j ≤ 10 * x := by
    apply Nat.le_of_mul_le_mul_right (c := y) _ (by omega)
    calc
      (9 * 2 ^ j) * y ≤ (9 * 2 ^ j) * 2 ^ k := Nat.mul_le_mul_left _ right
      _ ≤ (10 * x) * y := by simpa only [Nat.mul_assoc] using price
  have rp : 9 * 2 ^ k ≤ 10 * y := by
    apply Nat.le_of_mul_le_mul_right (c := x) _ pos
    calc
      (9 * 2 ^ k) * x ≤ (9 * 2 ^ k) * 2 ^ j := Nat.mul_le_mul_left _ left
      _ ≤ (10 * y) * x := by simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using price
  have low : 2 ^ (j+2) < 2 ^ k := by rw [pow_add]; norm_num; omega
  have high : 2 ^ k < 2 ^ (j+3) := by rw [pow_add]; norm_num; omega
  have h₁ := (pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp low
  have h₂ := (pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp high
  omega

/-- A pure binary completion of this ternary seed has F strictly below
nine tenths of its completing power of two. -/
theorem binary_seed_gap {s F i : ℕ} {U : Finset ℕ} (large : 9 ≤ s) (odd : Odd s)
    (seed : 7 * F + 3 ^ s = 3 ^ (2 * s) + 1)
    (pr : ∀ r ∈ U, r.Prime ∧ 3 < r)
    (bal : F * (∏ r ∈ U, (r + 1)) = 2 ^ i * (∏ r ∈ U, r)) :
    10 * F < 9 * 2 ^ i := by
  by_contra! price
  obtain ⟨x, y, factor, xpos, lower, upper⟩ := seed_factors large odd seed
  have total : x*y*(∏ r ∈ U, (r+1)) = 2^i*3^0*(∏ r ∈ U, r) := by
    simpa only [← factor, pow_zero, mul_one] using bal
  obtain ⟨S, sub, j, hj, b, hb, part⟩ := split_seed U pr x y i 0 total
  obtain rfl : b = 0 := by omega
  have positive (r : ℕ) (hr : r ∈ U) : 0 < r := (pr r hr).1.pos
  have rest := complementary sub positive hj (by decide : 0 ≤ 0) part total
  have left : x ≤ 2 ^ j := seed_le_power (fun r h => positive r (sub h))
    (by simpa using part)
  have right : y ≤ 2 ^ (i-j) := seed_le_power (fun r h => positive r (Finset.mem_sdiff.mp h).1)
    (by simpa using rest)
  apply dyadic_gap xpos lower upper left right
  rwa [← pow_add, show j + (i-j) = i by omega, ← factor]

end Erdos1052.SevenDyadic

theorem solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1.H3 := by
  refine ⟨0, ?_⟩
  intro a s F G ha hs odd s3 s5 s7 se ae ge seed
  dsimp only
  intro cap low window U V dis five all forces high count pack mod3 bal bv m hm large
    prime mersenne leastMem least minor major
  let i := F.log2 + 1
  change F < 2^i at low
  change 3*(2^m-2)*(2^i-F) ≤ 8*2^i at major
  have pr (r : ℕ) (hr : r ∈ U) : r.Prime ∧ 3 < r := by
    obtain ⟨hp, gt, _, _⟩ := all r (Finset.mem_union_left V hr)
    exact ⟨hp, gt⟩
  have gap : 10 * F < 9 * 2^i :=
    Erdos1052.SevenDyadic.binary_seed_gap (by omega) odd seed pr bal
  have power : 32 ≤ 2^m :=
    Nat.pow_le_pow_right (n := 2) (by decide) (show 5 ≤ m by omega)
  have coef : 80 ≤ 3*(2^m-2) := by omega
  have small := (Nat.mul_le_mul_right (2^i-F) coef).trans major
  omega
end Sol_2
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H1_R1.H1 :=
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1.main Sol_0.solution Sol_1.solution Sol_2.solution
