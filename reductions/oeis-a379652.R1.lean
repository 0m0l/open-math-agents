import OMAStatements.S_oeis_a379652
import Mathlib

/-
# Prime support of the greedy 2x+1 orbit

Source https://oeis.org/A379652, formal statement by @jarrettbranch.

The first part gives a uniform search bound. Out of any 4s consecutive
raw candidates starting from any positive integer, at least one has a
prime divisor outside a given set of s primes. This makes all greedy
minima nonempty and bounds every step by a linear number of trials.

The omitted-class idea and the distinction between many and few skips
are due to @ckpxgfnksd-max (note 2359193). We keep every raw trial,
including skips, in one word. Its normalized states have only visited
prime factors. The affine forms have a common leading coefficient
and distinct offsets. Bounding the number of words by a quadratic
function of the product cutoff lets us seek an arbitrary power of
logarithmic saving for the entire visited set in the omitted case.

H1 asks for a lower bound on the range without any assumption on
the time of first visits. H2 is a sieve estimate for finite sets of
integers with no mention of the greedy rule. No equidistribution of
the orbit is assumed. Both inputs remain to be established.
-/

namespace OMA.R_oeis_a379652_R1
open OMA.S_oeis_a379652
open Finset Filter

/-- A very weak lower bound on how many of the primes of height
at most 2^b are ever reached. There is no bound on when they appear. -/
def H1 : Prop :=
  ∃ k : ℕ, ∀ M : ℕ, ∃ b : ℕ, M ≤ b ∧
    ∃ A : Finset ℕ, (∀ q ∈ A, q ≤ 2^b ∧ ∃ n, q ∈ terms n) ∧
      2^b < b^k*A.card

/-- Given a prescribed saving k, a sufficiently large fixed number of
distinct small offsets should force it. Use only large sieving primes
r with p dividing 2*r+1. No greedy sequence occurs in this question. -/
def H2 : Prop :=
  ∀ p k : ℕ, p.Prime → 2 < p → 1 ≤ k →
    ∃ h M : ℕ, 0 < h ∧ ∀ b : ℕ, M ≤ b →
      ∀ T : Finset ℕ, T.card=h → (∀ t ∈ T, t < b^k) →
      ∀ F : Finset ℕ,
        (∀ q ∈ F, q ≤ 2^b ∧ ∀ t ∈ T, ∀ r : ℕ, r.Prime →
          b^k < r → p ∣ 2*r+1 → ¬ r ∣ 2^h*q+t) →
        b^k*F.card ≤ 2^b

lemma c_lower (x : ℕ) (j : ℕ) : 2^j*(x+1) ≤ c x j := by
  unfold c
  have h : 0 < 2^j*(x+1) := by positivity
  rw [pow_succ,mul_right_comm]
  omega

lemma endpoints (x d k : ℕ) : c x (d+k) = 2^k*c x d+(2^k-1) := by
  have h : c x d+1=2^(d+1)*(x+1) := Nat.sub_add_cancel
    (Nat.succ_le_iff.mpr (by positivity))
  have e : c x (d+k)+1=2^k*(c x d+1) := by
    rw [h,← mul_assoc,← pow_add,show k+(d+1)=d+k+1 by omega]
    exact Nat.sub_add_cancel (Nat.succ_le_iff.mpr (by positivity))
  rw [Nat.mul_add,mul_one] at e
  have u : 0 < 2^k := by positivity
  omega

/-- Two overlapping subintervals leave only one factor
2^(k+1)-1 to pay for joining their common multiples. -/
lemma common_multiple (x d k L : ℕ)
    (all : ∀ i, i ≤ k → c x (d+i) ∣ L) :
    (∏ i ∈ range (k+1), c x (d+i)) ∣ L * ∏ i ∈ range k, (2^(i+1)-1) := by
  induction k generalizing d with
  | zero => simpa using all 0 le_rfl
  | succ k ih =>
    let P := ∏ i ∈ range (k+1+1), c x (d+i)
    let A := L * ∏ i ∈ range k,(2^(i+1)-1)
    have l : P ∣ A * c x (d+(k+1)) := by
      unfold P
      rw [prod_range_succ]
      exact Nat.mul_dvd_mul_right (ih d fun i h => all i (by omega)) _
    have r : P ∣ A * c x d := by
      unfold P
      rw [prod_range_succ',Nat.add_zero]
      have shift : (∏ i ∈ range (k+1),c x (d+(i+1))) = ∏ i ∈ range (k+1), c x (d+1+i) := by
        refine prod_congr rfl ?_
        intro i _
        rw [show d+(i+1)=d+1+i by omega]
      rw [shift]
      exact Nat.mul_dvd_mul_right (ih (d+1) (fun i h => by
        rw [show d+1+i=d+(i+1) by omega]
        exact all _ (by omega))) _
    rw [endpoints x d (k+1),mul_add,mul_left_comm A] at l
    rw [prod_range_succ (f:=fun i => 2^(i+1)-1),← mul_assoc]
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right r (2^(k+1)))).mp l

/-- Every positive S-smooth number at most U divides a single
positive integer of size at most U^|S|. -/
lemma smooth_cap (S : Finset ℕ) (primes : ∀ p ∈ S, p.Prime)
    {U : ℕ} (pos : 0 < U) :
    ∃ L : ℕ, 0 < L ∧ L ≤ U^S.card ∧
      ∀ x : ℕ, 0 < x → x ≤ U → (∀ p, Nat.Prime p → p ∣ x → p ∈ S) → x ∣ L := by
  let g := fun p : ℕ => p^(p.log U)
  refine ⟨∏ p ∈ S, g p,prod_pos (fun p hp => pow_pos (primes p hp).pos _),?_,?_⟩
  · rw [← prod_const]
    exact prod_le_prod' (fun p _ => Nat.pow_log_le_self p pos.ne')
  intro x px bound support
  have sub : x.primeFactors ⊆ S := by
    intro p hp
    exact support p (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1
  apply dvd_trans _ (prod_dvd_prod_of_subset _ _ g sub)
  calc
    _ = ∏ p ∈ x.primeFactors, p^x.factorization p :=
      Nat.prod_primeFactors_pow_factorization px.ne'
    _ ∣ _ := by
      apply prod_dvd_prod_of_dvd
      intro p hp
      have low := (Nat.le_of_dvd px (Nat.ordProj_dvd x p)).trans bound
      exact pow_dvd_pow p (Nat.le_log_of_pow_le (primes p (sub hp)).one_lt low)

/-- A common multiple of any k consecutive trial values is at
least the kth power of the first trial in that interval. -/
lemma common_lower (x d k : ℕ) {L : ℕ} (pos : 0 < L)
    (all : ∀ i, i < k → c x (d+i) ∣ L) :
    c x d ^ k ≤ L := by
  cases k with
  | zero => rw [pow_zero];exact pos
  | succ k =>
    let M := ∏ i ∈ range k,(2^(i+1)-1)
    have pm : 0 < M := by
      apply prod_pos
      intro i _
      have h : 1 < 2^(i+1) := one_lt_pow₀ (by decide) (by omega)
      omega
    have dv := common_multiple x d k L (fun i h => all i (by omega))
    have lo : ∏ i ∈ range (k+1), c x (d+i) ≤ L*M :=
      Nat.le_of_dvd (Nat.mul_pos pos pm) dv
    apply Nat.le_of_mul_le_mul_right _ pm
    apply le_trans _ lo
    rw [prod_range_succ',Nat.add_zero,pow_succ,mul_right_comm]
    apply Nat.mul_le_mul_right
    unfold M
    rw [show c x d^k = ∏ _i ∈ range k,c x d by rw [prod_const,card_range],← prod_mul_distrib]
    apply prod_le_prod'
    intro i _
    rw [endpoints x d (i+1),mul_comm (c x d)]
    exact (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (Nat.le_add_right _ _)


/-- A uniform finite search bound. Every run of 4s raw trials
has a prime divisor outside any prescribed set of s primes. -/
lemma four_card (S : Finset ℕ) (primes : ∀ p ∈ S, p.Prime) (non : S.Nonempty)
    {x : ℕ} (hx : 0 < x) (d : ℕ) :
    ∃ j, d ≤ j ∧ j < d+4*S.card ∧ ∃ q : ℕ, q.Prime ∧ q ∣ c x j ∧ q ∉ S := by
  let s := S.card
  let z := 2^d*(x+1)
  let U := 2^(4*s)*z
  have ps : 0 < s := card_pos.mpr non
  have pz : 1 < z := by
    have b : x+1 ≤ z := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have pu : 0 < U := by unfold U;positivity
  obtain ⟨L,pos,cap,dvd⟩ := smooth_cap S primes pu
  by_contra bad
  have all (i : ℕ) (hi : i < 2*s) : c x (d+2*s+i) ∣ L := by
    have low := c_lower x (d+2*s+i)
    apply dvd
    · exact lt_of_lt_of_le (by positivity) low
    · have top : d+2*s+i+1 ≤ 4*s+d := by omega
      unfold c U z
      rw [← mul_assoc,← pow_add]
      exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) top))
    · intro p pp dh
      by_contra no
      exact bad ⟨d+2*s+i,by omega,show d+2*s+i < d+4*s by omega,p,pp,dh,no⟩
  have low : 2^(2*s)*z ≤ c x (d+2*s) := by
    unfold z
    rw [← mul_assoc,← pow_add,Nat.add_comm (2*s)]
    exact c_lower _ _
  have high : U < (c x (d+2*s))^2 := by
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_left low 2)
    unfold U
    rw [mul_pow,← pow_mul,show 2*s*2=4*s by omega,sq z]
    exact Nat.mul_lt_mul_of_pos_left (by nlinarith : z < z*z) (by positivity)
  have clash : U^s < c x (d+2*s)^(2*s) := by
    rw [pow_mul]
    exact Nat.pow_lt_pow_left high ps.ne'
  exact clash.not_ge ((common_lower x (d+2*s) (2*s) pos all).trans cap)

lemma new_divisor (L : List ℕ) {x : ℕ} (px : x.Prime) :
    ∃ j : ℕ, ∃ q : ℕ, q.Prime ∧ q ∣ c x j ∧ q ∉ L := by
  let S := insert 2 (L.toFinset.filter Nat.Prime)
  have primes (p) (hp : p ∈ S) : Nat.Prime p := by
    rcases mem_insert.mp hp with eq|h
    · exact eq.symm ▸ Nat.prime_two
    · exact (mem_filter.mp h).2
  obtain ⟨j,_,_,q,hq,dv,new⟩ :=
    four_card S primes (insert_nonempty _ _) px.pos 0
  exact ⟨j,q,hq,dv,fun h => new (mem_insert_of_mem (mem_filter.mpr ⟨List.mem_toFinset.mpr h,hq⟩))⟩

/-- Specification of the two minima. A failed earlier raw trial
has all its prime factors among the previously used primes. -/
lemma next_spec (L : List ℕ) {x : ℕ} (px : x.Prime) :
    let y := OMA.S_oeis_a379652.next L x
    y.Prime ∧ y ∉ L ∧ ∃ j, y ∣ c x j ∧
      (∀ i, i < j → ∀ q, q.Prime → q ∣ c x i → q ∈ L) ∧
      (∀ q, q.Prime → q ∣ c x j → q ∉ L → y ≤ q) := by
  let U := {j : ℕ | ∃ q : ℕ, q.Prime ∧ q ∣ c x j ∧ q ∉ L}
  have un : U.Nonempty := new_divisor L px
  let j := sInf U
  let S := {q : ℕ | q.Prime ∧ q ∣ c x j ∧ q ∉ L}
  have sn : S.Nonempty := Nat.sInf_mem un
  intro y
  have h : y ∈ S := Nat.sInf_mem sn
  refine ⟨h.1,h.2.2,j,h.2.1,?_,?_⟩
  · intro i hi q prime divides
    by_contra fresh
    exact hi.not_ge (Nat.sInf_le (s:=U) ⟨q,prime,divides,fresh⟩)
  · intro q prime divides fresh
    exact Nat.sInf_le (s:=S) ⟨prime,divides,fresh⟩

lemma history (n : ℕ) :
    let a := fun i => (terms i).getLast?.getD 2
    terms (n+1) = terms n ++ [a (n+1)] ∧
    a (n+1) = OMA.S_oeis_a379652.next (terms n) (a n) := by
  intro a
  have eq : a (n+1) = OMA.S_oeis_a379652.next (terms n) (a n) := by
    change (terms (n+1)).getLast?.getD 2 = _
    rw [terms,List.getLast?_append]
    rfl
  rw [eq]
  exact ⟨rfl,rfl⟩

lemma row_prime :
    let a := fun i => (terms i).getLast?.getD 2
    ∀ n : ℕ, (a n).Prime := by
  intro a n
  induction n with
  | zero => exact Nat.prime_two
  | succ n ih =>
    have eq : a (n+1) = OMA.S_oeis_a379652.next (terms n) (a n) := (history n).2
    rw [eq]
    exact (next_spec _ ih).1

lemma in_history {n q : ℕ} :
    let a := fun i => (terms i).getLast?.getD 2
    q ∈ terms n ↔ ∃ i ≤ n, a i=q := by
  intro a
  induction n with
  | zero =>
    have base : a 0=2 := rfl
    simp [terms,base,eq_comm]
  | succ n ih =>
    have eq : terms (n+1) = terms n ++ [a (n+1)] := (history n).1
    rw [eq,List.mem_append,List.mem_singleton,ih]
    constructor
    · rintro (⟨i,g,h⟩|h)
      · exact ⟨i,by omega,h⟩
      · exact ⟨n+1,le_rfl,h.symm⟩
    · rintro ⟨i,g,h⟩
      rcases lt_or_eq_of_le g with l|e
      · exact Or.inl ⟨i,by omega,h⟩
      · exact Or.inr (e ▸ h.symm)

lemma unique_rows :
    let a := fun i => (terms i).getLast?.getD 2
    Function.Injective a := by
  intro a
  have fresh (i j : ℕ) (lt : i < j) : a i ≠ a j := by
    cases j with
    | zero => omega
    | succ j =>
      intro e
      have h : a (j+1) ∈ terms j := in_history.mpr ⟨i,by omega,e⟩
      have eq : a (j+1) = OMA.S_oeis_a379652.next (terms j) (a j) := (history j).2
      rw [eq] at h
      exact (next_spec _ (row_prime j)).2.1 h
  intro i j eq
  exact le_antisymm (le_of_not_gt (fun h => fresh _ _ h eq.symm))
    (le_of_not_gt (fun h => fresh _ _ h eq))

/-- Since the selected primes do not repeat, a fixed finite
collection of them is eventually avoided. -/
lemma past_small (Y : ℕ) :
    let a := fun i => (terms i).getLast?.getD 2
    ∃ N, ∀ i, N ≤ i → Y < a i := by
  intro a
  have fin : (a ⁻¹' Set.Iic Y).Finite :=
    (Set.finite_Iic Y).preimage (show Set.InjOn a _ from unique_rows.injOn)
  obtain ⟨b,hb⟩ := fin.bddAbove
  refine ⟨b+1,?_⟩
  intro i hi
  by_contra! small
  have h : i ≤ b := hb (show i ∈ a ⁻¹' Set.Iic Y from small)
  omega

lemma skip_bound (L : List ℕ) {x p : ℕ} (px : x.Prime) (pp : p.Prime)
    (dv : p ∣ 2*x+1) (fresh : p ∉ L) : OMA.S_oeis_a379652.next L x ≤ p := by
  obtain ⟨_,_,k,_,below,least⟩ := next_spec L px
  have eq : c x 0=2*x+1 := by unfold c; norm_num;omega
  have at0 : p ∣ c x 0 := by rw [eq];exact dv
  by_cases hz : k=0
  · subst k
    exact least p pp at0 fresh
  · exact (fresh (below 0 (by omega) p pp at0)).elim

/-- If p is never selected, the visited set meets the residue
class -1/2 modulo p only at a bounded set of primes. -/
lemma banned {p : ℕ} (pp : p.Prime) (missing : ∀ n, p ∉ terms n) :
    ∃ B : ℕ, ∀ n q, q ∈ terms n → p ∣ 2*q+1 → q ≤ B := by
  let a := fun i => (terms i).getLast?.getD 2
  obtain ⟨N,late⟩ := past_small p
  refine ⟨(range N).sup a,?_⟩
  intro n q seen dv
  obtain ⟨i,_,eq⟩ := in_history.mp seen
  change a i=q at eq
  subst q
  have small : a (i+1) ≤ p := by
    have ex : a (i+1) = OMA.S_oeis_a379652.next (terms i) (a i) := (history i).2
    rw [ex]
    exact skip_bound _ (row_prime i) pp dv (missing _)
  apply le_sup (f:=a)
  apply mem_range.mpr
  by_contra! h
  exact (late (i+1) (by omega)).not_ge small

lemma trial_equation (x i : ℕ) : c x (i+1)=2*c x i+1 := by
  unfold c
  have h : 0 < 2^(i+1)*(x+1) := by positivity
  rw [pow_succ 2 (i+1),mul_right_comm]
  omega

/-- The zero-based trial index is strictly below 4 times the number
of distinct earlier terms. -/
lemma trials (n : ℕ) :
    let a := fun i => (terms i).getLast?.getD 2
    ∃ j, j < 4*(n+1) ∧ a (n+1) ∣ c (a n) j ∧
      (∀ i, i < j → ∀ q, q.Prime → q ∣ c (a n) i → q ∈ terms n) ∧
      (∀ q, q.Prime → q ∣ c (a n) j → q ∉ terms n → a (n+1) ≤ q) := by
  intro a
  let S := (terms n).toFinset
  have good (p) (h : p ∈ S) : Nat.Prime p := by
    obtain ⟨i,_,eq⟩ := in_history.mp (List.mem_toFinset.mp h)
    exact eq ▸ row_prime i
  have ne : S.Nonempty := ⟨a n,List.mem_toFinset.mpr (in_history.mpr ⟨n,le_rfl,rfl⟩)⟩
  have len (i : ℕ) : (terms i).length=i+1 := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [terms,List.length_append,List.length_singleton,ih]
  have num : S.card ≤ n+1 := (List.toFinset_card_le _).trans_eq (len _)
  have hit := four_card S good ne (row_prime n).pos 0
  obtain ⟨i,_,hi,p,pp,div,out⟩ := hit
  obtain ⟨_,_,j,dv,below,least⟩ := next_spec (terms n) (row_prime n)
  have bound : j ≤ i := by
    by_contra! past
    exact out (List.mem_toFinset.mpr (below _ past p pp div))
  have step : a (n+1) = OMA.S_oeis_a379652.next (terms n) (a n) := (history n).2
  rw [step]
  exact ⟨j,by omega,dv,below,least⟩

lemma term_height (n : ℕ) :
    let a := fun i => (terms i).getLast?.getD 2
    a n + 1 ≤ 2^(2*n*(n+1))*3 := by
  intro a
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    obtain ⟨j,small,dv,_⟩ := trials n
    have fit : a (n+1) ≤ c (a n) j := Nat.le_of_dvd
      ((show 0 < 2^j*(a n+1) by positivity).trans_le (c_lower (a n) j)) dv
    have lt : a (n+1)+1 ≤ 2^(j+1)*(a n+1) := by
      unfold c at fit
      have h : 0 < 2^(j+1)*(a n+1) := by positivity
      omega
    refine lt.trans ((Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show j+1 ≤ 4*(n+1) from small)) ih).trans_eq ?_)
    rw [← mul_assoc,← pow_add]
    congr 2
    ring

lemma shift (x j : ℕ) : c (2*x+1) j = c x (j+1) := by
  induction j with
  | zero => rw [trial_equation]; unfold c;norm_num;omega
  | succ j ih => rw [trial_equation,ih,trial_equation x (j+1)]

/-- The raw word may start just after a skipped trial. The only
information needed about the next selection is that the earlier
candidates have no prime factors outside the visited set. -/
lemma pending (n : ℕ) :
    let a := fun i => (terms i).getLast?.getD 2
    ∃ k : ℕ, a (n+1) ∣ c (a n) k ∧
      ∀ i < k, ∀ p : ℕ, p.Prime → p ∣ c (a n) i → ∃ t, p ∈ terms t := by
  intro a
  obtain ⟨j,_,d,prior,_⟩ := trials n
  exact ⟨j,d,fun i hi p hp dv => ⟨n,prior i hi p hp dv⟩⟩

lemma state_prime (n : ℕ) :
    let a := fun i => (terms i).getLast?.getD 2
    ∀ p : ℕ, p.Prime → p ∣ a n → ∃ t, p ∈ terms t := by
  intro a p hp dv
  have eq : a n=p := ((row_prime n).dvd_iff_eq hp.ne_one).mp dv
  exact ⟨n,in_history.mpr ⟨n,le_rfl,eq⟩⟩

lemma move_trial {n h Y z : ℕ}
    (later : ∀ i : ℕ, n < i → i ≤ n+h+1 → Y < (terms i).getLast?.getD 2)
    (big : Y < z)
    (waiting : ∃ k : ℕ, (terms (n+1)).getLast?.getD 2 ∣ c z k ∧
      ∀ i < k, ∀ p : ℕ, p.Prime → p ∣ c z i → ∃ t, p ∈ terms t) :
    ∃ j d w : ℕ, n ≤ j ∧ j ≤ n+1 ∧ Y < w ∧ d*w=2*z+1 ∧
      (∀ p : ℕ, p.Prime → p ∣ w → ∃ t, p ∈ terms t) ∧
      ∃ k : ℕ, (terms (j+1)).getLast?.getD 2 ∣ c w k ∧
        ∀ i < k, ∀ p : ℕ, p.Prime → p ∣ c w i → ∃ t, p ∈ terms t := by
  have first : c z 0 = 2*z+1 := by unfold c; norm_num;omega
  obtain ⟨k,dv,prior⟩ := waiting
  cases k with
  | zero =>
    rw [first] at dv
    obtain ⟨d,eq⟩ := dv
    exact ⟨n+1,d,(terms (n+1)).getLast?.getD 2,by omega,le_rfl,later (n+1) (by omega)
      (by omega),(mul_comm _ _).trans eq.symm,state_prime (n+1),pending (n+1)⟩
  | succ k =>
    refine ⟨n,1,2*z+1,le_rfl,by omega,by omega,one_mul _,?_,k,?_,?_⟩
    · rw [← first];exact prior 0 (by omega)
    · rw [shift];exact dv
    · intro i hi
      rw [shift];exact prior (i+1) (by omega)

lemma segment {Y : ℕ} (h n z : ℕ)
    (later : ∀ i : ℕ, n < i → i ≤ n+h → Y < (terms i).getLast?.getD 2)
    (big : Y < z)
    (old : ∀ p : ℕ, p.Prime → p ∣ z → ∃ t, p ∈ terms t)
    (wait : ∃ k : ℕ, (terms (n+1)).getLast?.getD 2 ∣ c z k ∧
      ∀ i < k, ∀ p : ℕ, p.Prime → p ∣ c z i → ∃ t, p ∈ terms t) :
    ∃ u d : ℕ → ℕ, u 0=z ∧
      (∀ i < h, d i*u (i+1)=2*u i+1) ∧
      (∀ i ≤ h, Y < u i ∧ ∀ p : ℕ, p.Prime → p ∣ u i → ∃ t, p ∈ terms t) := by
  induction h generalizing n z with
  | zero =>
    refine ⟨fun _ => z,fun _ => 1,rfl,?_,fun _ _ => ⟨big,old⟩⟩
    intro i hi
    omega
  | succ h ih =>
    obtain ⟨j,b,w,lo,hi,wb,eq,smooth,more⟩ :=
      move_trial (n:=n) (h:=h) (fun i l r => later i l (by omega)) big wait
    obtain ⟨u,d,first,law,ok⟩ :=
      ih j w (fun i l r => later i (by omega) (by omega)) wb smooth more
    let U : ℕ → ℕ := fun i => Nat.casesOn i z u
    let D : ℕ → ℕ := fun i => Nat.casesOn i b d
    refine ⟨U,D,rfl,?_,?_⟩
    · intro i bound
      cases i with
      | zero =>
        change b*u 0 = 2*z+1
        rw [first,eq]
      | succ i => exact law i (by omega)
    · intro i bound
      cases i with
      | zero => exact ⟨big,old⟩
      | succ i => exact ok i (by omega)

lemma normalizer_budget (h : ℕ) (u d : ℕ → ℕ) (pos : ∀ i ≤ h, 0 < u i)
    (word : ∀ i < h, d i*u (i+1)=2*u i+1) :
    (∏ i ∈ range h, d i)*u h ≤ 3^h*u 0 := by
  induction h with
  | zero => simp
  | succ h ih =>
    have small : 2*u h+1 ≤ 3*u h := by have := pos h (by omega);omega
    rw [prod_range_succ,mul_assoc,word h (by omega),pow_succ]
    calc
      _ ≤ (∏ i ∈ range h,d i)*(3*u h) := Nat.mul_le_mul_left _ small
      _ = 3*((∏ i ∈ range h,d i)*u h) := by ring
      _ ≤ 3*(3^h*u 0) :=
        Nat.mul_le_mul_left _ (ih (fun i g => pos i (by omega)) (fun i g => word i (by omega)))
      _ = _ := by ring

/-- A low selected value can affect at most h+1 starting indices.
The bound applies to any finite sample of distinct visited primes. -/
lemma discard (A : Finset ℕ) (vis : ∀ q ∈ A, ∃ n, q ∈ terms n)
    (h Y : ℕ) :
    let a := fun i => (terms i).getLast?.getD 2
    ∃ F : Finset ℕ, F ⊆ A ∧ A.card ≤ F.card+(h+1)*Y ∧
      ∀ q ∈ F, ∃ n : ℕ, a n=q ∧ ∀ i, n ≤ i → i ≤ n+h → Y < a i := by
  classical
  intro a
  have exists_n (q) (hq : q ∈ A) : ∃ n, a n=q := by
    obtain ⟨t,seen⟩ := vis q hq
    obtain ⟨j,_,e⟩ := in_history.mp seen
    exact ⟨j,e⟩
  choose! f hf using exists_n
  let good (q : ℕ) := ∀ i, f q ≤ i → i ≤ f q+h → Y < a i
  let F := A.filter good
  refine ⟨F,filter_subset _ _,?_,?_⟩
  · let R := A \ F
    have exception (q) (hq : q ∈ R) : ∃ j ≤ h, a (f q+j) ≤ Y := by
      obtain ⟨m,o⟩ := mem_sdiff.mp hq
      have neg : ¬good q := fun e => o (mem_filter.mpr ⟨m,e⟩)
      unfold good at neg
      push Not at neg
      obtain ⟨i,l,u,s⟩ := neg
      exact ⟨i-f q,by omega,by rwa [Nat.add_sub_of_le l]⟩
    choose! j hj using exception
    let index (q : ℕ) := (j q,a (f q+j q))
    have size : R.card ≤ ((range (h+1)) ×ˢ Icc 1 Y).card := by
      apply card_le_card_of_injOn index
      · intro q hq
        have pos : 0 < a (f q+j q) := (row_prime _).pos
        exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hj q hq).1),
          mem_Icc.mpr ⟨pos,(hj q hq).2⟩⟩
      · intro q hq r hr eq
        have same : j q=j r := congrArg Prod.fst eq
        have id : f q+j q=f r+j r := unique_rows (congrArg Prod.snd eq)
        have ef : f q=f r := by omega
        exact (hf q (mem_sdiff.mp hq).1).symm.trans
          ((congrArg a ef).trans (hf r (mem_sdiff.mp hr).1))
    rw [card_product,card_range,Nat.card_Icc] at size
    have count : R.card+F.card=A.card := card_sdiff_add_card_eq_card (filter_subset _ _)
    rw [show Y+1-1=Y by omega] at size
    omega
  · intro q hq
    exact ⟨f q,hf q (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩

/-- Consequence of omitting a single prime. Almost all visited
starts must support whole affine words whose states have no large
prime factor in the forbidden arithmetic progression. -/
lemma omitted_words {p : ℕ} (pp : p.Prime) (miss : ∀ n, p ∉ terms n) :
    ∃ B : ℕ, ∀ h X Y : ℕ, ∀ A : Finset ℕ,
    (∀ q ∈ A, q ≤ X ∧ ∃ n, q ∈ terms n) →
    ∃ F : Finset ℕ, F ⊆ A ∧ A.card ≤ F.card+(h+1)*Y ∧
      ∀ q ∈ F, q.Prime ∧ q ≤ X ∧ ∃ u d : ℕ → ℕ, u 0=q ∧
        (∀ i < h, d i*u (i+1) = 2*u i+1) ∧
        (∏ i ∈ range h, d i)*Y ≤ 3^h*X ∧
        (∀ i ≤ h, Y < u i ∧ ∀ r : ℕ, r.Prime → r ∣ u i → p ∣ 2*r+1 → r ≤ B) := by
  obtain ⟨B,forbid⟩ := banned pp miss
  refine ⟨B,?_⟩
  intro h X Y A sample
  obtain ⟨F,sub,loss,all⟩ := discard A (fun q hq => (sample q hq).2) h Y
  refine ⟨F,sub,loss,?_⟩
  intro q hq
  obtain ⟨n,first,late⟩ := all q hq
  let a := fun i => (terms i).getLast?.getD 2
  change a n=q at first
  obtain ⟨u,d,init,law,pts⟩ := segment (Y:=Y) h n (a n)
    (fun i l g => late i l.le g) (late n le_rfl (by omega)) (state_prime n) (pending n)
  have upper := (sample q (sub hq)).1
  have prime : q.Prime := first ▸ row_prime n
  refine ⟨prime,upper,u,d,init.trans first,law,?_,?_⟩
  · have pos (i : ℕ) (hi : i ≤ h) : 0 < u i :=
      lt_of_le_of_lt (Nat.zero_le _) (pts i hi).1
    have ub : u 0 ≤ X := (init.trans first).trans_le upper
    exact (Nat.mul_le_mul_left _ (pts h le_rfl).1.le).trans
      ((normalizer_budget h u d pos law).trans (Nat.mul_le_mul_left _ ub))
  · intro i hi
    refine ⟨(pts i hi).1,?_⟩
    intro r hr dv bad
    obtain ⟨t,seen⟩ := (pts i hi).2 r hr dv
    exact forbid t r seen bad

lemma two_seen : 2 ∈ terms 0 := by simp [terms]

/-- A telescoping integer bound for the number of possible factors.
It avoids any analytic estimates on the divisor function. -/
lemma square_fee (u i : ℕ) (hi : 0 < i) :
    (u/i)^2 + (2*u^2)/(i+1) ≤ (2*u^2)/i := by
  apply (Nat.le_div_iff_mul_le hi).mpr
  apply Nat.le_of_mul_le_mul_right _ (show 0 < i+1 by omega)
  have m := Nat.div_mul_le_self (2*u^2) (i+1)
  have p := Nat.pow_le_pow_left (Nat.div_mul_le_self u i) 2
  have h : (u/i)^2*i*(i+1) ≤ 2*u^2 := by
    calc
      _ ≤ (u/i)^2*i*(2*i) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*((u/i)*i)^2 := by ring
      _ ≤ 2*u^2 := Nat.mul_le_mul_left _ p
  linarith only [h,Nat.mul_le_mul_left i m]

lemma square_total (u : ℕ) :
    ∑ i ∈ range u,(u/(i+1))^2 ≤ 2*u^2 := by
  have fee (k : ℕ) :
      (∑ i ∈ range k,(u/(i+1))^2) + (2*u^2)/(k+1) ≤ 2*u^2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,add_assoc]
      exact le_trans (Nat.add_le_add_left (square_fee u (k+1) (by omega)) _) ih
  exact le_trans (Nat.le_add_right _ _) (fee u)

/-- If each fixed word of length h contributes at most T points,
a product cutoff U for its letters costs at most 2^h U². -/
lemma word_count (d : ℕ → ℕ → ℕ) (h U T : ℕ) (F : Finset ℕ)
    (positive : ∀ q ∈ F, ∀ i < h, 0 < d q i)
    (cap : ∀ q ∈ F, (∏ i ∈ range h,d q i) ≤ U)
    (fiber : ∀ A ⊆ F, (∀ q ∈ A, ∀ r ∈ A, ∀ i < h, d q i = d r i) → A.card ≤ T) :
    F.card ≤ 2^h*U^2*T := by
  induction h generalizing U F with
  | zero =>
    by_cases ne : F.Nonempty
    · obtain ⟨q,hq⟩ := ne
      have pu : 1 ≤ U := by simpa using cap q hq
      exact (fiber F (by rfl) (by intros;omega)).trans
        (Nat.le_mul_of_pos_left _ (by positivity))
    · simp [not_nonempty_iff_eq_empty.mp ne]
  | succ h ih =>
    let first q := d q h-1
    have law (q : ℕ) (hq : q ∈ F) :
        first q+1=d q h ∧ (∏ i ∈ range h,d q i)*d q h ≤ U := by
      have g := positive q hq h (by omega)
      refine ⟨Nat.sub_add_cancel g,?_⟩
      rw [← prod_range_succ]
      exact cap q hq
    have map : Set.MapsTo first ↑F ↑(range U) := by
      intro q hq
      obtain ⟨eq,b⟩ := law q hq
      have pos : 0 < ∏ i ∈ range h,d q i :=
        prod_pos (fun i hi => positive q hq i (by have := mem_range.mp hi;omega))
      exact mem_range.mpr (show first q+1 ≤ U from eq.trans_le
        ((Nat.le_mul_of_pos_left _ pos).trans b))
    rw [card_eq_sum_card_fiberwise map]
    calc
      _ ≤ ∑ j ∈ range U,2^h*(U/(j+1))^2*T := by
        apply sum_le_sum
        intro j _
        let A := F.filter fun q => first q=j
        have sub : A ⊆ F := filter_subset _ _
        have same (q) (hq : q ∈ A) : d q h=j+1 :=
          (law q (sub hq)).1.symm.trans (congrArg (·+1) (mem_filter.mp hq).2)
        refine ih (U/(j+1)) A (fun q hq i hi => positive q (sub hq) i (by omega)) ?_ ?_
        · intro q hq
          apply (Nat.le_div_iff_mul_le (by omega)).mpr
          rw [← same q hq]
          exact (law q (sub hq)).2
        · intro E sub' const
          apply fiber E (sub'.trans sub)
          intro q hq r hr i hi
          rcases lt_or_eq_of_le (show i ≤ h by omega) with l|e
          · exact const q hq r hr i l
          · subst i
            exact (same q (sub' hq)).trans (same r (sub' hr)).symm
      _ = 2^h * (∑ j ∈ range U,(U/(j+1))^2)*T := by rw [← sum_mul,← mul_sum]
      _ ≤ 2^h * (2*U^2)*T :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (square_total U))
      _ = 2^(h+1)*U^2*T := by rw [pow_succ];ring

/-- Fixing the normalization factors turns the word into a family
of affine forms with a common leading coefficient and distinct offsets. -/
lemma offsets {h U : ℕ} (d : ℕ → ℕ) (pos : ∀ i < h, 0 < d i)
    (cap : (∏ i ∈ range h,d i) ≤ U) :
    ∃ T : Finset ℕ, T.card=h ∧ (∀ t ∈ T, t < 2^h*U) ∧
      ∀ u : ℕ → ℕ, (∀ i < h, d i*u (i+1)=2*u i+1) →
        ∀ t ∈ T, ∃ i < h, 2^h*u 0+t =
          2^(h-i)*(∏ j ∈ range i,d j)*u i := by
  let D (i : ℕ) := ∏ j ∈ range i,d j
  let t (j : ℕ) := ∑ i ∈ range j,2^(h-(i+1))*D i
  have pd (i : ℕ) (hi : i ≤ h) : 0 < D i :=
    prod_pos fun j hj => pos j ((mem_range.mp hj).trans_le hi)
  have bd (i : ℕ) (hi : i ≤ h) : D i ≤ U :=
    (prod_le_prod_of_subset_of_one_le' (range_mono hi)
      (fun j hj _ => show 1 ≤ d j from pos j (mem_range.mp hj))).trans cap
  have inc (j : ℕ) : t (j+1)=t j+2^(h-(j+1))*D j := sum_range_succ _ _
  have mono (i j : ℕ) (hi : i < j) (hj : j ≤ h) : t i < t j := by
    have bump : t i < t (i+1) := by
      rw [inc];exact Nat.lt_add_of_pos_right (Nat.mul_pos (by positivity) (pd i (by omega)))
    exact bump.trans_le (sum_le_sum_of_subset (range_mono hi))
  refine ⟨(range h).image t,?_,?_,?_⟩
  · rw [card_image_of_injOn,card_range]
    intro i hi j hj eq
    rcases lt_trichotomy i j with l|e|r
    · exact (ne_of_lt (mono _ _ l (mem_range.mp hj).le) eq).elim
    · exact e
    · exact (ne_of_lt (mono _ _ r (mem_range.mp hi).le) eq.symm).elim
  · have bound (i : ℕ) (hi : i ≤ h) : t i + 2^(h-i)*U ≤ 2^h*U := by
      induction i with
      | zero => simp [t]
      | succ i ih =>
        have prev := ih (by omega)
        rw [show h-i=h-(i+1)+1 by omega,pow_succ] at prev
        rw [inc]
        linarith only [prev,Nat.mul_le_mul_left (2^(h-(i+1))) (bd i (by omega))]
    intro s hs
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    have small := (mem_range.mp hi).le
    have pu := (pd 0 (by omega)).trans_le (bd 0 (by omega))
    exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.mul_pos (by positivity) pu)) (bound i small)
  · intro u law s hs
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    refine ⟨i,mem_range.mp hi,?_⟩
    have lim : i ≤ h := (mem_range.mp hi).le
    clear hi hs
    induction i with
    | zero => simp [t]
    | succ i ih =>
      rw [inc,← add_assoc,ih (by omega),prod_range_succ,show h-i=h-(i+1)+1 by omega,pow_succ]
      unfold D
      rw [mul_assoc (2^(h-(i+1))) ((∏ j ∈ range i,d j) * d i) (u (i+1)),
          mul_assoc (∏ j ∈ range i,d j) (d i),law i (by omega)]
      ring

lemma avoid_large {h p B W U : ℕ} (d : ℕ → ℕ) (pos : ∀ i < h, 0 < d i)
    (cap : (∏ i ∈ range h,d i) ≤ U) (scale : 2^h*U ≤ W)
    (cut : B ≤ W) (two : 2 ≤ W) :
    ∃ T : Finset ℕ, T.card=h ∧ (∀ t ∈ T, t < W) ∧
    ∀ u : ℕ → ℕ, (∀ i < h, d i*u (i+1)=2*u i+1) →
      (∀ i ≤ h, ∀ r : ℕ, r.Prime → r ∣ u i → p ∣ 2*r+1 → r ≤ B) →
      ∀ t ∈ T, ∀ r : ℕ, r.Prime → W < r → p ∣ 2*r+1 → ¬ r ∣ 2^h*u 0+t := by
  obtain ⟨T,card,size,cover⟩ := offsets d pos cap
  refine ⟨T,card,fun t ht => (size _ ht).trans_le scale,?_⟩
  intro u law forbid t ht r pr big hit dv
  obtain ⟨i,hi,eq⟩ := cover u law t ht
  rw [eq] at dv
  rcases pr.dvd_mul.mp dv with factor|actual
  · rcases pr.dvd_mul.mp factor with pow|piece
    · have ge := Nat.le_of_dvd (by decide : 0 < 2) (pr.dvd_of_dvd_pow pow)
      omega
    · have small : r ≤ ∏ j ∈ range h,d j :=
        Nat.le_of_dvd (prod_pos fun j hj => pos j (mem_range.mp hj))
          (piece.trans (prod_dvd_prod_of_subset _ _ _ (range_mono hi.le)))
      exact big.not_ge (small.trans (cap.trans ((Nat.le_mul_of_pos_left U
        (by positivity : 0 < 2^h)).trans scale)))
  · exact big.not_ge ((forbid i hi.le r pr actual hit).trans cut)

lemma factor_word {h U b k p B : ℕ} (size : 2^h*U ≤ b^k) (cut : B ≤ b^k)
    (two : 2 ≤ b^k)
    (bound : ∀ T : Finset ℕ, T.card=h → (∀ t ∈ T, t < b^k) →
      ∀ A : Finset ℕ, (∀ q ∈ A, q ≤ 2^b ∧ ∀ t ∈ T, ∀ r : ℕ, r.Prime →
        b^k < r → p ∣ 2*r+1 → ¬ r ∣ 2^h*q+t) → b^k*A.card ≤ 2^b)
    (F : Finset ℕ) (d u : ℕ → ℕ → ℕ)
    (info : ∀ q ∈ F, q ≤ 2^b ∧ u q 0=q ∧
      (∀ i < h, d q i*u q (i+1)=2*u q i+1) ∧ (∏ i ∈ range h,d q i) ≤ U ∧
      ∀ i ≤ h, ∀ r : ℕ, r.Prime → r ∣ u q i → p ∣ 2*r+1 → r ≤ B) :
    F.card ≤ 2^h*U^2*(2^b/b^k) := by
  have pos (q : ℕ) (hq : q ∈ F) (i : ℕ) (hi : i < h) : 0 < d q i := by
    apply Nat.pos_of_mul_pos_right (b:=u q (i+1))
    rw [(info q hq).2.2.1 _ hi]
    omega
  apply word_count d h U _ _ pos (fun q hq => (info q hq).2.2.2.1)
  intro A sub constant
  by_cases some : A.Nonempty
  · obtain ⟨x,hx⟩ := some
    obtain ⟨T,len,small,sift⟩ := avoid_large (p:=p) (d x) (pos x (sub hx))
      (info x (sub hx)).2.2.2.1 size cut two
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [mul_comm]
    apply bound T len small
    intro q hq
    obtain ⟨qb,start,law,_,forbid⟩ := info q (sub hq)
    have same (i : ℕ) (hi : i < h) : d x i*u q (i+1)=2*u q i+1 := by
      rw [constant x hx q hq i hi]
      exact law i hi
    refine ⟨qb,?_⟩
    have test := sift (u q) same forbid
    rw [start] at test
    exact test
  · simp [not_nonempty_iff_eq_empty.mp some]

lemma eventually_larger (k : ℕ) :
    ∃ N, ∀ b : ℕ, N ≤ b → b^(k+1) ≤ 2^b := by
  have t := tendsto_pow_const_div_const_pow_of_one_lt (k+1) (show (1:ℝ)<2 by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)))
  refine ⟨N,?_⟩
  intro b late
  have e : (b:ℝ)^(k+1)/2^b<1 := hN b late
  have h := (div_lt_one (by positivity)).mp e
  exact_mod_cast h.le

lemma fit_budget {h X b k D : ℕ} (pb : 0 < b) (big : b^(k+1) ≤ X)
    (room : 2*3^h ≤ b)
    (cap : D*(X/b^(k+1)) ≤ 3^h*X) :
    D ≤ b^(k+2) := by
  let Y := X/b^(k+1)
  have power : 0 < b^(k+1) := by positivity
  have y : 0 < Y := Nat.div_pos big power
  have twice : X ≤ b^(k+1)*(2*Y) := (Nat.lt_mul_div_succ X power).le.trans
    (Nat.mul_le_mul_left _ (show Y+1 ≤ 2*Y by omega))
  apply Nat.le_of_mul_le_mul_right _ y
  calc
    _ ≤ 3^h*X := cap
    _ ≤ 3^h*(b^(k+1)*(2*Y)) := Nat.mul_le_mul_left _ twice
    _ = b^(k+1)*(2*3^h)*Y := by ring
    _ ≤ b^(k+1)*b*Y := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ room)
    _ = _ := by rw [pow_succ b (k+1)]

lemma pay_fibers {h b k : ℕ} (pb : 0 < b) (small : 2^h ≤ b) :
    2^h*(b^(k+2))^2*(2^b/b^(3*k+6)) ≤ 2^b/b^(k+1) := by
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  calc
    _ = (2^b/b^(3*k+6))*(2^h*((b^(k+2))^2*b^(k+1))) := by ring
    _ ≤ (2^b/b^(3*k+6))*(b*((b^(k+2))^2*b^(k+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ small)
    _ = (2^b/b^(3*k+6))*b^(3*k+6) := by
      rw [← pow_mul,← pow_add,← pow_succ',show (k+2)*2+(k+1)+1=3*k+6 by omega]
    _ ≤ 2^b := Nat.div_mul_le_self _ _

/-- The lower bound requested in H1 holds already for k=2 if the
range contains every prime. -/
lemma dyadic_chebyshev (b : ℕ) (hb : 4 ≤ b) :
    2^b < b^2*Nat.primeCounting (2^b) := by
  have step (n : ℕ) (hn : 4 ≤ n) : 2*(n+1) < 2^n := by
    induction n,hn using Nat.le_induction with
    | base => decide
    | succ n _ ih => rw [pow_succ];omega
  let N : ℕ := 2^b
  have big : 2*(b+1)<N := step b hb
  have l : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e : Real.log (N:ℝ) = b*Real.log 2 := by
    unfold N
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have lo : 0 < Real.log (N:ℝ) := by rw [e]; positivity
  have high : Real.log ((N:ℝ)+1) ≤ ((b:ℝ)+1)*Real.log 2 := by
    have v : (N:ℝ)+1 ≤ 2^(b+1) := by
      exact_mod_cast (show N+1 ≤ 2^(b+1) by rw [pow_succ];unfold N at *;omega)
    exact (Real.log_le_log (by positivity) v).trans_eq (by rw [Real.log_pow,Nat.cast_add,
      Nat.cast_one])
  have count := (div_le_iff₀ lo).mp (Chebyshev.pi_ge N)
  rw [e] at count
  have size : (N:ℝ) ≤ (N.primeCounting:ℝ)*b+((b:ℝ)+1) := by
    apply le_of_mul_le_mul_right _ l
    linarith only [count,high]
  have card : N ≤ N.primeCounting*b+(b+1) := by
    exact_mod_cast size
  change N < b^2*N.primeCounting
  rw [sq,mul_assoc,mul_comm b N.primeCounting]
  have h : 2*(N.primeCounting*b) ≤ b*(N.primeCounting*b) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

lemma lower_if_all (full : ∀ q : ℕ, q.Prime → ∃ n, q ∈ terms n) : H1 := by
  refine ⟨2,?_⟩
  intro M
  let b := M+4
  refine ⟨b,by unfold b;omega,Nat.primesLE (2^b),?_,?_⟩
  · intro q hq
    obtain ⟨l,p⟩ := Nat.mem_primesLE.mp hq
    exact ⟨l,full q p⟩
  · rw [Nat.primesLE_card_eq_primeCounting]
    exact dyadic_chebyshev _ (by unfold b;omega)

set_option maxHeartbeats 1200000 in
lemma word_sieve (sieve : H2) :
  ∀ p : ℕ, p.Prime → 2 < p → ∀ B k : ℕ, ∃ h M : ℕ, ∀ b : ℕ, M ≤ b →
    let X := 2^b
    let Y := X/b^(k+1)
    ∀ F : Finset ℕ,
      (∀ q ∈ F, q.Prime ∧ q ≤ X ∧ ∃ u d : ℕ → ℕ, u 0=q ∧
        (∀ i < h, d i*u (i+1) = 2*u i+1) ∧
        (∏ i ∈ range h, d i)*Y ≤ 3^h*X ∧
        (∀ i ≤ h, Y < u i ∧ ∀ r : ℕ, r.Prime → r ∣ u i → p ∣ 2*r+1 → r ≤ B)) →
      F.card ≤ Y := by
  intro p pp odd B k
  let e := 3*k+6
  obtain ⟨h,M,_,upper⟩ := sieve p e pp odd (by unfold e;omega)
  obtain ⟨N,large⟩ := eventually_larger k
  refine ⟨h,max M (max N (max (2*3^h) (max (2^h) (max B 2)))),?_⟩
  intro b late X Y F description
  simp only [max_le_iff] at late
  obtain ⟨lm,ln,l3,close,lb,two'⟩ := late
  have pb : 0 < b := by omega
  have powers : b^(k+1) ≤ X := large _ ln
  have scale : 2^h*b^(k+2) ≤ b^e := by
    refine (Nat.mul_le_mul_right _ close).trans ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right pb (by unfold e;omega)
  have exp : b ≤ b^e := Nat.le_self_pow (by unfold e;omega) _
  have cut : B ≤ b^e := by omega
  have two : 2 ≤ b^e := by omega
  have make (q : ℕ) (hq : q ∈ F) :
      ∃ u d : ℕ → ℕ, q ≤ 2^b ∧ u 0=q ∧
      (∀ i < h, d i*u (i+1)=2*u i+1) ∧ (∏ i ∈ range h,d i) ≤ b^(k+2) ∧
      ∀ i ≤ h, ∀ r : ℕ, r.Prime → r ∣ u i → p ∣ 2*r+1 → r ≤ B := by
    obtain ⟨_,range,u,d,first,law,cap,clean⟩ := description q hq
    exact ⟨u,d,range,first,law,fit_budget pb powers l3 cap,
      fun i hi => (clean i hi).2⟩
  choose! u d hu using make
  have cost := factor_word (p:=p) scale cut two (upper b lm) F d u hu
  exact cost.trans (pay_fibers pb close)

/-- Even a single omitted prime, together with the sieve assertion,
would give arbitrarily large logarithmic savings on the whole range. -/
lemma sparse (sieve : H2) {p : ℕ} (pp : p.Prime) (miss : ∀ n, p ∉ terms n) (k : ℕ) :
    ∃ M : ℕ, ∀ b, M ≤ b → ∀ A : Finset ℕ,
      (∀ q ∈ A, q ≤ 2^b ∧ ∃ n, q ∈ terms n) → b^k*A.card ≤ 2^b := by
  have odd : 2 < p := lt_of_le_of_ne pp.two_le (by
    intro e; exact miss 0 (e ▸ two_seen))
  obtain ⟨B,restriction⟩ := omitted_words pp miss
  obtain ⟨h,M,upper⟩ := word_sieve sieve p pp odd B k
  refine ⟨M+h+2,?_⟩
  intro b late A sample
  let X := 2^b
  let Y := X/b^(k+1)
  obtain ⟨F,_,cost,property⟩ := restriction h X Y A sample
  have bound : F.card ≤ Y := upper b (by omega) F property
  have size : A.card ≤ b*Y := by
    calc
      _ ≤ Y + (h+1)*Y := cost.trans (Nat.add_le_add_right bound _)
      _ = (h+2)*Y := by ring
      _ ≤ b*Y := Nat.mul_le_mul_right _ (by omega)
  calc
    _ ≤ b^k*(b*Y) := Nat.mul_le_mul_left _ size
    _ = b^(k+1)*Y := by rw [pow_succ,mul_assoc]
    _ ≤ _ := Nat.mul_div_le _ _

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a379652.main := by
  rintro ⟨k,large⟩ sieve p pp
  by_contra! miss
  obtain ⟨M,bound⟩ := sparse sieve pp miss k
  obtain ⟨b,late,A,sample,high⟩ := large M
  exact high.not_ge (bound b late A sample)

end OMA.R_oeis_a379652_R1
