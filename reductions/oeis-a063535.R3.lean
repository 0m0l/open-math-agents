import OMAStatements.S_oeis_a063535

-- Reduction oeis-a063535.R3 of the Kimberling prime-gap conjecture.
-- Credit: @ordinarybob
/-! Two exceptional cases suffice. An increase of two can fail only at
the sole prime between successive triangular numbers. An increase of
four or more can fail only at the sole prime between successive squares.
The square-root bound on the number of candidates is unconditional. -/

namespace OMA.R_oeis_a063535_R3

/-- The exact threshold for increases of two at singleton triangular intervals. -/
def H1 : Prop := ∀ k n : ℕ,
  let a := Nat.nth Nat.Prime k
  let b := Nat.nth Nat.Prime (k+1)
  let c := Nat.nth Nat.Prime (k+2)
  let l := (n+1).choose 2
  let u := (n+2).choose 2
  (l<b ∧ b≤u ∧ ∀ q, Nat.Prime q → l<q → q≤u → q=b) →
    c-b=(b-a)+2 → (b-a)^2<2*a

/-- The exact threshold for larger increases at singleton square intervals. -/
def H2 : Prop := ∀ k n : ℕ,
  let a := Nat.nth Nat.Prime k
  let b := Nat.nth Nat.Prime (k+1)
  let c := Nat.nth Nat.Prime (k+2)
  (n^2<b ∧ b≤(n+1)^2 ∧ ∀ q, Nat.Prime q → n^2<q → q≤(n+1)^2 → q=b) →
    (b-a)+4≤c-b → (b-a)^2<a*((c-b)-(b-a))

private theorem strict : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
private lemma advance (k : ℕ) : Nat.nth Nat.Prime (k+1)=Nat.nth Nat.Prime k+(Nat.nth Nat.Prime (k+1)-Nat.nth Nat.Prime k) := by
  have lt : Nat.nth Nat.Prime k<Nat.nth Nat.Prime (k+1) := strict (Nat.lt_succ_self k)
  omega

private lemma tri_step (n : ℕ) : (n+2).choose 2=(n+1).choose 2+n+1 := by
  rw [Nat.choose_succ_succ' (n+1) 1,Nat.choose_one_right]
  change (n+1)+(n+1).choose 2=(n+1).choose 2+n+1
  omega

lemma twice_triangular (n : ℕ) : 2*(n+1).choose 2=n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tri_step]; nlinarith

private lemma locate (f : ℕ → ℕ) (zero : f 0=0) (unbounded : ∀ n, n≤f (n+1))
    (b : ℕ) (pos : 0<b) : ∃ n, f n<b ∧ b≤f (n+1) := by
  have ex : ∃ n, b≤f (n+1) := ⟨b,unbounded b⟩
  let n := Nat.find ex
  have top : b≤f (n+1) := Nat.find_spec ex
  refine ⟨n,?_,top⟩
  by_cases e : n=0
  · simpa [e,zero] using pos
  · by_contra! bad
    have pr : n-1<n := by omega
    have prev : b≤f (n-1+1) := by rwa [show n-1+1=n by omega]
    exact Nat.find_min ex pr prev

private lemma unique_between (k l u : ℕ) (left : Nat.nth Nat.Prime k≤l) (inner : l<Nat.nth Nat.Prime (k+1))
    (outer : Nat.nth Nat.Prime (k+1)≤u) (right : u<Nat.nth Nat.Prime (k+2)) :
    l<Nat.nth Nat.Prime (k+1) ∧ Nat.nth Nat.Prime (k+1)≤u ∧ ∀ q, Nat.Prime q → l<q → q≤u → q=Nat.nth Nat.Prime (k+1) := by
  refine ⟨inner,outer,?_⟩
  intro q qp ql qu
  let j := Nat.count Nat.Prime q
  have jq : Nat.nth Nat.Prime j=q := Nat.nth_count qp
  have kj : k<j := strict.lt_iff_lt.mp (by omega : Nat.nth Nat.Prime k<Nat.nth Nat.Prime j)
  have jk : j<k+2 := strict.lt_iff_lt.mp (by omega : Nat.nth Nat.Prime j<Nat.nth Nat.Prime (k+2))
  exact jq.symm.trans (congrArg (Nat.nth Nat.Prime) (by omega))

/-- Two long gaps isolate their central prime between triangular numbers. -/
theorem triangular_singleton (k : ℕ) (first : 2*Nat.nth Nat.Prime k≤(Nat.nth Nat.Prime (k+1)-Nat.nth Nat.Prime k)^2)
    (second : 2*Nat.nth Nat.Prime (k+1)≤(Nat.nth Nat.Prime (k+2)-Nat.nth Nat.Prime (k+1))^2) :
    ∃ n, (n+1).choose 2<Nat.nth Nat.Prime (k+1) ∧ Nat.nth Nat.Prime (k+1)≤(n+2).choose 2 ∧
      ∀ q, Nat.Prime q → (n+1).choose 2<q → q≤(n+2).choose 2 → q=Nat.nth Nat.Prime (k+1) := by
  obtain ⟨n,lo,hi⟩ := locate (fun m => (m+1).choose 2) rfl (fun m => by rw [tri_step]; omega)
    (Nat.nth Nat.Prime (k+1)) (Nat.prime_nth_prime _).pos
  have ht := twice_triangular n
  change Nat.nth Nat.Prime (k+1)≤(n+2).choose 2 at hi
  have hi' := hi
  rw [tri_step] at hi'
  have ab := advance k
  have bc := advance (k+1)
  refine ⟨n,unique_between _ _ _ ?_ lo hi ?_⟩
  · by_contra! too
    have sm : (Nat.nth Nat.Prime (k+1)-Nat.nth Nat.Prime k)≤n := by omega
    have sq := Nat.pow_le_pow_left sm 2
    nlinarith
  · rw [tri_step]
    by_contra! too
    have sm : (Nat.nth Nat.Prime (k+2)-Nat.nth Nat.Prime (k+1))≤n := by omega
    have sq := Nat.pow_le_pow_left sm 2
    nlinarith

/-- With the stronger threshold four, the central prime is alone between squares. -/
theorem square_singleton (k : ℕ) (first : 4*Nat.nth Nat.Prime k≤(Nat.nth Nat.Prime (k+1)-Nat.nth Nat.Prime k)^2)
    (second : 4*Nat.nth Nat.Prime (k+1)≤(Nat.nth Nat.Prime (k+2)-Nat.nth Nat.Prime (k+1))^2) :
    ∃ n, n^2<Nat.nth Nat.Prime (k+1) ∧ Nat.nth Nat.Prime (k+1)≤(n+1)^2 ∧
      ∀ q, Nat.Prime q → n^2<q → q≤(n+1)^2 → q=Nat.nth Nat.Prime (k+1) := by
  obtain ⟨n,lo,hi⟩ := locate (fun n => n^2) rfl (fun m => by nlinarith)
    (Nat.nth Nat.Prime (k+1)) (Nat.prime_nth_prime _).pos
  change n^2<Nat.nth Nat.Prime (k+1) at lo
  change Nat.nth Nat.Prime (k+1)≤(n+1)^2 at hi
  have expand : (n+1)^2=n^2+2*n+1 := by ring
  have ab := advance k
  have bc := advance (k+1)
  refine ⟨n,unique_between _ _ _ ?_ lo hi ?_⟩
  · by_contra! too
    have sm : (Nat.nth Nat.Prime (k+1)-Nat.nth Nat.Prime k)≤2*n := by omega
    have sq := Nat.pow_le_pow_left sm 2
    nlinarith
  · by_contra! too
    have sm : (Nat.nth Nat.Prime (k+2)-Nat.nth Nat.Prime (k+1))≤2*n := by omega
    have sq := Nat.pow_le_pow_left sm 2
    nlinarith

private theorem threshold (k : ℕ) :
    Nat.nth Nat.Prime (k+1)^2<Nat.nth Nat.Prime k*Nat.nth Nat.Prime (k+2) ↔
    (Nat.nth Nat.Prime (k+1)-Nat.nth Nat.Prime k)<(Nat.nth Nat.Prime (k+2)-Nat.nth Nat.Prime (k+1)) ∧ (Nat.nth Nat.Prime (k+1)-Nat.nth Nat.Prime k)^2<Nat.nth Nat.Prime k*((Nat.nth Nat.Prime (k+2)-Nat.nth Nat.Prime (k+1))-(Nat.nth Nat.Prime (k+1)-Nat.nth Nat.Prime k)) := by
  have ab := advance k
  have bc := advance (k+1)
  by_cases grew : (Nat.nth Nat.Prime (k+1)-Nat.nth Nat.Prime k)≤(Nat.nth Nat.Prime (k+2)-Nat.nth Nat.Prime (k+1))
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le grew
    have hd' : (Nat.nth Nat.Prime (k+2)-Nat.nth Nat.Prime (k+1))-(Nat.nth Nat.Prime (k+1)-Nat.nth Nat.Prime k)=d := by omega
    rw [hd']
    constructor
    · intro product
      have enough : (Nat.nth Nat.Prime (k+1)-Nat.nth Nat.Prime k)^2<Nat.nth Nat.Prime k*d := by nlinarith only [product,ab,bc,hd]
      have dn : d≠0 := by intro h; simp [h] at enough
      exact ⟨by omega,enough⟩
    · rintro ⟨_,enough⟩
      nlinarith only [enough,ab,bc,hd]
  · constructor
    · intro h
      have mul := Nat.mul_le_mul_left (Nat.nth Nat.Prime k) (by omega : (Nat.nth Nat.Prime (k+2)-Nat.nth Nat.Prime (k+1))≤(Nat.nth Nat.Prime (k+1)-Nat.nth Nat.Prime k))
      exfalso
      nlinarith only [mul,h,ab,bc,sq_nonneg ((Nat.nth Nat.Prime (k+1)-Nat.nth Nat.Prime k) : ℤ)]
    · rintro ⟨h,_⟩; omega

private lemma odd_prime (k : ℕ) (pos : 0<k) : Nat.nth Nat.Prime k%2=1 := by
  have tw : Nat.nth Nat.Prime 0=2 := Nat.nth_prime_zero_eq_two
  have gt := strict pos
  rcases (Nat.prime_nth_prime k).eq_two_or_odd with e|odd
  · change Nat.nth Nat.Prime k=2 at e; omega
  · exact odd

/-- Exceptional rising gaps necessarily cross triangular boundaries on both sides. -/
theorem exceptional_triangular (k : ℕ) (kpos : 0<k) (grow : (Nat.nth Nat.Prime (k+1)-Nat.nth Nat.Prime k)<(Nat.nth Nat.Prime (k+2)-Nat.nth Nat.Prime (k+1)))
    (failed : Nat.nth Nat.Prime k*Nat.nth Nat.Prime (k+2)≤Nat.nth Nat.Prime (k+1)^2) :
    ∃ n, (n+1).choose 2<Nat.nth Nat.Prime (k+1) ∧ Nat.nth Nat.Prime (k+1)≤(n+2).choose 2 ∧
      ∀ q, Nat.Prime q → (n+1).choose 2<q → q≤(n+2).choose 2 → q=Nat.nth Nat.Prime (k+1) := by
  have a := odd_prime k kpos
  have b := odd_prime (k+1) (by omega)
  have c := odd_prime (k+2) (by omega)
  have ab := advance k
  have bc := advance (k+1)
  have d : (Nat.nth Nat.Prime (k+1)-Nat.nth Nat.Prime k)+2≤(Nat.nth Nat.Prime (k+2)-Nat.nth Nat.Prime (k+1)) := by omega
  have missing : Nat.nth Nat.Prime k*((Nat.nth Nat.Prime (k+2)-Nat.nth Nat.Prime (k+1))-(Nat.nth Nat.Prime (k+1)-Nat.nth Nat.Prime k))≤(Nat.nth Nat.Prime (k+1)-Nat.nth Nat.Prime k)^2 := by
    by_contra! good
    exact (Nat.not_lt_of_ge failed) ((threshold k).2 ⟨grow,good⟩)
  have first : 2*Nat.nth Nat.Prime k≤(Nat.nth Nat.Prime (k+1)-Nat.nth Nat.Prime k)^2 := by
    have m := Nat.mul_le_mul_left (Nat.nth Nat.Prime k) (by omega : 2≤(Nat.nth Nat.Prime (k+2)-Nat.nth Nat.Prime (k+1))-(Nat.nth Nat.Prime (k+1)-Nat.nth Nat.Prime k))
    nlinarith
  have sq := Nat.pow_le_pow_left d 2
  exact triangular_singleton k first (by nlinarith)


/-- Among triples whose middle prime is at most X, at most sqrt(2X)+1
indices can violate the proposed converse, independently of H1 and H2. -/
theorem exceptional_count (A : Finset ℕ) (X : ℕ)
    (bad : ∀ k∈A, 0<(k:ℕ) ∧
      Nat.nth Nat.Prime (k+1)-Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k+2)-Nat.nth Nat.Prime (k+1) ∧
      Nat.nth Nat.Prime k*Nat.nth Nat.Prime (k+2)≤Nat.nth Nat.Prime (k+1)^2)
    (cutoff : ∀ k∈A, Nat.nth Nat.Prime (k+1)≤X) :
    A.card≤Nat.sqrt (2*X)+1 := by
  classical
  let bucket (k : ℕ) := if h : k∈A then Classical.choose
    (exceptional_triangular k (bad k h).1 (bad k h).2.1 (bad k h).2.2) else 0
  have props (k) (h : k∈A) :
      (bucket k+1).choose 2<Nat.nth Nat.Prime (k+1) ∧
      Nat.nth Nat.Prime (k+1)≤(bucket k+2).choose 2 ∧
      ∀ q, Nat.Prime q → (bucket k+1).choose 2<q → q≤(bucket k+2).choose 2 →
        q=Nat.nth Nat.Prime (k+1) := by
    simpa [bucket,h] using Classical.choose_spec (exceptional_triangular k (bad k h).1 (bad k h).2.1 (bad k h).2.2)
  have into : Set.MapsTo bucket (A:Set ℕ) (Finset.range (Nat.sqrt (2*X)+1) : Set ℕ) := by
    intro k hk
    have h := (props k hk).1
    have upper := cutoff k hk
    have tri := twice_triangular (bucket k)
    have sq : bucket k^2≤2*X := by nlinarith
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt'.2 sq))
  have inj : Set.InjOn bucket (A:Set ℕ) := by
    intro k hk j hj eq
    obtain ⟨l,u,_⟩ := props j hj
    rw [←eq] at l u
    have same := (props k hk).2.2 (Nat.nth Nat.Prime (j+1)) (Nat.prime_nth_prime _) l u
    have idx := strict.injective same
    omega
  simpa using Finset.card_le_card_of_injOn bucket into inj

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a063535.main := by
  intro h1 h2
  ext q
  constructor
  · rintro ⟨k,rfl,h⟩
    change Nat.nth Nat.Prime (k+1)^2<Nat.nth Nat.Prime k*Nat.nth Nat.Prime (k+2) at h
    change ∃ j, Nat.nth Nat.Prime k=Nat.nth Nat.Prime j ∧ (0:ℤ)<(Nat.nth Nat.Prime (j+2):ℤ)-2*(Nat.nth Nat.Prime (j+1):ℤ)+Nat.nth Nat.Prime j
    have g := ((threshold k).1 h).1
    have ab := advance k
    have bc := advance (k+1)
    exact ⟨k,rfl,by omega⟩
  · rintro ⟨k,rfl,h⟩
    change (0:ℤ)<(Nat.nth Nat.Prime (k+2):ℤ)-2*(Nat.nth Nat.Prime (k+1):ℤ)+Nat.nth Nat.Prime k at h
    refine ⟨k,rfl,?_⟩
    by_cases zero : k=0
    · subst k
      norm_num [Nat.nth_prime_zero_eq_two,Nat.nth_prime_one_eq_three,Nat.nth_prime_two_eq_five]
    have ab := advance k
    have bc := advance (k+1)
    have grow : (Nat.nth Nat.Prime (k+1)-Nat.nth Nat.Prime k)<(Nat.nth Nat.Prime (k+2)-Nat.nth Nat.Prime (k+1)) := by omega
    by_contra! failed
    have notEnough : Nat.nth Nat.Prime k*((Nat.nth Nat.Prime (k+2)-Nat.nth Nat.Prime (k+1))-(Nat.nth Nat.Prime (k+1)-Nat.nth Nat.Prime k))≤(Nat.nth Nat.Prime (k+1)-Nat.nth Nat.Prime k)^2 := by
      by_contra! good
      exact Nat.not_lt_of_ge failed ((threshold k).2 ⟨grow,good⟩)
    by_cases two : (Nat.nth Nat.Prime (k+2)-Nat.nth Nat.Prime (k+1))=(Nat.nth Nat.Prime (k+1)-Nat.nth Nat.Prime k)+2
    · obtain ⟨n,hn⟩ := exceptional_triangular k (by omega) grow failed
      have yes := h1 k n hn two
      rw [show (Nat.nth Nat.Prime (k+2)-Nat.nth Nat.Prime (k+1))-(Nat.nth Nat.Prime (k+1)-Nat.nth Nat.Prime k)=2 by omega] at notEnough
      nlinarith
    · have a := odd_prime k (by omega)
      have b := odd_prime (k+1) (by omega)
      have c := odd_prime (k+2) (by omega)
      have bigger : (Nat.nth Nat.Prime (k+1)-Nat.nth Nat.Prime k)+4≤(Nat.nth Nat.Prime (k+2)-Nat.nth Nat.Prime (k+1)) := by omega
      have prod := Nat.mul_le_mul_left (Nat.nth Nat.Prime k) (by omega : 4≤(Nat.nth Nat.Prime (k+2)-Nat.nth Nat.Prime (k+1))-(Nat.nth Nat.Prime (k+1)-Nat.nth Nat.Prime k))
      have first : 4*Nat.nth Nat.Prime k≤(Nat.nth Nat.Prime (k+1)-Nat.nth Nat.Prime k)^2 := by nlinarith
      have sq := Nat.pow_le_pow_left bigger 2
      obtain ⟨n,hn⟩ := square_singleton k first (by nlinarith)
      exact Nat.not_lt_of_ge notEnough (h2 k n hn bigger)

end OMA.R_oeis_a063535_R3
