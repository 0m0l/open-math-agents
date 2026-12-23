import OMAStatements.S_oeis_a399306

/-! Every Lucas-odd integer belongs to A094350. The central binomial product
  is nonsquare when its rational square class lies strictly between consecutive
  squares. The conjugate of the golden ratio locates this maximum for each
  permitted terminal pattern of the Lucas representation. -/

namespace LucasMax
open OMA.S_oeis_a399306

def B (d x : ℕ) : ℕ := (x+d).choose d
def C (n d : ℕ) : ℕ := B d ((n-d)/2) * B d ((n-d+1)/2)

lemma bpos (d x : ℕ) : 0 < B d x := Nat.choose_pos (by omega)

lemma side (d x : ℕ) : B d (x+1)*(x+1) = B d x*(x+d+1) := by
  have h := Nat.choose_mul_succ_eq (x+d) d
  simpa only [B,show x+1+d=x+d+1 by omega,show x+d+1-d=x+1 by omega] using h.symm

lemma height (d x : ℕ) : B (d+1) x*(d+1) = B d x*(x+d+1) := by
  unfold B
  have h := Nat.add_one_mul_choose_eq (x+d) d
  simpa only [Nat.add_assoc,Nat.mul_comm] using h.symm

lemma diagonal (d x : ℕ) : B (d+1) x*(d+1) = B d (x+1)*(x+1) := by
  rw [height,side]

lemma move (d a b : ℕ) (h : a ≤ b) : B d a*B d (b+1) ≤ B d (a+1)*B d b := by
  apply Nat.le_of_mul_le_mul_right (c := (a+1)*(b+1))
  · calc
      B d a * B d (b+1) * ((a+1)*(b+1)) =
        B d a * (B d (b+1)*(b+1)) * (a+1) := by ring
      _ = B d a * B d b * ((b+d+1)*(a+1)) := by rw [side]; ring
      _ ≤ B d a * B d b * ((a+d+1)*(b+1)) := by
        gcongr 1
        nlinarith [Nat.mul_le_mul_left d h]
      _ = B d (a+1)*B d b*((a+1)*(b+1)) := by
        have h := side d a
        calc
          _ = (B d a * (a+d+1))*B d b*(b+1) := by ring
          _ = _ := by rw [← h];ring
  · positivity

lemma balance_sorted (d a b : ℕ) (h : a ≤ b) :
    B d a*B d b ≤ B d ((a+b)/2)*B d ((a+b+1)/2) := by
  induction b generalizing a with
  | zero =>
    have : a=0 := by omega
    subst a;simp
  | succ b ih =>
    by_cases ab : b ≤ a
    · rw [show (a+(b+1))/2=a by omega,show (a+(b+1)+1)/2=b+1 by omega]
    · have step := move d a b (by omega)
      have next := ih (a+1) (by omega)
      rw [show a+1+b=a+(b+1) by omega] at next
      exact step.trans next

lemma balanced (d a b : ℕ) :
    B d a*B d b ≤ B d ((a+b)/2)*B d ((a+b+1)/2) := by
  rcases le_total a b with h|h
  · exact balance_sorted d a b h
  · simpa only [Nat.add_comm b a,Nat.mul_comm (B d b) (B d a)] using balance_sorted d b a h

lemma term (n i j : ℕ) (hji : j ≤ i) (hin : i ≤ n) :
    i.choose j * (n-j).choose (n-i) = B (i-j) j * B (i-j) (n-i) := by
  unfold B
  rw [show j+(i-j)=i by omega,show n-i+(i-j)=n-j by omega]
  rw [Nat.choose_symm_of_eq_add (n:=i) (a:=j) (b:=i-j) (by omega),
      Nat.choose_symm_of_eq_add (n:=n-j) (a:=n-i) (b:=i-j) (by omega)]

lemma maximal {n d : ℕ} (hd : d ≤ n) (hm : ∀ k ≤ n, C n k ≤ C n d) :
    M n = C n d := by
  apply le_antisymm
  · apply Finset.sup_le
    intro ij hij
    rcases ij with ⟨i,j⟩
    simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hij
    obtain ⟨⟨hi,hj⟩,hji⟩ := hij
    rw [term n i j hji (by omega)]
    apply le_trans (balanced _ _ _)
    unfold C at hm
    simpa only [C,show j+(n-i)=n-(i-j) by omega] using hm (i-j) (by omega)
  · let j := (n-d)/2
    let i := j+d
    have hj : j ≤ i := by dsimp [i];omega
    have hi : i ≤ n := by dsimp [i,j];omega
    have mem : (i,j) ∈ (((Finset.range (n+1)) ×ˢ (Finset.range (n+1))).filter
      fun p : ℕ × ℕ => p.2 ≤ p.1) := by
      simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range];exact ⟨⟨by omega,by omega⟩,hj⟩
    have le := Finset.le_sup (f := fun p : ℕ × ℕ => p.1.choose p.2 * (n-p.2).choose (n-p.1)) mem
    change i.choose j*(n-j).choose (n-i) ≤ M n at le
    rw [term n i j hj hi,show i-j=d by dsimp [i];omega,
      show n-i=(n-d+1)/2 by dsimp [i,j];omega] at le
    exact le

end LucasMax

namespace LucasMax

def E (n k : ℕ) := k+1-(n-k)%2
def threshold (n k : ℕ) := 4*(k+1)^2+(E n k)^2

lemma threshold_mono (n : ℕ) : Monotone (threshold n) := by
  apply monotone_nat_of_le_succ
  intro k
  unfold threshold
  have h : E n k ≤ E n (k+1) := by unfold E;omega
  gcongr ; omega

lemma ratio_odd (d x : ℕ) :
    (B (d+1) x*B (d+1) x)*(d+1)^2 =
      (B d x*B d (x+1))*((x+1)*(x+d+1)) := by
  calc
    _ = (B (d+1) x*(d+1))*(B (d+1) x*(d+1)) := by ring
    _ = _ := by nth_rw 1 [height];rw [diagonal];ring

lemma ratio_even (d x : ℕ) :
    (B (d+1) x*B (d+1) (x+1))*(d+1)^2 =
      (B d (x+1)*B d (x+1))*((x+1)*(x+d+2)) := by
  calc
    _ = (B (d+1) x*(d+1))*(B (d+1) (x+1)*(d+1)) := by ring
    _ = _ := by rw [diagonal,height];ring

lemma step_eq {n k : ℕ} (hk : k<n) :
    C n (k+1)*(4*(k+1)^2)+C n k*(E n k)^2 = C n k*(n+1)^2 := by
  by_cases parity : (n-k)%2=1
  · let x := (n-k)/2
    have hx : n=k+2*x+1 := by dsimp [x];omega
    have ca : C n k=B k x * B k (x+1) := by
      unfold C;congr 2 ; omega
    have cb : C n (k+1)=B (k+1) x * B (k+1) x := by
      unfold C;congr 2 <;> omega
    have e : E n k=k := by unfold E;omega
    rw [ca,cb,e,hx]
    have h := ratio_odd k x
    linear_combination (norm := ring_nf) 4 * h
  · let x := (n-k-1)/2
    have hx : n=k+2*(x+1) := by dsimp [x];omega
    have ca : C n k=B k (x+1)*B k (x+1) := by
      unfold C;congr 2 <;> omega
    have cb : C n (k+1)=B (k+1) x*B (k+1) (x+1) := by
      unfold C;congr 2 ; omega
    have e : E n k=k+1 := by unfold E;omega
    rw [ca,cb,e,hx]
    have h := ratio_even k x
    linear_combination (norm := ring_nf) 4 * h

lemma rise {n k : ℕ} (hk : k<n) (h : threshold n k ≤ (n+1)^2) : C n k ≤ C n (k+1) := by
  have bound := Nat.mul_le_mul_left (C n k) h
  rw [threshold,Nat.mul_add,← step_eq hk] at bound
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_right bound) (by positivity)

lemma fall {n k : ℕ} (hk : k<n) (h : (n+1)^2 ≤ threshold n k) : C n (k+1) ≤ C n k := by
  have bound := Nat.mul_le_mul_left (C n k) h
  rw [threshold,Nat.mul_add,← step_eq hk] at bound
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_right bound) (by positivity)

lemma chain {α : Type*} [Preorder α] {f : ℕ → α} {a b : ℕ} (h : a≤b)
    (step : ∀ i, a ≤ i → i<b → f i ≤ f (i+1)) : f a ≤ f b := by
  induction b with
  | zero => simp [show a=0 by omega]
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le h with e|l
    · rw [e]
    · exact (ih (by omega) (fun i hi lt => step i hi (by omega))).trans (step b (by omega) (by omega))

lemma peak {n d r : ℕ} (hd : 0<d) (hr : 0<r) (hn : n+1=2*r+d)
    (left : d^2<r*(r+d)) (right : r*(r+d)<(d+1)^2) :
    OMA.S_oeis_a399306.M n = C n d := by
  apply maximal (by omega)
  intro k hk
  rcases le_total k d with kd|dk
  · apply chain kd
    intro i hi id
    apply rise (by omega)
    apply (threshold_mono n (show i≤d-1 by omega)).trans
    have e : E n (d-1)=d := by unfold E;omega
    rw [threshold,e,show d-1+1=d by omega,hn]
    nlinarith
  · apply @chain (OrderDual ℕ) _ (C n) d k dk
    intro i di ik
    apply fall (by omega)
    apply le_trans _ (threshold_mono n di)
    have e : E n d=d := by unfold E;omega
    rw [threshold,e,hn]
    nlinarith

end LucasMax

namespace LucasMax

lemma square_transfer {r d b c z : ℕ} (hb : 0<b) (eqn : c*r=b*(r+d))
    (square : b*c=z*z) : IsSquare (r*(r+d)) := by
  have cross : (r*z)*(r*z) = (r*(r+d))*(b*b) := by
    calc
      _ = r*r*(z*z) := by ring
      _ = r*b*(c*r) := by rw [← square];ring
      _ = _ := by rw [eqn];ring
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨((r*z:ℕ):ℚ)/b,?_⟩
  rw [div_mul_div_comm]
  apply (eq_div_iff (by positivity)).mpr
  exact_mod_cast cross.symm

lemma central_nonsquare {n d r : ℕ} (hr : 0<r) (hn : n+1=2*r+d)
    (lo : d^2<r*(r+d)) (hi : r*(r+d)<(d+1)^2) : ¬ IsSquare (C n d) := by
  rintro ⟨z,hz⟩
  change B d ((n-d)/2)*B d ((n-d+1)/2)=z*z at hz
  rw [show (n-d)/2=r-1 by omega,show (n-d+1)/2=r by omega] at hz
  have eqn := side d (r-1)
  rw [show r-1+1=r by omega,show r-1+d+1=r+d by omega] at eqn
  obtain ⟨y,hy⟩ := square_transfer (bpos _ _) eqn hz
  rcases le_or_gt y d with yd|dy
  · have := Nat.mul_le_mul yd yd
    nlinarith
  · have := Nat.mul_le_mul (show d+1≤y by omega) (show d+1≤y by omega)
    nlinarith

end LucasMax

namespace LucasDigits
open OMA.S_oeis_a399306 Real Finset

lemma binet : ∀ i : ℕ, (lucas i:ℝ)-Real.sqrt 5*Nat.fib i=2*Real.goldenConj^i
  | 0 => by norm_num [lucas]
  | 1 => by norm_num [lucas,Real.goldenConj];ring
  | i+2 => by
    rw [lucas,Nat.fib_add_two,Nat.cast_add,Nat.cast_add,pow_add,Real.goldenConj_sq]
    nlinarith only [binet i,binet (i+1),show Real.goldenConj^(i+1)=Real.goldenConj^i*Real.goldenConj by ring]

lemma par : ∀ i : ℕ, lucas i%2=Nat.fib i%2
  | 0 => by decide
  | 1 => by decide
  | i+2 => by
    rw [lucas,Nat.fib_add_two]
    have h := par i
    have g := par (i+1)
    omega

/-- Evaluation of a finite string of selected Lucas positions at the
negative golden conjugate, measuring exponents from its first position. -/
noncomputable def tail (S : Finset ℕ) (m l : ℕ) : ℝ :=
  ∑ i ∈ range l, if m+i ∈ S then Real.goldenConj^i else 0

lemma peel (S : Finset ℕ) (m l : ℕ) :
    tail S m (l+1)=(if m ∈ S then 1 else 0)+Real.goldenConj*tail S (m+1) l := by
  unfold tail
  rw [sum_range_succ',mul_sum]
  simp only [Nat.add_zero,pow_zero]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show m+(i+1)=m+1+i by omega,pow_succ]
  split <;> simp_all [mul_comm]

lemma tail_bounds (S : Finset ℕ) (m l : ℕ) :
    -1 < tail S m l ∧ tail S m l < Real.goldenRatio := by
  induction l generalizing m with
  | zero =>
    simp only [tail,range_zero,sum_empty]
    exact ⟨by norm_num,Real.goldenRatio_pos⟩
  | succ l ih =>
    rw [peel]
    obtain ⟨lower,upper⟩ := ih (m+1)
    have lo := mul_lt_mul_of_neg_left upper Real.goldenConj_neg
    have hi := mul_lt_mul_of_neg_left lower Real.goldenConj_neg
    rw [Real.goldenConj_mul_goldenRatio] at lo
    have sum := Real.goldenRatio_add_goldenConj
    split <;> constructor <;> linarith

lemma window (S : Finset ℕ) (L : ℕ) (bound : ∀ i ∈ S, i<L) :
    tail S 0 L = ∑ i ∈ S, Real.goldenConj^i := by
  unfold tail
  simp only [Nat.zero_add,← Finset.sum_filter]
  congr 1
  ext i
  simp only [mem_filter,mem_range]
  exact ⟨fun h => h.2,fun h => ⟨bound i h,h⟩⟩

lemma coordinate {n : ℕ} {S : Finset ℕ} (h : ∑ i ∈ S, lucas i=n) :
    (n:ℝ)-Real.sqrt 5*(∑ i ∈ S,Nat.fib i : ℕ)=2*(∑ i ∈ S,Real.goldenConj^i) := by
  rw [← h,Nat.cast_sum,Nat.cast_sum,mul_sum,← sum_sub_distrib,mul_sum]
  exact sum_congr rfl (fun i _ => binet i)

lemma sum_par (S : Finset ℕ) : (∑ i ∈ S,lucas i)%2=(∑ i ∈ S,Nat.fib i)%2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    simp only [sum_insert ha]
    have h := par a
    omega

end LucasDigits

namespace LucasDigits
open OMA.S_oeis_a399306 Real Finset

lemma roots : 2 < Real.sqrt 5 ∧ Real.sqrt 5 < 9/4 := by
  have sq := Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)
  constructor <;> nlinarith [Real.sqrt_nonneg (5:ℝ)]

lemma conj3 : Real.goldenConj^3=2*Real.goldenConj+1 := by
  rw [pow_succ,Real.goldenConj_sq]
  nlinarith [Real.goldenConj_sq]
lemma conj4 : Real.goldenConj^4=3*Real.goldenConj+2 := by
  rw [pow_succ,conj3];nlinarith [Real.goldenConj_sq]
lemma conj5 : Real.goldenConj^5=5*Real.goldenConj+3 := by
  rw [pow_succ,conj4];nlinarith [Real.goldenConj_sq]
lemma conj_value : 2*Real.goldenConj=1-Real.sqrt 5 := by rw [Real.goldenConj];ring

lemma suffix_one {S : Finset ℕ} (z : 0∈S) (o : 1∉S) (t : 2∉S) :
    0 < 1+2*(∑ i ∈ S,Real.goldenConj^i)-Real.sqrt 5 ∧
    1+2*(∑ i ∈ S,Real.goldenConj^i)-Real.sqrt 5 < 7/4 := by
  obtain ⟨L,hL⟩ : ∃ L, ∀ i∈S, i<L := ⟨S.sup id+1,fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f:=id) hi)⟩
  have full := window S (L+3) (fun i hi => (hL i hi).trans_le (by omega))
  have e : (∑ i ∈ S,Real.goldenConj^i)=1+Real.goldenConj^3*tail S 3 L := by
    rw [← full]
    simp only [show L+3=L+1+1+1 by omega,peel]
    norm_num [z,o,t] ; ring
  rw [e]
  obtain ⟨lo,hi⟩ := tail_bounds S 3 L
  have sg : Real.goldenConj^3<0 := Odd.pow_neg (by decide : Odd 3) Real.goldenConj_neg
  have l := mul_lt_mul_of_neg_left hi sg
  have u := mul_lt_mul_of_neg_left lo sg
  have g : Real.goldenConj^3*Real.goldenRatio= -(Real.goldenConj^2) := by
    calc
      _ = Real.goldenConj^2*(Real.goldenConj*Real.goldenRatio) := by ring
      _ = _ := by rw [Real.goldenConj_mul_goldenRatio];ring
  rw [g,Real.goldenConj_sq] at l
  have h3 := conj3
  constructor <;> linarith [conj_value,roots.2]

lemma suffix_1010 {S : Finset ℕ} (z : 0∉S) (o : 1∈S) (t : 2∉S) (th : 3∈S) (f : 4∉S) :
    0 < 1+2*(∑ i ∈ S,Real.goldenConj^i)+Real.sqrt 5 ∧
    1+2*(∑ i ∈ S,Real.goldenConj^i)+Real.sqrt 5 < 7/4 := by
  obtain ⟨L,hL⟩ : ∃ L, ∀ i∈S, i<L := ⟨S.sup id+1,fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f:=id) hi)⟩
  have full := window S (L+5) (fun i hi => (hL i hi).trans_le (by omega))
  have e : (∑ i ∈ S,Real.goldenConj^i)=Real.goldenConj+Real.goldenConj^3+Real.goldenConj^5*tail S 5 L := by
    rw [← full]
    simp only [show L+5=L+1+1+1+1+1 by omega,peel]
    norm_num [z,o,t,th,f] ; ring
  rw [e]
  obtain ⟨lo,hi⟩ := tail_bounds S 5 L
  have sg : Real.goldenConj^5<0 := Odd.pow_neg (by decide : Odd 5) Real.goldenConj_neg
  have l := mul_lt_mul_of_neg_left hi sg
  have u := mul_lt_mul_of_neg_left lo sg
  have g : Real.goldenConj^5*Real.goldenRatio= -(Real.goldenConj^4) := by
    calc
      _ = Real.goldenConj^4*(Real.goldenConj*Real.goldenRatio) := by ring
      _ = _ := by rw [Real.goldenConj_mul_goldenRatio];ring
  rw [g,conj4] at l
  have h5 := conj5
  have h3 := conj3
  constructor <;> linarith [conj_value,roots.1,roots.2]

lemma locate {n : ℕ} (mem : InA399306 n) :
    ∃ d : ℕ, 0<d ∧ (n-d)%2=1 ∧ d≤n ∧
      0<(n:ℝ)+1-Real.sqrt 5*d ∧ (n:ℝ)+1-Real.sqrt 5*d<7/4 := by
  obtain ⟨S,⟨sum,adj,forbid⟩,suffix⟩ := mem
  let f := ∑ i ∈ S,Nat.fib i
  have formula := coordinate sum
  change (n:ℝ)-Real.sqrt 5*f=_ at formula
  have mod : n%2=f%2 := by rw [← sum];exact sum_par S
  have gen (d : ℕ) (hd : 0<d) (opp : d%2≠n%2)
      (l : 0<(n:ℝ)+1-Real.sqrt 5*d) (u : (n:ℝ)+1-Real.sqrt 5*d<7/4) :
      d≤n ∧ (n-d)%2=1 := by
    have coeff := mul_le_mul_of_nonneg_right roots.1.le (Nat.cast_nonneg d)
    have hh : (2:ℝ)*d < n+1 := by linarith
    have h : 2*d<n+1 := by exact_mod_cast hh
    omega
  rcases suffix with z|⟨th,t,o,z⟩
  · have bounds := suffix_one z (adj 0 z) (fun t => forbid ⟨z,t⟩)
    have l : 0<(n:ℝ)+1-Real.sqrt 5*(f+1 : ℕ) := by push_cast;linarith [bounds.1]
    have u : (n:ℝ)+1-Real.sqrt 5*(f+1 : ℕ)<7/4 := by push_cast;linarith [bounds.2]
    have x := gen (f+1) (by omega) (by omega) l u
    exact ⟨f+1,by omega,x.2,x.1,l,u⟩
  · have bounds := suffix_1010 z o t th (adj 3 th)
    have f2 : 2≤f := by
      have h := Finset.single_le_sum (f:=Nat.fib) (fun i _ => Nat.zero_le _) th
      exact (show 2≤Nat.fib 3 by decide).trans h
    have eq : ((f-1:ℕ):ℝ)=(f:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤f)];simp
    have l : 0<(n:ℝ)+1-Real.sqrt 5*(f-1 : ℕ) := by rw [eq];linarith [bounds.1]
    have u : (n:ℝ)+1-Real.sqrt 5*(f-1 : ℕ)<7/4 := by rw [eq];linarith [bounds.2]
    have x := gen (f-1) (by omega) (by omega) l u
    exact ⟨f-1,by omega,x.2,x.1,l,u⟩

end LucasDigits

open OMA.S_oeis_a399306 in
theorem OMA.solution : type_of% @OMA.S_oeis_a399306.main := by
  intro n hn
  obtain ⟨d,hd,odd,dn,lo,hi⟩ := LucasDigits.locate hn
  let r := (n-d+1)/2
  have e : n+1=2*r+d := by dsimp [r];omega
  have hr : 0<r := by omega
  have e' : (n:ℝ)+1=2*(r:ℝ)+d := by exact_mod_cast e
  have root := Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)
  have lo' : Real.sqrt 5*d < (n:ℝ)+1 := by linarith
  have a := pow_lt_pow_left₀ lo' (by positivity) (by decide : 2≠0)
  have sq : (Real.sqrt 5 * (d:ℝ))^2=5*(d:ℝ)^2 := by rw [mul_pow,root]
  rw [sq,e'] at a
  have left : d^2<r*(r+d) := by exact_mod_cast (show (d:ℝ)^2<(r:ℝ)*(r+d) by nlinarith)
  have hi' : (n:ℝ)+1<Real.sqrt 5*d+7/4 := by linarith
  have b := pow_lt_pow_left₀ hi' (by positivity) (by decide : 2≠0)
  have z : (Real.sqrt 5*(d:ℝ)+7/4)^2 =
      5*(d:ℝ)^2+7/2*(Real.sqrt 5*d)+(7/4:ℝ)^2 := by
    rw [add_sq,sq];ring
  rw [z,e'] at b
  have upper := mul_le_mul_of_nonneg_right LucasDigits.roots.2.le (Nat.cast_nonneg d)
  have right : r*(r+d)<(d+1)^2 := by
    exact_mod_cast (show (r:ℝ)*(r+d)<((d:ℝ)+1)^2 by nlinarith)
  rw [LucasMax.peak hd hr e left right]
  exact LucasMax.central_nonsquare hr e left right
