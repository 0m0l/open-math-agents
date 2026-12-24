import OMAStatements.S_oeis_a230107

-- Reduction oeis-a230107.R2 of A230107: Define a sequence by b(1)=n, b(k+1)=b(k)+(sum of digits of b(k)); a(n) is the number of steps needed to reach a term in A004207, o
-- Credit: @treybeathard-jpg
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a230107_R2
open OMA.S_oeis_a230107 Finset

/-!
# A230107 via histories before a decimal crossing

Take the nines complement D of a position below a block boundary. A jump
with digit-sum bias c becomes the decreasing move D ↦ step D − 10*c.
A final jump that exits at offset u satisfies step D + u + 1 = 10*c.
Instead of following the paths forward after the crossing, ask which
offsets even admit h earlier positions in this reversed coordinate.
The test is finite since p i ≤ 10*c*(h+1-i) for 0 ≤ i ≤ h.

The induction in gate formalizes the biased transfer of desk note 2409876.
See also notes 2462106 and 2462231 for the edge test and the obstruction to
using equal clocks. The basic mod-nine and positivity lemmas are adapted
from reductions/oeis-a230107.R1.H2.R1.lean in this repository.
The new condition asks for one surviving offset per class. Proving it at
unbounded scales is open. No bound on a common forward clock is assumed.
-/


private theorem dpeel (x : ℕ) :
    (Nat.digits 10 x).sum = x % 10 + (Nat.digits 10 (x / 10)).sum := by
  by_cases h : x = 0
  · simp [h]
  · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h, List.sum_cons]

private theorem dpart (P k x : ℕ) (hd : 10^k ∣ P) (hx : x < 10^k) :
    (Nat.digits 10 (P+x)).sum = (Nat.digits 10 P).sum + (Nat.digits 10 x).sum := by
  induction k generalizing P x with
  | zero =>
    rw [pow_zero] at hx
    simp [show x = 0 by omega]
  | succ k ih =>
    rw [pow_succ] at hx
    obtain ⟨a,ha⟩ := hd
    have part : P = 10 * (10^k * a) := by
      rw [ha,pow_succ',Nat.mul_assoc]
    have div : 10^k ∣ P / 10 := ⟨a,by omega⟩
    have rem : (P+x) % 10 = x % 10 := by omega
    have quo : (P+x) / 10 = P / 10 + x / 10 := by omega
    rw [dpeel (P+x),dpeel P,dpeel x,rem,quo,ih (P/10) (x/10) div (by omega)]
    omega

private theorem dcap (k x : ℕ) (hx : x < 10^k) :
    (Nat.digits 10 x).sum ≤ 9*k := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero] at hx
    simp [show x = 0 by omega]
  | succ k ih =>
    rw [pow_succ] at hx
    have := ih (x/10) (by omega)
    rw [dpeel x]
    omega

private theorem donePow (k : ℕ) : (Nat.digits 10 (10^k)).sum = 1 := by
  induction k with
  | zero =>
    rw [pow_zero,dpeel 1,show 1 / 10 = (0 : ℕ) by decide]
    simp
  | succ k ih =>
    rw [pow_succ,dpeel (10^k*10),show 10^k*10 % 10 = 0 by omega,
        show 10^k*10 / 10 = 10^k by omega,ih,Nat.zero_add]


private lemma digits_sum_mod_nine (x : ℕ) : (Nat.digits 10 x).sum % 9 = x % 9 := by
  induction x using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn]
    · rw [Nat.digits_eq_cons_digits_div (by norm_num) hn, List.sum_cons]
      have hdiv : n / 10 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by norm_num)
      have h := ih (n / 10) hdiv
      omega

private lemma step_mod_nine (x : ℕ) : step x % 9 = (2 * x) % 9 := by
  unfold step
  have h := digits_sum_mod_nine x
  omega

private lemma step_gt {x : ℕ} (hx : 0 < x) : x < step x := by
  unfold step
  have hne : Nat.digits 10 x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt hx)
  have hlast : (Nat.digits 10 x).getLast hne ≠ 0 := Nat.getLast_digit_ne_zero 10 (Nat.ne_of_gt hx)
  have hmem : (Nat.digits 10 x).getLast hne ∈ Nat.digits 10 x := List.getLast_mem hne
  have hpos : 0 < (Nat.digits 10 x).sum :=
    lt_of_lt_of_le (Nat.pos_of_ne_zero hlast) (List.single_le_sum (fun _ _ => Nat.zero_le _) _ hmem)
  omega


/- Cross a decimal boundary from inside a block of prefix digit sum c.
Before reaching the boundary every step is at most c + 9*k. -/
private theorem crossBlock (P c k x : ℕ) (hd : 10^k ∣ P)
    (hs : (Nat.digits 10 P).sum = c) (hx : x ≤ 10^k) (hp : 0 < P+x) :
    ∃ i y : ℕ, step^[i] (P+x) = P+10^k+y ∧ y < c+1+9*k := by
  revert hx hp
  induction x using (measure (fun x : ℕ => 10^k-x)).wf.induction with
  | h x ih =>
    intro hx hp
    rcases hx.eq_or_lt with eq | lt
    · exact ⟨0,0,by rw [Function.iterate_zero_apply,eq,Nat.add_zero],by omega⟩
    let y := x + (c + (Nat.digits 10 x).sum)
    have nextEq : step (P+x) = P+y := by
      unfold step y
      rw [dpart P k x hd lt,hs,Nat.add_assoc]
    have grows := step_gt hp
    rw [nextEq] at grows
    by_cases hy : y ≤ 10^k
    · obtain ⟨i,z,eq,bound⟩ :=
        ih y (show 10^k-y < 10^k-x by omega) hy (by omega)
      refine ⟨i+1,z,?_,bound⟩
      rw [Function.iterate_succ_apply,nextEq,eq]
    · have cap := dcap k x lt
      refine ⟨1,y-10^k,?_,?_⟩
      · rw [Function.iterate_one,nextEq]
        omega
      · unfold y
        omega

/- Each appended power raises the prefix sum by one. Its decimal
block is wide enough to receive the entire previous overshoot. -/
private theorem gate (c k : ℕ) (hc : 0 < c) (hck : c ≤ k) (hk : 4 ≤ k) :
    ∃ P : ℕ, 10^k ∣ P ∧ (Nat.digits 10 P).sum = c ∧
      ∀ n : ℕ, 0 < n → n ≤ 10^((fun z : ℕ => 10^(z-1))^[c-1] k) →
        ∃ i x : ℕ, step^[i] n = P + x ∧ x < c + 9*k := by
  induction c generalizing k with
  | zero => omega
  | succ c ih =>
    by_cases base : c = 0
    · subst c
      refine ⟨10^k,dvd_refl _,donePow k,?_⟩
      intro n hn bound
      change n ≤ 10^k at bound
      simpa only [Nat.zero_add] using
        crossBlock 0 0 k n (dvd_zero _) (by simp) bound (by omega)
    let K := 10^(k-1)
    have growth (z : ℕ) : z+3 ≤ 10^(z+1) := by
      induction z with
      | zero => decide
      | succ z prev =>
        rw [pow_succ]
        omega
    have big : k < K := by
      have h := growth (k-2)
      rw [show k-2+1=k-1 by omega] at h
      unfold K
      omega
    obtain ⟨P,hd,hs,land⟩ := ih K (by omega) (by omega) (by omega)
    have div : 10^k ∣ P := (Nat.pow_dvd_pow 10 big.le).trans hd
    have lt : 10^k < 10^K := Nat.pow_lt_pow_right (by decide) big
    refine ⟨P+10^k,dvd_add div (dvd_refl _),?_,?_⟩
    · rw [dpart P K (10^k) hd lt,hs,donePow]
    intro n hn bound
    have towerEq : (fun z : ℕ => 10^(z-1))^[c.succ-1] k =
        (fun z : ℕ => 10^(z-1))^[c-1] K := by
      rw [show c.succ-1 = c-1+1 by omega,Function.iterate_succ_apply]
    rw [towerEq] at bound
    obtain ⟨i,x,hi,hx⟩ := land n hn bound
    have size : 10^k = 10*K := by
      calc
        (10 : ℕ)^k = 10^(k-1+1) := congrArg (fun z : ℕ => (10 : ℕ)^z) (by omega)
        _ = 10*K := pow_succ' _ _
    have hp : 0 < P := by
      by_contra! h
      rw [show P = 0 by omega] at hs
      simp at hs
      omega
    obtain ⟨j,y,hj,hy⟩ := crossBlock P c k x div hs (by omega) (by omega)
    refine ⟨j+i,y,?_,hy⟩
    rw [Function.iterate_add_apply,hi,hj]


private theorem complement (c x : ℕ) (hx : x < 10^c) :
    (Nat.digits 10 x).sum + (Nat.digits 10 (10^c-1-x)).sum = 9*c := by
  induction c generalizing x with
  | zero =>
    rw [pow_zero] at hx
    simp [show x = 0 by omega]
  | succ c ih =>
    rw [pow_succ] at hx ⊢
    have quo : (10^c*10-1-x)/10 = 10^c-1-x/10 := by omega
    have rem : x%10 + (10^c*10-1-x)%10 = 9 := by omega
    have tail := ih (x/10) (by omega)
    rw [dpeel x, dpeel (10^c*10-1-x), quo]
    omega

/- Record the last h+1 positions below the decimal boundary. Their
nines complements give a backwards certificate for the overshoot. -/
private theorem past (c h x : ℕ) (hc : 4 ≤ c) (hx : x < 10*c+9)
    (hdepth : 10*c*(h+1)+9 ≤ 10^c) :
    ∃ j u : ℕ, ((fun z => step z+c)^[j]) x = 10^c + u ∧ u < 10*c ∧
      ∃ p : ℕ → ℕ, (∀ i < h, step (p i) = p (i+1) + 10*c) ∧
        step (p h) + u + 1 = 10*c := by
  let a := fun i : ℕ => ((fun z => step z+c)^[i]) x
  have nextEq (i : ℕ) : a (i+1) = a i + (Nat.digits 10 (a i)).sum + c := by
    exact Function.iterate_succ_apply' (fun z => step z+c) i x
  have grows (i : ℕ) : i ≤ a i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      rw [nextEq]
      omega
  have hit : ∃ j : ℕ, 10^c ≤ a j := ⟨10^c,grows _⟩
  let j := Nat.find hit
  have crossed : 10^c ≤ a j := Nat.find_spec hit
  have before (i : ℕ) (hi : i < j) : a i < 10^c :=
    Nat.lt_of_not_ge (Nat.find_min hit hi)
  have advance (i : ℕ) (hi : i < j) : a (i+1) ≤ a i + 10*c := by
    have := dcap c (a i) (before i hi)
    rw [nextEq]
    omega
  have linear (i : ℕ) (hi : i ≤ j) : a i ≤ x + 10*c*i := by
    induction i with
    | zero => simp [a]
    | succ i ih =>
      have small := ih (by omega)
      have bound := advance i (by omega)
      rw [Nat.mul_succ (10*c)]
      omega
  have enough : h < j := by
    by_contra! bad
    have small := linear j le_rfl
    have mul := Nat.mul_le_mul_left (10*c) bad
    rw [Nat.mul_succ (10*c)] at hdepth
    omega
  let l := j-(h+1)
  have last : l+h+1 = j := by unfold l; omega
  have bounded : a j - 10^c < 10*c := by
    have prev := before (l+h) (by omega)
    have bound := advance (l+h) (by omega)
    rw [last] at bound
    omega
  have link (m : ℕ) (hm : m < j) :
      step (10^c-1-a m) + a (m+1) + 1 = 10^c + 10*c := by
    have lt := before m hm
    have pair := complement c (a m) lt
    rw [nextEq]
    unfold step
    omega
  refine ⟨j,a j-10^c,?_,bounded,fun i => 10^c-1-a (l+i),?_,?_⟩
  · change a j = 10^c + (a j - 10^c)
    omega
  · intro i hi
    have rel := link (l+i) (by omega)
    rw [Nat.add_assoc l i 1] at rel
    have prev := before (l+(i+1)) (by omega)
    change step (10^c-1-a (l+i)) = (10^c-1-a (l+(i+1))) + 10*c
    omega
  · change step (10^c-1-a (l+h)) + (a j-10^c) + 1 = 10*c
    have rel := link (l+h) (by omega)
    rw [last] at rel
    omega


private theorem transport (P c k j x : ℕ) (hd : 10^k ∣ P)
    (hs : (Nat.digits 10 P).sum = c)
    (hb : ((fun z => step z+c)^[j]) x < 10^k) :
    step^[j] (P+x) = P + ((fun z => step z+c)^[j]) x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply'] at hb
    let r := ((fun z => step z+c)^[j]) x
    change step r + c < 10^k at hb
    have lt : r < 10^k := by unfold step at hb; omega
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih lt]
    change step (P+r) = P + (step r+c)
    unfold step
    rw [dpart P k r hd lt,hs]
    omega

private theorem gcd_residue {a b : ℕ} (hab : a % 9 = b % 9) :
    a.gcd 9 = b.gcd 9 := by
  rw [Nat.gcd_comm a, Nat.gcd_rec 9 a, Nat.gcd_comm b, Nat.gcd_rec 9 b,hab]

private theorem stable (n j : ℕ) : (step^[j] n).gcd 9 = n.gcd 9 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',gcd_residue (step_mod_nine _),
        Nat.Coprime.gcd_mul_left_cancel _ (by decide : Nat.Coprime 2 9),ih]

private theorem tower_bound (k m : ℕ) :
    k ≤ (fun z : ℕ => 10^(z-1))^[m] k := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    apply le_trans ih
    have up (z : ℕ) : z ≤ 10^(z-1) := by
      have : z-1 < 10^(z-1) := Nat.lt_pow_self (by decide)
      omega
    exact up _


/- The three classes can use different choices of c and different depths.
The cutoff here is explicit. Even a single instance controls an entire tower. -/
private theorem land (c h d y : ℕ) (hc : 4 ≤ c) (hd : 10*c*(h+1)+9 ≤ 10^c)
    (unique : ∀ (p : ℕ → ℕ) (u : ℕ), (∀ i < h, step (p i) = p (i+1) + 10*c) →
      step (p h) + u + 1 = 10*c → (c+1+u).gcd 9 = d → u = y) :
    ∃ Q : ℕ, ∀ n : ℕ, 0 < n → n.gcd 9 = d →
      n ≤ 10^((fun z : ℕ => 10^(z-1))^[c-1] (c+1)) → ∃ i : ℕ, step^[i] n = Q := by
  obtain ⟨P,div,ds,enter⟩ := gate c (c+1) (by omega) (by omega) (by omega)
  refine ⟨P+(10^c+y),?_⟩
  intro n hn cls bound
  obtain ⟨i,x,hi,hx⟩ := enter n hn bound
  obtain ⟨j,u,hj,hu,p,chain,last⟩ := past c h x hc (by omega) hd
  have fits : 10^c+u < 10^(c+1) := by
    have := Nat.mul_le_mul_left (10*c) (show 1 ≤ h+1 by omega)
    rw [pow_succ]
    omega
  have hit : step^[j+i] n = P+(10^c+u) := by
    rw [Function.iterate_add_apply,hi,transport P c (c+1) j x div ds (by rw [hj]; exact fits),hj]
  have cl : (c+1+u).gcd 9 = d := by
    have orig := stable n (j+i)
    rw [hit,cls] at orig
    rw [← orig]
    apply gcd_residue
    have pm := digits_sum_mod_nine P
    have tm := digits_sum_mod_nine (10^c)
    rw [ds] at pm
    rw [donePow] at tm
    omega
  exact ⟨j+i,by rw [hit,unique p u chain last cl]⟩

private theorem joinClass (d : ℕ)
    (oh : ∀ C : ℕ, ∃ c h y : ℕ, C ≤ c ∧ 4 ≤ c ∧ 10*c*(h+1)+9 ≤ 10^c ∧
       ∀ (p : ℕ → ℕ) (u : ℕ), (∀ i < h, step (p i) = p (i+1) + 10*c) →
         step (p h) + u + 1 = 10*c → (c+1+u).gcd 9 = d → u = y)
    (n : ℕ) (hn : 0 < n) (cls : n.gcd 9 = d) (pos : 0 < d) (rep : d.gcd 9 = d) :
    ∃ i j : ℕ, step^[i] n = step^[j] d := by
  obtain ⟨c,h,y,large,hc,hd,unique⟩ := oh (n+d)
  obtain ⟨Q,hQ⟩ := land c h d y hc hd unique
  have cutoff : c+1 ≤ 10^((fun z : ℕ => 10^(z-1))^[c-1] (c+1)) :=
    le_trans (tower_bound (c+1) (c-1)) (Nat.lt_pow_self (by decide)).le
  obtain ⟨i,hi⟩ := hQ n hn cls (by omega)
  obtain ⟨j,hj⟩ := hQ d pos rep (by omega)
  exact ⟨i,j,hi.trans hj.symm⟩


/-- Long reflected histories of class 1 have a unique exit at arbitrarily large scales. -/
def H1 : Prop :=
  ∀ C : ℕ, ∃ c h y : ℕ, C ≤ c ∧ 4 ≤ c ∧ 10*c*(h+1)+9 ≤ 10^c ∧
    ∀ (p : ℕ → ℕ) (u : ℕ), (∀ i < h, step (p i) = p (i+1) + 10*c) →
      step (p h) + u + 1 = 10*c → (c+1+u).gcd 9 = 1 → u = y

/-- The same exit condition for class 3. -/
def H2 : Prop :=
  ∀ C : ℕ, ∃ c h y : ℕ, C ≤ c ∧ 4 ≤ c ∧ 10*c*(h+1)+9 ≤ 10^c ∧
    ∀ (p : ℕ → ℕ) (u : ℕ), (∀ i < h, step (p i) = p (i+1) + 10*c) →
      step (p h) + u + 1 = 10*c → (c+1+u).gcd 9 = 3 → u = y

/-- The same exit condition for class 9. -/
def H3 : Prop :=
  ∀ C : ℕ, ∃ c h y : ℕ, C ≤ c ∧ 4 ≤ c ∧ 10*c*(h+1)+9 ≤ 10^c ∧
    ∀ (p : ℕ → ℕ) (u : ℕ), (∀ i < h, step (p i) = p (i+1) + 10*c) →
      step (p h) + u + 1 = 10*c → (c+1+u).gcd 9 = 9 → u = y

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a230107.main := by
  intro h1 h3 h9 n
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exact Or.inl hn
  right
  have cases9 : ∀ r : ℕ, r < 9 → r.gcd 9 = 1 ∨ r.gcd 9 = 3 ∨ r.gcd 9 = 9 := by
    intro r hr
    interval_cases r <;> decide
  have cls := cases9 (n%9) (Nat.mod_lt n (by decide))
  rw [← Nat.gcd_rec, Nat.gcd_comm 9] at cls
  rcases cls with k | k | k
  · exact ⟨1,by decide,joinClass 1 h1 n hn k (by decide) (by decide)⟩
  · exact ⟨3,by decide,joinClass 3 h3 n hn k (by decide) (by decide)⟩
  · exact ⟨9,by decide,joinClass 9 h9 n hn k (by decide) (by decide)⟩

end OMA.R_oeis_a230107_R2
