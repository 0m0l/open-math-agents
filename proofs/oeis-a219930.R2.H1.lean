import OMAReductions.R_oeis_a219930_R2

/-!
# Multiples among the first weak totient tail minima

Fix a positive divisor n. Choose large primes r < p with gap g so that primes
near p are spaced at least g apart, and every fixed power needed below of a
constant times g is smaller than p. Write P for the product of the primes
below p. Take a between 2 and n+1 with n dividing k = p-a.

The number x = kP is a weak tail minimum. The nearby number
y = (r-a)p(P/r) has strictly smaller totient, so the first weak minimum z
with the totient of x belongs to (y,x]. Suppose a prime s of z is absent
from P. Exchanging s for any missing prime i of P in the Euler product
shows that s-i is at most 8ag. The spacing condition bounds the number of
missing primes independently of p.

After cancelling the common factors in the two totients, s-1 divides k
times the product of i-1 over the missing primes. Taking the complementary
residue of each factor shows that s-1 divides a positive product smaller
than itself. Hence every prime of z divides P. The same cancelled totient
identity now gives k dividing z. The construction allows k to exceed any
prescribed bound.
-/

namespace FirstTotient
open Nat Finset OMA.TotientLeft OMA.S_oeis_a219930
open scoped BigOperators

/- Chebyshev's lower bound forces two primes into a common block of length G above G^T. -/
set_option maxHeartbeats 1500000 in
private theorem dense_pair (T L : ℕ) :
    ∃ G u v : ℕ, L < G ∧ G^T ≤ u ∧ u.Prime ∧ v.Prime ∧ u < v ∧ v-u ≤ G := by
  let t := 16*(T+L+2)
  let G := 2^t
  have quad : ∀ j : ℕ, (j+4)^2 ≤ 2^(j+4) := by
    intro j
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show j+1+4=j+4+1 by omega, pow_succ 2 (j+4)]
      exact le_trans (show (j+4+1)^2 ≤ (j+4)^2*2 by nlinarith only [Nat.zero_le j,Nat.zero_le (j^2)]) (Nat.mul_le_mul_right 2 ih)
  have qt : t^2 ≤ G := by
    have h := quad (t-4)
    have E : t-4+4=t := by dsimp [t];omega
    simpa [E,G] using h
  have tpos : 0 < t := by dsimp [t];omega
  have size : 4*(t*(T+2)+1) < G := by
    dsimp [t] at qt ⊢
    nlinarith
  have largeG : L < G := by dsimp [t] at qt; nlinarith
  have Gpos : 2 ≤ G := by dsimp [G]; exact le_self_pow₀ (by decide) tpos.ne'
  let H := G^T
  let X := G^(T+2)
  have XE : X=H*G*G := by dsimp [X,H];ring
  have Hpos : 0 < H := pow_pos (by omega) _
  by_contra! bad
  let S := (primesLE X).filter (H ≤ ·)
  have inj : Set.InjOn (fun n : ℕ => n/G) S := by
    intro a ha b hb eqn
    have A := mem_filter.mp ha
    have B := mem_filter.mp hb
    have gap (a b : ℕ) (e : a/G=b/G) : b-a ≤ G := by
      have h₁ := Nat.mod_add_div a G
      have h₂ := Nat.mod_add_div b G
      have h₃ := Nat.mod_lt b (by omega : 0 < G)
      rw [e] at h₁
      omega
    rcases lt_trichotomy a b with h|h|h
    · exact False.elim ((not_lt_of_ge (gap a b eqn)) (bad G a b largeG A.2 (prime_of_mem_primesLE A.1) (prime_of_mem_primesLE B.1) h))
    · exact h
    · exact False.elim ((not_lt_of_ge (gap b a eqn.symm)) (bad G b a largeG B.2 (prime_of_mem_primesLE B.1) (prime_of_mem_primesLE A.1) h))
  have sc : S.card ≤ H*G+1 := by
    rw [← Finset.card_image_of_injOn inj, ← Finset.card_range (H*G+1)]
    apply card_le_card
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    have aX := le_of_mem_primesLE (mem_filter.mp ha).1
    have u := Nat.div_le_div_right (c:=G) aX
    rw [XE,Nat.mul_div_cancel _ (by omega)] at u
    exact mem_range.mpr (by omega)
  have bound : (primesLE X).card ≤ H + (H*G+1) := by
    have sub : primesLE X ⊆ range H ∪ S := by
      intro a ha
      by_cases ah : H ≤ a
      · exact mem_union_right _ (mem_filter.mpr ⟨ha,ah⟩)
      · exact mem_union_left _ (mem_range.mpr (by omega))
    have u := (card_le_card sub).trans (card_union_le _ _)
    simp only [card_range] at u
    omega
  rw [Nat.primesLE_card_eq_primeCounting] at bound
  have pi := Chebyshev.pi_ge X
  have Xpos : 1 < X := by rw [XE]; exact one_lt_mul_of_lt_of_le (by nlinarith only [Hpos,Gpos,Nat.mul_le_mul_right G Hpos]) (by omega)
  have lx := Real.log_pos (show (1:ℝ) < X by exact_mod_cast Xpos)
  have pi' := (div_le_iff₀ lx).mp pi
  have l2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have logX : Real.log X = ((T+2:ℕ):ℝ)*t*Real.log 2 := by
    dsimp [X,G]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    push_cast
    ring
  have up : Real.log ((X:ℝ)+1) ≤ Real.log X + Real.log 2 := by
    rw [← Real.log_mul (by positivity) (by norm_num)]
    apply Real.log_le_log (by positivity)
    have : (1:ℝ) < X := by exact_mod_cast Xpos
    linarith
  have bound' : (X.primeCounting:ℝ) ≤ H + (H*G+1 : ℕ) := by exact_mod_cast bound
  have comb := mul_le_mul_of_nonneg_right bound' lx.le
  rw [logX] at pi' up comb
  have c : (X:ℝ)*Real.log 2 ≤ (((H:ℝ)+(H*G+1:ℕ)+1)*((T+2:ℕ):ℝ)*t+1)*Real.log 2 := by
    linarith only [pi',up,comb]
  have c' := (mul_le_mul_iff_left₀ l2).mp c
  have c'' : X ≤ (H+(H*G+1)+1)*(T+2)*t+1 := by exact_mod_cast c'
  have sm : H+(H*G+1)+1 ≤ 4*(H*G) := by nlinarith only [Nat.mul_le_mul_left H Gpos,Hpos]
  have est := Nat.mul_le_mul_right ((T+2)*t) sm
  have big := Nat.mul_lt_mul_of_pos_left size (show 0 < H*G by positivity)
  rw [XE] at c''
  nlinarith only [big,est,c'',Nat.mul_pos Hpos (show 0 < G by omega)]

/- Minimize the gap g subject to the lower endpoint exceeding A+Cg².
The buffer permits a smaller gap in the whole window back to p-Cg. -/
set_option maxHeartbeats 1000000 in
private theorem spaced_pair (C B : ℕ) (hc : 4 ≤ C) :
    ∃ p r g : ℕ, p.Prime ∧ r.Prime ∧ 0 < g ∧ p=r+g ∧ B < p ∧
      (C*g)^(C+2)+C*g+4 < r ∧
      ∀ a b : ℕ, a.Prime → b.Prime → p ≤ a+C*g → a < b → g ≤ b-a := by
  classical
  let K := C+2
  obtain ⟨G,u,v,largeG,Gu,hu,hv,uv,vg⟩ := dense_pair (2*K+3) (B+C+10)
  let A := G^(2*K+1)
  have Gpos : 2 ≤ G := by omega
  have Apos : 0 < A := by dsimp [A];positivity
  have low : G^2 ≤ A := Nat.pow_le_pow_right (by omega) (by dsimp [K]; omega)
  have C2 : C*G ≤ G^2 := by nlinarith
  have largeG' : G ≤ G^2 := by nlinarith
  have E : G^(2*K+3)=A*G^2 := by dsimp [A];ring
  let Good := fun g : ℕ => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ b=a+g ∧
    A+C*g^2 ≤ a ∧ g ≤ G
  have ex : ∃ g, Good g := by
    refine ⟨v-u,u,v,hu,hv,uv,by omega,?_,vg⟩
    have W := Nat.pow_le_pow_left vg 2
    have J := Nat.mul_le_mul_left C W
    have M := Nat.mul_le_mul_right C low
    rw [E] at Gu
    nlinarith [Nat.mul_le_mul_left A (show C+1 ≤ G^2 by omega)]
  let g := Nat.find ex
  obtain ⟨r,p,hr,hp,rp,eqp,Ar,gG⟩ := Nat.find_spec ex
  have gpos : 0 < g := by omega
  have cg : C*g ≤ G^2 := (Nat.mul_le_mul_left _ gG).trans C2
  have powb := Nat.pow_le_pow_left cg K
  have EA : A = (G^2)^K*G := by dsimp [A];rw [←pow_mul,pow_succ]
  have ge2 : G^2 ≤ (G^2)^K := le_self_pow₀ (by nlinarith only [Gpos] : 1 ≤ G^2) (by dsimp [K];omega)
  have gt : (C*g)^K+C*g+4 < r := by
    rw [EA] at Ar
    nlinarith [Nat.mul_le_mul_left ((G^2)^K) (show 4 ≤ G by omega)]
  refine ⟨p,r,g,hp,hr,gpos,eqp,by omega,gt,?_⟩
  intro a b ha hb pa ab
  by_contra! lt
  have gap : (b-a)^2 + g ≤ g^2 := by
    have l : b-a+1 ≤ g := by omega
    have e := Nat.mul_le_mul l (show b-a ≤ g-1 by omega)
    nlinarith only [e,congrArg (g*·) (show g-1+1=g by omega),Nat.zero_le (b-a)]
  have cgap := Nat.mul_le_mul_left C gap
  have smaller : Good (b-a) := ⟨a,b,ha,hb,ab,by omega,by nlinarith only [cgap,Ar,pa,eqp],by omega⟩
  exact Nat.find_min ex lt smaller

private theorem complement_factor {M u v : ℕ} (d : M∣u*v) :
    M∣(M-u)*v := by
  rw [Nat.sub_mul]
  exact Nat.dvd_sub (dvd_mul_right M v) d

private theorem complement_prod (M : ℕ) (s : Finset ℕ) (f : ℕ → ℕ)
    (k : ℕ) (d : M∣k* ∏ i ∈ s, f i) :
    M∣k* ∏ i ∈ s, (M-f i) := by
  induction s using Finset.induction_on generalizing k with
  | empty => simpa using d
  | @insert i s hi ih =>
    rw [prod_insert hi] at d ⊢
    have e := complement_factor
      (show M∣f i*(k*∏ j ∈ s,f j) by convert d using 1; ring)
    have e' := ih (k*(M-f i))
      (by convert e using 1; ring)
    simpa only [Nat.mul_assoc] using e'

private def F (x : ℕ) : ℚ := 1-(x:ℚ)⁻¹
private def rat (s : Finset ℕ) := ∏ x ∈ s, F x
private def rad (s : Finset ℕ) := ∏ x ∈ s, x
private def val (s : Finset ℕ) := ∏ x ∈ s, (x-1)

private theorem ratpos {s : Finset ℕ} (h : ∀ t ∈ s, t.Prime) : 0 < rat s :=
  Finset.prod_pos fun t ht => factor_positive (h t ht).two_le

private theorem radpos {s : Finset ℕ} (h : ∀ t ∈ s, t.Prime) : 0 < rad s :=
  Finset.prod_pos fun t ht => (h t ht).pos

private theorem valpos {s : Finset ℕ} (h : ∀ t ∈ s, t.Prime) : 0 < val s :=
  Finset.prod_pos fun t ht => by have := (h t ht).two_le;omega

private theorem support_mul {s : Finset ℕ} (pr : ∀ t ∈ s, t.Prime)
    {k : ℕ} (hk : 0 < k) (sub : k.primeFactors ⊆ s) : (k*rad s).primeFactors=s := by
  rw [Nat.primeFactors_mul hk.ne' (radpos pr).ne',rad,Nat.primeFactors_prod pr,
    Finset.union_eq_right.mpr sub]

private theorem phi_mul {s : Finset ℕ} (pr : ∀ t ∈ s, t.Prime)
    {k : ℕ} (hk : 0 < k) (sub : k.primeFactors ⊆ s) : (k*rad s).totient=k*val s := by
  rw [Nat.totient_eq_div_primeFactors_mul,support_mul pr hk sub]
  change k*rad s/rad s*val s=_
  rw [Nat.mul_div_cancel _ (radpos pr)]

/-- Replacing one extra prime with any missing prime bounds the Euler product. -/
private theorem swap_ratio {b z r s : ℕ} (hb : 2 ≤ b)
    (cnt : z.primeFactors.card ≤ (primesLE b).card)
    (hr : r∈primesLE b \ z.primeFactors) (hs : s∈z.primeFactors \ primesLE b) :
    rat (primesLE b)*F s ≤ rat z.primeFactors*F r := by
  let U := z.primeFactors.erase s
  have rU : r∉U := fun h => (mem_sdiff.mp hr).2 (mem_of_mem_erase h)
  have pr : ∀ t∈insert r U, t.Prime := by
    intro t ht
    rcases mem_insert.mp ht with rfl | h
    · exact prime_of_mem_primesLE (mem_sdiff.mp hr).1
    · exact prime_of_mem_primeFactors (mem_of_mem_erase h)
  have eqn := Nat.primeFactors_prod pr
  have sz : (insert r U).card = z.primeFactors.card := by
    rw [card_insert_of_notMem rU]
    exact card_erase_add_one (mem_sdiff.mp hs).1
  have low : rat (primesLE b) ≤ rat (insert r U) := by
    have h := ratio_minimal (n:=rad (insert r U)) hb (by simpa [rad,eqn,sz] using cnt)
    change rat (primesLE b) ≤ rat (rad (insert r U)).primeFactors at h
    rwa [rad,eqn] at h
  have pos : 0 < F s := factor_positive (prime_of_mem_primeFactors (mem_sdiff.mp hs).1).two_le
  have e : F s*rat U=rat z.primeFactors := Finset.mul_prod_erase _ F (mem_sdiff.mp hs).1
  have A := mul_le_mul_of_nonneg_right low pos.le
  have e' : rat (insert r U) = F r*rat U := prod_insert rU
  rw [e'] at A
  rw [← e]
  linarith only [A]

private theorem prime_segment {p : ℕ} (hp : p.Prime) :
    primesLE p = insert p (primesLE (p-1)) := by
  ext t
  simp only [Nat.mem_primesLE,mem_insert]
  have := hp.pos
  constructor
  · rintro ⟨le,pr⟩
    by_cases e:t=p
    · exact Or.inl e
    · exact Or.inr ⟨by omega,pr⟩
  · rintro (rfl|⟨le,pr⟩)
    · exact ⟨le_rfl,hp⟩
    · exact ⟨by omega,pr⟩

private theorem cap {p z : ℕ} (hp : p.Prime) (hz : 0 < z) (zP : z < primorial p) :
    z.primeFactors.card ≤ (primesLE (p-1)).card := by
  have h := initial_cap hz hp.pos zP
  have out : p∉primesLE (p-1) := fun h => by have := le_of_mem_primesLE h;have := hp.pos;omega
  rw [prime_segment hp,card_insert_of_notMem out] at h
  omega

private theorem near_swap {p r g a i s : ℕ} (pg : p=r+g) (ha : 2 ≤ a)
    (gp : 0 < g) (ar : 8*(a*g)+4 < r) (ii : 2 ≤ i) (ip : i < p) (ps : p ≤ s)
    (h : ((r-a:ℕ):ℚ)*p*F s ≤ ((p-a:ℕ):ℚ)*r*F i) :
    s-i ≤ 8*(a*g) := by
  have hri : a ≤ r := by have := Nat.le_mul_of_pos_right a gp;omega
  have hpi : a ≤ p := by omega
  unfold F at h
  rw [Nat.cast_sub hri,Nat.cast_sub hpi] at h
  have sp : (0:ℚ) < s := by exact_mod_cast (show 0 < s by omega)
  have it : (0:ℚ) < i := by exact_mod_cast (show 0 < i by omega)
  field_simp at h
  let U := (p-a)*r
  have UV : U = (r-a)*p+a*g := by
    dsimp [U]
    have RA := Nat.sub_add_cancel hri
    have PA := Nat.sub_add_cancel hpi
    nlinarith only [congrArg (·*p) RA,congrArg (·*r) PA,congrArg (a*·) pg]
  have hi : (r-a)*p*(s-1)*i ≤ (p-a)*r*(i-1)*s := by
    have I : 1 ≤ i := by omega
    have S : 1 ≤ s := by omega
    exact_mod_cast (show ((r-a:ℕ):ℚ)*p*((s-1:ℕ):ℚ)*i ≤ ((p-a:ℕ):ℚ)*r*((i-1:ℕ):ℚ)*s by
      rw [Nat.cast_sub hri,Nat.cast_sub hpi,Nat.cast_sub I,Nat.cast_sub S,Nat.cast_one]
      linarith only [h])
  change (r-a)*p*(s-1)*i ≤ U*(i-1)*s at hi
  have si : s-i+i=s := Nat.sub_add_cancel (by omega)
  have I : i-1+1=i := by omega
  have S : s-1+1=s := by omega
  have cmp : U*(s-i) ≤ (a*g)*s*i := by
    nlinarith only [hi,congrArg (U*·) si,congrArg (fun x=>U*x*s) I,
      congrArg (fun x=>(r-a)*p*x*i) S,congrArg (fun x=>x*i*s) UV,
      congrArg (·*i) UV,Nat.zero_le (a*g*i)]
  have gg : g ≤ a*g := Nat.le_mul_of_pos_left _ (by omega)
  have umin : p*p ≤ 4*U := by
    have h1 : p ≤ 2*(p-a) := by have := Nat.le_mul_of_pos_right a gp;omega
    have h2 : p ≤ 2*r := by omega
    dsimp [U]
    nlinarith only [Nat.mul_le_mul h1 h2]
  have D : p*(s-i) ≤ 4*(a*g)*s := by
    apply Nat.le_of_mul_le_mul_right (c:=p) _ (by omega)
    nlinarith only [Nat.mul_le_mul_right (s-i) umin,cmp,
      Nat.mul_le_mul_left (a*g*s) ip.le]
  have s2 : s ≤ 2*p := by
    by_contra! big
    have half : s < 2*(s-i) := by omega
    have e1 := Nat.mul_lt_mul_of_pos_left half (show 0 < p by omega)
    have e2 := Nat.mul_le_mul_right s (show 8*(a*g) ≤ p by omega)
    nlinarith only [e1,D,e2]
  apply Nat.le_of_mul_le_mul_left (c:=p) _ (by omega)
  nlinarith only [D,Nat.mul_le_mul_left (4*(a*g)) s2]

private theorem count_near {M : Finset ℕ} {p C g : ℕ} (gpos : 0 < g)
    (loc : ∀ i∈M, i ≤ p ∧ p ≤ i+C*g ∧ i.Prime)
    (sep : ∀ a b : ℕ, a.Prime → b.Prime → p ≤ a+C*g → a < b → g ≤ b-a) :
    M.card ≤ C+1 := by
  let f := fun i : ℕ => (p-i)/g
  have inj : Set.InjOn f M := by
    intro i hi j hj e
    have A := loc i hi
    have B := loc j hj
    have no (a b : ℕ) (ab : a < b) (ap : a.Prime) (bp : b.Prime)
        (al : p ≤ a+C*g) (bl : b ≤ p) (eqn : f a=f b) : False := by
      have h1 := Nat.mod_add_div (p-a) g
      have h2 := Nat.mod_add_div (p-b) g
      change (p-a)/g=(p-b)/g at eqn
      rw [eqn] at h1
      have := Nat.mod_lt (p-a) gpos
      have := sep a b ap bp al ab
      omega
    rcases lt_trichotomy i j with h|h|h
    · exact (no i j h A.2.2 B.2.2 A.2.1 B.1 e).elim
    · exact h
    · exact (no j i h B.2.2 A.2.2 B.2.1 A.1 e.symm).elim
  rw [← Finset.card_image_of_injOn inj,← card_range (C+1)]
  apply card_le_card
  intro t ht
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  have h := loc i hi
  have d := Nat.div_le_div_right (c:=g) (show p-i ≤ C*g by omega)
  rw [Nat.mul_div_cancel _ gpos] at d
  exact mem_range.mpr (Nat.lt_succ_of_le d)

/-- In the short interval of possible ties, the cancelled totient identity forces divisibility. -/
private theorem tie_dvd {z k p C g a : ℕ}
    (hk : 0 < k) (ka : k+a=p) (ha : 2 ≤ a) (gp : 0 < g)
    (width : 8*(a*g)+a ≤ C*g)
    (large : (C*g)^(C+2)+C*g+4 < p)
    (sep : ∀ i j : ℕ, i.Prime → j.Prime → p ≤ i+C*g → i < j → g ≤ j-i)
    (ph : z.totient = k*val (primesLE (p-1)))
    (cnt : z.primeFactors.card ≤ (primesLE (p-1)).card)
    (near : ∀ s ∈ z.primeFactors \ primesLE (p-1),
      ∀ i ∈ primesLE (p-1) \ z.primeFactors, s-i ≤ 8*(a*g)) : k∣z := by
  let V := z.primeFactors
  let S := primesLE (p-1)
  let M := S \ V
  let E := V \ S
  let h := z/rad V
  have common : 0 < val (S∩V) :=
    valpos fun _ ht => prime_of_mem_primesLE (mem_inter.mp ht).1
  have phi := Nat.totient_eq_div_primeFactors_mul z
  change z.totient=h*val V at phi
  change z.totient=k*val S at ph
  have dec₁ : val V = val E * val (S∩V) := by
    rw [inter_comm S V];exact split_prod _ V S
  have dec₂ : val S = val M * val (S∩V) := split_prod _ S V
  have eqn := phi.symm.trans ph
  rw [dec₁,dec₂,←mul_assoc,←mul_assoc] at eqn
  have eq' : h*val E=k*val M := Nat.eq_of_mul_eq_mul_right common eqn
  by_cases em : E=∅
  · have hd : k∣h := by simpa [em,val] using (show k∣h*val E from eq' ▸ dvd_mul_right k _)
    exact hd.trans (by change z/(∏ i ∈ z.primeFactors,i) ∣ z
                       exact Nat.div_dvd_of_dvd (Nat.prod_primeFactors_dvd z))
  obtain ⟨s,hs⟩ := Finset.nonempty_iff_ne_empty.mpr em
  have sp := prime_of_mem_primeFactors (mem_sdiff.mp hs).1
  have ps : p ≤ s := by
    by_contra! lt
    exact (mem_sdiff.mp hs).2 (mem_primesLE.mpr ⟨by omega,sp⟩)
  have loc (i : ℕ) (hi : i∈M) : i ≤ p ∧ p ≤ i+C*g ∧ i.Prime := by
    have ri := mem_primesLE.mp (mem_sdiff.mp hi).1
    have b := near s hs i hi
    exact ⟨by omega,by omega,ri.2⟩
  have mc := count_near gp loc sep
  have en := card_pos.mpr ⟨s,hs⟩
  have cnt' := count_missing V S cnt
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < M.card by change E.card ≤ M.card at cnt';omega)
  have si := near s hs i hi
  have ip := (loc i hi).1
  have sk : s-1-k ≤ C*g := by omega
  have s1 : 0 < s-1 := by have := sp.two_le;omega
  have dvdV : s-1 ∣ val E := Finset.dvd_prod_of_mem (fun t : ℕ => t-1) hs
  have d : s-1 ∣ k*val M := eq' ▸ dvdV.mul_left h
  have pre (j : ℕ) (hj : j∈M) : j < s := by
    have := le_of_mem_primesLE (mem_sdiff.mp hj).1
    omega
  have dp := complement_prod (s-1) M (fun j=>j-1) k d
  let f := fun j : ℕ => s-1-(j-1)
  have de := complement_factor dp
  have diff (j : ℕ) (hj : j∈M) : 0 < f j ∧ f j ≤ C*g := by
    have jpos := (loc j hj).2.2.two_le
    have lt := pre j hj
    have ne := near s hs j hj
    dsimp [f];omega
  have Ppos : 0 < (s-1-k)*∏ j∈M,f j :=
    Nat.mul_pos (by omega) (Finset.prod_pos fun j hj => (diff j hj).1)
  have del := Nat.le_of_dvd Ppos de
  have pb := Finset.prod_le_pow_card M f (C*g) fun j hj => (diff j hj).2
  have Wpos : 0 < C*g := by omega
  have ub := Nat.pow_le_pow_right Wpos mc
  have bnd : (s-1-k)*(∏ j∈M,f j) ≤ (C*g)^(C+2) := by
    rw [pow_succ, mul_comm ((C*g)^(C+1))]
    exact Nat.mul_le_mul sk (pb.trans ub)
  omega

private theorem get_term {x : ℕ} (hx : IsLowerBoundPoint x) :
    ∃ z ≤ x, IsTerm z ∧ z.totient=x.totient := by
  classical
  let e : ∃ z, IsLowerBoundPoint z ∧ z.totient=x.totient := ⟨x,hx,rfl⟩
  have hz := Nat.find_spec e
  exact ⟨Nat.find e,Nat.find_min' e ⟨hx,rfl⟩,
    ⟨hz.1, fun k hk wk he => Nat.find_min e hk ⟨wk,he.trans hz.2⟩⟩,hz.2⟩

set_option maxHeartbeats 1500000 in
private theorem make_multiple (n B : ℕ) (npos : 0 < n) :
    ∃ z, IsTerm z ∧ n∣z ∧ B < z := by
  let C := 16*(n+3)
  obtain ⟨p,r,g,hp,hr,gpos,pg,pbig,large,sep⟩ := spaced_pair C (B+n+5) (by dsimp [C];omega)
  let a := (p-2)%n+2
  let k := p-a
  have amod := Nat.mod_lt (p-2) npos
  have a2 : 2 ≤ a := by dsimp [a];omega
  have amax : a ≤ n+1 := by dsimp [a];omega
  have ka : k+a=p := Nat.sub_add_cancel (by omega)
  have kbig : B < k := by omega
  have kpos : 0 < k := by omega
  have nk : n∣k := by
    refine ⟨(p-2)/n,?_⟩
    have h := Nat.mod_add_div (p-2) n
    dsimp [a] at ka;omega
  have width : 8*(a*g)+a ≤ C*g := by
    dsimp [C]
    nlinarith only [Nat.mul_le_mul_right g amax,Nat.le_mul_of_pos_right a gpos]
  have ar : 8*(a*g)+4 < r := by omega
  have prr : r < p := by omega
  let S := primesLE (p-1)
  have pr : ∀ t∈S, t.Prime := fun t ht => prime_of_mem_primesLE ht
  have rout : r∈S := mem_primesLE.mpr ⟨by omega,hr⟩
  have pout : p∉S := fun h => by have := le_of_mem_primesLE h;omega
  have full : primorial p = p*rad S := by
    rw [primorial_eq_prod_primesLE,prime_segment hp,prod_insert pout]
    rfl
  have fp := radpos pr
  have sub (t : ℕ) (ht : 0 < t) (tp : t < p) : t.primeFactors ⊆ S := by
    intro j hj
    exact mem_primesLE.mpr ⟨by have := Nat.le_of_dvd ht (dvd_of_mem_primeFactors hj);omega,
      prime_of_mem_primeFactors hj⟩
  let x := k*rad S
  have supp : x.primeFactors=S := support_mul pr kpos (sub k kpos (by omega))
  have phix : x.totient = k*val S := phi_mul pr kpos (sub k kpos (by omega))
  have xp : 0 < x := Nat.mul_pos kpos fp
  have lfull : x < primorial p := by
    rw [full];exact Nat.mul_lt_mul_of_pos_right (by omega : k < p) fp
  have phirat : (x.totient : ℚ) = x*rat S := by rw [Nat.totient_eq_mul_prod_factors,supp];rfl
  have fullPhi : (primorial p).totient = (p-1)*val S := by
    rw [Nat.totient_eq_div_primeFactors_mul,primeFactors_primorial,prime_segment hp,
      prod_insert pout,prod_insert pout,full]
    change p*rad S/(p*rad S)*((p-1)*val S)=_
    rw [Nat.div_self (Nat.mul_pos hp.pos fp),one_mul]
  have weak : IsLowerBoundPoint x := by
    refine ⟨xp,fun m xm => ?_⟩
    by_cases hi : primorial p ≤ m
    · have tail := (weak_primorial hp.two_le).2 m hi
      rw [fullPhi] at tail
      rw [phix]
      exact (Nat.mul_le_mul_right _ (show k ≤ p-1 by omega)).trans tail
    · have cnt := cap hp (xp.trans_le xm) (lt_of_not_ge hi)
      have ratle : rat S ≤ rat m.primeFactors := ratio_minimal (by omega) cnt
      have RR := mul_le_mul (show (x:ℚ) ≤ m by exact_mod_cast xm) ratle (ratpos pr).le
        (show (0:ℚ) ≤ m by positivity)
      have hm : (m.totient:ℚ) = m*rat m.primeFactors := Nat.totient_eq_mul_prod_factors _
      rw [←phirat,←hm] at RR
      exact_mod_cast RR
  obtain ⟨z,zx,term,zeq⟩ := get_term weak
  have zcnt := cap hp term.1.1 (zx.trans_lt lfull)
  let D := S.erase r
  have dpr : ∀ t∈D, t.Prime := fun t ht => pr t (mem_of_mem_erase ht)
  have pd : p∉D := fun hpD => pout (mem_of_mem_erase hpD)
  have raddec : r*rad D=rad S := Finset.mul_prod_erase _ (fun t : ℕ => t) rout
  have valdec : (r-1)*val D=val S := Finset.mul_prod_erase _ (fun t : ℕ => t-1) rout
  let U := insert p D
  have upr : ∀ t∈U, t.Prime := by
    intro t ht; rcases mem_insert.mp ht with rfl | h
    · exact hp
    · exact dpr t h
  have ra : 0 < r-a := by omega
  have usub : (r-a).primeFactors ⊆ U := by
    intro j hj
    have le := Nat.le_of_dvd ra (dvd_of_mem_primeFactors hj)
    exact mem_insert_of_mem (mem_erase.mpr ⟨by omega,sub (r-a) ra (by omega) hj⟩)
  let y := (r-a)*rad U
  have yr : y = (r-a)*p*rad D := by dsimp [y,U,rad];rw [prod_insert pd,mul_assoc]
  have xy : x=k*r*rad D := by dsimp [x];rw [← raddec,mul_assoc]
  -- After cancelling val D, the totient difference is (a-1)(p-r).
  have drop : y.totient < x.totient := by
    rw [phix,← valdec]
    have hy : y.totient=(r-a)*val U := phi_mul upr ra usub
    rw [hy]
    have vu : val U=(p-1)*val D := prod_insert pd
    rw [vu,←mul_assoc,←mul_assoc]
    apply Nat.mul_lt_mul_of_pos_right _ (valpos dpr)
    have A : r-a+a=r := by omega
    have P : p-1+1=p := by omega
    have R : r-1+1=r := by omega
    nlinarith only [congrArg (·*(p-1)) A,congrArg (r*·) P,congrArg (a*·) P,
      congrArg (·*(r-1)) ka,congrArg (p*·) R,congrArg (a*·) R,pg,
      Nat.mul_le_mul_left g a2,congrArg (a*·) pg,gpos]
  have yz : y < z := by
    by_contra! zy
    have h := term.1.2 y zy
    omega
  have near (s : ℕ) (hs : s∈z.primeFactors \ S) (i : ℕ) (hi : i∈S \ z.primeFactors) :
      s-i ≤ 8*(a*g) := by
    have swap := swap_ratio (by omega : 2 ≤ p-1) zcnt hi hs
    have seq : (z:ℚ)*rat z.primeFactors = x*rat S := calc
      _ = (z.totient:ℚ) := (Nat.totient_eq_mul_prod_factors _).symm
      _ = (x.totient:ℚ) := by exact_mod_cast zeq
      _ = _ := phirat
    have zq : (0:ℚ) ≤ z := by positivity
    have com := mul_le_mul_of_nonneg_left swap zq
    have zr : (z:ℚ)*F s ≤ x*F i := by
      apply (mul_le_mul_iff_left₀ (ratpos pr)).mp
      calc
        _ = z*(rat S *F s) := by ring
        _ ≤ z*(rat z.primeFactors*F i) := com
        _ = (z*rat z.primeFactors)*F i := by ring
        _ = _ := by rw [seq];ring
    have spos : 0 < F s := factor_positive (prime_of_mem_primeFactors (mem_sdiff.mp hs).1).two_le
    have cross := (mul_le_mul_of_nonneg_right (show (y:ℚ) ≤ z by exact_mod_cast yz.le) spos.le).trans zr
    rw [yr,xy] at cross
    push_cast only [Nat.cast_mul] at cross
    have dpos : (0:ℚ) < rad D := by exact_mod_cast radpos dpr
    have src : ((r-a:ℕ):ℚ)*p*F s ≤ (k:ℚ)*r*F i := by
      apply (mul_le_mul_iff_left₀ dpos).mp
      linarith only [cross]
    have isp := mem_primesLE.mp (mem_sdiff.mp hi).1
    have ps : p ≤ s := by
      by_contra! bad
      exact (mem_sdiff.mp hs).2 (mem_primesLE.mpr ⟨by omega,prime_of_mem_primeFactors (mem_sdiff.mp hs).1⟩)
    exact near_swap pg a2 gpos ar isp.2.two_le (by omega) ps src
  have kz := tie_dvd kpos ka a2 gpos width (by omega) sep (zeq.trans phix) zcnt near
  refine ⟨z,term,nk.trans kz,?_⟩
  have le := Nat.le_mul_of_pos_right k (valpos pr)
  have bound := totient_le z
  omega

end FirstTotient

-- Step oeis-a219930.R2.H1
-- Credit: @zianyan233
theorem OMA.solution : OMA.R_oeis_a219930_R2.H1 := by
  intro n hn _ _ _
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨z,hz,div,gt⟩ := FirstTotient.make_multiple n B hn.1.1
  exact ⟨z,⟨hz,div⟩,gt⟩
