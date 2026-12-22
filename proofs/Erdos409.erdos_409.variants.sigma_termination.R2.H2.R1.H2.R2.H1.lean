import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1_H2_R2

-- Proof of the finite prime-power window lemma.
-- Credit: @SeokhunEom

/-!
Here is a guide to the three parts of the proof.

* SigmaFlux marks indices of degree above D. If their primes are at most Y,
  a repeated marked prime in a short window forces equality of two products.
  Parity rules it out. Thus a block of K consecutive unmarked terms exists.
* SigmaRoot gives a bound, independent of the block length, on the number
  of positions of degree greater than one in a sufficiently high block
  of bounded degrees and cofactors. At the largest degree m, take m-th
  roots, keeping a strictly positive error. A finite coloring gives a
  rational slope between two integer endpoints. The fixed offset and
  the rational slope impose a positive gap for the error. This bounds
  occurrences of the largest degree, and induction handles smaller ones.
* SigmaTriple and SigmaFinite exclude 5867 consecutive linear steps.
  After one transition only the multipliers 25, 121 and 289 remain in
  the interior. The rank of successive pairs is monotone and a constant
  pair forces a modular drift. This gives the final contradiction.
-/

namespace SigmaFlux
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
open OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1_H2_R2 (scale)

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/262853
theorem sigma_sq_bound (u : ℕ) : σ 1 u ≤ u^2 := by
  have sub : u.divisors ⊆ Icc 1 u :=
    fun _ hp => mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hp, Nat.divisor_le hp⟩
  have cnt := card_le_card sub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at cnt
  rw [sigma_one_apply, pow_two]
  have h := sum_le_card_nsmul u.divisors id u fun _ hp => Nat.divisor_le hp
  simpa only [id, smul_eq_mul] using le_trans h (show u.divisors.card • u ≤ u*u by
    simpa only [smul_eq_mul] using Nat.mul_le_mul_right u cnt)

structure Window (B x y U V : ℕ) : Prop where
  pos : 0 < V
  grow : V < U
  lower : V*y < U*x
  upper : U*x + V*B ≤ V*y + U*B

lemma low {c : ℕ} (h : 1 < c) : c+1 ≤ σ 1 c := by
  have sub : ({1,c} : Finset ℕ) ⊆ c.divisors := by
    simp [Finset.insert_subset_iff,Nat.mem_divisors, show c≠0 by omega]
  have w := sum_le_sum_of_subset (f:=id) sub
  simpa [sigma_one_apply, h.ne, add_comm] using w

lemma coefficient {p e c x y : ℕ} (pr : p.Prime) (cp : c.Coprime p)
    (eq : x=c*p^e) (st : y+1=σ 1 x) :
    σ 1 c*p*x = c*(p-1)*y + c*((p-1)+σ 1 c) := by
  rw [eq,isMultiplicative_sigma.map_mul_of_coprime (cp.pow_right e)] at st
  have g : σ 1 (p^e)*(p-1)+1=p*p^e := by
    rw [sigma_one_apply_prime_pow pr,geom_sum_mul_of_one_le pr.pos,
      Nat.sub_add_cancel (show 1 ≤ p^(e+1) from pow_pos pr.pos _),pow_succ']
  calc
    _ = c*σ 1 c*(p*p^e) := by rw [eq]; ring
    _ = c*(p-1)*(σ 1 c*σ 1 (p^e))+c*σ 1 c := by rw [←g]; ring
    _ = _ := by rw [←st]; ring

lemma edge {p e c x y : ℕ} (pr : p.Prime) (cp : c.Coprime p) (lo : 1<c)
    (eq : x=c*p^e) (st : y+1=σ 1 x) :
    Window c x y (σ 1 c*p) (c*(p-1)) := by
  have hp := Nat.sub_pos_of_lt pr.one_lt
  have hc : 0<c := by omega
  have u := low lo
  have pc := pr.one_lt
  have ep : 0 < c*((p-1)+σ 1 c) := by positivity
  have h := coefficient pr cp eq st
  refine ⟨Nat.mul_pos hc hp,?_,by omega,?_⟩
  · exact (Nat.mul_lt_mul_of_pos_left (Nat.sub_lt pr.pos (by decide)) hc).trans_le
      (Nat.mul_le_mul_right p (by omega))
  have back := Nat.sub_add_cancel pr.pos
  have gap := Nat.mul_le_mul_left (p-1) u
  have r : ((p-1)+σ 1 c) + c*(p-1) ≤ σ 1 c*p := calc
    _ ≤ σ 1 c * ((p-1)+1) := by linarith only [gap]
    _ = _ := by rw [back]
  linarith only [h,Nat.mul_le_mul_left c r]

def Term (B x c p e : ℕ) : Prop :=
  (0<c ∧ (c=1 → p ≤ B)) ∧ c ≤ B ∧ p.Prime ∧ c.Coprime p ∧ 0<e ∧ x=c*p^e

theorem common {x y c d p e f B : ℕ} (a : Term B x c p e)
    (b : Term B y d p f) (le : x ≤ y) : x ≤ B*x.gcd y := by
  obtain ⟨clo,cl,pr,_,_,rfl⟩ := a
  obtain ⟨dlo,dl,_,_,_,rfl⟩ := b
  have a := clo.1
  have b := dlo.1
  rcases le_total e f with ef|fe
  · refine Nat.mul_le_mul cl (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ ?_) ?_)
    · have := pr.pos; positivity
    exact Nat.dvd_gcd (Nat.dvd_mul_left _ _) ((Nat.pow_dvd_pow p ef).trans (Nat.dvd_mul_left _ _))
  have g := Nat.dvd_gcd ((Nat.pow_dvd_pow p fe).trans (Nat.dvd_mul_left (p^e) c))
    (Nat.dvd_mul_left (p^f) d)
  exact le.trans (Nat.mul_le_mul dl (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _
    (by have := pr.pos; positivity)) g))
end SigmaFlux

/- A two-sided error bound for products with both upper and lower approximations. -/

namespace SigmaFlux
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

open ArithmeticFunction

structure Close (Q k X Y : ℕ) : Prop where
  scale : Y ≤ 2^k * X
  left : Q*X + 2*X ≤ Q*Y + 2^(k+1)*X
  right : Q*Y + 2*X ≤ Q*X + 2^(k+1)*X

namespace Close
variable {Q x y z U V S R k : ℕ}

lemma refl (Q x : ℕ) : Close Q 0 (1*x) (1*x) := by
  constructor <;> simp

lemma join (h : Close Q k (U*x) (V*y)) (f : Close Q 1 (R*y) (S*z)) :
    Close Q (k+1) (U*R*x) (V*S*z) := by
  have u := Nat.mul_le_mul_left R h.scale
  have a := Nat.mul_le_mul_left R h.left
  have b := Nat.mul_le_mul_left R h.right
  have g := Nat.mul_le_mul_left V f.scale
  have c := Nat.mul_le_mul_left V f.left
  have d := Nat.mul_le_mul_left V f.right
  rw [pow_succ] at a b
  norm_num at c d
  refine ⟨?_,?_,?_⟩
  · rw [pow_succ]
    linarith only [g,u]
  · rw [pow_succ,pow_succ]
    linarith only [a,c,u]
  · rw [pow_succ,pow_succ]
    linarith only [b,d,u]

theorem sequence {x U V : ℕ → ℕ}
    (h : ∀ i<k, Close Q 1 (U i*x i) (V i*x (i+1))) :
    Close Q k ((∏ i∈ range k, U i)*x 0) ((∏ i∈ range k,V i)*x k) := by
  induction k with
  | zero => simpa using refl Q (x 0)
  | succ k ih =>
    rw [prod_range_succ,prod_range_succ]
    exact (ih fun i hi => h i (by omega)).join (h k (by omega))

lemma separation (h : Close Q k (U*x) (V*y)) (ne : U*x ≠ V*y) :
    Q * x.gcd y ≤ 2^(k+1)*(U*x) := by
  have du := dvd_mul_of_dvd_right (Nat.gcd_dvd_left x y) U
  have dv := dvd_mul_of_dvd_right (Nat.gcd_dvd_right x y) V
  rcases lt_or_gt_of_ne ne with l|l
  · have s := Nat.le_of_dvd (Nat.sub_pos_of_lt l) (Nat.dvd_sub dv du)
    have t := Nat.mul_le_mul_left Q s
    rw [Nat.mul_sub] at t
    have := h.right
    omega
  · have s := Nat.le_of_dvd (Nat.sub_pos_of_lt l) (Nat.dvd_sub du dv)
    have t := Nat.mul_le_mul_left Q s
    rw [Nat.mul_sub] at t
    have := h.left
    omega

end Close

end
end SigmaFlux

/- Two approximations. Pay for the base, or exploit its lower bound. -/

namespace SigmaFlux
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

open ArithmeticFunction

lemma upper {Q B x y U V : ℕ} (h : Window B x y U V) (b : B*Q ≤ x) :
    Close Q 1 (U*x) (V*y) := by
  have f : Q*(V*y) ≤ Q*(U*x) := Nat.mul_le_mul_left Q h.lower.le
  have g : Q*(U*x) ≤ Q*(V*y) + U*x := by
    have v := Nat.mul_le_mul_left Q (show U*x ≤ V*y+U*B by have := h.upper; omega)
    linarith only [v,Nat.mul_le_mul_left U b]
  constructor <;> norm_num <;> have := h.lower <;> omega

lemma approximate {p Q X Y : ℕ} (pr : 1 < p) (q : Q ≤ p) (l : X ≤ Y)
    (u : (p-1)*Y ≤ p*X) : Close Q 1 X Y := by
  have s : Y ≤ 2*X := by
    have h : p ≤ 2*(p-1) := by omega
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < p-1)
    exact u.trans (by rw [←mul_assoc,mul_comm (p-1) 2]; exact Nat.mul_le_mul_right _ h)
  have w : Q*Y ≤ Q*X + 2*X := by
    have t := Nat.mul_le_mul_left (p-Q) l
    have b := congrArg (fun d => d*Y) (show p-1+1=p by omega)
    have a : p*Y ≤ p*X + 2*X := by linarith only [u,b,s]
    suffices z : Q*Y+(p-Q)*X ≤ Q*X+2*X+(p-Q)*X by exact Nat.le_of_add_le_add_right z
    calc
      _ ≤ Q*Y+(p-Q)*Y := Nat.add_le_add_left t _
      _ = p*Y := by rw [←add_mul,Nat.add_sub_of_le q]
      _ ≤ p*X+2*X := a
      _ = _ := by nth_rw 1 [←Nat.add_sub_of_le q]; ring
  have r := Nat.mul_le_mul_left Q l
  constructor <;> norm_num <;> omega

lemma lower {c p e Q x y : ℕ} (pr : p.Prime) (cp : c.Coprime p)
    (cl : 1<c) (ep : 0<e) (q : Q ≤ p) (v : x=c*p^e) (st : y+1=σ 1 x) :
    Close Q 1 (σ 1 c*x) (c*y) := by
  have h := coefficient pr cp v st
  have pp := pr.one_lt
  have s : 1 ≤ σ 1 c := by have := low cl; omega
  have g : (p-1)+σ 1 c ≤ σ 1 c*p := by
    calc
      _ ≤ σ 1 c*(p-1)+σ 1 c := Nat.add_le_add_right (Nat.le_mul_of_pos_left _ s) _
      _ = _ := by rw [←mul_add_one, Nat.sub_add_cancel pr.one_le]
  have w : c*((p-1)+σ 1 c) ≤ σ 1 c*x := calc
    _ ≤ c*(σ 1 c*p^e) := Nat.mul_le_mul_left _
      (g.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow ep.ne' p)))
    _ = _ := by rw [v,mul_left_comm]
  apply approximate pp q
  · apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < p-1)
    have a := congrArg (fun d => d*(σ 1 c*x)) (show p-1+1=p by omega)
    linarith only [h,w,a]
  · linarith only [h,show 0 ≤ c*((p-1)+σ 1 c) from Nat.zero_le _]

end
end SigmaFlux

/- Only exponents above D are charged a factor of the prime base. -/

namespace SigmaFlux
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

open ArithmeticFunction

def base (D p e : ℕ) := if D < e then p else 1
def den (D p e : ℕ) := if D < e then p-1 else 1
def top (D c p e : ℕ) := σ 1 c * base D p e
def bot (D c p e : ℕ) := c * den D p e

lemma marked {B D Q x c p e y : ℕ} (dp : 0<D) (qp : 0<Q)
    (h : Term B x c p e) (cl : 1<c) (big : B*Q^D ≤ x)
    (st : y+1=σ 1 x) :
    Close Q 1 (top D c p e*x) (bot D c p e*y) := by
  obtain ⟨_,cb,pr,cp,ep,v⟩ := h
  by_cases mark : D<e
  · simp only [top,base,bot,den,if_pos mark]
    apply upper (edge pr cp cl v st)
    exact (Nat.mul_le_mul cb (Nat.le_self_pow dp.ne' Q)).trans big
  have q : Q ≤ p := by
    by_contra! bad
    have b : 0<B := by omega
    have a : p^e < Q^D := (Nat.pow_lt_pow_left bad ep.ne').trans_le
      (Nat.pow_le_pow_right qp (le_of_not_gt mark))
    have w : x < B*Q^D := v.trans_lt ((Nat.mul_le_mul_right _ cb).trans_lt
      (Nat.mul_lt_mul_of_pos_left a b))
    exact w.not_ge big
  simp only [top,base,bot,den,if_neg mark,mul_one]
  exact lower pr cp cl ep q v st

def U (D L : ℕ) (c p e : ℕ → ℕ) := ∏ i∈range L, top D (c i) (p i) (e i)
def V (D L : ℕ) (c p e : ℕ → ℕ) := ∏ i∈range L, bot D (c i) (p i) (e i)

theorem compare {B D Q L : ℕ} {x c p e : ℕ → ℕ} (dp : 0<D) (qp : 0<Q)
    (h : ∀ i<L, Term B (x i) (c i) (p i) (e i) ∧ 1<c i ∧ B*Q^D ≤ x i)
    (st : ∀ i<L, x (i+1)+1=σ 1 (x i)) :
    Close Q L (U D L c p e*x 0) (V D L c p e*x L) :=
  Close.sequence (x:=x) (U:=fun i => top D (c i) (p i) (e i))
    (V:=fun i => bot D (c i) (p i) (e i))
    (fun i hi => marked dp qp (h i hi).1 (h i hi).2.1 (h i hi).2.2 (st i hi))

theorem repeated {B D Q L : ℕ} {x c p e : ℕ → ℕ} (dp : 0<D) (qp : 0<Q)
    (h : ∀ i≤L, Term B (x i) (c i) (p i) (e i) ∧ 1<c i ∧ B*Q^D ≤ x i)
    (st : ∀ i<L, x (i+1)+1=σ 1 (x i)) (le : x 0 ≤ x L) (same : p 0 = p L)
    (ne : U D L c p e*x 0 ≠ V D L c p e*x L) :
    Q ≤ 2^(L+1)*U D L c p e*B := by
  have f := compare dp qp (fun i hi => h i hi.le) st
  have g := f.separation ne
  have u := (h 0 (by omega)).1
  have v := (h L le_rfl).1
  rw [←same] at v
  have b := common u v le
  have px : 0 < x 0 := by rw [u.2.2.2.2.2]; have := u.1.1; have := u.2.2.1.pos; positivity
  apply Nat.le_of_mul_le_mul_right _ px
  calc
    Q*x 0 ≤ Q*(B*(x 0).gcd (x L)) := Nat.mul_le_mul_left _ b
    _ = B*(Q*(x 0).gcd (x L)) := by ring
    _ ≤ B*(2^(L+1)*(U D L c p e*x 0)) := Nat.mul_le_mul_left _ g
    _ = _ := by ring

end
end SigmaFlux

/- The marked ratio is never the actual ratio in an odd segment with square cofactors. -/

namespace SigmaFlux
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

open ArithmeticFunction

-- Adapted from the square step in PR #262203. Odd inputs suffice here.
lemma square_parity {n : ℕ} (odd : Odd n) (hs : IsSquare n) : Odd (σ 1 n) := by
  have nz := odd.pos.ne'
  have t : (σ 1 n : ZMod 2) = 1 := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul nz, Nat.cast_prod]
    apply prod_eq_one
    intro p hp
    have po : Odd p := odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    have pc : (p : ZMod 2) = 1 := by rw [← ZMod.natCast_mod p 2, Nat.odd_iff.mp po]; rfl
    obtain ⟨u,h⟩ := hs
    rw [←pow_two] at h
    simp [pc,h,Nat.factorization_pow,show (2 : ZMod 2) = 0 by decide]
  exact Nat.odd_iff.mpr ((ZMod.natCast_eq_natCast_iff (σ 1 n) 1 2).mp t)

theorem parity {B L D : ℕ} {x c p e : ℕ → ℕ} (ll : 0<L) (m : D<e 0)
    (h : ∀ i ≤ L, Term B (x i) (c i) (p i) (e i) ∧ Odd (x i) ∧ IsSquare (c i)) :
    U D L c p e*x 0 ≠ V D L c p e*x L := by
  have po (i : ℕ) (hi : i ≤ L) : Odd (p i) := by
    obtain ⟨⟨_,_,_,_,ep,eq⟩,odd,_⟩ := h i hi
    exact odd.of_dvd_nat (by rw [eq]; exact dvd_mul_of_dvd_right (dvd_pow_self _ ep.ne') _)
  have up : Odd (U D L c p e) := by
    unfold U
    apply Finset.prod_induction _ Odd (fun _ _ u v => u.mul v) (by decide : Odd (1:ℕ))
    intro i hi
    have l := (mem_range.mp hi).le
    obtain ⟨⟨_,_,_,_,_,eq⟩,odd,s⟩ := h i l
    have co : Odd (c i) := odd.of_dvd_nat (by rw [eq]; exact dvd_mul_right _ _)
    apply (square_parity co s).mul
    unfold base
    split
    · exact po i l
    · decide
  have ev : 2 ∣ V D L c p e := by
    apply dvd_trans _ (dvd_prod_of_mem (fun i => bot D (c i) (p i) (e i)) (mem_range.mpr ll))
    rw [bot,den,if_pos m]
    have := Nat.odd_iff.mp (po 0 ll.le)
    exact dvd_mul_of_dvd_right (by omega) _
  intro g
  have high := Nat.odd_iff.mp (up.mul (h 0 ll.le).2.1)
  rw [g] at high
  have d := dvd_mul_of_dvd_left ev (x L)
  omega

end
end SigmaFlux

/- The first repeat of a marked label charges every base at most once. -/

namespace SigmaFlux
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

open ArithmeticFunction

lemma duplicate {n D : ℕ} {p e : ℕ → ℕ} {S : Finset ℕ}
    (hs : S.card < ((range n).filter fun i => D < e i).card)
    (inS : ∀ i<n, D<e i → p i ∈ S) :
    ∃ a L : ℕ, 0<L ∧ a+L<n ∧ D<e a ∧ D<e (a+L) ∧ p a=p (a+L) ∧
      Set.InjOn (fun i => p (a+i))
        (↑((range L).filter fun i => D<e (a+i)) : Set ℕ) := by
  let F := (range n).filter fun i => D<e i
  have bad : ∃ j, j∈F ∧ ∃ i<j, i∈F ∧ p i=p j := by
    have w : Set.MapsTo p (↑F : Set ℕ) (↑S : Set ℕ) :=
      fun i hi => inS i (mem_range.mp (mem_filter.mp hi).1) (mem_filter.mp hi).2
    obtain ⟨a,ha,b,hb,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hs w
    rcases lt_or_gt_of_ne ne with l|l
    · exact ⟨b,hb,a,l,ha,eq⟩
    exact ⟨a,ha,b,l,hb,eq.symm⟩
  obtain ⟨jF,i,ij,iF,eq⟩ := Nat.find_spec bad
  have jk := mem_range.mp (mem_filter.mp jF).1
  refine ⟨i,Nat.find bad-i,by omega,by omega,(mem_filter.mp iF).2,?_,?_,?_⟩
  · rw [Nat.add_sub_of_le ij.le]; exact (mem_filter.mp jF).2
  · rwa [Nat.add_sub_of_le ij.le]
  intro a ha b hb f
  change p (i+a) = p (i+b) at f
  simp only [mem_coe,mem_filter,mem_range] at ha hb
  have u : i+a ∈ F := mem_filter.mpr ⟨mem_range.mpr (by omega),ha.2⟩
  have v : i+b ∈ F := mem_filter.mpr ⟨mem_range.mpr (by omega),hb.2⟩
  by_contra o
  rcases lt_or_gt_of_ne o with d|d
  · have t := Nat.find_min' bad (m:=i+b) ⟨v,i+a,by omega,u,f⟩
    omega
  have t := Nat.find_min' bad (m:=i+a) ⟨u,i+b,by omega,v,f.symm⟩
  omega

lemma cost {L D B : ℕ} {p e c : ℕ → ℕ} {S : Finset ℕ}
    (pr : ∀ q∈S, Nat.Prime q) (small : ∀ i<L, c i ≤ B)
    (inS : ∀ i<L, D<e i → p i ∈ S)
    (inj : Set.InjOn p (↑((range L).filter fun i => D<e i) : Set ℕ)) :
    U D L c p e ≤ (B^2)^L * (∏ q ∈ S, q) := by
  let F := (range L).filter fun i => D<e i
  have sub : F.image p ⊆ S := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    exact inS i (mem_range.mp (mem_filter.mp hi).1) (mem_filter.mp hi).2
  unfold U top base
  rw [prod_mul_distrib,←prod_filter]
  apply Nat.mul_le_mul
  · calc
      _ ≤ ∏ _ ∈ range L, B^2 := prod_le_prod' fun i hi =>
        (sigma_sq_bound _).trans (Nat.pow_le_pow_left (small _ (mem_range.mp hi)) _)
      _ = _ := by rw [prod_const,card_range]
  · have r := prod_le_prod_of_subset_of_one_le' (f:=fun q : ℕ => q) sub
      (fun q hs _ => (pr q hs).one_le)
    rwa [prod_image inj] at r

end
end SigmaFlux

/- A bound on the number of high exponents in an odd segment. -/

namespace SigmaFlux
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

open ArithmeticFunction

theorem exception {B Q D n : ℕ} {x c p e : ℕ → ℕ} {S : Finset ℕ}
    (dp : 0<D) (qp : 0<Q) (pr : ∀ r∈S, Nat.Prime r)
    (mono : Monotone x) (big : B*Q^D ≤ x 0)
    (data : ∀ i<n, Term B (x i) (c i) (p i) (e i) ∧ 1<c i)
    (mem : ∀ i<n, D<e i → p i ∈ S)
    (st : ∀ i<n, x (i+1)+1=σ 1 (x i))
    (many : S.card < ((range n).filter fun i => D<e i).card)
    (price : 2^n * ((B^2)^n * (∏ r ∈ S, r)) * B < Q) :
    ∃ a L : ℕ, 0<L ∧ a+L<n ∧ D<e a ∧ D<e (a+L) ∧ p a=p (a+L) ∧
      U D L (fun i => c (a+i)) (fun i => p (a+i)) (fun i => e (a+i)) * x a =
      V D L (fun i => c (a+i)) (fun i => p (a+i)) (fun i => e (a+i)) * x (a+L) := by
  obtain ⟨a,L,ll,ln,m,m',eq,inj⟩ := duplicate many mem
  have sm i (hi : i≤L) := (data (a+i) (by omega)).1.2.1
  have bp : 0<B := by have := sm 0 (by omega); have := (data _ (by omega : a+0<n)).2; omega
  have g := cost (c:=fun i => c (a+i)) (p:=fun i => p (a+i))
    (e:=fun i => e (a+i)) (L:=L) (D:=D) pr (fun i hi => sm _ hi.le)
    (fun i hi => mem _ (by omega : a+i<n)) inj
  refine ⟨a,L,ll,ln,m,m',eq,?_⟩
  by_contra ne
  have f := repeated (x:=fun i => x (a+i)) (c:=fun i => c (a+i))
    (p:=fun i => p (a+i)) (e:=fun i => e (a+i)) (L:=L)
    dp qp (fun i hi => ⟨(data _ (by omega : a+i<n)).1,(data _ (by omega : a+i<n)).2,
      big.trans (mono (Nat.zero_le _))⟩) (fun i hi => st (a+i) (by omega))
    (mono (by omega)) eq ne
  apply price.not_ge
  refine f.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul ?_ (g.trans ?_)))
  · exact Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) (by omega))

theorem count {B Q D n : ℕ} {x c p e : ℕ → ℕ} {S : Finset ℕ}
    (dp : 0<D) (qp : 0<Q) (pr : ∀ r∈S, Nat.Prime r)
    (mono : Monotone x) (big : B*Q^D ≤ x 0)
    (data : ∀ i<n, Term B (x i) (c i) (p i) (e i) ∧ 1<c i)
    (mem : ∀ i<n, D<e i → p i ∈ S)
    (st : ∀ i<n, x (i+1)+1=σ 1 (x i))
    (odd : ∀ i<n, Odd (x i) ∧ IsSquare (c i))
    (price : 2^n * ((B^2)^n * (∏ r ∈ S, r)) * B < Q) :
    ((range n).filter fun i => D<e i).card ≤ S.card := by
  by_contra! many
  obtain ⟨a,L,ll,ln,m,_,_,eq⟩ := exception dp qp pr mono big data mem st many price
  exact parity (x:=fun i => x (a+i)) (c:=fun i => c (a+i))
    (p:=fun i => p (a+i)) (e:=fun i => e (a+i)) ll m
    (fun i hi => ⟨(data _ (by omega : a+i<n)).1,odd _ (by omega : a+i<n)⟩) eq

end
end SigmaFlux

/- Comparing the repeat cost with an exponential in the prime cutoff. -/

namespace SigmaFlux
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

open ArithmeticFunction
open OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1_H2_R2 (scale)

def width (K Y : ℕ) := K * ((Nat.primesLE Y).card+1)
def tariff (K a : ℕ) := K+4*a*K+1+a+1
def rate (K a D : ℕ) := a + tariff K a * D

lemma exponent (Y : ℕ) : Y ≤ 4^Y :=
  (Nat.lt_two_pow_self (n:=Y)).le.trans (Nat.pow_le_pow_left (by decide) _)

lemma tariff_bound (K a : ℕ) {Y : ℕ} (yp : 0 < Y) :
    2^(width K Y) * (((Y^a)^2)^(width K Y) * (∏ p ∈ Nat.primesLE Y,p)) * Y^a <
      4^(tariff K a * Y) := by
  have c : (Nat.primesLE Y).card ≤ Y := by
    have h : Nat.primesLE Y ⊆ Icc 1 Y := by
      intro p hp
      obtain ⟨l,r⟩ := Nat.mem_primesLE.mp hp
      exact mem_Icc.mpr ⟨r.one_le,l⟩
    have g := card_le_card h
    rw [Nat.card_Icc] at g
    omega
  have h1 : 2^(width K Y) ≤ 4^(K*Y) := by
    rw [show 4=(2:ℕ)^2 by decide,←pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    rw [width,mul_left_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)
  have h2 : ((Y^a)^2)^(width K Y) ≤ 4^(4*a*K*Y) := by
    have g := Nat.pow_le_pow_left (scale Y) (a*2*K)
    simp only [←pow_mul] at g ⊢
    unfold width
    convert g using 2 <;> ring
  have h3 : (∏ p ∈ Nat.primesLE Y,p) ≤ 4^Y := primorial_le_four_pow _
  have h4 : Y^a ≤ 4^(a*Y) := by
    rw [mul_comm a,pow_mul]
    exact Nat.pow_le_pow_left (exponent Y) _
  refine (Nat.mul_le_mul (Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)) h4).trans_lt ?_
  simp only [←pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  unfold tariff
  nlinarith only [yp]

lemma room (K a D Y : ℕ) :
    Y^a * (4^(tariff K a * Y))^D ≤ 4^(rate K a D * Y) := by
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (exponent Y) a)).trans
  simp only [←pow_mul,←pow_add]
  exact le_of_eq (congrArg ((4:ℕ)^·) (by unfold rate;ring))

end
end SigmaFlux

/- A lower bound for a shifted geometric sum at its first-order root approximation. -/

namespace SigmaRoot
open Finset

lemma coefficient {m i : ℕ} (hm : 1 < m) (hi : i ≤ m) :
    ((m : ℝ)⁻¹) ^ (m-i) * (m.choose i : ℝ) ≤ 1 := by
  have hp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have b := Nat.choose_le_pow m (m-i)
  rw [Nat.choose_symm hi] at b
  rw [inv_pow, inv_mul_le_iff₀ (pow_pos hp _), mul_one]
  exact_mod_cast b

lemma zero_coeff {m : ℕ} (hm : 1 < m) : ((m : ℝ)⁻¹)^m ≤ 1/4 := by
  have h : 4 ≤ m^m := (show 4 ≤ 2^2 by decide).trans
    ((Nat.pow_le_pow_left hm _).trans (Nat.pow_le_pow_right (by omega) hm))
  rw [inv_pow, one_div]
  apply inv_anti₀ (by norm_num : (0:ℝ)<4)
  exact_mod_cast h

lemma shifted_gap {m : ℕ} {x b : ℝ} (hm : 1 < m) (hx : 0 ≤ x) (hb : 2 ≤ b) :
    (x + (m : ℝ)⁻¹)^m < (∑ i ∈ range (m+1), x^i) - 1/b := by
  rw [add_pow, sum_range_succ', sum_range_succ' (fun i => x^i)]
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one]
  have bound :
      ∑ i ∈ range m, x^(i+1) * (m:ℝ)⁻¹ ^ (m-(i+1)) * (m.choose (i+1) : ℝ)
        ≤ ∑ i ∈ range m, x^(i+1) := by
    apply sum_le_sum
    intro i hi
    rw [mul_assoc]
    exact mul_le_of_le_one_right (by positivity) (coefficient hm (mem_range.mp hi))
  linarith only [bound,zero_coeff hm,one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hb]

end SigmaRoot

/- Explicit first-order error bounds in the highest and lower degrees. -/

namespace SigmaRoot
open Finset

lemma tangent {s t : ℝ} (sp : 0 ≤ s) (tp : 0 < t) (m : ℕ) :
    m * (s - t) * t ^ m ≤ t * (s ^ m - t ^ m) := by
  have h := one_add_mul_sub_le_pow (show -(1 : ℝ) ≤ s/t by
    exact le_trans (by norm_num) (div_nonneg sp tp.le)) m
  rw [div_pow, le_div_iff₀ (pow_pos tp _)] at h
  have g := mul_le_mul_of_nonneg_left h tp.le
  have ht : t * (s/t) = s := by field_simp
  nlinarith only [g, congrArg (fun z => m * z * t^m) ht]

lemma sum_bound {p : ℝ} (hp : 1 ≤ p) (e : ℕ) :
    p * (∑ i ∈ range e, p ^ i) ≤ e * p ^ e := by
  rw [Finset.mul_sum]
  have h := Finset.sum_le_card_nsmul (range e) (fun i => p*p^i) (p^e)
    (fun i hi => by rw [← pow_succ']; exact pow_le_pow_right₀ hp (mem_range.mp hi))
  simpa only [card_range, nsmul_eq_mul] using h

lemma sum_sharp {p : ℝ} (hp : 1 ≤ p) {m : ℕ} (hm : 1 < m) :
    p^2 * (∑ i ∈ range m, p ^ i) ≤ (p + m) * p ^ m := by
  have pp : 0 ≤ p := by linarith
  have h := mul_le_mul_of_nonneg_left (sum_bound hp (m-1)) pp
  rw [← mul_assoc, ← pow_two, mul_left_comm p (↑(m-1 : ℕ) : ℝ), ← pow_succ',
    Nat.sub_add_cancel (show 1 ≤ m by omega), Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one] at h
  have g := pow_succ' p (m-1)
  rw [Nat.sub_add_cancel (show 1 ≤ m by omega)] at g
  rw [show range m = range (m-1+1) by rw [Nat.sub_add_cancel (show 1 ≤ m by omega)],
    Finset.sum_range_succ]
  nlinarith only [h,congrArg (fun z => p*z) g,pow_nonneg pp m]

lemma high_error {p s b : ℝ} {m : ℕ} (hp : 1 ≤ p) (sp : 0 ≤ s) (hb : 2 ≤ b)
    (hm : 1 < m) (v : s ^ m = (∑ i ∈ range (m+1), p^i) - 1/b) :
    0 < s - p - (m:ℝ)⁻¹ ∧ p * (s - p - (m:ℝ)⁻¹)^m ≤ 1 := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have pp : 0 < p := by linarith
  have l := shifted_gap hm pp.le hb
  rw [← v, pow_lt_pow_iff_left₀ (by positivity) sp (by omega)] at l
  have err : 0 < s - p - (m:ℝ)⁻¹ := by linarith
  refine ⟨err,?_⟩
  have h := tangent sp pp m
  rw [v, sum_range_succ] at h
  have u : m * (s-p) * p^m ≤ p * (∑ i ∈ range m, p^i) := by
    have bp : 0 < b := by linarith
    linarith only [h, show 0 ≤ p * (1/b) by positivity]
  have h₁ := mul_le_mul_of_nonneg_left u pp.le
  have h₂ : p * (m * (s-p)) ≤ p + m := by
    apply le_of_mul_le_mul_right _ (pow_pos pp m)
    nlinarith only [h₁,sum_sharp hp hm]
  have h₃ : p * (s - p - (m:ℝ)⁻¹) ≤ 1 := by
    apply le_of_mul_le_mul_left _ mp
    have hi : (m : ℝ) * (m : ℝ)⁻¹ = 1 := mul_inv_cancel₀ mp.ne'
    nlinarith only [h₂,congrArg (fun z => p*z) hi]
  have h₄ : s - p - (m:ℝ)⁻¹ ≤ 1 := by nlinarith only [h₃, mul_le_mul_of_nonneg_right hp err.le]
  have h₅ := pow_le_of_le_one err.le h₄ (show m ≠ 0 by omega)
  exact le_trans (mul_le_mul_of_nonneg_left h₅ pp.le) h₃

end SigmaRoot

/- One root estimate for every degree between one and the chosen maximum. -/

namespace SigmaRoot
open Finset

lemma low_error {p s t b : ℝ} {m e : ℕ} (hp : 1 ≤ p) (sp : 0 ≤ s) (tp : 0 < t) (hb : 2 ≤ b)
    (he : 0 < e) (em : e < m) (ht : t ^ m = p ^ e)
    (v : s ^ m = (∑ i ∈ range (e+1), p^i) - 1/b) :
    0 < s - t ∧ p * (s - t)^m ≤ 1 := by
  have pp : 0 < p := by linarith
  have bp : 0 < b := by linarith
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  rw [sum_range_succ] at v
  have one : 1 ≤ ∑ i ∈ range e, p^i := by
    simpa using Finset.single_le_sum (f:=fun i => p^i) (fun _ _ => pow_nonneg pp.le _)
      (mem_range.mpr he)
  have h : t < s := by
    rw [← pow_lt_pow_iff_left₀ tp.le sp (show m ≠ 0 by omega), ht, v]
    linarith only [one,one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hb]
  have st := sub_pos.mpr h
  refine ⟨st,?_⟩
  have bound : p * (s - t) ≤ t := by
    have up := mul_le_mul_of_nonneg_left (tangent sp tp m) pp.le
    have g := mul_le_mul_of_nonneg_left (sum_bound hp e) tp.le
    have k := (show (e:ℝ) ≤ m by exact_mod_cast em.le)
    have l := mul_le_mul_of_nonneg_right k (show 0 ≤ t*p^e by positivity)
    rw [ht,v] at up
    apply le_of_mul_le_mul_right _ (show 0 < m*p^e by positivity)
    nlinarith only [up,g,l,show 0 ≤ p*t*(1/b) by positivity]
  have bd := pow_le_pow_left₀ (show 0 ≤ p*(s-t) by positivity) bound m
  rw [mul_pow, ht] at bd
  apply le_of_mul_le_mul_left _ (pow_pos pp e)
  rw [← mul_assoc, ← pow_succ, mul_one]
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp em) (pow_nonneg st.le m)) bd

noncomputable def root (m : ℕ) (x : ℝ) : ℝ := x ^ (m:ℝ)⁻¹

lemma root_pow {m : ℕ} {x : ℝ} (hm : 0 < m) (hx : 0 ≤ x) :
    root m x ^ m = x := Real.rpow_inv_natCast_pow hx hm.ne'

lemma pow_root {m : ℕ} {x : ℝ} (hm : 0 < m) (hx : 0 ≤ x) :
    root m (x ^ m) = x := Real.pow_rpow_inv_natCast hx hm.ne'

lemma root_pos {x : ℝ} (hx : 0 < x) (m : ℕ) :
    0 < root m x := Real.rpow_pos_of_pos hx _

lemma error {p s b : ℝ} {m e : ℕ} (hp : 1 ≤ p) (sp : 0 ≤ s) (hb : 2 ≤ b)
    (hm : 1 < m) (he : 0 < e) (em : e ≤ m)
    (v : s ^ m = (∑ i ∈ range (e+1), p^i) - 1/b) :
    let h := s - root m (p^e) - (if e=m then (m:ℝ)⁻¹ else 0)
    0 < h ∧ p * h^m ≤ 1 := by
  have pp : 0 < p := by linarith
  have mp : 0 < m := by omega
  dsimp only
  rcases em.eq_or_lt with rfl | l
  · simpa only [pow_root mp pp.le, if_true] using high_error hp sp hb hm v
  · rw [if_neg l.ne, sub_zero]
    exact low_error hp sp (root_pos (pow_pos pp _) _) hb he l
      (root_pow mp (pow_nonneg pp.le _)) v

end SigmaRoot

/- The real root of a product of a small cofactor and a prime power
obeys a one-sided affine estimate. -/

namespace SigmaRoot

structure Rule where
  gain : ℕ
  base : ℕ
  degree : ℕ
  gain_ge : 2 ≤ gain
  base_pos : 0 < base
  degree_pos : 0 < degree

noncomputable def slope (m : ℕ) (r : Rule) : ℝ :=
  root m ((r.gain:ℝ)/r.base)

noncomputable def shift (m : ℕ) (r : Rule) : ℝ :=
  if r.degree = m then (m:ℝ)⁻¹ else 0

lemma slope_pos (m : ℕ) (r : Rule) : 0 < slope m r :=
  root_pos (div_pos (by exact_mod_cast (show 0 < r.gain from lt_of_lt_of_le (by decide) r.gain_ge))
    (by exact_mod_cast r.base_pos)) _

lemma slope_pow {m : ℕ} (mp : 0 < m) (r : Rule) :
    (slope m r)^m = (r.gain:ℝ)/r.base :=
  root_pow mp (by positivity)

lemma shift_nonneg (m : ℕ) (r : Rule) : 0 ≤ shift m r := by
  unfold shift
  split <;> positivity

def Edge (m : ℕ) (r : Rule) (x y : ℝ) : Prop :=
  r.degree ≤ m ∧ 0 < y ∧ ∃ p : ℝ, 1 ≤ p ∧ x = root m (p^r.degree) ∧
    (r.base:ℝ)*y^m + 1 = r.gain * ∑ i ∈ Finset.range (r.degree+1), p^i

lemma affine {m : ℕ} {r : Rule} {x y : ℝ} (hm : 1 < m) (h : Edge m r x y) :
    ∃ δ : ℝ, 0 < δ ∧ x * δ^m ≤ 1 ∧ y = slope m r * (x + shift m r + δ) := by
  obtain ⟨le,yp,p,hp,hx,eqn⟩ := h
  have pp : 0 < p := by linarith
  have mp : 0 < m := by omega
  have a := slope_pos m r
  have d : (2:ℝ) ≤ r.gain := by exact_mod_cast r.gain_ge
  have dp : (0:ℝ) < r.gain := by linarith
  have cp : (0:ℝ) < r.base := by exact_mod_cast r.base_pos
  have v : (y/slope m r)^m = (∑ i ∈ Finset.range (r.degree+1), p^i) - 1/r.gain := by
    rw [div_pow,slope_pow mp]
    field_simp
    linarith only [eqn]
  have gap := error hp (div_nonneg yp.le a.le) d hm r.degree_pos le v
  rw [← hx] at gap
  let δ := (y/slope m r) - x - shift m r
  have t : x ≤ p := by
    rw [hx, ← pow_le_pow_iff_left₀ (root_pos (pow_pos pp _) m).le pp.le mp.ne',
      root_pow mp (pow_nonneg pp.le _)]
    exact pow_le_pow_right₀ hp le
  have dp' : 0 < δ := gap.1
  refine ⟨δ, dp', (mul_le_mul_of_nonneg_right t (pow_nonneg dp'.le _)).trans gap.2, ?_⟩
  have h : x+shift m r+δ = y/slope m r := by dsimp [δ]; ring
  rw [h,mul_div_cancel₀ _ a.ne']

lemma step_approx {m : ℕ} {r : Rule} {x y ε : ℝ}
    (hm : 1 < m) (h : Edge m r x y) (ep : 0 < ε) (large : (slope m r / ε)^m < x) :
    slope m r * (x+shift m r) < y ∧ y < slope m r * (x+shift m r) + ε := by
  have a := slope_pos m r
  obtain ⟨δ, dp, bd, eq⟩ := affine hm h
  have small : slope m r * δ < ε := by
    by_contra! big
    have lg : (1:ℝ) ≤ slope m r / ε * δ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ep, one_mul]
      exact big
    have b := one_le_pow₀ lg (n:=m)
    rw [mul_pow] at b
    exact (not_lt_of_ge bd) (b.trans_lt (mul_lt_mul_of_pos_right large (pow_pos dp _)))
  rw [eq, mul_add (slope m r) _ δ]
  exact ⟨lt_add_of_pos_right _ (mul_pos a dp), add_lt_add_right small _⟩

end SigmaRoot

/- Approximation along an arbitrary finite string of rules.
The total error is strictly positive on every nonempty string. -/

namespace SigmaRoot

inductive Path (m : ℕ) : List Rule → ℝ → ℝ → Prop
  | nil (x : ℝ) : Path m [] x x
  | cons {r w x y z} : Edge m r x y → Path m w y z → Path m (r::w) x z

noncomputable def scale (m : ℕ) (w : List Rule) : ℝ :=
  (w.map (slope m)).prod

noncomputable def offset (m : ℕ) : List Rule → ℝ
  | [] => 0
  | r :: w => scale m w * slope m r * shift m r + offset m w

lemma scale_pos (m : ℕ) (w : List Rule) : 0 < scale m w := by
  induction w with
  | nil => simp [scale]
  | cons r w ih => simpa [scale] using mul_pos (slope_pos m r) ih

lemma scale_cons (m : ℕ) (r : Rule) (w : List Rule) :
    scale m (r::w) = slope m r * scale m w := by simp [scale]

lemma path_strict {m : ℕ} {w : List Rule} {x y : ℝ} (hm : 1 < m) (t : Path m w x y) :
    scale m w * x + offset m w ≤ y ∧ (w ≠ [] → scale m w * x + offset m w < y) := by
  induction t with
  | nil z => simp [scale,offset]
  | @cons r w x y z a _ ih =>
    obtain ⟨δ,d,_,e⟩ := affine hm a
    have h := mul_pos (mul_pos (scale_pos m w) (slope_pos m r)) d
    have l : scale m (r::w)*x + offset m (r::w) < z := by
      rw [scale_cons,offset]
      have v := ih.1
      rw [e] at v
      linarith only [h,v]
    exact ⟨l.le,fun _ => l⟩

lemma path_close {m : ℕ} (hm : 1 < m) (w : List Rule) (ε : ℝ) (ep : 0 < ε) :
    ∃ T : ℝ, ∀ x y, Path m w x y → T < x → y < scale m w * x + offset m w + ε := by
  induction w generalizing ε with
  | nil =>
    refine ⟨0,fun x y t _ => ?_⟩
    cases t
    simpa [scale,offset]
  | cons r w ih =>
    obtain ⟨T,hT⟩ := ih (ε/2) (by positivity)
    let η := ε/2 / scale m w
    have sp := scale_pos m w
    have hp := slope_pos m r
    have hη : 0 < η := div_pos (by positivity) sp
    refine ⟨max ((slope m r / η)^m) (T/slope m r),?_⟩
    intro x z path large
    obtain ⟨l₁,l₂⟩ := max_lt_iff.mp large
    cases path with
    | @cons _ _ _ y _ edge tail =>
      obtain ⟨left,right⟩ := step_approx hm edge hη l₁
      have ly : T < y := by
        rw [div_lt_iff₀ hp] at l₂
        nlinarith only [l₂,left,mul_nonneg hp.le (shift_nonneg m r)]
      have l := hT y z tail ly
      have g := mul_lt_mul_of_pos_left right sp
      have eq : scale m w * η = ε/2 := mul_div_cancel₀ _ sp.ne'
      rw [scale_cons,offset]
      linarith only [l,g,eq]

lemma rational_gap {a b : ℕ} {s : ℝ} (bp : 0 < b) (ha : s*b = a) (u : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y : ℕ, s*x+u < y → s*x+u+ε ≤ y := by
  let v := u * (b:ℝ)
  let c : ℤ := ⌊v⌋ + 1
  have bc : 0 < (b:ℝ) := by exact_mod_cast bp
  have vc : v < (c:ℝ) := by simp [c]
  refine ⟨((c:ℝ)-v)/b, div_pos (sub_pos.mpr vc) bc, ?_⟩
  intro x y h
  have l : v < ((y:ℤ)*b - (a:ℤ)*x : ℤ) := by
    push_cast
    dsimp only [v]
    nlinarith only [mul_lt_mul_of_pos_right h bc,congrArg (fun z => z*(x:ℝ)) ha]
  have k : c ≤ (y:ℤ)*b - (a:ℤ)*x := Int.add_one_le_iff.mpr (Int.floor_lt.mpr l)
  have kr : (c:ℝ) ≤ (y:ℝ)*b - (a:ℝ)*x := by exact_mod_cast k
  rw [← le_sub_iff_add_le',div_le_iff₀ bc]
  dsimp only [v]
  nlinarith only [kr,congrArg (fun z => z*(x:ℝ)) ha]

theorem word_bound {m : ℕ} {w : List Rule} (hm : 1 < m) (ne : w ≠ [])
    {a b : ℕ} (bp : 0 < b) (h : scale m w * b = a) :
    ∃ T : ℝ, ∀ x y : ℕ, Path m w x y → (x:ℝ) ≤ T := by
  obtain ⟨ε,ep,gap⟩ := rational_gap bp h (offset m w)
  obtain ⟨T,hT⟩ := path_close hm w ε ep
  refine ⟨T,?_⟩
  intro x y t
  exact le_of_not_gt fun l => (not_le_of_gt (hT x y t l)) (gap x y ((path_strict hm t).2 ne))

end SigmaRoot

/- A bound uniform in words of a fixed length over a fixed finite alphabet. -/

namespace SigmaRoot
open Finset
variable {ι : Type*}

def chunk (f : ℕ → ι) (i : ℕ) : ℕ → List ι
  | 0 => []
  | k+1 => f i :: chunk f (i+1) k

lemma length_chunk (f : ℕ → ι) (i k : ℕ) : (chunk f i k).length = k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp [chunk,ih]

lemma chunk_add (f : ℕ → ι) (i k l : ℕ) :
    chunk f i (k+l) = chunk f i k ++ chunk f (i+k) l := by
  induction k generalizing i with
  | zero => simp [chunk]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [chunk,List.cons_append,ih]
    rw [show i+1+k=i+(k+1) by omega]

variable [Fintype ι] [DecidableEq ι]

lemma product_counts (R : ι → Rule) (w : List ι) (m : ℕ) :
    scale m (w.map R) = ∏ i, (slope m (R i))^(w.count i) := by
  induction w with
  | nil => simp [scale]
  | cons a w ih =>
    change slope m (R a) * scale m (w.map R) = _
    rw [ih]
    simp only [List.count_cons,pow_add,Finset.prod_mul_distrib]
    simp [mul_comm]

lemma rational (R : ι → Rule) {w : List ι} {m : ℕ} (mp : 0 < m)
    (dvd : ∀ j, m ∣ w.count j) : ∃ a b : ℕ, 0 < b ∧ scale m (w.map R) * b = a := by
  choose v eq using (show ∀ j, ∃ b, w.count j = m*b from dvd)
  refine ⟨∏ j, (R j).gain^(v j), ∏ j, (R j).base^(v j),
    Finset.prod_pos (fun j _ => pow_pos (R j).base_pos _),?_⟩
  rw [product_counts,Nat.cast_prod,Nat.cast_prod,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [eq j,pow_mul,slope_pow mp]
  push_cast
  have nz : (R j).base ≠ 0 := (R j).base_pos.ne'
  rw [div_pow]
  field_simp

def words : ℕ → Finset (List ι)
  | 0 => {[]}
  | k+1 => insert [] (Finset.univ.biUnion fun a => (words k).image (List.cons a))

lemma word_mem {w : List ι} {k : ℕ} (h : w.length ≤ k) : w ∈ words k := by
  induction k generalizing w with
  | zero => simp_all [words]
  | succ k ih =>
    cases w with
    | nil => simp [words]
    | cons a w =>
      rw [words]
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨a,mem_univ _,
        mem_image.mpr ⟨w,ih (by simpa using h),rfl⟩⟩)

theorem uniform_bound (R : ι → Rule) (L D : ℕ) :
    ∃ H : ℕ, ∀ (w : List ι) (m : ℕ), w ≠ [] → w.length ≤ L →
      1 < m → m ≤ D → (∀ j, m ∣ w.count j) →
        ∀ x y : ℕ, Path m (w.map R) x y → x ≤ H := by
  classical
  let good (v : List ι × ℕ) (h : ℕ) := v.1 ≠ [] → 1 < v.2 → (∀ j, v.2 ∣ v.1.count j) →
    ∀ x y : ℕ, Path v.2 (v.1.map R) x y → x ≤ h
  have each (v : List ι × ℕ) : ∃ h, good v h := by
    obtain ⟨w,m⟩ := v
    by_cases ok : w ≠ [] ∧ 1 < m ∧ ∀ j, m ∣ w.count j
    · obtain ⟨ne,hm,div⟩ := ok
      obtain ⟨a,b,bp,eq⟩ := rational R (show 0 < m by omega) div
      obtain ⟨t,ht⟩ := word_bound hm (by simpa using ne : w.map R ≠ []) bp eq
      obtain ⟨n,hn⟩ := exists_nat_gt t
      exact ⟨n,fun _ _ _ x y h => by exact_mod_cast ((ht x y h).trans hn.le)⟩
    · exact ⟨0,fun a b c => (ok ⟨a,b,c⟩).elim⟩
  choose h hh using each
  refine ⟨((words L : Finset (List ι)) ×ˢ range (D+1)).sup h,?_⟩
  intro w m ne len hm md div x y path
  exact (hh (w,m) ne hm div x y path).trans (le_sup
    (mem_product.mpr ⟨word_mem len,mem_range.mpr (by change m < D+1; omega)⟩))

end SigmaRoot

/- A combinatorial bound independent of the length of a block.
Record every color still visible to the left without a higher intervening degree. -/

namespace SigmaRoot
open Finset

theorem visible {α : Type*} [Fintype α] (c : ℕ → α) (d : α → ℕ) (L : ℕ)
    (big : 2 ^ Fintype.card α < ((range (L+1)).filter (fun i => 1 < d (c i))).card) :
    ∃ a b : ℕ, a < b ∧ b ≤ L ∧ 1 < d (c b) ∧ c a = c b ∧
      ∀ j ∈ Icc a b, d (c j) ≤ d (c b) := by
  classical
  let seen (i : ℕ) : Finset α := univ.filter (fun z => ∃ a ≤ i, c a = z ∧
    ∀ j ∈ Icc a i, d (c j) ≤ d z)
  let S := (range (L+1)).filter (fun i => 1 < d (c i))
  have bound : (univ : Finset (Finset α)).card < S.card := by
    simpa only [card_univ,Fintype.card_finset] using big
  obtain ⟨i,hi,j,hj,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to bound
    (f:=seen) (fun _ _ => mem_univ _)
  wlog lt : i < j generalizing i j
  · exact this j hj i hi ne.symm eq.symm (by omega)
  have right : j ∈ Ioc i j := mem_Ioc.mpr ⟨lt,le_rfl⟩
  obtain ⟨b,hb,maxb⟩ := (Ioc i j).exists_max_image (fun t => d (c t)) ⟨j,right⟩
  obtain ⟨ib,bj⟩ := mem_Ioc.mp hb
  have h : c b ∈ seen j := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,b,bj,rfl,?_⟩
    intro t ht
    obtain ⟨l,u⟩ := mem_Icc.mp ht
    exact maxb _ (mem_Ioc.mpr ⟨lt_of_lt_of_le ib l,u⟩)
  rw [← eq] at h
  obtain ⟨a,ai,ab,top⟩ := (mem_filter.mp h).2
  have jl := mem_range.mp (mem_filter.mp hj).1
  refine ⟨a,b,by omega,by omega,((mem_filter.mp hj).2.trans_le (maxb j right)),ab,?_⟩
  intro t ht
  obtain ⟨l,u⟩ := mem_Icc.mp ht
  rcases le_or_gt t i with left | large
  · exact top t (mem_Icc.mpr ⟨l,left⟩)
  · exact maxb t (mem_Ioc.mpr ⟨large,u.trans bj⟩)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem degree_pair (R : ι → Rule) (f : ℕ → ι) (L D : ℕ)
    (cap : ∀ i ≤ L, (R (f i)).degree ≤ D)
    (big : 2 ^ Fintype.card (ι × (ι → Fin (D+1))) <
      ((range (L+1)).filter (fun i => 1 < (R (f i)).degree)).card) :
    ∃ a k m : ℕ, 0 < k ∧ a+k ≤ L ∧ 1 < m ∧ m ≤ D ∧ (R (f a)).degree = m ∧
      (R (f (a+k))).degree = m ∧ (∀ i ∈ Icc a (a+k), (R (f i)).degree ≤ m) ∧
      ∀ j, m ∣ (chunk f a k).count j := by
  let c : ℕ → ι × (ι → Fin (D+1)) := fun i => (f i,fun j =>
    ⟨((chunk f 0 i).count j % (R (f i)).degree) % (D+1),Nat.mod_lt _ (by omega)⟩)
  obtain ⟨a,b,ab,bl,mb,eq,top⟩ := visible c (fun z => (R z.1).degree) L big
  change 1 < (R (f b)).degree at mb
  have same : f a = f b := congrArg Prod.fst eq
  have bk : a+(b-a) = b := by omega
  refine ⟨a,b-a,(R (f b)).degree,by omega,by omega,mb,cap b bl,by rw [same],by rw [bk],
    by rw [bk]; exact top,?_⟩
  intro j
  have e := congrArg Fin.val (congrFun (congrArg Prod.snd eq) j)
  dsimp only [c] at e
  have le := cap b bl
  have lo := Nat.mod_lt ((chunk f 0 a).count j) (R (f b)).degree_pos
  have hi := Nat.mod_lt ((chunk f 0 b).count j) (R (f b)).degree_pos
  rw [same,Nat.mod_eq_of_lt (show (chunk f 0 a).count j % (R (f b)).degree < D+1 by omega),
    Nat.mod_eq_of_lt (show (chunk f 0 b).count j % (R (f b)).degree < D+1 by omega)] at e
  have add : (chunk f 0 b).count j = (chunk f 0 a).count j + (chunk f a (b-a)).count j := by
    simpa only [bk,zero_add,List.count_append] using congrArg (List.count j) (chunk_add f 0 a (b-a))
  apply Nat.modEq_zero_iff_dvd.mp
  apply Nat.ModEq.add_left_cancel (Nat.ModEq.refl ((chunk f 0 a).count j))
  rw [← add, Nat.add_zero]
  exact e.symm

end SigmaRoot

/- Counting positions of degree at least two in a finite sequence of rules. -/

namespace SigmaRoot
open Finset
variable {ι : Type*}

lemma raw_path (R : ι → Rule) (f : ℕ → ι) (p : ℕ → ℕ) {m a k : ℕ}
    (hm : 1 < m) (pos : ∀ i ∈ Icc a (a+k), 0 < p i)
    (maximal : ∀ i ∈ Icc a (a+k), (R (f i)).degree ≤ m)
    (edge : ∀ i ∈ Ico a (a+k), (R (f i)).base * (p (i+1))^(R (f (i+1))).degree + 1 =
      (R (f i)).gain * ∑ j ∈ range ((R (f i)).degree+1), (p i)^j) :
    Path m ((chunk f a k).map R) (root m ((p a:ℝ)^(R (f a)).degree))
      (root m ((p (a+k):ℝ)^(R (f (a+k))).degree)) := by
  induction k generalizing a with
  | zero => exact Path.nil _
  | succ k ih =>
    have eq := edge a (mem_Ico.mpr ⟨le_rfl,by omega⟩)
    have ap : 0 < (p a:ℝ) := by exact_mod_cast pos a (mem_Icc.mpr ⟨le_rfl,by omega⟩)
    have np : 0 < (p (a+1):ℝ) := by
      exact_mod_cast pos (a+1) (mem_Icc.mpr ⟨by omega,by omega⟩)
    have ed : Edge m (R (f a)) (root m ((p a:ℝ)^(R (f a)).degree))
        (root m ((p (a+1):ℝ)^(R (f (a+1))).degree)) := by
      refine ⟨maximal _ (mem_Icc.mpr ⟨le_rfl,by omega⟩),
        root_pos (pow_pos np _) _, p a, ?_, rfl, ?_⟩
      · exact_mod_cast (show 1 ≤ p a from pos a (mem_Icc.mpr ⟨le_rfl,by omega⟩))
      · rw [root_pow (show 0 < m by omega) (pow_nonneg np.le _)]
        exact_mod_cast eq
    rw [chunk,List.map_cons,show a+(k+1) = a+1+k by omega]
    apply Path.cons ed
    refine ih (a:=a+1) ?_ ?_ ?_
    · intro i h
      exact pos i (by simp only [mem_Icc] at h ⊢; omega)
    · intro i h
      exact maximal i (by simp only [mem_Icc] at h ⊢; omega)
    · intro i h
      exact edge i (by simp only [mem_Ico] at h ⊢; omega)

variable [Fintype ι] [DecidableEq ι]

theorem rule_count (R : ι → Rule) (L D : ℕ) :
    ∃ H : ℕ, ∀ (f : ℕ → ι) (p : ℕ → ℕ), (∀ i ≤ L, H < p i) →
      (∀ i ≤ L, (R (f i)).degree ≤ D) →
      (∀ i < L, (R (f i)).base * (p (i+1))^(R (f (i+1))).degree + 1 =
        (R (f i)).gain * ∑ j ∈ range ((R (f i)).degree+1), (p i)^j) →
      ((range (L+1)).filter (fun i => 1 < (R (f i)).degree)).card ≤
        2 ^ Fintype.card (ι × (ι → Fin (D+1))) := by
  obtain ⟨H,hH⟩ := uniform_bound R L D
  refine ⟨H,?_⟩
  intro f p large cap edge
  by_contra! bad
  obtain ⟨a,k,m,kp,lim,hm,md,left,right,top,dvd⟩ := degree_pair R f L D cap bad
  have pos (i : ℕ) (hi : i ∈ Icc a (a+k)) : 0 < p i :=
    lt_of_le_of_lt (Nat.zero_le H) (large _ ((mem_Icc.mp hi).2.trans lim))
  have t := raw_path R f p hm pos top
    (fun i hi => edge _ ((mem_Ico.mp hi).2.trans_le lim))
  rw [left,right,pow_root (by omega) (by positivity),pow_root (by omega) (by positivity)] at t
  have ne : chunk f a k ≠ [] := by
    intro z
    have h := length_chunk f a k
    rw [z,List.length_nil] at h
    omega
  exact (not_le_of_gt (large a (by omega)))
    (hH (chunk f a k) m ne (by rw [length_chunk]; omega) hm md dvd (p a) (p (a+k)) t)

end SigmaRoot

/- An absolute bound independent of the window length for locations
with a nonsimple dominant prime power in sufficiently high windows. -/

namespace SigmaRoot
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

def rule {B D : ℕ} (v : Fin (B+1) × Fin (B+1) × Fin (D+1)) : Rule where
  gain := max 2 (σ 1 v.1.val)
  base := max 1 v.2.1.val
  degree := max 1 v.2.2.val
  gain_ge := le_max_left ..
  base_pos := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  degree_pos := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)

lemma sigma_ge_two {c : ℕ} (hc : 1 < c) : 2 ≤ σ 1 c := by
  rw [sigma_one_apply]
  have h : c ∈ c.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩
  exact le_trans hc (Finset.single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) h)

theorem bounded_positions (B D : ℕ) :
    ∃ K : ℕ, ∀ L : ℕ, ∃ N : ℕ, ∀ x c p e : ℕ → ℕ,
      (∀ i ≤ L, N < x i) → (∀ i < L, x (i+1)+1 = σ 1 (x i)) →
      (∀ i ≤ L, 1 < c i ∧ c i ≤ B ∧ (p i).Prime ∧ (c i).Coprime (p i) ∧
        0 < e i ∧ e i ≤ D ∧ x i = c i * p i ^ e i) →
      ((range (L+1)).filter (fun i => 1 < e i)).card ≤ K := by
  let A := Fin (B+1) × Fin (B+1) × Fin (D+1)
  let R : A → Rule := rule
  refine ⟨2 ^ Fintype.card (A × (A → Fin (D+1))),?_⟩
  intro L
  obtain ⟨H,hH⟩ := rule_count R L D
  refine ⟨B * (H+1)^D,?_⟩
  intro x c p e high step data
  let f : ℕ → A := fun i =>
    (⟨c i % (B+1),Nat.mod_lt _ (by omega)⟩,
     ⟨c (i+1) % (B+1),Nat.mod_lt _ (by omega)⟩,
     ⟨e i % (D+1),Nat.mod_lt _ (by omega)⟩)
  have large (i : ℕ) (hi : i ≤ L) : H < p i := by
    obtain ⟨_,cb,_,_,_,ed,eq⟩ := data i hi
    by_contra! bad
    apply not_le_of_gt (high i hi)
    rw [eq]
    exact Nat.mul_le_mul cb ((Nat.pow_le_pow_left (show p i ≤ H+1 by omega) _).trans
      (Nat.pow_le_pow_right (by omega) ed))
  have deg (i : ℕ) (hi : i ≤ L) : (R (f i)).degree = e i := by
    obtain ⟨_,_,_,_,ep,ed,_⟩ := data i hi
    change max 1 (e i % (D+1)) = _
    rw [Nat.mod_eq_of_lt (by omega),max_eq_right ep]
  have cap (i : ℕ) (hi : i ≤ L) : (R (f i)).degree ≤ D := by
    rw [deg i hi]
    exact (data i hi).2.2.2.2.2.1
  have edge (i : ℕ) (hi : i < L) :
      (R (f i)).base * (p (i+1))^(R (f (i+1))).degree + 1 =
        (R (f i)).gain * ∑ j ∈ range ((R (f i)).degree+1), (p i)^j := by
    obtain ⟨cg,cb,pr,cp,_,_,val⟩ := data i hi.le
    obtain ⟨ng,nb,_,_,_,_,nval⟩ := data (i+1) hi
    have b : (R (f i)).base = c (i+1) := by
      change max 1 (c (i+1) % (B+1)) = _
      rw [Nat.mod_eq_of_lt (by omega),max_eq_right (by omega)]
    have g : (R (f i)).gain = σ 1 (c i) := by
      change max 2 (σ 1 (c i % (B+1))) = _
      rw [Nat.mod_eq_of_lt (by omega),max_eq_right (sigma_ge_two cg)]
    rw [b,g,deg i hi.le,deg (i+1) hi,← nval,step i hi,val,
      isMultiplicative_sigma.map_mul_of_coprime (cp.pow_right _),sigma_one_apply_prime_pow pr]
  have eq : (range (L+1)).filter (fun i => 1 < e i) =
      (range (L+1)).filter (fun i => 1 < (R (f i)).degree) :=
    Finset.filter_congr fun i hi => by rw [deg i (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [eq]
  exact hH f p large cap edge

end SigmaRoot

/- Three small prime squares can only occur in a restricted order. -/
namespace SigmaTriple
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def label (r : ℕ) : Prop := r = 5 ∨ r = 11 ∨ r = 17

def rank (r s : ℕ) : ℕ :=
  if r = 5 ∨ s = 5 then (if r = 17 ∨ s = 17 then 0 else 1) else 2

def Holds (x r : ℕ) : Prop :=
  label r ∧ ∃ p : ℕ, p.Prime ∧ 977 < p ∧ x = r^2 * p

def Move (r x y : ℕ) : Prop := r^2 * (y+1) = (r^2+r+1)*(x+r^2)

lemma is_prime {r : ℕ} (h : label r) : r.Prime ∧ r ≤ 17 := by
  rcases h with rfl|rfl|rfl <;> decide

lemma facts {x r : ℕ} (h : Holds x r) {q : ℕ} (pr : q.Prime) (bd : q ≤ 977) :
    q ∣ x ↔ q = r := by
  obtain ⟨a,p,hp,pg,rfl⟩ := h
  constructor
  · intro d
    rcases pr.dvd_mul.mp d with v|v
    · exact (Nat.prime_dvd_prime_iff_eq pr (is_prime a).1).mp (pr.dvd_of_dvd_pow v)
    · have := (Nat.prime_dvd_prime_iff_eq pr hp).mp v
      omega
  · rintro rfl
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _

lemma data {x y r : ℕ} (h : Holds x r) (t : y+1 = σ 1 x) :
    ∃ p : ℕ, p.Prime ∧ 977 < p ∧ x = r^2*p ∧ y+1 = (r^2+r+1)*(p+1) := by
  obtain ⟨a,p,pr,b,rfl⟩ := h
  obtain ⟨rp,rb⟩ := is_prime a
  have cp := ((Nat.coprime_primes rp pr).mpr (by omega)).pow_left 2
  rw [isMultiplicative_sigma.map_mul_of_coprime cp,sigma_one_apply_prime_pow rp] at t
  have pp : σ 1 p = p+1 := by
    simpa [Finset.sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) pr
  refine ⟨p,pr,b,rfl,?_⟩
  rw [t,pp]
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,pow_zero,pow_one]
  ring

lemma move {x y r : ℕ} (h : Holds x r) (t : y+1 = σ 1 x) : Move r x y := by
  obtain ⟨p,_,_,v,w⟩ := data h t
  unfold Move
  rw [v,w]
  ring

lemma distinct {x y r s : ℕ} (h : Holds x r) (g : Holds y s) (t : y+1 = σ 1 x) : r ≠ s := by
  obtain ⟨rp,rb⟩ := is_prime h.1
  rintro rfl
  obtain ⟨p,pr,bd,_,w⟩ := data h t
  have d := (facts g rp (by omega)).mpr rfl
  have eq : (r:ZMod r) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr dvd_rfl
  have u := congrArg (fun n : ℕ => (n : ZMod r)) w
  push_cast at u
  rw [eq,(ZMod.natCast_eq_zero_iff ..).mpr d] at u
  have hit : (p:ZMod r) = 0 := by linear_combination -u
  have := (Nat.prime_dvd_prime_iff_eq rp pr).mp ((ZMod.natCast_eq_zero_iff ..).mp hit)
  omega

lemma Move.modulo {r x y : ℕ} (m : Move r x y) (q : ℕ) :
    (r:ZMod q)^2 * ((y:ZMod q)+1) = ((r:ZMod q)^2+r+1)*((x:ZMod q)+r^2) := by
  unfold Move at m
  have a := congrArg (fun n : ℕ => (n:ZMod q)) m
  push_cast at a
  exact a

lemma avoid7 {x y z u r s : ℕ} (h : Holds u r) (t : y+1 = σ 1 x) (hx : Holds x 11)
    (m : Move s y z) (n : Move (if s = 5 then 17 else 5) z u) (hs : s=5 ∨ s=17) : False := by
  obtain ⟨p,_,_,_,w⟩ := data hx t
  have no : ¬7 ∣ u := by
    rw [facts h (by decide : Nat.Prime 7) (by decide)]
    rcases h.1 with h|h|h <;> omega
  apply no
  apply (ZMod.natCast_eq_zero_iff ..).mp
  have h₁ : (y:ZMod 7)+1 = (11^2+11+1)*((p:ZMod 7)+1) := by
    have a := congrArg (fun n : ℕ => (n:ZMod 7)) w
    push_cast at a
    exact a
  have ye : (y:ZMod 7) = -1 := (by
    decide : ∀ a b : ZMod 7, a+1=(11^2+11+1)*(b+1) → a = -1) _ _ h₁
  have a := m.modulo 7
  have b := n.modulo 7
  rw [ye] at a
  rcases hs with rfl|rfl
  · have l : ∀ z u : ZMod 7, 5^2*(z+1)=(5^2+5+1)*(-1+5^2) →
        17^2*(u+1)=(17^2+17+1)*(z+17^2) → u=0 := by decide
    exact l _ _ a b
  · have l : ∀ z u : ZMod 7, 17^2*(z+1)=(17^2+17+1)*(-1+17^2) →
        5^2*(u+1)=(5^2+5+1)*(z+5^2) → u=0 := by decide
    exact l _ _ a b

lemma avoid5 {x y z : ℕ} (hx : Holds x 17) (hz : Holds z 5)
    (m : Move 17 x y) (n : Move 11 y z) : False := by
  have no : ¬ 5 ∣ x := by rw [facts hx (by decide : Nat.Prime 5) (by decide)]; decide
  have yes := (facts hz (by decide : Nat.Prime 5) (by decide)).mpr rfl
  have a := m.modulo 5
  have b := n.modulo 5
  rw [(ZMod.natCast_eq_zero_iff ..).mpr yes] at b
  have l : ∀ x y : ZMod 5, 17^2*(y+1)=(17^2+17+1)*(x+17^2) →
      11^2*(0+1)=(11^2+11+1)*(y+11^2) → x=0 := by decide
  exact no ((ZMod.natCast_eq_zero_iff ..).mp (l _ _ a b))

end SigmaTriple

/- With these three labels, the rank of neighboring pairs never decreases. -/

namespace SigmaTriple

lemma order {x y z u a b c r : ℕ}
    (hx : Holds x a) (hy : Holds y b) (hz : Holds z c) (hu : Holds u r)
    (f : y+1 = ArithmeticFunction.sigma 1 x) (g : z+1 = ArithmeticFunction.sigma 1 y)
    (h : u+1 = ArithmeticFunction.sigma 1 z) : rank a b ≤ rank b c := by
  have ab := distinct hx hy f
  have bc := distinct hy hz g
  have stop : a = 11 → ((b=5 ∧ c=17) ∨ (b=17 ∧ c=5)) → False := by
    rintro rfl (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact avoid7 hu f hx (move hy g) (move hz h) (Or.inl rfl)
    · exact avoid7 hu f hx (move hy g) (move hz h) (Or.inr rfl)
  have other : a = 17 → b=11 → c=5 → False := by
    rintro rfl rfl rfl
    exact avoid5 hx hz (move hx f) (move hy g)
  have a₁ := hx.1
  have b₁ := hy.1
  have c₁ := hz.1
  unfold label at a₁ b₁ c₁
  have ex : ¬ (a = 11 ∧ ((b=5 ∧ c=17) ∨ (b=17 ∧ c=5))) := fun v => stop v.1 v.2
  have ey : ¬ (a=17 ∧ b=11 ∧ c=5) := fun v => other v.1 v.2.1 v.2.2
  unfold rank
  split_ifs <;> omega

lemma equal_rank {a b c : ℕ}
    (aa : label a) (bb : label b) (cc : label c) (ab : a ≠ b) (bc : b ≠ c)
    (same : rank a b = rank b c) : a = c := by
  unfold label at aa bb cc
  unfold rank at same
  split_ifs at same <;> omega

lemma flat (u : ℕ → ℕ) (L : ℕ) (bound : u (3*L) ≤ 2)
    (mon : ∀ i < 3*L, u i ≤ u (i+1)) :
    ∃ i, i+L ≤ 3*L ∧ ∀ j ∈ Finset.Icc i (i+L), u j = u i := by
  have grow (i j : ℕ) (ij : i ≤ j) (hi : j ≤ 3*L) : u i ≤ u j := by
    induction j, ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (mon j hi)
  have pair : ∃ i, i+L ≤ 3*L ∧ u i = u (i+L) := by
    have p := grow 0 L (by omega) (by omega)
    have q := grow L (L+L) (by omega) (by omega)
    have r := grow (L+L) (3*L) (by omega) (by omega)
    by_cases a : u 0 = u L
    · exact ⟨0,by omega,by simpa using a⟩
    by_cases b : u L = u (L+L)
    · exact ⟨L,by omega,b⟩
    exact ⟨L+L,by omega,by rw [show L+L+L=3*L by omega]; omega⟩
  obtain ⟨i,il,h⟩ := pair
  refine ⟨i,il,?_⟩
  intro j hj
  obtain ⟨l,r⟩ := Finset.mem_Icc.mp hj
  exact le_antisymm ((grow j _ r il).trans h.ge) (grow i _ l (r.trans il))

end SigmaTriple

/- A two-step translation in a prime field for every ordered pair. -/
namespace SigmaTriple

def Test (r s k t : ℕ) : Prop :=
  let a := (r:ZMod k)
  let b := (s:ZMod k)
  a^2 * b^2 ≠ 0 ∧ (t:ZMod k) ≠ 0 ∧
    (a^2+a+1)*(b^2+b+1) = a^2*b^2 ∧
    a^2*(b^2+b+1)*(a^2+a) + a^2*b^2*(b^2+b) = a^2*b^2*t

set_option maxRecDepth 4096 in
lemma modulus {r s : ℕ} (ra : label r) (sa : label s) (ne : r ≠ s) :
    ∃ k t : ℕ, Nat.Prime k ∧ 17 < k ∧ k ≤ 977 ∧ Test r s k t := by
  rcases ra with rfl | rfl | rfl <;> rcases sa with rfl | rfl | rfl
  · exact (ne rfl).elim
  · exact ⟨61,46,by norm_num,by decide,by decide,by unfold Test; decide⟩
  · exact ⟨191,170,by norm_num,by decide,by decide,by unfold Test; decide⟩
  · exact ⟨61,18,by norm_num,by decide,by decide,by unfold Test; decide⟩
  · exact (ne rfl).elim
  · exact ⟨977,764,by norm_num,by decide,by decide,by unfold Test; decide⟩
  · exact ⟨191,58,by norm_num,by decide,by decide,by unfold Test; decide⟩
  · exact ⟨977,105,by norm_num,by decide,by decide,by unfold Test; decide⟩
  · exact (ne rfl).elim

lemma drift {x y z r s k t : ℕ} [Fact (Nat.Prime k)] (cert : Test r s k t)
    (h : Move r x y) (g : Move s y z) : (z:ZMod k) = x + (t:ZMod k) := by
  obtain ⟨nz,_,same,add⟩ := cert
  have h₁ := h.modulo k
  have h₂ := g.modulo k
  apply mul_left_cancel₀ nz
  linear_combination ((s:ZMod k)^2+(s:ZMod k)+1) * h₁ + (r:ZMod k)^2 * h₂ +
    (x:ZMod k) * same + add

theorem alternating {x : ℕ → ℕ} {r s : ℕ} (ra : label r) (sa : label s) (ne : r ≠ s)
    (holds : ∀ i ≤ 977, Holds (x i) r)
    (edges : ∀ i < 977, ∃ y, Move r (x i) y ∧ Move s y (x (i+1))) : False := by
  obtain ⟨k,t,pr,lo,hi,cert⟩ := modulus ra sa ne
  let _ : Fact (Nat.Prime k) := ⟨pr⟩
  have formula (i : ℕ) (ib : i ≤ 977) : (x i:ZMod k) = x 0 + (i:ZMod k)*t := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨y,a,b⟩ := edges i ib
      rw [drift cert a b, ih (by omega)]
      push_cast
      ring
  let v : ZMod k := -(x 0:ZMod k) / t
  have lg := (ZMod.val_lt v).le.trans hi
  have z : (x v.val:ZMod k) = 0 := by
    rw [formula _ lg,ZMod.natCast_zmod_val]
    dsimp [v]
    rw [div_mul_cancel₀ _ cert.2.1, add_neg_cancel]
  have eq := (facts (holds _ lg) pr hi).mp ((ZMod.natCast_eq_zero_iff ..).mp z)
  have := (is_prime ra).2
  omega

end SigmaTriple

/- No long prime times square block on the three bases. -/

namespace SigmaTriple
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem no_block {x q : ℕ → ℕ}
    (h : ∀ i ≤ 5864, Holds (x i) (q i)) (step : ∀ i < 5864, x (i+1)+1 = σ 1 (x i)) :
    False := by
  let u (i : ℕ) := rank (q i) (q (i+1))
  have ub (i : ℕ) : u i ≤ 2 := by unfold u rank; split_ifs <;> decide
  have mon (i : ℕ) (hi : i < 3*1954) : u i ≤ u (i+1) :=
    order (h _ (by omega : i ≤ 5864)) (h _ (by omega : i+1 ≤ 5864))
      (h _ (by omega : i+1+1 ≤ 5864)) (h _ (by omega : i+1+1+1 ≤ 5864))
      (step _ (by omega)) (step _ (by omega)) (step _ (by omega))
  obtain ⟨a,al,same⟩ := flat u 1954 (ub _) mon
  have sep (i : ℕ) (hi : i < 5864) : q i ≠ q (i+1) :=
    distinct (h i hi.le) (h _ hi) (step i hi)
  have repeat2 (j : ℕ) (aj : a ≤ j) (ja : j < a+1954) : q j = q (j+2) := by
    apply equal_rank (h j (by omega)).1 (h (j+1) (by omega)).1 (h (j+2) (by omega)).1
      (sep j (by omega)) (sep (j+1) (by omega))
    exact (same j (Finset.mem_Icc.mpr ⟨aj,ja.le⟩)).trans
      (same (j+1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)).symm
  have even (i : ℕ) (hi : i ≤ 977) : q (a+2*i) = q a := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show a+2*(i+1) = a+2*i+2 by omega,← repeat2 _ (by omega) (by omega)]
      exact ih (by omega)
  have odd (i : ℕ) (hi : i < 977) : q (a+2*i+1) = q (a+1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show a+2*(i+1)+1 = a+2*i+1+2 by omega,← repeat2 _ (by omega) (by omega)]
      exact ih (by omega)
  apply alternating (x:=fun i => x (a+2*i)) (h a (by omega)).1 (h (a+1) (by omega)).1
    (sep a (by omega))
  · intro i hi
    simpa only [even i hi] using h (a+2*i) (by omega)
  · intro i hi
    refine ⟨x (a+2*i+1),?_,?_⟩
    · simpa only [even i hi.le] using move (h (a+2*i) (by omega)) (step _ (by omega))
    · rw [show a+2*(i+1) = a+2*i+1+1 by omega]
      simpa only [odd i hi] using move (h (a+2*i+1) (by omega)) (step _ (by omega))

end SigmaTriple

namespace SigmaTriple
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

lemma odd_root_table {u : ℕ} (lo : 1 < u) (hi : u ≤ 22)
    (odd : u % 2 = 1) (h : ¬ 3 ∣ σ 1 (u^2)) :
    σ 1 (u^2) % 3 = 1 ∧ (¬ 3 ∣ u → label u) := by
  have e : u=3 ∨ u=5 ∨ u=7 ∨ u=9 ∨ u=11 ∨ u=13 ∨ u=15 ∨ u=17 ∨ u=19 ∨ u=21 := by omega
  have n : σ 1 (9^2) = 121 := by
    rw [show 9^2 = (3:ℕ)^4 by decide,sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
    decide
  have f : σ 1 (15^2) = 403 := by
    rw [show 15^2 = (3:ℕ)^2 * 5^2 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2) (5^2)),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 3),sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
    decide
  have g : σ 1 (21^2) = 741 := by
    rw [show 21^2 = (3:ℕ)^2 * 7^2 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2) (7^2)),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 3),sigma_one_apply_prime_pow (by decide : Nat.Prime 7)]
    decide
  unfold label
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | rw [n] at h ⊢ | rw [f] at h ⊢ | rw [g] at h ⊢ |
      rw [sigma_one_apply_prime_pow (by decide)] at h ⊢
  all_goals first | decide | exact (h (by decide)).elim

lemma root_odd {u p x : ℕ} (odd : x%2=1) (v : x=u^2*p) : u%2=1 := by
  by_contra! h
  have two : 2 ∣ u := by omega
  have div : 2 ∣ x := v ▸ dvd_mul_of_dvd_left (two.trans (dvd_pow_self _ (by decide : 2≠0))) _
  omega
end SigmaTriple

/- Connecting the count to uniformly bounded runs of small exponents. -/

namespace SigmaFlux
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

open ArithmeticFunction

lemma full {D K Y : ℕ} {e : ℕ → ℕ} (_kp : 0<K)
    (small : ((range (width K Y)).filter fun i => D<e i).card ≤ (Nat.primesLE Y).card) :
    ∃ b, b+K ≤ width K Y ∧ ∀ i<K, e (b+i) ≤ D := by
  by_contra! bad
  have m (j : ℕ) (hj : j < (Nat.primesLE Y).card+1) :
      ∃ i<K, D<e (j*K+i) := by
    apply bad
    rw [width,mul_comm K,←Nat.succ_mul]
    exact Nat.mul_le_mul_right K hj
  choose! r hb high using m
  have more : (range ((Nat.primesLE Y).card+1)).card ≤
      ((range (width K Y)).filter fun i => D<e i).card := by
    apply card_le_card_of_injOn (fun j => j*K+r j)
    · intro j hj
      have q := mem_range.mp hj
      refine mem_filter.mpr ⟨mem_range.mpr ?_,high _ q⟩
      change j*K+r j < width K Y
      have l := Nat.mul_le_mul_right K q
      rw [Nat.succ_mul] at l
      rw [width,mul_comm K]
      have := hb j q
      omega
    · intro i hi j hj eq
      have a := hb i (mem_range.mp hi)
      have b := hb j (mem_range.mp hj)
      change i*K+r i=j*K+r j at eq
      rcases lt_trichotomy i j with l|l|l
      · have w := Nat.mul_le_mul_right K l
        rw [Nat.succ_mul] at w
        omega
      · exact l
      have w := Nat.mul_le_mul_right K l
      rw [Nat.succ_mul] at w
      omega
  rw [card_range] at more
  omega

lemma block {K D a Y : ℕ} {x c p e : ℕ → ℕ} (kp : 0<K) (yp : 0<Y) (dp : 0<D)
    (mono : Monotone x) (big : 4^(rate K a D * Y) ≤ x 0)
    (h : ∀ i<width K Y, Term (Y^a) (x i) (c i) (p i) (e i) ∧ 1<c i ∧
      Odd (x i) ∧ IsSquare (c i) ∧ (D<e i → p i ≤ Y))
    (st : ∀ i<width K Y, x (i+1)+1=σ 1 (x i)) :
    ∃ b, b+K ≤ width K Y ∧ ∀ i<K, e (b+i) ≤ D := by
  apply full kp
  exact count (x:=x) (p:=p) (c:=c) dp (by positivity)
    (fun r hr => (Nat.mem_primesLE.mp hr).2) mono ((room K a D Y).trans big)
    (fun i hi => ⟨(h i hi).1,(h i hi).2.1⟩)
    (fun i hi u => Nat.mem_primesLE.mpr ⟨(h i hi).2.2.2.2 u,(h i hi).1.2.2.1⟩)
    st (fun i hi => ⟨(h i hi).2.2.1,(h i hi).2.2.2.1⟩) (tariff_bound K a yp)

end
end SigmaFlux

/- The short-cofactor argument uses just primality, oddness and one residue mod three. -/

namespace SigmaFinite
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

open ArithmeticFunction
open SigmaTriple (label Holds root_odd odd_root_table no_block)

def Row (x : ℕ) := ∃ u p : ℕ, 1 < u ∧ u ≤ 22 ∧ u % 2 = 1 ∧ p.Prime ∧
  977 < p ∧ p%3=1 ∧ (u^2).Coprime p ∧ x=u^2*p

lemma row {x c p : ℕ} (cl : 1<c) (cb : c≤528) (sq : IsSquare c)
    (odd : Odd x) (pr : p.Prime) (lg : 977 < p) (r : p%3=1)
    (cp : c.Coprime p) (eq : x=c*p) : Row x := by
  obtain ⟨u,hu⟩ := sq
  rw [← pow_two] at hu
  subst c
  refine ⟨u,p,?_,?_,root_odd (Nat.odd_iff.mp odd) eq,pr,lg,r,cp,eq⟩
  · by_contra! bad
    nlinarith
  by_contra! bad
  nlinarith

lemma next {x y : ℕ} (h : Row x) (g : Row y) (st : y+1=σ 1 x) :
    y%3=1 ∧ (x%3=1 → ∃ u, Holds x u) := by
  obtain ⟨u,p,lo,hi,o,pr,lg,r,cp,eq⟩ := h
  have good : y%3 ≠ 2 := by
    obtain ⟨v,q,_,_,_,_,_,r',_,eq'⟩ := g
    rw [eq',sq,Nat.mul_mod,Nat.mul_mod v v,r']
    have := Nat.mod_lt v (by decide : 0<3)
    interval_cases (v%3) <;> decide
  have f : σ 1 p = p+1 := by
    simpa [Finset.sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) pr
  rw [eq,isMultiplicative_sigma.map_mul_of_coprime cp,f] at st
  have h3 : ¬3 ∣ σ 1 (u^2) := by
    intro dv
    have g : 3 ∣ y+1 := st ▸ dvd_mul_of_dvd_left dv _
    omega
  obtain ⟨a,b⟩ := odd_root_table lo hi o h3
  have v : (y+1)%3 = 2 := by rw [st,Nat.mul_mod,a,show (p+1)%3=2 by omega]
  refine ⟨by omega,?_⟩
  intro val
  have no : ¬3 ∣ u := by
    intro dv
    have g : 3 ∣ x := eq ▸ dvd_mul_of_dvd_left (dv.trans (dvd_pow_self _ (by decide : 2≠0))) _
    omega
  exact ⟨u,b no,p,pr,lg,eq⟩

theorem stop {x : ℕ → ℕ} (r : ∀ i≤5866, Row (x i))
    (st : ∀ i<5866, x (i+1)+1=σ 1 (x i)) : False := by
  have lab (i : ℕ) (hi : i ≤ 5864) : ∃ u, Holds (x (i+1)) u := by
    apply (next (r _ (by omega : i+1≤5866)) (r _ (by omega)) (st _ (by omega))).2
    exact (next (r i (by omega)) (r _ (by omega)) (st i (by omega))).1
  choose! u h using lab
  exact no_block (x:=fun i => x (i+1)) (q:=u) h (fun i hi => st (i+1) (by omega))

end
end SigmaFinite

/- Removing the uniform bound on the degree after bounding visits with fixed small degrees. -/

namespace SigmaFinite
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

open ArithmeticFunction
open SigmaTriple (label Holds root_odd odd_root_table no_block)

theorem too_many {x e : ℕ → ℕ} {K : ℕ}
    (step : ∀ i<5867*K+5866, x (i+1)+1 = σ 1 (x i))
    (data : ∀ i ≤ 5867*K+5866, 0 < e i ∧ (e i = 1 → Row (x i))) :
    K < ((range (5867*K+5866+1)).filter (fun i => 1 < e i)).card := by
  have many (j : ℕ) (hj : j ≤ K) : ∃ i ≤ 5866, 1 < e (5867*j+i) := by
    by_contra! bad
    refine stop (x:=fun i => x (5867*j+i)) ?_ (fun i hi => step (5867*j+i) (by omega))
    intro i hi
    obtain ⟨ep,h⟩ := data (5867*j+i) (by omega)
    exact h (by have := bad i hi; omega)
  choose! r hr hit using many
  have g : (range (K+1)).card ≤ ((range (5867*K+5866+1)).filter (fun i => 1 < e i)).card := by
    apply card_le_card_of_injOn (fun i => 5867*i+r i)
    · intro i hi
      have ib := Nat.le_of_lt_succ (mem_range.mp hi)
      have := hr i ib
      exact mem_filter.mpr ⟨mem_range.mpr (by change 5867*i+r i < 5867*K+5866+1; omega),hit _ ib⟩
    · intro i hi j hj eq
      have := hr i (Nat.le_of_lt_succ (mem_range.mp hi))
      have := hr j (Nat.le_of_lt_succ (mem_range.mp hj))
      change 5867*i+r i = 5867*j+r j at eq
      omega
  rwa [card_range] at g

lemma avoid (B D : ℕ) :
    ∃ L N : ℕ, ∀ x c p e : ℕ → ℕ, (∀ i≤L, N < x i) →
      (∀ i<L, x (i+1)+1=σ 1 (x i)) →
      (∀ i≤L, 1<c i ∧ c i ≤ B ∧ IsSquare (c i) ∧ Odd (x i) ∧
        (p i).Prime ∧ p i%3=1 ∧ (c i).Coprime (p i) ∧ 0<e i ∧ e i≤D ∧
        x i=c i*p i^e i ∧ (e i=1 → c i≤528)) → False := by
  obtain ⟨K,h⟩ := SigmaRoot.bounded_positions B D
  let L := 5867*K+5866
  obtain ⟨N,cap⟩ := h L
  refine ⟨L,max N (B*977^D),?_⟩
  intro x c p e high st data
  apply not_lt_of_ge (cap x c p e (fun i hi => (max_lt_iff.mp (high i hi)).1) st (by
    intro i hi
    obtain ⟨l,b,_,_,pr,_,cp,ep,ed,v,_⟩ := data i hi
    exact ⟨l,b,pr,cp,ep,ed,v⟩))
  apply too_many st
  intro i hi
  obtain ⟨cl,cb,s,o,pr,r,cp,ep,ed,v,f⟩ := data i hi
  refine ⟨ep,fun eq => row cl (f eq) s o pr ?_ r cp (by rw [v,eq,pow_one])⟩
  by_contra! small
  apply (max_lt_iff.mp (high i hi)).2.not_ge
  rw [v]
  exact Nat.mul_le_mul cb ((Nat.pow_le_pow_left small _).trans (Nat.pow_le_pow_right (by decide) ed))

end
end SigmaFinite

/- A genuinely finite obstruction with a cutoff at a constant times log of height. -/

namespace SigmaFinite
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

open ArithmeticFunction
open SigmaTriple (label Holds root_odd odd_root_table no_block)

open SigmaFlux

theorem finite_window :
    ∀ B D : ℕ, 0 < D → ∃ K N : ℕ, 0 < K ∧ ∀ a : ℕ, ∃ R : ℕ, 0 < R ∧
    ∀ Y : ℕ, 0 < Y → ∀ x c p e : ℕ → ℕ,
      let W := K * ((Nat.primesLE Y).card + 1)
      Monotone x → N < x 0 → 4^(R*Y) ≤ x 0 →
      (∀ i < W, x (i+1)+1 = σ 1 (x i)) →
      (∀ i < W, 1 < c i ∧ c i ≤ Y^a ∧ IsSquare (c i) ∧ Odd (x i) ∧
        (p i).Prime ∧ p i % 3 = 1 ∧ (c i).Coprime (p i) ∧ 0 < e i ∧
        x i = c i * p i ^ e i ∧ (e i ≤ D → c i ≤ B) ∧ (e i = 1 → c i ≤ 528)) →
      ∃ i < W, D < e i ∧ Y < p i := by
  intro B D dp
  obtain ⟨L,N,av⟩ := avoid B D
  refine ⟨L+1,N,by omega,fun a => ⟨rate (L+1) a D,by unfold rate tariff; positivity,?_⟩⟩
  intro Y yp x c p e W mono hi big st row
  by_contra! bad
  have all (i : ℕ) (ii : i<W) :
      Term (Y^a) (x i) (c i) (p i) (e i) ∧ 1<c i ∧
        Odd (x i) ∧ IsSquare (c i) ∧ (D<e i → p i ≤ Y) := by
    obtain ⟨lo,cb,s,o,pr,_,cp,ep,eq,_⟩ := row i ii
    exact ⟨⟨⟨by omega,by omega⟩,cb,pr,cp,ep,eq⟩,lo,o,s,bad _ ii⟩
  obtain ⟨b,bw,small⟩ := block (by omega : 0<L+1) yp dp mono big all st
  change b+(L+1) ≤ W at bw
  apply av (fun i => x (b+i)) (fun i => c (b+i)) (fun i => p (b+i)) (fun i => e (b+i))
    (fun _ _ => hi.trans_le (mono (Nat.zero_le _))) (fun i il => st (b+i) (by omega))
  intro i il
  obtain ⟨l,_,s,o,pr,r,cp,ep,eq,cb,f⟩ := row (b+i) (by omega)
  have g := small i (by omega)
  exact ⟨l,cb g,s,o,pr,r,cp,ep,g,eq,f⟩

end
end SigmaFinite

theorem OMA.solution : OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1_H2_R2.H1 := by
  exact SigmaFinite.finite_window
