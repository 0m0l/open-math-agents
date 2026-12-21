import OMAStatements.S_oeis_a362729

/- OEIS A362729. Supercongruence of the ratio diagonal at every level.

The ordinary profiles and their exchanged Green certificate are from our
A362728 proof, using the A362726 proof by mjkang-estrella. The coefficients
are (2,−1)/5 in both orientations. The A208675 seed controls the endpoint
and the shifted A108628 seed controls the input. Both are proved below.

As in our A362727 proof, twist only the forward profile by the index sign.
Reversal cancels the punctured prototype pairing, so the comparison
induction applies again. Combining these two pairings gives the odd
projection before taking the quadratic moment. See also adammcarter,
PR 227266 on A362727, for a related split at the series level. -/

/- The deformed A362726 digit step. Polynomial identities for the three states,
the summation by parts correction and the two local normalized difference rows. -/
namespace A726Digit

variable {R : Type*} [CommRing R]

theorem correction (x u T A B S P : R)
    (ha : u * (u^2 + T) * A = (x^2 - T) * (x + u) * P)
    (hb : u * (u^2 + T) * B = x * ((x-u)^2 - T) * P)
    (hs : u * (u^2 + T) * S = ((x-u)^2 - T) * (x+u) * P) :
    u * (u^2 + T) * (4*u^2*(P-S-B) - x*((9*u-7*x)*A + (12*u+7*x)*B)) =
      T * u * (8*u^2+17*u*x+14*x^2) * P := by
  linear_combination -x*(9*u-7*x)*ha + (-4*u^2-x*(12*u+7*x))*hb - 4*u^2*hs

theorem left_correction (x u T A S : R)
    (ha : ((x-u)^2 - T)*A = (x^2-T)*S) :
    u^2*A = x*((2*u-x)*A + x*S) + T*(A-S) := by
  linear_combination ha

theorem state_step (x u T U A B S P : R)
    (ha : U * A = (x^2 - T) * (x + u) * P)
    (hb : U * B = x * ((x-u)^2 - T) * P)
    (hs : U * S = ((x-u)^2 - T) * (x+u) * P) :
    U * (((x-u)^2 - T)*A - (x^2-T)*S) = 0 ∧
    U * ((x+u)*B - x*S) = 0 ∧
    U * (P-S) = (U - ((x-u)^2 - T)*(x+u))*P := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination ((x-u)^2-T)*ha - (x^2-T)*hs
  · linear_combination (x+u)*hb - x*hs
  · linear_combination -hs

theorem row_zero (x u T A S h F L K V : R)
    (hk : K = u^2*h) (hv : V = 1-x*K+x^2*F)
    (ha : ((x-u)^2 - T)*A = (x^2-T)*S) :
    (V-1)*A + x^2*L*S =
      x^2*((F-(2*u-x)*h)*A + (L-x*h)*S) - x*T*h*(A-S) := by
  linear_combination A*hv - x*A*hk - x*h*(left_correction x u T A S ha)

theorem row_one (x u B A P S h F M K V E : R)
    (hk : K = u^2*h) (hv : V = 1-x*K+x^2*F)
    (he : 4*u^2*(P-S-B) - x*((9*u-7*x)*A + (12*u+7*x)*B) = E) :
    4*((V-1)*B + x*K*(P-S) + x^2*M*S) =
      x^2*(4*F*B+4*M*S+h*((9*u-7*x)*A+(12*u+7*x)*B)) + x*h*E := by
  linear_combination 4*B*hv + 4*x*(P-S-B)*hk + x*h*he

theorem parts (f g : ℕ → R) (N : ℕ) (hf : f 0 = 0) (hg : g N = 0) :
    ∑ i ∈ Finset.range N, (f (i+1) - f i) * g i =
      ∑ i ∈ Finset.range N, f (i+1) * (g i - g (i+1)) := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  convert Finset.sum_range_sub (fun i => f i * g i) N using 1
  · apply Finset.sum_congr rfl
    intros
    ring
  · simp [hg, hf]
end A726Digit

/- All-depth comparison principle for the A362726 quadratic moment.
Coordinates are (fine+coarse, normalized difference). The two profile
families include reversal in their definitions. -/

namespace A726Block
open Finset
variable {R : Type*} [CommRing R]

abbrev Profile (R : Type*) := ℕ → R × R

def cut (p t b : ℕ) (f : Profile R) : Profile R :=
  fun i => f (b*p^t+i)

def pair (p t : ℕ) (f g : Profile R) : R :=
  ∑ i ∈ range (p^t), ((f i).1*(g i).2 + (f i).2*(g i).1)

theorem symm_pair (p t : ℕ) (f g : Profile R) : pair p t f g = pair p t g f := by
  apply sum_congr rfl
  intros
  ring

theorem by_blocks (f : ℕ → R) (a b : ℕ) :
    ∑ i ∈ range (a*b), f i =
      ∑ j ∈ range a, ∑ k ∈ range b, f (j*b+k) := by
  induction a with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ _ n]

theorem split_pair {m t : ℕ} (p : ℕ) (f g : Profile R) (hm : m ≤ t) :
    pair p t f g =
      ∑ j ∈ range (p^(t-m)), pair p m (cut p m j f) (cut p m j g) := by
  unfold pair cut
  rw [show p^t = p^(t-m)*p^m from by rw [← pow_add, Nat.sub_add_cancel hm]]
  exact by_blocks _ _ _

structure Family (p : ℕ) (R : Type*) [CommRing R] where
  ok : ℕ → Profile R → Prop
  base : ℕ → Profile R
  base_ok : ∀ t, ok t (base t)
  at_zero : ∀ {t f}, ok t f → (p:R)^t ∣ (f 0).2
  slices : ∀ {t f}, ok t f → ∀ m < t, ∀ b < p^(t-m), ok m (cut p m b f)

def Expands {p : ℕ} (F : Family p R) (t : ℕ) (f : Profile R) (a : R) : Prop :=
  ∃ e : ℕ → Profile R,
    (∀ m < t, ∀ b < p^(t-m), F.ok m (cut p m b (e m))) ∧
    (∀ i, 0 < i → i < p^t →
      f i = a • F.base t i + ∑ m ∈ range t, (p:R)^(t-m) • e m i)

def Vanish {p : ℕ} (F G : Family p R) (t : ℕ) : Prop :=
  ∀ f g, F.ok t f → G.ok t g → (p:R)^t ∣ pair p t f g

variable {p t : ℕ} {F G : Family p R}

theorem Vanish.swap (h : Vanish F G t) : Vanish G F t := by
  intro g f hg hf
  rw [symm_pair]
  exact h f g hf hg

theorem pair_combine (p t : ℕ) (b g : Profile R) (e : ℕ → Profile R) (a : R) :
    pair p t (fun i => a • b i + ∑ m ∈ range t, (p:R)^(t-m) • e m i) g =
      a * pair p t b g + ∑ m ∈ range t, (p:R)^(t-m) * pair p t (e m) g := by
  unfold pair
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, Prod.fst_sum, Prod.snd_sum]
  simp_rw [mul_sum]
  rw [sum_comm (s := range t), ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [add_mul, sum_mul, mul_add, sum_add_distrib, mul_assoc]
  ring

theorem compare_one (ih : ∀ m < t, Vanish F G m)
    {f g : Profile R} {a : R} (hf : F.ok t f) (hg : G.ok t g)
    (hex : Expands F t f a) :
    (p:R)^t ∣ pair p t f g - a * pair p t (F.base t) g := by
  obtain ⟨e, he, eq⟩ := hex
  let u : Profile R := fun i => a • F.base t i + ∑ m ∈ range t, (p:R)^(t-m) • e m i
  have hu : (p:R)^t ∣ (u 0).2 := by
    simp only [u, Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_sum]
    refine dvd_add (dvd_mul_of_dvd_right (F.at_zero (F.base_ok t)) a) ?_
    refine dvd_sum fun m hm => ?_
    have hmt := mem_range.mp hm
    by_cases hp : p = 0
    · simp [hp, Nat.sub_ne_zero_of_lt hmt, show t ≠ 0 by omega]
    have h0 := F.at_zero (he m hmt 0 (pow_pos (Nat.pos_of_ne_zero hp) _))
    simp only [cut, zero_mul, zero_add] at h0
    exact (show (p:R)^t = (p:R)^(t-m)*(p:R)^m by
      rw [← pow_add, Nat.sub_add_cancel hmt.le]) ▸ (mul_dvd_mul_left _ h0)
  have hfu : (p:R)^t ∣ pair p t f g - pair p t u g := by
    unfold pair
    rw [← sum_sub_distrib]
    refine dvd_sum fun i hi => ?_
    by_cases hz : i = 0
    · subst i
      exact dvd_sub
        (dvd_add (dvd_mul_of_dvd_right (G.at_zero hg) _) (dvd_mul_of_dvd_left (F.at_zero hf) _))
        (dvd_add (dvd_mul_of_dvd_right (G.at_zero hg) _) (dvd_mul_of_dvd_left hu _))
    · rw [show f i = u i from eq i (Nat.pos_of_ne_zero hz) (mem_range.mp hi), sub_self]
      exact dvd_zero _
  have hu' : (p:R)^t ∣ pair p t u g - a * pair p t (F.base t) g := by
    unfold u
    rw [pair_combine, add_sub_cancel_left]
    refine dvd_sum fun m hm => ?_
    have hmt := mem_range.mp hm
    have hlocal : (p:R)^m ∣ pair p t (e m) g := by
      rw [split_pair p _ _ hmt.le]
      exact dvd_sum fun b hb => ih m hmt _ _ (he m hmt b (mem_range.mp hb))
        (G.slices hg m hmt b (mem_range.mp hb))
    have h := mul_dvd_mul_left ((p:R)^(t-m)) hlocal
    rw [← pow_add, Nat.sub_add_cancel hmt.le] at h
    exact h
  simpa only [sub_add_sub_cancel] using dvd_add hfu hu'

theorem compare_pair (ih : ∀ m < t, Vanish F G m)
    {f g : Profile R} {a b : R} (hf : F.ok t f) (hg : G.ok t g)
    (ef : Expands F t f a) (eg : Expands G t g b) :
    (p:R)^t ∣ pair p t f g - a * (b * pair p t (F.base t) (G.base t)) := by
  have h₁ := compare_one ih hf hg ef
  have h₂ := compare_one (fun m hm => (ih m hm).swap) hg (F.base_ok _) eg
  rw [symm_pair p t g, symm_pair p t (G.base t)] at h₂
  have h := dvd_add h₁ (dvd_mul_of_dvd_right h₂ a)
  rwa [mul_sub, sub_add_sub_cancel] at h

theorem all_levels
    (ef : ∀ t f, F.ok t f → ∃ a, Expands F t f a)
    (eg : ∀ t g, G.ok t g → ∃ b, Expands G t g b)
    (anchor : ∀ t, 0 < t → ∃ f g, F.ok t f ∧ G.ok t g ∧
      Expands F t f 1 ∧ Expands G t g 1 ∧ (p:R)^t ∣ pair p t f g) :
    ∀ t, Vanish F G t := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro f g hf hg
    by_cases ht : t = 0
    · simp [ht]
    obtain ⟨x,y,hx,hy,ex,ey,hxy⟩ := anchor t (Nat.pos_of_ne_zero ht)
    have h := compare_pair ih hx hy ex ey
    rw [one_mul, one_mul] at h
    have hb := dvd_sub hxy h
    rw [sub_sub_cancel] at hb
    obtain ⟨a, ha⟩ := ef t f hf
    obtain ⟨b, hb'⟩ := eg t g hg
    have key := compare_pair ih hf hg ha hb'
    have := dvd_add key (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hb b) a)
    rwa [sub_add_cancel] at this

end A726Block

/- Finite Green identity for an arbitrary odd length, specialized below to rational
coefficients. The generic certificate through finite_identity comes from the
accepted oeis-a362726.R1.H3.R1.H3.R1.H2.R1.H1 proof, part 2 (adammcarter,
credit there to yizhizhangxiu PR 228159 and jiyongparkphysics PR 196794).
Unneeded lemmas omitted. -/
open Finset

namespace A726Res

def aperyZetaTwo (n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), (n.choose k)^2 * (n + k).choose k

end A726Res

open A726Res

/- moment.Interior -/
section


open Finset
namespace A362728.Deform
namespace FilePrivate_moment_Interior
end FilePrivate_moment_Interior
open FilePrivate_moment_Interior

variable {R : Type*} [CommRing R]

def down (x t : R) (k : ℕ) : R := ∏ j ∈ range k, ((x-j)^2-t)
def up (x : R) (k : ℕ) : R := ∏ j ∈ range k, (x+j+1)
def term (x t : R) (u : ℕ → R) (k : ℕ) : R := u k * down x t k * up x k

private theorem FilePrivate_moment_Interior.down_head (x t : R) (k : ℕ) :
    down x t (k+1) = (x^2-t)*down (x-1) t k := by
  unfold down
  rw [prod_range_succ']
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero, sub_zero]
  have h (i : ℕ) : x-(i+1) = x-1-i := by ring
  simp_rw [h]
  ring

private theorem FilePrivate_moment_Interior.up_head (x : R) (k : ℕ) : up x (k+1) = (x+1)*up (x+1) k := by
  unfold up
  rw [prod_range_succ']
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero]
  have h (i : ℕ) : x+((i : R)+1)+1=x+1+i+1 := by ring
  simp_rw [h]
  ring

private theorem FilePrivate_moment_Interior.down_tail (x t : R) (k : ℕ) :
    down x t (k+1)=down x t k*((x-k)^2-t) := prod_range_succ _ _
private theorem FilePrivate_moment_Interior.up_tail (x : R) (k : ℕ) : up x (k+1)=up x k*(x+k+1) := prod_range_succ _ _

def ca (x t : R) := x^2*(x+1)*((x+1)^4+4*t^2)
def cb (x t : R) := (11*x*(x+1)+3)*x^2*(x+1)^3+2*t^2*((x+1)^3+x^2*(x+1))
def cc (x t : R) := (x+1)^3*(x^4-t^2)

private def FilePrivate_moment_Interior.cert (x t k : R) :=
  (x^2+t)*(x+1)^3*k^2+
    x*(6*x^5+21*x^4-7*x^3*t+27*x^3-16*x^2*t+15*x^2+2*x*t^2-11*x*t+3*x-2*t)*k+
    (x+1)*(-11*x^6-31*x^5-31*x^4-13*x^3+x^2*t^2-2*x^2-2*x*t^2-t^2)

private def FilePrivate_moment_Interior.lhs (x t : R) (u : ℕ → R) (k : ℕ) :=
  ca x t * term (x+1) t u k - cb x t * term x t u k - cc x t * term (x-1) t u k

set_option maxHeartbeats 4000000 in
private theorem FilePrivate_moment_Interior.step (x t : R) (u : ℕ → R) (j : ℕ)
    (hu : u (j+1)*((j:R)+1)*(((j:R)+1)^2+t)=u j) :
    lhs x t u (j+1) =
      cert x t (j+1)*term x t u (j+1) - cert x t j * term x t u j := by
  cases j with
  | zero =>
    simp only [Nat.cast_zero,Nat.zero_add] at hu ⊢
    simp only [lhs,term,down,up,cert,ca,cb,cc,prod_range_succ,prod_range_zero,
      Nat.cast_zero,sub_zero,add_zero,one_mul]
    rw [←hu]
    ring
  | succ k =>
    simp only [Nat.cast_add,Nat.cast_one] at hu ⊢
    have dxu : down (x+1) t (k+1+1) = ((x+1)^2-t)*(x^2-t)*down (x-1) t k := by
      rw [down_head,add_sub_cancel_right,down_head]; ring
    have dxm : down x t (k+1+1) = (x^2-t)*down (x-1) t k*((x-1-k)^2-t) := by
      rw [down_head,down_tail]; ring
    have dxd : down (x-1) t (k+1+1) = down (x-1) t k*((x-1-k)^2-t)*((x-1-k-1)^2-t) := by
      rw [down_tail,down_tail,Nat.cast_add,Nat.cast_one]; ring
    have uxu : up (x+1) (k+1+1) = up (x+1) k*(x+k+2)*(x+k+3) := by
      rw [up_tail,up_tail,Nat.cast_add,Nat.cast_one]; ring
    have uxm : up x (k+1+1) = (x+1)*up (x+1) k*(x+k+2) := by
      rw [up_head,up_tail]; ring
    have uxd : up (x-1) (k+1+1) = x*(x+1)*up (x+1) k := by
      rw [up_head,sub_add_cancel,up_head]; ring
    simp only [lhs,term,dxu,dxm,dxd,uxu,uxm,uxd,down_head x t k,up_head x k]
    rw [←hu]
    unfold ca cb cc cert
    ring

set_option maxHeartbeats 1000000 in
private theorem FilePrivate_moment_Interior.step_zero (x t : R) (u : ℕ → R) :
    lhs x t u 0 = cert x t 0 * term x t u 0 := by
  simp only [lhs,term,down,up,prod_range_zero,mul_one,ca,cb,cc,cert]
  ring

/-- Polynomial summation certificate for the fourth-order deformation.
The row is multiplied by x²(x+1)³, so the coefficient identities are
valid in any commutative ring, including a ring of truncated series. -/
theorem recurrence (x t : R) (u : ℕ → R) (N : ℕ)
    (hu : ∀ j < N, u (j+1)*((j:R)+1)*(((j:R)+1)^2+t)=u j)
    (hend : term x t u N=0) :
    ca x t * (∑ k ∈ range (N+1), term (x+1) t u k) =
    cb x t * (∑ k ∈ range (N+1), term x t u k) +
    cc x t * (∑ k ∈ range (N+1), term (x-1) t u k) := by
  let g (k : ℕ) := cert x t (k:R)*term x t u k
  have hrec : (∑ k ∈ range (N+1), lhs x t u k) = 0 := by
    rw [sum_range_succ',step_zero]
    have hh : (∑ k ∈ range N, lhs x t u (k+1)) =
        ∑ k ∈ range N, (g (k+1)-g k) := by
      apply sum_congr rfl
      intro k hk
      simpa [g] using step x t u k (hu k (mem_range.mp hk))
    rw [hh,sum_range_sub]
    simp [g,hend]
  simp only [lhs,sum_sub_distrib,←mul_sum] at hrec
  linear_combination hrec

end A362728.Deform

end

/- finitefield.MidRec -/
section


open Finset

namespace A362728.MidRec
namespace FilePrivate_finitefield_MidRec
end FilePrivate_finitefield_MidRec
open FilePrivate_finitefield_MidRec

private def FilePrivate_finitefield_MidRec.f (n k : ℕ) : ℚ :=
  (n.choose k : ℚ)^2 * ((n+k).choose k : ℚ)

private theorem FilePrivate_finitefield_MidRec.van {n k : ℕ} (h : n<k) : f n k = 0 := by
  simp [f,Nat.choose_eq_zero_of_lt h]

private theorem FilePrivate_finitefield_MidRec.up (n k : ℕ) :
    f (n+1) k * ((n:ℚ)+1-k)^2 = f n k * ((n:ℚ)+1)*(n+k+1) := by
  by_cases h : k≤n+1
  · have h1 := congrArg (fun t : ℕ => (t:ℚ)) (Nat.choose_mul_succ_eq n k)
    have h2 := congrArg (fun t : ℕ => (t:ℚ)) (Nat.choose_mul_succ_eq (n+k) k)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h] at h1
    rw [show n+k+1-k = n+1 by omega] at h2
    push_cast at h1 h2
    unfold f
    rw [show n+1+k=n+k+1 by omega]
    calc
      _ = (((n+1).choose k:ℚ)*((n:ℚ)+1-k))^2*((n+k+1).choose k:ℚ) := by ring
      _ = (n.choose k:ℚ)^2*((n:ℚ)+1)*(((n+k+1).choose k:ℚ)*(n+1)) := by
        rw [←h1]; ring
      _ = _ := by rw [←h2]; ring
  · rw [van (show n+1<k by omega),van (show n<k by omega)]; ring

private theorem FilePrivate_finitefield_MidRec.diagonal (n j : ℕ) :
    f (n+1) (j+1) * ((j:ℚ)+1)^3 =
      f n j * ((n:ℚ)+1)^2 * (n+j+2) * (n+j+1) / (n+1) := by
  have h1 := congrArg (fun t : ℕ => (t:ℚ)) (Nat.add_one_mul_choose_eq n j)
  have h2 := congrArg (fun t : ℕ => (t:ℚ)) (Nat.add_one_mul_choose_eq (n+j+1) j)
  have h3 := congrArg (fun t : ℕ => (t:ℚ)) (Nat.choose_mul_succ_eq (n+j) j)
  rw [show n+j+1-j=n+1 by omega] at h3
  push_cast at h1 h2 h3
  unfold f
  rw [show n+1+(j+1)=n+j+1+1 by omega]
  apply (eq_div_iff (by positivity)).mpr
  calc
    _ = (((n+1).choose (j+1):ℚ)*(j+1))^2*(((n+j+1+1).choose (j+1):ℚ)*(j+1))*(n+1) := by ring
    _ = _ := by rw [←h1,←h2]; linear_combination (n.choose j:ℚ)^2 * (n+1)^2 * (n+j+2) * -h3

private def FilePrivate_finitefield_MidRec.sigma (n k : ℚ) := k^2 + 3*(2*n+1)*k - 11*n^2 - 9*n - 2

private theorem FilePrivate_finitefield_MidRec.step (n j : ℕ) :
    ((n:ℚ)+2)^2*f (n+2) (j+1) -
      (11*((n:ℚ)+1)^2+11*(n+1)+3)*f (n+1) (j+1) -
      ((n:ℚ)+1)^2*f n (j+1) =
      sigma (n+1) (j+1)*f (n+1) (j+1) - sigma (n+1) j*f (n+1) j := by
  have ha := up (n+1) (j+1)
  have hb := up n (j+1)
  have hc := diagonal (n+1) j
  push_cast at ha hb hc
  have hA : f (n+1) (j+1) = f (n+2) (j+1) * ((n:ℚ)+1+1-(j+1))^2 /
      (((n:ℚ)+1+1)*(n+1+(j+1)+1)) := by
    apply (eq_div_iff (by positivity)).mpr
    linear_combination -ha
  have hB : f n (j+1) = f (n+1) (j+1) * ((n:ℚ)+1-(j+1))^2 /
      (((n:ℚ)+1)*(n+(j+1)+1)) := by
    apply (eq_div_iff (by positivity)).mpr
    linear_combination -hb
  have hC : f (n+1) j = f (n+2) (j+1) * ((j:ℚ)+1)^3/
      (((n:ℚ)+2)*(n+1+j+2)*(n+1+j+1)) := by
    apply (eq_div_iff (by positivity)).mpr
    field_simp at hc
    linear_combination -hc
  rw [hB,hA,hC]
  unfold sigma
  field_simp
  ring

theorem apery_recurrence (n : ℕ) :
    (n+2)^2 * aperyZetaTwo (n+2) =
      (11*(n+1)^2 + 11*(n+1) + 3)*aperyZetaTwo (n+1) + (n+1)^2*aperyZetaTwo n := by
  let g (k : ℕ) : ℚ := sigma (n+1) k * f (n+1) k
  let u (k : ℕ) : ℚ := ((n:ℚ)+2)^2*f (n+2) k -
    (11*((n:ℚ)+1)^2+11*(n+1)+3)*f (n+1) k - ((n:ℚ)+1)^2*f n k
  have h0 : u 0 = g 0 := by simp [u,g,sigma,f]; ring
  have h1 (j : ℕ) : u (j+1) = g (j+1) - g j := by simpa [u,g] using step n j
  have hz : ∑ i ∈ range (n+2+1), u i = 0 := by
    rw [sum_range_succ',h0]
    simp_rw [h1]
    rw [sum_range_sub]
    simp [g,van (show n+1<n+2 by omega)]
  have hs (a b : ℕ) (hab : a≤b) :
      (∑ i ∈ range (b+1), f a i) = (aperyZetaTwo a : ℚ) := by
    unfold aperyZetaTwo
    push_cast
    symm
    exact sum_subset (range_mono (Nat.succ_le_succ hab)) (fun i hi hni => van (by
      simp at hni; omega))
  simp only [u,sum_sub_distrib,←mul_sum,hs _ _ (by omega : n+2≤n+2),
    hs _ _ (by omega : n+1≤n+2), hs _ _ (by omega : n≤n+2)] at hz
  exact_mod_cast (show ((n:ℚ)+2)^2*(aperyZetaTwo (n+2):ℚ) =
    (11*((n:ℚ)+1)^2+11*(n+1)+3)*(aperyZetaTwo (n+1):ℚ) +
    ((n:ℚ)+1)^2*(aperyZetaTwo n:ℚ) by linarith only [hz])

end A362728.MidRec

end


/- heighttwo.structural.Terminating -/
section


open Finset

namespace A362728.HeightTwo.Terminating
namespace FilePrivate_heighttwo_structural_Terminating
end FilePrivate_heighttwo_structural_Terminating
open FilePrivate_heighttwo_structural_Terminating

variable {R : Type*} [CommRing R]

abbrev B (R : Type*) [NatCast R] (n : ℕ) : R := (aperyZetaTwo n : R)

theorem apery_rec (n : ℕ) :
    ((n:R)+1)^2 * B R (n+1) =
    (11*(n:R)*((n:R)+1)+3)*B R n + (n:R)^2*B R (n-1) := by
  cases n with
  | zero => norm_num [B,aperyZetaTwo,sum_range_succ]
  | succ n =>
    have h := congrArg (fun m : ℕ => (m:R)) (MidRec.apery_recurrence n)
    push_cast at h
    unfold B
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    linear_combination h

def weighted (G d : ℕ → R) (i : ℕ) : R :=
  (-1:R)^(i-1)*(2*B R i-B R (i-1))*(G i+2*G (i-1))*d i

private def FilePrivate_heighttwo_structural_Terminating.wronskian (δ : R) (G d : ℕ → R) (i : ℕ) : R :=
  (-1:R)^i * (i:R)^2 * (B R (i-1)*G i-B R i*G (i-1)) +
    δ*(-1:R)^(i-1)*B R (i-1)*(G i+2*G (i-1))*d i

def adjoint (δ : R) (G d : ℕ → R) (n : ℕ) : Prop :=
  ((n:R)+1)^2*G (n+1) - (11*(n:R)*((n:R)+1)+3)*G n - (n:R)^2*G (n-1) =
    δ*(G (n+1)*d (n+1)+2*G n*(d (n+1)+d n)+4*G (n-1)*d n)

private theorem FilePrivate_heighttwo_structural_Terminating.green_step (δ : R) (G d : ℕ → R) (k : ℕ)
    (hg : adjoint δ G d (k+1)) :
    δ * weighted G d (k+1) = wronskian δ G d (k+2) - wronskian δ G d (k+1) := by
  have hb := apery_rec (R:=R) (k+1)
  unfold adjoint at hg
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at hb hg
  unfold weighted wronskian
  simp only [show k+2=k+1+1 by omega, Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,
    pow_succ (-1:R)]
  linear_combination -((-1:R)^k)*(B R (k+1)*hg-G (k+1)*hb)

theorem green_sum (N : ℕ) (hN : 2 ≤ N) (δ : R) (G d : ℕ → R)
    (hg : ∀ i, 0 < i → i+1 < N → adjoint δ G d i) :
    δ * (∑ j ∈ range (N-1), weighted G d (j+1)) =
      wronskian δ G d (N-1) - wronskian δ G d 1 + δ*weighted G d (N-1) := by
  have hbulk : δ * (∑ j ∈ range (N-2), weighted G d (j+1)) =
      wronskian δ G d (N-1) - wronskian δ G d 1 := by
    rw [mul_sum]
    calc
      _ = ∑ j ∈ range (N-2), (wronskian δ G d (j+1+1)-wronskian δ G d (j+1)) := by
        apply sum_congr rfl
        intro j hj
        exact green_step δ G d j (hg _ (by omega) (by have := mem_range.mp hj; omega))
      _ = _ := by
        rw [sum_range_sub (fun j => wronskian δ G d (j+1))]
        simp only [show N-2+1=N-1 by omega,zero_add]
  conv_lhs => rw [show N-1=N-2+1 by omega,sum_range_succ]
  rw [mul_add,hbulk,show N-2+1=N-1 by omega]

/-- Algebraic simplification after evaluating the four endpoint rows. -/
private theorem FilePrivate_heighttwo_structural_Terminating.endpoint (n q d g h K H P : R)
    (hq : (1+n^2)*q=1) (hd : (n-1)^2*d=1)
    (hg : g=(3-2*n^2)*q) (hh : h=-(3-5*n+3*n^2)*q)
    (hrec : (n-1)^2*K=n^2*P-(11*n*(n-1)+3)*H) :
    (n-1)^2*(K-h*H)-(3-g)
      + n^4*(-2*H*(1+2*h)*d-(g+2)) = n^2*(P+2*H-5) := by
  rw [hg,hh]
  have hh' : 1+2*(-(3-5*n+3*n^2)*q) = -5*(n-1)^2*q := by
    linear_combination -hq
  rw [hh']
  linear_combination hrec + 10*n^4*H*q*hd +
    ((13*n^2-11*n+3)*H+2*n^4-5*n^2+3)*hq

def row (N : ℕ) (u : ℕ → R) (x : R) : R :=
  ∑ k ∈ range N, Deform.term x ((N:R)^2) u k

def mirror (N : ℕ) (u : ℕ → R) (i : ℕ) : R :=
  (-1:R)^i * row N u (-(i:R)-1)

private lemma FilePrivate_heighttwo_structural_Terminating.up_zero (x : R) {k j : ℕ} (hj : j < k) (hz : x+j+1=0) :
    Deform.up x k=0 := by
  exact prod_eq_zero (mem_range.mpr hj) hz

private lemma FilePrivate_heighttwo_structural_Terminating.down_zero (x t : R) {k j : ℕ} (hj : j < k) (hz : (x-j)^2-t=0) :
    Deform.down x t k=0 := by
  exact prod_eq_zero (mem_range.mpr hj) hz

private lemma FilePrivate_heighttwo_structural_Terminating.row_pair (N : ℕ) (hN : 2 ≤ N) (u : ℕ → R) (x : R) (hu : u 0=1)
    (hz : ∀ k, 2 ≤ k → k < N → Deform.term x ((N:R)^2) u k=0) :
    row N u x=1+u 1*(x^2-(N:R)^2)*(x+1) := by
  unfold row
  have h := sum_range_add (Deform.term x ((N:R)^2) u) 2 (N-2)
  rw [show 2+(N-2)=N by omega] at h
  rw [h,Finset.sum_eq_zero (f:=fun j => Deform.term x ((N:R)^2) u (2+j)) (by
    intro j hj
    exact hz _ (by omega) (by have := mem_range.mp hj; omega)),add_zero]
  simp [Deform.term,Deform.down,Deform.up,sum_range_succ,hu]

theorem mirror_endpoints (N : ℕ) (hN : 3 ≤ N) (ho : Odd N) (u : ℕ → R) (hu : u 0=1)
    (h1 : u 1*(1+(N:R)^2)=1) :
    mirror N u 0=1 ∧ mirror N u 1=(3-2*(N:R)^2)*u 1 ∧
    mirror N u (N-2)=-(3-5*(N:R)+3*(N:R)^2)*u 1 ∧ mirror N u (N-1)=1 := by
  have hs : (-1:R)^(N-1)=1 := (show Even (N-1) by obtain ⟨j,hj⟩:=ho; exact ⟨j,by omega⟩).neg_one_pow
  have ht : (-1:R)^(N-2) = -1 :=
    (show Odd (N-2) by obtain ⟨j,hj⟩:=ho; exact ⟨j-1,by omega⟩).neg_one_pow
  have lo (i : ℕ) (hi : i ≤ 1) : row N u (-(i:R)-1)=
      1+u 1*((-(i:R)-1)^2-(N:R)^2)*((-(i:R)-1)+1) := by
    apply row_pair N (by omega) u _ hu
    intro k hk _
    simp only [Deform.term,up_zero (-(i:R)-1) (j:=i) (by omega : i < k) (by ring),mul_zero]
  have high (i : ℕ) (hi : i ≤ 1) : row N u ((i:R)-(N:R))=
      1+u 1*(((i:R)-(N:R))^2-(N:R)^2)*(((i:R)-(N:R))+1) := by
    apply row_pair N (by omega) u _ hu
    intro k hk _
    simp only [Deform.term,down_zero ((i:R)-(N:R)) ((N:R)^2) (j:=i) (by omega : i < k)
      (by ring),mul_zero,zero_mul]
  unfold mirror
  rw [hs,ht,lo 0 (by decide),lo 1 (by decide)]
  have hc : -((N-2:ℕ):R)-1 = (1:ℕ)-(N:R) := by rw [Nat.cast_sub (by omega : 2 ≤ N)]; push_cast; ring
  have hc' : -((N-1:ℕ):R)-1 = (0:ℕ)-(N:R) := by rw [Nat.cast_sub (by omega : 1 ≤ N)]; push_cast; ring
  rw [hc,hc',high 1 (by decide),high 0 (by decide)]
  push_cast
  constructor
  · ring
  constructor
  · linear_combination h1
  constructor
  · linear_combination h1
  · ring

private theorem FilePrivate_heighttwo_structural_Terminating.normalize (x t a b c d e : R) (hd : x^2*d=1) (he : (x+1)^2*e=1)
    (hr : Deform.ca (-x-1) t*c + Deform.cb (-x-1) t*b - Deform.cc (-x-1) t*a=0) :
    (x+1)^2*a-(11*x*(x+1)+3)*b-x^2*c =
      t^2*(a*e+2*b*(e+d)+4*c*d) := by
  have hx : IsUnit x := isUnit_iff_exists_inv.mpr ⟨x*d,by linear_combination hd⟩
  have hy : IsUnit (x+1) := isUnit_iff_exists_inv.mpr ⟨(x+1)*e,by linear_combination he⟩
  apply ((hx.pow 3).mul (hy.pow 2)).mul_left_inj.mp
  unfold Deform.ca Deform.cb Deform.cc at hr
  linear_combination hr - x*(x+1)^2*t^2*(2*b+4*c)*hd - x^3*t^2*(a+2*b)*he

theorem mirror_adjoint (N : ℕ) (u d : ℕ → R)
    (hu : ∀ k, k < N-1 → u (k+1)*((k:R)+1)*(((k:R)+1)^2+(N:R)^2)=u k)
    (hd : ∀ k, 0 < k → k < N → (k:R)^2*d k=1) (i : ℕ) (hi : 0 < i) (hiN : i+1 < N) :
    adjoint ((N:R)^4) (mirror N u) d i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  let x : R := (k:R)+1
  have wz := Deform.recurrence (-x-1) ((N:R)^2) u (N-1) hu (by
    unfold Deform.term
    rw [up_zero (-x-1) (j:=k+1) (by omega : k+1 < N-1)
      (by dsimp [x]; push_cast; ring),mul_zero])
  rw [show N-1+1=N by omega] at wz
  change Deform.ca (-x-1) ((N:R)^2) * row N u (-x-1+1) =
    Deform.cb (-x-1) ((N:R)^2) * row N u (-x-1) +
    Deform.cc (-x-1) ((N:R)^2) * row N u (-x-1-1) at wz
  have hr : Deform.ca (-x-1) ((N:R)^2)*mirror N u k +
      Deform.cb (-x-1) ((N:R)^2)*mirror N u (k+1) -
      Deform.cc (-x-1) ((N:R)^2)*mirror N u (k+2)=0 := by
    unfold mirror
    simp only [show k+2=k+1+1 by omega, Nat.cast_add,Nat.cast_one,pow_succ (-1:R)]
    rw [show -(k:R)-1=(-x-1+1) by dsimp [x]; ring,
      show -((k:R)+1)-1=-x-1 by rfl,
      show -((k:R)+1+1)-1=-x-1-1 by dsimp [x]; ring]
    linear_combination ((-1:R)^k)*wz
  have h0 := hd (k+1) (by omega) (by omega)
  have h1 := hd (k+2) (by omega) (by omega)
  simp only [show k+2=k+1+1 by omega,Nat.cast_add,Nat.cast_one] at h0 h1
  simpa only [adjoint,Nat.succ_eq_add_one,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,x,← pow_mul,
    show 2*2=4 by decide] using normalize x ((N:R)^2) _ _ _ _ _ h0 h1 hr

theorem finite_identity (N : ℕ) (hN : 3 ≤ N) (ho : Odd N) (u d : ℕ → R)
    (hu0 : u 0=1)
    (hu : ∀ k, k < N-1 → u (k+1)*((k:R)+1)*(((k:R)+1)^2+(N:R)^2)=u k)
    (hd : ∀ k, 0 < k → k < N → (k:R)^2*d k=1) :
    (N:R)^4*(∑ j ∈ range (N-1), weighted (mirror N u) d (j+1)) =
      (N:R)^2*(B R N+2*B R (N-1)-5) := by
  have h1 := hu 0 (by omega)
  simp only [Nat.cast_zero,zero_add,one_pow,mul_one,hu0] at h1
  obtain ⟨e0,e1,eh,ee⟩ := mirror_endpoints N hN ho u hu0 h1
  have hsum := green_sum N (by omega) ((N:R)^4) (mirror N u) d (mirror_adjoint N u d hu hd)
  have b0 : B R 0=1 := by norm_num [B,aperyZetaTwo]
  have b1 : B R 1=3 := by norm_num [B,aperyZetaTwo,sum_range_succ]
  have d1 := hd 1 (by decide) (by omega)
  simp only [Nat.cast_one,one_pow,one_mul] at d1
  have hm : ((N-1:ℕ):R)=(N:R)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one]
  have dh := hd (N-1) (by omega) (by omega)
  rw [hm] at dh
  have hrecB := apery_rec (R:=R) (N-1)
  rw [hm,show N-1+1=N by omega,show N-1-1=N-2 by omega] at hrecB
  have hb : ((N:R)-1)^2*B R (N-2)=(N:R)^2*B R N-(11*(N:R)*((N:R)-1)+3)*B R (N-1) := by
    linear_combination -hrecB
  have hs : (-1:R)^(N-1)=1 :=
    (show Even (N-1) by obtain ⟨j,hj⟩:=ho; exact ⟨j,by omega⟩).neg_one_pow
  have ht : (-1:R)^(N-2) = -1 :=
    (show Odd (N-2) by obtain ⟨j,hj⟩:=ho; exact ⟨j-1,by omega⟩).neg_one_pow
  rw [hsum]
  unfold weighted wronskian
  simp only [show N-1-1=N-2 by omega,hs,ht,ee,eh,hm,one_mul,neg_one_mul,
    Nat.sub_self,pow_zero,pow_one,Nat.cast_one,one_pow,e0,e1,b0,b1,d1,mul_one]
  have hend := endpoint (R:=R) (N:R) (u 1) (d (N-1))
    ((3-2*(N:R)^2)*u 1) (-(3-5*(N:R)+3*(N:R)^2)*u 1)
    (B R (N-2)) (B R (N-1)) (B R N) (by simpa [mul_comm] using h1) dh rfl rfl hb
  linear_combination hend

end A362728.HeightTwo.Terminating

end
namespace A726Green
open A362728.HeightTwo.Terminating

def u (q k : ℕ) : ℚ :=
  ∏ j ∈ range k, (((j:ℚ)+1) * (((j:ℚ)+1)^2 + (q:ℚ)^2))⁻¹

def d (q i : ℕ) : ℚ :=
  (mirror q (u q) i + 2 * mirror q (u q) (i-1)) / 5

def a (i : ℕ) : ℚ :=
  (-1:ℚ)^i * (2 * B ℚ i - B ℚ (i-1)) / 5

def c (q : ℕ) : ℚ := (B ℚ q + 2 * B ℚ (q-1))/5

theorem green (q : ℕ) (ho : Odd q) :
    ∑ i ∈ range (q-1), a (i+1)*d q (i+1)/((i:ℚ)+1)^2 =
      -(c q-1)/(5*(q:ℚ)^2) := by
  by_cases hq : 3 ≤ q
  · have hu : ∀ k : ℕ, u q (k+1)*((k:ℚ)+1)*(((k:ℚ)+1)^2+(q:ℚ)^2)=u q k := by
      intro k
      unfold u
      rw [prod_range_succ]
      have h : ((k:ℚ)+1)^2+(q:ℚ)^2 ≠ 0 := by positivity
      field_simp
    have hd : ∀ k : ℕ, 0 < k → k < q → (k:ℚ)^2*((k:ℚ)^2)⁻¹=1 := by
      intro k hk _
      exact mul_inv_cancel₀ (by positivity)
    have h := finite_identity q hq ho (u q) (fun k => ((k:ℚ)^2)⁻¹)
      (by simp [u]) (fun k _ => hu k) hd
    have hterm : ∀ i : ℕ, weighted (mirror q (u q)) (fun k => ((k:ℚ)^2)⁻¹) (i+1) =
        (-25:ℚ) * (a (i+1)*d q (i+1)/((i:ℚ)+1)^2) := by
      intro i
      unfold weighted a d
      simp only [Nat.add_sub_cancel, pow_succ (-1:ℚ) i, Nat.cast_add, Nat.cast_one]
      ring
    simp_rw [hterm] at h
    rw [← mul_sum] at h
    have hq0 : (q:ℚ) ≠ 0 := by positivity
    unfold c
    field_simp
    apply mul_left_cancel₀ (show (q:ℚ)^2 ≠ 0 by positivity)
    linear_combination -h
  · obtain ⟨k,hk⟩ := ho
    have h1 : q=1 := by omega
    rw [h1]
    norm_num [c, B, aperyZetaTwo, sum_range_succ]

def moment (q : ℕ) : ℚ :=
  ∑ i ∈ range (q-1), a (i+1)*d q (i+1)/((i:ℚ)+1)^2

theorem green_difference (p n : ℕ) (hp : Odd p) (hn : Odd n)
    (h : ∃ m : ℤ, c (p*n) - c n = (p*n:ℚ)^3*m) :
    ∃ m : ℤ, moment (p*n) - moment n / (p:ℚ)^2 = (p*n:ℚ)*m/5 := by
  obtain ⟨m, hm⟩ := h
  have hp0 : (p:ℚ) ≠ 0 := by obtain ⟨k,hk⟩ := hp; exact_mod_cast (show p ≠ 0 by omega)
  have hn0 : (n:ℚ) ≠ 0 := by obtain ⟨k,hk⟩ := hn; exact_mod_cast (show n ≠ 0 by omega)
  refine ⟨-m, ?_⟩
  unfold moment
  rw [green (p*n) (hp.mul hn), green n hn, Nat.cast_mul, Int.cast_neg]
  field_simp
  linear_combination -hm

end A726Green

/- Quadratic transfer over any subring of the rationals. On multiples of q
only integrality of the sum is used. Off multiples use a local factor of k.
The two inputs X,Y represent T_q and the p-expanded T_(q/p). -/
namespace A726Transfer
open PowerSeries Finset

def multiple (R : Subring ℚ) (q x : ℚ) : Prop := ∃ y ∈ R, x = q*y

theorem local_term (R : Subring ℚ) {i k q j : ℕ} (hn : i+k = q*j)
    (h g z : ℚ) (hg : g ∈ R)
    (hyes : q ∣ k → z ∈ R ∧ multiple R q h)
    (hno : ¬ q ∣ k → (k:ℚ)*z = q*g ∧ multiple R k h) :
    multiple R ((q:ℚ)^3) ((q:ℚ)*i*h*z + (q:ℚ)^2*(h*g)) := by
  by_cases hk : q ∣ k
  · obtain ⟨hz,a,ha,rfl⟩ := hyes hk
    have hi : q ∣ i := (Nat.dvd_add_iff_left hk).mpr (by rw [hn]; exact dvd_mul_right q j)
    obtain ⟨m,rfl⟩ := hi
    refine ⟨m*a*z+a*g, R.add_mem (R.mul_mem (R.mul_mem (natCast_mem R m) ha) hz)
      (R.mul_mem ha hg), ?_⟩
    push_cast
    ring
  · obtain ⟨hz,a,ha,rfl⟩ := hno hk
    refine ⟨j*a*g, R.mul_mem (R.mul_mem (natCast_mem R j) ha) hg, ?_⟩
    have e : (i:ℚ)+k = q*j := by exact_mod_cast hn
    linear_combination q*i*a*hz + (q:ℚ)^2*a*g*e

theorem multiple_sum {ι : Type*} {R : Subring ℚ} {q : ℚ} (s : Finset ι)
    (f : ι → ℚ) (hf : ∀ i ∈ s, multiple R q (f i)) :
    multiple R q (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, R.zero_mem, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a,ha,ea⟩ := hf i (mem_insert_self i s)
    obtain ⟨b,hb,eb⟩ := ih (fun k hk => hf k (mem_insert_of_mem hk))
    exact ⟨a+b, R.add_mem ha hb, by rw [sum_insert hi,ea,eb,mul_add]⟩

theorem quadratic (R : Subring ℚ) (q j : ℕ) (X Y H G : PowerSeries ℚ)
    (hdiff : ∀ i, coeff i (X-Y) = (q:ℚ)*i*coeff i H)
    (hg : ∀ k, coeff k G ∈ R)
    (hyes : ∀ i k : ℕ, i+k=q*j → q ∣ k →
      coeff k (X+Y) ∈ R ∧ multiple R q (coeff i H))
    (hno : ∀ i k : ℕ, i+k=q*j → ¬ q ∣ k →
      (k:ℚ)*coeff k (X+Y) = q * coeff k G ∧ multiple R k (coeff i H))
    (hprod : multiple R q (coeff (q*j) (H*G))) :
    multiple R ((q:ℚ)^3) (coeff (q*j) (X^2) - coeff (q*j) (Y^2)) := by
  have e : multiple R ((q:ℚ)^3) (coeff (q*j) ((X-Y)*(X+Y)) +
      (q:ℚ)^2 * coeff (q*j) (H*G)) := by
    rw [coeff_mul, coeff_mul, mul_sum, ← sum_add_distrib]
    refine multiple_sum _ _ ?_
    rintro ⟨i,k⟩ hik
    have hn : i+k=q*j := mem_antidiagonal.mp hik
    simp only [hdiff]
    exact local_term R hn _ _ _ (hg k) (hyes i k hn) (hno i k hn)
  obtain ⟨a,ha,ea⟩ := e
  obtain ⟨b,hb,eb⟩ := hprod
  refine ⟨a-b, R.sub_mem ha hb, ?_⟩
  rw [show (X-Y)*(X+Y)=X^2-Y^2 by ring, map_sub, eb] at ea
  linear_combination ea

noncomputable section

def liftC (q : ℕ) (c : ℕ → ℚ) (i : ℕ) : ℚ :=
  if q ∣ i then c (i/q) else 0

def T (q : ℕ) (c : ℕ → ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun i => (q:ℚ) * (c i / (i:ℚ)) -
    if q ∣ i then c (i/q) / ((i/q:ℕ):ℚ) else 0

def H (p : ℕ) (c : ℕ → ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun i => (c i - liftC p c i)/(i:ℚ)^2

def G (p : ℕ) (c : ℕ → ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun i => c i + liftC p c i

theorem scale (q : ℕ) (_hq : 0 < q) (c : ℕ → ℚ) (i : ℕ) :
    (i:ℚ)*coeff i (T q c) = (q:ℚ)*(c i - liftC q c i) := by
  rw [T, coeff_mk, liftC]
  by_cases hi : i = 0
  · simp [hi]
  have hiq : (i:ℚ) ≠ 0 := by exact_mod_cast hi
  split_ifs with h
  · have e : (i:ℚ) = q*((i/q:ℕ):ℚ) := by exact_mod_cast (Nat.mul_div_cancel' h).symm
    have hd : ((i/q:ℕ):ℚ) ≠ 0 := right_ne_zero_of_mul (e ▸ hiq)
    field_simp
    linear_combination -c (i/q)*e
  · field_simp; ring

theorem scale_expand {p : ℕ} (hp : 0 < p) (q : ℕ) (hq : 0 < q)
    (c : ℕ → ℚ) (i : ℕ) :
    (i:ℚ)*coeff i (expand p hp.ne' (T q c)) =
      ((p*q:ℕ):ℚ)*(liftC p c i - liftC (p*q) c i) := by
  by_cases hi : p ∣ i
  · obtain ⟨k,rfl⟩ := hi
    rw [coeff_expand_mul, liftC, liftC, if_pos (dvd_mul_right _ _),
      Nat.mul_div_cancel_left k hp]
    simp only [Nat.mul_dvd_mul_iff_left hp, Nat.mul_div_mul_left _ _ hp]
    push_cast
    rw [mul_assoc, scale q hq c k, ← mul_assoc]
    rfl
  · have hn : ¬ p*q ∣ i := fun h => hi (dvd_trans (dvd_mul_right _ _) h)
    rw [coeff_expand_of_not_dvd _ _ _ hi, liftC, liftC, if_neg hi, if_neg hn]
    ring

theorem difference {p : ℕ} (hp : 0 < p) (q : ℕ) (hq : 0 < q)
    (c : ℕ → ℚ) (i : ℕ) :
    coeff i (T (p*q) c - expand p hp.ne' (T q c)) =
      ((p*q:ℕ):ℚ)*i*coeff i (H p c) := by
  rw [map_sub, H, coeff_mk]
  by_cases hi : i = 0
  · subst i
    rw [coeff_expand, if_pos (dvd_zero _), Nat.zero_div]
    simp [T]
  have hiq : (i:ℚ) ≠ 0 := by exact_mod_cast hi
  apply mul_left_cancel₀ hiq
  rw [mul_sub, scale _ (Nat.mul_pos hp hq), scale_expand hp q hq]
  field_simp
  ring

theorem integral_T (R : Subring ℚ) {p : ℕ} (hp : 0 < p) (c : ℕ → ℚ)
    (hh : ∀ i, coeff i (H p c) ∈ R) (r i : ℕ) :
    coeff i (T (p^r) c) ∈ R := by
  induction r generalizing i with
  | zero => simp [T]
  | succ r ih =>
    rw [pow_succ']
    have hd := difference hp _ (pow_pos hp r) c i
    rw [map_sub] at hd
    rw [sub_eq_iff_eq_add.mp hd, coeff_expand]
    refine R.add_mem (R.mul_mem (R.mul_mem (natCast_mem R _) (natCast_mem R _)) (hh i)) ?_
    split
    · exact ih _
    · exact R.zero_mem

theorem quadratic_tower (R : Subring ℚ) {p : ℕ} (hp : 0 < p) (c : ℕ → ℚ)
    (hc : ∀ i, c i ∈ R) (hh : ∀ i, coeff i (H p c) ∈ R) (r j : ℕ)
    (hdiv : ∀ i k : ℕ, i+k=p^(r+1)*j →
      multiple R (if p^(r+1) ∣ k then ((p^(r+1):ℕ):ℚ) else (k:ℚ)) (coeff i (H p c)))
    (hprod : multiple R ((p^(r+1):ℕ):ℚ) (coeff (p^(r+1)*j) (H p c * G p c))) :
    multiple R ((p:ℚ)^(3*(r+1)))
      (coeff (p^(r+1)*j) (T (p^(r+1)) c ^ 2) - coeff (p^r*j) (T (p^r) c ^ 2)) := by
  have hg : ∀ k, coeff k (G p c) ∈ R := by
    intro k
    rw [G, coeff_mk, liftC]
    refine R.add_mem (hc _) ?_
    split
    · exact hc _
    · exact R.zero_mem
  have hY : ∀ k, coeff k (expand p hp.ne' (T (p^r) c)) ∈ R := by
    intro k
    rw [coeff_expand]
    split
    · exact integral_T R hp c hh _ _
    · exact R.zero_mem
  have h := quadratic R (p^(r+1)) j (T (p^(r+1)) c) (expand p hp.ne' (T (p^r) c))
    (H p c) (G p c)
    (by rw [pow_succ']; exact difference hp _ (pow_pos hp r) c)
    hg (by
      intro i k e hk
      have d := hdiv i k e
      rw [if_pos hk] at d
      rw [map_add]
      exact ⟨R.add_mem (integral_T R hp c hh _ _) (hY _),d⟩)
    (by
      intro i k e hk
      have d := hdiv i k e
      rw [if_neg hk] at d
      refine ⟨?_,d⟩
      rw [map_add, mul_add, scale _ (pow_pos hp _), pow_succ', scale_expand hp _ (pow_pos hp _),
        G, coeff_mk]
      rw [pow_succ'] at hk
      simp only [liftC, if_neg hk]
      ring)
    hprod
  have ex : coeff (p^(r+1)*j) ((expand p hp.ne' (T (p^r) c))^2) =
      coeff (p^r*j) (T (p^r) c ^ 2) := by
    rw [← map_pow, pow_succ', mul_assoc, coeff_expand_mul]
  rw [ex, Nat.cast_pow, ← pow_mul, Nat.mul_comm (r+1) 3] at h
  exact h

variable {p : ℕ}

def loc (hp : p.Prime) : Subring ℚ where
  carrier := {x | ¬ p ∣ x.den}
  zero_mem' := by simp [hp.not_dvd_one]
  one_mem' := by simp [hp.not_dvd_one]
  neg_mem' := by simp
  add_mem' := by
    intro x y hx hy h
    exact (hp.dvd_mul.mp (dvd_trans h (Rat.add_den_dvd x y))).elim hx hy
  mul_mem' := by
    intro x y hx hy h
    exact (hp.dvd_mul.mp (dvd_trans h (Rat.mul_den_dvd x y))).elim hx hy

theorem inv_mem (hp : p.Prime) (n : ℕ) (hn : ¬p ∣ n) :
    (n:ℚ)⁻¹ ∈ loc hp := by
  have hn0 : (n:ℚ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 from fun h => hn (h ▸ dvd_zero p))
  change ¬p ∣ ((n:ℚ)⁻¹).den
  simpa [Rat.den_inv_of_ne_zero hn0] using hn

theorem divide_index (hp : p.Prime) {r i k j : ℕ} (e : i+k=p^r*j)
    {h : ℚ} (hh : multiple (loc hp) i h) :
    multiple (loc hp) (if p^r ∣ k then ((p^r:ℕ):ℚ) else (k:ℚ)) h := by
  obtain ⟨x,hx,rfl⟩ := hh
  split_ifs with hk
  · have hi : p^r ∣ i := (Nat.dvd_add_iff_left hk).mpr (by rw [e]; exact dvd_mul_right _ _)
    obtain ⟨m,rfl⟩ := hi
    exact ⟨m*x, (loc hp).mul_mem (natCast_mem _ _) hx, by push_cast; ring⟩
  · have hk0 : k ≠ 0 := fun z => hk (z ▸ dvd_zero _)
    obtain ⟨s,m,hm,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk0 p hp.ne_one
    have hs : s < r := by
      by_contra! h
      exact hk (dvd_mul_of_dvd_left (pow_dvd_pow p h) _)
    have hi : p^s ∣ i := (Nat.dvd_add_iff_left (dvd_mul_right (p^s) m)).mpr
      (by rw [e]; exact dvd_mul_of_dvd_left (pow_dvd_pow p hs.le) _)
    obtain ⟨n,rfl⟩ := hi
    have hm0 : (m:ℚ) ≠ 0 := by
      exact_mod_cast (show m ≠ 0 from fun h => hm (h ▸ dvd_zero p))
    refine ⟨n*(m:ℚ)⁻¹*x,(loc hp).mul_mem
      ((loc hp).mul_mem (natCast_mem _ _) (inv_mem hp m hm)) hx, ?_⟩
    push_cast
    field_simp

theorem seed_H (hp : p.Prime) (c : ℕ → ℚ)
    (hc : ∀ i, c i ∈ loc hp)
    (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      multiple (loc hp) ((p:ℚ)^(3*s)) (c (m*p^s) - c (m*p^(s-1)))) (i : ℕ) :
    multiple (loc hp) i (coeff i (H p c)) := by
  rw [H,coeff_mk,liftC]
  by_cases hi : i = 0
  · exact ⟨0, (loc hp).zero_mem, by simp [hi]⟩
  have hiq : (i:ℚ) ≠ 0 := by exact_mod_cast hi
  split_ifs with hpi
  · obtain ⟨s,m,hm,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hi p hp.ne_one
    have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
    have hs0 : 0 < s := by
      by_contra! h
      have : i=m := by simpa [Nat.eq_zero_of_le_zero h] using he
      exact hm (this ▸ hpi)
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs0.ne'
    rw [Nat.mul_comm] at he
    have hdiv : i/p = m*p^t := by
      rw [he,pow_succ,← mul_assoc,Nat.mul_div_cancel _ hp.pos]
    obtain ⟨a,ha,ea⟩ := hs m (t+1) (Nat.pos_of_ne_zero hm0) hs0
    rw [Nat.add_sub_cancel] at ea
    rw [Nat.succ_eq_add_one] at he
    rw [hdiv, he, ea]
    refine ⟨a*((m:ℚ)⁻¹)^3, (loc hp).mul_mem ha ((loc hp).pow_mem (inv_mem hp m hm) _), ?_⟩
    have hm' : (m:ℚ) ≠ 0 := by exact_mod_cast hm0
    have hp' : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    push_cast
    rw [Nat.mul_comm 3, pow_mul]
    field_simp
  · refine ⟨c i*((i:ℚ)⁻¹)^3, (loc hp).mul_mem (hc _) ((loc hp).pow_mem (inv_mem hp i hpi) _), ?_⟩
    field_simp
    ring

theorem criterion (hp : p.Prime) (c : ℕ → ℚ)
    (hc : ∀ i, c i ∈ loc hp)
    (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      multiple (loc hp) ((p:ℚ)^(3*s)) (c (m*p^s) - c (m*p^(s-1))))
    (r j : ℕ) (hr : 0 < r)
    (hprod : multiple (loc hp) ((p^r:ℕ):ℚ) (coeff (p^r*j) (H p c * G p c))) :
    ∃ u v : ℤ, ¬ (p:ℤ) ∣ v ∧
      coeff (p^r*j) (T (p^r) c ^ 2) -
        coeff (p^(r-1)*j) (T (p^(r-1)) c ^ 2) = (p:ℚ)^(3*r)*u/v := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hh : ∀ i, coeff i (H p c) ∈ loc hp := by
    intro i
    obtain ⟨a,ha,ea⟩ := seed_H hp c hc hs i
    rw [ea]
    exact (loc hp).mul_mem (natCast_mem _ _) ha
  obtain ⟨a,ha,ea⟩ := quadratic_tower (loc hp) hp.pos c hc hh t j
    (fun i _ e => divide_index hp e (seed_H hp c hc hs i)) hprod
  exact ⟨a.num,a.den,fun hd => ha (Int.natCast_dvd_natCast.mp hd),
    by rw [Nat.succ_eq_add_one,Nat.add_sub_cancel,ea, mul_div_assoc,Int.cast_natCast,Rat.num_div_den]⟩

end
end A726Transfer

/- From the aligned block theorem to the rational witness in the exact
quadratic leaf. In the combined proof this follows Block and Transfer. -/
open Finset PowerSeries A726Block

namespace A726Transfer
variable {R : Type*} [CommRing R]

def revCut (p t b : ℕ) (f : Profile R) : Profile R :=
  fun i => f (b*p^t+(p^t-i))

def kernel (f : Profile R) (i k : ℕ) : R :=
  (f i).1*(f k).2 + (f i).2*(f k).1

theorem window_sum (f : Profile R) (p t j : ℕ)
    (h : ∀ a b, (p:R)^t ∣ pair p t (cut p t a f) (revCut p t b f))
    (hz : (p:R)^t ∣ kernel f (p^t*j) 0) :
    (p:R)^t ∣ ∑ i ∈ range (p^t*j+1), kernel f i (p^t*j-i) := by
  rw [sum_range_succ, Nat.sub_self]
  refine dvd_add ?_ hz
  rw [Nat.mul_comm (p^t) j, by_blocks]
  refine dvd_sum fun a ha => ?_
  have e : j*p^t = a*p^t+(j-1-a)*p^t+p^t := by
    have := mem_range.mp ha
    conv_lhs => rw [show j=a+(j-1-a)+1 by omega, add_mul, add_mul, one_mul]
  convert h a (j-1-a) using 1
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  unfold kernel cut revCut
  rw [show j*p^t-(a*p^t+i)=(j-1-a)*p^t+(p^t-i) by omega]

variable {p : ℕ}

theorem window_product (hp : p.Prime) (hp2 : 2 < p) (t j : ℕ)
    (H G : PowerSeries ℚ) (f : Profile (loc hp))
    (hg : ∀ i, ((f i).1:ℚ) = coeff i G)
    (hh : ∀ i, ((f i).2:ℚ) = coeff i H)
    (h : ∀ a b, (p:loc hp)^t ∣ pair p t (cut p t a f) (revCut p t b f))
    (hz : (p:loc hp)^t ∣ kernel f (p^t*j) 0) :
    multiple (loc hp) ((p^t:ℕ):ℚ) (coeff (p^t*j) (H*G)) := by
  obtain ⟨w,hw⟩ := window_sum f p t j h hz
  have hw' := congrArg (loc hp).subtype hw
  simp only [map_sum,kernel,map_add,map_mul,map_pow,map_natCast,Subring.subtype_apply,hg,hh] at hw'
  have hi := inv_mem hp 2 (Nat.not_dvd_of_pos_of_lt (by decide) hp2)
  refine ⟨(w:ℚ)*(2:ℚ)⁻¹,(loc hp).mul_mem w.property (by simpa using hi), ?_⟩
  have e : coeff (p^t*j) (G*H) + coeff (p^t*j) (H*G) = (p:ℚ)^t * (w:ℚ) := by
    rw [coeff_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← sum_add_distrib]
    exact hw'
  rw [mul_comm G H] at e
  rw [Nat.cast_pow]
  linear_combination e / 2

theorem from_blocks (hp : p.Prime) (hp2 : 2 < p) (c : ℕ → ℚ)
    (hc : ∀ i, c i ∈ loc hp)
    (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      multiple (loc hp) ((p:ℚ)^(3*s)) (c (m*p^s) - c (m*p^(s-1))))
    (f : Profile (loc hp))
    (hg : ∀ i, ((f i).1:ℚ) = coeff i (G p c))
    (hh : ∀ i, ((f i).2:ℚ) = coeff i (H p c))
    (r j : ℕ) (hr : 0 < r)
    (h : ∀ a b, (p:loc hp)^r ∣ pair p r (cut p r a f) (revCut p r b f)) :
    ∃ u v : ℤ, ¬ (p:ℤ) ∣ v ∧
      coeff (p^r*j) (T (p^r) c ^ 2) -
        coeff (p^(r-1)*j) (T (p^(r-1)) c ^ 2) = (p:ℚ)^(3*r)*u/v := by
  refine criterion hp c hc hs r j hr (window_product hp hp2 r j _ _ f hg hh h ?_)
  have h0 : (f 0).2 = 0 := by
    apply Subtype.ext
    rw [hh]
    simp [H]
  obtain ⟨a,ha,ea⟩ := seed_H hp c hc hs (p^r*j)
  have hn : (p:loc hp)^r ∣ (f (p^r*j)).2 := by
    refine ⟨j*⟨a,ha⟩, ?_⟩
    apply Subtype.ext
    rw [hh,ea]
    push_cast
    ring
  unfold kernel
  rw [h0, mul_zero, zero_add]
  exact dvd_mul_of_dvd_left hn _

end A726Transfer

/- The deformed pairing at the two adjacent levels. This follows Block,
Green and Transfer in the assembled file. -/
namespace A726Green
open A726Block A726Transfer Finset

def term (q i : ℕ) : ℚ := a i*d q i/(i:ℚ)^2

theorem moment_sum (q : ℕ) (hq : 0 < q) :
    ∑ i ∈ range q, term q i = moment q := by
  unfold moment
  conv_lhs => rw [← Nat.sub_add_cancel hq, sum_range_succ', Nat.sub_add_cancel hq]
  simp only [term, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0),
    div_zero, add_zero]

theorem sparse (p n : ℕ) (hp : 0 < p) (hn : 0 < n) :
    ∑ i ∈ range (p*n), liftC p a i * liftC p (d n) i / (i:ℚ)^2 =
      moment n / (p:ℚ)^2 := by
  rw [← moment_sum n hn, Finset.sum_div]
  conv_lhs => rw [Nat.mul_comm p n, by_blocks]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hp)]
  · simp only [add_zero, liftC, if_pos (dvd_mul_left p b),
      Nat.mul_div_cancel _ hp, Nat.cast_mul, term, mul_pow]
    ring
  · intro i hi hi0
    have h : ¬ p ∣ b*p+i := fun hd =>
      Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hi0) (mem_range.mp hi)
        ((Nat.dvd_add_iff_right (dvd_mul_left p b)).mpr hd)
    simp [liftC,h]

variable {p : ℕ}

def matchPair (hp : p.Prime) (n : ℕ) (f g : Profile (loc hp)) : Prop :=
  (f 0).1 = 0 ∧ (f 0).2 = 0 ∧ ∀ i, 0 < i → i < p*n →
    ((f i).1:ℚ) = d (p*n) i + liftC p (d n) i ∧
    ((f i).2:ℚ) = (d (p*n) i - liftC p (d n) i)/(i:ℚ)^2 ∧
    ((g i).1:ℚ) = a i + liftC p a i ∧
    ((g i).2:ℚ) = (a i - liftC p a i)/(i:ℚ)^2

theorem anchor (hp : p.Prime) (hp7 : 7 ≤ p) (r : ℕ)
    (f g : Profile (loc hp)) (hfg : matchPair hp (p^r) f g)
    (hseed : ∃ m : ℤ, c (p*p^r)-c (p^r) = ((p:ℚ)*(p^r:ℕ))^3*m) :
    (p:loc hp)^(r+1) ∣ pair p (r+1) f g := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hn := pow_pos hp.pos r
  have e : ((pair (R:=loc hp) p (r+1) f g):ℚ) =
      2 * (moment (p*p^r) - moment (p^r)/(p:ℚ)^2) := by
    unfold pair
    rw [pow_succ', ← moment_sum (p*p^r) (Nat.mul_pos hp.pos hn),
      ← sparse _ _ hp.pos hn, ← sum_sub_distrib, mul_sum]
    push_cast
    refine sum_congr rfl fun i hi => ?_
    by_cases h0 : i = 0
    · subst i
      simp [hfg.1,hfg.2.1,term]
    obtain ⟨h1,h2,h3,h4⟩ := hfg.2.2 i (Nat.pos_of_ne_zero h0) (mem_range.mp hi)
    rw [h1,h2,h3,h4]
    unfold term
    ring
  obtain ⟨m,hm⟩ := green_difference p (p^r) hodd hodd.pow hseed
  have h5 : (5:ℚ)⁻¹ ∈ loc hp := by
    simpa using inv_mem hp 5 (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  refine ⟨(1+1)*(m:loc hp)*⟨_,h5⟩, ?_⟩
  apply Subtype.ext
  rw [e,hm]
  push_cast
  ring

end A726Green

/- Elementary valuation facts for the denominator subring. Requires Transfer. -/
namespace A726Local
open A726Transfer
variable {p : ℕ} (hp : p.Prime)

theorem unit_nat {n : ℕ} (hn : ¬ p ∣ n) : IsUnit (n : loc hp) := by
  refine IsUnit.of_mul_eq_one (⟨_,inv_mem hp n hn⟩ : loc hp) ?_
  apply Subtype.ext
  have h : (n:ℚ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 from fun e => hn (e ▸ dvd_zero _))
  simp [h]

theorem unit_int {n : ℤ} (hn : ¬ (p:ℤ) ∣ n) : IsUnit (n : loc hp) := by
  rw [Int.natCast_dvd] at hn
  have h := unit_nat hp hn
  cases n with
  | ofNat n => simpa using h
  | negSucc n => simpa [Int.cast_negSucc] using h.neg

theorem unit_two (h : 7 ≤ p) : IsUnit (2 : loc hp) := by
  simpa using unit_nat hp (n:=2) (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))

theorem factor {x : loc hp} (hx : x ≠ 0) :
    ∃ n : ℕ, ∃ y : loc hp, IsUnit y ∧ x = (p:loc hp)^n*y := by
  have hx' : (x:ℚ) ≠ 0 := fun h => hx (Subtype.ext h)
  have hn : (x:ℚ).num.natAbs ≠ 0 := by simp [hx']
  obtain ⟨n,m,hm,h⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  obtain ⟨a,ha⟩ := (Int.natCast_dvd.mpr (show p^n ∣ (x:ℚ).num.natAbs by rw [h]; exact dvd_mul_right _ _))
  have hm' : ¬ (p:ℤ) ∣ a := by
    rw [Int.natCast_dvd]
    rw [ha,Int.natAbs_mul,Int.natAbs_natCast] at h
    rwa [mul_left_cancel₀ (pow_ne_zero n hp.ne_zero) h]
  let d : loc hp := ⟨_,inv_mem hp (x:ℚ).den x.property⟩
  have hd : ((x:ℚ).den : loc hp) * d = 1 := by
    apply Subtype.ext
    simp [d, Rat.den_ne_zero]
  refine ⟨n,a*d,(unit_int hp hm').mul (IsUnit.of_mul_eq_one_right _ hd),?_⟩
  apply Subtype.ext
  have he := Rat.num_div_den (x:ℚ)
  rw [ha,div_eq_mul_inv] at he
  push_cast at he
  simpa [d,mul_assoc] using he.symm

theorem cmp (x u : loc hp) : u ∣ x ∨ p*x ∣ u := by
  by_cases hx : x = 0
  · exact .inl (hx ▸ dvd_zero _)
  by_cases hu : u = 0
  · exact .inr (hu ▸ dvd_zero _)
  obtain ⟨m,a,ha,rfl⟩ := factor hp hx
  obtain ⟨n,b,hb,rfl⟩ := factor hp hu
  rw [hb.mul_right_dvd, ← mul_assoc, ha.mul_right_dvd, ← pow_succ']
  rcases le_or_gt n m with h|h
  · exact .inl (dvd_mul_of_dvd_left (pow_dvd_pow _ h) _)
  · exact .inr (dvd_mul_of_dvd_left (pow_dvd_pow _ h) _)

theorem p_nonunit : ¬ IsUnit (p : loc hp) := by
  intro h
  obtain ⟨y,hy⟩ := h.dvd (a:=1)
  have e := congrArg (fun v : loc hp => (v:ℚ)) hy
  change (1:ℚ) = ((p:loc hp):ℚ)*(y:ℚ) at e
  rw [Subring.coe_natCast, ← Rat.num_div_den (y:ℚ), ← mul_div_assoc,
    eq_div_iff (by exact_mod_cast (y:ℚ).den_ne_zero),one_mul] at e
  exact y.property (Int.natCast_dvd_natCast.mp ⟨(y:ℚ).num, by exact_mod_cast e⟩)

theorem unit_shift {x y : loc hp} (hx : IsUnit x) (h : (p:loc hp) ∣ y-x) :
    IsUnit y := by
  rcases cmp hp 1 y with h1|h1
  · exact isUnit_of_dvd_one h1
  rw [mul_one] at h1
  have hd := dvd_sub h1 h
  rw [sub_sub_cancel] at hd
  exact (p_nonunit hp (isUnit_of_dvd_unit hd hx)).elim

theorem unit_one_add {y : loc hp} (h : (p:loc hp) ∣ y) : IsUnit (1+y) :=
  unit_shift hp isUnit_one (by simpa)
theorem unit_one_sub {y : loc hp} (h : (p:loc hp) ∣ y) : IsUnit (1-y) :=
  unit_shift hp isUnit_one (by simpa)

end A726Local

/- Bounds for the summation by parts at every digit, including the excluded
endpoint. The input is the three polynomial recurrence equations (2). -/
namespace A726Digit
open A726Transfer A726Local
variable {p : ℕ} {hp : p.Prime}
variable {R : Type*} [CommRing R]

structure Step (x u T A B S P : R) : Prop where
  a : u*(u^2+T)*A = (x^2-T)*(x+u)*P
  b : u*(u^2+T)*B = x*((x-u)^2-T)*P
  s : u*(u^2+T)*S = ((x-u)^2-T)*(x+u)*P

def defect (x u A B S P : R) :=
  4*u^2*(P-S-B) - x*((9*u-7*x)*A+(12*u+7*x)*B)

theorem step_small {x u t A B S P : loc hp}
    (hx : x ≠ 0) (ht : (p:loc hp) ∣ t) (hux : u ∣ x)
    (e : Step x u (x^2*t) A B S P) :
    x ∣ u*A ∧ x ∣ u*B ∧ x ∣ u*(P-S) ∧ x^2*t ∣ defect x u A B S P := by
  obtain ⟨v,rfl⟩ := hux
  have hu := left_ne_zero_of_mul hx
  have h3 := pow_ne_zero 3 hu
  have hw := unit_one_add hp (dvd_mul_of_dvd_right ht (v^2))
  have ea : (1+v^2*t)*A = v^2*(1-t)*(v+1)*P := by
    apply mul_left_cancel₀ h3
    linear_combination e.a
  have eb : (1+v^2*t)*B = v*((v-1)^2-v^2*t)*P := by
    apply mul_left_cancel₀ h3
    linear_combination e.b
  have es : (1+v^2*t)*(P-S) = v*(1+v-v^2+2*v*t+v^2*t)*P := by
    apply mul_left_cancel₀ h3
    linear_combination -e.s
  have ec := correction _ _ _ _ _ _ _ e.a e.b e.s
  refine ⟨mul_dvd_mul_left u (hw.dvd_mul_left.mp ⟨v*(1-t)*(v+1)*P, by rw [ea]; ring⟩),
    mul_dvd_mul_left u (hw.dvd_mul_left.mp ⟨((v-1)^2-v^2*t)*P, by rw [eb]; ring⟩),
    mul_dvd_mul_left u (hw.dvd_mul_left.mp ⟨_,by rw [es,mul_assoc]⟩),
    hw.dvd_mul_left.mp ⟨(8+17*v+14*v^2)*P,?_⟩⟩
  apply mul_left_cancel₀ h3
  unfold defect
  linear_combination ec

theorem step_large {x u t A B S P : loc hp}
    (_hx : x ≠ 0) (ht : (p:loc hp) ∣ t) (hux : (p:loc hp)*x ∣ u)
    (hu : u*(u^2+x^2*t) ≠ 0)
    (e : Step x u (x^2*t) A B S P) :
    x ∣ u*A ∧ x ∣ u*B ∧ x ∣ u*(P-S) ∧ x^2*t ∣ defect x u A B S P := by
  rw [mul_comm] at hux
  obtain ⟨c,rfl⟩ := hux
  simp only [mul_assoc x (p:loc hp) c] at e hu ⊢
  let v := (p:loc hp)*c
  have hw := (unit_one_sub hp ht).mul (unit_one_add hp (dvd_mul_right (p:loc hp) c))
  have ec := correction _ _ _ _ _ _ _ e.a e.b e.s
  have hd : x ∣ x*v := dvd_mul_right _ _
  refine ⟨dvd_mul_of_dvd_left hd _, dvd_mul_of_dvd_left hd _, dvd_mul_of_dvd_left hd _,
    hw.dvd_mul_left.mp ⟨v*(8*v^2+17*v+14)*A,?_⟩⟩
  apply mul_left_cancel₀ hu
  unfold defect v
  linear_combination (1-t)*(1+p*c)*ec -
    x^2*t*(p*c)*(8*(p*c)^2+17*(p*c)+14)*e.a

theorem step_bound {x u t A B S P : loc hp}
    (hx : x ≠ 0) (ht : (p:loc hp) ∣ t)
    (hu : u*(u^2+x^2*t) ≠ 0 ∨ (u=0 ∧ A=B ∧ A=S))
    (e : Step x u (x^2*t) A B S P) :
    x ∣ u*A ∧ x ∣ u*B ∧ x ∣ u*(P-S) ∧ x^2*t ∣ defect x u A B S P ∧
    ((x-u)^2-x^2*t)*A = (x^2-x^2*t)*S := by
  rcases hu with h|⟨rfl,rfl,rfl⟩
  · have b := (cmp hp x u).elim (fun d => step_small hx ht d e)
      (fun d => step_large hx ht d h e)
    have ha := (state_step _ _ _ _ _ _ _ _ e.a e.b e.s).1
    exact ⟨b.1,b.2.1,b.2.2.1,b.2.2.2,sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left h)⟩
  · simp [defect]

end A726Digit

/- From unnormalized block sums to both normalized rows by finite
summation. The ordinary case is an exact identity (T=0). -/
namespace A726Digit
open Finset A726Transfer A726Local
variable {R : Type*} [CommRing R]

def rowA (x u A S h F L : R) := (F-(2*u-x)*h)*A+(L-x*h)*S
def row4 (x u A B S h F M : R) :=
  4*F*B+4*M*S+h*((9*u-7*x)*A+(12*u+7*x)*B)

def prev (S : ℕ → R) (i : ℕ) := if i = 0 then 0 else S (i-1)

theorem shift_parts (f S : ℕ → R) (n : ℕ) (hf : f 0 = 0) (hs : S n = 0) :
    ∑ i ∈ range n, (f (i+1)-f i)*S i =
      ∑ i ∈ range (n+1), f i*(prev S i-S i) := by
  rw [parts f S n hf hs, sum_range_succ']
  simp [prev,hf]

structure Tile (x T A B S K K' J J' V F L M a b : R) : Prop where
  poly : V = 1-x*K+x^2*F
  fineA : x*T ∣ a - (V*A+x^2*L*S-T*(2*J*A+(J'-J)*S))
  fineB : x*T ∣ b - (V*B+x*(K'-K)*S+x^2*M*S-2*T*J*B)

theorem tile_sums (x T : R) (n : ℕ) (A B S K J V F L M a b : ℕ → R)
    (hK : K 0 = 0) (hJ : J 0 = 0) (ha : A n = 0) (hb : B n = 0) (hs : S n = 0)
    (htile : ∀ i < n, Tile x T (A i) (B i) (S i) (K i) (K (i+1)) (J i) (J (i+1))
      (V i) (F i) (L i) (M i) (a i) (b i)) :
    (x*T ∣ (∑ i ∈ range n, (a i-A i)) -
      ∑ i ∈ range (n+1), ((V i-1)*A i+x^2*L i*S i-T*(2*J i*A i+J i*(prev S i-S i)))) ∧
    (x*T ∣ (∑ i ∈ range n, (b i-B i)) -
      ∑ i ∈ range (n+1), ((V i-1)*B i+x*K i*(prev S i-S i)+x^2*M i*S i-2*T*J i*B i)) := by
  constructor
  · have d := dvd_sum (s:=range n) (fun i hi => (htile i (mem_range.mp hi)).fineA)
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, shift_parts J S n hJ hs] at d
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sub_mul, one_mul]
    simp only [sum_range_succ _ n,ha,hs,mul_zero,add_zero] at d ⊢
    convert d using 1
    ring
  · have d := dvd_sum (s:=range n) (fun i hi => (htile i (mem_range.mp hi)).fineB)
    simp only [mul_assoc x (K _ - K _),sum_sub_distrib, sum_add_distrib, ← mul_sum,
      shift_parts K S n hK hs] at d
    simp only [mul_assoc x (K _),sum_sub_distrib, sum_add_distrib, ← mul_sum, sub_mul, one_mul]
    simp only [sum_range_succ _ n,hb,hs,mul_zero,add_zero] at d ⊢
    convert d using 1
    ring

variable {p : ℕ} {hp : p.Prime}

theorem one_row {x u t A B S P K J V h F L M : loc hp}
    (hx : x ≠ 0) (ht : (p:loc hp) ∣ t)
    (hu : u*(u^2+x^2*t) ≠ 0 ∨ (u=0 ∧ A=B ∧ A=S))
    (e : Step x u (x^2*t) A B S P)
    (hk : K = u^2*h) (hj : u ∣ J)
    (hv : V = 1-x*K+x^2*F ∨ (A=0 ∧ B=0)) :
    let T := x^2*t
    (x*T ∣ ((V-1)*A+x^2*L*S-T*(2*J*A+J*(P-S))) - x^2*rowA x u A S h F L) ∧
    (x*T ∣ 4*((V-1)*B+x*K*(P-S)+x^2*M*S-2*T*J*B) - x^2*row4 x u A B S h F M) := by
  obtain ⟨da,db,ds,de,ha⟩ := step_bound hx ht hu e
  obtain ⟨c,hc⟩ := hj
  have ra : (V-1)*A+x^2*L*S =
      x^2*rowA x u A S h F L-x*(x^2*t)*h*(A-S) := by
    rcases hv with hv|⟨rfl,_⟩
    · exact row_zero _ _ _ _ _ _ _ _ _ _ hk hv ha
    · simpa [rowA] using row_zero x u (x^2*t) 0 S h F L K (1-x*K+x^2*F) hk rfl ha
  have rb : 4*((V-1)*B+x*K*(P-S)+x^2*M*S) =
      x^2*row4 x u A B S h F M+x*h*defect x u A B S P := by
    rcases hv with hv|⟨_,rfl⟩
    · exact row_one _ _ _ _ _ _ _ _ _ _ _ _ hk hv rfl
    · simpa [row4,defect] using row_one x u 0 A P S h F M K (1-x*K+x^2*F)
        (defect x u A 0 S P) hk rfl rfl
  obtain ⟨a,ea⟩ := da
  obtain ⟨b,eb⟩ := db
  obtain ⟨s,es⟩ := ds
  obtain ⟨d,ed⟩ := de
  dsimp only
  rw [ra,mul_sub 4,rb,hc,ed]
  constructor
  · refine ⟨-h*(A-S)-c*(2*a+s),?_⟩
    linear_combination -2*x^2*t*c*ea - x^2*t*c*es
  · refine ⟨h*d-8*c*b,?_⟩
    linear_combination -8*x^2*t*c*eb

theorem normalized (n : ℕ) (x t q : loc hp)
    (u A B S h K J V F L M a b : ℕ → loc hp)
    (hx : x ≠ 0) (ht : (p:loc hp) ∣ t) (hq : q ∣ x*t)
    (hK : K 0 = 0) (hJ : J 0 = 0) (ha : A n = 0) (hb : B n = 0) (hs : S n = 0)
    (hu : ∀ i ≤ n, u i*((u i)^2+x^2*t) ≠ 0 ∨ (u i=0 ∧ A i=B i ∧ A i=S i))
    (e : ∀ i ≤ n, Step x (u i) (x^2*t) (A i) (B i) (S i) (prev S i))
    (hk : ∀ i ≤ n, K i = (u i)^2*h i) (hj : ∀ i ≤ n, u i ∣ J i)
    (htile : ∀ i < n, Tile x (x^2*t) (A i) (B i) (S i) (K i) (K (i+1)) (J i) (J (i+1))
      (V i) (F i) (L i) (M i) (a i) (b i)) :
    (x^2*q ∣ (∑ i ∈ range n, (a i-A i)) -
      x^2*∑ i ∈ range n, rowA x (u i) (A i) (S i) (h i) (F i) (L i)) ∧
    (x^2*q ∣ 4*(∑ i ∈ range n, (b i-B i)) -
      x^2*∑ i ∈ range n, row4 x (u i) (A i) (B i) (S i) (h i) (F i) (M i)) := by
  have d : x^2*q ∣ x*(x^2*t) := by
    rw [show x*(x^2*t)=x^2*(x*t) by ring]
    exact mul_dvd_mul_left _ hq
  have single := fun i (hi : i ∈ range (n+1)) =>
    one_row (L:=L i) (M:=M i) (V:=V i) hx ht (hu i (mem_range_succ_iff.mp hi))
      (e i (mem_range_succ_iff.mp hi)) (hk i (mem_range_succ_iff.mp hi))
      (hj i (mem_range_succ_iff.mp hi)) (by
        rcases (mem_range_succ_iff.mp hi).eq_or_lt with rfl | hlt
        · exact .inr ⟨ha,hb⟩
        · exact .inl (htile i hlt).poly)
  obtain ⟨da,db⟩ := tile_sums x _ n A B S K J V F L M a b hK hJ ha hb hs htile
  constructor
  · have s := dvd_sum (s:=range (n+1)) fun i hi => (single i hi).1
    rw [sum_sub_distrib, ← mul_sum] at s
    have c := dvd_trans d (dvd_add da s)
    rw [sub_add_sub_cancel, sum_range_succ _ n] at c
    simpa only [rowA,ha,hs,mul_zero,add_zero] using c
  · have s := dvd_sum (s:=range (n+1)) fun i hi => (single i hi).2
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at s
    have d4 := dvd_mul_of_dvd_right db 4
    rw [mul_sub] at d4
    have c := dvd_trans d (dvd_add d4 s)
    rw [sub_add_sub_cancel, sum_range_succ _ n] at c
    simpa only [row4,ha,hb,hs,mul_zero,add_zero] using c

end A726Digit

/- Unit products, their integral quadratic remainders and the explicit
first variation of the deformed product. Index j records the unit j+1,
or zero if that index is skipped. -/
namespace A726Digit
open Finset A726Transfer A726Local
noncomputable section
variable {R : Type*} [CommRing R]
def K (a : ℕ → R) (n : ℕ) := ∑ i ∈ range n, a i
def J (a : ℕ → R) (n : ℕ) := ∑ i ∈ range n, (a i)^2
def v (x y : R) := (1-x*y)^2*(1+x*y)
def V (a : ℕ → R) (x : R) (n : ℕ) := ∏ i ∈ range n, v x (a i)
def F (a : ℕ → R) (x : R) : ℕ → R
  | 0 => 0
  | n+1 => F a x n*(1-x*a n)+K a n*a n+V a x n*(x*(a n)^3-(a n)^2)
def lin (a : ℕ → R) (x : R) (n : ℕ) := -K a n + x*F a x n

theorem V_eq (a : ℕ → R) (x : R) (n : ℕ) :
    V a x n = 1-x*K a n+x^2*F a x n := by
  induction n with
  | zero => simp [V,K,F]
  | succ n ih =>
    rw [show V a x (n+1) = V a x n*v x (a n) from prod_range_succ _ _,
      show K a (n+1) = K a n+a n from sum_range_succ _ _,F,ih,v]
    ring

theorem V_lin (a : ℕ → R) (x : R) (n : ℕ) :
    V a x n = 1+x*lin a x n := by rw [V_eq,lin]; ring

def den (T y : R) := Ring.inverse (1+T*y^2)
def w (x T y : R) := ((1-x*y)^2-T*y^2)*(1+x*y)*den T y
def W (a : ℕ → R) (x T : R) (n : ℕ) := ∏ i ∈ range n, w x T (a i)

theorem w_eq (x T y d : R) (hd : T=x*d) (hu : IsUnit (1+T*y^2)) :
    ∃ r, w x T y = v x y + T*(x*r - 2*y^2) := by
  have h : (1+T*y^2)*den T y=1 := Ring.mul_inverse_cancel _ hu
  refine ⟨y^2*(2*d*y^2+x*y^2-x^2*y^3)*den T y,?_⟩
  unfold w v
  subst T
  linear_combination ((1-x*y)^2*(1+x*y)-2*(x*d)*y^2)*h

theorem W_eq (a : ℕ → R) (x T : R) (hd : x ∣ T)
    (hu : ∀ i, IsUnit (1+T*(a i)^2)) (n : ℕ) :
    ∃ r, W a x T n = V a x n + T*(x*r - 2*J a n) := by
  induction n with
  | zero => exact ⟨0,by simp [V,W,J]⟩
  | succ n ih =>
    obtain ⟨d,hd⟩ := hd
    obtain ⟨r,hr⟩ := ih
    obtain ⟨s,hs⟩ := w_eq x T (a n) d hd (hu n)
    let b := -a n-x*(a n)^2+x^2*(a n)^3
    have h : v x (a n) = 1+x*b := by unfold v b; ring
    rw [show W a x T (n+1) = W a x T n*w x T (a n) from prod_range_succ _ _,
      show V a x (n+1) = V a x n*v x (a n) from prod_range_succ _ _,
      show J a (n+1) = J a n+(a n)^2 from sum_range_succ _ _, hr,hs]
    refine ⟨r+s+b*(x*r-2*J a n)+(lin a x n+d*(x*r-2*J a n))*(x*s-2*(a n)^2),?_⟩
    rw [h,V_lin,hd]
    ring

def ell (a : ℕ → R) (x : R) (n : ℕ) :=
  V a x n*(1+x*a n)*(a n)^2
def emm (a : ℕ → R) (x : R) (n : ℕ) :=
  (lin a x n+V a x n*(-2*a n+x*(a n)^2))*a n
def left (a : ℕ → R) (x T : R) (n : ℕ) :=
  W a x T n*(x^2-T)*(1+x*a n)*(a n)^2*den T (a n)
def right (a : ℕ → R) (x T : R) (n : ℕ) :=
  W a x T n*x*((1-x*a n)^2-T*(a n)^2)*a n*den T (a n)

theorem partial_eq (a : ℕ → R) (x T : R) (hd : x ∣ T)
    (hu : ∀ i, IsUnit (1+T*(a i)^2)) (n : ℕ) :
    ∃ r, W a x T n*den T (a n) = V a x n + T*r := by
  obtain ⟨s,hs⟩ := W_eq a x T hd hu n
  have h : (1+T*(a n)^2)*den T (a n)=1 := Ring.mul_inverse_cancel _ (hu n)
  refine ⟨(x*s-2*J a n-V a x n*(a n)^2)*den T (a n),?_⟩
  rw [hs]
  linear_combination V a x n*h

theorem tails (a : ℕ → R) (x T : R) (hd : x ∣ T)
    (hu : ∀ i, IsUnit (1+T*(a i)^2)) (n : ℕ) :
    (x*T ∣ left a x T n - (x^2*ell a x n-T*(a n)^2)) ∧
    (x*T ∣ right a x T n - (x*a n+x^2*emm a x n)) := by
  obtain ⟨r,hr⟩ := partial_eq a x T hd hu n
  obtain ⟨d,hd⟩ := hd
  constructor
  · refine ⟨(a n)^2*((x-d)*r*(1+x*a n)-lin a x n-V a x n*a n),?_⟩
    unfold left ell
    subst T
    linear_combination ((x^2-x*d)*(1+x*a n)*(a n)^2)*hr -
      x*d*(a n)^2*(V_lin a x n)
  · refine ⟨a n*(r*((1-x*a n)^2-T*(a n)^2)-V a x n*(a n)^2),?_⟩
    unfold right emm
    linear_combination x*((1-x*a n)^2-T*(a n)^2)*a n*hr + x*a n*(V_lin a x n)

end
end A726Digit

/- Explicit normalized rows for the ordinary and deformed digit sums,
without any product expansion hypotheses. -/
namespace A726Digit
open A726Transfer A726Local Finset
noncomputable section
variable {R : Type*} [CommRing R]

def chunk (p : ℕ) (f : ℕ → R) (u : ℕ) := ∑ i ∈ range p, f (u+i)
def fine (p : ℕ) (a : ℕ → R) (x T : R) (f : ℕ → R) (u : ℕ) (Y S : R) :=
  W a x T u*Y+chunk p f u*S

theorem make_tile (a : ℕ → R) (x T : R) (hd : x ∣ T)
    (hu : ∀ i, IsUnit (1+T*(a i)^2)) (p u : ℕ) (A B S : R) :
    Tile x T A B S (K a u) (K a (u+p)) (J a u) (J a (u+p)) (V a x u)
      (F a x u) (chunk p (ell a x) u) (chunk p (emm a x) u)
      (fine p a x T (left a x T) u A S) (fine p a x T (right a x T) u B S) := by
  obtain ⟨r,hr⟩ := W_eq a x T hd hu u
  have hl := dvd_sum (s:=range p) fun i _ => (tails a x T hd hu (u+i)).1
  have hb := dvd_sum (s:=range p) fun i _ => (tails a x T hd hu (u+i)).2
  simp only [sum_sub_distrib,sum_add_distrib, ← mul_sum] at hl hb
  obtain ⟨l,el⟩ := hl
  obtain ⟨b,eb⟩ := hb
  refine ⟨V_eq _ _ _, ⟨r*A+l*S,?_⟩, ⟨r*B+b*S,?_⟩⟩
  · unfold fine J chunk
    rw [sum_range_add]
    unfold J at hr
    linear_combination A*hr + S*el
  · unfold fine K chunk
    rw [sum_range_add]
    linear_combination B*hr + S*eb

variable {p : ℕ} {hp : p.Prime}

def raw (p : ℕ) (a : ℕ → R) (x T : R) (f : ℕ → R) (Y S : ℕ → R) (n : ℕ) :=
  ∑ i ∈ range n, (fine p a x T f (p*i) (Y i) (S i) - Y i)

def phiA (p : ℕ) (a : ℕ → R) (x : R) (h A S : ℕ → R) (n : ℕ) :=
  ∑ i ∈ range n, rowA x ↑(p*i) (A i) (S i) (h (p*i)) (F a x (p*i))
    (chunk p (ell a x) (p*i))
def phi4 (p : ℕ) (a : ℕ → R) (x : R) (h A B S : ℕ → R) (n : ℕ) :=
  ∑ i ∈ range n, row4 x ↑(p*i) (A i) (B i) (S i) (h (p*i)) (F a x (p*i))
    (chunk p (emm a x) (p*i))

theorem first_digit (n : ℕ) (a h A B S : ℕ → loc hp) (x T q : loc hp)
    (hx : x ≠ 0) (hT : ∃ t, (p:loc hp) ∣ t ∧ q ∣ x*t ∧ T=x^2*t)
    (ha : A n = 0) (hb : B n = 0) (hs : S n = 0)
    (hu : ∀ i ≤ n, (↑(p*i):loc hp)*(↑(p*i)^2+T) ≠ 0 ∨
      ((↑(p*i):loc hp)=0 ∧ A i=B i ∧ A i=S i))
    (e : ∀ i ≤ n, Step x ↑(p*i) T (A i) (B i) (S i) (prev S i))
    (hk : ∀ u : ℕ, p ∣ u → K a u = (u:loc hp)^2*h u)
    (hj : ∀ u : ℕ, p ∣ u → (u:loc hp) ∣ J a u) :
    (x^2*q ∣ raw p a x T (left a x T) A S n - x^2*phiA p a x h A S n) ∧
    (x^2*q ∣ 4*raw p a x T (right a x T) B S n - x^2*phi4 p a x h A B S n) := by
  obtain ⟨t,ht,hq,rfl⟩ := hT
  apply normalized n x t q (fun i => ↑(p*i)) A B S (fun i => h (p*i))
    (fun i => K a (p*i)) (fun i => J a (p*i)) (fun i => V a x (p*i))
    (fun i => F a x (p*i)) (fun i => chunk p (ell a x) (p*i))
    (fun i => chunk p (emm a x) (p*i))
    (fun i => fine p a x (x^2*t) (left a x (x^2*t)) (p*i) (A i) (S i))
    (fun i => fine p a x (x^2*t) (right a x (x^2*t)) (p*i) (B i) (S i))
    hx ht hq (by simp [K]) (by simp [J]) ha hb hs hu e
    (fun i _ => hk _ (dvd_mul_right _ _)) (fun i _ => hj _ (dvd_mul_right _ _))
  intro i _
  rw [Nat.mul_succ]
  exact make_tile _ _ _ (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _)
    (fun j => unit_one_add hp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ht _) _)) _ _ _ _ _

theorem ordinary (x : loc hp) : ∃ t, (p:loc hp) ∣ t ∧ (0:loc hp) ∣ x*t ∧ (0:loc hp)=x^2*t :=
  ⟨0,by simp⟩

theorem deformed {x q : loc hp} (hd : (p:loc hp)*x ∣ q) :
    ∃ t, (p:loc hp) ∣ t ∧ q ∣ x*t ∧ q^2=x^2*t := by
  obtain ⟨c,rfl⟩ := hd
  exact ⟨(p*c)^2, ⟨p*c^2, by ring⟩, ⟨p*c,by ring⟩, by ring⟩

end
end A726Digit

/- Finite residue lifting for functions admitting an integral linear
approximation. The base square sum uses the doubling permutation. -/
namespace A726Harm
open A726Local A726Transfer A726Digit Finset
noncomputable section
variable {p : ℕ} {hp : p.Prime}

def recip (hp : p.Prime) (n : ℕ) : loc hp :=
  if p ∣ n then 0 else Ring.inverse (n:loc hp)
def a (hp : p.Prime) (i : ℕ) := recip hp (i+1)

theorem rec_mul {n : ℕ} (hn : ¬ p ∣ n) : (n:loc hp)*recip hp n = 1 := by
  rw [recip,if_neg hn,Ring.mul_inverse_cancel _ (unit_nat hp hn)]

theorem rec_shift (hp : p.Prime) (i : ℕ) {d : ℕ} (hd : p ∣ d) :
    a hp (i+d) - a hp i = -(d:loc hp)*a hp i*a hp (i+d) := by
  unfold a
  rw [show i+d+1=i+1+d by omega]
  by_cases h : p ∣ i+1
  · simp [recip,h,dvd_add h hd]
  have he := rec_mul (hp:=hp) (show ¬p ∣ i+1+d by rwa [← Nat.dvd_add_iff_left hd])
  rw [Nat.cast_add] at he
  linear_combination recip hp (i+1)*he - recip hp (i+1+d)*(rec_mul (hp:=hp) h)

def Regular (f : ℕ → loc hp) : Prop :=
  ∀ i, ∃ b, ∀ d : ℕ, p ∣ d → (d:loc hp)^2 ∣ f (i+d) - f i - d*b

theorem reg_a (hp : p.Prime) (u : ℕ) : Regular (fun i => a hp (u+i)) := by
  intro i
  refine ⟨-(a hp (u+i))^2,fun d hd => ?_⟩
  dsimp
  rw [← Nat.add_assoc]
  refine ⟨(a hp (u+i))^2*a hp (u+i+d),?_⟩
  linear_combination (1-d*a hp (u+i))*rec_shift hp (u+i) hd

theorem reg_zero (hp : p.Prime) : Regular (a hp) := by simpa using reg_a hp 0

theorem Regular.mul {f g : ℕ → loc hp} (hf : Regular f) (hg : Regular g) :
    Regular (fun i => f i*g i) := by
  intro i
  obtain ⟨a,ha⟩ := hf i
  obtain ⟨b,hb⟩ := hg i
  refine ⟨a*g i+f i*b,fun d hd => ?_⟩
  obtain ⟨c,hc⟩ := ha d hd
  obtain ⟨e,he⟩ := hb d hd
  refine ⟨c*g (i+d)+(f i+d*a)*e+a*b,?_⟩
  dsimp
  linear_combination g (i+d)*hc + (f i+d*a)*he

theorem sum_indices (h7 : 7 ≤ p) : (p:loc hp) ∣ ∑ b ∈ range p, (b:loc hp) := by
  apply (unit_two hp h7).dvd_mul_right.mp
  exact ⟨↑(p-1),by rw [← Nat.cast_sum]; exact_mod_cast sum_range_id_mul_two p⟩

theorem lift_step {f : ℕ → loc hp} (hf : Regular f) (h7 : 7 ≤ p)
    {d : ℕ} (hd : p ∣ d) :
    (p:loc hp)*d ∣ (∑ i ∈ range (p*d), f i) - p*(∑ i ∈ range d, f i) := by
  rw [A726Block.by_blocks,sum_comm,mul_sum,← sum_sub_distrib]
  refine dvd_sum fun i _ => ?_
  obtain ⟨a,ha⟩ := hf i
  have h : (d:loc hp)^2 ∣ ∑ b ∈ range p, (f (b*d+i)-f i-(b:loc hp)*d*a) := by
    refine dvd_sum fun b _ => ?_
    have z := ha (b*d) (dvd_mul_of_dvd_right hd b)
    rw [Nat.add_comm i,Nat.cast_mul,mul_pow] at z
    exact dvd_trans (dvd_mul_left _ _) z
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← sum_mul,← sum_mul] at h
  have hp' : (p:loc hp) ∣ (d:loc hp) := by obtain ⟨m,rfl⟩ := hd; exact ⟨m,Nat.cast_mul _ _⟩
  obtain ⟨c,hc⟩ := sum_indices (hp:=hp) h7
  rw [hc] at h
  have h' := dvd_trans (show (p:loc hp)*d ∣ (d:loc hp)^2 by
    rw [sq]; exact mul_dvd_mul_right hp' _) h
  obtain ⟨e,he⟩ := h'
  exact ⟨e+c*a,by linear_combination he⟩

theorem lift_sum {f : ℕ → loc hp} (hf : Regular f) (h7 : 7 ≤ p)
    (base : (p:loc hp) ∣ ∑ i ∈ range p, f i) {u : ℕ} (hu : p ∣ u) :
    (u:loc hp) ∣ ∑ i ∈ range u, f i := by
  by_cases hz : u = 0
  · simp [hz]
  obtain ⟨s,m,hm,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hz p hp.ne_one
  have hs : 0 < s := by
    by_contra! h
    exact hm (by simpa [Nat.eq_zero_of_le_zero h] using hu)
  have hs' : ((p^s:ℕ):loc hp) ∣ ∑ i ∈ range (p^s), f i := by
    clear hu hz
    induction s,hs using Nat.le_induction with
    | base => simpa using base
    | succ n hn ih =>
      have z := dvd_add (lift_step hf h7 (dvd_pow_self p (by omega : n ≠ 0)))
        (mul_dvd_mul_left (p:loc hp) ih)
      rw [sub_add_cancel] at z
      rwa [pow_succ',Nat.cast_mul]
  rw [Nat.mul_comm,A726Block.by_blocks,Nat.cast_mul,(unit_nat hp hm).mul_left_dvd]
  refine dvd_sum fun b _ => ?_
  have hb := dvd_sum (s:=range (p^s)) fun i _ => show ((p^s:ℕ):loc hp) ∣ f (b*p^s+i)-f i from by
    obtain ⟨c,hc⟩ := hf i
    have h := hc (b*p^s) (dvd_mul_of_dvd_right (dvd_pow_self p hs.ne') _)
    rw [Nat.add_comm i,Nat.cast_mul] at h
    obtain ⟨d,hd⟩ := h
    exact ⟨b*c+b^2*↑(p^s:ℕ)*d,by linear_combination hd⟩
  rw [sum_sub_distrib] at hb
  simpa only [sub_add_cancel] using dvd_add hb hs'

end
end A726Harm

/- Complete reciprocal sums and the reflection congruence for the
normalized harmonic row. No analytic limits or p-adic completion. -/
namespace A726Harm
open A726Local A726Transfer A726Digit Finset
noncomputable section
variable {p : ℕ} {hp : p.Prime}

theorem double_recip (h7 : 7 ≤ p) (i : ℕ) :
    (p:loc hp) ∣ 2*recip hp (2*i%p)-recip hp i := by
  have ht : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  by_cases hi : p ∣ i
  · simp [recip,hi,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hi 2)]
  have hn : ¬ p ∣ 2*i%p := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.mod_mod,← Nat.dvd_iff_mod_eq_zero]
    exact fun h => (hp.dvd_mul.mp h).elim ht hi
  have he : ((2*i%p:ℕ):loc hp)+p*((2*i/p:ℕ):loc hp)=2*i := by
    exact_mod_cast Nat.mod_add_div (2*i) p
  refine ⟨↑(2*i/p:ℕ)*recip hp (2*i%p)*recip hp i,?_⟩
  linear_combination -2*recip hp (2*i%p)*(rec_mul (hp:=hp) hi) +
    recip hp i*(rec_mul (hp:=hp) hn) - recip hp (2*i%p)*recip hp i*he

theorem power_base (h7 : 7 ≤ p) {k : ℕ}
    (hk : IsUnit ((2:loc hp)^k-1)) :
    (p:loc hp) ∣ ∑ i ∈ range p, (a hp i)^k := by
  let f : ℕ → ℕ := fun i => 2*i%p
  have inj : Set.InjOn f ↑(range p) := by
    intro i hi j hj he
    have hc := hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega))
    exact (Nat.ModEq.cancel_left_of_coprime hc (show 2*i ≡ 2*j [MOD p] from he)).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  have hbij : (range p).image f = range p := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ =>
      mem_range.mpr (Nat.mod_lt _ hp.pos)) ?_
    exact le_of_eq (card_image_of_injOn inj).symm
  have hsum : ∑ i ∈ range p, (recip hp (f i))^k = ∑ i ∈ range p, (recip hp i)^k := by
    rw [← sum_image (f:=fun i => (recip hp i)^k) inj,hbij]
  have d := dvd_sum (s:=range p) fun i _ => dvd_trans (double_recip (hp:=hp) h7 i)
    (sub_dvd_pow_sub_pow _ _ k)
  simp only [sum_sub_distrib,mul_pow,← mul_sum] at d
  rw [hsum,← sub_one_mul] at d
  have he := sum_range_succ' (fun i => (recip hp i)^k) p
  rw [sum_range_succ] at he
  simp only [show recip hp 0=0 by simp [recip],show recip hp p=0 by simp [recip],
    add_left_inj] at he
  unfold a
  rw [← he]
  exact hk.dvd_mul_left.mp d

theorem power_sum (h7 : 7 ≤ p) {k : ℕ}
    (hk : IsUnit ((2:loc hp)^k-1)) {u : ℕ} (hu : p ∣ u) :
    (u:loc hp) ∣ ∑ i ∈ range u, (a hp i)^k := by
  refine lift_sum ?_ h7 (power_base h7 hk) hu
  clear hk
  induction k with
  | zero => intro i; exact ⟨0, by simp⟩
  | succ k ih => simp only [pow_succ]; exact ih.mul (reg_zero hp)

theorem J_dvd (h7 : 7 ≤ p) {u : ℕ} (hu : p ∣ u) : (u:loc hp) ∣ J (a hp) u := by
  apply power_sum h7 _ hu
  have h3 := unit_nat hp (n:=3) (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  convert h3 using 1
  norm_num

theorem fourth (h7 : 7 ≤ p) {u : ℕ} (hu : p ∣ u) :
    (u:loc hp) ∣ ∑ i ∈ range u, (a hp i)^4 := by
  apply power_sum h7 _ hu
  have h3 := unit_nat hp (n:=3) (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h5 := unit_nat hp (n:=5) (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  convert h3.mul h5 using 1
  norm_num

theorem reflect_id {u i : ℕ} (hu : p ∣ u) (hi : i < u-1) :
    a hp i + a hp (u-1-1-i) = (u:loc hp)*a hp i*a hp (u-1-1-i) := by
  unfold a
  have e : i+1+(u-1-1-i+1)=u := by omega
  rw [← e] at hu
  by_cases h : p ∣ i+1
  · have h' := (Nat.dvd_add_iff_right h).mpr hu
    simp [recip,h,h']
  have h' : ¬ p ∣ u-1-1-i+1 := fun d => h ((Nat.dvd_add_iff_left d).mpr hu)
  have he : (↑(i+1:ℕ):loc hp)+↑(u-1-1-i+1:ℕ) = u := by exact_mod_cast e
  linear_combination -recip hp (u-1-1-i+1)*(rec_mul (hp:=hp) h)
    -recip hp (i+1)*(rec_mul (hp:=hp) h') + recip hp (i+1)*recip hp (u-1-1-i+1)*he

theorem refl_sum (f : loc hp → loc hp) (hf : f 0 = 0) {u : ℕ} (hu : p ∣ u) :
    ∑ i ∈ range (u-1), (f (a hp i)+f (a hp (u-1-1-i))) =
      2*∑ i ∈ range u, f (a hp i) := by
  rw [sum_add_distrib,sum_range_reflect (fun i => f (a hp i)),two_mul]
  by_cases h : u=0
  · simp [h]
  have hu' : u-1+1=u := Nat.sub_add_cancel (by omega)
  have e := sum_range_succ (fun i => f (a hp i)) (u-1)
  rw [hu',show a hp (u-1) = 0 by simp [a,hu',recip,hu],hf,add_zero] at e
  rw [e]

theorem cube (h7 : 7 ≤ p) {u : ℕ} (hu : p ∣ u) :
    (u:loc hp) ∣ ∑ i ∈ range u, (a hp i)^3 := by
  apply (unit_two hp h7).dvd_mul_left.mp
  rw [← refl_sum (fun y : loc hp => y^3) (by simp) hu]
  refine dvd_sum fun i hi => ?_
  let b := a hp (u-1-1-i)
  refine ⟨a hp i*b*((a hp i)^2-a hp i*b+b^2),?_⟩
  linear_combination ((a hp i)^2-a hp i*b+b^2)*reflect_id (hp:=hp) hu (mem_range.mp hi)

theorem reflection (h7 : 7 ≤ p) {u : ℕ} (hu : p ∣ u) :
    (u:loc hp)^3 ∣ 2*K (a hp) u+u*J (a hp) u := by
  have h : (u:loc hp)^3 ∣
      2*(∑ i ∈ range u, (a hp i+↑u*(a hp i)^2+ (u:loc hp)^2*(a hp i)^3)) -
      (↑u*J (a hp) u+(u:loc hp)^2*∑ i ∈ range u, (a hp i)^3) := by
    unfold J
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum]
    rw [show ∀ a b c : loc hp, 2*(a+b+c)-(b+c)=2*a+b+c by intros; ring]
    rw [← refl_sum (fun y : loc hp => y) rfl hu]
    have e (k : ℕ) (hk : k ≠ 0) : ∑ i ∈ range u, (a hp i)^k =
        ∑ i ∈ range (u-1), (a hp i)^k := by
      by_cases hz : u=0
      · simp [hz]
      have hu' : u-1+1=u := Nat.sub_add_cancel (by omega)
      have e := sum_range_succ (fun i => (a hp i)^k) (u-1)
      rwa [hu',show a hp (u-1)=0 by simp [a,hu',recip,hu],zero_pow hk,add_zero] at e
    rw [e 2 (by decide),e 3 (by decide),mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine dvd_sum fun i hi => ?_
    refine ⟨(a hp i)^3*a hp (u-1-1-i),?_⟩
    linear_combination (1+u*a hp i+(u:loc hp)^2*(a hp i)^2)*
      reflect_id (hp:=hp) hu (mem_range.mp hi)
  obtain ⟨c,hc⟩ := cube (hp:=hp) h7 hu
  obtain ⟨b,hb⟩ := h
  simp only [sum_add_distrib,← mul_sum,hc] at hb
  refine ⟨b-c,?_⟩
  unfold K J at *
  linear_combination hb
end
end A726Harm

/- Normalizing K at nonzero multiples, with the precision gain when
the block count is p. -/
namespace A726Harm
open A726Local A726Transfer A726Digit Finset
noncomputable section
variable {p : ℕ} {hp : p.Prime}

theorem K_dvd (h7 : 7 ≤ p) {u : ℕ} (hu : p ∣ u) :
    (u:loc hp)^2 ∣ K (a hp) u := by
  apply (unit_two hp h7).dvd_mul_left.mp
  have d := dvd_trans (pow_dvd_pow (u:loc hp) (by decide : 2 ≤ 3)) (reflection h7 hu)
  have j := mul_dvd_mul_left (u:loc hp) (J_dvd (hp:=hp) h7 hu)
  rw [← sq] at j
  simpa only [add_sub_cancel_right] using dvd_sub d j

def NormK (hp : p.Prime) (h : ℕ → loc hp) :=
  ∀ u : ℕ, p ∣ u → K (a hp) u = (u:loc hp)^2*h u

theorem exists_h (hp : p.Prime) (h7 : 7 ≤ p) : ∃ h, NormK hp h := by
  have e : ∀ u : ℕ, ∃ b : loc hp, p ∣ u → K (a hp) u = (u:loc hp)^2*b := by
    intro u
    by_cases hu : p ∣ u
    · obtain ⟨b,hb⟩ := K_dvd (hp:=hp) h7 hu
      exact ⟨b,fun _ => hb⟩
    exact ⟨0,fun h => (hu h).elim⟩
  exact Classical.axiomOfChoice e

theorem J_norm (h7 : 7 ≤ p) {h : ℕ → loc hp} (hh : NormK hp h) {u : ℕ} (hu : p ∣ u) :
    (u:loc hp)^2 ∣ J (a hp) u + 2*u*h u := by
  by_cases hz : u=0
  · simp [hz,J]
  have h0 : (u:loc hp) ≠ 0 := by exact_mod_cast hz
  obtain ⟨c,hc⟩ := reflection (hp:=hp) h7 hu
  rw [hh u hu] at hc
  refine ⟨c,mul_left_cancel₀ h0 ?_⟩
  linear_combination hc

def cubes (hp : p.Prime) (u : ℕ) := ∑ i ∈ range u, (a hp i)^3

theorem J_block (h7 : 7 ≤ p) {u : ℕ} (hu : p ∣ u) (b : ℕ) :
    (u:loc hp)^3 ∣ (∑ i ∈ range u, (a hp (b*u+i))^2) -
      J (a hp) u + 2*b*u*cubes hp u := by
  have ht : (u:loc hp)^3 ∣ ∑ i ∈ range u,
      ((a hp (b*u+i))^2-(a hp i)^2+2*b*u*(a hp i)^3-3*(b*u:loc hp)^2*(a hp i)^4) := by
    refine dvd_sum fun i _ => ?_
    have e := rec_shift hp i (dvd_mul_of_dvd_right hu b)
    rw [Nat.add_comm i,Nat.cast_mul] at e
    let y := a hp i
    let z := a hp (b*u+i)
    let d : loc hp := b*u
    change z-y = -d*y*z at e
    change (u:loc hp)^3 ∣ z^2-y^2+2*b*u*y^3-3*d^2*y^4
    refine ⟨-(b:loc hp)^3*y^3*z*(z+3*y),?_⟩
    have e' : z^2-y^2+2*d*y^3-3*d^2*y^4 =
        -d^3*y^3*z*(z+3*y) := by
      linear_combination (z+y-d*y*(z+2*y)+d^2*y^2*(z+3*y))*e
    unfold d at *
    linear_combination e'
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at ht
  obtain ⟨r,hr⟩ := fourth (hp:=hp) h7 hu
  obtain ⟨c,hc⟩ := ht
  rw [hr] at hc
  refine ⟨c+3*b^2*r,?_⟩
  unfold cubes J
  linear_combination hc

theorem J_scale (h7 : 7 ≤ p) {u m : ℕ} (hu : p ∣ u) (hm : ¬p ∣ m ∨ m=p) :
    (u:loc hp)^2*m ∣ J (a hp) (m*u) - m*J (a hp) u := by
  have hs := dvd_sum (s:=range m) fun b _ => J_block (hp:=hp) h7 hu b
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
    ← sum_mul,← mul_sum] at hs
  obtain ⟨c,hc⟩ := hs
  obtain ⟨d,hd⟩ := cube (hp:=hp) h7 hu
  unfold cubes at hc
  rw [hd] at hc
  unfold J at *
  rw [A726Block.by_blocks (fun i => (a hp i)^2) m u]
  rcases hm with hm|hm
  · rw [(unit_nat hp hm).mul_right_dvd]
    exact ⟨u*c-2*(∑ i ∈ range m, (i:loc hp))*d,by linear_combination hc⟩
  · subst m
    obtain ⟨b,hb⟩ := sum_indices (hp:=hp) h7
    obtain ⟨e,he⟩ := (Nat.cast_dvd_cast hu : (p:loc hp) ∣ u)
    rw [hb] at hc
    refine ⟨e*c-2*b*d,?_⟩
    linear_combination hc + (u:loc hp)^2*c*he

theorem h_simple (h7 : 7 ≤ p) {h : ℕ → loc hp} (hh : NormK hp h) {u m : ℕ}
    (hu : p ∣ u) (hm : ¬p ∣ m ∨ m=p) : (u:loc hp) ∣ h (m*u)-h u := by
  by_cases hz : u=0
  · simp [hz]
  have hm0 : m ≠ 0 := fun e => hm.elim (fun nh => nh (e ▸ dvd_zero _))
    (fun he => hp.ne_zero (he ▸ e))
  have hne : (m:loc hp)*u ≠ 0 := by exact_mod_cast mul_ne_zero hm0 hz
  obtain ⟨r,hr⟩ := J_norm h7 hh (dvd_mul_of_dvd_right hu m)
  obtain ⟨s,hs⟩ := J_norm h7 hh hu
  obtain ⟨c,hc⟩ := J_scale (hp:=hp) h7 hu hm
  rw [Nat.cast_mul] at hr
  apply (unit_two hp h7).dvd_mul_left.mp
  refine ⟨m*r-s-c,mul_left_cancel₀ hne ?_⟩
  linear_combination hr - m*hs - hc

theorem h_scale (h7 : 7 ≤ p) {h : ℕ → loc hp} (hh : NormK hp h) {u m : ℕ}
    (hu : p ∣ u) (hm : m ≠ 0) : (u:loc hp) ∣ h (m*u)-h u := by
  obtain ⟨s,b,hb,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  clear hm
  induction s with
  | zero => rw [pow_zero,one_mul]; exact h_simple h7 hh hu (.inl hb)
  | succ s ih =>
    rw [pow_succ',mul_assoc,mul_assoc]
    have d := h_simple h7 hh (dvd_mul_of_dvd_right hu (p^s*b)) (.inr rfl)
    have e := dvd_trans (Nat.cast_dvd_cast (dvd_mul_left u (p^s*b))) d
    simpa only [sub_add_sub_cancel,Nat.mul_assoc] using dvd_add e ih

theorem h_common (h7 : 7 ≤ p) {h : ℕ → loc hp} (hh : NormK hp h) {u v : ℕ}
    (hu : p ∣ u) (hv : p ∣ v) (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    {d : loc hp} (du : d ∣ u) (dv : d ∣ v) : d ∣ h u-h v := by
  have a := dvd_trans du (h_scale h7 hh hu hv0)
  have b := dvd_trans dv (h_scale h7 hh hv hu0)
  rw [Nat.mul_comm] at a
  simpa only [sub_sub_sub_cancel_left] using dvd_sub b a

end
end A726Harm

/- Integral Lipschitz extensions of K(u)/u² to any prescribed finite
precision, with the actual reciprocal array in the first digit theorem. -/
namespace A726Harm
open A726Local A726Transfer A726Digit Finset
noncomputable section
variable {p : ℕ} {hp : p.Prime}

theorem mixed (h7 : 7 ≤ p) {u d : ℕ} (hu : p ∣ u) (hd : p ∣ d) :
    (d:loc hp) ∣ ∑ i ∈ range d, (a hp i)^2*a hp (u+i) := by
  have r : Regular (fun i => (a hp i)^2*a hp (u+i)) := by
    simp only [sq]
    exact ((reg_zero hp).mul (reg_zero hp)).mul (reg_a hp u)
  refine lift_sum r h7 ?_ hd
  have e : (p:loc hp) ∣ ∑ i ∈ range p, ((a hp i)^2*a hp (u+i)-(a hp i)^3) := by
    refine dvd_sum fun i _ => ?_
    rw [Nat.add_comm u]
    apply dvd_trans (Nat.cast_dvd_cast hu : (p:loc hp) ∣ u)
    refine ⟨-(a hp i)^3*a hp (i+u),?_⟩
    linear_combination (a hp i)^2*rec_shift hp i hu
  rw [sum_sub_distrib] at e
  simpa only [sub_add_cancel] using dvd_add e (cube (hp:=hp) h7 (dvd_refl p))

theorem K_shift (h7 : 7 ≤ p) {u d : ℕ} (hu : p ∣ u) (hd : p ∣ d) :
    (u:loc hp)^2*d ∣ K (a hp) (u+d)-K (a hp) u-K (a hp) d+u*J (a hp) d := by
  obtain ⟨c,hc⟩ := mixed (hp:=hp) h7 hu hd
  refine ⟨c,?_⟩
  unfold K J
  rw [sum_range_add,add_sub_cancel_left,mul_assoc,← hc,mul_sum,mul_sum,← sum_sub_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.add_comm u]
  linear_combination (1-u*a hp i)*rec_shift hp i hu

theorem h_lip (h7 : 7 ≤ p) {h : ℕ → loc hp} (hh : NormK hp h) {u d : ℕ}
    (hu : p ∣ u) (hd : p ∣ d) (hu0 : u ≠ 0) :
    (d:loc hp) ∣ h (u+d)-h u := by
  by_cases hd0 : d=0
  · simp [hd0]
  rcases cmp hp (u:loc hp) (d:loc hp) with h|hdiv
  · exact h_common h7 hh (dvd_add hu hd) hu (by omega) hu0
      (by rw [Nat.cast_add]; exact dvd_add h (dvd_refl _)) h
  rw [mul_comm] at hdiv
  obtain ⟨c,hc⟩ := hdiv
  rw [mul_assoc] at hc
  have hu' : (u:loc hp) ≠ 0 := by exact_mod_cast hu0
  obtain ⟨g,hg⟩ := h_common h7 hh hd hu hd0 hu0
    (show (u:loc hp) ∣ d from ⟨_,hc⟩) (dvd_refl _)
  obtain ⟨j,hj⟩ := J_norm h7 hh hd
  obtain ⟨r,hr⟩ := K_shift (hp:=hp) h7 hu hd
  rw [hh _ (dvd_add hu hd),hh u hu,hh d hd,Nat.cast_add] at hr
  apply ((unit_one_add hp (dvd_mul_right (p:loc hp) c)).pow 2).dvd_mul_left.mp
  refine ⟨(p*c+2)*g-p*c*j+r,mul_left_cancel₀ (pow_ne_zero 2 hu') ?_⟩
  rw [hc] at hj hr ⊢
  linear_combination hr - u*hj + ((u*(p*c):loc hp)^2+2*u*(u*(p*c)))*hg

def ContinuousAtDepth (hp : p.Prime) (r : ℕ) (h : ℕ → loc hp) :=
  ∀ u d : ℕ, p ∣ u → p ∣ d → ∀ t ≤ r, p^t ∣ d → (p:loc hp)^t ∣ h (u+d)-h u

theorem harmonic (hp : p.Prime) (h7 : 7 ≤ p) (r : ℕ) :
    ∃ h, NormK hp h ∧ ContinuousAtDepth hp r h := by
  obtain ⟨h,hh⟩ := exists_h hp h7
  let g := fun u => if u = 0 then h (p^r) else h u
  refine ⟨g,?_,?_⟩
  · intro u hu
    by_cases h0 : u=0
    · simp [h0,K]
    simpa [g,h0] using hh u hu
  intro u d hu hd t ht htd
  have dvdD : (p:loc hp)^t ∣ d := by rw [← Nat.cast_pow]; exact Nat.cast_dvd_cast htd
  by_cases hu0 : u=0
  · subst u
    by_cases hd0 : d=0
    · simp [hd0]
    by_cases hr : r=0
    · simp [show t=0 by omega]
    simp only [g,zero_add,if_neg hd0,if_pos rfl]
    exact h_common h7 hh hd (dvd_pow_self _ hr) hd0 (pow_ne_zero r hp.ne_zero)
      dvdD (by rw [Nat.cast_pow]; exact pow_dvd_pow _ ht)
  simpa [g,hu0,show u+d ≠ 0 by omega] using dvd_trans dvdD (h_lip h7 hh hu hd hu0)

end
end A726Harm

/- The actual terms of the Green identity as rational three-state columns.
Their common recurrence also gives the fine/coarse digit factorization. -/
namespace A726State
open A362728.Deform A726Green A726Digit A726Transfer A726Harm Finset
noncomputable section
def A (x : ℚ) (z k : ℕ) := A362728.Deform.term x ((z:ℚ)^2) (u z) k
def B (x : ℚ) (z k : ℕ) := A (x-1) z k
def S (x : ℚ) (z k : ℕ) := u z k * down (x-1) ((z:ℚ)^2) k * up x k
def C (x : ℚ) (z k : ℕ) := (A x z k,B x z k,S x z k)
def D (z k : ℕ) := (k:ℚ)*((k:ℚ)^2+(z:ℚ)^2)
theorem D_ne (z k : ℕ) (hk : 0 < k) : D z k ≠ 0 := by unfold D; positivity

theorem origin (x : ℚ) (z : ℕ) : A x z 0=1 ∧ B x z 0=1 ∧ S x z 0=1 := by
  simp [B,A,S,A362728.Deform.term,u,down,up]

theorem up_head (x : ℚ) (k : ℕ) : up (x-1) (k+1) = x*up x k := by
  unfold up
  rw [prod_range_succ']
  push_cast
  simp only [add_zero,sub_add_cancel]
  rw [mul_comm]
  congr 1
  exact prod_congr rfl fun i _ => by ring

theorem dn_head (x t : ℚ) (k : ℕ) : down x t (k+1) = (x^2-t)*down (x-1) t k := by
  unfold down
  rw [prod_range_succ']
  push_cast
  simp only [sub_zero]
  rw [mul_comm]
  congr 1
  exact prod_congr rfl fun i _ => by ring

theorem step (x : ℚ) (z k : ℕ) :
    Step x k ((z:ℚ)^2) (A x z k) (B x z k) (S x z k) (prev (S x z) k) := by
  cases k with
  | zero => constructor <;> simp [prev]
  | succ k =>
    have e : D z (k+1)*u z (k+1) = u z k := by
      have h := D_ne z (k+1) (by omega)
      unfold u
      rw [prod_range_succ,← mul_assoc,mul_comm (D z _),mul_assoc]
      unfold D at *
      rw [Nat.cast_succ] at h ⊢
      rw [mul_inv_cancel₀ h,mul_one]
    have du : up x (k+1) = up x k*(x+k+1) := prod_range_succ _ _
    have dd : down (x-1) ((z:ℚ)^2) (k+1) =
        down (x-1) ((z:ℚ)^2) k*((x-1-k)^2-(z:ℚ)^2) := prod_range_succ _ _
    have ep : prev (S x z) (k+1) = S x z k := by simp [prev]
    rw [ep]
    unfold D at e
    rw [Nat.cast_succ] at e ⊢
    constructor
    · unfold A S A362728.Deform.term
      rw [dn_head,du]
      linear_combination (x^2-(z:ℚ)^2)*(x+k+1)*down (x-1) ((z:ℚ)^2) k*up x k*e
    · unfold B A S A362728.Deform.term
      rw [dd,up_head]
      linear_combination x*((x-1-k)^2-(z:ℚ)^2)*down (x-1) ((z:ℚ)^2) k*up x k*e
    · unfold S
      rw [dd,du]
      linear_combination ((x-1-k)^2-(z:ℚ)^2)*(x+k+1)*down (x-1) ((z:ℚ)^2) k*up x k*e

def vl (x : ℚ) (z k : ℕ) := (x^2-(z:ℚ)^2)*(x+k)/D z k
def vr (x : ℚ) (z k : ℕ) := x*((x-k)^2-(z:ℚ)^2)/D z k
def vs (x : ℚ) (z k : ℕ) := ((x-k)^2-(z:ℚ)^2)*(x+k)/D z k

theorem next (x : ℚ) (z k : ℕ) :
    A x z (k+1)=vl x z (k+1)*S x z k ∧ B x z (k+1)=vr x z (k+1)*S x z k ∧
    S x z (k+1)=vs x z (k+1)*S x z k := by
  have e := step x z (k+1)
  rw [show prev (S x z) (k+1)=S x z k by simp [prev]] at e
  have hd := D_ne z (k+1) (by omega)
  unfold vl vr vs
  simp only [div_mul_eq_mul_div,eq_div_iff hd,mul_comm _ (D z (k+1))]
  exact ⟨e.a,e.b,e.s⟩

variable {p : ℕ} {hp : p.Prime}

theorem scaled (hp : p.Prime) (x : ℚ) (z k : ℕ) (hk : 0 < k) :
    vl (p*x) (p*z) (p*k)=vl x z k ∧ vr (p*x) (p*z) (p*k)=vr x z k ∧
    vs (p*x) (p*z) (p*k)=vs x z k := by
  have h : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have e : D (p*z) (p*k) = (p:ℚ)^3*D z k := by unfold D; push_cast; ring
  unfold vl vr vs
  rw [e]
  push_cast
  have h' := D_ne z k hk
  constructor
  · field_simp
  constructor <;> field_simp

end
end A726State

/- Exact split of the actual rational columns across one digit when p|x.
The local product W is unchanged at skipped factors, including the last. -/
namespace A726State
open A726Digit A726Transfer A726Harm A726Local Finset
noncomputable section
variable {p : ℕ} {hp : p.Prime}

theorem coe_a {i : ℕ} (h : ¬ p ∣ i+1) : (a hp i : ℚ) = (↑(i+1:ℕ):ℚ)⁻¹ := by
  have e := congrArg (loc hp).subtype (rec_mul (hp:=hp) h)
  rw [map_mul,map_natCast,map_one] at e
  exact eq_inv_of_mul_eq_one_right e

theorem denom {i : ℕ} (h : ¬ p ∣ i+1) {z : ℕ} (hz : p ∣ z) :
    (↑(den ((z:loc hp)^2) (a hp i)) : ℚ) = (↑(i+1:ℕ):ℚ)^2/(↑(i+1:ℕ)^2+(z:ℚ)^2) := by
  have hu : IsUnit (1+(z:loc hp)^2*(a hp i)^2) :=
    unit_one_add hp (dvd_mul_of_dvd_left
      (dvd_trans (Nat.cast_dvd_cast hz) (dvd_pow_self _ (by decide : 2 ≠ 0))) _)
  have e := congrArg (loc hp).subtype (Ring.mul_inverse_cancel _ hu)
  simp only [map_mul,map_add,map_pow,map_natCast,map_one,Subring.subtype_apply,coe_a h] at e
  unfold den
  have hi : ((i+1:ℕ):ℚ) ≠ 0 := by positivity
  apply (eq_div_iff (by positivity)).mpr
  field_simp at e
  linear_combination e

def prodW (hp : p.Prime) (x : loc hp) (z n : ℕ) : ℚ := ↑(W (a hp) x ((z:loc hp)^2) n)

theorem prodW_skip (x : loc hp) (z : ℕ) {k : ℕ} (hk : p ∣ k+1) :
    prodW hp x z (k+1)=prodW hp x z k := by
  simp [prodW,W,prod_range_succ,w,a,recip,hk,den]

theorem regular_step (x : loc hp) {z : ℕ} (hz : p ∣ z) {i : ℕ} (hi : ¬p ∣ i+1) :
    prodW hp x z (i+1) = vs x z (i+1)*prodW hp x z i ∧
    (↑(left (a hp) x ((z:loc hp)^2) i) : ℚ) = vl x z (i+1)*prodW hp x z i ∧
    (↑(right (a hp) x ((z:loc hp)^2) i) : ℚ) = vr x z (i+1)*prodW hp x z i := by
  unfold prodW W left right vl vr vs D
  rw [prod_range_succ]
  have sub (x y : loc hp) : (↑(x-y) : ℚ) = (x:ℚ)-y := rfl
  simp only [W,w,Subring.coe_mul,Subring.coe_pow,sub,Subring.coe_add,
    Subring.coe_one,Subring.coe_natCast,denom hi hz,coe_a hi]
  have h : ((i+1:ℕ):ℚ) ≠ 0 := by positivity
  have hd : ((i+1:ℕ):ℚ)^2+(z:ℚ)^2 ≠ 0 := by positivity
  constructor
  · field_simp; ring
  constructor <;> field_simp <;> ring

theorem digit_ne {b j : ℕ} (hj : j+1 < p) : ¬p ∣ p*b+j+1 := by
  rw [Nat.add_assoc,← Nat.dvd_add_iff_right (dvd_mul_right _ _)]
  exact Nat.not_dvd_of_pos_of_lt (by omega) hj

theorem tailS (x : loc hp) {z : ℕ} (hz : p ∣ z) (y : ℚ) {b : ℕ}
    (h : S x z (p*b)=prodW hp x z (p*b)*y) (j : ℕ) (hj : j < p) :
    S x z (p*b+j)=prodW hp x z (p*b+j)*y := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [← Nat.add_assoc,(next _ _ _).2.2,ih (by omega),
      (regular_step x hz (digit_ne hj)).1,mul_assoc]

theorem jump (x : loc hp) (z b : ℕ) :
    let X := (p:loc hp)*x
    let w := prodW hp X (p*z) (p*b)
    A X (p*z) (p*b) = w*A x z b ∧ B X (p*z) (p*b)=w*B x z b ∧
    S X (p*z) (p*b)=w*S x z b := by
  dsimp only
  induction b with
  | zero =>
    have h := origin ((p:ℚ)*x) (p*z)
    have h' := origin x z
    simp [h.1,h.2.1,h.2.2,h'.1,h'.2.1,h'.2.2,prodW,W]
  | succ b ih =>
    let X := (p:loc hp)*x
    have h := tailS X (dvd_mul_right p z) _ ih.2.2 (p-1) (Nat.sub_lt hp.pos (by decide))
    let k := p*b+(p-1)
    have e : k+1=p*(b+1) := by unfold k; rw [Nat.mul_succ]; have := hp.pos; omega
    have hn := next X (p*z) k
    have hsk := prodW_skip X (p*z) (k:=k) (e ▸ dvd_mul_right _ _)
    rw [e] at hn hsk
    obtain ⟨al,ar,as'⟩ := scaled hp x z (b+1) (by omega)
    have ex : (X:ℚ) = p*(x:ℚ) := by simp [X]
    rw [← ex] at al ar as'
    obtain ⟨l,r,s⟩ := hn
    rw [l,r,s,hsk,al,ar,as',(next x z b).1,(next x z b).2.1,(next x z b).2.2]
    change S X (p*z) k = prodW hp X (p*z) k*S x z b at h
    rw [h]
    constructor
    · ring
    constructor <;> ring

end
end A726State

/- Summing over the low digit identifies the unnormalized local input
with the difference of the two actual Green sums. -/
namespace A726State
open A726Digit A726Transfer A726Harm A726Local A726Block Finset
noncomputable section
variable {p : ℕ} {hp : p.Prime}

theorem raw_eval (x : loc hp) (z n : ℕ) (f Y Z : ℕ → loc hp) (g : ℕ → ℚ)
    (e0 : ∀ b < n, g (p*b)=prodW hp x z (p*b)*(Y b:ℚ))
    (ej : ∀ b < n, ∀ j, j+1 < p → g (p*b+j+1)=(f (p*b+j):ℚ)*(Z b:ℚ))
    (ez : ∀ b, f (p*b+(p-1))=0) :
    (↑(raw p (a hp) x ((z:loc hp)^2) f Y Z n):ℚ) =
      (∑ k ∈ range (p*n), g k)-(∑ b ∈ range n, (Y b:ℚ)) := by
  rw [Nat.mul_comm p n,by_blocks,← sum_sub_distrib]
  have coeSum (t : ℕ) (f : ℕ → loc hp) : (↑(∑ k ∈ range t, f k):ℚ) = ∑ k ∈ range t, (f k:ℚ) :=
    map_sum (loc hp).subtype _ _
  unfold raw
  rw [coeSum]
  refine sum_congr rfl fun b hb => ?_
  have hb' := mem_range.mp hb
  rw [Nat.mul_comm b p]
  let m := p-1
  have he : m+1=p := Nat.sub_add_cancel hp.pos
  have hs := sum_range_succ' (fun j => g (p*b+j)) m
  rw [he,add_zero,e0 _ hb'] at hs
  have ht := sum_range_succ (fun j => f (p*b+j)) m
  rw [he,ez,add_zero] at ht
  have hd : (↑(∑ j ∈ range m, f (p*b+j)):ℚ)*(Z b:ℚ) =
      ∑ j ∈ range m, g (p*b+(j+1)) := by
    rw [coeSum,sum_mul]
    exact sum_congr rfl fun j hj => by rw [← Nat.add_assoc,ej _ hb' _ (by
      have := mem_range.mp hj; unfold m at this; omega)]
  have sub (x y : loc hp) : (↑(x-y):ℚ)=(x:ℚ)-y := rfl
  rw [hs,fine,chunk,ht,sub,Subring.coe_add,Subring.coe_mul,Subring.coe_mul,hd,add_comm]
  rfl

def delta (g : ℚ → ℕ → ℕ → ℚ) (p : ℕ) (x : ℚ) (z n : ℕ) :=
  (∑ k ∈ range (p*n), g (p*x) (p*z) k)-(∑ i ∈ range n, g x z i)

theorem raw_both (x : loc hp) (z n : ℕ) (Y L Z : ℕ → loc hp)
    (hy : ∀ i ≤ n, (Y i:ℚ)=A x z i) (hl : ∀ i ≤ n, (L i:ℚ)=B x z i)
    (hs : ∀ i ≤ n, (Z i:ℚ)=S x z i) :
    let X := (p:loc hp)*x
    let T := ((↑(p*z:ℕ):loc hp))^2
    (↑(raw p (a hp) X T (left (a hp) X T) Y Z n):ℚ) = delta A p x z n ∧
    (↑(raw p (a hp) X T (right (a hp) X T) L Z n):ℚ) = delta B p x z n := by
  let X := (p:loc hp)*x
  have ex : (X:ℚ) = p*(x:ℚ) := by simp [X]
  have hq := dvd_mul_right p z
  have ht (b j : ℕ) (hj : j+1 < p) := tailS X hq _ (jump x z b).2.2 j (by omega)
  have hz (b : ℕ) : a hp (p*b+(p-1)) = 0 := by
    have hm : p ∣ p*b+(p-1)+1 := by
      rw [Nat.add_assoc,Nat.sub_add_cancel hp.pos]
      exact dvd_add (dvd_mul_right _ _) (dvd_refl p)
    simp [a,recip,hm]
  dsimp only [delta]
  rw [← ex]
  constructor
  · rw [← show ∑ i ∈ range n, (Y i:ℚ) = ∑ i ∈ range n, A x z i from
      sum_congr rfl fun i hi => hy _ (mem_range.mp hi).le]
    apply raw_eval
    · intro b hb
      rw [hy _ hb.le]
      exact (jump x z b).1
    · intro b hb j hj
      rw [(next _ _ _).1,ht b j hj,hs _ hb.le,(regular_step X hq (digit_ne hj)).2.1,mul_assoc]
    · intro b
      simp [left,hz]
  · rw [← show ∑ i ∈ range n, (L i:ℚ) = ∑ i ∈ range n, B x z i from
      sum_congr rfl fun i hi => hl _ (mem_range.mp hi).le]
    apply raw_eval
    · intro b hb
      rw [hl _ hb.le]
      exact (jump x z b).2.1
    · intro b hb j hj
      rw [(next _ _ _).2.1,ht b j hj,hs _ hb.le,(regular_step X hq (digit_ne hj)).2.2,mul_assoc]
    · intro b
      simp [right,hz]

end
end A726State

/- Signed binomial realization and integrality of all three columns up
to and including the endpoint, where the last weight is 1/2. -/
namespace A726State
open A362728.Deform A726Green A726Digit A726Transfer A726Local Finset Polynomial
noncomputable section

theorem fall (x : ℤ) (k : ℕ) :
    ∏ i ∈ range k, ((x:ℚ)-i) = (k.factorial:ℚ)*Ring.choose x k := by
  have e : ∏ i ∈ range k, (x-(i:ℤ)) = (k.factorial:ℤ)*Ring.choose x k := by
    rw [← nsmul_eq_mul,← Ring.descPochhammer_eq_factorial_smul_choose]
    induction k with
    | zero => simp [smeval_one]
    | succ k ih =>
      rw [prod_range_succ,ih,descPochhammer_succ_right,smeval_mul]
      simp [smeval_sub,smeval_X,smeval_natCast]
  simpa using congrArg (Int.cast : ℤ → ℚ) e

theorem rise (x : ℤ) (k : ℕ) :
    up (x:ℚ) k = (k.factorial:ℚ)*Ring.choose (x+k) k := by
  rw [← fall,← prod_range_reflect (fun i => ((↑(x+(k:ℤ)):ℚ)-i))]
  unfold up
  refine prod_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  push_cast
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  ring

theorem downs (x : ℤ) (z k : ℕ) :
    down (x:ℚ) ((z:ℚ)^2) k =
    ((k.factorial:ℚ)*Ring.choose (x+z) k)*(k.factorial*Ring.choose (x-z) k) := by
  rw [← fall,← fall,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by push_cast; ring

def weight (z k : ℕ) := u z k*(k.factorial:ℚ)^3

theorem realize (x y : ℤ) (z k : ℕ) :
    u z k * down (x:ℚ) ((z:ℚ)^2) k * up (y:ℚ) k =
      weight z k*↑(Ring.choose (x+z) k * Ring.choose (x-z) k * Ring.choose (y+k) k) := by
  rw [downs,rise,weight,Int.cast_mul,Int.cast_mul]
  ring

theorem weight_next (z k : ℕ) :
    weight z (k+1) = weight z k * (↑(k+1:ℕ)^2/(↑(k+1:ℕ)^2+(z:ℚ)^2)) := by
  unfold weight u
  rw [prod_range_succ,Nat.factorial_succ]
  push_cast
  have h : ((k:ℚ)+1)^2+(z:ℚ)^2 ≠ 0 := by positivity
  field_simp

variable {p : ℕ} {hp : p.Prime}

theorem power_more (hp : p.Prime) {i r : ℕ} (hi : ¬p^r ∣ i) :
    (p:loc hp)*(i:loc hp) ∣ (p:loc hp)^r := by
  have h0 : i ≠ 0 := fun e => hi (e ▸ dvd_zero _)
  obtain ⟨s,b,hb,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0 p hp.ne_one
  have hs : s < r := by
    by_contra! h
    exact hi (dvd_mul_of_dvd_left (pow_dvd_pow p h) b)
  rw [Nat.cast_mul,Nat.cast_pow,← mul_assoc,(unit_nat hp hb).mul_right_dvd,← pow_succ']
  exact pow_dvd_pow _ hs

theorem weight_factor (h7 : 7 ≤ p) {z i : ℕ} (hi : 0 < i)
    (hz : z=0 ∨ (∃ r, z=p^r) ∧ i ≤ z) :
    (i:ℚ)^2/((i:ℚ)^2+(z:ℚ)^2) ∈ loc hp := by
  have hi' : (i:ℚ) ≠ 0 := by positivity
  rcases hz with rfl|⟨⟨r,rfl⟩,h⟩
  · simp [hi']
  rcases h.eq_or_lt with he|h
  · rw [← he,← two_mul]
    have hu : (2:ℚ)⁻¹ ∈ loc hp := by
      simpa using inv_mem hp 2 (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    convert hu using 1
    field_simp
  obtain ⟨c,hc⟩ := power_more hp (Nat.not_dvd_of_pos_of_lt hi h)
  have he := congrArg (loc hp).subtype hc
  simp only [map_pow,map_natCast,map_mul,Subring.subtype_apply] at he
  let w := 1+((p:loc hp)*c)^2
  have hw : IsUnit w := unit_one_add hp (dvd_trans (dvd_mul_right _ _) (dvd_pow_self _ (by decide : 2 ≠ 0)))
  have e := congrArg (loc hp).subtype (Ring.mul_inverse_cancel w hw)
  rw [map_mul,map_one,Subring.subtype_apply,Subring.subtype_apply] at e
  have hv : (w:ℚ)=1+((p:ℚ)*c)^2 := by simp [w]
  rw [hv] at e
  have eq : (i:ℚ)^2/((i:ℚ)^2+((↑(p^r:ℕ):ℚ))^2) = (↑(Ring.inverse w):ℚ) := by
    apply (div_eq_iff (by positivity)).mpr
    rw [Nat.cast_pow,he]
    linear_combination -(i:ℚ)^2*e
  rw [eq]
  exact (Ring.inverse w).property

theorem weight_mem (h7 : 7 ≤ p) {z k : ℕ}
    (hz : z=0 ∨ (∃ r, z=p^r) ∧ k ≤ z) : weight z k ∈ loc hp := by
  induction k with
  | zero => simp [weight,u]
  | succ k ih =>
    rw [weight_next]
    exact (loc hp).mul_mem (ih (hz.imp_right fun h => ⟨h.1,by omega⟩))
      (weight_factor h7 (by omega) hz)

theorem integral (h7 : 7 ≤ p) (x : ℤ) {z k : ℕ}
    (hz : z=0 ∨ (∃ r, z=p^r) ∧ k ≤ z) :
    A x z k ∈ loc hp ∧ B x z k ∈ loc hp ∧ S x z k ∈ loc hp := by
  have H (v w : ℤ) : u z k*down (v:ℚ) ((z:ℚ)^2) k*up (w:ℚ) k ∈ loc hp := by
    rw [realize]
    exact (loc hp).mul_mem (weight_mem h7 hz) (intCast_mem _ _)
  exact ⟨H x x,by simpa [B,A,A362728.Deform.term] using H (x-1) (x-1),by simpa [S] using H (x-1) x⟩

end
end A726State

/- Actual local columns, their terminal support, and scaled recurrence. -/
namespace A726State
open A726Digit A726Transfer A726Harm A726Local Finset A362728.Deform
noncomputable section
open scoped Classical
variable {p : ℕ} {hp : p.Prime}

def pack (hp : p.Prime) (y : ℚ) : loc hp :=
  if h : y ∈ loc hp then ⟨y,h⟩ else 0
theorem unpack {y : ℚ} (h : y ∈ loc hp) : (pack hp y:ℚ)=y := by simp [pack,h]
def AA (hp : p.Prime) (x : ℤ) (z k : ℕ) := pack hp (A x z k)
def BB (hp : p.Prime) (x : ℤ) (z k : ℕ) := pack hp (B x z k)
def SS (hp : p.Prime) (x : ℤ) (z k : ℕ) := pack hp (S x z k)

theorem terminal (hp : p.Prime) {x : ℤ} {z n : ℕ} (hx : x ≠ 0) (hn : x.natAbs < n)
    (hz : z=0 ∨ x < 0) : AA hp x z n=0 ∧ BB hp x z n=0 ∧ SS hp x z n=0 := by
  have up0 (y : ℤ) (hy : y < 0) (hn' : -y ≤ n) : up (y:ℚ) n = 0 := by
    unfold up
    apply prod_eq_zero (mem_range.mpr (show (-y-1).toNat < n by omega))
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
    push_cast; ring
  have dn0 (y : ℤ) (hy : 0 ≤ y) (hn' : y < n) : down (y:ℚ) 0 n = 0 := by
    unfold down
    apply prod_eq_zero (mem_range.mpr (show y.toNat < n by omega))
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hy]
    simp
  have h0 : pack hp 0 = 0 := by simp [pack]
  unfold AA BB SS B A term S
  rw [show (x:ℚ)-1 = ↑(x-1:ℤ) by push_cast; ring]
  rcases lt_or_ge x 0 with h|h
  · simp only [up0 x h (by omega),up0 (x-1) (by omega) (by omega),mul_zero,h0,and_self]
  · have hz0 := hz.resolve_right (not_lt.mpr h)
    simp only [hz0,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),dn0 x h (by omega),
      dn0 (x-1) (by omega) (by omega),mul_zero,zero_mul,h0,and_self]

def allowed (p z n : ℕ) := z=0 ∨ (∃ r, z=p^r) ∧ n ≤ z
theorem realize_local (h7 : 7 ≤ p) (x : ℤ) {z n i : ℕ} (hz : allowed p z n) (hi : i ≤ n) :
    (AA hp x z i:ℚ)=A x z i ∧ (BB hp x z i:ℚ)=B x z i ∧ (SS hp x z i:ℚ)=S x z i := by
  obtain ⟨a,b,c⟩ := integral (hp:=hp) h7 x (k:=i)
    (hz.imp_right fun h => ⟨h.1,hi.trans h.2⟩)
  exact ⟨unpack a,unpack b,unpack c⟩

theorem local_step (h7 : 7 ≤ p) (x : ℤ) {z n i : ℕ} (hz : allowed p z n) (hi : i ≤ n) :
    Step ((p:loc hp)*x) ↑(p*i) (↑(p*z:ℕ)^2)
      (AA hp x z i) (BB hp x z i) (SS hp x z i) (prev (SS hp x z) i) := by
  obtain ⟨a,b,c⟩ := realize_local (hp:=hp) h7 x hz hi
  have e : (↑(prev (SS hp x z) i):ℚ) = prev (S x z) i := by
    unfold prev
    split
    · rfl
    exact (realize_local h7 x hz (show i-1 ≤ n by omega)).2.2
  have sub (x y : loc hp) : (↑(x-y):ℚ)=(x:ℚ)-y := rfl
  constructor <;> apply Subtype.ext <;>
    simp only [Subring.coe_mul,Subring.coe_add,Subring.coe_pow,sub,Subring.coe_natCast,
      Subring.coe_intCast,Nat.cast_mul,a,b,c,e]
  · linear_combination (p:ℚ)^3*(step x z i).a
  · linear_combination (p:ℚ)^3*(step x z i).b
  · linear_combination (p:ℚ)^3*(step x z i).s

theorem local_nonzero (hp : p.Prime) (x : ℤ) (z i : ℕ) :
    (↑(p*i:ℕ):loc hp)*(↑(p*i:ℕ)^2+↑(p*z:ℕ)^2) ≠ 0 ∨
      ((↑(p*i:ℕ):loc hp)=0 ∧ AA hp x z i=BB hp x z i ∧ AA hp x z i=SS hp x z i) := by
  by_cases h : i=0
  · obtain ⟨a,b,c⟩ := origin x z
    simp [h,AA,BB,SS,a,b,c]
  left
  have hpi := Nat.mul_pos hp.pos (Nat.pos_of_ne_zero h)
  intro he
  exact D_ne (p*z) (p*i) hpi (by
    have e := congrArg (loc hp).subtype he
    rw [map_mul,map_add,map_pow,map_pow,map_natCast,map_natCast,map_zero] at e
    exact e)

theorem power_int (hp : p.Prime) {x : ℤ} {r : ℕ} (hx : ¬(p:ℤ)^r ∣ x) :
    (p:loc hp)*x ∣ (p:loc hp)^r := by
  rw [← Nat.cast_pow,Int.natCast_dvd] at hx
  have e := power_more hp hx
  rcases Int.natAbs_eq x with h|h
  · rw [h]; simpa using e
  · rw [h]; simpa using e

end
end A726State

/- The two normalized differences of the actual Green products. The
ordinary result is exact, and the deformed result is modulo p^(r+1).
The same h works for every input at the chosen precision. -/
namespace A726State
open A726Digit A726Transfer A726Harm A726Local Finset
noncomputable section
variable {p : ℕ} {hp : p.Prime}

def Phi (hp : p.Prime) (h : ℕ → loc hp) (x : ℤ) (z n : ℕ) :=
  phiA p (a hp) ((p:loc hp)*x) h (AA hp x z) (SS hp x z) n
def Psi (hp : p.Prime) (h : ℕ → loc hp) (x : ℤ) (z n : ℕ) :=
  Ring.inverse (4:loc hp) * phi4 p (a hp) ((p:loc hp)*x) h (AA hp x z) (BB hp x z) (SS hp x z) n

theorem actual (h7 : 7 ≤ p) {h : ℕ → loc hp} (hh : NormK hp h)
    (x : ℤ) (z n : ℕ) (hx : x ≠ 0) (hn : x.natAbs < n)
    (hz : z=0 ∨ (∃ r : ℕ, z=p^r) ∧ n=z ∧ x < 0) :
    ∃ l m : loc hp,
      delta A p x z n / ((p:ℚ)*x)^2 = (Phi hp h x z n:ℚ) + (p:ℚ)*z*l ∧
      delta B p x z n / ((p:ℚ)*x)^2 = (Psi hp h x z n:ℚ) + (p:ℚ)*z*m := by
  let X := (p:loc hp)*x
  let q := (↑(p*z:ℕ):loc hp)
  have he : allowed p z n := hz.imp_right fun d => ⟨d.1,d.2.1.le⟩
  have ht : ∃ t, (p:loc hp) ∣ t ∧ q ∣ X*t ∧ q^2=X^2*t := by
    apply deformed
    rcases hz with rfl|⟨⟨r,rfl⟩,hnz,_⟩
    · simp [q]
    have hnd : ¬(p:ℤ)^r ∣ x := by
      rw [← Nat.cast_pow,Int.natCast_dvd]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    unfold q X
    rw [Nat.cast_mul,Nat.cast_pow]
    exact mul_dvd_mul_left _ (power_int hp hnd)
  have hX : X ≠ 0 := by unfold X; exact mul_ne_zero (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hx)
  obtain ⟨da,db,ds⟩ := terminal hp hx hn (hz.imp_right fun d => d.2.2)
  have hraw := first_digit n (a hp) h _ _ _ X (q^2) q hX ht da db ds
    (fun i _ => local_nonzero hp x z i) (fun i hi => local_step h7 x he hi)
    hh (fun _ hu => J_dvd h7 hu)
  obtain ⟨ea,eb⟩ := raw_both (x:loc hp) z n (AA hp x z) (BB hp x z) (SS hp x z)
    (fun i hi => by rw [Subring.coe_intCast]; exact (realize_local h7 x he hi).1)
    (fun i hi => by rw [Subring.coe_intCast]; exact (realize_local h7 x he hi).2.1)
    (fun i hi => by rw [Subring.coe_intCast]; exact (realize_local h7 x he hi).2.2)
  obtain ⟨⟨l,hl⟩,⟨m,hm⟩⟩ := hraw
  have h4 : IsUnit (4:loc hp) := by
    simpa using unit_nat hp (n:=4) (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  let c := Ring.inverse (4:loc hp)
  have ec : c*4=1 := Ring.inverse_mul_cancel _ h4
  have ey : (p:ℚ)*(x:ℚ) ≠ 0 := mul_ne_zero (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hx)
  have lift (v y w : loc hp) (e : v-X^2*y=X^2*q*w) :
      (v:ℚ)/((p:ℚ)*x)^2=(y:ℚ)+(p:ℚ)*z*w := by
    rw [div_eq_iff (pow_ne_zero 2 ey)]
    have he := congrArg (loc hp).subtype e
    simp only [X,q,map_sub,map_pow,map_mul,map_intCast,map_natCast,Nat.cast_mul,Subring.subtype_apply] at he
    linear_combination he
  rw [Subring.coe_intCast] at ea eb
  refine ⟨l,c*m,?_,?_⟩
  · rw [← ea]
    exact lift _ _ _ hl
  · rw [← eb]
    apply lift
    unfold Psi
    rw [← show c=Ring.inverse (4:loc hp) by rfl]
    have hmul := congrArg (fun v => c*v) hm
    rw [mul_sub,← mul_assoc,ec,one_mul] at hmul
    linear_combination hmul

theorem explicit_rows (hp : p.Prime) (h7 : 7 ≤ p) (r : ℕ) :
    ∃ h, NormK hp h ∧ ContinuousAtDepth hp r h ∧
      ∀ x : ℤ, ∀ z n : ℕ, x ≠ 0 → x.natAbs < n →
        (z=0 ∨ (∃ s : ℕ, z=p^s) ∧ n=z ∧ x < 0) →
        ∃ l m : loc hp,
          delta A p x z n / ((p:ℚ)*x)^2 = (Phi hp h x z n:ℚ) + (p:ℚ)*z*l ∧
          delta B p x z n / ((p:ℚ)*x)^2 = (Psi hp h x z n:ℚ) + (p:ℚ)*z*m := by
  obtain ⟨h,hh,hc⟩ := harmonic hp h7 r
  exact ⟨h,hh,hc,actual h7 hh⟩

end
end A726State

/- The signed ordinary identity from the same rational recurrence as
the deformed Green sum. It identifies both prototype orientations. -/
namespace A726State
open A362728.Deform A726Green Finset
noncomputable section
abbrev Ap := A362728.HeightTwo.Terminating.B ℚ

def sumA (x : ℚ) (z n : ℕ) := ∑ k ∈ range n, A x z k
def sumB (x : ℚ) (z n : ℕ) := ∑ k ∈ range n, B x z k
def blend (x : ℚ) (z n : ℕ) := (sumA x z n+2*sumB x z n)/5
def twist (i z n : ℕ) := (-1:ℚ)^i*(sumB (-(i:ℚ)) z n-2*sumA (-(i:ℚ)) z n)/5

theorem neg_zero (m k : ℕ) (hk : m < k) : A (-(m:ℚ)-1) 0 k = 0 := by
  have he : up (-(m:ℚ)-1) k = 0 := prod_eq_zero (mem_range.mpr hk) (by ring)
  rw [A,A362728.Deform.term,he,mul_zero]

theorem neg_sum (m n : ℕ) (hn : m < n) :
    sumA (-(m:ℚ)-1) 0 n = (-1:ℚ)^m*Ap m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have base (k : ℕ) (hk : k < n) :
        sumA (-(k:ℚ)-1) 0 n = sumA (-(k:ℚ)-1) 0 (k+1) := by
      exact (sum_subset (range_mono hk) fun i _ hi =>
        neg_zero k i (by simp only [mem_range] at hi; omega)).symm
    rcases m with _|(_|m)
    · rw [base _ hn]
      norm_num [sumA,A,A362728.Deform.term,u,down,up,Ap,A362728.HeightTwo.Terminating.B,
        A726Res.aperyZetaTwo]
    · rw [base _ hn]
      norm_num [sumA,A,A362728.Deform.term,u,down,up,Ap,A362728.HeightTwo.Terminating.B,
        A726Res.aperyZetaTwo,sum_range_succ]
    have hu (j : ℕ) (_ : j < n-1) :
        u 0 (j+1)*((j:ℚ)+1)*(((j:ℚ)+1)^2+(↑(0:ℕ):ℚ)^2)=u 0 j := by
      unfold u
      rw [prod_range_succ]
      have h : (j:ℚ)+1 ≠ 0 := by positivity
      push_cast
      field_simp
    have h := recurrence _ _ _ _ hu (neg_zero (m+1) (n-1) (by omega))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n),
      show -(↑(m+1:ℕ):ℚ)-1+1 = -(m:ℚ)-1 by push_cast; ring,
      show -(↑(m+1:ℕ):ℚ)-1-1 = -(↑(m+1+1:ℕ):ℚ)-1 by push_cast; ring] at h
    change ca _ _ * sumA (-(m:ℚ)-1) 0 n =
      cb _ _ * sumA (-(↑(m+1:ℕ):ℚ)-1) 0 n +
      cc _ _ * sumA (-(↑(m+1+1:ℕ):ℚ)-1) 0 n at h
    rw [ih _ (by omega) (by omega),ih _ (by omega) (by omega)] at h
    have e := A362728.HeightTwo.Terminating.apery_rec (R:=ℚ) (m+1)
    rw [Nat.add_sub_cancel] at e
    unfold ca cb cc at h
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,pow_succ (-1:ℚ)] at h e ⊢
    have hne : ((m:ℚ)+2)^4*((m:ℚ)+1)^3 ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    unfold Ap at *
    linear_combination h - ((m:ℚ)+2)^2*((m:ℚ)+1)^3*(-1:ℚ)^m*e

theorem neg_pair {i n : ℕ} (hi : 0 < i) (hn : i < n) :
    sumA (-(i:ℚ)) 0 n = -(-1:ℚ)^i*Ap (i-1) ∧
    sumB (-(i:ℚ)) 0 n = (-1:ℚ)^i*Ap i := by
  refine ⟨?_,neg_sum i n hn⟩
  cases i with
  | zero => omega
  | succ i =>
    rw [Nat.succ_sub_one,Nat.cast_succ,show -((i:ℚ)+1)=-(i:ℚ)-1 by ring,
      neg_sum _ _ (by omega),pow_succ]
    ring

theorem blend_neg {i n : ℕ} (hi : 0 < i) (hn : i < n) :
    blend (-(i:ℚ)) 0 n = a i := by
  rw [blend,(neg_pair hi hn).1,(neg_pair hi hn).2,A726Green.a]
  unfold Ap
  ring

theorem twist_zero {i n : ℕ} (hi : 0 < i) (hn : i < n) : twist i 0 n = c i := by
  rw [twist,(neg_pair hi hn).1,(neg_pair hi hn).2,c]
  unfold Ap
  have h : ((-1:ℚ)^i)^2=1 := by rw [← pow_mul,mul_comm, pow_mul]; norm_num
  linear_combination (Ap i+2*Ap (i-1))/5*h

theorem twist_q {i : ℕ} (hi : 0 < i) (q : ℕ) : twist i q q = d q i := by
  cases i with
  | zero => omega
  | succ i =>
    unfold twist d A362728.HeightTwo.Terminating.mirror A362728.HeightTwo.Terminating.row
      sumA sumB B A
    rw [Nat.succ_sub_one,Nat.cast_succ,pow_succ,show -((i:ℚ)+1)=-(i:ℚ)-1 by ring]
    ring

end
end A726State

/- The two actual Green profiles, with their exact rational coordinates
and their simultaneous unconditional integrality at p. -/
namespace A726State
open A726Transfer A726Harm A726Local A726Block Finset
noncomputable section
variable {p : ℕ} {hp : p.Prime}

theorem five_mem (h7 : 7 ≤ p) : (5:ℚ)⁻¹ ∈ loc hp := by
  simpa using inv_mem hp 5 (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))

theorem sums_mem (h7 : 7 ≤ p) (x : ℤ) {z n : ℕ} (hz : allowed p z n) :
    sumA x z n ∈ loc hp ∧ sumB x z n ∈ loc hp := by
  have e (i : ℕ) (hi : i ∈ range n) := integral (hp:=hp) h7 x (k:=i)
    (hz.imp_right fun h => ⟨h.1,(mem_range.mp hi).le.trans h.2⟩)
  exact ⟨(loc hp).sum_mem fun i hi => (e i hi).1,
    (loc hp).sum_mem fun i hi => (e i hi).2.1⟩

theorem blend_mem (h7 : 7 ≤ p) (x : ℤ) {z n : ℕ} (hz : allowed p z n) :
    blend x z n ∈ loc hp := by
  obtain ⟨a,b⟩ := sums_mem (hp:=hp) h7 x hz
  rw [blend,div_eq_mul_inv]
  exact (loc hp).mul_mem ((loc hp).add_mem a ((loc hp).mul_mem (by norm_num) b)) (five_mem h7)

theorem twist_mem (h7 : 7 ≤ p) (i : ℕ) {z n : ℕ} (hz : allowed p z n) :
    twist i z n ∈ loc hp := by
  obtain ⟨a,b⟩ := sums_mem (hp:=hp) h7 (-(i:ℤ)) hz
  push_cast at a b
  rw [twist,div_eq_mul_inv]
  exact (loc hp).mul_mem ((loc hp).mul_mem ((loc hp).pow_mem (by simp) _)
    ((loc hp).sub_mem b ((loc hp).mul_mem (by norm_num) a))) (five_mem h7)

theorem d_mem (h7 : 7 ≤ p) {q : ℕ} (hq : ∃ t, q=p^t) {i : ℕ} (hi : 0 < i) :
    A726Green.d q i ∈ loc hp := by
  rw [← twist_q hi]
  exact twist_mem h7 i (.inr ⟨hq,le_rfl⟩)

theorem a_mem (h7 : 7 ≤ p) {i : ℕ} (hi : 0 < i) : A726Green.a i ∈ loc hp := by
  rw [← blend_neg hi (Nat.lt_succ_self i)]
  simpa using blend_mem (hp:=hp) h7 (-(i:ℤ)) (n:=i+1) (z:=0) (.inl rfl)

theorem delta_mem (h7 : 7 ≤ p) (x : ℤ) (z n : ℕ) (hx : x ≠ 0) (hn : x.natAbs < n)
    (hz : z=0 ∨ (∃ r : ℕ, z=p^r) ∧ n=z ∧ x < 0) :
    delta A p x z n / ((p:ℚ)*x)^2 ∈ loc hp ∧ delta B p x z n / ((p:ℚ)*x)^2 ∈ loc hp := by
  obtain ⟨h,hh⟩ := exists_h hp h7
  obtain ⟨l,m,a,b⟩ := actual h7 hh x z n hx hn hz
  rw [a,b]
  have H (v w : loc hp) : (v:ℚ)+(p:ℚ)*z*w ∈ loc hp :=
    (loc hp).add_mem v.property ((loc hp).mul_mem
      ((loc hp).mul_mem (natCast_mem _ _) (natCast_mem _ _)) w.property)
  exact ⟨H _ _,H _ _⟩

theorem adj_mem (h7 : 7 ≤ p) {n i : ℕ} (hn : ∃ t, n=p^t) (hi : 0 < i) (hin : i < n) :
    (A726Green.d (p*n) (p*i)-A726Green.d n i)/((p:ℚ)*i)^2 ∈ loc hp ∧
    (A726Green.a (p*i)-A726Green.a i)/((p:ℚ)*i)^2 ∈ loc hp := by
  have hpi := Nat.mul_pos hp.pos hi
  have hpin := Nat.mul_lt_mul_of_pos_left hin hp.pos
  have hh : (-1:ℚ)^(p*i)=(-1:ℚ)^i := by
    rw [pow_mul,(hp.odd_of_ne_two (by omega)).neg_one_pow]
  have hd (z : ℕ) (hz : z=0 ∨ z=n) :=
    delta_mem (hp:=hp) h7 (-(i:ℤ)) z n (by omega) (by simpa using hin)
      (hz.imp_right fun (e : z=n) => ⟨by rw [e]; exact hn,e.symm,by omega⟩)
  have h2 : (2:ℚ) ∈ loc hp := by norm_num
  constructor
  · obtain ⟨ha,hb⟩ := hd n (.inr rfl)
    have he := (loc hp).mul_mem ((loc hp).mul_mem
      ((loc hp).pow_mem (show (-1:ℚ) ∈ loc hp by simp) i)
      ((loc hp).sub_mem hb ((loc hp).mul_mem h2 ha))) (five_mem h7)
    rw [← twist_q hpi,← twist_q hi,twist,twist,hh]
    unfold delta at he
    unfold sumB sumA
    push_cast at he ⊢
    simp only [mul_neg] at he
    convert he using 1
    ring
  · obtain ⟨ha,hb⟩ := hd 0 (.inl rfl)
    have he := (loc hp).mul_mem ((loc hp).add_mem ha ((loc hp).mul_mem h2 hb)) (five_mem h7)
    rw [← blend_neg hpi hpin,← blend_neg hi hin,blend,blend]
    unfold delta at he
    unfold sumB sumA
    push_cast at he ⊢
    simp only [mul_neg,mul_zero] at he
    convert he using 1
    ring

def entry (hp : p.Prime) (i : ℕ) (v w : ℚ) : loc hp × loc hp :=
  if i=0 then (0,0) else (pack hp (v+w),pack hp ((v-w)/(i:ℚ)^2))
def specialF (hp : p.Prime) (n : ℕ) : Profile (loc hp) :=
  fun i => entry hp i (A726Green.d (p*n) i) (liftC p (A726Green.d n) i)
def specialB (hp : p.Prime) : Profile (loc hp) :=
  fun i => entry hp i (A726Green.a i) (liftC p A726Green.a i)

theorem unit_entry (hp : p.Prime) {v : ℚ} (hv : v ∈ loc hp) {i : ℕ} (hi : ¬ p ∣ i) :
    v/(i:ℚ)^2 ∈ loc hp := by
  rw [div_eq_mul_inv,← inv_pow]
  exact (loc hp).mul_mem hv ((loc hp).pow_mem (inv_mem hp i hi) 2)

theorem special_match (hp : p.Prime) (h7 : 7 ≤ p) (t : ℕ) :
    A726Green.matchPair hp (p^t) (specialF hp (p^t)) (specialB hp) := by
  refine ⟨by simp [specialF,entry],by simp [specialF,entry],?_⟩
  intro i hi hin
  have a := a_mem (hp:=hp) h7 hi
  have d := d_mem (hp:=hp) h7 ⟨t+1,(pow_succ' p t).symm⟩ hi
  simp only [specialF,specialB,entry,if_neg hi.ne',liftC]
  split_ifs with h
  · obtain ⟨j,rfl⟩ := h
    have hj := Nat.pos_of_mul_pos_left hi
    have hjn := Nat.lt_of_mul_lt_mul_left hin
    rw [Nat.mul_div_cancel_left _ hp.pos,Nat.cast_mul]
    have ⟨u,v⟩ := adj_mem (hp:=hp) h7 ⟨t,rfl⟩ hj hjn
    exact ⟨unpack ((loc hp).add_mem d (d_mem h7 ⟨t,rfl⟩ hj)),unpack u,
      unpack ((loc hp).add_mem a (a_mem h7 hj)),unpack v⟩
  · simp only [add_zero,sub_zero]
    exact ⟨unpack d,unpack (unit_entry hp d h),unpack a,unpack (unit_entry hp a h)⟩

end
end A726State

/- The ordinary A208675 telescope. No seed theorem is used to identify
the positive and negative prototypes. -/
namespace A726State
open A726Digit A726Transfer Finset
noncomputable section

def companionTerm (n k : ℕ) := n.choose k*(n-1).choose k*(n+k-1).choose k
def companion (n : ℕ) : ℚ := ↑(∑ k ∈ range (n+1), companionTerm n k)

theorem weight_zero (k : ℕ) : weight 0 k = 1 := by
  induction k with
  | zero => simp [weight,A726Green.u]
  | succ k ih =>
    rw [weight_next,ih]
    have h : ((↑(k+1:ℕ):ℚ))^2 ≠ 0 := by positivity
    rw [Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),add_zero,div_self h,one_mul]

theorem A_pos (n k : ℕ) : A n 0 k = (n.choose k:ℚ)^2*(n+k).choose k := by
  have e := realize n n 0 k
  rw [weight_zero,one_mul,Nat.cast_zero (R:=ℤ),add_zero,sub_zero,← Nat.cast_add,
    Ring.choose_natCast,Ring.choose_natCast] at e
  unfold A A362728.Deform.term
  push_cast at e
  rw [Nat.cast_zero,e,sq]

theorem pos_sum {n m : ℕ} (h : n < m) : sumA n 0 m = Ap n := by
  unfold sumA Ap A362728.HeightTwo.Terminating.B A726Res.aperyZetaTwo
  push_cast
  simp_rw [A_pos]
  exact (sum_subset (range_mono h) fun k _ hk => by
    rw [Nat.choose_eq_zero_of_lt (show n < k by simp only [mem_range] at hk; omega)]
    simp).symm

theorem blend_pos {i n : ℕ} (hi : 0 < i) (hn : i < n) :
    blend i 0 n = A726Green.c i := by
  have e : sumB i 0 n = sumA (i-1:ℕ) 0 n := by
    rw [Nat.cast_sub hi,Nat.cast_one]; rfl
  rw [blend,e,pos_sum hn,pos_sum (by omega),A726Green.c]

theorem choose_shift {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    ((n-1).choose k:ℚ)*n = (n.choose k:ℚ)*(n-k:ℚ) := by
  have e := Nat.choose_mul_succ_eq (n-1) k
  rw [Nat.sub_add_cancel hn] at e
  simpa only [Nat.cast_mul,Nat.cast_sub hk] using congrArg (Nat.cast : ℕ → ℚ) e

theorem companion_shift {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    (n+k:ℚ)*companionTerm n k = (n-k:ℚ)*A n 0 k := by
  have e := choose_shift (n:=n+k) (k:=k) (by omega) (by omega)
  rw [Nat.cast_add,add_sub_cancel_right] at e
  rw [companionTerm,A_pos]
  push_cast
  linear_combination (n.choose k:ℚ)*((n-1).choose k:ℚ)*e +
    (n.choose k:ℚ)*((n+k).choose k:ℚ)*choose_shift hn hk

theorem telescoping {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    5*(companionTerm n k:ℚ)-A n 0 k-2*B n 0 k =
      2*(S n 0 k-prev (S n 0) k) := by
  by_cases hz : k=0
  · obtain ⟨a,b,c⟩ := origin n 0
    norm_num [hz,a,b,c,prev,companionTerm]
  have h := step n 0 k
  have hu : (k:ℚ)*((k:ℚ)^2+(↑(0:ℕ):ℚ)^2) ≠ 0 := D_ne 0 k (by omega)
  obtain ⟨ea,eb,_⟩ := state_step _ _ _ _ _ _ _ _ h.a h.b h.s
  have ha := sub_eq_zero.mp ((mul_eq_zero.mp ea).resolve_left hu)
  have hb := sub_eq_zero.mp ((mul_eq_zero.mp eb).resolve_left hu)
  have ec := h.a
  simp only [Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,add_zero] at ha ec
  apply mul_left_cancel₀ (show (n:ℚ)^2*(n+k) ≠ 0 by positivity)
  linear_combination 5*(n:ℚ)^2*(companion_shift hn hk) +
    (4*n+2*k)*ha - 2*(n:ℚ)^2*hb - 2*ec

theorem companion_eq {n : ℕ} (hn : 0 < n) : companion n = A726Green.c n := by
  have hs : S n 0 n=0 := by
    have he : A362728.Deform.down ((n:ℚ)-1) ((↑(0:ℕ):ℚ)^2) n = 0 := by
      apply prod_eq_zero (mem_range.mpr (show n-1 < n by omega))
      rw [Nat.cast_sub hn]; norm_num
    rw [S,he,mul_zero,zero_mul]
  have ht : ∑ k ∈ range (n+1), (S n 0 k-prev (S n 0) k)=0 := by
    rw [sum_sub_distrib,sum_range_succ,sum_range_succ' (prev _)]
    simp [prev,hs]
  have e := sum_congr (s₁:=range (n+1)) rfl fun i hi =>
    telescoping hn (show i ≤ n by simpa using hi)
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,ht,mul_zero] at e
  rw [companion,Nat.cast_sum,← blend_pos hn (Nat.lt_succ_self _),blend,sumA,sumB]
  linear_combination e/5

end
end A726State

/- The second Apéry combination for the shifted A108628 coefficients.
The companion combination still gives the Green boundary term. -/
def A728raw (n : ℕ) := OMA.S_oeis_a362729.c (n-1)

namespace A726State
open A726Digit Finset
noncomputable section

def input (n : ℕ) : ℚ := A728raw n
def summand (n k : ℕ) := (n-1).choose k*n.choose k*(n+k).choose k
def dual (x : ℚ) (z n : ℕ) := (2*sumA x z n-sumB x z n)/5

theorem input_sum {n : ℕ} (hn : 0 < n) :
    input n = ∑ k ∈ range (n+1), (summand n k:ℚ) := by
  rw [sum_range_succ,summand,Nat.choose_eq_zero_of_lt (show n-1 < n by omega)]
  simp only [zero_mul,Nat.cast_zero,add_zero,input,A728raw,OMA.S_oeis_a362729.c,
    Nat.sub_add_cancel hn,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show n-1+i+1=n+i by omega]
  rfl

theorem summand_shift {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    (n:ℚ)*summand n k = (n-k:ℚ)*A n 0 k := by
  rw [summand,A_pos]
  push_cast
  linear_combination (n.choose k:ℚ)*((n+k).choose k:ℚ)*choose_shift hn hk

theorem telescope_dual {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    5*(summand n k:ℚ)-2*A n 0 k+B n 0 k =
      4*(S n 0 k-prev (S n 0) k) := by
  by_cases hz : k=0
  · obtain ⟨a,b,c⟩ := origin n 0
    norm_num [hz,a,b,c,prev,summand]
  have h := step n 0 k
  have hu : (k:ℚ)*((k:ℚ)^2+(↑(0:ℕ):ℚ)^2) ≠ 0 := D_ne 0 k (by omega)
  obtain ⟨ea,eb,_⟩ := state_step _ _ _ _ _ _ _ _ h.a h.b h.s
  have ha := sub_eq_zero.mp ((mul_eq_zero.mp ea).resolve_left hu)
  have hb := sub_eq_zero.mp ((mul_eq_zero.mp eb).resolve_left hu)
  have ec := h.a
  simp only [Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,add_zero] at ha ec
  apply mul_left_cancel₀ (show (n:ℚ)^2*(n+k) ≠ 0 by positivity)
  linear_combination 5*(n:ℚ)*(n+k)*(summand_shift hn hk) +
    (3*n+4*k)*ha + (n:ℚ)^2*hb - 4*ec

theorem dual_pos {i n : ℕ} (hi : 0 < i) (hn : i < n) :
    dual i 0 n = (2*Ap i-Ap (i-1))/5 := by
  have e : sumB i 0 n = sumA (i-1:ℕ) 0 n := by
    rw [Nat.cast_sub hi,Nat.cast_one]; rfl
  rw [dual,e,pos_sum hn,pos_sum (by omega)]

theorem input_eq {n : ℕ} (hn : 0 < n) : input n = (2*Ap n-Ap (n-1))/5 := by
  have hs : S n 0 n=0 := by
    have he : A362728.Deform.down ((n:ℚ)-1) ((↑(0:ℕ):ℚ)^2) n = 0 := by
      apply prod_eq_zero (mem_range.mpr (show n-1 < n by omega))
      rw [Nat.cast_sub hn]; norm_num
    rw [S,he,mul_zero,zero_mul]
  have ht : ∑ k ∈ range (n+1), (S n 0 k-prev (S n 0) k)=0 := by
    rw [sum_sub_distrib,sum_range_succ,sum_range_succ' (prev _)]
    simp [prev,hs]
  have e := sum_congr (s₁:=range (n+1)) rfl fun i hi =>
    telescope_dual hn (show i ≤ n by simpa using hi)
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,ht,mul_zero] at e
  rw [input_sum hn,← dual_pos hn (Nat.lt_succ_self _),dual,sumA,sumB]
  linear_combination e/5

theorem signed_input {i : ℕ} (hi : 0 < i) : A726Green.a i=(-1:ℚ)^i*input i := by
  rw [A726Green.a,input_eq hi]
  unfold Ap
  ring

theorem signed_dual {i : ℕ} (hi : 0 < i) (q : ℕ) :
    dual (-(i:ℚ)) q q = -((-1:ℚ)^i)*A726Green.d q i := by
  rw [← twist_q hi,twist,dual]
  have h : ((-1:ℚ)^i)^2=1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  linear_combination (sumB (-(i:ℚ)) q q-2*sumA (-(i:ℚ)) q q)/5*h

end
end A726State

/- Seed proof from accepted proofs/oeis-a362726.R1.H1.lean.
The full SisterSeed namespace follows with two redundant casts removed, with the original credits. -/
/-!
Step oeis-a362726.R1.H1: the seed congruence for A208675

Let c(k) = Sum_j C(k,j) C(k-1,j) C(k+j-1,j) (OEIS A208675). Proved here, with no hypotheses:
for every prime p and all m, s >= 1,
  c(m p^s) = c(m p^(s-1)) mod p^(3s) when p >= 5 (so in particular for p >= 7), and mod p^s for every p.

Proof outline (N = p M, M = m p^(s-1)).
1. Split c(N) = Sum over j = p k plus Sum over j prime to p.
2. Terms j = p k: an exact product identity
     t(pM, pk) F^3 = t(M, k) Q^2 R,
   F, Q, R the products over i < pk, p not dividing i, of i, pM - i, pM + i. Pairing i with pk - i
   and the vanishing of Sum 1/i^2 over blocks of p^w consecutive units (p >= 5) give
   Q^2 R = F^3 mod p^(s + 2 a) with a = min(v_p(k) + 1, s), and t(M, k) carries the missing p^(2(s - a)).
3. Terms j prime to p: t(N, j) j^3 = N^2 (N - j) K(N, j - 1) with K(N, x) = C(N-1, x)^2 C(N+x, x), so the
   part is -N^2 Sum K(N, j-1)/j^2 mod p^(3s); this inner sum vanishes mod p^s by a telescope over the
   levels m p^t, using K(p M', x) = K(M', x/p) mod p^t when p^t divides p M' and again the block sums.
4. Mod p^s for every prime: the same identities read mod p^E with p^E dividing N.
Credits and sources: this is a supercongruence of Coster/Beukers type. Straub (Algebra and Number
Theory 8, 2014, Thm 3.2(b) and Example 3.4) proves B(p^r n) = B(p^(r-1) n) mod p^(3r) for p >= 5
and all n in Z^3, B the coefficients of 1/((1-x1-x2)(1-x3)-x1x2x3). With binomials read as gamma
limits, A208675(k) = B(k, -k, -k) (checked for k <= 8), so that result very likely covers this
congruence for p >= 5; the sign convention of his sum was not checked here. The argument here is self-contained and elementary; the block-sum lemmas (the
sum of 1/i^2 over p^w consecutive units vanishes mod p^w for p >= 5) are adapted from the
Jacobsthal-style lemmas of our oeis-a357506 steps.
-/

namespace OMA.SisterSeed

open Finset

theorem filter_succ_dvd (p k : ℕ) (h : p ∣ k + 1) :
    (range (k + 1 + 1)).filter (fun i => ¬ p ∣ i) = (range (k + 1)).filter (fun i => ¬ p ∣ i) := by
  rw [range_add_one (n := k + 1), filter_insert, if_neg (not_not.mpr h)]

theorem filter_succ_ndvd (p k : ℕ) (h : ¬ p ∣ k + 1) :
    (range (k + 1 + 1)).filter (fun i => ¬ p ∣ i) =
      insert (k + 1) ((range (k + 1)).filter (fun i => ¬ p ∣ i)) := by
  rw [range_add_one (n := k + 1), filter_insert, if_pos h]

theorem not_mem_filter_succ (p k : ℕ) :
    k + 1 ∉ (range (k + 1)).filter (fun i => ¬ p ∣ i) := by
  simp

theorem filter_one (p : ℕ) : (range 1).filter (fun i => ¬ p ∣ i) = ∅ := by
  ext i
  simp only [mem_filter, mem_range, Finset.notMem_empty, iff_false, not_and, not_not]
  intro hi; rw [Nat.lt_one_iff.mp hi]; exact dvd_zero p

/-- C(pM+k, k) * P(k) = C(M + k/p, k/p) * prod (pM + i). -/
theorem choose_add_id (p M : ℕ) : ∀ k : ℕ,
    (((p * M + k).choose k : ℕ) : ℤ) * ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ) =
      (((M + k / p).choose (k / p) : ℕ) : ℤ) *
        ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ))
  | 0 => by rw [filter_one]; simp
  | k + 1 => by
    have IH := choose_add_id p M k
    have e1 : ((p : ℤ) * M + k + 1) * (((p * M + k).choose k : ℕ) : ℤ) =
        (((p * M + k + 1).choose (k + 1) : ℕ) : ℤ) * ((k : ℤ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (p * M + k) k
    rw [show p * M + (k + 1) = p * M + k + 1 by ring]
    set P := ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ) with hP
    set Q := ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ)) with hQ
    by_cases h : p ∣ k + 1
    · rw [filter_succ_dvd p k h, Nat.succ_div_of_dvd h, ← hP, ← hQ]
      have hkN : k + 1 = p * (k / p + 1) := by
        have := Nat.div_mul_cancel h
        rw [Nat.succ_div_of_dvd h] at this
        rw [mul_comm]; exact this.symm
      generalize k / p = q at IH hkN ⊢
      have hk : (k : ℤ) + 1 = (p : ℤ) * ((q : ℤ) + 1) := by exact_mod_cast hkN
      have e2 : ((M : ℤ) + q + 1) * (((M + q).choose q : ℕ) : ℤ) =
          (((M + q + 1).choose (q + 1) : ℕ) : ℤ) * ((q : ℤ) + 1) := by
        exact_mod_cast Nat.add_one_mul_choose_eq (M + q) q
      rw [show M + (q + 1) = M + q + 1 by ring]
      have hpos : (k : ℤ) + 1 ≠ 0 := by positivity
      apply mul_right_cancel₀ hpos
      linear_combination (-P) * e1 + ((p : ℤ) * M + k + 1) * IH
        + ((((M + q).choose q : ℕ) : ℤ) * Q - (((M + q + 1).choose (q + 1) : ℕ) : ℤ) * Q) * hk
        + ((p : ℤ) * Q) * e2
    · rw [filter_succ_ndvd p k h, prod_insert (not_mem_filter_succ p k),
        prod_insert (not_mem_filter_succ p k), Nat.succ_div_of_not_dvd h, ← hP, ← hQ]
      push_cast
      linear_combination (-P) * e1 + ((p : ℤ) * M + k + 1) * IH

/-- C(pM-1, k) * P(k) = C(M-1, k/p) * prod (pM - i), for M >= 1. -/
theorem choose_sub_id (p M : ℕ) (hM : 0 < M) (hp : 0 < p) : ∀ k : ℕ,
    (((p * M - 1).choose k : ℕ) : ℤ) * ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ) =
      (((M - 1).choose (k / p) : ℕ) : ℤ) *
        ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ))
  | 0 => by rw [filter_one]; simp
  | k + 1 => by
    have IH := choose_sub_id p M hM hp k
    have hpM : 1 ≤ p * M := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have e1 : (((p * M - 1).choose (k + 1) : ℕ) : ℤ) * ((k : ℤ) + 1) =
        (((p * M - 1).choose k : ℕ) : ℤ) * ((p : ℤ) * M - 1 - k) := by
      have := Nat.choose_succ_right_eq (p * M - 1) k
      rcases le_or_gt k (p * M - 1) with hk | hk
      · have hc : (((p * M - 1 - k : ℕ)) : ℤ) = (p : ℤ) * M - 1 - k := by
          rw [Nat.cast_sub hk, Nat.cast_sub hpM]; push_cast; ring
        rw [← hc]; exact_mod_cast this
      · rw [Nat.choose_eq_zero_of_lt hk, Nat.choose_eq_zero_of_lt (by omega : p * M - 1 < k + 1)]
        simp
    set P := ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ) with hP
    set Q := ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ)) with hQ
    by_cases h : p ∣ k + 1
    · rw [filter_succ_dvd p k h, Nat.succ_div_of_dvd h, ← hP, ← hQ]
      have hkN : k + 1 = p * (k / p + 1) := by
        have := Nat.div_mul_cancel h
        rw [Nat.succ_div_of_dvd h] at this
        rw [mul_comm]; exact this.symm
      generalize k / p = q at IH hkN ⊢
      have hk : (k : ℤ) + 1 = (p : ℤ) * ((q : ℤ) + 1) := by exact_mod_cast hkN
      have e2 : (((M - 1).choose (q + 1) : ℕ) : ℤ) * ((q : ℤ) + 1) =
          (((M - 1).choose q : ℕ) : ℤ) * ((M : ℤ) - 1 - q) := by
        have := Nat.choose_succ_right_eq (M - 1) q
        rcases le_or_gt q (M - 1) with hq | hq
        · have hc : (((M - 1 - q : ℕ)) : ℤ) = (M : ℤ) - 1 - q := by
            rw [Nat.cast_sub hq, Nat.cast_sub hM]; push_cast; ring
          rw [← hc]; exact_mod_cast this
        · rw [Nat.choose_eq_zero_of_lt hq, Nat.choose_eq_zero_of_lt (by omega : M - 1 < q + 1)]
          simp
      have hpos : (k : ℤ) + 1 ≠ 0 := by positivity
      apply mul_right_cancel₀ hpos
      linear_combination P * e1 + ((p : ℤ) * M - 1 - k) * IH
        - ((((M - 1).choose q : ℕ) : ℤ) * Q + (((M - 1).choose (q + 1) : ℕ) : ℤ) * Q) * hk
        - ((p : ℤ) * Q) * e2
    · rw [filter_succ_ndvd p k h, prod_insert (not_mem_filter_succ p k),
        prod_insert (not_mem_filter_succ p k), Nat.succ_div_of_not_dvd h, ← hP, ← hQ]
      push_cast
      linear_combination P * e1 + ((p : ℤ) * M - 1 - k) * IH

theorem choose_pred_add_mul (n j : ℕ) (hn : 0 < n) :
    (n + j - 1).choose j * (n + j) = (n + j).choose j * n := by
  have := Nat.choose_mul_succ_eq (n + j - 1) j
  rw [show n + j - 1 + 1 = n + j by omega, show n + j - j = n by omega] at this
  exact this

theorem choose_mul_sub (n j : ℕ) (hn : 0 < n) :
    (n - 1).choose j * n = n.choose j * (n - j) := by
  have := Nat.choose_mul_succ_eq (n - 1) j
  rw [show n - 1 + 1 = n by omega] at this
  exact this

/-- The exact termwise identity behind everything: for k < M, with F, Q, R the products over
the i in [0, p k] prime to p of i, p M - i and p M + i,
t(pM, pk) F^3 = t(M, k) Q^2 R. -/
theorem term_id (p M k : ℕ) (hp : 0 < p) (hM : 0 < M) (hk : k < M) :
    ((((p * M).choose (p * k) * (p * M - 1).choose (p * k) * (p * M + p * k - 1).choose (p * k)
        : ℕ) : ℤ)) * (∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ)) ^ 3 =
      (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ)) *
        (∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ))) ^ 2 *
        ∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ)) := by
  have hdiv : p * k / p = k := Nat.mul_div_cancel_left k hp
  have ha := choose_sub_id p M hM hp (p * k)
  have hb := choose_add_id p M (p * k)
  rw [hdiv] at ha hb
  set F := ∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ)
  set Q := ∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ))
  set R := ∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ))
  have hpk : p * k ≤ p * M := Nat.mul_le_mul_left p hk.le
  have hpM : 0 < p * M := Nat.mul_pos hp hM
  -- (c): C(pM, pk) F = C(M, k) Q
  have hc : (((p * M).choose (p * k) : ℕ) : ℤ) * F = ((M.choose k : ℕ) : ℤ) * Q := by
    have c1 := choose_mul_sub (p * M) (p * k) hpM
    have c2 := choose_mul_sub M k hM
    have c1' : (((p * M - 1).choose (p * k) : ℕ) : ℤ) * ((p : ℤ) * M) =
        (((p * M).choose (p * k) : ℕ) : ℤ) * ((p : ℤ) * M - p * k) := by
      have := congrArg (fun x : ℕ => (x : ℤ)) c1
      simp only [Nat.cast_mul, Nat.cast_sub hpk] at this
      exact this
    have c2' : (((M - 1).choose k : ℕ) : ℤ) * (M : ℤ) =
        ((M.choose k : ℕ) : ℤ) * ((M : ℤ) - k) := by
      have := congrArg (fun x : ℕ => (x : ℤ)) c2
      simp only [Nat.cast_mul, Nat.cast_sub hk.le] at this
      exact this
    have hne : (p : ℤ) * ((M : ℤ) - k) ≠ 0 := by
      have : (k : ℤ) < M := by exact_mod_cast hk
      have : (0 : ℤ) < p := by exact_mod_cast hp
      positivity
    apply mul_right_cancel₀ hne
    linear_combination (-F) * c1' + ((p : ℤ) * M) * ha + ((p : ℤ) * Q) * c2'
  -- (d): C(pM + pk - 1, pk) F = C(M + k - 1, k) R
  have hd : (((p * M + p * k - 1).choose (p * k) : ℕ) : ℤ) * F =
      (((M + k - 1).choose k : ℕ) : ℤ) * R := by
    have d1 := choose_pred_add_mul (p * M) (p * k) hpM
    have d2 := choose_pred_add_mul M k hM
    have d1' : (((p * M + p * k - 1).choose (p * k) : ℕ) : ℤ) * ((p : ℤ) * M + p * k) =
        (((p * M + p * k).choose (p * k) : ℕ) : ℤ) * ((p : ℤ) * M) := by
      exact_mod_cast d1
    have d2' : (((M + k - 1).choose k : ℕ) : ℤ) * ((M : ℤ) + k) =
        (((M + k).choose k : ℕ) : ℤ) * (M : ℤ) := by
      exact_mod_cast d2
    have hne : (p : ℤ) * ((M : ℤ) + k) ≠ 0 := by
      have : (0 : ℤ) < M := by exact_mod_cast hM
      have : (0 : ℤ) < p := by exact_mod_cast hp
      positivity
    apply mul_right_cancel₀ hne
    linear_combination F * d1' + ((p : ℤ) * M) * hb - ((p : ℤ) * R) * d2'
  push_cast
  linear_combination ((((M - 1).choose k : ℕ) : ℤ) * Q * (((M + k - 1).choose k : ℕ) : ℤ) * R) * hc
    + ((((p * M).choose (p * k) : ℕ) : ℤ) * F * (((M + k - 1).choose k : ℕ) : ℤ) * R) * ha
    + ((((p * M).choose (p * k) : ℕ) : ℤ) * F * (((p * M - 1).choose (p * k) : ℕ) : ℤ) * F) * hd

theorem coprime_of_not_dvd {p m : ℕ} (hp : p.Prime) (h : ¬ p ∣ m) (k : ℕ) :
    Nat.Coprime m (p ^ k) :=
  Nat.Coprime.pow_right k ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hp).2 h))

theorem isUnit_F (p E Y : ℕ) (hp : p.Prime) :
    IsUnit (∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ E))) := by
  apply IsUnit.prod_iff.mpr
  intro i hi
  rw [mem_filter] at hi
  exact (ZMod.isUnit_iff_coprime i (p ^ E)).2 (coprime_of_not_dvd hp hi.2 E)

/-- Termwise congruence mod p^E when p^E divides N = p M (any prime p). -/
theorem term_modE (p M k E : ℕ) (hp : p.Prime) (hM : 0 < M) (hE : p ^ E ∣ p * M) :
    ((p ^ E : ℕ) : ℤ) ∣
      ((((p * M).choose (p * k) * (p * M - 1).choose (p * k) * (p * M + p * k - 1).choose (p * k)
        : ℕ) : ℤ)) - (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ)) := by
  rcases lt_or_ge k M with hk | hk
  · have hid := term_id p M k hp.pos hM hk
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hN : (((p * M : ℕ) : ℤ) : ZMod (p ^ E)) = 0 := by
      rw [Int.cast_natCast]; exact (ZMod.natCast_eq_zero_iff _ _).2 hE
    have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ E)) hid
    push_cast at h2 hN
    simp only [hN, zero_sub, zero_add] at h2
    have hQ : (∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), (-((i : ℕ) : ZMod (p ^ E)))) ^ 2 =
        (∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ E))) ^ 2 := by
      rw [← prod_pow, ← prod_pow]
      apply prod_congr rfl
      intro i _
      ring
    rw [hQ] at h2
    have hu := isUnit_F p E (p * k + 1) hp
    set F := ∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ E))
    have hu3 : IsUnit (F ^ 3) := hu.pow 3
    push_cast
    have : ((((p * M).choose (p * k) : ℕ) : ZMod (p ^ E)) * (((p * M - 1).choose (p * k) : ℕ) : ZMod (p ^ E))
        * (((p * M + p * k - 1).choose (p * k) : ℕ) : ZMod (p ^ E))
        - ((M.choose k : ℕ) : ZMod (p ^ E)) * (((M - 1).choose k : ℕ) : ZMod (p ^ E))
        * (((M + k - 1).choose k : ℕ) : ZMod (p ^ E))) * F ^ 3 = 0 := by
      linear_combination h2
    exact (hu3.mul_left_eq_zero).1 this
  · have h1 : (p * M - 1).choose (p * k) = 0 := by
      apply Nat.choose_eq_zero_of_lt
      have : p * M ≤ p * k := Nat.mul_le_mul_left p hk
      have := Nat.mul_pos hp.pos hM
      omega
    have h2 : (M - 1).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]

/-- Terms with p not dividing j vanish mod p^E when p^E divides N. -/
theorem term_unit (p N j E : ℕ) (hp : p.Prime) (hj : ¬ p ∣ j) (hE : p ^ E ∣ N) :
    p ^ E ∣ N.choose j := by
  rcases Nat.eq_zero_or_pos j with h0 | hj0
  · exact absurd (h0 ▸ dvd_zero p) hj
  rcases Nat.eq_zero_or_pos N with hN0 | hN0
  · rw [hN0, Nat.choose_eq_zero_of_lt hj0]; exact dvd_zero _
  have e := Nat.add_one_mul_choose_eq (N - 1) (j - 1)
  rw [show N - 1 + 1 = N by omega, show j - 1 + 1 = j by omega] at e
  have : p ^ E ∣ N.choose j * j := e ▸ dvd_mul_of_dvd_left hE _
  exact (Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.symm (coprime_of_not_dvd hp hj E)) this)

theorem split_sum (p M : ℕ) (hp : 0 < p) (f : ℕ → ℤ) :
    ∑ j ∈ range (p * M + 1), f j =
      ∑ k ∈ range (M + 1), f (p * k) + ∑ j ∈ (range (p * M + 1)).filter (fun j => ¬ p ∣ j), f j := by
  rw [← sum_filter_add_sum_filter_not (range (p * M + 1)) (fun j => p ∣ j)]
  congr 1
  have himg : (range (p * M + 1)).filter (fun j => p ∣ j) = (range (M + 1)).image (fun k => p * k) := by
    ext j
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hj, ⟨k, rfl⟩⟩
      refine ⟨k, ?_, rfl⟩
      by_contra h
      have : p * (M + 1) ≤ p * k := Nat.mul_le_mul_left p (by omega)
      rw [mul_add] at this
      omega
    · rintro ⟨k, hk, rfl⟩
      refine ⟨?_, dvd_mul_right p k⟩
      have : p * k ≤ p * M := Nat.mul_le_mul_left p (by omega)
      omega
  rw [himg, sum_image]
  intro a _ b _ h
  exact Nat.eq_of_mul_eq_mul_left hp h

/-- The seed congruence mod p^E for every prime, whenever p^E divides N = p M. -/
theorem seed_modE (p M E : ℕ) (hp : p.Prime) (hM : 0 < M) (hE : p ^ E ∣ p * M) :
    ((p ^ E : ℕ) : ℤ) ∣
      ((∑ j ∈ range (p * M + 1),
          (p * M).choose j * (p * M - 1).choose j * (p * M + j - 1).choose j : ℕ) : ℤ) -
      ((∑ j ∈ range (M + 1), M.choose j * (M - 1).choose j * (M + j - 1).choose j : ℕ) : ℤ) := by
  push_cast
  rw [split_sum p M hp.pos]
  have e : ∀ x y z : ℤ, x + y - z = (x - z) + y := fun x y z => by ring
  rw [e, ← sum_sub_distrib]
  apply dvd_add
  · apply dvd_sum
    intro k _
    have := term_modE p M k E hp hM hE
    push_cast at this
    exact this
  · apply dvd_sum
    intro j hj
    rw [mem_filter] at hj
    have := term_unit p (p * M) j E hp hj.2 hE
    have h' : ((p ^ E : ℕ) : ℤ) ∣ (((p * M).choose j : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 this
    push_cast at h'
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h' _) _

-- The next three lemmas are copied from work/Proofs/A357506Steps/JacobsthalH3.lean.

theorem prod_add_sq {ι R : Type*} [CommRing R] [DecidableEq ι] (a b : ι → R) (t : R)
    (ht : t ^ 2 = 0) : ∀ s : Finset ι, (∀ i ∈ s, a i * b i = 1) →
    ∏ i ∈ s, (a i + t) = (∏ i ∈ s, a i) * (1 + t * ∑ i ∈ s, b i) := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert x s hx ih =>
    intro hab
    rw [prod_insert hx, prod_insert hx, sum_insert hx,
      ih (fun i hi => hab i (mem_insert_of_mem hi))]
    have hx1 := hab x (mem_insert_self x s)
    linear_combination (-((∏ i ∈ s, a i) * t)) * hx1 + ((∏ i ∈ s, a i) * ∑ i ∈ s, b i) * ht

theorem units_inv_sq_sum (n : ℕ) [NeZero n] (h2 : Nat.Coprime 2 n) (h3 : Nat.Coprime 3 n) :
    ∑ u : (ZMod n)ˣ, (((u⁻¹ : (ZMod n)ˣ) : ZMod n)) ^ 2 = 0 := by
  set S := ∑ u : (ZMod n)ˣ, (((u⁻¹ : (ZMod n)ˣ) : ZMod n)) ^ 2 with hS
  set v : (ZMod n)ˣ := ZMod.unitOfCoprime 2 h2
  have hre : S = ((v⁻¹ : (ZMod n)ˣ) : ZMod n) ^ 2 * S := by
    rw [hS, mul_sum]
    rw [← Equiv.sum_comp (Equiv.mulLeft v)]
    apply sum_congr rfl
    intro u _
    simp only [Equiv.coe_mulLeft, mul_inv_rev, Units.val_mul]
    ring
  have hv : (2 : ZMod n) * ((v⁻¹ : (ZMod n)ˣ) : ZMod n) = 1 := by
    have : ((v : ZMod n)) = 2 := by simp [v]
    rw [← this, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hw : (3 : ZMod n) * ((3 : ℕ) : ZMod n)⁻¹ = 1 := by
    have := ZMod.coe_mul_inv_eq_one 3 h3
    simpa using this
  linear_combination ((((3 : ℕ) : ZMod n)⁻¹) * S * (2 * ((v⁻¹ : (ZMod n)ˣ) : ZMod n) + 1)) * hv
    + (((3 : ℕ) : ZMod n)⁻¹ * 4) * hre - S * hw

theorem filter_inv_sq_sum (p r : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hr : 1 ≤ r) :
    ∑ m ∈ (range (p ^ r)).filter (fun m => ¬ p ∣ m), (((m : ℕ) : ZMod (p ^ r))⁻¹) ^ 2 = 0 := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have h3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have himg : (range (p ^ r)).filter (fun m => ¬ p ∣ m) =
      (univ : Finset (ZMod (p ^ r))ˣ).image (fun u : (ZMod (p ^ r))ˣ => ((u : ZMod (p ^ r))).val) := by
    ext m
    simp only [mem_filter, mem_range, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hm, hpm⟩
      refine ⟨ZMod.unitOfCoprime m (coprime_of_not_dvd hp hpm r), ?_⟩
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hm]
    · rintro ⟨u, rfl⟩
      refine ⟨ZMod.val_lt _, fun hd => ?_⟩
      have hc := Nat.Coprime.coprime_dvd_right (dvd_pow_self p (by omega : r ≠ 0))
        (ZMod.val_coe_unit_coprime u)
      exact (Nat.Prime.coprime_iff_not_dvd hp).1 hc.symm hd
  rw [himg, sum_image (fun u _ v _ h => Units.ext (ZMod.val_injective _ h))]
  have := units_inv_sq_sum (p ^ r) (coprime_of_not_dvd hp h2 r) (coprime_of_not_dvd hp h3 r)
  rw [← this]
  apply sum_congr rfl
  intro u _
  rw [ZMod.natCast_zmod_val, ZMod.inv_coe_unit]

theorem sum_mul_blocks {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) : ∀ L : ℕ,
    ∑ j ∈ range (n * L), f j = ∑ l ∈ range L, ∑ a ∈ range n, f (n * l + a)
  | 0 => by simp
  | L + 1 => by rw [mul_add, mul_one, sum_range_add, sum_mul_blocks f n L, sum_range_succ]

theorem periodic_shift {R : Type*} (f : ℕ → R) (n : ℕ) (hf : ∀ i, f (n + i) = f i) :
    ∀ b a : ℕ, f (n * b + a) = f a
  | 0, a => by simp
  | b + 1, a => by
    rw [show n * (b + 1) + a = n + (n * b + a) by ring, hf, periodic_shift f n hf b a]

theorem periodic_sum {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) (hf : ∀ i, f (n + i) = f i)
    (B c : ℕ) (hB : n ∣ B) :
    ∑ a ∈ range (n * c), f (B + a) = c • ∑ a ∈ range n, f a := by
  obtain ⟨b, rfl⟩ := hB
  rw [sum_mul_blocks (fun a => f (n * b + a)) n c]
  have : ∀ l a, f (n * b + (n * l + a)) = f a := by
    intro l a
    rw [show n * b + (n * l + a) = n * (b + l) + a by ring, periodic_shift f n hf]
  simp only [this]
  rw [sum_const, card_range]

theorem unit_int (p E : ℕ) (hp : p.Prime) (z : ℤ) (h : ¬ (p : ℤ) ∣ z) :
    IsUnit ((z : ZMod (p ^ E))) := by
  have hc : IsCoprime z ((p : ℤ) ^ E) :=
    ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr h).symm.pow_right
  obtain ⟨a, b, hab⟩ := hc
  have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ E)) hab
  push_cast at h2
  have hz : ((p : ZMod (p ^ E))) ^ E = 0 := by exact_mod_cast ZMod.natCast_self (p ^ E)
  rw [hz, mul_zero, add_zero] at h2
  exact isUnit_iff_exists_inv'.mpr ⟨_, h2⟩

/-- Inverses agree under reduction from p^E to p^w. -/
theorem cast_inv (p E w n : ℕ) (hp : p.Prime) (hwE : w ≤ E) (hn : ¬ p ∣ n) :
    ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w)) (((n : ℕ) : ZMod (p ^ E))⁻¹) =
      ((n : ℕ) : ZMod (p ^ w))⁻¹ := by
  have h1 := ZMod.coe_mul_inv_eq_one n (coprime_of_not_dvd hp hn E)
  have h2 := ZMod.coe_mul_inv_eq_one n (coprime_of_not_dvd hp hn w)
  have h3 := congrArg (ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w))) h1
  rw [map_mul, map_natCast, map_one] at h3
  linear_combination (((n : ℕ) : ZMod (p ^ w))⁻¹) * h3 -
    (ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w)) (((n : ℕ) : ZMod (p ^ E))⁻¹)) * h2

/-- An element of ZMod (p^E) vanishing in ZMod (p^w) is a multiple of p^w. -/
theorem ker_mul (p E w : ℕ) (hp : p.Prime) (hwE : w ≤ E) (x : ZMod (p ^ E))
    (hx : ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w)) x = 0) :
    ∃ y : ZMod (p ^ E), x = (p : ZMod (p ^ E)) ^ w * y := by
  have : NeZero (p ^ E) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hv : (x.val : ZMod (p ^ w)) = 0 := by
    have := map_natCast (ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w))) x.val
    rw [ZMod.natCast_zmod_val] at this
    rw [← this]; exact hx
  obtain ⟨y, hy⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hv
  refine ⟨(y : ZMod (p ^ E)), ?_⟩
  rw [← ZMod.natCast_zmod_val x, hy]
  push_cast; ring

/-- Block sums of inverse squares: over a block of length p^w c starting at a multiple of p^w,
the sum of 1/a^2 over the a prime to p is a multiple of p^w in ZMod (p^E) (p at least 5). -/
theorem blk (p E w B c : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hwE : w ≤ E) (hB : p ^ w ∣ B) :
    ∃ y : ZMod (p ^ E), ∑ a ∈ range (p ^ w * c),
      (if ¬ p ∣ (B + a) then (((B + a : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 else 0) =
        (p : ZMod (p ^ E)) ^ w * y := by
  rcases Nat.eq_zero_or_pos w with hw0 | hw1
  · subst hw0
    simp only [pow_zero, one_mul]
    exact ⟨_, rfl⟩
  apply ker_mul p E w hp hwE
  rw [map_sum]
  have hφ : ∀ a ∈ range (p ^ w * c), ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w))
      (if ¬ p ∣ (B + a) then (((B + a : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 else 0) =
      (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0) (B + a) := by
    intro a _
    by_cases h : p ∣ B + a
    · simp [h]
    · simp only [h, not_false_eq_true, if_true, map_pow]
      rw [cast_inv p E w (B + a) hp hwE h]
  rw [sum_congr rfl hφ]
  have hper : ∀ i, (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0) (p ^ w + i) =
      (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0) i := by
    intro i
    have e : p ∣ p ^ w + i ↔ p ∣ i := Nat.dvd_add_right (dvd_pow_self p (by omega))
    simp only [e, Nat.cast_add, ZMod.natCast_self, zero_add]
  rw [periodic_sum (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0)
    (p ^ w) hper B c hB]
  have h0 : ∑ a ∈ range (p ^ w), (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0) a
      = 0 := by
    simp only
    rw [← sum_filter]
    exact filter_inv_sq_sum p w hp h5 hw1
  rw [h0, smul_zero]

theorem reflect_gen {M : Type*} [CommMonoid M] (p Y : ℕ) (hpY : p ∣ Y) (f : ℕ → M) :
    ∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i), f (Y - i) =
      ∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i), f i := by
  have key : ∀ a ∈ (range Y).filter (fun i => ¬ p ∣ i),
      Y - a ∈ (range Y).filter (fun i => ¬ p ∣ i) := by
    intro a ha
    rw [mem_filter, mem_range] at ha ⊢
    have ha0 : a ≠ 0 := by rintro rfl; exact ha.2 (dvd_zero p)
    refine ⟨by omega, fun hd => ha.2 ?_⟩
    have := Nat.dvd_sub hpY hd
    rwa [Nat.sub_sub_self ha.1.le] at this
  refine prod_nbij' (fun i => Y - i) (fun i => Y - i) key key ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    rw [mem_filter, mem_range] at ha
    omega
  · intro a ha
    rw [mem_filter, mem_range] at ha
    omega

theorem core_gen (p E u w c : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (X : ℤ) (hX : (p : ℤ) ∣ X)
    (hw1 : 1 ≤ w) (hwE : w ≤ E) (hu1 : E ≤ u + w) (hu2 : E ≤ 2 * u)
    (hT : (p : ℤ) ^ u ∣ X * (X + ((p ^ w * c : ℕ) : ℤ))) :
    (p : ℤ) ^ E ∣ ∏ i ∈ (range (p ^ w * c)).filter (fun i => ¬ p ∣ i), (X + (i : ℤ)) -
      ∏ i ∈ (range (p ^ w * c)).filter (fun i => ¬ p ∣ i), (i : ℤ) := by
  set Y := p ^ w * c with hY
  have hpY : p ∣ Y := Dvd.dvd.mul_right (dvd_pow_self p (by omega)) c
  set U := (range Y).filter (fun i => ¬ p ∣ i) with hU
  have memU : ∀ i ∈ U, i < Y ∧ ¬ p ∣ i := by
    intro i hi; rw [hU, mem_filter, mem_range] at hi; exact hi
  have memU' : ∀ i ∈ U, ¬ p ∣ Y - i := by
    intro i hi hd
    have h := memU i hi
    have := Nat.dvd_sub hpY hd
    rw [Nat.sub_sub_self h.1.le] at this
    exact h.2 this
  -- G + F is prime to p
  have hGF : ¬ (p : ℤ) ∣ (∏ i ∈ U, (X + (i : ℤ))) + ∏ i ∈ U, (i : ℤ) := by
    have : Fact p.Prime := ⟨hp⟩
    intro hd
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd
    have hX0 : ((X : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd X p).2 hX
    push_cast at h0
    rw [hX0] at h0
    simp only [zero_add] at h0
    have hF0 : (∏ i ∈ U, ((i : ℕ) : ZMod p)) ≠ 0 := by
      rw [prod_ne_zero_iff]
      intro i hi h
      exact (memU i hi).2 ((ZMod.natCast_eq_zero_iff i p).1 h)
    have h20 : ((2 : ℕ) : ZMod p) ≠ 0 := by
      intro h
      have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).1 h)
      omega
    apply mul_ne_zero h20 hF0
    push_cast
    linear_combination h0
  have hunit := unit_int p E hp _ hGF
  rw [show (p : ℤ) ^ E = ((p ^ E : ℕ) : ℤ) by push_cast; ring, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hunit ⊢
  set x : ZMod (p ^ E) := ((X : ℤ) : ZMod (p ^ E)) with hx
  have hz : ((p : ZMod (p ^ E))) ^ E = 0 := by exact_mod_cast ZMod.natCast_self (p ^ E)
  obtain ⟨τ, hτ⟩ := hT
  have hTz : x * (x + ((Y : ℕ) : ZMod (p ^ E))) = (p : ZMod (p ^ E)) ^ u * (τ : ZMod (p ^ E)) := by
    have := congrArg (Int.cast : ℤ → ZMod (p ^ E)) hτ
    push_cast at this
    rw [hx]
    exact this
  set T := x * (x + ((Y : ℕ) : ZMod (p ^ E))) with hTdef
  have hT2 : T ^ 2 = 0 := by
    have h2u : (p : ZMod (p ^ E)) ^ (2 * u) = 0 := pow_eq_zero_of_le hu2 hz
    rw [hTz]
    calc ((p : ZMod (p ^ E)) ^ u * (τ : ZMod (p ^ E))) ^ 2
        = (p : ZMod (p ^ E)) ^ (2 * u) * (τ : ZMod (p ^ E)) ^ 2 := by ring
      _ = 0 := by rw [h2u, zero_mul]
  have hTw : T * (p : ZMod (p ^ E)) ^ w = 0 := by
    have huw : (p : ZMod (p ^ E)) ^ (u + w) = 0 := pow_eq_zero_of_le hu1 hz
    rw [hTz]
    calc (p : ZMod (p ^ E)) ^ u * (τ : ZMod (p ^ E)) * (p : ZMod (p ^ E)) ^ w
        = (p : ZMod (p ^ E)) ^ (u + w) * (τ : ZMod (p ^ E)) := by ring
      _ = 0 := by rw [huw, zero_mul]
  have hcast : ∀ i ∈ U, ((Y - i : ℕ) : ZMod (p ^ E)) = ((Y : ℕ) : ZMod (p ^ E)) - (i : ZMod (p ^ E)) := by
    intro i hi
    rw [Nat.cast_sub (memU i hi).1.le]
  set G := ∏ i ∈ U, (x + ((i : ℕ) : ZMod (p ^ E))) with hG
  set F := ∏ i ∈ U, ((i : ℕ) : ZMod (p ^ E)) with hF
  have hG2 : G * G = ∏ i ∈ U, (((i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E)) + T) := by
    have hr := reflect_gen p Y hpY (fun i => x + ((i : ℕ) : ZMod (p ^ E)))
    nth_rewrite 2 [hG]
    rw [← hr, hG, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    rw [hcast i hi, hTdef]
    ring
  have hF2 : F * F = ∏ i ∈ U, (((i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E))) := by
    have hr := reflect_gen p Y hpY (fun i => ((i : ℕ) : ZMod (p ^ E)))
    nth_rewrite 2 [hF]
    rw [← hr, hF, ← prod_mul_distrib]
  have hinv : ∀ i ∈ U, ((i : ℕ) : ZMod (p ^ E)) * ((i : ℕ) : ZMod (p ^ E))⁻¹ = 1 :=
    fun i hi => ZMod.coe_mul_inv_eq_one i (coprime_of_not_dvd hp (memU i hi).2 E)
  have hinv' : ∀ i ∈ U, ((Y - i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹ = 1 :=
    fun i hi => ZMod.coe_mul_inv_eq_one (Y - i) (coprime_of_not_dvd hp (memU' i hi) E)
  have hsq : G * G = F * F := by
    rw [hG2, hF2, prod_add_sq (fun i : ℕ => ((i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E)))
      (fun i : ℕ => ((i : ℕ) : ZMod (p ^ E))⁻¹ * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) T hT2 U]
    · have hb : ∀ i ∈ U, ((i : ℕ) : ZMod (p ^ E))⁻¹ * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹ =
          -(((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 +
            ((Y : ℕ) : ZMod (p ^ E)) * ((((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) := by
        intro i hi
        have h1 := hinv i hi
        have h2 := hinv' i hi
        have h3 := hcast i hi
        linear_combination (-(((i : ℕ) : ZMod (p ^ E))⁻¹ * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹)) * h1
          - (((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 * h2
          + ((((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) * h3
      rw [sum_congr rfl hb, sum_add_distrib, ← mul_sum, sum_neg_distrib]
      obtain ⟨y, hy⟩ := blk p E w 0 c hp h5 hwE (dvd_zero _)
      rw [← hY] at hy
      simp only [zero_add] at hy
      have hs : ∑ i ∈ U, (((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 = (p : ZMod (p ^ E)) ^ w * y := by
        rw [hU, sum_filter]; exact hy
      have hYc : ((Y : ℕ) : ZMod (p ^ E)) = (p : ZMod (p ^ E)) ^ w * (c : ZMod (p ^ E)) := by
        rw [hY]; push_cast; ring
      rw [hs, hYc]
      linear_combination (-y + (c : ZMod (p ^ E)) * ∑ i ∈ U,
        (((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) *
        (∏ i ∈ U, (((i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E)))) * hTw
    · intro i hi
      have h1 := hinv i hi
      have h2 := hinv' i hi
      linear_combination (((Y - i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) * h1 + h2
  have hprod : (G - F) * (G + F) = 0 := by linear_combination hsq
  exact (hunit.mul_left_eq_zero).1 hprod

theorem pow_dvd_of_mul {p a b x k' : ℕ} (hp : p.Prime) (h : p ^ (a + b) ∣ x * (p ^ a * k'))
    (hk' : ¬ p ∣ k') : p ^ b ∣ x := by
  rw [pow_add, show x * (p ^ a * k') = p ^ a * (x * k') by ring] at h
  have h2 := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos a) h
  exact Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.symm (coprime_of_not_dvd hp hk' b)) h2

theorem filter_mul_succ (p k : ℕ) :
    (range (p * k + 1)).filter (fun i => ¬ p ∣ i) = (range (p * k)).filter (fun i => ¬ p ∣ i) := by
  rw [range_add_one, filter_insert, if_neg (not_not.mpr (dvd_mul_right p k))]

theorem int_coprime_F (p E Y : ℕ) (hp : p.Prime) :
    IsCoprime (∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i), (i : ℤ)) ((p : ℤ) ^ E) := by
  apply IsCoprime.prod_left
  intro i hi
  rw [mem_filter] at hi
  have := Nat.isCoprime_iff_coprime.2 (coprime_of_not_dvd hp hi.2 E)
  push_cast at this
  exact this

theorem partA (p s M k : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hM : 0 < M)
    (hMs : p ^ (s - 1) ∣ M) :
    (p : ℤ) ^ (3 * s) ∣
      ((((p * M).choose (p * k) * (p * M - 1).choose (p * k) * (p * M + p * k - 1).choose (p * k)
        : ℕ) : ℤ)) - (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ)) := by
  rcases le_or_gt M k with hk | hk
  · have h1 : (p * M - 1).choose (p * k) = 0 := by
      apply Nat.choose_eq_zero_of_lt
      have : p * M ≤ p * k := Nat.mul_le_mul_left p hk
      have := Nat.mul_pos hp.pos hM
      omega
    have h2 : (M - 1).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0; simp
  obtain ⟨a, k', hk', hkk⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk0.ne' p hp.one_lt.ne'
  set σ := min (a + 1) s with hσ
  have hσ1 : 1 ≤ σ := by omega
  have hσs : σ ≤ s := by omega
  have hσa : σ ≤ a + 1 := by omega
  -- the exact identity
  have hid := term_id p M k hp.pos hM hk
  rw [filter_mul_succ] at hid
  have hpk : p * k = p ^ σ * (p ^ (a + 1 - σ) * k') := by
    rw [hkk, ← mul_assoc (p ^ σ), ← pow_add, show σ + (a + 1 - σ) = a + 1 by omega, pow_succ]; ring
  rw [hpk] at hid
  set U := (range (p ^ σ * (p ^ (a + 1 - σ) * k'))).filter (fun i => ¬ p ∣ i) with hU
  set F := ∏ i ∈ U, (i : ℤ) with hF
  set Q := ∏ i ∈ U, ((p : ℤ) * M - (i : ℤ)) with hQ
  set R := ∏ i ∈ U, ((p : ℤ) * M + (i : ℤ)) with hR
  set Q' := ∏ i ∈ U, (-((p : ℤ) * M) + (i : ℤ)) with hQ'
  have hQQ : Q ^ 2 = Q' ^ 2 := by
    rw [hQ, hQ', ← prod_pow, ← prod_pow]
    apply prod_congr rfl
    intro i _; ring
  -- divisibility facts
  have hpsN : (p : ℤ) ^ s ∣ (p : ℤ) * M := by
    obtain ⟨d, hd⟩ := hMs
    refine ⟨d, ?_⟩
    rw [hd]; push_cast
    rw [← mul_assoc, ← pow_succ', show s - 1 + 1 = s by omega]
  have hpσN : (p : ℤ) ^ σ ∣ (p : ℤ) * M := (pow_dvd_pow (p : ℤ) hσs).trans hpsN
  have hpσY : (p : ℤ) ^ σ ∣ (((p ^ σ * (p ^ (a + 1 - σ) * k')) : ℕ) : ℤ) := by
    push_cast; exact dvd_mul_right _ _
  have hpX : (p : ℤ) ∣ (p : ℤ) * M := dvd_mul_right _ _
  have hR' := core_gen p (s + 2 * σ) (s + σ) σ (p ^ (a + 1 - σ) * k') hp h5 ((p : ℤ) * M) hpX
    hσ1 (by omega) (by omega) (by omega)
    (by rw [pow_add]; exact mul_dvd_mul hpsN (dvd_add hpσN hpσY))
  have hQ'' := core_gen p (s + 2 * σ) (s + σ) σ (p ^ (a + 1 - σ) * k') hp h5 (-((p : ℤ) * M))
    ((dvd_neg).2 hpX) hσ1 (by omega) (by omega) (by omega)
    (by rw [pow_add]; exact mul_dvd_mul ((dvd_neg).2 hpsN) (dvd_add ((dvd_neg).2 hpσN) hpσY))
  rw [← hU, ← hF] at hR' hQ''
  rw [← hR] at hR'
  rw [← hQ'] at hQ''
  have hmain : (p : ℤ) ^ (s + 2 * σ) ∣ Q ^ 2 * R - F ^ 3 := by
    have : Q ^ 2 * R - F ^ 3 = (Q' - F) * ((Q' + F) * R) + F ^ 2 * (R - F) := by rw [hQQ]; ring
    rw [this]
    exact dvd_add (Dvd.dvd.mul_right hQ'' _) (Dvd.dvd.mul_left hR' _)
  -- the factor p^(2(s - σ)) of t(M, k)
  have htM : (p : ℤ) ^ (2 * (s - σ)) ∣
      (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ)) := by
    rcases eq_or_lt_of_le hσs with heq | hlt
    · rw [heq, Nat.sub_self, mul_zero, pow_zero]; exact one_dvd _
    have hσa' : σ = a + 1 := by omega
    have hsplit : s - 1 = a + (s - σ) := by omega
    have hMs' : p ^ (a + (s - σ)) ∣ M := hsplit ▸ hMs
    have h1 : p ^ (s - σ) ∣ M.choose k := by
      have e := Nat.add_one_mul_choose_eq (M - 1) (k - 1)
      rw [show M - 1 + 1 = M by omega, show k - 1 + 1 = k by omega] at e
      refine pow_dvd_of_mul (a := a) (k' := k') hp ?_ hk'
      rw [← hkk, ← e]
      exact Dvd.dvd.mul_right hMs' _
    have h2 : p ^ (s - σ) ∣ (M + k - 1).choose k := by
      have e := Nat.choose_succ_right_eq (M + k - 1) (k - 1)
      rw [show k - 1 + 1 = k by omega, show M + k - 1 - (k - 1) = M by omega] at e
      refine pow_dvd_of_mul (a := a) (k' := k') hp ?_ hk'
      rw [← hkk, e]
      exact Dvd.dvd.mul_left hMs' _
    have h3 : p ^ (2 * (s - σ)) ∣ M.choose k * (M - 1).choose k * (M + k - 1).choose k := by
      rw [two_mul, pow_add]
      exact mul_dvd_mul (Dvd.dvd.mul_right h1 _) h2
    exact_mod_cast Int.natCast_dvd_natCast.2 h3
  have htot : (p : ℤ) ^ (3 * s) ∣
      ((((p * M).choose (p * k) * (p * M - 1).choose (p * k) * (p * M + p * k - 1).choose (p * k)
        : ℕ) : ℤ) - (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ))) * F ^ 3 := by
    rw [show 3 * s = 2 * (s - σ) + (s + 2 * σ) by omega, pow_add]
    rw [hpk]
    have : ((((p * M).choose (p ^ σ * (p ^ (a + 1 - σ) * k')) * (p * M - 1).choose (p ^ σ * (p ^ (a + 1 - σ) * k'))
        * (p * M + p ^ σ * (p ^ (a + 1 - σ) * k') - 1).choose (p ^ σ * (p ^ (a + 1 - σ) * k')) : ℕ) : ℤ)
        - (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ))) * F ^ 3 =
        (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ)) * (Q ^ 2 * R - F ^ 3) := by
      rw [sub_mul, hid]; ring
    rw [this]
    exact mul_dvd_mul htM hmain
  have hcop : IsCoprime (F ^ 3) ((p : ℤ) ^ (3 * s)) := by
    have := int_coprime_F p (3 * s) (p ^ σ * (p ^ (a + 1 - σ) * k')) hp
    rw [← hU, ← hF] at this
    exact this.pow_left
  exact hcop.symm.dvd_of_dvd_mul_right htot

theorem ch_succ_int (n k : ℕ) :
    ((n.choose (k + 1) : ℕ) : ℤ) * ((k : ℤ) + 1) = ((n.choose k : ℕ) : ℤ) * ((n : ℤ) - k) := by
  rcases le_or_gt k n with h | h
  · have := Nat.choose_succ_right_eq n k
    have hc : ((n - k : ℕ) : ℤ) = (n : ℤ) - k := by push_cast [Nat.cast_sub h]; ring
    rw [← hc]
    exact_mod_cast this
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : n < k + 1)]
    simp

/-- t(N, j) j^3 = N^2 (N - j) K(N, j - 1) with K(N, x) = C(N-1, x)^2 C(N+x, x). -/
theorem t_id (N j : ℕ) (hN : 0 < N) (hj : 0 < j) :
    ((N.choose j * (N - 1).choose j * (N + j - 1).choose j : ℕ) : ℤ) * (j : ℤ) ^ 3 =
      (N : ℤ) ^ 2 * ((N : ℤ) - j) *
        ((((N - 1).choose (j - 1)) ^ 2 * (N + (j - 1)).choose (j - 1) : ℕ) : ℤ) := by
  have a := Nat.add_one_mul_choose_eq (N - 1) (j - 1)
  rw [show N - 1 + 1 = N by omega, show j - 1 + 1 = j by omega] at a
  have a' : (N : ℤ) * (((N - 1).choose (j - 1) : ℕ) : ℤ) = ((N.choose j : ℕ) : ℤ) * (j : ℤ) := by
    exact_mod_cast a
  have b := ch_succ_int (N - 1) (j - 1)
  rw [show j - 1 + 1 = j by omega] at b
  have hj1 : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by rw [Nat.cast_sub hj]; simp
  have hN1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by rw [Nat.cast_sub hN]; simp
  rw [hj1, hN1] at b
  have c := Nat.choose_succ_right_eq (N + j - 1) (j - 1)
  rw [show j - 1 + 1 = j by omega, show N + j - 1 - (j - 1) = N by omega,
    show N + j - 1 = N + (j - 1) by omega] at c
  have c' : (((N + (j - 1)).choose j : ℕ) : ℤ) * (j : ℤ) =
      (((N + (j - 1)).choose (j - 1) : ℕ) : ℤ) * (N : ℤ) := by exact_mod_cast c
  rw [show N + j - 1 = N + (j - 1) by omega]
  push_cast
  set A := (((N - 1).choose (j - 1) : ℕ) : ℤ)
  set B := (((N + (j - 1)).choose (j - 1) : ℕ) : ℤ)
  linear_combination (((N - 1).choose j : ℤ) * (j : ℤ) * (((N + (j - 1)).choose j : ℤ) * (j : ℤ))) * (-a')
    + ((N : ℤ) * A * (((N + (j - 1)).choose j : ℤ) * (j : ℤ))) * b
    + ((N : ℤ) * A * (A * ((N : ℤ) - j))) * c'

/-- K(pM', x) = K(M', x / p) mod p^t when p^t divides p M'. -/
theorem K_rec (p M' t x : ℕ) (hp : p.Prime) (hM : 0 < M') (ht : p ^ t ∣ p * M') :
    (p : ℤ) ^ t ∣ ((((p * M' - 1).choose x) ^ 2 * (p * M' + x).choose x : ℕ) : ℤ) -
      ((((M' - 1).choose (x / p)) ^ 2 * (M' + x / p).choose (x / p) : ℕ) : ℤ) := by
  have ha := choose_sub_id p M' hM hp.pos x
  have hb := choose_add_id p M' x
  rw [show (p : ℤ) ^ t = ((p ^ t : ℕ) : ℤ) by push_cast; ring, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hN : ((p : ZMod (p ^ t)) * (M' : ZMod (p ^ t))) = 0 := by
    have := (ZMod.natCast_eq_zero_iff (p * M') (p ^ t)).2 ht
    push_cast at this; exact this
  have ha2 := congrArg (Int.cast : ℤ → ZMod (p ^ t)) ha
  have hb2 := congrArg (Int.cast : ℤ → ZMod (p ^ t)) hb
  push_cast at ha2 hb2
  rw [hN] at ha2 hb2
  simp only [zero_sub, zero_add] at ha2 hb2
  have hQ : (∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i), (-((i : ℕ) : ZMod (p ^ t)))) ^ 2 =
      (∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ t))) ^ 2 := by
    rw [← prod_pow, ← prod_pow]
    apply prod_congr rfl
    intro i _; ring
  have hu := isUnit_F p t (x + 1) hp
  set P := ∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ t))
  set Q := ∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i), (-((i : ℕ) : ZMod (p ^ t)))
  push_cast
  have : ((((p * M' - 1).choose x : ℕ) : ZMod (p ^ t)) ^ 2 * (((p * M' + x).choose x : ℕ) : ZMod (p ^ t))
      - (((M' - 1).choose (x / p) : ℕ) : ZMod (p ^ t)) ^ 2 * (((M' + x / p).choose (x / p) : ℕ) : ZMod (p ^ t)))
      * P ^ 3 = 0 := by
    linear_combination ((((p * M' - 1).choose x : ℕ) : ZMod (p ^ t)) * P
        * (((p * M' + x).choose x : ℕ) : ZMod (p ^ t)) * P
        + (((M' - 1).choose (x / p) : ℕ) : ZMod (p ^ t)) * Q * (((p * M' + x).choose x : ℕ) : ZMod (p ^ t)) * P) * ha2
      + ((((M' - 1).choose (x / p) : ℕ) : ZMod (p ^ t)) * Q) ^ 2 * hb2
      + (((M' - 1).choose (x / p) : ℕ) : ZMod (p ^ t)) ^ 2 * (((M' + x / p).choose (x / p) : ℕ) : ZMod (p ^ t)) * P * hQ
  exact ((hu.pow 3).mul_left_eq_zero).1 this

theorem pow_self_zero (p s : ℕ) : (p : ZMod (p ^ s)) ^ s = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

theorem tele_base (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (G : ℕ → ZMod (p ^ s)) :
    ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * G (j / p ^ s) = 0 := by
  rw [sum_mul_blocks]
  apply sum_eq_zero
  intro l _
  have hpos : 0 < p ^ s := pow_pos hp.pos s
  have e : ∀ a ∈ range (p ^ s), (p ^ s * l + a) / p ^ s = l := by
    intro a ha
    rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt (mem_range.1 ha), add_zero]
  rw [sum_congr rfl (fun a ha => by rw [e a ha]), ← sum_mul]
  obtain ⟨y, hy⟩ := blk p s s (p ^ s * l) 1 hp h5 le_rfl (dvd_mul_right _ _)
  rw [mul_one] at hy
  rw [hy, pow_self_zero, zero_mul, zero_mul]

theorem tele_step (p s m u : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hu : u + 1 ≤ s)
    (K : ℕ → ℕ → ZMod (p ^ s))
    (hK : ∀ l, ∃ z, K (m * p ^ (u + 1)) l - K (m * p ^ u) (l / p) = (p : ZMod (p ^ s)) ^ (u + 1) * z) :
    ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ (u + 1)) (j / p ^ (s - (u + 1))) =
    ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ u) (j / p ^ (s - u)) := by
  rw [← sub_eq_zero, ← sum_sub_distrib]
  have hN : p ^ s * m = p ^ (s - (u + 1)) * (m * p ^ (u + 1)) := by
    rw [mul_comm m, ← mul_assoc, ← pow_add, show s - (u + 1) + (u + 1) = s by omega]
  rw [hN, sum_mul_blocks]
  apply sum_eq_zero
  intro l _
  have hpos : 0 < p ^ (s - (u + 1)) := pow_pos hp.pos _
  have e1 : ∀ a ∈ range (p ^ (s - (u + 1))), (p ^ (s - (u + 1)) * l + a) / p ^ (s - (u + 1)) = l := by
    intro a ha
    rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt (mem_range.1 ha), add_zero]
  have e2 : ∀ a ∈ range (p ^ (s - (u + 1))), (p ^ (s - (u + 1)) * l + a) / p ^ (s - u) = l / p := by
    intro a ha
    rw [show s - u = s - (u + 1) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul, e1 a ha]
  rw [sum_congr rfl (fun a ha => by rw [← mul_sub, e1 a ha, e2 a ha]), ← sum_mul]
  obtain ⟨z, hz⟩ := hK l
  obtain ⟨y, hy⟩ := blk p s (s - (u + 1)) (p ^ (s - (u + 1)) * l) 1 hp h5 (by omega) (dvd_mul_right _ _)
  rw [mul_one] at hy
  rw [hy, hz]
  calc (p : ZMod (p ^ s)) ^ (s - (u + 1)) * y * ((p : ZMod (p ^ s)) ^ (u + 1) * z)
      = (p : ZMod (p ^ s)) ^ (s - (u + 1) + (u + 1)) * (y * z) := by rw [pow_add]; ring
    _ = 0 := by rw [show s - (u + 1) + (u + 1) = s by omega, pow_self_zero, zero_mul]

theorem telescope (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (K : ℕ → ℕ → ZMod (p ^ s))
    (hK : ∀ u, u + 1 ≤ s → ∀ l, ∃ z,
      K (m * p ^ (u + 1)) l - K (m * p ^ u) (l / p) = (p : ZMod (p ^ s)) ^ (u + 1) * z) :
    ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ s) j = 0 := by
  have key : ∀ t, t ≤ s → ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ t) (j / p ^ (s - t)) = 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [pow_zero, mul_one, Nat.sub_zero]
      exact tele_base p s m hp h5 (K m)
    | succ u ih =>
      intro hu
      rw [tele_step p s m u hp h5 hu K (hK u hu)]
      exact ih (by omega)
  have := key s le_rfl
  simpa using this

theorem pred_div_of_not_dvd (p j : ℕ) (hp : 0 < p) (hj : ¬ p ∣ j) : (j - 1) / p = j / p := by
  have h1 : j % p ≠ 0 := fun h => hj (Nat.dvd_of_mod_eq_zero h)
  have h2 : j % p < p := Nat.mod_lt j hp
  have e : j - 1 = p * (j / p) + (j % p - 1) := by
    have := Nat.div_add_mod j p
    generalize p * (j / p) = a at this ⊢
    generalize j % p = b at this h1 ⊢
    omega
  rw [e, Nat.mul_add_div hp, Nat.div_eq_of_lt (show j % p - 1 < p by omega), add_zero]

/-- K(N, x) = K(N/p, x/p) in ZMod (p^t) when p^t divides N = p M'. -/
theorem K_rec_z (p M' t x E : ℕ) (hp : p.Prime) (hM : 0 < M') (ht : p ^ t ∣ p * M') :
    ∃ z : ZMod (p ^ E),
      ((((p * M' - 1).choose x) ^ 2 * (p * M' + x).choose x : ℕ) : ZMod (p ^ E)) =
        ((((M' - 1).choose (x / p)) ^ 2 * (M' + x / p).choose (x / p) : ℕ) : ZMod (p ^ E)) +
          (p : ZMod (p ^ E)) ^ t * z := by
  obtain ⟨z, hz⟩ := K_rec p M' t x hp hM ht
  refine ⟨(z : ZMod (p ^ E)), ?_⟩
  have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ E)) hz
  push_cast at h2 ⊢
  linear_combination h2

/-- The sum over j not divisible by p, mod p^s, of K(N, j)/j^2 vanishes (N = m p^s). -/
theorem X_zero (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hm : 0 < m) :
    ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) : ZMod (p ^ s)) = 0 := by
  set K : ℕ → ℕ → ZMod (p ^ s) := fun n x => ((((n - 1).choose x) ^ 2 * (n + x).choose x : ℕ) : ZMod (p ^ s))
    with hKdef
  have hN : m * p ^ s = p * (m * p ^ (s - 1)) := by
    rw [mul_left_comm, ← pow_succ', show s - 1 + 1 = s by omega]
  have hM' : 0 < m * p ^ (s - 1) := Nat.mul_pos hm (pow_pos hp.pos _)
  have hsN : p ^ s ∣ p * (m * p ^ (s - 1)) := by rw [← hN]; exact dvd_mul_left _ _
  -- shift K(N, j - 1) to K(N, j)
  have hshift : ∀ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) : ZMod (p ^ s)) =
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ s) j := by
    intro j hj
    rw [mem_filter] at hj
    rw [if_pos hj.2]
    congr 1
    simp only [hKdef]
    obtain ⟨z1, h1⟩ := K_rec_z p (m * p ^ (s - 1)) s (j - 1) s hp hM' hsN
    obtain ⟨z2, h2⟩ := K_rec_z p (m * p ^ (s - 1)) s j s hp hM' hsN
    rw [← hN, pred_div_of_not_dvd p j hp.pos hj.2] at h1
    rw [← hN] at h2
    rw [h1, h2, pow_self_zero, zero_mul, zero_mul]
  rw [sum_congr rfl hshift]
  rw [sum_filter_of_ne (fun x _ hx => by
    by_contra hc
    exact hx (by rw [if_neg (not_not.2 hc), zero_mul]))]
  rw [sum_range_succ, if_neg (not_not.2 (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m)),
    zero_mul, add_zero]
  rw [show range (m * p ^ s) = range (p ^ s * m) by rw [mul_comm]]
  apply telescope p s m hp h5 K
  intro u hu l
  obtain ⟨z, hz⟩ := K_rec_z p (m * p ^ u) (u + 1) l s hp (Nat.mul_pos hm (pow_pos hp.pos _))
    (by rw [mul_left_comm, ← pow_succ']; exact dvd_mul_left _ _)
  refine ⟨z, ?_⟩
  simp only [hKdef]
  rw [show m * p ^ (u + 1) = p * (m * p ^ u) by rw [mul_left_comm, ← pow_succ'], hz]
  ring

theorem G0 (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hm : 0 < m) :
    (p : ℤ) ^ (3 * s) ∣ ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      (((m * p ^ s).choose j * (m * p ^ s - 1).choose j * (m * p ^ s + j - 1).choose j : ℕ) : ℤ) := by
  have hN0 : 0 < m * p ^ s := Nat.mul_pos hm (pow_pos hp.pos _)
  rw [show (p : ℤ) ^ (3 * s) = ((p ^ (3 * s) : ℕ) : ℤ) by push_cast; rfl,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum]
  simp only [Int.cast_natCast]
  set X : ZMod (p ^ (3 * s)) := ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      (((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s))) with hXdef
  have hX : ZMod.castHom (pow_dvd_pow p (by omega : s ≤ 3 * s)) (ZMod (p ^ s)) X = 0 := by
    rw [hXdef, map_sum]
    rw [← X_zero p s m hp h5 hs hm]
    apply sum_congr rfl
    intro j hj
    rw [mem_filter] at hj
    rw [map_mul, map_pow, cast_inv p (3 * s) s j hp (by omega) hj.2, map_natCast]
  obtain ⟨y, hy⟩ := ker_mul p (3 * s) s hp (by omega) X hX
  have hNz : ((m * p ^ s : ℕ) : ZMod (p ^ (3 * s))) = (m : ZMod (p ^ (3 * s))) * (p : ZMod (p ^ (3 * s))) ^ s := by
    push_cast; ring
  have hterm : ∀ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      ((((m * p ^ s).choose j * (m * p ^ s - 1).choose j * (m * p ^ s + j - 1).choose j : ℕ)) :
        ZMod (p ^ (3 * s))) =
      -((m * p ^ s : ℕ) : ZMod (p ^ (3 * s))) ^ 2 * ((((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s)))) +
      ((m * p ^ s : ℕ) : ZMod (p ^ (3 * s))) ^ 3 * ((((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 3 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s)))) := by
    intro j hj
    rw [mem_filter] at hj
    have hj0 : 0 < j := Nat.pos_of_ne_zero (fun h => hj.2 (h ▸ dvd_zero p))
    have h := congrArg (Int.cast : ℤ → ZMod (p ^ (3 * s))) (t_id (m * p ^ s) j hN0 hj0)
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_sub] at h
    have hu : ((j : ℕ) : ZMod (p ^ (3 * s))) * ((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹ = 1 :=
      ZMod.coe_mul_inv_eq_one j (coprime_of_not_dvd hp hj.2 _)
    set T := ((((m * p ^ s).choose j * (m * p ^ s - 1).choose j * (m * p ^ s + j - 1).choose j : ℕ)) :
        ZMod (p ^ (3 * s)))
    set Kc := ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s)))
    set Nz := ((m * p ^ s : ℕ) : ZMod (p ^ (3 * s)))
    set J := ((j : ℕ) : ZMod (p ^ (3 * s)))
    linear_combination (-T * ((J * J⁻¹) ^ 2 + J * J⁻¹ + 1) - Nz ^ 2 * Kc * (J⁻¹) ^ 2) * hu + (J⁻¹) ^ 3 * h
  rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, ← mul_sum, ← hXdef, hy, hNz]
  have h0 : (p : ZMod (p ^ (3 * s))) ^ (3 * s) = 0 := pow_self_zero p (3 * s)
  calc -((m : ZMod (p ^ (3 * s))) * (p : ZMod (p ^ (3 * s))) ^ s) ^ 2 * ((p : ZMod (p ^ (3 * s))) ^ s * y) +
      ((m : ZMod (p ^ (3 * s))) * (p : ZMod (p ^ (3 * s))) ^ s) ^ 3 *
        ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j), ((((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 3 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s))))
      = (p : ZMod (p ^ (3 * s))) ^ (3 * s) * (-(m : ZMod (p ^ (3 * s))) ^ 2 * y +
        (m : ZMod (p ^ (3 * s))) ^ 3 *
        ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j), ((((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 3 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s))))) := by ring
    _ = 0 := by rw [h0, zero_mul]

/-- The seed congruence mod p^(3s) for every prime p at least 5. -/
theorem seed_strong (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hm : 0 < m) :
    (p : ℤ) ^ (3 * s) ∣
      ((∑ j ∈ range (m * p ^ s + 1),
          (m * p ^ s).choose j * (m * p ^ s - 1).choose j * (m * p ^ s + j - 1).choose j : ℕ) : ℤ) -
      ((∑ j ∈ range (m * p ^ (s - 1) + 1),
          (m * p ^ (s - 1)).choose j * (m * p ^ (s - 1) - 1).choose j * (m * p ^ (s - 1) + j - 1).choose j
          : ℕ) : ℤ) := by
  have hG := G0 p s m hp h5 hs hm
  set M := m * p ^ (s - 1) with hMdef
  have hM : 0 < M := Nat.mul_pos hm (pow_pos hp.pos _)
  have hN : m * p ^ s = p * M := by
    rw [hMdef, mul_left_comm, ← pow_succ', show s - 1 + 1 = s by omega]
  rw [hN] at hG ⊢
  rw [Nat.cast_sum, Nat.cast_sum,
    split_sum p M hp.pos (fun j => (((p * M).choose j * (p * M - 1).choose j * (p * M + j - 1).choose j : ℕ) : ℤ))]
  rw [show ∀ a b c : ℤ, a + b - c = (a - c) + b by intros; ring, ← sum_sub_distrib]
  refine dvd_add (dvd_sum fun k _ => ?_) hG
  exact partA p s M k hp h5 hs hM (dvd_mul_left _ _)

/-- The full seed congruence: mod p^(3s) for p at least 7, mod p^s for every prime. -/
theorem seed_full : ∀ p : ℕ, p.Prime → ∀ m s : ℕ, 0 < m → 0 < s →
    (p : ℤ) ^ (if 7 ≤ p then 3 * s else s) ∣
      ((∑ j ∈ range (m * p ^ s + 1),
          (m * p ^ s).choose j * (m * p ^ s - 1).choose j * (m * p ^ s + j - 1).choose j : ℕ) : ℤ) -
      ((∑ j ∈ range (m * p ^ (s - 1) + 1),
          (m * p ^ (s - 1)).choose j * (m * p ^ (s - 1) - 1).choose j * (m * p ^ (s - 1) + j - 1).choose j
          : ℕ) : ℤ) := by
  intro p hp m s hm hs
  split_ifs with h7
  · exact seed_strong p s m hp (by omega) hs hm
  · have hM : 0 < m * p ^ (s - 1) := Nat.mul_pos hm (pow_pos hp.pos _)
    have hN : m * p ^ s = p * (m * p ^ (s - 1)) := by
      rw [mul_left_comm, ← pow_succ', show s - 1 + 1 = s by omega]
    have := seed_modE p (m * p ^ (s - 1)) s hp hM (by rw [← hN]; exact dvd_mul_left _ _)
    rw [← hN] at this
    push_cast at this
    exact_mod_cast this

end OMA.SisterSeed

/- Exchange the two profiles, cancelling the signs pointwise.
Only the companion seed occurs in this boundary calculation. -/
namespace A726Root
open A726Transfer A726Block A726State Finset
noncomputable section
variable {p : ℕ}

theorem companion_strong (hp : p.Prime) (h7 : 7 ≤ p) (m s : ℕ) (hm : 0 < m) (hs : 0 < s) :
    ∃ w : ℤ, companion (m*p^s)-companion (m*p^(s-1)) = (p:ℚ)^(3*s)*w := by
  have E := OMA.SisterSeed.seed_full p hp m s hm hs
  rw [if_pos h7] at E
  obtain ⟨w,hw⟩ := E
  refine ⟨w,?_⟩
  have h := congrArg (Int.cast : ℤ → ℚ) hw
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,Int.cast_mul,Int.cast_pow,Int.cast_natCast] at h
  exact h

theorem green_seed (hp : p.Prime) (h7 : 7 ≤ p) (t : ℕ) :
    ∃ m : ℤ, A726Green.c (p*p^t)-A726Green.c (p^t) = ((p:ℚ)*(↑(p^t:ℕ):ℚ))^3*m := by
  obtain ⟨w,hw⟩ := companion_strong hp h7 1 (t+1) (by decide) (by omega)
  rw [one_mul,one_mul,Nat.add_sub_cancel,Nat.mul_comm 3,pow_mul,
    companion_eq (pow_pos hp.pos _),companion_eq (pow_pos hp.pos _),
    pow_succ' p t,pow_succ' (p:ℚ) t] at hw
  exact ⟨w,by rw [Nat.cast_pow]; exact hw⟩

def front (hp : p.Prime) : Profile (loc hp) :=
  fun i => (-1:loc hp)^i • specialB hp i
def back (hp : p.Prime) (n : ℕ) : Profile (loc hp) :=
  fun i => (-((-1:loc hp)^i)) • specialF hp n i

theorem exchanged (hp : p.Prime) (h7 : 7 ≤ p) (t : ℕ) :
    (p:loc hp)^(t+1) ∣ pair p (t+1) (front hp) (back hp (p^t)) := by
  have e : pair p (t+1) (front hp) (back hp (p^t)) =
      -pair p (t+1) (specialF hp (p^t)) (specialB hp) := by
    unfold pair
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [front,back,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    have h : ((-1:loc hp)^i)^2=1 := by rw [← pow_mul,mul_comm,pow_mul]; simp
    linear_combination -((specialF hp (p^t) i).1*(specialB hp i).2+
      (specialF hp (p^t) i).2*(specialB hp i).1)*h
  rw [e,dvd_neg]
  exact A726Green.anchor hp h7 t _ _ (special_match hp h7 t) (green_seed hp h7 t)

end
end A726Root

/- Adapted from accepted proofs/oeis-a362729.R1.H3.R1.H1.lean
by adammcarter (PR 224581), sharing the seed lemmas of PR 221414.
The definition c is identical to A108628. The unused lower bound
3 ≤ p is dropped in seed_full to include the weak congruence at 2.
Common lemmas through X_zero are shared with SisterSeed. -/

/-!
Step oeis-a362729.R1.H3.R1.H1: the seed congruence for A108628.

This step restates step oeis-a362729.R1.H1 word for word; the proof below is the same as
our proof of oeis-a362729.R1.H1 (PR 221416), only the target name changes.

Let c(n) = Sum_k C(n,k) C(n+1,k) C(n+k+1,k) (OEIS A108628). Proved here, with no hypotheses:
for every prime p and all m, s >= 1,
  c(m p^s - 1) = c(m p^(s-1) - 1) mod p^(3s) when p >= 5 (so in particular for p >= 7),
  and mod p^s for every prime p.

Proof outline (N = m p^s = p M).
0. An exact identity (telescoping, certificate C(N-1,k-1)^2 C(N+k-1,k-1)):
     c(N-1) = Sum_k v(N,k),  v(N,k) = C(N,k)^2 C(N+k-1,N)
   (this agrees with the OEIS formula a(n) = (2 A005258(n+1) - A005258(n))/5; checked numerically).
1. Split the sum by whether p divides k.
2. Terms k = p k': the exact product identity v(pM, pk') F^3 = v(M, k') Q^2 R with F, Q, R the
   products over i < pk', p not dividing i, of i, pM - i, pM + i. Then Q^2 R = F^3 mod p^(s + 2a)
   with a = min(v_p(k') + 1, s) (reflection i -> pk' - i and the vanishing of block sums of 1/i^2),
   and C(M, k')^2 carries the missing p^(2(s - a)).
3. Terms k prime to p: v(N,k) k^2 = N^2 K(N, k-1) with K(N,x) = C(N-1,x)^2 C(N+x,x), so this part
   is N^2 Sum K(N,k-1)/k^2, and that sum vanishes mod p^s (telescope over the levels m p^t).
4. Mod p^s for every prime: the same identities read mod p^E with p^E dividing N.
Credits: the lemmas of steps 1-3 (block products, block sums, telescope, the K-sum) are copied from
our proof of the sister step oeis-a362726.R1.H1 (seed congruence for A208675), which adapted the
Jacobsthal-style lemmas of our oeis-a357506 steps. Supercongruences of this Coster/Beukers type
are known for related Apery-like sequences (for example Straub, Algebra and Number Theory 8, 2014,
for multivariate Apery numbers); whether a published result covers A108628 itself was not checked.
The argument here is self-contained and elementary.
-/

namespace OMA.Seed729

open Finset

open OMA.SisterSeed hiding term_modE partA G0 seed_strong seed_modE seed_full

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.H3.R1.H3.R1.lean#L4407-L4411 (via LTS Wiki)
theorem pk_pred_div (p k : ℕ) (hp : 0 < p) (hk : 0 < k) : (p * k - 1) / p = k - 1 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [show p * (k' + 1) - 1 = p * k' + (p - 1) by rw [mul_add, mul_one]; omega,
    Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega : p - 1 < p)]
  simp

/-- C(pM, pk) F = C(M, k) Q for k >= 1 (F, Q: products over i < pk prime to p of i, pM - i). -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.H3.R1.H3.R1.lean#L4414-L4435 (via LTS Wiki)
theorem cq_id (p M k : ℕ) (hp : 0 < p) (hM : 0 < M) (hk : 0 < k) :
    (((p * M).choose (p * k) : ℕ) : ℤ) * ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), (i : ℤ) =
      ((M.choose k : ℕ) : ℤ) * ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ)) := by
  have hpk : 0 < p * k := Nat.mul_pos hp hk
  have hpM : 0 < p * M := Nat.mul_pos hp hM
  have ha := choose_sub_id p M hM hp (p * k - 1)
  rw [show p * k - 1 + 1 = p * k by omega, pk_pred_div p k hp hk] at ha
  set F := ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), (i : ℤ)
  set Q := ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ))
  have e1 := Nat.add_one_mul_choose_eq (p * M - 1) (p * k - 1)
  rw [show p * M - 1 + 1 = p * M by omega, show p * k - 1 + 1 = p * k by omega] at e1
  have e2 := Nat.add_one_mul_choose_eq (M - 1) (k - 1)
  rw [show M - 1 + 1 = M by omega, show k - 1 + 1 = k by omega] at e2
  have e1' : ((p : ℤ) * M) * (((p * M - 1).choose (p * k - 1) : ℕ) : ℤ) =
      (((p * M).choose (p * k) : ℕ) : ℤ) * ((p : ℤ) * k) := by exact_mod_cast e1
  have e2' : (M : ℤ) * (((M - 1).choose (k - 1) : ℕ) : ℤ) = ((M.choose k : ℕ) : ℤ) * (k : ℤ) := by
    exact_mod_cast e2
  have hne : (p : ℤ) * k ≠ 0 := by
    have : (0 : ℤ) < p * k := by exact_mod_cast hpk
    omega
  apply mul_right_cancel₀ hne
  linear_combination (-F) * e1' + ((p : ℤ) * Q) * e2' + ((p : ℤ) * M) * ha

/-- C(pM + pk - 1, pk - 1) F = C(M + k - 1, k - 1) R for k >= 1 (R: product of pM + i). -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.H3.R1.H3.R1.lean#L4438-L4446 (via LTS Wiki)
theorem cr_id (p M k : ℕ) (hp : 0 < p) (hk : 0 < k) :
    (((p * M + (p * k - 1)).choose (p * k - 1) : ℕ) : ℤ) *
        ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), (i : ℤ) =
      (((M + (k - 1)).choose (k - 1) : ℕ) : ℤ) *
        ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ)) := by
  have hpk : 0 < p * k := Nat.mul_pos hp hk
  have hb := choose_add_id p M (p * k - 1)
  rw [show p * k - 1 + 1 = p * k by omega, pk_pred_div p k hp hk] at hb
  exact hb

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.H3.R1.H3.R1.lean#L4448-L4449 (via LTS Wiki)
theorem choose_shift (N k : ℕ) (hk : 0 < k) : (N + k - 1).choose N = (N + (k - 1)).choose (k - 1) := by
  rw [show N + k - 1 = N + (k - 1) by omega, Nat.choose_symm_add]

/-- The exact termwise identity: v(pM, pk) F^3 = v(M, k) Q^2 R for k >= 1. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.H3.R1.H3.R1.lean#L4452-L4468 (via LTS Wiki)
theorem v_term_id (p M k : ℕ) (hp : 0 < p) (hM : 0 < M) (hk : 0 < k) :
    ((((p * M).choose (p * k)) ^ 2 * (p * M + p * k - 1).choose (p * M) : ℕ) : ℤ) *
        (∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), (i : ℤ)) ^ 3 =
      (((M.choose k) ^ 2 * (M + k - 1).choose M : ℕ) : ℤ) *
        (∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ))) ^ 2 *
        ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ)) := by
  have hpk : 0 < p * k := Nat.mul_pos hp hk
  have hc := cq_id p M k hp hM hk
  have hd := cr_id p M k hp hk
  rw [choose_shift (p * M) (p * k) hpk, choose_shift M k hk]
  set F := ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), (i : ℤ)
  set Q := ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ))
  set R := ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ))
  push_cast
  linear_combination ((((p * M).choose (p * k) : ℕ) : ℤ) * F + ((M.choose k : ℕ) : ℤ) * Q) *
      (((p * M + (p * k - 1)).choose (p * k - 1) : ℕ) : ℤ) * F * hc
    + ((M.choose k : ℕ) : ℤ) ^ 2 * Q ^ 2 * hd

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.H3.R1.H3.R1.lean#L4470-L4471 (via LTS Wiki)
theorem v_zero (N : ℕ) (hN : 0 < N) : (N.choose 0) ^ 2 * (N + 0 - 1).choose N = 0 := by
  rw [Nat.choose_eq_zero_of_lt (by omega : N + 0 - 1 < N), mul_zero]

/-- The terms k = p k' at level 3s (p >= 5). -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.H3.R1.H3.R1.lean#L4474-L4554 (via LTS Wiki)
theorem partA (p s M k : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hM : 0 < M)
    (hMs : p ^ (s - 1) ∣ M) :
    (p : ℤ) ^ (3 * s) ∣
      ((((p * M).choose (p * k)) ^ 2 * (p * M + p * k - 1).choose (p * M) : ℕ) : ℤ) -
        (((M.choose k) ^ 2 * (M + k - 1).choose M : ℕ) : ℤ) := by
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0
    rw [mul_zero, v_zero (p * M) (Nat.mul_pos hp.pos hM), v_zero M hM]
    simp
  obtain ⟨a, k', hk', hkk⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk0.ne' p hp.one_lt.ne'
  set σ := min (a + 1) s with hσ
  have hσ1 : 1 ≤ σ := by omega
  have hσs : σ ≤ s := by omega
  have hid := v_term_id p M k hp.pos hM hk0
  have hpk : p * k = p ^ σ * (p ^ (a + 1 - σ) * k') := by
    rw [hkk, ← mul_assoc (p ^ σ), ← pow_add, show σ + (a + 1 - σ) = a + 1 by omega, pow_succ]; ring
  rw [hpk] at hid
  set U := (range (p ^ σ * (p ^ (a + 1 - σ) * k'))).filter (fun i => ¬ p ∣ i) with hU
  set F := ∏ i ∈ U, (i : ℤ) with hF
  set Q := ∏ i ∈ U, ((p : ℤ) * M - (i : ℤ)) with hQ
  set R := ∏ i ∈ U, ((p : ℤ) * M + (i : ℤ)) with hR
  set Q' := ∏ i ∈ U, (-((p : ℤ) * M) + (i : ℤ)) with hQ'
  have hQQ : Q ^ 2 = Q' ^ 2 := by
    rw [hQ, hQ', ← prod_pow, ← prod_pow]
    apply prod_congr rfl
    intro i _; ring
  have hpsN : (p : ℤ) ^ s ∣ (p : ℤ) * M := by
    obtain ⟨d, hd⟩ := hMs
    refine ⟨d, ?_⟩
    rw [hd]; push_cast
    rw [← mul_assoc, ← pow_succ', show s - 1 + 1 = s by omega]
  have hpσN : (p : ℤ) ^ σ ∣ (p : ℤ) * M := (pow_dvd_pow (p : ℤ) hσs).trans hpsN
  have hpσY : (p : ℤ) ^ σ ∣ (((p ^ σ * (p ^ (a + 1 - σ) * k')) : ℕ) : ℤ) := by
    push_cast; exact dvd_mul_right _ _
  have hpX : (p : ℤ) ∣ (p : ℤ) * M := dvd_mul_right _ _
  have hR' := core_gen p (s + 2 * σ) (s + σ) σ (p ^ (a + 1 - σ) * k') hp h5 ((p : ℤ) * M) hpX
    hσ1 (by omega) (by omega) (by omega)
    (by rw [pow_add]; exact mul_dvd_mul hpsN (dvd_add hpσN hpσY))
  have hQ'' := core_gen p (s + 2 * σ) (s + σ) σ (p ^ (a + 1 - σ) * k') hp h5 (-((p : ℤ) * M))
    ((dvd_neg).2 hpX) hσ1 (by omega) (by omega) (by omega)
    (by rw [pow_add]; exact mul_dvd_mul ((dvd_neg).2 hpsN) (dvd_add ((dvd_neg).2 hpσN) hpσY))
  rw [← hU, ← hF] at hR' hQ''
  rw [← hR] at hR'
  rw [← hQ'] at hQ''
  have hmain : (p : ℤ) ^ (s + 2 * σ) ∣ Q ^ 2 * R - F ^ 3 := by
    have : Q ^ 2 * R - F ^ 3 = (Q' - F) * ((Q' + F) * R) + F ^ 2 * (R - F) := by rw [hQQ]; ring
    rw [this]
    exact dvd_add (Dvd.dvd.mul_right hQ'' _) (Dvd.dvd.mul_left hR' _)
  -- the factor p^(2(s - σ)) of v(M, k), from C(M, k)^2
  have htM : (p : ℤ) ^ (2 * (s - σ)) ∣ (((M.choose k) ^ 2 * (M + k - 1).choose M : ℕ) : ℤ) := by
    rcases eq_or_lt_of_le hσs with heq | hlt
    · rw [heq, Nat.sub_self, mul_zero, pow_zero]; exact one_dvd _
    have hsplit : s - 1 = a + (s - σ) := by omega
    have hMs' : p ^ (a + (s - σ)) ∣ M := hsplit ▸ hMs
    have h1 : p ^ (s - σ) ∣ M.choose k := by
      have e := Nat.add_one_mul_choose_eq (M - 1) (k - 1)
      rw [show M - 1 + 1 = M by omega, show k - 1 + 1 = k by omega] at e
      refine pow_dvd_of_mul (a := a) (k' := k') hp ?_ hk'
      rw [← hkk, ← e]
      exact Dvd.dvd.mul_right hMs' _
    have h3 : p ^ (2 * (s - σ)) ∣ (M.choose k) ^ 2 * (M + k - 1).choose M := by
      rw [mul_comm 2 (s - σ), pow_mul]
      exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd h1 2) _
    exact_mod_cast Int.natCast_dvd_natCast.2 h3
  have htot : (p : ℤ) ^ (3 * s) ∣
      (((((p * M).choose (p * k)) ^ 2 * (p * M + p * k - 1).choose (p * M) : ℕ) : ℤ) -
        (((M.choose k) ^ 2 * (M + k - 1).choose M : ℕ) : ℤ)) * F ^ 3 := by
    rw [show 3 * s = 2 * (s - σ) + (s + 2 * σ) by omega, pow_add]
    rw [hpk]
    have : (((((p * M).choose (p ^ σ * (p ^ (a + 1 - σ) * k'))) ^ 2 *
          (p * M + p ^ σ * (p ^ (a + 1 - σ) * k') - 1).choose (p * M) : ℕ) : ℤ) -
        (((M.choose k) ^ 2 * (M + k - 1).choose M : ℕ) : ℤ)) * F ^ 3 =
        (((M.choose k) ^ 2 * (M + k - 1).choose M : ℕ) : ℤ) * (Q ^ 2 * R - F ^ 3) := by
      rw [sub_mul, hid]; ring
    rw [this]
    exact mul_dvd_mul htM hmain
  have hcop : IsCoprime (F ^ 3) ((p : ℤ) ^ (3 * s)) := by
    have := int_coprime_F p (3 * s) (p ^ σ * (p ^ (a + 1 - σ) * k')) hp
    rw [← hU, ← hF] at this
    exact this.pow_left
  exact hcop.symm.dvd_of_dvd_mul_right htot

/-- The terms k = p k' mod p^E whenever p^E divides p M (any prime). -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.H3.R1.H3.R1.lean#L4557-L4589 (via LTS Wiki)
theorem term_modE (p M k E : ℕ) (hp : p.Prime) (hM : 0 < M) (hE : p ^ E ∣ p * M) :
    ((p ^ E : ℕ) : ℤ) ∣
      ((((p * M).choose (p * k)) ^ 2 * (p * M + p * k - 1).choose (p * M) : ℕ) : ℤ) -
        (((M.choose k) ^ 2 * (M + k - 1).choose M : ℕ) : ℤ) := by
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0
    rw [mul_zero, v_zero (p * M) (Nat.mul_pos hp.pos hM), v_zero M hM]
    simp
  have hid := v_term_id p M k hp.pos hM hk0
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hN : ((p : ZMod (p ^ E)) * (M : ZMod (p ^ E))) = 0 := by
    have := (ZMod.natCast_eq_zero_iff (p * M) (p ^ E)).2 hE
    push_cast at this; exact this
  have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ E)) hid
  push_cast at h2
  rw [hN] at h2
  simp only [zero_sub, zero_add] at h2
  have hQ : (∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), (-((i : ℕ) : ZMod (p ^ E)))) ^ 2 =
      (∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ E))) ^ 2 := by
    rw [← prod_pow, ← prod_pow]
    apply prod_congr rfl
    intro i _
    ring
  rw [hQ] at h2
  have hu := isUnit_F p E (p * k) hp
  set F := ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ E))
  have hu3 : IsUnit (F ^ 3) := hu.pow 3
  push_cast
  have : ((((p * M).choose (p * k) : ℕ) : ZMod (p ^ E)) ^ 2 *
        (((p * M + p * k - 1).choose (p * M) : ℕ) : ZMod (p ^ E))
      - ((M.choose k : ℕ) : ZMod (p ^ E)) ^ 2 * (((M + k - 1).choose M : ℕ) : ZMod (p ^ E))) * F ^ 3 = 0 := by
    linear_combination h2
  exact (hu3.mul_left_eq_zero).1 this

/-- v(N, j) j^2 = N^2 K(N, j - 1). -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.H3.R1.H3.R1.lean#L4592-L4606 (via LTS Wiki)
theorem v_id (N j : ℕ) (hj : 0 < j) :
    (((N.choose j) ^ 2 * (N + j - 1).choose N : ℕ) : ℤ) * (j : ℤ) ^ 2 =
      (N : ℤ) ^ 2 * ((((N - 1).choose (j - 1)) ^ 2 * (N + (j - 1)).choose (j - 1) : ℕ) : ℤ) := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    rw [Nat.choose_eq_zero_of_lt hj]
    simp
  have a := Nat.add_one_mul_choose_eq (N - 1) (j - 1)
  rw [show N - 1 + 1 = N by omega, show j - 1 + 1 = j by omega] at a
  have a' : (N : ℤ) * (((N - 1).choose (j - 1) : ℕ) : ℤ) = ((N.choose j : ℕ) : ℤ) * (j : ℤ) := by
    exact_mod_cast a
  rw [choose_shift N j hj]
  push_cast
  linear_combination (-((((N + (j - 1)).choose (j - 1) : ℕ) : ℤ)) *
    (((N.choose j : ℕ) : ℤ) * (j : ℤ) + (N : ℤ) * (((N - 1).choose (j - 1) : ℕ) : ℤ))) * a'

/-- The terms k prime to p vanish mod p^(3s) (p >= 5, N = m p^s). -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.H3.R1.H3.R1.lean#L4609-L4652 (via LTS Wiki)
theorem G0 (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hm : 0 < m) :
    (p : ℤ) ^ (3 * s) ∣ ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      ((((m * p ^ s).choose j) ^ 2 * (m * p ^ s + j - 1).choose (m * p ^ s) : ℕ) : ℤ) := by
  rw [show (p : ℤ) ^ (3 * s) = ((p ^ (3 * s) : ℕ) : ℤ) by push_cast; rfl,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum]
  simp only [Int.cast_natCast]
  set X : ZMod (p ^ (3 * s)) := ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      (((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s))) with hXdef
  have hX : ZMod.castHom (pow_dvd_pow p (by omega : s ≤ 3 * s)) (ZMod (p ^ s)) X = 0 := by
    rw [hXdef, map_sum]
    rw [← X_zero p s m hp h5 hs hm]
    apply sum_congr rfl
    intro j hj
    rw [mem_filter] at hj
    rw [map_mul, map_pow, cast_inv p (3 * s) s j hp (by omega) hj.2, map_natCast]
  obtain ⟨y, hy⟩ := ker_mul p (3 * s) s hp (by omega) X hX
  have hNz : ((m * p ^ s : ℕ) : ZMod (p ^ (3 * s))) = (m : ZMod (p ^ (3 * s))) * (p : ZMod (p ^ (3 * s))) ^ s := by
    push_cast; ring
  have hterm : ∀ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      ((((m * p ^ s).choose j) ^ 2 * (m * p ^ s + j - 1).choose (m * p ^ s) : ℕ) : ZMod (p ^ (3 * s))) =
      ((m * p ^ s : ℕ) : ZMod (p ^ (3 * s))) ^ 2 * ((((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s)))) := by
    intro j hj
    rw [mem_filter] at hj
    have hj0 : 0 < j := Nat.pos_of_ne_zero (fun h => hj.2 (h ▸ dvd_zero p))
    have h := congrArg (Int.cast : ℤ → ZMod (p ^ (3 * s))) (v_id (m * p ^ s) j hj0)
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast] at h
    have hu : ((j : ℕ) : ZMod (p ^ (3 * s))) * ((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹ = 1 :=
      ZMod.coe_mul_inv_eq_one j (coprime_of_not_dvd hp hj.2 _)
    set T := ((((m * p ^ s).choose j) ^ 2 * (m * p ^ s + j - 1).choose (m * p ^ s) : ℕ) :
        ZMod (p ^ (3 * s)))
    set Kc := ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s)))
    set Nz := ((m * p ^ s : ℕ) : ZMod (p ^ (3 * s)))
    set J := ((j : ℕ) : ZMod (p ^ (3 * s)))
    linear_combination (-T * (J * J⁻¹ + 1)) * hu + (J⁻¹) ^ 2 * h
  rw [sum_congr rfl hterm, ← mul_sum, ← hXdef, hy, hNz]
  have h0 : (p : ZMod (p ^ (3 * s))) ^ (3 * s) = 0 := pow_self_zero p (3 * s)
  calc ((m : ZMod (p ^ (3 * s))) * (p : ZMod (p ^ (3 * s))) ^ s) ^ 2 * ((p : ZMod (p ^ (3 * s))) ^ s * y)
      = (p : ZMod (p ^ (3 * s))) ^ (3 * s) * ((m : ZMod (p ^ (3 * s))) ^ 2 * y) := by ring
    _ = 0 := by rw [h0, zero_mul]

/-- The seed congruence for the second form, mod p^(3s), for every prime p >= 5. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.H3.R1.H3.R1.lean#L4655-L4672 (via LTS Wiki)
theorem seed_strong (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hm : 0 < m) :
    (p : ℤ) ^ (3 * s) ∣
      ((∑ j ∈ range (m * p ^ s + 1),
          ((m * p ^ s).choose j) ^ 2 * (m * p ^ s + j - 1).choose (m * p ^ s) : ℕ) : ℤ) -
      ((∑ j ∈ range (m * p ^ (s - 1) + 1),
          ((m * p ^ (s - 1)).choose j) ^ 2 * (m * p ^ (s - 1) + j - 1).choose (m * p ^ (s - 1))
          : ℕ) : ℤ) := by
  have hG := G0 p s m hp h5 hs hm
  set M := m * p ^ (s - 1) with hMdef
  have hM : 0 < M := Nat.mul_pos hm (pow_pos hp.pos _)
  have hN : m * p ^ s = p * M := by
    rw [hMdef, mul_left_comm, ← pow_succ', show s - 1 + 1 = s by omega]
  rw [hN] at hG ⊢
  rw [Nat.cast_sum, Nat.cast_sum,
    split_sum p M hp.pos (fun j => ((((p * M).choose j) ^ 2 * (p * M + j - 1).choose (p * M) : ℕ) : ℤ))]
  rw [show ∀ a b c : ℤ, a + b - c = (a - c) + b by intros; ring, ← sum_sub_distrib]
  refine dvd_add (dvd_sum fun k _ => ?_) hG
  exact partA p s M k hp h5 hs hM (dvd_mul_left _ _)

/-- The seed congruence for the second form mod p^E, for every prime, when p^E divides p M. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.H3.R1.H3.R1.lean#L4675-L4692 (via LTS Wiki)
theorem seed_modE (p M E : ℕ) (hp : p.Prime) (hM : 0 < M) (hE : p ^ E ∣ p * M) :
    ((p ^ E : ℕ) : ℤ) ∣
      ((∑ j ∈ range (p * M + 1), ((p * M).choose j) ^ 2 * (p * M + j - 1).choose (p * M) : ℕ) : ℤ) -
      ((∑ j ∈ range (M + 1), (M.choose j) ^ 2 * (M + j - 1).choose M : ℕ) : ℤ) := by
  rw [Nat.cast_sum, Nat.cast_sum,
    split_sum p M hp.pos (fun j => ((((p * M).choose j) ^ 2 * (p * M + j - 1).choose (p * M) : ℕ) : ℤ))]
  rw [show ∀ a b c : ℤ, a + b - c = (a - c) + b by intros; ring, ← sum_sub_distrib]
  apply dvd_add
  · apply dvd_sum
    intro k _
    exact term_modE p M k E hp hM hE
  · apply dvd_sum
    intro j hj
    rw [mem_filter] at hj
    have := term_unit p (p * M) j E hp hj.2 hE
    have h' : ((p ^ E : ℕ) : ℤ) ∣ (((p * M).choose j : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 this
    push_cast at h' ⊢
    exact Dvd.dvd.mul_right (dvd_pow h' two_ne_zero) _

/-- One telescoping step: u(k+1) - v(k+1) = K(k+1) - K(k). -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.H3.R1.H3.R1.lean#L4695-L4726 (via LTS Wiki)
theorem tele_term (n x : ℕ) :
    ((n.choose (x + 1) * (n + 1).choose (x + 1) * (n + (x + 1) + 1).choose (x + 1) : ℕ) : ℚ) -
      ((((n + 1).choose (x + 1)) ^ 2 * (n + 1 + (x + 1) - 1).choose (n + 1) : ℕ) : ℚ) =
    ((((n.choose (x + 1)) ^ 2 * (n + 1 + (x + 1)).choose (x + 1)) : ℕ) : ℚ) -
      ((((n.choose x) ^ 2 * (n + 1 + x).choose x) : ℕ) : ℚ) := by
  have f1 := Nat.add_one_mul_choose_eq n x
  have f2 := ch_succ_int n x
  have f3 := Nat.add_one_mul_choose_eq (n + 1 + x) x
  have f4 : (n + 1 + (x + 1) - 1).choose (n + 1) = (n + 1 + x).choose x := by
    rw [show n + 1 + (x + 1) - 1 = n + 1 + x by omega, Nat.choose_symm_add]
  rw [f4, show n + (x + 1) + 1 = n + 1 + x + 1 by ring, show n + 1 + (x + 1) = n + 1 + x + 1 by ring]
  have hx : ((x : ℚ) + 1) ≠ 0 := by positivity
  have g1 : (((n + 1).choose (x + 1) : ℕ) : ℚ) = ((n : ℚ) + 1) * ((n.choose x : ℕ) : ℚ) / ((x : ℚ) + 1) := by
    rw [eq_div_iff hx]
    have := congrArg (fun t : ℕ => (t : ℚ)) f1
    push_cast at this
    linarith
  have g2 : ((n.choose (x + 1) : ℕ) : ℚ) = ((n.choose x : ℕ) : ℚ) * ((n : ℚ) - x) / ((x : ℚ) + 1) := by
    rw [eq_div_iff hx]
    have := congrArg (fun t : ℤ => (t : ℚ)) f2
    push_cast at this
    linarith
  have g3 : (((n + 1 + x + 1).choose (x + 1) : ℕ) : ℚ) =
      ((n : ℚ) + 1 + x + 1) * (((n + 1 + x).choose x : ℕ) : ℚ) / ((x : ℚ) + 1) := by
    rw [eq_div_iff hx]
    have := congrArg (fun t : ℕ => (t : ℚ)) f3
    push_cast at this
    linarith
  push_cast
  rw [g1, g2, g3]
  field_simp
  ring

/-- The second form of A108628: c(n) = Sum_k C(n+1,k)^2 C(n+k,n+1). -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.H3.R1.H3.R1.lean#L4729-L4749 (via LTS Wiki)
theorem c_eq (n : ℕ) : ((OMA.S_oeis_a362729.c n : ℕ) : ℚ) =
    ∑ j ∈ range (n + 1 + 1), ((((n + 1).choose j) ^ 2 * (n + 1 + j - 1).choose (n + 1) : ℕ) : ℚ) := by
  have step : ∀ L : ℕ, ∑ k ∈ range (L + 1),
      (((n.choose k * (n + 1).choose k * (n + k + 1).choose k : ℕ) : ℚ) -
        ((((n + 1).choose k) ^ 2 * (n + 1 + k - 1).choose (n + 1) : ℕ) : ℚ)) =
      ((((n.choose L) ^ 2 * (n + 1 + L).choose L) : ℕ) : ℚ) := by
    intro L
    induction L with
    | zero =>
      simp
    | succ x ih =>
      rw [sum_range_succ, ih, tele_term n x]
      ring
  have h := step (n + 1)
  rw [Nat.choose_eq_zero_of_lt (show n < n + 1 by omega), sum_sub_distrib] at h
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, Nat.cast_zero] at h
  rw [sub_eq_zero] at h
  rw [← h, sum_range_succ, Nat.choose_eq_zero_of_lt (show n < n + 1 by omega)]
  unfold OMA.S_oeis_a362729.c
  push_cast
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.H3.R1.H3.R1.lean#L4751-L4756 (via LTS Wiki)
theorem c_eq_int (N : ℕ) (hN : 0 < N) : ((OMA.S_oeis_a362729.c (N - 1) : ℕ) : ℤ) =
    ((∑ j ∈ range (N + 1), (N.choose j) ^ 2 * (N + j - 1).choose N : ℕ) : ℤ) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have := c_eq n
  exact_mod_cast this

/-- The full seed congruence: mod p^(3s) for p >= 7 (indeed p >= 5), mod p^s for every prime. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.H3.R1.H3.R1.lean#L4759-L4772 (via LTS Wiki)
theorem seed_full : ∀ p : ℕ, p.Prime → ∀ m s : ℕ, 0 < m → 0 < s →
    (p : ℤ) ^ (if 7 ≤ p then 3 * s else s) ∣
      (OMA.S_oeis_a362729.c (m * p ^ s - 1) : ℤ) - (OMA.S_oeis_a362729.c (m * p ^ (s - 1) - 1) : ℤ) := by
  intro p hp m s hm hs
  have hN1 : 0 < m * p ^ s := Nat.mul_pos hm (pow_pos hp.pos _)
  have hM : 0 < m * p ^ (s - 1) := Nat.mul_pos hm (pow_pos hp.pos _)
  rw [c_eq_int _ hN1, c_eq_int _ hM]
  split_ifs with h7
  · exact seed_strong p s m hp (by omega) hs hm
  · have hN : m * p ^ s = p * (m * p ^ (s - 1)) := by
      rw [mul_left_comm, ← pow_succ', show s - 1 + 1 = s by omega]
    have := seed_modE p (m * p ^ (s - 1)) s hp hM (by rw [← hN]; exact dvd_mul_left _ _)
    rw [← hN] at this
    exact_mod_cast this

end OMA.Seed729

/- Seed specializations from the A362726 engine by adammcarter. -/

namespace A726D

theorem gauss_of_H1
    (h1 : ∀ p : ℕ, p.Prime → ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (if 7 ≤ p then 3 * s else s) ∣ (A728raw (m * p ^ s) : ℤ) - (A728raw (m * p ^ (s - 1)) : ℤ)) :
    ∀ q : ℕ, q.Prime → ∀ m s : ℕ, 0 < m → 0 < s →
      (q : ℤ) ^ s ∣ (A728raw (m * q ^ s) : ℤ) - (A728raw (m * q ^ (s - 1)) : ℤ) := by
  intro q hq m s hm hs
  refine dvd_trans (pow_dvd_pow (q : ℤ) ?_) (h1 q hq m s hm hs)
  split_ifs <;> omega

theorem seed_of_H1
    (h1 : ∀ p : ℕ, p.Prime → ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (if 7 ≤ p then 3 * s else s) ∣ (A728raw (m * p ^ s) : ℤ) - (A728raw (m * p ^ (s - 1)) : ℤ))
    (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) :
    ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (3 * s) ∣ (A728raw (m * p ^ s) : ℤ) - (A728raw (m * p ^ (s - 1)) : ℤ) := by
  intro m s hm hs
  have := h1 p hp m s hm hs
  rwa [if_pos hp7] at this

end A726D

/- Recursive construction of the two comparison families. A profile
is supplied with its decomposition on the punctured interval and with
certificates for the smaller slices of the profile and of its errors. -/
namespace A726Family
open A726Block Finset
variable {R : Type*} [CommRing R] {p t : ℕ} {U : ℕ → Profile R}

inductive Good (p : ℕ) (U : ℕ → Profile R) : ℕ → Profile R → Prop
  | mk {t : ℕ} {f : Profile R} (a : R) (e : ℕ → Profile R)
      (hz : (p:R)^t ∣ (f 0).2)
      (cutF : ∀ m < t, ∀ b < p^(t-m), Good p U m (cut p m b f))
      (cutE : ∀ m < t, ∀ b < p^(t-m), Good p U m (cut p m b (e m)))
      (eq : ∀ i, 0 < i → i < p^t →
        f i = a • U t i + ∑ m ∈ range t, (p:R)^(t-m) • e m i) : Good p U t f

def Cert (p : ℕ) (U : ℕ → Profile R) (t : ℕ) (f : Profile R) (a : R) : Prop :=
  (p:R)^t ∣ (f 0).2 ∧ (∀ m < t, ∀ b < p^(t-m), Good p U m (cut p m b f)) ∧
  ∃ e : ℕ → Profile R,
    (∀ m < t, ∀ b < p^(t-m), Good p U m (cut p m b (e m))) ∧
    (∀ i, 0 < i → i < p^t → f i = a • U t i + ∑ m ∈ range t, (p:R)^(t-m) • e m i)

theorem cert_iff {f : Profile R} : Good p U t f ↔ ∃ a, Cert p U t f a := by
  constructor
  · rintro ⟨a,e,hz,cf,ce,eq⟩
    exact ⟨a,hz,cf,e,ce,eq⟩
  · rintro ⟨a,hz,cf,e,ce,eq⟩
    exact .mk a e hz cf ce eq

def family (p : ℕ) (U : ℕ → Profile R) (h : ∀ t, Good p U t (U t)) : Family p R where
  ok := Good p U
  base := U
  base_ok := h
  at_zero := by rintro _ _ ⟨_,_,hz,_,_,_⟩; exact hz
  slices := by rintro _ _ ⟨_,_,_,cf,_,_⟩; exact cf

theorem Good.zero (p : ℕ) (U : ℕ → Profile R) (t : ℕ) : Good p U t 0 := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    exact .mk 0 (fun _ => 0) (by simp) (fun m hm _ _ => ih m hm)
      (fun m hm _ _ => ih m hm) (by simp)

theorem Good.trivial (p : ℕ) (U : ℕ → Profile R) (f : Profile R) : Good p U 0 f :=
  .mk 0 (fun _ => 0) (by simp) (by simp) (by simp) (by intro i hi h; rw [pow_zero] at h; omega)

theorem Good.add {f g : Profile R} (hf : Good p U t f) (hg : Good p U t g) :
    Good p U t (f+g) := by
  induction t using Nat.strong_induction_on generalizing f g with
  | h t ih =>
    obtain ⟨a,e,z,c,d,h⟩ := hf
    obtain ⟨b,k,w,s,r,l⟩ := hg
    refine .mk (a+b) (fun m => e m+k m) (dvd_add z w)
      (fun m hm j hj => ih m hm (c m hm j hj) (s m hm j hj))
      (fun m hm j hj => ih m hm (d m hm j hj) (r m hm j hj)) ?_
    intro i hi hit
    simp only [Pi.add_apply,h i hi hit,l i hi hit,add_smul,smul_add,sum_add_distrib]
    abel

theorem Good.smul (a : R) {f : Profile R} (hf : Good p U t f) : Good p U t (a • f) := by
  induction t using Nat.strong_induction_on generalizing f with
  | h t ih =>
    obtain ⟨b,e,z,c,d,h⟩ := hf
    refine .mk (a*b) (fun m => a • e m) (dvd_mul_of_dvd_right z a)
      (fun m hm j hj => ih m hm (c m hm j hj))
      (fun m hm j hj => ih m hm (d m hm j hj)) ?_
    intro i hi hit
    simp only [Pi.smul_apply,h i hi hit,smul_add,smul_sum,smul_smul]
    simp_rw [mul_comm a ((p:R)^(_ : ℕ))]

theorem Good.congr {f g : Profile R} (hf : Good p U t f) (hz : (p:R)^t ∣ (g 0).2)
    (he : ∀ i, 0 < i → i < p^t → f i = g i) : Good p U t g := by
  induction t using Nat.strong_induction_on generalizing f g with
  | h t ih =>
    obtain ⟨a,e,z,c,d,h⟩ := hf
    refine .mk a e hz ?_ d (fun i hi hit => (he i hi hit).symm.trans (h i hi hit))
    intro m hm b hb
    have hl (i : ℕ) (hi : i < p^m) : b*p^m+i < p^t := by
      calc
        _ < (b+1)*p^m := by rw [Nat.succ_mul]; omega
        _ ≤ p^(t-m)*p^m := Nat.mul_le_mul_right _ hb
        _ = _ := by rw [← pow_add,Nat.sub_add_cancel hm.le]
    have hf' := c m hm b hb
    apply ih m hm hf'
    · by_cases h0 : b*p^m=0
      · simp only [cut,h0,add_zero]
        exact dvd_trans (pow_dvd_pow _ hm.le) hz
      have hp : 0 < p^m := Nat.pos_of_ne_zero (right_ne_zero_of_mul h0)
      have hd := (cert_iff.mp hf').choose_spec.1
      unfold cut at hd ⊢
      rw [← he _ (by omega) (hl _ hp)]
      exact hd
    · intro i hi him
      exact he _ (by omega) (hl i him)

theorem expands {h : ∀ t, Good p U t (U t)} {f : Profile R} {a : R}
    (hf : Cert p U t f a) : Expands (family p U h) t f a := hf.2.2

theorem all_expand (h : ∀ t, Good p U t (U t)) (t : ℕ) (f : Profile R)
    (hf : (family p U h).ok t f) : ∃ a, Expands (family p U h) t f a := by
  obtain ⟨a,ha⟩ := cert_iff.mp hf
  exact ⟨a,expands ha⟩

end A726Family

/- Ordinary profiles and their four block claims.
The two families, profiles, seed, Green pairing, and analytic transfer
are all instantiated here. The four block claims are proved below. -/
namespace A726Root
open A726Transfer A726Block A726State A726Family PowerSeries
noncomputable section
variable {p : ℕ} {hp : p.Prime}

theorem input_local (hp : p.Prime) (i : ℕ) : input i ∈ loc hp := natCast_mem _ (A728raw i)

theorem strong (hp : p.Prime) (h7 : 7 ≤ p) (m s : ℕ) (hm : 0 < m) (hs : 0 < s) :
    ∃ w : ℤ, input (m*p^s)-input (m*p^(s-1)) = (p:ℚ)^(3*s)*w := by
  obtain ⟨w,hw⟩ := A726D.seed_of_H1 OMA.Seed729.seed_full p hp h7 m s hm hs
  refine ⟨w,?_⟩
  have h := congrArg (Int.cast : ℤ → ℚ) hw
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,Int.cast_mul,Int.cast_pow,Int.cast_natCast] at h
  exact h

theorem local_seed (hp : p.Prime) (h7 : 7 ≤ p) (m s : ℕ) (hm : 0 < m) (hs : 0 < s) :
    multiple (loc hp) ((p:ℚ)^(3*s)) (input (m*p^s)-input (m*p^(s-1))) := by
  obtain ⟨w,hw⟩ := strong hp h7 m s hm hs
  exact ⟨w,intCast_mem _ _,hw⟩

def ordinary (hp : p.Prime) : Profile (loc hp) :=
  fun i => (pack hp (coeff i (G p input)),pack hp (coeff i (H p input)))

theorem ordinary_G (hp : p.Prime) (i : ℕ) : ((ordinary hp i).1:ℚ) = coeff i (G p input) := by
  apply unpack
  rw [G,coeff_mk,liftC]
  exact (loc hp).add_mem (input_local _ _) (by split; exact input_local _ _; simp)

theorem ordinary_H (hp : p.Prime) (h7 : 7 ≤ p) (i : ℕ) :
    ((ordinary hp i).2:ℚ) = coeff i (H p input) := by
  apply unpack
  obtain ⟨w,hw,e⟩ := seed_H hp input (input_local hp) (local_seed hp h7) i
  rw [e]
  exact (loc hp).mul_mem (natCast_mem _ _) hw

def forward (hp : p.Prime) (t : ℕ) := cut p t 0 (ordinary hp)
def backward (hp : p.Prime) (t : ℕ) := revCut p t 0 (ordinary hp)

/- The comparison induction with the two roles exchanged. -/
structure Blocks (hp : p.Prime) : Prop where
  positive : ∀ t b, Good p (forward hp) t (cut p t b (ordinary hp))
  negative : ∀ t b, Good p (backward hp) t (revCut p t b (ordinary hp))
  signed : ∀ t, Cert p (forward hp) (t+1) (front hp) 1
  mirror : ∀ t, Cert p (backward hp) (t+1) (back hp (p^t)) 1

def F (bk : Blocks hp) := family p (forward hp) (fun t => bk.positive t 0)
def B (bk : Blocks hp) := family p (backward hp) (fun t => bk.negative t 0)

theorem vanishes (h7 : 7 ≤ p) (bk : Blocks hp) : ∀ t, Vanish (F bk) (B bk) t := by
  refine all_levels (all_expand _) (all_expand _) ?_
  rintro (_|t) ht
  · omega
  exact ⟨_,_,cert_iff.mpr ⟨1,bk.signed t⟩,cert_iff.mpr ⟨1,bk.mirror t⟩,
    expands (bk.signed t),expands (bk.mirror t),exchanged hp h7 t⟩

end
end A726Root

/- Regularity in the offset and concatenation of the quadratic remainder.
This replaces the Newton identities estimate for the digit products. -/
namespace A726Harm
open A726Local A726Transfer A726Digit Finset
noncomputable section
variable {p : ℕ} {hp : p.Prime} {R : Type*} [CommRing R]

def offset (a : ℕ → R) (b : ℕ) := fun i => a (b+i)

omit [CommRing R] in
theorem offset_zero (a : ℕ → R) : offset a 0 = a := by funext i; simp [offset]

theorem K_append (a : ℕ → R) (b n : ℕ) :
    K a (b+n)=K a b+K (offset a b) n := sum_range_add _ _ _
theorem J_append (a : ℕ → R) (b n : ℕ) :
    J a (b+n)=J a b+J (offset a b) n := sum_range_add _ _ _
theorem V_append (a : ℕ → R) (x : R) (b n : ℕ) :
    V a x (b+n)=V a x b*V (offset a b) x n := prod_range_add _ _ _

theorem F_at_zero (a : ℕ → R) (n : ℕ) : 2*F a 0 n=(K a n)^2-3*J a n := by
  induction n with
  | zero => simp [F,K,J]
  | succ n ih =>
    rw [F,show K a (n+1)=K a n+a n from sum_range_succ _ _,
      show J a (n+1)=J a n+(a n)^2 from sum_range_succ _ _,V_eq]
    linear_combination ih

theorem F_append (a : ℕ → loc hp) (x : loc hp) (b n : ℕ) :
    F a x (b+n) = F a x b+F (offset a b) x n+lin a x b*lin (offset a b) x n := by
  by_cases hx : x=0
  · subst x
    apply mul_left_cancel₀ (show (2:loc hp) ≠ 0 by norm_num)
    rw [mul_add,mul_add,F_at_zero,F_at_zero,F_at_zero,K_append,J_append,lin,lin]
    ring
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  have h := V_append a x b n
  rw [V_eq,V_eq,V_eq,K_append] at h
  unfold lin
  linear_combination h

theorem reg_const (x : loc hp) : Regular (fun _ => x) := fun _ => ⟨0,by simp⟩
theorem Regular.add {f g : ℕ → loc hp} (hf : Regular f) (hg : Regular g) :
    Regular (fun i => f i+g i) := by
  intro i
  obtain ⟨b,hb⟩ := hf i
  obtain ⟨c,hc⟩ := hg i
  refine ⟨b+c,fun d hd => ?_⟩
  convert dvd_add (hb d hd) (hc d hd) using 1
  ring
theorem Regular.sub {f g : ℕ → loc hp} (hf : Regular f) (hg : Regular g) :
    Regular (fun i => f i-g i) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add ((reg_const (-1:loc hp)).mul hg)
theorem Regular.pow {f : ℕ → loc hp} (hf : Regular f) (k : ℕ) :
    Regular (fun i => (f i)^k) := by
  induction k with
  | zero => simpa using reg_const (1:loc hp)
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem reg_term (hp : p.Prime) (j : ℕ) : Regular (fun b => offset (a hp) b j) := by
  simpa only [offset,Nat.add_comm j] using reg_a hp j

theorem reg_K (hp : p.Prime) (n : ℕ) : Regular (fun b => K (offset (a hp) b) n) := by
  induction n with
  | zero => simpa [K] using reg_const (0:loc hp)
  | succ n ih => simpa only [K,sum_range_succ] using ih.add (reg_term hp n)

theorem reg_V (x : loc hp) (n : ℕ) : Regular (fun b => V (offset (a hp) b) x n) := by
  induction n with
  | zero => simpa [V] using reg_const (1:loc hp)
  | succ n ih =>
    have h := (reg_const x).mul (reg_term hp n)
    simpa only [V,prod_range_succ,v] using ih.mul
      ((((reg_const 1).sub h).pow 2).mul ((reg_const 1).add h))

theorem reg_F (x : loc hp) (n : ℕ) : Regular (fun b => F (offset (a hp) b) x n) := by
  induction n with
  | zero => simpa [F] using reg_const (0:loc hp)
  | succ n ih =>
    have h := reg_term hp n
    simp only [F]
    exact ((ih.mul ((reg_const 1).sub ((reg_const x).mul h))).add ((reg_K hp n).mul h)).add
      ((reg_V x n).mul (((reg_const x).mul (h.pow 3)).sub (h.pow 2)))

theorem Regular.diff {f : ℕ → loc hp} (hf : Regular f) (i : ℕ) {d : ℕ} (hd : p ∣ d) :
    (d:loc hp) ∣ f (i+d)-f i := by
  obtain ⟨a,ha⟩ := hf i
  obtain ⟨c,hc⟩ := ha d hd
  exact ⟨a+d*c,by linear_combination hc⟩

theorem F_diff (x : loc hp) (n : ℕ) {d : ℕ} (hd : p ∣ d) :
    (d:loc hp) ∣ F (offset (a hp) d) x n - F (a hp) x n := by
  simpa [offset_zero] using (reg_F x n).diff 0 hd

end
end A726Harm

/- Lifting V after the two leading orders are removed. This proves
full length and argument precision for the actual digit polynomial F. -/
namespace A726Harm
open A726Local A726Transfer A726Digit Finset
noncomputable section
variable {p : ℕ} {hp : p.Prime}
variable {R S : Type*} [CommRing R] [CommRing S]

theorem map_F (g : R →+* S) (a : ℕ → R) (x : R) (n : ℕ) :
    g (F a x n) = F (g ∘ a) (g x) n := by
  induction n with
  | zero => simp [F]
  | succ n ih =>
    simp only [F,K,V,v,map_add,map_sub,map_pow,map_mul,map_one,map_sum,map_prod,ih,
      Function.comp_apply]

theorem F_arg (a : ℕ → R) {x y d : R} (hd : d ∣ x-y) (n : ℕ) :
    d ∣ F a x n-F a y n := by
  rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq] at hd ⊢
  rw [map_F,map_F,hd]

theorem regular_blocks {f : ℕ → loc hp} (hf : Regular f) (h7 : 7 ≤ p)
    {d : ℕ} (hd : p ∣ d) (h0 : (d:loc hp) ∣ f 0) :
    (p:loc hp)*d ∣ ∑ b ∈ range p, f (b*d) := by
  obtain ⟨a,ha⟩ := hf 0
  have h : (d:loc hp)^2 ∣ ∑ b ∈ range p, (f (b*d)-f 0-(b:loc hp)*d*a) := by
    refine dvd_sum fun b _ => ?_
    have z := ha (b*d) (dvd_mul_of_dvd_right hd b)
    rw [Nat.zero_add,Nat.cast_mul,mul_pow] at z
    exact dvd_trans (dvd_mul_left _ _) z
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← sum_mul,← sum_mul] at h
  obtain ⟨c,hc⟩ := sum_indices (hp:=hp) h7
  obtain ⟨e,he⟩ := h0
  rw [hc,he] at h
  obtain ⟨r,hr⟩ := dvd_trans (show (p:loc hp)*d ∣ (d:loc hp)^2 by
    rw [sq]; exact mul_dvd_mul_right (Nat.cast_dvd_cast hd) _) h
  exact ⟨r+e+c*a,by linear_combination hr⟩

theorem K_full (h7 : 7 ≤ p) {d : ℕ} (hd : p ∣ d) :
    (d:loc hp) ∣ K (a hp) d :=
  dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) (K_dvd h7 hd)

theorem F_full_blocks (h7 : 7 ≤ p) {x : loc hp} {d : ℕ} (hd : p ∣ d)
    (hf : (d:loc hp) ∣ F (a hp) x d) (m : ℕ) :
    (d:loc hp) ∣ F (a hp) x (m*d) ∧
    (d:loc hp)^2 ∣ F (a hp) x (m*d) - ∑ b ∈ range m, F (offset (a hp) (b*d)) x d := by
  induction m with
  | zero => simp [F]
  | succ m ih =>
    have hm := dvd_mul_of_dvd_right hd m
    have ed : (d:loc hp) ∣ ↑(m*d:ℕ) := Nat.cast_dvd_cast (dvd_mul_left _ _)
    have hb := dvd_add (dvd_trans ed (F_diff (hp:=hp) x d hm)) hf
    rw [sub_add_cancel] at hb
    have hk := dvd_trans ed (K_full (hp:=hp) h7 hm)
    have hl := dvd_trans ed ((reg_K hp d).diff 0 hm)
    rw [Nat.zero_add,offset_zero] at hl
    have hz := dvd_add hl (K_full (hp:=hp) h7 hd)
    rw [sub_add_cancel] at hz
    have hl1 : (d:loc hp) ∣ lin (a hp) x (m*d) :=
      dvd_add (dvd_neg.mpr hk) (dvd_mul_of_dvd_right ih.1 _)
    have hl2 : (d:loc hp) ∣ lin (offset (a hp) (m*d)) x d :=
      dvd_add (dvd_neg.mpr hz) (dvd_mul_of_dvd_right hb _)
    rw [Nat.succ_mul,F_append,sum_range_succ]
    refine ⟨dvd_add (dvd_add ih.1 hb) (dvd_mul_of_dvd_left hl1 _),?_⟩
    have h := mul_dvd_mul hl1 hl2
    rw [← sq] at h
    convert dvd_add ih.2 h using 1
    ring

theorem F_full (h7 : 7 ≤ p) {x : loc hp} (hx : (p:loc hp) ∣ x) (t : ℕ) :
    (p:loc hp)^t ∣ F (a hp) x (p^t) := by
  by_cases hz : t=0
  · simp [hz]
  have ht : 1 ≤ t := by omega
  clear hz
  induction t,ht using Nat.le_induction with
  | base =>
    rw [pow_one,pow_one]
    have h := F_arg (a hp) (y:=0) (by simpa using hx : (p:loc hp) ∣ x-0) p
    have h0 : (p:loc hp) ∣ F (a hp) 0 p := by
      apply (unit_two hp h7).dvd_mul_left.mp
      rw [F_at_zero]
      exact dvd_sub (dvd_trans (K_full h7 (dvd_refl p)) (dvd_pow_self _ (by decide : 2 ≠ 0)))
        (dvd_mul_of_dvd_right (J_dvd h7 (dvd_refl p)) _)
    simpa only [sub_add_cancel] using dvd_add h h0
  | succ t ht ih =>
    have hd := dvd_pow_self p (by omega : t ≠ 0)
    have hf : ((p^t:ℕ):loc hp) ∣ F (a hp) x (p^t) := by rwa [Nat.cast_pow]
    have h := regular_blocks (reg_F x (p^t)) h7 hd (by rwa [offset_zero])
    have e := (F_full_blocks h7 hd hf p).2
    have e' := dvd_trans (show (p:loc hp)*↑(p^t:ℕ) ∣ (↑(p^t:ℕ):loc hp)^2 by
      rw [sq]; exact mul_dvd_mul_right (Nat.cast_dvd_cast hd) _) e
    have q := dvd_add e' h
    rw [sub_add_cancel,Nat.cast_pow] at q
    rwa [pow_succ',pow_succ']

theorem F_length (h7 : 7 ≤ p) {x : loc hp} (hx : (p:loc hp) ∣ x) (u : ℕ)
    {t d : ℕ} (hd : p^t ∣ d) :
    (p:loc hp)^t ∣ F (a hp) x (u+d)-F (a hp) x u := by
  by_cases ht : t=0
  · simp [ht]
  have hp' := dvd_pow_self p ht
  have hpd := dvd_trans hp' hd
  have e : (p:loc hp)^t ∣ (d:loc hp) := by rw [← Nat.cast_pow]; exact Nat.cast_dvd_cast hd
  have hf : (p:loc hp)^t ∣ F (a hp) x d := by
    obtain ⟨m,rfl⟩ := hd
    rw [Nat.mul_comm,← Nat.cast_pow]
    exact (F_full_blocks h7 hp' (by rw [Nat.cast_pow]; exact F_full h7 hx t) m).1
  have hl : (p:loc hp)^t ∣ lin (a hp) x d :=
    dvd_add (dvd_neg.mpr (dvd_trans e (K_full h7 hpd))) (dvd_mul_of_dvd_right hf _)
  rw [Nat.add_comm,F_append]
  convert dvd_add (dvd_add hf (dvd_trans e (F_diff x u hpd)))
    (dvd_mul_of_dvd_left hl (lin (offset (a hp) d) x u)) using 1
  ring

end
end A726Harm

/- Full congruence of the normalized low-digit rows in x and the
starting k offset. The same local linear map handles both orientations. -/
namespace A726Harm
open A726Local A726Transfer A726Digit Finset
noncomputable section
variable {p : ℕ} {hp : p.Prime}

def rows (hp : p.Prime) (h : ℕ → loc hp) (x : loc hp) (u : ℕ) (A B S : loc hp) :=
  (rowA x u A S (h u) (F (a hp) x u) (chunk p (ell (a hp) x) u),
   Ring.inverse (4:loc hp)*row4 x u A B S (h u) (F (a hp) x u) (chunk p (emm (a hp) x) u))

theorem K_length (h7 : 7 ≤ p) (u : ℕ) {d : ℕ} (hd : p ∣ d) :
    (d:loc hp) ∣ K (a hp) (u+d)-K (a hp) u := by
  have e := (reg_K hp u).diff 0 hd
  rw [Nat.zero_add,offset_zero] at e
  rw [Nat.add_comm,K_append,add_sub_assoc]
  exact dvd_add (K_full h7 hd) e

theorem rows_shift (h7 : 7 ≤ p) {h : ℕ → loc hp} {r t : ℕ} (hh : ContinuousAtDepth hp r h)
    (ht : t ≤ r) {x y : loc hp} (hx : (p:loc hp) ∣ x) (he : (p:loc hp)^t ∣ x-y)
    {u d : ℕ} (hu : p ∣ u) (hd : p ∣ d) (hd' : p^t ∣ d) (A B S : loc hp) :
    let L := rows hp h x (u+d) A B S
    let R := rows hp h y u A B S
    (p:loc hp)^t ∣ L.1-R.1 ∧ (p:loc hp)^t ∣ L.2-R.2 := by
  let g := Ideal.Quotient.mk (Ideal.span ({(p:loc hp)^t} : Set (loc hp)))
  have eq (a b : loc hp) : g a=g b ↔ (p:loc hp)^t ∣ a-b :=
    Ideal.Quotient.eq.trans Ideal.mem_span_singleton
  have ex := (eq _ _).mpr he
  have ed : (p:loc hp)^t ∣ d := by rw [← Nat.cast_pow]; exact Nat.cast_dvd_cast hd'
  have eh := (eq _ _).mpr (hh u d hu hd t ht hd')
  have eu : g (↑(u+d:ℕ)) = g u := by
    rw [eq,Nat.cast_add,add_sub_cancel_left]; exact ed
  have ek (n : ℕ) := (eq _ _).mpr (dvd_trans ed (K_length (hp:=hp) h7 n hd))
  have ef (n : ℕ) : g (F (a hp) x (n+d))=g (F (a hp) y n) :=
    ((eq _ _).mpr (F_length h7 hx n hd')).trans ((eq _ _).mpr (F_arg _ he _))
  have ev (n : ℕ) : g (V (a hp) x (n+d))=g (V (a hp) y n) := by
    rw [V_eq,V_eq]
    simp only [map_add,map_sub,map_mul,map_pow,ex,ek,ef]
  have ea (n : ℕ) := (eq _ _).mpr (dvd_trans ed ((reg_zero hp).diff n hd))
  have el : g (chunk p (ell (a hp) x) (u+d)) = g (chunk p (ell (a hp) y) u) := by
    rw [chunk,chunk,map_sum,map_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [Nat.add_right_comm u d i,ell,map_mul,map_add,map_pow,ex,ea,ev]
  have em : g (chunk p (emm (a hp) x) (u+d)) = g (chunk p (emm (a hp) y) u) := by
    rw [chunk,chunk,map_sum,map_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [Nat.add_right_comm u d i,emm,lin,map_mul,map_neg,map_add,map_pow,ek,ex,ea,ev,ef]
  dsimp only [rows,rowA,row4]
  rw [← eq,← eq]
  simp only [map_add,map_sub,map_mul,ex,ef,eu,eh,el,em,and_self]

end
end A726Harm

/- The normalized row of a zero prefix, for arbitrary terminal columns.
After the diagonal higher digits only A(0), B(0) and a constant S remain. -/
namespace A726Harm
open A726Local A726Transfer A726Digit A726Block Finset
noncomputable section
variable {p : ℕ} {hp : p.Prime} {R : Type*} [CommRing R]

theorem ell_zero (a : ℕ → R) (n : ℕ) :
    ∑ i ∈ range n, ell a 0 i = J a n := by
  simp [ell,V_eq,J]

theorem emm_zero (a : ℕ → R) (n : ℕ) :
    2*(∑ i ∈ range n, emm a 0 i) = -((K a n)^2+3*J a n) := by
  induction n with
  | zero => simp [K,J]
  | succ n ih =>
    rw [sum_range_succ,show K a (n+1)=K a n+a n from sum_range_succ _ _,
      show J a (n+1)=J a n+(a n)^2 from sum_range_succ _ _,emm,lin,V_eq]
    linear_combination ih

theorem chunks (f : ℕ → R) (p m : ℕ) :
    ∑ i ∈ range m, chunk p f (p*i) = ∑ k ∈ range (m*p), f k := by
  rw [by_blocks]
  exact sum_congr rfl fun i _ => by rw [Nat.mul_comm i]; rfl

theorem rows_zero_single (hp : p.Prime) (h : ℕ → loc hp) (b : ℕ) (A B S : loc hp) :
    rows hp h 0 (p*b) (if b=0 then A else 0) (if b=0 then B else 0) S =
      (chunk p (ell (a hp) 0) (p*b)*S,
       Ring.inverse (4:loc hp)*(4*chunk p (emm (a hp) 0) (p*b)*S)) := by
  by_cases hb : b=0
  · simp [hb,rows,rowA,row4,F]
  · simp [hb,rows,rowA,row4]

theorem zero_prefix (h7 : 7 ≤ p) (h : ℕ → loc hp) (t : ℕ) (A B S : loc hp) :
    let s := ∑ b ∈ range (p^t), rows hp h 0 (p*b)
      (if b=0 then A else 0) (if b=0 then B else 0) S
    (p:loc hp)^(t+1) ∣ s.1 ∧ (p:loc hp)^(t+1) ∣ s.2 := by
  have hd := dvd_pow_self p (by omega : t+1 ≠ 0)
  have hj := J_dvd (hp:=hp) h7 hd
  have hk := K_full (hp:=hp) h7 hd
  rw [Nat.cast_pow] at hj hk
  have hm : (p:loc hp)^(t+1) ∣ ∑ i ∈ range (p^(t+1)), emm (a hp) 0 i := by
    apply (unit_two hp h7).dvd_mul_left.mp
    rw [emm_zero,dvd_neg]
    exact dvd_add (dvd_trans hk (dvd_pow_self _ (by decide : 2 ≠ 0))) (dvd_mul_of_dvd_right hj _)
  dsimp only
  simp only [rows_zero_single,Prod.fst_sum,Prod.snd_sum,← mul_sum,← sum_mul,chunks,ell_zero,
    ← pow_succ]
  exact ⟨dvd_mul_of_dvd_left hj _,
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hm _) _) _⟩

end
end A726Harm

/- Separate one residue class in a finite product. Apply this to both
falling and rising factors and to the deformed denominator. -/
namespace A726Split
open Finset A362728.Deform
noncomputable section
variable {R : Type*} [CommMonoid R]

def skip (p e k : ℕ) (f : ℕ → R) := ∏ i ∈ range k, if i%p=e then 1 else f i

theorem separate {p e j : ℕ} (he : e < p) (hj : j < p) (b : ℕ) (f : ℕ → R) :
    ∏ i ∈ range (p*b+j), f i =
      skip p e (p*b+j) f * (∏ m ∈ range b, f (p*m+e)) *
        (if e < j then f (p*b+e) else 1) := by
  let h := fun i => if i%p=e then f i else 1
  have hs (k : ℕ) : ∏ i ∈ range k, f i = skip p e k f * ∏ i ∈ range k, h i := by
    rw [skip,← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    unfold h
    split <;> simp
  have hc (m d : ℕ) (hd : d ≤ p) :
      ∏ i ∈ range d, h (p*m+i) = if e < d then f (p*m+e) else 1 := by
    have E : ∏ i ∈ range d, h (p*m+i) =
        ∏ i ∈ range d, if i=e then f (p*m+i) else 1 := by
      refine prod_congr rfl fun i hi => ?_
      simp only [h,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt ((mem_range.mp hi).trans_le hd)]
    simp only [E,prod_ite_eq',mem_range]
  have hb : ∏ i ∈ range (p*b), h i = ∏ m ∈ range b, f (p*m+e) := by
    induction b with
    | zero => simp
    | succ b ih => rw [Nat.mul_succ,prod_range_add,ih,hc _ _ le_rfl,if_pos he,prod_range_succ]
  rw [hs,prod_range_add h,hb,hc b j hj.le,mul_assoc]

def lowD (p e z b j : ℕ) (x : ℚ) :=
  skip p e (p*b+j) (fun i => (x-i)^2-(z:ℚ)^2) *
    (if e < j then (x-↑(p*b+e:ℕ))^2-(z:ℚ)^2 else 1)
def lowU (p e b j : ℕ) (x : ℚ) :=
  skip p (p-1-e) (p*b+j) (fun i => x+i+1) *
    (if p-1-e < j then x+↑(p*b+(p-1-e):ℕ)+1 else 1)
def lowW (p z b j : ℕ) :=
  skip p (p-1) (p*b+j) (fun i => (((i:ℚ)+1)*(((i:ℚ)+1)^2+(z:ℚ)^2))⁻¹)

theorem down_split {p e j : ℕ} (he : e < p) (hj : j < p) (z b : ℕ) (x : ℚ) :
    down (p*x+e) (↑(p*z:ℕ)^2) (p*b+j) =
      lowD p e (p*z) b j (p*x+e) * ((p:ℚ)^2)^b * down x ((z:ℚ)^2) b := by
  unfold down lowD
  rw [separate he hj]
  have h : ∏ m ∈ range b, ((p*x+e-↑(p*m+e:ℕ))^2-(↑(p*z:ℕ):ℚ)^2) =
      ((p:ℚ)^2)^b * ∏ m ∈ range b, ((x-m)^2-(z:ℚ)^2) := by
    rw [← card_range b,← prod_const,card_range,← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by push_cast; ring
  rw [h]
  ring

theorem up_split {p e j : ℕ} (he : e < p) (hj : j < p) (b : ℕ) (x : ℚ) :
    up (p*x+e) (p*b+j) =
      lowU p e b j (p*x+e) * (p:ℚ)^b * up x b := by
  unfold up lowU
  rw [separate (show p-1-e<p by omega) hj]
  have h : ∏ m ∈ range b, (p*x+e+↑(p*m+(p-1-e):ℕ)+1) =
      (p:ℚ)^b * ∏ m ∈ range b, (x+m+1) := by
    rw [← card_range b,← prod_const,card_range,← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [h]
  ring

theorem den_split {p j : ℕ} (hj : j < p) (z b : ℕ) :
    A726Green.u (p*z) (p*b+j) =
      lowW p (p*z) b j * (((p:ℚ)^3)⁻¹)^b * A726Green.u z b := by
  unfold A726Green.u lowW
  rw [separate (show p-1<p by omega) hj,if_neg (show ¬p-1<j by omega),mul_one,mul_assoc]
  congr 1
  rw [← card_range b,← prod_const,card_range,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← mul_inv,Nat.cast_add,Nat.cast_sub (by omega)]
  push_cast
  congr 1
  ring

end
end A726Split

/- Rank-one transition at a nonzero digit of x. The output multipliers
are locally integral even for arbitrary signed upper input. -/
namespace A726Split
open A362728.Deform A726State A726Local A726Transfer Finset
noncomputable section
variable {p : ℕ} {hp : p.Prime}

def mult (p z b j e f : ℕ) (x y : ℚ) :=
  lowW p z b j * lowD p e z b j x * lowU p f b j y

theorem split_term (hp : p.Prime) {e f j : ℕ} (he : e < p) (hf : f < p) (hj : j < p)
    (z b : ℕ) (x : ℚ) :
    A726Green.u (p*z) (p*b+j) * down (p*x+e) (↑(p*z:ℕ)^2) (p*b+j) *
      up (p*x+f) (p*b+j) =
    mult p (p*z) b j e f (p*x+e) (p*x+f) * A x z b := by
  rw [den_split hj,down_split he hj,up_split hf hj]
  unfold mult A term
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [inv_pow,← pow_mul,← pow_mul,Nat.mul_comm 3,Nat.mul_comm 2,pow_mul,pow_mul]
  field_simp

theorem rank (hp : p.Prime) {e j : ℕ} (he0 : 0 < e) (he : e < p) (hj : j < p)
    (z b : ℕ) (x : ℚ) :
    let X := p*x+e
    let k := p*b+j
    A X (p*z) k = mult p (p*z) b j e e X X*A x z b ∧
    B X (p*z) k = mult p (p*z) b j (e-1) (e-1) (X-1) (X-1)*A x z b ∧
    S X (p*z) k = mult p (p*z) b j (e-1) e (X-1) X*A x z b := by
  dsimp only
  have h : p*x+e-1 = p*x+↑(e-1:ℕ) := by rw [Nat.cast_sub he0,Nat.cast_one]; ring
  unfold B S
  rw [h]
  exact ⟨split_term hp he he hj z b x,split_term hp (by omega) (by omega) hj z b x,
    split_term hp (by omega) he hj z b x⟩

theorem inv_local {v : loc hp} (h : IsUnit v) : (v:ℚ)⁻¹ ∈ loc hp := by
  have e := congrArg (loc hp).subtype (Ring.mul_inverse_cancel _ h)
  rw [map_mul,map_one] at e
  change (v:ℚ)*(↑(Ring.inverse v):ℚ)=1 at e
  rw [← eq_inv_of_mul_eq_one_right e]
  exact (Ring.inverse v).property

theorem not_last (hp : p.Prime) {i : ℕ} (hi : i%p ≠ p-1) : ¬p ∣ i+1 := by
  have h := Nat.mod_lt i hp.pos
  intro hd
  have hz := Nat.mod_eq_zero_of_dvd hd
  rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (show i%p+1 < p by omega)] at hz
  omega

theorem lowW_mem (hp : p.Prime) {z : ℕ} (hz : p ∣ z) (b j : ℕ) :
    lowW p z b j ∈ loc hp := by
  refine (loc hp).prod_mem fun i _ => ?_
  split_ifs with h
  · exact (loc hp).one_mem
  have hi := unit_nat hp (not_last hp h)
  have hs : IsUnit ((↑(i+1:ℕ):loc hp)^2+(z:loc hp)^2) := by
    apply unit_shift hp (hi.pow 2)
    rw [add_sub_cancel_left]
    exact dvd_trans (Nat.cast_dvd_cast hz) (dvd_pow_self _ (by decide : 2 ≠ 0))
  simpa using inv_local (hi.mul hs)

theorem mult_mem (hp : p.Prime) {z : ℕ} (hz : p ∣ z) (b j e f : ℕ) {x y : ℚ}
    (hx : x ∈ loc hp) (hy : y ∈ loc hp) : mult p z b j e f x y ∈ loc hp := by
  have h (i : ℕ) : (x-i)^2-(z:ℚ)^2 ∈ loc hp := (loc hp).sub_mem
    ((loc hp).pow_mem ((loc hp).sub_mem hx (natCast_mem _ i)) _) ((loc hp).pow_mem (natCast_mem _ _) _)
  have g (i : ℕ) : y+i+1 ∈ loc hp := (loc hp).add_mem
    ((loc hp).add_mem hy (natCast_mem _ i)) (loc hp).one_mem
  have d : lowD p e z b j x ∈ loc hp := by
    unfold lowD skip
    apply (loc hp).mul_mem
    · refine (loc hp).prod_mem fun i _ => ?_
      split <;> first | exact (loc hp).one_mem | exact h _
    · split <;> first | exact (loc hp).one_mem | exact h _
  refine (loc hp).mul_mem ((loc hp).mul_mem (lowW_mem hp hz b j) d) ?_
  unfold lowU skip
  apply (loc hp).mul_mem
  · refine (loc hp).prod_mem fun i _ => ?_
    split <;> first | exact (loc hp).one_mem | exact g _
  · split <;> first | exact (loc hp).one_mem | exact g _

end
end A726Split

/- Signed complete intervals for any periodic unit-valued function.
The rank-one digit kernel is invariant under whole periods. -/
namespace A726Split
open Finset
noncomputable section
variable {R : Type*} [CommRing R] {g : ℤ → R} {d : ℕ}

def run (g : ℤ → R) (z : ℤ) (d : ℕ) := ∏ i ∈ range d, g (z+i)
theorem run_step (h : ∀ x, g (x+d)=g x) (z : ℤ) : run g (z+1) d=run g z d := by
  cases d with
  | zero => simp [run]
  | succ d =>
    unfold run
    conv_lhs => rw [prod_range_succ]
    conv_rhs => rw [prod_range_succ']
    rw [show z+1+↑d=z+↑(d+1:ℕ) by push_cast; ring,h,Int.natCast_zero,add_zero]
    congr 1
    exact prod_congr rfl fun i _ => by push_cast; congr 1; ring

theorem run_eq (h : ∀ x, g (x+d)=g x) (z : ℤ) : run g z d=run g 0 d := by
  induction z using Int.induction_on with
  | zero => rfl
  | succ n ih => exact (run_step h _).trans ih
  | pred n ih => rw [← run_step h,sub_add_cancel,ih]

theorem run_rev (h : ∀ x, g (x+d)=g x) (z : ℤ) :
    ∏ i ∈ range d, g (z-i)=run g 0 d := by
  rw [← prod_range_reflect (fun i => g (z-i)),← run_eq h (z-d+1)]
  unfold run
  refine prod_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [Int.natCast_sub (by omega),Int.natCast_sub (by omega)]
  push_cast
  ring_nf

def kernel (g : ℤ → R) (x y : ℤ) (i : ℕ) :=
  g (x-i)^2*g (y+i+1)*Ring.inverse (g (i+1))^3

theorem kernel_period (h : ∀ x, g (x+d)=g x) (hu : ∀ x, IsUnit (g x))
    (x y : ℤ) (k : ℕ) :
    ∏ i ∈ range d, kernel g x y (k+i) = 1 := by
  have he (i : ℕ) : kernel g x y (k+i) = g (x-k-i)^2*g (y+k+1+i)*
      (Ring.inverse (g (↑k+1+i)))^3 := by
    unfold kernel
    push_cast
    rw [show x-(↑k+↑i)=x-k-i by ring,show y+(↑k+↑i)+1=y+k+1+i by ring,
      show (↑k:ℤ)+↑i+1=↑k+1+↑i by ring]
  have hi : run g 0 d * ∏ i ∈ range d, Ring.inverse (g (↑k+1+i))=1 := by
    rw [← run_eq h (↑k+1),run,← prod_mul_distrib]
    exact prod_eq_one fun _ _ => Ring.mul_inverse_cancel _ (hu _)
  simp_rw [he,prod_mul_distrib,prod_pow,run_rev h]
  rw [show ∏ i ∈ range d, g (y+k+1+i)=run g 0 d from run_eq h _,
    ← pow_succ,← mul_pow,hi,one_pow]

theorem kernel_extend (h : ∀ x, g (x+d)=g x) (hu : ∀ x, IsUnit (g x))
    (x y : ℤ) (k m : ℕ) :
    ∏ i ∈ range (k+d*m), kernel g x y i = ∏ i ∈ range k, kernel g x y i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,prod_range_add _ (k+d*m),kernel_period h hu,ih,mul_one]

end
end A726Split

/- A genuinely integral formula for the unit-digit multipliers. The
periodic kernel is obtained by reducing the deformation modulo z. -/
namespace A726Split
open A726Local A726Transfer Finset
noncomputable section
variable {p : ℕ} {hp : p.Prime}

def bottom (hp : p.Prime) (z i : ℕ) : loc hp :=
  if i%p=p-1 then 1 else Ring.inverse ((↑(i+1:ℕ):loc hp)*(↑(i+1:ℕ)^2+(z:loc hp)^2))

def body (hp : p.Prime) (z e f : ℕ) (x y : ℤ) (i : ℕ) : loc hp :=
  (if i%p=e then 1 else ((x:loc hp)-i)^2-(z:loc hp)^2)*
  (if i%p=p-1-f then 1 else (y:loc hp)+i+1) * bottom hp z i

def extra (hp : p.Prime) (z b j e f : ℕ) (x y : ℤ) : loc hp :=
  (if e < j then ((x:loc hp)-↑(p*b+e:ℕ))^2-(z:loc hp)^2 else 1) *
  (if p-1-f < j then (y:loc hp)+↑(p*b+(p-1-f):ℕ)+1 else 1)

def multiplier (hp : p.Prime) (z b j e f : ℕ) (x y : ℤ) : loc hp :=
  (∏ i ∈ range (p*b+j), body hp z e f x y i)*extra hp z b j e f x y

theorem bottom_eq (hp : p.Prime) {z : ℕ} (hz : p ∣ z) {i : ℕ} (hi : i%p ≠ p-1) :
    ((↑(i+1:ℕ):loc hp)*(↑(i+1:ℕ)^2+(z:loc hp)^2))*bottom hp z i = 1 := by
  have hu := unit_nat hp (not_last hp hi)
  rw [bottom,if_neg hi]
  apply Ring.mul_inverse_cancel _ (hu.mul _)
  apply unit_shift hp (hu.pow 2)
  rw [add_sub_cancel_left]
  exact dvd_trans (Nat.cast_dvd_cast hz) (dvd_pow_self _ (by decide : 2 ≠ 0))

theorem coe_bottom (hp : p.Prime) {z : ℕ} (hz : p ∣ z) (i : ℕ) :
    (bottom hp z i:ℚ) = if i%p=p-1 then 1 else (((i:ℚ)+1)*(((i:ℚ)+1)^2+(z:ℚ)^2))⁻¹ := by
  split_ifs with hi
  · simp [bottom,hi]
  apply eq_inv_of_mul_eq_one_right
  simpa using congrArg (loc hp).subtype (bottom_eq hp hz hi)

theorem coe_mult (hp : p.Prime) {z : ℕ} (hz : p ∣ z) (b j e f : ℕ) (x y : ℤ) :
    (multiplier hp z b j e f x y:ℚ)=mult p z b j e f x y := by
  change (loc hp).subtype (multiplier hp z b j e f x y) = _
  unfold multiplier body extra mult lowD lowU lowW skip
  simp only [map_mul,map_add,map_sub,map_pow,map_one,map_intCast,map_natCast,map_prod,
    apply_ite (loc hp).subtype,Subring.subtype_apply,coe_bottom hp hz,prod_mul_distrib]
  ring

def mask (hp : p.Prime) (x : ℤ) : loc hp :=
  if (p:ℤ) ∣ x then 1 else (x:loc hp)

theorem mask_unit (hp : p.Prime) (x : ℤ) : IsUnit (mask hp x) := by
  unfold mask
  split
  · exact isUnit_one
  exact unit_int hp ‹_›

theorem down_mod {e : ℕ} (he : e < p) (i : ℕ) (x : ℤ) :
    (p:ℤ) ∣ p*x+e-i ↔ i%p=e := by
  have h : (p:ℤ) ∣ (e:ℤ)-i ↔ i%p=e := by
    rw [← Nat.modEq_iff_dvd]
    exact show i%p=e%p ↔ i%p=e by rw [Nat.mod_eq_of_lt he]
  rw [← h,add_sub_assoc]
  exact (dvd_add_right (dvd_mul_right (p:ℤ) x))

theorem up_mod {f : ℕ} (hf : f < p) (i : ℕ) (x : ℤ) :
    (p:ℤ) ∣ p*x+f+i+1 ↔ i%p=p-1-f := by
  rw [← down_mod (by omega : p-1-f < p) i (-x-1),Int.natCast_sub (by omega),
    Int.natCast_sub (by omega),Int.natCast_one]
  rw [show (p:ℤ)*(-x-1)+(p-1-f)-i = -(p*x+f+i+1) by ring,dvd_neg]

end
end A726Split

/- Reduction of a single unit-digit factor to a complete-interval kernel
under any ring map killing the deformation parameter. -/
namespace A726Split
open A726Local A726Transfer Finset
noncomputable section
variable {p : ℕ} {hp : p.Prime} {R : Type*} [CommRing R]

theorem map_bottom (g : loc hp →+* R) {z : ℕ} (hz : p ∣ z) (h0 : g z = 0) (i : ℕ) :
    g (bottom hp z i) = Ring.inverse (g (mask hp (i+1)))^3 := by
  have hi : (p:ℤ) ∣ (i:ℤ)+1 ↔ i%p=p-1 := by
    simpa using up_mod (show 0 < p from hp.pos) i 0
  by_cases h : i%p=p-1
  · simp [bottom,h,mask,hi.mpr h]
  have hu := (mask_unit hp ((i:ℤ)+1)).map g
  apply (hu.pow 3).mul_left_cancel
  rw [← mul_pow,Ring.mul_inverse_cancel _ hu,one_pow]
  have e := congrArg g (bottom_eq hp hz h)
  simp only [map_mul,map_add,map_pow,h0,zero_pow (by decide : 2 ≠ 0),add_zero,map_one] at e
  rw [mask,if_neg (mt hi.mp h),Int.cast_add,Int.cast_natCast,Int.cast_one]
  rw [Nat.cast_add,Nat.cast_one] at e
  linear_combination e

theorem map_body (g : loc hp →+* R) {z : ℕ} (hz : p ∣ z) (h0 : g z = 0)
    {e f : ℕ} (he : e < p) (hf : f < p) (x : ℤ) (i : ℕ) :
    g (body hp z e f (p*x+e) (p*x+f) i) =
      kernel (g ∘ mask hp) (p*x+e) (p*x+f) i := by
  unfold body kernel
  rw [map_mul,map_mul,map_bottom g hz h0]
  simp only [Function.comp_apply,mask,down_mod he,up_mod hf,apply_ite g,
    map_sub,map_pow,h0,map_one,zero_pow (by decide : 2 ≠ 0),sub_zero,
    Int.cast_sub,Int.cast_add,Int.cast_natCast,Int.cast_one,map_add]
  split_ifs <;> simp

theorem mask_period (g : loc hp →+* R) {d : ℕ} (hd : p ∣ d) (h0 : g d = 0) (x : ℤ) :
    (g ∘ mask hp) (x+d)=(g ∘ mask hp) x := by
  have he : (p:ℤ) ∣ d := Int.natCast_dvd_natCast.mpr hd
  simp only [Function.comp_apply,mask,dvd_add_left he,Int.cast_add,Int.cast_natCast,
    apply_ite g,map_add,h0,add_zero]

theorem mult_run (g : loc hp →+* R) {z d : ℕ}
    (hz : p ∣ z) (h0 : g z=0) (hd : p ∣ d) (hd0 : g d=0)
    {e f : ℕ} (he : e < p) (hf : f < p) (x : ℤ) (k m : ℕ) :
    g (∏ i ∈ range (k+d*m), body hp z e f (p*x+e) (p*x+f) i) =
      g (∏ i ∈ range k, body hp z e f (p*x+e) (p*x+f) i) := by
  rw [map_prod,map_prod]
  simp_rw [map_body g hz h0 he hf]
  exact kernel_extend (mask_period g hd hd0) (fun i => (mask_unit hp i).map g) _ _ _ _

theorem mult_shift (g : loc hp →+* R) {z d : ℕ}
    (hz : p ∣ z) (h0 : g z=0) (hd : p ∣ d) (hd0 : g d=0)
    {e f : ℕ} (he : e < p) (hf : f < p) (x y : ℤ)
    (hxy : g (p*(x:loc hp))=g (p*(y:loc hp)))
    (b c j : ℕ) (hbc : p*b = p*c+d) :
    g (multiplier hp z b j e f (p*x+e) (p*x+f)) =
      g (multiplier hp 0 c j e f (p*y+e) (p*y+f)) := by
  unfold multiplier
  rw [map_mul,map_mul,show p*b+j=p*c+j+d*1 by omega,mult_run g hz h0 hd hd0 he hf]
  have hcast (n : ℕ) : g (↑((p:ℤ)*x+n))=g (↑((p:ℤ)*y+n)) := by
    rw [Int.cast_add,Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_natCast,map_add,map_add,hxy]
  have hbc' : g (↑(p*b:ℕ))=g (↑(p*c:ℕ)) := by rw [hbc,Nat.cast_add,map_add,hd0,add_zero]
  have hbot (i : ℕ) : g (bottom hp z i) = g (bottom hp 0 i) := by
    rw [map_bottom g hz h0,map_bottom g (dvd_zero p) (by simp)]
  congr 1
  · rw [map_prod,map_prod]
    refine prod_congr rfl fun i _ => ?_
    simp only [body,map_mul,apply_ite g,map_pow,map_sub,map_add,hcast,hbot,h0,Nat.cast_zero,map_zero]
  · simp only [extra,map_mul,apply_ite g,map_pow,map_sub,map_add,hcast,h0,Nat.cast_zero,map_zero,
      Nat.cast_add,hbc']

end
end A726Split

/- The exact multiple-of-p transition on all three columns, and its
congruence in both coordinates when the deformation disappears. -/
namespace A726Split
open A726Local A726Transfer A726State A726Digit A726Harm Finset
noncomputable section
variable {p : ℕ} {hp : p.Prime}

abbrev Triple (R : Type*) := R × R × R
def multDigit (hp : p.Prime) (x : loc hp) (z b j : ℕ) (v : Triple (loc hp)) : Triple (loc hp) :=
  let T := (z:loc hp)^2
  let k := p*b+j
  let w := W (a hp) x T k
  if j=0 then (w*v.1,w*v.2.1,w*v.2.2)
  else (left (a hp) x T (k-1)*v.2.2,right (a hp) x T (k-1)*v.2.2,w*v.2.2)

def unitDigit (hp : p.Prime) (x : ℤ) (e z b j : ℕ) (v : Triple (loc hp)) : Triple (loc hp) :=
  let X := (p:ℤ)*x+e
  (multiplier hp z b j e e X X*v.1,
   multiplier hp z b j (e-1) (e-1) (X-1) (X-1)*v.1,
   multiplier hp z b j (e-1) e (X-1) X*v.1)

def trans (hp : p.Prime) (x : ℤ) (e z b j : ℕ) (v : Triple (loc hp)) : Triple (loc hp) :=
  if e=0 then multDigit hp (p*x) z b j v else unitDigit hp x e z b j v

def rat (v : Triple (loc hp)) : Triple ℚ := ((v.1:ℚ),(v.2.1:ℚ),(v.2.2:ℚ))

theorem mult_eval (hp : p.Prime) (x : loc hp) (z b j : ℕ) (hj : j < p)
    (v : Triple (loc hp)) (hv : rat v = A726State.C x z b) :
    rat (multDigit hp (p*x) (p*z) b j v) = A726State.C (↑((p:loc hp)*x)) (p*z) (p*b+j) := by
  simp only [rat,A726State.C,Prod.mk.injEq] at hv
  obtain ⟨h1,h2,h3⟩ := hv
  let X := (p:loc hp)*x
  obtain ⟨l,r,s⟩ := jump x z b
  cases j with
  | zero =>
    simp only [multDigit,if_true,add_zero,rat,A726State.C,Subring.coe_mul,h1,h2,h3]
    exact Prod.ext l.symm (Prod.ext r.symm s.symm)
  | succ j =>
    have h := tailS X (dvd_mul_right p z) _ s j (by omega)
    have h' := tailS X (dvd_mul_right p z) _ s (j+1) hj
    obtain ⟨_,a1,a2⟩ := regular_step X (dvd_mul_right p z) (digit_ne (b:=b) hj)
    have e := next X (p*z) (p*b+j)
    simp only [multDigit,Nat.succ_ne_zero,if_false,← Nat.add_assoc,Nat.add_sub_cancel,
      rat,A726State.C,Subring.coe_mul,h3]
    unfold X at e h
    simp only [Subring.coe_mul] at e h
    exact Prod.ext (by rw [a1,e.1,h,mul_assoc]; rfl)
      (Prod.ext (by rw [a2,e.2.1,h,mul_assoc]; rfl) h'.symm)

theorem trans_eval (hp : p.Prime) (x : ℤ) (e z b j : ℕ) (he : e < p) (hj : j < p)
    (v : Triple (loc hp)) (hv : rat v = A726State.C x z b) :
    rat (trans hp x e (p*z) b j v) = A726State.C ((p:ℚ)*x+e) (p*z) (p*b+j) := by
  unfold trans
  split_ifs with he0
  · subst e
    have h := mult_eval hp (x:loc hp) z b j hj v (by simpa using hv)
    simpa using h
  · have hv' : (v.1:ℚ)=A x z b := congrArg Prod.fst hv
    obtain ⟨l,r,s⟩ := rank hp (Nat.pos_of_ne_zero he0) he hj z b x
    simp only [unitDigit,rat,A726State.C,Subring.coe_mul,coe_mult hp (dvd_mul_right p z),
      Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_one,hv',l,r,s]

theorem den_map {R : Type*} [CommRing R] (g : loc hp →+* R) {z : ℕ} (hz : p ∣ z)
    (h0 : g (z:loc hp) = 0) (y : loc hp) : g (den ((z:loc hp)^2) y)=1 := by
  have hu : IsUnit (1+(z:loc hp)^2*y^2) :=
    unit_one_add hp (dvd_mul_of_dvd_left
      (dvd_trans (Nat.cast_dvd_cast hz) (dvd_pow_self _ (by decide : 2 ≠ 0))) _)
  unfold den
  simpa only [map_mul,map_add,map_one,map_pow,h0,zero_pow (by decide : 2 ≠ 0),zero_mul,
    add_zero,one_mul] using congrArg g (Ring.mul_inverse_cancel _ hu)

theorem W_map {R : Type*} [CommRing R] (g : loc hp →+* R) {z : ℕ} (hz : p ∣ z)
    (h0 : g (z:loc hp)=0) (x : loc hp) (k : ℕ) :
    g (W (a hp) x ((z:loc hp)^2) k) = g (V (a hp) x k) := by
  unfold W V
  rw [map_prod,map_prod]
  exact prod_congr rfl fun i _ => by
    simp only [w,A726Digit.v,map_mul,map_sub,map_pow,h0,zero_pow (by decide : 2 ≠ 0),
      zero_mul,sub_zero,den_map g hz h0,mul_one]

end
end A726Split

/- Congruence of the complete three-column transition against the
undeformed prototype, including a change of both signed upper digits. -/
namespace A726Split
open A726Local A726Transfer A726Digit A726Harm Finset
noncomputable section
variable {p : ℕ} {hp : p.Prime}

def reduce {R : Type*} [CommRing R] (g : loc hp →+* R) (v : Triple (loc hp)) : Triple R :=
  (g v.1,g v.2.1,g v.2.2)

theorem trans_shift (h7 : 7 ≤ p) {z d t : ℕ}
    (hz : p ∣ z) (hz' : p^t ∣ z) (hd : p ∣ d) (hd' : p^t ∣ d)
    {e : ℕ} (he : e < p) (x y : ℤ)
    (hxy : (p:loc hp)^t ∣ p*(x:loc hp)-p*(y:loc hp))
    (b c j : ℕ) (hbc : p*b=p*c+d) (v : Triple (loc hp)) :
    let g := Ideal.Quotient.mk (Ideal.span ({(p:loc hp)^t} : Set (loc hp)))
    reduce g (trans hp x e z b j v) = reduce g (trans hp y e 0 c j v) := by
  let g := Ideal.Quotient.mk (Ideal.span ({(p:loc hp)^t} : Set (loc hp)))
  have eq (a b : loc hp) : g a=g b ↔ (p:loc hp)^t ∣ a-b :=
    Ideal.Quotient.eq.trans Ideal.mem_span_singleton
  have kill (n : ℕ) (hn : p^t ∣ n) : g n=0 := by
    rw [← map_zero g,eq,sub_zero,← Nat.cast_pow]
    exact Nat.cast_dvd_cast hn
  have ed : (p:loc hp)^t ∣ (d:loc hp) := by rw [← Nat.cast_pow]; exact Nat.cast_dvd_cast hd'
  have h0 := kill z hz'
  have ex := (eq _ _).mpr hxy
  dsimp only
  unfold trans
  split_ifs with he0
  · let X := (p:loc hp)*x
    let Y := (p:loc hp)*y
    have ek (n : ℕ) := (eq _ _).mpr (dvd_trans ed (K_length (hp:=hp) h7 n hd))
    have ef (n : ℕ) : g (F (a hp) X (n+d))=g (F (a hp) Y n) :=
      ((eq _ _).mpr (F_length h7 (dvd_mul_right _ _) n hd')).trans ((eq _ _).mpr (F_arg _ hxy _))
    have ew (n : ℕ) : g (W (a hp) X ((z:loc hp)^2) (n+d)) =
        g (W (a hp) Y ((↑(0:ℕ):loc hp)^2) n) := by
      rw [W_map g hz h0,W_map g (dvd_zero p) (by simp),V_eq,V_eq]
      have ex' : g X=g Y := ex
      simp only [map_add,map_sub,map_mul,map_pow,ex',ek,ef]
    have ea (n : ℕ) := (eq _ _).mpr (dvd_trans ed ((reg_zero hp).diff n hd))
    have hw (i : ℕ) : p*b+i=p*c+i+d := by omega
    by_cases hj : j=0
    · simp only [multDigit,hj,if_true,reduce,hw,map_mul]
      exact Prod.ext (congrArg (· * g v.1) (ew _)) (Prod.ext (congrArg (· * g v.2.1) (ew _))
        (congrArg (· * g v.2.2) (ew _)))
    have hn : p*b+j-1=p*c+j-1+d := by omega
    have ew' (n : ℕ) := ew n
    unfold X Y at ew'
    change reduce g _ = reduce g _
    simp only [multDigit,if_neg hj,reduce,hn]
    simp only [show p*b+j=p*c+j+d by omega,
      left,right,map_mul,map_pow,map_add,map_sub,ew',ex,ea,den_map g hz h0,
      den_map g (dvd_zero p) (by simp),h0,kill 0 (dvd_zero _)]
  · have hm := fun {e f : ℕ} (he : e < p) (hf : f < p) =>
      mult_shift g hz h0 hd (kill d hd') he hf x y ex b c j hbc
    have hs (m : ℤ) : (p:ℤ)*m+e-1=p*m+↑(e-1:ℕ) := by
      rw [Int.natCast_sub (by omega),Int.natCast_one]; ring
    have he' : e-1 < p := by omega
    change reduce g _ = reduce g _
    simp only [unitDigit,reduce,hs,map_mul,hm he he,hm he' he',hm he' he]

end
end A726Split

/- The actual ordinary and first output matrices as linear maps.
The first pair is fine plus coarse for A and B. The second pair is the
normalized difference, distributed over the low digits of k. -/
namespace A726Split
open A726Local A726Transfer A726Digit A726Harm Finset
noncomputable section
variable {p : ℕ} {hp : p.Prime}

def matrix (hp : p.Prime) (x : ℤ) (e z b j : ℕ) :
    Triple (loc hp) →ₗ[loc hp] Triple (loc hp) where
  toFun := trans hp x e z b j
  map_add' v w := by
    unfold trans multDigit unitDigit
    split_ifs <;> simp [mul_add]
  map_smul' c v := by
    unfold trans multDigit unitDigit
    split_ifs <;> simp [mul_left_comm]

theorem rank_one (hp : p.Prime) (x : ℤ) (e z b j : ℕ) (he : e ≠ 0)
    (v : Triple (loc hp)) :
    matrix hp x e z b j v = v.1 • matrix hp x e z b j (1,1,1) := by
  change trans _ _ _ _ _ _ _ = _ • trans _ _ _ _ _ _ _
  simp [trans,he,unitDigit,mul_comm]

theorem at_zero (hp : p.Prime) (b j : ℕ) (v : Triple (loc hp)) :
    matrix hp 0 0 0 b j v =
      (if j=0 then v.1 else 0,if j=0 then v.2.1 else 0,v.2.2) := by
  change trans hp 0 0 0 b j v = _
  by_cases h : j=0 <;> simp [trans,multDigit,h,W,w,den,left,right]

abbrev Four (R : Type*) := (R × R) × (R × R)

def first (hp : p.Prime) (h : ℕ → loc hp) (x : ℤ) (e z b j : ℕ)
    (v : Triple (loc hp)) : Four (loc hp) :=
  let t := matrix hp x e z b j v
  if e = 0 then
    if j = 0 then ((t.1+v.1,t.2.1+v.2.1),rows hp h (p*x) (p*b) v.1 v.2.1 v.2.2)
    else ((t.1,t.2.1),(0,0))
  else ((t.1,t.2.1),Ring.inverse (((p:loc hp)*x+e)^2) • (t.1,t.2.1))

def firstMap (hp : p.Prime) (h : ℕ → loc hp) (x : ℤ) (e z b j : ℕ) :
    Triple (loc hp) →ₗ[loc hp] Four (loc hp) where
  toFun := first hp h x e z b j
  map_add' v w := by
    unfold first
    simp only [map_add,Prod.fst_add,Prod.snd_add]
    split_ifs <;> simp [rows,rowA,row4,mul_add]
    abel_nf
    simp
  map_smul' c v := by
    unfold first
    simp only [map_smul]
    split_ifs <;> simp [rows,rowA,row4,mul_add,mul_left_comm]

theorem first_rank (hp : p.Prime) (h : ℕ → loc hp) (x : ℤ) (e z b j : ℕ) (he : e ≠ 0)
    (v : Triple (loc hp)) :
    first hp h x e z b j v = v.1 • first hp h x e z b j (1,1,1) := by
  unfold first
  rw [rank_one hp x e z b j he v]
  simp [he,mul_left_comm]

end
end A726Split

/- Simultaneous precision for the two fine-plus-coarse outputs and the
two normalized difference outputs of the actual first transition. -/
namespace A726Split
open A726Local A726Transfer A726Digit A726Harm Finset
noncomputable section
variable {p : ℕ} {hp : p.Prime}

theorem unit_digit (hp : p.Prime) (x : ℤ) {e : ℕ} (he : e < p) (he0 : e ≠ 0) :
    IsUnit ((p:loc hp)*x+e) :=
  unit_shift hp (unit_nat hp (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero he0) he))
    (by rw [add_sub_cancel_right]; exact dvd_mul_right _ _)

theorem inverse_eq {R : Type*} [CommRing R] (g : loc hp →+* R) {x y : loc hp}
    (hx : IsUnit x) (hy : IsUnit y) (h : g x=g y) :
    g (Ring.inverse x) = g (Ring.inverse y) := by
  apply (hx.map g).mul_left_cancel
  rw [← map_mul,Ring.mul_inverse_cancel _ hx,h,← map_mul,Ring.mul_inverse_cancel _ hy]

def reduce4 {R : Type*} [CommRing R] (g : loc hp →+* R) (v : Four (loc hp)) : Four R :=
  ((g v.1.1,g v.1.2),(g v.2.1,g v.2.2))

theorem first_shift (h7 : 7 ≤ p) {z d t r : ℕ}
    (hz : p ∣ z) (hz' : p^t ∣ z) (hd : p ∣ d) (hd' : p^t ∣ d)
    {h : ℕ → loc hp} (hh : ContinuousAtDepth hp r h) (ht : t ≤ r)
    {e : ℕ} (he : e < p) (x y : ℤ)
    (hxy : (p:loc hp)^t ∣ p*(x:loc hp)-p*(y:loc hp))
    (b c j : ℕ) (hbc : p*b=p*c+d) (v : Triple (loc hp)) :
    let g := Ideal.Quotient.mk (Ideal.span ({(p:loc hp)^t} : Set (loc hp)))
    reduce4 g (first hp h x e z b j v) = reduce4 g (first hp h y e 0 c j v) := by
  let g := Ideal.Quotient.mk (Ideal.span ({(p:loc hp)^t} : Set (loc hp)))
  have eq (a b : loc hp) : g a=g b ↔ (p:loc hp)^t ∣ a-b :=
    Ideal.Quotient.eq.trans Ideal.mem_span_singleton
  have e1 := trans_shift h7 hz hz' hd hd' he x y hxy b c j hbc v
  have a1 : g (matrix hp x e z b j v).1 = g (matrix hp y e 0 c j v).1 := congrArg Prod.fst e1
  have a2 : g (matrix hp x e z b j v).2.1 = g (matrix hp y e 0 c j v).2.1 :=
    congrArg (fun v => v.2.1) e1
  change reduce4 g _ = reduce4 g _
  by_cases h0 : e=0
  · have er := rows_shift h7 hh ht (dvd_mul_right _ _) hxy (dvd_mul_right _ c) hd hd'
      v.1 v.2.1 v.2.2
    rw [← hbc] at er
    have r1 := (eq _ _).mpr er.1
    have r2 := (eq _ _).mpr er.2
    by_cases hj : j=0
    · simp only [first,if_pos h0,if_pos hj,reduce4,map_add,a1,a2,r1,r2]
    · simp only [first,if_pos h0,if_neg hj,reduce4,a1,a2]
  · have ec := inverse_eq g ((unit_digit hp x he h0).pow 2) ((unit_digit hp y he h0).pow 2)
      (by rw [map_pow,map_pow,map_add,map_add,(eq _ _).mpr hxy])
    simp only [first,if_neg h0,reduce4,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,map_mul,a1,a2,ec]

end
end A726Split

/- Summing the integral first map on the actual terminal columns. The
ordinary terms give exact fine-plus-coarse values. The second coordinate
is exactly Phi/Psi at zero low digit, and the exact quotient elsewhere. -/
namespace A726Split
open A726Local A726Transfer A726Digit A726Harm A726State A726Block Finset
noncomputable section
variable {p : ℕ} {hp : p.Prime}

def column (hp : p.Prime) (x : ℤ) (z b : ℕ) : Triple (loc hp) :=
  (AA hp x z b,BB hp x z b,SS hp x z b)

def bulk (hp : p.Prime) (x : ℤ) (e z n : ℕ) : Triple (loc hp) :=
  ∑ b ∈ range n, ∑ j ∈ range p, matrix hp x e (p*z) b j (column hp x z b)

def output (hp : p.Prime) (h : ℕ → loc hp) (x : ℤ) (e z n : ℕ) : Four (loc hp) :=
  ∑ b ∈ range n, ∑ j ∈ range p, first hp h x e (p*z) b j (column hp x z b)

theorem column_eq (h7 : 7 ≤ p) (x : ℤ) {z n b : ℕ} (hz : allowed p z n) (hb : b < n) :
    rat (column hp x z b) = A726State.C x z b := by
  obtain ⟨u,v,w⟩ := realize_local (hp:=hp) h7 x hz hb.le
  exact Prod.ext u (Prod.ext v w)

theorem bulk_eq (h7 : 7 ≤ p) (x : ℤ) {e z n : ℕ} (he : e < p) (hz : allowed p z n) :
    ((bulk hp x e z n).1:ℚ) = sumA (p*x+e) (p*z) (p*n) ∧
    ((bulk hp x e z n).2.1:ℚ) = sumB (p*x+e) (p*z) (p*n) := by
  have sub (m : ℕ) (f : ℕ → loc hp) :
      (↑(∑ i ∈ range m, f i):ℚ) = ∑ i ∈ range m, (f i:ℚ) := map_sum (loc hp).subtype _ _
  have H (b : ℕ) (hb : b ∈ range n) (j : ℕ) (hj : j ∈ range p) :=
    trans_eval hp x e z b j he (mem_range.mp hj) _ (column_eq h7 x hz (mem_range.mp hb))
  unfold bulk sumA sumB
  rw [Nat.mul_comm p n,by_blocks,by_blocks (B _ _)]
  simp only [Prod.fst_sum,Prod.snd_sum,sub]
  constructor
  · refine sum_congr rfl fun b hb => sum_congr rfl fun j hj => ?_
    rw [Nat.mul_comm b p]
    exact congrArg Prod.fst (H b hb j hj)
  · refine sum_congr rfl fun b hb => sum_congr rfl fun j hj => ?_
    rw [Nat.mul_comm b p]
    exact congrArg (fun v => v.2.1) (H b hb j hj)

theorem output_unit (hp : p.Prime) (h : ℕ → loc hp) (x : ℤ) {e : ℕ} (he : e ≠ 0)
    (z n : ℕ) :
    let t := bulk hp x e z n
    output hp h x e z n =
      ((t.1,t.2.1),Ring.inverse (((p:loc hp)*x+e)^2) • (t.1,t.2.1)) := by
  ext <;> simp only [output,first,if_neg he,bulk,Prod.fst_sum,Prod.snd_sum,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,← mul_sum]

theorem output_multiple (hp : p.Prime) (h : ℕ → loc hp) (x : ℤ) (z n : ℕ) :
    let t := bulk hp x 0 z n
    output hp h x 0 z n =
      ((t.1+∑ b ∈ range n, AA hp x z b,t.2.1+∑ b ∈ range n, BB hp x z b),
       (Phi hp h x z n,Psi hp h x z n)) := by
  have elem (b j : ℕ) :
      let v := column hp x z b
      let t := matrix hp x 0 (p*z) b j v
      first hp h x 0 (p*z) b j v =
        ((t.1,t.2.1),(0,0)) +
        if j=0 then ((v.1,v.2.1),rows hp h (p*x) (p*b) v.1 v.2.1 v.2.2) else 0 := by
    by_cases hj : j=0 <;> simp [first,hj]
  unfold output
  simp only [elem,sum_add_distrib,sum_ite_eq',mem_range,if_pos hp.pos]
  ext <;> simp only [bulk,Prod.fst_add,Prod.snd_add,Prod.fst_sum,Prod.snd_sum,sum_const_zero,
    zero_add,column,Phi,Psi,phiA,phi4,rows,← mul_sum]

theorem unit_normal (h7 : 7 ≤ p) (h : ℕ → loc hp) (x : ℤ) {e z n : ℕ}
    (he : e < p) (he0 : e ≠ 0) (hz : allowed p z n) :
    let y := (p:ℚ)*x+e
    let v := output hp h x e z n
    (v.2.1:ℚ)=sumA y (p*z) (p*n)/y^2 ∧ (v.2.2:ℚ)=sumB y (p*z) (p*n)/y^2 := by
  have hI := congrArg (loc hp).subtype (Ring.mul_inverse_cancel _ ((unit_digit hp x he he0).pow 2))
  rw [map_mul,map_one,Subring.subtype_apply,Subring.subtype_apply] at hI
  have hi := eq_inv_of_mul_eq_one_right hI
  obtain ⟨ha,hb⟩ := bulk_eq (hp:=hp) h7 x he hz
  dsimp only
  rw [output_unit hp h x he0]
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Subring.coe_mul,hi,ha,hb,
    Subring.coe_pow,Subring.coe_add,Subring.coe_intCast,Subring.coe_natCast]
  constructor <;> ring

end
end A726Split

/- A finite expansion certificate is insensitive to p^t errors, including
the error in the deformed normalized rows. The leading coefficient is kept. -/
namespace A726Family
open A726Block Finset
variable {R : Type*} [CommRing R] {p t : ℕ} {U : ℕ → Profile R} {f g : Profile R} {a b : R}

theorem Cert.add (hf : Cert p U t f a) (hg : Cert p U t g b) :
    Cert p U t (f+g) (a+b) := by
  obtain ⟨z,c,e,d,h⟩ := hf
  obtain ⟨w,s,k,r,l⟩ := hg
  refine ⟨dvd_add z w,fun m hm j hj => (c m hm j hj).add (s m hm j hj),fun m => e m+k m,
    fun m hm j hj => (d m hm j hj).add (r m hm j hj),?_⟩
  intro i hi hit
  simp only [Pi.add_apply,h i hi hit,l i hi hit,add_smul,smul_add,sum_add_distrib]
  abel

theorem Cert.localize (hf : Cert p U t f a) (hz : (p:R)^t ∣ (g 0).2)
    (he : ∀ i, 0 < i → i < p^t → f i = g i) : Cert p U t g a := by
  have h := (cert_iff.mpr ⟨a,hf⟩).congr hz he
  obtain ⟨_,_,e,d,l⟩ := hf
  exact ⟨hz,(cert_iff.mp h).choose_spec.2.1,e,d,fun i hi hit =>
    (he i hi hit).symm.trans (l i hi hit)⟩

theorem small (p : ℕ) (U : ℕ → Profile R) (t : ℕ) (f : Profile R) :
    Cert p U t ((p:R)^t • f) 0 := by
  induction t using Nat.strong_induction_on generalizing f with
  | h t ih =>
    refine ⟨dvd_mul_right _ _,?_,fun m => if m=0 then f else 0,?_,?_⟩
    · intro m hm j _
      have h := ih m hm ((p:R)^(t-m) • cut p m j f)
      rw [smul_smul,← pow_add,Nat.add_sub_of_le hm.le] at h
      exact cert_iff.mpr ⟨0,h⟩
    · intro m _ j _
      dsimp only
      split
      · subst m; exact Good.trivial _ _ _
      · exact Good.zero _ _ _
    · intro i hi hit
      have hn : 0 < t := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hit; omega
      rw [sum_eq_single_of_mem 0 (mem_range.mpr hn)]
      · simp
      · intro m _ hm
        simp [hm]

theorem Cert.precision (hf : Cert p U t f a) (hz : (p:R)^t ∣ (g 0).2)
    (he : ∀ i, 0 < i → i < p^t →
      (p:R)^t ∣ (g i).1-(f i).1 ∧ (p:R)^t ∣ (g i).2-(f i).2) : Cert p U t g a := by
  have w : ∀ i, ∃ v : R × R, 0 < i → i < p^t → g i = f i+(p:R)^t • v := by
    intro i
    by_cases hi : 0 < i ∧ i < p^t
    · obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := he i hi.1 hi.2
      exact ⟨(x,y),fun _ _ => Prod.ext (sub_eq_iff_eq_add'.mp hx) (sub_eq_iff_eq_add'.mp hy)⟩
    · exact ⟨0,fun h k => (hi ⟨h,k⟩).elim⟩
  obtain ⟨v,hv⟩ := Classical.axiomOfChoice w
  have h := hf.add (small p U t v)
  rw [add_zero] at h
  exact h.localize hz (fun i hi hit => (hv i hi hit).symm)

end A726Family

/- Uniform interpretation of the four first outputs on the actual
Green columns. The ordinary evaluations are exact and the two normalized
deformed evaluations differ by p*z times integral local errors. -/
namespace A726Split
open A726State A726Transfer A726Harm Finset
noncomputable section
variable {p : ℕ} {hp : p.Prime}

theorem all_rows (h7 : 7 ≤ p) {h : ℕ → loc hp} (hh : NormK hp h)
    (x : ℤ) {e z n : ℕ} (he : e < p) (hz : allowed p z n)
    (hm : e=0 → x ≠ 0 ∧ x.natAbs < n ∧ (z=0 ∨ n=z ∧ x<0)) :
    let y := (p:ℚ)*x+e
    let f := sumA y (p*z) (p*n)
    let g := sumB y (p*z) (p*n)
    let c := if e=0 then sumA x z n else 0
    let d := if e=0 then sumB x z n else 0
    let u := output hp h x e z n
    (u.1.1:ℚ)=f+c ∧ (u.1.2:ℚ)=g+d ∧
      ∃ l m : loc hp, (f-c)/y^2=(u.2.1:ℚ)+(p:ℚ)*z*l ∧
        (g-d)/y^2=(u.2.2:ℚ)+(p:ℚ)*z*m := by
  obtain ⟨ha,hb⟩ := bulk_eq (hp:=hp) h7 x he hz
  dsimp only
  by_cases he0 : e=0
  · obtain ⟨hx,hn,hz'⟩ := hm he0
    have H : z=0 ∨ (∃ r : ℕ, z=p^r) ∧ n=z ∧ x<0 := by
      rcases hz' with h|h
      · exact .inl h
      exact hz.imp_right fun d => ⟨d.1,h⟩
    obtain ⟨l,m,hl,hr⟩ := actual h7 hh x z n hx hn H
    subst e
    have sa : (↑(∑ b ∈ range n, AA hp x z b):ℚ)=sumA x z n := by
      rw [show (↑(∑ b ∈ range n, AA hp x z b):ℚ)=∑ b ∈ range n, (AA hp x z b:ℚ)
        from map_sum (loc hp).subtype _ _]
      exact sum_congr rfl fun b h => (realize_local h7 x hz (mem_range.mp h).le).1
    have sb : (↑(∑ b ∈ range n, BB hp x z b):ℚ)=sumB x z n := by
      rw [show (↑(∑ b ∈ range n, BB hp x z b):ℚ)=∑ b ∈ range n, (BB hp x z b:ℚ)
        from map_sum (loc hp).subtype _ _]
      exact sum_congr rfl fun b h => (realize_local h7 x hz (mem_range.mp h).le).2.1
    simp only [Nat.cast_zero,add_zero] at ha hb
    simp only [output_multiple,if_true,Nat.cast_zero,add_zero,Subring.coe_add,ha,hb,sa,sb,
      true_and]
    exact ⟨l,m,hl,hr⟩
  · obtain ⟨u,v⟩ := unit_normal h7 h x he he0 hz
    simp only [if_neg he0,add_zero,sub_zero]
    refine ⟨?_,?_,0,0,?_,?_⟩
    · rw [output_unit hp h x he0]
      exact ha
    · rw [output_unit hp h x he0]
      exact hb
    · simpa using u.symm
    · simpa using v.symm

end
end A726Split

/- Finite digit products, with a separate paired bottom digit. The
rank argument here uses the nonnegative residue only. -/
namespace A726Word
open A726Block A726Family A726Harm A726Transfer A726Split Finset
noncomputable section
variable {p : ℕ} {hp : p.Prime}


abbrev Vec (hp : p.Prime) := Triple (loc hp)
abbrev Out (hp : p.Prime) := Four (loc hp)
def digit (p : ℕ) (x : ℤ) := (x % p).toNat

theorem digit_lt (hp : p.Prime) (x : ℤ) : digit p x < p := by
  have h := Int.emod_lt_of_pos x (show (0:ℤ) < p by exact_mod_cast hp.pos)
  have := hp.pos
  unfold digit
  omega

theorem decomp (hp : p.Prime) (x : ℤ) : (p:ℤ)*(x/p)+digit p x=x := by
  have h := Int.emod_nonneg x (show (p:ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
  rw [digit,Int.toNat_of_nonneg h,add_comm,Int.emod_add_mul_ediv]

def col (hp : p.Prime) (x : ℤ) (z k : ℕ) :=
  matrix hp (x/p) (digit p x) z (k/p) (k%p)
def row (hp : p.Prime) (h : ℕ → loc hp) (x : ℤ) (z k : ℕ) :=
  firstMap hp h (x/p) (digit p x) z (k/p) (k%p)

def chain (hp : p.Prime) : ℕ → ℤ → ℕ → ℕ → Vec hp →ₗ[loc hp] Vec hp
  | 0, _, _, _ => LinearMap.id
  | t+1, x, z, k => (col hp x z k).comp (chain hp t (x/p) (z/p) (k/p))

def piece (hp : p.Prime) (h : ℕ → loc hp) :
    ℕ → ℤ → ℕ → ℕ → Vec hp →ₗ[loc hp] Out hp
  | 0, _, _, _ => 0
  | t+1, x, z, k => (row hp h x z k).comp (chain hp t (x/p) (z/p) (k/p))

def word (hp : p.Prime) (h : ℕ → loc hp) (t : ℕ) (x : ℤ) (z B : ℕ) (v : Vec hp) :=
  ∑ l ∈ range (p^t), piece hp h t x z (B+l) v

theorem chain_split (hp : p.Prime) (m d : ℕ) (x : ℤ) (z k : ℕ) (v : Vec hp) :
    chain hp (m+d) x z k v =
      chain hp m x z k (chain hp d (x/(p:ℤ)^m) (z/p^m) (k/p^m) v) := by
  induction m generalizing x z k with
  | zero => simp [chain]
  | succ m ih =>
    rw [Nat.succ_add,chain,LinearMap.comp_apply,ih,chain,LinearMap.comp_apply,
      Int.ediv_ediv_of_nonneg (by positivity),Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,
      pow_succ' p m,pow_succ' (p:ℤ) m]

theorem piece_split (h : ℕ → loc hp) {m : ℕ} (hm : 0 < m) (d : ℕ)
    (x : ℤ) (z k : ℕ) (v : Vec hp) :
    piece hp h (m+d) x z k v =
      piece hp h m x z k (chain hp d (x/(p:ℤ)^m) (z/p^m) (k/p^m) v) := by
  cases m with
  | zero => omega
  | succ m =>
    rw [Nat.succ_add,piece,LinearMap.comp_apply,chain_split hp m d,
      piece,LinearMap.comp_apply,Int.ediv_ediv_of_nonneg (by positivity),
      Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,pow_succ' p m,pow_succ' (p:ℤ) m]

theorem chain_zero (hp : p.Prime) (t k : ℕ) (hk : k < p^t) (v : Vec hp) :
    chain hp t 0 0 k v = (if k=0 then v.1 else 0,if k=0 then v.2.1 else 0,v.2.2) := by
  induction t generalizing k with
  | zero => simp [chain,show k=0 by rw [pow_zero] at hk; omega]
  | succ t ih =>
    have hk' : k/p < p^t := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by rwa [← pow_succ])
    have eq : k=0 ↔ k%p=0 ∧ k/p=0 := by
      constructor
      · rintro rfl; simp
      · rintro ⟨a,b⟩
        simpa [a,b] using (Nat.div_add_mod k p).symm
    simp only [chain,LinearMap.comp_apply,col,digit,Int.zero_ediv,Int.zero_emod,Int.toNat_zero,
      Nat.zero_div,at_zero,ih _ hk',eq,ite_and]

theorem high_bounds (hp : p.Prime) {t : ℕ} {x : ℤ} (hx : 0 ≤ x) (hx' : x < (p:ℤ)^(t+1)) :
    0 ≤ x/p ∧ x/p < (p:ℤ)^t :=
  ⟨Int.ediv_nonneg hx (by positivity),(Int.ediv_lt_iff_lt_mul
    (by exact_mod_cast hp.pos : (0:ℤ) < p)).mpr (by rwa [← pow_succ])⟩

theorem chain_rank (hp : p.Prime) {t : ℕ} {x : ℤ} (hx : 0 ≤ x) (hx' : x < (p:ℤ)^t)
    (k : ℕ) (v w : Vec hp) (he : v.1=w.1) :
    (chain hp t x 0 k v).1=(chain hp t x 0 k w).1 ∧
    (x ≠ 0 → chain hp t x 0 k v=chain hp t x 0 k w) := by
  induction t generalizing x k with
  | zero => rw [pow_zero] at hx'; exact ⟨he,fun h => by omega⟩
  | succ t ih =>
    obtain ⟨a,b⟩ := high_bounds hp hx hx'
    obtain ⟨c,d⟩ := ih a b (k/p)
    simp only [chain,LinearMap.comp_apply,Nat.zero_div,col]
    by_cases q : x/(p:ℤ)=0
    · by_cases r : digit p x=0
      · have e := decomp hp x
        rw [q,r] at e
        rw [q,r,at_zero,at_zero]
        rw [q] at c
        exact ⟨by simp only [c],by intro; omega⟩
      rw [rank_one _ _ _ _ _ _ r,rank_one _ _ _ _ _ _ r (chain _ _ _ _ _ w),c]
      exact ⟨rfl,fun _ => rfl⟩
    rw [d q]
    exact ⟨rfl,fun _ => rfl⟩

theorem piece_rank (h : ℕ → loc hp) {t : ℕ} {x : ℤ} (hx : 0 < x) (hx' : x < (p:ℤ)^t)
    (k : ℕ) (v w : Vec hp) (he : v.1=w.1) :
    piece hp h t x 0 k v=piece hp h t x 0 k w := by
  cases t with
  | zero => rw [pow_zero] at hx'; omega
  | succ t =>
    obtain ⟨a,b⟩ := high_bounds hp hx.le hx'
    obtain ⟨c,d⟩ := chain_rank hp a b (k/p) v w he
    simp only [piece,LinearMap.comp_apply,Nat.zero_div,row]
    by_cases q : x/(p:ℤ)=0
    · have r : digit p x ≠ 0 := by
        intro e
        have h := decomp hp x
        simp [q,e] at h
        omega
      change first hp h _ _ _ _ _ _ = first hp h _ _ _ _ _ _
      rw [first_rank _ _ _ _ _ _ _ r,first_rank _ _ _ _ _ _ _ r (chain _ _ _ _ _ w),c]
    rw [d q]

end
end A726Word

/- Integral quotients of the digit defects. The quotients are functions
of upper digits only, including at the endpoints. -/
namespace A726Word
open A726Block A726Family A726Harm A726Transfer A726Split Finset
noncomputable section
variable {p : ℕ} {hp : p.Prime}


open scoped Classical
def extract {M : Type*} [AddCommGroup M] [Module (loc hp) M] (a : loc hp) (v : M) : M :=
  if h : ∃ w, v=a • w then h.choose else 0

theorem extracted {M : Type*} [AddCommGroup M] [Module (loc hp) M] (a : loc hp) (v : M)
    (h : ∃ w, v=a • w) : v=a • extract a v := by
  rw [extract,dif_pos h]; exact h.choose_spec

theorem shift_data (hp : p.Prime) {d B : ℕ} {x y : ℤ} (hd : 0 < d)
    (hxy : (p:ℤ)^d ∣ x-y) (hb : p^d ∣ B) (l : ℕ) :
    digit p x=digit p y ∧ (p:loc hp)^d ∣ p*((x/(p:ℤ):ℤ):loc hp)-p*((y/(p:ℤ):ℤ):loc hp) ∧
    (B+l)%p=l%p ∧ p*((B+l)/p)=p*(l/p)+B := by
  have h : (p:ℤ) ∣ x-y := dvd_trans (dvd_pow_self _ hd.ne') hxy
  have he : digit p x=digit p y :=
    congrArg Int.toNat (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h))
  have hB : p ∣ B := dvd_trans (dvd_pow_self _ hd.ne') hb
  have hm : (B+l)%p=l%p := by
    obtain ⟨a,rfl⟩ := hB
    rw [Nat.mul_add_mod]
  refine ⟨he,?_,hm,?_⟩
  · have H : (p:ℤ)*(x/p)-p*(y/p)=x-y := by
      have u := decomp hp x
      rw [he] at u
      have w := decomp hp y
      omega
    rw [← H] at hxy
    simpa only [Int.cast_pow,Int.cast_natCast,Int.cast_sub,Int.cast_mul] using
      (Int.cast_dvd_cast (α:=loc hp) _ _ hxy)
  · have a := Nat.div_add_mod (B+l) p
    have b := Nat.div_add_mod l p
    omega

theorem col_change (h7 : 7 ≤ p) {d B z : ℕ} {x y : ℤ} (hd : 0 < d)
    (hxy : (p:ℤ)^d ∣ x-y) (hb : p^d ∣ B) (hz : p^d ∣ z) (l : ℕ) (v : Vec hp) :
    let D := col hp x z (B+l) v-col hp y 0 l v
    D=(p:loc hp)^d • extract ((p:loc hp)^d) D := by
  obtain ⟨he,hu,hj,hb'⟩ := shift_data hp hd hxy hb l
  have e := trans_shift h7 (dvd_trans (dvd_pow_self _ hd.ne') hz) hz
    (dvd_trans (dvd_pow_self _ hd.ne') hb) hb (digit_lt hp y) _ _ hu _ _ (l%p) hb' v
  apply extracted
  unfold col
  rw [he,hj]
  simp only [reduce,Prod.mk.injEq,Ideal.Quotient.eq,Ideal.mem_span_singleton] at e
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := e
  exact ⟨(a,b,c),Prod.ext ha (Prod.ext hb hc)⟩

theorem row_change (h7 : 7 ≤ p) {h : ℕ → loc hp} {r d B z : ℕ} {x y : ℤ}
    (hh : ContinuousAtDepth hp r h) (ht : d ≤ r) (hd : 0 < d)
    (hxy : (p:ℤ)^d ∣ x-y) (hb : p^d ∣ B) (hz : p^d ∣ z) (l : ℕ) (v : Vec hp) :
    let D := row hp h x z (B+l) v-row hp h y 0 l v
    D=(p:loc hp)^d • extract ((p:loc hp)^d) D := by
  obtain ⟨he,hu,hj,hb'⟩ := shift_data hp hd hxy hb l
  have e := first_shift h7 (dvd_trans (dvd_pow_self _ hd.ne') hz) hz
    (dvd_trans (dvd_pow_self _ hd.ne') hb) hb hh ht (digit_lt hp y) _ _ hu _ _ (l%p) hb' v
  apply extracted
  unfold row
  rw [he,hj]
  simp only [reduce4,Prod.mk.injEq,Ideal.Quotient.eq,Ideal.mem_span_singleton] at e
  obtain ⟨⟨⟨a,ha⟩,⟨b,hb⟩⟩,⟨c,hc⟩,⟨d,hd⟩⟩ := e
  exact ⟨((a,b),(c,d)),Prod.ext (Prod.ext ha hb) (Prod.ext hc hd)⟩

end
end A726Word

/- A telescope with actual lower digits and prototype upper digits.
At zero depth the first row is part of the prototype. -/
namespace A726Word
open A726Block A726Family A726Harm A726Transfer A726Split Finset
noncomputable section
variable {p : ℕ} {hp : p.Prime}


theorem down_int (hp : p.Prime) {t m : ℕ} (hm : m ≤ t) {x y : ℤ}
    (hxy : (p:ℤ)^t ∣ x-y) :
    (p:ℤ)^(t-m) ∣ x/(p:ℤ)^m-y/(p:ℤ)^m := by
  obtain ⟨a,ha⟩ := hxy
  rw [show (p:ℤ)^t=(p:ℤ)^m*p^(t-m) by rw [← pow_add,Nat.add_sub_of_le hm],mul_assoc] at ha
  have h : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [sub_eq_iff_eq_add'.mp ha,Int.add_mul_ediv_left _ _ (pow_ne_zero _ h),add_sub_cancel_left]
  exact dvd_mul_right _ _

theorem down_nat (hp : p.Prime) {t m B : ℕ} (hm : m ≤ t) (hb : p^t ∣ B) :
    p^(t-m) ∣ B/p^m := by
  obtain ⟨a,ha⟩ := hb
  rw [show p^t=p^m*p^(t-m) by rw [← pow_add,Nat.add_sub_of_le hm],mul_assoc] at ha
  rw [ha,Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
  exact dvd_mul_right _ _

theorem add_div (hp : p.Prime) {m B : ℕ} (hb : p^m ∣ B) (l : ℕ) :
    (B+l)/p^m=B/p^m+l/p^m := by
  obtain ⟨a,rfl⟩ := hb
  rw [Nat.mul_add_div (pow_pos hp.pos _),Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]

def suffix (hp : p.Prime) (t m : ℕ) (y : ℤ) (l : ℕ) (v : Vec hp) :=
  chain hp (t-m) (y/(p:ℤ)^m) 0 (l/p^m) v

def stage (hp : p.Prime) (h : ℕ → loc hp) (t m : ℕ) (x y : ℤ) (z B l : ℕ) (v : Vec hp) :=
  if m=0 then piece hp h t y 0 l v
  else piece hp h m x z (B+l) (suffix hp t m y l v)

def defect (hp : p.Prime) (d : ℕ) (x y : ℤ) (z B l : ℕ) (v : Vec hp) : Vec hp :=
  let w := chain hp (d-1) (y/p) 0 (l/p) v
  extract ((p:loc hp)^d) (col hp x z (B+l) w-col hp y 0 l w)

def high (hp : p.Prime) (t m : ℕ) (x y : ℤ) (z B l : ℕ) (v : Vec hp) :=
  defect hp (t-m) (x/(p:ℤ)^m) (y/(p:ℤ)^m) (z/p^m) (B/p^m) l v

def err (hp : p.Prime) (h : ℕ → loc hp) (t m : ℕ) (x y : ℤ) (z B l : ℕ) (v : Vec hp) :=
  if m=0 then extract ((p:loc hp)^t)
    (stage hp h t 1 x y z B l v-stage hp h t 0 x y z B l v)
  else piece hp h m x z (B+l) (high hp t m x y z B (l/p^m) v)

theorem suffix_succ (hp : p.Prime) (t m : ℕ) (y : ℤ) (l : ℕ) (v : Vec hp) :
    suffix hp t (m+1) y l v =
      chain hp (t-m-1) (y/(p:ℤ)^m/p) 0 (l/p^m/p) v := by
  rw [suffix,Int.ediv_ediv_of_nonneg (by positivity),Nat.div_div_eq_div_mul,
    ← pow_succ,← pow_succ,Nat.sub_sub]

theorem step_zero (h7 : 7 ≤ p) {h : ℕ → loc hp} {r t B z : ℕ} {x y : ℤ}
    (hh : ContinuousAtDepth hp r h) (ht : t ≤ r) (ht0 : 0 < t)
    (hxy : (p:ℤ)^t ∣ x-y) (hb : p^t ∣ B) (hz : p^t ∣ z) (l : ℕ) (v : Vec hp) :
    stage hp h t 1 x y z B l v-stage hp h t 0 x y z B l v =
      (p:loc hp)^t • err hp h t 0 x y z B l v := by
  cases t with
  | zero => omega
  | succ t =>
    simp only [err,stage,one_ne_zero,if_false,if_true,piece,LinearMap.comp_apply,
      suffix,pow_one,Nat.add_sub_cancel,Nat.zero_div,chain,LinearMap.id_apply]
    exact row_change h7 hh ht ht0 hxy hb hz l _


theorem step_pos (h7 : 7 ≤ p) (h : ℕ → loc hp) {t m B z : ℕ} {x y : ℤ}
    (hm : 0 < m) (hmt : m < t)
    (hxy : (p:ℤ)^t ∣ x-y) (hb : p^t ∣ B) (hz : p^t ∣ z) (l : ℕ) (v : Vec hp) :
    stage hp h t (m+1) x y z B l v-stage hp h t m x y z B l v =
      (p:loc hp)^(t-m) • err hp h t m x y z B l v := by
  have e := col_change h7 (Nat.sub_pos_of_lt hmt) (down_int hp hmt.le hxy)
    (down_nat hp hmt.le hb) (down_nat hp hmt.le hz) (l/p^m) (suffix hp t (m+1) y l v)
  have eq : suffix hp t m y l v =
      col hp (y/(p:ℤ)^m) 0 (l/p^m) (suffix hp t (m+1) y l v) := by
    rw [suffix_succ,suffix]
    conv_lhs => rw [show t-m=t-m-1+1 by omega,chain,LinearMap.comp_apply,Nat.zero_div]
  simp only [stage,err,if_neg hm.ne',if_neg (Nat.succ_ne_zero m)]
  rw [piece_split h hm 1,chain,LinearMap.comp_apply,chain,LinearMap.id_apply,
    add_div hp (dvd_trans (pow_dvd_pow _ hmt.le) hb),eq,← map_sub]
  rw [e,map_smul,suffix_succ]
  rfl

theorem telescope (h7 : 7 ≤ p) {h : ℕ → loc hp} {r t B z : ℕ} {x y : ℤ}
    (hh : ContinuousAtDepth hp r h) (ht : t ≤ r) (ht0 : 0 < t)
    (hxy : (p:ℤ)^t ∣ x-y) (hb : p^t ∣ B) (hz : p^t ∣ z) (l : ℕ) (v : Vec hp) :
    piece hp h t x z (B+l) v-piece hp h t y 0 l v =
      ∑ m ∈ range t, (p:loc hp)^(t-m) • err hp h t m x y z B l v := by
  have H := sum_range_sub (fun m => stage hp h t m x y z B l v) t
  have e : stage hp h t t x y z B l v = piece hp h t x z (B+l) v := by
    simp [stage,ht0.ne',suffix,chain]
  rw [e,show stage hp h t 0 x y z B l v=piece hp h t y 0 l v by simp [stage]] at H
  rw [← H]
  refine sum_congr rfl fun m hm => ?_
  by_cases h0 : m=0
  · subst m
    exact step_zero h7 hh ht ht0 hxy hb hz l v
  exact step_pos h7 h (Nat.pos_of_ne_zero h0) (mem_range.mp hm) hxy hb hz l v


end
end A726Word

/- Regroup the telescope and actual words into smaller words, with
one new terminal vector per choice of the upper digits of k. -/
namespace A726Word
open A726Block A726Family A726Harm A726Transfer A726Split Finset
noncomputable section
variable {p : ℕ} {hp : p.Prime}


theorem split_sum {M : Type*} [AddCommMonoid M] (p : ℕ) {m t : ℕ} (hm : m ≤ t)
    (f : ℕ → M) :
    ∑ l ∈ range (p^t), f l =
      ∑ b ∈ range (p^(t-m)), ∑ j ∈ range (p^m), f (b*p^m+j) := by
  conv_lhs => rw [show p^t=p^(t-m)*p^m by rw [← pow_add,Nat.sub_add_cancel hm]]
  generalize p^(t-m) = n
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ _ n]

theorem grouped (h : ℕ → loc hp) {m t : ℕ} (hm : m ≤ t)
    (x : ℤ) (z B : ℕ) (w : ℕ → Vec hp) :
    ∑ l ∈ range (p^t), piece hp h m x z (B+l) (w (l/p^m)) =
      ∑ b ∈ range (p^(t-m)), word hp h m x z (B+b*p^m) (w b) := by
  rw [split_sum p hm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun j hj => ?_
  rw [← Nat.add_assoc,Nat.mul_comm b, Nat.mul_add_div (pow_pos hp.pos _),
    Nat.div_eq_of_lt (mem_range.mp hj),Nat.add_zero]

def errorSum (hp : p.Prime) (h : ℕ → loc hp) (t m : ℕ) (x y : ℤ) (z B : ℕ) (v : Vec hp) :=
  ∑ l ∈ range (p^t), err hp h t m x y z B l v

theorem errors_group (h : ℕ → loc hp) {m t : ℕ} (hm : 0 < m) (hmt : m ≤ t)
    (x y : ℤ) (z B : ℕ) (v : Vec hp) :
    errorSum hp h t m x y z B v =
      ∑ b ∈ range (p^(t-m)), word hp h m x z (B+b*p^m) (high hp t m x y z B b v) := by
  simp only [errorSum,err,if_neg hm.ne']
  exact grouped h hmt x z B (fun b => high hp t m x y z B b v)

def upper (hp : p.Prime) (t m : ℕ) (x : ℤ) (z B b : ℕ) (v : Vec hp) :=
  chain hp (t-m) (x/(p:ℤ)^m) (z/p^m) (B/p^m+b) v

theorem word_group (h : ℕ → loc hp) {m t : ℕ} (hm : 0 < m) (hmt : m ≤ t)
    (x : ℤ) (z B : ℕ) (hb : p^t ∣ B) (v : Vec hp) :
    word hp h t x z B v =
      ∑ b ∈ range (p^(t-m)), word hp h m x z (B+b*p^m) (upper hp t m x z B b v) := by
  rw [← grouped h hmt x z B (fun b => upper hp t m x z B b v)]
  refine sum_congr rfl fun l _ => ?_
  have e := piece_split h hm (t-m) x z (B+l) v
  rw [Nat.add_sub_of_le hmt,add_div hp (dvd_trans (pow_dvd_pow _ hmt) hb)] at e
  exact e

theorem expansion (h7 : 7 ≤ p) {h : ℕ → loc hp} {r t B z : ℕ} {x y : ℤ}
    (hh : ContinuousAtDepth hp r h) (ht : t ≤ r) (ht0 : 0 < t)
    (hxy : (p:ℤ)^t ∣ x-y) (hb : p^t ∣ B) (hz : p^t ∣ z) (v : Vec hp) :
    word hp h t x z B v-word hp h t y 0 0 v =
      ∑ m ∈ range t, (p:loc hp)^(t-m) • errorSum hp h t m x y z B v := by
  simp only [word,zero_add,← sum_sub_distrib,telescope h7 hh ht ht0 hxy hb hz,
    errorSum,smul_sum]
  rw [sum_comm]


theorem zero_word (h7 : 7 ≤ p) (h : ℕ → loc hp) (t : ℕ) (v : Vec hp) :
    let w := word hp h (t+1) 0 0 0 v
    (p:loc hp)^(t+1) ∣ w.2.1 ∧ (p:loc hp)^(t+1) ∣ w.2.2 := by
  have e : (word hp h (t+1) 0 0 0 v).2 =
      ∑ b ∈ range (p^t), rows hp h 0 (p*b)
        (if b=0 then v.1 else 0) (if b=0 then v.2.1 else 0) v.2.2 := by
    rw [word,split_sum p (show 1 ≤ t+1 by omega),Nat.add_sub_cancel,pow_one,Prod.snd_sum]
    refine sum_congr rfl fun b hb => ?_
    rw [Prod.snd_sum,sum_eq_single_of_mem 0 (mem_range.mpr hp.pos)]
    · simp only [zero_add,add_zero,piece,LinearMap.comp_apply,row,digit,Int.zero_ediv,
        Int.zero_emod,Int.toNat_zero,Nat.zero_div,Nat.mul_div_cancel _ hp.pos,
        Nat.mul_mod_left,chain_zero hp _ _ (mem_range.mp hb)]
      change (first hp h 0 0 0 b 0 _).2=_
      simp [first]
    · intro j hj hj0
      rw [zero_add,Nat.mul_comm b]
      simp only [piece,LinearMap.comp_apply,row,digit,Int.zero_ediv,Int.zero_emod,
        Int.toNat_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt (mem_range.mp hj)]
      change (first hp h 0 0 0 _ j _).2=_
      simp [first,hj0]
  dsimp only
  rw [e]
  exact zero_prefix h7 h t _ _ _


end
end A726Word

/- The normalized pair vanishes at an aligned boundary, after any
linear combination of the two states. -/
namespace A726Word
open A726Block A726Family A726Harm A726Transfer A726Split Finset
noncomputable section
variable {p : ℕ} {hp : p.Prime}


def mix (a b : loc hp) : Out hp →ₗ[loc hp] (loc hp × loc hp) where
  toFun v := (a*v.1.1+b*v.1.2,a*v.2.1+b*v.2.2)
  map_add' v w := by simp [mul_add]; constructor <;> ring
  map_smul' c v := by simp [mul_add,mul_left_comm]

theorem boundary (h7 : 7 ≤ p) {h : ℕ → loc hp} {r t : ℕ}
    (hh : ContinuousAtDepth hp r h) (ht : t ≤ r) (a b : loc hp)
    {x : ℤ} {B z : ℕ} (hx : (p:ℤ)^t ∣ x) (hb : p^t ∣ B) (hz : p^t ∣ z) (v : Vec hp) :
    (p:loc hp)^t ∣ (mix a b (word hp h t x z B v)).2 := by
  induction t using Nat.strong_induction_on generalizing x B z v with
  | h t ih =>
    by_cases ht0 : t=0
    · simp [ht0]
    have hw : (p:loc hp)^t ∣ (mix a b (word hp h t 0 0 0 v)).2 := by
      cases t with
      | zero => contradiction
      | succ t =>
        obtain ⟨u,w⟩ := zero_word h7 h t v
        exact dvd_add (dvd_mul_of_dvd_right u _) (dvd_mul_of_dvd_right w _)
    have E := expansion h7 hh ht (Nat.pos_of_ne_zero ht0) (show (p:ℤ)^t ∣ x-0 by simpa)
      hb hz v
    rw [sub_eq_iff_eq_add.mp E,map_add,Prod.snd_add,map_sum,Prod.snd_sum]
    refine dvd_add (dvd_sum fun m hm => ?_) hw
    have hmt := mem_range.mp hm
    rw [map_smul,Prod.smul_snd,smul_eq_mul]
    have he : (p:loc hp)^m ∣ (mix a b (errorSum hp h t m x 0 z B v)).2 := by
      by_cases hm0 : m=0
      · simp [hm0]
      rw [errors_group h (Nat.pos_of_ne_zero hm0) hmt.le,map_sum,Prod.snd_sum]
      have d := pow_dvd_pow p hmt.le
      exact dvd_sum fun j _ => ih m hmt (hmt.le.trans ht)
        (dvd_trans (pow_dvd_pow _ hmt.le) hx)
        (dvd_add (dvd_trans d hb) (dvd_mul_left _ j)) (dvd_trans d hz) _
    have D := mul_dvd_mul_left ((p:loc hp)^(t-m)) he
    rwa [← pow_add,Nat.sub_add_cancel hmt.le] at D

end
end A726Word

/- Both directions of traversal. The upper x digits are fixed only
on the punctured interior. A terminal at the boundary may be different. -/
namespace A726Word
open A726Block A726Family A726Harm A726Transfer A726Split Finset
noncomputable section
variable {p : ℕ} {hp : p.Prime}


structure Rule (hp : p.Prime) where
  neg : Bool
  a : loc hp
  b : loc hp
  u : loc hp

variable (s : Rule hp)

def point (A : ℤ) (i : ℕ) : ℤ := A + if s.neg then -(i:ℤ) else i

theorem point_add (A : ℤ) (i j : ℕ) : point s A (i+j)=point s (point s A i) j := by
  unfold point
  split <;> push_cast <;> ring

theorem aligned {m : ℕ} {A : ℤ} (hA : (p:ℤ)^m ∣ A) (b : ℕ) :
    (p:ℤ)^m ∣ point s A (b*p^m) := by
  unfold point
  push_cast
  exact dvd_add hA (by split <;> simp)

theorem point_diff {t : ℕ} {A C : ℤ} (hA : (p:ℤ)^t ∣ A) (hC : (p:ℤ)^t ∣ C) (i : ℕ) :
    (p:ℤ)^t ∣ point s A i-point s C i := by
  rw [point,point,add_sub_add_right_eq_sub]
  exact dvd_sub hA hC

def canon (t : ℕ) : ℤ := if s.neg then (p:ℤ)^t else 0

theorem canon_dvd (t : ℕ) : (p:ℤ)^t ∣ canon s t := by unfold canon; split <;> simp

theorem canon_range {t i : ℕ} (hi : 0 < i) (hit : i < p^t) :
    0 < point s (canon s t) i ∧ point s (canon s t) i < (p:ℤ)^t := by
  have h : (i:ℤ) < (p:ℤ)^t := by exact_mod_cast hit
  unfold point canon
  split <;> omega

theorem fixed {m : ℕ} {A : ℤ} (hA : (p:ℤ)^m ∣ A) (b : ℕ) :
    ∃ q : ℤ, ∀ i, 0 < i → i < p^m →
      point s A (b*p^m+i)/(p:ℤ)^m=q := by
  obtain ⟨q,hq⟩ := dvd_sub (aligned s hA b) (canon_dvd s m)
  refine ⟨q,fun i hi hit => ?_⟩
  have he : point s A (b*p^m+i)=point s (canon s m) i+(p:ℤ)^m*q := by
    rw [point_add,← hq]
    unfold point
    abel
  obtain ⟨u,w⟩ := canon_range s hi hit
  rw [he,Int.add_mul_ediv_left _ _ (by omega),Int.ediv_eq_zero_of_lt u.le w,zero_add]

def paint (i : ℕ) : Out hp →ₗ[loc hp] (loc hp × loc hp) :=
  s.u^i • mix s.a s.b

def prof (h : ℕ → loc hp) (t : ℕ) (A : ℤ) (z B : ℕ) (v : Vec hp) : Profile (loc hp) :=
  fun i => paint s i (word hp h t (point s A i) z B v)

def GoodAt (h : ℕ → loc hp) (U : ℕ → Profile (loc hp)) (m : ℕ) :=
  ∀ (A : ℤ) (z B : ℕ) (v : Vec hp), (p:ℤ)^m ∣ A → p^m ∣ z → p^m ∣ B →
    Good p U m (prof s h m A z B v)

theorem vary {h : ℕ → loc hp} {U : ℕ → Profile (loc hp)} {m : ℕ} (ih : GoodAt s h U m)
    {A : ℤ} {z B : ℕ} (hA : (p:ℤ)^m ∣ A) (hz : p^m ∣ z) (hb : p^m ∣ B)
    (b : ℕ) (w : ℕ → Vec hp) (hw : ∃ v, ∀ i, 0 < i → i < p^m → w (b*p^m+i)=v) :
    Good p U m (cut p m b (fun i => prof s h m A z B (w i) i)) := by
  obtain ⟨v,hv⟩ := hw
  have e (u : Vec hp) := (ih _ _ _ u (aligned s hA b) hz hb).smul (s.u^(b*p^m))
  refine (e v).congr ?_ ?_
  · have a := (cert_iff.mp (e (w (b*p^m+0)))).choose_spec.1
    simp only [cut,prof,paint,LinearMap.smul_apply,point_add,pow_add,mul_smul]
    simpa only [prof,paint,LinearMap.smul_apply,Pi.smul_apply] using a
  · intro i hi hit
    simp only [cut,hv i hi hit,prof,paint,LinearMap.smul_apply,Pi.smul_apply,
      point_add,pow_add,mul_smul]

theorem good_sum {U : ℕ → Profile (loc hp)} {m : ℕ} (n : ℕ)
    (f : ℕ → Profile (loc hp)) (hf : ∀ j, Good p U m (f j)) :
    Good p U m (fun i => ∑ j ∈ range n, f j i) := by
  induction n with
  | zero => simp only [range_zero,sum_empty]; exact Good.zero p U m
  | succ n ih =>
    simp only [sum_range_succ]
    exact ih.add (hf n)

end
end A726Word

/- All restrictions of a word and of its weighted-error coefficients
are good if lower words are good. No condition is put on the terminal
at the slice origin. -/
namespace A726Word
open A726Block A726Family A726Harm A726Transfer A726Split Finset
noncomputable section
variable {p : ℕ} {hp : p.Prime}


variable (s : Rule hp) {h : ℕ → loc hp} {U : ℕ → Profile (loc hp)}
  {m t : ℕ} {A : ℤ} {z B : ℕ}

theorem lower_B (hmt : m ≤ t) (hb : p^t ∣ B) (j : ℕ) : p^m ∣ B+j*p^m :=
  dvd_add (dvd_trans (pow_dvd_pow p hmt) hb) (dvd_mul_left _ _)

theorem restrict_word (ih : GoodAt s h U m) (hmt : m < t)
    (hA : (p:ℤ)^t ∣ A) (hz : p^t ∣ z) (hb : p^t ∣ B) (v : Vec hp) (b : ℕ) :
    Good p U m (cut p m b (prof s h t A z B v)) := by
  by_cases hm : m=0
  · subst m; exact Good.trivial _ _ _
  have ha := dvd_trans (pow_dvd_pow _ hmt.le) hA
  obtain ⟨q,hq⟩ := fixed s ha b
  let w := fun j i => upper hp t m (point s A i) z B j v
  have g (j : ℕ) := vary s ih ha (dvd_trans (pow_dvd_pow _ hmt.le) hz) (lower_B hmt.le hb j)
    b (w j) ⟨chain hp (t-m) q (z/p^m) (B/p^m+j) v,fun i hi hit => by
      simp only [w,upper,hq i hi hit]⟩
  have E := good_sum (p^(t-m)) (fun j => cut p m b
    (fun i => prof s h m A z (B+j*p^m) (w j i) i)) g
  unfold cut prof
  simp only [word_group h (Nat.pos_of_ne_zero hm) hmt.le _ z B hb v,map_sum]
  exact E

def errProf (h : ℕ → loc hp) (t m : ℕ) (A : ℤ) (z B : ℕ) (v : Vec hp) : Profile (loc hp) :=
  fun i => paint s i (errorSum hp h t m (point s A i) (point s (canon s t) i) z B v)

theorem restrict_error (ih : GoodAt s h U m) (hmt : m < t)
    (hA : (p:ℤ)^t ∣ A) (hz : p^t ∣ z) (hb : p^t ∣ B) (v : Vec hp) (b : ℕ) :
    Good p U m (cut p m b (errProf s h t m A z B v)) := by
  by_cases hm : m=0
  · subst m; exact Good.trivial _ _ _
  have ha := dvd_trans (pow_dvd_pow _ hmt.le) hA
  obtain ⟨q,hq⟩ := fixed s ha b
  obtain ⟨r,hr⟩ := fixed s (dvd_trans (pow_dvd_pow _ hmt.le) (canon_dvd s t)) b
  let w := fun j i => high hp t m (point s A i) (point s (canon s t) i) z B j v
  have g (j : ℕ) := vary s ih ha (dvd_trans (pow_dvd_pow _ hmt.le) hz) (lower_B hmt.le hb j)
    b (w j) ⟨defect hp (t-m) q r (z/p^m) (B/p^m) j v,fun i hi hit => by
      simp only [w,high,hq i hi hit,hr i hi hit]⟩
  have E := good_sum (p^(t-m)) (fun j => cut p m b
    (fun i => prof s h m A z (B+j*p^m) (w j i) i)) g
  unfold cut errProf
  simp only [errors_group h (Nat.pos_of_ne_zero hm) hmt.le,map_sum]
  exact E

theorem profile_change (h7 : 7 ≤ p) {r : ℕ} (hh : ContinuousAtDepth hp r h)
    (ht : t ≤ r) (ht0 : 0 < t) (hA : (p:ℤ)^t ∣ A) (hz : p^t ∣ z) (hb : p^t ∣ B)
    (v : Vec hp) (i : ℕ) :
    prof s h t A z B v i-prof s h t (canon s t) 0 0 v i =
      ∑ m ∈ range t, (p:loc hp)^(t-m) • errProf s h t m A z B v i := by
  rw [prof,prof,← map_sub,expansion h7 hh ht ht0 (point_diff s hA (canon_dvd s t) i) hb hz v,
    map_sum]
  exact sum_congr rfl fun m _ => map_smul _ _ _

end
end A726Word

/- One simultaneous strong induction for both orientations. Compare
both the actual word and its reference to the same positive residue.
Only the positive residue needs exact rank one. -/
namespace A726Word
open A726Block A726Family A726Harm A726Transfer A726Split Finset
noncomputable section
variable {p : ℕ} {hp : p.Prime}


variable (s : Rule hp) {h : ℕ → loc hp} {U : ℕ → Profile (loc hp)}
  {r t : ℕ}

def ones (hp : p.Prime) : Vec hp := (1,1,1)

def Realizes (h : ℕ → loc hp) (U : ℕ → Profile (loc hp)) (r : ℕ) :=
  ∀ t, 0 < t → t ≤ r → ∃ C : ℤ, (p:ℤ)^t ∣ C ∧
    ∀ i, 0 < i → i < p^t → prof s h t C 0 0 (ones hp) i=U t i

theorem canon_rank (h : ℕ → loc hp) (t i : ℕ) (hi : 0 < i) (hit : i < p^t) (v : Vec hp) :
    prof s h t (canon s t) 0 0 v i=prof s h t (canon s t) 0 0 (v.1 • ones hp) i := by
  obtain ⟨a,b⟩ := canon_range s hi hit
  apply congrArg (paint s i)
  refine sum_congr rfl fun j _ => piece_rank h a b _ _ _ ?_
  simp [ones]

theorem prof_smul (h : ℕ → loc hp) (t : ℕ) (C : ℤ) (z B : ℕ) (a : loc hp)
    (v : Vec hp) (i : ℕ) : prof s h t C z B (a • v) i=a • prof s h t C z B v i := by
  simp only [prof,word,map_smul,← smul_sum]

theorem cert_words (h7 : 7 ≤ p) (hh : ContinuousAtDepth hp r h) (hu : Realizes s h U r)
    (ht : t ≤ r) (A : ℤ) (z B : ℕ) (v : Vec hp)
    (hA : (p:ℤ)^t ∣ A) (hz : p^t ∣ z) (hb : p^t ∣ B) :
    Cert p U t (prof s h t A z B v) v.1 := by
  induction t using Nat.strong_induction_on generalizing A z B v with
  | h t ih =>
    by_cases ht0 : t=0
    · subst t
      exact ⟨by simp,by simp,fun _ => 0,by simp,by intro i hi hit; rw [pow_zero] at hit; omega⟩
    have ht' := Nat.pos_of_ne_zero ht0
    have lower (m : ℕ) (hm : m < t) : GoodAt s h U m := by
      intro A z B v hA hz hb
      exact cert_iff.mpr ⟨_,ih m hm (hm.le.trans ht) A z B v hA hz hb⟩
    obtain ⟨C,hC,he⟩ := hu t ht' ht
    let w := v.1 • ones hp
    refine ⟨?_,fun m hm b _ => restrict_word s (lower m hm) hm hA hz hb v b,
      fun m => errProf s h t m A z B v + (-1:loc hp) • errProf s h t m C 0 0 w,?_,?_⟩
    · simp only [prof,point,Int.natCast_zero,neg_zero,ite_self,add_zero,paint,
        pow_zero,one_smul]
      exact boundary h7 hh ht s.a s.b hA hb hz v
    · intro m hm b _
      exact (restrict_error s (lower m hm) hm hA hz hb v b).add
        ((restrict_error s (lower m hm) hm hC (dvd_zero _) (dvd_zero _) w b).smul (-1))
    · intro i hi hit
      have e := congrArg₂ (· - ·) (profile_change s h7 hh ht ht' hA hz hb v i)
        (profile_change s h7 hh ht ht' hC (dvd_zero _) (dvd_zero _) w i)
      rw [canon_rank s h t i hi hit v,show v.1 • ones hp=w from rfl,
        sub_sub_sub_cancel_right] at e
      have ew : prof s h t C 0 0 w i=v.1 • U t i := by
        unfold w
        rw [prof_smul,he i hi hit]
      rw [ew,← sum_sub_distrib] at e
      rw [← sub_eq_iff_eq_add',e]
      simp only [Pi.add_apply,Pi.neg_apply,neg_one_smul,smul_add,smul_neg,sub_eq_add_neg]

end
end A726Word

/- Read the product back as an actual signed column. The equality
uses integral representatives only at the terminal digits. -/
namespace A726Word
open A726Block A726Family A726Harm A726Transfer A726Split Finset
noncomputable section
variable {p : ℕ} {hp : p.Prime}


open A726State

theorem cast_decomp (hp : p.Prime) (x : ℤ) :
    (p:ℚ)*((x/(p:ℤ):ℤ):ℚ)+digit p x=(x:ℚ) := by
  exact_mod_cast decomp hp x

theorem chain_eval (hp : p.Prime) (t : ℕ) (x : ℤ) (Z k : ℕ) (v : Vec hp)
    (hv : rat v = A726State.C (↑(x/(p:ℤ)^t):ℚ) Z (k/p^t)) :
    rat (chain hp t x (p^t*Z) k v) = A726State.C x (p^t*Z) k := by
  induction t generalizing x k with
  | zero => simpa [chain] using hv
  | succ t ih =>
    have h := ih (x/p) (k/p) (by
      rw [Int.ediv_ediv_of_nonneg (by positivity),Nat.div_div_eq_div_mul,
        ← pow_succ',← pow_succ']
      exact hv)
    have e := trans_eval hp (x/p) _ (p^t*Z) _ _ (digit_lt hp x) (Nat.mod_lt k hp.pos) _ h
    rw [cast_decomp hp,Nat.div_add_mod] at e
    rw [chain,LinearMap.comp_apply,pow_succ',Nat.mul_assoc,Nat.mul_div_cancel_left _ hp.pos]
    exact e

theorem rat_inj (hp : p.Prime) {v w : Vec hp} (e : rat v=rat w) : v=w := by
  simp only [rat,Prod.mk.injEq] at e
  exact Prod.ext (Subtype.ext e.1) (Prod.ext (Subtype.ext e.2.1) (Subtype.ext e.2.2))

theorem sum_rect {M : Type*} [AddCommMonoid M] (a b : ℕ) (f : ℕ → M) :
    ∑ i ∈ range (a*b), f i =
      ∑ j ∈ range a, ∑ k ∈ range b, f (j*b+k) := by
  induction a with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ _ n]

theorem eval_words (h7 : 7 ≤ p) (h : ℕ → loc hp) (t : ℕ) (x : ℤ) (Z N : ℕ) (w : ℕ → Vec hp)
    (hz : allowed p (p^t*Z) (N*p^t))
    (hw : ∀ b < N, rat (w b)=A726State.C (↑(x/(p:ℤ)^(t+1)):ℚ) Z b) :
    ∑ b ∈ range N, word hp h (t+1) x (p^(t+1)*Z) (b*p^(t+1)) (w b) =
      output hp h (x/p) (digit p x) (p^t*Z) (N*p^t) := by
  let f := fun k => piece hp h (t+1) x (p^(t+1)*Z) k (w (k/p^(t+1)))
  have e : ∑ k ∈ range (N*p^(t+1)), f k =
      ∑ b ∈ range N, word hp h (t+1) x (p^(t+1)*Z) (b*p^(t+1)) (w b) := by
    rw [sum_rect]
    refine sum_congr rfl fun b _ => sum_congr rfl fun j hj => ?_
    unfold f
    rw [Nat.mul_comm b,Nat.mul_add_div (pow_pos hp.pos _),Nat.div_eq_of_lt (mem_range.mp hj),
      Nat.add_zero b]
  rw [← e,show N*p^(t+1)=N*p^t*p by rw [pow_succ,Nat.mul_assoc],sum_rect]
  refine sum_congr rfl fun b hb => sum_congr rfl fun j hj => ?_
  have hbj : (b*p+j)/p=b := by
    rw [Nat.mul_comm b,Nat.mul_add_div hp.pos,Nat.div_eq_of_lt (mem_range.mp hj),Nat.add_zero]
  have hbj' : (b*p+j)%p=j := by
    rw [Nat.mul_comm b,Nat.mul_add_mod,Nat.mod_eq_of_lt (mem_range.mp hj)]
  have hc : chain hp t (x/p) (p^t*Z) b (w (b/p^t))=column hp (x/p) (p^t*Z) b := by
    apply rat_inj hp
    rw [column_eq h7 _ hz (mem_range.mp hb)]
    apply chain_eval
    rw [Int.ediv_ediv_of_nonneg (by positivity),← pow_succ']
    exact hw _ ((Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr (mem_range.mp hb))
  unfold f
  rw [piece,LinearMap.comp_apply,row,hbj,hbj',
    show (b*p+j)/p^(t+1)=b/p^t by rw [pow_succ',← Nat.div_div_eq_div_mul,hbj],
    pow_succ',Nat.mul_assoc,Nat.mul_div_cancel_left _ hp.pos,hc]
  rfl

end
end A726Word

/- Convert all four output rows to one scalar profile. The two
signs refer to the signed input of the rational sums, independently
of the traversal direction. -/
namespace A726Word
open A726Block A726Family A726Harm A726Transfer A726Split Finset
noncomputable section
variable {p : ℕ} {hp : p.Prime}


open A726State

def sgn (neg : Bool) (k : ℕ) : ℤ := if neg then -(k:ℤ) else k

theorem low_zero (hp : p.Prime) (neg : Bool) (k : ℕ) :
    digit p (sgn neg k)=0 ↔ p ∣ k := by
  have e : digit p (sgn neg k)=0 ↔ (p:ℤ) ∣ sgn neg k := by
    constructor
    · intro h
      have d := decomp hp (sgn neg k)
      rw [h,Int.natCast_zero,add_zero] at d
      exact ⟨_,d.symm⟩
    · intro h; simp [digit,Int.emod_eq_zero_of_dvd h]
  rw [e]
  cases neg <;> simp [sgn] <;> norm_cast

theorem sgn_div (hp : p.Prime) (neg : Bool) {k : ℕ} (hk : p ∣ k) :
    sgn neg k/p=sgn neg (k/p) := by
  obtain ⟨j,rfl⟩ := hk
  rw [Nat.mul_div_cancel_left j hp.pos]
  apply Int.ediv_eq_of_eq_mul_right (by exact_mod_cast hp.ne_zero)
  cases neg <;> simp [sgn]

def value (s : Rule hp) (i : ℕ) (x : ℤ) (z n : ℕ) :=
  (s.u:ℚ)^i*((s.a:ℚ)*sumA x z n+(s.b:ℚ)*sumB x z n)

def batch (s : Rule hp) (h : ℕ → loc hp) (t : ℕ) (A : ℤ) (Z N : ℕ) (w : ℕ → Vec hp) :
    Profile (loc hp) :=
  fun i => ∑ b ∈ range N, prof s h t A (p^t*Z) (b*p^t) (w b) i

theorem observe (h7 : 7 ≤ p) {h : ℕ → loc hp} (hh : NormK hp h)
    (s : Rule hp) (t : ℕ) (A : ℤ) (Z N : ℕ) (w : ℕ → Vec hp)
    (neg : Bool) {i k : ℕ} (hk : 0 < k) (hkn : k < N*p^(t+1))
    (he : point s A i=sgn neg k) (hz : Z=0 ∨ Z=1 ∧ N=1 ∧ neg=true)
    (hw : ∀ b < N, rat (w b)=A726State.C (↑(sgn neg k/(p:ℤ)^(t+1)):ℚ) Z b) :
    let v := batch s h (t+1) A Z N w i
    let f := value s i (sgn neg k) (p^(t+1)*Z) (N*p^(t+1))
    let c := if p ∣ k then value s i (sgn neg (k/p)) (p^t*Z) (N*p^t) else 0
    (v.1:ℚ)=f+c ∧ ∃ l : loc hp, (f-c)/(k:ℚ)^2=(v.2:ℚ)+(↑(p^(t+1)*Z:ℕ):ℚ)*l := by
  have ha : allowed p (p^t*Z) (N*p^t) := by
    rcases hz with h|⟨h,h',_⟩
    · exact .inl (by rw [h,mul_zero])
    exact .inr ⟨⟨t,by simp [h]⟩,by simp [h,h']⟩
  have hm : digit p (sgn neg k)=0 →
      sgn neg k/(p:ℤ) ≠ 0 ∧ (sgn neg k/(p:ℤ)).natAbs < N*p^t ∧
        (p^t*Z=0 ∨ N*p^t=p^t*Z ∧ sgn neg k/(p:ℤ)<0) := by
    intro e
    have d := (low_zero hp neg k).mp e
    rw [sgn_div hp neg d]
    have h0 : 0 < k/p := Nat.div_pos (Nat.le_of_dvd hk d) hp.pos
    have hn : k/p < N*p^t :=
      (Nat.div_lt_iff_lt_mul hp.pos).mpr (by rwa [Nat.mul_assoc,← pow_succ])
    generalize k/p = j at h0 hn ⊢
    refine ⟨by cases neg <;> simp [sgn,h0.ne'],by cases neg <;> simpa [sgn] using hn,?_⟩
    rcases hz with h|⟨h,h',rfl⟩
    · exact .inl (by simp [h])
    exact .inr ⟨by simp [h,h'],by simp [sgn,h0]⟩
  have eq := all_rows h7 hh _ (digit_lt hp (sgn neg k)) ha hm
  dsimp only at eq ⊢
  have ez : p*(p^t*Z)=p^(t+1)*Z := by rw [pow_succ',Nat.mul_assoc]
  have en : p*(N*p^t)=N*p^(t+1) := by rw [pow_succ',Nat.mul_left_comm]
  simp only [cast_decomp hp,ez,en,low_zero hp neg k] at eq
  have es : ((sgn neg k:ℤ):ℚ)^2=(k:ℚ)^2 := by cases neg <;> simp [sgn]
  obtain ⟨a,b,l,m,c,d⟩ := eq
  rw [es] at c d
  have E : batch s h (t+1) A Z N w i =
      paint s i (output hp h (sgn neg k/p) (digit p (sgn neg k)) (p^t*Z) (N*p^t)) := by
    simp only [batch,prof,he,← map_sum,eval_words h7 h t (sgn neg k) Z N w ha hw]
  rw [E]
  refine ⟨?_,s.u^i*(s.a*l+s.b*m),?_⟩
  · simp only [paint,LinearMap.smul_apply,mix,LinearMap.coe_mk,AddHom.coe_mk,
      Prod.smul_fst,smul_eq_mul,Subring.coe_mul,Subring.coe_pow,Subring.coe_add,a,b,value]
    split_ifs with h
    · rw [← sgn_div hp neg h]; ring
    · ring
  · simp only [paint,LinearMap.smul_apply,mix,LinearMap.coe_mk,AddHom.coe_mk,Prod.smul_snd,
      smul_eq_mul,Subring.coe_mul,Subring.coe_pow,Subring.coe_add,value]
    rw [show (↑(p^(t+1)*Z:ℕ):ℚ)=(p:ℚ)*↑(p^t*Z:ℕ) by rw [← ez,Nat.cast_mul]]
    split_ifs with h
    · rw [← sgn_div hp neg h]
      simp only [if_pos h] at c d
      linear_combination (s.u:ℚ)^i*(s.a:ℚ)*c + (s.u:ℚ)^i*(s.b:ℚ)*d
    · simp only [if_neg h] at c d
      linear_combination (s.u:ℚ)^i*(s.a:ℚ)*c + (s.u:ℚ)^i*(s.b:ℚ)*d

end
end A726Word

/- The same linear combination in both directions. -/

namespace A726Word
open A726Block A726Family A726Harm A726Transfer A726Split Finset
noncomputable section
variable {p : ℕ} {hp : p.Prime}


open A726State

def plain (hp : p.Prime) (h7 : 7 ≤ p) (neg : Bool) : Rule hp :=
  let a : loc hp := ⟨(5:ℚ)⁻¹,five_mem h7⟩
  ⟨neg,2*a,-a,1⟩

theorem plain_value (hp : p.Prime) (h7 : 7 ≤ p) (neg : Bool) (i : ℕ) (x : ℤ) (z n : ℕ) :
    value (plain hp h7 neg) i x z n=dual x z n := by
  have e : ((2:loc hp):ℚ)=2 := by
    rw [show (2:loc hp)=1+1 by norm_num,Subring.coe_add,Subring.coe_one]; norm_num
  simp [plain,value,dual,e]
  ring

theorem sign_div (hp : p.Prime) (h7 : 7 ≤ p) {k : ℕ} (hd : p ∣ k) :
    (-1:ℚ)^k=(-1:ℚ)^(k/p) := by
  obtain ⟨j,rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ hp.pos,pow_mul,(hp.odd_of_ne_two (by omega)).neg_one_pow]

theorem terminal_one (hp : p.Prime) (x : ℤ) (Z : ℕ) :
    ∀ b < 1, rat (ones hp)=A726State.C x Z b := by
  intro b hb
  obtain ⟨a,c,d⟩ := origin x Z
  simp [ones,rat,A726State.C,show b=0 by omega,a,c,d]

theorem one_batch (s : Rule hp) (h : ℕ → loc hp) (t : ℕ) (A : ℤ) (Z : ℕ) :
    batch s h t A Z 1 (fun _ => ones hp)=prof s h t A (p^t*Z) 0 (ones hp) := by
  funext i
  simp [batch]

theorem read_rows (h7 : 7 ≤ p) {h : ℕ → loc hp} (hh : NormK hp h)
    (s : Rule hp) (t : ℕ) (A : ℤ) (Z N : ℕ) (w : ℕ → Vec hp)
    (neg : Bool) {i k : ℕ} (hk : 0 < k) (hkn : k < N*p^(t+1))
    (he : point s A i=sgn neg k) (hz : Z=0 ∨ Z=1 ∧ N=1 ∧ neg=true)
    (hw : ∀ b < N, rat (w b)=A726State.C (↑(sgn neg k/(p:ℤ)^(t+1)):ℚ) Z b)
    (F G : ℕ → ℚ)
    (hf : value s i (sgn neg k) (p^(t+1)*Z) (N*p^(t+1))=F k)
    (hg : p ∣ k → 0 < k/p → k/p < N*p^t →
      value s i (sgn neg (k/p)) (p^t*Z) (N*p^t)=G (k/p)) :
    let v := batch s h (t+1) A Z N w i
    (v.1:ℚ)=F k+liftC p G k ∧
      ∃ l : loc hp, (F k-liftC p G k)/(k:ℚ)^2=(v.2:ℚ)+(↑(p^(t+1)*Z:ℕ):ℚ)*l := by
  have a := observe h7 hh s t A Z N w neg hk hkn he hz hw
  dsimp only at a
  have e : (if p ∣ k then value s i (sgn neg (k/p)) (p^t*Z) (N*p^t) else 0)=liftC p G k := by
    unfold liftC
    split_ifs with d
    · exact hg d (Nat.div_pos (Nat.le_of_dvd hk d) hp.pos)
        ((Nat.div_lt_iff_lt_mul hp.pos).mpr (by rwa [Nat.mul_assoc,← pow_succ]))
    rfl
  rw [hf,e] at a
  exact a

end
end A726Word

/- Ordinary profiles with N whole blocks in the summation variable. -/

namespace A726Word
open A726Block A726Family A726Harm A726Transfer A726Split Finset
noncomputable section
variable {p : ℕ} {hp : p.Prime}


open A726State A726Root PowerSeries

theorem ordinary_ext (h7 : 7 ≤ p) (k : ℕ) {v : loc hp × loc hp}
    (a : (v.1:ℚ)=input k+liftC p input k)
    (b : (input k-liftC p input k)/(k:ℚ)^2=(v.2:ℚ)) : v=ordinary hp k := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · rw [ordinary_G,G,coeff_mk,a]
  · rw [ordinary_H hp h7,H,coeff_mk,b]

theorem ordinary_zero (hp : p.Prime) (h7 : 7 ≤ p) {t k : ℕ} (hd : p^t ∣ k) :
    (p:loc hp)^t ∣ (ordinary hp k).2 := by
  obtain ⟨l,hl,e⟩ := seed_H hp input (input_local hp) (local_seed hp h7) k
  have d : (p:loc hp)^t ∣ (k:loc hp) := by rw [← Nat.cast_pow]; exact Nat.cast_dvd_cast hd
  refine dvd_trans d ⟨⟨l,hl⟩,?_⟩
  apply Subtype.ext
  rw [ordinary_H hp h7,e,Subring.coe_mul,Subring.coe_natCast]

theorem plain_input (hp : p.Prime) (h7 : 7 ≤ p) (neg : Bool) (i : ℕ) {k n : ℕ}
    (hk : 0 < k) (hn : k < n) : value (plain hp h7 neg) i (sgn false k) 0 n=input k := by
  rw [plain_value,input_eq hk,← dual_pos hk hn]
  simp [sgn]

theorem plain_batch (h7 : 7 ≤ p) {h : ℕ → loc hp} (hh : NormK hp h)
    (neg : Bool) (t : ℕ) (A : ℤ) (N : ℕ) (w : ℕ → Vec hp)
    {i k : ℕ} (hk : 0 < k) (hkn : k < N*p^(t+1))
    (he : point (plain hp h7 neg) A i=sgn false k)
    (hw : ∀ b < N, rat (w b)=A726State.C (↑(sgn false k/(p:ℤ)^(t+1)):ℚ) 0 b) :
    batch (plain hp h7 neg) h (t+1) A 0 N w i=ordinary hp k := by
  obtain ⟨a,l,b⟩ := read_rows h7 hh (plain hp h7 neg) t A 0 N w false hk hkn he (.inl rfl)
    hw input input (by rw [mul_zero]; exact plain_input hp h7 neg i hk hkn)
    (fun _ h₀ hn => by rw [mul_zero]; exact plain_input hp h7 neg i h₀ hn)
  exact ordinary_ext h7 k a (by simpa only [mul_zero,Nat.cast_zero,zero_mul,add_zero] using b)

theorem plain_proto (h7 : 7 ≤ p) {h : ℕ → loc hp} (hh : NormK hp h)
    (neg : Bool) (t : ℕ) (A : ℤ) {i k : ℕ} (hk : 0 < k) (hkn : k < p^(t+1))
    (he : point (plain hp h7 neg) A i=sgn false k) :
    prof (plain hp h7 neg) h (t+1) A 0 0 (ones hp) i=ordinary hp k := by
  have e := plain_batch h7 hh neg t A 1 (fun _ => ones hp) hk (by rwa [one_mul]) he
    (terminal_one hp _ _)
  rwa [one_batch,mul_zero] at e

end
end A726Word

/- The two actual ordinary families. For the reversed family all
identifications with the signed traversal are made off the origin. -/
namespace A726Word
open A726Block A726Family A726Harm A726Transfer A726Split Finset
noncomputable section
variable {p : ℕ} {hp : p.Prime}


open A726Root A726State

def base (hp : p.Prime) (neg : Bool) : ℕ → Profile (loc hp) :=
  if neg then backward hp else forward hp

theorem realize_plain (h7 : 7 ≤ p) {h : ℕ → loc hp} (hh : NormK hp h) (neg : Bool) (r : ℕ) :
    Realizes (plain hp h7 neg) h (base hp neg) r := by
  intro t ht _
  cases t with
  | zero => omega
  | succ t =>
    refine ⟨_,canon_dvd (plain hp h7 neg) (t+1),fun i hi hit => ?_⟩
    cases neg
    · simp only [base,Bool.false_eq_true,if_false,forward,cut,zero_mul,zero_add]
      exact plain_proto h7 hh false t _ hi hit (by simp [point,canon,plain,sgn])
    · simp only [base,if_true,backward,revCut,zero_mul,zero_add]
      exact plain_proto h7 hh true t _ (by omega) (by omega)
        (by simp [point,canon,plain,sgn,Int.natCast_sub hit.le,sub_eq_add_neg])

theorem translated (hp : p.Prime) (h7 : 7 ≤ p) (neg : Bool) (t b : ℕ) :
    Good p (base hp neg) t
      (if neg then revCut p t b (ordinary hp) else cut p t b (ordinary hp)) := by
  cases t with
  | zero => exact Good.trivial _ _ _
  | succ t =>
    obtain ⟨h,hh,hr⟩ := harmonic hp h7 (t+1)
    let s := plain hp h7 neg
    let A := (b:ℤ)*(p:ℤ)^(t+1)+canon s (t+1)
    have hA : (p:ℤ)^(t+1) ∣ A := dvd_add (dvd_mul_left _ _) (canon_dvd s _)
    let w := column hp (b:ℤ) 0
    have g : Good p (base hp neg) (t+1) (batch s h (t+1) A 0 (b+1) w) := by
      refine good_sum (b+1) (fun j => prof s h (t+1) A (p^(t+1)*0) (j*p^(t+1)) (w j)) ?_
      intro j
      exact cert_iff.mpr ⟨_,cert_words s h7 hr (realize_plain h7 hh neg _) le_rfl A _ _ _
        hA (dvd_mul_right _ _) (dvd_mul_left _ _)⟩
    refine g.congr ?_ ?_
    · split
      · unfold revCut; apply ordinary_zero hp h7; simp
      · unfold cut; apply ordinary_zero hp h7; simp
    intro i hi hit
    let j := if neg then p^(t+1)-i else i
    have hj : 0 < j := by unfold j; split <;> omega
    have hj' : j < p^(t+1) := by unfold j; split <;> omega
    let k := b*p^(t+1)+j
    have hk : 0 < k := by unfold k; omega
    have hn : k < (b+1)*p^(t+1) := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hj' _
    have e : point s A i=sgn false k := by
      simp only [point,A,canon,s,plain,k,j,sgn,Bool.false_eq_true,if_false,
        Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
      split <;> simp [Int.natCast_sub hit.le]
      ring
    have hw : ∀ l < b+1, rat (w l) = A726State.C (↑(sgn false k/(p:ℤ)^(t+1)):ℚ) 0 l := by
      have hd : sgn false k/(p:ℤ)^(t+1)=b := by
        change (k:ℤ)/(p:ℤ)^(t+1)=b
        rw [← Int.natCast_pow,← Int.natCast_ediv]
        unfold k
        rw [Nat.mul_comm b,Nat.mul_add_div (pow_pos hp.pos _),Nat.div_eq_of_lt hj',
          Nat.add_zero]
      rw [hd]
      exact fun l hl => column_eq h7 _ (.inl rfl) hl
    rw [plain_batch h7 hh neg t A (b+1) w hk hn e hw]
    unfold k j
    split <;> rfl

end
end A726Word

/- Interpret the exchanged profiles by a single row in both directions.
The forward profile is the ordinary prototype away from the origin.
The backward traversal is deformed, with argument -i. -/
namespace A726Word
open A726Block A726Family A726Harm A726Transfer A726Split Finset
noncomputable section
variable {p : ℕ} {hp : p.Prime}
open A726Root A726State

theorem front_eq (hp : p.Prime) (h7 : 7 ≤ p) (t : ℕ) {i : ℕ}
    (hi : 0 < i) (hit : i < p^(t+1)) : front hp i=ordinary hp i := by
  obtain ⟨_,_,c,d⟩ := (special_match hp h7 t).2.2 i hi (by rwa [← pow_succ'])
  have e : liftC p A726Green.a i = (-1:ℚ)^i * liftC p input i := by
    unfold liftC
    split_ifs with hd
    · rw [signed_input (Nat.div_pos (Nat.le_of_dvd hi hd) hp.pos),sign_div hp h7 hd]
    · rw [mul_zero]
  have s : ((-1:ℚ)^i)^2=1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  apply ordinary_ext h7
  · simp only [front,Prod.smul_fst,smul_eq_mul,Subring.coe_mul,Subring.coe_pow,
      Subring.coe_neg,Subring.coe_one,c,e,signed_input hi]
    linear_combination (input i+liftC p input i)*s
  · simp only [front,Prod.smul_snd,smul_eq_mul,Subring.coe_mul,Subring.coe_pow,
      Subring.coe_neg,Subring.coe_one,d,e,signed_input hi]
    rw [← mul_sub,← mul_div_assoc,← mul_assoc,← sq,s,one_mul]

theorem signed_cert (hp : p.Prime) (h7 : 7 ≤ p) (t : ℕ) :
    Cert p (forward hp) (t+1) (front hp) 1 := by
  obtain ⟨h,hh,hr⟩ := harmonic hp h7 (t+1)
  have g := cert_words (plain hp h7 false) h7 hr (realize_plain h7 hh false _) le_rfl
    0 0 0 (ones hp) (dvd_zero _) (dvd_zero _) (dvd_zero _)
  refine g.localize (by simp [front,specialB,entry]) ?_
  intro i hi hit
  rw [front_eq hp h7 t hi hit]
  exact plain_proto h7 hh false t _ hi hit (by simp [point,plain,sgn])

theorem mirror_cert (hp : p.Prime) (h7 : 7 ≤ p) (t : ℕ) :
    Cert p (backward hp) (t+1) (back hp (p^t)) 1 := by
  obtain ⟨h,hh,hr⟩ := harmonic hp h7 (t+1)
  let s := plain hp h7 true
  have g := cert_words s h7 hr (realize_plain h7 hh true _) le_rfl
    0 (p^(t+1)) 0 (ones hp) (dvd_zero _) (dvd_refl _) (dvd_zero _)
  refine g.precision (by simp [back,specialF,entry]) ?_
  intro i hi hit
  have he : point s 0 i=sgn true i := by simp [point,s,plain,sgn]
  let u := -((-1:ℚ)^i)
  have val (k q : ℕ) (hk : 0 < k) (hs : (-1:ℚ)^i=(-1:ℚ)^k) :
      value s i (sgn true k) q q=u*A726Green.d q k := by
    rw [plain_value]
    simpa only [sgn,if_true,Int.cast_neg,Int.cast_natCast,u,hs] using signed_dual hk q
  obtain ⟨a,l,b⟩ := read_rows h7 hh s t 0 1 1 (fun _ => ones hp)
    true hi (by rwa [one_mul]) he (.inr ⟨rfl,rfl,rfl⟩) (terminal_one hp _ _)
    (fun k => u*A726Green.d (p*p^t) k) (fun k => u*A726Green.d (p^t) k)
    (by rw [mul_one,one_mul,pow_succ']; exact val i _ hi rfl)
    (fun hd hj _ => by rw [mul_one,one_mul]; exact val _ _ hj (sign_div hp h7 hd))
  have lift : liftC p (fun k => u*A726Green.d (p^t) k) i=u*liftC p (A726Green.d (p^t)) i := by
    unfold liftC
    split <;> simp
  simp only [one_batch,mul_one,lift] at a b
  obtain ⟨c,d,_⟩ := (special_match hp h7 t).2.2 i hi (by rwa [← pow_succ'])
  refine ⟨?_,l,?_⟩
  · have eq : (back hp (p^t) i).1=(prof s h (t+1) 0 (p^(t+1)) 0 (ones hp) i).1 := by
      apply Subtype.ext
      simp only [back,Prod.smul_fst,smul_eq_mul,Subring.coe_mul,Subring.coe_neg,
        Subring.coe_pow,Subring.coe_one,c,a,u,mul_add]
    rw [eq,sub_self]; exact dvd_zero _
  apply Subtype.ext
  have sub (x y : loc hp) : (↑(x-y):ℚ)=(x:ℚ)-y := rfl
  simp only [back,Prod.smul_snd,smul_eq_mul,sub,Subring.coe_mul,
    Subring.coe_neg,Subring.coe_pow,Subring.coe_one,Subring.coe_natCast,d]
  rw [Nat.cast_pow] at b
  unfold u at b
  linear_combination b

theorem blocks (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) : Blocks hp :=
  ⟨translated hp h7 false,translated hp h7 true,signed_cert hp h7,mirror_cert hp h7⟩

end
end A726Word

/- Transfer of the all-level block theorem to the odd projection.
The alternating forward family has a vanishing prototype pairing by
reversal, so it requires no second Green certificate. -/
namespace A729Parity
open A726Block A726Family A726Transfer Finset
variable {R : Type*} [CommRing R] {p t : ℕ} {U : ℕ → Profile R}

def flipSign (f : Profile R) : Profile R := fun i => (-1:R)^i • f i

def mask (f : Profile R) : Profile R := fun i => (1-(-1:R)^i) • f i

theorem twisted {f : Profile R} (hf : Good p U t f) :
    Good p (fun m => flipSign (U m)) t (flipSign f) := by
  induction t using Nat.strong_induction_on generalizing f with
  | h t ih =>
    obtain ⟨a,e,z,c,d,h⟩ := hf
    have cuts (m : ℕ) (hm : m < t) (b : ℕ) (v : Profile R)
        (g : Good p U m (cut p m b v)) :
        Good p (fun l => flipSign (U l)) m (cut p m b (flipSign v)) := by
      rw [show cut p m b (flipSign v) = (-1:R)^(b*p^m) • flipSign (cut p m b v) by
        funext i
        simp only [cut,flipSign,pow_add,Pi.smul_apply,smul_smul]]
      exact Good.smul _ (ih m hm g)
    refine .mk a (fun m => flipSign (e m)) (by simpa [flipSign] using z)
      (fun m hm b hb => cuts m hm b _ (c m hm b hb))
      (fun m hm b hb => cuts m hm b _ (d m hm b hb)) ?_
    intro i hi hit
    simp only [flipSign,h i hi hit,smul_add,smul_sum,smul_smul]
    simp_rw [mul_comm ((-1:R)^i) a, mul_comm ((-1:R)^i) ((p:R)^(_ : ℕ))]

theorem base_expands (F : Family p R) (t : ℕ) (h0 : ∀ m, F.ok m 0) :
    Expands F t (F.base t) 1 := by
  refine ⟨fun _ => 0,fun m _ _ _ => h0 m,by simp⟩

theorem reversed_sign (i n : ℕ) (h : i ≤ n) :
    (-1:R)^(n-i) = (-1:R)^n * (-1:R)^i := by
  rw [← pow_add,show n+i=(n-i)+2*i by omega,pow_add,pow_mul]
  norm_num

theorem anti (hp : Odd p) (t : ℕ) (u : Profile R)
    (hf : (p:R)^t ∣ (u 0).2) (hg : (p:R)^t ∣ (u (p^t)).2) :
    (p:R)^t ∣ pair p t (flipSign (cut p t 0 u)) (revCut p t 0 u) := by
  have ho : Odd (p^t) := hp.pow
  obtain ⟨k,hk⟩ := ho
  have hz : 0 ∈ range (p^t) := mem_range.mpr (by omega)
  unfold pair
  rw [← add_sum_erase _ _ hz]
  refine dvd_add ?_ ?_
  · simp only [flipSign,cut,revCut,zero_mul,zero_add,Nat.sub_zero,pow_zero,one_smul]
    exact dvd_add (dvd_mul_of_dvd_right hg _) (dvd_mul_of_dvd_left hf _)
  have he {i} (hi : i ∈ (range (p^t)).erase 0) : 0 < i ∧ i < p^t := by
    rw [mem_erase,mem_range] at hi
    omega
  suffices h : ∑ i ∈ (range (p^t)).erase 0,
      ((flipSign (cut p t 0 u) i).1*(revCut p t 0 u i).2 +
        (flipSign (cut p t 0 u) i).2*(revCut p t 0 u i).1) = 0 by
    rw [h]; exact dvd_zero _
  refine sum_involution (fun i _ => p^t-i) ?_ ?_ ?_ ?_
  · intro i hi
    have h := he hi
    simp only [flipSign,cut,revCut,zero_mul,zero_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      Nat.sub_sub_self h.2.le,reversed_sign i (p^t) h.2.le,(hp.pow (n:=t)).neg_one_pow]
    ring
  · intro i hi _
    omega
  · intro i hi
    have := he hi
    rw [mem_erase,mem_range]
    omega
  · intro i hi
    exact Nat.sub_sub_self (he hi).2.le

theorem filtered_pair (p t a b : ℕ) (u : Profile R)
    (h : (p:R)^t ∣ pair p t (cut p t a u) (revCut p t b u))
    (k : (p:R)^t ∣ pair p t (flipSign (cut p t a u)) (revCut p t b u)) :
    (p:R)^t ∣ pair p t (cut p t a (mask u)) (revCut p t b (mask u)) := by
  let x := (-1:R)^(a*p^t)
  let y := (-1:R)^(b*p^t+p^t)
  have e : pair p t (cut p t a (mask u)) (revCut p t b (mask u)) =
      (1+x*y) * pair p t (cut p t a u) (revCut p t b u) -
      (x+y) * pair p t (flipSign (cut p t a u)) (revCut p t b u) := by
    unfold pair
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    have hi' := (mem_range.mp hi).le
    have sy : (-1:R)^(b*p^t+(p^t-i))=y*(-1:R)^i := by
      rw [← Nat.add_sub_assoc hi',reversed_sign _ _ (by omega)]
    have sq : ((-1:R)^i)^2=1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
    simp only [cut,revCut,mask,flipSign,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,sy,
      pow_add (-1:R) (a*p^t) i]
    unfold x
    linear_combination (-1:R)^(a*p^t)*y*((u (a*p^t+i)).1*(u (b*p^t+(p^t-i))).2 +
      (u (a*p^t+i)).2*(u (b*p^t+(p^t-i))).1)*sq
  rw [e]
  exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_right k _)

end A729Parity

/- Supply the two ordinary blocks from the digit proof. Project their
coordinates to odd indices and apply the rational moment criterion. -/
namespace A729Parity
open A726Block A726Transfer A726Family A726Root A726State PowerSeries
noncomputable section
variable {p : ℕ}

theorem masked_blocks (hp : p.Prime) (h7 : 7 ≤ p) (t a b : ℕ) :
    (p:loc hp)^t ∣ pair p t (cut p t a (mask (ordinary hp))) (revCut p t b (mask (ordinary hp))) := by
  let bk := A726Word.blocks p hp h7
  let V := fun m => flipSign (forward hp m)
  have hv : ∀ m, Good p V m (V m) := fun m => twisted (bk.positive m 0)
  let S := family p V hv
  have van : ∀ m, Vanish S (B bk) m := by
    refine all_levels (all_expand hv) (all_expand _) ?_
    intro m _
    refine ⟨S.base m,(B bk).base m,S.base_ok m,(B bk).base_ok m,
      base_expands S m (fun _ => Good.zero _ _ _),
      base_expands (B bk) m (fun _ => Good.zero _ _ _),?_⟩
    have hf := (F bk).at_zero ((F bk).base_ok m)
    have hg := (B bk).at_zero ((B bk).base_ok m)
    refine anti (hp.odd_of_ne_two (by omega)) m (ordinary hp) ?_ ?_
    · simpa only [F,family,forward,cut,zero_mul,zero_add] using hf
    · simpa only [A726Root.B,family,backward,revCut,zero_mul,zero_add,Nat.sub_zero] using hg
  exact filtered_pair p t a b _
    (vanishes h7 bk t _ _ (bk.positive t a) (bk.negative t b))
    (van t _ _ (twisted (bk.positive t a)) (bk.negative t b))

theorem filtered_moment (hp : p.Prime) (h7 : 7 ≤ p) (g : ℕ → ℤ)
    (he : ∀ i, (g i:ℚ) = (1-(-1:ℚ)^i)*input i)
    (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      (p:ℤ)^(3*s) ∣ g (m*p^s) - g (m*p^(s-1))) (r j : ℕ) (hr : 0 < r) :
    ∃ x y : ℤ, ¬ (p:ℤ) ∣ y ∧
      coeff (p^r*j) (T (p^r) (fun i => (g i:ℚ)) ^ 2) -
        coeff (p^(r-1)*j) (T (p^(r-1)) (fun i => (g i:ℚ)) ^ 2) = (p:ℚ)^(3*r)*x/y := by
  have lift (i : ℕ) : liftC p (fun k => (g k:ℚ)) i = (1-(-1:ℚ)^i)*liftC p input i := by
    unfold liftC
    split_ifs with h
    · change (g (i/p):ℚ) = _
      rw [he, A726Word.sign_div hp h7 h]
    · rw [mul_zero]
  refine from_blocks hp (by omega) (fun i => (g i:ℚ)) (fun i => intCast_mem _ _)
    ?_ (mask (ordinary hp)) ?_ ?_ r j hr (masked_blocks hp h7 r)
  · intro m s hm hpos
    obtain ⟨w,hw⟩ := hs m s hm hpos
    refine ⟨w,intCast_mem _ _,?_⟩
    exact_mod_cast hw
  · intro i
    rw [mask,Prod.smul_fst,smul_eq_mul,Subring.coe_mul,ordinary_G,G,G,coeff_mk,coeff_mk,lift,he]
    push_cast
    ring
  · intro i
    rw [mask,Prod.smul_snd,smul_eq_mul,Subring.coe_mul,ordinary_H hp h7,H,H,coeff_mk,coeff_mk,lift,he]
    push_cast
    ring

end
end A729Parity

/- Odd exponential and Dwork integrality, series splitting, and removal
of the prime-to-p denominator from adammcarter, PR 215368.
Credits: the Dwork-split and integrality machinery is adapted from the merged proofs of
oeis-a362730 (Daniel Whorlow) and oeis-a362722; the S_p residue and the reflection argument
follow DomTheDeveloper's notes on this problem.
-/

/-!
Part A for OEIS A362729: the ratio E(x)/E(-x) is the exponential of the odd part of the
logarithm (bridge), and, given the Gauss congruences for the input sequence at odd primes,
every power of that exponential has integer coefficients (integral).
Adapted from the merged proofs for A362722 and A362730.
-/

namespace A729A
open PowerSeries Finset
open scoped PowerSeries Nat

-- Formal exponential

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.lean#L45-L57 (via LTS Wiki)
theorem exp_coeff_sum {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) (n : ℕ) :
    coeff n ((exp ℚ).subst f) =
      ∑ k ∈ range (n+1), (1 / (k.factorial : ℚ)) * coeff n (f^k) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hf)]
  simp only [coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  apply mem_range.mpr
  by_contra! hn
  have hnk : (n : ℕ∞) < (k : ℕ∞) := by exact_mod_cast (show n < k by omega)
  have hd : coeff n (f^k) = 0 := PowerSeries.coeff_of_lt_order _
    (hnk.trans_le (PowerSeries.le_order_pow_of_constantCoeff_eq_zero _ hf))
  exact hk (by simp [hd])

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.lean#L59-L62 (via LTS Wiki)
theorem formalExp_constant {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) :
    constantCoeff ((exp ℚ).subst f) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, exp_coeff_sum hf]
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.lean#L64-L66 (via LTS Wiki)
theorem formalExp_derivative {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) :
    derivative ℚ ((exp ℚ).subst f) = derivative ℚ f * (exp ℚ).subst f := by
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hf), derivative_exp, mul_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.lean#L68-L87 (via LTS Wiki)
theorem derivative_equation_unique {a f g : ℚ⟦X⟧}
    (hf : derivative ℚ f = a*f) (hg : derivative ℚ g = a*g)
    (h0 : constantCoeff f = constantCoeff g) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using h0
    | succ n =>
      have h₁ := congrArg (coeff n) hf
      have h₂ := congrArg (coeff n) hg
      simp only [coeff_derivative, coeff_mul] at h₁ h₂
      have hsum : (∑ ij ∈ antidiagonal n, coeff ij.1 a * coeff ij.2 f) =
          ∑ ij ∈ antidiagonal n, coeff ij.1 a * coeff ij.2 g := by
        apply sum_congr rfl
        intro ij hij
        rw [ih ij.2 (by have := mem_antidiagonal.mp hij; omega)]
      rw [hsum, ← h₂] at h₁
      exact (mul_left_cancel₀ (by positivity : (n+1 : ℚ) ≠ 0) (by
        simpa only [mul_comm] using h₁))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.lean#L89-L97 (via LTS Wiki)
theorem formalExp_add {f g : ℚ⟦X⟧} (hf : constantCoeff f = 0)
    (hg : constantCoeff g = 0) :
    (exp ℚ).subst (f+g) = (exp ℚ).subst f * (exp ℚ).subst g := by
  have hc : constantCoeff (f+g) = 0 := by simp [hf, hg]
  apply derivative_equation_unique (a := derivative ℚ f + derivative ℚ g)
  · simpa only [map_add] using formalExp_derivative hc
  · rw [Derivation.leibniz, formalExp_derivative hf, formalExp_derivative hg]
    ring
  · simp [formalExp_constant hc, formalExp_constant hf, formalExp_constant hg]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.lean#L99-L102 (via LTS Wiki)
theorem formalExp_expand {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) {q : ℕ}
    (hq : q ≠ 0) :
    PowerSeries.expand q hq ((exp ℚ).subst f) = (exp ℚ).subst (f.expand q hq) := by
  exact expand_subst q hq (HasSubst.of_constantCoeff_zero' hf) (exp ℚ)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.lean#L104-L105 (via LTS Wiki)
theorem formalExp_zero : (exp ℚ).subst (0 : ℚ⟦X⟧) = 1 :=
  (subst_zero_eq_C_constantCoeff (f := exp ℚ)).trans (by simp)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.lean#L107-L115 (via LTS Wiki)
theorem formalExp_C_nat_mul {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) (c : ℕ) :
    (exp ℚ).subst (C (c : ℚ) * f) = ((exp ℚ).subst f) ^ c := by
  induction c with
  | zero =>
    rw [Nat.cast_zero, map_zero, zero_mul, pow_zero]
    exact formalExp_zero
  | succ c ih =>
    rw [Nat.cast_succ, map_add, add_mul, map_one, one_mul,
      formalExp_add (by simp [hf]) hf, ih, pow_succ]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.lean#L117-L126 (via LTS Wiki)
theorem formalExp_neg {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) :
    (exp ℚ).subst (-f) = ((exp ℚ).subst f)⁻¹ := by
  have hn : constantCoeff (-f) = 0 := by simp [hf]
  have hd : (exp ℚ).subst f * (exp ℚ).subst (-f) = 1 := by
    rw [← formalExp_add hf hn, add_neg_cancel, formalExp_zero]
  have hc : constantCoeff ((exp ℚ).subst f) ≠ 0 := by simp [formalExp_constant hf]
  apply mul_left_cancel₀ (show (exp ℚ).subst f ≠ 0 by
    intro h
    exact hc (by rw [h, map_zero]))
  exact hd.trans (((exp ℚ).subst f).mul_inv_cancel hc).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.lean#L128-L132 (via LTS Wiki)
theorem evalNeg_exp_subst {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) :
    evalNegHom ((exp ℚ).subst f) = (exp ℚ).subst (rescale (-1 : ℚ) f) := by
  change rescale (-1 : ℚ) _ = _
  rw [rescale_eq_subst, rescale_eq_subst,
    subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hf) (HasSubst.smul_X' (-1 : ℚ))]

-- The bridge: E(x)/E(-x) is the exponential of the odd logarithm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.lean#L136-L154 (via LTS Wiki)
theorem bridge :
    OMA.S_oeis_a362729.E * (PowerSeries.evalNegHom OMA.S_oeis_a362729.E)⁻¹ =
      (PowerSeries.exp ℚ).subst (PowerSeries.mk (fun i => if i % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i - 1) : ℚ) / (i : ℚ) else 0)) := by
  obtain ⟨L, hLdef⟩ : ∃ L : ℚ⟦X⟧, L = PowerSeries.mk fun k => (OMA.S_oeis_a362729.c (k - 1) : ℚ) / k :=
    ⟨_, rfl⟩
  have hL : constantCoeff L = 0 := by simp [hLdef]
  have hE : OMA.S_oeis_a362729.E = (exp ℚ).subst L := by rw [hLdef]; rfl
  have hR : constantCoeff (rescale (-1 : ℚ) L) = 0 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_rescale, coeff_zero_eq_constantCoeff, hL, mul_zero]
  have hnR : constantCoeff (-rescale (-1 : ℚ) L) = 0 := by simp [hR]
  have hodd : PowerSeries.mk (fun i => if i % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i - 1) : ℚ) / (i : ℚ) else 0) = L + -rescale (-1 : ℚ) L := by
    ext j
    simp only [coeff_mk, map_add, map_neg, coeff_rescale, hLdef]
    split_ifs with h
    · rw [(Nat.odd_iff.mpr h).neg_one_pow]
      ring
    · rw [(Nat.even_iff.mpr (by omega)).neg_one_pow]
      ring
  rw [hE, evalNeg_exp_subst hL, hodd, formalExp_add hL hnR, formalExp_neg hR]

-- Valuation bounds, written out as: x = 0 or k ≤ v_p(x)

section Val
variable {ι : Type*}
variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.lean#L163-L164 (via LTS Wiki)
theorem valGE_mono {x : ℚ} {k l : ℤ} (hkl : k ≤ l) (hx : (x = 0 ∨ l ≤ padicValRat p (x))) : (x = 0 ∨ k ≤ padicValRat p (x)) :=
  hx.imp_right (hkl.trans ·)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.lean#L166-L174 (via LTS Wiki)
theorem valGE_add {x y : ℚ} {k : ℤ} (hx : (x = 0 ∨ k ≤ padicValRat p (x))) (hy : (y = 0 ∨ k ≤ padicValRat p (y))) :
    (x + y = 0 ∨ k ≤ padicValRat p (x + y)) := by
  rcases hx with rfl | hx
  · simpa using hy
  rcases hy with rfl | hy
  · exact Or.inr (by simpa using hx)
  by_cases h : x+y = 0
  · exact Or.inl h
  · exact Or.inr ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add h))

omit [Fact p.Prime] in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.lean#L177-L180 (via LTS Wiki)
theorem valGE_neg {x : ℚ} {k : ℤ} (hx : (x = 0 ∨ k ≤ padicValRat p (x))) : (-x = 0 ∨ k ≤ padicValRat p (-x)) := by
  rcases hx with rfl | hx
  · simp
  · exact Or.inr (by rwa [padicValRat.neg])

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.lean#L182-L184 (via LTS Wiki)
theorem valGE_sub {x y : ℚ} {k : ℤ} (hx : (x = 0 ∨ k ≤ padicValRat p (x))) (hy : (y = 0 ∨ k ≤ padicValRat p (y))) :
    (x - y = 0 ∨ k ≤ padicValRat p (x - y)) := by
  simpa only [sub_eq_add_neg] using valGE_add hx (valGE_neg hy)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.lean#L186-L192 (via LTS Wiki)
theorem valGE_mul {x y : ℚ} {k l : ℤ} (hx : (x = 0 ∨ k ≤ padicValRat p (x))) (hy : (y = 0 ∨ l ≤ padicValRat p (y))) :
    (x * y = 0 ∨ k + l ≤ padicValRat p (x * y)) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  exact Or.inr (by rw [padicValRat.mul hx0 hy0]; exact add_le_add (hx.resolve_left hx0) (hy.resolve_left hy0))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.lean#L194-L202 (via LTS Wiki)
theorem valGE_sum {k : ℤ} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, (f i = 0 ∨ k ≤ padicValRat p (f i))) :
    (∑ i ∈ s, f i = 0 ∨ k ≤ padicValRat p (∑ i ∈ s, f i)) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [sum_cons]
    exact valGE_add (hf i (mem_cons_self _ _))
      (ih (fun j hj => hf j (mem_cons_of_mem hj)))

omit [Fact p.Prime] in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.lean#L205-L208 (via LTS Wiki)
theorem valGE_nat (j : ℕ) : ((j : ℚ) = 0 ∨ (0 : ℤ) ≤ padicValRat p ((j : ℚ))) := by
  right
  rw [padicValRat.of_nat]
  exact Int.natCast_nonneg _

omit [Fact p.Prime] in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.lean#L211-L214 (via LTS Wiki)
theorem valGE_int (z : ℤ) : ((z : ℚ) = 0 ∨ (0 : ℤ) ≤ padicValRat p ((z : ℚ))) := by
  right
  rw [padicValRat.of_int]
  exact Int.natCast_nonneg _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.lean#L216-L219 (via LTS Wiki)
theorem valGE_p_pow (k : ℕ) : ((p : ℚ) ^ k = 0 ∨ (k : ℤ) ≤ padicValRat p ((p : ℚ) ^ k)) := by
  have hp := Fact.out (p := p.Prime)
  right
  rw [← Nat.cast_pow, padicValRat.of_nat, padicValNat.prime_pow]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.lean#L221-L229 (via LTS Wiki)
theorem coeff_mul_valGE {f g : ℚ⟦X⟧} {u v : ℤ} {n : ℕ}
    (hf : ∀ i ≤ n, (coeff i f = 0 ∨ u ≤ padicValRat p (coeff i f)))
    (hg : ∀ i ≤ n, (coeff i g = 0 ∨ v ≤ padicValRat p (coeff i g))) :
    (coeff n (f * g) = 0 ∨ u + v ≤ padicValRat p (coeff n (f * g))) := by
  rw [coeff_mul]
  apply valGE_sum
  intro ij hij
  have h := mem_antidiagonal.mp hij
  exact valGE_mul (hf ij.1 (by omega)) (hg ij.2 (by omega))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.lean#L231-L240 (via LTS Wiki)
theorem coeff_pow_valGE {f : ℚ⟦X⟧} {u : ℤ} {n : ℕ}
    (hf : ∀ i ≤ n, (coeff i f = 0 ∨ u ≤ padicValRat p (coeff i f))) (k : ℕ) :
    (coeff n (f ^ k) = 0 ∨ (k : ℤ) * u ≤ padicValRat p (coeff n (f ^ k))) := by
  induction k generalizing n with
  | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_mul, coeff_one]
      split <;> simp
  | succ k ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact coeff_mul_valGE (fun i hi => ih (fun j hj => hf j (hj.trans hi))) hf

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.lean#L242-L261 (via LTS Wiki)
theorem formalExp_sub_one_valGE {f : ℚ⟦X⟧} {u : ℤ}
    (hu : 1 ≤ u) (hf0 : constantCoeff f = 0) (hf : ∀ i, (coeff i f = 0 ∨ u ≤ padicValRat p (coeff i f)))
    (n : ℕ) : (coeff n ((exp ℚ).subst f - 1) = 0 ∨ u ≤ padicValRat p (coeff n ((exp ℚ).subst f - 1))) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [coeff_zero_eq_constantCoeff, formalExp_constant hf0]
  rw [map_sub, coeff_one, if_neg hn, sub_zero, exp_coeff_sum hf0]
  apply valGE_sum
  intro k hk
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [coeff_one, hn]
  have hfact : (1 / (k ! : ℚ) = 0 ∨ -(padicValNat p (k !) : ℤ) ≤ padicValRat p (1 / (k ! : ℚ))) := by
    right
    rw [one_div, padicValRat.inv, padicValRat.of_nat]
  have hbound := valGE_mul hfact (coeff_pow_valGE (n := n) (fun i _ => hf i) k)
  apply valGE_mono _ hbound
  have hval := padicValNat_factorial_lt_of_ne_zero (p := p) hk0
  have hl : (padicValNat p (k !) : ℤ) ≤ (k : ℤ)-1 := by omega
  have hmul : (k : ℤ) - 1 ≤ ((k : ℤ) - 1)*u := by
    simpa using (mul_le_mul_of_nonneg_left hu (show 0 ≤ (k : ℤ)-1 by omega))
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.lean#L263-L274 (via LTS Wiki)
theorem local_den {x : ℚ} (hx : (x = 0 ∨ (0 : ℤ) ≤ padicValRat p (x))) : ¬p ∣ x.den := by
  rcases hx with rfl | hx
  · simpa using (Fact.out (p := p.Prime)).not_dvd_one
  intro hd
  have hnum : ¬p ∣ x.num.natAbs := by
    intro hnum
    have hg := Nat.dvd_gcd hnum hd
    rw [x.reduced.gcd_eq_one] at hg
    exact (Fact.out (p := p.Prime)).not_dvd_one hg
  have hv := one_le_padicValNat_of_dvd x.den_ne_zero hd
  rw [padicValRat_def p x, padicValInt, padicValNat.eq_zero_of_not_dvd hnum] at hx
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.lean#L276-L277 (via LTS Wiki)
theorem norm_le_one_of_val {x : ℚ} (hx : (x = 0 ∨ (0 : ℤ) ≤ padicValRat p (x))) :
    ‖(x : ℚ_[p])‖ ≤ 1 := Padic.norm_rat_le_one (local_den hx)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.lean#L279-L287 (via LTS Wiki)
theorem val_one_of_norm_lt {x : ℚ} (hx : ‖(x : ℚ_[p])‖ < 1) : (x = 0 ∨ (1 : ℤ) ≤ padicValRat p (x)) := by
  rcases eq_or_ne x 0 with h | h
  · exact Or.inl h
  right
  rw [Padic.eq_padicNorm, padicNorm.eq_zpow_of_nonzero h] at hx
  have hp1 : (1 : ℚ) < p := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt
  have hx' : (p : ℚ) ^ (-padicValRat p x) < 1 := by exact_mod_cast hx
  have := (zpow_lt_one_iff_right₀ hp1).mp hx'
  omega

-- Integrality at one prime (Frobenius congruence and the Dieudonne-Dwork step)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.lean#L291-L325 (via LTS Wiki)
private theorem pow_congr_expand {f : ℚ⟦X⟧}
    (hf : ∀ i, (coeff i f = 0 ∨ (0 : ℤ) ≤ padicValRat p (coeff i f))) (n : ℕ) :
    (coeff n (f ^ p - f.expand p (Fact.out (p := p.Prime)).ne_zero) = 0 ∨ (1 : ℤ) ≤ padicValRat p (coeff n (f ^ p - f.expand p (Fact.out (p := p.Prime)).ne_zero))) := by
  let g : ℤ_[p]⟦X⟧ := PowerSeries.mk (fun i => ⟨((coeff i f : ℚ) : ℚ_[p]), norm_le_one_of_val (hf i)⟩)
  have hg : g.map PadicInt.Coe.ringHom = f.map (Rat.castHom ℚ_[p]) := by
    ext i
    rw [coeff_map, coeff_map]
    simp only [g]
    erw [coeff_mk]
    rfl
  have h : (g^p - g.expand p (Fact.out (p := p.Prime)).ne_zero).map PadicInt.toZMod = 0 := by
    rw [map_sub, map_pow, PowerSeries.map_expand]
    have hF : ((g.map PadicInt.toZMod).expand p (Fact.out (p := p.Prime)).ne_zero).map
        (frobenius (ZMod p) p) = (g.map PadicInt.toZMod)^p := by
      exact MvPowerSeries.map_frobenius_expand p (Fact.out (p := p.Prime)).ne_zero
    have hF' : frobenius (ZMod p) p = RingHom.id (ZMod p) := by
      ext x
      exact ZMod.pow_card x
    rw [hF', PowerSeries.map_id] at hF
    change ((g.map PadicInt.toZMod).expand p (Fact.out (p := p.Prime)).ne_zero) = _ at hF
    rw [hF, sub_self]
  have hn := congrArg (coeff n) h
  rw [coeff_map, map_zero, ← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal,
    PadicInt.mem_nonunits] at hn
  have hMap : (g^p - g.expand p (Fact.out (p := p.Prime)).ne_zero).map PadicInt.Coe.ringHom =
      (f^p - f.expand p (Fact.out (p := p.Prime)).ne_zero).map (Rat.castHom ℚ_[p]) := by
    rw [map_sub, map_pow, PowerSeries.map_expand, hg, map_sub, map_pow, PowerSeries.map_expand]
  have hc := congrArg (coeff n) hMap
  rw [coeff_map, coeff_map] at hc
  apply val_one_of_norm_lt
  rw [PadicInt.norm_def] at hn
  change ‖((coeff n (g^p - g.expand p _) : ℤ_[p]) : ℚ_[p])‖ < 1 at hn
  have : ((coeff n (g^p - g.expand p (Fact.out (p := p.Prime)).ne_zero) : ℤ_[p]) : ℚ_[p]) =
    ((coeff n (f^p - f.expand p (Fact.out (p := p.Prime)).ne_zero) : ℚ) : ℚ_[p]) := hc
  rwa [this] at hn

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.lean#L327-L339 (via LTS Wiki)
private theorem coeff_mul_first {f g : ℚ⟦X⟧} {n : ℕ}
    (hf : ∀ i < n, coeff i f = 0) :
    coeff n (f*g) = coeff n f * constantCoeff g := by
  rw [coeff_mul, ← coeff_zero_eq_constantCoeff]
  apply sum_eq_single (n,0)
  · intro p hp hne
    have h := mem_antidiagonal.mp hp
    have hlt : p.1 < n := by
      by_contra! hle
      apply hne
      apply Prod.ext <;> omega
    simp [hf p.1 hlt]
  · simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.lean#L341-L348 (via LTS Wiki)
private theorem pow_first_difference {f g : ℚ⟦X⟧} {n : ℕ}
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (hfg : ∀ j < n, coeff j f = coeff j g) (k : ℕ) :
    coeff n (f^k-g^k) = ((coeff n f) - (coeff n g))*(k : ℚ) := by
  rw [← (Commute.all f g).mul_geom_sum₂ k, coeff_mul_first (by
    intro j hj
    simp [hfg j hj]), map_sub]
  simp [hf, hg]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.lean#L350-L398 (via LTS Wiki)
theorem integral_of_prime_factor {F G : ℚ⟦X⟧}
    (hF : constantCoeff F = 1)
    (hG : ∀ j, (coeff j (G - 1) = 0 ∨ (1 : ℤ) ≤ padicValRat p (coeff j (G - 1))))
    (he : F^p = F.expand p (Fact.out (p := p.Prime)).ne_zero * G)
    (n : ℕ) : (coeff n F = 0 ∨ (0 : ℤ) ≤ padicValRat p (coeff n F)) := by
  have hp1 := (Fact.out (p := p.Prime)).one_lt
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simp [coeff_zero_eq_constantCoeff, hF]
    let f : ℚ⟦X⟧ := PowerSeries.mk (fun j => if j < n then coeff j F else 0)
    have hf : ∀ j, (coeff j f = 0 ∨ (0 : ℤ) ≤ padicValRat p (coeff j f)) := by
      intro j
      by_cases hj : j < n
      · simpa [f, hj] using ih j hj
      · simp [f, hj]
    have hf0 : constantCoeff f = 1 := by
      simp [f, Nat.pos_of_ne_zero hn, coeff_zero_eq_constantCoeff, hF]
    have hf3 := pow_congr_expand hf n
    have h3eq : (coeff n (F ^ p - F.expand p (Fact.out (p := p.Prime)).ne_zero) = 0 ∨ (1 : ℤ) ≤ padicValRat p (coeff n (F ^ p - F.expand p (Fact.out (p := p.Prime)).ne_zero))) := by
      rw [he, ← mul_sub_one]
      simpa only [zero_add] using coeff_mul_valGE (f := F.expand p (Fact.out (p := p.Prime)).ne_zero)
        (g := G-1) (n := n) (u := 0) (v := 1)
        (fun i hi => (show (coeff i (F.expand p (Fact.out (p := p.Prime)).ne_zero) = 0 ∨ (0 : ℤ) ≤ padicValRat p (coeff i (F.expand p (Fact.out (p := p.Prime)).ne_zero))) from by
          rw [coeff_expand]
          split
          · exact ih (i/p) (by
              by_cases hi0 : i = 0
              · simpa [hi0] using Nat.pos_of_ne_zero hn
              exact (Nat.div_lt_self (Nat.pos_of_ne_zero hi0) hp1).trans_le hi)
          · exact Or.inl rfl)) (fun j _ => hG j)
    have hE : coeff n (F.expand p (Fact.out (p := p.Prime)).ne_zero) =
        coeff n (f.expand p (Fact.out (p := p.Prime)).ne_zero) := by
      rw [coeff_expand, coeff_expand]
      split <;> simp [f, Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp1]
    have hdiff := valGE_sub h3eq hf3
    simp only [map_sub, hE, sub_sub_sub_cancel_right] at hdiff
    rw [← map_sub, pow_first_difference (k := p) hF hf0 (by
      intro i hi
      simp [f, hi])] at hdiff
    simp only [f, coeff_mk, lt_irrefl, if_false, sub_zero] at hdiff
    rcases eq_or_ne (coeff n F) 0 with hc | hc
    · exact Or.inl hc
    right
    have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out (p := p.Prime)).ne_zero
    have hval := hdiff.resolve_left (mul_ne_zero hc hpQ)
    rw [padicValRat.mul hc hpQ, padicValRat.self hp1] at hval
    omega

-- Exponential of a logarithm with Gauss-congruent input

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.lean#L402-L436 (via LTS Wiki)
theorem log_gauss_gen (b : ℕ → ℚ)
    (hb : ∀ j, (b j = 0 ∨ (0 : ℤ) ≤ padicValRat p (b j)))
    (hg : ∀ m, m ≠ 0 → (b (p * m) - b m = 0 ∨ ((padicValNat p m : ℤ) + 1) ≤ padicValRat p (b (p * m) - b m)))
    (j : ℕ) :
    (coeff j (C (p : ℚ) * (PowerSeries.mk fun i => b i / (i : ℚ)) -
        (PowerSeries.mk fun i => b i / (i : ℚ)).expand p (Fact.out (p := p.Prime)).ne_zero) = 0 ∨ (1 : ℤ) ≤ padicValRat p (coeff j (C (p : ℚ) * (PowerSeries.mk fun i => b i / (i : ℚ)) -
        (PowerSeries.mk fun i => b i / (i : ℚ)).expand p (Fact.out (p := p.Prime)).ne_zero))) := by
  have hp := Fact.out (p := p.Prime)
  rw [map_sub, coeff_C_mul, coeff_expand]
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  by_cases hd : p ∣ j
  · obtain ⟨m,rfl⟩ := hd
    have hm : m ≠ 0 := right_ne_zero_of_mul hj
    rw [if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp.pos]
    simp only [coeff_mk, Nat.cast_mul]
    have he : (p : ℚ)*(b (p*m)/((p : ℚ)*(m : ℚ))) - b m/(m : ℚ) =
        (b (p*m) - b m) * (m : ℚ)⁻¹ := by
      have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm
      have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      field_simp
    rw [he]
    have hs := hg m hm
    have hv : ((m : ℚ)⁻¹ = 0 ∨ (-(padicValNat p m : ℤ)) ≤ padicValRat p ((m : ℚ)⁻¹)) := by
      right
      rw [padicValRat.inv, padicValRat.of_nat]
    exact valGE_mono (by omega) (valGE_mul hs hv)
  · rw [if_neg hd, sub_zero]
    simp only [coeff_mk, div_eq_mul_inv]
    have hv : ((j : ℚ)⁻¹ = 0 ∨ (0 : ℤ) ≤ padicValRat p ((j : ℚ)⁻¹)) := by
      right
      rw [padicValRat.inv, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hd]
      simp
    have hprime : ((p : ℚ) = 0 ∨ (1 : ℤ) ≤ padicValRat p ((p : ℚ))) := Or.inr (padicValRat.self hp.one_lt).ge
    simpa only [add_zero] using valGE_mul hprime (valGE_mul (hb j) hv)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.lean#L438-L459 (via LTS Wiki)
theorem exp_integral_gen (b : ℕ → ℚ)
    (hb : ∀ j, (b j = 0 ∨ (0 : ℤ) ≤ padicValRat p (b j)))
    (hg : ∀ m, m ≠ 0 → (b (p * m) - b m = 0 ∨ ((padicValNat p m : ℤ) + 1) ≤ padicValRat p (b (p * m) - b m)))
    (n : ℕ) : (coeff n ((exp ℚ).subst (PowerSeries.mk fun i => b i / (i : ℚ))) = 0 ∨ (0 : ℤ) ≤ padicValRat p (coeff n ((exp ℚ).subst (PowerSeries.mk fun i => b i / (i : ℚ))))) := by
  have hp := Fact.out (p := p.Prime)
  obtain ⟨L, hLdef⟩ : ∃ L : ℚ⟦X⟧, L = PowerSeries.mk fun i => b i / (i : ℚ) := ⟨_, rfl⟩
  rw [← hLdef]
  have hL0 : constantCoeff L = 0 := by simp [hLdef]
  obtain ⟨d, hddef⟩ : ∃ d : ℚ⟦X⟧, d = C (p : ℚ) * L - L.expand p hp.ne_zero := ⟨_, rfl⟩
  have hd : constantCoeff d = 0 := by
    rw [hddef, ← coeff_zero_eq_constantCoeff, map_sub, coeff_C_mul, coeff_expand]
    simp [coeff_zero_eq_constantCoeff, hL0]
  refine integral_of_prime_factor (F := (exp ℚ).subst L) (G := (exp ℚ).subst d)
    (formalExp_constant hL0)
    (fun j => formalExp_sub_one_valGE le_rfl hd (by
      intro i
      rw [hddef, hLdef]
      exact log_gauss_gen b hb hg i) j) ?_ n
  rw [← formalExp_C_nat_mul hL0 p, formalExp_expand hL0, ← formalExp_add (by simp [hL0]) hd]
  congr 1
  rw [hddef]
  ring

end Val

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.lean#L463-L469 (via LTS Wiki)
theorem integral_of_valuations {x : ℚ}
    (h : ∀ p : ℕ, p.Prime → (x = 0 ∨ (0 : ℤ) ≤ padicValRat p x)) : ∃ z : ℤ, x = (z : ℚ) := by
  refine ⟨x.num, (Rat.den_eq_one_iff x).mp ?_ |>.symm⟩
  by_contra! hd
  obtain ⟨p, hp, hpdiv⟩ := Nat.exists_prime_and_dvd hd
  have : Fact p.Prime := ⟨hp⟩
  exact local_den (h p hp) hpdiv

-- The odd input sequence b(j) = 2 c(j-1) for odd j, 0 for even j

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.lean#L473-L527 (via LTS Wiki)
theorem odd_input_gauss
    (hG : ∀ q : ℕ, q.Prime → 3 ≤ q → ∀ m s : ℕ, 0 < m → 0 < s →
      (q : ℤ) ^ s ∣ (OMA.S_oeis_a362729.c (m * q ^ s - 1) : ℤ) - (OMA.S_oeis_a362729.c (m * q ^ (s - 1) - 1) : ℤ))
    {p : ℕ} [Fact p.Prime] (m : ℕ) (hm : m ≠ 0) :
    (((if (p * m) % 2 = 1 then 2 * OMA.S_oeis_a362729.c ((p * m) - 1) else 0 : ℕ) : ℚ) - ((if m % 2 = 1 then 2 * OMA.S_oeis_a362729.c (m - 1) else 0 : ℕ) : ℚ) = 0 ∨ ((padicValNat p m : ℤ) + 1) ≤ padicValRat p (((if (p * m) % 2 = 1 then 2 * OMA.S_oeis_a362729.c ((p * m) - 1) else 0 : ℕ) : ℚ) - ((if m % 2 = 1 then 2 * OMA.S_oeis_a362729.c (m - 1) else 0 : ℕ) : ℚ))) := by
  have hp := Fact.out (p := p.Prime)
  by_cases h2 : p = 2
  · subst h2
    have he : (2*m) % 2 ≠ 1 := by omega
    rw [if_neg he]
    by_cases hodd : m % 2 = 1
    · rw [if_pos hodd]
      have hd : ¬2 ∣ m := by omega
      rw [padicValNat.eq_zero_of_not_dvd hd]
      push_cast
      have hv : ((2 : ℚ) = 0 ∨ (1 : ℤ) ≤ padicValRat 2 ((2 : ℚ))) := Or.inr (padicValRat.self (p := 2) (by decide)).ge
      have ht := valGE_neg (valGE_mul hv (valGE_nat (p := 2) (OMA.S_oeis_a362729.c (m - 1))))
      simpa only [Nat.cast_zero, zero_add, add_zero, zero_sub, neg_mul] using ht
    · rw [if_neg hodd]
      simp
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
    have hpar : (p*m) % 2 = m % 2 := by rw [Nat.mul_mod, hpodd, one_mul, Nat.mod_mod]
    rw [hpar]
    by_cases hodd : m % 2 = 1
    · rw [if_pos hodd, if_pos hodd]
      obtain ⟨m0, hm0⟩ : p ^ (padicValNat p m) ∣ m := pow_padicValNat_dvd
      have hm0pos : 0 < m0 := by
        rcases Nat.eq_zero_or_pos m0 with h | h
        · rw [h, mul_zero] at hm0
          exact absurd hm0 hm
        · exact h
      have h := hG p hp hp3 m0 (padicValNat p m + 1) hm0pos (by omega)
      have e1 : m0 * p ^ (padicValNat p m + 1) = p * m := by
        conv_rhs => rw [hm0]
        ring
      have e2 : m0 * p ^ (padicValNat p m + 1 - 1) = m := by
        rw [Nat.add_sub_cancel]
        conv_rhs => rw [hm0]
        ring
      rw [e1, e2] at h
      obtain ⟨w, hw⟩ := h
      have hwq := congrArg (Int.cast : ℤ → ℚ) hw
      push_cast at hwq
      have heq : ((2 * OMA.S_oeis_a362729.c (p * m - 1) : ℕ) : ℚ) -
          ((2 * OMA.S_oeis_a362729.c (m - 1) : ℕ) : ℚ) =
          2 * ((p : ℚ) ^ (padicValNat p m + 1) * (w : ℚ)) := by
        push_cast
        linear_combination 2 * hwq
      rw [heq]
      have ht := valGE_mul (valGE_nat (p := p) 2)
        (valGE_mul (valGE_p_pow (p := p) (padicValNat p m + 1)) (valGE_int (p := p) w))
      exact valGE_mono (by omega) ht
    · rw [if_neg hodd, if_neg hodd]
      simp

-- Integrality of every power of the odd exponential

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.lean#L531-L546 (via LTS Wiki)
theorem integral
    (hG : ∀ q : ℕ, q.Prime → 3 ≤ q → ∀ m s : ℕ, 0 < m → 0 < s →
      (q : ℤ) ^ s ∣ (OMA.S_oeis_a362729.c (m * q ^ s - 1) : ℤ) - (OMA.S_oeis_a362729.c (m * q ^ (s - 1) - 1) : ℤ))
    (n k : ℕ) :
    ∃ z : ℤ, PowerSeries.coeff k (((PowerSeries.exp ℚ).subst (PowerSeries.mk (fun i => if i % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i - 1) : ℚ) / (i : ℚ) else 0))) ^ n) = (z : ℚ) := by
  have hL : PowerSeries.mk (fun i => if i % 2 = 1 then 2 * (OMA.S_oeis_a362729.c (i - 1) : ℚ) / (i : ℚ) else 0) = PowerSeries.mk (fun i => ((if i % 2 = 1 then 2 * OMA.S_oeis_a362729.c (i - 1) else 0 : ℕ) : ℚ) / (i : ℚ)) := by
    ext i
    simp only [coeff_mk]
    split_ifs <;> push_cast <;> ring
  rw [hL]
  apply integral_of_valuations
  intro q hq
  have : Fact q.Prime := ⟨hq⟩
  simpa only [mul_zero] using coeff_pow_valGE (p := q) (n := k) (u := 0)
    (fun j _ => exp_integral_gen (p := q) (fun i => ((if i % 2 = 1 then 2 * OMA.S_oeis_a362729.c (i - 1) else 0 : ℕ) : ℚ))
      (fun j => valGE_nat _) (fun m hm => odd_input_gauss hG m hm) j) n

end A729A

namespace A729C1
open PowerSeries Finset
open scoped PowerSeries

open A729A

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.lean#L978-L1001 (via LTS Wiki)
theorem multiples_sum (f : ℕ → ℚ) {p n : ℕ} (hp : 0 < p) :
    (∑ k ∈ range (p*n+1), if p ∣ k then f (k/p) else 0) = ∑ k ∈ range (n+1), f k := by
  rw [← sum_filter]
  apply sum_nbij (· / p)
  · intro k hk
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hk
    have hmul := Nat.mul_div_cancel' h₂
    have hle : k ≤ p*n := by simpa [Nat.lt_succ_iff] using mem_range.mp h₁
    apply mem_range.mpr
    rw [Nat.lt_succ_iff]
    exact Nat.le_of_mul_le_mul_left (hmul.symm ▸ hle) hp
  · intro a ha b hb he
    have ha' := Nat.mul_div_cancel' (mem_filter.mp (Finset.mem_coe.mp ha)).2
    have hb' := Nat.mul_div_cancel' (mem_filter.mp (Finset.mem_coe.mp hb)).2
    change a/p = b/p at he
    rw [← ha', ← hb', he]
  · intro k hk
    have hk' := mem_range.mp (Finset.mem_coe.mp hk)
    refine ⟨p*k, ?_, Nat.mul_div_cancel_left k hp⟩
    apply Finset.mem_coe.mpr
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.mul_le_mul_left p (Nat.le_of_lt_succ hk'))), dvd_mul_right p k⟩
  · intro k _
    rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.lean#L1003-L1023 (via LTS Wiki)
theorem coeff_expand_mul_conv (A G : ℚ⟦X⟧) {p : ℕ} (hp : 0 < p) (M : ℕ) :
    coeff (p * M) (A.expand p hp.ne' * G) =
      ∑ j ∈ range (M+1), coeff (M - j) A * coeff (p * j) G := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h1 : ∀ k ∈ range (p * M + 1),
      coeff k (A.expand p hp.ne') * coeff (p * M - k) G =
        if p ∣ k then (fun t => coeff t A * coeff (p * (M - t)) G) (k / p) else 0 := by
    intro k _
    rw [coeff_expand]
    split_ifs with hk
    · obtain ⟨t, rfl⟩ := hk
      simp only [Nat.mul_div_cancel_left t hp, Nat.mul_sub]
    · simp
  rw [sum_congr rfl h1]
  refine (multiples_sum (fun t => coeff t A * coeff (p * (M - t)) G) hp).trans ?_
  rw [← sum_range_reflect]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  simp only [Nat.add_sub_cancel]
  rw [Nat.sub_sub_self (by omega : j ≤ M)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.lean#L1025-L1039 (via LTS Wiki)
theorem log_split (L : ℚ⟦X⟧) {p : ℕ} (hp : 0 < p) (M : ℕ) :
    C ((p * M : ℕ) : ℚ) * L =
      C (M : ℚ) * L.expand p hp.ne' +
        C ((p * M : ℕ) : ℚ) * PowerSeries.mk (fun i => if p ∣ i then
          PowerSeries.coeff i L - PowerSeries.coeff (i / p) L / (p : ℚ) else PowerSeries.coeff i L) := by
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  ext i
  simp only [map_add, coeff_C_mul, coeff_expand, coeff_mk]
  by_cases h : p ∣ i
  · simp only [if_pos h]
    push_cast
    field_simp
    ring
  · simp only [if_neg h]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.lean#L1041-L1085 (via LTS Wiki)
theorem split (L : PowerSeries ℚ) (hL : PowerSeries.constantCoeff L = 0) (p M : ℕ) (hp : 0 < p) :
    PowerSeries.coeff (p * M) (((PowerSeries.exp ℚ).subst L) ^ (p * M)) - PowerSeries.coeff M (((PowerSeries.exp ℚ).subst L) ^ M) =
      ∑ j ∈ Finset.Icc 1 M, PowerSeries.coeff (M - j) (((PowerSeries.exp ℚ).subst L) ^ M) *
        PowerSeries.coeff (p * j) ((PowerSeries.exp ℚ).subst (PowerSeries.C ((p * M : ℕ) : ℚ) *
          PowerSeries.mk (fun i => if p ∣ i then PowerSeries.coeff i L - PowerSeries.coeff (i / p) L / (p : ℚ) else PowerSeries.coeff i L)) - 1) := by
  set D : ℚ⟦X⟧ := PowerSeries.mk (fun i => if p ∣ i then PowerSeries.coeff i L -
    PowerSeries.coeff (i / p) L / (p : ℚ) else PowerSeries.coeff i L) with hDdef
  have hD : constantCoeff D = 0 := by
    rw [← coeff_zero_eq_constantCoeff, hDdef, coeff_mk, if_pos (dvd_zero p), Nat.zero_div,
      coeff_zero_eq_constantCoeff, hL]
    simp
  have hCD : constantCoeff (C ((p * M : ℕ) : ℚ) * D) = 0 := by simp [hD]
  have hLe : constantCoeff (L.expand p hp.ne') = 0 := by simp [hL]
  have hCL : constantCoeff (C (M : ℚ) * L.expand p hp.ne') = 0 := by simp [hLe]
  set G : ℚ⟦X⟧ := (exp ℚ).subst (C ((p * M : ℕ) : ℚ) * D) with hG
  have hser : ((exp ℚ).subst L) ^ (p * M) = PowerSeries.expand p hp.ne' (((exp ℚ).subst L) ^ M) * G := by
    rw [← formalExp_C_nat_mul hL (p * M), log_split L hp M, ← hDdef,
      formalExp_add hCL hCD, formalExp_C_nat_mul hLe, ← formalExp_expand hL, map_pow]
  rw [hser, coeff_expand_mul_conv _ _ hp M]
  have hG0 : coeff 0 (G - 1) = 0 := by
    rw [map_sub, coeff_zero_eq_constantCoeff, hG, formalExp_constant hCD]
    simp
  have hsub : ∑ j ∈ Finset.Icc 1 M, coeff (M - j) (((exp ℚ).subst L) ^ M) * coeff (p * j) (G - 1) =
      ∑ j ∈ range (M+1), coeff (M - j) (((exp ℚ).subst L) ^ M) * coeff (p * j) (G - 1) := by
    apply sum_subset
    · intro j hj
      have := mem_Icc.mp hj
      exact mem_range.mpr (by omega)
    · intro j hj hn
      have h0 : j = 0 := by
        by_contra hne
        exact hn (mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hne, by have := mem_range.mp hj; omega⟩)
      subst h0
      simp [hG0]
  rw [hsub]
  simp only [map_sub, mul_sub, sum_sub_distrib]
  congr 1
  rw [sum_eq_single 0]
  · simp
  · intro j _ hj
    have : p * j ≠ 0 := Nat.mul_ne_zero hp.ne' hj
    simp [coeff_one, this]
  · intro h
    exact absurd (mem_range.mpr (Nat.succ_pos M)) h

end A729C1

namespace A729C3

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.lean#L1453-L1470 (via LTS Wiki)
theorem int_of_pdiv {p : ℕ} (hp : p.Prime) {k : ℕ} {x : ℚ} (z : ℤ) (hz : x = z)
    (hx : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x = (p : ℚ) ^ k * u / v) :
    ∃ w : ℤ, x = (p : ℚ) ^ k * w := by
  obtain ⟨u, v, hv, hx⟩ := hx
  have hv0 : (v : ℚ) ≠ 0 := by
    intro h0; apply hv; rw [Int.cast_eq_zero.mp h0]; exact dvd_zero _
  have key : z * v = (p : ℤ) ^ k * u := by
    have : (z : ℚ) * v = (p : ℚ) ^ k * u := by
      rw [← hz, hx]; field_simp
    exact_mod_cast this
  have hcop : IsCoprime ((p : ℤ) ^ k) v := by
    apply IsCoprime.pow_left
    exact ((Nat.prime_iff_prime_int.mp hp).irreducible.coprime_iff_not_dvd).mpr hv
  have hd : (p : ℤ) ^ k ∣ z := by
    have : (p : ℤ) ^ k ∣ z * v := ⟨u, key⟩
    exact hcop.dvd_of_dvd_mul_right this
  obtain ⟨w, hw⟩ := hd
  exact ⟨w, by rw [hz, hw]; push_cast; ring⟩

end A729C3

/- Moment recurrence and assembly from adammcarter, PR 221648,
following the A362726 engine and the merged a333091 proof. We use
the quadratic bound for every positive level including the first. -/

namespace A729H3B

open PowerSeries Finset

variable {g : ℕ → ℤ}

section Val
variable {p : ℕ} [Fact p.Prime]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.H3.R1.lean#L30-L39 (via LTS Wiki)
theorem vdiv_nat {x : ℚ} {k : ℤ} (hx : x = 0 ∨ k ≤ padicValRat p x) (j : ℕ) (hj : j ≠ 0) :
    x / (j : ℚ) = 0 ∨ k - (padicValNat p j : ℤ) ≤ padicValRat p (x / (j : ℚ)) := by
  by_cases hx0 : x = 0
  · left; rw [hx0, zero_div]
  · right
    have hj' : (j : ℚ) ≠ 0 := by exact_mod_cast hj
    rw [padicValRat.div hx0 hj', padicValRat.of_nat]
    rcases hx with h | h
    · exact absurd h hx0
    · linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.H3.R1.lean#L41-L57 (via LTS Wiki)
theorem valGE_of_pdiv {x : ℚ} {k : ℕ} (hx : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x = (p : ℚ) ^ k * u / v) :
    x = 0 ∨ (k : ℤ) ≤ padicValRat p x := by
  obtain ⟨u, v, hv, rfl⟩ := hx
  by_cases hu : (u : ℚ) = 0
  · left; rw [hu]; simp
  have hv0 : (v : ℚ) ≠ 0 := by
    intro h0; apply hv; rw [Int.cast_eq_zero.mp h0]; exact dvd_zero _
  right
  have hp := Fact.out (p := p.Prime)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [padicValRat.div (mul_ne_zero (pow_ne_zero _ hp0) hu) hv0, padicValRat.mul (pow_ne_zero _ hp0) hu,
    ← Nat.cast_pow, padicValRat.of_nat, padicValNat.prime_pow, padicValRat.of_int, padicValRat.of_int]
  have : padicValInt p v = 0 := padicValInt.eq_zero_of_not_dvd hv
  rw [this]
  push_cast
  have : (0 : ℤ) ≤ (padicValInt p u : ℤ) := Int.natCast_nonneg _
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.H3.R1.lean#L59-L76 (via LTS Wiki)
theorem pdiv_of_valGE {x : ℚ} {k : ℕ} (hx : x = 0 ∨ (k : ℤ) ≤ padicValRat p x) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x = (p : ℚ) ^ k * u / v := by
  have hp := Fact.out (p := p.Prime)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  by_cases hx0 : x = 0
  · exact ⟨0, 1, (Nat.prime_iff_prime_int.mp hp).not_dvd_one, by simp [hx0]⟩
  set y := x / (p : ℚ) ^ k with hy
  have hyv : y = 0 ∨ (0 : ℤ) ≤ padicValRat p y := by
    right
    rw [hy, padicValRat.div hx0 (pow_ne_zero _ hp0), ← Nat.cast_pow, padicValRat.of_nat, padicValNat.prime_pow]
    rcases hx with h | h
    · exact absurd h hx0
    · linarith
  have hd := A729A.local_den hyv
  refine ⟨y.num, y.den, ?_, ?_⟩
  · intro h; exact hd (Int.natCast_dvd_natCast.mp h)
  · rw [mul_div_assoc, Int.cast_natCast, Rat.num_div_den, hy]
    field_simp

end Val

section Engine
variable {p : ℕ} [Fact p.Prime]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.H3.R1.lean#L83-L118 (via LTS Wiki)
theorem engine (μ : ℕ → ℕ → ℕ → ℚ) (Dc : ℕ → ℕ → ℚ)
    (hD : ∀ e k, Dc e k = 0 ∨ (0 : ℤ) ≤ padicValRat p (Dc e k))
    (hrec : ∀ r, 1 ≤ r → ∀ d j, μ (r + 1) d j = (p : ℚ) ^ d * ∑ i ∈ range (d + 1), (d.choose i : ℚ) *
        ∑ k ∈ range (p * j + 1), Dc (d - i) (p * j - k) * μ r i k)
    (h0 : ∀ r j, 1 ≤ r → μ r 0 j = 0)
    (h1 : ∀ r j, 1 ≤ r → μ r 1 j = 0 ∨ 3 * (r : ℤ) ≤ padicValRat p (μ r 1 j))
    (h2 : ∀ r j, 1 ≤ r → μ r 2 j = 0 ∨ 3 * (r : ℤ) ≤ padicValRat p (μ r 2 j))
    (hb : ∀ d j, 3 ≤ d → μ 1 d j = 0 ∨ (d : ℤ) ≤ padicValRat p (μ 1 d j)) :
    ∀ r, 1 ≤ r → ∀ d j, 3 ≤ d → μ r d j = 0 ∨ 3 * (r : ℤ) + d - 3 ≤ padicValRat p (μ r d j) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    intro d j hd
    exact A729A.valGE_mono (by push_cast; omega) (hb d j hd)
  | succ r hr ih =>
    intro d j hd
    rw [hrec r hr d j]
    have hsum : (∑ i ∈ range (d + 1), (d.choose i : ℚ) *
        ∑ k ∈ range (p * j + 1), Dc (d - i) (p * j - k) * μ r i k) = 0 ∨
        3 * (r : ℤ) ≤ padicValRat p (∑ i ∈ range (d + 1), (d.choose i : ℚ) *
        ∑ k ∈ range (p * j + 1), Dc (d - i) (p * j - k) * μ r i k) := by
      apply A729A.valGE_sum
      intro i _
      have hin : (∑ k ∈ range (p * j + 1), Dc (d - i) (p * j - k) * μ r i k) = 0 ∨
          3 * (r : ℤ) ≤ padicValRat p (∑ k ∈ range (p * j + 1), Dc (d - i) (p * j - k) * μ r i k) := by
        apply A729A.valGE_sum
        intro k _
        have hm : μ r i k = 0 ∨ 3 * (r : ℤ) ≤ padicValRat p (μ r i k) := by
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with h | h | h | h
          · left; subst h; exact h0 r k hr
          · subst h; exact h1 r k hr
          · subst h; exact h2 r k hr
          · exact A729A.valGE_mono (by omega) (ih i k h)
        exact A729A.valGE_mono (by simp) (A729A.valGE_mul (hD _ _) hm)
      exact A729A.valGE_mono (by simp) (A729A.valGE_mul (A729A.valGE_nat (p := p) (d.choose i)) hin)
    exact A729A.valGE_mono (by push_cast; omega) (A729A.valGE_mul (A729A.valGE_p_pow (p := p) d) hsum)

end Engine

section Series
variable {p : ℕ} [Fact p.Prime]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.H3.R1.lean#L125-L130 (via LTS Wiki)
theorem T_one (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0) : T 1 = 0 := by
  ext i
  rw [hT]
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.H3.R1.lean#L132-L166 (via LTS Wiki)
theorem T_rec (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (D : PowerSeries ℚ) (hD : ∀ i, coeff i D = if p ∣ i then (g i : ℚ) / (i : ℚ) -
      (g (i / p) : ℚ) / ((i / p : ℕ) : ℚ) / (p : ℚ) else (g i : ℚ) / (i : ℚ))
    (r : ℕ) (hne : p ^ r ≠ 0) :
    T (p ^ (r + 1)) = C (p : ℚ) * (T (p ^ r) + PowerSeries.expand (p ^ r) hne D) := by
  have hp := Fact.out (p := p.Prime)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpr : 0 < p ^ r := pow_pos hp.pos r
  ext i
  rw [coeff_C_mul, map_add, hT, hT, coeff_expand]
  by_cases h1 : p ^ r ∣ i
  · obtain ⟨k, rfl⟩ := h1
    rw [if_pos (dvd_mul_right _ _), if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left k hpr, hD k]
    by_cases h2 : p ∣ k
    · obtain ⟨m, rfl⟩ := h2
      have e1 : p ^ r * (p * m) = p ^ (r + 1) * m := by ring
      rw [if_pos (show p ^ (r + 1) ∣ p ^ r * (p * m) from ⟨m, e1⟩), if_pos (dvd_mul_right _ _), e1,
        Nat.mul_div_cancel_left m (pow_pos hp.pos (r + 1)), Nat.mul_div_cancel_left m hp.pos]
      generalize ((g (p ^ (r + 1) * m) : ℚ) / ((p ^ (r + 1) * m : ℕ) : ℚ)) = A
      generalize ((g (p * m) : ℚ) / ((p * m : ℕ) : ℚ)) = B
      generalize ((g m : ℚ) / ((m : ℕ) : ℚ)) = Cm
      push_cast
      field_simp
      ring
    · have h3 : ¬ p ^ (r + 1) ∣ p ^ r * k := by
        intro h; apply h2; rw [pow_succ] at h; exact (Nat.mul_dvd_mul_iff_left hpr).mp h
      rw [if_neg h3, if_neg h2]
      push_cast
      ring
  · have h3 : ¬ p ^ (r + 1) ∣ i := fun h => h1 (dvd_trans (pow_dvd_pow p (Nat.le_succ r)) h)
    rw [if_neg h1, if_neg h3, if_neg h1]
    push_cast
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.H3.R1.lean#L168-L185 (via LTS Wiki)
theorem R_rec (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (D : PowerSeries ℚ) (hD : ∀ i, coeff i D = if p ∣ i then (g i : ℚ) / (i : ℚ) -
      (g (i / p) : ℚ) / ((i / p : ℕ) : ℚ) / (p : ℚ) else (g i : ℚ) / (i : ℚ))
    (r d j : ℕ) :
    coeff (p ^ (r + 1) * j) (T (p ^ (r + 1)) ^ d) = (p : ℚ) ^ d * ∑ i ∈ range (d + 1), (d.choose i : ℚ) *
      ∑ k ∈ range (p * j + 1), coeff (p * j - k) (D ^ (d - i)) * coeff (p ^ r * k) (T (p ^ r) ^ i) := by
  have hp := Fact.out (p := p.Prime)
  have hpr : 0 < p ^ r := pow_pos hp.pos r
  rw [T_rec T hT D hD r hpr.ne', mul_pow, ← map_pow, coeff_C_mul, add_pow, map_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  have e : T (p ^ r) ^ i * (PowerSeries.expand (p ^ r) hpr.ne' D) ^ (d - i) * ((d.choose i : ℕ) : PowerSeries ℚ) =
      C ((d.choose i : ℕ) : ℚ) * (PowerSeries.expand (p ^ r) hpr.ne' (D ^ (d - i)) * T (p ^ r) ^ i) := by
    rw [map_pow, map_natCast]; ring
  rw [e, coeff_C_mul, show p ^ (r + 1) * j = p ^ r * (p * j) by ring, A729C1.coeff_expand_mul_conv _ _ hpr (p * j)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.H3.R1.lean#L187-L207 (via LTS Wiki)
theorem mu_rec (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (D : PowerSeries ℚ) (hD : ∀ i, coeff i D = if p ∣ i then (g i : ℚ) / (i : ℚ) -
      (g (i / p) : ℚ) / ((i / p : ℕ) : ℚ) / (p : ℚ) else (g i : ℚ) / (i : ℚ))
    (r : ℕ) (hr : 1 ≤ r) (d j : ℕ) :
    coeff (p ^ (r + 1) * j) (T (p ^ (r + 1)) ^ d) - coeff (p ^ (r + 1 - 1) * j) (T (p ^ (r + 1 - 1)) ^ d) =
      (p : ℚ) ^ d * ∑ i ∈ range (d + 1), (d.choose i : ℚ) *
      ∑ k ∈ range (p * j + 1), coeff (p * j - k) (D ^ (d - i)) *
        (coeff (p ^ r * k) (T (p ^ r) ^ i) - coeff (p ^ (r - 1) * k) (T (p ^ (r - 1)) ^ i)) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [R_rec T hT D hD (s + 1), R_rec T hT D hD s, ← mul_sub, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  ring

end Series

section Bounds
variable {p : ℕ} [Fact p.Prime]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.H3.R1.lean#L214-L237 (via LTS Wiki)
theorem seed1 (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (3 * s) ∣ (g (m * p ^ s) : ℤ) - (g (m * p ^ (s - 1)) : ℤ))
    (m : ℕ) (hm : m ≠ 0) :
    ((g (p * m) : ℚ) - (g m : ℚ)) = 0 ∨
      3 * ((padicValNat p m : ℤ) + 1) ≤ padicValRat p ((g (p * m) : ℚ) - (g m : ℚ)) := by
  obtain ⟨m0, hm0⟩ : p ^ (padicValNat p m) ∣ m := pow_padicValNat_dvd
  have hm0pos : 0 < m0 := by
    rcases Nat.eq_zero_or_pos m0 with h | h
    · rw [h, mul_zero] at hm0; exact absurd hm0 hm
    · exact h
  have h := hs m0 (padicValNat p m + 1) hm0pos (by omega)
  have e1 : m0 * p ^ (padicValNat p m + 1) = p * m := by conv_rhs => rw [hm0]
                                                         ring
  have e2 : m0 * p ^ (padicValNat p m + 1 - 1) = m := by
    rw [Nat.add_sub_cancel]
    conv_rhs => rw [hm0]
    ring
  rw [e1, e2] at h
  obtain ⟨w, hw⟩ := h
  have hwq := congrArg (Int.cast : ℤ → ℚ) hw
  push_cast at hwq
  rw [hwq]
  have ht := A729A.valGE_mul (A729A.valGE_p_pow (p := p) (3 * (padicValNat p m + 1))) (A729A.valGE_int (p := p) w)
  exact A729A.valGE_mono (by push_cast; omega) ht

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.H3.R1.lean#L239-L241 (via LTS Wiki)
theorem vp_mul_p (m : ℕ) (hm : m ≠ 0) : padicValNat p (p * m) = padicValNat p m + 1 := by
  have hp := Fact.out (p := p.Prime)
  rw [padicValNat.mul hp.ne_zero hm, padicValNat_self]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.H3.R1.lean#L243-L269 (via LTS Wiki)
theorem D_int (D : PowerSeries ℚ) (hD : ∀ i, coeff i D = if p ∣ i then (g i : ℚ) / (i : ℚ) -
      (g (i / p) : ℚ) / ((i / p : ℕ) : ℚ) / (p : ℚ) else (g i : ℚ) / (i : ℚ))
    (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (3 * s) ∣ (g (m * p ^ s) : ℤ) - (g (m * p ^ (s - 1)) : ℤ))
    (i : ℕ) : coeff i D = 0 ∨ (0 : ℤ) ≤ padicValRat p (coeff i D) := by
  have hp := Fact.out (p := p.Prime)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [hD]
  by_cases h : p ∣ i
  · rw [if_pos h]
    obtain ⟨m, rfl⟩ := h
    rcases eq_or_ne m 0 with rfl | hm
    · left; simp
    rw [Nat.mul_div_cancel_left m hp.pos]
    have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm
    have e : (g (p * m) : ℚ) / ((p * m : ℕ) : ℚ) - (g m : ℚ) / (m : ℚ) / (p : ℚ) =
        ((g (p * m) : ℚ) - (g m : ℚ)) / ((p * m : ℕ) : ℚ) := by
      push_cast; field_simp
    rw [e]
    have := vdiv_nat (seed1 hs m hm) (p * m) (Nat.mul_ne_zero hp.ne_zero hm)
    rw [vp_mul_p m hm] at this
    exact A729A.valGE_mono (by omega) this
  · rw [if_neg h]
    have hi : i ≠ 0 := by rintro rfl; exact h (dvd_zero p)
    have := vdiv_nat (A729A.valGE_int (p := p) (g i)) i hi
    rw [padicValNat.eq_zero_of_not_dvd h] at this
    simpa using this

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.H3.R1.lean#L271-L290 (via LTS Wiki)
theorem Tp_dvd (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (3 * s) ∣ (g (m * p ^ s) : ℤ) - (g (m * p ^ (s - 1)) : ℤ))
    (i : ℕ) (hi : p ∣ i) : coeff i (T p) = 0 ∨ (3 : ℤ) ≤ padicValRat p (coeff i (T p)) := by
  have hp := Fact.out (p := p.Prime)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [hT, if_pos hi]
  obtain ⟨m, rfl⟩ := hi
  rcases eq_or_ne m 0 with rfl | hm
  · left; simp
  rw [Nat.mul_div_cancel_left m hp.pos]
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have e : (p : ℚ) * ((g (p * m) : ℚ) / ((p * m : ℕ) : ℚ)) - (g m : ℚ) / (m : ℚ) =
      ((g (p * m) : ℚ) - (g m : ℚ)) / (m : ℚ) := by
    push_cast; field_simp
  rw [e]
  have := vdiv_nat (seed1 hs m hm) m hm
  exact A729A.valGE_mono (by omega) this

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.H3.R1.lean#L292-L306 (via LTS Wiki)
theorem Tp_all (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (3 * s) ∣ (g (m * p ^ s) : ℤ) - (g (m * p ^ (s - 1)) : ℤ))
    (i : ℕ) : coeff i (T p) = 0 ∨ (1 : ℤ) ≤ padicValRat p (coeff i (T p)) := by
  by_cases h : p ∣ i
  · exact A729A.valGE_mono (by norm_num) (Tp_dvd T hT hs i h)
  · rw [hT, if_neg h, sub_zero]
    have hi : i ≠ 0 := by rintro rfl; exact h (dvd_zero p)
    have h2 := vdiv_nat (A729A.valGE_int (p := p) (g i)) i hi
    rw [padicValNat.eq_zero_of_not_dvd h] at h2
    have h3 := A729A.valGE_mul (A729A.valGE_p_pow (p := p) 1) h2
    rw [pow_one] at h3
    exact A729A.valGE_mono (by norm_num) h3

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.H3.R1.lean#L308-L313 (via LTS Wiki)
theorem mu_zero (T : ℕ → PowerSeries ℚ) (r j : ℕ) :
    coeff (p ^ r * j) (T (p ^ r) ^ 0) - coeff (p ^ (r - 1) * j) (T (p ^ (r - 1)) ^ 0) = 0 := by
  have hp := Fact.out (p := p.Prime)
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · simp [coeff_one, hj, hp.ne_zero]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.H3.R1.lean#L315-L342 (via LTS Wiki)
theorem mu_one (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (3 * s) ∣ (g (m * p ^ s) : ℤ) - (g (m * p ^ (s - 1)) : ℤ))
    (r j : ℕ) (hr : 1 ≤ r) :
    (coeff (p ^ r * j) (T (p ^ r) ^ 1) - coeff (p ^ (r - 1) * j) (T (p ^ (r - 1)) ^ 1)) = 0 ∨
      3 * (r : ℤ) ≤ padicValRat p (coeff (p ^ r * j) (T (p ^ r) ^ 1) - coeff (p ^ (r - 1) * j) (T (p ^ (r - 1)) ^ 1)) := by
  have hp := Fact.out (p := p.Prime)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_one]
  rcases eq_or_ne j 0 with rfl | hj
  · left; simp [hT]
  rw [hT, hT, if_pos (dvd_mul_right _ _), if_pos (dvd_mul_right _ _),
    Nat.mul_div_cancel_left j (pow_pos hp.pos _), Nat.mul_div_cancel_left j (pow_pos hp.pos _)]
  have hj' : (j : ℚ) ≠ 0 := by exact_mod_cast hj
  have e : ((p ^ (s + 1) : ℕ) : ℚ) * ((g (p ^ (s + 1) * j) : ℚ) / ((p ^ (s + 1) * j : ℕ) : ℚ)) -
      (g j : ℚ) / (j : ℚ) -
      (((p ^ s : ℕ) : ℚ) * ((g (p ^ s * j) : ℚ) / ((p ^ s * j : ℕ) : ℚ)) - (g j : ℚ) / (j : ℚ)) =
      ((g (p * (p ^ s * j)) : ℚ) - (g (p ^ s * j) : ℚ)) / (j : ℚ) := by
    rw [show p * (p ^ s * j) = p ^ (s + 1) * j by ring]
    push_cast; field_simp; ring
  rw [e]
  have hm : p ^ s * j ≠ 0 := Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) hj
  have := vdiv_nat (seed1 hs (p ^ s * j) hm) j hj
  rw [padicValNat.mul (pow_ne_zero _ hp.ne_zero) hj, padicValNat.prime_pow] at this
  exact A729A.valGE_mono (by omega) this

omit [Fact p.Prime] in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.H3.R1.lean#L344-L351 (via LTS Wiki)
theorem mu_base (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (d j : ℕ) (hd : d ≠ 0) :
    coeff (p ^ 1 * j) (T (p ^ 1) ^ d) - coeff (p ^ (1 - 1) * j) (T (p ^ (1 - 1)) ^ d) =
      coeff (p * j) (T p ^ d) := by
  simp [T_one T hT, zero_pow hd]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.H3.R1.lean#L353-L360 (via LTS Wiki)
theorem mu_high1 (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (3 * s) ∣ (g (m * p ^ s) : ℤ) - (g (m * p ^ (s - 1)) : ℤ))
    (d j : ℕ) : coeff (p * j) (T p ^ d) = 0 ∨ (d : ℤ) ≤ padicValRat p (coeff (p * j) (T p ^ d)) := by
  have := A729A.coeff_pow_valGE (n := p * j) (fun i _ => Tp_all T hT hs i) d
  simpa using this

end Bounds

section Assembly
variable {p : ℕ} [Fact p.Prime]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.H3.R1.lean#L404-L408 (via LTS Wiki)
theorem T_const (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0) (q : ℕ) :
    constantCoeff (T q) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, hT]; simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.H3.R1.lean#L410-L441 (via LTS Wiki)
theorem split_T (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (q n : ℕ) (hq : 0 < q) :
    coeff (q * n) (((exp ℚ).subst (PowerSeries.mk fun i => (g i : ℚ) / (i : ℚ))) ^ (q * n)) -
      coeff n (((exp ℚ).subst (PowerSeries.mk fun i => (g i : ℚ) / (i : ℚ))) ^ n) =
    ∑ j ∈ Finset.Icc 1 n, coeff (n - j) (((exp ℚ).subst (PowerSeries.mk fun i => (g i : ℚ) / (i : ℚ))) ^ n) *
      ∑ d ∈ range (q * j + 1), 1 / (d.factorial : ℚ) * ((n : ℚ) ^ d * coeff (q * j) (T q ^ d)) := by
  have hL0 : constantCoeff (PowerSeries.mk fun i => (g i : ℚ) / (i : ℚ)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]; simp
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [A729C1.split _ hL0 q n hq]
  apply sum_congr rfl
  intro j hj
  have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
  congr 1
  have hCT : C ((q * n : ℕ) : ℚ) * PowerSeries.mk (fun i => if q ∣ i then
      coeff i (PowerSeries.mk fun i => (g i : ℚ) / (i : ℚ)) -
        coeff (i / q) (PowerSeries.mk fun i => (g i : ℚ) / (i : ℚ)) / (q : ℚ)
      else coeff i (PowerSeries.mk fun i => (g i : ℚ) / (i : ℚ))) = C (n : ℚ) * T q := by
    ext i
    rw [coeff_C_mul, coeff_C_mul, coeff_mk, hT]
    simp only [coeff_mk]
    split_ifs with h
    · push_cast; field_simp
    · push_cast; ring
  have hc : constantCoeff (C (n : ℚ) * T q) = 0 := by simp [T_const T hT q]
  have hqj : q * j ≠ 0 := Nat.mul_ne_zero hq.ne' (by omega)
  rw [hCT, map_sub, coeff_one, if_neg hqj, sub_zero, A729A.exp_coeff_sum hc]
  apply sum_congr rfl
  intro d _
  rw [mul_pow, ← map_pow, coeff_C_mul]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.H3.R1.lean#L443-L464 (via LTS Wiki)
theorem term_bound (hp7 : 7 ≤ p) (x : ℚ) (d n r : ℕ) (h0 : d = 0 → x = 0)
    (h12 : 1 ≤ d → d ≤ 2 → x = 0 ∨ 3 * (r : ℤ) ≤ padicValRat p x)
    (h3 : 3 ≤ d → x = 0 ∨ 3 * (r : ℤ) + d - 3 ≤ padicValRat p x) :
    1 / (d.factorial : ℚ) * ((n : ℚ) ^ d * x) = 0 ∨
      3 * (r : ℤ) ≤ padicValRat p (1 / (d.factorial : ℚ) * ((n : ℚ) ^ d * x)) := by
  rcases eq_or_ne d 0 with hd | hd
  · left; rw [h0 hd]; simp
  have hfact : (1 / (d.factorial : ℚ) = 0 ∨ -(padicValNat p (d.factorial) : ℤ) ≤ padicValRat p (1 / (d.factorial : ℚ))) := by
    right
    rw [one_div, padicValRat.inv, padicValRat.of_nat]
  have hn : ((n : ℚ) ^ d = 0 ∨ (0 : ℤ) ≤ padicValRat p ((n : ℚ) ^ d)) := by
    rw [← Nat.cast_pow]; exact A729A.valGE_nat _
  have hlt := sub_one_mul_padicValNat_factorial_lt_of_ne_zero (p := p) hd
  have h6 : 6 * padicValNat p d.factorial ≤ (p - 1) * padicValNat p d.factorial :=
    Nat.mul_le_mul_right _ (by omega)
  rcases (show d ≤ 2 ∨ 3 ≤ d by omega) with hd2 | hd3
  · have hv : padicValNat p d.factorial = 0 := by omega
    have := A729A.valGE_mul hfact (A729A.valGE_mul hn (h12 (by omega) hd2))
    rw [hv] at this
    exact A729A.valGE_mono (by simp) this
  · have := A729A.valGE_mul hfact (A729A.valGE_mul hn (h3 hd3))
    exact A729A.valGE_mono (by omega) this

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a362729.R1.H3.R1.lean#L466-L567 (via LTS Wiki)
theorem deep (hp7 : 7 ≤ p) (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (D : PowerSeries ℚ) (hD : ∀ i, coeff i D = if p ∣ i then (g i : ℚ) / (i : ℚ) -
      (g (i / p) : ℚ) / ((i / p : ℕ) : ℚ) / (p : ℚ) else (g i : ℚ) / (i : ℚ))
    (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (3 * s) ∣ (g (m * p ^ s) : ℤ) - (g (m * p ^ (s - 1)) : ℤ))
    (hint : ∀ n k : ℕ, ∃ z : ℤ, coeff k (((exp ℚ).subst (PowerSeries.mk fun i => (g i : ℚ) / (i : ℚ))) ^ n) = (z : ℚ))
    (hHQ : ∀ r j : ℕ, 1 ≤ r → ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      coeff (p ^ r * j) (T (p ^ r) ^ 2) - coeff (p ^ (r - 1) * j) (T (p ^ (r - 1)) ^ 2) = (p : ℚ) ^ (3 * r) * u / v)
    (n r : ℕ) (hr : 1 ≤ r) :
    ∃ z : ℤ, coeff (n * p ^ r) (((exp ℚ).subst (PowerSeries.mk fun i => (g i : ℚ) / (i : ℚ))) ^ (n * p ^ r)) -
      coeff (n * p ^ (r - 1)) (((exp ℚ).subst (PowerSeries.mk fun i => (g i : ℚ) / (i : ℚ))) ^ (n * p ^ (r - 1))) =
      (p : ℚ) ^ (3 * r) * z := by
  have hp := Fact.out (p := p.Prime)
  set F := (exp ℚ).subst (PowerSeries.mk fun i => (g i : ℚ) / (i : ℚ)) with hF
  -- moment bounds
  have h0 : ∀ r j : ℕ, 1 ≤ r → coeff (p ^ r * j) (T (p ^ r) ^ 0) - coeff (p ^ (r - 1) * j) (T (p ^ (r - 1)) ^ 0) = 0 :=
    fun r j _ => mu_zero T r j
  have h1 := fun (r j : ℕ) (hr : 1 ≤ r) => mu_one T hT hs r j hr
  have h2 : ∀ r j : ℕ, 1 ≤ r → (coeff (p ^ r * j) (T (p ^ r) ^ 2) - coeff (p ^ (r - 1) * j) (T (p ^ (r - 1)) ^ 2)) = 0 ∨
      3 * (r : ℤ) ≤ padicValRat p (coeff (p ^ r * j) (T (p ^ r) ^ 2) - coeff (p ^ (r - 1) * j) (T (p ^ (r - 1)) ^ 2)) := by
    intro r j hr
    exact valGE_of_pdiv (hHQ r j hr)
  have hb : ∀ d j : ℕ, 3 ≤ d → (coeff (p ^ 1 * j) (T (p ^ 1) ^ d) - coeff (p ^ (1 - 1) * j) (T (p ^ (1 - 1)) ^ d)) = 0 ∨
      (d : ℤ) ≤ padicValRat p (coeff (p ^ 1 * j) (T (p ^ 1) ^ d) - coeff (p ^ (1 - 1) * j) (T (p ^ (1 - 1)) ^ d)) := by
    intro d j hd
    rw [mu_base T hT d j (by omega)]
    exact mu_high1 T hT hs d j
  have hDc : ∀ e k, coeff k (D ^ e) = 0 ∨ (0 : ℤ) ≤ padicValRat p (coeff k (D ^ e)) := by
    intro e k
    have := A729A.coeff_pow_valGE (n := k) (fun i _ => D_int D hD hs i) e
    simpa using this
  have hhigh := engine (p := p) (fun r d j => coeff (p ^ r * j) (T (p ^ r) ^ d) - coeff (p ^ (r - 1) * j) (T (p ^ (r - 1)) ^ d))
    (fun e k => coeff k (D ^ e)) hDc (fun r hr d j => mu_rec T hT D hD r hr d j) h0 h1 h2 hb
  -- assembly
  have hpr : 0 < p ^ r := pow_pos hp.pos r
  have hpr1 : 0 < p ^ (r - 1) := pow_pos hp.pos (r - 1)
  have hX : coeff (n * p ^ r) (F ^ (n * p ^ r)) - coeff (n * p ^ (r - 1)) (F ^ (n * p ^ (r - 1))) =
      ∑ j ∈ Finset.Icc 1 n, coeff (n - j) (F ^ n) *
        ∑ d ∈ range (p ^ r * j + 1), 1 / (d.factorial : ℚ) * ((n : ℚ) ^ d *
          (coeff (p ^ r * j) (T (p ^ r) ^ d) - coeff (p ^ (r - 1) * j) (T (p ^ (r - 1)) ^ d))) := by
    have e1 := split_T T hT (p ^ r) n hpr
    have e2 := split_T T hT (p ^ (r - 1)) n hpr1
    rw [mul_comm n (p ^ r), mul_comm n (p ^ (r - 1)),
      show coeff (p ^ r * n) (F ^ (p ^ r * n)) - coeff (p ^ (r - 1) * n) (F ^ (p ^ (r - 1) * n)) =
        (coeff (p ^ r * n) (F ^ (p ^ r * n)) - coeff n (F ^ n)) -
        (coeff (p ^ (r - 1) * n) (F ^ (p ^ (r - 1) * n)) - coeff n (F ^ n)) by ring, e1, e2, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    have hsub : ∑ d ∈ range (p ^ (r - 1) * j + 1), 1 / (d.factorial : ℚ) * ((n : ℚ) ^ d * coeff (p ^ (r - 1) * j) (T (p ^ (r - 1)) ^ d)) =
        ∑ d ∈ range (p ^ r * j + 1), 1 / (d.factorial : ℚ) * ((n : ℚ) ^ d * coeff (p ^ (r - 1) * j) (T (p ^ (r - 1)) ^ d)) := by
      apply sum_subset
      · intro d hd
        have hle : p ^ (r - 1) ≤ p ^ r := Nat.pow_le_pow_right hp.pos (by omega)
        have := mem_range.mp hd
        exact mem_range.mpr (by nlinarith)
      · intro d _ hd
        have hlt : p ^ (r - 1) * j < d := by have := mem_range.mpr.mt hd; omega
        have hz : coeff (p ^ (r - 1) * j) (T (p ^ (r - 1)) ^ d) = 0 := by
          apply PowerSeries.coeff_of_lt_order
          exact lt_of_lt_of_le (by exact_mod_cast hlt)
            (PowerSeries.le_order_pow_of_constantCoeff_eq_zero d (T_const T hT _))
        rw [hz]; simp
    rw [hsub, ← mul_sub, ← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro d _
    ring
  have hval : (coeff (n * p ^ r) (F ^ (n * p ^ r)) - coeff (n * p ^ (r - 1)) (F ^ (n * p ^ (r - 1)))) = 0 ∨
      ((3 * r : ℕ) : ℤ) ≤ padicValRat p (coeff (n * p ^ r) (F ^ (n * p ^ r)) - coeff (n * p ^ (r - 1)) (F ^ (n * p ^ (r - 1)))) := by
    rw [hX]
    apply A729A.valGE_sum
    intro j _
    obtain ⟨z, hz⟩ := hint n (n - j)
    rw [hz]
    refine A729A.valGE_mono (l := 0 + 3 * (r : ℤ)) (by push_cast; omega) (A729A.valGE_mul (A729A.valGE_int (p := p) z) ?_)
    apply A729A.valGE_sum
    intro d _
    apply term_bound hp7 _ d n r
    · intro hd; subst hd; exact h0 r j hr
    · intro hd1 hd2
      rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl
      · exact h1 r j hr
      · exact h2 r j hr
    · intro hd3
      exact hhigh r hr d j hd3
  obtain ⟨z1, hz1⟩ := hint (n * p ^ r) (n * p ^ r)
  obtain ⟨z2, hz2⟩ := hint (n * p ^ (r - 1)) (n * p ^ (r - 1))
  have hzz : coeff (n * p ^ r) (F ^ (n * p ^ r)) - coeff (n * p ^ (r - 1)) (F ^ (n * p ^ (r - 1))) = ((z1 - z2 : ℤ) : ℚ) := by
    rw [hz1, hz2]; push_cast; ring
  exact A729C3.int_of_pdiv hp (z1 - z2) hzz (pdiv_of_valGE hval)

end Assembly

end A729H3B

/- Use the shifted input at precisely the odd indices. The ratio bridge
and moment assembly follow adammcarter's A362729 reductions (PRs 215368
and 221648). The masked block argument supplies every quadratic level. -/
namespace A729Parity
open A726State A726Transfer PowerSeries OMA.S_oeis_a362729

def oddSeq (i : ℕ) : ℤ := if i % 2 = 1 then 2 * (c (i-1) : ℤ) else 0

theorem odd_seed (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p)
    (m s : ℕ) (hm : 0 < m) (hs : 0 < s) :
    (p:ℤ)^(3*s) ∣ oddSeq (m*p^s) - oddSeq (m*p^(s-1)) := by
  have h := OMA.Seed729.seed_full p hp m s hm hs
  rw [if_pos h7] at h
  have e : m*p^s % 2 = m*p^(s-1) % 2 := by
    have hp2 : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    rw [show m*p^s=m*p^(s-1)*p by rw [mul_assoc,← pow_succ,Nat.sub_add_cancel hs],
      Nat.mul_mod,hp2,mul_one,Nat.mod_mod]
  rw [oddSeq,oddSeq,e]
  split
  · rw [← mul_sub]
    exact dvd_mul_of_dvd_right h _
  · simp

theorem odd_value (i : ℕ) : (oddSeq i : ℚ) = (1-(-1:ℚ)^i)*input i := by
  unfold oddSeq input A728raw
  split_ifs with hi
  · rw [(Nat.odd_iff.mpr hi).neg_one_pow]
    push_cast
    ring
  · rw [(Nat.even_iff.mpr (by omega : i % 2 = 0)).neg_one_pow]
    simp

theorem odd_coeff (i : ℕ) :
    (oddSeq i:ℚ)/(i:ℚ) = if i % 2 = 1 then 2*(c (i-1):ℚ)/(i:ℚ) else 0 := by
  unfold oddSeq
  split_ifs <;> push_cast <;> simp

theorem odd_moment (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p)
    (r j : ℕ) (hr : 0 < r) :
    ∃ x y : ℤ, ¬ (p:ℤ) ∣ y ∧
      coeff (p^r*j) (T (p^r) (fun i => (oddSeq i:ℚ)) ^ 2) -
        coeff (p^(r-1)*j) (T (p^(r-1)) (fun i => (oddSeq i:ℚ)) ^ 2) = (p:ℚ)^(3*r)*x/y :=
  filtered_moment hp h7 _ odd_value (odd_seed p hp h7) r j hr

theorem root : ∀ p n r : ℕ, p.Prime → 7 ≤ p → 0 < n → 0 < r →
    ∃ z : ℤ, a (n * p ^ r) - a (n * p ^ (r - 1)) = (p : ℚ) ^ (3 * r) * z := by
  intro p n r hp h7 _ hr
  have : Fact p.Prime := ⟨hp⟩
  have hL : (PowerSeries.mk fun i : ℕ => (oddSeq i : ℚ) / (i : ℚ)) =
      PowerSeries.mk (fun i => if i % 2 = 1 then 2 * (c (i-1) : ℚ) / (i : ℚ) else 0) := by
    ext i
    rw [coeff_mk,coeff_mk,odd_coeff]
  unfold a
  rw [A729A.bridge,← hL]
  exact A729H3B.deep (g := oddSeq) (p := p) h7
    (fun q => T q (fun i => (oddSeq i:ℚ)))
    (fun q i => PowerSeries.coeff_mk _ _)
    (PowerSeries.mk fun i : ℕ => if p ∣ i then (oddSeq i : ℚ) / (i : ℚ) -
      (oddSeq (i / p) : ℚ) / ((i / p : ℕ) : ℚ) / (p : ℚ) else (oddSeq i : ℚ) / (i : ℚ))
    (fun i => PowerSeries.coeff_mk _ _)
    (odd_seed p hp h7)
    (by
      intro n' k
      rw [hL]
      exact A729A.integral (fun q hq _ => A726D.gauss_of_H1 OMA.Seed729.seed_full q hq) n' k)
    (odd_moment p hp h7) n r hr

end A729Parity

theorem OMA.solution : type_of% @OMA.S_oeis_a362729.main :=
  A729Parity.root
