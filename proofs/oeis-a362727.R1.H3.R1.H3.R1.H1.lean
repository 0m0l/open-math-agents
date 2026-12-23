import OMAReductions.R_oeis_a362727_R1_H3_R1_H3_R1
import Mathlib

open Finset

namespace A726Res

def aperyZetaTwo (n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), (n.choose k)^2 * (n + k).choose k

theorem apery_match (n : ℕ) :
    (aperyZetaTwo n : ℤ) = Classical.choose OMA.SisterRank1.bb_ex n := by
  simp only [aperyZetaTwo, OMA.SisterRank1.bb_def, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]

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

/-- The summand at the top of the first prime block vanishes for every
interior row, including the row immediately before the upper endpoint. -/
theorem last_zero {p n : ℕ} [CharP R p] (hn : 0<n) (hlt : n<p) (t : R) (u : ℕ → R) :
    term (n:R) t u (p-1) = 0 := by
  have hx : up (n:R) (p-1) = 0 := by
    unfold up
    apply prod_eq_zero (i:=p-1-n) (mem_range.mpr (by omega))
    rw [← Nat.cast_one (R:=R),← Nat.cast_add,← Nat.cast_add,
      show n+(p-1-n)+1=p by omega,CharP.cast_eq_zero]
  rw [term,hx,mul_zero]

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

/-- At the center of the first residue block the three-term recurrence
has all three coefficients equal after multiplication by four. -/
theorem midpoint {p h : ℕ} (hh : 0 < h) (hp : 2*h+1=p) :
    (aperyZetaTwo (h+1):ZMod p) = (aperyZetaTwo h:ZMod p) + (aperyZetaTwo (h-1):ZMod p) := by
  have eq0 : 2*(h:ZMod p)+1=0 := by
    simpa only [Nat.cast_add, Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_self] using
      congrArg (fun t : ℕ => (t : ZMod p)) hp
  have e1 : 4*((h:ZMod p)+1)^2=1 := by linear_combination (2*(h:ZMod p)+3)*eq0
  have e2 : 4*(11*(h:ZMod p)^2+11*h+3)=1 := by linear_combination 11*(2*(h:ZMod p)+1)*eq0
  have e3 : 4*(h:ZMod p)^2=1 := by linear_combination (2*(h:ZMod p)-1)*eq0
  have he := congrArg (fun t : ℕ => (t : ZMod p)) (apery_recurrence (h-1))
  rw [show h-1+2=h+1 by omega, show h-1+1=h by omega] at he
  push_cast at he
  linear_combination 4*he - (aperyZetaTwo (h+1):ZMod p)*e1 +
    (aperyZetaTwo h:ZMod p)*e2 + (aperyZetaTwo (h-1):ZMod p)*e3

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

theorem nilpotent_identity (N : ℕ) (hN : 3 ≤ N) (ho : Odd N) (u d : ℕ → R)
    (hu0 : u 0=1) (hnil : (N:R)^6=0)
    (hu : ∀ k, k < N-1 → u (k+1)*((k:R)+1)*(((k:R)+1)^2+(N:R)^2)=u k)
    (hd : ∀ k, 0 < k → k < N → (k:R)^2*d k=1) :
    (N:R)^4*(∑ j ∈ range (N-1), weighted (B R) d (j+1)) =
      (N:R)^2*(B R N+2*B R (N-1)-5) := by
  let G := mirror N u
  have h1 := hu 0 (by omega)
  simp only [Nat.cast_zero,zero_add,one_pow,mul_one,hu0] at h1
  obtain ⟨g0,g1,_,_⟩ := mirror_endpoints N hN ho u hu0 h1
  have hz8 : (N:R)^8=0 := by rw [show 8=6+2 by decide,pow_add,hnil,zero_mul]
  have hG (j : ℕ) (hj : j < N) : (N:R)^4*G j=(N:R)^4*B R j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      obtain _|j := j
      · simp [G,g0,B,aperyZetaTwo]
      obtain _|j := j
      · change (N:R)^4*mirror N u 1=_
        rw [g1]
        have b1 : B R 1=3 := by norm_num [B,aperyZetaTwo,sum_range_succ]
        rw [b1]
        linear_combination 3*(N:R)^4*h1-5*(u 1)*hnil
      have hrec := mirror_adjoint N u d hu hd (j+1) (by omega) hj
      have hb := apery_rec (R:=R) (j+1)
      have hd' := hd (j+2) (by omega) hj
      have hprev := ih j (by omega) (by omega)
      have hcur := ih (j+1) (by omega) (by omega)
      change adjoint ((N:R)^4) G d (j+1) at hrec
      unfold adjoint at hrec
      simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at hrec hb
      rw [show j+2=j+1+1 by omega,Nat.cast_add,Nat.cast_add,Nat.cast_one] at hd'
      have hxy : IsUnit (((j:R)+1+1)^2) := isUnit_iff_exists_inv.mpr ⟨_, hd'⟩
      apply hxy.mul_left_inj.mp
      linear_combination (N:R)^4*(hrec-hb) + (11*((j:R)+1)*((j:R)+1+1)+3)*hcur +
        ((j:R)+1)^2*hprev +
        (G (j+1+1)*d (j+1+1)+2*G (j+1)*(d (j+1+1)+d (j+1))+4*G j*d (j+1))*hz8
  have htot := finite_identity N hN ho u d hu0 hu hd
  rw [←htot,mul_sum,mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have a := hG j (by omega)
  have b := hG (j+1) (by omega)
  unfold weighted
  simp only [Nat.add_sub_cancel]
  change _ = (N:R)^4 * ((-1:R)^j*(2*B R (j+1)-B R j)*(G (j+1)+2*G j)*d (j+1))
  linear_combination -((-1:R)^j)*(2*B R (j+1)-B R j)*d (j+1)*(b+2*a)

end A362728.HeightTwo.Terminating


namespace A362728.HeightTwo.Terminating

def primeWeight (e p i : ℕ) : ZMod (p^e) :=
  weighted (B (ZMod (p^e))) (fun j => ((j:ZMod (p^e))⁻¹)^2) i

theorem signed_six {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) :
    (p:ZMod (p^6))^4*(∑ j ∈ range (p-1), primeWeight 6 p (j+1)) =
      (p:ZMod (p^6))^2*(B (ZMod (p^6)) p+2*B (ZMod (p^6)) (p-1)-5) := by
  let R := ZMod (p^6)
  have pn : (p:R)^6=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  have ni : IsNilpotent ((p:R)^2) := ⟨3,by simpa only [←pow_mul] using pn⟩
  have uk (k : ℕ) (h0 : 0 < k) (hk : k < p) : IsUnit (k:R) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 6)).mpr
      (Nat.not_dvd_of_pos_of_lt h0 hk)
  let v (k : ℕ) : R := (k:R)*((k:R)^2+(p:R)^2)
  let u (k : ℕ) : R := ∏ j ∈ range k, (v (j+1))⁻¹
  apply nilpotent_identity p (by omega) (hp.odd_of_ne_two (by omega)) u _
    (by simp [u]) pn
  · intro k hk
    have w := uk (k+1) (by omega) (by omega)
    have vunit : IsUnit (v (k+1)) :=
      w.mul (ni.isUnit_add_left_of_commute (w.pow 2) (Commute.all _ _))
    have hv := ZMod.inv_mul_of_unit _ vunit
    have hv' : u (k+1)*v (k+1)=u k := by
      simp only [u,prod_range_succ,mul_assoc,hv,mul_one]
    simpa only [v,Nat.cast_add,Nat.cast_one,mul_assoc] using hv'
  · intro k hk hkp
    rw [←mul_pow,ZMod.mul_inv_of_unit _ (uk k hk hkp),one_pow]

end A362728.HeightTwo.Terminating


namespace A362728.HeightTwo.Terminating
namespace FilePrivate_heighttwo_structural_Terminating
end FilePrivate_heighttwo_structural_Terminating
open FilePrivate_heighttwo_structural_Terminating

def reduceSix (p : ℕ) : ZMod (p^6) →+* ZMod (p^2) :=
  ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 6)) _

private theorem FilePrivate_heighttwo_structural_Terminating.division_four {p : ℕ} (hp : p.Prime) (z : ZMod (p^6))
    (hz : (p:ZMod (p^6))^4*z=0) : reduceSix p z=0 := by
  have : NeZero (p^6) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have ha : p^6 ∣ p^4*z.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_mul,Nat.cast_pow,ZMod.natCast_zmod_val] using hz
  have hb : p^4*p^2 ∣ p^4*z.val := by calc
    p^4*p^2 = p^6 := by ring
    _ ∣ _ := ha
  have hh := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos 4) hb
  rw [←ZMod.natCast_zmod_val z,map_natCast,ZMod.natCast_eq_zero_iff]
  exact hh

theorem signed_residue {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (z : ZMod (p^6))
    (hz : (p:ZMod (p^6))^2*(B (ZMod (p^6)) p+2*B (ZMod (p^6)) (p-1)-5) =
      (p:ZMod (p^6))^4*z) :
    (∑ j ∈ range (p-1), primeWeight 2 p (j+1)) = reduceSix p z := by
  let f := reduceSix p
  have hzero := division_four hp ((∑ j ∈ range (p-1), primeWeight 6 p (j+1))-z)
    (by rw [mul_sub,signed_six hp h7,hz,sub_self])
  rw [map_sub,sub_eq_zero,map_sum] at hzero
  rw [←hzero]
  refine sum_congr rfl fun j hj => ?_
  have hlt := mem_range.mp hj
  have ku : IsUnit ((j+1:ℕ):ZMod (p^6)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 6)).mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have inv : (((j+1:ℕ):ZMod (p^2))⁻¹) = f (((j+1:ℕ):ZMod (p^6))⁻¹) := by
    apply ZMod.inv_eq_of_mul_eq_one
    have h := congrArg f (ZMod.mul_inv_of_unit _ ku)
    simpa only [map_mul,map_natCast,map_one] using h
  unfold primeWeight weighted B
  simp only [map_mul,map_sub,map_add,map_pow,map_neg,map_one,map_natCast,map_ofNat]
  rw [inv]

end A362728.HeightTwo.Terminating


namespace A362728.HeightTwo.Terminating

theorem signed_residue_integer {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (z : ℤ)
    (hz : (p:ℤ)^4 ∣ B ℤ p+2*B ℤ (p-1)-5-(p:ℤ)^2*z) :
    (∑ j ∈ range (p-1), primeWeight 2 p (j+1)) = (z:ZMod (p^2)) := by
  obtain ⟨w,hw⟩ := hz
  let S := ZMod (p^6)
  have hw' := congrArg (fun i : ℤ => (i:S)) hw
  dsimp only [S,B] at hw'
  push_cast at hw'
  have hnil : (p:S)^6=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  have hz' : (p:S)^2*(B S p+2*B S (p-1)-5)=(p:S)^4*(z:S) := by
    unfold B
    linear_combination (p:S)^2*hw'+(w:S)*hnil
  simpa only [map_intCast] using signed_residue hp h7 (z:S) hz'

end A362728.HeightTwo.Terminating

end

namespace A726Core

open Finset

theorem unit_shift {R : Type*} [CommRing R] (a c : R) (ha : IsUnit a) (hc : c ^ 2 = 0) :
    IsUnit (a - c) := by
  obtain ⟨v, hv⟩ := ha.exists_right_inv
  exact IsUnit.of_mul_eq_one ((a + c) * v ^ 2)
    (by linear_combination (a * v + 1) * hv - v ^ 2 * hc)

theorem pair_zero {R : Type*} [CommRing R] (p : ℕ) (g : ℕ → R) (h2 : IsUnit (2 : R))
    (h : ∀ s ∈ Ico 1 p, g (p - s) = -g s) : ∑ s ∈ Ico 1 p, g s = 0 := by
  have hr : ∑ s ∈ Ico 1 p, g (p - s) = ∑ s ∈ Ico 1 p, g s := by
    have h0 := Finset.sum_Ico_reflect g 1 (show p ≤ p + 1 by omega)
    simpa using h0
  have h3 : ∑ s ∈ Ico 1 p, g (p - s) = -∑ s ∈ Ico 1 p, g s := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl h
  have h4 : (2 : R) * ∑ s ∈ Ico 1 p, g s = 0 := by linear_combination h3 - hr
  exact (h2.mul_right_eq_zero).mp h4

theorem alg_base1 {R : Type*} [CommRing R] (P x g t : R) (hP : P ^ 2 = 0) (hx : x = P - 2)
    (e1 : (x + 2) ^ 2 * 3 = (11 * (x + 1) ^ 2 + 11 * (x + 1) + 3) * 1 + (x + 1) ^ 2 * g)
    (e2 : (x + 1 + 2) ^ 2 * t =
      (11 * (x + 1 + 1) ^ 2 + 11 * (x + 1 + 1) + 3) * 3 + (x + 1 + 1) ^ 2 * 1) :
    3 * -1 * g + t - 6 * 3 = 0 := by
  subst hx
  grind

theorem alg_base2 {R : Type*} [CommRing R] (P x t v z w : R) (hP : P ^ 2 = 0) (hx : x = P - 2)
    (hv : v = 3)
    (e2 : (x + 1 + 2) ^ 2 * t =
      (11 * (x + 1 + 1) ^ 2 + 11 * (x + 1 + 1) + 3) * 3 + (x + 1 + 1) ^ 2 * 1)
    (e4 : (P + x + 2) ^ 2 * z =
      (11 * (P + x + 1) ^ 2 + 11 * (P + x + 1) + 3) * v + (P + x + 1) ^ 2 * w) :
    -1 * w + 2 * t - 9 * 3 = 0 := by
  subst hx hv
  grind

theorem alg_step1 {R : Type*} [CommRing R] (P x y s bm bm1 bm2 B0 B1 B2 b0 b1 b2 : R)
    (hP : P ^ 2 = 0) (hy : y = P - x - 3)
    (hm : (y + 2) ^ 2 * bm2 = (11 * (y + 1) ^ 2 + 11 * (y + 1) + 3) * bm1 + (y + 1) ^ 2 * bm)
    (hβ : (P + x + 2) ^ 2 * B2 =
      (11 * (P + x + 1) ^ 2 + 11 * (P + x + 1) + 3) * B1 + (P + x + 1) ^ 2 * B0)
    (hb : (x + 2) ^ 2 * b2 = (11 * (x + 1) ^ 2 + 11 * (x + 1) + 3) * b1 + (x + 1) ^ 2 * b0)
    (L0 : P * B0 = 3 * P * b0) (L1 : P * B1 = 3 * P * b1) (L2 : P * B2 = 3 * P * b2)
    (X0 : 3 * s * bm2 + B0 - 6 * b0 = 0) (X1 : 3 * -s * bm1 + B1 - 6 * b1 = 0) :
    (x + 2 - P) ^ 2 * (3 * s * bm + B2 - 6 * b2) = 0 := by
  subst hy
  linear_combination (-3 * s) * hm + hβ - 6 * hb - 4 * (x + 2) * L2 + 22 * (2 * x + 3) * L1 +
    4 * (x + 1) * L0 + (11 * (x + 1 - P) ^ 2 + 11 * (x + 1 - P) + 3) * X1 + (x + 1 - P) ^ 2 * X0 +
    (-6 * b2 + 66 * b1 + 6 * b0) * hP

theorem alg_step2 {R : Type*} [CommRing R] (P x y s vm vm1 vm2 B0 B1 B2 b0 b1 b2 : R)
    (hP : P ^ 2 = 0) (hy : y = P - x - 3)
    (hm : (P + y + 2) ^ 2 * vm2 =
      (11 * (P + y + 1) ^ 2 + 11 * (P + y + 1) + 3) * vm1 + (P + y + 1) ^ 2 * vm)
    (hβ : (P + x + 2) ^ 2 * B2 =
      (11 * (P + x + 1) ^ 2 + 11 * (P + x + 1) + 3) * B1 + (P + x + 1) ^ 2 * B0)
    (hb : (x + 2) ^ 2 * b2 = (11 * (x + 1) ^ 2 + 11 * (x + 1) + 3) * b1 + (x + 1) ^ 2 * b0)
    (L0 : P * B0 = 3 * P * b0) (L1 : P * B1 = 3 * P * b1) (L2 : P * B2 = 3 * P * b2)
    (Y0 : s * vm2 + 2 * B0 - 9 * b0 = 0) (Y1 : -s * vm1 + 2 * B1 - 9 * b1 = 0) :
    (x + 2 - 2 * P) ^ 2 * (s * vm + 2 * B2 - 9 * b2) = 0 := by
  subst hy
  linear_combination (-s) * hm + 2 * hβ - 9 * hb - 12 * (x + 2) * L2 + 66 * (2 * x + 3) * L1 +
    12 * (x + 1) * L0 + (11 * (x + 1 - 2 * P) ^ 2 + 11 * (x + 1 - 2 * P) + 3) * Y1 +
    (x + 1 - 2 * P) ^ 2 * Y0 +
    (6 * B2 - 36 * b2 - 66 * B1 + 396 * b1 - 6 * B0 + 36 * b0) * hP

theorem alg_refl {R : Type*} [CommRing R] (P s fm fn Fn Fm gn gm : R)
    (hs : s ^ 2 = 1) (a : 3 * s * fm + Fn - 6 * fn = 0) (b : s * Fm + 2 * Fn - 9 * fn = 0)
    (c : Fn = 3 * fn + P * gn) (d : Fm = 3 * fm + P * gm) :
    3 * fm = s * (3 * fn - P * gn) ∧ P * gm = -s * (P * gn) := by
  subst c d
  constructor <;> grind

theorem alg_v {R : Type*} [CommRing R] (P a u v : R) (hP : P ^ 2 = 0) (h1 : a * u = 1)
    (h2 : (P - a) * v = 1) : v = -u * (1 + P * u) := by
  grind

theorem alg_T {R : Type*} [CommRing R] (P e a1 a0 c1 c0 g1 g0 A1 A0 u v : R) (hP : P ^ 2 = 0)
    (r1 : 3 * c1 = e * (3 * a0 - P * g0)) (r3 : 3 * c0 = -e * (3 * a1 - P * g1))
    (hv : v = -u * (1 + P * u)) (d1 : A1 = 3 * a1 + P * g1) (d0 : A0 = 3 * a0 + P * g0) :
    27 * (10 * (c1 + 2 * c0) * (6 * (a1 + 2 * a0) - (A1 + 2 * A0) + 3 * P * (a1 + 2 * a0) * u) *
        (u * v)) =
      810 * (e * (2 * a1 - a0) * (a1 + 2 * a0) * u ^ 2) +
        30 * (9 * -e * P * ((2 * a1 - a0) * (g1 + 2 * g0) + (a1 + 2 * a0) * (2 * g1 - g0)) * u ^ 2) -
        180 * (9 * P * -e * (a1 + 2 * a0) * (2 * a1 - a0) * u ^ 3) := by
  grind

theorem alg_G {R : Type*} [CommRing R] (P e a1 a0 c1 c0 g1 g0 k1 k0 u v : R) (hP : P ^ 2 = 0)
    (he : e ^ 2 = 1)
    (r1 : 3 * c1 = e * (3 * a0 - P * g0)) (r2 : P * k1 = -e * (P * g0))
    (r3 : 3 * c0 = -e * (3 * a1 - P * g1)) (r4 : P * k0 = e * (P * g1))
    (hv : v = -u * (1 + P * u)) :
    9 * e * P * ((2 * c1 - c0) * (k1 + 2 * k0) + (c1 + 2 * c0) * (2 * k1 - k0)) * v ^ 2 =
      -(9 * -e * P * ((2 * a1 - a0) * (g1 + 2 * g0) + (a1 + 2 * a0) * (2 * g1 - g0)) * u ^ 2) := by
  have h1 : 3 * (2 * c1 - c0) = e * (3 * (a1 + 2 * a0) - P * (g1 + 2 * g0)) := by
    linear_combination 2 * r1 - r3
  have h2 : P * (k1 + 2 * k0) = e * P * (2 * g1 - g0) := by linear_combination r2 + 2 * r4
  have h3 : 3 * (c1 + 2 * c0) = e * (-3 * (2 * a1 - a0) + P * (2 * g1 - g0)) := by
    linear_combination r1 + 2 * r3
  have h4 : P * (2 * k1 - k0) = -e * P * (g1 + 2 * g0) := by linear_combination 2 * r2 - r4
  subst hv
  linear_combination (3 * e * (-u * (1 + P * u)) ^ 2 * (P * (k1 + 2 * k0))) * h1 +
    (3 * e * (-u * (1 + P * u)) ^ 2 * (e * (3 * (a1 + 2 * a0) - P * (g1 + 2 * g0)))) * h2 +
    (3 * e * (-u * (1 + P * u)) ^ 2 * (P * (2 * k1 - k0))) * h3 +
    (3 * e * (-u * (1 + P * u)) ^ 2 * (e * (-3 * (2 * a1 - a0) + P * (2 * g1 - g0)))) * h4 +
    (9 * e * P * ((2 * a1 - a0) * (g1 + 2 * g0) + (a1 + 2 * a0) * (2 * g1 - g0)) * u ^ 2) * he +
    (9 * e ^ 3 * ((2 * a1 - a0) * (g1 + 2 * g0) + (a1 + 2 * a0) * (2 * g1 - g0)) * u ^ 2 *
        (2 * u + P * u ^ 2) -
      6 * e ^ 3 * u ^ 2 * (1 + P * u) ^ 2 * ((g1 + 2 * g0) * (2 * g1 - g0))) * hP

theorem alg_K {R : Type*} [CommRing R] (P e a1 a0 c1 c0 g1 g0 u v : R) (hP : P ^ 2 = 0)
    (he : e ^ 2 = 1)
    (r1 : 3 * c1 = e * (3 * a0 - P * g0)) (r3 : 3 * c0 = -e * (3 * a1 - P * g1))
    (hv : v = -u * (1 + P * u)) :
    9 * P * e * (c1 + 2 * c0) * (2 * c1 - c0) * v ^ 3 =
      -(9 * P * -e * (a1 + 2 * a0) * (2 * a1 - a0) * u ^ 3) := by
  grind

theorem r1 {R : Type*} [CommRing R] (p : ℕ) (f : ℕ → R) (hP : (p : R) ^ 2 = 0)
    (hrec : ∀ n : ℕ, ((n : R) + 2) ^ 2 * f (n + 2) =
      (11 * ((n : R) + 1) ^ 2 + 11 * ((n : R) + 1) + 3) * f (n + 1) + ((n : R) + 1) ^ 2 * f n)
    (hluc : ∀ s, s < p → (p : R) * f (p + s) = 3 * (p : R) * f s)
    (hun : ∀ k : ℕ, 0 < k → k < p → IsUnit (k : R))
    (hf0 : f 0 = 1) (hf1 : f 1 = 3) (hfp : f p = 3) (hfm : ∀ m, m + 1 = p → f m = 1) :
    ∀ n m, n + m + 1 = p → 3 * (-1 : R) ^ n * f m + f (p + n) - 6 * f n = 0 := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero =>
    intro m hm
    rw [hfm m (by omega), hf0, pow_zero, Nat.add_zero, hfp]
    norm_num
  | one =>
    intro m hm
    have e1 := hrec m
    have e2 := hrec (m + 1)
    have hx : (m : R) = (p : R) - 2 := by
      have h0 : ((1 + m + 1 : ℕ) : R) = (p : R) := by rw [hm]
      push_cast at h0
      linear_combination h0
    rw [show m + 2 = p by omega, hfm (m + 1) (by omega), hfp] at e1
    rw [show m + 1 + 2 = p + 1 by omega, show m + 1 + 1 = p by omega, hfm (m + 1) (by omega),
      hfp] at e2
    push_cast at e2
    rw [hf1, pow_one]
    exact alg_base1 (p : R) (m : R) (f m) (f (p + 1)) hP hx (by linear_combination e1)
      (by linear_combination e2)
  | more n ih0 ih1 =>
    intro m hm
    have X0 := ih0 (m + 2) (by omega)
    have X1 := ih1 (m + 1) (by omega)
    have hy : (m : R) = (p : R) - (n : R) - 3 := by
      have h0 : ((n + 2 + m + 1 : ℕ) : R) = (p : R) := by rw [hm]
      push_cast at h0
      linear_combination h0
    have e1 := hrec m
    have e2 := hrec (p + n)
    rw [Nat.add_assoc p n 2, Nat.add_assoc p n 1] at e2
    push_cast at e2
    have e3 := hrec n
    have L0 := hluc n (by omega)
    have L1 := hluc (n + 1) (by omega)
    have L2 := hluc (n + 2) (by omega)
    have hs1 : (-1 : R) ^ (n + 1) = -(-1) ^ n := by rw [pow_succ]; ring
    have hs2 : (-1 : R) ^ (n + 2) = (-1) ^ n := by rw [pow_add]; norm_num
    rw [hs1] at X1
    rw [hs2]
    have hunit : IsUnit (((n : R) + 2 - (p : R)) ^ 2) := by
      have h := hun (n + 2) (by omega) (by omega)
      push_cast at h
      exact (unit_shift _ _ h hP).pow 2
    apply (hunit.mul_right_eq_zero).mp
    exact alg_step1 (p : R) (n : R) (m : R) ((-1) ^ n) (f m) (f (m + 1)) (f (m + 2)) (f (p + n))
      (f (p + (n + 1))) (f (p + (n + 2))) (f n) (f (n + 1)) (f (n + 2)) hP hy
      (by linear_combination e1) (by linear_combination e2) (by linear_combination e3) L0 L1 L2
      (by linear_combination X0) (by linear_combination X1)

theorem r2 {R : Type*} [CommRing R] (p : ℕ) (f : ℕ → R) (hP : (p : R) ^ 2 = 0)
    (hrec : ∀ n : ℕ, ((n : R) + 2) ^ 2 * f (n + 2) =
      (11 * ((n : R) + 1) ^ 2 + 11 * ((n : R) + 1) + 3) * f (n + 1) + ((n : R) + 1) ^ 2 * f n)
    (hluc : ∀ s, s < p → (p : R) * f (p + s) = 3 * (p : R) * f s)
    (hun : ∀ k : ℕ, 0 < k → k < p → IsUnit (k : R))
    (hf0 : f 0 = 1) (hf1 : f 1 = 3) (hfp : f p = 3) (hfm : ∀ m, m + 1 = p → f m = 1) (hsgn : (-1 : R) ^ p = -1) :
    ∀ n m, n + m + 1 = p → (-1 : R) ^ n * f (p + m) + 2 * f (p + n) - 9 * f n = 0 := by
  have hr1 := r1 p f hP hrec hluc hun hf0 hf1 hfp hfm
  intro n
  induction n using Nat.twoStepInduction with
  | zero =>
    intro m hm
    have h1 := hr1 m 0 (by omega)
    have hsm : (-1 : R) ^ m = 1 := by
      have h := hsgn
      rw [show p = m + 1 by omega, pow_succ] at h
      linear_combination -h
    rw [hsm, hf0, hfm m (by omega)] at h1
    rw [pow_zero, Nat.add_zero, hfp, hf0]
    linear_combination h1
  | one =>
    intro m hm
    have h1 := hr1 (m + 1) 0 (by omega)
    have hsm : (-1 : R) ^ (m + 1) = 1 := by
      have h := hsgn
      rw [show p = m + 1 + 1 by omega, pow_succ] at h
      linear_combination -h
    rw [hsm, hf0, hfm (m + 1) (by omega)] at h1
    have e2 := hrec (m + 1)
    have e4 := hrec (p + m)
    have hx : (m : R) = (p : R) - 2 := by
      have h0 : ((1 + m + 1 : ℕ) : R) = (p : R) := by rw [hm]
      push_cast at h0
      linear_combination h0
    rw [show m + 1 + 2 = p + 1 by omega, show m + 1 + 1 = p by omega, hfm (m + 1) (by omega),
      hfp] at e2
    push_cast at e2
    rw [Nat.add_assoc p m 2, Nat.add_assoc p m 1] at e4
    push_cast at e4
    rw [hf1, pow_one]
    exact alg_base2 (p : R) (m : R) (f (p + 1)) (f (p + (m + 1))) (f (p + (m + 2))) (f (p + m)) hP hx
      (by linear_combination h1) (by linear_combination e2) (by linear_combination e4)
  | more n ih0 ih1 =>
    intro m hm
    have Y0 := ih0 (m + 2) (by omega)
    have Y1 := ih1 (m + 1) (by omega)
    have hy : (m : R) = (p : R) - (n : R) - 3 := by
      have h0 : ((n + 2 + m + 1 : ℕ) : R) = (p : R) := by rw [hm]
      push_cast at h0
      linear_combination h0
    have e1 := hrec (p + m)
    rw [Nat.add_assoc p m 2, Nat.add_assoc p m 1] at e1
    push_cast at e1
    have e2 := hrec (p + n)
    rw [Nat.add_assoc p n 2, Nat.add_assoc p n 1] at e2
    push_cast at e2
    have e3 := hrec n
    have L0 := hluc n (by omega)
    have L1 := hluc (n + 1) (by omega)
    have L2 := hluc (n + 2) (by omega)
    have hs1 : (-1 : R) ^ (n + 1) = -(-1) ^ n := by rw [pow_succ]; ring
    have hs2 : (-1 : R) ^ (n + 2) = (-1) ^ n := by rw [pow_add]; norm_num
    rw [hs1] at Y1
    rw [hs2]
    have hunit : IsUnit (((n : R) + 2 - 2 * (p : R)) ^ 2) := by
      have h := hun (n + 2) (by omega) (by omega)
      push_cast at h
      exact (unit_shift _ _ h (by linear_combination 4 * hP)).pow 2
    apply (hunit.mul_right_eq_zero).mp
    exact alg_step2 (p : R) (n : R) (m : R) ((-1) ^ n) (f (p + m)) (f (p + (m + 1)))
      (f (p + (m + 2))) (f (p + n)) (f (p + (n + 1))) (f (p + (n + 2))) (f n) (f (n + 1))
      (f (n + 2)) hP hy
      (by linear_combination e1) (by linear_combination e2) (by linear_combination e3) L0 L1 L2
      (by linear_combination Y0) (by linear_combination Y1)

theorem refl_abs {R : Type*} [CommRing R] (p : ℕ) (f g : ℕ → R) (hP : (p : R) ^ 2 = 0)
    (hrec : ∀ n : ℕ, ((n : R) + 2) ^ 2 * f (n + 2) =
      (11 * ((n : R) + 1) ^ 2 + 11 * ((n : R) + 1) + 3) * f (n + 1) + ((n : R) + 1) ^ 2 * f n)
    (hlucg : ∀ s, s < p → f (p + s) = 3 * f s + (p : R) * g s)
    (hun : ∀ k : ℕ, 0 < k → k < p → IsUnit (k : R))
    (hf0 : f 0 = 1) (hf1 : f 1 = 3) (hfp : f p = 3) (hfm : ∀ m, m + 1 = p → f m = 1) (hsgn : (-1 : R) ^ p = -1) :
    ∀ n m, n + m + 1 = p → 3 * f m = (-1 : R) ^ n * (3 * f n - (p : R) * g n) ∧
      (p : R) * g m = -(-1 : R) ^ n * ((p : R) * g n) := by
  have hluc : ∀ s, s < p → (p : R) * f (p + s) = 3 * (p : R) * f s := by
    intro s hs
    rw [hlucg s hs]
    linear_combination g s * hP
  have h1 := r1 p f hP hrec hluc hun hf0 hf1 hfp hfm
  have h2 := r2 p f hP hrec hluc hun hf0 hf1 hfp hfm hsgn
  intro n m h
  have hs : ((-1 : R) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  exact alg_refl (p : R) ((-1) ^ n) (f m) (f n) (f (p + n)) (f (p + m)) (g n) (g m) hs
    (h1 n m h) (h2 n m h) (hlucg n (by omega)) (hlucg m (by omega))

theorem core_abs {R : Type*} [CommRing R] (p : ℕ) (f g u : ℕ → R) (hP : (p : R) ^ 2 = 0)
    (hrec : ∀ n : ℕ, ((n : R) + 2) ^ 2 * f (n + 2) =
      (11 * ((n : R) + 1) ^ 2 + 11 * ((n : R) + 1) + 3) * f (n + 1) + ((n : R) + 1) ^ 2 * f n)
    (hlucg : ∀ s, s < p → f (p + s) = 3 * f s + (p : R) * g s)
    (hu : ∀ k : ℕ, 0 < k → k < p → (k : R) * u k = 1)
    (hf0 : f 0 = 1) (hf1 : f 1 = 3) (hfp : f p = 3) (hfm : ∀ m, m + 1 = p → f m = 1) (hsgn : (-1 : R) ^ p = -1) (h2 : IsUnit (2 : R)) :
    27 * ∑ s ∈ Ico 1 p, 10 * (f (p - s) + 2 * f (p - s - 1)) * (6 * (f s + 2 * f (s - 1)) - (f (p + s) + 2 * f (p + s - 1)) + 3 * (p : R) * (f s + 2 * f (s - 1)) * u s) * (u s * u (p - s)) =
      810 * ∑ s ∈ Ico 1 p, (-1 : R) ^ (s - 1) * (2 * f s - f (s - 1)) * (f s + 2 * f (s - 1)) * u s ^ 2 := by
  have hun : ∀ k : ℕ, 0 < k → k < p → IsUnit (k : R) :=
    fun k h1 h2 => IsUnit.of_mul_eq_one _ (hu k h1 h2)
  have hR := refl_abs p f g hP hrec hlucg hun hf0 hf1 hfp hfm hsgn
  have loc : ∀ s ∈ Ico 1 p, ∃ t m : ℕ, s = t + 1 ∧ p - s = m + 1 ∧ p = t + 1 + (m + 1) := by
    intro s hs
    obtain ⟨h1, h2⟩ := mem_Ico.mp hs
    exact ⟨s - 1, p - s - 1, by omega, by omega, by omega⟩
  have facts : ∀ t m : ℕ, p = t + 1 + (m + 1) →
      3 * f (m + 1) = (-1 : R) ^ t * (3 * f t - (p : R) * g t) ∧
      (p : R) * g (m + 1) = -(-1 : R) ^ t * ((p : R) * g t) ∧
      3 * f m = -(-1 : R) ^ t * (3 * f (t + 1) - (p : R) * g (t + 1)) ∧
      (p : R) * g m = (-1 : R) ^ t * ((p : R) * g (t + 1)) ∧
      u (m + 1) = -u (t + 1) * (1 + (p : R) * u (t + 1)) ∧
      (-1 : R) ^ (m + 1) = (-1) ^ t ∧ ((-1 : R) ^ t) ^ 2 = 1 ∧ (-1 : R) ^ (t + 1) = -(-1) ^ t := by
    intro t m hpm
    have ra := hR t (m + 1) (by omega)
    have rb := hR (t + 1) m (by omega)
    have hs1 : (-1 : R) ^ (t + 1) = -(-1) ^ t := by rw [pow_succ]; ring
    rw [hs1] at rb
    have he : ((-1 : R) ^ t) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have hee : (-1 : R) ^ (m + 1) = (-1) ^ t := by
      have h := hsgn
      rw [hpm, pow_add, hs1] at h
      linear_combination (-(-1 : R) ^ t) * h - (-1 : R) ^ (m + 1) * he
    have hua := hu (t + 1) (by omega) (by omega)
    have hub := hu (m + 1) (by omega) (by omega)
    have hcast : ((m + 1 : ℕ) : R) = (p : R) - ((t + 1 : ℕ) : R) := by
      have h0 : ((p : ℕ) : R) = ((t + 1 + (m + 1) : ℕ) : R) := by rw [← hpm]
      rw [Nat.cast_add] at h0
      linear_combination -h0
    rw [hcast] at hub
    have hv := alg_v (p : R) ((t + 1 : ℕ) : R) (u (t + 1)) (u (m + 1)) hP hua hub
    exact ⟨ra.1, ra.2, rb.1, by linear_combination rb.2, hv, hee, he, hs1⟩
  have hG : ∑ s ∈ Ico 1 p, 9 * (-1 : R) ^ s * (p : R) * ((2 * f s - f (s - 1)) * (g s + 2 * g (s - 1)) + (f s + 2 * f (s - 1)) * (2 * g s - g (s - 1))) * u s ^ 2 = 0 := by
    apply pair_zero p (fun s => 9 * (-1 : R) ^ s * (p : R) * ((2 * f s - f (s - 1)) * (g s + 2 * g (s - 1)) + (f s + 2 * f (s - 1)) * (2 * g s - g (s - 1))) * u s ^ 2) h2
    intro s hs
    obtain ⟨t, m, rfl, e2, e3⟩ := loc s hs
    obtain ⟨r1, r2, r3, r4, hv, hee, he, hs1⟩ := facts t m e3
    rw [e2]
    simp only [Nat.add_sub_cancel]
    rw [hee, hs1]
    exact alg_G (p : R) ((-1) ^ t) (f (t + 1)) (f t) (f (m + 1)) (f m) (g (t + 1)) (g t) (g (m + 1))
      (g m) (u (t + 1)) (u (m + 1)) hP he r1 r2 r3 r4 hv
  have hK : ∑ s ∈ Ico 1 p, 9 * (p : R) * (-1 : R) ^ s * (f s + 2 * f (s - 1)) * (2 * f s - f (s - 1)) * u s ^ 3 = 0 := by
    apply pair_zero p (fun s => 9 * (p : R) * (-1 : R) ^ s * (f s + 2 * f (s - 1)) * (2 * f s - f (s - 1)) * u s ^ 3) h2
    intro s hs
    obtain ⟨t, m, rfl, e2, e3⟩ := loc s hs
    obtain ⟨r1, r2, r3, r4, hv, hee, he, hs1⟩ := facts t m e3
    rw [e2]
    simp only [Nat.add_sub_cancel]
    rw [hee, hs1]
    exact alg_K (p : R) ((-1) ^ t) (f (t + 1)) (f t) (f (m + 1)) (f m) (g (t + 1)) (g t)
      (u (t + 1)) (u (m + 1)) hP he r1 r3 hv
  have hT : ∀ s ∈ Ico 1 p, 27 * (10 * (f (p - s) + 2 * f (p - s - 1)) * (6 * (f s + 2 * f (s - 1)) - (f (p + s) + 2 * f (p + s - 1)) + 3 * (p : R) * (f s + 2 * f (s - 1)) * u s) * (u s * u (p - s))) =
      810 * ((-1 : R) ^ (s - 1) * (2 * f s - f (s - 1)) * (f s + 2 * f (s - 1)) * u s ^ 2) + 30 * (9 * (-1 : R) ^ s * (p : R) * ((2 * f s - f (s - 1)) * (g s + 2 * g (s - 1)) + (f s + 2 * f (s - 1)) * (2 * g s - g (s - 1))) * u s ^ 2) - 180 * (9 * (p : R) * (-1 : R) ^ s * (f s + 2 * f (s - 1)) * (2 * f s - f (s - 1)) * u s ^ 3) := by
    intro s hs
    obtain ⟨t, m, rfl, e2, e3⟩ := loc s hs
    obtain ⟨r1, r2, r3, r4, hv, hee, he, hs1⟩ := facts t m e3
    rw [e2, show p + (t + 1) - 1 = p + t by omega]
    simp only [Nat.add_sub_cancel]
    rw [hs1]
    exact alg_T (p : R) ((-1) ^ t) (f (t + 1)) (f t) (f (m + 1)) (f m) (g (t + 1)) (g t)
      (f (p + (t + 1))) (f (p + t)) (u (t + 1)) (u (m + 1)) hP r1 r3 hv
      (hlucg (t + 1) (by omega)) (hlucg t (by omega))
  have e1 : ∑ s ∈ Ico 1 p, (810 * ((-1 : R) ^ (s - 1) * (2 * f s - f (s - 1)) * (f s + 2 * f (s - 1)) * u s ^ 2) + 30 * (9 * (-1 : R) ^ s * (p : R) * ((2 * f s - f (s - 1)) * (g s + 2 * g (s - 1)) + (f s + 2 * f (s - 1)) * (2 * g s - g (s - 1))) * u s ^ 2) - 180 * (9 * (p : R) * (-1 : R) ^ s * (f s + 2 * f (s - 1)) * (2 * f s - f (s - 1)) * u s ^ 3)) =
      810 * ∑ s ∈ Ico 1 p, (-1 : R) ^ (s - 1) * (2 * f s - f (s - 1)) * (f s + 2 * f (s - 1)) * u s ^ 2 + 30 * ∑ s ∈ Ico 1 p, 9 * (-1 : R) ^ s * (p : R) * ((2 * f s - f (s - 1)) * (g s + 2 * g (s - 1)) + (f s + 2 * f (s - 1)) * (2 * g s - g (s - 1))) * u s ^ 2 -
        180 * ∑ s ∈ Ico 1 p, 9 * (p : R) * (-1 : R) ^ s * (f s + 2 * f (s - 1)) * (2 * f s - f (s - 1)) * u s ^ 3 := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum]
  rw [Finset.mul_sum, Finset.sum_congr rfl hT, e1, hG, hK]
  ring

theorem alg_L {R : Type*} [CommRing R] (P A Bc Cc FA FB FC us iv : R) (ha : 5 * A = FA)
    (hb : 5 * Bc = FB) (hc : 5 * Cc = FC) :
    25 * (10 * (A * (6 * Bc - Cc + 3 * P * Bc * us) * iv)) =
      10 * FA * (6 * FB - FC + 3 * P * FB * us) * iv := by
  subst ha hb hc
  ring

theorem endpoint_dvd (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
    (p : ℤ) ^ 3 ∣ (A726Res.aperyZetaTwo p : ℤ) + 2 * (A726Res.aperyZetaTwo (p - 1) : ℤ) - 5 := by
  have hs := OMA.SisterSeed.seed_full p hp 1 1 (by decide) (by decide)
  simp only [if_pos h7, Nat.mul_one, pow_one, Nat.sub_self, pow_zero, one_mul] at hs
  have h5 := OMA.SisterRank1.five_c (p - 1)
  rw [show p - 1 + 1 = p by omega, ← A726Res.apery_match, ← A726Res.apery_match,
    OMA.SisterRank1.cc_def] at h5
  have hc1 : ((∑ j ∈ range (1 + 1), (1 : ℕ).choose j * (1 - 1).choose j * (1 + j - 1).choose j : ℕ) : ℤ) = 1 := by
    decide
  rw [hc1] at hs
  obtain ⟨w, hw⟩ := hs
  exact ⟨5 * w, by linear_combination -h5 + 5 * hw⟩

theorem descend (p : ℕ) (hp : p.Prime) (x : ZMod (p ^ 4))
    (h : (p : ZMod (p ^ 4)) ^ 2 * x = 0) :
    ZMod.castHom (pow_dvd_pow p (by norm_num : 2 ≤ 4)) (ZMod (p ^ 2)) x = 0 := by
  have : NeZero (p ^ 4) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x] at h ⊢
  rw [map_natCast, ZMod.natCast_eq_zero_iff]
  rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h
  have h' : p ^ 2 * p ^ 2 ∣ p ^ 2 * x.val := by rw [← pow_add]; exact h
  exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos 2) h'

theorem l1 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    2 * ((((Classical.choose OMA.SisterRank1.cc_ex) p : ℤ) : ZMod (p ^ 4)) - 1) =
      (p : ZMod (p ^ 4)) ^ 2 * (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 4) p := by
  obtain ⟨ν, hν⟩ := OMA.SisterKappa.exists_nu p hp h5
  have e := OMA.SisterKappa.phi_eq p hp h5 ν hν 1 one_pos
  have g := OMA.SisterH3d.glaisher p hp h5 ν hν
  have hXA : (Classical.choose OMA.SisterKappa.XA_ex) (p ^ 4) 1 = 0 := by
    rw [OMA.SisterKappa.XA_def]
    simp [sum_range_succ, OMA.SisterKappa.tt_def]
  have hee : (Classical.choose OMA.SisterKappa.ee_ex) (p ^ 4) 1 = 1 := by
    rw [OMA.SisterKappa.ee_def]
    simp [OMA.SisterKappa.kap_def]
  have hc1 : (((Classical.choose OMA.SisterRank1.cc_ex) 1 : ℤ) : ZMod (p ^ 4)) = 1 := by
    rw [OMA.SisterKappa.cc_cast]
    simp [sum_range_succ, OMA.SisterKappa.tt_def]
  rw [mul_one, hc1, OMA.SisterKappa.Phi_def, hXA, hee] at e
  rw [hν]
  linear_combination e + g

theorem core_cc (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
    (10 : ZMod (p ^ 2)) * ∑ s ∈ Ico 1 p, (((Classical.choose OMA.SisterRank1.cc_ex) (p - s) : ℤ) : ZMod (p ^ 2)) *
        (((6 * (Classical.choose OMA.SisterRank1.cc_ex) s - (Classical.choose OMA.SisterRank1.cc_ex) (p + s) : ℤ) : ZMod (p ^ 2)) +
          3 * (p : ZMod (p ^ 2)) * (((Classical.choose OMA.SisterRank1.cc_ex) s : ℤ) : ZMod (p ^ 2)) * ((s : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((s * (p - s) : ℕ) : ZMod (p ^ 2))⁻¹ =
      3 * ∑ k ∈ Ico 1 p, (((k : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2 := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ZMod (p ^ 2), ∀ n, f n = (((Classical.choose OMA.SisterRank1.bb_ex) n : ℤ) : ZMod (p ^ 2)) :=
    ⟨fun n => (((Classical.choose OMA.SisterRank1.bb_ex) n : ℤ) : ZMod (p ^ 2)), fun _ => rfl⟩
  obtain ⟨u, hud⟩ : ∃ u : ℕ → ZMod (p ^ 2), ∀ k, u k = ((k : ℕ) : ZMod (p ^ 2))⁻¹ :=
    ⟨fun k => ((k : ℕ) : ZMod (p ^ 2))⁻¹, fun _ => rfl⟩
  have hP : ((p : ℕ) : ZMod (p ^ 2)) ^ 2 = 0 := OMA.SisterRank1.sq_zero p
  have hrec : ∀ n : ℕ, ((n : ZMod (p ^ 2)) + 2) ^ 2 * f (n + 2) =
      (11 * ((n : ZMod (p ^ 2)) + 1) ^ 2 + 11 * ((n : ZMod (p ^ 2)) + 1) + 3) * f (n + 1) +
        ((n : ZMod (p ^ 2)) + 1) ^ 2 * f n := by
    intro n
    have h := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) (OMA.SisterRank1.apery_rec n)
    push_cast at h
    rw [hf, hf, hf]
    exact h
  have hu : ∀ k : ℕ, 0 < k → k < p → (k : ZMod (p ^ 2)) * u k = 1 := by
    intro k h1 h2
    rw [hud]
    exact OMA.SisterKappa.unit_nat p 2 k hp (Nat.not_dvd_of_pos_of_lt h1 h2)
  have hf0 : f 0 = 1 := by rw [hf, OMA.SisterRank1.bb_zero]; norm_num
  have hf1 : f 1 = 3 := by rw [hf, OMA.SisterRank1.bb_one]; norm_num
  have hfp : f p = 3 := by
    have h := OMA.SisterRank1.bb_pm p 1 hp
    rw [mul_one, OMA.SisterRank1.bb_one] at h
    rw [hf, h]
    norm_num
  have h2u : IsUnit (2 : ZMod (p ^ 2)) := by
    simpa using OMA.SisterRank1.unit_small p 2 2 hp (by norm_num) (by omega)
  have h3u : IsUnit (3 : ZMod (p ^ 2)) := by
    simpa using OMA.SisterRank1.unit_small p 2 3 hp (by norm_num) (by omega)
  have h5u : IsUnit (5 : ZMod (p ^ 2)) := by
    simpa using OMA.SisterRank1.unit_small p 2 5 hp (by norm_num) (by omega)
  obtain ⟨w, hw⟩ := endpoint_dvd p hp h7
  have hd : (p : ℤ) ^ 4 ∣ (A726Res.aperyZetaTwo p : ℤ) + 2 * (A726Res.aperyZetaTwo (p - 1) : ℤ) - 5 -
      (p : ℤ) ^ 2 * ((p : ℤ) * w) := by
    rw [hw]
    have h : (p : ℤ) ^ 3 * w - (p : ℤ) ^ 2 * ((p : ℤ) * w) = 0 := by ring
    rw [h]
    exact dvd_zero _
  have hres := A362728.HeightTwo.Terminating.signed_residue_integer hp h7 ((p : ℤ) * w) hd
  rw [A726Res.apery_match, A726Res.apery_match] at hw
  have hfm : ∀ m, m + 1 = p → f m = 1 := by
    intro m hm
    have h := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) hw
    push_cast at h
    rw [← hf, ← hf, hfp, show p - 1 = m by omega] at h
    have h' : (2 : ZMod (p ^ 2)) * (f m - 1) = 0 := by
      linear_combination h + ((p : ZMod (p ^ 2)) * (w : ZMod (p ^ 2))) * hP
    have h0 := (h2u.mul_right_eq_zero).mp h'
    linear_combination h0
  have hsgn : (-1 : ZMod (p ^ 2)) ^ p = -1 := (hp.odd_of_ne_two (by omega)).neg_one_pow
  have hex : ∀ s, ∃ gs : ZMod (p ^ 2), s < p → f (p + s) = 3 * f s + (p : ZMod (p ^ 2)) * gs := by
    intro s
    by_cases hs : s < p
    · have h := OMA.SisterRank1.lucas_b p 1 hp s hs
      rw [mul_one, OMA.SisterRank1.bb_one] at h
      have h' : (((Classical.choose OMA.SisterRank1.bb_ex) (p + s) : ℤ) : ZMod p) = ((3 * (Classical.choose OMA.SisterRank1.bb_ex) s : ℤ) : ZMod p) := by
        rw [h, Int.cast_mul]
      obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h'
      refine ⟨-(c : ZMod (p ^ 2)), fun _ => ?_⟩
      have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) hc
      push_cast at h2
      rw [hf, hf]
      linear_combination -h2
    · exact ⟨0, fun h => absurd h hs⟩
  choose g hg using hex
  have hA := core_abs p f g u hP hrec hg hu hf0 hf1 hfp hfm hsgn h2u
  have hfB : ∀ n, f n = ((A726Res.aperyZetaTwo n : ℕ) : ZMod (p ^ 2)) := by
    intro n
    rw [hf, ← A726Res.apery_match, Int.cast_natCast]
  have hSW : ∑ s ∈ Ico 1 p, (-1 : ZMod (p ^ 2)) ^ (s - 1) * (2 * f s - f (s - 1)) * (f s + 2 * f (s - 1)) * u s ^ 2 = (p : ZMod (p ^ 2)) * (w : ZMod (p ^ 2)) := by
    have hc : ∀ j ∈ range (p - 1), (-1 : ZMod (p ^ 2)) ^ ((1 + j) - 1) * (2 * f (1 + j) - f ((1 + j) - 1)) * (f (1 + j) + 2 * f ((1 + j) - 1)) * u (1 + j) ^ 2 =
        A362728.HeightTwo.Terminating.primeWeight 2 p (j + 1) := by
      intro j _
      rw [add_comm 1 j]
      simp only [hfB, hud, A362728.HeightTwo.Terminating.primeWeight, A362728.HeightTwo.Terminating.weighted, A362728.HeightTwo.Terminating.B]
    rw [sum_Ico_eq_sum_range, sum_congr rfl hc, hres]
    push_cast
    ring
  have hH : 2 * ((p : ZMod (p ^ 2)) * (w : ZMod (p ^ 2))) = 5 * ∑ k ∈ Ico 1 p, (((k : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2 := by
    have h5 := OMA.SisterRank1.five_c (p - 1)
    rw [show p - 1 + 1 = p by omega] at h5
    have hl := l1 p hp (by omega)
    have h4 : (5 : ZMod (p ^ 4)) * ((((Classical.choose OMA.SisterRank1.cc_ex) p : ℤ) : ZMod (p ^ 4)) - 1) =
        (p : ZMod (p ^ 4)) ^ 3 * ((w : ℤ) : ZMod (p ^ 4)) := by
      have h := congrArg (Int.cast : ℤ → ZMod (p ^ 4))
        (show 5 * ((Classical.choose OMA.SisterRank1.cc_ex) p - 1) = (p : ℤ) ^ 3 * w by linear_combination h5 + hw)
      push_cast at h
      exact h
    have hx := descend p hp (2 * (p : ZMod (p ^ 4)) * ((w : ℤ) : ZMod (p ^ 4)) -
      5 * (Classical.choose OMA.SisterKappa.hinvsq_ex) (p ^ 4) p)
      (by linear_combination -2 * h4 + 5 * hl)
    simp only [map_sub, map_mul, map_natCast, map_intCast, map_ofNat] at hx
    rw [OMA.SisterKappa.h2_map p hp 4 2 (by norm_num), OMA.SisterKappa.hinvsq_def] at hx
    have hfil : (range p).filter (fun l => ¬ p ∣ l) = Ico 1 p := by
      ext l
      simp only [mem_filter, mem_range, mem_Ico]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨Nat.pos_of_ne_zero (fun h0 => h2 (h0 ▸ dvd_zero p)), h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h2, Nat.not_dvd_of_pos_of_lt h1 h2⟩
    rw [hfil] at hx
    linear_combination hx
  have h5c : ∀ n, 0 < n → 5 * (((Classical.choose OMA.SisterRank1.cc_ex) n : ℤ) : ZMod (p ^ 2)) = f n + 2 * f (n - 1) := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) (OMA.SisterRank1.five_c k)
    push_cast at h
    rw [hf, hf, Nat.add_sub_cancel]
    exact h
  have hL : ∀ s ∈ Ico 1 p, 25 * (10 * ((((Classical.choose OMA.SisterRank1.cc_ex) (p - s) : ℤ) : ZMod (p ^ 2)) *
        (((6 * (Classical.choose OMA.SisterRank1.cc_ex) s - (Classical.choose OMA.SisterRank1.cc_ex) (p + s) : ℤ) : ZMod (p ^ 2)) +
          3 * (p : ZMod (p ^ 2)) * (((Classical.choose OMA.SisterRank1.cc_ex) s : ℤ) : ZMod (p ^ 2)) * ((s : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((s * (p - s) : ℕ) : ZMod (p ^ 2))⁻¹)) =
      10 * (f (p - s) + 2 * f (p - s - 1)) * (6 * (f s + 2 * f (s - 1)) - (f (p + s) + 2 * f (p + s - 1)) + 3 * (p : ZMod (p ^ 2)) * (f s + 2 * f (s - 1)) * u s) * (u s * u (p - s)) := by
    intro s hs
    obtain ⟨h1, h2⟩ := mem_Ico.mp hs
    have hinv : ((s * (p - s) : ℕ) : ZMod (p ^ 2))⁻¹ = u s * u (p - s) := by
      apply ZMod.inv_eq_of_mul_eq_one
      rw [Nat.cast_mul]
      linear_combination (((p - s : ℕ) : ZMod (p ^ 2)) * u (p - s)) * hu s h1 h2 +
        hu (p - s) (by omega) (by omega)
    rw [hinv, ← hud s, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    exact alg_L (p : ZMod (p ^ 2)) _ _ _ _ _ _ (u s) (u s * u (p - s)) (h5c (p - s) (by omega))
      (h5c s h1) (h5c (p + s) (by omega))
  have h25 : 25 * (10 * ∑ s ∈ Ico 1 p, (((Classical.choose OMA.SisterRank1.cc_ex) (p - s) : ℤ) : ZMod (p ^ 2)) *
        (((6 * (Classical.choose OMA.SisterRank1.cc_ex) s - (Classical.choose OMA.SisterRank1.cc_ex) (p + s) : ℤ) : ZMod (p ^ 2)) +
          3 * (p : ZMod (p ^ 2)) * (((Classical.choose OMA.SisterRank1.cc_ex) s : ℤ) : ZMod (p ^ 2)) * ((s : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((s * (p - s) : ℕ) : ZMod (p ^ 2))⁻¹) =
      ∑ s ∈ Ico 1 p, 10 * (f (p - s) + 2 * f (p - s - 1)) * (6 * (f s + 2 * f (s - 1)) - (f (p + s) + 2 * f (p + s - 1)) + 3 * (p : ZMod (p ^ 2)) * (f s + 2 * f (s - 1)) * u s) * (u s * u (p - s)) := by
    rw [mul_sum, mul_sum]
    exact sum_congr rfl hL
  have h675 : IsUnit (675 : ZMod (p ^ 2)) := by
    have h : (675 : ZMod (p ^ 2)) = 3 ^ 3 * 5 ^ 2 := by norm_num
    rw [h]
    exact (h3u.pow 3).mul (h5u.pow 2)
  apply h675.mul_left_cancel
  linear_combination 27 * h25 + hA + 810 * hSW + 405 * hH

end A726Core

theorem OMA.solution : OMA.R_oeis_a362727_R1_H3_R1_H3_R1.H1 := by
  intro A hA p hp h7
  have hAc : ∀ n, 0 < n → A n = (Classical.choose OMA.SisterRank1.cc_ex) n := by
    intro n hn
    rw [hA, SisterSteps.AltA208675.alt_eq_A208675 n hn, OMA.SisterRank1.cc_def]
  rw [← A726Core.core_cc p hp h7]
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hs
  rw [hAc (p - s) (by omega), hAc s (by omega), hAc (p + s) (by omega)]
