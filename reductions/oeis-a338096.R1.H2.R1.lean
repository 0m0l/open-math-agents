import OMAReductions.R_oeis_a338096_R1
import Mathlib

-- Credit: @chenran818
-- Norm-14 orthogonal lift and finite mod-seven sign/permutation selection.
namespace OMA.R_oeis_a338096_R1_H2_R1
set_option maxHeartbeats 2000000 in
theorem finite_lift :
    ∀ t a b c : ZMod 7, t ≠ 0 → t^2+a^2+b^2+c^2=0 →
      ∃ sw sa sb sc : Bool,
        let A := if sa then -(if sw then c else a) else (if sw then c else a)
        let B := if sb then -b else b
        let C := if sc then -(if sw then a else c) else (if sw then a else c)
        t-2*A-3*B=0 ∧ 2*t+A-3*C=0 ∧ 3*t+B+2*C=0 ∧ 3*A-2*B+C=0 := by
  decide +revert

theorem lift_raw (m t A B C : ℤ) (ht : t % 2 = 0)
    (pa : A % 2 = 1) (pb : B % 2 = 0) (pc : C % 2 = 1)
    (h : 14*m = t^2+A^2+B^2+C^2)
    (hv : (t : ZMod 7)-2*(A : ZMod 7)-3*(B : ZMod 7)=0 ∧
      2*(t : ZMod 7)+(A : ZMod 7)-3*(C : ZMod 7)=0 ∧
      3*(t : ZMod 7)+(B : ZMod 7)+2*(C : ZMod 7)=0 ∧
      3*(A : ZMod 7)-2*(B : ZMod 7)+(C : ZMod 7)=0) :
    ∃ x y z w : ℤ, x+2*y+3*z=t ∧ x^2+y^2+z^2+w^2=m ∧
      t-2*A-3*B=14*x ∧ 2*t+A-3*C=14*y ∧ 3*t+B+2*C=14*z := by
  obtain ⟨hx,hy,hz,hw⟩ := hv
  have hx7 : (7:ℤ) ∣ t-2*A-3*B := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
    push_cast
    exact hx
  have hy7 : (7:ℤ) ∣ 2*t+A-3*C := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
    push_cast
    exact hy
  have hz7 : (7:ℤ) ∣ 3*t+B+2*C := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
    push_cast
    exact hz
  have hw7 : (7:ℤ) ∣ 3*A-2*B+C := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
    push_cast
    exact hw
  have hx14 : (14:ℤ) ∣ t-2*A-3*B := by omega
  have hy14 : (14:ℤ) ∣ 2*t+A-3*C := by omega
  have hz14 : (14:ℤ) ∣ 3*t+B+2*C := by omega
  have hw14 : (14:ℤ) ∣ 3*A-2*B+C := by omega
  obtain ⟨x,hx⟩ := hx14
  obtain ⟨y,hy⟩ := hy14
  obtain ⟨z,hz⟩ := hz14
  obtain ⟨w,hw⟩ := hw14
  refine ⟨x,y,z,w,by linarith,?_,hx,hy,hz⟩
  have hnorm : (t-2*A-3*B)^2+(2*t+A-3*C)^2+(3*t+B+2*C)^2+(3*A-2*B+C)^2 =
      14*(t^2+A^2+B^2+C^2) := by ring
  rw [hx,hy,hz,hw] at hnorm
  nlinarith only [hnorm,h]

theorem lift_integral (m t a b c : ℤ) (ht : t % 2 = 0)
    (ht7 : (t : ZMod 7) ≠ 0)
    (ha : a % 2 = 1) (hb : b % 2 = 0) (hc : c % 2 = 1)
    (h : 14*m = t^2+a^2+b^2+c^2) :
    ∃ x y z w : ℤ, x+2*y+3*z=t ∧ x^2+y^2+z^2+w^2=m := by
  have h7 := congrArg (fun x : ℤ => (x : ZMod 7)) h
  push_cast at h7
  have hz : (14 : ZMod 7) = 0 := by decide
  rw [hz,zero_mul] at h7
  have hv := finite_lift (t : ZMod 7) (a : ZMod 7) (b : ZMod 7) (c : ZMod 7) ht7 h7.symm
  obtain ⟨sw,sa,sb,sc,hvalid⟩ := hv
  let A := if sa then -(if sw then c else a) else (if sw then c else a)
  let B := if sb then -b else b
  let C := if sc then -(if sw then a else c) else (if sw then a else c)
  have hs : A^2+B^2+C^2 = a^2+b^2+c^2 := by
    cases sw <;> cases sa <;> cases sb <;> cases sc <;> simp [A,B,C] <;> ring
  have pa : A % 2 = 1 := by
    cases sw <;> cases sa <;> simp [A] <;> omega
  have pb : B % 2 = 0 := by
    cases sb <;> simp [B] <;> omega
  have pc : C % 2 = 1 := by
    cases sw <;> cases sc <;> simp [C] <;> omega
  have hvalid' : (t : ZMod 7)-2*(A : ZMod 7)-3*(B : ZMod 7)=0 ∧
      2*(t : ZMod 7)+(A : ZMod 7)-3*(C : ZMod 7)=0 ∧
      3*(t : ZMod 7)+(B : ZMod 7)+2*(C : ZMod 7)=0 ∧
      3*(A : ZMod 7)-2*(B : ZMod 7)+(C : ZMod 7)=0 := by
    cases sw <;> cases sa <;> cases sb <;> cases sc <;> simpa [A,B,C] using hvalid
  obtain ⟨x,y,z,w,hlin,hnorm,_,_,_⟩ := lift_raw m t A B C ht pa pb pc (by linarith [hs]) hvalid'
  exact ⟨x,y,z,w,hlin,hnorm⟩

theorem force_signs (m t x y z w : ℤ) (htpos : 0 < t) (hl : x+2*y+3*z=t)
    (hn : x^2+y^2+z^2+w^2=m) :
    (13*m ≤ t^2 → 0 ≤ x) ∧ (10*m ≤ t^2 → 0 ≤ y) ∧ (5*m ≤ t^2 → 0 ≤ z) := by
  refine ⟨?_,?_,?_⟩
  · intro hbound
    by_contra! hx
    have h1 : t < 2*y+3*z := by linarith
    have h2 : t^2 < (2*y+3*z)^2 := by nlinarith [mul_pos (show 0 < 2*y+3*z-t by linarith) (show 0 < 2*y+3*z+t by linarith)]
    nlinarith [sq_nonneg (3*y-2*z), sq_nonneg x, sq_nonneg w]
  · intro hbound
    by_contra! hy
    have h1 : t < x+3*z := by linarith
    have h2 : t^2 < (x+3*z)^2 := by nlinarith [mul_pos (show 0 < x+3*z-t by linarith) (show 0 < x+3*z+t by linarith)]
    nlinarith [sq_nonneg (3*x-z), sq_nonneg y, sq_nonneg w]
  · intro hbound
    by_contra! hz
    have h1 : t < x+2*y := by linarith
    have h2 : t^2 < (x+2*y)^2 := by nlinarith [mul_pos (show 0 < x+2*y-t by linarith) (show 0 < x+2*y+t by linarith)]
    nlinarith [sq_nonneg (2*x-y), sq_nonneg z, sq_nonneg w]

theorem exists_top (m : ℕ) (hm : 403 ≤ m) :
    ∃ k : ℕ, 1 ≤ k ∧ (2^k)^2 ≤ 14*m ∧ 14*m < 4*(2^k)^2 := by
  let r := Nat.sqrt (14*m)
  have hrl : r*r ≤ 14*m := Nat.sqrt_le _
  have hru : 14*m < (r+1)*(r+1) := Nat.lt_succ_sqrt _
  have hr2 : 2 ≤ r := by
    by_contra! hh
    interval_cases r <;> norm_num at hru <;> omega
  have hlo : 2^r.log2 ≤ r := Nat.log2_self_le (by omega)
  have hhi : r < 2^(r.log2+1) := Nat.lt_log2_self
  rw [pow_succ] at hhi
  refine ⟨r.log2,?_,?_,?_⟩
  · by_contra! hh
    have hh0 : r.log2 = 0 := by omega
    simp [hh0] at hhi
    omega
  · nlinarith [Nat.mul_le_mul hlo hlo]
  · have hh : r+1 ≤ 2^r.log2*2 := by omega
    have hm := Nat.mul_le_mul hh hh
    nlinarith

theorem naturalize (m k : ℕ) (x y z w : ℤ) (hk : 1 ≤ k)
    (hl : x+2*y+3*z=(2:ℤ)^k) (hn : x^2+y^2+z^2+w^2=m)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ∃ X Y Z W K : ℕ, 1 ≤ K ∧ X+2*Y+3*Z=2^K ∧ m=X^2+Y^2+Z^2+W^2 := by
  refine ⟨x.natAbs,y.natAbs,z.natAbs,w.natAbs,k,hk,?_,?_⟩
  · exact_mod_cast (show (x.natAbs:ℤ)+2*(y.natAbs:ℤ)+3*(z.natAbs:ℤ)=2^k by
      simpa only [Int.natAbs_of_nonneg hx,Int.natAbs_of_nonneg hy,Int.natAbs_of_nonneg hz] using hl)
  · exact_mod_cast (show (m:ℤ)=(x.natAbs:ℤ)^2+(y.natAbs:ℤ)^2+(z.natAbs:ℤ)^2+(w.natAbs:ℤ)^2 by
      simpa only [Int.natAbs_sq] using hn.symm)

/-- Classical three-square problem in the congruence class 2 mod 4. -/
def H1 : Prop := ∀ R : ℤ, 0 ≤ R → R % 4 = 2 →
    ∃ a b c : ℤ, R=a^2+b^2+c^2 ∧ a%2=1 ∧ b%2=0 ∧ c%2=1

/-- Ternary sphere-sector problem only outside the range where every signed lift is nonnegative.
The congruences are two linear equations modulo seven, and the y,z sign conditions are only
needed below their respective Cauchy-Schwarz thresholds. -/
def H2 : Prop := ∀ m k : ℕ, 403 ≤ m → Odd m → 1 ≤ k →
    (2^k)^2 < 13*m → 14*m < 4*(2^k)^2 →
    ∃ a b c : ℤ, let t : ℤ := 2^k
      14*(m:ℤ)=t^2+a^2+b^2+c^2 ∧ a%2=1 ∧ b%2=0 ∧ c%2=1 ∧
      (a : ZMod 7) = 3*(c:ZMod 7)-2*(t:ZMod 7) ∧
      (b : ZMod 7) = -2*(c:ZMod 7)-3*(t:ZMod 7) ∧
      0 ≤ t-2*a-3*b ∧ (t^2 < 10*(m:ℤ) → 0 ≤ 2*t+a-3*c) ∧
      (t^2 < 5*(m:ℤ) → 0 ≤ 3*t+b+2*c)

private theorem two_ne_zero_7 : (2 : ZMod 7) ≠ 0 := by decide

theorem main : H1 → H2 → OMA.R_oeis_a338096_R1.H2 := by
  intro h1 h2 n hn
  let m := 2*n+1
  have hm : 403 ≤ m := by omega
  obtain ⟨k,hk,hl,hu⟩ := exists_top m hm
  let t : ℤ := 2^k
  have htpos : 0 < t := by dsimp [t]; positivity
  have ht2 : t % 2 = 0 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    dsimp [t]
    rw [pow_succ]
    omega
  have ht7 : (t:ZMod 7) ≠ 0 := by
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    dsimp [t]
    push_cast
    change (2 : ZMod 7)^k ≠ 0
    exact pow_ne_zero _ two_ne_zero_7
  have hl' : t^2 ≤ 14*(m:ℤ) := by dsimp [t]; exact_mod_cast hl
  by_cases hh : 13*m ≤ (2^k)^2
  · have hh' : 13*(m:ℤ) ≤ t^2 := by dsimp [t]; exact_mod_cast hh
    have hs : t*t % 4 = 0 := by
      obtain ⟨d,hd⟩ : (2:ℤ) ∣ t := by omega
      rw [hd]
      have he : (2*d)*(2*d) = 4*(d*d) := by ring
      rw [he]
      omega
    have hmod : (14*(m:ℤ)-t^2)%4=2 := by
      rw [pow_two]
      have hm' : (m:ℤ)=2*(n:ℤ)+1 := by rfl
      omega
    obtain ⟨a,b,c,hr,ha,hb,hc⟩ := h1 _ (by omega) hmod
    obtain ⟨x,y,z,w,hlin,hnorm⟩ := lift_integral (m:ℤ) t a b c ht2 ht7 ha hb hc (by linarith)
    obtain ⟨hx,hy,hz⟩ := force_signs (m:ℤ) t x y z w htpos hlin hnorm
    exact naturalize m k x y z w hk hlin hnorm (hx hh') (hy (by omega)) (hz (by omega))
  · have hodd : Odd m := ⟨n, by simp [m, two_mul]⟩
    obtain ⟨a,b,c,hr,ha,hb,hc,hac,hbc,hx,hy,hz⟩ := h2 m k hm hodd hk (by omega) hu
    change (a:ZMod 7)=3*(c:ZMod 7)-2*(t:ZMod 7) at hac
    change (b:ZMod 7)=-2*(c:ZMod 7)-3*(t:ZMod 7) at hbc
    change 0 ≤ t-2*a-3*b at hx
    change t^2 < 10*(m:ℤ) → 0 ≤ 2*t+a-3*c at hy
    change t^2 < 5*(m:ℤ) → 0 ≤ 3*t+b+2*c at hz
    have hv : (t : ZMod 7)-2*(a : ZMod 7)-3*(b : ZMod 7)=0 ∧
        2*(t : ZMod 7)+(a : ZMod 7)-3*(c : ZMod 7)=0 ∧
        3*(t : ZMod 7)+(b : ZMod 7)+2*(c : ZMod 7)=0 ∧
        3*(a : ZMod 7)-2*(b : ZMod 7)+(c : ZMod 7)=0 := by
      rw [hac,hbc]
      have hzero : (14:ZMod 7) = 0 := by decide
      refine ⟨?_,?_,?_,?_⟩
      · calc
          _ = 14*(t:ZMod 7) := by ring
          _ = 0 := by rw [hzero,zero_mul]
      · ring
      · ring
      · calc
          _ = 14*(c:ZMod 7) := by ring
          _ = 0 := by rw [hzero,zero_mul]
    obtain ⟨x,y,z,w,hlin,hnorm,hX,hY,hZ⟩ := lift_raw (m:ℤ) t a b c ht2 ha hb hc hr hv
    obtain ⟨_,hy',hz'⟩ := force_signs (m:ℤ) t x y z w htpos hlin hnorm
    apply naturalize m k x y z w hk hlin hnorm
    · omega
    · by_cases h : 10*(m:ℤ) ≤ t^2
      · exact hy' h
      · have := hy (by omega)
        omega
    · by_cases h : 5*(m:ℤ) ≤ t^2
      · exact hz' h
      · have := hz (by omega)
        omega

end OMA.R_oeis_a338096_R1_H2_R1
