import OMAStatements.S_oeis_a336431
import Mathlib

-- Assembled from the merged reduction oeis-a336431.R1 (conjunction of Sun's two conjectures),
-- its merged H2 (AndrewG179) and the H1 proof of @damred (PR #301724).

namespace OMA.R_oeis_a336431_R1
open OMA.S_oeis_a336431
def H1 : Prop := conjectureOne
def H2 : Prop := conjectureTwo
end OMA.R_oeis_a336431_R1

-- Credit: @damred
-- Heptagonal indices via simultaneous dyadic and quinary congruences.
--
-- Zhi-Wei Sun, Conjecture 1 in OEIS A336431. This is the entire H1,
-- including the exact list of 39 exceptions. In particular it is not
-- necessary to assume a numerical search up to a cutoff.
--
-- Prior work: @turtleizzy on residues and the exceptional list,
-- @Antamansid on the two parity classes and dyadic bands (H1 note
-- 2353918), and @brennanmceachran on the limitations of individual
-- two/five-power tests (root note 2352566). The small-multiplier
-- argument follows the quotient/remainder idea of @timzbinden08-afk
-- in A373421, also used in mo-477262.R1.
--
-- Outline. Write D=40n+9 and X=10k-3. If at most one index works,
-- one parity never works. Choose the largest power of two M dividing
-- a positive remainder (D-X^2)/40 on that parity. Its odd cofactor
-- q satisfies 2M < q ≤ 10M-|X|. Translate the two endpoints of the
-- interval of admissible shifts to P,V. Aligned roots u now rule
-- out the bands 0 < (P-u)(u-V) ≤ width. Lift the roots five ways
-- at each stage, trading binary places for powers of five.
--
-- From M=2^38 on, the boxes disappear even on the missing parity
-- alone. Below this scale we also track the other parity, allowing
-- one hit there. A pair of lifts puts X and q in a sparse lattice.
-- The resulting isolated points are checked using small witnesses;
-- the packed integers merely suggest witnesses and never certify
-- anything on their own. Finally an independent divisor-gap check
-- proves uniqueness at every listed exception.
namespace Hpt
open OMA.S_oeis_a336431

def Covers (m s : ℕ) : Prop :=
  0 < m ∧ ∀ x ≤ s, ∃ d : Finset ℕ, d ⊆ m.divisors ∧ x = ∑ i ∈ d, i

theorem coverOne : Covers 1 1 := by
  refine ⟨by decide, ?_⟩
  intro x h
  interval_cases x
  · exact ⟨∅, by simp, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩

theorem combine {m n p a b x y : ℕ} (h : Covers m a) (g : Covers n b)
    (hp : 0 < p) (hm : m ∣ n) (hx : x ≤ a) (hy : y ≤ b)
    (disj : x < p ∨ ¬p ∣ m) :
    ∃ d : Finset ℕ, d ⊆ (n*p).divisors ∧ x+p*y = ∑ i ∈ d, i := by
  obtain ⟨A,hA,rfl⟩ := h.2 x hx
  obtain ⟨B,hB,rfl⟩ := g.2 y hy
  have hn := g.1
  refine ⟨A ∪ B.image (p * ·), ?_, ?_⟩
  · intro j hj
    rcases Finset.mem_union.mp hj with hj | hj
    · exact Nat.mem_divisors.mpr
        ⟨Dvd.dvd.mul_right (dvd_trans (Nat.dvd_of_mem_divisors (hA hj)) hm) p,
          (Nat.mul_pos hn hp).ne'⟩
    · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
      exact Nat.mem_divisors.mpr ⟨by
        rw [mul_comm n p]
        exact Nat.mul_dvd_mul_left p (Nat.dvd_of_mem_divisors (hB hk)), (Nat.mul_pos hn hp).ne'⟩
  · have hd : Disjoint A (B.image (p * ·)) := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
      rcases disj with hh | hh
      · have hk' : 0 < k := Nat.pos_of_mem_divisors (hB hk)
        have le : p*k ≤ ∑ j ∈ A, j :=
          Finset.single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) hi
        exact (not_lt_of_ge ((Nat.le_mul_of_pos_right p hk').trans le)) hh
      · exact hh (dvd_trans (dvd_mul_right p k) (Nat.dvd_of_mem_divisors (hA hi)))
    rw [Finset.sum_union hd,
      Finset.sum_image (fun u _ v _ h => Nat.eq_of_mul_eq_mul_left hp h), Finset.mul_sum]

theorem finish {m s q : ℕ} (h : Covers m s) (hm : m ≤ s) (hq : 0 < q)
    (hs : q ≤ s+1) : isPractical (m*q) := by
  refine ⟨Nat.mul_pos h.1 hq, ?_⟩
  intro x hx
  have hr := Nat.mod_lt x hq
  have hd : x/q ≤ m := Nat.div_le_of_le_mul (by simpa only [mul_comm q m] using hx)
  have he := combine h h hq (dvd_refl m) (show x%q ≤ s by omega)
    (hd.trans hm) (Or.inl hr)
  rwa [Nat.mod_add_div] at he

theorem powerStep {m s p : ℕ} (h : Covers m s) (hp : 0 < p)
    (hpm : ¬p ∣ m) (hs : p ≤ s+1) (k : ℕ) :
    Covers (m*p^k) (s * ∑ i ∈ Finset.range (k+1), p^i) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    let t := s * ∑ i ∈ Finset.range (k+1), p^i
    rw [pow_succ, ← mul_assoc, Finset.sum_range_succ', pow_zero, mul_add, mul_one]
    have eq : s * (∑ i ∈ Finset.range (k+1), p^(i+1)) = p*t := by
      simp only [pow_succ', ← Finset.mul_sum, t]
      ring
    rw [eq]
    refine ⟨Nat.mul_pos ih.1 hp, ?_⟩
    intro x hx
    let y := min (x/p) t
    have py : p*y ≤ x := (Nat.mul_le_mul_left p (min_le_left _ _)).trans (Nat.mul_div_le x p)
    have hxy : x-p*y ≤ s := by
      by_cases hg : x/p ≤ t
      · rw [show y = x/p from min_eq_left hg]
        have := Nat.mod_lt x hp
        have := Nat.mod_add_div x p
        omega
      · rw [show y = t from min_eq_right (by omega)]
        omega
    have hc := combine h ih hp (dvd_mul_right _ _) hxy
      (show y ≤ t from min_le_right _ _) (Or.inr hpm)
    rwa [Nat.sub_add_cancel py] at hc

theorem dyadic {m : ℕ} (hm : ∃ a : ℕ, m = 2^a) : Covers m (2*m-1) := by
  obtain ⟨a,rfl⟩ := hm
  have h := powerStep coverOne (by decide : 0 < 2) (by decide) (by decide) a
  rw [one_mul, one_mul] at h
  have e : (∑ i ∈ Finset.range (a+1), (2:ℕ)^i) + 1 = 2*2^a := by
    clear h
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  rwa [show 2*2^a-1 = ∑ i ∈ Finset.range (a+1), (2:ℕ)^i by omega]

def cap (m f : ℕ) : ℕ := (2*m-1)*((5*f-1)/4)
theorem block {m f : ℕ} (hm : ∃ a : ℕ, m = 2^a) (hf : ∃ b : ℕ, f = 5^b)
    (h : 4 ≤ m ∨ f = 1) : Covers (m*f) (cap m f) ∧ m*f ≤ cap m f := by
  obtain ⟨a,rfl⟩ := hm
  obtain ⟨b,rfl⟩ := hf
  let m := (2:ℕ)^a
  have h0 : 0 < m := by unfold m; positivity
  have ge : m ≤ 2*m-1 := by omega
  by_cases hb : b=0
  · subst b
    simpa [cap] using And.intro (dyadic ⟨a,rfl⟩) ge
  have hm4 : 4 ≤ m := h.resolve_right (by
    intro ht
    have : 1 < 5^b := one_lt_pow₀ (by decide) hb
    omega)
  have hn : ¬(5:ℕ) ∣ m := by
    intro hd
    exact (by decide : ¬(5:ℕ) ∣ 2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow hd)
  have hs : (∑ i ∈ Finset.range (b+1), (5:ℕ)^i) = (5*5^b-1)/4 := by
    have aux (k : ℕ) : 4*(∑ i ∈ Finset.range (k+1), (5:ℕ)^i)+1 = 5*5^k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, pow_succ]
        omega
    have := aux b
    omega
  unfold cap
  rw [← hs]
  refine ⟨powerStep (dyadic ⟨a,rfl⟩) (by decide) hn (by change 5 ≤ 2*m-1+1; omega) b, ?_⟩
  exact Nat.mul_le_mul ge
    (Finset.single_le_sum (f := fun i : ℕ => (5:ℕ)^i) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega)))


def D (n : ℕ) : ℤ := 40 * n + 9

def Occurs (n : ℕ) (X : ℤ) : Prop :=
  ∃ k ∈ heptagonalIndices n, X = 10*k - 3

def Sparse (n : ℕ) : Prop := ∀ X Y : ℤ, Occurs n X → Occurs n Y → X = Y

theorem hit_block {m f n : ℕ} {X : ℤ}
    (hm : ∃ a : ℕ, m = 2^a) (hf : ∃ b : ℕ, f = 5^b) (h : 4 ≤ m ∨ f = 1)
    (hx : X % 10 = 7) (hdiv : (40*(m:ℤ)*f) ∣ D n-X^2)
    (hpos : 0 < D n-X^2)
    (hb : D n-X^2 ≤ 40 * (m:ℤ) * f * (cap m f + 1)) : Occurs n X := by
  obtain ⟨hc,hle⟩ := block hm hf h
  obtain ⟨q,hq⟩ := hdiv
  have hp : 0 < 40 * (m:ℤ) * f := by
    rw [mul_assoc]
    exact mul_pos (by decide) (by exact_mod_cast hc.1)
  have hq0 : 0 < q := pos_of_mul_pos_right (hq ▸ hpos) hp.le
  have hq1 : q ≤ cap m f + 1 := (mul_le_mul_iff_right₀ hp).mp (hq ▸ hb)
  have he : (q.toNat : ℤ) = q := by omega
  let k := (X+3)/10
  have hk : X = 10*k-3 := by unfold k; omega
  refine ⟨k, ⟨m*f*q.toNat, finish hc hle (by omega) (by omega), ?_⟩, hk⟩
  push_cast
  rw [he]
  have hid : 2*((n:ℤ)-m*f*q) = k*(5*k-3) := by
    unfold D at hq
    rw [hk] at hq
    linarith
  rw [← hid]
  omega

end Hpt

namespace Hpt
open OMA.S_oeis_a336431

structure Seed (n M : ℕ) (X q : ℤ) : Prop where
  two : ∃ a : ℕ, M = 2^a
  pos : 0 < (M:ℤ)
  root : X % 10 = 7
  missing : ∀ Y : ℤ, (Y-X)%20 = 0 → ¬Occurs n Y
  eq : D n - X^2 = 40 * (M:ℤ) * q
  odd : q % 2 = 1
  left : 2 * (M:ℤ) < q
  right : q ≤ 10 * (M:ℤ) - X
  right' : q ≤ 10 * (M:ℤ) + X

theorem seed (n : ℕ) (hn : 2 ≤ n) (hs : Sparse n) :
    ∃ (M : ℕ) (X q : ℤ), Seed n M X q := by
  classical
  have ha : ∃ z : ℤ, (z = 7 ∨ z = -3) ∧ ∀ Y : ℤ, (Y-z)%20 = 0 → ¬Occurs n Y := by
    by_cases h : ∃ Y : ℤ, (Y-7)%20 = 0 ∧ Occurs n Y
    · obtain ⟨Y,hY,ho⟩ := h
      refine ⟨-3,Or.inr rfl,?_⟩
      intro Z hZ hz
      have := hs Y Z ho hz
      omega
    · exact ⟨7, Or.inl rfl, fun Y hY ho => h ⟨Y,hY,ho⟩⟩
  obtain ⟨z,hz,hmiss⟩ := ha
  let P (m : ℕ) := (∃ a : ℕ, m = 2^a) ∧
    ∃ x v : ℤ, (x-z)%20 = 0 ∧ 0 < v ∧ D n - x^2 = 40 * (m:ℤ) * v
  have ini : P 1 := by
    refine ⟨⟨0,rfl⟩, z, (D n-z^2)/40, ?_, ?_, ?_⟩
    · simp
    · unfold D
      rcases hz with rfl | rfl <;> norm_num <;> omega
    · unfold D
      rcases hz with rfl | rfl <;> norm_num
      omega
  let M := Nat.findGreatest P (40*n+9)
  obtain ⟨hM,X,q,hX,hq,he⟩ : P M := Nat.findGreatest_spec (by omega) ini
  have hpos : 0 < (M:ℤ) := by
    obtain ⟨a,ha⟩ := hM
    rw [ha]
    positivity
  have hX' : X%10 = 7 := by rcases hz with rfl | rfl <;> omega
  have no (Y : ℤ) (hy : (Y-X)%20 = 0) : ¬Occurs n Y := hmiss Y (by omega)
  have maxi (Y r : ℤ) (hy : (Y-X)%20 = 0) (hr : 0 < r)
      (h0 : D n-Y^2 = 40 * (M:ℤ) * (2*r)) : False := by
    have h2 : P (M*2) := by
      refine ⟨?_,Y,r,by omega,hr,?_⟩
      · obtain ⟨a,ha⟩ := hM
        exact ⟨a+1,by rw [ha, pow_succ]⟩
      · push_cast
        rw [h0]
        ring
    have hle : M*2 ≤ 40*n+9 := by
      have hy2 := sq_nonneg Y
      have hpr : 0 ≤ (M:ℤ) * (r-1) := mul_nonneg hpos.le (by omega)
      unfold D at h0
      have hh : (M:ℤ)*2 ≤ 40*(n:ℤ)+9 := by nlinarith
      exact_mod_cast hh
    have : M*2 ≤ M := Nat.le_findGreatest hle h2
    omega
  have odd : q%2 = 1 := by
    by_contra h
    exact maxi X (q/2) (by omega) (by omega) (by rw [show 2*(q/2)=q by omega];exact he)
  refine ⟨M,X,q,hM,hpos,hX',no,he,odd,?_,?_,?_⟩
  · by_contra h
    apply no X (by simp)
    apply hit_block hM (show ∃ b : ℕ, 1=5^b from ⟨0,rfl⟩) (Or.inr rfl) hX'
    · exact ⟨q, by simpa using he⟩
    · rw [he]
      positivity
    · rw [he]
      have hcap : cap M 1 = 2*M-1 := by simp [cap]
      rw [hcap]
      simp only [Nat.cast_one, mul_one]
      exact mul_le_mul_of_nonneg_left (by omega) (by positivity)
  · by_contra h
    have hd := show 2*((q+X-10*(M:ℤ))/2) = q+X-10*(M:ℤ) by omega
    have hw : 0 < ((q+X-10*(M:ℤ))/2) := by omega
    apply maxi (X-20*M) ((q+X-10*(M:ℤ))/2) (by omega) hw
    rw [hd]
    linarith
  · by_contra h
    have hd := show 2*((q-X-10*(M:ℤ))/2) = q-X-10*(M:ℤ) by omega
    have hw : 0 < ((q-X-10*(M:ℤ))/2) := by omega
    apply maxi (X+20*M) ((q-X-10*(M:ℤ))/2) (by omega) hw
    rw [hd]
    linarith

end Hpt

namespace Hpt
open OMA.S_oeis_a336431

-- P and V are the endpoints of the interval of shifts which leave a
-- positive remainder, after translating by 20 M.  T scales only the
-- unbounded case.  For a shift u the remainder times 40 is
-- T^2 * (P-u) * (u-V).
structure Frame (n M T : ℕ) (X q : ℤ) (P V : ℝ) : Prop where
  seed : Seed n (M*T) X q
  scale : ∃ t : ℕ, T=2^t
  add : (T:ℝ)*(P+V) = 40*(M:ℝ)*T - 2*X
  base : (T:ℝ)*(P-20*M)*(20*M-V) = 40*(M:ℝ)*q
  Ppos : 20*(M:ℝ) < P
  Vpos : V < 20*(M:ℝ)
  Pmax : P ≤ 40*(M:ℝ)
  Vmin : 0 ≤ V
  extra : 80*(M:ℝ)^2 < (P-20*M)*(20*M-V)

theorem frame {n M T : ℕ} {X q : ℤ} (h : Seed n (M*T) X q)
    (ht : ∃ t : ℕ, T=2^t) : ∃ P V : ℝ, Frame n M T X q P V := by
  have hp := h.pos
  have hm : 0 < (M:ℝ) := by
    have : 0 < M := Nat.pos_of_mul_pos_right (by exact_mod_cast hp : 0 < M*T)
    positivity
  have ht0 : 0 < (T:ℝ) := by
    obtain ⟨t,rfl⟩ := ht
    positivity
  have hq : 2*(M:ℝ)*T < q := by
    have h' := h.left
    rw [Nat.cast_mul, ← mul_assoc] at h'
    exact_mod_cast h'
  have hmt : 0 < (M:ℝ)*T := by positivity
  have hq0 : 0 < (q:ℝ) := by linarith
  have he : (D n:ℝ) - (X:ℝ)^2 = 40*(M:ℝ)*T*q := by
    have h' := h.eq
    rw [Nat.cast_mul, ← mul_assoc] at h'
    exact_mod_cast h'
  let r := Real.sqrt (D n)
  have hr : r^2 = (D n:ℝ) := Real.sq_sqrt (by unfold D; positivity)
  have hpos : 0 ≤ r := Real.sqrt_nonneg _
  have g : (X:ℝ)^2 < r^2 := by rw [hr]; linarith [show 0 < 40*(M:ℝ)*T*q by positivity]
  have hrx : |(X:ℝ)| < r := by nlinarith [sq_abs (X:ℝ), abs_nonneg (X:ℝ)]
  obtain ⟨hleft,hright⟩ := abs_lt.mp hrx
  have b1 : r ≤ 20*(M:ℝ)*T + X := by
    have h' : (q:ℝ) ≤ 10*(M:ℝ)*T+X := by
      have hh := h.right'
      rw [Nat.cast_mul, ← mul_assoc] at hh
      exact_mod_cast hh
    have hh := mul_le_mul_of_nonneg_left h' (show 0 ≤ 40*(M:ℝ)*T by positivity)
    have h0 := show 0 < 20*(M:ℝ)*T + X by linarith
    nlinarith
  have b2 : r ≤ 20*(M:ℝ)*T - X := by
    have h' : (q:ℝ) ≤ 10*(M:ℝ)*T-X := by
      have hh := h.right
      rw [Nat.cast_mul, ← mul_assoc] at hh
      exact_mod_cast hh
    have hh := mul_le_mul_of_nonneg_left h' (show 0 ≤ 40*(M:ℝ)*T by positivity)
    have h0 := show 0 < 20*(M:ℝ)*T - X by linarith
    nlinarith
  have hh : (T:ℝ) * ((r-X)/T) * ((r+X)/T) = 40*(M:ℝ)*q := by
    field_simp
    linarith
  refine ⟨20*M+(r-X)/T, 20*M-(r+X)/T,h,ht,?_,?_,?_,?_,?_,?_,?_⟩
  · field_simp
    ring
  · simpa only [add_sub_cancel_left, sub_sub_cancel] using hh
  · exact lt_add_of_pos_right _ (div_pos (by linarith) ht0)
  · exact sub_lt_self _ (div_pos (by linarith) ht0)
  · rw [← le_sub_iff_add_le', div_le_iff₀ ht0]
    linarith
  · rw [sub_nonneg, div_le_iff₀ ht0]
    linarith
  · rw [add_sub_cancel_left, sub_sub_cancel]
    apply (mul_lt_mul_iff_right₀ ht0).mp
    rw [mul_assoc] at hh
    rw [hh]
    nlinarith [mul_lt_mul_of_pos_left hq hm]

def turn (M T : ℕ) (X : ℤ) (u : ℕ) : ℤ := X + T*((u:ℤ)-20*M)

theorem frame_eq {n M T : ℕ} {X q : ℤ} {P V : ℝ} (h : Frame n M T X q P V) (u : ℕ) :
    (↑(D n - turn M T X u ^ 2) : ℝ) = (T:ℝ)^2*(P-u)*(u-V) := by
  have e : (D n:ℝ)-(X:ℝ)^2 = 40*(M:ℝ)*T*q := by
    have he := h.seed.eq
    rw [Nat.cast_mul, ← mul_assoc] at he
    exact_mod_cast he
  unfold turn
  push_cast
  linear_combination e - (T:ℝ) * h.base - ((u:ℝ)-20*M)*T*h.add

theorem capacity_grows {k f T : ℕ} (hk : 0 < k) (hf : 0 < f) (ht : 0 < T) :
    T*(cap k f+1) ≤ cap (k*T) f+1 := by
  let c := (5*f-1)/4
  have h : 1 ≤ c := by unfold c; omega
  have ht' := Nat.mul_pos hk ht
  change T*((2*k-1)*c+1) ≤ (2*(k*T)-1)*c+1
  have h1 : (2*k-1)*c+c = 2*k*c := by
    rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
  have h2 : (2*(k*T)-1)*c+c = 2*(k*T)*c := by
    rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
  nlinarith [congrArg (T*·) h1, Nat.mul_le_mul_left (T-1) h]

def width (k f : ℕ) : ℕ := 40*k*f*(cap k f+1)

theorem good {n M T k f u : ℕ} {X q : ℤ} {P V : ℝ} (h : Frame n M T X q P V)
    (hk : ∃ a : ℕ, k=2^a) (hf : ∃ b : ℕ, f=5^b) (h4 : 4 ≤ k ∨ f=1)
    {W : ℤ} (hs : W % 10 = 7) (hs' : W^2 = turn M T X u ^ 2)
    (hd : (40*(k:ℤ)*T*f) ∣ D n - turn M T X u ^ 2)
    (hl : (u:ℝ) < P) (hr : V < (u:ℝ))
    (hw : (P-u)*(u-V) ≤ width k f) : Occurs n W := by
  obtain ⟨a,rfl⟩ := hk
  obtain ⟨b,rfl⟩ := hf
  obtain ⟨t,rfl⟩ := h.scale
  have hs2 : ∃ j : ℕ, (2:ℕ)^a*2^t = 2^j := ⟨a+t, (pow_add _ _ _).symm⟩
  apply hit_block hs2 ⟨b,rfl⟩ _ hs <;> try rw [hs']
  · rw [Nat.cast_mul]
    simpa only [mul_assoc] using hd
  · suffices 0 < (↑(D n - turn M (2^t) X u ^ 2):ℝ) by exact_mod_cast this
    rw [frame_eq h]
    exact mul_pos (mul_pos (by positivity) (sub_pos.mpr hl)) (sub_pos.mpr hr)
  · let k := (2:ℕ)^a
    let T := (2:ℕ)^t
    let f := (5:ℕ)^b
    have hc : T*(cap k f+1) ≤ cap (k*T) f+1 :=
      capacity_grows (by unfold k; positivity) (by unfold f; positivity) (by unfold T; positivity)
    have h1 : (T:ℝ)^2*((P-u)*(u-V)) ≤ ↑(40*(k*T)*f*(cap (k*T) f+1)) := by
      calc
        _ ≤ (T:ℝ)^2*(width k f : ℝ) := mul_le_mul_of_nonneg_left hw (sq_nonneg _)
        _ = ↑(40*(k*T)*f*(T*(cap k f+1))) := by unfold width; push_cast; ring
        _ ≤ _ := by exact_mod_cast Nat.mul_le_mul_left (40*(k*T)*f) hc
    rw [← mul_assoc, ← frame_eq h] at h1
    exact_mod_cast h1
  · exact h4.imp_left (fun h => h.trans (Nat.le_mul_of_pos_right _ (by positivity)))

end Hpt

namespace Hpt
open OMA.S_oeis_a336431

-- u represents a root of the discriminant modulo 80 k f T.
-- The two choices of sign distinguish the two parities of the index.
structure Root (n M T : ℕ) (X : ℤ) (neg : Bool) (k f u : ℕ) : Prop where
  sign : if neg then turn M T X u % 10 = 3 else u%20 = 0
  dvd : 80*(k:ℤ)*T*f ∣ D n - turn M T X u ^ 2
  four : u%4=0

theorem initL {n M T : ℕ} {X q : ℤ} (h : Seed n (M*T) X q) :
    Root n M T X false M 1 0 := by
  refine ⟨by simp, ?_, by decide⟩
  have he := h.eq
  have hx := h.root
  have ho := h.odd
  let L : ℤ := M*T
  have hh : q + X - 10*L = 2*((q + X - 10*L)/2) := by omega
  rw [Nat.cast_mul] at he
  refine ⟨(q+X-10*L)/2,?_⟩
  unfold turn
  push_cast
  unfold L at *
  linear_combination he + 40*M*T*hh

theorem initR {n M : ℕ} {X q : ℤ} (h : Seed n (M*1) X q)
    (c : ℕ) (hc : 1 ≤ c ∧ c ≤ 4) (h5 : (c*M)%5=2) :
    Root n M 1 X true M 1 (8*M*c) := by
  have he := h.eq
  rw [Nat.mul_one] at he
  have hx := h.root
  have ho := h.odd
  obtain ⟨hc1,hc2⟩ := hc
  refine ⟨?_, ?_, by rw [mul_assoc];omega⟩
  · simp only [if_true, turn, Nat.cast_one, one_mul]
    push_cast
    interval_cases c <;> norm_num at h5 ⊢ <;> omega
  · let z := 2*(c:ℤ)-5
    let d := 5*q-z*X-2*M*z^2
    have hh : d=10*(d/10) := by
      unfold d z
      interval_cases c <;> norm_num at h5 ⊢ <;> omega
    refine ⟨d/10,?_⟩
    unfold turn
    push_cast
    unfold d z at *
    linear_combination he+8*M*hh

theorem Root.move {n M T k f u v : ℕ} {X : ℤ} {neg : Bool}
    (h : Root n M T X neg k f u) (j : ℤ) (e : (v:ℤ) = u + 40*(k:ℤ)*f*j) :
    Root n M T X neg k f v := by
  have eq : turn M T X v = turn M T X u + 40*k*T*f*j := by
    unfold turn
    rw [e]
    ring
  obtain ⟨hs,hd,h4⟩ := h
  have e1 : (v:ℤ) = u + 40*((k:ℤ)*f*j) := by rw [e]; ring
  refine ⟨?_,?_,by omega⟩
  · cases neg
    · simp only [Bool.false_eq_true,if_false] at hs ⊢
      omega
    · simp only [if_true] at hs ⊢
      rw [eq,show 40*(k:ℤ)*T*f*j=40*((k:ℤ)*T*f*j) by ring]
      omega
  · obtain ⟨c,hc⟩ := hd
    refine ⟨c-j*turn M T X u-20*k*T*f*j^2,?_⟩
    rw [eq]
    linear_combination hc

def period (k f : ℕ) := 40*k*f
def liftAt (k f u j : ℕ) := (u+period k f*j)%period k (5*f)

theorem Root.lift {n M T k f u w : ℕ} {X q : ℤ} {neg : Bool}
    (h : Root n M T X neg k f u) (hX : Seed n (M*T) X q)
    (hw : w ∣ k) : ∃ j : ℕ, j<5 ∧ Root n M T X neg w (5*f) (liftAt w f u j) := by
  have hdiv : 80*(w:ℤ)*T*f ∣ D n - turn M T X u ^ 2 :=
    dvd_trans (mul_dvd_mul_right (mul_dvd_mul_right (mul_dvd_mul_left _
      (show (w:ℤ) ∣ k by exact_mod_cast hw)) _) _) h.dvd
  obtain ⟨c,hc⟩ := hdiv
  have hs : turn M T X u % 5 = 2 ∨ turn M T X u % 5 = 3 := by
    have h0 := h.sign
    cases neg
    · simp only [Bool.false_eq_true,if_false] at h0
      have hx := hX.root
      have hh : (20:ℤ) ∣ (u:ℤ)-20*M := by omega
      obtain ⟨v,hv⟩ := hh
      unfold turn
      rw [hv, show (T:ℤ)*(20*v)=20*(T*v) by ring]
      omega
    · simp only [if_true] at h0
      omega
  obtain ⟨j,hj,hsub⟩ : ∃ j : ℕ, j<5 ∧ (5:ℤ) ∣ c-j*turn M T X u := by
    rcases hs with hs | hs
    · refine ⟨((3*c)%5).toNat, by omega, ?_⟩
      have hres : turn M T X u = 2+5*(turn M T X u /5) := by omega
      rw [hres,mul_add,mul_left_comm _ (5:ℤ),← sub_sub]
      exact dvd_sub (by omega) (dvd_mul_right _ _)
    · refine ⟨((2*c)%5).toNat, by omega, ?_⟩
      have hres : turn M T X u = 3+5*(turn M T X u /5) := by omega
      rw [hres,mul_add,mul_left_comm _ (5:ℤ),← sub_sub]
      exact dvd_sub (by omega) (dvd_mul_right _ _)
  let v := u+period w f*j
  have hv : (v:ℤ) = u + 40*((w:ℤ)*f*j) := by unfold v period; push_cast; ring
  have hy : turn M T X v = turn M T X u + 40*((w:ℤ)*T*f*j) := by
    unfold turn
    rw [hv]
    ring
  have hs' := h.sign
  have h4 := h.four
  have r : Root n M T X neg w (5*f) v := by
    refine ⟨?_,?_,by omega⟩
    · cases neg
      · simp only [Bool.false_eq_true,if_false] at hs' ⊢
        omega
      · simp only [if_true] at hs' ⊢
        rw [hy]
        omega
    · obtain ⟨b,hb⟩ := hsub
      refine ⟨b-4*w*T*f*(j:ℤ)^2,?_⟩
      rw [hy]
      push_cast
      linear_combination hc + 80*w*T*f*hb
  refine ⟨j,hj,r.move (-(v/period w (5*f):ℕ):ℤ) ?_⟩
  change ((v%period w (5*f):ℕ):ℤ) = _
  have e := congrArg (fun x : ℕ => (x:ℤ)) (Nat.mod_add_div v (period w (5*f)))
  rw [Nat.cast_add,Nat.cast_mul] at e
  have e2 : (period w (5*f):ℤ) = 40*(w:ℤ)*(5*f) := by unfold period; push_cast; ring
  rw [e2] at e
  push_cast at e ⊢
  linarith

end Hpt

namespace Hpt
open OMA.S_oeis_a336431

def slot (k f z d : ℕ) := (z + 5*k*f*d) % (40*k*f)
def offer (k f divisor : ℕ) :=
  if 0 < 2*k/divisor ∧ (4 ≤ 2*k/divisor ∨ f=1) then width (2*k/divisor) f else 0

def Mark (n M T : ℕ) (X : ℤ) (neg : Bool) (u : ℕ) : Prop :=
  if neg then Occurs n (-turn M T X u) else False

theorem Root.offer {n M T k f z d e : ℕ} {X q : ℤ} {P V : ℝ} {neg : Bool}
    (h : Root n M T X neg k f z) (hf : Frame n M T X q P V)
    (hk : ∃ a : ℕ, k=2^a) (hf5 : ∃ b : ℕ, f=5^b)
    (he : ∃ c : ℕ, e=2^c) (hd : 8 ∣ d*e)
    (hl : (slot k f z d:ℝ) < P) (hr : V < slot k f z d)
    (hw : (P-slot k f z d)*(slot k f z d-V) ≤ offer k f e) :
    Mark n M T X neg (slot k f z d) := by
  unfold Hpt.offer at hw
  split at hw
  case isFalse =>
    simp only [Nat.cast_zero] at hw
    exact False.elim ((not_lt_of_ge hw) (mul_pos (sub_pos.mpr hl) (sub_pos.mpr hr)))
  rename_i hsize
  let w := 2*k/e
  obtain ⟨hw0,h4⟩ := hsize
  have he' : e ∣ 2*k := by
    obtain ⟨a,rfl⟩ := hk
    obtain ⟨c,rfl⟩ := he
    rw [← pow_succ'] at hw0 ⊢
    have hc : c ≤ a+1 := by
      by_contra h'
      have hlt : 2^(a+1) < (2:ℕ)^c := Nat.pow_lt_pow_right (by decide) (by omega)
      rw [Nat.div_eq_of_lt hlt] at hw0
      omega
    exact pow_dvd_pow _ hc
  have hpow : ∃ a : ℕ, w=2^a := by
    unfold w
    obtain ⟨a,rfl⟩ := hk
    obtain ⟨c,rfl⟩ := he
    rw [← pow_succ'] at hw0 ⊢
    have hc : c ≤ a+1 := by
      by_contra h'
      have hlt : 2^(a+1) < (2:ℕ)^c := Nat.pow_lt_pow_right (by decide) (by omega)
      rw [Nat.div_eq_of_lt hlt] at hw0
      omega
    exact ⟨a+1-c,Nat.pow_div hc (by decide)⟩
  have heq : w*e = 2*k := Nat.div_mul_cancel he'
  have heq' : (w:ℤ)*e = 2*k := by exact_mod_cast heq
  let u := slot k f z d
  have hdiff : ∃ j : ℤ, (u:ℤ) = z + 20*w*f*j := by
    obtain ⟨i,hi⟩ := hd
    have hi' : (d:ℤ)*e = 8*i := by exact_mod_cast hi
    let j := (z+5*k*f*d)/(40*k*f)
    refine ⟨(i:ℤ)-e*j,?_⟩
    have he0 : u+40*k*f*j=z+5*k*f*d := Nat.mod_add_div _ _
    have he1 : (u:ℤ)+40*k*f*j=z+5*k*f*d := by exact_mod_cast he0
    apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
    linear_combination 2*he1 + 40*f*j*heq' - 5*f*d*heq' + 5*f*w*hi'
  obtain ⟨j,hj⟩ := hdiff
  have hy : turn M T X u = turn M T X z + 20*((w:ℤ)*T*f*j) := by
    unfold turn
    rw [hj]
    ring
  have hdiv : 40*(w:ℤ)*T*f ∣ D n-turn M T X u ^2 := by
    have hdiv0 : 40*(w:ℤ)*T*f ∣ D n-turn M T X z ^2 := by
      obtain ⟨i,hi⟩ := h.dvd
      refine ⟨e*i,?_⟩
      linear_combination hi - 40*T*f*i*heq'
    obtain ⟨c,hc⟩ := hdiv0
    refine ⟨c-j*turn M T X z-10*w*T*f*j^2,?_⟩
    rw [hy]
    linear_combination hc
  have hs := h.sign
  cases neg
  · simp only [Bool.false_eq_true,if_false] at hs
    have hx := hf.seed.root
    have hz : (20:ℤ) ∣ (z:ℤ)-20*M := by omega
    obtain ⟨i,hi⟩ := hz
    have hy' : turn M T X u = X + 20*((T:ℤ)*i + w*T*f*j) := by
      rw [hy]
      unfold turn
      rw [hi]
      ring
    exact False.elim (hf.seed.missing (turn M T X u) (by omega)
      (good hf hpow hf5 h4 (by omega) rfl hdiv hl hr hw))
  · simp only [if_true] at hs
    exact good hf hpow hf5 h4 (W := -turn M T X u) (by omega) (by ring) hdiv hl hr hw

end Hpt

namespace Hpt

-- A box records l < P ≤ a and b ≤ V < h.  Every missed band inside
-- it adds a lower bound (P-u)(u-V)>c, monotone in both outward
-- directions.  When an endpoint changes only the opposite wall needs
-- to be recomputed.
abbrev Walls := List (ℕ × ℕ)

def safe (P V : ℝ) (u c : ℕ) : Prop :=
  (u:ℝ) < P ∧ V < u ∧ (c:ℝ) < (P-u)*(u-V)

structure Box (P V : ℝ) (a b l h : ℕ) (L : Walls) : Prop where
  pl : (l:ℝ)<P
  pa : P≤a
  vb : (b:ℝ)≤V
  vh : V<h
  walls : ∀ t ∈ L, safe P V t.1 t.2

def pbound (b u c : ℕ) := Nat.add u (Nat.div c (Nat.sub u b))
def vbound (a u c : ℕ) := Nat.sub u (Nat.div c (Nat.sub a u))

theorem safe.p {P V : ℝ} {a b u c : ℕ} (hs : safe P V u c)
    (hb : (b:ℝ) ≤ V) (ha : P ≤ a) : (pbound b u c:ℝ) < P ∧ V < vbound a u c := by
  obtain ⟨hl,hr,hw⟩ := hs
  have h1 : b < u := by exact_mod_cast hb.trans_lt hr
  have h2 : u < a := by exact_mod_cast hl.trans_le ha
  have g : ((c/(u-b):ℕ):ℝ)*((u:ℝ)-b) ≤ c := by
    rw [← Nat.cast_sub h1.le,← Nat.cast_mul]
    exact_mod_cast Nat.div_mul_le_self c (u-b)
  have f : ((a:ℝ)-u)*((c/(a-u):ℕ):ℝ) ≤ c := by
    rw [← Nat.cast_sub h2.le,← Nat.cast_mul]
    exact_mod_cast Nat.mul_div_le c (a-u)
  have g' := mul_le_mul_of_nonneg_left (sub_le_sub_left hb (u:ℝ)) (sub_pos.mpr hl).le
  have f' := mul_le_mul_of_nonneg_right (sub_le_sub_right ha (u:ℝ)) (sub_pos.mpr hr).le
  have hp := (mul_lt_mul_iff_left₀ (show 0 < (u:ℝ)-b by exact sub_pos.mpr (hb.trans_lt hr))).mp
    (g.trans_lt (hw.trans_le g'))
  have hv := (mul_lt_mul_iff_right₀ (show 0 < (a:ℝ)-u by exact sub_pos.mpr (hl.trans_le ha))).mp
    (f.trans_lt (hw.trans_le f'))
  constructor
  · change ((u+c/(u-b):ℕ):ℝ) < P
    rw [Nat.cast_add]
    linarith
  · change V < ((u-c/(a-u):ℕ):ℝ)
    have hle : c/(a-u) ≤ u := by
      have : ((c/(a-u):ℕ):ℝ) ≤ u := by linarith [Nat.cast_nonneg (α:=ℝ) b]
      exact_mod_cast this
    rw [Nat.cast_sub hle]
    linarith

def newP (b : ℕ) : Walls → ℕ → ℕ
  | [], l => l
  | (u,c)::w, l => newP b w (Nat.max l (pbound b u c))

def newV (a : ℕ) : Walls → ℕ → ℕ
  | [], h => h
  | (u,c)::w, h => newV a w (Nat.min h (vbound a u c))

theorem newP_lt {P V : ℝ} {a b l : ℕ} {L : Walls}
    (hl : (l:ℝ) < P) (ha : P ≤ a) (hb : (b:ℝ) ≤ V)
    (hs : ∀ t ∈ L, safe P V t.1 t.2) : (newP b L l:ℝ) < P := by
  induction L generalizing l with
  | nil => exact hl
  | cons t w ih =>
    obtain ⟨u,c⟩ := t
    have e : safe P V u c := hs (u,c) (by simp)
    apply ih
    · change (((max l (pbound b u c)):ℕ):ℝ) < P
      rw [Nat.cast_max]
      exact max_lt hl (e.p hb ha).1
    · exact fun t ht => hs t (List.mem_cons_of_mem _ ht)

theorem lt_newV {P V : ℝ} {a b h : ℕ} {L : Walls}
    (hh : V < h) (ha : P ≤ a) (hb : (b:ℝ) ≤ V)
    (hs : ∀ t ∈ L, safe P V t.1 t.2) : V < newV a L h := by
  induction L generalizing h with
  | nil => exact hh
  | cons t w ih =>
    obtain ⟨u,c⟩ := t
    have e : safe P V u c := hs (u,c) (by simp)
    apply ih
    · change V < (((min h (vbound a u c)):ℕ):ℝ)
      rw [Nat.cast_min]
      exact lt_min hh (e.p hb ha).2
    · exact fun t ht => hs t (List.mem_cons_of_mem _ ht)

abbrev Continue := ℕ → ℕ → ℕ → ℕ → Walls → Bool

def upperArea (a b u : ℕ) := Nat.mul (Nat.sub a u) (Nat.sub u b)

def cut (u c : ℕ) (next : Continue) (a b l h : ℕ) (L : Walls) : Bool :=
  if Nat.ble a u || Nat.ble u b || Nat.ble c (upperArea l h u) then next a b l h L
  else
    (Nat.ble u l ||
      let h' := newV u L h
      Nat.ble h' b || next u b l h' L) &&
    (Nat.ble h u ||
      let l' := newP u L l
      Nat.ble a l' || next a u l' h L) &&
    (Nat.ble (upperArea a b u) c ||
      next a b (Nat.max l (pbound b u c)) (Nat.min h (vbound a u c)) ((u,c)::L))

theorem area_ge {P V : ℝ} {a b u : ℕ}
    (hl : (u:ℝ)<P) (hr : V<u) (ha : P≤a) (hb : (b:ℝ)≤V) :
    (P-u)*(u-V) ≤ upperArea a b u := by
  have eu : u ≤ a := by exact_mod_cast hl.le.trans ha
  have eb : b ≤ u := by exact_mod_cast hb.trans hr.le
  change _ ≤ (((a-u)*(u-b):ℕ):ℝ)
  rw [Nat.cast_mul,Nat.cast_sub eu,Nat.cast_sub eb]
  exact mul_le_mul (sub_le_sub_right ha _) (sub_le_sub_left hb _)
    (sub_pos.mpr hr).le (sub_nonneg.mpr (hl.le.trans ha))

def Forbids (P V : ℝ) (u c : ℕ) : Prop :=
  (u:ℝ) < P → V < u → (P-u)*(u-V) ≤ c → False

def Refutes (P V : ℝ) (next : Continue) : Prop :=
  ∀ a b l h L, Box P V a b l h L → next a b l h L = true → False

theorem cut_ok {P V : ℝ} {u c : ℕ} {next : Continue}
    (forbid : Forbids P V u c) (ih : Refutes P V next) : Refutes P V (cut u c next) := by
  intro a b l h L box chk
  unfold cut at chk
  split at chk
  · exact ih _ _ _ _ _ box chk
  obtain ⟨hl,ha,hb,hh,hs⟩ := box
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at chk
  obtain ⟨⟨c1,c2⟩,c3⟩ := chk
  by_cases hp : P ≤ (u:ℝ)
  · have hv := lt_newV hh hp hb hs
    have h1 : l < u := by exact_mod_cast hl.trans_le hp
    have h2 : b < newV u L h := by exact_mod_cast hb.trans_lt hv
    exact ih _ _ _ _ _ ⟨hl,hp,hb,hv,hs⟩ ((c1.resolve_left h1.not_ge).resolve_left h2.not_ge)
  by_cases hv : (u:ℝ) ≤ V
  · have hw := newP_lt hl ha hv hs
    have h1 : u < h := by exact_mod_cast hv.trans_lt hh
    have h2 : newP u L l < a := by exact_mod_cast hw.trans_le ha
    exact ih _ _ _ _ _ ⟨hw,ha,hv,hh,hs⟩ ((c2.resolve_left h1.not_ge).resolve_left h2.not_ge)
  have hpl := lt_of_not_ge hp
  have hvr := lt_of_not_ge hv
  have hex : safe P V u c := ⟨hpl,hvr,lt_of_not_ge (forbid hpl hvr)⟩
  have hgt : c < upperArea a b u := by
    exact_mod_cast hex.2.2.trans_le (area_ge hpl hvr ha hb)
  refine ih _ _ _ _ _ ⟨?_,ha,hb,?_,?_⟩ (c3.resolve_left hgt.not_ge)
  · change (((max l (pbound b u c)):ℕ):ℝ) < P
    rw [Nat.cast_max]
    exact max_lt hl (hex.p hb ha).1
  · change V < (((min h (vbound a u c)):ℕ):ℝ)
    rw [Nat.cast_min]
    exact lt_min hh (hex.p hb ha).2
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hex
    · exact hs t ht

end Hpt

namespace Hpt

def five (g : ℕ → Bool) : Bool := g 0 && g 1 && g 2 && g 3 && g 4

def scan (k f z : ℕ) (next : Continue) : Continue :=
  cut (slot k f z 0) (offer k f 1) (
  cut (slot k f z 4) (offer k f 2) (
  cut (slot k f z 2) (offer k f 4) (
  cut (slot k f z 6) (offer k f 4) (
  cut (slot k f z 1) (offer k f 8) (
  cut (slot k f z 3) (offer k f 8) (
  cut (slot k f z 5) (offer k f 8) (
  cut (slot k f z 7) (offer k f 8) (
  next))))))))

-- The opposite parity can hit at most once.
def visit (a b l h u c : ℕ) (next : ℕ → Bool) (x : ℕ) : Bool :=
  if Nat.ble h u && Nat.ble u l && Nat.ble (upperArea a b u) c then
    if Nat.beq x 0 then next u else !(Nat.beq x u) || next x
  else next x

def loop (a b l h k f z : ℕ) (next : ℕ → Bool) : ℕ → Bool :=
  visit a b l h (slot k f z 0) (offer k f 1) (
  visit a b l h (slot k f z 4) (offer k f 2) (
  visit a b l h (slot k f z 2) (offer k f 4) (
  visit a b l h (slot k f z 6) (offer k f 4) (
  visit a b l h (slot k f z 1) (offer k f 8) (
  visit a b l h (slot k f z 3) (offer k f 8) (
  visit a b l h (slot k f z 5) (offer k f 8) (
  visit a b l h (slot k f z 7) (offer k f 8) (
  next))))))))

-- For an aligned pair of roots the first coordinate, X + 20M, is
-- fixed modulo 10f.  Return the first possible lattice point.
def zres (M f r s : ℕ) : ℕ :=
  Nat.sub (Nat.add (Nat.mul 40 M) (Nat.mul (Nat.mul 5 f) (Nat.add (Nat.mul 16 M) 1)))
    (Nat.div (Nat.add r s) 2)

def zmin (M a h : ℕ) : ℕ :=
  Nat.add (Nat.div (Nat.sub (Nat.sub (Nat.mul 80 M) a) h) 2) 1

def classStart (period residue v : ℕ) : ℕ :=
  Nat.add v (Nat.mod (Nat.sub (Nat.add residue (Nat.mul v period)) v) period)

def zstart (M f r s a h : ℕ) : ℕ :=
  classStart (Nat.mul 10 f) (zres M f r s) (zmin M a h)

def zbad (M f r s a b l h : ℕ) : Bool :=
  Nat.ble (Nat.mul 80 M) (Nat.add (Nat.add (Nat.mul 2 (zstart M f r s a h)) l) b)

abbrev Terminal := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool

def right (term : Terminal) (M a b l h r : ℕ) :
    List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], k,f,s,x =>
    zbad M f r s a b l h ||
      loop a b l h k f s (fun _ => term a b l h f r s) x
  | w::ws,k,f,s,x =>
    (Nat.ble M (Nat.mul 40 f) && zbad M f r s a b l h) ||
      loop a b l h k f s (fun y =>
        five (fun j => right term M a b l h r ws w (Nat.mul 5 f) (liftAt w f s j) y)) x

def left (endrun : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) :
    List ℕ → ℕ → ℕ → ℕ → Continue
  | [], k,f,r => scan k f r (fun a b l h _ => endrun r a b l h)
  | w::ws,k,f,r =>
    scan k f r (fun a b l h L =>
      five (fun j => left endrun ws w (Nat.mul 5 f) (liftAt w f r j) a b l h L))

def init (M : ℕ) (check : Continue) :=
  check (40*M) 0 (24*M) (16*M) [(20*M,80*M*M)]

def test (term : Terminal) (M c : ℕ) (ws : List ℕ) : Bool :=
  init M (left (fun r a b l h => right term M a b l h r ws M 1 (8*M*c) 0) ws M 1 0)

def forever (M : ℕ) (ws : List ℕ) : Bool :=
  init M (left (fun _ _ _ _ _ => false) ws M 1 0)

end Hpt

namespace Hpt

theorem scan_ok {n M T k f z : ℕ} {X q : ℤ} {P V : ℝ} {next : Continue}
    (h : Root n M T X false k f z) (hf : Frame n M T X q P V)
    (hk : ∃ a : ℕ, k=2^a) (hf5 : ∃ b : ℕ, f=5^b)
    (ih : Refutes P V next) : Refutes P V (scan k f z next) := by
  unfold scan
  apply cut_ok (u:=slot k f z 0) (c:=offer k f 1) (h.offer hf hk hf5 ⟨0,rfl⟩ (by decide))
  apply cut_ok (u:=slot k f z 4) (c:=offer k f 2) (h.offer hf hk hf5 ⟨1,rfl⟩ (by decide))
  apply cut_ok (u:=slot k f z 2) (c:=offer k f 4) (h.offer hf hk hf5 ⟨2,rfl⟩ (by decide))
  apply cut_ok (u:=slot k f z 6) (c:=offer k f 4) (h.offer hf hk hf5 ⟨2,rfl⟩ (by decide))
  apply cut_ok (u:=slot k f z 1) (c:=offer k f 8) (h.offer hf hk hf5 ⟨3,rfl⟩ (by decide))
  apply cut_ok (u:=slot k f z 3) (c:=offer k f 8) (h.offer hf hk hf5 ⟨3,rfl⟩ (by decide))
  apply cut_ok (u:=slot k f z 5) (c:=offer k f 8) (h.offer hf hk hf5 ⟨3,rfl⟩ (by decide))
  apply cut_ok (u:=slot k f z 7) (c:=offer k f 8) (h.offer hf hk hf5 ⟨3,rfl⟩ (by decide))
  exact ih

def Seen (n M T : ℕ) (X : ℤ) (x : ℕ) : Prop :=
  x = 0 ∨ Occurs n (-turn M T X x)

def Prevent (n M T : ℕ) (X : ℤ) (next : ℕ → Bool) : Prop :=
  ∀ x, Seen n M T X x → next x = true → False

theorem visit_ok {n M T a b l h u c : ℕ} {X : ℤ} {P V : ℝ}
    {L : Walls} {next : ℕ → Bool}
    (hT : 0 < T) (hs : Sparse n) (box : Box P V a b l h L)
    (hit : (u:ℝ) < P → V < u → (P-u)*(u-V) ≤ c → Mark n M T X true u)
    (ih : Prevent n M T X next) : Prevent n M T X (visit a b l h u c next) := by
  intro x hx check
  unfold visit at check
  split at check
  case isFalse => exact ih _ hx check
  rename_i hw
  simp only [Bool.and_eq_true,Nat.ble_eq] at hw
  obtain ⟨⟨h1,h2⟩,h3⟩ := hw
  have hp := (show (u:ℝ) ≤ l by exact_mod_cast h2).trans_lt box.pl
  have hv := box.vh.trans_le (show (h:ℝ) ≤ u by exact_mod_cast h1)
  have ho : Occurs n (-turn M T X u) :=
    hit hp hv ((area_ge hp hv box.pa box.vb).trans (by exact_mod_cast h3))
  split at check
  · exact ih _ (Or.inr ho) check
  rename_i hne
  have hn : x ≠ 0 := by intro he; simp [he] at hne
  have e := hs _ _ (hx.resolve_left hn) ho
  have ht : (T:ℤ) ≠ 0 := by omega
  unfold turn at e
  have hu : (x:ℤ)-20*M=(u:ℤ)-20*M :=
    mul_left_cancel₀ ht (add_left_cancel (neg_injective e))
  have eq : x=u := by omega
  subst u
  exact ih _ hx (by simpa using check)

theorem loop_ok {n M T k f z a b l h : ℕ} {X q : ℤ} {P V : ℝ}
    {L : Walls} {next : ℕ → Bool}
    (hroot : Root n M T X true k f z) (hf : Frame n M T X q P V)
    (hk : ∃ j : ℕ, k=2^j) (hf5 : ∃ i : ℕ, f=5^i)
    (hs : Sparse n) (box : Box P V a b l h L)
    (ih : Prevent n M T X next) : Prevent n M T X (loop a b l h k f z next) := by
  have hT : 0 < T := by obtain ⟨t,rfl⟩ := hf.scale; positivity
  unfold loop
  apply visit_ok (u:=slot k f z 0) (c:=offer k f 1) hT hs box (hroot.offer hf hk hf5 ⟨0,rfl⟩ (by decide))
  apply visit_ok (u:=slot k f z 4) (c:=offer k f 2) hT hs box (hroot.offer hf hk hf5 ⟨1,rfl⟩ (by decide))
  apply visit_ok (u:=slot k f z 2) (c:=offer k f 4) hT hs box (hroot.offer hf hk hf5 ⟨2,rfl⟩ (by decide))
  apply visit_ok (u:=slot k f z 6) (c:=offer k f 4) hT hs box (hroot.offer hf hk hf5 ⟨2,rfl⟩ (by decide))
  apply visit_ok (u:=slot k f z 1) (c:=offer k f 8) hT hs box (hroot.offer hf hk hf5 ⟨3,rfl⟩ (by decide))
  apply visit_ok (u:=slot k f z 3) (c:=offer k f 8) hT hs box (hroot.offer hf hk hf5 ⟨3,rfl⟩ (by decide))
  apply visit_ok (u:=slot k f z 5) (c:=offer k f 8) hT hs box (hroot.offer hf hk hf5 ⟨3,rfl⟩ (by decide))
  apply visit_ok (u:=slot k f z 7) (c:=offer k f 8) hT hs box (hroot.offer hf hk hf5 ⟨3,rfl⟩ (by decide))
  exact ih

theorem five_ok {g : ℕ → Bool} (h : five g = true) {j : ℕ} (hj : j<5) : g j=true := by
  simp only [five,Bool.and_eq_true] at h
  interval_cases j <;> tauto

end Hpt

namespace Hpt

theorem first_class {p z residue v : ℕ} (hp : 0 < p) (hz : z ≡ residue [MOD p])
    (hv : v ≤ z) : ∃ i : ℕ, z = classStart p residue v + p*i := by
  let d := residue+v*p-v
  have hd : (z-v) ≡ d [MOD p] := by
    apply Int.natCast_modEq_iff.mp
    have hh := Int.natCast_modEq_iff.mpr hz
    unfold d
    rw [Nat.cast_sub hv,Nat.cast_sub (show v ≤ residue+v*p from
      (Nat.le_mul_of_pos_right v hp).trans (Nat.le_add_left _ _))]
    rw [Nat.cast_add,Nat.cast_mul]
    rw [Int.modEq_iff_dvd] at hh ⊢
    rw [show (residue:ℤ)+v*p-v-((z:ℤ)-v)=(residue:ℤ)-z+v*p by ring]
    exact dvd_add hh (dvd_mul_left _ _)
  refine ⟨(z-v)/p,?_⟩
  change z=v+d%p+p*((z-v)/p)
  rw [← show (z-v)%p=d%p from hd, add_assoc,Nat.mod_add_div]
  omega

theorem modfour {f : ℕ} (hf : ∃ b : ℕ, f=5^b) : (f:ℤ)%4=1 := by
  obtain ⟨b,rfl⟩ := hf
  induction b with
  | zero => decide
  | succ b ih =>
    rw [pow_succ,Nat.cast_mul]
    norm_num at ih ⊢
    omega

theorem liftOdd {A B f : ℕ} (hA : A%2=1) (hB : B%2=1) (hf : (f:ℤ)%4=1)
    (hd : (f:ℤ) ∣ 2*((A:ℤ)-B)) : A ≡ B [MOD 2*f] := by
  obtain ⟨u,hu⟩ := hd
  have hv : (f:ℤ)*u=u+4*(((f:ℤ)/4)*u) := by
    have e : (f:ℤ)=1+4*((f:ℤ)/4) := by omega
    linear_combination u*e
  have he : u=4*(u/4) := by omega
  apply Int.natCast_modEq_iff.mp
  rw [Int.modEq_iff_dvd,Nat.cast_mul,Nat.cast_ofNat]
  refine ⟨-(u/4),?_⟩
  apply mul_left_cancel₀ (show (2:ℤ)≠0 by decide)
  linear_combination -hu - f * he

theorem cancel_five (a b : ℤ) (ha : a%5=4) (m : ℕ)
    (hd : (5:ℤ)^m ∣ a*b) : (5:ℤ)^m ∣ b := by
  induction m generalizing b with
  | zero => simp
  | succ m ih =>
    rw [pow_succ'] at hd ⊢
    have h5 : (5:ℤ) ∣ a*b := dvd_trans (dvd_mul_right _ _) hd
    have hg : a*b = 4*b+5*((a/5)*b) := by
      have e : a=4+5*(a/5) := by omega
      linear_combination b*e
    rw [hg] at h5
    have hu : (5:ℤ) ∣ b := by omega
    obtain ⟨u,rfl⟩ := hu
    rw [mul_left_comm a] at hd
    obtain ⟨k,hk⟩ := hd
    rw [mul_assoc] at hk
    exact mul_dvd_mul_left _ (ih u ⟨k,mul_left_cancel₀ (by decide : (5:ℤ)≠0) hk⟩)

theorem pair_root {n M X k K f F r s : ℕ} {Y : ℤ}
    (hX : (X:ℤ) = Y+20*M) (hx : Y%10=7)
    (hF : f ∣ F) (hf : ∃ b : ℕ, f=5^b)
    (hr : Root n M 1 Y false K F r) (hs : Root n M 1 Y true k f s)
    (rmax : r < 80*M) (smax : s < 80*M) :
    X ≡ zres M f r s [MOD 10*f] := by
  have h1 : (5*(f:ℤ)) ∣ D n - turn M 1 Y r^2 := by
    apply dvd_trans _ hr.dvd
    obtain ⟨j,rfl⟩ := hF
    exact ⟨16*K*j,by push_cast; ring⟩
  have h2 : (5*(f:ℤ)) ∣ D n - turn M 1 Y s^2 := by
    apply dvd_trans _ hs.dvd
    exact ⟨16*k,by push_cast;ring⟩
  have hr0 : r%20=0 := hr.sign
  have hs0 : turn M 1 Y s % 10=3 := hs.sign
  have hr1 : turn M 1 Y r%10=7 := by unfold turn; simp; omega
  have hd : 5*(f:ℤ) ∣ (turn M 1 Y r-turn M 1 Y s)*(turn M 1 Y r+turn M 1 Y s) := by
    rw [show (turn M 1 Y r-turn M 1 Y s)*(turn M 1 Y r+turn M 1 Y s) =
      (D n - turn M 1 Y s^2) - (D n - turn M 1 Y r^2) by ring]
    exact dvd_sub h2 h1
  have hd' : 5*(f:ℤ) ∣ turn M 1 Y r + turn M 1 Y s := by
    obtain ⟨j,rfl⟩ := hf
    push_cast at hd ⊢
    rw [← pow_succ'] at hd ⊢
    exact cancel_five _ _ (by omega) _ hd
  have h4 := modfour hf
  have hf0 : 0 < f := by omega
  have hsum : (r+s)/2 ≤ 40*M+5*f*(16*M+1) := by
    have he := Nat.mul_le_mul_right (16*M+1) (show 5 ≤ 5*f by omega)
    omega
  have hz : (zres M f r s:ℤ) = 40*(M:ℤ)+5*f*(16*M+1)-↑((r+s)/2:ℕ) := by
    change ((40*M+5*f*(16*M+1)-(r+s)/2:ℕ):ℤ) = _
    rw [Nat.cast_sub hsum]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  have hdiv4 := hs.four
  have hpar : zres M f r s%2=1 := by
    have hc : 5*(f:ℤ)*(16*M+1)=80*((f:ℤ)*M)+5*f := by ring
    omega
  rw [show 10*f=2*(5*f) by omega]
  apply liftOdd (by omega) hpar (by rw [Nat.cast_mul,Nat.cast_ofNat];omega)
  rw [Nat.cast_mul,Nat.cast_ofNat,hz]
  unfold turn at hd'
  simp only [Nat.cast_one,one_mul] at hd'
  have hu : 2*((((r+s)/2):ℕ):ℤ)=(r:ℤ)+s := by omega
  obtain ⟨j,hj⟩ := hd'
  refine ⟨j-2*(16*M+1),?_⟩
  linarith

theorem zrange {n M X r s a b l h k K f F : ℕ} {Y q : ℤ} {P V : ℝ} {L : Walls}
    (hX : (X:ℤ) = Y+20*M) (fr : Frame n M 1 Y q P V) (box : Box P V a b l h L)
    (hF : f ∣ F) (hf : ∃ i : ℕ, f=5^i)
    (hr : Root n M 1 Y false K F r) (hs : Root n M 1 Y true k f s)
    (rmax : r < 80*M) (smax : s < 80*M) :
    (∃ i : ℕ, X=zstart M f r s a h+10*f*i) ∧ 2*X+l+b<80*M := by
  have he := fr.add
  have hex : (X:ℝ) = Y+20*(M:ℝ) := by exact_mod_cast hX
  push_cast at he
  have hp := box.pl
  have ha := box.pa
  have hv := box.vh
  have hb := box.vb
  have hlo : 80*M < 2*X+a+h := by
    have : 80*(M:ℝ)<2*X+a+h := by linarith
    exact_mod_cast this
  have hhi : 2*X+l+b<80*M := by
    have : 2*(X:ℝ)+l+b<80*M := by linarith
    exact_mod_cast this
  have hx := fr.seed.root
  have hh : 0<X := by omega
  have hv0 : zmin M a h ≤ X := by
    change (80*M-a-h)/2+1 ≤ X
    omega
  have h4 := modfour hf
  have hp' : 0 < 10*f := by omega
  exact ⟨first_class hp' (pair_root hX hx hF hf hr hs rmax smax) hv0, hhi⟩

end Hpt

namespace Hpt

def makeOdd (x f : ℕ) := if x % 2 = 1 then x else x + f
def qres (M F r X inv : ℕ) :=
  makeOdd ((r/20+M*(F-1))*(X+r/2+30*M*(F-1))*inv) F

theorem makeOdd_prop {x f : ℕ} (hf : (f:ℤ)%4=1) :
    makeOdd x f%2=1 ∧ (f:ℤ) ∣ (x:ℤ)-makeOdd x f := by
  unfold makeOdd
  split
  · simp [*]
  · exact ⟨by omega, ⟨-1,by push_cast;ring⟩⟩

theorem q_root {n M X Q K F r inv : ℕ} {Y q : ℤ}
    (hX : (X:ℤ) = Y+20*M) (hQ : (Q:ℤ)=q)
    (fr : Seed n (M*1) Y q) (hf : ∃ b : ℕ, F=5^b)
    (hr : Root n M 1 Y false K F r)
    (hi : M*inv%F=1%F) :
    Q ≡ qres M F r X inv [MOD 2*F] := by
  have he := fr.eq
  rw [Nat.mul_one] at he
  have h4 := modfour hf
  have hF : 1≤F := by omega
  have hi' := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (show M*inv ≡ 1 [MOD F] from hi))
  rw [Nat.cast_mul,Nat.cast_one] at hi'
  obtain ⟨j,hj⟩ := hi'
  obtain ⟨u,hu⟩ := hr.dvd
  unfold turn at hu
  simp only [Nat.cast_one,one_mul] at hu
  have hr0 : r%20=0 := hr.sign
  have hd : (r:ℤ)=20*↑(r/20:ℕ) := by omega
  have hd' : ((r/2:ℕ):ℤ)=10*↑(r/20:ℕ) := by omega
  let i := ((r/20:ℕ):ℤ) - M
  let z := (X:ℤ)+↑(r/2:ℕ)-30*M
  have rel : (M:ℤ)*q-i*z=2*K*F*u := by
    apply mul_left_cancel₀ (show (40:ℤ)≠0 by decide)
    unfold i z
    rw [hd'] 
    rw [hd] at hu
    rw [hX]
    linear_combination hu-he
  let A := (r/20+M*(F-1))*(X+r/2+30*M*(F-1))*inv
  have odd := makeOdd_prop (x:=A) h4
  have ha : (A:ℤ) = (i+M*F)*(z+30*M*F)*inv := by
    unfold A i z
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hF,Nat.cast_add,
      Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hF]
    simp only [Nat.cast_one, Nat.cast_ofNat]
    ring
  have hdv : (F:ℤ) ∣ (Q:ℤ)-A := by
    rw [hQ,ha]
    refine ⟨j*q+(2*K*u-30*M*i-M*z-30*M*M*F)*inv,?_⟩
    linear_combination q*hj+inv*rel
  have ho := fr.odd
  exact liftOdd (by omega) odd.1 h4 (dvd_mul_of_dvd_right
    (by
      have hh := dvd_add hdv odd.2
      rw [sub_add_sub_cancel] at hh
      exact hh) 2)

def lowerQ (M l h X : ℕ) :=
  max (80*M*M) (max ((l-20*M)*(l+2*X-60*M)) ((20*M-h)*(60*M-2*X-h)))

def upperQ (M a b X : ℕ) :=
  min ((a-20*M)*(a+2*X-60*M)) ((20*M-b)*(60*M-2*X-b))

theorem trunc_lt {a b : ℕ} {x : ℝ} (hx : 0 < x) (h : (a:ℝ)-b<x) :
    ((a-b:ℕ):ℝ)<x := by
  by_cases hab : b≤a
  · rwa [Nat.cast_sub hab]
  · simpa only [Nat.sub_eq_zero_of_le (le_of_not_ge hab),Nat.cast_zero] using hx

theorem sub_cast (x y : ℕ) : (x:ℝ)-y ≤ ((x-y:ℕ):ℝ) := by
  by_cases h : y ≤ x
  · rw [Nat.cast_sub h]
  · have hh : (x:ℝ) ≤ y := by exact_mod_cast le_of_not_ge h
    exact (sub_nonpos.mpr hh).trans (Nat.cast_nonneg _)

theorem q_bounds {n M X Q a b l h : ℕ} {Y q : ℤ} {P V : ℝ} {L : Walls}
    (hX : (X:ℤ) = Y+20*M) (hQ : (Q:ℤ)=q)
    (fr : Frame n M 1 Y q P V) (box : Box P V a b l h L) :
    lowerQ M l h X < 40*M*Q ∧ 40*M*Q ≤ upperQ M a b X := by
  have hxe : (X:ℝ) = Y+20*(M:ℝ) := by exact_mod_cast hX
  have hqe : (Q:ℝ) = q := by exact_mod_cast hQ
  have he := fr.add
  have hbase := fr.base
  push_cast at he hbase
  let p := P-20*M
  let t := 20*M-V
  have hp : (0:ℝ)<p := sub_pos.mpr fr.Ppos
  have ht : (0:ℝ)<t := sub_pos.mpr fr.Vpos
  have eq : p*t=((40*M*Q:ℕ):ℝ) := by
    push_cast
    unfold p t
    rw [hqe]
    linarith
  obtain ⟨hl,ha,hb,hh,_⟩ := box
  have p1 : ((l-20*M:ℕ):ℝ) < p := trunc_lt hp (by unfold p;push_cast;linarith)
  have p2 : ((60*M-2*X-h:ℕ):ℝ) < p := by
    rw [Nat.sub_sub]
    apply trunc_lt hp
    unfold p
    push_cast
    linarith
  have t1 : ((l+2*X-60*M:ℕ):ℝ) < t := trunc_lt ht (by unfold t;push_cast;linarith)
  have t2 : ((20*M-h:ℕ):ℝ) < t := trunc_lt ht (by unfold t;push_cast;linarith)
  have p3 : p ≤ ((a-20*M:ℕ):ℝ) := by
    unfold p
    exact (show P-20*(M:ℝ) ≤ a-↑(20*M:ℕ) by push_cast;linarith).trans (sub_cast _ _)
  have p4 : p ≤ ((60*M-2*X-b:ℕ):ℝ) := by
    rw [Nat.sub_sub]
    unfold p
    exact (show P-20*(M:ℝ) ≤ ↑(60*M:ℕ)-↑(2*X+b:ℕ) by push_cast;linarith).trans (sub_cast _ _)
  have t3 : t ≤ ((a+2*X-60*M:ℕ):ℝ) := by
    unfold t
    exact (show 20*(M:ℝ)-V ≤ ↑(a+2*X:ℕ)-↑(60*M:ℕ) by push_cast;linarith).trans (sub_cast _ _)
  have t4 : t ≤ ((20*M-b:ℕ):ℝ) := by
    unfold t
    exact (show 20*(M:ℝ)-V ≤ ↑(20*M:ℕ)-b by push_cast;linarith).trans (sub_cast _ _)
  have lb {i j : ℕ} (hi : (i:ℝ)<p) (hj : (j:ℝ)<t) : i*j<40*M*Q := by
    have hh := (mul_le_mul_of_nonneg_right hi.le (Nat.cast_nonneg j)).trans_lt (mul_lt_mul_of_pos_left hj hp)
    rw [eq] at hh
    exact_mod_cast hh
  have ub {i j : ℕ} (hi : p≤(i:ℝ)) (hj : t≤(j:ℝ)) : 40*M*Q ≤ i*j := by
    have hh := mul_le_mul hi hj ht.le (Nat.cast_nonneg _)
    rw [eq] at hh
    exact_mod_cast hh
  refine ⟨max_lt ?_ (max_lt (lb p1 t1) (by rw [mul_comm];exact lb p2 t2)),
    le_min (ub p3 t3) (by rw [mul_comm (20*M-b)];exact ub p4 t4)⟩
  have h : 80*(M:ℝ)*M<((40*M*Q:ℕ):ℝ) := by
    rw [← eq, mul_assoc]
    simpa only [p,t,pow_two] using fr.extra
  exact_mod_cast h

end Hpt

namespace Hpt
open OMA.S_oeis_a336431

-- Certificates at isolated lattice points. The middle odd factor need
-- not be prime; all we use is that it is not a divisor of a power of two.
def tiny (t a p : ℕ) : Bool :=
  let m := 2^a
  decide (0<t ∧
    ((p=1 ∧ m ∣ t ∧ t ≤ m*(2*m)) ∨
    (p%2=1 ∧ 1<p ∧ p≤2*m ∧ m*p ∣ t ∧ t ≤ m*p*((2*m-1)*(p+1)+1))))

theorem bybound {m s t : ℕ} (hm : Covers m s) (hms : m ≤ s) (ht : 0<t)
    (hd : m ∣ t) (hb : t ≤ m*(s+1)) : isPractical t := by
  obtain ⟨q,rfl⟩ := hd
  exact finish hm hms (Nat.pos_of_mul_pos_left ht) ((Nat.mul_le_mul_left_iff hm.1).mp hb)

theorem tiny_ok {t a p : ℕ} (ht : tiny t a p = true) : isPractical t := by
  unfold tiny at ht
  dsimp only at ht
  rw [decide_eq_true_eq] at ht
  let m := (2:ℕ)^a
  have hm : 0 < m := by unfold m; positivity
  have hm' : m≤2*m-1 := by omega
  have h := dyadic (m:=m) ⟨a,rfl⟩
  have he : 2*m-1+1=2*m := by omega
  rcases ht with ⟨hp,⟨_,hd,hb⟩|⟨ho,hp',hle,hd,hb⟩⟩
  · exact bybound h hm' hp hd (by rw [he]; exact hb)
  have hc : Nat.Coprime p 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ho)
  have hn : ¬p ∣ m := by
    intro hdv
    have hu := (hc.pow_right a).eq_one_of_dvd hdv
    omega
  have hx := powerStep h (show 0<p by omega) hn (he.symm ▸ hle) 1
  have hs : (∑ i ∈ Finset.range (1+1), p^i)=p+1 := by
    rw [Finset.sum_range_succ]
    simp [add_comm]
  rw [hs,pow_one] at hx
  exact bybound hx (Nat.mul_le_mul hm' (Nat.le_succ p)) hp hd hb

def distance (x y : ℕ) := (x-y)+(y-x)
theorem distance_sq (x y : ℕ) :
    ((distance x y ^ 2 : ℕ):ℤ) = ((x:ℤ)-y)^2 := by
  unfold distance
  by_cases h : x≤y
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_pow,Nat.cast_sub h]
    ring
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),add_zero,Nat.cast_pow,Nat.cast_sub (le_of_not_ge h)]

def arg (M c : ℕ) := c % (4*M+1)
def yval (M c : ℕ) : ℤ := 10*(arg M c:ℤ)-(20*M+3)
def witness (M d c : ℕ) : Bool :=
  let s := distance (10*arg M c) (20*M+3)^2
  let t := (d-s)/40
  decide (d=s+40*t) && tiny t (c/(4*M+1)%64) (c/(4*M+1)/64)

theorem witness_ok {n M d c : ℕ} (he : (d:ℤ) = D n)
    (h : witness M d c = true) : Occurs n (yval M c) := by
  let s := distance (10*arg M c) (20*M+3)^2
  let t := (d-s)/40
  unfold witness at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have ht : isPractical t := tiny_ok h.2
  have hd : D n = (yval M c)^2 + 40*t := by
    have hs : (s:ℤ)=(yval M c)^2 := by
      unfold s yval
      rw [distance_sq]
      push_cast
      rfl
    have hh := congrArg (fun x : ℕ => (x:ℤ)) (show d=s+40*t from h.1)
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,hs,he] at hh
    exact hh
  let k := (arg M c:ℤ)-2*M
  have hy : yval M c=10*k-3 := by unfold yval k;ring
  have hh : k*(5*k-3)=2*((n:ℤ)-t) := by
    rw [hy] at hd
    unfold D at hd
    linarith
  exact ⟨k,⟨t,ht,by rw [hh];omega⟩,hy⟩

def dv (M X Q : ℕ) := distance X (20*M)^2+40*M*Q

def reject (M X Q stride code : ℕ) : Bool :=
  let d := dv M X Q
  let c := code%stride
  let z := code/stride
  if code=0 then decide ((d-9)/40 ∈ singletons)
  else witness M d c &&
    (if z=0 then decide ((10*arg M c)%20=(X+3)%20)
     else witness M d z && decide (arg M c ≠ arg M z))

theorem reject_ok {n M X Q stride code : ℕ} {Y q : ℤ}
    (hX : (X:ℤ) = Y+20*M) (hQ : (Q:ℤ)=q)
    (h : Seed n (M*1) Y q) (hs : Sparse n) (hn : n ∉ singletons)
    (ok : reject M X Q stride code=true) : False := by
  have hd : (dv M X Q:ℤ) = D n := by
    unfold dv
    rw [Nat.cast_add,distance_sq]
    push_cast
    rw [hX,hQ]
    have he := h.eq
    rw [Nat.mul_one] at he
    linear_combination -he
  let c := code%stride
  let z := code/stride
  unfold reject at ok
  dsimp only at ok
  split at ok
  · rw [decide_eq_true_eq] at ok
    have hdn : (dv M X Q-9)/40=n := by unfold D at hd;omega
    exact hn (hdn ▸ ok)
  rw [Bool.and_eq_true] at ok
  obtain ⟨hc,ok⟩ := ok
  have ho : Occurs n (yval M c) := witness_ok hd hc
  split at ok
  · rw [decide_eq_true_eq] at ok
    exact h.missing _ (by unfold yval c;omega) ho
  · rw [Bool.and_eq_true,decide_eq_true_eq] at ok
    have ho' : Occurs n (yval M z) := witness_ok hd ok.1
    have he := hs _ _ ho ho'
    apply ok.2
    unfold yval c z at he
    omega

end Hpt

namespace Hpt
open OMA.S_oeis_a336431

-- Hashing is only a way of supplying small witness integers. Every
-- proposed witness is independently checked by reject.
structure Bank where
  stride : ℕ
  alpha : ℕ
  beta : ℕ
  buckets : ℕ
  slots : ℕ
  dw : ℕ
  rw : ℕ
  disps : ℕ
  data : ℕ

def packed (data width i : ℕ) :=
  Nat.mod (Nat.shiftRight data (Nat.mul width i)) (Nat.pow 2 width)

def Bank.get (t : Bank) (X Q : ℕ) :=
  let bucket := (X+t.alpha*Q)%t.buckets
  let shift := packed t.disps t.dw bucket
  packed t.data t.rw ((X+t.beta*Q+shift)%t.slots)

def grid (f : ℕ → Bool) (bound step : ℕ) : ℕ → ℕ → Bool
  | 0, x => Nat.ble bound x
  | i+1, x => Nat.ble bound x || (f x && grid f bound step i (Nat.add x step))

theorem grid_ok {f : ℕ → Bool} {bound step x z fuel : ℕ}
    (pass : grid f bound step fuel x = true)
    (hz : z < bound) (hi : ∃ i : ℕ, z=x+step*i) : f z=true := by
  obtain ⟨i,rfl⟩ := hi
  induction fuel generalizing i x with
  | zero =>
    simp only [grid,Nat.ble_eq] at pass
    omega
  | succ fuel ih =>
    simp only [grid,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at pass
    have hu := pass.resolve_left (by omega)
    cases i with
    | zero => simpa using hu.1
    | succ i =>
      have e : x+step*i.succ = x+step+step*i := by rw [Nat.mul_succ];omega
      rw [e] at hz ⊢
      exact ih hu.2 i hz

def terminal (M inv : ℕ) (bank : Bank) : Terminal :=
  fun a b l h F r s =>
    grid (fun X =>
      let qmin := lowerQ M l h X/(40*M)+1
      let qmax := upperQ M a b X/(40*M)+1
      let q0 := classStart (2*F) (qres M F r X inv) qmin
      grid (fun Q => reject M X Q bank.stride (bank.get X Q)) qmax (2*F) 40 q0)
    ((80*M-(l+b)+1)/2) (10*F) 20 (zstart M F r s a h)

theorem coords {n M : ℕ} {Y q : ℤ} (h : Seed n (M*1) Y q) :
    ∃ X Q : ℕ, (X:ℤ)=Y+20*M ∧ (Q:ℤ)=q := by
  have hp := h.pos
  have hl := h.left
  have hr := h.right'
  refine ⟨(Y+20*M).toNat,q.toNat,by omega,by omega⟩

theorem terminal_ok {n M X Q inv a b l h k K F r s : ℕ} {Y q : ℤ}
    {P V : ℝ} {L : Walls} {bank : Bank}
    (hX : (X:ℤ) = Y+20*M) (hQ : (Q:ℤ)=q)
    (fr : Frame n M 1 Y q P V) (box : Box P V a b l h L)
    (hf : ∃ i : ℕ, F=5^i)
    (hr : Root n M 1 Y false K F r) (hs : Root n M 1 Y true k F s)
    (rmax : r < 80*M) (smax : s < 80*M)
    (hi : M*inv%F=1%F)
    (sp : Sparse n) (hn : n ∉ singletons)
    (pass : terminal M inv bank a b l h F r s=true) : False := by
  obtain ⟨ix,xb⟩ := zrange hX fr box (dvd_refl F) hf hr hs rmax smax
  have xlt : X < (80*M-(l+b)+1)/2 := by omega
  have hx := grid_ok pass xlt ix
  obtain ⟨qlo,qhi⟩ := q_bounds hX hQ fr box
  have hp := fr.seed.pos
  have hM : 0 < 40*M := by omega
  have hl : lowerQ M l h X/(40*M)+1 ≤ Q := by
    exact (Nat.div_lt_iff_lt_mul hM).mpr (by rwa [mul_comm Q])
  have hu : Q < upperQ M a b X/(40*M)+1 := by
    exact Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le hM).mpr (by rwa [mul_comm Q]))
  have h4 := modfour hf
  have iq := first_class (by omega : 0<2*F) (q_root hX hQ fr.seed hf hr hi) hl
  have hw := grid_ok hx hu iq
  exact reject_ok hX hQ fr.seed sp hn hw

end Hpt

namespace Hpt
open OMA.S_oeis_a336431

def valid (M inv : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], _, f => decide (M*inv%f=1%f)
  | w::ws,k,f =>
    decide (0<w ∧ w ∣ k ∧ w*(5*f)≤2*M) && valid M inv ws w (5*f)

def lastF : List ℕ → ℕ → ℕ
  | [], f => f
  | _::ws, f => lastF ws (5*f)

theorem lastDvd (ws : List ℕ) (f : ℕ) : f ∣ lastF ws f := by
  induction ws generalizing f with
  | nil => exact dvd_refl _
  | cons _ ws ih => exact dvd_trans (dvd_mul_left _ _) (ih _)

theorem validStep {k w f M : ℕ} (hk : ∃ a : ℕ, k=2^a)
    (hf : ∃ b : ℕ, f=5^b) (h : 0<w ∧ w ∣ k ∧ w*(5*f)≤2*M) :
    (∃ i : ℕ, w=2^i) ∧ (∃ i : ℕ, 5*f=5^i) ∧
    ∀ z j, liftAt w f z j < 80*M := by
  obtain ⟨a,rfl⟩ := hk
  obtain ⟨b,rfl⟩ := hf
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h.2.1
  refine ⟨⟨i,hi⟩,⟨b+1,(pow_succ' _ _).symm⟩,?_⟩
  intro z j
  have hw := h.1
  apply lt_of_lt_of_le (Nat.mod_lt _ (show 0<period w (5*5^b) by unfold period;positivity))
  unfold period
  rw [mul_assoc]
  have := h.2.2
  omega

theorem right_ok {n M inv k f s K r a b l h : ℕ} {Y q : ℤ} {P V : ℝ}
    {L : Walls} {bank : Bank} {ws : List ℕ}
    (fr : Frame n M 1 Y q P V) (sp : Sparse n) (hn : n ∉ singletons)
    (box : Box P V a b l h L)
    (hr : Root n M 1 Y false K (lastF ws f) r) (rmax : r < 80*M)
    (hk : ∃ i : ℕ, k=2^i) (hf : ∃ i : ℕ, f=5^i)
    (hs : Root n M 1 Y true k f s) (smax : s < 80*M)
    (hv : valid M inv ws k f=true) :
    Prevent n M 1 Y (right (terminal M inv bank) M a b l h r ws k f s) := by
  obtain ⟨X,Q,hX,hQ⟩ := coords fr.seed
  induction ws generalizing k f s with
  | nil =>
    intro x hx check
    have hg : ¬zbad M f r s a b l h = true := by
      obtain ⟨⟨i,hi⟩,he⟩ := zrange hX fr box (dvd_refl f) hf hr hs rmax smax
      simp only [zbad,Nat.ble_eq]
      change ¬80*M ≤ 2*zstart M f r s a h+l+b
      omega
    rw [right,Bool.or_eq_true] at check
    refine loop_ok hs fr hk hf sp box ?_ x hx (check.resolve_left hg)
    intro _ _ hv'
    simp only [valid,decide_eq_true_eq] at hv
    exact terminal_ok hX hQ fr box hf hr hs rmax smax hv sp hn hv'
  | cons w ws ih =>
    intro x hx check
    have hg : ¬zbad M f r s a b l h = true := by
      obtain ⟨⟨i,hi⟩,he⟩ := zrange hX fr box (lastDvd (w::ws) f) hf hr hs rmax smax
      simp only [zbad,Nat.ble_eq]
      change ¬80*M ≤ 2*zstart M f r s a h+l+b
      omega
    rw [right,Bool.or_eq_true,Bool.and_eq_true] at check
    refine loop_ok hs fr hk hf sp box ?_ x hx (check.resolve_left (fun h => hg h.2))
    intro y hy chk
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨j,hj,hroot⟩ := hs.lift fr.seed hv.1.2.1
    obtain ⟨hw,hf',hmax⟩ := validStep hk hf hv.1
    exact ih hr hw hf' hroot (hmax _ _) hv.2 y hy (five_ok chk hj)

abbrev Ends := ℕ → ℕ → ℕ → ℕ → ℕ → Bool

theorem left_ok {n M T inv k f r : ℕ} {Y q : ℤ} {P V : ℝ} {ws : List ℕ}
    {done : Ends}
    (fr : Frame n M T Y q P V)
    (hk : ∃ i : ℕ, k=2^i) (hf : ∃ i : ℕ, f=5^i)
    (hr : Root n M T Y false k f r) (rmax : r < 80*M)
    (hv : valid M inv ws k f=true)
    (hend : ∀ K R a b l h L, Root n M T Y false K (lastF ws f) R →
      R < 80*M → Box P V a b l h L → done R a b l h=true → False) :
    Refutes P V (left done ws k f r) := by
  induction ws generalizing k f r with
  | nil =>
    rw [left]
    apply scan_ok hr fr hk hf
    exact fun a b l h L => hend k r a b l h L hr rmax
  | cons w ws ih =>
    rw [left]
    apply scan_ok hr fr hk hf
    intro a b l h L box chk
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨j,hj,hroot⟩ := hr.lift fr.seed hv.1.2.1
    obtain ⟨hw,hf',hmax⟩ := validStep hk hf hv.1
    exact ih hw hf' hroot (hmax _ _) hv.2 hend a b l h L box (five_ok chk hj)

theorem ini_ok {n M T inv : ℕ} {Y q : ℤ} {P V : ℝ} {ws : List ℕ}
    {done : Ends}
    (fr : Frame n M T Y q P V) (hm : ∃ i : ℕ, M=2^i)
    (hv : valid M inv ws M 1=true)
    (hend : ∀ K R a b l h L, Root n M T Y false K (lastF ws 1) R →
      R < 80*M → Box P V a b l h L → done R a b l h=true → False)
    (chk : init M (left done ws M 1 0)=true) : False := by
  have hp := fr.seed.pos
  have hm0 : 0 < M := Nat.pos_of_mul_pos_right (by exact_mod_cast hp : 0<M*T)
  refine left_ok fr hm ⟨0,rfl⟩ (initL fr.seed) (by omega) hv hend _ _ _ _ _ ?_ chk
  have h1 := fr.Ppos
  have h2 := fr.Vpos
  have h3 := fr.Pmax
  have h4 := fr.Vmin
  have h5 := fr.extra
  refine ⟨?_,by exact_mod_cast h3,by simpa using h4,?_,?_⟩
  · push_cast
    by_contra! h
    have he := mul_le_mul (sub_le_sub_right h (20*(M:ℝ)))
      (sub_le_self (20*(M:ℝ)) h4) (sub_pos.mpr h2).le (by linarith)
    nlinarith
  · push_cast
    by_contra! h
    have he := mul_le_mul (sub_le_sub_right h3 (20*(M:ℝ)))
      (sub_le_sub_left h (20*(M:ℝ))) (sub_pos.mpr h2).le (by linarith)
    nlinarith
  · intro t ht
    obtain rfl := List.mem_singleton.mp ht
    unfold safe
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    exact ⟨h1,h2,by nlinarith⟩

def certificate (M c inv : ℕ) (ws : List ℕ) (bank : Bank) : Bool :=
  decide (1≤c ∧ c≤4 ∧ c*M%5=2) && valid M inv ws M 1 && test (terminal M inv bank) M c ws

theorem certificate_ok {n M c inv : ℕ} {Y q : ℤ} {ws : List ℕ} {bank : Bank}
    (seed' : Seed n M Y q) (sp : Sparse n) (hn : n ∉ singletons)
    (chk : certificate M c inv ws bank = true) : False := by
  have h : Seed n (M*1) Y q := by simpa
  have hm := seed'.two
  obtain ⟨P,V,fr⟩ := frame h ⟨0,rfl⟩
  simp only [certificate,Bool.and_eq_true,decide_eq_true_eq] at chk
  obtain ⟨⟨⟨hc1,hc2,hc⟩,hv⟩,pass⟩ := chk
  unfold test at pass
  refine ini_ok fr hm hv ?_ pass
  intro K R a b l h L hR hmax box chk
  have hx : 8*M*c<80*M := by
    have hp := seed'.pos
    have := Nat.mul_le_mul_left (8*M) hc2
    omega
  exact right_ok fr sp hn box hR hmax hm ⟨0,rfl⟩ (initR fr.seed c ⟨hc1,hc2⟩ hc)
    hx hv 0 (Or.inl rfl) chk

theorem unbounded {n M T inv : ℕ} {Y q : ℤ} {ws : List ℕ}
    (hs : Seed n (M*T) Y q) (hm : ∃ i : ℕ, M=2^i) (ht : ∃ i : ℕ, T=2^i)
    (hv : valid M inv ws M 1=true) (hp : forever M ws=true) : False := by
  obtain ⟨P,V,fr⟩ := frame hs ht
  exact ini_ok fr hm hv (done:=fun _ _ _ _ _ => false)
    (fun _ _ _ _ _ _ _ _ _ _ => Bool.false_ne_true) hp

end Hpt

namespace Hpt
open OMA.S_oeis_a336431

-- If all available small divisors sum to less than the next needed
-- integer, larger divisors cannot repair the gap.
def tally (t i : ℕ) := ∑ d ∈ Finset.range i, if t%d=0 then d else 0

def gap (t : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel+1, i, v =>
    Nat.ble (Nat.add v 1) i && Nat.ble v t ||
      gap t fuel (Nat.add i 1) (if Nat.beq (Nat.mod t i) 0 then Nat.add v i else v)

theorem gap_ok {t i v fuel : ℕ} (ht : isPractical t)
    (hv : v=tally t i+1) (hg : gap t fuel i v = true) : False := by
  induction fuel generalizing i v with
  | zero => contradiction
  | succ fuel ih =>
    have hnext : (if Nat.beq (Nat.mod t i) 0 then Nat.add v i else v) =
        tally t (i+1)+1 := by
      unfold tally at hv ⊢
      rw [Finset.sum_range_succ]
      simp only [Nat.beq_eq]
      change (if t%i=0 then v+i else v) = _
      split <;> omega
    rw [gap] at hg
    rw [Bool.or_eq_true] at hg
    rcases hg with he | he
    case inr => exact ih hnext he
    rw [Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq] at he
    have vi : v < i := he.1
    obtain ⟨A,hA,hvA⟩ := ht.2 v he.2
    have hsub : A ⊆ Finset.range i := by
      intro x hx
      have hh := Finset.single_le_sum (f:=fun a : ℕ => a)
        (fun _ _ => Nat.zero_le _) hx
      apply Finset.mem_range.mpr
      exact hh.trans_lt (hvA ▸ vi)
    have hle : v ≤ tally t i := by
      rw [hvA]
      calc
        _ = ∑ d ∈ A, if t%d=0 then d else 0 := by
          apply Finset.sum_congr rfl
          intro d hd
          rw [if_pos (Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mem_divisors (hA hd)))]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros;omega)
    omega

theorem discriminant {n t : ℕ} {k : ℤ}
    (h : (n:ℤ)=t+k*(5*k-3)/2) : D n = (10*k-3)^2+40*t := by
  have he : (2:ℤ) ∣ k*(5*k-3) := by
    by_cases h0 : (2:ℤ) ∣ k
    · exact dvd_mul_of_dvd_left h0 _
    · exact dvd_mul_of_dvd_right (by omega) _
  have hh : k*(5*k-3) = 2*(k*(5*k-3)/2) := by omega
  unfold D
  linarith

theorem finite (n : ℕ) : (heptagonalIndices n).Finite := by
  apply (Set.finite_Icc (-(40*(n:ℤ)+10)) (40*n+10)).subset
  rintro k ⟨t,ht,he⟩
  have h := discriminant he
  unfold D at h
  have hu : 0 ≤ k^2 := sq_nonneg k
  constructor <;> nlinarith [sq_nonneg (k-1),sq_nonneg (k+1)]

def smallRecord (n c : ℕ) : Bool :=
  witness 25 (40*n+9) c &&
    grid (fun j =>
      let s := distance (10*j) 503 ^2
      let t := (40*n+9-s)/40
      Nat.beq j (arg 25 c) || Nat.beq t 0 || gap t 100 1 1)
      101 1 101 0

theorem smallRecord_ok {n c : ℕ} (hn : n≤5591)
    (h : smallRecord n c=true) : (heptagonalIndices n).ncard=1 := by
  unfold smallRecord at h
  rw [Bool.and_eq_true] at h
  obtain ⟨k,hk,hkc⟩ := witness_ok (n:=n) (by unfold D;push_cast;rfl) h.1
  apply Set.ncard_eq_one.mpr
  refine ⟨k,Set.eq_singleton_iff_unique_mem.mpr ⟨hk,?_⟩⟩
  rintro i ⟨t,ht,he⟩
  have hd := discriminant he
  unfold D at hd
  have hi : -50 ≤ i ∧ i ≤ 50 := by
    constructor
    · by_contra! h
      nlinarith [sq_nonneg (i+50)]
    · by_contra! h
      nlinarith [sq_nonneg (i-50)]
  let j := (i+50).toNat
  have hj : (j:ℤ)=i+50 := by unfold j;omega
  have ch := grid_ok h.2 (by omega : j<101) ⟨j,by omega⟩
  have hs : ((distance (10*j) 503 ^2:ℕ):ℤ)=(10*i-3)^2 := by
    rw [distance_sq]
    push_cast
    rw [hj]
    ring
  have ht0 := ht.1
  have hn' : (40*n+9-distance (10*j) 503 ^2)/40=t := by omega
  simp only [Bool.or_eq_true,Nat.beq_eq,hn'] at ch
  rcases ch with (hc | hc) | hc
  · unfold yval at hkc
    rw [← hc] at hkc
    omega
  · omega
  · exact False.elim (gap_ok ht (by simp [tally]) hc)


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem singleton_ok {n : ℕ} (h : n ∈ singletons) : (heptagonalIndices n).ncard = 1 := by
  simp only [singletons,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact smallRecord_ok (c:=6514) (by decide) (by decide +kernel)
  · exact smallRecord_ok (c:=6616) (by decide) (by decide +kernel)
  · exact smallRecord_ok (c:=6716) (by decide) (by decide +kernel)
  · exact smallRecord_ok (c:=6616) (by decide) (by decide +kernel)
  · exact smallRecord_ok (c:=6614) (by decide) (by decide +kernel)
  · exact smallRecord_ok (c:=6718) (by decide) (by decide +kernel)
  · exact smallRecord_ok (c:=6512) (by decide) (by decide +kernel)
  · exact smallRecord_ok (c:=19543) (by decide) (by decide +kernel)
  · exact smallRecord_ok (c:=6920) (by decide) (by decide +kernel)
  · exact smallRecord_ok (c:=6820) (by decide) (by decide +kernel)
  · exact smallRecord_ok (c:=6718) (by decide) (by decide +kernel)
  · exact smallRecord_ok (c:=6816) (by decide) (by decide +kernel)
  · exact smallRecord_ok (c:=6814) (by decide) (by decide +kernel)
  · exact smallRecord_ok (c:=6815) (by decide) (by decide +kernel)
  · exact smallRecord_ok (c:=7121) (by decide) (by decide +kernel)
  · exact smallRecord_ok (c:=7119) (by decide) (by decide +kernel)
  · exact smallRecord_ok (c:=7118) (by decide) (by decide +kernel)
  · exact smallRecord_ok (c:=6918) (by decide) (by decide +kernel)
  · exact smallRecord_ok (c:=6816) (by decide) (by decide +kernel)
  · exact smallRecord_ok (c:=6916) (by decide) (by decide +kernel)
  · exact smallRecord_ok (c:=6822) (by decide) (by decide +kernel)
  · exact smallRecord_ok (c:=32567) (by decide) (by decide +kernel)
  · exact smallRecord_ok (c:=6912) (by decide) (by decide +kernel)
  · exact smallRecord_ok (c:=6913) (by decide) (by decide +kernel)
  · exact smallRecord_ok (c:=6823) (by decide) (by decide +kernel)
  · exact smallRecord_ok (c:=6624) (by decide) (by decide +kernel)
  · exact smallRecord_ok (c:=7015) (by decide) (by decide +kernel)
  · exact smallRecord_ok (c:=6909) (by decide) (by decide +kernel)
  · exact smallRecord_ok (c:=6728) (by decide) (by decide +kernel)
  · exact smallRecord_ok (c:=7109) (by decide) (by decide +kernel)
  · exact smallRecord_ok (c:=7009) (by decide) (by decide +kernel)
  · exact smallRecord_ok (c:=6911) (by decide) (by decide +kernel)
  · exact smallRecord_ok (c:=7225) (by decide) (by decide +kernel)
  · exact smallRecord_ok (c:=7034) (by decide) (by decide +kernel)
  · exact smallRecord_ok (c:=7334) (by decide) (by decide +kernel)
  · exact smallRecord_ok (c:=6993) (by decide) (by decide +kernel)
  · exact smallRecord_ok (c:=7249) (by decide) (by decide +kernel)
  · exact smallRecord_ok (c:=32675) (by decide) (by decide +kernel)
  · exact smallRecord_ok (c:=7154) (by decide) (by decide +kernel)

end Hpt

namespace Hpt

-- Factor the independent cases of the computation into small kernel
-- checks, rather than asking one declaration to hold the entire search.
def Join (branches : ℕ → Continue) (main : Continue) : Prop :=
  ∀ a b l h L, (∀ j : ℕ, j<5 → branches j a b l h L = true) → main a b l h L = true

theorem joinCut {branches : ℕ → Continue} {main : Continue} {u c : ℕ}
    (j : Join branches main) : Join (fun i => cut u c (branches i)) (cut u c main) := by
  intro a b l h L hs
  unfold cut at hs ⊢
  split
  · rename_i he
    simp only [he, if_true] at hs
    exact j _ _ _ _ _ hs
  rename_i hn
  simp only [hn,Bool.false_eq_true,if_false] at hs
  simp only [Bool.and_eq_true,Bool.or_eq_true] at hs ⊢
  refine ⟨⟨?_,?_⟩,?_⟩
  · by_cases h1 : Nat.ble u l=true
    · exact Or.inl h1
    right
    by_cases h2 : Nat.ble (newV u L h) b=true
    · exact Or.inl h2
    exact Or.inr (j _ _ _ _ _ (fun i hi =>
      ((hs i hi).1.1.resolve_left h1).resolve_left h2))
  · by_cases h1 : Nat.ble h u=true
    · exact Or.inl h1
    right
    by_cases h2 : Nat.ble a (newP u L l)=true
    · exact Or.inl h2
    exact Or.inr (j _ _ _ _ _ (fun i hi =>
      ((hs i hi).1.2.resolve_left h1).resolve_left h2))
  · by_cases h1 : Nat.ble (upperArea a b u) c=true
    · exact Or.inl h1
    exact Or.inr (j _ _ _ _ _ (fun i hi => (hs i hi).2.resolve_left h1))

theorem joinScan {branches : ℕ → Continue} {main : Continue} {k f r : ℕ}
    (j : Join branches main) : Join (fun i => scan k f r (branches i)) (scan k f r main) := by
  unfold scan
  apply joinCut
  apply joinCut
  apply joinCut
  apply joinCut
  apply joinCut
  apply joinCut
  apply joinCut
  apply joinCut
  exact j

def sliced (finishAt : Ends) : List ℕ → List ℕ → ℕ → ℕ → ℕ → Continue
  | [], ws, k, f, r => left finishAt ws k f r
  | _::_, [], k, f, r => left finishAt [] k f r
  | j::p, w::ws, k, f, r =>
    scan k f r (fun a b l h L => sliced finishAt p ws w (5*f) (liftAt w f r j) a b l h L)

theorem sliceJoin (finishAt : Ends) (p ws : List ℕ) (k f r : ℕ) :
    Join (fun i => sliced finishAt (p++[i]) ws k f r) (sliced finishAt p ws k f r) := by
  induction p generalizing ws k f r with
  | nil =>
    cases ws with
    | nil => exact fun _ _ _ _ _ hs => hs 0 (by decide)
    | cons w ws =>
      simp only [List.nil_append,sliced,left]
      apply joinScan
      intro a b l h L hs
      simp only [five,Bool.and_eq_true]
      exact ⟨⟨⟨⟨hs 0 (by decide),hs 1 (by decide)⟩,hs 2 (by decide)⟩,hs 3 (by decide)⟩,
        hs 4 (by decide)⟩
  | cons j p ih =>
    cases ws with
    | nil => exact fun _ _ _ _ _ hs => hs 0 (by decide)
    | cons w ws =>
      simp only [List.cons_append,sliced]
      exact joinScan (ih ws w (5*f) (liftAt w f r j))

def slice (M c inv : ℕ) (ws : List ℕ) (bank : Bank) (p : List ℕ) : Bool :=
  init M (sliced (fun r a b l h => right (terminal M inv bank) M a b l h r ws M 1 (8*M*c) 0)
    p ws M 1 0)

theorem join5 {M c inv : ℕ} {ws : List ℕ} {bank : Bank} (p : List ℕ)
    (h0 : slice M c inv ws bank (p++[0]) = true) (h1 : slice M c inv ws bank (p++[1]) = true)
    (h2 : slice M c inv ws bank (p++[2]) = true) (h3 : slice M c inv ws bank (p++[3]) = true)
    (h4 : slice M c inv ws bank (p++[4]) = true) : slice M c inv ws bank p = true := by
  unfold slice init at *
  apply sliceJoin
  intro i hi
  interval_cases i <;> assumption

theorem assembled {M c inv : ℕ} {ws : List ℕ} {bank : Bank}
    (h : decide (1≤c ∧ c≤4 ∧ c*M%5=2) && valid M inv ws M 1)
    (t : slice M c inv ws bank [] = true) : certificate M c inv ws bank = true := by
  rw [certificate,Bool.and_eq_true]
  exact ⟨h,t⟩

end Hpt

namespace Hpt
open OMA.S_oeis_a336431

-- Once 38 binary places are available no lattice computation is
-- needed. The same missed-parity search works for every larger scale.
def largeRoute : List ℕ := [68719476736,17179869184,4294967296,536870912,134217728,33554432,4194304,1048576,262144,32768,8192,2048,256,64,16,2]

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 100000 in
theorem large_ok : forever 274877906944 largeRoute=true := by decide +kernel

theorem large {Y q : ℤ} {n T : ℕ} (ht : ∃ t : ℕ, T=2^t)
    (hs : Seed n (274877906944*T) Y q) : False :=
  unbounded hs ⟨38,rfl⟩ ht (inv:=149040947654) (by decide +kernel) large_ok

theorem conclude (noSeed : ∀ (n M : ℕ) (Y q : ℤ),
    Seed n M Y q → Sparse n → n ∉ singletons → False) : OMA.R_oeis_a336431_R1.H1 := by
  intro n hn
  by_cases member : n ∈ singletons
  · have h := singleton_ok member
    exact ⟨by omega, iff_of_true h member⟩
  have hn2 : 2≤n := by
    by_contra h
    have e : n=1 := by omega
    exact member (by simp [e,singletons])
  have ns : ¬Sparse n := by
    intro hs
    obtain ⟨M,Y,q,hh⟩ := seed n hn2 hs
    exact noSeed n M Y q hh hs member
  constructor
  · apply (Set.ncard_pos (finite n)).mpr
    by_contra he
    apply ns
    rintro X Y ⟨k,hk,_⟩ _
    exact False.elim (he ⟨k,hk⟩)
  · refine iff_of_false ?_ member
    intro one
    obtain ⟨k,hk⟩ := Set.ncard_eq_one.mp one
    apply ns
    rintro X Y ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩
    rw [hk,Set.mem_singleton_iff] at hi hj
    rw [hi,hj]

end Hpt

namespace Hpt
def bank0 : Bank := ⟨334,3,6,5,11,1,17,
  0x0,
  0xd20d8000000000000⟩
def bank1 : Bank := ⟨1742,1,16,7,17,4,21,
  0x902011,
  0x7ce5d8000000000107ae600000000002000d400000003668000000000000000000000000000000000000⟩
def bank2 : Bank := ⟨5484,12,34,19,59,3,25,
  0x108010002008200,
  0xcea00000000000000019be00156b00067500000000019d8000cd600000000033a625f9aa000cec00066b00055a80019d2000ceb8968fd800000000089a000ce800000000033ac0000000015690006758000000002ad4000cdc00000017bf974000000000cea00066e44bf310000000000cea00067480033600019d8000cd600066e80033a40000011529b90006740003354c22b9c5efe6e000000000000000000000000000000000033acbe526e000ced⟩
def bank3 : Bank := ⟨14900,27,55,31,97,6,28,
  0x8028d0000c0007345182040001021045303081,
  0x192f000191700000000000000000191700019370001933000089d0001938000191000019150003a1c00019371fc66fd000000000019360000000000191b000190c000191800019380000000000191700000000001935000191b0001931000190f0000000200afec00000000003a0a00000000001930000193600019345a9b856000000000000000001935000191d000190d2000a2b000193500000000003a0d000192f20f771f000000000019340000000000000000019340000000000191e0000000000192e0001917000000000000001ffc7180001932000193300019370003a33000191d1f5413c00019101fc3d0e000191a0003a165aaa101000000000019360000000000190c00000000003a16000191800000000000000000193500019390001935000000020ea7a9000191b1e96ed600000000001933000193400008580001938000193400019309727bda000190d⟩
def bank4 : Bank := ⟨54322,37,149,61,211,8,32,
  0xb000900460001000b0302000102154901000a011600002b002701260000062d4c03413e2e00352200072700010a2a0100080000046c00875d00000231,
  0x31e9000031e10000000000003191000072b0000072e2000031b0000031b60e566307000031e2000031df000031e4000031e0000031af000000000000000000000000000031e8000072910000000000000000000031e3000031af0000318e000072e40ea9e7fe000072df00000000000000000000000000000000000031e200000000000031b5000031b30000b3ae00000000000072e70e58df1e000031df000031e5000031e900000000000031af000031e0000031e4000051d900000000000031e4000031de000031df000072af000000000e427dce000072e000000000000000005ec7a7d1000031ad000031e8000031de000031df0000729800007255000031e700000000000072930000000000000000000031dd000031e70000b3b4000031970000b393000072b600000000000031b8000031b900000000000031dd000031dc000031eb00000000000031ac000031e5000000000000b3e60000b3b2000000000000319c000031db000031e4000051e30e5c2fea000031e100000000000031e20000b3e500000000000031ee000072e600000000000072e2000072aa0000d4310000319a000051e20000b3e4000031e2000031e6000072e5000031b5000031ea000031a9afce328d0000b3e3000031aa000031b2afcf47c0000031dc000072e4000031eb000031f0000031e50000319f0000b39943d9cb6a00009330000031b3000031b6000072e3000031e7000072e5000031e4000031e50000319700003194000031b5000031ef000031b60000319d000031e8000031e7000031e3000031e30e5736f9000072b4000031b900007298440bfa9b000072df0000319c000031e6000031ea000031e394dc3127000031e1000031e6000031b3000072b7000031e5000031ed000031e5000093320000b39e000031b50edeb37d0000b39a000031b60000726900000000000031e9000072e3000031e5000072ea0000319443e430f3000072b1000072b500000000000031ea000031b0000031e8000031e4000072e900003194000031990000729d0000726b000010b60000727800000000000031e20000319a000072e8000031a70000725a0000d42f0eaabc310000b394000031e20000000000007297000031e00000319100000000000031b2000072e2000031e5000031b3⟩
def bank5 : Bank := ⟨157441,22,83,89,293,7,34,
  0x2d42344872000000063038f06340040a8929e0a187022e200800044005060001628183802b0430704489000c2490c10047820c240040400080000809b1a0c68004f0f8820258801c1440f1a24c82,
  0x6328000018df40000632e00003923c00006384000000000000165800000000000000e41d00000000000000000000038de00001648b0000000000000000000000000000006374000018de80000000000000000056f0181e000018e380000637c00003921c00000000000018e040001657e000018cad86c2deab000018dec0000e485000018ba400006380000038dbc0001657d00005947800000000000018de0000063770000000000000638c0000000000000638000005962400000000000018de800006318000018dc400000000000018b8c0001648c0000390a00000638e000039210000063850000000000001657b00000000000000000000018e4000000000000018c70000000000000595e400006322000018c78000062e0000038fc80000225c15672e2880000e3dd000018e1800006381000059474000063800000392000000e3a0000018df000006381000059618000062f0000018c40000164ed0000000000000e485000018ca8000165780000596000000637b61ce9f6240000638a0000000000000631b00003921800016584d661538240000e3b2000018dfc0000e48515c2077440000637e000018de4000063890000000000000e485000018e000000e40f000018e2000006385000018de00000638c00005960c000164d9000018dfc00006380000059644000062ed000018e6c0000638b00005946c0000632d00003920987b5418c000018e3c00016581000018df40000e411000018e4b584fe584000018e4000000000000038fac0000638600003921c0000e394000018e4c00000000000039204000062e90000595fc0000631f000018df00000637e000018e1400006384000018c900000e420000018ba80000e47a000018e2800006328000018dec0000e4800000000000000638e000018e3c00006383000018df40001a5110000391f00001657e000038e640000e41e000018e340000631f000069434000063210000391f40000637c00003923c000062e6000018e080000e39d000018e00000063250000595f000006386000018c700000e42f000018ca80000e47b000018dec0000638b0000694440000e4910000390300000638e000000000000164ef00005937c000226a4000018b8c0001658a00003924000006379000018e140001648f000038fa000000000000018b6a218fae0b000018e280000e4750000391ec0000e37a000018e1000006378000018df400000000000018c8400006382000038f84000063890000592b400000000000028c48000164940000696700000e3920000392340000e41b000018ddc0000638114f51a62c0000e369000038fa40000637b000018df00001652000005961c0000e48c0000392200000631b0000391b80000e41d0000492900000e46d000018c780000631b000018c90000063190000594600001249b0000392280000e3a2000018e240000e48b149ebe0e400016585000018e2400000000000018e000000000015b4d0e94000062dd000018df400000000000018bb400000000623e1b6540001a60100005938000016574000018c84000165820000000000000e3ec00000000000006381000018c3400000000000018c6000006376000018e000000e41b00005925400000000000018e180000637d000018dfc00000000000018e140000638500000000000000000d627fba5c00000000000038f7c000063240000000000000637c000018dd800006399⟩
def bank6 : Bank := ⟨478471,16,219,89,307,8,37,
  0x1816240000020a0a0003000a0800060492290606120e0a0f000e100200020e12010c00040001120401040903017800310009000e01040b0401400002000303130040000a071a0f00030607000021000b0604011001130b0b03,
  0x71dd400009969200001c84d00000000000000d1f7000000000000000c748000000000000007213000000000000000c73b0000164a10000112634000018e8e00000c60c0000000000000031d4400008959200000000000000000000000000000000000000000000000000063a30000071bec000018e8c00002c9500000000000000072130000018e7e00005cb0500000639b0000031d74000038e0a00000c7540000063a080000b1d88000018e7a0000449fb00001a4e68000031cd8000038c6000002c92d00001a4df00000b1dd0000038f0800000c68b0000063a50000132a1c00008957c00002c94200000e38080000721200000693b800000c75200000e3bf8000172c4000008940c0000246d00000063a70000000000000038cec94c25cbb30000063ab0000072118000038efa20b48790c0000063090000132cfc000018e7200000c74e0000063a08000031cec0000390ba00000c68b00001a48d8000031a500000992f000000c73a0000164a5800000000000005927a00000c67300000e3860000031cf800000000000000c5fd0000123c18000031a3800005927c0000349c300002250100000319d8000018e6c00004c90f00000633b000007210c00006939e00000c7470000063a080000b252c000018cf800001c8450000063a38000031874000018cf600000c69a00000e4240000000000000018cd800000c60c0000062fa0000000000000018e8c00000c7570000224fd0000031d1000008957e00002c94600000e3c38000031d240000390ba00001c84600000e42c00000b21f400006939a0000000000000000000000031a44000058ffe000044a0f00001e3d60000000000000018d1600000000000002654000000f219c000018c1200001c84300002255e0000031d34000018ebc00002c7940000063a1000000000000005928c00000c75e00000639e00000b1d2c000018e9c00000c73100000e335ee540f76fc00003907600002c82000000e3c780000721600000e9a0c00000c74e0000063a200000d227400000000000001c84000001630f8000031d10000059278000044aba00000000000000d1bcc000018d1a00000000000000e3b60000031cf4000018e5e00000c67800000638a8000031d30000018e7600001c83e00000e3c50000031d54000018e6800001c6480000063a280000d2714000018e9600000c74300002e5510000031a38000018eb200000c6750000063030000071e28000068fca00000c73f00000634200000d277000006939a00000c74900001a4d78000031cf40000690e400000c73700000e37f00000b2504000058ec6000044acd0000000000000031d18000038cc800000c75b0000000000000031d300000000000000000000000225698000031cfc00000000000004ca08fae4d8c3e8000071e2000000000000000c6170000000000000031d34000018c1800000c7430000063ae8000031ce00000000000000349c20000063428000000000000048f0600000000000001640480000b1d8400005929c00000c75200000639f00000b2230000018e8600000000000000000000000d26d8000018e7c00000c7500000063408000031a74000038c1e00000c66d00001644280000b2528000018d0a00004ca8300001a4828000071e0c000018d2600002c89d00000633e000000000000000000000000000000000e33e8000031d4800003909c00000c75800000e4260000000000000018e9a00002c71900000000000000115f400006937a000044ace0000224468000112b54000018eda00004498a00001a3e780000319e40000b93ce00002c9470000000000000031d2c00004900400000c73900000e4288000031d1400000000000000c69400000000000000d26c4000018c3000000c73f00000e4278000031cf000008956a00002c93700001a4820000031ccc00005928a00001c77c0000063a280000b21f0000018e9e00004489f⟩
def bank7 : Bank := ⟨1217645,85,378,179,631,9,39,
  0x1c5ac94a8014819010480e00009601418180100e08338a5183704825da5317801e6012a804f202000045a0000d1000a10605408484280400079619c0001008240a01010ac00010508c0a371a95c0216720040020058040600888003472168000807010080519000001a08038203c36148950600008240003170185a0f06001d61200001983d01d64420c31000b404010041202240126e140180012020c03c0e0f008000005038031e527a0080e0664000000c00098062902864a44003c6d240006a001a0500854da00,
  0x638f800003491a80000390f200000b23e200000e396800000c7db0000018e6700000721a800000638e800000c7e600000390f000000b2362000016478800000c6b680000b90fb0000031fd60000063fc80000446c600000390b70000031cac00002e53e40000349178000018ff3000003203000000e437c00001c73b800001901d00000721d800000635b400001c8768000018fd60000031fda0000063fb80000449b880000b94db0000031fd2000016473000000c6b60000018fe40000031fa20000063f4c00000c7ed0000038cda0000031fd40000063ee000000c7190000018fec0000031fcc29af83ee8000004c9ef80000591d10000071ebc00001647b00000449b78000038e860000031f760000163da000000c7d980000b94f400000721d20000224cd400002c8f80000019006000013247a0000063fb400002c9040000068df60000031abc00000638e000000c7f38000018fee00000d2454000006394800002c8f500000591b600001327d60000063eb400000c7db800008936c000011217a0000063fa400000c7f40000018e4f0000031bfc0000264f9800003493b0000018e620000031f9c00001a48b80000347d60000018f980000031f3c0000063ecc00000c7f200000993e90000071e6c0000063eb800004c8b28000018fdc00000b235400000e43d00000448f10000018e2e00000b23ce00000e3cc00000447d08000018e2e0000031fc8000016412c00001c8720000058f6400000721d00000063ed400000c7f60000018e320000031c640000063f3c0000449980000018fb300000b1ae3e72cfa5e0800000c7368000018d640000071e9200001a3f8800000c7f48000018fe80000031c6800000e438800005ca688000018fe300000721cc0000063f7c00000c7f50000018fe000000b23c800001a3c240000347ef8000018e2b00000721580000163cb800005c93380000993e40000031c9400000e42bc00002c8d78000018d670000031aba0000063fbc00002c8f480000390ef0000031fc400000638bc00002c8f10000018fb10000031fcc0000063f1c00004c9170000048d1e00000721be0000063f0800000c7e500000992280000031fce00000e42b40000449958000018d5d0000031f580000063ebc00002c8f38000048d6f00000b23580000063e7800000c7ee8000018d610000031fc00000224d8800001c7978000018e4400001122e800001635bc00000c7ef0000018fa80000111f080000264f7000000c7d700000390a40000031c3a000006356c00001c8538000038d210000111a8000001a48a400001c85500000b925d00000d214c00000638a400000c7d58000018e280000031c580000063f7000001c84e8000068fd900001126c0000026390400000c7d60000018fe200000721bc00000e436800000c7ee8000018fa70000031fb0000000000000000c7dc800000000000000719c600000000000000000000000018e1f0000031abc0000063ef0000000000000005902b00000d244c00000638a000000c7f70000038f3b0000071cbe0000063ea400001c86c0000018fea00000d24480000224de80000449ae8000018fda0000031f4c000016469400000c7278000058e1b0000031cd00000063f5000000c6ae8000018fa400000b177e00000e30a4000044991800000000000000b1c38000016409c00003474d0000018fd70000031f440000063f640000448d280000390d90000031f4e00000e427c0000246b480000690a80000031fb400000e32a000001c87400000591d300000000000000063e8800001c6708000018fb200000d1faa0000063f680000446db8000018fa000000d2442000006389800000c70f80000991ec00000b234400001a496400003473100000b90e500001126b00000063f5400001c86b800000000000000b234a0000063fe000000c7ea8000018e0700000d1c240000063ea400001c87b80000000000000000000000026488400000c6b9000000000000000b2340000000000000000c7eb00000590210000031f3e000006388800000c7d3800008935600001d24c80000063f4c00002c5c10000038f1f00000d214600000e429c00000c7118000018e6400000721a800000e39d8000000000000006921c00000000000000063f5000004498e0000018f9d000007213c00000000000000000000000088f5d000000000000001646740000000000000018f990000031f3c0000063e8400001c77280000993d000000d24340000063f4000000c7f98000018f8700000719c0000016475400005c84500000390980000031ecc0000063870000000000000009902c0000000000000000000000000000000000000000000031f34000000000000000c7cf800009921d00000000000000162fe4000000000000000000000000b1ab4000000000000001c78f00000390640000031c32000000000000000c7f70000048d24000011232a00000e426400000c7cb8000000000000011262e000016466000001c84a80000000000000071e32000000000000003490b8000000000000000000000000000000000000000000018fc7000000000000001a485400000000000000591960000000000000000000000000000000000000000000000000000000000000001c8498000000000000003200800001a3aa800004c90b800000000000000d17e000002e49ac00000c7ca800003908e000000000000000000000000000000000038ea1000000000000000e4240000000000000000000000000000000000123f3c00000c7c88000000000000000000000000640080000000000000018d7e00000f1dba000016464c0000449890000000000000007212800000e433c00000c7e780000000000000031f88000000000000000000000000000000000000000000000000000000000000000000000000000000000016472000000000000000000000000000000000000000000000000000000000000000111f5a000000000000004498780000692100000071cee000000000000000c7068000018fe80000000000000000000000000000000000890eb0000031f540000063fe40000347f5000001900000000b1802bcf7218b7800000c7cd000006929e0000072116000000000000000c7f500000286c80000031ffa0000263f2800000c7fa00000591f30000071cfa0000000000000000000000000000000000000000000063f9000000c7f00000018fca00000b2372000000000000002c8df000000000000000b1b7400001a48cc00000c6bd80000893610000031faa00002e535800002c8ec0000018e650000071e6400000e3cb400004c72200000390fd0000031ff00000063fec00000c7340000018fb20000031cd00000224d5c0000246ba8000038f5000000721b20000063fc000004c8d5800009941500000719b600000635c800000c81600000592070000031ff8000006394c00000c71280000390fb00000b17ac000016418c00000c6d18000018d9d00000d24800000063fdc00007c99b0000058e0a0000031c560000063f7c00005ca750000018da90000031cc80000063ef000000c7f48000058db30000031ad400000e437800000c7e38000018d6f00000b23c000000e34d400001c87380000b93360000031aec000006357400004499b80000390f8000007216e0000264fc40000748f30000018ff10000071ec600000635e000000c7fa80000190290000031fb400000e42c800001c85c8000018fd50000031fec0000264f680000349180000069245000003202c000006409c00001c8370000018faa000003204c000006395400000c7ed8000018fbe0000031fce0000063f9400000c72f0000088fb50000031fbc00000e3d6400000c8000000038e710000131b3a00000e42a400000c7f70000018fe100002528d8000006365800002c8ed8000018f6c0000031faa0000063fd400005c95300000390e20000031ffa0000063ff400001c8798000038c9d0000071ed800001a3ac000001c66e8000018ff600000d1fd80000063f7800005c84f8000018fae0000031f8a00003e444000004c92a000006902100000b1eca00001647bc00001c8738000018fe80000031fe200001a48c400000c7f1000009901700000721e20000063f8800005c83a00000390ae00001327a400002e538000000c7f700000591c0000011219c0000163db800001c8678000078a6f0000031fe6000016369800000c7118000018d6000000721b400000e3cf000004c7b980000993f30000071eba00000e3d4800000c6b600000591d1⟩
def bank8 : Bank := ⟨2696333,32,222,67,229,7,22,
  0x8822c11141f8046408022ed38900cc1001c3c196001400d0a5afae2c1408500795830844001060428a062c5861410005204c2025a2018a1e38001,
  0x723d11c8f24d24e60c8ab0b18b744980c322f60c8db4322ca2c93a831e104c9bf43231e0c89bcb24d52c943431f601c90507241a0c8ca03233224724432320a49230322b10c8b7c000000c8bbcd227b0c8b20b1deb0c8c0c31e154c9ca8323070c7e34b24620c7864724160c8c64322ba1c6fe0322d80c8a60d25441c7c04b1ca10c7df8000003488a83232a4c9a34b24f40c89e8723a14c99d0724190c8e04724860c786c000000c8c01322041c8234d254e00000111d820c8aa03231674979431e091c903c723083495243226b0c77a0b246f0c8af87246d1c71fc3229800000031deb0c8c44000002c9270000000c8b4d11e1f0c8c14723f60c89d8d25354c9b200000000000000000000000000000c8a0c000001c8f94b24ef1c8f14322f8248518000000c8d8cb24211c838072466000000000000c79b0000001c8ff4b21c1000000322d5000000322a70c8b74322a17484c0322cb0c8b94322dd0c7fb4322a50c7de5126320c8c34322d50c77dd126197498e471c9b749254d1da80c8a38322ba1c8ee832273749894d1c181c90d40000000000031e180000007237b1c8f043226d34783471ee87492a4322f12c808031e011c6abc7238d0c8a84b24cc349580000003497c031f791c901432314000000d25aa2c9239727e80000011267b0c7855d26550c8b5a91fa30c781d126621c8fc8000000c7fa0b24c40c8b30b20101c712c31f190c7a283230a347644000000c8ba512313000000000001c7bf0f1d450c78103227f0c7da5d293e0c8c203227f1c8ff83233a349574723d374a46d323b90c89e8322f14468cc322de449a84b1fd00c8c84b24ec74a49431e271c90b43232a2c728c31fa60c7e5c322fd4c9af8723d3⟩
def bank9 : Bank := ⟨11686541,49,1225,479,1663,9,24,
  0xe001181814010101400000900010050688c00010380008040b0100a07038102004050142c0101014001211804001b008000e0b0c0000004010180000009743210020000a098f02844000315012800108c08120081c08010c03004020180402000d8081c00000001e41000100c63000140007031bc0e06030a800051100c12180f804140d160601202018000c0300020000b0b0f0000d0280c0a000000c3e0000004040d0380428023f8481004148ec700d000040600030204615058140404008100000010040e120d8000a03098244a001783808010100000560101c14000002406330280426000400006250080c02210100400001a01c0400028ac060d0604418011202000450a008c6001207c02220008400070486852040e84816090080c0401008140a040380416000000c0401010001a010180804000000c02020000400020282c7801048380436000541815000544e171d808320d020280400008140e010109806020c00c0008090140807010202a08038040807018303e0116084000b000001200148141a060082004031500c0200010040000068646400060000000008480005068140200040085c03008a8080100000060701898240002804060c0000402050180000240604c0000078101c040081820250004c12260085c0000010080019021080a06030040003048041406020940e02028000204030002405000040c010001c002514004000002804001301838040b008000001,
  0x64b6b2e512c3e53b2225093164eb80e4e6b064657164d660e4d99064d58064c5e064c53264133064c6e164e4b064beb1a3ed9064d630e4d2e064c4126517c0e4d632e489c164e7c064c4a0e4d8e1a4896064d102e47310000003e5370223892064c8d1a4fe12650300e470d064c7b0e3df63e5375064c711a4ef00000002e518e0e4d43265063064bcc064c070e4d25164e27164f0006474a064d2c0e4c7e164e7306462c3e53ad000000064c69263f3c064c3b0e3f14064c39064c27064d190e4cf00645fa0000001a45ae064674064408064c2d064cfe064c95525001064c8c0e4468064c5c0e4ea3064be6064d59064c2906433f264a9a0e474f164881064e11064b73064630164f03164ead000000064c77164e751a38fb0e3e0e064d3806465a064cc6064c04064c283a4dd8064c90265053064d0616408900000026505e06465d5656890000000000000e4d461a4ef70642ef0000000000000642eb0000002249fd0e4d77064cc10646488e573a06420d064d430e4d3b22408b0e475d064c3b064585164ea8064cd32240b41a4faa164ebb064bc3064bf8224f78064c7e064c673e52ce064d46064c54000000064c905e486b0e4e090e3c7e224ee80a3e2706468ab2528c0e4e3e064c6c164f1e2246ba2246bf16482506464806458516448406464a0e4d411a4e96064bfd1a4fd906464d3e52c9064663064c7f00000000000056573b5e5709064c34064c6c064d130e4d7606464e0e3cce064c4d0646333a42ff0e43844a3daa1a492316489a6a51ef0646c8064c1d000000164e664a54d11a4f1e0e4e6d064c8b0646351a410c000000064d300646600643302249df0e4d342246b24a4704224fa80e4d1e000000164d4d1a3df0264042000000000000000000064bf9000000064d1d064c8b164800265021064d1b764c0b164e0c064c36064c790e4d130e4d31224f6c4a4b970e4d4f0e4e363a52fb264b25064c382e4b7f3e4d40264a6d164e63000000224fad0000005255020646c22649fd164e33064c43265173164e130e47621a4f06000000064e130e4e26164e7306466c064d6b0e4e3b064690000000064d4a0e3c2a064c4a0646b7064d8c064c550e4d0c064c58064c45064d6d2e52ab000000064cb20e3d392651630e4d4a06462d06438506473a064c5006467b163f6f164e53064c35064c252651703e54101a4fc0000000064c10064c935254fd22507a064d4b164e0e064d4b064bee2e5175224f69164f92064c5e064cd10646b7064c8e0646680646680e4d7b3e53940646241a4ee31a4ed73e44071a457c0e4c835247e70e4d3e064c752650101a4ff1123e8c1a4e143e44fc1a48f9064c22064cad06434f0e4c96064c0e4a460c225015064c704a4bcc064b7e064d50064c401a4fc82e5170064c0f2250214a54c5064c9b0e472f064cad2642640e4d5e064d400e4c69164e50000000064bfb0e4713523f50265045064d59064c77064681224a32064c9b225073064621064c50064c31164e881a4ede000000064bfb064ca8064c77064c490e4c7e064c461a45f6064c892e4868225010064dfe064be606466826496c0646532e48454a5553064612164e490e4766064c2b164d6d0e47d2064d90064c4e064cec0e3c623e5359064c10064c66264170064d0c0e46ee0000000e4e2556482500000006468f064c19064c53064bfe06460c000000000000064b864a54fe064c8b0e4d28064c26064635064bf61647c20000000000001a4f0516484a064d2a06434b22504106469c265029064c7b1a4e7d064c690e4442064c341a489a064c960e4c78064b81064c990e4da2064d30164756000000064d3b164f8e064c410e4e3b2250692249b32e52862639f22e4b8a0e4e54123ee9164e7806432a3a54b10645e7064c36223fae06436c0e3e1b064c605246b41a4ef90646751a4e0d26501e064627064c81064b70064c72064d440000003a4a12064d04164f7b064c51064d332650243e52410e4d6d0e4d2106436a0e4d3606430c0e4e1d0e4e071a4f00000000064c540e483f1a4e75064c2a064c31064d260a3e410e4cf30e443a0e4f260000000e4d280645e4224f020646122650080e4f130e4777164d34164952064c33064dc61a46c8064d73064c6d223840064c5b564639064d52064c911a4e000e4754064c2c000000164e430e4dc3064c992250be06426d26514a000000064328000000564761064b49264ffe164e902e525056513d064b89000000000000064dd34a4e8b224efd0000002e52920000000000002e4b8d000000064c750e4785064b99064c632251063e537b1a4faf064b650e3e4e2e484a2249c23e53480e4e73064c2a1a4ebe0646600e473a064cb8064388164e7b0646a21a4dfb224f94064ccc0e47681a44cf064c940e4c6a164efe000000064c0e0e4e71064c57064c943e533e3a49cf0646744a54ac000000000000064c2d2e524b4a559e064c680e4d930000000e3e27000000064d4a064c4500000006468006440f064c705650ac064c7a0e44624a4ee81a4e6b064b830642b23e53401a4ec50e3c0726474c064cb3000000064cf3000000064c090000004a55510e4d9b2249e8225008064b7106434f0000000e4d450000002250ff06435d064ca15635dd064cb3064b6d264ff4064d98164e89064d77064c30064c22064c130e4dcc064c722650211636b8064c5e0e4776064c8500000026509e064666224eb606467d5246a00646630646a7064b9106430d1a46a8000000164eec1a48981a4fa706461a06467a064c0d064c590e3d281a3fa90e4d4e064c502e51491a4e64064d110646a80000000643003a4cfd0e4dc706453d0e4d40224fe90646c00a3da7064c1b4a54e0000000164e8b064605164f5e064cfe7653fd1a4e5c164e72064b9b565730164f753a52db000000164840123ead064b89163f1b0e47fa064c4d064c70123dc60e44530e47030e4432265036224fe6064c3b0e4d89000000064d90000000000000064d2b064b570e4d54000000164e6d0000001a4fc9064c3826500b2250230e4d080a3da21a4deb064c7806468a064d0d000000064c06064e380e4d460e4dee3a4a02064c3b0e3d52064c18064c8d163fa0064d400646543e49900e4c81064e2c224ee9164e410e4d442e5280064b950e40220e4e93064d7b000000064c7816488526513e064620064d1e064c03064d39064c78064d3b064d6a7a4ad01a4de726513156563e164e310e3eab064b4106475806464e02428f264fe53e4d49164e5b1a4edb064cc3164f6d064b70064d57064c630000000e4d81000000224ee41a4ea84a55d0064d280e479d064d3b0e46f20646ff5e486f164f540e47970645481a4eb15e4e3d2650b70642853e5481064c76064c73064c110e4ea226508f0000000646290e4c514a55000000000e4d3b26471a4a54932641353e447f3a537b064c7b064c43064c3e064d192e50c63e528916484f524fcf064c61000000164e140e4e180e4e46000000064570064c933e531d3a52f54a55cb5e5147263f66064c1e2e513e064c2c0000000000000000000a3e122e5163064349064c610000000000000000000e472f0000001a4eac064c09164e56064c69064d1e223ec32e4780064cb3064cf80a3d44064d7f164e272250e6064b58163e8e2647200e4c4c2e426802326206453a064c880643073e5284064c4c000000064b78064d5e2650a122496a163600064bfa0000000e4cce264a6e064c453e4d880e4db306463f3a48ca0646bf0645605656530646085246dc0e3e4c264039064c64224fd01a4920064c6c1a4ef2064c590645ff064b54064bf41a4f8e2e5177000000064618064b431a4e9b064ca71a490f00000006472f26501b00000000000022500f064c49064e3b064c950e46350000000e4c46000000064c020e44a516489d000000000000000000064c400e4d3b0000003e457026507b0e44420000001a3eda0646150e4d5b000000064c570e4cc91a4883064c2e064603064c8b224fcd064b700000004a5486164e59064c220e4cc8463ce8064b3e0000002650ae0e3b6600000022500a2e51700e44793e494006462c5e4dda0646a2000000064bed3a53de0000000e4371064d49224fdb2e4c0d564fe0000000223786064677064c0f064d642246e006467a1a4f8d064cf406438a1a40b6164f49164f4e06468c0e4d91164e282651401a4f42064d832650a32e52670000002651d0064c86064d41064c242650a9064cc8000000064677064d221a4dce164f3e000000164e180e44380000000e4d2a00000006433a064c3f265125525575064630000000164f540e3c162e521e064693064c4a0647080e4892224ffb0000001a4fa80642af064d3e0646025255f31a48e75656440e3e1f064c28064d70064c402e521926513b064c9f0e4d3026509e224ef0064cb70e4c380e4e1e1a4f072249f0064c860e4e890e47721a4dc9164f7b163d0f064b441a4e8c224fdb0000000e47cf064c80064636064cfb064cfb000000064c25064c4806429d1a459d064bfe2e5166064cb71a4ee1064d1b164e4906421c064d460e4d69064c4506455d064d18064c131a4f0c064c81064cb8064c50000000064636064692064b5116380c1637982e514a0e4d2e064bfe000000064c68064bf00e4d94064c81064b502e527602429d3a52942250cd064d68224101224fd6064c98064ca5064650064c3306461d064d45064c3e2e4807064da8064c6f064c53000000000000064d662650880000000000000642550000005650ca164dc6064680064c2c000000064c7b0e3d4616500c0646080e3e74224fec3a4d32064c08000000000000000000000000000000000000064c4b0e4e09064b3b0e46770e47a0064572064cf01a36fd1a4ed9164d98064c83064c1e264a760000000000000e4d12224a261a490e064ca31a48e2064c30064d38000000064c2b064be9164f432651ae2e4b480e4c75064c8e163e8b0e4d950646840e4f2a064c273e545b0e4d4600000026495a0646032250c5064c1b064c09064d7b064c59224fb40643210646510e4d5722406906444b2e51573a49f1064d5e1a3938064d2f0e4d22064cbb26509506466f064bf6000000064c8e064c6b0e44473a52c11a4f2e0e4d89064360064cdb1a4f2200000006425822497e064c46164889064d491a4eae000000064c5b164477064d4b2a3a4e0646cc064b53064bc916481c1a5013064ca906442f2e524e4a5510064d8b064c46064b63064cab0e4d232e51bb064cdb000000064c77164f25064ca3064d280e3eee064d0e26505b2650900000001a40724a4c103a44a00e4d78164e3b0e4d08064c911a4f29064c3626510c064c2a064c490e4c6c3a53be000000164f3b000000064c31064e49224fe20000000e4d4f064c86064d250e4e26064c94064d091a404b16477a064b4e1647f2064cb0064cc2000000064c270e4e28064d7806471d064c21064d5706463e2e52491647f7064c00064c9e0000000000000e4e70064d7b3e544f224fb1164f2e064c181a490506466b0e4d73064c49064c71064c5b2e514d4a55490e478e064c2f0000001a4ec8064bfa0646b6000000000000000000064c9e3a52c322467a5e4e7d164e052236db000000064c611a4ef3064d26000000064c7f2e4b610643b5064cbd000000064c8c064b38064c562e4bfa000000064357064c51064c37064c680000000646320e4d66064680224fac164f1b463ce5064c13064c56064375064d8f06466e06464e4a5503564736163f0c0e4c4d064d4d0e45121a4ea1000000000000064d2c064d7e0646720e4c6b0e4da71a4dd0064c6a0000000e4d810e4e68224fee2e39bb0000002649ef064c8c3e53cb06467a064c17000000064c870000000000000000005e40b20e4d730e47073a41cf064d6b1650581a4866265053064c8a00000006465d0e4db20000000e4cf90e4c48224f9e064c77064d7c1a50010e47490e438d064b50000000064d5b064c12164e95064675064c63265195000000224fd30e474d164f22064c75064c8f2650490646060642940000000000000000002250ac3e538e0642fd000000064d45064c633a52a8064b3e224f9b0000000e4d3e000000224fe93a4cd60e4dad064d161a4f7e06432e064cae0e4d271a4f15064c52164e8e0e4d09064c820e46680000000e4d703e53c6164f19163e46064c40064c701a4f090000002e513e0e449a064c462241df1e400f064c1e1644452249dd064c8a000000564ffe7653722245c5164df60e4458163d59000000265077064cbb064c5e3a5311064d72064d30064d512e4805064ca9064c1d064c9216489d2e513b265109224688064bce2e4b45224a220e4cf80646da064cf01a48f60646f306470d1a4f10064bf6000000224a1a064c6d524fba1648521a4ea3064c18064d483e4d25224fc91a4f76064cbb064ca9064d0c3a4cc306464e0e4d900000000e4d54765440064c30064d1e064b356a52ba06445a064c11224a41064c7b0646bc064c382e4b4c2642763e44840e4e570e439d064626064c094a45e0064c85224f983e5436064c4d064c7b064c161a48f52e507b0e3c62064c4e000000064d1e2e522e064bf33a4ceb8e4e0f000000064bfa1a47c8000000064c9b0e4d8f0e4d8b1a4eaf0000008e4d730000000e4e860e4d60000000064be1000000000000000000064588064c66064d76222f9d064c730000000e4335064ca4164e7f0000002240cd16407c26479e064c98064d3400000006438406466c1a48ee224fc1164532000000064c012650fb0645f4565012064cfe064c4f264a67000000064725064c86064b5e000000000000000000064d13064d65064d363a41b60000000e4e4f3e5399064c730e4d4a000000000000064c513e52730000000e4d53123eb60a3dff2249820e3e54064d3b064c21164e2c52551b064c0e3a53a6064d36⟩
def bank10 : Bank := ⟨20757252,82,286,97,331,7,25,
  0x1a18002801048127ca2632a0018019020849a101168d1e0c1000030000b45c01e06005840400b080c2818e00b0680060cf030e141e85e204051a4da070e8420c4c30295181c1ba166400e0400080006c0015800c06,
  0xd2aa9c0000000000000000000325034192b3874addb0e55858000000000000000000165507032a07819383a0ca80e0654b09d2bf2039548c7c9cc4525964072a1b0394e3e0ca9261a55f0c92b634392c70348c740652f2832585129650a4cab7c000000352a90439524e1c97783e56b103257f8394df234a87e0e444800000001950f80ca9bf1a56f61d2bb98f959fc94afc60654e08d2ab98393b280000000e559180000000000000ca61c1a54c903278901950b00ca7b40653e1872ad141950060c9ba23a518a072a248595bec449fa24a51ef0000000393a482cab520000000721a9000000000000000000000000001952fe0ca8250654de0d2b074f95c6a44ad55065499032a57ce95c0c0000002e577e3d2a6d019519c0ca9c50653c90329fa41953460000001645868b2a8a0193a620000000e54948326dd41951160ca734000000032a7541939ae0ca7a32e56f1932ae552962160ca939064a1880000001954d20ca99600000000000001951a274af63064a18112aef0192aa21ca9980653c7912baa4390dba0ca9961a557f8d2a83c1937b61cac450e54410326ec49934760ca605064f1e832a6fd79063c1c86ba2e4d4a932a814194f4c0c9b5456591e8d2a76019542a1ca9395258988329c5c59578a1ca93c06541d0329e989953421caa961a54ef032aa206955720cab581a5431832a7141934a00c9d3b1245600d2ad38395084ac8fbd065313032994469538a0c9a251a561b1f2bac869405c0ca745064e73032a52c39511e5ca0276a5ab38729b08193770349e010000000000000194fea2ca9821a55900729d800000004cabf50653cd832aa4c1937ee0ca9de4a584e0329e7c3951840ca8ae06542a83299b01951844ca251064e7dab2c414194cd21ca9234a523a0d2b0be1953a00ca92f0653f303272b43951ea0ca97f52508e93282705952cd1cb8e6064ab1872a9fc194f04f4b7390654f90b2b1e439558a0ca8590655cf0b2a8f03939021c97255648ee0329cb5a96cb21c8cc30654a1032a59019507844abd51a5654a52caa4194e9c74b0132244918d2a7389941781ca73f064ea0a52ba541956b61ca8a5064e34032a2e4194ebc749b902e56ef0b2300c1954841ca8665259e10000001794fba0c9b66064dcd0000000393ab0348ffa00000000000000000000ca7670e5383000000129616a0ca9fc000000032a04400000000000000000000000001951bc2cab5506545c832a060394dc00000008e5c7f8000000f959ca1caa154a5936172bab01952f200000006548a872a680195078a4b14b2e572d872ad7679760634ac482e50bd93285e03955902caa553e4f2eaf2cd8c1954581caaa6000000072a5540000000ca8550e4edc0727460595bba0000000000000000000b95c840c9655000000032a1541953580ca8692a3f860727424194fb61c8c30⟩
def bank11 : Bank := ⟨104425637,141,718,331,1123,7,27,
  0x1bb05201c4a60c0011122502050228006000010900000020c601800a081a108241bb2a00680081400116180a0041c00a0c0830e077c58b24001080a00a10249868604103a90a085052c0008004280805620000021400222400000a3099000b003600642910000003021420004041880a140981e14003461800436182820c0c300541c201440090106f442700b5323046c2893e0d082121cb12002c08d0e6c00f0a882010c1439710080005600e8c00703820038f000400305083c9930c040830878008220410802007023610608220802a0610722700490004000009619882001480104142280004500080488c9c0000b00259844cac0002a3f22b5de5780220065f1e000054804311045c712140d585043980a08089801871c9c36082850060000,
  0x65c4551cc1ec8397347032e44c225c6440cb99a81973ac172e8400652df82ca657059730e032e6665e5ebfc2cba9e81974c0032e692165cf180cb9760e97497032e6cc06566dc1cb929b098a56032e7bc065c8400cb9200000000032e6220e5cdb0bcbe1a899759e072e110065cd741c9be2019725d032b64a0e5bfbcd4be7c019717b352ef9e165cfd40cb9b886971460b2e4be265d53c2cba631d926a2352fa7c3a5d22c1ca5d08195915252f822065ca401cb92009975e60329bf6065cd1834a6ca819732e032b1601a52f841cb76301972b7032ee3e16560581cbbb78196f8000000000e5cc9d3cc2888000000000000000000000cb7bf00000000d2eac80e5bb00acbd44039729f0d2eb4c165deb80000000000000132efda1a574f124c2371497c751f2eb8000000000cabcb0f978f7032e65e0e5cd18bcbf540194b5d032e4e400000005cbc8b0197258072e98c6a5fe200cb94c9297b8c032e518065bd941cb9378195916032e6860655ed8a4c007819578d052711e6a5fe0444bb0c089758e0d2e28c3a582cc1cba21869737d47309dc00000005cbdb781970a5032ebea3e5e9a82cb9f301973ad000000000000011cc2150694f36172f1b4124c3f00cacfb8197193132f49e000000094bd779797a820000000065c8c434ba618197320032e340d6625202cba1a9e9819f072edee2e4cfd034a5ce0195a6503295245e5f4380cb9a68e95104032e5d80655d800cb8c30197217032e5484a5ed740ca5c68000000032e5c0a661c2000000000000000000000065cac40cad46099734e032b44e1653738249876b298af8032e57e0656efc00000001970fe032e51c065c7d40cb97f01975bd0000000065d7b40000000394a8d0b2bb56165cd240cb9f90197375072e7de0e5d080000000000000000000000e5cd00acbe33069795d613157422575f54cc39505978f7252f4800e5ccdc0cac970195b651d2f32c7a517f01c963f3098a3d032e3be000000000000000000002b300e4065cfbc00000006975e10000000065cc985cae9b1e97c46032e55ece62d744cbae3019733d032e58c0e561fcecc09b81972e4032e5ac065d5e00cad1f8397405032aedd165655494a9b0019721c032dc2e065cb401cbb618196edd112b8c8065d9fc0cb94324984d70b2b6f4265d1e034bc471497c37032e5f0065cb880cba100395a03032ae782e5e1744cb9270e978c71d2f46e16566fc0cb977039748f032e64cb260fd494bdd70197344172bdbe065cc2874a886839724f032e5fa0656a900cab6f0196f35032e22c8e611c40cad768197227032dccc065cc8834ba23019720e072b6b84a5ef3c0cbb7f81974ce2b2f82e165746c94bd700196ec60b29ddc76566fc0cb95e819733d0725e2a0e56a9c0cac2f0195583032a7ca065cedd3cc3db8397506072df00a650c640000000000000132edfc06562180ca5620197285032e2de0e5cdc82cb9660694cb6032e6103a5e46444bcb315955dd032e54e065cb5c1cb9d30993bcd3d2ce78065bd213cc20b86978e0032b6e8565e6381cba568595d42032e62c065cc300cb9978197162032e5b20e5dff80000001d97cf8032df04065cb000cb99f0e94d0d252f550565ffd40cbb632196a34072e8d4065cb540ca5868597827032e4800652ed42cb9d03095144352b57e225bc382ca6530194b1f032e5fc0e5ce7c0cb94001959df072adfa00000000000000396fcf0000000065c9980000001493f75032dbc60000000000000239488000000000e537240cb9a4019728d4f3058c0000000bcbf0100000000000000265e0f42ca8880195ac51f2c42a065c2cc0cba0e86971f2252f66206558e4349bbe0895f5e07295fa0000000000000019598e000000000000000cbae181971ef112ed6e0e5dab80ca56106973c91d2f304165cf001cb963019765b032e23a4a5f9e4000000069716800000001a5c788349db20000000032968400000000cb9ab8194cc50000000065b8ac0000000000000072b61c000000000000014964a50b2e83600000000cb96788972b5172ef92065cb941c9c7e859778d000000016535b564c48e85974860000000165d7a00cad978000000032e06e1a537801cba6f0196f52000000000000000cb7b701972f90b2e9060e52f2c94bca315954a4612cd0a2245c280cb98ba3983950000000065cc140cb9ff81972ab613158800000000cb96624980bd112eb6e4a5df780cb70b9a958850b2984a165d7142cbbd50393282072e77400000000000000e96196000000076565b80cacfe81971e0032ec3e065bc140cb9761a97fb40d2eb14065c9ec0ca7828b977c6352fc22065c1fd84b93b83973220b2e94c065ccb81cb8a30995f3c07260d800000000cbb4b83974d9032b71c065ca8000000001972ae0b2e9dc00000000cb90e9797c08032e7940e5cdd400000001958e5132e6fc3a5e6580000000000000032e58c000000000000001973ee0b2e9d83e5c9b81cae0f9497fc60d2e39800000000cb77e85970b70d2e1cc5e5f8dc0cb91a8397476032eb2e6a5febd4cc339019724f072b08e225bee80cbb6481972fe352f6082256b900000000000000032e35052552f40cb8de800000000000001a564fc34b9f7819731b0b27808225c7800cb81b9d983e62f2fb8c065c39834ba5e8997860032aa2e0652e4c2ca6d805936ac172e398165d7000cb88981971a40b2e810065cc580cb96303975100000000065bc5c1cbac40396efe07275823a5e4004c9cae0197685032b3dc065d14584c52380000000000000000000034bafa889729e032a66c5e5f8f84cbba41297aba112ec80065b8540cb97e8597548532deb63e542387caf1c889736c032e45cc2618747cbcd888975ef032e71c0e5cdd4d4bf9b8597420132ef2600000000cb97c06976ba4930b00c2594f40cb98b81972f70000000165ce441cb9918195ac50000000225db980cb7950597502032e07a0e5bfa01cac1e0000000032e808065cc680cb9778e979fa3b300ba265dd0c0cb9540594c56072b37e9256a5894bd1b8196e8e0000000065c7c8f4bfd31596294032e5f0065cac400000006974af67313cc3a46c7c0ca54901959fc0b2e2344a5f9802cb81e83974170000000000000000000001974000000000065c9000000001297797032e83ed66379834ba318000000000000000000000000000993b00032b4e8265e09034ba3f0697659032e60a065ca7894b1cb019727d0d2eb88525ee1c0cb9c38194c000b2e2de0652e7d0cb50e06973c90b2e1a20e5d3142caeba8196f3d03297ee0e5d24c0ca57e8b978802b2f6a6c2623182cbab11297a3d1126488065cb010cc11a0595b711d2ebeaca4b4f034a472819710d032e6fe065c6782cb923019733703290fc165d5b80cb77d0995f34533132e06567a00cb8230196fc01d2f0ecce61e6124c2170594d0500000000e560142c9cee9d97d4c132efee2e5e0941cb99e819720803296f20e5712184b16381975ee03297e2225d87044a75c8197686032df0a0e5d3004cb9af85974851d2f2fa265dc180ca5293298cbd032ec6e165d2340000002196b931d2f9dc0656b905cb9fe819768843304de065d9180cb99308976600b2e81c0e56a781cb9f6ac96e8d032b67a225e10094bcdd0194a5f352f6b4d6547d40cacaeb0985e0032e3a0065bb00bcbc8a8394b87072e8360e55fd41cb9f30595c2b4f30e0c3e58a940cb91d059501d132ed8c065dae80cb94b8694de5072b85c0e56bdc7cbc098396ed1072ee44265d8c4d4c0230395c2d032e52a0e5dbf874bc7c819712e032e4bace631980cb97e0394aee0d2ec501a533ac74bc8f8196f08032e22e065be5d3cc2ad819730c032b5f800000002497d48493435172e62a1a536740cad7981973f303293b40e5d2381ca66685975a7032e5580e5cea01cb8f30e9614b072b60e065cb302cbae301973c6032b4dc4a585d07ca9d3000000000000000000000349b968195616032ad384a5e700000000039748e43306cc065d33c0cb98101973e6132bad6000000094bd9700000000d2e6801a5caf44cbbbd1497e5307261b800000000cb9e783957c5172f01a86606dc44af3b8195ad40b2e64c065c83c1cb7e78995dd5032e404065d29cacbe7003971750b2e8101a5d6b01cba0ba39837d032e5e40000000000000019562d032e430165d8f41cba859e96a2b032deea065b8f40000000000000032e71c065c6f40cad9a0395a141329fca065ca3cecbc7f8b979bf00000001e4caf834bafb8196f6f0b2b17e0652d3c0cb8a98195685032e42e566002c0000003698d14292fc9e165b7001c9c848196f75252fa166a5f8e00cb91785974df072e780000000044aefe019599d0000000000000074bc3e0292df0000000000000000cba2b81971460b2ba7e0656a3c0caa6d019727f0b2997e00000001cacc381973e0032af7e0e5cd000cb9bd1297943072e86a1a5c90034babe8b976e9032e6ec164e3bc0cb9c00393741112ed22065caf40cb927a496a6e032dd80065c4d44ca8028196edd0b2ea923a5e4bc1cae2e0895db9032e68c065c9b82cba3f81973c60b27048065ce9c0cabc201972b70000000065daf40cad6a8b977e60b2e9c00e53fc034ba3b8196f8800000018e5a29044b97801972f52b2f78000000000cb8870397358032e33e165cf980cb9d4219813a0000000065cad844bae7859701549303440e5c6382ca4db0397446072e0fc065c99c0cb8fc0197216032e410000000000000001970d6032e80c065c7580000000197366292f9e0065c3b00cbaf78596d8e032ecf20e5cb407cbcd70000000032e820065ce880000000394c8d072ae9a165d1c80cb9231e958fc0b2ef8056592dc1cba8d0195b2e032e65c3e5df000cb79e84934ce032e07a165d37c0cb9e306974dd032e36e065baf494b10903973b6032e6f41a5d5300cad53859487f352af78065c9fc2cad96819738e032e7b2165ce180cb9fbb398c4d032b1e8065dbe42ca86f0396f1d0b269860e5d0200cb76783977ec032e244065c50034bacb80000000000000065cf680000000197360172ecd8764f044acbe960194be5032eb8c165ce140cb8979297b743b2fcde1a4e3900cb91e8694e3c032e6ee165d45c1cb7c3019730e032e5de065cfb80cacfe8594c2d032e41c065d2e80cb7100196b7f2b2f95c065da380cb8e005974bd0d2ee804a58ee41cba1006959f4032e43606529600cb9a18397146072e7fc9e61f6c0cb59b81973ca1729f92225d8182cba1b8596f98433017a6a5fc901cba6001973c0⟩
def bank12 : Bank := ⟨158529879,49,155,89,307,8,28,
  0x1010a0d012732010802030800032705010e360201001b020301028d001a080006030000003d0507042a034d004703001913000e020600100207030c0606141e02023d0105200e010f290600030114050f0102961a3d060100,
  0x32f35c0d31e3903322e903322c7032ee490332ae603323da0331f9e03323663b332472532e610731ee6032ec35033230b0b2d224073245d0d31dbc1d32ac659307460d2efee03323a81732069032efa70731c87293270703324a22f32dc7032f1490331db50331b7503323da0331e250331cbf2b32d66072ecb80331f080731c0a033224a032d459032f3430331f080d31cd03b300ce1731fec0732444033232307320850d32d9013322b80331aaf033226c0000000000000000000000b3237c072f48e03323341d32987032f3dc0331e8b0331c9e172f8d903323871d32a7c1d329c4032f2c60b2cfb44f333a80331bb90331b90072eb1903319da47333950d323ca03323f0172faec0d2d50f61335a50331b0a1d3233f0d2d743073234a1d329473d2b8c803321c7113262603325b50000000893102100000001d3251603323dd0731f8b032f5830000000033253803322630b325da0331abf00000000000000000000000000000b2b0c5033276035330140b329640000000032f5ec00000001f2fc77000000000000000332329033224a112b0711d3249900000001f31e1a033240a00000000331bb5033275b113235a00000000000000000000003323b5033238807324bb6b33c440331bc507324f883313060000000000000011318d60331d43113303900000006d33dba000000000000004332b90032ee580b2abdf03316a86d33e37672f5ef032f3b603323d461338fc0b325706d338b600000000732bc700000000331f3807320aa000000003323bb0b32a0f000000003320e4032f5210332307033253203323e90332578072f41207324660000000133226f672f5b807323d60d3225a2532cea032f63703321440331d0703322ca0b325e9033261b252ab0f0331faf03326b5032d9e31f3299e0000000073248a47305b40000000032f37707326e10d325a51331ebb13329440b326e7000000000000000331fc7000000003323a203323c40d2da8600000002b2f3372532c05032f44900000003d32cd9000000007324ab1132ac703323f503323d711327b803324b52b330b503323e60b324d60331c1d03323872b32eb52b32544000000000000000332b38072f6316d33d5647301c903323161d3295a172f9a403321e60331a900b2df3a03322c31331f934f301960d2f02407323e96133ce41d2ae2d132f921033238503322a40331ae16d33dd30b3281b29334663532eb503323da07324476b3401903323690331bb9533371207324a603327171731e971d32b761331e780729e040b325ed033235d0b2f8080b325da03323e9072f5a4033225703322440b2f4c62932c0e0d321f803324470331a1a03323470331e4a033207f033228403327a50731d4a1d32c662f32e447130f59033232b0b3275a0d32d57032ee37133279807325b8593384717328c803323ca0331b690d329280731b504733438972f95607324da072dc850d31786112cec30332415032f3d9032ea5e⟩
def bank13 : Bank := ⟨468118716,72,145,157,547,8,29,
  0x3b01000018050d022100012e2747030403310c006905060f030100160f09011005052c2301002817056000000e081000150003008e19150f05040b0f160003230001080a0524010000030000000005313e0015890012011840030200121919020a001a0219032d02061005000702000013042100070b0c5f200c730f091f120100210000070f010302110e12000927130e080b0b0013251c008f0c0513,
  0x5997ce80cd8a6e000000003362d5019ab2394cc78e2866da7e0000000039ae48c2ccd6702e660550335c52019984e31cd14f8066c8200b35d6d819949645cd9edc0e656e50335a63019adbec7cd7cb4066b76b0332a8d019ae55c0000000000000000000000998ad680ccac8e0e6c8370735dfe80000000000000000000000735bef019aaf0894d89e200000000000000039b2118bcc6b92066b2d70736599819ae8840cccd8e066c84e0000000000000000000000d66d0632b32e25019acca84cd97556a6e7030335d7ba49b2c980cd6e96566c2ee1735e9d81995eb8f4cc7120e6be2a0000000000000000cd576600000001d36213819ad76844d793e066c8550000000359b1ea82cd78cc00000008b374b9819acc8c0cd739c3e6c3a40d35c07019adee400000011667da603367bd059aed380ccaaf4c26cf480000000019aef202ccbb223a6bf030735b99959afd5c4cbb678066b6e30335bcd81995ba434d6cb400000000735a6d859ad2e40cc51142e6cbda0735c79819add6c0cc4ef4166b7cb03365d9819b200f7cdd976000000003359e58e99c7f40000000066bace073146d819aeba82cc9c2c00000001335f93b89b54a40ccaf7c0000000533661b359b46ec0ccb95e066ad390735ccd819b1ab80ccb1f2066b4ee0d32da50e9afe840cca5204a5e06903356bb839adf3874d7c541a6b6330335bc8869b46a80cd56ee066b8a203365370b97a8dc1cb4b4400000001d33081039ad16844c39b8226be210000000000000000cd8f560e6ba361f35fe4000000000cd8974066bd078b36fd65697d7d47cd78d6066d86f1735e55000000001cd684e00000001f35e8d819ae7e40000000066b3c200000001a9afe4c0ccbaec7a6cbd7033295e949b04acacd7d8c066bc300335aa7039b1fa01ccadda166b7cf0335dd5019af1ed94da342526c1c5033629c8b9adf21fcdb45800000000b3150d039b1e3000000000e6b43b0b2e27e019ae66594da8ca066b9040332d64819b62c80cd6c3600000001332db2039b30cc0cd8c661a65899073645b819acfd194d9f740e6b37300000000e9ae5181cd6e022265aad252e7f8819adc8c0cd51de066b9700000000039ae6281cc27ca5665e290000000059ae9780000000066b6065936f25859b1f380cd8466066ba480000000019b1e2c5cd78b6066cb9b0b35dc1839976240cd5a76166c8570735c49019ad8cc0cd670c1a6ba93000000000000001c4da556166b43c0335d43ac9b2a8400000001a5daa50335b572498f2140cd69d40e6bb570335bdb839af8e40cca934226610d0335bd5019ae46c0cd70dc1a6bbb7132a0960699551c0cd6b7606627d90732b1c01995a68a4d855416618e52936405099aed1964d97b60e6bb960335465019ad07074d9af6266bc3e0335bbe81994dd85cd7472166b9eb0335d6a019ad66c2cb898c066b5ee1f3679b099af2387ccba149e6c6901d35f14019ad66c0cd75362e6bd1b1335d8d839adaa80cd8d602e6c2b60335c718e9b06d91cdb1d2066b7371735bf5819ae3d00cd7a26066b9863b36025819ae2380cd7bd02266de50335c5d859af4ec0cd71361a6b9300335b33059962e40cd6914066c7910335a90099af9c40cca1a6166bcb90335b49819adda40cd7766066c35303329d4819b238c0cd70ae4a654261335f0dd99ba9984cd9272066b54807362f7039aa7880cd6e961a6b78771322ca859adf14000000000000000d35dab179b17b41cd680e066b8ce0000000069975801cd749e0000000113602b800000000000000066b76503363b5889aea2d9cccc0c3a6bbb90336519899addded4dd2720e6ad330b35f05019ad6d81cd6e903e6c24503368a5299b44ec7cd7f18066b8200335d89c499e3e80ccaf14066bcc86d33998839ac6a42cd9e772a6ee130335e0cb29b45980000000066b48b0335db5539bc7f564d951800000000000000000000005ccab62066b4e6072e18b8000000034d72060e6bdbc0336083019b1d2c34c536c066b6310735ba5019b1ebd0ccd2820662824033639e069aeb547cd998a066b2be0335d258b9963cc1cb90d20e6b1fd25362b71a956bbc0cd71dc0662b462935cf789996404a4da79c4a6bad53536433039adb2c44d97b4165aea50332b7d019b29980cd6784066d0d76136941b29b3cc164cdf8a4a6c2fb0735b5d859ae83c1cca9ec066b70aa7371b7819b1aa84cd6994226b07b0735c74819aca582ccadb20e6b76613362e7019b247cbcd7de8066b9bf4f36309869b2ad91cd9204066b3c2092e2fcb399b5340ccadba1a65d420335c33019b22ec0cd5bd000000000330c36800000002cd74f6165d81803359b70e9b33f80cd90ae1a6bb4e293687d800000000000000066bd6b03363f9889aed0e0cdb790e26d03a0000000039aea9c2cd98fc0e6b8fa6537003039697b124bcf5e1a65b943d2f31c819b1cac5cd9bac00000000332c2b019ad32c0cd6ef0066c8ca1335c4501996d100cd7172166b7480b2e3cc819b14e444d9904066c8660735d8c800000000000000066ba330335e0b8e9aecf01ccc53400000000336401019ae8580cd8ef00e625890335d2bb89b498c0cd5b54066bc570335bdd8b9868080cd74ac0e6b6ce0335afb819ad4e40cd6bb8066b7c803359c5039add2c1cd8db8066ba3607365ab889ad7684cd71aa1a659650d35b5f800000005cd7bb606656322536024000000002cca5ac1a6d70a1f360e4019ad6782cac5be0e6549a1135c4d039ab5ec0cd6840066bb77⟩
def bank14 : Bank := ⟨1389288632,12,211,67,229,7,31,
  0x5800c4040000b86802eac00016702000665b840c2c581060000916144081e4411106003868a204a0061c080284470708201030000b1a8e5408c,
  0xce7846329d10740336fa00000000000000000019b6f62133a29c80e6db170ece9972019d17a8073541740673ac200ce9a7c019cd5342b32f31c0674ded22ce8e9a929d7c1a033994e81a73bbd80ce9e69019d2c240b39709d8a751d080000000129cbcce00000002727632680ce71e7019d0d200339bd783a64853834e6cba019ced22033a4ba4000000002ce9687000000000339f744067412605ce77960e9cf808033a41500e73b6304ce9fda039d005e0b3a2210066d46d80ce655b019cfe5e03399b500674a9d00ce675e069d2c02033a05d806744c10bce8881629d3a983539eff0066dc4300cdb586039cd5bc0739bcc4000000020cebde7019d22e40b3508980000000194ea567000000001139a2e800000001c4d5136019d1eb40339fe500000000000000000000000003356f640673a8d00ce9b12019ce10e0339b41c265acbb00ce9987099d314a0339de342e6dd2000ce7e81000000002f370a300673c6680ce6d8200000000f13ad7189e6dfe5ad4e83a7059b3a5c0339b4e8000000022cc7505039cf638033967700e7346e194e87bd019cc9c41d3a64c946754b780ce75c6019d1d92033a1978066ad7982cea069019cd43800000000067390e02cd5c7b369b9e62033a2dc96a74ba480ce911c279d1844033a4e04067362f00ce801c039d3cca0f3228743e73ea681ce78ab019d16cc00000000000000000ce92b9019ce91a4f3aae1c000000000000000779d61240732b4e022734a485ce8ec91e9d42ea1d3a327016734be00000000069a9232033a33500e6a8a980cda7c8329d7eb8033a70840e7332380ce6e01019cc9bc3539941c000000000ce8ae9099cd9b8033a44d42274d84874e7f02039a6c414b3b72dc9e6b7c400ce7b2f059d1af8113a4f78000000004ce7b460b9cdf289d3a7ec4000000000ce765c069ce3f8533a9ac806745bb00ce84e7019ceb1a0339e21c067442305ce6a1c00000000033a06c4e275b9e00ce8c9e039ccdce0336c7a00673d3b01cda87b389d2664e3368098267470e01ce79371a9ccfd21139e8c406748b904ce9d87000000004f3a26c4167490480000000019b7ea60339a8a40673c3901ce6b1c000000000739af9c06739db8acddb8100000000033a48f006739a680ce681c3f9d544e03396a2d4674edb834dc5bb019a6f540739db700e6e5f4044c58b8019d16bc1139dce41a6ad0402ce6ed4059cd3380339c5f03a73e4880cdc981⟩
def bank15 : Bank := ⟨3432756755,107,610,269,941,8,32,
  0x600030000000602010a0c0331060a05020010001b110200012239050600173e010a3a140d010316290722000854000b00040d11020a00040c01110200010700041a0806017206060403000221af000b010003030f180201320c0e38090208010441009e0700082301140b00120302041b1813071f0119150c001930032c11000a01220c0f000510350512010903050f0d2a001a071d2c000a010201219e0100611b00000f020f273d05000f0c782500356c03032200770208000002081e0204190e00010200003501190000122a4d01250a0101010b030f34150002002c0302060008000d01000204000715100f031904051a030618240101002400011b2f0b1f0a06000303271f030e0d0909,
  0x39ee0a6749b983ccc9bb612019eec43069f19f7039d52181a9f03a8019cb0a3249f2ac1019c924d839f4ee8129f30bc00000000369f3fa6000000003f9effbe049afbc3019f381d019ee6f3039d6442019ec59d879f628d019f1379039c98f6019f1a1d039f3643539f6277019f386a459f3652249cc6337d9f776e019f3027039ee61d019ee1fe1d9cafab0f9eea64039d9641869f528e069f3b80019f1b62019ee363039f15be019ee771059d5791459cbcdc039f25ec0b9f2d3e069cb432019f3833019f1652069ee431339f26c0019d6658019ca086019f500c039f303c569b9d0c089ee5336f9f5c64019f217f719f4dd2519f3919089b6449019f21b3059f121d069f3987369f37c7019cb6ca039f1ad2419f47e9019ee0f3019ee51e00000000389f4db31a9f440e0000000000000000019f36a8019cb152869f56f30e9f23d6039d698800000000069f3824069cbc1e00000000039f17ff059ee3db179f2cd4039ed10e019f2d7300000000069f1dd2019cb797129f429d039f13c2019f552c019f24d3059f2eec0f9f29af019ee2f3099f2859019f232f019f29b3019ee571069f328e019ecea8599b9486019ee8af099ca776089efc43019eda68039cb928039f2ed4019efcd3019f3771019f353b0e9f28f1089d67b2019d98d400000000019f319e00000000059ef259019cb7270e9cbf25369f351c00000000069f1a2c00000000019ee3e81d9f3cc4019f27f3099f35b3129f1ac20b9f1a3b019d660d019f17ac019ef77300000000019ee663039f3537019caa52039c9d11019cb57b089cbc4d039f26e8019f22ef039f2268019f220700000000629f53f3219f3693019ef2d2019f2abe019f2e103f9d822700000000099ee6f80699430c019f38b7059f1882089f3af3039cd482019f4d1e129ef0be019cb7970e9c9c9c099f291d00000000019ee410069eec4e019f38100000000000000000000000001d9f3fe800000000019f2b590000000000000000019c96a0019f353b00000000019d6527059ee3bb019ca905039b65d9019f288e249f342c039f3492069ee37a239f4bb3019ed1d2019c93ab019f3c07039f2a0e0b9eed91019f5031019f4ee0019f3400019f2d07019f3059099b28d91e9efa7c019f0f1d019f1d47039f2e9d039f16ea019eee33059d6a44089f2ae4069f217f089cb527019f0bb3019f33b3019d6197069d695f0b9f3ed2059eeb0e1a9f39a8019f25d5599f3f190000000000000000019f1361059f3b287d9f6b39019c9f49019f0f42059ee953019f29fe039ca56e019f1e96019f37700e9f3573019ee2af219f34f300000000019d6a72059c9cd500000000099f2ec8019f351d019cb8690f9f2a7f00000000019f11d24a9f4ba400000000019f376a0f9ca3a1019cb6b2019ee618059ca858019ee4b31d9f3164059c6a690e9f1b0e039d691d0000000000000000039d6a8200000000369f2b92019eb01d0e9f5517359f44730000000000000000069f394a019f53e70f9f3a24449f3706039c9ddc00000000000000000000000000000000369f3ac4039ec81200000000039f21be019f49bf000000001d9f308f0b9eeb95089f251900000000039f31b70b9f153100000000249f3fe400000000019f36e4069f2df70000000000000000019eede800000000019f3347019f3699019cbbe0039f358e059f2863419f4307089f1e92019f1680039eeafe019f213e069f1e5f359f0224039f0fec039f26b3069b6f3a0000000000000000019f28c3629f49b7089eea6800000000019f38a600000000059ee57f0f9f2c58019f12ca039f49ca0b9f2e834a9ac785059b6faa069f1b5d099ee3c74e9f613300000000299f2852039f3799089d95b50f9f318e019f2cec3f9f022f129f2ab800000000000000000000000000000000019f2bdb4b9f36ee129f1eec039eeb53039f18c7019f543f089cad3200000000019f0ea1019f128e239cbc62069f282d019f205d019f1592019cb8271a9cafa7069d9c3a059f2953039f2bf9809f314e019f22424b9f3f92069f3df1019cab76019f5577159f42ec019f1ebe019d6103089ee7a4089f57f3369f374a129c9f6d069f3a9d1a9f3cee019ee46f0b9f1752069cd198019f37f2069f3789039f363b019cb5f2039f383e019f2147059f3128019f39230e9f2359019d9212089ca24c039f563b019f2424179f22c0019ee0b7099edfb3019cb6b6449cdb88019f54be0b9f5395059b78b1089f15ff019ca572019f37ac019f278f019cb634019f1185019cb24b019f30b3019f25d4039ee88e019f174a019f2e33149cc1d8159edf33019f30f3039f1c3a039f2463019cd00b019c98326f9d8276179ca651539f44e82c9cca3c0b9cb170369d811c039b7413019f15f4039eeb08639f4b68019ee652069b679c069f3d3d019ee564019c90fd099f1d5f1e9f2f8e019f14730e9f2647249ef4190f9ee6a41d9b0339099f24b7159eeb3e1a9cc1a7219f360e099eafcf019f37e8039f3a64089cbb53059f244c0b9ee8af019ca176129ef32f019cce49019cac320f9f2f91039af16c019eebc2069f3e69839f6da3099908f0039f2752059c98b10f9cc0d1069d6d510b9f19be019f5347019ee1d4039f2112089f39736f9ce8cd1a9cc4d8069f2283039b6db1019f372f039f3d52249f33af019f37ac019f3c4d019ef5430b9f1cac019f09b50b9f1a124b9f3ab9019f1a58019eea85069f32d9059b63af099f1177839f5159059f3709019f2951059f37c2059ee7dd059f1e43ad9b4deb059f1692309f0ef3019d6b9c0b9f1cf7179c9a13019f2271059f37f9019f2f73000000004e9f63cc059f1548329b842f3299071e00000000059cb9ec019f3b58019ca075039f04c2019f18e2019f2878019d919f019f1c12069f2102019f37e800000000019f2528039f2f29149f3405019cb736279cc83b019ca176019ee80e000000000000000000000000019f393c019f280e019f2d28039ee37b019f1e52019f3773019ee5e60000000000000000059f28f3039c9fd50b9f58ce019f26c3019f2443049acea8019f3383069f3bbc569b8597019f148e019f2198019c8ec8019cb8c30e9f3e1900000000019efc43019f39e1069c9f8b019f1392019f3059089cbaf0019f1ca21e9f49e4069f17f7069ca43a039f2c09039f2463019ee22f459f09e9019f2846089b73411e9f3c90000000001d9f2552019ca5e50f9f3c9f019d6598019ee59b009d76a70e9f3b80019ca0b1019ee724019f2e33039f4a06039f0c32449f490e019d474d059b7e050e9f3c83039f51fe019f518e019f1e52159f2492019f48a2019eea190e9f2d2c019f37f7019f2fdb019f2733449f3977019d6458019f20f2059eea3cae9f6997099ee66c219f2f12059c9096609f41821a9f0137019f1977019f23730f9f5a42039ee6e8039ee671069ca42b149f2f234a9b0b5e019f1f7c019f2053039f4fe2019c9f3a019f33330b9eee064e9f0fd10e9b5b0c019d94d8019f13ce019f5377069f2d7a019f3617039f30dc019f2f77069f1667069f31a3019f36f3019f36ec00000000019cb3af869f501d00000000019f2c53019f17521a9adc5b0f9f3443019f33ce00000000019ee373019f23af0f9ee7f300000000000000001d9f322e00000000449f3c92019ee45e149d5e0d019f28af0000000000000000019c8f1c0b9f365300000000099f4d8d039f18e7019f37f7019cb01c059f5385019f153b00000000039f144700000000039ee58800000000019f2b3c039f11d700000000089ee790749f6252059f2fcf059f3799129f3d3e059ee9f3019ee9ce019f38f1019f38f3019f10d600000000019f1f07039ca698019f1f77179f01ec019f36b7419f541e059af85b069cd70d1d9f2a2a1e9f2453019cac980b9f1ea1019ee7a62c9cab41019f3ab7039f1c4e069ee913019ecc37369b9459129f402c019ee89100000000019ca6e7019ee63e019f2ad2339d7a98019f2410019f0bfe019c9651019f2693059f2688019ed7f7129f359e8a9f8f42019f1112019ca327749ce767069f3987699f6a53019cb5da019f2abebd9d304d639f4dd9019d9df1019f36f3019f2695019ee328019f3728069f1347019f1671019f2fd2019ee61d019d5d4d0f9f541e019ca432019eebd9039f1737039cac3b019ee3a6099f0fb2019f127f019ee19f059f3722449f76bb0e9f2c5d019d60b6019f372f1a9f2fe4059b2756099ee487069f14e8539f3be8019ee8c3069f1c77019f17f9069f38dd069ee9dd219f64be039f4f95019f272e059b79aa0b9eeca8839f4c77179f2531089f2b26019f24b3059f548e089f1870019f152c789b1712039f1037039c9cb1099ee8ec039f2924019f2d07059d62ae129f4337019ecf61099a9455059ee14a019f251c039f2443039f2a47019f39ce129daf314b9f5de8129f254a00000000069ef3430e9f304e099ee8bd069f2e59219efd2800000000019f0e521d9f41a6019cb5b60b9f3833019f23a6019f25b7019f0a6c059f53064b9f5a63449cacab019ee5d5019f34ff159f26ac779b915b019f55c2019f321b719cf3520000000000000000019caced00000000039f279d00000000019f0da700000000019f1cc9059f16be089b69bc00000000000000000000000000000000019f5057019ca57000000000019ee03e069eec3300000000019c98a0059eea4e0000000000000000019f3a59039f35ec019d511100000000019f22991a9f3568019f3bad219f44fa019ec377019ed86c039f24a7019ee878019f2b3b059f352e9b9f6233069c90d5039b2810019f2f64519cc54d019f2bc2089b6766019f53619e999a30039b26ab039ee5ec369f29df099b6e25019ee17f00000000019f14dd019f188d019f26f3019f2259019f20af019f332e019f1874039f337f089f220200000000039f37f3039edff7019c9c8d1d9f416500000000000000000b9f2d910e9f177e1d9f3358019cb2d80000000000000000039f2c77309dae26019f3b77159eedaf039c8551059f117d019f18f7019f2e59000000000f9ca7d1000000000e9cb002019f22f800000000019f34ff00000000129f5cd2019f3928019f37f7019f0ca8039c9ff6019f2a7b069f25bc019ca4eb359effb3089b6eb1039f21f3149f2cfe019f0e37019f2c71000000000b9f1d8e019f20b2039ee43c019ee271039f2a2e099ee156019f1afe039cd59f019f107700000000019f1e8300000000⟩
def bank16 : Bank := ⟨8543956074,77,35,79,277,7,33,
  0x102090c0018108205640e100a4082c2890a302b71600bbe041800000247911800a581a6858d0e7008244002015a040080850401002030116015000014c09340c0010004203,
  0x2b427dff0fa1257480d06fba0068464ce0741a387699ec92301d0844800682c4fe03425f7f099c8b4314d06dcd80683c73e0341e3ff0000000010d06d69c00000000074225680000000000d098e7c067a740ce341f10703a0dc9380d0811a0068451d00d41d67f01a0b0f491d0839fc00000000000000008aa102f40000000004a84a30e0b41908705a0d70031d0b3ff8000000000000000001a0fef4ab4fbb978067ad2fc000000000000000000d08d020000000009541b7e90000000011d0857f80684befe0342201e0000000000d07ccf806834d10000000000000000003506509ffa84d8d20000000003a0f90f000000000000000000342057f08a14cff91d09ce7cd684abb4033f0d6741a133f380d067e780684a440073e931e01a1166487505a87c068320100741a90806a0ed1511d0807fc0e8458b20341b6e901a14ffc02d0a5fa4167975cc0000000001a1081000d0728014e7e01cc0342340803a0d9e400d0755fc3e83dfc207424e3001a0b1cf80d05a8780e85763c0341b288039f4a7f00d0954f82e84c87c1742679f03a13a0005d09c7a00684c612000000000b9f4bc380d092afc1683203c0342140803a0f8ff81d07d6fc0683aafe6b4249a54a9f65f400d05a6200683616bdf42c19f0000000002d06489c8e83cbd30f425ffe129f7df782d091b785e7e9c8e0742719e03a0dc7380d0adda00683ae3c033d6906089eab4400d06ce205682d8fe5341b9a7219f7b840f5095b380683704e03426e1e019ed08e87ce949d41a83ee7e0342046801a0c90102d09967c0e83f63c033efd7e01a1255f84d06eea80684d43c0341e30008a12740074f5e3183e83823c0342228801a10a4000d06c080227e58ce0d41aa0708a1177c00d098ca44a838f90033eced001a0ec4a80cf4501f927c273a033d2467019f2ef42ccf63e7822834a4c03419689000000000000000000684013e9541c3a601a0cb0380d0850800000000000000000a89d93be82cfbcc742284933c03420d68149ed5f400d0a75a006844510033ea40703a135c400000000000000000034200200b9f54bf80d06e020000000000341b32777a0e7000000000001a8400d20341ca1e0000000005d091e0006834e3c03429d6801a106b402cfb74162a85423c0342009f01a15d8f0000000000682b43c0341666701a0f2bf8ace8d21c0e846e70533ec687039eaf7401cebc8154684367c033f44be23a1250f00d058e7c06836690033d629e03a1033f800000000000000000d41910727a0fd9ac550b9820067d4e3b3942423f01a0f87f82d081bf8168321fe1341ea20000000000000000001683c63c073da0f706a0f57480d06520006837e001f427aff03a0c953835069e58067d6f520341630901a114040ecf5a074167e583a6742131e01a1184fa55077040068358d21f41ebe903a0ff3f80d0589fc0683e97ea342bc6801a0f1ef80d06df9c2683eee17f3dc87e01a0f44899506aa7c768390d003422de90ba1024f845089a7806852a002f424a0024a15cc4074f4ebfc00000001cd42e02005a1033400d08a3a00000000000000000000000001ad08fbf80684d20e2f3d37e8⟩
def bank17 : Bank := ⟨24133831341,96,30,191,661,8,35,
  0xe14062e00580202014c23120502310411000000080e450b260e052800081710080d0001380d001d0b591506130001002617190c0407052310100c251203031003230704203e00030103291600065d061c00013a06003500000118010a0019010004041b15040c0706010b17694f02390f40002b0901051a133b1b0406001f000114190201150605068f0c05000b060129120805090900010a1b030a0802000619210b01020211061c5d00044600030a0201094e00000218290020010d1f07,
  0x684d6b6044f7794801a2cfec0000000000000000002cd15ede601a2cd489614584490068aba590000000000000000001345de338068bb38b00d17709606a32934867456e500068c255200d09697a09a2da47c0745d92580e8ab4c60000000001aa15e004e54582e58768b9b7e00d176ade41a2b9adc254647fb8068b3cdb31517802401a2fd1f80342bf208068bb9b543d18047e01a2e29dc0d45ddd316685e55002d0a9826089f266140345d7b78068b359200d0a453078a2ed3e4073e3dc80068b7e0200d173a2c0ba32c96c0745d6a10068bbb54035172ba40000000000745e47b80e8b35be00d166f5c0000000000000000000e8b5fbe00d05291e01a16b65811459f6580000000001d16ff2e0ba2cee080345d7770068b364e000000000179e931c00000000000000000000d1aa63a01a2ec78c000000000068b7412000000000000000000000000000068bb14b00d175aee01a2df64c2b45c84000685b3ca000000000c6a2f88480745932900e8567536dd17528a14a2ddce45945decf8268b968900d0481b401a32d2b817461a25a0e7c04dc00d175dea01a2ac92c0342daee06a8c4d5b10d19450001a2f06d4354284230928b38f819d09ab8201a2af240614633e48268ad16400d15780405a2ebd6c2b45ae0800686385300d171dda03a2e256c4945cb038068ba8e701d0aeab801a2eade43d45e0db8068b8bbc13d1662a801a2cc2080742c2438228b736256d17892603a2f0c240345c8ed8768ba58700d156a9601a2e04202945ae9a88e8ad80b00d157fd412a2e201c0b45d96480e8ae51d05d16da9201a2d1e000342dabf8068ab6be00d09944803a2cb8880345dae58068b848900d17756ee4a3062b8034594840568bbf8001d16d4a806a2b3d9c0345638580685a34100d0a957001a2dc709bb460f360068b747e01d16c2920ba2dbe242545da390068b33524cd1725c6d8a2ff0facf3e855604a8b6b3002d16428001a2cc61c0345a4650068ba98102d18017c01a2b2bcc03459bd70268b1af7035170fee0f9f2d3a00745d83b8228ac40902d176d6e01a314ed4114566203768c054200d1666f609a12e77003462fc380e8acb8900d0b5ad808a2ed26c034298e88068aae2400d0b630c06a2ac11c0d45d1038da8bacc700d194ca809a2ec0c80345bd528068c619204d16570401a2cd1d49745f328aea82b0fd01d158f7d20a2ef7f8034256253768ba6f346d17c88403a2b347c0345d2d70068babb702d157c9a01a130dbc0745d41b81685a99a00d155dd801a0a1220034565dd8068b17012d5173fa408a2d20242f45e42584a8587b100d17638008a308bd44945dc0b8068d3b4b05d1777ee44a2f7b401345d23bb228c0f7200d16f3ee01a2eee9c0345db9d85e8ae00201d176ab201a309c742b4562908068bad8000d0add1009a2e39dc0346535b81a73cb7402d0b717a03a31994803425fb70068161b400d185f2406a2eb9380345ca690068b67400ed1785800ea2eeb500345933c80000000000d17684c01a2cd1f80345d6c00068acfd500d15743e36a2b48b80745e0378068b967f34d173644dba2e744007459c5700e8ab6ab02d17460e01a160994074612c490682fd7f0bd16997c12a2ac42c034564d713a8b47020d516fa055ea15742403462da90b28b303700d17428405a32e92c000000000068b95800000000000000000000345dbaa0068b2b924cd1743120ba0ae9fc0000000001a8ac90e01d157c8e01a2d4dd40b42ad408068516920a50aaac8000000001a54646e903e8c6f820bd0a9590099f223540b42d8f704a8b8ff700d0b47b4baa2def100345c9c43be8b247500000000005a156968c545ee6583a8b1b8701d176cb601a2eb65c1d45dfdb02e8538f702d157e4c05a2de4000745d4db85e8b59be07517610e0ba2cad08fb42aa7881a81baf61250b87942ca2d04080345dc410068b307e00d0b23b403a31f61c0345d82d8068b733202d16930001a2e5edc0345be4c80684bebd00d180e1632a16a0181f45cf9a0068c46540000000000000000000000000000000000002d15735d05a30861c07429fc180e83538854517f86e2ca16eb454b45c5248228a926c00d175f160ba2d8d500345dac00068b435200d17217c00000000003459eae8268d392200d0acef405a30d9f865426b3780000000000d1751160000000000342d440a368bca9009517894817a2efede6946267180000000002d0a939401a2c96241d45a97100e8b75420000000000000000000345e27100000000001d15926e14a2f18b81745deed0068b3e8900000000003a15a370034594c48068b382b6ed17354a01a2afaf8000000000068abd8000000000001a3155740d455c0902e8b8a8b00d164bee01a2e9c500745688980e8ad8e800000000001a2d3af89d42ef840168b9dea0bd175e6e03a069f662d46028db76860eb24350bce5601a2eba280745e0058068d505b00d0ca51001a2ef6287f456a9f80000000002d17418e03a2ea4906d456f1000000000000000000001a2dbde40342d3920168b941f00000000001a2d5e484f456f8f800000000000000000000000000034561d00068b997204515ab2801a2ad3c80d469c64c668c3a67024f9243821a2b739c000000000268b98d200d16763201a2ca808494597810068baf7200d0aac9001a0d0d28000000000068c935202d09a72c15a2af738000000000000000000ed167cb60ba2ed6dc0345c4890068bb59200d02dca60000000000342e34b01a8bb7cb00d1740ee05a2cf52c0b45ded380e85748100d15929608a2def500345b6e10068b30105bd0c0d6c01a2e252c0345dad58168b379200d16511617a2cc5dc9745708d83e8b89f700d18ada801a313c74034295b700000000005d16d96e000000000034594c500685339300d0b61f408a089004c145706584a8badd20ad17108403a2ee2b80345df258ca8b7f8b00d176d8409a2e8a34000000000228b45fe00d1a9d7001a2ca448073e28ac80000000000000000001a2eda0803458d3100000000000d156f5299a33ea1c0b42bcdb0168b1d5200d169da6059f6f9ac0346704101685b25a00d0b031201a1702343b3dd5a280e8badac0acf92aa001a2c9e6c034612448168bc2890a516899609a2f1adc1f459ec101a8b6fe900d16d40201a2ed52c03459d0f80000000000d17690e24a2dd5f80000000000000000000000000001a2eba1c03459b5f01a8c2ac902d16d49201a2d91c80345aa533a68c1b2e00d17784808a2cae600345d4438268b4d4b02d17211201a311c7403459b8e8168c555273517f80e01a16bfb81d456e318068ba94b4f50b1b144ea2d651cef45c32000000000027517bc160ba2f11b06b45a9a90568bfc8902d09791001a2eccdc0b456f438c28bbd0b00d16f50401a148e201742dac980681728802cf8e546dda2e39c0034561b32b6860b7f00d16709205a2b07a8134637c10068b325401d0b616806a2e6cb007462ebf0228b86f90ad174d9601a2e6c888945dc4800685ac5300d1648ec0000000001745da3b8068aaeee01d0b6fca32a2e9adc00000000022857f9101d17837601a2d86d5754605b60928b99650350addfa0000000003b459b4d0068bb7ae07d0b4b7a14a3170243b45d4f780000000000d0aade201a2d81240345d88dc5a8bf8e6394f7fd1e0fa1525f46745a62900e8b29727050c0be24aa2d775c000000000268ac2be0000000000ea2e89a8000000000d68b4bd200d15650205a2afab80345e3008868b498707d189d0001a2ea1001d45c3088e285cc367ad0aa6b801a2c86496f3e6b0b0068b43e300d181296249f0cb14034592132328b013500000000001a3355dc0000000000000000000d0b057e0000000001145a4ea0868b5cb50000000000fa2df6f8034596f50068abb2102d176ca803a2b2b1c0345abce80685b74a01d177ca003a1600d80000000000e85b2b800d1638fc0ba18a044074593cb8228be00709515a4f20000000006145adf000000000000d17aaee0000000000b45d9e0000000000⟩
def bank18 : Bank := ⟨78604026781,12,50,59,193,6,37,
  0xe00004024034118828444204100000000553403a481081c4a00005d0460130c24f20005113810005492d15c0,
  0x451b736e00693822c04949b8f2000000000005d28261727a93c837800000000000000000000000000001a93bbda0114a25e7077a5006b202d27079309e9425190034a46dbc06a502d6402d284aa30000000000034a17a7003a5232de00d26db8f00694ac752dd49dd93003a4e06f002d29270f05e93a18e00b49fb96604a18d1b601d27519500694100e0134a49a2835a5260ea00d2817cf18a94a1ce00749c427001a4d493856d27bb1700693e13a00349f3aa401a52455400d26de7d00693715480346dc65809a4eafde00d27e50f00694837380349c743c05a14af2277d284aef01a940d8b91b4a2fddc06a35aa1200d259683006936600aa5498699041a4e54de03526cd0a02e938540803496636c06a37ff2c01d26c0cc00e93d5850534a10b5001a4d303803d07836f00e948e3780749f4e280ba505ffa00d1d0d2d01694a2f80034a0483c01a5274de03525941700694aafe0074546db801a4d283800d1adb8e026935f75003465abcc01a4fca1e0751adc0000695424b800000000051a51622e0ad2934fd00e93fa3b80349596bc00000000001d28320100000000000749c6a0405a512c38000000000006952e8500346ebfb801a50593800000000000e8d61c4a5146d19ec05a4d89f800d2941fc0000000000354a493bc14a51ed2e02d2775ef00694064e0034aa507023a5252de00d27ea010000000000254a13ac803a4f271400d26db8f0000000000174a1527008a36dce6045290b611ca94a5ce0c54a31bd249a54873802d2944fc0069437050034a056040000000000a525796f00e8e8b40007469a659aca53fefa00d2906e711293977780346af82403a51283801d273df400692c04500d4a2900401a5511f800d292afd00e93eac71eb46e322403a4e85de0352a66dd01684e9ca8034960b885aa4e0fde00000000000000000000349b0bf01da38c11200d2839fd06a8daf8481f4a4720401a4ee7de00d2566f403a93b1a50474a08e297aa4f880200d280f2100693484b8254a48bbc03a4dfbaa000000000006949145000000000001a5236de63529a47c01a948cf780749cf85c00000000001d2a7e17056936cad0294a4a42801a4f5fde000000000086949bfe8114a5582800000000000000000010693bdb7800000000009a35b4e600d28867400e9493078034a24c7000000000072528568f00e8d43470034a469bc00000000109d285e8100694a94500b4a4778400000000003526b801⟩
def bank19 : Bank := ⟨169021184800,91,265,137,463,7,38,
  0x20040200004c428001800016304a4000088c3c14381088240222344010800c020a907822a0820015307800a040001614580000038d041cc8d3a1840002080000444b81060c1833004289121c921121038a0800e0226000012428900001c0a7063c1a406881890660c80520400216003820e0cb00c87cd09,
  0x8a727ef00069cde1e403a4a335471e9caf4840fa6dda700169c7df2801a717fb00069c51e8808a71e5300069c902c001a4a25d44669cef17401a74fdc0322928ddbc05a721e750069c7a5b01da720fa666e9cc12c080a73cdf205e9cd39c000000000000e964720805a713f780fe96a81bc01a49fba401a9c71aa00000000000069c56d0c01a7246f60229cd6db406a711b3a04a9c50be809a7143ca00e96a80c001a73230600e9c97d9c01a73899000e9cdc66421a7394bd00e92d9f5001a74b2750069c73ee072a6e08dd0269ccc2741ea750afa09e9c6264c01a71fb7000e9b7667414a74c7300069cbd64c0ba710b830069c9290c2ca738dd50069d3053492a72a6e70069c7ca2da3a6e7d9d2b69ca959c01a711a7a22a958b89403a72005502e9cdfe5403a73759512a9693e988ca71af370069c909c805a723cc12669c63a9c09a71bb5d0069b6422801a7191f30069c5472801a71207900e9c9793403a71d0a600e9ccc57401a71bbb80229b7275801a719a8b1f69c8608427a6df2a502e9c6bd7405a5739af0069c58aa805a55c9b701a9c7d62024a7156ca13a9b2d8e029a723d9503a928c21c0ba7497ce01a9c7786001a718c03000000000001a4951790069cdf95406a71864a0069cc3e9808a71603a00e969590001a7500630169ca39c001a4b636f01a9c7b6e071a735e6713a96a900871a4a7c660069c6332801a7244700069cd5e5414a3601360069cd015534a71dc6d0069be72b851a6dea8a85a9c94d1c01a5992190069b565753ba7289a500e9d3a5751da6ff5c000e9d2ebe806a72342703e9c7703607a6d935d18e934e1a80000000005f292ba7e003a713da7022962079814a59cb922969c68d3401a71e5070ce9b75f0006a4b3def0b29ca733001a59e265000000000001a7338ff000000000001a71aa5d00e92e0cf009a3785ae0069c901e9d0a7016f00069c8576c01a6ffe7900e9ccd00071a73acb90069279ddc03a70118a00000000015ea4d97cc1469c7d27409a7362c00069ca158c0000000000069c74b3a45a75e58c0269c51de029a59929c14e9c6b13675a729b1f0529c7677594a7246f1000000000001a7246320069cd078035a4b66540069c635e006a71cf6400000000000000000000069c73c3800000000003a9c90d5c01a6ed693000000000000000000032292fa0500000000007fa9cae44c4ea49ecdc0069cd0f9405a35e94e00000000000000000000069ccf25401a728f9400e8c7d1d80fa7341300fe9bb8dc001a6d81b703a9c8d1201aa701d0a15a9cee2741ea6de71d0069b6b60409a7386b0006929825001a4a0b6700e9c911b155a6f40c003a9c79ee001a726eb00069bd3d5808a71b3eb0529c7389406a5a3012000000000008a736240000000000001a717b43000000000003a6f41550069b7364c09a71ef38000000000001a49b89c01a966192438a723c190169d4322c4aa737f3003a9b7b7e053a6ff59d0069ce099801a6ddec000e9c97f0008a4968860869c6132800000000000e9c63a4c01a7328680069b7327401a7149fa00696955bc12a720c3814e9c9e25001a716a780069c7e1740fa7102da0069cda74c8aa59aef90169c435e81aa71b1011a69c9b15401a72199b0069cd771800000000002e9d286b801a714cca0069c6094c01a723c550069c6ad982ca7152fa000000000005a74ef0d00692df95001a715cba3228d87ecc01a722675000000000001a72109539a9ca414c21a729170000000000001a71d82d000000000000000000002e92eaa300fa73109800e9c7f32801a6aee930069343ce808a6d940a0069c5813405a73503f0169c6a5e00ba73447000e9c5173403a4b5c540069d409c008a737ef00069c553281da49f6c600000000000000000000069c5327401a717b32000000000005a71e3740229d3440801a71f08a0069c8fdc01da734ed2006927a2dc05a733e923829ca4a0003a717c00000000000000000000005e9c7c51c15a7142cf0069c7627405a71e2250069c8bcf80ea71fdbb0000000000000000000000000000038a72395d00000000000000000007429ca746001a49ecfe00e9c8e15803a7142740069c74dc008a723c150069b70a280fa71de7400692c390801a750cca01a9ce47c001a7187670069d295e801a71cddd54a9c77ec003a7331950ce9cdb5c008a73531d0b29c93df400000000000e928055005a735d5500e9c73de023a70b2b710696aeb4c03a720fb00069c8f5a00000000000169ca1ab803a718dca00e9c74ce003a49ab6e000000000001a73528b00e8b7267c01a726ab7000000000003a7331990069cbfdc00000000000069c8515401a7206b8000000000001a71ea8a0269c80ac04aa7246130269b78174000000000000000000001a4b15810169cdda5401a720fa5000000000005a71bbce000000000001a4b78780069ce07a00fa739455000000000001a713fca00692915bd34a731b3701a9b9aa580000000000069cd4a2d94a7209e80069b74dc00000000000fe9d3bb0401a71887a0069cc1b0c17a2fc4135ea96a03bc0ba71732d0ca9c720e001a73535d02e95c4a7003a4c93370069d2351c01a7200950069d3b36d16a72ba260269c6450c01a71710a0c29d427e821a70ff5a3469c5a69801a6de7780169c6630008a59d71204a9c6796c0fa58ff780069c538b525a72dcb726e9cf25d401a73637006a9bd047421a71ff9d1469c8c69801a7346560069ce5de001a4b67340229ccf9cc21a4a41af00692e19bc08a71f73000e9c8f1c001a59339c0b2965887001a6f30dd0069c7543401a72ad816be9559d7001a7249670229c8bfe417a598ae11069b36dc001a7263150269cd5d74f3a7349990169c7f40001a6e9b7000692c9f9c12a59641c0069c8f87401a6def700069c8ad2003a71b6ca000000000062a2e0cdb00e9c92d0c000000000000000000005a7343dd000000000001a717ec0006968de0801a7278670529ca052801a73835f04a9c7ec7401a6db0792729c653e00000000000169c4ce40d1a36d2930069c5fa7401a72378c000000000036a6d8df0⟩
def bank20 : Bank := ⟨486219306686,16,64,23,67,4,39,
  0x30303010112a1040105064,
  0x5a8f418c0000000000006a48bf2e66549436c40ba7a524b0e95244fe7006a4868f0000000000001a922fb80134a0c1b9000000000000d46ecedc05a923a7c0000000000006a49e53c00d48080c003a92361400751bcd9e016a3535a000d46b80c078a92b4fc00352352d405ea3bc264000000000006a918f6200b5246e5700ea48c4be7ad352719801a924fcba8d525b7df006a491b7600d46d6bc400000000017b51deaf402ea495cc002d3408a740fa9251bc86751bd0b7006a46b4a8000000000001a90843c00b51ae2dfe269dbad7a00d46c46ce94a92bc6700351bbfb700ea36402e01d48055e001a8de84f1fd523e0cc0000000000000000000000000000000751e041e00e9d6275e01d490897c000000000000000000066aa4a01f0035491bb5c0ea91c46a00351b67d8006a35a8f0000000000003a8e2a4b8b5524adbb⟩
def bank21 : Bank := ⟨1566232685932,5,297,211,727,8,41,
  0xd0001012110010014000001010c04020002090f9a0b0400070605020010040b0b01000003080e001e0f091a021516120100000a050f09070d4c001f05040022000260110306010106030804030800021f1402060a0002000009140b0307020501132100271b061b000b001c01020936020a054c04170d19190524070e0c2709000d010207041b040003220101190200a1032b020501000000002711010a02010606140d000b7816000004160307040703010210032c0f2b05002a0e01290a000031140007050221010900000300442617060b,
  0x25d575241e03aabb7011000000000036fa724cfd801d57145f201aab7465822d529275f801aac95b64195572aed218eabcb71801d558bc5c001a969bd2800d570993e04aab1ca1201355bf97c801aae8f96037d5701832022abaa1790035593ee6001aaed5b4407d4a5122e01aaac380401755b3bc8001aaeb624402d574b1a2026ab30b3801f55997d9001a9496e440f549a45ec00eab734ba003564beec808aacbda6803556e9be47e2aba67ff1e755991b9001aacb9dec00d5639df2006ab2a09f01f5596449171aacd4c6000d5648ce41f6abb3f1800356a07a58b7a968236000d56f6ee403eab3b84000755dd0e1801aae5a91400d56f5b98006a5a11b70115595a37006aae281e401d570b3f006aa574a3e02955d2b69001aac9aa784954b2bed000ea51efd80035562d11801a948eef47ad570538000ea513d9e0035645c8c005aae519fc0ad576463004aaba7d1f01355d29248e4aadf6ae144556782f2006ab9edb96d355d283f806aac76c7c00d56f7d13052abc6a7000755d8ecf809aac895801255712ba8000000000000352cfac1808aac87fc80354b5ccfaa52aadd3d800355bbe7c001a95c637800d5705ee400000000000035263b68120aacf576005d5662180006ab8ced901155c0d6c00000000000255573e872016ab2a69f00752c39ec032aacd19b800d5714db6016a59f44a3f552d7d7f803aadff43c00d59014705aeab92fb835955d9d9e015aacabbe400d4adca7e006ab2a92806b514118b801aae56dc800d4a536e2006ab258bf003558cc9c0000000000025d565253e006a5839170000000000005ab2308cc000000000000000000000075614e39001aade3a800d556f4b30006ab2767900755bf35e0000000000034d5660be0016aba9923000000000000faab3788c12557337302c2ab7fdf906d55ca4e58e6aae401640355645f30006ab7db7200355c77ec955a70ca6f800d56d618e00eab20cd800355bccfc805aacad77000d5650a70016ab91e9f04f5644d25005aae17f640d556f3370006ab76e520000000000000000000000000000000006ab2113338f529a7c880baae6f71807d575dc42006ab23a380000000000003aae0f14810d565703005eac29572003559acf0003a7192058a85591a3e4056ab6bd9f00355cc0dc815aaec23a06955736ef200eab288900d355ba84f803a6efb63c10d56da27084aa58c249007559531b001a945dfe80000000000006ab67e930174e4895d008aae33ffc0000000000006abac9910355630580003aade1fe4000000000000000000000000000000000000000000355656970000000000000355c1c4d801ab162be400d57026a4006a5299370035614c8c001aae19c8400d57176a4022ab392790035595c5f017aacc67e400d59cbbb2006ab82cbf00d561c90b001aaea6dc801d56f9924052ab7f678089559f70f803aae294a8125573515c000000000000d52cb9cb801aaca327c00d56a96e4076ab791f100355c584f80ba967f24001d56f71200d6ab948590035592dfc001aab34b4402d57182be12eab77e9eb6555f16b5803aaedad14000000000001aac7ce12007559531b029ab37827c045557964e00000000000000000000001aaea214005d4b05ee2006ab88e1803d5297708801ab4e54e400d5646066006ab7a7190000000000009aae15f64b3d575b2fe00eabb00f900355d464f8000000000000000000000000000000003559e035099aab1e220000000000000000000000000000000027a94970dc00d564e32e000000000006156660cc001ab3431c800d4b1e992006ab2d938003559a840001aac8ddc80f53922dfa00eab95d7f00355b5cd4001aae75dc001d4af2010006aadc75212555d4d78001aada28e000d5738d62006ab1a92815b5596c7c808aaed3445655570b66207aa537cff00352ced86003aadf5be400d572c102006ab93ee900d563fe79038aacab260d65566c498a2eab377909a955ee42c000000000000f55631f70006ab3af2100355c71ff001ab18450005d56f517a000000000004955d750884baae275e000d4b1e064006acdcc9f0b55591b5c001aaca646000d572fbb2006ab6451800355d0b68823aae31a0400d56f597eda6aafd9b20035591e4f80baacc8a7c02d4988770006a56fb9100755d1268801aadea24000d4ae3fae006ab3fe8001755c1f9a8fbaae27550045567b930006ab7f1a8003559982f80baaddcce0035570377000eab79ff900755c8f9e001ab326dc8cd555b0ea202eac8d3d900355dabc2835aacc20e000d5717ebe006aba16f900d52b6cc7805a96d13900355769ba012aab306bf053559571c001aae8142cacd570a93e97aa59d03800755b59aa809aae171eda8d57800b0006a2d6132025529395b851a70a927419d572433a006ac25b920000000000003aae5a8a414d57251a4016ab7af7200355d2ba9005aada2ce00ad5744100006ac2b6be035559874d12caacfdacc00d56d373f352a5c2e2f02555d5f3c80faacd197c00d5749a0800eab7eff9003528ff1b801aadf177000d56f35b0006aaca1b800755b8d9c005aac9b0e00000000000000000000041955c6d79001aac933e0305436aed40c2ab8bef200355ca16d808aac749e400d5662626076ab264d91c955c803c80eaaea09c82555657fe401aab82dd213955d0d9600faab0106013d563654200eab76b3801355d6cac001a8ce3be0d65567b8bc000000000006155c236a005aaddfa7c00d56d4470006aba78f000755c29cf801aae2d60400d4b68cae00eab92e3c06752c09b8801aadba4a001d572f272006ab9ef2100355bdf83001aad9ca4145d5727e3002eab841bf0000000000005aace760039556fd6a2006a52125f00752d3fdc001aab07d4405d56fa33e00ea5bd7780df52c47fb801aaca5a40035564b83c006ab38f4b00355c20c9000000000005d557387f4026ab2908f061558c2ef801aae8e46002d5735d22006ab7693802b5594d8c0f3aacbdb3003556448a6006ab99b1900355c40ec801aae14fcc0000000000026abaf6d900355bebb8180aae5111c00000000000fea52405f08b55bf044836aae9ebe031d565d7aa006ab8c1d000352cd96b803aacce2c803556f482e00eab8a7db00355d1840003aac86a7c05d559692cd3aa5a55b293552a7ad3806a955735000d5636224166a559ebe0000000000003aae0fbe400d4b1122e000000000000355bd7e000000000000000000000000000000000000000000000000000000355657c24000000000000355bc48c251aaed464402d564a868006ab75f920035598d97003ab096a7801d574e12c00ea524c5100000000000000000000001d5650180000000000000355c2eec82caaca44480a55745d58006aba9d1800355e8db9001ab506e0000d56de880000000000000355922ff801a9646be000d5655030022a579d7801755d257f803aaca18e007d5634070006ab20f7200355b60508000000000000d566aab000eab39ccb003555bffc808ab2032600a54aef024016ab766740c55295e08801aae1486038d34eeee00d6a59f29e13d5598101003aadc2ce0b1556626e2006ab70b920035293b3c00baaea020002d5654df203ea52da9800355d09e0001aac84ae802d571e3b2000000000000b55ba74f8f9a96bbb9c00d5707230006abb0118003559516f014aae22d6414d575b4b0006ab2c97b00d529720f000000000003055660dbc000000000038f55c6e4f003aaccd51c02d56f18306beabbf80700355dd968824a721e27c0000000000006ab85dd900352cdf82801aadd6e480000000000000000000000355b383501daace14b000d56f1a70006ab6c1380000000000063aacd979c00d57847a2006a5709de01d55c04df801aae2767c00000000000d6ab72dc700000000000000000000005d4b062fc02eaba6fdf4e1564a979001aaca1e4103d5728666006ab7ddd900355c81ce80faacb2e640000000000000000000000355d28c8801aaeb8ff801d55acf62006ab26ddc11552c013c008aae2466011d56439b0006ab6d1b81395629248015aae610d54bd5741ae0566a5363dd0c155dc235808aacd276001d564fae404aab84bf20035561908800000000000000000000016a5333f800000000000000000000000d5661df2000000000000755d1868934a96cd3c400d5649270016ab8d0730035595e5f8000000000000d56f15f22eaabbe41100000000000000000000001d563fb3e006ab81b72007559558c000000000000000000000006ab8bdd902955b49dc005aae6904800d570ec4201aab2bb980000000000005aad98b1c01d573d5c0e9eab88ca8007558faba003aaca0fe400d565d27001aab25e7800755b0bc0104aaead4e400d4b5fff0000000000001755cb831001aaddda7c1b55675f72000000000000352bf6b4001aae2b27cd6556650b2076aca6ec7003555d0dc80eaae049fc00d56d90e2476ab327180000000000001aacba64800d57160be00eabad6581a34e17f1a1efaade3efc3a54ae1722000000000000355d34c8801aaca28e00000000000026ab1701f00d5615dcc005ab13b0e0000000000000eac8ffd90035595ecf814aae87c4404d4b694ae00eab89c720035668db9008aaebb4a00000000000006ac8ced900355cd7cc001a94c2efc00d4b18ea2006ab1fc5300355901dd001aadf36b000d59536e4022ab946f206155cbc0080ea95ebc3c00d446217021aa5786f600755d1d0c001aac8ca4005d570594e016ab308de00b55dce8c801a95f304400d564f670016abb529922d55bcbcc05aaacca6e179d350908a006ab8120800355c477c801a948b45c0ad564287005eab2519f00355c684c801aacd6e7c035565577039aabac57900355a924f815aae0f2fc00d4b5c98a006ab7b75900d55978a7015aaca0e7800d557b230006aba2ce300d55a90e5003a72388c40355747730006aba0ee806b566c519803a94be3748e556759be00eab221160075645554008aae072e000d56e3fb0006a598bc001755d937d003aae8c60000d575e5a2006ab6d9380475593dcf008aace6300000000000000eab8a2b9000000000004aa95b6fdcf5d578d3a21c6a58907a01f55bb89c003aaec425804d5674500016ab6eb2800b559c58580eaade95e400d5652870022a517d3700000000000000000000001d3906a2c086ab9fe31⟩
def bank22 : Bank := ⟨3542650897116,15,1,19,61,5,42,
  0x440e71c600180212a09000a3,
  0xd5b107eb000000000000f5688bcef22d5a32bd6dd4566f1cd900359cb8ae804d66f6427003598eb3e800d673516e0035732421c0355afd0a600000000000000000000002f59befd2c01d688cf080035a14ffb338d672c2db003598f291803566d917a00359c6c634035691275b6a35a76046405d663e3fa02b599214e80bd69be4190035a68f63401d66f294601f5a6d29e00bd69b488d0035a1b6d640ad66e4d3801359b84c6800000000000035a2fe564cd566e332500355715e2801d68e7f272515a1a33e0000000000000759c34b2000d5a42a8506d59c0526419d672568d01f5a12149c00000000000000000000000d66f829b75159c13818000000000000d556b613000d67b6eba00b59d9da2cf956640f250495a6c126400d6913d8d0035a715e2c0bd69a04190000000000000d66e2efa0035a39f89c0000000000⟩
def bank23 : Bank := ⟨10980877872503,47,193,271,947,8,44,
  0xc0202160f260405001004050001000d0000041a0a003a0f000d0b0102003a0222050200010005250a0302031a050b08260800000749002e182e0325080101002614009e4e20090326150f002b0d01000204020002000b000500000a00040001190b0423000b07030325000b0803030207010c150718050b03030e0f1700000c01010605000308001d020105120011010a063604550302120b030e03050703052900a0040907590a0112050905000120021e33050c020604210305001301002e000a00126f1004020514230614082d010101502d430000040102461b2912100b0c0614162b0c0a050a240004120e0027290702000a020003030a05020200040139011c040000070219160200084310,
  0x9af12dc7d001af18925b005af1cddf7001af162efb00000000000014af18831a02cad94787700000000000495af15f7f804eaf24b1c0014af123ad8001acb4aa1c001af152af86f3aeee7e1d001af1555bd00000000000003af32ba1a00baf33c7dd001af0fb2f8008aeeabd9d01daf33a83d001aee84afb005af155278000000000000000000000000faf175f7d00000000000005af3fe61a0000000000000000000000003ad779bbf015af23f1ad001acb70677001af229a3d008af0589a0060ad93f475001af195155001af36fe80003af21df40003aec69255003aeaeb55800000000000009af14b6f8001af11a6f8001aca1cc1f009af23f39800000000000053acb9329a023af16e29a9f5af194fb000000000000878af179e78005af1f4051001acb9fc1f009ab72d63b001af4fbafb120af35ee3d015af4b9e7b006af3260fa001af170155003af150358005af33ff75001ad946419132af51546a006af1087a0036af154dac1d4af14583a00000000000001af1dcca1001af16a036017aca2d419015af2e8c58001af1fe15800baf1277f8285af33dc7a003af330dd50000000000000000000000001af146efb001af4b291a9f5af1a80dd0000000000000000000000001af176f2500000000000001af155609024af1e5bad00000000000003af4b63f800000000000053af189bf8001af0fcfc700000000000006af1496fb001af172a1a00000000000005af1464f8001af211a20005af0eecf800faf34b11d001af13adf800000000000001af3342e000baeeb0a1d00baf3285d50000000000000000000000005af1658622e5af166fce00000000000001acb3f9fa00faf33457b001af377e78003af0fe3f8001af1cd4fb25ead97857700000000000012af1f806000baf18825b001af162efb006af1019c332aaf3aab400000000000002caf16d93d00faf16cb3f012af16da1a006ab7775b68cdaca9fea4051af29c89a001af37d6c0001af13d52c00baf3894d800bacb6a33f009af4b362401daf1e39d8005af1a3b1a012af20377b015af129b58009af3893d8001ac9acd57001af1cfd9d001af17e2f8001af396d5500baf11abf8005aaf6f4f6023ab72a73b008af4f8c7b001af168736001af216e7b001af150258003af4bd3fb001af168416001af12aefb006af199d9a005af239198008af1c23e8001af34c1ce003af19c7d8001af150f9b003af1587dd001af163fba1fdab74e318006acb69b24001af13c2f8001af1e79f8001af262950001ad93c2f7001af244398008ad90ee7a001af34082d001aca2b67f006af1695697d1af16baf8001af1cb758045af30bb1a04aaf4cea28006af32dafd001af17c4980bfacb06f79003af385b96003af17e3f8001af1330b800baf21dbc0078af357760036af16d39a0d8af220c2b003ab53cd79072af13319a003af20d6d8001af376efb06facb4d13c001af34e45b00000000000003aeed047a001af15c5a8003af35e6bd00000000000008af18a3d2001ad941f4a97eacbe98bc00000000000006af1b53d5024ad9714fc001af179d312d9af34fca1001af16bec0008accee6770000000000001eaf16639d078ab552a79045af150bee001af239fb5001af179740001af507b5d0b0ad95644a008af148a9a001aeb2911d001acb4f67a001af163df8001af15ab25021af35b6c0001aeec0f56015aeb0431a16eaf19267b001af322d1a003af16de58149af388158001af38f9d800000000000035ad9389f51acaf3687f8001af1f111a056af4f3a1800000000000005af1e2c1d003ad94b3f700000000000005af3f2ff8001af129158001af17e5bd001af1583bd00000000000311ad994062001af322a1d0000000000008caf120802003af34443920caf33a1fd001af507dce0e0af134e7b003accba1af008af14b0d800bacbfa2fa003af139f95012af1899d5003af1578ba003af32b31a003af202740012af100628003af35f69d005af507d5d00000000000001af308258009af33b355001af38db40086af254dbd001ad94fda7001af12d2f8001ad97587900baf3a3e1a006af17b7c3001af503490001ad9330b7001ad9583bc00faf193a7d000000000000000000000000eaf353360001af1c9b7401aaf1e4a7800faf14f5fb003af22a740008af335295008af14d67b021af5209fb001af21659600faf25001d006aec6cfd5012af3037d6021af50d8ce000000000000aeaf4b3978001af4cbdf8001af1449f800eaf251140021af31ab1b00faf385dbd021af25d6bd012acaea28f001af16acfb001ac96623f00000000000452af24f0e000000000000001ad95c5a7008af40ca3300000000000021af263a1d001af4b7da803faf33505500000000000056af138bb5001acb73917003af35b378003af15ac25001af1965bd001aeaf851d001ac96dd57001af3539ce005af160f2446daf187fab1b6af360760001af1e0739001af35d6c000000000000005af1496f806faf38bdd800eaece717b0000000000000000000000012af16223a4d6af38619a003af3750c000000000000001af34d05b001af3445aa001aec8799d003af103143012af15fc0904eacb3e47a00000000000001af385640003af1e85c5001af32c1f1001af4ba0b0001af14fda800000000000001af14ad58001af1a2bf5032ab5eda4c008af331055001af2186c0005ad935d19001af16d123001af14641a00faf188982003acb6a73f001acb51e7a001af4f5a98006aeae229a006af14725c003af3409a1021af1d861d001ac9e3919005af180fba006af37d23d001af0fadf8001ac9d8c2c001af15d01b08caf192f10001af2fc65b001acb321ba074af1d4664008af15593d00baf176c7b001af12acb0001acac4201001af36cefb0f3af202b78001af16b91a001af26963d001af4fb858003af1951fb001af1424dc006af21e8a0001af22d3cc000ad99886f0000000000000000000000194af156a30001af4ec65a041af33347d001af4e98bf001af1d0433104af23c92d44daf16075f001af3a7ec5001af392ac0001af35199d003aee94f5b006ad5ae93c001af1daf55128af25d9bd204af1c297a6d1af4e9ad304eaecc557b006af4d5aa400000000000001af2328600feaf2554c0021aeaf4a1d008af14285c001af181aba008af4bfb3a021af1749ba27faf15d3f8012af35519a00eaf13b478017af3858d8003acb5b7aa105af19ff3d001af34945b005af31d05b041af182f98003af4e103f001af19649b005af394f98001acb4a85a003af2f861d140af4f6cd8001af20ba20001aca12427001ad942efa032ad9cebb800faf1560ba008af185d05001aed9c1d5017ad979a9a005af119bba001af4da49b009af177f5a001af3536bd11caf18c69a001af1432d3001af1bb9d8003af14aef8017af16242505faef65dfb009ad96a561005af19bcbd001af34abd501aaf309bd6001af15317b001af273a1d001af18241a0ccaf144d5301dad977f95001af14a0b0008af197edd001af1d61350e9af20dd93001af14591a00000000000005acb4643c003af1556bd00000000000001ac9ff737001af17d91a001af4ca109001af17ae9f482af16f7d8030af2426d6003af15030b006af1d93d5001af12bdf8001ad6316bf00baf1df655001af1b703200faf22df7d001acb716bf001af37cfbd001af207163003af35d7c0003aeeabb1d001aca55a3c125af176f5806faf1671d8001af363c20069af516358001af4dd236203aeb5ab1d008ad94bfb9001af3952c0125af18a085003af1c0dfb001af0fab28001af28ae7b029af1885bd001af32d0d5560af37a763001acceafb1001af4da162001af4d56f8003aeaece58001af383ac002caf154078001af19f9fb2e8af30bc9a306af221a3a690af50629b003af37d0bd001af4a7bb800baf1e149501aaf33719d212af33c19a00000000000023af362bfb001ad946fdb014accf30d2001af2f851d02caf38ebbd009aca3dabf001ad962623001af161925001aedd8620003af33bb1d001aee9aefb001af1865ba001af1856f8001af1662f8001af18598500000000000021af16813d012af3856583bcaf18adc0021af23605a001af13c4f6323af19fe58060aca4061500000000000003af1f04b9001af34c33600000000000001af4d262400faf15fbba001af16a1620000000000000000000000000000000000000000000014aaf26d37b0000000000000baf13da2c135af330e6400000000000001af1eccfa001af35b0fb320af1702fb00000000000003af1f5a9a00000000000000000000000000000000019eaf126d7b003af12bef8017aecdfdfb00baf1dbcb100baf2df31a001af15b5bd194af169b5d01eaf0fc41b001af509589059af18cec3036af14c8780f5af15ad2c009af16fa58017af13feb1003af1311fb001af3876c0008af125a40001af14b758033af335be0006af320cbd003af344970001af35ee78003af1794d5001af1bc11a015aeb2b41d00000000000003af2260a5033af31425000000000000000000000003e4af376960001af17a9bd009af1d29354faaf1a8c18024af18833d001aeeaba1d003aef2b31a033af185000001acb46192008af233bfd001af33651d9fcaf532d7600eaf19844e00000000000001af1f3b9a001af1799ba001ac9c8d5401eaf174f420adaf16b8f8003af145a1a00000000000005acb3cea0001af19aefb003af1b591f005af348936005af14a35f003af18d4fb0000000000025eaf350756003af3893bd44daf1ee7d5012af26e29d008ad90dfd400000000000006acb4f35f000000000000f5af372cb8005af5099fa006af1709c0027acd08b3c003af33c3dd001aeea3efb001af15a109001af15a2f800000000000009af17133f001af11e2f8001af1ad1d8001af1f1b1a001af375a3d001af33723d01daf132bf8434af24e1e0001ada4439762faf1d5605001af159efb003af343a1a00baf36cf78009af107278001ad950f9a006af1d5c00001aca18737001af169abd001af16d236005af36171a009ac95b9bc00baf3327fb001af1eccfa01daf2442dd006ad95d45c008ad977515009ab5ce2665c4af18c73d009af34e158003af389340008af173376003af12069301daf14efba009af1e25d8001af164258003aeeb4f5b003af3622bd000000000007bfaeb3ad5b00000000000001af137bb8001aeb2aa1d914af220d7b001af243c2000000000000006af188d3d470af16d9d8001af1ca2fb0000000000000baf17aebd260af1894182bbad9ab75a003af3a4ed8001af1b3d55012aea7429d001ad94ad57001af35818b00000000000000000000000000000000000000000000134af24e16d099af345f55588af1d009d000000000000000000000000000000000030af177c320000000000000000000000001ac9fa6bf0b3af34e036008af13d23a05faf1252d3001af2f9258012af14481b006af106478001af1319ba001af140c1b012af4cb23a001af131df8001af382afb003aca2d73c059acb46574005ac96a36103faf1604bd008af218158006af235d40006af507abd001af34ad3d00baf15a7f8015af121782001af14d2fb00faf1230ba01daf15a71a001af3432bd33faf3b05c0001af130ddb00faf342ad6009af4ffad8001af14b2f8003acb9c3810baaf34f955005af169cbd005ab5ee118111af1e1a09001af1419ba005ad980562014af206a58001af19cdd8001af362efb0d8af175620001af4f3fbd006af19121b001af1df140001af1fa9bd069acb5abdf005af18667a00000000000001af4c041a003af1de255053acb717b700000000000001af383d9a07daccc6b9a000000000007fdaf238cfb003af1cce55000000000000b7af13c69b001af36624000000000000001af239fb5014af27379d003ad92c619003ac9e883505faf152f3f035aab38879024af4e6e30009af340daa001af3577e0087aae605be001ad9449f7001ac9e862c006af4e9c3a071af397fad003af385b7d001ad95a919006ad9bf17a001af4b56c3005af137db8009af357be05c9ab642469012af14ef7b012af2f36ce00000000000038af1302fa003af143b20001af18bafb001af239a9603faf14d81a293af1a62ba009af37c6c0006af1b079d035af33c85b5f4af18591b00faf1164ba00000000000005af14e813003ab79fe18006af4aa228001af247abd008af34c44500000000000001af3577e0012af3067fb014af371a7f006af165978014ad9145ba003af34ae3d576af1b505f001af16e3fb71aaf369b7b001af32f51a001af12304300baf3834ad32daf12bb93001acb6aafa001af19a71d003ab723962015af239bcc001af35bd8b003af142f49001af32d87d173af1a22953e9af37e0fb009af338178001af3687e8003af2196d8001aed75f7b00000000000005af17559b76aaf1d1778003ac9d570800faf19f75b003af34fece00000000000004aad470be003acb40838005af16fcbd001af33d11500eaf0ea83a01daf523bf806faf1b4852003af15fffb7ddaf1ee71a0d2ad9a6c7a001aecbee78001af15b75a001af11fd1a001af1e111d5aeaf53813a005af14a0fb474af1bc6d5009accdc951003aef4ff7b001af4ff89a001af0f99ba07daf340aa1001af146fdc003af137aba032ad954377001af4d3fba03faf594cf8006af1c635c00eaf17f97b01eaf2394a0001af338f987daaf560b1a001af14979b008acb422191adaf16341a477af1684f8001af16eaa0001af17587d003af32d97d01daf1102bf005af398f58003af155aba003af320bba001ad955077003af35461d01aaf35633b006ad95f257001af13f11a267aee161fb001af123158008af4c05d8003aeee8b1a001af5129c7001af3612b8009af14bb58005af15919b001af1469ba00baeec1e1a001af3782fb001ad968719003af30d3e9001af117944003af331415001af1455b00000000000000000000000001af0fce054c7acb502e7001af329b74005af163ff8006af136578001af1272f800000000000006af15fcfb001af16fabd001af1256c0001af34911d001af1da555017ad98e0bc02caf382c0000000000000000000000000000000000000000000000000000000000000000000000faf4a781a01daf36e46700000000000006af20ec10001af232ac0001af216c7b00000000000001af30d87a001af193ec5023ac94affa001af1446b3001af23cfc0003af37abfb01aaedd34e000000000000⟩
def bank24 : Bank := ⟨4670200238132,11,67,23,71,6,43,
  0x20400b0114e800004f640042b9f284009,
  0xed87332b8c00000000000036229b0be0000000000000d7b5ddddc0bb118752f803623052e3022c4843e8800000000000000000000000d61d015af0000000000004588c6591015b0e9e5bc00000000000016c45f886e00d88c152cc01b12366ac80000000000006c4441d32045877cd20801af9829710115d9c863703ec4620fee00d87329a7c01b14e415c3016252f19300000000000000000000021faed0281980361c3f699016c46df1b002d875eade003b0e9cef182561958974006c461cabe0000000000005b117544f80762a139b800ec37839880758a8746d00faf6c8b4f01d622a6552016c3b2233e00d8a7862e001aecfabbb80361d2e4c400ec329298804d889c92f801b0ee9ed884f61e9cc7e00ec3b5a89002d88bd457c27b0e9941a1375f29517901ac391523e00d87453df814b0e9461c05961d1676f0000000000009588a753586fb0e87b3991b5f1d5eb7006c38c08f4035874f0fe017b151361a00d623070fb006c3a5057001d8735417c06b11151ca80762463e3c⟩
def bank25 : Bank := ⟨78403735204557,74,197,89,293,7,47,
  0x6181a8a85548200146d906001142604125021c380001401c0400d003e58c84007800f032d407001820f02fc0001e041400848281302c819061c00d0c5000a36006070e000ab000400614040a7,
  0xd9782be1200000000000003565cfa8e08006cac3ff81000d97482c54001b2f886afc000000000000052cb8252e900bd975f6fc4000000000000000000000003f5ecbc5ae09181d977d58f200000000000000765ce2da68006cbbc5f18001d96c89cb4001b2eb0b2606ad629a6003805ecabc4e3b030597358766003b3091396800365d9a0348006cbb9a909011d97821a1200eb16bcf05c00765d0a14f8006cac76f18001d973d4598001b2e8ae378017655ff692000000000000000d97437682003b2ead06c000d6261e27b8006cbab44a900459782723000000000000000365b0983d00cacbb015a8014d9751383000000000000000000000000000000000000001d97373e0b0cab2ec1fcfc1076561b34480000000000001fd9639696000000000000000d65d504e38022c53781400000000000011d3b2b24cb3000b65d7cb3c0016cba555f5000d964e7ef8001b2e4fe4058b365bc6e3d00dacb9b12cc000d9767442200000000000000b62d0c01b8022cabc7f7800000000000000000000000000365d049880006cb8eeabf000d972f617e0000000000001015dde256e800000000000000d96c2fab400000000000000d664d25f48006cb6e007a001d991a257e2f3b2e78eff401365d4a55f80cacb62b730000d976943300000000000000000000000000000000000000ed9931c0d2001b2ea171e00e365d04d5c8026cb1f82b0004d8b482aca006b2e95bb7c00765d0e2dd04becb9ff898000d976bff12003b2affa49000765d20933000ecb9f3ec1000d98441ab4003b2afcc82429565d269be8006cba2d67503ed977b3a12001b2b093d8000365e112cc0006cc809abf000d973692b4001b2e6aa78400d65da8074000ecba657bf00f5974a6342001b326349a400365db9acc130acba19739000d974d301004bb2e6de4600036625e3408006c5a95f08005d95913a7e001b2b0ded8000365987c80800ecbad2009002d9760c730006b1672462009762cf22a40006cba4bda8000d8b6180ee006b2cce37d803b65d07fcc000ecb9dd5b8056d973b922000fb2e8a2af8003665626ad02c2cb7624da0045973c4792474b2e6e058001d65b229ed093acb9dee41000d8b35432e001b2e885a40007662f086d0016cb2bfdc4000d9724c610001b2e9a88200036598c3f00006cba55afd00758d1e7c3c00bb2e62940401f662df22d0006cbb11b1801fd96000512008b2b04fbfccb965d409cc0006cb7f7969001d9747fe52001b2ec8ac4400365d264408006cb2181f52fed974ba8ea009b2aedfe7c03d65d3135f803ecba5a898181d9741be28203b2c924bd400365cc2c748052cb9cf3d806c5965598a4001b1681f20000365d80d5f8016c685848f00359764e330001b2b09969000d656a03c88026c5b00197001d973806d204bb170b1a5c02565d514188022cabb4e4b002d9745f8020e4b2c790fa403b65dd161c80fecac467bf000d97553010143b2e9972400036627034097eacb9f8b89001d97473360005b2e9d9e6001165daf78c0006c5a7408800ed97783712005b2eac48e05e765d1805880a6cb80aebf000d967238b600000000000000000000000000000000000000d957e507e00000000000001765df854c0006ccab565a000d97675c8c017b2af5fda000365d76c180006cb9f7281000d973a7ab4001b158a7abc00365d214e80006cc9a496903c597598570005b2c7849e800365cec3268266cc9a9569000d9747fc5200fb2ea2027c01d65d8317c0016cb36e88168d5965fd1aa001b2ee8fc2400365cc4248000000000000068d976cb612001b2ee1866014b62d6d7578086cba3f29a02d596f00e7e001b2e3fee04971656a5e8c00000000000000000000000000000000000000b65ba27ad0016cc8c1cbf000000000000071b2e957db403565d44580930acba0660c000000000000001b2e82816187d65d32218000000000000003597147c42000000000000003656bcc4c013acb9e4e3a000d97534b3e00bb300e7efc0036560c1008016cac955f5000d975ae330001b2e73da34007656a2ebc0016cb9e025f25dd96c7b4b4006b2e775ce000d655d9df48006cb1f15b0000d97513222001b2e70e00400365da142c0006cba3e5bf000d974f138e001b2ec779a000b664c6a34826ecb9d6124007d9744a40209cb168c56f827765aa3608803ecc89ed24001d9732401200000000000000365d9238c0006cba79808000d8345ace8008b2eb0ece001362ce2c1f0006cabeccf00165963ecfd2035af20a623c44962d02185860acbfc781f11fd976bda22001b16d63c20003662799408016cbbea398000d976ffb30001b326ede7c003655e99408006cba025b0000000000000001b2ed57c24000000000000006cba553f5⟩
def bank26 : Bank := ⟨232845891392803,7,45,17,59,5,48,
  0x19001c200006308ec101a3,
  0x1da91323af3b55a9a462f9000000000000001da946e62c000000000000000da845c33c000000000000007da6e477ef1bdda99eb6b9001d95356a07002da75bf4733f45a6d3fa11002d9b10b078001da6b6fee00665a70853f919fda6c4e536000da8408bfb000da710ae79000da857a4df00359ab7005f092da942e491010da9025636000d9d104642002da943f92c000d9be1bcae000da8f403d201b5a8e9d022001da847462c7205a93c94bd005da85fed25000000000000001da7436b91000da8a0b5a80000000000000095a6e9c2f3001da711b379002da9214d6cd3c5a8a4d52202d5a951c66500000000000003eda6d220ef000000000000000000000000007da7e4b1af000da6bcfff6000da70ed9b97205a91ec758000da950ef4a000000000000000000000000034d9d330c5b000da6db4e43000000000000000000000000000da932d85c000000000000041da6f908969a7d9d4e9e2b000000000000⟩
def bank27 : Bank := ⟨124293577170760,5,8,13,37,4,47,
  0xa0200c3c0d6a7,
  0x6b7396992a007696671665c42d6a0f7d1c0000000000000000000000000000000000000000000000007db9a6632e8000000000000036e2f999fc016dcd41ab7400db9aa8bcc00eb7203822d0076a8d07dd000000000000000da59832cb01db726725c8000000000000006dc867d62c05db9cf06c2001b725271f80976e72c1e6800edc796bd2002db8ff74e6808b73ad8b4d0036e22dc29fb46dc7919e3402db6323ff4801b719572c20036da98ba40006dc7a55f20035b8c618b1014b7178429e0076e69200ba006dcea7a8d002db9bec4e6801b71f8f8b8⟩
def bank28 : Bank := ⟨663929535575149,12,17,13,37,4,50,
  0x31ff00012520a,
  0x255c764b4e1c00d72466dec1001dc8fc6b5040077232a443e0035c74be77f801d72450c793005dbccb678f400b72416a0de000db5160504800b71c0eae4101c5c6e41f1f400371d3d7069000dc74dcc1a400b71d6e45881d55c823ea65001f71d572341001dc65230fcc0136d4676b690045c73f94dd8301723cf6bc10275c64e5644c000000000000000000000000000771d50ada1014dc64e51a4c01d724512bac0000000000000000000000000001dc8e6f6a8400000000000000000000000003cb69c76d376000dbb984ca480bf71d8f0d7796f5c907ed1b010772403fcde⟩
def bank29 : Bank := ⟨2351231284502691,9,25,29,97,5,52,
  0x7008c5080091014a2a40004d700102001281,
  0xeeb2d2a986000000000000000000000000000006eb2b28e6202a2e52aafd2800000000000000006eb2473b7f0006eb26964780006eb2edc3a9002eeb1f7a07f006aeabfb87180052eb2fbec6900000000000000006eac23c3180006eb2da6478001aeb278939c0006e523a6477000eeb27e2a380006eb2258f1c000eecd6ce3e9003aeb2063a620006eb29d711c0006e5189417e0006eb2a44ed8000eeb302ed720506eb36f882800000000000000006eb35841d1003aecd4d979c0026eb31dada900000000000000000000000000003aeb346dfc6000ee533a42d0000eeb31e958602baeb2a4dbb805c6eb1b2537f008eeb22da21c0006eb331c231000eeb2fcd02c0026eb294d669008eeba1fe476000eecd5c381c0006eba76f6c90006eb2e6ca4c0006eb2b049a90006eac0d1cc10b66eb9da730700000000000000006eb2948e62000eeb24a8638000eeb27b657885a6eb17f60a2000eeb3485d3f0056ecd6a8f380006eb216e91c0006eb2a5911c0016eb2a33a8600000000000000052eb2ab8df80000000000000000000000000000000000000001336eb19201e20006eccbcbe780016ecd6ce4e90006eba5cf7a00000000000000000eeb2b622e9000eeb1feb09b0006e53039e550006eb2852e180006eb1978f9b02baeb32a002900ceecd8aa1e90006eba5b6e400006e523c371b000eeb1b2bf78012aeb25fb59c0006eb1da64780006eba5565090006eb2c285380016ec31b8c6900caeb30698790006eccda64780982eb9fa06b00322eb31bede9001aeb25dc0f8002eeb2f1ce46024aeb2ff0c2901d2eac238c18003eeb24b3e1c0016eb2e0f8a20000000000000⟩
def bank30 : Bank := ⟨17300671395642148,10,8,11,29,4,54,
  0x10403c2300,
  0xde75ace9a000000000000000000de91f3d53a00037a70d29ac402fdd4a5940ce00177a289b3c6800000000000000011795fe9790c000000000000000137a442faadc000de91542891001d7a44efb4dc0d55e585f2f4300000000000000000de8cc80d6000000000000000000ddd16ac6b6001f773168c8640000000000000000d7a2bb13268022de74a7dd80000b7a325f3068004de755f95a0000775705d6ec00000000000000f5db79d3a6ec8c000de750d3b80001f76d21a517c000ddcc8c977f⟩
def bank31 : Bank := ⟨5354342841341265,9,17,17,41,4,53,
  0x200170220300031d,
  0xdf8a0702a6000efc61e484340257e28ab28b0003bf16178cd8001df8a5be56c000000000000007db7b2fda382e033bb5412d186038de4c5773ce0006fd4573a0f00037e309854740000000000000982df8b882aa80006fb504ae2200037e2a267030000000000000000d5ecbdd2f4b8052fc5ba252a80037e2ab8ec3000bbf1890e7380035fa8c013dd800efcd70af1bc0257e2c009798001bd97f72617000df8b23e4ec0006fc51c10d300ad7dba78ae6c001bf13dc054c007dfa8828ae408aafd4194d234000000000000008abcd1d1b29d000dfa813a5fd809ef65a9b0d1800000000000000d7bf145b324c0000000000000000000000000001cd7e2ffeeed2001bf4fdc4bfb⟩
def bank32 : Bank := ⟨5978601917301021,4,5,7,13,2,53,
  0x240,
  0x3820bf5593c000000000000000000000000000007040ebfe5380000000000000a9ec0ddc4608e000e0732d1de58166fd74f40a7600781f0c2b40a08cc0db919d85800e06e90bd62c00000000000000000000000000⟩
def bank33 : Bank := ⟨359588196668015,4,6,7,13,1,49,
  0x0,
  0x28e164d74a4dc0f0b24dfcb6e000000000000000000000000076164b9461dc230b283f15180000000000000000000000000000000000000170b6a5513db⟩
def bank34 : Bank := ⟨1,1,4,3,5,1,1,
  0x0,
  0x0⟩
def bank35 : Bank := ⟨103807587331240514,2,8,5,11,1,57,
  0x0,
  0x36f1ce0df3670400000000000000001c737f8c6de1b86639afef39208000000000000000138e6a243fed8000000000000000000000000000000071cd9cf1b3040000000000000000000000000000⟩
def bank36 : Bank := ⟨9527424684365240,1,3,7,7,1,54,
  0x0,
  0x21d9246bef95b7226491cd08c2dc0000000000000⟩
def bank37 : Bank := ⟨519095223241914093,3,1,5,7,1,59,
  0x0,
  0x1caeb93c33db79a192d78f7db76000000000000000000000000000000003caec5bc341b400000000000000000000000000000⟩
end Hpt



namespace Hpt
open OMA.S_oeis_a336431

set_option maxHeartbeats 600000000 in
set_option maxRecDepth 100000 in
theorem no_seed (n M : ℕ) (Y q : ℤ) (hs : Seed n M Y q)
    (sp : Sparse n) (hn : n ∉ singletons) : False := by
  obtain ⟨i,e⟩ := hs.two
  by_cases h : 38 ≤ i
  · have hm : M=274877906944*2^(i-38) := by
      rw [show (274877906944:ℕ)=2^38 by rfl,← pow_add,Nat.add_sub_of_le h]
      exact e
    rw [hm] at hs
    exact large ⟨i-38,rfl⟩ hs
  have bound : i ≤ 37 := by omega
  rw [e] at hs
  interval_cases i
  · have pass0 : certificate 1 2 0 [] bank0 = true := by decide +kernel
    exact certificate_ok hs sp hn pass0
  · have pass1 : certificate 2 1 0 [] bank1 = true := by decide +kernel
    exact certificate_ok hs sp hn pass1
  · have pass2 : certificate 4 3 0 [] bank2 = true := by decide +kernel
    exact certificate_ok hs sp hn pass2
  · have pass3 : certificate 8 4 2 [2] bank3 = true := by decide +kernel
    exact certificate_ok hs sp hn pass3
  · have pass4 : certificate 16 2 1 [4] bank4 = true := by decide +kernel
    exact certificate_ok hs sp hn pass4
  · have pass5 : certificate 32 1 18 [8,2] bank5 = true := by decide +kernel
    exact certificate_ok hs sp hn pass5
  · have pass6 : certificate 64 3 9 [16,4] bank6 = true := by decide +kernel
    exact certificate_ok hs sp hn pass6
  · have pass7 : certificate 128 4 42 [32,8,2] bank7 = true := by decide +kernel
    exact certificate_ok hs sp hn pass7
  · have pass8 : certificate 256 2 21 [64,16,4] bank8 = true := by decide +kernel
    exact certificate_ok hs sp hn pass8
  · have pass9 : certificate 512 1 73 [128,32,8] bank9 = true := by decide +kernel
    exact certificate_ok hs sp hn pass9
  · have pass10 : certificate 1024 3 224 [256,64,16,2] bank10 = true := by decide +kernel
    exact certificate_ok hs sp hn pass10
  · have pass11 : certificate 2048 4 112 [512,128,32,4] bank11 = true := by decide +kernel
    exact certificate_ok hs sp hn pass11
  · have pass12 : certificate 4096 2 1931 [1024,256,64,8,2] bank12 = true := by decide +kernel
    exact certificate_ok hs sp hn pass12
  · have pass13 : certificate 8192 1 2528 [2048,512,128,16,4] bank13 = true := by decide +kernel
    exact certificate_ok hs sp hn pass13
  · have pass14 : certificate 16384 3 7514 [4096,1024,256,32,8,2] bank14 = true :=
      assembled (by decide) (join5 []
         (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    exact certificate_ok hs sp hn pass14
  · have pass15 : certificate 32768 4 3757 [8192,2048,512,64,16,4] bank15 = true :=
      assembled (by decide) (join5 []
         (by decide +kernel)
         (by decide +kernel)
         (by decide +kernel)
         (join5 [3]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
         (by decide +kernel))
    exact certificate_ok hs sp hn pass15
  · have pass16 : certificate 65536 2 9691 [16384,4096,1024,128,32,8] bank16 = true := by decide +kernel
    exact certificate_ok hs sp hn pass16
  · have pass17 : certificate 131072 1 28283 [32768,8192,2048,256,64,16,2] bank17 = true :=
      assembled (by decide) (join5 []
         (join5 [0]
          (by decide +kernel)
          (by decide +kernel)
          (by decide +kernel)
          (join5 [0,3]
           (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
          (by decide +kernel))
         (join5 [1]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
         (by decide +kernel)
         (by decide +kernel)
         (by decide +kernel))
    exact certificate_ok hs sp hn pass17
  · have pass18 : certificate 262144 3 53204 [65536,16384,4096,512,128,32,4] bank18 = true := by decide +kernel
    exact certificate_ok hs sp hn pass18
  · have pass19 : certificate 524288 4 339102 [131072,32768,8192,1024,256,64,8,2] bank19 = true :=
      assembled (by decide) (join5 []
         (join5 [0]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
         (by decide +kernel)
         (by decide +kernel)
         (join5 [3]
          (by decide +kernel)
          (by decide +kernel)
          (by decide +kernel)
          (join5 [3,3]
           (by decide +kernel)
           (by decide +kernel)
           (join5 [3,3,2]
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
           (by decide +kernel)
           (by decide +kernel))
          (by decide +kernel))
         (join5 [4]
          (by decide +kernel)
          (by decide +kernel)
          (join5 [4,2]
           (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
          (by decide +kernel)
          (by decide +kernel)))
    exact certificate_ok hs sp hn pass19
  · have pass20 : certificate 1048576 2 169551 [262144,65536,16384,2048,512,128,16,4] bank20 = true :=
      assembled (by decide) (join5 []
         (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    exact certificate_ok hs sp hn pass20
  · have pass21 : certificate 2097152 1 1061338 [524288,131072,32768,4096,1024,256,32,8,2] bank21 = true :=
      assembled (by decide) (join5 []
         (join5 [0]
          (by decide +kernel)
          (by decide +kernel)
          (by decide +kernel)
          (join5 [0,3]
           (join5 [0,3,0]
            (by decide +kernel)
            (join5 [0,3,0,1]
             (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
           (by decide +kernel)
           (by decide +kernel)
           (join5 [0,3,3]
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)
            (join5 [0,3,3,4]
             (by decide +kernel)
             (by decide +kernel)
             (join5 [0,3,3,4,2]
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
             (by decide +kernel)
             (by decide +kernel)))
           (by decide +kernel))
          (by decide +kernel))
         (join5 [1]
          (join5 [1,0]
           (by decide +kernel)
           (by decide +kernel)
           (join5 [1,0,2]
            (by decide +kernel)
            (by decide +kernel)
            (join5 [1,0,2,2]
             (by decide +kernel)
             (by decide +kernel)
             (join5 [1,0,2,2,2]
              (by decide +kernel)
              (by decide +kernel)
              (by decide +kernel)
              (join5 [1,0,2,2,2,3]
               (by decide +kernel)
               (by decide +kernel)
               (by decide +kernel)
               (join5 [1,0,2,2,2,3,3]
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
               (by decide +kernel))
              (by decide +kernel))
             (by decide +kernel)
             (by decide +kernel))
            (by decide +kernel)
            (by decide +kernel))
           (by decide +kernel)
           (by decide +kernel))
          (by decide +kernel)
          (join5 [1,2]
           (by decide +kernel)
           (by decide +kernel)
           (by decide +kernel)
           (join5 [1,2,3]
            (by decide +kernel)
            (join5 [1,2,3,1]
             (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
            (by decide +kernel)
            (join5 [1,2,3,3]
             (by decide +kernel)
             (by decide +kernel)
             (by decide +kernel)
             (join5 [1,2,3,3,3]
              (by decide +kernel)
              (by decide +kernel)
              (join5 [1,2,3,3,3,2]
               (by decide +kernel)
               (by decide +kernel)
               (join5 [1,2,3,3,3,2,2]
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
               (by decide +kernel)
               (by decide +kernel))
              (by decide +kernel)
              (by decide +kernel))
             (by decide +kernel))
            (by decide +kernel))
           (by decide +kernel))
          (by decide +kernel)
          (by decide +kernel))
         (by decide +kernel)
         (join5 [3]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
         (join5 [4]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
    exact certificate_ok hs sp hn pass21
  · have pass22 : certificate 4194304 3 530669 [1048576,262144,65536,8192,2048,512,64,16,4] bank22 = true :=
      assembled (by decide) (join5 []
         (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    exact certificate_ok hs sp hn pass22
  · have pass23 : certificate 8388608 4 1241897 [2097152,524288,131072,16384,4096,1024,128,32,8] bank23 = true :=
      assembled (by decide) (join5 []
         (by decide +kernel)
         (by decide +kernel)
         (by decide +kernel)
         (join5 [3]
          (by decide +kernel)
          (by decide +kernel)
          (by decide +kernel)
          (join5 [3,3]
           (by decide +kernel)
           (by decide +kernel)
           (join5 [3,3,2]
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
           (by decide +kernel)
           (by decide +kernel))
          (by decide +kernel))
         (join5 [4]
          (by decide +kernel)
          (by decide +kernel)
          (join5 [4,2]
           (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
          (by decide +kernel)
          (by decide +kernel)))
    exact certificate_ok hs sp hn pass23
  · have pass24 : certificate 16777216 2 1597511 [4194304,1048576,262144,32768,8192,2048,256,64,16,2] bank24 = true :=
      assembled (by decide) (join5 []
         (by decide +kernel)
         (by decide +kernel)
         (by decide +kernel)
         (by decide +kernel)
         (join5 [4]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
    exact certificate_ok hs sp hn pass24
  · have pass25 : certificate 33554432 1 5681568 [8388608,2097152,524288,65536,16384,4096,512,128,32,4] bank25 = true :=
      assembled (by decide) (join5 []
         (join5 [0]
          (by decide +kernel)
          (by decide +kernel)
          (by decide +kernel)
          (join5 [0,3]
           (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
          (by decide +kernel))
         (join5 [1]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
         (by decide +kernel)
         (by decide +kernel)
         (by decide +kernel))
    exact certificate_ok hs sp hn pass25
  · have pass26 : certificate 67108864 3 41903284 [16777216,4194304,1048576,131072,32768,8192,1024,256,64,8,2] bank26 = true :=
      assembled (by decide) (join5 []
         (join5 [0]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
         (by decide +kernel)
         (by decide +kernel)
         (by decide +kernel)
         (by decide +kernel))
    exact certificate_ok hs sp hn pass26
  · have pass27 : certificate 134217728 4 20951642 [33554432,8388608,2097152,262144,65536,16384,2048,512,128,16,4] bank27 = true :=
      assembled (by decide) (join5 []
         (by decide +kernel)
         (by decide +kernel)
         (by decide +kernel)
         (join5 [3]
          (join5 [3,0]
           (by decide +kernel)
           (by decide +kernel)
           (by decide +kernel)
           (join5 [3,0,3]
            (join5 [3,0,3,0]
             (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
           (by decide +kernel))
          (by decide +kernel)
          (by decide +kernel)
          (join5 [3,3]
           (by decide +kernel)
           (by decide +kernel)
           (join5 [3,3,2]
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
           (by decide +kernel)
           (by decide +kernel))
          (by decide +kernel))
         (join5 [4]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
    exact certificate_ok hs sp hn pass27
  · have pass28 : certificate 268435456 2 10475821 [67108864,16777216,4194304,524288,131072,32768,4096,1024,256,32,8,2] bank28 = true :=
      assembled (by decide) (join5 []
         (by decide +kernel)
         (join5 [1]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
         (by decide +kernel)
         (by decide +kernel)
         (by decide +kernel))
    exact certificate_ok hs sp hn pass28
  · have pass29 : certificate 536870912 1 127308223 [134217728,33554432,8388608,1048576,262144,65536,8192,2048,512,64,16,4] bank29 = true :=
      assembled (by decide) (join5 []
         (join5 [0]
          (by decide +kernel)
          (by decide +kernel)
          (by decide +kernel)
          (join5 [0,3]
           (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
          (by decide +kernel))
         (join5 [1]
          (join5 [1,0]
           (by decide +kernel)
           (by decide +kernel)
           (join5 [1,0,2]
            (by decide +kernel)
            (by decide +kernel)
            (join5 [1,0,2,2]
             (join5 [1,0,2,2,0]
              (by decide +kernel)
              (by decide +kernel)
              (join5 [1,0,2,2,0,2]
               (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
              (by decide +kernel)
              (by decide +kernel))
             (by decide +kernel)
             (join5 [1,0,2,2,2]
              (by decide +kernel)
              (by decide +kernel)
              (by decide +kernel)
              (join5 [1,0,2,2,2,3]
               (by decide +kernel)
               (by decide +kernel)
               (by decide +kernel)
               (join5 [1,0,2,2,2,3,3]
                (by decide +kernel)
                (by decide +kernel)
                (by decide +kernel)
                (join5 [1,0,2,2,2,3,3,3]
                 (by decide +kernel)
                 (by decide +kernel)
                 (join5 [1,0,2,2,2,3,3,3,2]
                  (by decide +kernel)
                  (by decide +kernel)
                  (join5 [1,0,2,2,2,3,3,3,2,2]
                   (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
                  (by decide +kernel)
                  (by decide +kernel))
                 (by decide +kernel)
                 (by decide +kernel))
                (by decide +kernel))
               (by decide +kernel))
              (by decide +kernel))
             (by decide +kernel)
             (by decide +kernel))
            (by decide +kernel)
            (by decide +kernel))
           (by decide +kernel)
           (by decide +kernel))
          (by decide +kernel)
          (join5 [1,2]
           (by decide +kernel)
           (by decide +kernel)
           (by decide +kernel)
           (join5 [1,2,3]
            (by decide +kernel)
            (join5 [1,2,3,1]
             (join5 [1,2,3,1,0]
              (by decide +kernel)
              (by decide +kernel)
              (join5 [1,2,3,1,0,2]
               (by decide +kernel)
               (by decide +kernel)
               (by decide +kernel)
               (by decide +kernel)
               (join5 [1,2,3,1,0,2,4]
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
              (by decide +kernel)
              (by decide +kernel))
             (by decide +kernel)
             (by decide +kernel)
             (by decide +kernel)
             (by decide +kernel))
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
           (by decide +kernel))
          (by decide +kernel)
          (by decide +kernel))
         (by decide +kernel)
         (join5 [3]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
         (by decide +kernel))
    exact certificate_ok hs sp hn pass29
  · have pass30 : certificate 1073741824 3 185724424 [268435456,67108864,16777216,2097152,524288,131072,16384,4096,1024,128,32,8] bank30 = true :=
      assembled (by decide) (join5 []
         (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    exact certificate_ok hs sp hn pass30
  · have pass31 : certificate 2147483648 4 92862212 [536870912,134217728,33554432,4194304,1048576,262144,32768,8192,2048,256,64,16,2] bank31 = true :=
      assembled (by decide) (join5 []
         (by decide +kernel)
         (by decide +kernel)
         (by decide +kernel)
         (join5 [3]
          (join5 [3,0]
           (by decide +kernel)
           (by decide +kernel)
           (by decide +kernel)
           (join5 [3,0,3]
            (join5 [3,0,3,0]
             (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
           (by decide +kernel))
          (by decide +kernel)
          (by decide +kernel)
          (join5 [3,3]
           (by decide +kernel)
           (by decide +kernel)
           (join5 [3,3,2]
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
           (by decide +kernel)
           (by decide +kernel))
          (by decide +kernel))
         (join5 [4]
          (by decide +kernel)
          (by decide +kernel)
          (join5 [4,2]
           (join5 [4,2,0]
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)
            (join5 [4,2,0,4]
             (by decide +kernel)
             (by decide +kernel)
             (join5 [4,2,0,4,2]
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
             (by decide +kernel)
             (by decide +kernel)))
           (by decide +kernel)
           (by decide +kernel)
           (by decide +kernel)
           (by decide +kernel))
          (by decide +kernel)
          (join5 [4,4]
           (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))))
    exact certificate_ok hs sp hn pass31
  · have pass32 : certificate 4294967296 2 46431106 [1073741824,268435456,67108864,8388608,2097152,524288,65536,16384,4096,512,128,32,4] bank32 = true := by decide +kernel
    exact certificate_ok hs sp hn pass32
  · have pass33 : certificate 8589934592 1 2464621803 [2147483648,536870912,134217728,16777216,4194304,1048576,131072,32768,8192,1024,256,64,8,2] bank33 = true :=
      assembled (by decide) (join5 []
         (join5 [0]
          (by decide +kernel)
          (by decide +kernel)
          (by decide +kernel)
          (join5 [0,3]
           (join5 [0,3,0]
            (by decide +kernel)
            (join5 [0,3,0,1]
             (by decide +kernel)
             (by decide +kernel)
             (by decide +kernel)
             (by decide +kernel)
             (join5 [0,3,0,1,4]
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
           (by decide +kernel)
           (by decide +kernel)
           (by decide +kernel)
           (by decide +kernel))
          (by decide +kernel))
         (join5 [1]
          (by decide +kernel)
          (by decide +kernel)
          (join5 [1,2]
           (by decide +kernel)
           (by decide +kernel)
           (by decide +kernel)
           (join5 [1,2,3]
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
           (by decide +kernel))
          (by decide +kernel)
          (by decide +kernel))
         (by decide +kernel)
         (by decide +kernel)
         (by decide +kernel))
    exact certificate_ok hs sp hn pass33
  · have pass34 : certificate 17179869184 3 4284068714 [4294967296,1073741824,268435456,33554432,8388608,2097152,262144,65536,16384,2048,512,128,16,4] bank34 = true := by decide +kernel
    exact certificate_ok hs sp hn pass34
  · have pass35 : certificate 34359738368 4 2142034357 [8589934592,2147483648,536870912,67108864,16777216,4194304,524288,131072,32768,4096,1024,256,32,8,2] bank35 = true :=
      assembled (by decide) (join5 []
         (by decide +kernel)
         (join5 [1]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
         (by decide +kernel)
         (join5 [3]
          (join5 [3,0]
           (by decide +kernel)
           (by decide +kernel)
           (by decide +kernel)
           (join5 [3,0,3]
            (join5 [3,0,3,0]
             (join5 [3,0,3,0,0]
              (by decide +kernel)
              (by decide +kernel)
              (by decide +kernel)
              (join5 [3,0,3,0,0,3]
               (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
              (by decide +kernel))
             (by decide +kernel)
             (by decide +kernel)
             (join5 [3,0,3,0,3]
              (by decide +kernel)
              (by decide +kernel)
              (join5 [3,0,3,0,3,2]
               (by decide +kernel)
               (by decide +kernel)
               (join5 [3,0,3,0,3,2,2]
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
               (by decide +kernel)
               (by decide +kernel))
              (by decide +kernel)
              (by decide +kernel))
             (by decide +kernel))
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel))
           (by decide +kernel))
          (by decide +kernel)
          (by decide +kernel)
          (join5 [3,3]
           (by decide +kernel)
           (by decide +kernel)
           (join5 [3,3,2]
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)
            (by decide +kernel)
            (join5 [3,3,2,4]
             (join5 [3,3,2,4,0]
              (by decide +kernel)
              (by decide +kernel)
              (by decide +kernel)
              (join5 [3,3,2,4,0,3]
               (by decide +kernel)
               (by decide +kernel)
               (by decide +kernel)
               (join5 [3,3,2,4,0,3,3]
                (join5 [3,3,2,4,0,3,3,0]
                 (by decide +kernel)
                 (by decide +kernel)
                 (join5 [3,3,2,4,0,3,3,0,2]
                  (by decide +kernel)
                  (by decide +kernel)
                  (by decide +kernel)
                  (by decide +kernel)
                  (join5 [3,3,2,4,0,3,3,0,2,4]
                   (by decide +kernel)
                   (by decide +kernel)
                   (by decide +kernel)
                   (join5 [3,3,2,4,0,3,3,0,2,4,3]
                    (by decide +kernel)
                    (by decide +kernel)
                    (join5 [3,3,2,4,0,3,3,0,2,4,3,2]
                     (by decide +kernel)
                     (by decide +kernel)
                     (join5 [3,3,2,4,0,3,3,0,2,4,3,2,2]
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
                     (by decide +kernel)
                     (by decide +kernel))
                    (by decide +kernel)
                    (by decide +kernel))
                   (by decide +kernel)))
                 (by decide +kernel)
                 (by decide +kernel))
                (by decide +kernel)
                (by decide +kernel)
                (by decide +kernel)
                (by decide +kernel))
               (by decide +kernel))
              (by decide +kernel))
             (by decide +kernel)
             (by decide +kernel)
             (join5 [3,3,2,4,3]
              (by decide +kernel)
              (by decide +kernel)
              (join5 [3,3,2,4,3,2]
               (by decide +kernel)
               (by decide +kernel)
               (join5 [3,3,2,4,3,2,2]
                (by decide +kernel)
                (by decide +kernel)
                (join5 [3,3,2,4,3,2,2,2]
                 (by decide +kernel)
                 (by decide +kernel)
                 (by decide +kernel)
                 (join5 [3,3,2,4,3,2,2,2,3]
                  (join5 [3,3,2,4,3,2,2,2,3,0]
                   (by decide +kernel)
                   (by decide +kernel)
                   (by decide +kernel)
                   (join5 [3,3,2,4,3,2,2,2,3,0,3]
                    (by decide +kernel)
                    (by decide +kernel)
                    (join5 [3,3,2,4,3,2,2,2,3,0,3,2]
                     (by decide +kernel)
                     (by decide +kernel)
                     (join5 [3,3,2,4,3,2,2,2,3,0,3,2,2]
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
                     (by decide +kernel)
                     (by decide +kernel))
                    (by decide +kernel)
                    (by decide +kernel))
                   (by decide +kernel))
                  (by decide +kernel)
                  (by decide +kernel)
                  (by decide +kernel)
                  (by decide +kernel))
                 (by decide +kernel))
                (by decide +kernel)
                (by decide +kernel))
               (by decide +kernel)
               (by decide +kernel))
              (by decide +kernel)
              (by decide +kernel))
             (by decide +kernel)))
           (by decide +kernel)
           (by decide +kernel))
          (by decide +kernel))
         (by decide +kernel))
    exact certificate_ok hs sp hn pass35
  · have pass36 : certificate 68719476736 2 16329806241 [17179869184,4294967296,1073741824,134217728,33554432,8388608,1048576,262144,65536,8192,2048,512,64,16,4] bank36 = true := by decide +kernel
    exact certificate_ok hs sp hn pass36
  · have pass37 : certificate 137438953472 1 23423692183 [34359738368,8589934592,2147483648,268435456,67108864,16777216,2097152,524288,131072,16384,4096,1024,128,32,8] bank37 = true :=
      assembled (by decide) (join5 []
         (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    exact certificate_ok hs sp hn pass37

end Hpt

theorem A336431H1_done : OMA.R_oeis_a336431_R1.H1 := by
  exact Hpt.conclude Hpt.no_seed


/-!
# Practical numbers plus generalized pentagonal numbers (A336431, Conjecture 2)

Zhi-Wei Sun, OEIS A336431 (2020), https://oeis.org/A336431.
Proof and formalization: AndrewG179 (AI-assisted). Practicality argument adapted
from `reductions/oeis-a373443.R1.H2.R1.lean` as credited below.

Choose a centered odd square root of 24*n+1 modulo a dyadic scale. Moving its
representative off multiples of three gives a positive residual 24*t with
2^b dividing t and t at most 2*(2^b)^2. Such t is practical; the square
identity supplies the signed pentagonal index.
-/

namespace A336431Centered

private theorem lift_step (q d x : ℤ) (hq : 0 < q) (hodd : Odd x)
    (hx : |x| ≤ 4*q) (hd : 16*q ∣ d - x^2) :
    ∃ y : ℤ, Odd y ∧ |y| ≤ 4*(q*2) ∧ 16*(q*2) ∣ d-y^2 := by
  obtain ⟨u,hu⟩ := hd
  obtain ⟨lo,hi⟩ := abs_le.mp hx
  by_cases he : u % 2 = 0
  · refine ⟨x, hodd, abs_le.mpr ⟨by omega, by omega⟩, u/2, ?_⟩
    have hu' : u = 2*(u/2) := by omega
    calc d - x^2 = 16*q*u := hu
         _ = 16*(q*2)*(u/2) := by linear_combination 16*q*hu'
  · obtain ⟨z,hz⟩ := hodd
    by_cases hs : 0 ≤ x
    · refine ⟨x-8*q, ⟨z-4*q, by omega⟩, abs_le.mpr ⟨by omega,by omega⟩,
              (u+x)/2-2*q, ?_⟩
      have hv : u+x = 2*((u+x)/2) := by omega
      calc d-(x-8*q)^2 = (d-x^2) + 16*q*x-64*q^2 := by ring
           _ = 16*q*(u+x)-64*q^2 := by rw [hu]; ring
           _ = 16*(q*2)*((u+x)/2-2*q) := by linear_combination 16*q*hv
    · refine ⟨x+8*q, ⟨z+4*q, by omega⟩, abs_le.mpr ⟨by omega,by omega⟩,
              (u-x)/2-2*q, ?_⟩
      have hv : u-x = 2*((u-x)/2) := by omega
      calc d-(x+8*q)^2 = (d-x^2) - 16*q*x-64*q^2 := by ring
           _ = 16*q*(u-x)-64*q^2 := by rw [hu]; ring
           _ = 16*(q*2)*((u-x)/2-2*q) := by linear_combination 16*q*hv

private theorem with_odd (n a : ℕ) : ∃ x : ℤ, Odd x ∧ |x| ≤ 4*(2:ℤ)^a ∧
    16*(2:ℤ)^a ∣ 24*(n:ℤ)+1-x^2 := by
  induction a with
  | zero =>
    by_cases h : (n:ℤ)%2 = 0
    · refine ⟨1, ⟨0, by decide⟩, by decide, 3*((n:ℤ)/2), ?_⟩
      norm_num
      omega
    · refine ⟨3, ⟨1, by decide⟩, by decide, 3*((n:ℤ)/2)+1, ?_⟩
      norm_num
      omega
  | succ a ih =>
    obtain ⟨x, ho, hx, hd⟩ := ih
    rw [pow_succ]
    exact lift_step _ _ x (by positivity) ho hx hd

/-- Centered dyadic square-root lift for the discriminant of a generalized pentagonal number. -/
theorem centered (n a : ℕ) : ∃ x : ℤ, |x| ≤ 4*(2:ℤ)^a ∧
    16*(2:ℤ)^a ∣ 24*(n:ℤ)+1-x^2 := by
  obtain ⟨x, _, hx, hd⟩ := with_odd n a
  exact ⟨x, hx, hd⟩

end A336431Centered

namespace A336431Interval

/-- A dyadic square-root representative can be moved away from multiples of three,
while retaining both a dyadic divisor and the required upper bound for the residual. -/
theorem pick (a : ℕ) (D x : ℤ) (lo : (4 * (2:ℤ)^a)^2 < D)
    (hi : D ≤ (8 * (2:ℤ)^a)^2) (hx : |x| ≤ 4*(2:ℤ)^a)
    (hdiv : 16*(2:ℤ)^a ∣ D-x^2) :
    ∃ (b : ℕ) (y : ℤ), (¬ (3:ℤ) ∣ y) ∧ y^2 < D ∧
      (8*(2:ℤ)^b) ∣ (D-y^2) ∧ D-y^2 ≤ 48*((2:ℤ)^b)^2 := by
  let q : ℤ := 2^a
  change (4*q)^2 < D at lo
  change D ≤ (8*q)^2 at hi
  change |x| ≤ 4*q at hx
  have qp : 0 < q := by dsimp [q]; positivity
  have nq : ¬ (3:ℤ) ∣ q := by
    intro h
    have h3 : Prime (3:ℤ) := by norm_num
    have hh := h3.dvd_of_dvd_pow (show (3:ℤ) ∣ 2^a from h)
    norm_num at hh
  let s : ℤ := |x|
  have hs : 0 ≤ s := abs_nonneg _
  have hs' : s ≤ 4*q := hx
  have ss : s^2 = x^2 := sq_abs x
  obtain ⟨k,hk⟩ := hdiv
  change D - x ^ 2 = 16*q*k at hk
  have hs2 : s^2 ≤ (4*q)^2 := by gcongr
  have w (y : ℤ) (hy : ¬ (3:ℤ) ∣ y) (hl : y^2 < D) (hd : 16*q ∣ D-y^2) :
      ∃ (b : ℕ) (z : ℤ), (¬ (3:ℤ) ∣ z) ∧ z^2 < D ∧
        (8*(2:ℤ)^b) ∣ (D-z^2) ∧ D-z^2 ≤ 48*((2:ℤ)^b)^2 := by
    refine ⟨a+1,y,hy,hl,?_,?_⟩
    · rw [pow_succ]; change 8*(q*2) ∣ _; convert hd using 1 <;> ring
    · rw [pow_succ (2:ℤ) a]; change D-y^2 ≤ 48*(q*2)^2
      nlinarith [sq_nonneg y, sq_nonneg q]
  by_cases h3 : (3:ℤ) ∣ s
  · have h8 : ¬ (3:ℤ) ∣ (8*q-s) := by omega
    by_cases big : (8*q-s)^2 < D
    · apply w (8*q-s) h8 big
      refine ⟨k-4*q+s,?_⟩
      nlinarith only [hk,ss]
    by_cases small : D ≤ 48*q^2
    · refine ⟨a,4*q-s,by omega,?_,?_,?_⟩
      · have hle : (4*q-s)^2 ≤ (4*q)^2 := by gcongr <;> omega
        exact hle.trans_lt lo
      · change 8*q ∣ _
        refine ⟨2*k-2*q+s,?_⟩
        nlinarith only [hk,ss]
      · change D-(4*q-s)^2 ≤ 48*q^2
        nlinarith [sq_nonneg (4*q-s)]
    · have hslt : s < 2*q := by
        by_contra! h
        have hle : (8*q-s)^2 ≤ (6*q)^2 := by gcongr <;> omega
        nlinarith [sq_nonneg q]
      refine ⟨a,4*q+s,by omega,?_,?_,?_⟩
      · have hle : (4*q+s)^2 ≤ (6*q)^2 := by gcongr <;> omega
        nlinarith [sq_nonneg q]
      · change 8*q ∣ _
        refine ⟨2*k-2*q-s,?_⟩
        nlinarith only [hk,ss]
      · change D-(4*q+s)^2 ≤ 48*q^2
        nlinarith [mul_nonneg qp.le hs, sq_nonneg s]
  · apply w s h3 (hs2.trans_lt lo)
    exact ⟨k,by linarith only [ss,hk]⟩

end A336431Interval

namespace A336431Scale

/-- Every positive input lies in one of the half-open dyadic square intervals.
Increasing n adds 24. When the old upper endpoint is crossed, doubling q
makes that old endpoint the new strict lower endpoint. -/
theorem exists_scale (n : ℕ) (hn : 0 < n) :
    ∃ a : ℕ, let q : ℤ := 2 ^ a
             (4*q)^2 < 24*(n:ℤ)+1 ∧ 24*(n:ℤ)+1 ≤ (8*q)^2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      exact ⟨0, by norm_num⟩
    obtain ⟨a, hlo, hhi⟩ := ih (by omega)
    let q : ℤ := 2 ^ a
    change (4*q)^2 < 24*(n:ℤ)+1 at hlo
    change 24*(n:ℤ)+1 ≤ (8*q)^2 at hhi
    have hq : (0 : ℤ) < q := by dsimp [q]; positivity
    have hqpos : (0 : ℤ) < q^2 := by positivity
    have hq' : 1 ≤ q^2 := by omega
    by_cases hs : 24*((n:ℤ)+1)+1 ≤ (8*q)^2
    · refine ⟨a, ?_⟩
      change (4*q)^2 < 24*((n+1 : ℕ):ℤ)+1 ∧ 24*((n+1 : ℕ):ℤ)+1 ≤ (8*q)^2
      push_cast
      exact ⟨by linarith, hs⟩
    · refine ⟨a+1, ?_⟩
      dsimp only
      rw [pow_succ (2:ℤ) a]
      change (4*(q*2))^2 < 24*((n+1 : ℕ):ℤ)+1 ∧ 24*((n+1 : ℕ):ℤ)+1 ≤ (8*(q*2))^2
      push_cast
      constructor <;> nlinarith

end A336431Scale

/- Practical-factor interface for Sun A336431. Practical closure from
  reductions/oeis-a373443.R1.H2.R1.lean, A373443Bridge (in turn adapted from
  @timzbinden08-afk's proof of A373421; Margenstern's multiplier lemma).
  Dyadic comparison and inclusive-endpoint adapter: AndrewG179 / comb-4. -/
namespace A336431Dyadic
private def StrictPractical (x : ℕ) : Prop :=
  0 < x ∧ ∀ m : ℕ, m < x → ∃ s ⊆ x.divisors, ∑ d ∈ s, d = m
-- Adapted to the strict (< m) practicality predicate from @timzbinden08-afk's
-- proofs/oeis-a373421.R1.H2.R1.H1.lean, complete_subsetSum and practical_mul.
-- The multiplier argument is Margenstern's lemma (Somu--Tran, Lemma 4).
lemma coinSum (S : Finset ℕ) (hS : ∀ x ∈ S, x ≤ 1 + ∑ y ∈ S.filter (· < x), y) :
    ∀ N ≤ ∑ y ∈ S, y, ∃ T ⊆ S, ∑ y ∈ T, y = N := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro N hN
    exact ⟨∅, Finset.empty_subset _, by simp at hN ⊢; omega⟩
  | insert M S hlt ih =>
    have hMS : M ∉ S := fun h => lt_irrefl _ (hlt M h)
    have hS' : ∀ x ∈ S, x ≤ 1 + ∑ y ∈ S.filter (· < x), y := by
      intro x hx
      have h1 := hS x (Finset.mem_insert_of_mem hx)
      have hxM := hlt x hx
      rwa [Finset.filter_insert, if_neg (by omega)] at h1
    have hM := hS M (Finset.mem_insert_self M S)
    rw [Finset.filter_insert, if_neg (lt_irrefl M), Finset.filter_true_of_mem hlt] at hM
    intro N hN
    rw [Finset.sum_insert hMS] at hN
    by_cases h : N ≤ ∑ y ∈ S, y
    · obtain ⟨T, hT, hsum⟩ := ih hS' N h
      exact ⟨T, hT.trans (Finset.subset_insert M S), hsum⟩
    · obtain ⟨T, hT, hsum⟩ := ih hS' (N - M) (by omega)
      refine ⟨insert M T, Finset.insert_subset_insert M hT, ?_⟩
      have hMT : M ∉ T := fun h => hMS (hT h)
      rw [Finset.sum_insert hMT, hsum]
      omega

lemma divsCover {m : ℕ} (hm : StrictPractical m) {N : ℕ}
    (hN : N ≤ ∑ d ∈ m.divisors, d) : ∃ T ⊆ m.divisors, ∑ d ∈ T, d = N := by
  apply coinSum _ _ _ hN
  intro x hx
  have hxm : x ≤ m := Nat.divisor_le hx
  have hx0 : 0 < x := Nat.pos_of_mem_divisors hx
  obtain ⟨T, hT, hsum⟩ := hm.2 (x - 1) (by omega)
  have hsub : T ⊆ m.divisors.filter (· < x) := by
    intro d hd
    refine Finset.mem_filter.mpr ⟨hT hd, ?_⟩
    have hdle : d ≤ ∑ i ∈ T, i := Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hd
    omega
  have h2 : ∑ i ∈ T, i ≤ ∑ y ∈ m.divisors.filter (· < x), y :=
    Finset.sum_le_sum_of_subset (f := fun i : ℕ => i) hsub
  omega

lemma pracMul {m n : ℕ} (hm : StrictPractical m) (hn0 : 0 < n)
    (hn : n ≤ (∑ d ∈ m.divisors, d) + 1) : StrictPractical (m * n) := by
  have hmn : 0 < m * n := Nat.mul_pos hm.1 hn0
  refine ⟨hmn, ?_⟩
  intro N hN
  have hr : N % n < n := Nat.mod_lt _ hn0
  have hq : N / n < m := (Nat.div_lt_iff_lt_mul hn0).mpr (by simpa only [Nat.mul_comm] using hN)
  obtain ⟨R, hR, hRs⟩ := divsCover hm (N := N % n) (by omega)
  obtain ⟨Q, hQ, hQs⟩ := hm.2 (N / n) hq
  refine ⟨R ∪ Q.image (n * ·), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Nat.mem_divisors.mpr
        ⟨Dvd.dvd.mul_right (Nat.dvd_of_mem_divisors (hR hx)) n, hmn.ne'⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      refine Nat.mem_divisors.mpr ⟨?_, hmn.ne'⟩
      rw [Nat.mul_comm m n]
      exact Nat.mul_dvd_mul_left n (Nat.dvd_of_mem_divisors (hQ hd))
  · have hdisj : Disjoint R (Q.image (n * ·)) := by
      rw [Finset.disjoint_left]
      intro x hxR hxQ
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hxQ
      have hd0 : 0 < d := Nat.pos_of_mem_divisors (hQ hd)
      have h1 : n * d ≤ N % n := by
        rw [← hRs]; exact Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hxR
      have h2 : n ≤ n * d := Nat.le_mul_of_pos_right n hd0
      omega
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hn0 h),
      ← Finset.mul_sum, hRs, hQs]
    have := Nat.div_add_mod N n
    omega

lemma twoPrac (a : ℕ) : StrictPractical (2 ^ a) := by
  induction a with
  | zero =>
    rw [pow_zero]
    refine ⟨by decide, ?_⟩
    intro m hm
    exact ⟨∅, Finset.empty_subset _, by simp; omega⟩
  | succ a ih =>
    rw [pow_succ]
    apply pracMul ih (by decide)
    have h : 1 ≤ ∑ d ∈ (2 ^ a).divisors, d := Finset.single_le_sum
      (f := fun d : ℕ => d) (fun d _ => Nat.zero_le d) (Nat.one_mem_divisors.mpr ih.1.ne')
    omega


-- The result is written with the verbatim unfolded A336431 `isPractical` body.
theorem dyadic (a t : ℕ) (hdiv : 2^a ∣ t) (hpos : 0<t) (hupper : t ≤ 2*(2^a)^2) :
    0 < t ∧ ∀ m : ℕ, m ≤ t → ∃ s : Finset ℕ, s ⊆ t.divisors ∧ m = ∑ i ∈ s, i := by
  obtain ⟨u,rfl⟩ := hdiv
  have hq : 0 < 2^a := by positivity
  have hu : 0 < u := Nat.pos_of_mul_pos_left hpos
  have hprod : 2^a * u ≤ 2^a * (2 * 2^a) := by nlinarith [hupper]
  have hule : u ≤ 2 * 2^a := le_of_mul_le_mul_left hprod hq
  have hsig : (∑ d ∈ (2^a).divisors, d) = 2^(a+1)-1 := by
    rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 2)]
    have hg := geom_sum_mul_of_one_le (R := ℕ) (by omega : 1 ≤ 2) (a+1)
    simpa using hg
  have hstrict : StrictPractical (2^a * u) := pracMul (twoPrac a) hu (by rw [hsig, pow_succ]; omega)
  refine ⟨hpos, ?_⟩
  intro m hm
  rcases lt_or_eq_of_le hm with hm' | rfl
  · obtain ⟨s, hs, es⟩ := hstrict.2 _ hm'
    exact ⟨s, hs, es.symm⟩
  · exact ⟨{2^a*u}, Finset.singleton_subset_iff.mpr (Nat.mem_divisors.mpr ⟨dvd_rfl,hpos.ne'⟩), by simp⟩
end A336431Dyadic

namespace A336431Convert

/-- Arithmetic interface matching the dyadic interval lemma for A336431. -/
theorem convert (n b : ℕ) (x : ℤ) (h3 : ¬ (3 : ℤ) ∣ x)
    (hlt : x^2 < 24*(n:ℤ)+1)
    (hd : (8*(2:ℤ)^b) ∣ (24*(n:ℤ)+1-x^2))
    (hbound : 24*(n:ℤ)+1-x^2 ≤ 48*((2:ℤ)^b)^2) :
    ∃ (t : ℕ) (k : ℤ), 0 < t ∧ 2^b ∣ t ∧ t ≤ 2*(2^b)^2 ∧
      (n:ℤ) = t + k*(3*k-1)/2 := by
  obtain ⟨z, hz⟩ := hd
  have hxodd : x % 2 = 1 := by
    by_contra h
    obtain ⟨u,hu⟩ : ∃ u : ℤ, x = 2*u := ⟨x/2, by omega⟩
    have e : 1 = 2 * (2*u^2 + 4*((2:ℤ)^b*z)-12*(n:ℤ)) := by rw [hu] at hz; linarith only [hz]
    omega
  obtain ⟨k,hk⟩ : ∃ k : ℤ, x^2 = (6*k-1)^2 := by
    by_cases hx : x % 6 = 5
    · use (x+1)/6
      congr 1
      omega
    · use (1-x)/6
      have hm : x % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
      have hm0 : 0 ≤ x % 6 := Int.emod_nonneg _ (by decide)
      have hd2 : (x % 6) % 2 = 1 := by rw [Int.emod_emod_of_dvd _ (by decide : (2:ℤ) ∣ 6), hxodd]
      have hn3 : x % 6 ≠ 3 := by
        intro hh
        apply h3
        exact ⟨2*(x/6)+1, by omega⟩
      have hx1 : x % 6 = 1 := by omega
      have e : 6*((1-x)/6)-1 = -x := by omega
      rw [e]; ring
  have heven : (k*(3*k-1)) % 2 = 0 := by
    rw [Int.mul_emod, Int.sub_emod, Int.mul_emod 3 k]
    rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with h|h <;> norm_num [h]
  let p := k*(3*k-1)/2
  have hp : 2*p = k*(3*k-1) := by dsimp [p]; omega
  have hD : 24*(n:ℤ)+1-x^2 = 24*((n:ℤ)-p) := by nlinarith only [hk, hp]
  have htpos : 0 < (n:ℤ)-p := by omega
  have hdiv : (2:ℤ)^b ∣ 3*((n:ℤ)-p) := by refine ⟨z, ?_⟩; rw [hD] at hz; linarith only [hz]
  have hc : IsCoprime (2:ℤ) 3 := ⟨-1,1,by norm_num⟩
  have hcop : IsCoprime ((2:ℤ)^b) 3 := by exact hc.pow_left
  have hd' := hcop.dvd_of_dvd_mul_left hdiv
  let t := ((n:ℤ)-p).toNat
  have ht : (t:ℤ) = (n:ℤ)-p := Int.toNat_of_nonneg (by omega)
  refine ⟨t,k,?_,?_,?_,?_⟩
  · omega
  · rw [← ht] at hd'; exact_mod_cast hd'
  · have hle : (t:ℤ) ≤ 2*((2:ℤ)^b)^2 := by linarith only [hbound,hD,ht]
    exact_mod_cast hle
  · change (n:ℤ) = t + p; omega

end A336431Convert

theorem A336431H2_done : OMA.R_oeis_a336431_R1.H2 := by
  intro n hn
  obtain ⟨a,hlo,hhi⟩ := A336431Scale.exists_scale n hn
  obtain ⟨x,hx,hd⟩ := A336431Centered.centered n a
  obtain ⟨b,y,h3,hlt,hdy,hub⟩ := A336431Interval.pick a (24*(n:ℤ)+1) x hlo hhi hx hd
  obtain ⟨t,k,ht,htd,htu,he⟩ := A336431Convert.convert n b y h3 hlt hdy hub
  exact ⟨t,A336431Dyadic.dyadic b t htd ht htu,k,he⟩


theorem OMA.solution : type_of% @OMA.S_oeis_a336431.main := by
  exact ⟨A336431H1_done, A336431H2_done⟩
