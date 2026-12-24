import OMAStatements.S_singular_convex_benzenoids_altan_triangular_family

namespace AltanTriProof

open OMA.S_singular_convex_benzenoids_altan_triangular_family
open Finset

noncomputable section

theorem space_iff {U : Type} {G : Graph U} {m : U → ℝ} :
    m ∈ zeroSpace G ↔ (∀ v, v ∉ G.verts → m v=0) ∧
      ∀ v ∈ G.verts, (∑ w ∈ neighbors G v, m w) = 0 := Iff.rfl

open Classical in
theorem mem_neighbors {U : Type} {G : Graph U} {v w : U} :
    w ∈ neighbors G v ↔ w ∈ G.verts ∧ G.adj v w := by
  unfold neighbors
  exact Finset.mem_filter

theorem neighbor_iff {F : Finset Site} {v w : Site} :
    w ∈ neighbors (benzenoid F) v ↔ w ∈ (benzenoid F).verts ∧ bond F v w := by
  rw [mem_neighbors]
  rfl

/- Factorials, signs, and the two quantities in the projection formula. -/
def fac (n : ℕ) : ℝ := n.factorial
def bin (n k : ℕ) : ℝ := n.choose k
def sgn (r : ℕ) : ℝ := (-1 : ℝ)^r

theorem fac_pos (n : ℕ) : 0 < fac n := by
  unfold fac
  exact_mod_cast Nat.factorial_pos n

theorem fac_ne (n : ℕ) : fac n ≠ 0 := (fac_pos n).ne'

theorem fac_succ (n : ℕ) : fac (n+1) = (n+1 : ℝ)*fac n := by
  simp [fac, Nat.factorial_succ]

theorem bin_pos {n k : ℕ} (h : k ≤ n) : 0 < bin n k := by
  unfold bin
  exact_mod_cast Nat.choose_pos h

theorem bin_fac {n k r : ℕ} (h : n = k+r) :
    bin n k = fac n / (fac k * fac r) := by
  have hh := Nat.choose_mul_factorial_mul_factorial (show k ≤ n by omega)
  rw [show n-k = r by omega] at hh
  apply (eq_div_iff (mul_ne_zero (fac_ne k) (fac_ne r))).2
  rw [← mul_assoc]
  unfold bin fac
  exact_mod_cast hh

theorem sgn_succ (i : ℕ) : sgn (i+1) = -sgn i := by
  simp [sgn, pow_succ]

theorem sgn_add (i j : ℕ) : sgn (i+j) = sgn i * sgn j := by
  exact pow_add _ _ _

theorem sgn_self (i : ℕ) : sgn i * sgn i = 1 := by
  unfold sgn
  rw [← mul_pow, neg_mul_neg, one_mul, one_pow]

theorem sgn_ne (i : ℕ) : sgn i ≠ 0 := by
  intro h
  have e := sgn_self i
  rw [h, zero_mul] at e
  exact zero_ne_one e

theorem sgn_pair {i j k : ℕ} (h : i+j=k) : sgn i * sgn k = sgn j := by
  rw [← h, sgn_add, ← mul_assoc, sgn_self, one_mul]

def kTerm (a b c : ℕ) : ℝ := fac (a+b+c)*fac a / (fac (a+b)*fac (a+c))
def pTerm (a b c : ℕ) : ℝ := bin (a+b+c) (a-1) / bin (b+c) b

def score (a b c : ℕ) (e : ℝ) : ℝ := 2 - kTerm b c a - kTerm c a b + e * pTerm a b c

/- The signed, factorial-normalized difference operator. Its input is a row
   indexed by nonnegative integers. The code uses recurrences instead of
   polynomial division or an inverse matrix. -/
namespace Diff

def dd : ℕ → ℕ → (ℕ → ℝ) →ₗ[ℝ] ℝ
  | 0, x => LinearMap.proj x
  | n+1, x => ((n : ℝ)+1)⁻¹ • (dd n x - dd n (x+1))

theorem start (x : ℕ) (f : ℕ → ℝ) : dd 0 x f = f x := rfl

theorem step (n x : ℕ) (f : ℕ → ℝ) :
    dd (n+1) x f = (dd n x f - dd n (x+1) f) / ((n : ℝ)+1) := by
  rw [dd]
  change ((n : ℝ)+1)⁻¹ * (dd n x f - dd n (x+1) f) = _
  rw [div_eq_mul_inv, mul_comm]

theorem locality {n x : ℕ} {f g : ℕ → ℝ}
    (h : ∀ u, x ≤ u → u ≤ x+n → f u = g u) : dd n x f = dd n x g := by
  induction n generalizing x with
  | zero => exact h x le_rfl (by omega)
  | succ n ih =>
    rw [step, step, ih (x := x) (fun u lo hi => h u lo (by omega)),
      ih (x := x+1) (fun u lo hi => h u (by omega) (by omega))]

theorem mult (n x : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    dd n x (fun u => c * f u) = c * dd n x f := by
  exact map_smul (dd n x) c f

theorem minus (n x : ℕ) (f g : ℕ → ℝ) :
    dd n x (fun u => f u - g u) = dd n x f - dd n x g :=
  map_sub (dd n x) f g

theorem plus (n x : ℕ) (f g : ℕ → ℝ) :
    dd n x (fun u => f u + g u) = dd n x f + dd n x g :=
  map_add (dd n x) f g

theorem sum_rows (n x : ℕ) (s : Finset ℕ) (g : ℕ → ℕ → ℝ) :
    dd n x (fun u => ∑ i ∈ s, g i u) = ∑ i ∈ s, dd n x (g i) := by
  have he : (fun u => ∑ i ∈ s, g i u) = ∑ i ∈ s, g i := by
    funext u
    rw [Finset.sum_apply]
  rw [he, map_sum]

theorem shift (n x : ℕ) (f : ℕ → ℝ) :
    dd n x (fun u => f (u+1)) = dd n (x+1) f := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [step, step, ih, ih]

theorem reverse (n x S : ℕ) (f : ℕ → ℝ) (h : x+n ≤ S) :
    dd n x (fun u => f (S-u)) = sgn n * dd n (S-x-n) f := by
  induction n generalizing x with
  | zero => simp [start, sgn]
  | succ n ih =>
    rw [step, ih x (by omega), ih (x+1) (by omega), sgn_succ, step]
    rw [show S-(x+1)-n = S-x-(n+1) by omega, show S-x-n = S-x-(n+1)+1 by omega]
    ring

def fall (x k : ℕ) : ℝ := x.descFactorial k

theorem fall0 (x : ℕ) : fall x 0 = 1 := by simp [fall]

theorem fall_zero {x k : ℕ} (h : x < k) : fall x k = 0 := by
  simp [fall, Nat.descFactorial_eq_zero_iff_lt.mpr h]

theorem fall_fac {x k r : ℕ} (h : x = k+r) : fall x k = fac x / fac r := by
  have hh := Nat.factorial_mul_descFactorial (show k ≤ x by omega)
  rw [show x-k = r by omega] at hh
  apply (eq_div_iff (fac_ne r)).2
  rw [mul_comm]
  unfold fac fall
  exact_mod_cast hh

theorem fall_next (x k : ℕ) : fall x (k+1) = ((x:ℝ)-k) * fall x k := by
  by_cases h : k ≤ x
  · simp only [fall, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub h]
  · rw [fall_zero (by omega : x < k+1), fall_zero (by omega : x < k), mul_zero]

theorem fall_step (x k : ℕ) :
    fall (x+1) k = fall x k + (k : ℝ) * fall x (k-1) := by
  cases k with
  | zero => simp [fall0]
  | succ k =>
    have hh : fall (x+1) (k+1) = ((x:ℝ)+1) * fall x k := by
      unfold fall
      rw [Nat.succ_descFactorial_succ]
      push_cast
      rfl
    rw [hh, fall_next, Nat.add_sub_cancel]
    push_cast
    ring

def basis (S i j u : ℕ) : ℝ := fall u i * fall (S-u) j

theorem basis_step (S i j u : ℕ) (h : u < S) :
    basis S i j u - basis S i j (u+1) =
      (j:ℝ) * basis (S-1) i (j-1) u - (i:ℝ) * basis (S-1) (i-1) j u := by
  unfold basis
  have h1 : S-u = S-1-u+1 := by omega
  rw [show S-(u+1) = S-1-u by omega, h1, fall_step (S-1-u) j, fall_step u i]
  ring

theorem basis_recur (n x S i j : ℕ) (h : x+(n+1) ≤ S) :
    dd (n+1) x (basis S i j) =
      ((j:ℝ) * dd n x (basis (S-1) i (j-1)) -
        (i:ℝ) * dd n x (basis (S-1) (i-1) j)) / ((n:ℝ)+1) := by
  rw [step, ← shift n x (basis S i j), ← minus]
  have he : dd n x (fun u => basis S i j u - basis S i j (u+1)) =
      dd n x (fun u => (j:ℝ) * basis (S-1) i (j-1) u - (i:ℝ) * basis (S-1) (i-1) j u) :=
    locality fun u _ hu => basis_step S i j u (by omega)
  rw [he, minus, mult, mult]

set_option maxHeartbeats 1000000 in
theorem basis_value {n x S i j : ℕ} (h : x+n ≤ S) (hij : i+j ≤ n) :
    dd n x (basis S i j) = if i+j = n then sgn i else 0 := by
  induction n generalizing i j S with
  | zero =>
    have hi : i=0 := by omega
    have hj : j=0 := by omega
    subst i
    subst j
    simp [start, basis, fall0, sgn]
  | succ n ih =>
    rw [basis_recur n x S i j h]
    have ht : (j:ℝ) * dd n x (basis (S-1) i (j-1)) =
        (j:ℝ) * (if i+j = n+1 then sgn i else 0) := by
      by_cases hj : j = 0
      · simp [hj]
      · rw [ih (S := S-1) (i := i) (j := j-1) (by omega) (by omega)]
        split_ifs <;> first | rfl | omega
    have hr : (i:ℝ) * dd n x (basis (S-1) (i-1) j) =
        (i:ℝ) * (if i+j = n+1 then -sgn i else 0) := by
      by_cases hi : i = 0
      · simp [hi]
      · have he : sgn (i-1) = -sgn i := by
          have hh := sgn_succ (i-1)
          rw [Nat.sub_add_cancel (show 1 ≤ i by omega)] at hh
          rw [hh, neg_neg]
        rw [ih (S := S-1) (i := i-1) (j := j) (by omega) (by omega), he]
        split_ifs <;> first | rfl | omega
    rw [ht, hr]
    by_cases he : i+j=n+1
    · simp only [if_pos he]
      apply (div_eq_iff (by positivity : (n:ℝ)+1 ≠ 0)).2
      have he' : (i:ℝ)+j = (n:ℝ)+1 := by exact_mod_cast he
      rw [← he']
      ring
    · simp [he]

set_option maxHeartbeats 900000 in
theorem reciprocal (n x : ℕ) :
    dd n x (fun u => 1/((u:ℝ)+1)) = fac x / fac (x+n+1) := by
  induction n generalizing x with
  | zero =>
    rw [start, Nat.add_zero, fac_succ]
    field_simp [fac_ne] <;> ring
  | succ n ih =>
    rw [step, ih x, ih (x+1), show x+(n+1)+1 = x+1+n+1 by omega,
      show x+1+n+1 = (x+n+1)+1 by omega, fac_succ (x+n+1), fac_succ x]
    push_cast
    field_simp [fac_ne] <;> ring

def edgeTerm (S k u : ℕ) : ℝ := fall (S-u) k / ((u:ℝ)+1)

theorem edge_recur {x n S : ℕ} (h : x+n ≤ S) (k : ℕ) :
    dd n x (edgeTerm S (k+1)) =
      ((S:ℝ)+1-k) * dd n x (edgeTerm S k) - dd n x (basis S 0 k) := by
  rw [← mult, ← minus]
  apply locality
  intro u _ hu
  unfold edgeTerm basis
  rw [fall_next, fall0, Nat.cast_sub (show u ≤ S by omega)]
  field_simp <;> ring

theorem edge_low {x n S : ℕ} (h : x+n ≤ S) (k : ℕ) (hk : k ≤ n) :
    dd n x (edgeTerm S k) = fall (S+1) k * (fac x / fac (x+n+1)) := by
  induction k with
  | zero =>
    change dd n x (fun u => fall (S-u) 0 / ((u:ℝ)+1)) = _
    simp only [fall0, one_mul]
    exact reciprocal n x
  | succ k ih =>
    rw [edge_recur h, ih (by omega), basis_value h (by omega : 0+k ≤ n),
      if_neg (by omega : 0+k ≠ n), fall_next]
    push_cast
    ring

theorem edge_value {x n S : ℕ} (h : x+n ≤ S) :
    dd n x (edgeTerm S (n+1)) = fall (S+1) (n+1) * (fac x / fac (x+n+1)) - 1 := by
  rw [edge_recur h, edge_low h n le_rfl, basis_value h (by omega : 0+n ≤ n),
    if_pos (Nat.zero_add n), fall_next]
  simp only [sgn, pow_zero, Nat.cast_add, Nat.cast_one]
  ring

def altData (S c u : ℕ) : ℝ := sgn (u-c) * fac u * fac (S-u)

set_option maxHeartbeats 1000000 in
theorem alt_value {n x S c : ℕ} (h : x+n ≤ S) (hc : c ≤ x) :
    dd n x (altData S c) = sgn (x-c) * fac x * fac (S-x-n) * bin (S+1) n := by
  induction n generalizing x with
  | zero => simp [start, altData, bin]
  | succ n ih =>
    have hb : bin (S+1) (n+1) * ((n:ℝ)+1) = bin (S+1) n * ((S:ℝ)+1-n) := by
      have he := Nat.choose_succ_right_eq (S+1) n
      have hc' := congrArg (fun z : ℕ => (z : ℝ)) he
      simp only [Nat.cast_mul, Nat.cast_sub (show n ≤ S+1 by omega), Nat.cast_add,
        Nat.cast_one] at hc'
      exact hc'
    rw [step, ih (x := x) (by omega) hc, ih (x := x+1) (by omega) (by omega),
      show S-(x+1)-n = S-x-(n+1) by omega, show S-x-n = (S-x-(n+1))+1 by omega,
      show x+1-c = (x-c)+1 by omega, sgn_succ, fac_succ (S-x-(n+1)), fac_succ x]
    rw [div_eq_iff (by positivity : (n:ℝ)+1 ≠ 0), mul_assoc _ (bin (S+1) (n+1)), hb]
    rw [Nat.cast_sub (by omega : n+1 ≤ S-x), Nat.cast_sub (by omega : x ≤ S)]
    push_cast
    ring

end Diff

/- Negative lower indices in Pascal's triangle are zero. -/
def pas (n : ℕ) (i : ℤ) : ℝ := if 0 ≤ i then bin n i.toNat else 0

theorem pas_nat (n i : ℕ) : pas n i = bin n i := by simp [pas]
theorem pas_neg (n : ℕ) {i : ℤ} (h : i < 0) : pas n i = 0 := if_neg (by omega)

theorem pas_high {n : ℕ} {i : ℤ} (h : (n:ℤ) < i) : pas n i = 0 := by
  simp [pas, bin, Nat.choose_eq_zero_of_lt (by omega : n < i.toNat)]

theorem pas_flip (n : ℕ) (i : ℤ) : pas n ((n:ℤ)-i) = pas n i := by
  by_cases h : i < 0
  · rw [pas_neg n h, pas_high (by omega : (n:ℤ) < (n:ℤ)-i)]
  by_cases h' : (n:ℤ) < i
  · rw [pas_high h', pas_neg n (by omega : (n:ℤ)-i < 0)]
  simp only [pas, if_pos (show 0 ≤ i by omega), if_pos (show 0 ≤ (n:ℤ)-i by omega), bin]
  rw [show ((n:ℤ)-i).toNat = n-i.toNat by omega, Nat.choose_symm (by omega : i.toNat ≤ n)]

theorem pas_step (n : ℕ) (i : ℤ) : pas (n+1) i = pas n i + pas n (i-1) := by
  rcases lt_trichotomy i 0 with h | h | h
  · rw [pas_neg (n+1) h, pas_neg n h, pas_neg n (by omega : i-1 < 0), add_zero]
  · subst i
    simp [pas, bin]
  · simp only [pas, if_pos h.le, if_pos (show 0 ≤ i-1 by omega), bin]
    rw [Nat.choose_succ_left _ _ (by omega : 0 < i.toNat),
      show (i-1).toNat = i.toNat-1 by omega, Nat.cast_add, add_comm]

namespace Diff

def weight (S R u : ℕ) : ℝ := fac u * fac (S-u) / fac R

set_option maxHeartbeats 900000 in
theorem scaledPas {n R S u t : ℕ} (h : S=R+n) (hu : u ≤ S) (ht : t ≤ n) :
    weight S R u * pas R ((u:ℤ)-t) = basis S t (n-t) u := by
  unfold weight basis
  by_cases hlo : u < t
  · rw [pas_neg R (by omega : (u:ℤ)-t < 0), fall_zero hlo, mul_zero, zero_mul]
  by_cases hhi : R < u-t
  · rw [pas_high (by omega : (R:ℤ) < (u:ℤ)-t), fall_zero (by omega : S-u < n-t),
      mul_zero, mul_zero]
  rw [show (u:ℤ)-t = ((u-t:ℕ):ℤ) by omega, pas_nat,
    bin_fac (show R = (u-t)+(R-(u-t)) by omega), fall_fac (show u=t+(u-t) by omega),
    fall_fac (show S-u = (n-t)+(R-(u-t)) by omega)]
  field_simp [fac_ne] <;> ring

theorem scaledEdge {n R S u : ℕ} (h : S=R+n) (hu : u ≤ S) :
    weight S R u * bin R (u+1) = edgeTerm S (n+1) u := by
  unfold weight edgeTerm
  by_cases hh : R < u+1
  · rw [show bin R (u+1) = 0 by simp [bin, Nat.choose_eq_zero_of_lt hh],
      fall_zero (by omega : S-u < n+1), mul_zero, zero_div]
  rw [bin_fac (show R = (u+1)+(R-(u+1)) by omega),
    fall_fac (show S-u = (n+1)+(R-(u+1)) by omega), fac_succ u]
  field_simp [fac_ne] <;> ring

theorem leftSum (n x S R : ℕ) (z : ℕ → ℝ) (h : S=R+n) (hx : x+n ≤ S) :
    dd n x (fun u => weight S R u *
      (∑ t ∈ range (n+1), sgn t * z t * pas R ((u:ℤ)-t))) =
      ∑ t ∈ range (n+1), z t := by
  calc
    _ = dd n x (fun u => ∑ t ∈ range (n+1), (sgn t*z t) * basis S t (n-t) u) := by
      apply locality
      intro u _ hu
      rw [mul_sum]
      refine sum_congr rfl ?_
      intro t ht
      have ht' : t ≤ n := by have := mem_range.mp ht; omega
      rw [← scaledPas h (by omega : u ≤ S) ht', mul_left_comm]
    _ = _ := by
      rw [sum_rows n x _ (fun t u => (sgn t*z t)*basis S t (n-t) u)]
      refine sum_congr rfl ?_
      intro t ht
      have ht' : t ≤ n := by have := mem_range.mp ht; omega
      rw [mult, basis_value hx (by omega : t+(n-t) ≤ n), if_pos (by omega : t+(n-t)=n),
        mul_right_comm, sgn_self, one_mul]

theorem firstEdge {n R S B C : ℕ} (hS : S=R+n) (hR : R=B+C) :
    dd n C (edgeTerm S (n+1)) = kTerm C (n+1) B - 1 := by
  rw [edge_value (by omega : C+n ≤ S), fall_fac (show S+1 = (n+1)+R by omega)]
  unfold kTerm
  rw [show C+(n+1)+B = S+1 by omega, show C+(n+1) = C+n+1 by omega,
    show C+B = R by omega]
  field_simp [fac_ne] <;> ring

theorem secondEdge {n R S B C : ℕ} (hS : S=R+n) (hR : R=B+C) :
    sgn (n+1) * dd n C (fun u => edgeTerm S (n+1) (S-u)) = 1 - kTerm B C (n+1) := by
  rw [reverse n C S (edgeTerm S (n+1)) (by omega),
    show S-C-n = B by omega, firstEdge hS (show R=C+B by omega), sgn_succ, ← mul_assoc,
    neg_mul, sgn_self]
  unfold kTerm
  rw [show B+(n+1)+C = B+C+(n+1) by omega, mul_comm (fac (B+(n+1))) (fac (B+C))]
  ring

theorem interior {n R S B C c d : ℕ} (hS : S=R+n) (hR : R=B+C) (hx : C=c+d) :
    (fac R)⁻¹ * dd n C (altData S c) = sgn d * pTerm (n+1) B C := by
  rw [alt_value (by omega : C+n ≤ S) (by omega : c ≤ C),
    show C-c=d by omega, show S-C-n=B by omega]
  unfold pTerm
  rw [Nat.add_sub_cancel, show n+1+B+C = S+1 by omega, bin_fac (show B+C = B+C from rfl)]
  rw [← hR]
  field_simp [fac_ne] <;> ring

set_option maxHeartbeats 1000000 in
theorem window {a b c D d : ℕ} (ha : 1 ≤ a) (hd : d ≤ D) (z : ℕ → ℝ) (L : ℝ)
    (eqn : ∀ u : ℕ, c ≤ u → u < c+a+D →
      (∑ t ∈ range a, sgn t * z t * pas (b+c+D) ((u:ℤ)-t)) =
      L * (sgn (u-c) - bin (b+c+D) (u+1) + sgn a * bin (b+c+D) (a+b+c+D-1-u+1))) :
    (∑ t ∈ range a, z t) = L * score a (b+D-d) (c+d) (sgn d) := by
  obtain ⟨n,rfl⟩ : ∃ n, a = n+1 := ⟨a-1, by omega⟩
  let R := b+c+D
  let S := n+1+b+c+D-1
  let B := b+D-d
  let C := c+d
  have hS : S=R+n := by unfold S R; omega
  have hR : R=B+C := by unfold R B C; omega
  have hx : C+n ≤ S := by omega
  rw [← leftSum n C S R z hS hx]
  calc
    _ = dd n C (fun u => L * ((fac R)⁻¹ * altData S c u - edgeTerm S (n+1) u +
            sgn (n+1) * edgeTerm S (n+1) (S-u))) := by
      apply locality
      intro u lo hi
      have hu : u ≤ S := by omega
      have he : (∑ t ∈ range (n+1), sgn t*z t*pas R ((u:ℤ)-t)) =
          L * (sgn (u-c) - bin R (u+1) + sgn (n+1) * bin R (S-u+1)) :=
        eqn u (by unfold C at lo; omega) (by unfold C at hi; omega)
      rw [he, ← scaledEdge hS hu, ← scaledEdge hS (by omega : S-u ≤ S)]
      unfold altData weight
      rw [Nat.sub_sub_self hu]
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by
      rw [mult, plus, minus, mult, mult, interior hS hR (show C=c+d from rfl),
        firstEdge hS hR, secondEdge hS hR]
      change L * (sgn d * pTerm (n+1) B C - (kTerm C (n+1) B - 1) +
        (1 - kTerm B C (n+1))) = L * score (n+1) B C (sgn d)
      unfold score
      ring

end Diff

namespace Sweep

def row (n : ℕ) (u : ℤ) (f : ℤ → ℝ) : ℝ :=
  ∑ r ∈ range (n+1), pas n r * f (u-r)

theorem zeroRow (u : ℤ) (f : ℤ → ℝ) : row 0 u f = f u := by
  simp [row, pas, bin]

theorem addRow (n : ℕ) (u : ℤ) (f g : ℤ → ℝ) :
    row n u (fun j => f j + g j) = row n u f + row n u g := by
  simp only [row, mul_add, sum_add_distrib]

theorem subRow (n : ℕ) (u : ℤ) (f g : ℤ → ℝ) :
    row n u (fun j => f j - g j) = row n u f - row n u g := by
  simp only [row, mul_sub, sum_sub_distrib]

theorem mulRow (n : ℕ) (u : ℤ) (L : ℝ) (f : ℤ → ℝ) :
    row n u (fun j => L * f j) = L * row n u f := by
  unfold row
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem rowStep (n : ℕ) (u : ℤ) (f : ℤ → ℝ) :
    row (n+1) u f = row n u f + row n u (fun j => f (j-1)) := by
  unfold row
  simp only [pas_step n, add_mul, sum_add_distrib]
  congr 1
  · rw [sum_range_succ, pas_high (show (n:ℤ) < (↑(n+1 : ℕ) : ℤ) by omega),
      zero_mul, add_zero]
  · rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_sub, pas_neg n (show (-1:ℤ) < 0 by omega), zero_mul,
      add_zero, zero_add]
    refine sum_congr rfl ?_
    intro r _
    rw [show (↑(r+1 : ℕ) : ℤ)-1 = r by omega,
      show u-(↑(r+1 : ℕ) : ℤ) = u-r-1 by omega]

theorem spike (n : ℕ) (u t : ℤ) (v : ℝ) :
    row n u (fun j => if j=t then v else 0) = pas n (u-t)*v := by
  unfold row
  by_cases h : 0 ≤ u-t ∧ u-t ≤ (n:ℤ)
  · rw [sum_eq_single_of_mem (u-t).toNat (mem_range.mpr (by omega : (u-t).toNat < n+1))]
    · have he : ((u-t).toNat : ℤ) = u-t := by omega
      dsimp only
      rw [he, if_pos (show u-(u-t) = t by omega)]
    · intro r _ hr
      dsimp only
      rw [if_neg (by omega : u-(r:ℤ) ≠ t), mul_zero]
  · have he : pas n (u-t) = 0 := by
      by_cases h' : u-t < 0
      · exact pas_neg _ h'
      · exact pas_high (by omega : (n:ℤ) < u-t)
    rw [he, zero_mul]
    apply sum_eq_zero
    intro r hr
    have := mem_range.mp hr
    dsimp only
    rw [if_neg (by omega : u-(r:ℤ) ≠ t), mul_zero]

theorem lastRow (n a : ℕ) (u : ℤ) (f : ℤ → ℝ)
    (hf : ∀ t, t < 0 ∨ (a:ℤ) ≤ t → f t = 0) :
    row n u f = ∑ t ∈ range a, pas n (u-t) * f t := by
  have rep (j : ℤ) : f j = ∑ t ∈ range a, if j=(t:ℤ) then f t else 0 := by
    by_cases hj : 0 ≤ j ∧ j < (a:ℤ)
    · rw [sum_eq_single_of_mem j.toNat (mem_range.mpr (by omega : j.toNat < a))]
      · rw [show (j.toNat : ℤ) = j by omega, if_pos rfl]
      · intro i _ hi
        exact if_neg (by omega)
    · rw [hf j (by omega)]
      symm
      apply sum_eq_zero
      intro i hi
      have := mem_range.mp hi
      exact if_neg (by omega)
  calc
    row n u f = ∑ r ∈ range (n+1), ∑ t ∈ range a,
        pas n r * (if u-r=(t:ℤ) then f t else 0) := by
      unfold row
      refine sum_congr rfl ?_
      intro r _
      rw [← mul_sum, ← rep]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun t _ => spike n u t (f t)

def line (f : ℤ → ℤ → ℝ) (u : ℕ) (i : ℕ) : ℝ :=
  sgn i * row i u (f ((i:ℤ)-1))

def forcing (a c S i : ℕ) (j : ℤ) : ℝ :=
  (if i=0 then sgn (j.toNat-c) else 0) -
  (if j=0 then sgn i else 0) + (if j=(S:ℤ)-i then sgn (i+a) else 0)

set_option maxHeartbeats 900000 in
theorem forceRow (a c S i u : ℕ) (hu : u ≤ S) :
    sgn i * row i u (forcing a c S i) =
      (if i=0 then sgn (u-c) else 0) - bin i u + sgn a * bin i (S-u) := by
  have hf : row i u (fun j => if i=0 then sgn (j.toNat-c) else 0) =
      if i=0 then sgn (u-c) else 0 := by
    by_cases hi : i=0
    · subst i
      simp [zeroRow]
    · simp [row, hi]
  have hz := spike i u 0 (sgn i)
  rw [sub_zero, pas_nat] at hz
  have hs := spike i u ((S:ℤ)-i) (sgn (i+a))
  rw [show (u:ℤ)-((S:ℤ)-i) = (i:ℤ)-((S-u:ℕ):ℤ) by omega, pas_flip, pas_nat] at hs
  unfold forcing
  rw [addRow, subRow, hf, hz, hs, mul_add, mul_sub,
    mul_left_comm (sgn i) (bin i u), sgn_self, mul_one,
    mul_left_comm (sgn i) (bin i (S-u)), sgn_pair (show i+a=i+a by rfl),
    mul_comm (bin i (S-u))]
  by_cases hi : i=0
  · subst i
    simp [sgn]
  · simp [hi]

set_option maxHeartbeats 900000 in
theorem lineStep (a c S i u : ℕ) (hu : u ≤ S) (L : ℝ) (f : ℤ → ℤ → ℝ)
    (h : ∀ j : ℤ, (u:ℤ)-i ≤ j → j ≤ u →
      f ((i:ℤ)-1) j + (f i j + f i (j-1)) = L*forcing a c S i j) :
    line f u i - line f u (i+1) =
      L * ((if i=0 then sgn (u-c) else 0) - bin i u + sgn a * bin i (S-u)) := by
  have he : row i u (fun j => f ((i:ℤ)-1) j + (f i j + f i (j-1))) =
      row i u (fun j => L*forcing a c S i j) := by
    unfold row
    refine sum_congr rfl ?_
    intro r hr
    have := mem_range.mp hr
    dsimp only
    rw [h ((u:ℤ)-r) (by omega) (by omega)]
  rw [addRow, addRow, ← rowStep, mulRow] at he
  unfold line
  rw [sgn_succ, show ((↑(i+1 : ℕ) : ℤ)-1) = i by omega, ← forceRow a c S i u hu,
    mul_left_comm L (sgn i), ← he]
  ring

theorem hockey (R u : ℕ) : (∑ i ∈ range R, bin i u) = bin R (u+1) := by
  induction R with
  | zero => simp [bin]
  | succ R ih =>
    rw [sum_range_succ, ih]
    unfold bin
    rw [Nat.choose_succ_succ, Nat.cast_add, add_comm]

def endValues (R : ℕ) (f : ℤ → ℤ → ℝ) (t : ℕ) : ℝ :=
  -(sgn R * sgn t) * f ((R:ℤ)-1) t

set_option maxHeartbeats 1000000 in
theorem project {a c S R u : ℕ} (hR : 0 < R) (hu : u ≤ S)
    (L : ℝ) (f : ℤ → ℤ → ℝ) (hstart : ∀ j, f (-1) j = 0)
    (hend : ∀ t, t < 0 ∨ (a:ℤ) ≤ t → f ((R:ℤ)-1) t = 0)
    (h : ∀ i < R, ∀ j : ℤ, (u:ℤ)-i ≤ j → j ≤ u →
      f ((i:ℤ)-1) j + (f i j + f i (j-1)) = L*forcing a c S i j) :
    (∑ t ∈ range a, sgn t * endValues R f t * pas R ((u:ℤ)-t)) =
      L * (sgn (u-c) - bin R (u+1) + sgn a * bin R (S-u+1)) := by
  have hh := sum_congr (s₁ := range R) rfl
    (fun i hi => lineStep a c S i u hu L f (h i (mem_range.mp hi)))
  rw [sum_range_sub', ← mul_sum, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    hockey, hockey, sum_ite_eq', if_pos (mem_range.mpr hR)] at hh
  have h0 : line f u 0 = 0 := by simp [line, zeroRow, hstart]
  rw [h0, zero_sub] at hh
  rw [← hh, line, lastRow R a u _ hend, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl ?_
  intro t _
  unfold endValues
  have ht := sgn_self t
  linear_combination -(sgn R * f ((R:ℤ)-1) t * pas R ((u:ℤ)-t)) * ht

theorem result {a b c D d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : d ≤ D)
    (L : ℝ) (f : ℤ → ℤ → ℝ) (hstart : ∀ j, f (-1) j = 0)
    (hend : ∀ t, t < 0 ∨ (a:ℤ) ≤ t → f ((↑(b+c+D : ℕ) : ℤ)-1) t = 0)
    (h : ∀ i < b+c+D, ∀ j : ℤ, (c:ℤ) ≤ i+j → j < (c:ℤ)+a+D →
      f ((i:ℤ)-1) j + (f i j + f i (j-1)) = L*forcing a c (a+b+c+D-1) i j) :
    (∑ t ∈ range a, endValues (b+c+D) f t) =
      L * score a (b+D-d) (c+d) (sgn d) := by
  refine Diff.window (b := b) (c := c) ha hd (endValues (b+c+D) f) L ?_
  intro u lo hi
  refine project (a := a) (c := c) (S := a+b+c+D-1) (R := b+c+D) (u := u)
    (by omega) (by omega) L f hstart hend ?_
  exact fun i hi' j hj hj' => h i hi' j (by omega) (by omega)

end Sweep

/- Adjacent windows. Only the sign of the change in the sum of the
   two factorial ratios is needed. -/
namespace Slides

def ratio (a x : ℕ) : ℝ := fac x / fac (x+a)

theorem step (a x : ℕ) :
    ratio a x - ratio a (x+1) = (a:ℝ) * ratio (a+1) x := by
  unfold ratio
  rw [show x+1+a = x+a+1 by omega, show x+(a+1) = x+a+1 by omega,
    fac_succ (x+a), fac_succ x]
  push_cast
  field_simp [fac_ne] <;> ring

theorem decrease (a : ℕ) {x y : ℕ} (h : x ≤ y) : ratio a y ≤ ratio a x := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    refine le_trans ?_ ih
    change ratio a (x+t+1) ≤ ratio a (x+t)
    apply sub_nonneg.mp
    rw [step]
    exact mul_nonneg (Nat.cast_nonneg _) (div_pos (fac_pos _) (fac_pos _)).le

set_option maxHeartbeats 900000 in
theorem formula (a x y : ℕ) (e : ℝ) :
    score a x y e = 2 - fac (a+x+y) / fac (x+y) * (ratio a x + ratio a y) +
      e * pTerm a x y := by
  unfold score kTerm ratio
  rw [show x+y+a = a+x+y by omega, show y+a+x = a+x+y by omega,
    show y+x = x+y by omega]
  field_simp [fac_ne] <;> ring

theorem positive {a : ℕ} (x y : ℕ) (ha : 1 ≤ a) : 0 < pTerm a x y := by
  exact div_pos (bin_pos (by omega)) (bin_pos (by omega))

theorem swap (a x y : ℕ) (e : ℝ) : score a x y e = score a y x e := by
  rw [formula, formula]
  unfold pTerm bin
  rw [show a+y+x = a+x+y by omega, show y+x = x+y by omega,
    Nat.choose_symm_of_eq_add (show x+y = x+y from rfl), add_comm (ratio a x)]

set_option maxHeartbeats 900000 in
theorem crossing {a x y : ℕ} (ha : 1 ≤ a)
    (h : score a (x+1) y (-1) = score a x (y+1) 1) : x < y := by
  by_contra! hxy
  have hd := mul_le_mul_of_nonneg_left (decrease (a+1) hxy) (Nat.cast_nonneg (α := ℝ) a)
  rw [← step, ← step] at hd
  have hs : ratio a x + ratio a (y+1) ≤ ratio a (x+1) + ratio a y := by
    linarith only [hd]
  have hk := mul_le_mul_of_nonneg_left hs (div_pos (fac_pos (a+x+(y+1))) (fac_pos (x+(y+1)))).le
  rw [formula, formula, show a+(x+1)+y = a+x+(y+1) by omega,
    show x+1+y = x+(y+1) by omega] at h
  linarith only [h, hk, positive (x+1) y ha, positive x (y+1) ha]

def Flat (a b c D : ℕ) : Prop :=
  ∀ i j : ℕ, i ≤ D → j ≤ D →
    score a (b+D-i) (c+i) (sgn i) = score a (b+D-j) (c+j) (sgn j)

theorem one {a b c : ℕ} (ha : 1 ≤ a) (h : Flat a b c 1) : c < b := by
  apply crossing ha
  rw [swap a (c+1) b, swap a c (b+1)]
  simpa [sgn] using (h 0 1 (by omega) le_rfl).symm

theorem many {a b c t : ℕ} (ha : 1 ≤ a) (h : Flat a b c (t+2)) : b+t < c+1 := by
  apply crossing ha
  have he := h 1 2 (by omega) (by omega)
  rw [show b+(t+2)-1 = b+t+1 by omega, show b+(t+2)-2 = b+t by omega,
    show sgn 1 = -1 by norm_num [sgn],
    show sgn 2 = 1 by norm_num [sgn]] at he
  exact he

theorem classify {a b c D : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 0 < D) (h₁ : Flat a b c D) (h₂ : Flat b c a D) (h₃ : Flat c a b D) :
    D = 2 ∧ b = a ∧ c = a := by
  cases D with
  | zero => omega
  | succ d =>
    cases d with
    | zero =>
      have i := one ha h₁
      have j := one hb h₂
      have k := one hc h₃
      omega
    | succ t =>
      have i := many (t := t) ha h₁
      have j := many (t := t) hb h₂
      have k := many (t := t) hc h₃
      omega

end Slides

/- A square Pascal block is injective. The weighted rows have zero
   difference of order a. Their a consecutive zeros propagate to the left,
   where the original system is triangular with nonzero diagonal. -/
namespace Homogeneous

open Diff

theorem forceFirst {n x : ℕ} {f : ℕ → ℝ} (h : dd n x f = 0)
    (hz : ∀ u, x < u → u ≤ x+n → f u = 0) : f x = 0 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have h1 : dd n (x+1) f = 0 := by
      have he : dd n (x+1) f = dd n (x+1) 0 := by
        apply locality
        intro u lo hi
        exact hz u (by omega) (by omega)
      exact he.trans (map_zero _)
    rw [step, h1, sub_zero] at h
    exact ih ((div_eq_zero_iff.mp h).resolve_right (by positivity))
      (fun u lo hi => hz u lo (by omega))

theorem propagate {a c S : ℕ} {f : ℕ → ℝ} (h : c+a ≤ S)
    (hd : ∀ x : ℕ, x+a ≤ S → dd a x f = 0)
    (hz : ∀ u : ℕ, c ≤ u → u < c+a → f u = 0) :
    ∀ u : ℕ, u < c+a → f u = 0 := by
  have aux (i : ℕ) : ∀ k : ℕ, k+i = c → ∀ u : ℕ, k ≤ u → u < c+a → f u = 0 := by
    induction i with
    | zero =>
      intro k hk u lo hi
      exact hz u (by omega) hi
    | succ i ih =>
      intro k hk u lo hi
      have hr := ih (k+1) (by omega)
      by_cases he : u = k
      · subst u
        apply forceFirst (hd k (by omega))
        intro v hv hv'
        exact hr v (by omega) (by omega)
      · exact hr u (by omega) hi
  exact fun u hu => aux c 0 (by omega) u (by omega) hu

def combo (a R : ℕ) (z : ℕ → ℝ) (u : ℕ) : ℝ :=
  ∑ t ∈ range a, sgn t * z t * pas R ((u:ℤ)-t)

theorem high {a R S x : ℕ} (h : S = R+(a-1)) (hx : x+a ≤ S)
    (z : ℕ → ℝ) : dd a x (fun u => weight S R u * combo a R z u) = 0 := by
  calc
    _ = dd a x (fun u => ∑ t ∈ range a, (sgn t*z t) * basis S t (a-1-t) u) := by
      apply locality
      intro u lo hi
      unfold combo
      rw [mul_sum]
      refine sum_congr rfl ?_
      intro t ht
      have ht' := mem_range.mp ht
      rw [← scaledPas h (by omega : u ≤ S) (by omega : t ≤ a-1), mul_left_comm]
    _ = 0 := by
      rw [sum_rows a x _ (fun t u => (sgn t*z t)*basis S t (a-1-t) u)]
      refine sum_eq_zero ?_
      intro t ht
      have ht' := mem_range.mp ht
      rw [mult, basis_value hx (by omega : t+(a-1-t) ≤ a),
        if_neg (by omega : t+(a-1-t) ≠ a), mul_zero]

theorem uniqueBlock {a R c : ℕ} (hr : c < R) (z : ℕ → ℝ)
    (hz : ∀ u, c ≤ u → u < c+a → combo a R z u = 0) :
    ∀ t, t < a → z t = 0 := by
  let S := R+(a-1)
  have h : c+a ≤ S := by unfold S; omega
  have low : ∀ u, u < c+a → weight S R u * combo a R z u = 0 :=
    propagate (f := fun u => weight S R u * combo a R z u) h
      (fun x hx => high (a := a) (R := R) (S := S) rfl hx z) (fun u lo hi => by rw [hz u lo hi, mul_zero])
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    have hw : 0 < weight S R t := div_pos (mul_pos (fac_pos _) (fac_pos _)) (fac_pos _)
    have he := (mul_eq_zero.mp (low t (by omega))).resolve_left hw.ne'
    unfold combo at he
    rw [sum_eq_single_of_mem t (mem_range.mpr ht)] at he
    · have hp : pas R ((t:ℤ)-t) = 1 := by simp [pas, bin]
      rw [hp, mul_one] at he
      exact (mul_eq_zero.mp he).resolve_left (sgn_ne t)
    · intro i hi hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [ih i hlt (mem_range.mp hi), mul_zero, zero_mul]
      · rw [pas_neg _ (by omega : (t:ℤ)-i < 0), mul_zero]

set_option maxHeartbeats 900000 in
theorem lastZero {a b c D : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (f : ℤ → ℤ → ℝ) (hstart : ∀ j, f (-1) j = 0)
    (hend : ∀ t, t < 0 ∨ (a:ℤ) ≤ t → f ((↑(b+c+D : ℕ) : ℤ)-1) t = 0)
    (h : ∀ i < b+c+D, ∀ j : ℤ, (c:ℤ) ≤ i+j → j < (c:ℤ)+a+D →
      f ((i:ℤ)-1) j + (f i j + f i (j-1)) = 0) :
    ∀ j : ℤ, f ((↑(b+c+D : ℕ) : ℤ)-1) j = 0 := by
  let R := b+c+D
  let S := a+b+c+D-1
  have hw : ∀ u, c ≤ u → u < c+a → combo a R (Sweep.endValues R f) u = 0 := by
    intro u lo hi
    have hu : u ≤ S := by unfold S; omega
    have hh := Sweep.project (a := a) (c := c) (R := R) (by unfold R; omega) hu
      0 f hstart hend (fun i hI j hj hj' => by
        rw [h i hI j (by omega) (by omega), zero_mul])
    rw [zero_mul] at hh
    exact hh
  have hz := uniqueBlock (a := a) (by unfold R; omega : c < R) (Sweep.endValues R f) hw
  intro j
  by_cases hj : j < 0 ∨ (a:ℤ) ≤ j
  · exact hend j hj
  have he := hz j.toNat (by omega)
  unfold Sweep.endValues at he
  rw [show (↑j.toNat : ℤ) = j by omega] at he
  exact (mul_eq_zero.mp he).resolve_left
    (neg_ne_zero.mpr (mul_ne_zero (sgn_ne R) (sgn_ne j.toNat)))

theorem back {R : ℕ} (f : ℤ → ℤ → ℝ)
    (hend : ∀ j : ℤ, f ((R:ℤ)-1) j = 0)
    (h : ∀ i < R, ∀ j : ℤ, f i j = 0 → f i (j-1) = 0 → f ((i:ℤ)-1) j = 0) :
    ∀ i : ℕ, i < R → ∀ j : ℤ, f i j = 0 := by
  have aux (t : ℕ) : ∀ i : ℕ, i+t+1=R → ∀ j : ℤ, f i j = 0 := by
    induction t with
    | zero =>
      intro i hi j
      have he : (i:ℤ) = (R:ℤ)-1 := by omega
      rw [he]
      exact hend j
    | succ t ih =>
      intro i hi j
      have hn := ih (i+1) (by omega)
      have he := h (i+1) (by omega) j (hn j) (hn (j-1))
      rw [show (↑(i+1 : ℕ) : ℤ)-1 = i by omega] at he
      exact he
  exact fun i hi => aux (R-i-1) i (by omega)

end Homogeneous

/- Geometry of the closed lattice polygon. First establish a local filling
   rule in the dual triangular lattice, then propagate it along a row. -/
namespace Geo

def faces (F : Finset Site) : Prop := ∀ f ∈ F, level f = 2

def close (x y : ℤ) : Prop := x ≤ y+1 ∧ y ≤ x+1

def near (p q : Site) : Prop := close p.x q.x ∧ close p.y q.y ∧ close p.z q.z

def under (v f : Site) : Prop :=
  (v.x ≤ f.x ∧ f.x ≤ v.x+1) ∧ (v.y ≤ f.y ∧ f.y ≤ v.y+1) ∧
    (v.z ≤ f.z ∧ f.z ≤ v.z+1)

theorem site_ext {p q : Site} (x : p.x=q.x) (y : p.y=q.y) (z : p.z=q.z) : p=q := by
  cases p
  cases q
  rw [Site.mk.injEq]
  exact ⟨x,y,z⟩

theorem near_symm {f g : Site} (h : near f g) : near g f := by
  unfold near close at *
  omega

theorem chain_symm {u v : Site} (h : lattice u v) : lattice v u := Or.symm h

theorem bond_symm {F : Finset Site} {v w : Site} (h : bond F v w) : bond F w v := by
  obtain ⟨hl,f,hf,hv,hw⟩ := h
  exact ⟨chain_symm hl, f, hf, hw, hv⟩

theorem rim_symm {F : Finset Site} {v w : Site} (h : rim F v w) : rim F w v := by
  obtain ⟨hb,f,hf,hl,hv,hw⟩ := h
  exact ⟨bond_symm hb, f, hf, hl, hw, hv⟩

theorem corner_under {v f : Site} (h : v ∈ corners f) : under v f := by
  simp only [corners, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [under] <;> omega

theorem corner_level {v f : Site} (hf : level f = 2) (h : v ∈ corners f) :
    level v = 1 ∨ level v = 0 := by
  simp only [corners, mem_insert, mem_singleton] at h
  unfold level at hf
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [level] <;> omega

set_option maxHeartbeats 1000000 in
theorem corner_of_under {v f : Site} (hf : level f = 2)
    (hv : level v = 1 ∨ level v = 0) (h : under v f) : v ∈ corners f := by
  rcases v with ⟨x,y,z⟩
  simp only [level, under, corners, mem_insert, mem_singleton, Site.mk.injEq] at *
  omega

theorem same_vertex {p q v : Site} (hp : v ∈ corners p) (hq : v ∈ corners q) : near p q := by
  have h1 := corner_under hp
  have h2 := corner_under hq
  unfold under at h1 h2
  unfold near close
  omega

theorem down_level {v w : Site} (h : w ∈ down v) : level w = level v - 1 := by
  simp only [down, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl <;> simp only [level] <;> omega

theorem down_iff {v w : Site} (h : level w = level v - 1) :
    w ∈ down v ↔ w.x ≤ v.x ∧ w.y ≤ v.y ∧ w.z ≤ v.z := by
  rcases w with ⟨x,y,z⟩
  simp only [down, mem_insert, mem_singleton, Site.mk.injEq, level] at *
  omega

theorem lattice_levels {u v : Site} (h : lattice u v) :
    (level u = 1 ∧ level v = 0) ∨ (level u = 0 ∧ level v = 1) := by
  rcases h with ⟨hu,hh⟩ | ⟨hv,hh⟩
  · have := down_level hh
    exact Or.inl ⟨hu, by omega⟩
  · have := down_level hh
    exact Or.inr ⟨by omega, hv⟩

set_option maxHeartbeats 2000000 in
theorem meet {p q : Site} (hp : level p = 2) (hq : level q = 2) (hn : near p q) (he : p ≠ q) :
    ∃ u v, lattice u v ∧ u ∈ corners p ∧ v ∈ corners p ∧ u ∈ corners q ∧ v ∈ corners q := by
  let u : Site := ⟨min p.x q.x, min p.y q.y, min p.z q.z⟩
  let v : Site := ⟨max p.x q.x - 1, max p.y q.y - 1, max p.z q.z - 1⟩
  have hd : p.x ≠ q.x ∨ p.y ≠ q.y ∨ p.z ≠ q.z := by
    by_contra! h
    exact he (site_ext h.1 h.2.1 h.2.2)
  unfold near close at hn
  have extremes (a b : ℤ) :
      (a ≤ b ∧ min a b = a ∧ max a b = b) ∨ (b ≤ a ∧ min a b = b ∧ max a b = a) := by
    rcases le_total a b with e | e
    · exact Or.inl ⟨e,min_eq_left e,max_eq_right e⟩
    · exact Or.inr ⟨e,min_eq_right e,max_eq_left e⟩
  have hx := extremes p.x q.x
  have hy := extremes p.y q.y
  have hz := extremes p.z q.z
  have hu : level u = 1 := by
    unfold level at hp hq
    simp only [u, level]
    omega
  have hv : level v = 0 := by
    unfold level at hp hq
    simp only [v, level]
    omega
  refine ⟨u,v, Or.inl ⟨hu, (down_iff (show level v = level u - 1 by omega)).2 ?_⟩,
    corner_of_under hp (Or.inl hu) ?_, corner_of_under hp (Or.inr hv) ?_,
    corner_of_under hq (Or.inl hu) ?_, corner_of_under hq (Or.inr hv) ?_⟩ <;>
    simp only [under, u, v] <;> omega

set_option maxHeartbeats 1800000 in
theorem third {p q v : Site} (hv : level v = 1 ∨ level v = 0) :
    ∃ r, level r = 2 ∧ v ∈ corners r ∧ r ≠ p ∧ r ≠ q := by
  suffices ∃ a b c, (level a = 2 ∧ v ∈ corners a) ∧
      (level b = 2 ∧ v ∈ corners b) ∧ (level c = 2 ∧ v ∈ corners c) ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c by
    obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := this
    by_cases h1 : a = p ∨ a = q
    · by_cases h2 : b = p ∨ b = q
      · exact ⟨c, hc.1, hc.2, by grind, by grind⟩
      · exact ⟨b, hb.1, hb.2, by tauto, by tauto⟩
    · exact ⟨a, ha.1, ha.2, by tauto, by tauto⟩
  rcases hv with hv | hv
  · refine ⟨⟨v.x+1,v.y,v.z⟩, ⟨v.x,v.y+1,v.z⟩, ⟨v.x,v.y,v.z+1⟩, ?_⟩
    rcases v with ⟨x,y,z⟩
    simp only [level] at hv
    refine ⟨⟨by simp only [level]; omega, by simp [corners]⟩,
      ⟨by simp only [level]; omega, by simp [corners]⟩,
      ⟨by simp only [level]; omega, by simp [corners]⟩,
      by intro h'; injection h'; omega,
      by intro h'; injection h'; omega,
      by intro h'; injection h'; omega⟩
  · refine ⟨⟨v.x+1,v.y+1,v.z⟩, ⟨v.x+1,v.y,v.z+1⟩, ⟨v.x,v.y+1,v.z+1⟩, ?_⟩
    rcases v with ⟨x,y,z⟩
    simp only [level] at hv
    refine ⟨⟨by simp only [level]; omega, by simp [corners]⟩,
      ⟨by simp only [level]; omega, by simp [corners]⟩,
      ⟨by simp only [level]; omega, by simp [corners]⟩,
      by intro h'; injection h'; omega,
      by intro h'; injection h'; omega,
      by intro h'; injection h'; omega⟩

/- Graph degree and incidence with the enclosed faces. -/
open Classical in
def onFace (p v : Site) : Finset Site := (corners p).filter (lattice v)

theorem onFace_iff {p v w : Site} : w ∈ onFace p v ↔ w ∈ corners p ∧ lattice v w := by
  classical
  rw [onFace, mem_filter]

theorem onFace_sub {F : Finset Site} {p v : Site} (hp : p ∈ F) (hv : v ∈ corners p) :
    onFace p v ⊆ neighbors (benzenoid F) v := by
  intro w hw
  obtain ⟨hw',hl⟩ := onFace_iff.mp hw
  refine neighbor_iff.mpr ⟨?_,hl,p,hp,hv,hw'⟩
  change w ∈ F.biUnion corners
  exact mem_biUnion.mpr ⟨p,hp,hw'⟩

set_option maxHeartbeats 5000000 in
theorem onFace_two {p v : Site} (hp : level p=2) (hv : v ∈ corners p) :
    (onFace p v).card = 2 := by
  unfold level at hp
  simp only [corners,mem_insert,mem_singleton] at hv
  apply card_eq_two.mpr
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨⟨p.x-1,p.y-1,p.z⟩,⟨p.x-1,p.y,p.z-1⟩,?_,?_⟩
    · simp only [ne_eq,Site.mk.injEq]
      omega
    · ext w
      rcases w with ⟨i,j,k⟩
      simp only [onFace_iff,corners,lattice,down,level,mem_insert,mem_singleton,Site.mk.injEq]
      omega
  · refine ⟨⟨p.x-1,p.y-1,p.z⟩,⟨p.x,p.y-1,p.z-1⟩,?_,?_⟩
    · simp only [ne_eq,Site.mk.injEq]
      omega
    · ext w
      rcases w with ⟨i,j,k⟩
      simp only [onFace_iff,corners,lattice,down,level,mem_insert,mem_singleton,Site.mk.injEq]
      omega
  · refine ⟨⟨p.x-1,p.y,p.z-1⟩,⟨p.x,p.y-1,p.z-1⟩,?_,?_⟩
    · simp only [ne_eq,Site.mk.injEq]
      omega
    · ext w
      rcases w with ⟨i,j,k⟩
      simp only [onFace_iff,corners,lattice,down,level,mem_insert,mem_singleton,Site.mk.injEq]
      omega
  · refine ⟨⟨p.x-1,p.y,p.z⟩,⟨p.x,p.y-1,p.z⟩,?_,?_⟩
    · simp only [ne_eq,Site.mk.injEq]
      omega
    · ext w
      rcases w with ⟨i,j,k⟩
      simp only [onFace_iff,corners,lattice,down,level,mem_insert,mem_singleton,Site.mk.injEq]
      omega
  · refine ⟨⟨p.x-1,p.y,p.z⟩,⟨p.x,p.y,p.z-1⟩,?_,?_⟩
    · simp only [ne_eq,Site.mk.injEq]
      omega
    · ext w
      rcases w with ⟨i,j,k⟩
      simp only [onFace_iff,corners,lattice,down,level,mem_insert,mem_singleton,Site.mk.injEq]
      omega
  · refine ⟨⟨p.x,p.y-1,p.z⟩,⟨p.x,p.y,p.z-1⟩,?_,?_⟩
    · simp only [ne_eq,Site.mk.injEq]
      omega
    · ext w
      rcases w with ⟨i,j,k⟩
      simp only [onFace_iff,corners,lattice,down,level,mem_insert,mem_singleton,Site.mk.injEq]
      omega

set_option maxHeartbeats 1000000 in
theorem sameFace {x y p q : Site} (hp : level p=2) (hq : level q=2)
    (he : level x=level y) (hne : x ≠ y) (xp : x ∈ corners p) (yp : y ∈ corners p)
    (xq : x ∈ corners q) (yq : y ∈ corners q) : p=q := by
  have xd := corner_under xp
  have yd := corner_under yp
  have xu := corner_under xq
  have yu := corner_under yq
  have diff : x.x ≠ y.x ∨ x.y ≠ y.y ∨ x.z ≠ y.z := by
    by_contra! h
    exact hne (site_ext h.1 h.2.1 h.2.2)
  unfold under at xd yd xu yu
  unfold level at hp hq he
  have sx : x.x ≠ y.x → p.x=q.x := by omega
  have sy : x.y ≠ y.y → p.y=q.y := by omega
  have sz : x.z ≠ y.z → p.z=q.z := by omega
  apply site_ext <;> omega

set_option maxHeartbeats 1000000 in
theorem tip_single {F : Finset Site} (hf : faces F) (v : Site) :
    tip F v ↔ ∃! p, p ∈ F ∧ v ∈ corners p := by
  unfold tip degree
  constructor
  · intro ht
    obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp ht
    have hx : x ∈ neighbors (benzenoid F) v := by rw [he]; simp
    have hy : y ∈ neighbors (benzenoid F) v := by rw [he]; simp
    have bx := (neighbor_iff.mp hx).2
    have byn := (neighbor_iff.mp hy).2
    have lev : level x = level y := by
      have lx := lattice_levels bx.1
      have ly := lattice_levels byn.1
      omega
    have both (r : Site) (hr : r ∈ F) (hvr : v ∈ corners r) :
        x ∈ corners r ∧ y ∈ corners r := by
      have eq := eq_of_subset_of_card_le (onFace_sub hr hvr)
        (ht.le.trans (onFace_two (hf r hr) hvr).symm.le)
      rw [← eq] at hx hy
      exact ⟨(onFace_iff.mp hx).1,(onFace_iff.mp hy).1⟩
    obtain ⟨p,hp,hvp,_⟩ := bx.2
    refine ⟨p,⟨hp,hvp⟩,?_⟩
    rintro q ⟨hq,hvq⟩
    obtain ⟨xq,yq⟩ := both q hq hvq
    obtain ⟨xp,yp⟩ := both p hp hvp
    exact sameFace (hf q hq) (hf p hp) lev hxy xq yq xp yp
  · rintro ⟨p,⟨hp,hvp⟩,unique⟩
    have eq : neighbors (benzenoid F) v = onFace p v := by
      refine Finset.Subset.antisymm ?_ (onFace_sub hp hvp)
      intro w hw
      obtain ⟨hl,q,hq,hvq,hwq⟩ := (neighbor_iff.mp hw).2
      have e := unique q ⟨hq,hvq⟩
      subst q
      exact onFace_iff.mpr ⟨hwq,hl⟩
    rw [eq, onFace_two (hf p hp) hvp]

set_option maxHeartbeats 900000 in
theorem degree_max (F : Finset Site) (v : Site) : degree F v ≤ 3 := by
  have three (x y z : Site) : ({x,y,z} : Finset Site).card ≤ 3 := by
    have hy := card_insert_le y ({z} : Finset Site)
    rw [card_singleton] at hy
    exact (card_insert_le x {y,z}).trans (by omega)
  unfold degree
  by_cases hl : level v=1
  · refine (card_le_card (show neighbors (benzenoid F) v ⊆ down v from ?_)).trans
      (three ⟨v.x-1,v.y,v.z⟩ ⟨v.x,v.y-1,v.z⟩ ⟨v.x,v.y,v.z-1⟩)
    intro w hw
    rcases (neighbor_iff.mp hw).2.1 with ⟨_,h⟩ | ⟨h,he⟩
    · exact h
    · have := down_level he
      omega
  · let up : Finset Site := {⟨v.x+1,v.y,v.z⟩,⟨v.x,v.y+1,v.z⟩,⟨v.x,v.y,v.z+1⟩}
    refine (card_le_card (show neighbors (benzenoid F) v ⊆ up from ?_)).trans
      (three ⟨v.x+1,v.y,v.z⟩ ⟨v.x,v.y+1,v.z⟩ ⟨v.x,v.y,v.z+1⟩)
    intro w hw
    have he : v ∈ down w := by
      rcases (neighbor_iff.mp hw).2.1 with h | h
      · exact (hl h.1).elim
      · exact h.2
    unfold up
    rcases v with ⟨i,j,k⟩
    rcases w with ⟨r,s,t⟩
    simp only [down,mem_insert,mem_singleton,Site.mk.injEq] at he ⊢
    omega

theorem degree_three {F : Finset Site} (hf : faces F) {v w : Site}
    (hb : bond F v w) (hn : ¬tip F v) : degree F v=3 := by
  obtain ⟨p,hp,hv,_⟩ := hb.2
  have lo : 2 ≤ degree F v :=
    (onFace_two (hf p hp) hv).symm.le.trans (card_le_card (onFace_sub hp hv))
  have hi := degree_max F v
  unfold tip at hn
  omega

theorem tip_mem {F : Finset Site} {v : Site} (h : tip F v) : v ∈ (benzenoid F).verts := by
  unfold tip degree at h
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (neighbors (benzenoid F) v).card by omega)
  obtain ⟨p,hp,hv,_⟩ := (neighbor_iff.mp hw).2.2
  change v ∈ F.biUnion corners
  exact mem_biUnion.mpr ⟨p,hp,hv⟩

set_option maxHeartbeats 1800000 in
theorem tip_rim {F : Finset Site} (hf : faces F) {v w : Site} (ht : tip F v)
    (hb : bond F v w) : rim F v w := by
  obtain ⟨hl,p,hp,hv,hw⟩ := hb
  refine ⟨⟨hl,p,hp,hv,hw⟩, ?_⟩
  suffices ∃ a b, a ≠ b ∧ (level a = 2 ∧ v ∈ corners a ∧ w ∈ corners a) ∧
      (level b = 2 ∧ v ∈ corners b ∧ w ∈ corners b) by
    obtain ⟨a,b,hab,ha,hb'⟩ := this
    by_cases h : a ∈ F
    · refine ⟨b, ?_, hb'⟩
      intro h'
      exact hab (ExistsUnique.unique ((tip_single hf v).mp ht) ⟨h,ha.2.1⟩ ⟨h',hb'.2.1⟩)
    · exact ⟨a,h,ha⟩
  clear hp hv hw ht p
  have up (s t : Site) (hs : level s = 1) (ht : t ∈ down s) :
      ∃ a b, a ≠ b ∧ (level a = 2 ∧ s ∈ corners a ∧ t ∈ corners a) ∧
        (level b = 2 ∧ s ∈ corners b ∧ t ∈ corners b) := by
    rcases s with ⟨x,y,z⟩
    simp only [down, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · refine ⟨⟨x,y+1,z⟩,⟨x,y,z+1⟩,?_⟩
      simp only [level] at hs
      refine ⟨by intro h'; injection h'; omega,
        ⟨by simp only [level]; omega, by simp [corners], by simp [corners]⟩,
        ⟨by simp only [level]; omega, by simp [corners], by simp [corners]⟩⟩
    · refine ⟨⟨x+1,y,z⟩,⟨x,y,z+1⟩,?_⟩
      simp only [level] at hs
      refine ⟨by intro h'; injection h'; omega,
        ⟨by simp only [level]; omega, by simp [corners], by simp [corners]⟩,
        ⟨by simp only [level]; omega, by simp [corners], by simp [corners]⟩⟩
    · refine ⟨⟨x+1,y,z⟩,⟨x,y+1,z⟩,?_⟩
      simp only [level] at hs
      refine ⟨by intro h'; injection h'; omega,
        ⟨by simp only [level]; omega, by simp [corners], by simp [corners]⟩,
        ⟨by simp only [level]; omega, by simp [corners], by simp [corners]⟩⟩
  rcases hl with ⟨hs,ht⟩ | ⟨hs,ht⟩
  · exact up v w hs ht
  · obtain ⟨a,b,hab,ha,hb'⟩ := up w v hs ht
    exact ⟨a,b,hab,⟨ha.1,ha.2.2,ha.2.1⟩,hb'.1,hb'.2.2,hb'.2.1⟩

theorem missing {F : Finset Site} (hf : faces F) (hc : isConvex F)
    {p q : Site} (hp : p ∈ F) (hq : q ∉ F) (hl : level q=2) (hn : near p q) :
    ∃ r, level r=2 ∧ near r p ∧ near r q ∧ r ≠ q ∧ r ∉ F := by
  obtain ⟨u,v,huv,hup,hvp,huq,hvq⟩ := meet (hf p hp) hl hn (by rintro rfl; contradiction)
  have hr : rim F u v := ⟨⟨huv,p,hp,hup,hvp⟩,q,hq,hl,huq,hvq⟩
  have hh : tip F u ∨ tip F v := by
    by_cases ht : tip F u
    · exact Or.inl ht
    · right
      by_contra hn'
      exact hc u v hr ⟨degree_three hf hr.1 ht,degree_three hf (bond_symm hr.1) hn'⟩
  have aux (x : Site) (hxp : x ∈ corners p) (hxq : x ∈ corners q) (ht : tip F x) :
      ∃ r, level r=2 ∧ near r p ∧ near r q ∧ r ≠ q ∧ r ∉ F := by
    obtain ⟨r,hr,hxr,hrp,hrq⟩ := third (p := p) (q := q) (corner_level hl hxq)
    exact ⟨r, hr, same_vertex hxr hxp, same_vertex hxr hxq, hrq,
      fun hw => hrp (ExistsUnique.unique ((tip_single hf x).mp ht) ⟨hw,hxr⟩ ⟨hp,hxp⟩)⟩
  exact hh.elim (aux u hup huq) (aux v hvp hvq)

theorem around {n : ℕ} (P : Fin (n+1) → Prop)
    (step : ∀ i, P i ↔ P (finRotate (n+1) i)) (i : Fin (n+1)) :
    P i ↔ P 0 := by
  rcases i with ⟨i,hi⟩
  induction i with
  | zero => rfl
  | succ i ih =>
    have h : i < n := by omega
    have e := step ⟨i, h.trans_le n.le_succ⟩
    rw [finRotate_of_lt h] at e
    exact e.symm.trans (ih (by omega))

def stable (F H : Finset Site) : Prop :=
  ∀ p ∈ H, ∀ q ∈ F, near p q → q ∈ H

def touches (H : Finset Site) (v : Site) : Prop := ∃ p ∈ H, v ∈ corners p

theorem border {F H : Finset Site} (hf : faces F)
    (hs : H ⊆ F) (hn : H.Nonempty) (hc : stable F H) :
    ∃ u v, rim F u v ∧ touches H u := by
  obtain ⟨p,hp,hmax⟩ := H.exists_max_image Site.x hn
  let q : Site := ⟨p.x+1,p.y-1,p.z⟩
  have hl := hf p (hs hp)
  have hq : level q = 2 := by
    unfold level at hl
    simp only [level,q]
    omega
  have ha : near p q := by simp only [near,close,q]; omega
  have hne : p ≠ q := by
    intro e
    have := congrArg Site.x e
    simp only [q] at this
    omega
  have hno : q ∉ F := by
    intro h
    have := hmax q (hc p hp q h ha)
    simp only [q] at this
    omega
  obtain ⟨u,v,huv,hu,hv,h1,h2⟩ := meet hl hq ha hne
  exact ⟨u,v,⟨⟨huv,p,hs hp,hu,hv⟩,q,hno,hq,h1,h2⟩,p,hp,hu⟩

theorem nonempty {F : Finset Site} (h : isBenzenoid F) : F.Nonempty := by
  obtain ⟨_,n,C,_,hC⟩ := h
  have e : rim F (C 0) (C (finRotate _ 0)) :=
    (hC _ _).mpr ⟨0, Or.inl ⟨rfl,rfl⟩⟩
  obtain ⟨p,hp,_⟩ := e.1.2
  exact ⟨p,hp⟩

set_option maxHeartbeats 900000 in
theorem connected {F H : Finset Site} (h : isBenzenoid F) (hs : H ⊆ F)
    (hn : H.Nonempty) (hc : stable F H) : F ⊆ H := by
  obtain ⟨hf,n,C,_,hC⟩ := h
  have along (u v : Site) (h : rim F u v) (hu : touches H u) : touches H v := by
    obtain ⟨p,hp,hpu⟩ := hu
    obtain ⟨q,hq,hqu,hqv⟩ := h.1.2
    exact ⟨q,hc p hp q hq (same_vertex hpu hqu),hqv⟩
  have step (i : Fin (n+3)) : touches H (C i) ↔ touches H (C (finRotate _ i)) := by
    have he := (hC (C i) (C (finRotate _ i))).2 ⟨i,Or.inl ⟨rfl,rfl⟩⟩
    exact ⟨along _ _ he, along _ _ (rim_symm he)⟩
  have circle (u v : Site) (hr : rim F u v) : touches H u ↔ touches H (C 0) := by
    obtain ⟨i,⟨e,_⟩ | ⟨_,e⟩⟩ := (hC u v).mp hr
    · rw [e]
      exact around (n := n+2) (fun j => touches H (C j)) step i
    · rw [e]
      exact around (n := n+2) (fun j => touches H (C j)) step (finRotate _ i)
  obtain ⟨a,b,he,ht⟩ := border hf hs hn hc
  have touchZero := (circle a b he).mp ht
  intro p hp
  by_contra hno
  have sub : F \ H ⊆ F := fun _ h' => (mem_sdiff.mp h').1
  have st : stable F (F \ H) := by
    intro r hr s hs' hn'
    exact mem_sdiff.mpr ⟨hs', fun h' => (mem_sdiff.mp hr).2
      (hc s h' r (sub hr) (near_symm hn'))⟩
  obtain ⟨u,v,hr,r,hr',hu⟩ := border hf sub ⟨p,mem_sdiff.mpr ⟨hp,hno⟩⟩ st
  obtain ⟨s,hs',hus⟩ := (circle u v hr).mpr touchZero
  exact (mem_sdiff.mp hr').2 (hc s hs' r (sub hr') (same_vertex hus hu))

def band (H : Finset Site) (X : Site → ℤ) (p : Site) : Prop :=
  (∃ a ∈ H, X a ≤ X p) ∧ (∃ b ∈ H, X p ≤ X b)

def inBox (H : Finset Site) (p : Site) : Prop :=
  band H Site.x p ∧ band H Site.y p ∧ band H Site.z p

def full (H : Finset Site) : Prop := ∀ p, level p=2 → inBox H p → p ∈ H

theorem band_neg (H : Finset Site) (X : Site → ℤ) (p : Site) :
    band H (fun u => -X u) p ↔ band H X p := by
  simp only [band, neg_le_neg_iff]
  exact and_comm

/- A choice of the three signed coordinate axes in the dual plane. -/
structure Axes where
  X : Site → ℤ
  Y : Site → ℤ
  Z : Site → ℤ
  K : ℤ
  inj : ∀ p q, X p=X q → Y p=Y q → Z p=Z q → p=q
  onto : ∀ x y z, ∃ p, X p=x ∧ Y p=y ∧ Z p=z
  plane : ∀ p, level p=2 ↔ X p + Y p + Z p = K
  dist : ∀ p q, near p q ↔ close (X p) (X q) ∧ close (Y p) (Y q) ∧ close (Z p) (Z q)
  bounds : ∀ H p, inBox H p ↔ band H X p ∧ band H Y p ∧ band H Z p

def axes : Axes where
  X := Site.x
  Y := Site.y
  Z := Site.z
  K := 2
  inj := fun _ _ => site_ext
  onto := fun x y z => ⟨⟨x,y,z⟩, rfl,rfl,rfl⟩
  plane := fun _ => Iff.rfl
  dist := fun _ _ => Iff.rfl
  bounds := fun _ _ => Iff.rfl

def Axes.rot (A : Axes) : Axes where
  X := A.Y
  Y := A.Z
  Z := A.X
  K := A.K
  inj := fun p q h k l => A.inj p q l h k
  onto := by
    intro x y z
    obtain ⟨p,a,b,c⟩ := A.onto z x y
    exact ⟨p,b,c,a⟩
  plane := by intro p; rw [A.plane]; omega
  dist := by intro p q; rw [A.dist]; tauto
  bounds := by intro H p; rw [A.bounds]; tauto

def Axes.swap (A : Axes) : Axes where
  X := A.X
  Y := A.Z
  Z := A.Y
  K := A.K
  inj := fun p q h k l => A.inj p q h l k
  onto := by
    intro x y z
    obtain ⟨p,a,b,c⟩ := A.onto x z y
    exact ⟨p,a,c,b⟩
  plane := by intro p; rw [A.plane]; omega
  dist := by intro p q; rw [A.dist]; tauto
  bounds := by intro H p; rw [A.bounds]; tauto

def Axes.rev (A : Axes) : Axes where
  X := fun p => -A.X p
  Y := fun p => -A.Y p
  Z := fun p => -A.Z p
  K := -A.K
  inj := fun p q h k l => A.inj p q (neg_injective h) (neg_injective k) (neg_injective l)
  onto := by
    intro x y z
    obtain ⟨p,a,b,c⟩ := A.onto (-x) (-y) (-z)
    exact ⟨p, by omega, by omega, by omega⟩
  plane := by intro p; rw [A.plane]; omega
  dist := by intro p q; rw [A.dist]; unfold close; omega
  bounds := by intro H p; rw [A.bounds, band_neg, band_neg, band_neg]

set_option maxHeartbeats 2500000 in
theorem fillAbove {F H : Finset Site} (hf : faces F) (hc : isConvex F)
    (hs : H ⊆ F) (hfull : full H) (A : Axes) {p q : Site}
    (hp : p ∈ H) (hq : q ∈ F) (hn : near p q)
    (hx : A.X q = A.X p + 1) (hmax : ∀ u ∈ H, A.X u ≤ A.X p)
    (n : ℕ) (t : Site) (ht : level t=2) (htx : A.X t=A.X q)
    (hty : A.Y t=A.Y q+n) (low : ∃ r ∈ insert q H, A.Z r ≤ A.Z t) : t ∈ F := by
  have plt := (A.plane p).mp (hf p (hs hp))
  have qlt := (A.plane q).mp (hf q hq)
  have npq := (A.dist p q).mp hn
  unfold close at npq
  induction n generalizing t with
  | zero =>
    have tlt := (A.plane t).mp ht
    have et := A.inj t q htx (by omega) (by omega)
    exact et.symm ▸ hq
  | succ n ih =>
    have tlt := (A.plane t).mp ht
    obtain ⟨r,hr,hrz⟩ := low
    have hr' : r ∈ H := by
      rcases mem_insert.mp hr with h | h
      · subst r
        omega
      · exact h
    have rlt := (A.plane r).mp (hf r (hs hr'))
    have hrx := hmax r hr'
    have fill (v : Site) (vl : level v=2) (vx : A.X v=A.X p)
        (vy : A.Y t ≤ A.Y v) (vy' : A.Y v ≤ A.Y t + 1) : v ∈ F := by
      have vlt := (A.plane v).mp vl
      apply hs
      apply hfull v vl
      exact (A.bounds H v).mpr
        ⟨⟨⟨p,hp,vx.ge⟩,⟨p,hp,vx.le⟩⟩,⟨⟨p,hp,by omega⟩,⟨r,hr',by omega⟩⟩,
          ⟨r,hr',by omega⟩,⟨p,hp,by omega⟩⟩
    obtain ⟨v,vx,vy,vz⟩ := A.onto (A.X p) (A.Y t) (A.Z t+1)
    have vl := (A.plane v).mpr (by omega)
    have hv := fill v vl vx vy.ge (by omega)
    have adj : near v t := (A.dist v t).mpr (by unfold close; omega)
    by_contra hout
    obtain ⟨w,wl,nv,nt,ne,hw⟩ := missing hf hc hv hout ht adj
    have wlt := (A.plane w).mp wl
    have nwv := (A.dist w v).mp nv
    have nwt := (A.dist w t).mp nt
    unfold close at nwv nwt
    have wx : A.X w=A.X q := by
      by_contra e
      exact hw (fill w wl (by omega) (by omega) (by omega))
    have wy : A.Y w ≠ A.Y t := fun e => ne (A.inj w t (by omega) e (by omega))
    exact hw (ih w wl wx (by omega) ⟨r,hr,by omega⟩)

set_option maxHeartbeats 900000 in
theorem upperCoordinate {F H : Finset Site} (hf : faces F) (hc : isConvex F)
    (hs : H ⊆ F) (hfull : full H) {p q t : Site}
    (hp : p ∈ H) (hq : q ∈ F) (hn : near p q) (ht : level t=2)
    (htb : inBox (insert q H) t) (hno : t ∉ F) (A : Axes) :
    ∃ u ∈ H, A.X t ≤ A.X u := by
  by_contra! hmax
  obtain ⟨x,y,z⟩ := (A.bounds _ _).mp htb
  obtain ⟨s,hs',hx⟩ := x.2
  have he : A.X t ≤ A.X q := by
    rcases mem_insert.mp hs' with e | h
    · subst s
      exact hx
    · exact ((hmax s h).not_ge hx).elim
  have n := (A.dist p q).mp hn
  unfold close at n
  have hxp := hmax p hp
  have hxq : A.X q = A.X p + 1 := by omega
  have htop : ∀ u ∈ H, A.X u ≤ A.X p := by
    intro u hu
    have := hmax u hu
    omega
  have hl := (A.plane t).mp ht
  have hq' := (A.plane q).mp (hf q hq)
  apply hno
  by_cases hy : A.Y q ≤ A.Y t
  · exact fillAbove hf hc hs hfull A hp hq hn hxq htop (A.Y t-A.Y q).toNat
      t ht (by omega) (by omega) z.1
  · exact fillAbove hf hc hs hfull A.swap hp hq hn hxq htop (A.Z t-A.Z q).toNat
      t ht (show A.X t = A.X q by omega)
      (show A.Z t = A.Z q + ((A.Z t-A.Z q).toNat:ℤ) by omega) y.1

theorem extendBox {F H : Finset Site} (hf : faces F) (hc : isConvex F)
    (hs : H ⊆ F) (hfull : full H) {p q : Site}
    (hp : p ∈ H) (hq : q ∈ F) (hn : near p q) :
    ∀ t, level t=2 → inBox (insert q H) t → t ∈ F := by
  intro t ht htb
  by_contra hno
  have sides (A : Axes) : band H A.X t := by
    have up := upperCoordinate hf hc hs hfull hp hq hn ht htb hno
    obtain ⟨u,hu,he⟩ := up A.rev
    change -A.X t ≤ -A.X u at he
    exact ⟨⟨u,hu,by omega⟩,up A⟩
  exact hno (hs (hfull t ht ⟨sides axes, sides axes.rot, sides axes.rot.rot⟩))

theorem absorb {H : Finset Site} {p t : Site} {X : Site → ℤ}
    (h : band H X p) (h' : band (insert p H) X t) : band H X t := by
  obtain ⟨⟨a,ha,hap⟩,⟨b,hb,hpb⟩⟩ := h
  obtain ⟨⟨c,hc,hct⟩,⟨d,hd,htd⟩⟩ := h'
  constructor
  · rcases mem_insert.mp hc with h | h
    · subst c
      exact ⟨a,ha,hap.trans hct⟩
    · exact ⟨c,h,hct⟩
  · rcases mem_insert.mp hd with h | h
    · subst d
      exact ⟨b,hb,htd.trans hpb⟩
    · exact ⟨d,h,htd⟩

set_option maxHeartbeats 900000 in
theorem boxLemma {F : Finset Site} (h : isBenzenoid F) (hc : isConvex F) : full F := by
  classical
  obtain ⟨a,ha⟩ := nonempty h
  let good (U : Finset Site) : Prop := ∀ t, level t=2 → inBox U t → t ∈ F
  let choices := F.powerset.filter fun U => a ∈ U ∧ good U
  have seed : ({a} : Finset Site) ∈ choices := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (singleton_subset_iff.mpr ha), mem_singleton_self _, ?_⟩
    intro t _ ht
    simp only [inBox, band, mem_singleton, exists_eq_left] at ht
    have he : t=a := site_ext (by omega) (by omega) (by omega)
    exact he.symm ▸ ha
  obtain ⟨H,hH,hmax⟩ := choices.exists_max_image Finset.card ⟨_,seed⟩
  obtain ⟨hsub,hx,hgood⟩ := mem_filter.mp hH
  have hs := mem_powerset.mp hsub
  have enlarge (q : Site) (hq : q ∈ F) (h' : good (insert q H)) : q ∈ H := by
    have hg : insert q H ∈ choices := mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hq hs), mem_insert_of_mem hx, h'⟩
    have := hmax _ hg
    by_contra hn
    rw [card_insert_of_notMem hn] at this
    omega
  have hfull : full H := by
    intro q hq hbox
    apply enlarge q (hgood q hq hbox)
    intro t ht hb
    exact hgood t ht ⟨absorb hbox.1 hb.1, absorb hbox.2.1 hb.2.1, absorb hbox.2.2 hb.2.2⟩
  have st : stable F H := by
    intro p hp q hq hn
    exact enlarge q hq (extendBox h.1 hc hs hfull hp hq hn)
  have he := Finset.Subset.antisymm hs (connected h hs ⟨a,hx⟩ st)
  rw [← he]
  exact hfull

/- Coordinates on the box. Both changes of orientation are genuine
   equivalences on sites, including sites outside the chosen polygon. -/
def fits (m v : Site) : Prop :=
  (0 ≤ v.x ∧ v.x ≤ m.x) ∧ (0 ≤ v.y ∧ v.y ≤ m.y) ∧ (0 ≤ v.z ∧ v.z ≤ m.z)

def inner (m f : Site) : Prop :=
  (1 ≤ f.x ∧ f.x ≤ m.x) ∧ (1 ≤ f.y ∧ f.y ≤ m.y) ∧ (1 ≤ f.z ∧ f.z ≤ m.z)

def small (m : Site) (s : ℤ) := m.x < s ∧ m.y < s ∧ m.z < s
def wide (m : Site) (s : ℤ) := s ≤ m.y+m.z ∧ s ≤ m.z+m.x ∧ s ≤ m.x+m.y

structure Chart (F : Finset Site) where
  valid : faces F
  m : Site
  s : ℤ
  low : small m s
  high : wide m s
  col : ℤ
  color : col=1 ∨ col=0
  v : Site ≃ Site
  f : Site ≃ Site
  X : ∀ u, level (v u)=col ↔ level u=s
  Y : ∀ u, level (v u)=1-col ↔ level u=s-1
  region : ∀ p, f p ∈ F ↔ level p=s+1 ∧ inner m p
  incident : ∀ u p, under (v u) (f p) ↔ under u p
  edge : ∀ u w, level u=s → level w=s-1 → (lattice (v u) (v w) ↔ w ∈ down u)

def translate (d : Site) : Site ≃ Site where
  toFun u := ⟨u.x+d.x,u.y+d.y,u.z+d.z⟩
  invFun u := ⟨u.x-d.x,u.y-d.y,u.z-d.z⟩
  left_inv := by intro u; exact site_ext (by simp) (by simp) (by simp)
  right_inv := by intro u; exact site_ext (by simp) (by simp) (by simp)

def mirror (m : Site) : Site ≃ Site where
  toFun u := ⟨m.x-u.x,m.y-u.y,m.z-u.z⟩
  invFun u := ⟨m.x-u.x,m.y-u.y,m.z-u.z⟩
  left_inv := by intro u; exact site_ext (by simp) (by simp) (by simp)
  right_inv := by intro u; exact site_ext (by simp) (by simp) (by simp)

def turn : Site ≃ Site where
  toFun u := ⟨u.z,u.x,u.y⟩
  invFun u := ⟨u.y,u.z,u.x⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem bounds_exist (F : Finset Site) (hne : F.Nonempty) (X : Site → ℤ) :
    ∃ l r : ℤ, (∀ u ∈ F, l < X u ∧ X u ≤ r) ∧
      (∃ v ∈ F, X v=l+1) ∧ (∃ w ∈ F, X w=r) ∧
      ∀ u, band F X u ↔ l < X u ∧ X u ≤ r := by
  obtain ⟨v,hv,hmin⟩ := F.exists_min_image X hne
  obtain ⟨w,hw,hmax⟩ := F.exists_max_image X hne
  refine ⟨X v-1, X w, fun u hu => ⟨by have := hmin u hu; omega, hmax u hu⟩,
    ⟨v,hv,by omega⟩, ⟨w,hw,rfl⟩, ?_⟩
  intro u
  constructor
  · rintro ⟨⟨a,ha,hau⟩,⟨b,hb,hub⟩⟩
    have := hmin a ha
    exact ⟨by omega, hub.trans (hmax b hb)⟩
  · rintro ⟨hu,hu'⟩
    exact ⟨⟨v,hv,by omega⟩,w,hw,hu'⟩

set_option maxHeartbeats 1500000 in
theorem initial {F : Finset Site} (h : isBenzenoid F) (hc : isConvex F) :
    Nonempty (Chart F) := by
  have hn := nonempty h
  have hf := h.1
  obtain ⟨lx,rx,bx,⟨ax,hax,eax⟩,⟨px,hpx,epx⟩,ex⟩ := bounds_exist F hn Site.x
  obtain ⟨ly,ry,ybounds,⟨ay,hay,eay⟩,⟨py,hpy,epy⟩,ey⟩ := bounds_exist F hn Site.y
  obtain ⟨lz,rz,bz,⟨az,haz,eaz⟩,⟨pz,hpz,epz⟩,ez⟩ := bounds_exist F hn Site.z
  let d : Site := ⟨lx,ly,lz⟩
  let m : Site := ⟨rx-lx,ry-ly,rz-lz⟩
  let s := 1-lx-ly-lz
  have all (p : Site) (hp : p ∈ F) :
      p.x+p.y+p.z=2 ∧ (lx < p.x ∧ p.x ≤ rx) ∧ (ly < p.y ∧ p.y ≤ ry) ∧ (lz < p.z ∧ p.z ≤ rz) :=
    ⟨hf p hp, bx p hp, ybounds p hp, bz p hp⟩
  have lo : small m s := by
    have i := all px hpx
    have j := all py hpy
    have k := all pz hpz
    simp only [small,m,s]
    omega
  have hi : wide m s := by
    have i := all ax hax
    have j := all ay hay
    have k := all az haz
    simp only [wide,m,s]
    omega
  refine ⟨⟨hf,m,s,lo,hi,1,Or.inl rfl,translate d,translate d,?_,?_,?_,?_,?_⟩⟩
  · intro u
    change (u.x+lx)+(u.y+ly)+(u.z+lz)=1 ↔ level u=s
    unfold level s
    omega
  · intro u
    change (u.x+lx)+(u.y+ly)+(u.z+lz)=1-1 ↔ level u=s-1
    unfold level s
    omega
  · intro p
    have he : ∀ q, q ∈ F ↔ level q=2 ∧ inBox F q := by
      intro q
      constructor
      · intro hq
        exact ⟨hf q hq,(ex q).mpr (bx q hq),(ey q).mpr (ybounds q hq),(ez q).mpr (bz q hq)⟩
      · exact fun hh => boxLemma h hc q hh.1 hh.2
    rw [he]
    unfold inBox
    rw [ex,ey,ez]
    simp only [translate, Equiv.coe_fn_mk, d, m, s, inner, level]
    omega
  · intro u p
    simp only [under, translate, Equiv.coe_fn_mk, d]
    omega
  · intro u w h1 h2
    have hu : level (translate d u)=1 := by
      simp only [translate, Equiv.coe_fn_mk, d, level, s] at h1 ⊢
      omega
    have hw : level (translate d w)=0 := by
      simp only [translate, Equiv.coe_fn_mk, d, level, s] at h2 ⊢
      omega
    rw [lattice, down_iff (show level (translate d w) = level (translate d u)-1 by omega),
      down_iff (show level w = level u-1 by omega), hu, hw]
    simp only [translate, Equiv.coe_fn_mk, d, zero_ne_one, one_ne_zero, true_and, false_and, or_false]
    constructor <;> intro h' <;> exact ⟨by omega, by omega, by omega⟩

set_option maxHeartbeats 900000 in
def Chart.rot {F : Finset Site} (G : Chart F) : Chart F where
  valid := G.valid
  m := ⟨G.m.y,G.m.z,G.m.x⟩
  s := G.s
  low := ⟨G.low.2.1,G.low.2.2,G.low.1⟩
  high := ⟨G.high.2.1,G.high.2.2,G.high.1⟩
  col := G.col
  color := G.color
  v := turn.trans G.v
  f := turn.trans G.f
  X := by
    intro u
    rw [Equiv.trans_apply, G.X]
    simp only [turn, Equiv.coe_fn_mk, level]
    omega
  Y := by
    intro u
    rw [Equiv.trans_apply, G.Y]
    simp only [turn, Equiv.coe_fn_mk, level]
    omega
  region := by
    intro p
    rw [Equiv.trans_apply, G.region]
    simp only [turn, Equiv.coe_fn_mk, level, inner]
    omega
  incident := by
    intro u p
    rw [Equiv.trans_apply, Equiv.trans_apply, G.incident]
    simp only [turn, Equiv.coe_fn_mk, under]
    tauto
  edge := by
    intro u w hu hw
    have h1 : level (turn u)=G.s := by simp only [turn, Equiv.coe_fn_mk, level] at *; omega
    have h2 : level (turn w)=G.s-1 := by simp only [turn, Equiv.coe_fn_mk, level] at *; omega
    rw [Equiv.trans_apply, Equiv.trans_apply, G.edge _ _ h1 h2,
      down_iff (show level (turn w) = level (turn u)-1 by omega),
      down_iff (show level w = level u-1 by omega)]
    simp only [turn, Equiv.coe_fn_mk]
    tauto

set_option maxHeartbeats 900000 in
def Chart.flip {F : Finset Site} (G : Chart F) : Chart F where
  valid := G.valid
  m := G.m
  s := level G.m-G.s+1
  low := by
    have h := G.high
    unfold wide at h
    unfold small level
    omega
  high := by
    have h := G.low
    unfold small at h
    unfold wide level
    omega
  col := 1-G.col
  color := by have := G.color; omega
  v := (mirror G.m).trans G.v
  f := (mirror ⟨G.m.x+1,G.m.y+1,G.m.z+1⟩).trans G.f
  X := by
    intro u
    rw [Equiv.trans_apply, G.Y]
    simp only [mirror, Equiv.coe_fn_mk, level]
    omega
  Y := by
    intro u
    rw [Equiv.trans_apply, show 1-(1-G.col)=G.col by omega, G.X]
    simp only [mirror, Equiv.coe_fn_mk, level]
    omega
  region := by
    intro p
    rw [Equiv.trans_apply, G.region]
    simp only [mirror, Equiv.coe_fn_mk, level, inner]
    omega
  incident := by
    intro u p
    rw [Equiv.trans_apply, Equiv.trans_apply, G.incident]
    simp only [mirror, Equiv.coe_fn_mk, under]
    omega
  edge := by
    intro u w hu hw
    have h1 : level (mirror G.m w)=G.s := by
      simp only [mirror, Equiv.coe_fn_mk, level] at hw ⊢
      omega
    have h2 : level (mirror G.m u)=G.s-1 := by
      simp only [mirror, Equiv.coe_fn_mk, level] at hu ⊢
      omega
    rw [Equiv.trans_apply, Equiv.trans_apply, show lattice (G.v (mirror G.m u)) (G.v (mirror G.m w)) ↔
      lattice (G.v (mirror G.m w)) (G.v (mirror G.m u)) from ⟨chain_symm,chain_symm⟩,
      G.edge _ _ h1 h2, down_iff (show level (mirror G.m u) = level (mirror G.m w)-1 by omega),
      down_iff (show level w = level u-1 by omega)]
    simp only [mirror, Equiv.coe_fn_mk]
    omega

def firstZero (u : Site) : Prop := u.x=0 ∨ u.y=0 ∨ u.z=0

theorem hit {F : Finset Site} (G : Chart F) (u p : Site)
    (hu : level u=G.s ∨ level u=G.s-1) (hp : G.f p ∈ F) :
    G.v u ∈ corners (G.f p) ↔ under u p := by
  have hl : level (G.v u)=1 ∨ level (G.v u)=0 := by
    have hcol := G.color
    rcases hu with h | h
    · have := (G.X u).mpr h
      omega
    · have := (G.Y u).mpr h
      omega
  exact ⟨fun h => (G.incident u p).mp (corner_under h),
    fun h => corner_of_under (G.valid _ hp) hl ((G.incident u p).mpr h)⟩

theorem fits_of_mem {F : Finset Site} (G : Chart F) {u : Site}
    (h : G.v u ∈ (benzenoid F).verts) : fits G.m u := by
  change G.v u ∈ F.biUnion corners at h
  obtain ⟨p,hp,hv⟩ := mem_biUnion.mp h
  obtain ⟨r,rfl⟩ := G.f.surjective p
  have h1 := (G.incident u r).mp (corner_under hv)
  have h2 := ((G.region r).mp hp).2
  unfold under at h1
  unfold inner at h2
  unfold fits
  omega

set_option maxHeartbeats 900000 in
theorem covering {m u : Site} {s : ℤ} (lo : small m s) (h : wide m s) (hu : level u=s) (hb : fits m u) :
    ∃ p, level p=s+1 ∧ inner m p ∧ under u p := by
  unfold small at lo
  unfold level at hu
  unfold wide at h
  unfold fits at hb
  by_cases hx : u.y ≥ 1 ∧ u.z ≥ 1 ∧ u.x < m.x
  · exact ⟨⟨u.x+1,u.y,u.z⟩, by simp only [level,inner,under]; omega⟩
  by_cases hy : u.x ≥ 1 ∧ u.z ≥ 1 ∧ u.y < m.y
  · exact ⟨⟨u.x,u.y+1,u.z⟩, by simp only [level,inner,under]; omega⟩
  exact ⟨⟨u.x,u.y,u.z+1⟩, by simp only [level,inner,under]; omega⟩

theorem Xmem {F : Finset Site} (G : Chart F) {u : Site}
    (hu : level u=G.s) (hb : fits G.m u) : G.v u ∈ (benzenoid F).verts := by
  obtain ⟨p,hl,hp,hi⟩ := covering G.low G.high hu hb
  have h := (G.region p).mpr ⟨hl,hp⟩
  change G.v u ∈ F.biUnion corners
  exact mem_biUnion.mpr ⟨G.f p,h,(hit G u p (Or.inl hu) h).mpr hi⟩

set_option maxHeartbeats 1800000 in
theorem Xtip {F : Finset Site} (G : Chart F) {u : Site}
    (hu : level u=G.s) (hb : fits G.m u) : tip F (G.v u) ↔ firstZero u := by
  rw [tip_single G.valid]
  constructor
  · intro ht
    by_contra hz
    have all (p : Site) (hp : level p=G.s+1 ∧ inner G.m p ∧ under u p) :
        G.f p ∈ F ∧ G.v u ∈ corners (G.f p) := by
      have h := (G.region p).mpr ⟨hp.1,hp.2.1⟩
      exact ⟨h,(hit G u p (Or.inl hu) h).mpr hp.2.2⟩
    have uniq (p q : Site)
        (hp : level p=G.s+1 ∧ inner G.m p ∧ under u p)
        (hq : level q=G.s+1 ∧ inner G.m q ∧ under u q) : p=q :=
      G.f.injective (ExistsUnique.unique ht (all p hp) (all q hq))
    have h := G.high
    unfold wide at h
    unfold level at hu
    unfold fits at hb
    unfold firstZero at hz
    by_cases hx : u.x = G.m.x
    · have he := uniq ⟨u.x,u.y+1,u.z⟩ ⟨u.x,u.y,u.z+1⟩
        (by simp only [level,inner,under]; omega) (by simp only [level,inner,under]; omega)
      simp only [Site.mk.injEq] at he
      omega
    by_cases hy : u.y = G.m.y
    · have he := uniq ⟨u.x+1,u.y,u.z⟩ ⟨u.x,u.y,u.z+1⟩
        (by simp only [level,inner,under]; omega) (by simp only [level,inner,under]; omega)
      simp only [Site.mk.injEq] at he
      omega
    have he := uniq ⟨u.x+1,u.y,u.z⟩ ⟨u.x,u.y+1,u.z⟩
      (by simp only [level,inner,under]; omega) (by simp only [level,inner,under]; omega)
    simp only [Site.mk.injEq] at he
    omega
  · intro hz
    obtain ⟨p,hl,hp,hi⟩ := covering G.low G.high hu hb
    have h := (G.region p).mpr ⟨hl,hp⟩
    refine ⟨G.f p, ⟨h,(hit G u p (Or.inl hu) h).mpr hi⟩, ?_⟩
    rintro q ⟨hq,hv⟩
    obtain ⟨r,rfl⟩ := G.f.surjective q
    have hr := (G.region r).mp hq
    have hru := (hit G u r (Or.inl hu) hq).mp hv
    simp only [under, inner, level, firstZero] at hz hl hp hi hu hr hru
    apply congrArg G.f
    apply site_ext <;> omega

theorem reverse_layer {F : Finset Site} (G : Chart F) {w : Site} (hw : level w=G.s-1) :
    level (mirror G.m w) = G.flip.s := by
  change level (mirror G.m w) = level G.m-G.s+1
  simp only [mirror, Equiv.coe_fn_mk, level] at hw ⊢
  omega

theorem reverse_box {m w : Site} (hb : fits m w) : fits m (mirror m w) := by
  simp only [fits, mirror, Equiv.coe_fn_mk] at hb ⊢
  omega

theorem reverse_v {F : Finset Site} (G : Chart F) (w : Site) :
    G.flip.v (mirror G.m w) = G.v w := by
  change G.v (mirror G.m (mirror G.m w)) = G.v w
  apply congrArg G.v
  exact (mirror G.m).left_inv w

theorem Ymem {F : Finset Site} (G : Chart F) {w : Site}
    (hw : level w=G.s-1) (hb : fits G.m w) : G.v w ∈ (benzenoid F).verts := by
  rw [← reverse_v G w]
  exact Xmem G.flip (reverse_layer G hw) (reverse_box hb)

theorem Ytip {F : Finset Site} (G : Chart F) {w : Site}
    (hw : level w=G.s-1) (hb : fits G.m w) :
    tip F (G.v w) ↔ w.x=G.m.x ∨ w.y=G.m.y ∨ w.z=G.m.z := by
  rw [← reverse_v G w, Xtip G.flip (reverse_layer G hw) (reverse_box hb)]
  simp only [firstZero, mirror, Equiv.coe_fn_mk]
  omega

set_option maxHeartbeats 1800000 in
theorem shared {m u w : Site} {s : ℤ} (lo : small m s) (h : wide m s)
    (hu : level u=s) (hb : fits m u) (hc : fits m w) (he : w ∈ down u) :
    ∃ p, level p=s+1 ∧ inner m p ∧ under u p ∧ under w p := by
  unfold small at lo
  simp only [down, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · simp only [level, wide, fits] at hu h hb hc
    by_cases hx : u.z ≥ 1 ∧ u.y < m.y
    · exact ⟨⟨u.x,u.y+1,u.z⟩, by simp only [level,inner,under]; omega⟩
    · exact ⟨⟨u.x,u.y,u.z+1⟩, by simp only [level,inner,under]; omega⟩
  · simp only [level, wide, fits] at hu h hb hc
    by_cases hx : u.z ≥ 1 ∧ u.x < m.x
    · exact ⟨⟨u.x+1,u.y,u.z⟩, by simp only [level,inner,under]; omega⟩
    · exact ⟨⟨u.x,u.y,u.z+1⟩, by simp only [level,inner,under]; omega⟩
  · simp only [level, wide, fits] at hu h hb hc
    by_cases hx : u.y ≥ 1 ∧ u.x < m.x
    · exact ⟨⟨u.x+1,u.y,u.z⟩, by simp only [level,inner,under]; omega⟩
    · exact ⟨⟨u.x,u.y+1,u.z⟩, by simp only [level,inner,under]; omega⟩

theorem XYbond {F : Finset Site} (G : Chart F) {u w : Site}
    (hu : level u=G.s) (hb : fits G.m u) (hc : fits G.m w) (he : w ∈ down u) :
    bond F (G.v u) (G.v w) := by
  have hw : level w=G.s-1 := (down_level he).trans (by rw [hu])
  obtain ⟨p,hpl,hp,h1,h2⟩ := shared G.low G.high hu hb hc he
  have hh := (G.region p).mpr ⟨hpl,hp⟩
  exact ⟨(G.edge u w hu hw).mpr he, G.f p, hh, (hit G u p (Or.inl hu) hh).mpr h1,
    (hit G w p (Or.inr hw) hh).mpr h2⟩

set_option maxHeartbeats 900000 in
theorem neighborSum {F : Finset Site} (G : Chart F)
    (q : Site → ℝ) (hq : ∀ v, v ∉ (benzenoid F).verts → q v=0)
    (u : Site) (hu : level u=G.s) (hb : fits G.m u) :
    (∑ w ∈ neighbors (benzenoid F) (G.v u), q w) =
      q (G.v ⟨u.x-1,u.y,u.z⟩) +
        (q (G.v ⟨u.x,u.y-1,u.z⟩) + q (G.v ⟨u.x,u.y,u.z-1⟩)) := by
  classical
  have sub : neighbors (benzenoid F) (G.v u) ⊆ (down u).image G.v := by
    intro z hz
    obtain ⟨w,rfl⟩ := G.v.surjective z
    have he : bond F (G.v u) (G.v w) := (neighbor_iff.mp hz).2
    have hh := lattice_levels he.1
    have h1 := (G.X u).mpr hu
    have hw := (G.Y w).mp (by omega)
    exact mem_image.mpr ⟨w,(G.edge u w hu hw).mp he.1,rfl⟩
  have outside : ∀ z ∈ (down u).image G.v, z ∉ neighbors (benzenoid F) (G.v u) → q z=0 := by
    intro z hz hn
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    apply hq
    intro hm
    exact hn (neighbor_iff.mpr ⟨hm,XYbond G hu hb (fits_of_mem G hm) hw⟩)
  rw [sum_subset sub outside, sum_image G.v.injective.injOn]
  let a : Site := ⟨u.x-1,u.y,u.z⟩
  let b : Site := ⟨u.x,u.y-1,u.z⟩
  let c : Site := ⟨u.x,u.y,u.z-1⟩
  have ha : a ∉ ({b,c} : Finset Site) := by
    simp only [a,b,c,mem_insert,mem_singleton,Site.mk.injEq]
    omega
  have hbc : b ∉ ({c} : Finset Site) := by
    simp only [b,c,mem_singleton,Site.mk.injEq]
    omega
  change (∑ w ∈ ({a,b,c} : Finset Site), q (G.v w)) = _
  rw [sum_insert ha, sum_insert hbc, sum_singleton]

structure Shape (F : Finset Site) (a b c D : ℕ) where
  G : Chart F
  ha : 1 ≤ a
  hb : 1 ≤ b
  hc : 1 ≤ c
  lev : G.s = (a:ℤ)+b+c+D-1
  mx : G.m.x = (b:ℤ)+c+D-1
  my : G.m.y = (c:ℤ)+a+D-1
  mz : G.m.z = (a:ℤ)+b+D-1

def Shape.rot {F : Finset Site} {a b c D : ℕ} (P : Shape F a b c D) : Shape F b c a D where
  G := P.G.rot
  ha := P.hb
  hb := P.hc
  hc := P.ha
  lev := by
    change P.G.s = (b:ℤ)+c+a+D-1
    rw [P.lev]
    omega
  mx := P.my
  my := P.mz
  mz := P.mx

theorem classify {F : Finset Site} (h : isBenzenoid F) (hc : isConvex F) :
    ∃ a b c D, Nonempty (Shape F a b c D) := by
  obtain ⟨G₀⟩ := initial h hc
  obtain ⟨G,hG⟩ : ∃ G : Chart F, 0 ≤ level G.m - 2*G.s + 1 := by
    by_cases h0 : 0 ≤ level G₀.m - 2*G₀.s + 1
    · exact ⟨G₀,h0⟩
    · exact ⟨G₀.flip, show 0 ≤ level G₀.m - 2*(level G₀.m-G₀.s+1)+1 by omega⟩
  have hl := G.low
  unfold small at hl
  unfold level at hG
  refine ⟨(G.s-G.m.x).toNat,(G.s-G.m.y).toNat,(G.s-G.m.z).toNat,
    (level G.m-2*G.s+1).toNat,⟨⟨G,by omega,by omega,by omega,?_,?_,?_,?_⟩⟩⟩ <;>
    unfold level <;> omega

end Geo

/- A nonzero alternating vector on the tips, in the range of the
   parent adjacency operator. -/
structure Source (F : Finset Site) where
  q : Site → ℝ
  E : Site → ℝ
  support : ∀ v, v ∉ (benzenoid F).verts → q v = 0
  equation : ∀ v ∈ (benzenoid F).verts, (∑ w ∈ neighbors (benzenoid F) v, q w) = E v
  vanishes : ∀ v, ¬tip F v → E v=0
  active : ∀ v, tip F v → E v ≠ 0
  signs : ∀ v w, tip F v → tip F w → consecutive F v w → E v + E w=0

namespace Geo.Shape

variable {F : Finset Site} {a b c D : ℕ} (P : Shape F a b c D)

theorem facts :
    1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ P.G.s=(a:ℤ)+b+c+D-1 ∧
    P.G.m.x=(b:ℤ)+c+D-1 ∧ P.G.m.y=(c:ℤ)+a+D-1 ∧ P.G.m.z=(a:ℤ)+b+D-1 :=
  ⟨P.ha,P.hb,P.hc,P.lev,P.mx,P.my,P.mz⟩

def xp (t : ℕ) : Site := ⟨0,(c:ℤ)+t,P.G.m.z-t⟩
def yp (t : ℕ) : Site := ⟨P.G.m.x,t,(a:ℤ)-1-t⟩
def x (t : ℕ) : Site := P.G.v (P.xp t)
def y (t : ℕ) : Site := P.G.v (P.yp t)

theorem xloc {t : ℕ} (ht : t < a+D) : level (P.xp t)=P.G.s ∧ fits P.G.m (P.xp t) := by
  have h := P.facts
  simp only [xp,level,fits]
  omega

theorem yloc {t : ℕ} (ht : t < a) : level (P.yp t)=P.G.s-1 ∧ fits P.G.m (P.yp t) := by
  have h := P.facts
  simp only [yp,level,fits]
  omega

theorem xTip {t : ℕ} (ht : t < a+D) : tip F (P.x t) :=
  (Xtip P.G (P.xloc ht).1 (P.xloc ht).2).mpr (Or.inl rfl)

theorem yTip {t : ℕ} (ht : t < a) : tip F (P.y t) :=
  (Ytip P.G (P.yloc ht).1 (P.yloc ht).2).mpr (Or.inl rfl)

set_option maxHeartbeats 900000 in
theorem xPair {t : ℕ} (ht : t+1 < a+D) : consecutive F (P.x t) (P.x (t+1)) := by
  have h := P.facts
  have hl : t < a+D := by omega
  let w : Site := ⟨0,(c:ℤ)+t,P.G.m.z-t-1⟩
  have hw : level w=P.G.s-1 := by simp only [level,w]; omega
  have hw' : fits P.G.m w := by simp only [fits,w]; omega
  have hnt : ¬tip F (P.G.v w) := by
    rw [Ytip P.G hw hw']
    simp only [w]
    omega
  have e1 : w ∈ down (P.xp t) := by
    rw [down_iff (by simp only [xp, level, w]; omega)]
    simp only [xp, w]
    exact ⟨by omega, by omega, by omega⟩
  have e2 : w ∈ down (P.xp (t+1)) := by
    rw [down_iff (by simp only [xp, level, w]; omega)]
    simp only [xp, w]
    exact ⟨by omega, by omega, by omega⟩
  have ne : P.x t ≠ P.x (t+1) := by
    intro eq
    have hh := P.G.v.injective (show P.G.v (P.xp t) = P.G.v (P.xp (t+1)) from eq)
    simp only [xp, Site.mk.injEq] at hh
    omega
  exact ⟨ne, Or.inr ⟨P.G.v w,
    tip_rim P.G.valid (P.xTip hl) (XYbond P.G (P.xloc hl).1 (P.xloc hl).2 hw' e1), hnt,
    rim_symm (tip_rim P.G.valid (P.xTip ht) (XYbond P.G (P.xloc ht).1 (P.xloc ht).2 hw' e2))⟩⟩

set_option maxHeartbeats 900000 in
theorem yPair {t : ℕ} (ht : t+1 < a) : consecutive F (P.y t) (P.y (t+1)) := by
  have h := P.facts
  have hl : t < a := by omega
  let u : Site := ⟨P.G.m.x,(t:ℤ)+1,(a:ℤ)-1-t⟩
  have hu : level u=P.G.s := by simp only [level,u]; omega
  have hu' : fits P.G.m u := by simp only [fits,u]; omega
  have hnt : ¬tip F (P.G.v u) := by
    rw [Xtip P.G hu hu']
    simp only [firstZero,u]
    omega
  have e1 : P.yp t ∈ down u := by
    rw [down_iff (by simp only [yp, level, u]; omega)]
    simp only [yp, u]
    exact ⟨by omega, by omega, by omega⟩
  have e2 : P.yp (t+1) ∈ down u := by
    rw [down_iff (by simp only [yp, level, u]; omega)]
    simp only [yp, u]
    exact ⟨by omega, by omega, by omega⟩
  have ne : P.y t ≠ P.y (t+1) := by
    intro eq
    have hh := P.G.v.injective (show P.G.v (P.yp t) = P.G.v (P.yp (t+1)) from eq)
    simp only [yp, Site.mk.injEq] at hh
    omega
  exact ⟨ne, Or.inr ⟨P.G.v u,
    tip_rim P.G.valid (P.yTip hl) (bond_symm (XYbond P.G hu hu' (P.yloc hl).2 e1)), hnt,
    rim_symm (tip_rim P.G.valid (P.yTip ht) (bond_symm (XYbond P.G hu hu' (P.yloc ht).2 e2)))⟩⟩

theorem across (hf : faces F) {v w : Site} (ht : tip F v) (hb : bond F v w) : consecutive F v w := by
  have h := lattice_levels hb.1
  refine ⟨?_,Or.inl (tip_rim hf ht hb)⟩
  rintro rfl
  omega

theorem xSecond (t : ℕ) :
    P.rot.x t = P.G.v ⟨P.G.m.x-t,0,(a:ℤ)+t⟩ := rfl

theorem xThird (t : ℕ) :
    P.rot.rot.x t = P.G.v ⟨(b:ℤ)+t,P.G.m.y-t,0⟩ := rfl

theorem firstCorner : consecutive F (P.y 0) (P.rot.x 0) := by
  have h := P.facts
  have ha : 0 < a := P.ha
  apply across P.G.valid (P.yTip ha)
  rw [P.xSecond]
  apply bond_symm
  refine XYbond P.G ?_ ?_ (P.yloc ha).2 ?_
  all_goals simp only [level, fits, down, mem_insert, mem_singleton, yp, Site.mk.injEq] <;> omega

theorem lastCorner : consecutive F (P.y (a-1)) (P.rot.rot.x (c+D-1)) := by
  have h := P.facts
  have ha : a-1 < a := by omega
  apply across P.G.valid (P.yTip ha)
  rw [P.xThird]
  apply bond_symm
  refine XYbond P.G ?_ ?_ (P.yloc ha).2 ?_
  all_goals simp only [level, fits, down, mem_insert, mem_singleton, yp, Site.mk.injEq] <;> omega

variable (Q : Source F)

def anchor : ℝ := Q.E (P.x 0)

theorem anchor_ne : P.anchor Q ≠ 0 :=
  Q.active _ (P.xTip (show 0 < a+D by have := P.ha; omega))

theorem signX {t : ℕ} (ht : t < a+D) : Q.E (P.x t) = sgn t * P.anchor Q := by
  induction t with
  | zero => simp [sgn,anchor]
  | succ t ih =>
    have h := Q.signs _ _ (P.xTip (show t < a+D by omega)) (P.xTip ht) (P.xPair ht)
    rw [ih (by omega)] at h
    rw [sgn_succ]
    linarith only [h]

theorem signY {t : ℕ} (ht : t < a) : Q.E (P.y t) = -sgn t * P.rot.anchor Q := by
  induction t with
  | zero =>
    have h := Q.signs _ _ (P.yTip ht) (P.rot.xTip (show 0 < b+D by have := P.hb; omega)) P.firstCorner
    simp only [anchor,sgn,pow_zero,neg_one_mul]
    linarith only [h]
  | succ t ih =>
    have h := Q.signs _ _ (P.yTip (show t < a by omega)) (P.yTip ht) (P.yPair ht)
    rw [ih (by omega)] at h
    rw [sgn_succ]
    linarith only [h]

theorem coupled : P.rot.anchor Q = sgn (a+c+D) * P.rot.rot.anchor Q := by
  have h := P.facts
  have ha : a-1 < a := by omega
  have hc : c+D-1 < c+D := by omega
  have e := Q.signs _ _ (P.yTip ha) (P.rot.rot.xTip hc) P.lastCorner
  rw [P.signY Q ha, P.rot.rot.signX Q hc] at e
  have hs : sgn (a-1) * P.rot.anchor Q = sgn (c+D-1) * P.rot.rot.anchor Q := by
    linarith only [e]
  have hp : sgn (a-1) * sgn (c+D-1) = sgn (a+c+D) := by
    rw [← sgn_add, show a+c+D = (a-1+(c+D-1))+1+1 by omega, sgn_succ, sgn_succ, neg_neg]
  calc
    P.rot.anchor Q = sgn (a-1) * (sgn (a-1) * P.rot.anchor Q) := by
      rw [← mul_assoc, sgn_self, one_mul]
    _ = _ := by rw [hs, ← mul_assoc, hp]

theorem anchor2 : P.rot.anchor Q = sgn (b+c+D) * P.anchor Q := by
  have h := P.rot.rot.coupled Q
  change P.anchor Q = sgn (c+b+D) * P.rot.anchor Q at h
  rw [add_comm c b] at h
  rw [h, ← mul_assoc, sgn_self, one_mul]

theorem anchor3 : P.rot.rot.anchor Q = sgn (a+b) * P.anchor Q := by
  have h := P.coupled Q
  rw [P.anchor2 Q] at h
  have hs : sgn (a+c+D) * sgn (b+c+D) = sgn (a+b) := by
    rw [← sgn_add, show a+c+D+(b+c+D) = (a+b)+(c+D)+(c+D) by omega,
      sgn_add, sgn_add, mul_assoc, sgn_self, mul_one]
  calc
    _ = sgn (a+c+D)*(sgn (a+c+D)*P.rot.rot.anchor Q) := by
      rw [← mul_assoc, sgn_self, one_mul]
    _ = _ := by rw [← h, ← mul_assoc, hs]

def Xrow (i : ℕ) (j : ℤ) : Site := ⟨i,j,P.G.s-i-j⟩
def Yrow (i j : ℤ) : Site := ⟨i,j,P.G.s-1-i-j⟩

theorem row_level (i : ℕ) (j : ℤ) : level (P.Xrow i j) = P.G.s := by
  simp only [level,Xrow]
  omega

set_option maxHeartbeats 1800000 in
theorem rowSign (i : ℕ) (j : ℤ) (hi : i < b+c+D)
    (hlo : (c:ℤ) ≤ i+j) (hhi : j < (c:ℤ)+a+D) (hb : fits P.G.m (P.Xrow i j)) :
    Q.E (P.G.v (P.Xrow i j)) = P.anchor Q * Sweep.forcing a c (a+b+c+D-1) i j := by
  have h := P.facts
  simp only [fits, Xrow] at hb
  by_cases hx : i=0
  · subst i
    have ht : j.toNat-c < a+D := by omega
    have e : P.G.v (P.Xrow 0 j) = P.x (j.toNat-c) := by
      unfold x
      apply congrArg P.G.v
      simp only [Xrow,xp,Site.mk.injEq]
      omega
    rw [e,P.signX Q ht]
    unfold Sweep.forcing
    rw [if_pos rfl, if_neg (show j ≠ 0 by omega),
      if_neg (show j ≠ (↑(a+b+c+D-1 : ℕ):ℤ)-(↑(0:ℕ):ℤ) by omega)]
    ring
  by_cases hy : j=0
  · subst j
    let t := b+c+D-1-i
    have ht : t < b+D := by unfold t; omega
    have ht' : (t : ℤ) = (b : ℤ) + c + D - 1 - i := by unfold t; omega
    have e : P.G.v (P.Xrow i 0) = P.rot.x t := by
      rw [P.xSecond]
      apply congrArg P.G.v
      simp only [Xrow,Site.mk.injEq]
      exact ⟨by omega, trivial, by omega⟩
    rw [e,P.rot.signX Q ht, P.anchor2 Q, ← mul_assoc,
      sgn_pair (show t+(i+1) = b+c+D by unfold t; omega), sgn_succ]
    unfold Sweep.forcing
    rw [if_neg hx, if_pos rfl, if_neg (show (0:ℤ) ≠ (↑(a+b+c+D-1 : ℕ):ℤ)-i by omega)]
    ring
  by_cases hz : j = (↑(a+b+c+D-1 : ℕ):ℤ)-i
  · have ht : i-b < c+D := by omega
    have e : P.G.v (P.Xrow i j) = P.rot.rot.x (i-b) := by
      rw [P.xThird]
      apply congrArg P.G.v
      simp only [Xrow,Site.mk.injEq]
      omega
    rw [e,P.rot.rot.signX Q ht, P.anchor3 Q, ← mul_assoc,
      ← sgn_add, show i-b+(a+b)=i+a by omega]
    unfold Sweep.forcing
    rw [if_neg hx, if_neg hy, if_pos hz]
    ring
  · have hnt : ¬tip F (P.G.v (P.Xrow i j)) := by
      rw [Xtip P.G (P.row_level i j) hb]
      simp only [firstZero,Xrow]
      omega
    rw [Q.vanishes _ hnt]
    unfold Sweep.forcing
    rw [if_neg hx,if_neg hy,if_neg hz]
    ring

/- Row equations with zero extension work for both a forced equation and
   a homogeneous parent mode. -/
def rowsAt (q : Site → ℝ) (i j : ℤ) : ℝ := q (P.G.v (P.Yrow i j))

theorem outside (q : Site → ℝ) (hq : ∀ v, v ∉ (benzenoid F).verts → q v = 0)
    (i j : ℤ) (h : ¬fits P.G.m (P.Yrow i j)) : P.rowsAt q i j = 0 :=
  hq _ (fun hv => h (fits_of_mem P.G hv))

theorem ends (q : Site → ℝ) (hq : ∀ v, v ∉ (benzenoid F).verts → q v = 0) :
    (∀ j, P.rowsAt q (-1) j = 0) ∧
    (∀ t, t < 0 ∨ (a:ℤ) ≤ t → P.rowsAt q ((↑(b+c+D : ℕ):ℤ)-1) t = 0) := by
  have h := P.facts
  constructor
  · intro j
    apply P.outside q hq
    simp only [Yrow, fits]
    omega
  · intro t ht
    apply P.outside q hq
    simp only [Yrow, fits]
    omega

set_option maxHeartbeats 1800000 in
theorem rowValue (q : Site → ℝ) (hq : ∀ v, v ∉ (benzenoid F).verts → q v = 0)
    (i : ℕ) (j : ℤ) (hi : i < b+c+D)
    (hlo : (c:ℤ) ≤ i+j) (hhi : j < (c:ℤ)+a+D) (r : ℝ)
    (hin : fits P.G.m (P.Xrow i j) →
      (∑ w ∈ neighbors (benzenoid F) (P.G.v (P.Xrow i j)), q w) = r)
    (hout : ¬fits P.G.m (P.Xrow i j) → r = 0) :
    P.rowsAt q ((i:ℤ)-1) j + (P.rowsAt q i j + P.rowsAt q i (j-1)) = r := by
  have h := P.facts
  by_cases hb : fits P.G.m (P.Xrow i j)
  · have e := hin hb
    rw [neighborSum P.G q hq _ (P.row_level i j) hb] at e
    have e1 : P.Yrow ((i:ℤ)-1) j = ⟨(P.Xrow i j).x-1,(P.Xrow i j).y,(P.Xrow i j).z⟩ := by
      simp only [Yrow,Xrow,Site.mk.injEq,true_and,and_true]
      omega
    have e2 : P.Yrow i (j-1) = ⟨(P.Xrow i j).x,(P.Xrow i j).y-1,(P.Xrow i j).z⟩ := by
      simp only [Yrow,Xrow,Site.mk.injEq,true_and,and_true]
      omega
    have e3 : P.Yrow i j = ⟨(P.Xrow i j).x,(P.Xrow i j).y,(P.Xrow i j).z-1⟩ := by
      simp only [Yrow,Xrow,Site.mk.injEq,true_and,and_true]
      omega
    unfold rowsAt
    rw [e1, e2, e3, add_comm (q (P.G.v ⟨(P.Xrow i j).x,(P.Xrow i j).y,(P.Xrow i j).z-1⟩))]
    exact e
  · rw [hout hb]
    simp only [fits, Xrow] at hb
    have f1 : ¬fits P.G.m (P.Yrow ((i:ℤ)-1) j) := by
      intro hf; apply hb; simp only [fits, Yrow] at hf
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    have f2 : ¬fits P.G.m (P.Yrow i j) := by
      intro hf; apply hb; simp only [fits, Yrow] at hf
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    have f3 : ¬fits P.G.m (P.Yrow i (j-1)) := by
      intro hf; apply hb; simp only [fits, Yrow] at hf
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    rw [P.outside q hq _ _ f1, P.outside q hq _ _ f2, P.outside q hq _ _ f3, add_zero, add_zero]

theorem forced (i : ℕ) (hi : i < b+c+D) (j : ℤ)
    (hlo : (c:ℤ) ≤ i+j) (hhi : j < (c:ℤ)+a+D) :
    P.rowsAt Q.q ((i:ℤ)-1) j + (P.rowsAt Q.q i j + P.rowsAt Q.q i (j-1)) =
      P.anchor Q * Sweep.forcing a c (a+b+c+D-1) i j := by
  apply P.rowValue Q.q Q.support i j hi hlo hhi
  · intro hb
    rw [Q.equation _ (Xmem P.G (P.row_level i j) hb)]
    exact P.rowSign Q i j hi hlo hhi hb
  · intro hb
    have h := P.facts
    simp only [fits, Xrow] at hb
    unfold Sweep.forcing
    rw [if_neg (show i ≠ 0 by omega), if_neg (show j ≠ 0 by omega),
      if_neg (show j ≠ (↑(a+b+c+D-1 : ℕ):ℤ)-i by omega)]
    ring

theorem flatScores (T : Shape F a b c D) (U : Source F) : Slides.Flat a b c D := by
  obtain ⟨hl,hr⟩ := T.ends U.q U.support
  have calcAt (d : ℕ) (hd : d ≤ D) :=
    Sweep.result T.ha T.hb hd (T.anchor U) (T.rowsAt U.q) hl hr (T.forced U)
  intro i j hi hj
  exact mul_left_cancel₀ (T.anchor_ne U) ((calcAt i hi).symm.trans (calcAt j hj))

set_option maxHeartbeats 1000000 in
theorem zeroY (q : zeroSpace (benzenoid F)) (w : Site)
    (hw : level w = P.G.s-1) (hw' : fits P.G.m w) : q.val (P.G.v w) = 0 := by
  have hf := P.facts
  obtain ⟨hs,heq⟩ := space_iff.mp q.property
  have hz : ∀ i < b+c+D, ∀ j : ℤ, (c:ℤ) ≤ i+j → j < (c:ℤ)+a+D →
      P.rowsAt q.val ((i:ℤ)-1) j + (P.rowsAt q.val i j + P.rowsAt q.val i (j-1)) = 0 := by
    intro i hi j lo hi'
    exact P.rowValue q.val hs i j hi lo hi' 0
      (fun hb => heq _ (Xmem P.G (P.row_level i j) hb)) (fun _ => rfl)
  obtain ⟨hl,hr⟩ := P.ends q.val hs
  have last := Homogeneous.lastZero P.ha P.hb (D := D) (P.rowsAt q.val) hl hr hz
  have hb : ∀ i < b+c+D, ∀ j : ℤ, P.rowsAt q.val i j = 0 →
      P.rowsAt q.val i (j-1) = 0 → P.rowsAt q.val ((i:ℤ)-1) j = 0 := by
    intro i hi j h₁ h₂
    by_cases hy : (c:ℤ) ≤ i+j ∧ j < (c:ℤ)+a+D
    · have e := hz i hi j hy.1 hy.2
      rw [h₁, h₂, add_zero, add_zero] at e
      exact e
    · apply P.outside q.val hs
      simp only [fits, Yrow]
      omega
  unfold level at hw
  unfold fits at hw'
  have he := Homogeneous.back (R := b+c+D) (P.rowsAt q.val) last hb
    w.x.toNat (by omega) w.y
  have he' : P.Yrow w.x.toNat w.y = w := by
    apply site_ext <;> simp only [Yrow] <;> omega
  unfold rowsAt at he
  rw [he'] at he
  exact he

def reflected (T : Shape F a b c 0) : Shape F a b c 0 where
  G := T.G.flip
  ha := T.ha
  hb := T.hb
  hc := T.hc
  lev := by
    change level T.G.m - T.G.s + 1 = _
    have h := T.facts
    unfold level
    omega
  mx := T.mx
  my := T.my
  mz := T.mz

set_option maxHeartbeats 900000 in
theorem balanced (T : Shape F a b c 0) (q : zeroSpace (benzenoid F)) : q = 0 := by
  apply Subtype.ext
  funext v
  change q.val v = 0
  by_cases h : v ∈ (benzenoid F).verts
  · obtain ⟨w,rfl⟩ := T.G.v.surjective v
    have hb := fits_of_mem T.G h
    change T.G.v w ∈ F.biUnion corners at h
    obtain ⟨p,hp,hc⟩ := mem_biUnion.mp h
    have hv := corner_level (T.G.valid p hp) hc
    have hcol := T.G.color
    by_cases hy : level (T.G.v w) = 1 - T.G.col
    · exact T.zeroY q w ((T.G.Y w).mp hy) hb
    · have hx := (T.G.X w).mp (show level (T.G.v w) = T.G.col by omega)
      have hr : level (mirror T.G.m w) = T.reflected.G.s - 1 := by
        change level (mirror T.G.m w) = (level T.G.m - T.G.s + 1) - 1
        simp only [mirror, Equiv.coe_fn_mk, level] at hx ⊢
        omega
      rw [← reverse_v T.G w]
      exact T.reflected.zeroY q _ hr (reverse_box hb)
  · exact (space_iff.mp q.property).1 _ h

end Geo.Shape

namespace Perimeter

variable {F : Finset Site} {h : ℕ} {H : Fin (h+2) → Site}

theorem finiteSpace {U : Type} (G : Graph U) : FiniteDimensional ℝ (zeroSpace G) := by
  classical
  let f : (zeroSpace G) →ₗ[ℝ] (↥(G.verts) → ℝ) :=
    { toFun := fun q v => q.val v.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  apply FiniteDimensional.of_injective f
  intro q r e
  apply Subtype.ext
  funext v
  by_cases hv : v ∈ G.verts
  · exact congrFun e ⟨v,hv⟩
  · rw [(space_iff.mp q.property).1 _ hv, (space_iff.mp r.property).1 _ hv]

theorem rotate_ne (i : Fin (h+2)) : finRotate (h+2) i ≠ i := by
  apply Equiv.Perm.mem_support.mp
  rw [support_finRotate]
  exact mem_univ _

theorem rotate_back_ne (i : Fin (h+2)) : i ≠ (finRotate (h+2)).symm i := by
  intro he
  apply rotate_ne i
  exact (congrArg (finRotate (h+2)) he).trans ((finRotate (h+2)).apply_symm_apply i)

theorem memH (ord : cyclicTips F H) (i : Fin (h+2)) : H i ∈ (benzenoid F).verts :=
  Geo.tip_mem ((ord.2.1 _).mpr ⟨i,rfl⟩)

theorem atOuter (F : Finset Site) (H : Fin (h+2) → Site) (i : Fin (h+2)) :
    neighbors (altan F H) (outer i) = {spoke i, spoke (finRotate _ i)} := by
  classical
  ext u
  rcases u with v | (j | j) <;>
    simp [mem_neighbors,altan,outer,spoke,altBond]

theorem atSpoke (ord : cyclicTips F H) (i : Fin (h+2)) :
    neighbors (altan F H) (spoke i) =
      {original (H i), outer i, outer ((finRotate _).symm i)} := by
  classical
  ext u
  rcases u with v | (j | j)
  · simp only [mem_neighbors,altan,spoke,outer,original,inl_mem_disjSum,altBond,
      mem_insert,mem_singleton,Sum.inl.injEq,Sum.inl_ne_inr,or_false]
    constructor
    · exact fun hv => hv.2.symm
    · rintro rfl
      exact ⟨memH ord i,rfl⟩
  · simp [mem_neighbors,altan,spoke,outer,original,altBond]
  · have hr : i=finRotate (h+2) j ↔ j=(finRotate (h+2)).symm i := by
      constructor
      · rintro rfl
        exact ((finRotate (h+2)).symm_apply_apply j).symm
      · rintro rfl
        exact ((finRotate (h+2)).apply_symm_apply i).symm
    simp only [mem_neighbors,altan,spoke,outer,original,inr_mem_disjSum,mem_univ,
      altBond,mem_insert,mem_singleton,Sum.inr.injEq,Sum.inr_ne_inl,false_or,true_and]
    rw [hr, show i=j ↔ j=i from eq_comm]

def old {n : ℕ} (m : AltSite n → ℝ) (v : Site) : ℝ := m (original v)
def signal (H : Fin (h+2) → Site) (m : AltSite (h+2) → ℝ) (v : Site) : ℝ :=
  -(∑ i, if H i = v then m (spoke i) else 0)

set_option maxHeartbeats 900000 in
theorem oldSum (F : Finset Site) (H : Fin (h+2) → Site) (m : AltSite (h+2) → ℝ) (v : Site) :
    (∑ w ∈ neighbors (altan F H) (original v), m w) =
      (∑ w ∈ neighbors (benzenoid F) v, old m w) - signal H m v := by
  classical
  have hn : neighbors (altan F H) (original v) =
      (neighbors (benzenoid F) v).disjSum
        ((univ.filter (fun i => H i = v)).disjSum (∅ : Finset (Fin (h+2)))) := by
    ext w
    rcases w with w | (i | i) <;> simp [mem_neighbors, altan, original, altBond, benzenoid]
  rw [hn, sum_disjSum, sum_disjSum, sum_empty, add_zero,
    sum_filter (fun i => H i = v), signal, sub_neg_eq_add] <;> rfl

theorem signalAt (ord : cyclicTips F H) (m : AltSite (h+2) → ℝ) (i : Fin (h+2)) :
    signal H m (H i) = -m (spoke i) := by
  unfold signal
  rw [sum_eq_single_of_mem i (mem_univ i), if_pos rfl]
  intro j _ hne
  exact if_neg (fun e => hne (ord.1 e))

theorem silent (ord : cyclicTips F H) (m : AltSite (h+2) → ℝ) (v : Site)
    (hv : ¬tip F v) : signal H m v=0 := by
  unfold signal
  have hh (i : Fin (h+2)) : H i ≠ v := fun e => hv ((ord.2.1 v).mpr ⟨i,e⟩)
  simp [hh]

variable {m : AltSite (h+2) → ℝ}

theorem xEq (hm : m ∈ zeroSpace (altan F H)) (i : Fin (h+2)) :
    m (spoke i) + m (spoke (finRotate _ i)) = 0 := by
  have h' := (space_iff.mp hm).2 (outer i) (by simp [outer,altan])
  have hne : spoke i ∉ ({spoke (finRotate _ i)} : Finset (AltSite (h+2))) := by
    simp only [mem_singleton,spoke,Sum.inr.injEq,Sum.inl.injEq]
    exact (rotate_ne i).symm
  rw [atOuter, sum_insert hne, sum_singleton] at h'
  exact h'

theorem spokeEq (ord : cyclicTips F H) (hm : m ∈ zeroSpace (altan F H)) (i : Fin (h+2)) :
    old m (H i) + (m (outer i) + m (outer ((finRotate _).symm i)))=0 := by
  have e := (space_iff.mp hm).2 (spoke i) (by simp [spoke,altan])
  have h1 : original (H i) ∉ ({outer i,outer ((finRotate _).symm i)} : Finset (AltSite (h+2))) :=
    by simp [original,outer]
  have h2 : outer i ∉ ({outer ((finRotate _).symm i)} : Finset (AltSite (h+2))) := by
    simp only [mem_singleton,outer,Sum.inr.injEq]
    exact rotate_back_ne i
  rw [atSpoke ord, sum_insert h1, sum_insert h2, sum_singleton] at e
  exact e

theorem supported (hm : m ∈ zeroSpace (altan F H)) (v : Site)
    (hv : v ∉ (benzenoid F).verts) : old m v=0 :=
  (space_iff.mp hm).1 (original v) (by simpa [original,altan] using hv)

theorem originalEq (hm : m ∈ zeroSpace (altan F H)) (v : Site)
    (hv : v ∈ (benzenoid F).verts) :
    (∑ w ∈ neighbors (benzenoid F) v, old m w) = signal H m v := by
  have he := (space_iff.mp hm).2 (original v) (by simpa [original,altan] using hv)
  rw [oldSum, sub_eq_zero] at he
  exact he

theorem signalSigns (ord : cyclicTips F H) (hm : m ∈ zeroSpace (altan F H)) (v w : Site)
    (hv : tip F v) (hw : tip F w) (hvw : consecutive F v w) :
    signal H m v + signal H m w = 0 := by
  obtain ⟨i,rfl⟩ := (ord.2.1 v).mp hv
  obtain ⟨j,rfl⟩ := (ord.2.1 w).mp hw
  rw [signalAt ord, signalAt ord]
  rcases (ord.2.2 i j).mp hvw with h | h
  · subst j
    linarith only [xEq hm i]
  · subst i
    linarith only [xEq hm j]

theorem direct (ord : cyclicTips F H) (hm : m ∈ zeroSpace (altan F H))
    (i : Fin (h+2)) (hi : m (spoke i) ≠ 0) : Nonempty (Source F) := by
  have step (j : Fin (h+2)) : m (spoke j)=0 ↔ m (spoke (finRotate _ j))=0 := by
    have he := xEq hm j
    constructor <;> intro h' <;> linarith only [he,h']
  have active (v : Site) (hv : tip F v) : signal H m v ≠ 0 := by
    obtain ⟨j,rfl⟩ := (ord.2.1 v).mp hv
    rw [signalAt ord, neg_ne_zero]
    intro hj
    have all := Geo.around (n := h+1) (fun t => m (spoke t)=0) step
    exact hi ((all i).mpr ((all j).mp hj))
  exact ⟨⟨old m, signal H m, supported hm, originalEq hm, silent ord m, active,
    signalSigns ord hm⟩⟩

def NoSpokes (F : Finset Site) (H : Fin (h+2) → Site) : Prop :=
  ∀ m ∈ zeroSpace (altan F H), ∀ i : Fin (h+2), m (spoke i) = 0

theorem restrictMode (h0 : NoSpokes F H)
    (hm : m ∈ zeroSpace (altan F H)) : old m ∈ zeroSpace (benzenoid F) := by
  apply space_iff.mpr
  refine ⟨supported hm, ?_⟩
  intro v hv
  rw [originalEq hm v hv]
  simp [signal, h0 m hm]

def contraction (h0 : NoSpokes F H) :
    (zeroSpace (altan F H)) →ₗ[ℝ] ((zeroSpace (benzenoid F)) × ℝ) where
  toFun z := (⟨old z.val, restrictMode h0 z.property⟩, z.val (outer 0))
  map_add' := by
    intro u v
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · rfl
  map_smul' := by
    intro c u
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · rfl

set_option maxHeartbeats 900000 in
theorem contraction_injective (ord : cyclicTips F H) (h0 : NoSpokes F H) :
    Function.Injective (contraction h0) := by
  intro p q he
  have hx (i : Fin (h+2)) : p.val (spoke i) = q.val (spoke i) :=
    (h0 p.val p.property i).trans (h0 q.val q.property i).symm
  have hold : old p.val = old q.val := congrArg (fun z : (zeroSpace (benzenoid F)) × ℝ => z.1.val) he
  have hy0 : p.val (outer 0) = q.val (outer 0) := congrArg Prod.snd he
  have hy (i : Fin (h+2)) :
      p.val (outer i)=q.val (outer i) ↔
        p.val (outer (finRotate _ i)) = q.val (outer (finRotate _ i)) := by
    have ep := spokeEq ord p.property (finRotate _ i)
    have eq := spokeEq ord q.property (finRotate _ i)
    rw [Equiv.symm_apply_apply, hold] at ep
    rw [Equiv.symm_apply_apply] at eq
    constructor <;> intro h' <;> linarith only [ep,eq,h']
  apply Subtype.ext
  funext v
  rcases v with w | (j | j)
  · exact congrFun hold w
  · exact hx j
  · exact (Geo.around (n := h+1) (fun i => p.val (outer i) = q.val (outer i)) hy j).mpr hy0

/- Linear functionals on the ambient function space. Only the family
   of rows has to be finite. Evaluating a row on a point mass exchanges
   the two vertices because the graph is undirected. -/
def point (v : Site) (w : Site) : ℝ := if w = v then 1 else 0

def rowForm (F : Finset Site) (v : {w // w ∈ (benzenoid F).verts}) : (Site → ℝ) →ₗ[ℝ] ℝ where
  toFun q := ∑ w ∈ neighbors (benzenoid F) v.val, q w
  map_add' := by
    intro q r
    simp only [Pi.add_apply, sum_add_distrib]
  map_smul' := by
    intro a q
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]

def traceForm (H : Fin (h+2) → Site) (t : Fin (h+2) → ℝ) : (Site → ℝ) →ₗ[ℝ] ℝ where
  toFun q := ∑ i, t i * q (H i)
  map_add' := by
    intro q r
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' := by
    intro a q
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm (t i) a (q (H i))

def Realized (F : Finset Site) (K : (Site → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∃ q : Site → ℝ, (∀ v, v ∉ (benzenoid F).verts → q v = 0) ∧
    ∀ v ∈ (benzenoid F).verts, (∑ w ∈ neighbors (benzenoid F) v, q w) = K (point v)

theorem row_realized (u : {w // w ∈ (benzenoid F).verts}) : Realized F (rowForm F u) := by
  classical
  refine ⟨point u.val, ?_, ?_⟩
  · intro v hv
    have hne : v ≠ u.val := by
      rintro rfl
      exact hv u.property
    exact if_neg hne
  · intro v hv
    have hh : u.val ∈ neighbors (benzenoid F) v ↔ v ∈ neighbors (benzenoid F) u.val := by
      constructor
      · intro hu
        exact neighbor_iff.mpr ⟨hv, Geo.bond_symm (neighbor_iff.mp hu).2⟩
      · intro hu
        exact neighbor_iff.mpr ⟨u.property, Geo.bond_symm (neighbor_iff.mp hu).2⟩
    change (∑ w ∈ neighbors (benzenoid F) v, point u.val w) =
      ∑ w ∈ neighbors (benzenoid F) u.val, point v w
    unfold point
    rw [sum_ite_eq', sum_ite_eq']
    by_cases hx : u.val ∈ neighbors (benzenoid F) v
    · rw [if_pos hx, if_pos (hh.mp hx)]
    · rw [if_neg hx, if_neg (fun hy => hx (hh.mpr hy))]

set_option maxHeartbeats 1000000 in
theorem solveRows (K : (Site → ℝ) →ₗ[ℝ] ℝ)
    (hk : (⨅ v, LinearMap.ker (rowForm F v)) ≤ LinearMap.ker K) : Realized F K := by
  classical
  have hs : K ∈ Submodule.span ℝ (Set.range (rowForm F)) :=
    mem_span_of_iInf_ker_le_ker hk
  refine Submodule.span_induction (p := fun L _ => Realized F L) ?_ ?_ ?_ ?_ hs
  · rintro _ ⟨v,rfl⟩
    exact row_realized v
  · refine ⟨0, fun _ _ => rfl, ?_⟩
    intro v _
    simp
  · rintro L M _ _ ⟨q,hq,eq⟩ ⟨p,hp,ep⟩
    refine ⟨q+p, ?_, ?_⟩
    · intro v hv
      simp only [Pi.add_apply, hq v hv, hp v hv, add_zero]
    · intro v hv
      simp only [Pi.add_apply, sum_add_distrib, eq v hv, ep v hv, LinearMap.add_apply]
  · rintro a L _ ⟨q,hq,eq⟩
    refine ⟨a • q, ?_, ?_⟩
    · intro v hv
      simp only [Pi.smul_apply, hq v hv, smul_zero]
    · intro v hv
      simp only [Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul, ← mul_sum, eq v hv]

theorem trace_realized (ord : cyclicTips F H) (t : Fin (h+2) → ℝ)
    (hk : ∀ p : zeroSpace (benzenoid F), (∑ i, t i * p.val (H i)) = 0) :
    Realized F (traceForm H t) := by
  classical
  apply solveRows
  intro p hp
  have hr (v : Site) (hv : v ∈ (benzenoid F).verts) :
      (∑ w ∈ neighbors (benzenoid F) v, p w) = 0 :=
    LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hp ⟨v,hv⟩)
  let q : Site → ℝ := fun v => if v ∈ (benzenoid F).verts then p v else 0
  have hq : q ∈ zeroSpace (benzenoid F) := by
    apply space_iff.mpr
    refine ⟨fun v hv => if_neg hv, ?_⟩
    intro v hv
    rw [← hr v hv]
    refine sum_congr rfl ?_
    intro w hw
    exact if_pos (neighbor_iff.mp hw).1
  apply LinearMap.mem_ker.mpr
  change (∑ i, t i * p (H i)) = 0
  rw [← hk ⟨q,hq⟩]
  refine sum_congr rfl ?_
  intro i _
  change t i * p (H i) = t i * q (H i)
  rw [show q (H i) = p (H i) from if_pos (memH ord i)]

theorem traceAt (ord : cyclicTips F H) (t : Fin (h+2) → ℝ) (i : Fin (h+2)) :
    traceForm H t (point (H i)) = t i := by
  change (∑ j, t j * point (H i) (H j)) = t i
  unfold point
  rw [sum_eq_single_of_mem i (mem_univ _), if_pos rfl, mul_one]
  intro j _ hne
  rw [if_neg (show H j ≠ H i from fun he => hne (ord.1 he)), mul_zero]

theorem fromTrace (ord : cyclicTips F H) (t : Fin (h+2) → ℝ) (ht : t 0 = 1)
    (hs : ∀ i, t i + t (finRotate _ i) = 0)
    (hk : ∀ p : zeroSpace (benzenoid F), (∑ i, t i * p.val (H i)) = 0) :
    Nonempty (Source F) := by
  obtain ⟨q,hq,eq⟩ := trace_realized ord t hk
  refine ⟨⟨q, fun v => traceForm H t (point v), hq, eq, ?_, ?_, ?_⟩⟩
  · intro v hv
    change (∑ i, t i * point v (H i)) = 0
    refine sum_eq_zero ?_
    intro i _
    have he : H i ≠ v := fun e => hv ((ord.2.1 _).mpr ⟨i,e⟩)
    rw [point, if_neg he, mul_zero]
  · intro v hv
    obtain ⟨i,rfl⟩ := (ord.2.1 _).mp hv
    rw [traceAt ord]
    have step (j : Fin (h+2)) : t j = 0 ↔ t (finRotate _ j) = 0 := by
      constructor <;> intro hj <;> linarith only [hj, hs j]
    intro hi
    have hz := (Geo.around (n := h+1) (fun j => t j = 0) step i).mp hi
    linarith only [hz, ht]
  · intro v w hv hw hcon
    obtain ⟨i,rfl⟩ := (ord.2.1 _).mp hv
    obtain ⟨j,rfl⟩ := (ord.2.1 _).mp hw
    rw [traceAt ord, traceAt ord]
    rcases (ord.2.2 i j).mp hcon with he | he
    · subst j
      exact hs i
    · subst i
      rw [add_comm]
      exact hs j

set_option maxHeartbeats 1000000 in
theorem fromSurjection (ord : cyclicTips F H) (h0 : NoSpokes F H)
    (onto : Function.Surjective (contraction h0)) : Nonempty (Source F) := by
  let r := finRotate (h+2)
  obtain ⟨z,hz⟩ := onto (0,1)
  let t := fun i : Fin (h+2) => z.val (outer i)
  have h1 : t 0 = 1 := congrArg Prod.snd hz
  have h2 : old z.val = 0 :=
    congrArg (fun p : (zeroSpace (benzenoid F)) × ℝ => p.1.val) hz
  have ht (i : Fin (h+2)) : t i + t (r i) = 0 := by
    have he := spokeEq ord z.property (r i)
    change old z.val (H (r i)) + (t (r i) + t (r.symm (r i))) = 0 at he
    rw [Equiv.symm_apply_apply, h2, Pi.zero_apply, zero_add, add_comm] at he
    exact he
  apply fromTrace ord t h1 ht
  intro p
  obtain ⟨s,hs⟩ := onto (p,0)
  have hp : old s.val = p.val :=
    congrArg (fun v : (zeroSpace (benzenoid F)) × ℝ => v.1.val) hs
  let y := fun i : Fin (h+2) => s.val (outer i)
  calc
    _ = ∑ i, t (r i) * p.val (H (r i)) :=
      (Equiv.sum_comp r (fun i => t i * p.val (H i))).symm
    _ = ∑ i, (t i * y i - t (r i) * y (r i)) := by
      refine sum_congr rfl ?_
      intro i _
      have hy := spokeEq ord s.property (r i)
      change old s.val (H (r i)) + (y (r i) + y (r.symm (r i))) = 0 at hy
      rw [Equiv.symm_apply_apply, hp] at hy
      linear_combination t (r i) * hy - y i * ht i
    _ = 0 := by
      rw [sum_sub_distrib, Equiv.sum_comp r (fun i => t i * y i), sub_self]

theorem source_of_gain (ord : cyclicTips F H)
    (gain : nullity (altan F H) = nullity (benzenoid F) + 1) : Nonempty (Source F) := by
  by_contra hn
  have h0 : NoSpokes F H := by
    intro z hz i
    by_contra hi
    exact hn (direct ord hz i hi)
  letI : FiniteDimensional ℝ (zeroSpace (benzenoid F)) := finiteSpace _
  letI : FiniteDimensional ℝ (zeroSpace (altan F H)) := finiteSpace _
  have hd : Module.finrank ℝ (zeroSpace (altan F H)) =
      Module.finrank ℝ ((zeroSpace (benzenoid F)) × ℝ) := by
    rw [Module.finrank_prod, Module.finrank_self]
    exact gain
  have onto : Function.Surjective (contraction h0) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp
      (contraction_injective ord h0)
  exact hn (fromSurjection ord h0 onto)

end Perimeter

namespace Geo

/- Charts identify the graph as well as the set of hexagons. -/
theorem chart_vertices {F : Finset Site} (G : Chart F) (u : Site) :
    G.v u ∈ (benzenoid F).verts ↔
      fits G.m u ∧ (level u = G.s ∨ level u = G.s-1) := by
  constructor
  · intro hv
    refine ⟨fits_of_mem G hv, ?_⟩
    change G.v u ∈ F.biUnion corners at hv
    obtain ⟨p,hp,hu⟩ := mem_biUnion.mp hv
    have hl := corner_level (G.valid p hp) hu
    have hc := G.color
    rw [← G.X u, ← G.Y u]
    omega
  · rintro ⟨hb,h | h⟩
    · exact Xmem G h hb
    · exact Ymem G h hb

set_option maxHeartbeats 900000 in
theorem sendBond {F F' : Finset Site} (G : Chart F) (J : Chart F')
    (hm : G.m = J.m) (hs : G.s = J.s) (u w : Site)
    (h : bond F (G.v u) (G.v w)) : bond F' (J.v u) (J.v w) := by
  obtain ⟨hl,p,hp,hu,hw⟩ := h
  have fu : fits J.m u := by
    rw [← hm]
    apply fits_of_mem G
    change G.v u ∈ F.biUnion corners
    exact mem_biUnion.mpr ⟨p,hp,hu⟩
  have fw : fits J.m w := by
    rw [← hm]
    apply fits_of_mem G
    change G.v w ∈ F.biUnion corners
    exact mem_biUnion.mpr ⟨p,hp,hw⟩
  have layers : (level u = G.s ∧ level w = G.s-1) ∨
      (level w = G.s ∧ level u = G.s-1) := by
    have hc := G.color
    have hpair := lattice_levels hl
    rw [← G.X u, ← G.Y w, ← G.X w, ← G.Y u]
    omega
  rcases layers with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact XYbond J (hx.trans hs) fu fw ((G.edge u w hx hy).mp hl)
  · exact bond_symm (XYbond J (hx.trans hs) fw fu ((G.edge w u hx hy).mp (chain_symm hl)))

theorem chart_iso {F F' : Finset Site} (G : Chart F) (J : Chart F')
    (hm : G.m = J.m) (hs : G.s = J.s) :
    GraphIso (benzenoid F) (benzenoid F') := by
  let e := G.v.symm.trans J.v
  have he (u : Site) : e (G.v u) = J.v u := by
    simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]
  have keep (u : Site) : u ∈ (benzenoid F).verts ↔ e u ∈ (benzenoid F').verts := by
    obtain ⟨v,rfl⟩ := G.v.surjective u
    rw [he, chart_vertices, chart_vertices, hm, hs]
  have edges (u w : Site) : bond F u w ↔ bond F' (e u) (e w) := by
    obtain ⟨v,rfl⟩ := G.v.surjective u
    obtain ⟨z,rfl⟩ := G.v.surjective w
    rw [he, he]
    exact ⟨sendBond G J hm hs v z, sendBond J G hm.symm hs.symm v z⟩
  refine ⟨Equiv.subtypeEquiv (p := fun v : Site => v ∈ (benzenoid F).verts)
    (q := fun w : Site => w ∈ (benzenoid F').verts) e keep, ?_⟩
  intro u v
  change bond F u.val v.val ↔ bond F' (e u.val) (e v.val)
  exact edges u.val v.val

theorem triangular_mem (k : ℕ) (f : Site) :
    f ∈ triangularFaces k ↔ level f = 2 ∧
      (1-(k:ℤ) ≤ f.x ∧ f.x ≤ (k:ℤ)+1) ∧ (1-(k:ℤ) ≤ f.y ∧ f.y ≤ (k:ℤ)+1) ∧
        (1-(k:ℤ) ≤ f.z ∧ f.z ≤ (k:ℤ)+1) := by
  unfold triangularFaces
  simp only [mem_filter, mem_image, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨⟨x,y,z⟩,h,rfl⟩,he⟩
    exact ⟨he,h⟩
  · rintro ⟨he,hb⟩
    exact ⟨⟨(f.x,f.y,f.z),hb,rfl⟩,he⟩

def shift (k : ℕ) : Site ≃ Site := translate ⟨-(k:ℤ),-(k:ℤ),-(k:ℤ)⟩

theorem shift_level (k : ℕ) (u : Site) : level (shift k u) = level u - 3*(k:ℤ) := by
  simp only [shift, translate, Equiv.coe_fn_mk, level]
  omega

set_option maxHeartbeats 900000 in
def triangleChart (k : ℕ) (hk : 1 ≤ k) : Chart (triangularFaces k) where
  valid := fun p hp => ((triangular_mem k p).mp hp).1
  m := ⟨2*(k:ℤ)+1, 2*(k:ℤ)+1, 2*(k:ℤ)+1⟩
  s := 3*(k:ℤ)+1
  low := by simp only [small]; omega
  high := by simp only [wide]; omega
  col := 1
  color := Or.inl rfl
  v := shift k
  f := shift k
  X := by
    intro u
    rw [shift_level]
    omega
  Y := by
    intro u
    rw [shift_level]
    omega
  region := by
    intro p
    rw [triangular_mem, shift_level]
    simp only [inner, shift, translate, Equiv.coe_fn_mk]
    omega
  incident := by
    intro u p
    simp only [under, shift, translate, Equiv.coe_fn_mk]
    omega
  edge := by
    intro u w hu hw
    have hu' : level (shift k u) = 1 := by rw [shift_level]; omega
    have hw' : level (shift k w) = 0 := by rw [shift_level]; omega
    rw [lattice, down_iff (show level (shift k w) = level (shift k u)-1 by omega),
      down_iff (show level w = level u-1 by omega), hu', hw']
    simp only [shift, translate, Equiv.coe_fn_mk, zero_ne_one, one_ne_zero, true_and, false_and, or_false]
    constructor <;> intro h' <;> exact ⟨by omega, by omega, by omega⟩

end Geo

theorem result : ∀ (F : Finset Site) (h : ℕ) (H : Fin (h + 2) → Site),
    isBenzenoid F → isConvex F → cyclicTips F H →
    1 ≤ nullity (benzenoid F) →
    nullity (altan F H) = nullity (benzenoid F) + 1 →
    ∃ k : ℕ, 1 ≤ k ∧ GraphIso (benzenoid F) (benzenoid (triangularFaces k)) := by
  intro F h H hF hc ord singular gain
  obtain ⟨a,b,c,D,⟨P⟩⟩ := Geo.classify hF hc
  have hd : 0 < D := by
    by_contra hn
    have he : D = 0 := by omega
    subst D
    letI : FiniteDimensional ℝ (zeroSpace (benzenoid F)) := Perimeter.finiteSpace _
    have hpos : 0 < Module.finrank ℝ (zeroSpace (benzenoid F)) := singular
    obtain ⟨q,hq⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    exact hq (Geo.Shape.balanced P q)
  obtain ⟨Q⟩ := Perimeter.source_of_gain ord gain
  obtain ⟨hD,hb,hc'⟩ := Slides.classify P.ha P.hb P.hc hd
    (P.flatScores Q) (P.rot.flatScores Q) (P.rot.rot.flatScores Q)
  have hp := P.facts
  refine ⟨a,P.ha,Geo.chart_iso P.G (Geo.triangleChart a P.ha) ?_ ?_⟩
  · change P.G.m = ⟨2*(a:ℤ)+1,2*(a:ℤ)+1,2*(a:ℤ)+1⟩
    apply Geo.site_ext <;> dsimp only <;> omega
  · change P.G.s = 3*(a:ℤ)+1
    omega

end

end AltanTriProof

theorem OMA.solution : type_of% @OMA.S_singular_convex_benzenoids_altan_triangular_family.main :=
  AltanTriProof.result
