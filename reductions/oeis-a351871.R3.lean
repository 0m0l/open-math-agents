import OMAStatements.S_oeis_a351871
import Mathlib

/-!
# A351871 R3. An explicit cycle bound and finite weight certificates

For positive inputs write g = gcd(a,b), q = (a+b)/g and d = min(g,q).
Then d times the next term equals a+b+d², and d² ≤ a+b.

The height proof adapts the simultaneous rounding argument of desk note
#2455335. Use 8d boxes only at selected outputs. Adding one index squares
the previous box count up to a constant. The remaining outputs round to
zero. This gives max X ≤ 256^(3·2^p) for every positive cycle of period p.

In the other branch we use the smaller factor in the weight condition
motivated by note #2449480. No condition on the frequency of large gcds is
needed. The certificates can be chosen independently on finite prefixes.

Source: https://oeis.org/A351871
-/

-- uses note #2455335
-- uses note #2449480
namespace OMA.R_oeis_a351871_R3
open OMA.S_oeis_a351871


open Finset

/-- Select the indices at which a rounding grid is needed. The number of
boxes grows by at most a constant times its square at each insertion. -/
theorem grids (p : ℕ) (d : ℕ → ℕ) (hd : ∀ i, 0 < d i) :
    ∃ S : Finset ℕ, ∃ K : ℕ, K = ∏ i ∈ S, (8 * d i) ∧
      0 < K ∧ 256 * K ≤ 256 ^ (2 ^ p) ∧
      (∀ i ∈ S, d i ≤ K) ∧ (∀ i < p, i ∉ S → 32 * K < d i) := by
  let f := fun i => 8 * d i
  let A := (range p).powerset.filter (fun s => 256 * (∏ i ∈ s, f i) ≤ 256 ^ (2 ^ s.card))
  have ne : A.Nonempty := ⟨∅, by simp [A]⟩
  obtain ⟨S, hS, hmax⟩ := exists_max_image A card ne
  obtain ⟨hs, he⟩ := mem_filter.mp hS
  have sub := mem_powerset.mp hs
  have size : S.card ≤ p := by simpa using card_le_card sub
  let K := ∏ i ∈ S, f i
  have pos : 0 < K := prod_pos fun i _ => Nat.mul_pos (by decide) (hd i)
  refine ⟨S, K, rfl, pos, he.trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) size)), ?_, ?_⟩
  · intro i hi
    have hh : f i ≤ K := Nat.le_of_dvd pos (dvd_prod_of_mem f hi)
    unfold f at hh
    omega
  · intro i hi hn
    by_contra! h
    have mem : insert i S ∈ A := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (mem_range.mpr hi) sub), ?_⟩
      rw [prod_insert hn, card_insert_of_notMem hn, pow_succ 2, pow_mul]
      change 256 * (8 * d i * K) ≤ _
      calc
        _ ≤ 256 * (8 * (32 * K) * K) := by gcongr
        _ = (256 * K) ^ 2 := by ring
        _ ≤ _ := Nat.pow_le_pow_left he _
    have := hmax _ mem
    rw [card_insert_of_notMem hn] at this
    omega

/-- Simultaneous approximation with a different mesh for each output. -/
theorem boxes (X d : ℕ → ℕ) (hd : ∀ i, 0 < d i) (M : ℕ) (hM : 0 < M)
    (S : Finset ℕ) (K : ℕ) (hK : K = ∏ i ∈ S, (8 * d i)) :
    ∃ j l : ℕ, l < j ∧ j ≤ K ∧ ∀ i ∈ S,
      (j * X (i+2) % M) * (8 * d i) / M = (l * X (i+2) % M) * (8 * d i) / M := by
  let c : Fin (K+1) → ((i : ↥S) → Fin (8 * d i)) := fun j i =>
    ⟨(j.val * X (i.val+2) % M) * (8 * d i) / M, by
      rw [Nat.div_lt_iff_lt_mul hM, mul_comm (8 * d i) M]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ hM) (Nat.mul_pos (by decide) (hd i))⟩
  have hc : Fintype.card ((i : ↥S) → Fin (8 * d i)) < Fintype.card (Fin (K+1)) := by
    rw [Fintype.card_pi, Fintype.card_fin]
    simp only [Fintype.card_fin]
    change (∏ i ∈ S.attach, 8 * d i.val) < K+1
    rw [prod_attach S (fun i => 8 * d i), ← hK]
    omega
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt c hc
  suffices ∀ u v : Fin (K+1), v < u → c u = c v → ∀ i ∈ S,
      (u.val * X (i+2) % M) * (8 * d i) / M =
        (v.val * X (i+2) % M) * (8 * d i) / M by
    rcases lt_or_gt_of_ne hab with h|h
    · exact ⟨b,a,h,Nat.le_of_lt_succ b.isLt,this b a h he.symm⟩
    · exact ⟨a,b,h,Nat.le_of_lt_succ a.isLt,this a b h he⟩
  intro u v _ huv i hi
  exact congrArg Fin.val (congrFun huv ⟨i,hi⟩)

theorem same_box {u v M : ℕ} (hm : 0 < M) (h : u / M = v / M) : u < v + M := by
  have he := Nat.div_add_mod u M
  rw [h] at he
  have := Nat.div_add_mod v M
  have := Nat.mod_lt u hm
  omega

/-- Subtract the two rounded multiples. The sign of the error matters
only in one direction on inputs, and in the other on outputs. -/
theorem round_active {j l M d x : ℕ} (hl : l < j) (hm : 0 < M) (hd : 0 < d)
    (h : j*x % M * (8*d) / M = l*x % M * (8*d) / M) :
    let z := j*x/M - l*x/M
    8*M*d*z < 8*(j-l)*d*x + M ∧ 8*(j-l)*x < 8*M*z + M := by
  intro z
  have sub : M*z + j*x % M = (j-l)*x + l*x % M := by
    have le : l*x/M ≤ j*x/M := Nat.div_le_div_right (Nat.mul_le_mul_right _ hl.le)
    have ez : z + l*x/M = j*x/M := Nat.sub_add_cancel le
    linarith only [congrArg (M * ·) ez, congrArg (· * x) (Nat.sub_add_cancel hl.le),
      Nat.div_add_mod (j*x) M, Nat.div_add_mod (l*x) M]
  have e := congrArg (· * (8*d)) sub
  constructor
  · linarith only [e, same_box hm h.symm]
  · apply Nat.lt_of_mul_lt_mul_left (a := d)
    linarith only [e, same_box hm h, Nat.mul_le_mul_right M hd]

theorem round_inactive {j l M K d x : ℕ} (hj : j ≤ K) (hd : 32*K < d)
    (hx : d*x ≤ 4*M) (hp : 0 < x) :
    let z := j*x/M - l*x/M
    z = 0 ∧ 8*(j-l)*x < 8*M*z + M := by
  have small : 8*j*x < M := by
    linarith only [Nat.mul_lt_mul_of_pos_right hd hp, hx, Nat.mul_le_mul_right x hj]
  have h : j*x/M = 0 := Nat.div_eq_of_lt (by linarith only [small])
  simp only [h, Nat.zero_sub, mul_zero, zero_add]
  exact ⟨True.intro, lt_of_le_of_lt (by gcongr; exact Nat.sub_le j l) small⟩

theorem integral_ineq {r M d x y t u v w : ℕ} (hm : 0 < M)
    (he : d*t = x+y+d^2) (hs : 4*r*d^2 < M)
    (hu : 8*r*x < 8*M*u+M) (hv : 8*r*y < 8*M*v+M)
    (hw : 8*M*d*w < 8*r*d*t + M) : d*w ≤ u+v := by
  by_contra! h
  have h' : u+v+1 ≤ d*w := h
  linarith only [hm, hs, hu, hv, hw, congrArg (8*r * ·) he, Nat.mul_le_mul_left (8*M) h']

theorem shifted_cover {X : ℕ → ℕ} {p : ℕ} (hp : 0 < p) (per : Function.Periodic X p)
    (n : ℕ) : ∃ i < p, X n = X (i+2) := by
  let k := n+p+p-2
  refine ⟨k%p,Nat.mod_lt _ hp,?_⟩
  have eq := per.nsmul (k/p) (k%p+2)
  rw [smul_eq_mul, mul_comm (k/p), show k%p+2+p*(k/p) = n+p+p by
    have := Nat.mod_add_div k p
    have : k + 2 = n+p+p := by unfold k; omega
    omega, per, per] at eq
  exact eq

/-- A nonzero nonnegative integer subsolution would achieve a positive
maximum of Z(x)/x. The strict positive forcing precludes such a maximum. -/
theorem no_subsolution {X d Z : ℕ → ℕ} {p : ℕ} (hp : 0 < p)
    (pos : ∀ i, 0 < X i) (per : Function.Periodic X p)
    (e : ∀ i, d i * X (i+2) = X i + X (i+1) + d i ^ 2)
    (hd : ∀ i, 0 < d i) (nz : ∃ i, 0 < Z (X i))
    (sub : ∀ i < p, d i * Z (X (i+2)) ≤ Z (X i) + Z (X (i+1))) : False := by
  let R (x : ℕ) : ℚ := (Z x : ℚ) / x
  obtain ⟨i,hi,top⟩ := exists_max_image (range p) (fun k => R (X (k+2)))
    ⟨0,mem_range.mpr hp⟩
  have bound (n : ℕ) : Z (X n) * X (i+2) ≤ Z (X (i+2)) * X n := by
    obtain ⟨k,hk,h⟩ := shifted_cover hp per n
    have le : R (X n) ≤ R (X (i+2)) := by rw [h]; exact top k (mem_range.mpr hk)
    have h₁ : 0 < (X n : ℚ) := by exact_mod_cast pos n
    have h₂ : 0 < (X (i+2) : ℚ) := by exact_mod_cast pos (i+2)
    exact_mod_cast (div_le_div_iff₀ h₁ h₂).mp le
  obtain ⟨m,hm⟩ := nz
  have hpos : 0 < Z (X (i+2)) := Nat.pos_of_mul_pos_right
    ((Nat.mul_pos hm (pos (i+2))).trans_le (bound m))
  have more := Nat.mul_pos hpos (show 0 < d i ^ 2 from Nat.pow_pos (hd i))
  linarith only [more, bound i, bound (i+1), congrArg (Z (X (i+2)) * ·) (e i),
    Nat.mul_le_mul_right (X (i+2)) (sub i (mem_range.mp hi))]

/-- An explicit height bound for every positive cycle, independent of the
starting values and with no requirement that p be the least period. -/
theorem period_height {X d : ℕ → ℕ} {p : ℕ} (hp : 0 < p) (per : Function.Periodic X p)
    (pos : ∀ i, 0 < X i) (hd : ∀ i, 0 < d i)
    (e : ∀ i, d i * X (i+2) = X i + X (i+1) + d i ^ 2)
    (sq : ∀ i, d i ^ 2 ≤ X i + X (i+1)) :
    ∀ n, X n ≤ 256 ^ (2 ^ p * 3) := by
  obtain ⟨m,_,top⟩ := exists_max_image (range p) (fun k => X (k+2)) ⟨0,mem_range.mpr hp⟩
  let M := X (m+2)
  have hm : 0 < M := pos _
  have bound (n : ℕ) : X n ≤ M := by
    obtain ⟨i,hi,h⟩ := shifted_cover hp per n
    rw [h]
    exact top _ (mem_range.mpr hi)
  intro n
  apply (bound n).trans
  by_contra! big
  obtain ⟨S,K,hK,_,size,active,inactive⟩ := grids p d hd
  have large : 4*K^3 < M := by
    calc
      _ ≤ (256*K)^3 := by rw [mul_pow]; gcongr; norm_num
      _ ≤ (256^(2^p))^3 := Nat.pow_le_pow_left size _
      _ < M := by rw [← pow_mul]; exact big
  obtain ⟨j,l,hl,hj,matchBox⟩ := boxes X d hd M hm S K hK
  let Z (x : ℕ) := j*x/M - l*x/M
  have nonzero : 0 < Z (X (m+2)) := by
    change 0 < j*M/M - l*M/M
    rw [Nat.mul_div_cancel _ hm, Nat.mul_div_cancel _ hm]
    omega
  have zeroCase (i : ℕ) (hi : i < p) (hs : i ∉ S) :
      Z (X (i+2)) = 0 ∧ 8*(j-l)*X (i+2) < 8*M*Z (X (i+2)) + M := by
    have le : d i * X (i+2) ≤ 4*M := by
      linarith only [e i, sq i, bound i, bound (i+1)]
    exact round_inactive hj (inactive i hi hs) le (pos _)
  have lower (k : ℕ) : 8*(j-l)*X k < 8*M*Z (X k) + M := by
    obtain ⟨i,hi,h⟩ := shifted_cover hp per k
    rw [h]
    by_cases hs : i ∈ S
    · exact (round_active hl hm (hd i) (matchBox i hs)).2
    · exact (zeroCase i hi hs).2
  apply no_subsolution hp pos per e hd ⟨m+2,nonzero⟩
  intro i hi
  by_cases hs : i ∈ S
  · have small : 4*(j-l)*d i^2 < M := by
      have le : j-l ≤ K := (Nat.sub_le _ _).trans hj
      have di := active i hs
      calc
        _ ≤ 4*K*K^2 := by gcongr
        _ = 4*K^3 := by ring
        _ < M := large
    exact integral_ineq hm (e i) small (lower i) (lower (i+1))
      (round_active hl hm (hd i) (matchBox i hs)).1
  · rw [(zeroCase i hi hs).1, mul_zero]
    exact Nat.zero_le _

/-- A bounded supersolution with unit additive slack suffices. For large d,
use d² ≤ X+Y to absorb the entire additive term into the inputs instead. -/
theorem weight_bound {X d : ℕ → ℕ} {B : ℕ}
    (hd : ∀ i, 0 < d i)
    (e : ∀ i, d i * X (i+2) = X i + X (i+1) + d i ^ 2)
    (sq : ∀ i, d i ^ 2 ≤ X i + X (i+1))
    (hw : ∀ L : ℕ, ∃ w : ℕ → ℕ, ∀ i ≤ L, 0 < w i ∧ w i ≤ B ∧
      (i+2 ≤ L → w i + w (i+1) + d i ≤ d i * w (i+2))) :
    ∃ A, ∀ i, X i ≤ A := by
  let C := X 0 + X 1 + 4*B
  refine ⟨C*B, ?_⟩
  intro L
  obtain ⟨w,hw'⟩ := hw L
  have large (i : ℕ) (hi : i ≤ L) : C ≤ C*w i := Nat.le_mul_of_pos_right _ (hw' i hi).1
  have compare (i : ℕ) (hi : i ≤ L) : X i ≤ C*w i := by
    induction i using Nat.twoStepInduction with
    | zero => exact le_trans (by unfold C; omega) (large 0 hi)
    | one => exact le_trans (by unfold C; omega) (large 1 hi)
    | more i h k =>
      have wh := hw' i (by omega)
      have wk := hw' (i+1) (by omega)
      have hu := h (by omega)
      have hv := k (by omega)
      apply Nat.le_of_mul_le_mul_left _ (hd i)
      rw [e]
      by_cases small : d i ≤ C
      · linarith only [hu, hv, Nat.mul_le_mul_right (d i) small,
          Nat.mul_le_mul_left C (wh.2.2 hi)]
      · have ge : 4*B ≤ d i := by unfold C at small; omega
        linarith only [hu, hv, sq i, Nat.mul_le_mul_left C wh.2.1,
          Nat.mul_le_mul_left C wk.2.1, Nat.mul_le_mul_left C ge,
          Nat.mul_le_mul_left (d i) (large (i+2) hi)]
  exact (compare L le_rfl).trans (Nat.mul_le_mul_left C (hw' L le_rfl).2.1)

theorem factors {a b : ℕ} (ha : 0 < a) :
    let g := a.gcd b
    let q := (a+b)/g
    let d := min g q
    0 < d ∧ d * (g+q) = a+b+d^2 ∧ d^2 ≤ a+b := by
  intro g q d
  have eq : q * g = a+b :=
    Nat.div_mul_cancel (Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))
  have pos : 0 < q * g := by omega
  have hq := Nat.pos_of_mul_pos_right pos
  have hg := Nat.pos_of_mul_pos_left pos
  refine ⟨lt_min hg hq, ?_, ?_⟩
  · rcases le_total g q with h|h
    · rw [show d = g from min_eq_left h]; linarith only [eq]
    · rw [show d = q from min_eq_right h]; linarith only [eq]
  · rw [← eq, sq]
    exact Nat.mul_le_mul (min_le_right _ _) (min_le_left _ _)

theorem term_pos {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : ∀ n, 0 < term x y n := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => exact hx
  | one => exact hy
  | more i h _ =>
    exact Nat.add_pos_left (Nat.gcd_pos_of_pos_left (term x y (i+1)) h) _

theorem term_odd {x y : ℕ} (hx : Odd x) (hy : Odd y) : ∀ n, Odd (term x y n) := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => exact hx
  | one => exact hy
  | more i h k =>
    let a := term x y i
    let b := term x y (i+1)
    let g := a.gcd b
    have hg : Odd g := h.of_dvd_nat (Nat.gcd_dvd_left a b)
    have mul : (a+b)/g*g = a+b :=
      Nat.div_mul_cancel (Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))
    have ev : Even ((a+b)/g*g) := by rw [mul]; exact h.add_odd k
    exact hg.add_even ((Nat.even_mul.mp ev).resolve_right (by simpa using hg))

theorem trajectory {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    let X := term x y
    let d := fun i => min ((X i).gcd (X (i+1))) ((X i + X (i+1)) / (X i).gcd (X (i+1)))
    (∀ i, 0 < d i) ∧ (∀ i, d i * X (i+2) = X i + X (i+1) + d i ^ 2) ∧
    (∀ i, d i ^ 2 ≤ X i + X (i+1)) := by
  have f (i : ℕ) := factors (b := term x y (i+1)) (term_pos hx hy i)
  exact ⟨fun i => (f i).1,fun i => (f i).2.1,fun i => (f i).2.2⟩

theorem cycle_bound {x y p : ℕ} (hx : 0 < x) (hy : 0 < y) (hp : 0 < p)
    (per : Function.Periodic (term x y) p) : ∀ n, term x y n ≤ 256 ^ (2 ^ p * 3) := by
  obtain ⟨hd,e,s⟩ := trajectory hx hy
  exact period_height hp per (term_pos hx hy) hd e s

theorem rebase (x y i t : ℕ) :
    st (term x y i) (term x y (i+1)) t = st x y (i+t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change st (term x y i) (term x y (i+1)) (t+1) = st x y ((i+t)+1)
    simp only [st, ih]

theorem period_at {x y i p : ℕ} (h : st x y i = st x y (i+p)) :
    Function.Periodic (term (term x y i) (term x y (i+1))) p := by
  intro n
  unfold term
  change (st (term x y i) (term x y (i+1)) (n+p)).1 =
    (st (term x y i) (term x y (i+1)) n).1
  rw [rebase, rebase, show i+(n+p) = i+p+n by omega, ← rebase x y (i+p) n]
  change (st (st x y (i+p)).1 (st x y (i+p)).2 n).1 = _
  rw [← h]
  exact congrArg Prod.fst (rebase x y i n)

/-- Rotate any odd cycle to begin at a maximum. -/
theorem peak_return {X : ℕ → ℕ} {p : ℕ} (hp : 0 < p) (per : Function.Periodic X p) :
    ∃ i, X (i+1) ≤ X i := by
  obtain ⟨m,_,top⟩ := exists_max_image (range p) (fun k => X (k+2)) ⟨0,mem_range.mpr hp⟩
  obtain ⟨i,hi,h⟩ := shifted_cover hp per (m+2+1)
  exact ⟨m+2,h.trans_le (top i (mem_range.mpr hi))⟩

/-- At each positive period only a finite triangle of odd seeds needs testing. -/
def H1 : Prop := ∀ p : ℕ, 0 < p → ∀ x ≤ 256 ^ (2 ^ p * 3), ∀ y ≤ x,
  Odd x → Odd y → st x y p ≠ (x,y)

/-- Uniformly bounded positive integer weights on each finite prefix of the
smaller-factor word. Different prefixes may use unrelated weights. -/
def H2 : Prop := ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → ¬ (Odd x ∧ Odd y) →
  let X := term x y
  let d := fun i => min ((X i).gcd (X (i+1))) ((X i + X (i+1)) / (X i).gcd (X (i+1)))
  ∃ B : ℕ, ∀ L : ℕ, ∃ w : ℕ → ℕ, ∀ i ≤ L, 0 < w i ∧ w i ≤ B ∧
    (i+2 ≤ L → w i + w (i+1) + d i ≤ d i * w (i+2))

theorem exclude_return (test : H1) {x y i p : ℕ} (hx : 0 < x) (hy : 0 < y)
    (ox : Odd x) (oy : Odd y) (hp : 0 < p) (h : st x y i = st x y (i+p)) : False := by
  have per := period_at h
  have hb := cycle_bound (term_pos hx hy i) (term_pos hx hy (i+1)) hp per
  have ho := term_odd (term_odd ox oy i) (term_odd ox oy (i+1))
  obtain ⟨m,hm⟩ := peak_return hp per
  apply test p hp _ (hb m) _ hm (ho m) (ho (m+1))
  rw [rebase]
  apply Prod.ext
  · exact per m
  · have eq := per (m+1)
    rw [show m+1+p = m+p+1 by omega] at eq
    exact eq

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a351871.R1.lean (via LTS Wiki)
-- The following orbit dichotomy and its supporting lemmas come from R1.
theorem predecessor_bound (a b : ℕ) :
    4 * (a + b) ≤ (a.gcd b + (a + b) / a.gcd b) ^ 2 := by
  let g := a.gcd b
  let q := (a + b) / g
  have prod : q * g = a + b :=
    Nat.div_mul_cancel (Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))
  change 4 * (a + b) ≤ (g + q) ^ 2
  rw [← prod]
  have amgm (u v : ℕ) : 4 * (u * v) ≤ (v + u) ^ 2 := by
    rcases Nat.le_total u v with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      grind
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      grind
  exact amgm q g

private theorem step_bound (x y i : ℕ) :
    4 * ((st x y i).1 + (st x y i).2) ≤ (term x y (i + 2)) ^ 2 := by
  exact predecessor_bound (st x y i).1 (st x y i).2

private theorem uniform_time (m : ℕ) (P : ℕ → ℕ → Prop)
    (h : ∀ i < m, ∃ N, ∀ t ≥ N, P i t) :
    ∃ N, ∀ t ≥ N, ∀ i < m, P i t := by
  induction m with
  | zero => exact ⟨0, by omega⟩
  | succ m ih =>
    obtain ⟨N, prev⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨M, last⟩ := h m (by omega)
    refine ⟨max N M, ?_⟩
    intro t ht i hi
    by_cases e : i = m
    · subst i
      exact last t (by omega)
    · exact prev t (by omega) i (by omega)

private theorem period_of_repeat {x y i j : ℕ} (hij : i < j) (eq : st x y i = st x y j) :
    ∃ N P : ℕ, 0 < P ∧ ∀ n, N ≤ n → term x y (n + P) = term x y n := by
  have same (t : ℕ) : st x y (i + t) = st x y (j + t) := by
    induction t with
    | zero => exact eq
    | succ t ih =>
      change st x y ((i + t) + 1) = st x y ((j + t) + 1)
      simp only [st, ih]
  refine ⟨i, j - i, by omega, ?_⟩
  intro n hn
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  have shift : i + t + (j - i) = j + t := by omega
  exact shift ▸ congrArg Prod.fst (same t).symm

theorem escape_of_no_repeat (x y : ℕ)
    (inj : ∀ i j : ℕ, st x y i = st x y j → i = j) :
    ∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, B ≤ term x y n := by
  intro B
  have avoid (a b : ℕ) : ∃ K : ℕ, ∀ t ≥ K, st x y t ≠ (a, b) := by
    by_cases seen : ∃ j : ℕ, st x y j = (a, b)
    · obtain ⟨j, hj⟩ := seen
      refine ⟨j + 1, ?_⟩
      intro t ht he
      have eq := inj t j (he.trans hj.symm)
      omega
    · exact ⟨0, fun t _ he => seen ⟨t, he⟩⟩
  let m := B ^ 2 + 1
  obtain ⟨K, out⟩ := uniform_time m
    (fun a t => ∀ b < m, st x y t ≠ (a, b))
    (fun a _ => uniform_time m (fun b t => st x y t ≠ (a, b)) (fun b _ => avoid a b))
  refine ⟨K + 2, ?_⟩
  intro n hn
  let t := n - 2
  have after : K ≤ t := by dsimp [t]; omega
  have idx : t + 2 = n := by dsimp [t]; omega
  have bound := step_bound x y t
  rw [idx] at bound
  by_cases low : term x y n < B
  · have sq : (term x y n) ^ 2 ≤ B ^ 2 := by
      simpa only [Nat.pow_two] using Nat.mul_self_le_mul_self (Nat.le_of_lt low)
    have small₁ : (st x y t).1 < m := by dsimp [m]; omega
    have small₂ : (st x y t).2 < m := by dsimp [m]; omega
    exact False.elim (out t after _ small₁ _ small₂ rfl)
  · omega

/-- Every orbit tends to infinity or is eventually periodic. This holds
even when one or both initial terms are zero. -/
theorem orbit_dichotomy (x y : ℕ) :
    (∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, B ≤ term x y n) ∨
    (∃ N P : ℕ, 0 < P ∧ ∀ n, N ≤ n → term x y (n + P) = term x y n) := by
  by_cases repeated : ∃ i j : ℕ, i < j ∧ st x y i = st x y j
  · obtain ⟨i, j, lt, eq⟩ := repeated
    exact Or.inr (period_of_repeat lt eq)
  · have inj (i j : ℕ) (eq : st x y i = st x y j) : i = j := by
      by_cases lt : i < j
      · exact False.elim (repeated ⟨i, j, lt, eq⟩)
      by_cases gt : j < i
      · exact False.elim (repeated ⟨j, i, gt, eq.symm⟩)
      omega
    exact Or.inl (escape_of_no_repeat x y inj)

/-- A bounded subsequence already forces a genuine eventual period. -/
theorem cycle_of_bounded_visits (x y B : ℕ) (visits : ∀ N, ∃ n ≥ N, term x y n ≤ B) :
    ∃ N P : ℕ, 0 < P ∧ ∀ n, N ≤ n → term x y (n + P) = term x y n := by
  rcases orbit_dichotomy x y with escape | cycle
  · obtain ⟨N, above⟩ := escape (B + 1)
    obtain ⟨n, hn, small⟩ := visits N
    have large := above n hn
    omega
  · exact cycle

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351871.main := by
  intro test weights x y hx hy
  constructor
  · rintro ⟨ox,oy⟩
    apply Filter.tendsto_atTop_atTop.mpr
    apply escape_of_no_repeat
    have no (i j : ℕ) (lt : i < j) (eq : st x y i = st x y j) : False := by
      apply exclude_return (i := i) (p := j-i) test hx hy ox oy (by omega)
      rwa [Nat.add_sub_of_le lt.le]
    intro i j eq
    rcases lt_trichotomy i j with h|h|h
    · exact (no i j h eq).elim
    · exact h
    · exact (no j i h eq.symm).elim
  · intro hm
    obtain ⟨B,hB⟩ := weights x y hx hy hm
    obtain ⟨hd,e,s⟩ := trajectory hx hy
    obtain ⟨A,hA⟩ := weight_bound hd e s hB
    exact cycle_of_bounded_visits x y A (fun n => ⟨n,le_rfl,hA n⟩)

end OMA.R_oeis_a351871_R3
