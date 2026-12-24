import OMAReductions.R_oeis_a316994_R1

/-!
# Escape of the sum-to-term ratio for OEIS A316994

Credit: @samuelkahessay. This uses the same argument as my companion
proof for the one-bit shift, now with an arbitrary fixed shift. The theorem `escape` below gives a stronger conclusion
than the permutation property. Every fixed multiple of the next term is
eventually at most the current sum.

A jump at depth k means that the next term exceeds the prefix candidate
⌊S/(2^k - 1)⌋. If there are infinitely many jumps, every sufficiently
large multiplicative window contains one. Pick two jumps of almost the
same normalized dyadic size. By transporting a deeper prefix candidate of
the earlier one, we obtain a partial sum strictly inside the gap at the
later jump. This contradicts strict increase.

The stock lemmas below are from the accepted A316994 proof, originally
by @bufoproover (PR #198341) and filed with attribution by @deetilya.
Each reused declaration retains its LTS Wiki source.
-/

open OMA.S_oeis_a316994 OMA.R_oeis_a316994_R1
open Finset Filter

namespace BinaryGrowth

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/oeis-a316994.lean#L52-L52 (via LTS Wiki)
def stock (a f : ℕ → ℕ) (n : ℕ) := ((range n).filter fun i => f n ≤ a i).card

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/oeis-a316994.lean#L54-L83 (via LTS Wiki)
theorem conserve {a f : ℕ → ℕ} {n : ℕ} (hf : f n < f (n+1))
    (hp : f n < a n → ∃ i < n, a i = f n) :
    stock a f (n+1) ≤ stock a f n ∧ (stock a f (n+1) = stock a f n →
      ∀ i < n, f n ≤ a i → a i < f (n+1) → a i = f n ∧ f n < a n) := by
  let old := (range n).filter fun i => f n ≤ a i
  let keep := (range n).filter fun i => f (n+1) ≤ a i
  let gone := old \ keep
  have sub : keep ⊆ old := by intro i h; obtain ⟨hr,hl⟩ := mem_filter.mp h; exact mem_filter.mpr ⟨hr, by omega⟩
  have part : gone.card + keep.card = old.card := card_sdiff_add_card_eq_card sub
  have cnt : stock a f (n+1) = keep.card + (if f (n+1) ≤ a n then 1 else 0) := by
    by_cases h : f (n+1) ≤ a n <;> simp [stock,keep,range_add_one,filter_insert,h]
  change stock a f (n+1) ≤ old.card ∧ _
  have memgone {i} (hi : i < n) (hl : f n ≤ a i) (hu : a i < f (n+1)) : i ∈ gone := by simp [gone,old,keep,hi,hl, Nat.not_le_of_lt hu]
  by_cases H : f (n+1) ≤ a n
  · rw [if_pos H] at cnt
    obtain ⟨j,hj,ej⟩ := hp (by omega)
    have hjg := memgone hj ej.ge (by omega)
    have pos := card_pos.mpr ⟨j,hjg⟩
    refine ⟨by omega, fun eqn i hi hl hu => ?_⟩
    change stock a f (n+1) = old.card at eqn
    have one : gone.card = 1 := by omega
    obtain ⟨t,ht⟩ := card_eq_one.mp one
    have hig := memgone hi hl hu
    rw [ht,mem_singleton] at hjg hig
    exact ⟨by simpa [hig,hjg] using ej, by omega⟩
  · rw [if_neg H] at cnt
    refine ⟨by omega, fun eqn i hi hl hu => ?_⟩
    change stock a f (n+1) = old.card at eqn
    have pos := card_pos.mpr ⟨i,memgone hi hl hu⟩
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/oeis-a316994.lean#L85-L114 (via LTS Wiki)
theorem transport {a f g : ℕ → ℕ}
    (hg : Monotone g) (hgt : Tendsto g atTop atTop)
    (hstep : ∀ᶠ n in atTop, g n < g (n+1) ∧ (g n < a n → ∃ i < n, a i = g n))
    (hbad : ∀ᶠ n in atTop, f n < a n → ∃ i < n, a i = f n)
    (hlt : ∀ᶠ n in atTop, g n < f n) :
    ∀ᶠ n in atTop, f n < a n → ∃ m ≥ n, g m = f n ∧ g m < a m := by
  classical
  have hc := @conserve a g
  obtain ⟨N,hN⟩ := eventually_atTop.mp hstep
  have he : ∃ n, ∃ j ≥ N, stock a g j = n := ⟨_,N,le_rfl,rfl⟩
  obtain ⟨J,hJ,ej⟩ := Nat.find_spec he
  have anti : Antitone (fun i => stock a g (N+i)) := antitone_nat_of_succ_le (fun i => (@hc (N+i) (hN (N+i) (by omega)).1 (hN _ (by omega)).2).1)
  have eqj {m : ℕ} (hm : J ≤ m) : stock a g m = Nat.find he := by
    apply le_antisymm
    · rw [← ej]; simpa [Nat.add_sub_of_le (show N ≤ m by omega), Nat.add_sub_of_le hJ] using anti (show J-N ≤ m-N by omega)
    · exact Nat.find_min' he ⟨m,by omega,rfl⟩
  filter_upwards [eventually_ge_atTop J, hbad, hlt] with n hn hfn hl hb
  obtain ⟨i,hi,ei⟩ := hfn hb
  obtain ⟨K,hK⟩ := tendsto_atTop_atTop.mp hgt (f n+1)
  have ex : ∃ l, f n < g l := ⟨K,hK K le_rfl⟩
  let l := Nat.find ex
  have lt : f n < g l := Nat.find_spec ex
  have nl : n < l := by by_contra! hz; have := hg hz; omega
  let m := l-1
  have mn : n ≤ m := by dsimp [m]; omega
  have ml : m+1=l := by dsimp [m]; omega
  have low : g m ≤ f n := Nat.le_of_not_gt (Nat.find_min ex (show m < l by omega))
  have cc := (@hc m (hN m (by omega)).1 (hN m (by omega)).2).2
    ((eqj (m := m+1) (by omega)).trans (eqj (m := m) (by omega)).symm) i (by omega) (by omega) (by rwa [ml,ei])
  exact ⟨m,mn,cc.1.symm.trans ei,cc.2⟩

noncomputable abbrev S (n : ℕ) := (terms n).sum
noncomputable abbrev x (n : ℕ) := next (terms n)
abbrev D (k : ℕ) := 2 ^ k - 1
noncomputable abbrev F (k n : ℕ) := S n / D k
def Jump (k n : ℕ) := F k n < x n

lemma dpos {k : ℕ} (hk : 0 < k) : 0 < D k := hk.trans_le (le_pow_sub k)

lemma St : Tendsto S atTop atTop := strict_sum.tendsto_atTop
lemma xt : Tendsto x atTop atTop := next_injective.nat_tendsto_atTop

/-- A positive prefix candidate below the greedy choice has already been used. -/
lemma blocked {k n : ℕ} (hk : 0 < k) (hv : 2 < F k n) (hj : Jump k n) :
    ∃ i < n, x i = F k n := by
  have hd := dpos hk
  have hl : S n % D k < 2 ^ k := by
    exact (Nat.mod_lt (S n) hd).trans (Nat.sub_lt (Nat.two_pow_pos k) (by decide : 0 < 1))
  have he : S n + F k n = S n % D k + 2 ^ k * F k n := by
    have e : 2 ^ k = D k + 1 := pow_eq_sub_add k
    rw [show 2 ^ k * F k n = D k * F k n + F k n by
          conv_lhs => lhs; rw [e]
          ring, ← add_assoc]
    exact congrArg (· + F k n) (Nat.mod_add_div (S n) (D k)).symm
  have hpre : Nat.digits 2 (F k n) <:+ Nat.digits 2 (S n + F k n) := by
    apply (suffix_iff (show 0 < F k n by omega)).2
    refine ⟨k, ?_⟩
    rw [he, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hl, zero_add]
  rcases (mem_terms (n := n) (v := F k n)).mp (by
    by_contra h
    exact hj.not_ge ((step_spec n).2.2.2 (F k n) (by omega) h hpre.isInfix)) with h | h
  · omega
  · exact h

lemma Ft {k : ℕ} (hk : 0 < k) : Tendsto (F k) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [tendsto_atTop.1 St (D k * b)] with n hn
  exact (Nat.le_div_iff_mul_le (dpos hk)).mpr (by rwa [mul_comm])

lemma active {k : ℕ} (hk : 0 < k) :
    ∀ᶠ n in atTop, F k n < F k (n+1) ∧ (F k n < x n → ∃ i < n, x i = F k n) := by
  filter_upwards [tendsto_atTop.1 xt (D k), tendsto_atTop.1 (Ft hk) 3] with n hx hv
  refine ⟨?_, blocked hk hv⟩
  have hh := Nat.div_le_div_right (c := D k) (Nat.add_le_add_left hx (S n))
  rw [Nat.add_div_right _ (dpos hk)] at hh
  change S n / D k < S (n+1) / D k
  rw [show S (n+1) = S n + x n from sum_succ n]
  exact hh

lemma deeper {k l : ℕ} (hk : 0 < k) (hkl : k < l) :
    ∀ᶠ n in atTop, F l n < F k n := by
  have hd : D k < D l := pow_sub_strict hkl
  filter_upwards [tendsto_atTop.1 (Ft (hk.trans hkl)) (D k)] with n h
  apply lt_of_lt_of_le (Nat.lt_succ_self (F l n))
  apply (Nat.le_div_iff_mul_le (dpos hk)).mpr
  have hl : F l n * D l ≤ S n := Nat.div_mul_le_self _ _
  have hh := Nat.mul_le_mul_left (F l n) hd
  rw [Nat.mul_succ] at hh
  rw [Nat.succ_mul]
  omega

lemma move {k l : ℕ} (hk : 0 < k) (hkl : k < l) :
    ∀ᶠ n in atTop, Jump k n → ∃ j ≥ n, F l j = F k n ∧ Jump l j := by
  have hl := hk.trans hkl
  exact transport (fun _ _ h => Nat.div_le_div_right (strict_sum.monotone h))
    (Ft hl) (active hl) ((active hk).mono fun _ e => e.2) (deeper hk hkl)

/-- An unbounded set of jumps would meet each sufficiently large window [L, 2^k L). -/
lemma window {k : ℕ} (hk : 0 < k)
    (hu : ∀ N, ∃ n ≥ N, Jump k n) {L : ℕ}
    (hl : (D k + x 0 + 3) * D k ≤ L) :
    ∃ n, Jump k n ∧ L ≤ S n ∧ S n < 2 ^ k * L := by
  classical
  have hd := dpos hk
  have hx : ∃ n, Jump k n ∧ L ≤ S n := by
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp St L
    obtain ⟨n, hn, hj⟩ := hu N
    exact ⟨n, hj, hN _ hn⟩
  let n := Nat.find hx
  obtain ⟨(hj : Jump k n), (hn : L ≤ S n)⟩ := Nat.find_spec hx
  have hb : D k + x 0 + 3 ≤ F k n := (Nat.le_div_iff_mul_le hd).2 (hl.trans hn)
  obtain ⟨i, hi, he⟩ := blocked hk (by omega) hj
  have hia : x i + 1 ≤ L := by
    have hi0 : 1 ≤ i := by
      by_contra! hi0
      have : i = 0 := by omega
      subst i
      omega
    have hle : x i ≤ S i := next_le_sum hi0
    have hij : Jump k i := by
      apply (Nat.div_lt_iff_lt_mul hd).mpr
      have lt : S n < (x i + 1) * D k :=
        (Nat.div_lt_iff_lt_mul hd).mp (by change F k n < _; omega)
      have sle : S i + x i ≤ S n := outside (strict_sum hi)
      rw [Nat.succ_mul] at lt
      omega
    have hnlt : ¬ (Jump k i ∧ L ≤ S i) := Nat.find_min hx hi
    have hlt : S i < L := lt_of_not_ge fun h => hnlt ⟨hij, h⟩
    omega
  refine ⟨n, hj, hn, ?_⟩
  calc
    S n < (x i + 1) * D k := (Nat.div_lt_iff_lt_mul hd).mp (by change F k n < _; omega)
    _ ≤ L * D k := Nat.mul_le_mul_right _ hia
    _ ≤ 2 ^ k * L := by
      rw [mul_comm]
      exact Nat.mul_le_mul_right L (Nat.sub_le _ _)

def color (B y : ℕ) := B * y / 2 ^ y.log2

lemma color_lt {B : ℕ} (hB : 0 < B) (y : ℕ) : color B y < 2 * B := by
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  have e : y < 2 ^ (y.log2 + 1) := Nat.lt_log2_self
  rw [pow_succ] at e
  exact (Nat.mul_lt_mul_of_pos_left e hB).trans_eq (by ring)

/-- Equal colors control the error after exact dyadic rescaling. -/
lemma close {B u v m : ℕ} (hu : 0 < u) (hp : v.log2 = u.log2 + m)
    (hc : color B u = color B v) :
    B * v < B * (2 ^ m * u) + 2 ^ m * u ∧
    B * (2 ^ m * u) < B * v + 2 ^ m * u := by
  let c := color B u
  have low (y : ℕ) : color B y * 2 ^ y.log2 ≤ B * y := Nat.div_mul_le_self _ _
  have high (y : ℕ) : B * y < (color B y + 1) * 2 ^ y.log2 :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mp (Nat.lt_succ_self _)
  have vl : c * 2 ^ v.log2 ≤ B * v := by simpa only [c, hc] using low v
  have vh : B * v < (c + 1) * 2 ^ v.log2 := by simpa only [c, hc] using high v
  have ul : c * 2 ^ v.log2 ≤ B * (2 ^ m * u) := by
    rw [hp, pow_add]
    calc
      _ = (c * 2 ^ u.log2) * 2 ^ m := by ring
      _ ≤ (B * u) * 2 ^ m := Nat.mul_le_mul_right _ (low u)
      _ = _ := by ring
  have uh : B * (2 ^ m * u) < (c + 1) * 2 ^ v.log2 := by
    rw [hp, pow_add]
    calc
      _ = (B * u) * 2 ^ m := by ring
      _ < ((c + 1) * 2 ^ u.log2) * 2 ^ m :=
        Nat.mul_lt_mul_of_pos_right (high u) (Nat.two_pow_pos _)
      _ = _ := by ring
  have hle : 2 ^ v.log2 ≤ 2 ^ m * u := by
    rw [hp, pow_add, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.log2_self_le hu.ne')
  rw [Nat.succ_mul] at vh uh
  omega

/-- The bounded dyadic exponent difference lets us use finitely many transport laws. -/
lemma pair {k B : ℕ} (hk : 0 < k) (hB : 0 < B)
    (hu : ∀ N, ∃ n ≥ N, Jump k n) (T : ℕ) :
    ∃ i j m, T < S i ∧ Jump k i ∧ Jump k j ∧ 0 < m ∧ m ≤ k * (2 * B) + k ∧
      B * S j < B * (2 ^ m * S i) + 2 ^ m * S i ∧
      B * (2 ^ m * S i) < B * S j + 2 ^ m * S i := by
  classical
  let W := (D k + x 0 + 3) * D k
  let p (a : ℕ) := W + T + k * a
  have hwin (a : ℕ) : ∃ n, Jump k n ∧ 2 ^ p a ≤ S n ∧ S n < 2 ^ k * 2 ^ p a := by
    apply window hk hu
    have ht : p a < 2 ^ p a := Nat.lt_pow_self (by decide)
    change W ≤ _
    dsimp only [p] at *
    omega
  choose f hf using hwin
  have fp (a : ℕ) : 0 < S (f a) := (Nat.two_pow_pos _).trans_le (hf a).2.1
  have bounds (a : ℕ) : p a ≤ (S (f a)).log2 ∧ (S (f a)).log2 < k + p a := by
    refine ⟨(Nat.le_log2 (fp a).ne').mpr (hf a).2.1, (Nat.log2_lt (fp a).ne').mpr ?_⟩
    rw [pow_add]; exact (hf a).2.2
  have maps : Set.MapsTo (fun a => color B (S (f a)))
      (↑(range (2 * B + 1))) (↑(range (2 * B))) :=
    fun _ _ => mem_range.mpr (color_lt hB _)
  obtain ⟨a, ha, b, hb, hab, hc⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to (by simp) maps
  obtain ⟨a, b, hab, hb, hc⟩ : ∃ a b, a < b ∧ b ≤ 2 * B ∧ color B (S (f a)) = color B (S (f b)) := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, h, Nat.le_of_lt_succ (mem_range.mp hb), hc⟩
    · exact ⟨b, a, h, Nat.le_of_lt_succ (mem_range.mp ha), hc.symm⟩
  have hab' : k + p a ≤ p b := by
    have h := Nat.mul_le_mul_left k hab
    rw [Nat.mul_succ] at h
    dsimp only [p]
    omega
  have lt := (bounds a).2.trans_le (hab'.trans (bounds b).1)
  let m := (S (f b)).log2 - (S (f a)).log2
  have hp : (S (f b)).log2 = (S (f a)).log2 + m := (Nat.add_sub_of_le lt.le).symm
  have hm : m ≤ k * (2 * B) + k := by
    have hb' := Nat.mul_le_mul_left k hb
    have ba := (bounds a).1
    have bb := (bounds b).2
    dsimp only [p] at ba bb
    omega
  refine ⟨f a, f b, m, ?_, (hf a).1, (hf b).1, Nat.sub_pos_of_lt lt, hm,
    close (fp a) hp hc⟩
  apply lt_of_lt_of_le _ (hf a).2.1
  apply lt_of_le_of_lt _ (Nat.lt_pow_self (by decide : 1 < 2))
  dsimp only [p]
  omega

/-- A transported floor places the next sum strictly inside the jump interval.

Here u and w are the two nearly dyadically related sums, t the power of two,
d the jump denominator, h the deeper denominator, and z the transported sum.
The drift from t*u to z is between one quarter and twice t*v, whereas w
differs from t*u by less than one eighth of t*v. -/
lemma in_gap {d h g t u v w z a : ℕ}
    (hd : 0 < d) (hh : 8*d + 7 ≤ h) (ht : 2 ≤ t)
    (hg : g+1 = t*(h+1)) (hv : 4*(h+1) ≤ v)
    (hu : u / h = v) (hz : z / g = v)
    (h1 : 32*h*w < 32*h*(t*u) + t*u)
    (h2 : 32*h*(t*u) < 32*h*w + t*u) (hj : w < a*d) :
    w < z ∧ z < w + a := by
  have hhp : 0 < h := by omega
  have hgp : 0 < g := by nlinarith
  have lv : v*h ≤ u := (Nat.le_div_iff_mul_le hhp).mp hu.ge
  have uv : u < (v+1)*h := (Nat.div_lt_iff_lt_mul hhp).mp (by omega)
  have lz : v*g ≤ z := (Nat.le_div_iff_mul_le hgp).mp hz.ge
  have uz : z < (v+1)*g := (Nat.div_lt_iff_lt_mul hgp).mp (by omega)
  have A : h*(t*v) ≤ t*u := by
    rw [show h*(t*v)=t*(v*h) by ring]
    exact Nat.mul_le_mul_left t lv
  have B : t*u < h*(t*v) + t*h := by
    rw [show h*(t*v)+t*h = t*((v+1)*h) by ring]
    exact Nat.mul_lt_mul_of_pos_left uv (by omega)
  have C : 4*(t*(h+1)) ≤ t*v := by
    rw [show 4*(t*(h+1)) = t*(4*(h+1)) by ring]
    exact Nat.mul_le_mul_left t hv
  have E : 2*v ≤ t*v := Nat.mul_le_mul_right _ ht
  have G : v*g + v = h*(t*v) + t*v := by
    rw [← mul_add_one, hg]
    ring
  have W : t*u ≤ 2*(h*(t*v)) := by
    have : t*v ≤ h*(t*v) := Nat.le_mul_of_pos_left _ hhp
    linarith
  have left : 8*w < 8*(t*u) + t*v := by
    apply Nat.lt_of_mul_lt_mul_left (a := 4*h)
    linarith
  have right : 8*(t*u) < 8*w + t*v := by
    apply Nat.lt_of_mul_lt_mul_left (a := 4*h)
    linarith
  have size : 4*(t*v) < a := by
    apply Nat.lt_of_mul_lt_mul_right (a := 8*d)
    have M := Nat.mul_le_mul_right (t*v) hh
    linarith
  rw [Nat.succ_mul] at uz
  constructor <;> linarith

lemma jumps_end {k : ℕ} (hk : 0 < k) :
    ∃ N, ∀ n ≥ N, ¬ Jump k n := by
  by_contra! hu
  let l := k + 3
  let B := 32 * D l
  have hl : 0 < l := by omega
  have hB : 0 < B := Nat.mul_pos (by decide) (dpos hl)
  have hh : 8 * D k + 7 ≤ D l := by
    change 8 * (2 ^ k - 1) + 7 ≤ 2 ^ (k + 3) - 1
    rw [pow_add]
    have := Nat.two_pow_pos k
    norm_num
    omega
  let M := k * (2 * B) + k
  obtain ⟨N, hN⟩ := finite_max_bound M (fun m n =>
      0 < m → Jump l n → ∃ r ≥ n, F (l+m) r = F l n ∧ Jump (l+m) r) (by
    intro m _
    by_cases hm : 0 < m
    · obtain ⟨N, hN⟩ := eventually_atTop.mp (move hl (show l < l+m by omega))
      exact ⟨N, fun n hn _ => hN n hn⟩
    · exact ⟨0, fun _ _ h => (hm h).elim⟩)
  obtain ⟨i, j, m, hsi, hi, hj, hm, hM, h1, h2⟩ :=
    pair hk hB hu (S N + 4 * (D l + 1) * D l)
  have hni : N ≤ i := (strict_sum.lt_iff_lt.mp (show S N < S i by omega)).le
  have hji : Jump l i := by
    have h : F l i ≤ F k i := Nat.div_le_div_left (by omega : D k ≤ D l) (dpos hk)
    exact h.trans_lt hi
  obtain ⟨r, _, hr, _⟩ := hN i hni m hM hm hji
  have hg : D (l+m) + 1 = 2 ^ m * (D l + 1) := by
    rw [← pow_eq_sub_add, ← pow_eq_sub_add, pow_add, mul_comm]
  have hv : 4 * (D l + 1) ≤ F l i :=
    (Nat.le_div_iff_mul_le (dpos hl)).mpr (by omega)
  have ht : 2 ≤ 2 ^ m := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have hj' : S j < x j * D k := (Nat.div_lt_iff_lt_mul (dpos hk)).mp hj
  obtain ⟨lt, gt⟩ := in_gap (dpos hk) hh ht hg hv (u := S i) rfl (z := S r) hr h1 h2 hj'
  exact (outside lt).not_gt gt

/-- Every fixed multiple of the next term is eventually bounded by the sum. -/
theorem escape (C : ℕ) : ∃ N, ∀ n ≥ N, C * x n ≤ S n := by
  obtain ⟨N, hN⟩ := jumps_end (Nat.succ_pos C)
  refine ⟨N, fun n hn => ?_⟩
  have hf : x n ≤ F (C+1) n := le_of_not_gt (hN n hn)
  have hd : C ≤ D (C+1) := Nat.le_trans (Nat.le_succ C) (le_pow_sub _)
  calc
    _ ≤ D (C+1) * F (C+1) n := Nat.mul_le_mul hd hf
    _ ≤ S n := Nat.mul_div_le _ _

end BinaryGrowth

theorem OMA.solution : OMA.R_oeis_a316994_R1.H2 := by
  intro Q k _ _
  obtain ⟨N, hN⟩ := BinaryGrowth.escape ((2*Q + 3) * 2^k)
  refine ⟨N, fun n hn L r he _ hr eq => ?_⟩
  have hb : (2*Q + 3) * 2^k * next (terms n) ≤ (terms n).sum := hN n hn
  have hmul := Nat.mul_le_mul_right (2 ^ k) (Nat.mul_le_mul_left Q he)
  have hx := (step_spec n).1
  have hr' := hr.trans_le (Nat.le_mul_of_pos_right _ hx)
  rw [pow_add] at eq
  linarith
