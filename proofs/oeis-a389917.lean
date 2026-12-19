import OMAStatements.S_oeis_a389917

namespace OMA.X_oeis_a389917
open Polynomial OMA.S_oeis_a389917

lemma fuel_stable (n : ℕ) : ∀ f g : ℕ, n ≤ f → n ≤ g → Bf f n = Bf g n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f g hf hg
    obtain rfl | f := f
    · have : n = 0 := by omega
      subst n
      cases g <;> simp [Bf]
    obtain rfl | g := g
    · have : n = 0 := by omega
      subst n
      simp [Bf]
    rw [Bf, Bf]
    split_ifs with h0 h1 hpar
    · rfl
    · rfl
    · rw [ih (n / 2) (by omega) f g (by omega) (by omega)]
    · rw [ih (n / 2) (by omega) f g (by omega) (by omega),
        ih (n / 2 + 1) (by omega) f g (by omega) (by omega)]

@[simp] lemma B_zero : B 0 = 0 := rfl
@[simp] lemma B_one : B 1 = 1 := by simp [B, Bf]

lemma B_even (n : ℕ) : B (2 * n) = X * B n := by
  obtain rfl | n := n
  · simp
  have h : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
  unfold B
  rw [h, Bf]
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  rw [show (2 * n + 1 + 1) / 2 = n + 1 by omega]
  rw [fuel_stable (n + 1) (2 * n + 1) (n + 1) (by omega) le_rfl]

lemma B_odd (n : ℕ) : B (2 * n + 1) = B n + B (n + 1) := by
  by_cases hn : n = 0
  · subst n; simp
  unfold B
  rw [Bf]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rw [show (2 * n + 1) / 2 = n by omega]
  rw [fuel_stable n (2 * n) n (by omega) le_rfl,
    fuel_stable (n + 1) (2 * n) (n + 1) (by omega) le_rfl]

lemma eval_two (n : ℕ) : (B n).eval 2 = (n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 1
    · interval_cases n <;> simp
    by_cases he : n % 2 = 0
    · have hn' : n = 2 * (n / 2) := by omega
      conv_lhs => rw [hn', B_even, eval_mul, eval_X, ih (n / 2) (by omega)]
      exact_mod_cast hn'.symm
    · have hn' : n = 2 * (n / 2) + 1 := by omega
      conv_lhs => rw [hn', B_odd, eval_add, ih (n / 2) (by omega),
        ih (n / 2 + 1) (by omega)]
      push_cast
      have hh : (n : ℤ) = 2 * ((n / 2 : ℕ) : ℤ) + 1 := by exact_mod_cast hn'
      linarith

lemma eval_zero_odd (n : ℕ) (hn : n % 2 = 1) : (B n).eval 0 = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst n; simp
    have h : n = 2 * (n / 2) + 1 := by omega
    conv_lhs => rw [h, B_odd, eval_add]
    by_cases he : n / 2 % 2 = 0
    · have h' : n / 2 = 2 * (n / 4) := by omega
      rw [ih (n / 2 + 1) (by omega) (by omega)]
      conv_lhs => rw [h', B_even, eval_mul, eval_X, zero_mul, zero_add]
    · have h' : n / 2 + 1 = 2 * ((n / 2 + 1) / 2) := by omega
      rw [ih (n / 2) (by omega) (by omega)]
      conv_lhs => rw [h', B_even, eval_mul, eval_X, zero_mul, add_zero]

lemma prod_norm_gt_one (s : Multiset ℂ) (hs : s ≠ 0)
    (h : ∀ x ∈ s, 1 < ‖x‖) : 1 < ‖s.prod‖ := by
  induction s using Multiset.induction with
  | empty => exact (hs rfl).elim
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul]
    have ha := h a (Multiset.mem_cons_self _ _)
    by_cases h0 : s = 0
    · simpa [h0] using ha
    · have hb := ih h0 fun x hx => h x (Multiset.mem_cons_of_mem hx)
      nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)]

lemma nonconstant_eval_large (P : ℤ[X]) (hP : 0 < P.natDegree)
    (hroots : ∀ z : ℂ, aeval z P = 0 → 1 < ‖z - 2‖) : 1 < (P.eval 2).natAbs := by
  let Q := P.map (Int.castRingHom ℂ)
  have hQdeg : 0 < Q.natDegree := by
    simpa [Q, natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) Int.cast_injective] using hP
  have hQ0 : Q ≠ 0 := by
    intro he
    simp [he] at hQdeg
  have hsplit : Q.Splits := IsAlgClosed.splits Q
  have hprod : 1 < ‖(Q.roots.map ((2 : ℂ) - ·)).prod‖ := by
    apply prod_norm_gt_one
    · intro he
      have hc := congrArg Multiset.card he
      simp only [Multiset.card_map, Multiset.card_zero, ← hsplit.natDegree_eq_card_roots] at hc
      omega
    · intro x hx
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
      have hz' : aeval z P = 0 := by
        rw [aeval_def, eval₂_eq_eval_map]
        exact (mem_roots hQ0).mp hz
      simpa only [norm_sub_rev] using hroots z hz'
  have hlc : 1 ≤ ‖Q.leadingCoeff‖ := by
    rw [show Q.leadingCoeff = (P.leadingCoeff : ℂ) by
      exact leadingCoeff_map_of_injective (f := Int.castRingHom ℂ) Int.cast_injective P]
    have hl0 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by
      intro he
      simp [he] at hP)
    have hpos : 1 ≤ P.leadingCoeff.natAbs := Int.natAbs_pos.mpr hl0
    simpa only [Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs] using
      (show (1 : ℝ) ≤ (P.leadingCoeff.natAbs : ℝ) by exact_mod_cast hpos)
  have heval : Q.eval 2 = ((P.eval 2 : ℤ) : ℂ) := by
    change Q.eval ((Int.castRingHom ℂ) 2) = (Int.castRingHom ℂ) (P.eval 2)
    dsimp only [Q]
    rw [← eval₂_eq_eval_map, eval₂_at_apply]
  have hlarge : 1 < ‖Q.eval 2‖ := by
    rw [hsplit.eval_eq_prod_roots, norm_mul]
    nlinarith [mul_nonneg (sub_nonneg.mpr hlc) (sub_nonneg.mpr hprod.le)]
  have h' : (1 : ℝ) < ((P.eval 2).natAbs : ℝ) := by
    simpa only [heval, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs] using hlarge
  exact_mod_cast h'

lemma irreducible_of_disk (p : ℕ) (hp : p.Prime)
    (hroots : ∀ z : ℂ, aeval z (B p) = 0 → 1 < ‖z - 2‖) : Irreducible (B p) := by
  rcases hp.eq_two_or_odd with rfl | hodd
  · have he : B 2 = (X : ℤ[X]) := by simpa using B_even 1
    rw [he]
    exact irreducible_X
  have h0 := eval_zero_odd p (by omega)
  refine ⟨?_, ?_⟩
  · intro hu
    have he := IsUnit.map (evalRingHom (2 : ℤ)) hu
    change IsUnit ((B p).eval 2) at he
    rw [eval_two] at he
    have := Int.isUnit_iff_natAbs_eq.mp he
    simp at this
    exact hp.ne_one this
  · intro P Q hfac
    by_cases hP : P.natDegree = 0
    · left
      have hPe := eq_C_of_natDegree_eq_zero hP
      rw [hPe]
      apply IsUnit.map C
      rw [hfac, hPe, eval_mul, eval_C] at h0
      exact isUnit_iff_dvd_one.mpr ⟨_, h0.symm⟩
    by_cases hQ : Q.natDegree = 0
    · right
      have hQe := eq_C_of_natDegree_eq_zero hQ
      rw [hQe]
      apply IsUnit.map C
      rw [hfac, hQe, eval_mul, eval_C, mul_comm] at h0
      exact isUnit_iff_dvd_one.mpr ⟨_, h0.symm⟩
    exfalso
    have hlargeP := nonconstant_eval_large P (Nat.pos_of_ne_zero hP) (by
      intro z hz
      apply hroots
      simp [hfac, hz])
    have hlargeQ := nonconstant_eval_large Q (Nat.pos_of_ne_zero hQ) (by
      intro z hz
      apply hroots
      simp [hfac, hz])
    have hh := congrArg (eval (2 : ℤ)) hfac
    rw [eval_two, eval_mul] at hh
    exact (Int.not_prime_of_int_mul (ne_of_gt hlargeP) (ne_of_gt hlargeQ) hh.symm) hp

-- The finite form of the parabola theorem with the half-plane normal 4 + i.
def inParabola (a : ℂ) : Prop :=
  let A := 15 * a.re + 8 * a.im
  let C := -8 * a.re + 15 * a.im
  (-4 ≤ A ∧ C ^ 2 ≤ 16 * A + 64)

def inHalfPlane (v : ℂ) : Prop := -2 ≤ 4 * v.re + v.im

lemma halfPlane_one_add_ne_zero {v : ℂ} (hv : inHalfPlane v) : 1 + v ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.zero_re, Complex.zero_im] at hre him
  unfold inHalfPlane at hv
  linarith

lemma parabola_step {a v : ℂ} (ha : inParabola a) (hv : inHalfPlane v) :
    inHalfPlane (a / (1 + v)) := by
  let d := 1 + v
  have hd : d ≠ 0 := halfPlane_one_add_ne_zero hv
  have hd_pos : 0 < Complex.normSq d := Complex.normSq_pos.mpr hd
  let t := 4 * d.re + d.im
  let s := 4 * d.im - d.re
  have ht : 2 ≤ t := by
    change 2 ≤ 4 * (1 + v).re + (1 + v).im
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    unfold inHalfPlane at hv
    linarith
  let A := 15 * a.re + 8 * a.im
  let C := -8 * a.re + 15 * a.im
  change -4 ≤ A ∧ C ^ 2 ≤ 16 * A + 64 at ha
  have h0 : 0 ≤ (t - 2) * (2 * t + A + 4) := by
    exact mul_nonneg (by linarith) (by linarith [ha.1])
  have h1 : 0 ≤ 2 * (s + C / 4) ^ 2 := by positivity
  have hpos : 0 ≤ 2 * (t ^ 2 + s ^ 2) + A * t + C * s := by
    nlinarith [ha.2]
  have hnum : -2 * Complex.normSq d ≤
      4 * (a.re * d.re + a.im * d.im) + (a.im * d.re - a.re * d.im) := by
    dsimp [t, s, A, C] at hpos
    rw [Complex.normSq_apply]
    linarith only [show
      17 * (2 * (d.re * d.re + d.im * d.im) +
        4 * (a.re * d.re + a.im * d.im) + (a.im * d.re - a.re * d.im)) =
      2 * ((4 * d.re + d.im) ^ 2 + (4 * d.im - d.re) ^ 2) +
        (15 * a.re + 8 * a.im) * (4 * d.re + d.im) +
        (-8 * a.re + 15 * a.im) * (4 * d.im - d.re) by ring, hpos]
  change -2 ≤ 4 * (a / d).re + (a / d).im
  rw [Complex.div_re, Complex.div_im, ← add_div, ← sub_div, ← mul_div_assoc, ← add_div]
  exact (le_div_iff₀ hd_pos).mpr hnum


def geo {K : Type*} [Semiring K] (z : K) (n : ℕ) : K := ∑ i ∈ Finset.range n, z ^ i

@[simp] lemma geo_zero {K : Type*} [Semiring K] (z : K) : geo z 0 = 0 := by simp [geo]

@[simp] lemma geo_one {K : Type*} [Semiring K] (z : K) : geo z 1 = 1 := by simp [geo]

lemma geo_succ_left {K : Type*} [Semiring K] (z : K) (n : ℕ) :
    geo z (n + 1) = z * geo z n + 1 := geom_sum_succ

lemma B_pow_two (k : ℕ) : B (2 ^ k) = X ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', B_even, ih, pow_succ']

lemma B_pow_two_sub_one (k : ℕ) : B (2 ^ k - 1) = geo (X : ℤ[X]) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : 0 < (2 : ℕ) ^ k := by positivity
    rw [pow_succ', show 2 * 2 ^ k - 1 = 2 * (2 ^ k - 1) + 1 by omega, B_odd,
      show 2 ^ k - 1 + 1 = 2 ^ k by omega, B_pow_two, ih, geo, geo, geom_sum_succ']
    ring

lemma B_block (k m r : ℕ) (hr : r ≤ 2 ^ k) :
    B (2 ^ k * m + r) = B (2 ^ k - r) * B m + B r * B (m + 1) := by
  induction k generalizing r with
  | zero =>
    simp at hr
    interval_cases r <;> simp
  | succ k ih =>
    have hre : r ≤ 2 * 2 ^ k := by simpa only [pow_succ'] using hr
    by_cases he : r % 2 = 0
    · obtain ⟨t, rfl⟩ : ∃ t, r = 2 * t := ⟨r / 2, by omega⟩
      have ht : t ≤ 2 ^ k := by omega
      rw [pow_succ', show 2 * 2 ^ k * m + 2 * t = 2 * (2 ^ k * m + t) by ring,
        show 2 * 2 ^ k - 2 * t = 2 * (2 ^ k - t) by omega, B_even, B_even, B_even, ih t ht]
      ring
    · obtain ⟨t, rfl⟩ : ∃ t, r = 2 * t + 1 := ⟨r / 2, by omega⟩
      have ht : t + 1 ≤ 2 ^ k := by omega
      rw [pow_succ', show 2 * 2 ^ k * m + (2 * t + 1) = 2 * (2 ^ k * m + t) + 1 by ring,
        show 2 * 2 ^ k - (2 * t + 1) = 2 * (2 ^ k - (t + 1)) + 1 by omega,
        B_odd, B_odd, B_odd, Nat.add_assoc,
        show 2 ^ k - (t + 1) + 1 = 2 ^ k - t by omega, ih t (by omega), ih (t + 1) ht]
      ring

/-- The index given by the successive positive run lengths of an odd binary word. -/
def runIndex : List ℕ → ℕ
  | [] => 1
  | a :: l => 2 ^ (a + l.sum) - runIndex l

lemma runIndex_range (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) :
    runIndex l ≤ 2 ^ l.sum ∧ 0 < runIndex l := by
  induction l with
  | nil => simp [runIndex]
  | cons a l ih =>
    have ha := hl a (List.mem_cons_self ..)
    obtain ⟨hle, hpos⟩ := ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
    have hpow : (2 : ℕ) ^ l.sum < 2 ^ (a + l.sum) :=
      pow_lt_pow_right₀ (by decide) (by omega)
    simp only [runIndex, List.sum_cons]
    omega

lemma exists_runIndex (k n : ℕ) (hn : n % 2 = 1) (hk : n < 2 ^ k) :
    ∃ l : List ℕ, (∀ a ∈ l, 0 < a) ∧ l.sum ≤ k ∧ runIndex l = n := by
  induction k generalizing n with
  | zero => simp at hk; omega
  | succ k ih =>
    by_cases hlow : n < 2 ^ k
    · obtain ⟨l, hl, hsum, hindex⟩ := ih n hn hlow
      exact ⟨l, hl, by omega, hindex⟩
    cases k with
    | zero =>
      have hn1 : n = 1 := by norm_num at hk; omega
      exact ⟨[], by simp, by simp, hn1.symm⟩
    | succ k =>
      let m := 2 ^ (k + 1 + 1) - n
      have he : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := pow_succ' _ _
      have he' : (2 : ℕ) ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := pow_succ' _ _
      have hm : m < 2 ^ (k + 1) := by
        dsimp [m]
        omega
      have hm1 : m % 2 = 1 := by
        dsimp [m]
        omega
      obtain ⟨l, hl, hsum, hindex⟩ := ih m hm1 hm
      let a := k + 1 + 1 - l.sum
      refine ⟨a :: l, ?_, ?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · dsimp [a]; omega
        · exact hl b hb
      · simp only [List.sum_cons]; dsimp [a]; omega
      · simp only [runIndex, hindex]
        rw [show a + l.sum = k + 1 + 1 by dsimp [a]; omega]
        dsimp [m]
        omega

lemma B_run_cons (a : ℕ) : B (runIndex [a]) = geo (X : ℤ[X]) a := by
  simpa [runIndex] using B_pow_two_sub_one a

lemma B_run_step (a b : ℕ) (l : List ℕ) (_ha : 0 < a) (hb : 0 < b)
    (hl : ∀ c ∈ l, 0 < c) :
    B (runIndex (a :: b :: l)) =
      geo (X : ℤ[X]) a * B (runIndex (b :: l)) + X ^ a * B (runIndex l) := by
  obtain ⟨hr, _⟩ := runIndex_range l hl
  let k := b + l.sum
  have hk : (2 : ℕ) ^ l.sum ≤ 2 ^ k :=
    pow_le_pow_right₀ (by decide) (by dsimp [k]; omega)
  have hr' : runIndex l ≤ 2 ^ k := hr.trans hk
  have hp : 0 < (2 : ℕ) ^ a := by positivity
  have he : 2 ^ k * 2 ^ a = 2 ^ k * (2 ^ a - 1) + 2 ^ k := by
    calc
      _ = 2 ^ k * (2 ^ a - 1 + 1) := by rw [show 2 ^ a - 1 + 1 = 2 ^ a by omega]
      _ = _ := by rw [Nat.mul_add, Nat.mul_one]
  have hidx : runIndex (a :: b :: l) = 2 ^ k * (2 ^ a - 1) + runIndex l := by
    simp only [runIndex, List.sum_cons]
    change 2 ^ (a + k) - (2 ^ k - runIndex l) = _
    rw [add_comm a k, pow_add, he]
    omega
  rw [hidx, B_block k (2 ^ a - 1) (runIndex l) hr',
    B_pow_two_sub_one, show 2 ^ a - 1 + 1 = 2 ^ a by omega, B_pow_two]
  change B (runIndex (b :: l)) * geo (X : ℤ[X]) a + B (runIndex l) * X ^ a = _
  ring

lemma eval_geo (n : ℕ) (z : ℂ) : aeval z (geo (X : ℤ[X]) n) = geo z n := by
  simp [geo, map_sum]

lemma eval_run_ne_zero (z : ℂ) (hg : ∀ a : ℕ, 0 < a → geo z a ≠ 0)
    (hp : ∀ a b : ℕ, 0 < a → 0 < b → inParabola (z ^ a / (geo z a * geo z b)))
    (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) :
    aeval z (B (runIndex l)) ≠ 0 ∧
      ∀ a t, l = a :: t →
        inHalfPlane (aeval z (B (runIndex l)) / (geo z a * aeval z (B (runIndex t))) - 1) := by
  induction l with
  | nil =>
    simp [runIndex]
  | cons a t ih =>
    have ha := hl a (List.mem_cons_self ..)
    change _ ≠ 0 ∧ ∀ b s, a :: t = b :: s → _
    suffices h : aeval z (B (runIndex (a :: t))) ≠ 0 ∧
        inHalfPlane (aeval z (B (runIndex (a :: t))) /
          (geo z a * aeval z (B (runIndex t))) - 1) by
      refine ⟨h.1, ?_⟩
      intro b s he
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      exact h.2
    cases t with
    | nil =>
      rw [B_run_cons, eval_geo]
      refine ⟨hg a ha, ?_⟩
      simp [runIndex, hg a ha, inHalfPlane]
    | cons b t =>
      have ht : ∀ c ∈ b :: t, 0 < c := fun c hc => hl c (List.mem_cons_of_mem _ hc)
      have hb := ht b (List.mem_cons_self ..)
      obtain ⟨hTail, hHalf⟩ := ih ht
      have hTailTail : aeval z (B (runIndex t)) ≠ 0 := by
        intro hzero
        have h := hHalf b t rfl
        norm_num [hzero, inHalfPlane] at h
      let v := aeval z (B (runIndex (b :: t))) /
        (geo z b * aeval z (B (runIndex t))) - 1
      have hHalf' : inHalfPlane v := hHalf b t rfl
      have hid : aeval z (B (runIndex (a :: b :: t))) /
          (geo z a * aeval z (B (runIndex (b :: t)))) - 1 =
          (z ^ a / (geo z a * geo z b)) / (1 + v) := by
        rw [B_run_step a b t ha hb (fun c hc => ht c (List.mem_cons_of_mem _ hc)),
          map_add, map_mul, map_mul, eval_geo, map_pow, aeval_X]
        dsimp only [v]
        rw [add_sub_cancel, div_div_eq_mul_div]
        field_simp [hg a ha, hg b hb, hTail, hTailTail]
        ring
      have hHead := hid ▸
        (show inHalfPlane ((z ^ a / (geo z a * geo z b)) / (1 + v)) from
          parabola_step (hp a b ha hb) hHalf')
      refine ⟨?_, hHead⟩
      intro hzero
      norm_num [hzero, inHalfPlane] at hHead

lemma eval_ne_zero_of_parabola (z : ℂ) (hz : z ≠ 0)
    (hg : ∀ a : ℕ, 0 < a → geo z a ≠ 0)
    (hp : ∀ a b : ℕ, 0 < a → 0 < b → inParabola (z ^ a / (geo z a * geo z b)))
    (n : ℕ) (hn : 0 < n) : aeval z (B n) ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n % 2 = 0
    · have hn' : n = 2 * (n / 2) := by omega
      conv_lhs => rw [hn', B_even, map_mul, aeval_X]
      exact mul_ne_zero hz (ih (n / 2) (by omega) (by omega))
    · obtain ⟨l, hl, _, hindex⟩ := exists_runIndex n n (by omega)
        (Nat.lt_pow_self (by decide : 1 < 2))
      rw [← hindex]
      exact (eval_run_ne_zero z hg hp l hl).1


lemma geo_mul_sub (z : ℂ) (n : ℕ) : geo z n * (z - 1) = z ^ n - 1 := geom_sum_mul z n

lemma geo_at_one (n : ℕ) : geo (1 : ℂ) n = n := by simp [geo]

lemma disk_coords (z : ℂ) (hz : ‖z - 2‖ ≤ 1) :
    1 ≤ z.re ∧ ‖z - 1‖ ^ 2 ≤ 2 * (z.re - 1) ∧
      1 + 2 * ‖z - 1‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  have h := (sq_le_sq₀ (norm_nonneg (z - 2)) zero_le_one).mpr hz
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, sub_zero] at h ⊢
  constructor
  · nlinarith [sq_nonneg z.im]
  · constructor <;> nlinarith

lemma disk_boundary_coords (z : ℂ) (hz : ‖z - 2‖ = 1) :
    ‖z - 1‖ ^ 2 = 2 * (z.re - 1) ∧ ‖z‖ ^ 2 = 1 + 2 * ‖z - 1‖ ^ 2 := by
  have h := congrArg (· ^ 2) hz
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, sub_zero] at h ⊢
  constructor <;> nlinarith

lemma geo_disk_ne_zero (z : ℂ) (hz : ‖z - 2‖ ≤ 1) (n : ℕ) (hn : 0 < n) : geo z n ≠ 0 := by
  by_cases he : z = 1
  · subst z
    rw [geo_at_one]
    exact_mod_cast hn.ne'
  · intro hg
    have hh := geo_mul_sub z n
    rw [hg, zero_mul] at hh
    have hpow : z ^ n = 1 := sub_eq_zero.mp hh.symm
    have hnorm : 1 < ‖z‖ := by
      have hp := (disk_coords z hz).2.2
      have hδ : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
      by_contra! hc
      have hsq := (sq_le_sq₀ (norm_nonneg z) zero_le_one).mpr hc
      nlinarith
    have hnormpow := congrArg norm hpow
    simp only [norm_pow, norm_one] at hnormpow
    exact (one_lt_pow₀ hnorm hn.ne').ne' hnormpow

lemma radial_power (r d : ℝ) (hr : 1 ≤ r) (hd : r ^ 2 = 1 + 2 * d ^ 2)
    (n : ℕ) (hn : 2 ≤ n) : 1 + (n : ℝ) * d ^ 2 ≤ r ^ n := by
  have hr' : r ≤ 1 + d ^ 2 := by
    by_contra! hc
    have hs := (sq_lt_sq₀ (by positivity : 0 ≤ 1 + d ^ 2) (by linarith : 0 ≤ r)).mpr hc
    nlinarith [sq_nonneg (d ^ 2)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => simpa using hd.ge
  | succ k ih =>
    have hmul := mul_le_mul_of_nonneg_right (ih (by omega)) (show 0 ≤ r by linarith)
    have hprod : 0 ≤ (r - 1) * ((2 + (k : ℝ)) * d ^ 2 - (r - 1) / 2) := by
      apply mul_nonneg (by linarith)
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg d)]
    rw [show 2 + (k + 1) = (2 + k) + 1 by omega, pow_succ r (2 + k)]
    push_cast at ih hmul ⊢
    nlinarith only [hprod, hd, hmul]

lemma disk_radial (z : ℂ) (hz : ‖z - 2‖ = 1) (n : ℕ) (hn : 2 ≤ n) :
    (n : ℝ) * ‖z - 1‖ ≤ ‖geo z n‖ := by
  by_cases he : z = 1
  · simp [he]
  have hr : 1 ≤ ‖z‖ := (disk_coords z hz.le).1.trans (Complex.re_le_norm _)
  have hpow := radial_power _ _ hr (disk_boundary_coords z hz).2 n hn
  have hnorm := norm_sub_norm_le (z ^ n) (1 : ℂ)
  rw [norm_pow, norm_one, ← geo_mul_sub, norm_mul] at hnorm
  have hd : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  apply le_of_mul_le_mul_right _ hd
  nlinarith only [hpow, hnorm]

lemma geo_conj (z : ℂ) (n : ℕ) :
    geo (starRingEnd ℂ z) n = starRingEnd ℂ (geo z n) := by
  simp [geo, map_sum]

lemma geo_ge_of_boundary (n : ℕ) (hn : 0 < n) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (z : ℂ) (hz : ‖z - 2‖ ≤ 1)
    (h : ∀ w : ℂ, ‖w - 2‖ = 1 → 5 * ‖f w‖ ≤ ‖geo w n‖) :
    5 * ‖f z‖ ≤ ‖geo z n‖ := by
  have hgeo : Differentiable ℂ fun w : ℂ => geo w n := by
    unfold geo
    exact Differentiable.fun_sum fun i _ => differentiable_id.pow i
  have hd : DiffContOnCl ℂ (fun w => f w / geo w n) (Metric.ball (2 : ℂ) 1) := by
    apply DifferentiableOn.diffContOnCl
    apply hf.differentiableOn.div hgeo.differentiableOn
    intro w hw
    rw [closure_ball _ (by norm_num : (1 : ℝ) ≠ 0), Metric.mem_closedBall, dist_eq_norm] at hw
    exact geo_disk_ne_zero w hw n hn
  have hz' : z ∈ closure (Metric.ball (2 : ℂ) 1) := by
    rwa [closure_ball _ (by norm_num : (1 : ℝ) ≠ 0), Metric.mem_closedBall, dist_eq_norm]
  have hnorm : ‖f z / geo z n‖ ≤ (1 / 5 : ℝ) := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd ?_ hz'
    intro w hw
    rw [frontier_ball _ (by norm_num : (1 : ℝ) ≠ 0), Metric.mem_sphere, dist_eq_norm] at hw
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (geo_disk_ne_zero w hw.le n hn))]
    linarith [h w hw]
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (geo_disk_ne_zero z hz n hn))] at hnorm
  linarith


lemma sin_linear_small (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 12 / 5) : u / 4 ≤ Real.sin u := by
  have hπlo := Real.pi_gt_d2
  have hπhi := Real.pi_lt_d2
  have h₁ : 0 < Real.pi - 12 / 5 := by linarith
  have h₂ : (Real.pi - 12 / 5) ^ 3 ≤ (3 / 4 : ℝ) ^ 3 :=
    pow_le_pow_left₀ h₁.le (by linarith) _
  have hs := Real.sin_gt_sub_cube h₁
  rw [Real.sin_pi_sub] at hs
  have hsin : 3 / 5 ≤ Real.sin (12 / 5) := by linarith
  have hbet : 0 ≤ u / (12 / 5) := by positivity
  have hconc := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_rfl, by linarith⟩)
    (show (12 / 5 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨by norm_num, by linarith⟩)
    (show 0 ≤ 1 - u / (12 / 5) by linarith) hbet (by ring)
  simp only [smul_eq_mul, Real.sin_zero, mul_zero, zero_add] at hconc
  have he : u / (12 / 5) * (12 / 5) = u := by ring
  rw [he] at hconc
  nlinarith only [hconc, mul_le_mul_of_nonneg_left hsin hbet]

lemma sin_late (u : ℝ) (hu0 : 2 ≤ u) (hu1 : u ≤ 11 / 4) : 3 / 8 ≤ Real.sin u := by
  have hπlo := Real.pi_gt_d2
  have hπhi := Real.pi_lt_d2
  have h₁ : 0 < Real.pi - 11 / 4 := by linarith
  have h₂ : (Real.pi - 11 / 4) ^ 3 ≤ (2 / 5 : ℝ) ^ 3 :=
    pow_le_pow_left₀ h₁.le (by linarith) _
  have hs := Real.sin_gt_sub_cube h₁
  rw [Real.sin_pi_sub] at hs
  have hsin : 3 / 8 ≤ Real.sin (11 / 4) := by linarith
  have hsin₀ : 3 / 8 ≤ Real.sin 2 := by
    have := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 2)
    linarith
  have ha : 0 ≤ 1 - (u - 2) / (3 / 4) := by linarith
  have hb : 0 ≤ (u - 2) / (3 / 4) := by positivity
  have hconc := strictConcaveOn_sin_Icc.concaveOn.2
    (show (2 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨by norm_num, by linarith⟩)
    (show (11 / 4 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨by norm_num, by linarith⟩)
    ha hb (by ring)
  simp only [smul_eq_mul] at hconc
  have he : (1 - (u - 2) / (3 / 4)) * 2 + (u - 2) / (3 / 4) * (11 / 4) = u := by ring
  rw [he] at hconc
  nlinarith only [hconc, mul_le_mul_of_nonneg_left hsin₀ ha, mul_le_mul_of_nonneg_left hsin hb]

lemma polar_power_norm (z : ℂ) (n : ℕ) :
    ‖z ^ n - 1‖ ^ 2 = (‖z‖ ^ n - 1) ^ 2 +
      4 * ‖z‖ ^ n * Real.sin ((n : ℝ) * z.arg / 2) ^ 2 := by
  have hpolar : z ^ n = (‖z‖ ^ n : ℝ) * Complex.exp (((n : ℝ) * z.arg : ℝ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z, mul_pow, ← Complex.exp_nat_mul]
    push_cast
    congr 2
    ring
  have hre : (z ^ n).re = ‖z‖ ^ n * Real.cos ((n : ℝ) * z.arg) := by
    simp only [hpolar, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
  have hnorm (w : ℂ) : ‖w - 1‖ ^ 2 = ‖w‖ ^ 2 - 2 * w.re + 1 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, sub_zero]
    ring
  rw [hnorm, norm_pow, hre]
  have hcos := Real.cos_two_mul_eq_one_sub ((n : ℝ) * z.arg / 2)
  rw [show 2 * ((n : ℝ) * z.arg / 2) = (n : ℝ) * z.arg by ring] at hcos
  rw [hcos]
  ring

lemma disk_large_boundary_upper (z : ℂ) (hz : ‖z - 2‖ = 1) (hi : 0 ≤ z.im)
    (n : ℕ) (hn : 24 ≤ n) : 5 * ‖z‖ ≤ ‖geo z n‖ := by
  let d := ‖z - 1‖
  let r := ‖z‖
  let N : ℝ := n
  have hN : 24 ≤ N := by
    change (24 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hn
  have hd : 0 ≤ d := norm_nonneg _
  have hre : 1 ≤ z.re := (disk_coords z hz.le).1
  have hr : 1 ≤ r := hre.trans (Complex.re_le_norm _)
  have ⟨hdEq, hrEq⟩ := disk_boundary_coords z hz
  change d ^ 2 = 2 * (z.re - 1) at hdEq
  change r ^ 2 = 1 + 2 * d ^ 2 at hrEq
  have hδ : 24 * d ≤ N * d := mul_le_mul_of_nonneg_right hN hd
  by_cases hcut : 11 / 2 ≤ N * d
  · have h1 := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 11 / 2) (by positivity)).mpr hcut
    have h2 := (sq_le_sq₀ (by positivity : 0 ≤ 24 * d) (by positivity)).mpr hδ
    apply le_trans _ (disk_radial z hz n (by omega))
    change 5 * r ≤ N * d
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith only [h1, h2, hrEq]
  · have hcut := lt_of_not_ge hcut
    have hsmall : d ≤ 11 / 48 := by linarith
    have hdsq := (sq_le_sq₀ hd (by norm_num : (0 : ℝ) ≤ 11 / 48)).mpr hsmall
    have hrfive : 5 * r ≤ 11 / 2 := by
      apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
      nlinarith only [hrEq, hdsq]
    by_cases he : z = 1
    · simpa [he, geo_at_one] using (show (5 : ℝ) ≤ n by linarith)
    have hdpos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr he)
    let θ := z.arg
    have hθ0 : 0 ≤ θ := Complex.arg_nonneg_iff.mpr hi
    have hθπ : θ < Real.pi / 2 := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith))
    have himEq : z.im ^ 2 = d ^ 2 * (1 - d ^ 2 / 4) := by
      have h1 : d ^ 2 = (z.re - 1) ^ 2 + z.im ^ 2 := by
        rw [show d = ‖z - 1‖ by rfl, Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero, pow_two]
      nlinarith only [h1, congrArg (· ^ 2) hdEq]
    have himle : z.im ≤ d := by
      apply (sq_le_sq₀ hi hd).mp
      nlinarith only [himEq, sq_nonneg (d ^ 2)]
    have hθle : θ ≤ d := by
      apply (Real.le_tan hθ0 hθπ).trans
      rw [show θ = z.arg by rfl, Complex.tan_arg, div_le_iff₀ (by linarith : 0 < z.re)]
      nlinarith only [himle, mul_nonneg hd (sub_nonneg.mpr hre)]
    have hθlo : 11 / 12 * d ≤ θ := by
      apply le_trans _ (Real.sin_le hθ0)
      rw [show θ = z.arg by rfl, Complex.sin_arg, le_div_iff₀ (by linarith : 0 < ‖z‖)]
      apply (sq_le_sq₀ (by positivity) hi).mp
      change (11 / 12 * d * r) ^ 2 ≤ z.im ^ 2
      have hprod := mul_nonneg (sub_nonneg.mpr hdsq) (sq_nonneg d)
      have hrel := congrArg ((d ^ 2) * ·) hrEq
      nlinarith only [himEq, hprod, hrel, sq_nonneg d]
    let u := N * θ / 2
    have hu0 : 0 ≤ u := by positivity
    have hulow : (11 / 12) * (N * d) / 2 ≤ u := by
      dsimp only [u]
      have := mul_le_mul_of_nonneg_left hθlo (by positivity : 0 ≤ N)
      linarith
    have huhi : u ≤ (N * d) / 2 := by
      dsimp only [u]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hθle (by positivity)) (by norm_num)
    have hpow := radial_power r d hr hrEq n (by omega)
    have hpow' : 1 + N * d ^ 2 ≤ r ^ n := hpow
    have hnorm := polar_power_norm z n
    rw [← geo_mul_sub, norm_mul] at hnorm
    change (‖geo z n‖ * d) ^ 2 = (r ^ n - 1) ^ 2 + 4 * r ^ n * Real.sin u ^ 2 at hnorm
    have hnpos : 0 ≤ N * d ^ 2 := by positivity
    have hrpow : 1 ≤ r ^ n := by linarith
    have hsqrad := (sq_le_sq₀ hnpos (by linarith : 0 ≤ r ^ n - 1)).mpr
      (show N * d ^ 2 ≤ r ^ n - 1 by linarith)
    have hsquare : (N * d ^ 2) ^ 2 + 4 * Real.sin u ^ 2 ≤ (‖geo z n‖ * d) ^ 2 := by
      nlinarith only [hnorm, hsqrad, mul_nonneg (sub_nonneg.mpr hrpow) (sq_nonneg (Real.sin u))]
    apply hrfive.trans
    apply le_of_mul_le_mul_right _ hdpos
    by_cases hphase : N * d ≤ 24 / 5
    · have hus := sin_linear_small u hu0 (by linarith)
      have hmain : 11 / 2 * d ≤ 2 * Real.sin u := by linarith
      apply hmain.trans
      apply (sq_le_sq₀ (by linarith) (by positivity)).mp
      nlinarith only [hsquare, sq_nonneg (N * d ^ 2)]
    · have his := sin_late u (by linarith) (by linarith)
      have hisq := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 3 / 8) (by linarith)).mpr his
      have hlate := mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge hphase)) hd
      have hlsq := (sq_le_sq₀ (by positivity : 0 ≤ 24 / 5 * d) (by positivity)).mpr hlate
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      nlinarith only [hsquare, hisq, hlsq, hdsq]

lemma disk_large_boundary (z : ℂ) (hz : ‖z - 2‖ = 1) (n : ℕ) (hn : 24 ≤ n) :
    5 * ‖z‖ ≤ ‖geo z n‖ := by
  by_cases hi : 0 ≤ z.im
  · exact disk_large_boundary_upper z hz hi n hn
  · let w := starRingEnd ℂ z
    have hw : ‖w - 2‖ = 1 := by
      have he : w - 2 = starRingEnd ℂ (z - 2) := by
        rw [map_sub]
        exact congrArg (w - ·) (Complex.conj_ofNat 2).symm
      simpa only [he, Complex.norm_conj] using hz
    have hwi : 0 ≤ w.im := by simpa [w] using (neg_nonneg.mpr (le_of_not_ge hi))
    simpa only [w, Complex.norm_conj, geo_conj] using disk_large_boundary_upper w hw hwi n hn


/-- On the boundary, `x = ‖z‖² - 1` and this is `2^(n+1) * re(z^n)`. -/
def realPowerPoly (x : ℝ) : ℕ → ℝ
  | 0 => 2
  | 1 => 4 + x
  | n + 2 => (4 + x) * realPowerPoly x (n + 1) - 4 * (1 + x) * realPowerPoly x n

lemma realPowerPoly_eq (z : ℂ) (x : ℝ) (hx : 2 * z.re = 2 + x / 2)
    (hr : Complex.normSq z = 1 + x) (n : ℕ) :
    realPowerPoly x n = (2 : ℝ) ^ n * (2 * (z ^ n).re) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [realPowerPoly]
  | one => norm_num [realPowerPoly]; linarith
  | more n h0 h1 =>
    have hrec : (z ^ (n + 2)).re =
        2 * z.re * (z ^ (n + 1)).re - Complex.normSq z * (z ^ n).re := by
      simp only [pow_succ z (n + 1), pow_succ z n, Complex.mul_re, Complex.mul_im,
        Complex.normSq_apply]
      ring
    rw [realPowerPoly, h0, h1, hrec, hx, hr, pow_succ (2 : ℝ) (n + 1), pow_succ (2 : ℝ) n]
    ring

lemma realPowerPoly_0 (x : ℝ) : realPowerPoly x 0 =
      2 := by
  simp [realPowerPoly]

lemma realPowerPoly_1 (x : ℝ) : realPowerPoly x 1 =
      4
      + 1 * x ^ 1 := by
  simp [realPowerPoly]

lemma realPowerPoly_2 (x : ℝ) : realPowerPoly x 2 =
      8
      + 1 * x ^ 2 := by
  rw [realPowerPoly, realPowerPoly_1, realPowerPoly_0]
  ring

lemma realPowerPoly_3 (x : ℝ) : realPowerPoly x 3 =
      16
      + (-12) * x ^ 1
      + 1 * x ^ 3 := by
  rw [realPowerPoly, realPowerPoly_2, realPowerPoly_1]
  ring

lemma realPowerPoly_4 (x : ℝ) : realPowerPoly x 4 =
      32
      + (-64) * x ^ 1
      + (-16) * x ^ 2
      + 1 * x ^ 4 := by
  rw [realPowerPoly, realPowerPoly_3, realPowerPoly_2]
  ring

lemma realPowerPoly_5 (x : ℝ) : realPowerPoly x 5 =
      64
      + (-240) * x ^ 1
      + (-80) * x ^ 2
      + (-20) * x ^ 3
      + 1 * x ^ 5 := by
  rw [realPowerPoly, realPowerPoly_4, realPowerPoly_3]
  ring

lemma realPowerPoly_6 (x : ℝ) : realPowerPoly x 6 =
      128
      + (-768) * x ^ 1
      + (-240) * x ^ 2
      + (-96) * x ^ 3
      + (-24) * x ^ 4
      + 1 * x ^ 6 := by
  rw [realPowerPoly, realPowerPoly_5, realPowerPoly_4]
  ring

lemma realPowerPoly_7 (x : ℝ) : realPowerPoly x 7 =
      256
      + (-2240) * x ^ 1
      + (-448) * x ^ 2
      + (-224) * x ^ 3
      + (-112) * x ^ 4
      + (-28) * x ^ 5
      + 1 * x ^ 7 := by
  rw [realPowerPoly, realPowerPoly_6, realPowerPoly_5]
  ring

lemma realPowerPoly_8 (x : ℝ) : realPowerPoly x 8 =
      512
      + (-6144) * x ^ 1
      + (-192) * x ^ 4
      + (-128) * x ^ 5
      + (-32) * x ^ 6
      + 1 * x ^ 8 := by
  rw [realPowerPoly, realPowerPoly_7, realPowerPoly_6]
  ring

lemma realPowerPoly_9 (x : ℝ) : realPowerPoly x 9 =
      1024
      + (-16128) * x ^ 1
      + 4608 * x ^ 2
      + 2688 * x ^ 3
      + 576 * x ^ 4
      + (-144) * x ^ 5
      + (-144) * x ^ 6
      + (-36) * x ^ 7
      + 1 * x ^ 9 := by
  rw [realPowerPoly, realPowerPoly_8, realPowerPoly_7]
  ring

lemma realPowerPoly_10 (x : ℝ) : realPowerPoly x 10 =
      2048
      + (-40960) * x ^ 1
      + 26880 * x ^ 2
      + 15360 * x ^ 3
      + 5760 * x ^ 4
      + 1280 * x ^ 5
      + (-80) * x ^ 6
      + (-160) * x ^ 7
      + (-40) * x ^ 8
      + 1 * x ^ 10 := by
  rw [realPowerPoly, realPowerPoly_9, realPowerPoly_8]
  ring

lemma realPowerPoly_11 (x : ℝ) : realPowerPoly x 11 =
      4096
      + (-101376) * x ^ 1
      + 112640 * x ^ 2
      + 59136 * x ^ 3
      + 25344 * x ^ 4
      + 9152 * x ^ 5
      + 2112 * x ^ 6
      + (-176) * x ^ 8
      + (-44) * x ^ 9
      + 1 * x ^ 11 := by
  rw [realPowerPoly, realPowerPoly_10, realPowerPoly_9]
  ring

lemma realPowerPoly_12 (x : ℝ) : realPowerPoly x 12 =
      8192
      + (-245760) * x ^ 1
      + 405504 * x ^ 2
      + 180224 * x ^ 3
      + 76032 * x ^ 4
      + 33792 * x ^ 5
      + 12800 * x ^ 6
      + 3072 * x ^ 7
      + 96 * x ^ 8
      + (-192) * x ^ 9
      + (-48) * x ^ 10
      + 1 * x ^ 12 := by
  rw [realPowerPoly, realPowerPoly_11, realPowerPoly_10]
  ring

lemma realPowerPoly_13 (x : ℝ) : realPowerPoly x 13 =
      16384
      + (-585728) * x ^ 1
      + 1331200 * x ^ 2
      + 439296 * x ^ 3
      + 146432 * x ^ 4
      + 73216 * x ^ 5
      + 39936 * x ^ 6
      + 16640 * x ^ 7
      + 4160 * x ^ 8
      + 208 * x ^ 9
      + (-208) * x ^ 10
      + (-52) * x ^ 11
      + 1 * x ^ 13 := by
  rw [realPowerPoly, realPowerPoly_12, realPowerPoly_11]
  ring

lemma realPowerPoly_14 (x : ℝ) : realPowerPoly x 14 =
      32768
      + (-1376256) * x ^ 1
      + 4100096 * x ^ 2
      + 745472 * x ^ 3
      + 46592 * x ^ 6
      + 43008 * x ^ 7
      + 20608 * x ^ 8
      + 5376 * x ^ 9
      + 336 * x ^ 10
      + (-224) * x ^ 11
      + (-56) * x ^ 12
      + 1 * x ^ 14 := by
  rw [realPowerPoly, realPowerPoly_13, realPowerPoly_12]
  ring

lemma realPowerPoly_15 (x : ℝ) : realPowerPoly x 15 =
      65536
      + (-3194880) * x ^ 1
      + 12042240 * x ^ 2
      + (-1597440) * x ^ 4
      + (-878592) * x ^ 5
      + (-266240) * x ^ 6
      + (-7680) * x ^ 7
      + 42240 * x ^ 8
      + 24640 * x ^ 9
      + 6720 * x ^ 10
      + 480 * x ^ 11
      + (-240) * x ^ 12
      + (-60) * x ^ 13
      + 1 * x ^ 15 := by
  rw [realPowerPoly, realPowerPoly_14, realPowerPoly_13]
  ring

lemma realPowerPoly_16 (x : ℝ) : realPowerPoly x 16 =
      131072
      + (-7340032) * x ^ 1
      + 34078720 * x ^ 2
      + (-7340032) * x ^ 3
      + (-9371648) * x ^ 4
      + (-5111808) * x ^ 5
      + (-2129920) * x ^ 6
      + (-655360) * x ^ 7
      + (-93184) * x ^ 8
      + 36864 * x ^ 9
      + 28672 * x ^ 10
      + 8192 * x ^ 11
      + 640 * x ^ 12
      + (-256) * x ^ 13
      + (-64) * x ^ 14
      + 1 * x ^ 16 := by
  rw [realPowerPoly, realPowerPoly_15, realPowerPoly_14]
  ring

lemma realPowerPoly_17 (x : ℝ) : realPowerPoly x 17 =
      262144
      + (-16711680) * x ^ 1
      + 93585408 * x ^ 2
      + (-43450368) * x ^ 3
      + (-38436864) * x ^ 4
      + (-19914752) * x ^ 5
      + (-9052160) * x ^ 6
      + (-3655680) * x ^ 7
      + (-1166336) * x ^ 8
      + (-213248) * x ^ 9
      + 26112 * x ^ 10
      + 32640 * x ^ 11
      + 9792 * x ^ 12
      + 816 * x ^ 13
      + (-272) * x ^ 14
      + (-68) * x ^ 15
      + 1 * x ^ 17 := by
  rw [realPowerPoly, realPowerPoly_16, realPowerPoly_15]
  ring

lemma realPowerPoly_18 (x : ℝ) : realPowerPoly x 18 =
      524288
      + (-37748736) * x ^ 1
      + 250675200 * x ^ 2
      + (-187170816) * x ^ 3
      + (-130351104) * x ^ 4
      + (-60162048) * x ^ 5
      + (-27156480) * x ^ 6
      + (-12533760) * x ^ 7
      + (-5326848) * x ^ 8
      + (-1794048) * x ^ 9
      + (-370944) * x ^ 10
      + 9216 * x ^ 11
      + 36480 * x ^ 12
      + 11520 * x ^ 13
      + 1008 * x ^ 14
      + (-288) * x ^ 15
      + (-72) * x ^ 16
      + 1 * x ^ 18 := by
  rw [realPowerPoly, realPowerPoly_17, realPowerPoly_16]
  ring

lemma realPowerPoly_19 (x : ℝ) : realPowerPoly x 19 =
      1048576
      + (-84672512) * x ^ 1
      + 657457152 * x ^ 2
      + (-698548224) * x ^ 3
      + (-381026304) * x ^ 4
      + (-137592832) * x ^ 5
      + (-52920320) * x ^ 6
      + (-26460160) * x ^ 7
      + (-14553088) * x ^ 8
      + (-6984704) * x ^ 9
      + (-2529280) * x ^ 10
      + (-569088) * x ^ 11
      + (-14592) * x ^ 12
      + 40128 * x ^ 13
      + 13376 * x ^ 14
      + 1216 * x ^ 15
      + (-304) * x ^ 16
      + (-76) * x ^ 17
      + 1 * x ^ 19 := by
  rw [realPowerPoly, realPowerPoly_18, realPowerPoly_17]
  ring

lemma realPowerPoly_20 (x : ℝ) : realPowerPoly x 20 =
      2097152
      + (-188743680) * x ^ 1
      + 1693450240 * x ^ 2
      + (-2390753280) * x ^ 3
      + (-952565760) * x ^ 4
      + (-169345024) * x ^ 5
      + (-13230080) * x ^ 8
      + (-14008320) * x ^ 9
      + (-8441856) * x ^ 10
      + (-3358720) * x ^ 11
      + (-810240) * x ^ 12
      + (-46080) * x ^ 13
      + 43520 * x ^ 14
      + 15360 * x ^ 15
      + 1440 * x ^ 16
      + (-320) * x ^ 17
      + (-80) * x ^ 18
      + 1 * x ^ 20 := by
  rw [realPowerPoly, realPowerPoly_19, realPowerPoly_18]
  ring

lemma realPowerPoly_21 (x : ℝ) : realPowerPoly x 21 =
      4194304
      + (-418381824) * x ^ 1
      + 4293918720 * x ^ 2
      + (-7705198592) * x ^ 3
      + (-1882718208) * x ^ 4
      + 444530688 * x ^ 5
      + 592707584 * x ^ 6
      + 317521920 * x ^ 7
      + 111132672 * x ^ 8
      + 16887808 * x ^ 9
      + (-9719808) * x ^ 10
      + (-9483264) * x ^ 11
      + (-4264960) * x ^ 12
      + (-1096704) * x ^ 13
      + (-86016) * x ^ 14
      + 46592 * x ^ 15
      + 17472 * x ^ 16
      + 1680 * x ^ 17
      + (-336) * x ^ 18
      + (-84) * x ^ 19
      + 1 * x ^ 21 := by
  rw [realPowerPoly, realPowerPoly_20, realPowerPoly_19]
  ring

lemma realPowerPoly_22 (x : ℝ) : realPowerPoly x 22 =
      8388608
      + (-922746880) * x ^ 1
      + 10738466816 * x ^ 2
      + (-23737663488) * x ^ 3
      + (-1862795264) * x ^ 4
      + 4383047680 * x ^ 5
      + 3492741120 * x ^ 6
      + 1862795264 * x ^ 7
      + 814972928 * x ^ 8
      + 287637504 * x ^ 9
      + 67809280 * x ^ 10
      + (-450560) * x ^ 11
      + (-9867264) * x ^ 12
      + (-5226496) * x ^ 13
      + (-1430528) * x ^ 14
      + (-135168) * x ^ 15
      + 49280 * x ^ 16
      + 19712 * x ^ 17
      + 1936 * x ^ 18
      + (-352) * x ^ 19
      + (-88) * x ^ 20
      + 1 * x ^ 22 := by
  rw [realPowerPoly, realPowerPoly_21, realPowerPoly_20]
  ring

lemma realPowerPoly_23 (x : ℝ) : realPowerPoly x 23 =
      16777216
      + (-2025848832) * x ^ 1
      + 26528972800 * x ^ 2
      + (-70567067648) * x ^ 3
      + 7162822656 * x ^ 4
      + 21422145536 * x ^ 5
      + 14205059072 * x ^ 6
      + 7303004160 * x ^ 7
      + 3408068608 * x ^ 8
      + 1453441024 * x ^ 9
      + 530202624 * x ^ 10
      + 142819328 * x ^ 11
      + 15073280 * x ^ 12
      + (-9326592) * x ^ 13
      + (-6217728) * x ^ 14
      + (-1813504) * x ^ 15
      + (-194304) * x ^ 16
      + 51520 * x ^ 17
      + 22080 * x ^ 18
      + 2208 * x ^ 19
      + (-368) * x ^ 20
      + (-92) * x ^ 21
      + 1 * x ^ 23 := by
  rw [realPowerPoly, realPowerPoly_22, realPowerPoly_21]
  ring

lemma geoBound_5_0 (x : ℝ) (hx₁ : 0 ≤ x) (hx₂ : x ≤ 8) :
    (2 : ℝ) ^ 5 * ((1 + x) ^ 5 + 1) - realPowerPoly x 5 ≥
      (2 : ℝ) ^ 4 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 0 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 8 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 21760 * (x - 0) ^ 2 * (8 - x) ^ 2
      + 125440 * (x - 0) ^ 3 * (8 - x) ^ 1
      + 230656 * (x - 0) ^ 4 * (8 - x) ^ 0 := by positivity
  have hp : 0 ≤ 340 * x ^ 2
      + 160 * x ^ 3
      + 31 * x ^ 4 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 4096 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_5]
  linarith only [hxp]

lemma geoBound_5 (x : ℝ) (hx₁ : 0 ≤ x) (hx₂ : x ≤ 8) :
    (2 : ℝ) ^ 5 * ((1 + x) ^ 5 + 1) - realPowerPoly x 5 ≥
      (2 : ℝ) ^ 4 * (x * (25 * (1 + x))) := by
  exact geoBound_5_0 x (by linarith) hx₂

lemma geoBound_6_0 (x : ℝ) (hx₁ : 0 ≤ x) (hx₂ : x ≤ 8) :
    (2 : ℝ) ^ 6 * ((1 + x) ^ 6 + 1) - realPowerPoly x 6 ≥
      (2 : ℝ) ^ 5 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 0 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 8 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 352 * (x - 0) ^ 0 * (8 - x) ^ 5
      + 4960 * (x - 0) ^ 1 * (8 - x) ^ 4
      + 104384 * (x - 0) ^ 2 * (8 - x) ^ 3
      + 790720 * (x - 0) ^ 3 * (8 - x) ^ 2
      + 2859232 * (x - 0) ^ 4 * (8 - x) ^ 1
      + 4232672 * (x - 0) ^ 5 * (8 - x) ^ 0 := by positivity
  have hp : 0 ≤ 352
      + 400 * x ^ 1
      + 1376 * x ^ 2
      + 984 * x ^ 3
      + 384 * x ^ 4
      + 63 * x ^ 5 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 32768 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_6]
  linarith only [hxp]

lemma geoBound_6 (x : ℝ) (hx₁ : 0 ≤ x) (hx₂ : x ≤ 8) :
    (2 : ℝ) ^ 6 * ((1 + x) ^ 6 + 1) - realPowerPoly x 6 ≥
      (2 : ℝ) ^ 5 * (x * (25 * (1 + x))) := by
  exact geoBound_6_0 x (by linarith) hx₂

lemma geoBound_7_0 (x : ℝ) (hx₁ : 0 ≤ x) (hx₂ : x ≤ 8) :
    (2 : ℝ) ^ 7 * ((1 + x) ^ 7 + 1) - realPowerPoly x 7 ≥
      (2 : ℝ) ^ 6 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 0 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 8 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 1536 * (x - 0) ^ 0 * (8 - x) ^ 6
      + 21504 * (x - 0) ^ 1 * (8 - x) ^ 5
      + 385536 * (x - 0) ^ 2 * (8 - x) ^ 4
      + 3708928 * (x - 0) ^ 3 * (8 - x) ^ 3
      + 20130304 * (x - 0) ^ 4 * (8 - x) ^ 2
      + 59937792 * (x - 0) ^ 5 * (8 - x) ^ 1
      + 76443136 * (x - 0) ^ 6 * (8 - x) ^ 0 := by positivity
  have hp : 0 ≤ 1536
      + 1536 * x ^ 1
      + 4704 * x ^ 2
      + 4592 * x ^ 3
      + 2716 * x ^ 4
      + 896 * x ^ 5
      + 127 * x ^ 6 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 262144 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_7]
  linarith only [hxp]

lemma geoBound_7 (x : ℝ) (hx₁ : 0 ≤ x) (hx₂ : x ≤ 8) :
    (2 : ℝ) ^ 7 * ((1 + x) ^ 7 + 1) - realPowerPoly x 7 ≥
      (2 : ℝ) ^ 6 * (x * (25 * (1 + x))) := by
  exact geoBound_7_0 x (by linarith) hx₂

lemma geoBound_8_0 (x : ℝ) (hx₁ : 0 ≤ x) (hx₂ : x ≤ 8) :
    (2 : ℝ) ^ 8 * ((1 + x) ^ 8 + 1) - realPowerPoly x 8 ≥
      (2 : ℝ) ^ 7 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 0 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 8 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 4992 * (x - 0) ^ 0 * (8 - x) ^ 7
      + 66688 * (x - 0) ^ 1 * (8 - x) ^ 6
      + 1212800 * (x - 0) ^ 2 * (8 - x) ^ 5
      + 14511744 * (x - 0) ^ 3 * (8 - x) ^ 4
      + 106322560 * (x - 0) ^ 4 * (8 - x) ^ 3
      + 479059328 * (x - 0) ^ 5 * (8 - x) ^ 2
      + 1228370048 * (x - 0) ^ 6 * (8 - x) ^ 1
      + 1377046400 * (x - 0) ^ 7 * (8 - x) ^ 0 := by positivity
  have hp : 0 ≤ 4992
      + 3968 * x ^ 1
      + 14336 * x ^ 2
      + 18112 * x ^ 3
      + 14464 * x ^ 4
      + 7200 * x ^ 5
      + 2048 * x ^ 6
      + 255 * x ^ 7 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 2097152 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_8]
  linarith only [hxp]

lemma geoBound_8 (x : ℝ) (hx₁ : 0 ≤ x) (hx₂ : x ≤ 8) :
    (2 : ℝ) ^ 8 * ((1 + x) ^ 8 + 1) - realPowerPoly x 8 ≥
      (2 : ℝ) ^ 7 * (x * (25 * (1 + x))) := by
  exact geoBound_8_0 x (by linarith) hx₂

lemma geoBound_9_0 (x : ℝ) (hx₁ : 0 ≤ x) (hx₂ : x ≤ 8) :
    (2 : ℝ) ^ 9 * ((1 + x) ^ 9 + 1) - realPowerPoly x 9 ≥
      (2 : ℝ) ^ 8 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 0 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 8 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 14336 * (x - 0) ^ 0 * (8 - x) ^ 8
      + 174080 * (x - 0) ^ 1 * (8 - x) ^ 7
      + 3397632 * (x - 0) ^ 2 * (8 - x) ^ 6
      + 50268160 * (x - 0) ^ 3 * (8 - x) ^ 5
      + 470296576 * (x - 0) ^ 4 * (8 - x) ^ 4
      + 2855172096 * (x - 0) ^ 5 * (8 - x) ^ 3
      + 11039983616 * (x - 0) ^ 6 * (8 - x) ^ 2
      + 24827254784 * (x - 0) ^ 7 * (8 - x) ^ 1
      + 24792334336 * (x - 0) ^ 8 * (8 - x) ^ 0 := by positivity
  have hp : 0 ≤ 14336
      + 7424 * x ^ 1
      + 40320 * x ^ 2
      + 63936 * x ^ 3
      + 64656 * x ^ 4
      + 43152 * x ^ 5
      + 18468 * x ^ 6
      + 4608 * x ^ 7
      + 511 * x ^ 8 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 16777216 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_9]
  linarith only [hxp]

lemma geoBound_9 (x : ℝ) (hx₁ : 0 ≤ x) (hx₂ : x ≤ 8) :
    (2 : ℝ) ^ 9 * ((1 + x) ^ 9 + 1) - realPowerPoly x 9 ≥
      (2 : ℝ) ^ 8 * (x * (25 * (1 + x))) := by
  exact geoBound_9_0 x (by linarith) hx₂

lemma geoBound_10_0 (x : ℝ) (hx₁ : 0 ≤ x) (hx₂ : x ≤ 8) :
    (2 : ℝ) ^ 10 * ((1 + x) ^ 10 + 1) - realPowerPoly x 10 ≥
      (2 : ℝ) ^ 9 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 0 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 8 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 38400 * (x - 0) ^ 0 * (8 - x) ^ 9
      + 396800 * (x - 0) ^ 1 * (8 - x) ^ 8
      + 8673280 * (x - 0) ^ 2 * (8 - x) ^ 7
      + 159979520 * (x - 0) ^ 3 * (8 - x) ^ 6
      + 1846842368 * (x - 0) ^ 4 * (8 - x) ^ 5
      + 14164198400 * (x - 0) ^ 5 * (8 - x) ^ 4
      + 73357588480 * (x - 0) ^ 6 * (8 - x) ^ 3
      + 248049367040 * (x - 0) ^ 7 * (8 - x) ^ 2
      + 496149235200 * (x - 0) ^ 8 * (8 - x) ^ 1
      + 446293171712 * (x - 0) ^ 9 * (8 - x) ^ 0 := by positivity
  have hp : 0 ≤ 38400
      + 6400 * x ^ 1
      + 107520 * x ^ 2
      + 209280 * x ^ 3
      + 256768 * x ^ 4
      + 215120 * x ^ 5
      + 123040 * x ^ 6
      + 46120 * x ^ 7
      + 10240 * x ^ 8
      + 1023 * x ^ 9 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 134217728 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_10]
  linarith only [hxp]

lemma geoBound_10 (x : ℝ) (hx₁ : 0 ≤ x) (hx₂ : x ≤ 8) :
    (2 : ℝ) ^ 10 * ((1 + x) ^ 10 + 1) - realPowerPoly x 10 ≥
      (2 : ℝ) ^ 9 * (x * (25 * (1 + x))) := by
  exact geoBound_10_0 x (by linarith) hx₂

lemma geoBound_11_0 (x : ℝ) (hx₁ : 0 ≤ x) (hx₂ : x ≤ 8) :
    (2 : ℝ) ^ 11 * ((1 + x) ^ 11 + 1) - realPowerPoly x 11 ≥
      (2 : ℝ) ^ 10 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 0 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 8 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 98304 * (x - 0) ^ 0 * (8 - x) ^ 10
      + 778240 * (x - 0) ^ 1 * (8 - x) ^ 9
      + 20422656 * (x - 0) ^ 2 * (8 - x) ^ 8
      + 480215040 * (x - 0) ^ 3 * (8 - x) ^ 7
      + 6672449536 * (x - 0) ^ 4 * (8 - x) ^ 6
      + 61955653632 * (x - 0) ^ 5 * (8 - x) ^ 5
      + 402314280960 * (x - 0) ^ 6 * (8 - x) ^ 4
      + 1816470847488 * (x - 0) ^ 7 * (8 - x) ^ 3
      + 5455056732160 * (x - 0) ^ 8 * (8 - x) ^ 2
      + 9820667305984 * (x - 0) ^ 9 * (8 - x) ^ 1
      + 8033460330496 * (x - 0) ^ 10 * (8 - x) ^ 0 := by positivity
  have hp : 0 ≤ 98304
      + (-25600) * x ^ 1
      + 278784 * x ^ 2
      + 650496 * x ^ 3
      + 937024 * x ^ 4
      + 944064 * x ^ 5
      + 675840 * x ^ 6
      + 338096 * x ^ 7
      + 112684 * x ^ 8
      + 22528 * x ^ 9
      + 2047 * x ^ 10 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 1073741824 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_11]
  linarith only [hxp]

lemma geoBound_11 (x : ℝ) (hx₁ : 0 ≤ x) (hx₂ : x ≤ 8) :
    (2 : ℝ) ^ 11 * ((1 + x) ^ 11 + 1) - realPowerPoly x 11 ≥
      (2 : ℝ) ^ 10 * (x * (25 * (1 + x))) := by
  exact geoBound_11_0 x (by linarith) hx₂

lemma geoBound_12_0 (x : ℝ) (hx₁ : 0 ≤ x) (hx₂ : x ≤ 8) :
    (2 : ℝ) ^ 12 * ((1 + x) ^ 12 + 1) - realPowerPoly x 12 ≥
      (2 : ℝ) ^ 11 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 0 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 8 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 243712 * (x - 0) ^ 0 * (8 - x) ^ 11
      + 1189888 * (x - 0) ^ 1 * (8 - x) ^ 10
      + 44632064 * (x - 0) ^ 2 * (8 - x) ^ 9
      + 1387517952 * (x - 0) ^ 3 * (8 - x) ^ 8
      + 22704893952 * (x - 0) ^ 4 * (8 - x) ^ 7
      + 247293317120 * (x - 0) ^ 5 * (8 - x) ^ 6
      + 1928819970048 * (x - 0) ^ 6 * (8 - x) ^ 5
      + 10889515610112 * (x - 0) ^ 7 * (8 - x) ^ 4
      + 43616618387456 * (x - 0) ^ 8 * (8 - x) ^ 3
      + 117821406496768 * (x - 0) ^ 9 * (8 - x) ^ 2
      + 192819011872768 * (x - 0) ^ 10 * (8 - x) ^ 1
      + 144603378022400 * (x - 0) ^ 11 * (8 - x) ^ 0 := by positivity
  have hp : 0 ≤ 243712
      + (-186368) * x ^ 1
      + 720896 * x ^ 2
      + 1951488 * x ^ 3
      + 3210240 * x ^ 4
      + 3771904 * x ^ 5
      + 3240960 * x ^ 6
      + 2027424 * x ^ 7
      + 901312 * x ^ 8
      + 270384 * x ^ 9
      + 49152 * x ^ 10
      + 4095 * x ^ 11 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 8589934592 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_12]
  linarith only [hxp]

lemma geoBound_12 (x : ℝ) (hx₁ : 0 ≤ x) (hx₂ : x ≤ 8) :
    (2 : ℝ) ^ 12 * ((1 + x) ^ 12 + 1) - realPowerPoly x 12 ≥
      (2 : ℝ) ^ 11 * (x * (25 * (1 + x))) := by
  exact geoBound_12_0 x (by linarith) hx₂

lemma geoBound_13_0 (x : ℝ) (hx₁ : 0 ≤ x) (hx₂ : x ≤ 8) :
    (2 : ℝ) ^ 13 * ((1 + x) ^ 13 + 1) - realPowerPoly x 13 ≥
      (2 : ℝ) ^ 12 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 0 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 8 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 589824 * (x - 0) ^ 0 * (8 - x) ^ 12
      + 720896 * (x - 0) ^ 1 * (8 - x) ^ 11
      + 90832896 * (x - 0) ^ 2 * (8 - x) ^ 10
      + 3922395136 * (x - 0) ^ 3 * (8 - x) ^ 9
      + 73925722112 * (x - 0) ^ 4 * (8 - x) ^ 8
      + 920655364096 * (x - 0) ^ 5 * (8 - x) ^ 7
      + 8365581533184 * (x - 0) ^ 6 * (8 - x) ^ 6
      + 56630136668160 * (x - 0) ^ 7 * (8 - x) ^ 5
      + 283455552421888 * (x - 0) ^ 8 * (8 - x) ^ 4
      + 1020919048765440 * (x - 0) ^ 9 * (8 - x) ^ 3
      + 2506393527648256 * (x - 0) ^ 10 * (8 - x) ^ 2
      + 3759801023004672 * (x - 0) ^ 11 * (8 - x) ^ 1
      + 2602867342114816 * (x - 0) ^ 12 * (8 - x) ^ 0 := by positivity
  have hp : 0 ≤ 589824
      + (-794624) * x ^ 1
      + 1903616 * x ^ 2
      + 5710848 * x ^ 3
      + 10469888 * x ^ 4
      + 14017536 * x ^ 5
      + 14040832 * x ^ 6
      + 10538944 * x ^ 7
      + 5857072 * x ^ 8
      + 2343120 * x ^ 9
      + 639028 * x ^ 10
      + 106496 * x ^ 11
      + 8191 * x ^ 12 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 68719476736 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_13]
  linarith only [hxp]

lemma geoBound_13 (x : ℝ) (hx₁ : 0 ≤ x) (hx₂ : x ≤ 8) :
    (2 : ℝ) ^ 13 * ((1 + x) ^ 13 + 1) - realPowerPoly x 13 ≥
      (2 : ℝ) ^ 12 * (x * (25 * (1 + x))) := by
  exact geoBound_13_0 x (by linarith) hx₂

lemma geoBound_14_0 (x : ℝ) (hx₁ : 0 ≤ x) (hx₂ : x ≤ 4) :
    (2 : ℝ) ^ 14 * ((1 + x) ^ 14 + 1) - realPowerPoly x 14 ≥
      (2 : ℝ) ^ 13 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 0 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 4 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 1400832 * (x - 0) ^ 0 * (4 - x) ^ 13
      + 6955008 * (x - 0) ^ 1 * (4 - x) ^ 12
      + 57688064 * (x - 0) ^ 2 * (4 - x) ^ 11
      + 1625800704 * (x - 0) ^ 3 * (4 - x) ^ 10
      + 22010667008 * (x - 0) ^ 4 * (4 - x) ^ 9
      + 183147913216 * (x - 0) ^ 5 * (4 - x) ^ 8
      + 1082104315904 * (x - 0) ^ 6 * (4 - x) ^ 7
      + 4782469840896 * (x - 0) ^ 7 * (4 - x) ^ 6
      + 15989601705984 * (x - 0) ^ 8 * (4 - x) ^ 5
      + 40011954053120 * (x - 0) ^ 9 * (4 - x) ^ 4
      + 72775346307072 * (x - 0) ^ 10 * (4 - x) ^ 3
      + 90985086435328 * (x - 0) ^ 11 * (4 - x) ^ 2
      + 69995097153536 * (x - 0) ^ 12 * (4 - x) ^ 1
      + 24999372759040 * (x - 0) ^ 13 * (4 - x) ^ 0 := by positivity
  have hp : 0 ≤ 1400832
      + (-2813952) * x ^ 1
      + 5218304 * x ^ 2
      + 16400384 * x ^ 3
      + 32800768 * x ^ 4
      + 49154560 * x ^ 5
      + 56186880 * x ^ 6
      + 49180544 * x ^ 7
      + 32795392 * x ^ 8
      + 16400048 * x ^ 9
      + 5964000 * x ^ 10
      + 1491000 * x ^ 11
      + 229376 * x ^ 12
      + 16383 * x ^ 13 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 67108864 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_14]
  linarith only [hxp]

lemma geoBound_14_1 (x : ℝ) (hx₁ : 4 ≤ x) (hx₂ : x ≤ 8) :
    (2 : ℝ) ^ 14 * ((1 + x) ^ 14 + 1) - realPowerPoly x 14 ≥
      (2 : ℝ) ^ 13 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 4 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 8 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 24999372759040 * (x - 4) ^ 0 * (8 - x) ^ 13
      + 579988594581504 * (x - 4) ^ 1 * (8 - x) ^ 12
      + 6210907055570944 * (x - 4) ^ 2 * (8 - x) ^ 11
      + 40648755779420160 * (x - 4) ^ 3 * (8 - x) ^ 10
      + 181402677416878080 * (x - 4) ^ 4 * (8 - x) ^ 9
      + 582917975582908416 * (x - 4) ^ 5 * (8 - x) ^ 8
      + 1387622965779529728 * (x - 4) ^ 6 * (8 - x) ^ 7
      + 2477593586980323328 * (x - 4) ^ 7 * (8 - x) ^ 6
      + 3318046698898677760 * (x - 4) ^ 8 * (8 - x) ^ 5
      + 3291796884590927872 * (x - 4) ^ 9 * (8 - x) ^ 4
      + 2351512388690624512 * (x - 4) ^ 10 * (8 - x) ^ 3
      + 1145409166547959808 * (x - 4) ^ 11 * (8 - x) ^ 2
      + 340976272772440064 * (x - 4) ^ 12 * (8 - x) ^ 1
      + 46851651354877952 * (x - 4) ^ 13 * (8 - x) ^ 0 := by positivity
  have hp : 0 ≤ 1400832
      + (-2813952) * x ^ 1
      + 5218304 * x ^ 2
      + 16400384 * x ^ 3
      + 32800768 * x ^ 4
      + 49154560 * x ^ 5
      + 56186880 * x ^ 6
      + 49180544 * x ^ 7
      + 32795392 * x ^ 8
      + 16400048 * x ^ 9
      + 5964000 * x ^ 10
      + 1491000 * x ^ 11
      + 229376 * x ^ 12
      + 16383 * x ^ 13 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 67108864 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_14]
  linarith only [hxp]

lemma geoBound_14 (x : ℝ) (hx₁ : 0 ≤ x) (hx₂ : x ≤ 8) :
    (2 : ℝ) ^ 14 * ((1 + x) ^ 14 + 1) - realPowerPoly x 14 ≥
      (2 : ℝ) ^ 13 * (x * (25 * (1 + x))) := by
  by_cases h0 : x ≤ 4
  · exact geoBound_14_0 x (by linarith) h0
  have h0 := le_of_lt (lt_of_not_ge h0)
  exact geoBound_14_1 x (by linarith) hx₂

lemma geoBound_15_0 (x : ℝ) (hx₁ : 0 ≤ x) (hx₂ : x ≤ 4) :
    (2 : ℝ) ^ 15 * ((1 + x) ^ 15 + 1) - realPowerPoly x 15 ≥
      (2 : ℝ) ^ 14 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 0 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 4 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 3276800 * (x - 0) ^ 0 * (4 - x) ^ 14
      + 9830400 * (x - 0) ^ 1 * (4 - x) ^ 13
      + 68157440 * (x - 0) ^ 2 * (4 - x) ^ 12
      + 4208721920 * (x - 0) ^ 3 * (4 - x) ^ 11
      + 66744877056 * (x - 0) ^ 4 * (4 - x) ^ 10
      + 618707681280 * (x - 0) ^ 5 * (4 - x) ^ 9
      + 4092084879360 * (x - 0) ^ 6 * (4 - x) ^ 8
      + 20586139484160 * (x - 0) ^ 7 * (4 - x) ^ 7
      + 80114642452480 * (x - 0) ^ 8 * (4 - x) ^ 6
      + 240295491534848 * (x - 0) ^ 9 * (4 - x) ^ 5
      + 546026933452800 * (x - 0) ^ 10 * (4 - x) ^ 4
      + 909980146073600 * (x - 0) ^ 11 * (4 - x) ^ 3
      + 1049967442657280 * (x - 0) ^ 12 * (4 - x) ^ 2
      + 749985149091840 * (x - 0) ^ 13 * (4 - x) ^ 1
      + 249997757251584 * (x - 0) ^ 14 * (4 - x) ^ 0 := by positivity
  have hp : 0 ≤ 3276800
      + (-9011200) * x ^ 1
      + 14909440 * x ^ 2
      + 46325760 * x ^ 3
      + 99280896 * x ^ 4
      + 164270080 * x ^ 5
      + 210869760 * x ^ 6
      + 210819840 * x ^ 7
      + 163979200 * x ^ 8
      + 98395584 * x ^ 9
      + 44727840 * x ^ 10
      + 14909680 * x ^ 11
      + 3440700 * x ^ 12
      + 491520 * x ^ 13
      + 32767 * x ^ 14 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 268435456 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_15]
  linarith only [hxp]

lemma geoBound_15_1 (x : ℝ) (hx₁ : 4 ≤ x) (hx₂ : x ≤ 8) :
    (2 : ℝ) ^ 15 * ((1 + x) ^ 15 + 1) - realPowerPoly x 15 ≥
      (2 : ℝ) ^ 14 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 4 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 8 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 249997757251584 * (x - 4) ^ 0 * (8 - x) ^ 14
      + 6249952053952512 * (x - 4) ^ 1 * (8 - x) ^ 13
      + 72549537205846016 * (x - 4) ^ 2 * (8 - x) ^ 12
      + 518287341077659648 * (x - 4) ^ 3 * (8 - x) ^ 11
      + 2545715927600594944 * (x - 4) ^ 4 * (8 - x) ^ 10
      + 9094453525072969728 * (x - 4) ^ 5 * (8 - x) ^ 9
      + 24368788578342928384 * (x - 4) ^ 6 * (8 - x) ^ 8
      + 49753170004640530432 * (x - 4) ^ 7 * (8 - x) ^ 7
      + 77777126680666832896 * (x - 4) ^ 8 * (8 - x) ^ 6
      + 92642736686023180288 * (x - 4) ^ 9 * (8 - x) ^ 5
      + 82767384961877671936 * (x - 4) ^ 10 * (8 - x) ^ 4
      + 53781261612518473728 * (x - 4) ^ 11 * (8 - x) ^ 3
      + 24027109503891144704 * (x - 4) ^ 12 * (8 - x) ^ 2
      + 6606087229640671232 * (x - 4) ^ 13 * (8 - x) ^ 1
      + 843329959509753856 * (x - 4) ^ 14 * (8 - x) ^ 0 := by positivity
  have hp : 0 ≤ 3276800
      + (-9011200) * x ^ 1
      + 14909440 * x ^ 2
      + 46325760 * x ^ 3
      + 99280896 * x ^ 4
      + 164270080 * x ^ 5
      + 210869760 * x ^ 6
      + 210819840 * x ^ 7
      + 163979200 * x ^ 8
      + 98395584 * x ^ 9
      + 44727840 * x ^ 10
      + 14909680 * x ^ 11
      + 3440700 * x ^ 12
      + 491520 * x ^ 13
      + 32767 * x ^ 14 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 268435456 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_15]
  linarith only [hxp]

lemma geoBound_15 (x : ℝ) (hx₁ : 0 ≤ x) (hx₂ : x ≤ 8) :
    (2 : ℝ) ^ 15 * ((1 + x) ^ 15 + 1) - realPowerPoly x 15 ≥
      (2 : ℝ) ^ 14 * (x * (25 * (1 + x))) := by
  by_cases h0 : x ≤ 4
  · exact geoBound_15_0 x (by linarith) h0
  have h0 := le_of_lt (lt_of_not_ge h0)
  exact geoBound_15_1 x (by linarith) hx₂

lemma geoBound_16_0 (x : ℝ) (hx₁ : 0 ≤ x) (hx₂ : x ≤ 2) :
    (2 : ℝ) ^ 16 * ((1 + x) ^ 16 + 1) - realPowerPoly x 16 ≥
      (2 : ℝ) ^ 15 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 0 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 2 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 7569408 * (x - 0) ^ 0 * (2 - x) ^ 15
      + 59473920 * (x - 0) ^ 1 * (2 - x) ^ 14
      + 214007808 * (x - 0) ^ 2 * (2 - x) ^ 13
      + 1843232768 * (x - 0) ^ 3 * (2 - x) ^ 12
      + 21404418048 * (x - 0) ^ 4 * (2 - x) ^ 11
      + 155061157888 * (x - 0) ^ 5 * (2 - x) ^ 10
      + 755070894080 * (x - 0) ^ 6 * (2 - x) ^ 9
      + 2690725019648 * (x - 0) ^ 7 * (2 - x) ^ 8
      + 7327059181568 * (x - 0) ^ 8 * (2 - x) ^ 7
      + 15493131042816 * (x - 0) ^ 9 * (2 - x) ^ 6
      + 25392653828096 * (x - 0) ^ 10 * (2 - x) ^ 5
      + 31737860096000 * (x - 0) ^ 11 * (2 - x) ^ 4
      + 29283541876736 * (x - 0) ^ 12 * (2 - x) ^ 3
      + 18817869971456 * (x - 0) ^ 13 * (2 - x) ^ 2
      + 7525218287616 * (x - 0) ^ 14 * (2 - x) ^ 1
      + 1410767519744 * (x - 0) ^ 15 * (2 - x) ^ 0 := by positivity
  have hp : 0 ≤ 7569408
      + (-27033600) * x ^ 1
      + 44040192 * x ^ 2
      + 128647168 * x ^ 3
      + 291373056 * x ^ 4
      + 526942208 * x ^ 5
      + 750387200 * x ^ 6
      + 843541504 * x ^ 7
      + 749694976 * x ^ 8
      + 524783616 * x ^ 9
      + 286253056 * x ^ 10
      + 119274880 * x ^ 11
      + 36700416 * x ^ 12
      + 7864384 * x ^ 13
      + 1048576 * x ^ 14
      + 65535 * x ^ 15 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 32768 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_16]
  linarith only [hxp]

lemma geoBound_16_1 (x : ℝ) (hx₁ : 2 ≤ x) (hx₂ : x ≤ 4) :
    (2 : ℝ) ^ 16 * ((1 + x) ^ 16 + 1) - realPowerPoly x 16 ≥
      (2 : ℝ) ^ 15 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 2 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 4 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 1410767519744 * (x - 2) ^ 0 * (4 - x) ^ 15
      + 34797807304704 * (x - 2) ^ 1 * (4 - x) ^ 14
      + 400634116210688 * (x - 2) ^ 2 * (4 - x) ^ 13
      + 2855995392557056 * (x - 2) ^ 3 * (4 - x) ^ 12
      + 14097835263819776 * (x - 2) ^ 4 * (4 - x) ^ 11
      + 51042491190378496 * (x - 2) ^ 5 * (4 - x) ^ 10
      + 140028835592568832 * (x - 2) ^ 6 * (4 - x) ^ 9
      + 296398589707190272 * (x - 2) ^ 7 * (4 - x) ^ 8
      + 488050777150291968 * (x - 2) ^ 8 * (4 - x) ^ 7
      + 625146249237594112 * (x - 2) ^ 9 * (4 - x) ^ 6
      + 617822693998297088 * (x - 2) ^ 10 * (4 - x) ^ 5
      + 462636448325795840 * (x - 2) ^ 11 * (4 - x) ^ 4
      + 254087256026218496 * (x - 2) ^ 12 * (4 - x) ^ 3
      + 96624830879334400 * (x - 2) ^ 13 * (4 - x) ^ 2
      + 22749952072450048 * (x - 2) ^ 14 * (4 - x) ^ 1
      + 2499994594672640 * (x - 2) ^ 15 * (4 - x) ^ 0 := by positivity
  have hp : 0 ≤ 7569408
      + (-27033600) * x ^ 1
      + 44040192 * x ^ 2
      + 128647168 * x ^ 3
      + 291373056 * x ^ 4
      + 526942208 * x ^ 5
      + 750387200 * x ^ 6
      + 843541504 * x ^ 7
      + 749694976 * x ^ 8
      + 524783616 * x ^ 9
      + 286253056 * x ^ 10
      + 119274880 * x ^ 11
      + 36700416 * x ^ 12
      + 7864384 * x ^ 13
      + 1048576 * x ^ 14
      + 65535 * x ^ 15 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 32768 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_16]
  linarith only [hxp]

lemma geoBound_16_2 (x : ℝ) (hx₁ : 4 ≤ x) (hx₂ : x ≤ 8) :
    (2 : ℝ) ^ 16 * ((1 + x) ^ 16 + 1) - realPowerPoly x 16 ≥
      (2 : ℝ) ^ 15 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 4 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 8 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 2499994594672640 * (x - 4) ^ 0 * (8 - x) ^ 15
      + 66999852615368704 * (x - 4) ^ 1 * (8 - x) ^ 14
      + 837998241397178368 * (x - 4) ^ 2 * (8 - x) ^ 13
      + 6488787669846622208 * (x - 4) ^ 3 * (8 - x) ^ 12
      + 34786422970735099904 * (x - 4) ^ 4 * (8 - x) ^ 11
      + 136767681675591581696 * (x - 4) ^ 5 * (8 - x) ^ 10
      + 407388569637334515712 * (x - 4) ^ 6 * (8 - x) ^ 9
      + 936170608519774371840 * (x - 4) ^ 7 * (8 - x) ^ 8
      + 1673328914835328761856 * (x - 4) ^ 8 * (8 - x) ^ 7
      + 2326415739890227314688 * (x - 4) ^ 9 * (8 - x) ^ 6
      + 2495242673548772540416 * (x - 4) ^ 10 * (8 - x) ^ 5
      + 2027624945050705559552 * (x - 4) ^ 11 * (8 - x) ^ 4
      + 1208333409144309710848 * (x - 4) ^ 12 * (8 - x) ^ 3
      + 498548708672575864832 * (x - 4) ^ 13 * (8 - x) ^ 2
      + 127342853272983207936 * (x - 4) ^ 14 * (8 - x) ^ 1
      + 15179940681789440000 * (x - 4) ^ 15 * (8 - x) ^ 0 := by positivity
  have hp : 0 ≤ 7569408
      + (-27033600) * x ^ 1
      + 44040192 * x ^ 2
      + 128647168 * x ^ 3
      + 291373056 * x ^ 4
      + 526942208 * x ^ 5
      + 750387200 * x ^ 6
      + 843541504 * x ^ 7
      + 749694976 * x ^ 8
      + 524783616 * x ^ 9
      + 286253056 * x ^ 10
      + 119274880 * x ^ 11
      + 36700416 * x ^ 12
      + 7864384 * x ^ 13
      + 1048576 * x ^ 14
      + 65535 * x ^ 15 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 1073741824 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_16]
  linarith only [hxp]

lemma geoBound_16 (x : ℝ) (hx₁ : 0 ≤ x) (hx₂ : x ≤ 8) :
    (2 : ℝ) ^ 16 * ((1 + x) ^ 16 + 1) - realPowerPoly x 16 ≥
      (2 : ℝ) ^ 15 * (x * (25 * (1 + x))) := by
  by_cases h0 : x ≤ 2
  · exact geoBound_16_0 x (by linarith) h0
  have h0 := le_of_lt (lt_of_not_ge h0)
  by_cases h1 : x ≤ 4
  · exact geoBound_16_1 x (by linarith) h1
  have h1 := le_of_lt (lt_of_not_ge h1)
  exact geoBound_16_2 x (by linarith) hx₂

lemma geoBound_17_0 (x : ℝ) (hx₁ : 0 ≤ x) (hx₂ : x ≤ 2) :
    (2 : ℝ) ^ 17 * ((1 + x) ^ 17 + 1) - realPowerPoly x 17 ≥
      (2 : ℝ) ^ 16 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 0 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 2 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 17301504 * (x - 0) ^ 0 * (2 - x) ^ 16
      + 122028032 * (x - 0) ^ 1 * (2 - x) ^ 15
      + 284557312 * (x - 0) ^ 2 * (2 - x) ^ 14
      + 3662807040 * (x - 0) ^ 3 * (2 - x) ^ 13
      + 59051606016 * (x - 0) ^ 4 * (2 - x) ^ 12
      + 487702265856 * (x - 0) ^ 5 * (2 - x) ^ 11
      + 2621315219456 * (x - 0) ^ 6 * (2 - x) ^ 10
      + 10326839918592 * (x - 0) ^ 7 * (2 - x) ^ 9
      + 31460553195520 * (x - 0) ^ 8 * (2 - x) ^ 8
      + 75712161513472 * (x - 0) ^ 9 * (2 - x) ^ 7
      + 144386857369600 * (x - 0) ^ 10 * (2 - x) ^ 6
      + 216222594498560 * (x - 0) ^ 11 * (2 - x) ^ 5
      + 249160771764224 * (x - 0) ^ 12 * (2 - x) ^ 4
      + 213383696875520 * (x - 0) ^ 13 * (2 - x) ^ 3
      + 127965317496832 * (x - 0) ^ 14 * (2 - x) ^ 2
      + 47973413552128 * (x - 0) ^ 15 * (2 - x) ^ 1
      + 8464614817792 * (x - 0) ^ 16 * (2 - x) ^ 0 := by positivity
  have hp : 0 ≤ 17301504
      + (-77398016) * x ^ 1
      + 132579328 * x ^ 2
      + 350388224 * x ^ 3
      + 830988288 * x ^ 4
      + 1631199232 * x ^ 5
      + 2552743936 * x ^ 6
      + 3187526656 * x ^ 7
      + 3186573568 * x ^ 8
      + 2549062144 * x ^ 9
      + 1622114432 * x ^ 10
      + 811063744 * x ^ 11
      + 311950544 * x ^ 12
      + 89129232 * x ^ 13
      + 17825860 * x ^ 14
      + 2228224 * x ^ 15
      + 131071 * x ^ 16 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 65536 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_17]
  linarith only [hxp]

lemma geoBound_17_1 (x : ℝ) (hx₁ : 2 ≤ x) (hx₂ : x ≤ 4) :
    (2 : ℝ) ^ 17 * ((1 + x) ^ 17 + 1) - realPowerPoly x 17 ≥
      (2 : ℝ) ^ 16 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 2 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 4 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 8464614817792 * (x - 2) ^ 0 * (4 - x) ^ 16
      + 222894260617216 * (x - 2) ^ 1 * (4 - x) ^ 15
      + 2751778023473152 * (x - 2) ^ 2 * (4 - x) ^ 14
      + 21142285884850176 * (x - 2) ^ 3 * (4 - x) ^ 13
      + 113146918386204672 * (x - 2) ^ 4 * (4 - x) ^ 12
      + 447233575846674432 * (x - 2) ^ 5 * (4 - x) ^ 11
      + 1350600080893149184 * (x - 2) ^ 6 * (4 - x) ^ 10
      + 3178687561333866496 * (x - 2) ^ 7 * (4 - x) ^ 9
      + 5892308349695623168 * (x - 2) ^ 8 * (4 - x) ^ 8
      + 8631414694622527488 * (x - 2) ^ 9 * (4 - x) ^ 7
      + 9958434487610114048 * (x - 2) ^ 10 * (4 - x) ^ 6
      + 8954077981533143040 * (x - 2) ^ 11 * (4 - x) ^ 5
      + 6150909470440161280 * (x - 2) ^ 12 * (4 - x) ^ 4
      + 3120631704203427840 * (x - 2) ^ 13 * (4 - x) ^ 3
      + 1102751273178497024 * (x - 2) ^ 14 * (4 - x) ^ 2
      + 242500118163095552 * (x - 2) ^ 15 * (4 - x) ^ 1
      + 25000001596030976 * (x - 2) ^ 16 * (4 - x) ^ 0 := by positivity
  have hp : 0 ≤ 17301504
      + (-77398016) * x ^ 1
      + 132579328 * x ^ 2
      + 350388224 * x ^ 3
      + 830988288 * x ^ 4
      + 1631199232 * x ^ 5
      + 2552743936 * x ^ 6
      + 3187526656 * x ^ 7
      + 3186573568 * x ^ 8
      + 2549062144 * x ^ 9
      + 1622114432 * x ^ 10
      + 811063744 * x ^ 11
      + 311950544 * x ^ 12
      + 89129232 * x ^ 13
      + 17825860 * x ^ 14
      + 2228224 * x ^ 15
      + 131071 * x ^ 16 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 65536 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_17]
  linarith only [hxp]

lemma geoBound_17_2 (x : ℝ) (hx₁ : 4 ≤ x) (hx₂ : x ≤ 8) :
    (2 : ℝ) ^ 17 * ((1 + x) ^ 17 + 1) - realPowerPoly x 17 ≥
      (2 : ℝ) ^ 16 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 4 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 8 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 25000001596030976 * (x - 4) ^ 0 * (8 - x) ^ 16
      + 714999840283295744 * (x - 4) ^ 1 * (8 - x) ^ 15
      + 9585996181748842496 * (x - 4) ^ 2 * (8 - x) ^ 14
      + 79971961064097841152 * (x - 4) ^ 3 * (8 - x) ^ 13
      + 464662962767958114304 * (x - 4) ^ 4 * (8 - x) ^ 12
      + 1993834324611359834112 * (x - 4) ^ 5 * (8 - x) ^ 11
      + 6535708692528848175104 * (x - 4) ^ 6 * (8 - x) ^ 10
      + 16694708982143040356352 * (x - 4) ^ 7 * (8 - x) ^ 9
      + 33584371439099215347712 * (x - 4) ^ 8 * (8 - x) ^ 8
      + 53384087766818655305728 * (x - 4) ^ 9 * (8 - x) ^ 7
      + 66827914303401399943168 * (x - 4) ^ 10 * (8 - x) ^ 6
      + 65190615854601017229312 * (x - 4) ^ 11 * (8 - x) ^ 5
      + 48580579056629818589184 * (x - 4) ^ 12 * (8 - x) ^ 4
      + 26735485608999467089920 * (x - 4) ^ 13 * (8 - x) ^ 3
      + 10247304315043346907136 * (x - 4) ^ 14 * (8 - x) ^ 2
      + 2443970645366010019840 * (x - 4) ^ 15 * (8 - x) ^ 1
      + 273238940735657476096 * (x - 4) ^ 16 * (8 - x) ^ 0 := by positivity
  have hp : 0 ≤ 17301504
      + (-77398016) * x ^ 1
      + 132579328 * x ^ 2
      + 350388224 * x ^ 3
      + 830988288 * x ^ 4
      + 1631199232 * x ^ 5
      + 2552743936 * x ^ 6
      + 3187526656 * x ^ 7
      + 3186573568 * x ^ 8
      + 2549062144 * x ^ 9
      + 1622114432 * x ^ 10
      + 811063744 * x ^ 11
      + 311950544 * x ^ 12
      + 89129232 * x ^ 13
      + 17825860 * x ^ 14
      + 2228224 * x ^ 15
      + 131071 * x ^ 16 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 4294967296 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_17]
  linarith only [hxp]

lemma geoBound_17 (x : ℝ) (hx₁ : 0 ≤ x) (hx₂ : x ≤ 8) :
    (2 : ℝ) ^ 17 * ((1 + x) ^ 17 + 1) - realPowerPoly x 17 ≥
      (2 : ℝ) ^ 16 * (x * (25 * (1 + x))) := by
  by_cases h0 : x ≤ 2
  · exact geoBound_17_0 x (by linarith) h0
  have h0 := le_of_lt (lt_of_not_ge h0)
  by_cases h1 : x ≤ 4
  · exact geoBound_17_1 x (by linarith) h1
  have h1 := le_of_lt (lt_of_not_ge h1)
  exact geoBound_17_2 x (by linarith) hx₂

lemma geoBound_18_0 (x : ℝ) (hx₁ : 0 ≤ x) (hx₂ : x ≤ 2) :
    (2 : ℝ) ^ 18 * ((1 + x) ^ 18 + 1) - realPowerPoly x 18 ≥
      (2 : ℝ) ^ 17 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 0 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 2 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 39190528 * (x - 0) ^ 0 * (2 - x) ^ 17
      + 238551040 * (x - 0) ^ 1 * (2 - x) ^ 16
      + 91226112 * (x - 0) ^ 2 * (2 - x) ^ 15
      + 6851919872 * (x - 0) ^ 3 * (2 - x) ^ 14
      + 163562651648 * (x - 0) ^ 4 * (2 - x) ^ 13
      + 1509240864768 * (x - 0) ^ 5 * (2 - x) ^ 12
      + 8814267990016 * (x - 0) ^ 6 * (2 - x) ^ 11
      + 37861966741504 * (x - 0) ^ 7 * (2 - x) ^ 10
      + 127221173583872 * (x - 0) ^ 8 * (2 - x) ^ 9
      + 342753765621760 * (x - 0) ^ 9 * (2 - x) ^ 8
      + 744878978891776 * (x - 0) ^ 10 * (2 - x) ^ 7
      + 1299361116192768 * (x - 0) ^ 11 * (2 - x) ^ 6
      + 1795331427663872 * (x - 0) ^ 12 * (2 - x) ^ 5
      + 1921173577662464 * (x - 0) ^ 13 * (2 - x) ^ 4
      + 1535870480941056 * (x - 0) ^ 14 * (2 - x) ^ 3
      + 863604124942336 * (x - 0) ^ 15 * (2 - x) ^ 2
      + 304741629165568 * (x - 0) ^ 16 * (2 - x) ^ 1
      + 50785128415232 * (x - 0) ^ 17 * (2 - x) ^ 0 := by positivity
  have hp : 0 ≤ 39190528
      + (-213843968) * x ^ 1
      + 401080320 * x ^ 2
      + 932511744 * x ^ 3
      + 2306211840 * x ^ 4
      + 4893597696 * x ^ 5
      + 8355004416 * x ^ 6
      + 11476224000 * x ^ 7
      + 12747235328 * x ^ 8
      + 11471268096 * x ^ 9
      + 8342461440 * x ^ 10
      + 4866404736 * x ^ 11
      + 2246038272 * x ^ 12
      + 802159632 * x ^ 13
      + 213909792 * x ^ 14
      + 40108104 * x ^ 15
      + 4718592 * x ^ 16
      + 262143 * x ^ 17 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 131072 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_18]
  linarith only [hxp]

lemma geoBound_18_1 (x : ℝ) (hx₁ : 2 ≤ x) (hx₂ : x ≤ 4) :
    (2 : ℝ) ^ 18 * ((1 + x) ^ 18 + 1) - realPowerPoly x 18 ≥
      (2 : ℝ) ^ 17 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 2 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 4 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 50785128415232 * (x - 2) ^ 0 * (4 - x) ^ 17
      + 1421952736952320 * (x - 2) ^ 1 * (4 - x) ^ 16
      + 18738981849530368 * (x - 2) ^ 2 * (4 - x) ^ 15
      + 154367369846718464 * (x - 2) ^ 3 * (4 - x) ^ 14
      + 890285723977383936 * (x - 2) ^ 4 * (4 - x) ^ 13
      + 3814809088288358400 * (x - 2) ^ 5 * (4 - x) ^ 12
      + 12575782806159097856 * (x - 2) ^ 6 * (4 - x) ^ 11
      + 32577831944856272896 * (x - 2) ^ 7 * (4 - x) ^ 10
      + 67140288200535310336 * (x - 2) ^ 8 * (4 - x) ^ 9
      + 110711067782670712832 * (x - 2) ^ 9 * (4 - x) ^ 8
      + 146064309497814581248 * (x - 2) ^ 10 * (4 - x) ^ 7
      + 153308520533430108160 * (x - 2) ^ 11 * (4 - x) ^ 6
      + 126446101224934866944 * (x - 2) ^ 12 * (4 - x) ^ 5
      + 80232846796985991168 * (x - 2) ^ 13 * (4 - x) ^ 4
      + 37822822120413462528 * (x - 2) ^ 14 * (4 - x) ^ 3
      + 12482515871392071680 * (x - 2) ^ 15 * (4 - x) ^ 2
      + 2575002085877088256 * (x - 2) ^ 16 * (4 - x) ^ 1
      + 250000120842158080 * (x - 2) ^ 17 * (4 - x) ^ 0 := by positivity
  have hp : 0 ≤ 39190528
      + (-213843968) * x ^ 1
      + 401080320 * x ^ 2
      + 932511744 * x ^ 3
      + 2306211840 * x ^ 4
      + 4893597696 * x ^ 5
      + 8355004416 * x ^ 6
      + 11476224000 * x ^ 7
      + 12747235328 * x ^ 8
      + 11471268096 * x ^ 9
      + 8342461440 * x ^ 10
      + 4866404736 * x ^ 11
      + 2246038272 * x ^ 12
      + 802159632 * x ^ 13
      + 213909792 * x ^ 14
      + 40108104 * x ^ 15
      + 4718592 * x ^ 16
      + 262143 * x ^ 17 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 131072 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_18]
  linarith only [hxp]

lemma geoBound_18_2 (x : ℝ) (hx₁ : 4 ≤ x) (hx₂ : x ≤ 8) :
    (2 : ℝ) ^ 18 * ((1 + x) ^ 18 + 1) - realPowerPoly x 18 ≥
      (2 : ℝ) ^ 17 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 4 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 8 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 250000120842158080 * (x - 4) ^ 0 * (8 - x) ^ 17
      + 7600001991195885568 * (x - 4) ^ 1 * (8 - x) ^ 16
      + 108730011152169304064 * (x - 4) ^ 2 * (8 - x) ^ 15
      + 972267993054776918016 * (x - 4) ^ 3 * (8 - x) ^ 14
      + 6086127529182969200640 * (x - 4) ^ 4 * (8 - x) ^ 13
      + 28302287257797667586048 * (x - 4) ^ 5 * (8 - x) ^ 12
      + 101246137063743488524288 * (x - 4) ^ 6 * (8 - x) ^ 11
      + 284589919379257207816192 * (x - 4) ^ 7 * (8 - x) ^ 10
      + 636348600018712858984448 * (x - 4) ^ 8 * (8 - x) ^ 9
      + 1138359718351331795402752 * (x - 4) ^ 9 * (8 - x) ^ 8
      + 1629192858022492396060672 * (x - 4) ^ 10 * (8 - x) ^ 7
      + 1854808686361399163617280 * (x - 4) ^ 11 * (8 - x) ^ 6
      + 1659236880180748632981504 * (x - 4) ^ 12 * (8 - x) ^ 5
      + 1141805254246948290428928 * (x - 4) ^ 13 * (8 - x) ^ 4
      + 583711764303769263669248 * (x - 4) ^ 14 * (8 - x) ^ 3
      + 208891177218391829118976 * (x - 4) ^ 15 * (8 - x) ^ 2
      + 46723860160688906960896 * (x - 4) ^ 16 * (8 - x) ^ 1
      + 4918300984022048571392 * (x - 4) ^ 17 * (8 - x) ^ 0 := by positivity
  have hp : 0 ≤ 39190528
      + (-213843968) * x ^ 1
      + 401080320 * x ^ 2
      + 932511744 * x ^ 3
      + 2306211840 * x ^ 4
      + 4893597696 * x ^ 5
      + 8355004416 * x ^ 6
      + 11476224000 * x ^ 7
      + 12747235328 * x ^ 8
      + 11471268096 * x ^ 9
      + 8342461440 * x ^ 10
      + 4866404736 * x ^ 11
      + 2246038272 * x ^ 12
      + 802159632 * x ^ 13
      + 213909792 * x ^ 14
      + 40108104 * x ^ 15
      + 4718592 * x ^ 16
      + 262143 * x ^ 17 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 17179869184 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_18]
  linarith only [hxp]

lemma geoBound_18 (x : ℝ) (hx₁ : 0 ≤ x) (hx₂ : x ≤ 8) :
    (2 : ℝ) ^ 18 * ((1 + x) ^ 18 + 1) - realPowerPoly x 18 ≥
      (2 : ℝ) ^ 17 * (x * (25 * (1 + x))) := by
  by_cases h0 : x ≤ 2
  · exact geoBound_18_0 x (by linarith) h0
  have h0 := le_of_lt (lt_of_not_ge h0)
  by_cases h1 : x ≤ 4
  · exact geoBound_18_1 x (by linarith) h1
  have h1 := le_of_lt (lt_of_not_ge h1)
  exact geoBound_18_2 x (by linarith) hx₂

lemma geoBound_19_0 (x : ℝ) (hx₁ : 0 ≤ x) (hx₂ : x ≤ 1) :
    (2 : ℝ) ^ 19 * ((1 + x) ^ 19 + 1) - realPowerPoly x 19 ≥
      (2 : ℝ) ^ 18 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 0 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 1 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 88080384 * (x - 0) ^ 0 * (1 - x) ^ 18
      + 1011089408 * (x - 0) ^ 1 * (1 - x) ^ 17
      + 4918804480 * (x - 0) ^ 2 * (1 - x) ^ 16
      + 15479472128 * (x - 0) ^ 3 * (1 - x) ^ 15
      + 66184380416 * (x - 0) ^ 4 * (1 - x) ^ 14
      + 418325102592 * (x - 0) ^ 5 * (1 - x) ^ 13
      + 2154324672512 * (x - 0) ^ 6 * (1 - x) ^ 12
      + 7998979969024 * (x - 0) ^ 7 * (1 - x) ^ 11
      + 22146719368192 * (x - 0) ^ 8 * (1 - x) ^ 10
      + 47421089796096 * (x - 0) ^ 9 * (1 - x) ^ 9
      + 80331510094592 * (x - 0) ^ 10 * (1 - x) ^ 8
      + 108786381951232 * (x - 0) ^ 11 * (1 - x) ^ 7
      + 117787111439936 * (x - 0) ^ 12 * (1 - x) ^ 6
      + 101006927983680 * (x - 0) ^ 13 * (1 - x) ^ 5
      + 67232591676352 * (x - 0) ^ 14 * (1 - x) ^ 4
      + 33545373697968 * (x - 0) ^ 15 * (1 - x) ^ 3
      + 11816037536412 * (x - 0) ^ 16 * (1 - x) ^ 2
      + 2621529101928 * (x - 0) ^ 17 * (1 - x) ^ 1
      + 275612635067 * (x - 0) ^ 18 * (1 - x) ^ 0 := by positivity
  have hp : 0 ≤ 88080384
      + (-574357504) * x ^ 1
      + 1206583296 * x ^ 2
      + 2413166592 * x ^ 3
      + 6234013696 * x ^ 4
      + 14277902336 * x ^ 5
      + 26444283904 * x ^ 6
      + 39641288704 * x ^ 7
      + 48439661568 * x ^ 8
      + 48435206144 * x ^ 9
      + 39627304704 * x ^ 10
      + 26417838336 * x ^ 11
      + 14224941888 * x ^ 12
      + 6096407488 * x ^ 13
      + 2032139072 * x ^ 14
      + 508035376 * x ^ 15
      + 89653324 * x ^ 16
      + 9961472 * x ^ 17
      + 524287 * x ^ 18 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 1 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_19]
  linarith only [hxp]

lemma geoBound_19_1 (x : ℝ) (hx₁ : 1 ≤ x) (hx₂ : x ≤ 2) :
    (2 : ℝ) ^ 19 * ((1 + x) ^ 19 + 1) - realPowerPoly x 19 ≥
      (2 : ℝ) ^ 18 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 1 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 2 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 275612635067 * (x - 1) ^ 0 * (2 - x) ^ 18
      + 7300525760484 * (x - 1) ^ 1 * (2 - x) ^ 17
      + 91358980731864 * (x - 1) ^ 2 * (2 - x) ^ 16
      + 717655277735760 * (x - 1) ^ 3 * (2 - x) ^ 15
      + 3965445696607072 * (x - 1) ^ 4 * (2 - x) ^ 14
      + 16366838479644928 * (x - 1) ^ 5 * (2 - x) ^ 13
      + 52291685778957888 * (x - 1) ^ 6 * (2 - x) ^ 12
      + 132234276051281920 * (x - 1) ^ 7 * (2 - x) ^ 11
      + 268299191287920384 * (x - 1) ^ 8 * (2 - x) ^ 10
      + 440034243130959872 * (x - 1) ^ 9 * (2 - x) ^ 9
      + 584748025314153472 * (x - 1) ^ 10 * (2 - x) ^ 8
      + 628101380274536448 * (x - 1) ^ 11 * (2 - x) ^ 7
      + 541288011081195520 * (x - 1) ^ 12 * (2 - x) ^ 6
      + 369174021660229632 * (x - 1) ^ 13 * (2 - x) ^ 5
      + 194883965333389312 * (x - 1) ^ 14 * (2 - x) ^ 4
      + 76833681142775808 * (x - 1) ^ 15 * (2 - x) ^ 3
      + 21303917553713152 * (x - 1) ^ 16 * (2 - x) ^ 2
      + 3707175425802240 * (x - 1) ^ 17 * (2 - x) ^ 1
      + 304695329947648 * (x - 1) ^ 18 * (2 - x) ^ 0 := by positivity
  have hp : 0 ≤ 88080384
      + (-574357504) * x ^ 1
      + 1206583296 * x ^ 2
      + 2413166592 * x ^ 3
      + 6234013696 * x ^ 4
      + 14277902336 * x ^ 5
      + 26444283904 * x ^ 6
      + 39641288704 * x ^ 7
      + 48439661568 * x ^ 8
      + 48435206144 * x ^ 9
      + 39627304704 * x ^ 10
      + 26417838336 * x ^ 11
      + 14224941888 * x ^ 12
      + 6096407488 * x ^ 13
      + 2032139072 * x ^ 14
      + 508035376 * x ^ 15
      + 89653324 * x ^ 16
      + 9961472 * x ^ 17
      + 524287 * x ^ 18 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 1 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_19]
  linarith only [hxp]

lemma geoBound_19_2 (x : ℝ) (hx₁ : 2 ≤ x) (hx₂ : x ≤ 4) :
    (2 : ℝ) ^ 19 * ((1 + x) ^ 19 + 1) - realPowerPoly x 19 ≥
      (2 : ℝ) ^ 18 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 2 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 4 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 304695329947648 * (x - 2) ^ 0 * (4 - x) ^ 18
      + 9039196965568512 * (x - 2) ^ 1 * (4 - x) ^ 17
      + 126649246120935424 * (x - 2) ^ 2 * (4 - x) ^ 16
      + 1113564788213415936 * (x - 2) ^ 3 * (4 - x) ^ 15
      + 6885244911341535232 * (x - 2) ^ 4 * (4 - x) ^ 14
      + 31791192686706819072 * (x - 2) ^ 5 * (4 - x) ^ 13
      + 113601342476489850880 * (x - 2) ^ 6 * (4 - x) ^ 12
      + 321221663298197913600 * (x - 2) ^ 7 * (4 - x) ^ 11
      + 728614572334886944768 * (x - 2) ^ 8 * (4 - x) ^ 10
      + 1335661695178200055808 * (x - 2) ^ 9 * (4 - x) ^ 9
      + 1983488115640972345344 * (x - 2) ^ 10 * (4 - x) ^ 8
      + 2380486790904164122624 * (x - 2) ^ 11 * (4 - x) ^ 7
      + 2291756655939889397760 * (x - 2) ^ 12 * (4 - x) ^ 6
      + 1745855327019977408512 * (x - 2) ^ 13 * (4 - x) ^ 5
      + 1029264287715710992384 * (x - 2) ^ 14 * (4 - x) ^ 4
      + 453122995902470946816 * (x - 2) ^ 15 * (4 - x) ^ 3
      + 140275110213460426752 * (x - 2) ^ 16 * (4 - x) ^ 2
      + 27250014996618805248 * (x - 2) ^ 17 * (4 - x) ^ 1
      + 2500000934751371264 * (x - 2) ^ 18 * (4 - x) ^ 0 := by positivity
  have hp : 0 ≤ 88080384
      + (-574357504) * x ^ 1
      + 1206583296 * x ^ 2
      + 2413166592 * x ^ 3
      + 6234013696 * x ^ 4
      + 14277902336 * x ^ 5
      + 26444283904 * x ^ 6
      + 39641288704 * x ^ 7
      + 48439661568 * x ^ 8
      + 48435206144 * x ^ 9
      + 39627304704 * x ^ 10
      + 26417838336 * x ^ 11
      + 14224941888 * x ^ 12
      + 6096407488 * x ^ 13
      + 2032139072 * x ^ 14
      + 508035376 * x ^ 15
      + 89653324 * x ^ 16
      + 9961472 * x ^ 17
      + 524287 * x ^ 18 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 262144 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_19]
  linarith only [hxp]

lemma geoBound_19_3 (x : ℝ) (hx₁ : 4 ≤ x) (hx₂ : x ≤ 8) :
    (2 : ℝ) ^ 19 * ((1 + x) ^ 19 + 1) - realPowerPoly x 19 ≥
      (2 : ℝ) ^ 18 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 4 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 8 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 2500000934751371264 * (x - 4) ^ 0 * (8 - x) ^ 18
      + 80500020483336437760 * (x - 4) ^ 1 * (8 - x) ^ 17
      + 1224100198351361802240 * (x - 4) ^ 2 * (8 - x) ^ 16
      + 11679821076484010803200 * (x - 4) ^ 3 * (8 - x) ^ 15
      + 78362107212343231381504 * (x - 4) ^ 4 * (8 - x) ^ 14
      + 392573211646167214981120 * (x - 4) ^ 5 * (8 - x) ^ 13
      + 1521902707249023182438400 * (x - 4) ^ 6 * (8 - x) ^ 12
      + 4668330127521528049303552 * (x - 4) ^ 7 * (8 - x) ^ 11
      + 11486105536828265981804544 * (x - 4) ^ 8 * (8 - x) ^ 10
      + 22837873565437648927981568 * (x - 4) ^ 9 * (8 - x) ^ 9
      + 36782405401833376728481792 * (x - 4) ^ 10 * (8 - x) ^ 8
      + 47873559933082952169160704 * (x - 4) ^ 11 * (8 - x) ^ 7
      + 49978926058662515030622208 * (x - 4) ^ 12 * (8 - x) ^ 6
      + 41284316582933212616982528 * (x - 4) ^ 13 * (8 - x) ^ 5
      + 26389612086961126449872896 * (x - 4) ^ 14 * (8 - x) ^ 4
      + 12595723395964080595402752 * (x - 4) ^ 15 * (8 - x) ^ 3
      + 4227279743387302736429056 * (x - 4) ^ 16 * (8 - x) ^ 2
      + 890212486639031449288704 * (x - 4) ^ 17 * (8 - x) ^ 1
      + 88529418017077215625216 * (x - 4) ^ 18 * (8 - x) ^ 0 := by positivity
  have hp : 0 ≤ 88080384
      + (-574357504) * x ^ 1
      + 1206583296 * x ^ 2
      + 2413166592 * x ^ 3
      + 6234013696 * x ^ 4
      + 14277902336 * x ^ 5
      + 26444283904 * x ^ 6
      + 39641288704 * x ^ 7
      + 48439661568 * x ^ 8
      + 48435206144 * x ^ 9
      + 39627304704 * x ^ 10
      + 26417838336 * x ^ 11
      + 14224941888 * x ^ 12
      + 6096407488 * x ^ 13
      + 2032139072 * x ^ 14
      + 508035376 * x ^ 15
      + 89653324 * x ^ 16
      + 9961472 * x ^ 17
      + 524287 * x ^ 18 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 68719476736 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_19]
  linarith only [hxp]

lemma geoBound_19 (x : ℝ) (hx₁ : 0 ≤ x) (hx₂ : x ≤ 8) :
    (2 : ℝ) ^ 19 * ((1 + x) ^ 19 + 1) - realPowerPoly x 19 ≥
      (2 : ℝ) ^ 18 * (x * (25 * (1 + x))) := by
  by_cases h0 : x ≤ 1
  · exact geoBound_19_0 x (by linarith) h0
  have h0 := le_of_lt (lt_of_not_ge h0)
  by_cases h1 : x ≤ 2
  · exact geoBound_19_1 x (by linarith) h1
  have h1 := le_of_lt (lt_of_not_ge h1)
  by_cases h2 : x ≤ 4
  · exact geoBound_19_2 x (by linarith) h2
  have h2 := le_of_lt (lt_of_not_ge h2)
  exact geoBound_19_3 x (by linarith) hx₂

lemma geoBound_20_0 (x : ℝ) (hx₁ : 0 ≤ x) (hx₂ : x ≤ 1) :
    (2 : ℝ) ^ 20 * ((1 + x) ^ 20 + 1) - realPowerPoly x 20 ≥
      (2 : ℝ) ^ 19 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 0 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 1 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 196608000 * (x - 0) ^ 0 * (1 - x) ^ 19
      + 2228224000 * (x - 0) ^ 1 * (1 - x) ^ 18
      + 10074193920 * (x - 0) ^ 2 * (1 - x) ^ 17
      + 26889093120 * (x - 0) ^ 3 * (1 - x) ^ 16
      + 132739760128 * (x - 0) ^ 4 * (1 - x) ^ 15
      + 1123292282880 * (x - 0) ^ 5 * (1 - x) ^ 14
      + 6708068352000 * (x - 0) ^ 6 * (1 - x) ^ 13
      + 27456880107520 * (x - 0) ^ 7 * (1 - x) ^ 12
      + 82942290575360 * (x - 0) ^ 8 * (1 - x) ^ 11
      + 194369015238656 * (x - 0) ^ 9 * (1 - x) ^ 10
      + 363635263938560 * (x - 0) ^ 10 * (1 - x) ^ 9
      + 550982097112320 * (x - 0) ^ 11 * (1 - x) ^ 8
      + 678849629690880 * (x - 0) ^ 12 * (1 - x) ^ 7
      + 677020378795520 * (x - 0) ^ 13 * (1 - x) ^ 6
      + 539600521700352 * (x - 0) ^ 14 * (1 - x) ^ 5
      + 336067729334880 * (x - 0) ^ 15 * (1 - x) ^ 4
      + 157699616603840 * (x - 0) ^ 16 * (1 - x) ^ 3
      + 52454932485200 * (x - 0) ^ 17 * (1 - x) ^ 2
      + 11026572360160 * (x - 0) ^ 18 * (1 - x) ^ 1
      + 1101532157679 * (x - 0) ^ 19 * (1 - x) ^ 0 := by positivity
  have hp : 0 ≤ 196608000
      + (-1507328000) * x ^ 1
      + 3586129920 * x ^ 2
      + 6032916480 * x ^ 3
      + 16426467328 * x ^ 4
      + 40642805760 * x ^ 5
      + 81285611520 * x ^ 6
      + 132102348800 * x ^ 7
      + 176132833280 * x ^ 8
      + 193739149312 * x ^ 9
      + 176122183680 * x ^ 10
      + 132089928960 * x ^ 11
      + 81285657600 * x ^ 12
      + 40642762240 * x ^ 13
      + 16257106944 * x ^ 14
      + 5080349280 * x ^ 15
      + 1195376960 * x ^ 16
      + 199229520 * x ^ 17
      + 20971520 * x ^ 18
      + 1048575 * x ^ 19 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 1 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_20]
  linarith only [hxp]

lemma geoBound_20_1 (x : ℝ) (hx₁ : 1 ≤ x) (hx₂ : x ≤ 2) :
    (2 : ℝ) ^ 20 * ((1 + x) ^ 20 + 1) - realPowerPoly x 20 ≥
      (2 : ℝ) ^ 19 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 1 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 2 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 1101532157679 * (x - 1) ^ 0 * (2 - x) ^ 19
      + 30831649631642 * (x - 1) ^ 1 * (2 - x) ^ 18
      + 408946323371876 * (x - 1) ^ 2 * (2 - x) ^ 17
      + 3416583089802648 * (x - 1) ^ 3 * (2 - x) ^ 16
      + 20156317193457184 * (x - 1) ^ 4 * (2 - x) ^ 15
      + 89216175098282432 * (x - 1) ^ 5 * (2 - x) ^ 14
      + 307238007461204096 * (x - 1) ^ 6 * (2 - x) ^ 13
      + 842384487992484608 * (x - 1) ^ 7 * (2 - x) ^ 12
      + 1866036613778234624 * (x - 1) ^ 8 * (2 - x) ^ 11
      + 3369076434495114752 * (x - 1) ^ 9 * (2 - x) ^ 10
      + 4978145107021679616 * (x - 1) ^ 10 * (2 - x) ^ 9
      + 6019840048377939968 * (x - 1) ^ 11 * (2 - x) ^ 8
      + 5932904727958052864 * (x - 1) ^ 12 * (2 - x) ^ 7
      + 4723865179038236672 * (x - 1) ^ 13 * (2 - x) ^ 6
      + 2994290334152032256 * (x - 1) ^ 14 * (2 - x) ^ 5
      + 1476522128440229888 * (x - 1) ^ 15 * (2 - x) ^ 4
      + 546182777658343424 * (x - 1) ^ 16 * (2 - x) ^ 3
      + 142644804523261952 * (x - 1) ^ 17 * (2 - x) ^ 2
      + 23460849765318656 * (x - 1) ^ 18 * (2 - x) ^ 1
      + 1828110139916288 * (x - 1) ^ 19 * (2 - x) ^ 0 := by positivity
  have hp : 0 ≤ 196608000
      + (-1507328000) * x ^ 1
      + 3586129920 * x ^ 2
      + 6032916480 * x ^ 3
      + 16426467328 * x ^ 4
      + 40642805760 * x ^ 5
      + 81285611520 * x ^ 6
      + 132102348800 * x ^ 7
      + 176132833280 * x ^ 8
      + 193739149312 * x ^ 9
      + 176122183680 * x ^ 10
      + 132089928960 * x ^ 11
      + 81285657600 * x ^ 12
      + 40642762240 * x ^ 13
      + 16257106944 * x ^ 14
      + 5080349280 * x ^ 15
      + 1195376960 * x ^ 16
      + 199229520 * x ^ 17
      + 20971520 * x ^ 18
      + 1048575 * x ^ 19 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 1 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_20]
  linarith only [hxp]

lemma geoBound_20_2 (x : ℝ) (hx₁ : 2 ≤ x) (hx₂ : x ≤ 4) :
    (2 : ℝ) ^ 20 * ((1 + x) ^ 20 + 1) - realPowerPoly x 20 ≥
      (2 : ℝ) ^ 19 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 2 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 4 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 1828110139916288 * (x - 2) ^ 0 * (4 - x) ^ 19
      + 57280578444591104 * (x - 2) ^ 1 * (4 - x) ^ 18
      + 850268948769800192 * (x - 2) ^ 2 * (4 - x) ^ 17
      + 7947743238420955136 * (x - 2) ^ 3 * (4 - x) ^ 16
      + 52446393408687177728 * (x - 2) ^ 4 * (4 - x) ^ 15
      + 259596765128629944320 * (x - 2) ^ 5 * (4 - x) ^ 14
      + 999511345739469946880 * (x - 2) ^ 6 * (4 - x) ^ 13
      + 3063322584829908746240 * (x - 2) ^ 7 * (4 - x) ^ 12
      + 7583863706946673049600 * (x - 2) ^ 8 * (4 - x) ^ 11
      + 15300052474608431923200 * (x - 2) ^ 9 * (4 - x) ^ 10
      + 25257464611713840054272 * (x - 2) ^ 10 * (4 - x) ^ 9
      + 34117717809330746556416 * (x - 2) ^ 11 * (4 - x) ^ 8
      + 37555337364597021605888 * (x - 2) ^ 12 * (4 - x) ^ 7
      + 33392651315614941446144 * (x - 2) ^ 13 * (4 - x) ^ 6
      + 23634114153832012316672 * (x - 2) ^ 14 * (4 - x) ^ 5
      + 13011370842477549322240 * (x - 2) ^ 15 * (4 - x) ^ 4
      + 5372877653068291768320 * (x - 2) ^ 16 * (4 - x) ^ 3
      + 1566250586041155584000 * (x - 2) ^ 17 * (4 - x) ^ 2
      + 287500079994605404160 * (x - 2) ^ 18 * (4 - x) ^ 1
      + 25000005061037260800 * (x - 2) ^ 19 * (4 - x) ^ 0 := by positivity
  have hp : 0 ≤ 196608000
      + (-1507328000) * x ^ 1
      + 3586129920 * x ^ 2
      + 6032916480 * x ^ 3
      + 16426467328 * x ^ 4
      + 40642805760 * x ^ 5
      + 81285611520 * x ^ 6
      + 132102348800 * x ^ 7
      + 176132833280 * x ^ 8
      + 193739149312 * x ^ 9
      + 176122183680 * x ^ 10
      + 132089928960 * x ^ 11
      + 81285657600 * x ^ 12
      + 40642762240 * x ^ 13
      + 16257106944 * x ^ 14
      + 5080349280 * x ^ 15
      + 1195376960 * x ^ 16
      + 199229520 * x ^ 17
      + 20971520 * x ^ 18
      + 1048575 * x ^ 19 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 524288 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_20]
  linarith only [hxp]

lemma geoBound_20_3 (x : ℝ) (hx₁ : 4 ≤ x) (hx₂ : x ≤ 8) :
    (2 : ℝ) ^ 20 * ((1 + x) ^ 20 + 1) - realPowerPoly x 20 ≥
      (2 : ℝ) ^ 19 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 4 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 8 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 25000005061037260800 * (x - 4) ^ 0 * (8 - x) ^ 19
      + 850000128489913057280 * (x - 4) ^ 1 * (8 - x) ^ 18
      + 13690001493683583057920 * (x - 4) ^ 2 * (8 - x) ^ 17
      + 138832010434623976243200 * (x - 4) ^ 3 * (8 - x) ^ 16
      + 993857848019636212203520 * (x - 4) ^ 4 * (8 - x) ^ 15
      + 5336250115574973643882496 * (x - 4) ^ 5 * (8 - x) ^ 14
      + 22285345394658252966330368 * (x - 4) ^ 6 * (8 - x) ^ 13
      + 74077552075129400342872064 * (x - 4) ^ 7 * (8 - x) ^ 12
      + 198891003430481565043392512 * (x - 4) ^ 8 * (8 - x) ^ 11
      + 435128647155839184898359296 * (x - 4) ^ 9 * (8 - x) ^ 10
      + 778905796472166501854478336 * (x - 4) ^ 10 * (8 - x) ^ 9
      + 1140818917710357198455963648 * (x - 4) ^ 11 * (8 - x) ^ 8
      + 1361513357210637931542216704 * (x - 4) ^ 12 * (8 - x) ^ 7
      + 1312463845018725532798287872 * (x - 4) ^ 13 * (8 - x) ^ 6
      + 1007013822304915749072797696 * (x - 4) ^ 14 * (8 - x) ^ 5
      + 600970251007641919674122240 * (x - 4) ^ 15 * (8 - x) ^ 4
      + 268995817688887414622781440 * (x - 4) ^ 16 * (8 - x) ^ 3
      + 84993159916750396837068800 * (x - 4) ^ 17 * (8 - x) ^ 2
      + 16909118897221293375488000 * (x - 4) ^ 18 * (8 - x) ^ 1
      + 1593529526135470043955200 * (x - 4) ^ 19 * (8 - x) ^ 0 := by positivity
  have hp : 0 ≤ 196608000
      + (-1507328000) * x ^ 1
      + 3586129920 * x ^ 2
      + 6032916480 * x ^ 3
      + 16426467328 * x ^ 4
      + 40642805760 * x ^ 5
      + 81285611520 * x ^ 6
      + 132102348800 * x ^ 7
      + 176132833280 * x ^ 8
      + 193739149312 * x ^ 9
      + 176122183680 * x ^ 10
      + 132089928960 * x ^ 11
      + 81285657600 * x ^ 12
      + 40642762240 * x ^ 13
      + 16257106944 * x ^ 14
      + 5080349280 * x ^ 15
      + 1195376960 * x ^ 16
      + 199229520 * x ^ 17
      + 20971520 * x ^ 18
      + 1048575 * x ^ 19 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 274877906944 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_20]
  linarith only [hxp]

lemma geoBound_20 (x : ℝ) (hx₁ : 0 ≤ x) (hx₂ : x ≤ 8) :
    (2 : ℝ) ^ 20 * ((1 + x) ^ 20 + 1) - realPowerPoly x 20 ≥
      (2 : ℝ) ^ 19 * (x * (25 * (1 + x))) := by
  by_cases h0 : x ≤ 1
  · exact geoBound_20_0 x (by linarith) h0
  have h0 := le_of_lt (lt_of_not_ge h0)
  by_cases h1 : x ≤ 2
  · exact geoBound_20_1 x (by linarith) h1
  have h1 := le_of_lt (lt_of_not_ge h1)
  by_cases h2 : x ≤ 4
  · exact geoBound_20_2 x (by linarith) h2
  have h2 := le_of_lt (lt_of_not_ge h2)
  exact geoBound_20_3 x (by linarith) hx₂

lemma geoBound_21_0 (x : ℝ) (hx₁ : 0 ≤ x) (hx₂ : x ≤ 1) :
    (2 : ℝ) ^ 21 * ((1 + x) ^ 21 + 1) - realPowerPoly x 21 ≥
      (2 : ℝ) ^ 20 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 0 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 1 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 436207616 * (x - 0) ^ 0 * (1 - x) ^ 20
      + 4844421120 * (x - 0) ^ 1 * (1 - x) ^ 19
      + 19658964992 * (x - 0) ^ 2 * (1 - x) ^ 18
      + 37176213504 * (x - 0) ^ 3 * (1 - x) ^ 17
      + 247222566912 * (x - 0) ^ 4 * (1 - x) ^ 16
      + 3040505233408 * (x - 0) ^ 5 * (1 - x) ^ 15
      + 20731323678720 * (x - 0) ^ 6 * (1 - x) ^ 14
      + 92191362269184 * (x - 0) ^ 7 * (1 - x) ^ 13
      + 300287464214528 * (x - 0) ^ 8 * (1 - x) ^ 12
      + 761691847757824 * (x - 0) ^ 9 * (1 - x) ^ 11
      + 1555622872433664 * (x - 0) ^ 10 * (1 - x) ^ 10
      + 2602631724190720 * (x - 0) ^ 11 * (1 - x) ^ 9
      + 3590676800541696 * (x - 0) ^ 12 * (1 - x) ^ 8
      + 4079461004869632 * (x - 0) ^ 13 * (1 - x) ^ 7
      + 3785527012516352 * (x - 0) ^ 14 * (1 - x) ^ 6
      + 2825710434832320 * (x - 0) ^ 15 * (1 - x) ^ 5
      + 1656327778755120 * (x - 0) ^ 16 * (1 - x) ^ 4
      + 734334462514320 * (x - 0) ^ 17 * (1 - x) ^ 3
      + 231514606627940 * (x - 0) ^ 18 * (1 - x) ^ 2
      + 46254058278168 * (x - 0) ^ 19 * (1 - x) ^ 1
      + 4402246169811 * (x - 0) ^ 20 * (1 - x) ^ 0 := by positivity
  have hp : 0 ≤ 436207616
      + (-3879731200) * x ^ 1
      + 10494410752 * x ^ 2
      + 14434172928 * x ^ 3
      + 42230415360 * x ^ 4
      + 113207148544 * x ^ 5
      + 243539312640 * x ^ 6
      + 426638327808 * x ^ 7
      + 616398999552 * x ^ 8
      + 739708784640 * x ^ 9
      + 739708548096 * x ^ 10
      + 616420152320 * x ^ 11
      + 426750557184 * x ^ 12
      + 243856920576 * x ^ 13
      + 113799809536 * x ^ 14
      + 42674928576 * x ^ 15
      + 12551453040 * x ^ 16
      + 2789212496 * x ^ 17
      + 440402004 * x ^ 18
      + 44040192 * x ^ 19
      + 2097151 * x ^ 20 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 1 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_21]
  linarith only [hxp]

lemma geoBound_21_1 (x : ℝ) (hx₁ : 1 ≤ x) (hx₂ : x ≤ 2) :
    (2 : ℝ) ^ 21 * ((1 + x) ^ 21 + 1) - realPowerPoly x 21 ≥
      (2 : ℝ) ^ 20 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 1 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 2 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 4402246169811 * (x - 1) ^ 0 * (2 - x) ^ 20
      + 129835788514272 * (x - 1) ^ 1 * (2 - x) ^ 19
      + 1819567481113916 * (x - 1) ^ 2 * (2 - x) ^ 18
      + 16110900582500928 * (x - 1) ^ 3 * (2 - x) ^ 17
      + 101076558620957904 * (x - 1) ^ 4 * (2 - x) ^ 16
      + 477612092501858880 * (x - 1) ^ 5 * (2 - x) ^ 15
      + 1763665081802804864 * (x - 1) ^ 6 * (2 - x) ^ 14
      + 5211542581527292160 * (x - 1) ^ 7 * (2 - x) ^ 13
      + 12515649277020078080 * (x - 1) ^ 8 * (2 - x) ^ 12
      + 24668013067039377408 * (x - 1) ^ 9 * (2 - x) ^ 11
      + 40121070979598023680 * (x - 1) ^ 10 * (2 - x) ^ 10
      + 53941727721811099648 * (x - 1) ^ 11 * (2 - x) ^ 9
      + 59844827991927824384 * (x - 1) ^ 12 * (2 - x) ^ 8
      + 54488607517395648512 * (x - 1) ^ 13 * (2 - x) ^ 7
      + 40317802091998969856 * (x - 1) ^ 14 * (2 - x) ^ 6
      + 23870616624562700288 * (x - 1) ^ 15 * (2 - x) ^ 5
      + 11043412837616058368 * (x - 1) ^ 16 * (2 - x) ^ 4
      + 3847549755973173248 * (x - 1) ^ 17 * (2 - x) ^ 3
      + 949687248927064064 * (x - 1) ^ 18 * (2 - x) ^ 2
      + 148074415297396736 * (x - 1) ^ 19 * (2 - x) ^ 1
      + 10968475242594304 * (x - 1) ^ 20 * (2 - x) ^ 0 := by positivity
  have hp : 0 ≤ 436207616
      + (-3879731200) * x ^ 1
      + 10494410752 * x ^ 2
      + 14434172928 * x ^ 3
      + 42230415360 * x ^ 4
      + 113207148544 * x ^ 5
      + 243539312640 * x ^ 6
      + 426638327808 * x ^ 7
      + 616398999552 * x ^ 8
      + 739708784640 * x ^ 9
      + 739708548096 * x ^ 10
      + 616420152320 * x ^ 11
      + 426750557184 * x ^ 12
      + 243856920576 * x ^ 13
      + 113799809536 * x ^ 14
      + 42674928576 * x ^ 15
      + 12551453040 * x ^ 16
      + 2789212496 * x ^ 17
      + 440402004 * x ^ 18
      + 44040192 * x ^ 19
      + 2097151 * x ^ 20 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 1 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_21]
  linarith only [hxp]

lemma geoBound_21_2 (x : ℝ) (hx₁ : 2 ≤ x) (hx₂ : x ≤ 4) :
    (2 : ℝ) ^ 21 * ((1 + x) ^ 21 + 1) - realPowerPoly x 21 ≥
      (2 : ℝ) ^ 20 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 2 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 4 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 10968475242594304 * (x - 2) ^ 0 * (4 - x) ^ 20
      + 361959683960864768 * (x - 2) ^ 1 * (4 - x) ^ 19
      + 5674358316641288192 * (x - 2) ^ 2 * (4 - x) ^ 18
      + 56188665402125975552 * (x - 2) ^ 3 * (4 - x) ^ 17
      + 394153083783411138560 * (x - 2) ^ 4 * (4 - x) ^ 16
      + 2082033091206384189440 * (x - 2) ^ 5 * (4 - x) ^ 15
      + 8592998017215387140096 * (x - 2) ^ 6 * (4 - x) ^ 14
      + 28374949493517634764800 * (x - 2) ^ 7 * (4 - x) ^ 13
      + 76136195046468195713024 * (x - 2) ^ 8 * (4 - x) ^ 12
      + 167638578081557263679488 * (x - 2) ^ 9 * (4 - x) ^ 11
      + 304544772488880265887744 * (x - 2) ^ 10 * (4 - x) ^ 10
      + 457280310643080063614976 * (x - 2) ^ 11 * (4 - x) ^ 9
      + 566508574667221272363008 * (x - 2) ^ 12 * (4 - x) ^ 8
      + 575908781263778264121344 * (x - 2) ^ 13 * (4 - x) ^ 7
      + 475730876404348907159552 * (x - 2) ^ 14 * (4 - x) ^ 6
      + 314409202584213100953600 * (x - 2) ^ 15 * (4 - x) ^ 5
      + 162350909711430916767744 * (x - 2) ^ 16 * (4 - x) ^ 4
      + 63126261115695440855040 * (x - 2) ^ 17 * (4 - x) ^ 3
      + 17387502472873672441856 * (x - 2) ^ 18 * (4 - x) ^ 2
      + 3025000340473660833792 * (x - 2) ^ 19 * (4 - x) ^ 1
      + 250000021793009565696 * (x - 2) ^ 20 * (4 - x) ^ 0 := by positivity
  have hp : 0 ≤ 436207616
      + (-3879731200) * x ^ 1
      + 10494410752 * x ^ 2
      + 14434172928 * x ^ 3
      + 42230415360 * x ^ 4
      + 113207148544 * x ^ 5
      + 243539312640 * x ^ 6
      + 426638327808 * x ^ 7
      + 616398999552 * x ^ 8
      + 739708784640 * x ^ 9
      + 739708548096 * x ^ 10
      + 616420152320 * x ^ 11
      + 426750557184 * x ^ 12
      + 243856920576 * x ^ 13
      + 113799809536 * x ^ 14
      + 42674928576 * x ^ 15
      + 12551453040 * x ^ 16
      + 2789212496 * x ^ 17
      + 440402004 * x ^ 18
      + 44040192 * x ^ 19
      + 2097151 * x ^ 20 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 1048576 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_21]
  linarith only [hxp]

lemma geoBound_21_3 (x : ℝ) (hx₁ : 4 ≤ x) (hx₂ : x ≤ 8) :
    (2 : ℝ) ^ 21 * ((1 + x) ^ 21 + 1) - realPowerPoly x 21 ≥
      (2 : ℝ) ^ 20 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 4 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 8 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 250000021793009565696 * (x - 4) ^ 0 * (8 - x) ^ 20
      + 8950000626633252274176 * (x - 4) ^ 1 * (8 - x) ^ 19
      + 152200008343543712055296 * (x - 4) ^ 2 * (8 - x) ^ 18
      + 1634740068026056106311680 * (x - 4) ^ 3 * (8 - x) ^ 17
      + 12437554377700204829736960 * (x - 4) ^ 4 * (8 - x) ^ 16
      + 71251941577261385974284288 * (x - 4) ^ 5 * (8 - x) ^ 15
      + 318905954911339274873864192 * (x - 4) ^ 6 * (8 - x) ^ 14
      + 1141911740367661519956082688 * (x - 4) ^ 7 * (8 - x) ^ 13
      + 3322305990765329040111828992 * (x - 4) ^ 8 * (8 - x) ^ 12
      + 7931324593471423184765976576 * (x - 4) ^ 9 * (8 - x) ^ 11
      + 15621373739841745218661515264 * (x - 4) ^ 10 * (8 - x) ^ 10
      + 25428493706736481188966301696 * (x - 4) ^ 11 * (8 - x) ^ 9
      + 34149874310142953990528172032 * (x - 4) ^ 12 * (8 - x) ^ 8
      + 37631879062010946812213460992 * (x - 4) ^ 13 * (8 - x) ^ 7
      + 33694487537650133084055535616 * (x - 4) ^ 14 * (8 - x) ^ 6
      + 24135951345732064220284977152 * (x - 4) ^ 15 * (8 - x) ^ 5
      + 13507422695060454995690258432 * (x - 4) ^ 16 * (8 - x) ^ 4
      + 5691856312085588786945196032 * (x - 4) ^ 17 * (8 - x) ^ 3
      + 1698968065235338956615188480 * (x - 4) ^ 18 * (8 - x) ^ 2
      + 320299435118845341917511680 * (x - 4) ^ 19 * (8 - x) ^ 1
      + 28683531481406937996722176 * (x - 4) ^ 20 * (8 - x) ^ 0 := by positivity
  have hp : 0 ≤ 436207616
      + (-3879731200) * x ^ 1
      + 10494410752 * x ^ 2
      + 14434172928 * x ^ 3
      + 42230415360 * x ^ 4
      + 113207148544 * x ^ 5
      + 243539312640 * x ^ 6
      + 426638327808 * x ^ 7
      + 616398999552 * x ^ 8
      + 739708784640 * x ^ 9
      + 739708548096 * x ^ 10
      + 616420152320 * x ^ 11
      + 426750557184 * x ^ 12
      + 243856920576 * x ^ 13
      + 113799809536 * x ^ 14
      + 42674928576 * x ^ 15
      + 12551453040 * x ^ 16
      + 2789212496 * x ^ 17
      + 440402004 * x ^ 18
      + 44040192 * x ^ 19
      + 2097151 * x ^ 20 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 1099511627776 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_21]
  linarith only [hxp]

lemma geoBound_21 (x : ℝ) (hx₁ : 0 ≤ x) (hx₂ : x ≤ 8) :
    (2 : ℝ) ^ 21 * ((1 + x) ^ 21 + 1) - realPowerPoly x 21 ≥
      (2 : ℝ) ^ 20 * (x * (25 * (1 + x))) := by
  by_cases h0 : x ≤ 1
  · exact geoBound_21_0 x (by linarith) h0
  have h0 := le_of_lt (lt_of_not_ge h0)
  by_cases h1 : x ≤ 2
  · exact geoBound_21_1 x (by linarith) h1
  have h1 := le_of_lt (lt_of_not_ge h1)
  by_cases h2 : x ≤ 4
  · exact geoBound_21_2 x (by linarith) h2
  have h2 := le_of_lt (lt_of_not_ge h2)
  exact geoBound_21_3 x (by linarith) hx₂

lemma geoBound_22_0 (x : ℝ) (hx₁ : 0 ≤ x) (hx₂ : x ≤ 1) :
    (2 : ℝ) ^ 22 * ((1 + x) ^ 22 + 1) - realPowerPoly x 22 ≥
      (2 : ℝ) ^ 21 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 0 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 1 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 962592768 * (x - 0) ^ 0 * (1 - x) ^ 21
      + 10392436736 * (x - 0) ^ 1 * (1 - x) ^ 20
      + 35901145088 * (x - 0) ^ 2 * (1 - x) ^ 19
      + 20351287296 * (x - 0) ^ 3 * (1 - x) ^ 18
      + 419557277696 * (x - 0) ^ 4 * (1 - x) ^ 17
      + 8352837468160 * (x - 0) ^ 5 * (1 - x) ^ 16
      + 63643077574656 * (x - 0) ^ 6 * (1 - x) ^ 15
      + 303248029024256 * (x - 0) ^ 7 * (1 - x) ^ 14
      + 1054121619750912 * (x - 0) ^ 8 * (1 - x) ^ 13
      + 2867364354445312 * (x - 0) ^ 9 * (1 - x) ^ 12
      + 6332250399350784 * (x - 0) ^ 10 * (1 - x) ^ 11
      + 11574516063621120 * (x - 0) ^ 11 * (1 - x) ^ 10
      + 17658231313547264 * (x - 0) ^ 12 * (1 - x) ^ 9
      + 22500168938779648 * (x - 0) ^ 13 * (1 - x) ^ 8
      + 23818210607329280 * (x - 0) ^ 14 * (1 - x) ^ 7
      + 20722216760016768 * (x - 0) ^ 15 * (1 - x) ^ 6
      + 14569524587192320 * (x - 0) ^ 16 * (1 - x) ^ 5
      + 8073147988699120 * (x - 0) ^ 17 * (1 - x) ^ 4
      + 3393691062503200 * (x - 0) ^ 18 * (1 - x) ^ 3
      + 1017113228254616 * (x - 0) ^ 19 * (1 - x) ^ 2
      + 193626821341840 * (x - 0) ^ 20 * (1 - x) ^ 1
      + 17596969767079 * (x - 0) ^ 21 * (1 - x) ^ 0 := by positivity
  have hp : 0 ≤ 962592768
      + (-9822011392) * x ^ 1
      + 30196891648 * x ^ 2
      + 32544129024 * x ^ 3
      + 106069753856 * x ^ 4
      + 309456863232 * x ^ 5
      + 713450586112 * x ^ 6
      + 1340397617152 * x ^ 7
      + 2086043058176 * x ^ 8
      + 2712162095104 * x ^ 9
      + 2958796709888 * x ^ 10
      + 2712239771648 * x ^ 11
      + 2086335922176 * x ^ 12
      + 1341214020608 * x ^ 13
      + 715313516544 * x ^ 14
      + 312949555072 * x ^ 15
      + 110452781824 * x ^ 16
      + 30681331824 * x ^ 17
      + 6459228512 * x ^ 18
      + 968884312 * x ^ 19
      + 92274688 * x ^ 20
      + 4194303 * x ^ 21 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 1 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_22]
  linarith only [hxp]

lemma geoBound_22_1 (x : ℝ) (hx₁ : 1 ≤ x) (hx₂ : x ≤ 2) :
    (2 : ℝ) ^ 22 * ((1 + x) ^ 22 + 1) - realPowerPoly x 22 ≥
      (2 : ℝ) ^ 21 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 1 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 2 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 17596969767079 * (x - 1) ^ 0 * (2 - x) ^ 21
      + 545445908875478 * (x - 1) ^ 1 * (2 - x) ^ 20
      + 8053494978927376 * (x - 1) ^ 2 * (2 - x) ^ 19
      + 75331985713094368 * (x - 1) ^ 3 * (2 - x) ^ 18
      + 500814932122645504 * (x - 1) ^ 4 * (2 - x) ^ 17
      + 2516272741076264064 * (x - 1) ^ 5 * (2 - x) ^ 16
      + 9918326940764755328 * (x - 1) ^ 6 * (2 - x) ^ 15
      + 31423095313956121856 * (x - 1) ^ 7 * (2 - x) ^ 14
      + 81321453163031530496 * (x - 1) ^ 8 * (2 - x) ^ 13
      + 173748392747400122368 * (x - 1) ^ 9 * (2 - x) ^ 12
      + 308467819128119871488 * (x - 1) ^ 10 * (2 - x) ^ 11
      + 456464811564532060160 * (x - 1) ^ 11 * (2 - x) ^ 10
      + 563002097694872039424 * (x - 1) ^ 12 * (2 - x) ^ 9
      + 577001265737234112512 * (x - 1) ^ 13 * (2 - x) ^ 8
      + 488188198362756939776 * (x - 1) ^ 14 * (2 - x) ^ 7
      + 337381350665549250560 * (x - 1) ^ 15 * (2 - x) ^ 6
      + 187393900466242715648 * (x - 1) ^ 16 * (2 - x) ^ 5
      + 81649496025904971776 * (x - 1) ^ 17 * (2 - x) ^ 4
      + 26883741889605926912 * (x - 1) ^ 18 * (2 - x) ^ 3
      + 6290364735785271296 * (x - 1) ^ 19 * (2 - x) ^ 2
      + 932313773852590080 * (x - 1) ^ 20 * (2 - x) ^ 1
      + 65810480261758976 * (x - 1) ^ 21 * (2 - x) ^ 0 := by positivity
  have hp : 0 ≤ 962592768
      + (-9822011392) * x ^ 1
      + 30196891648 * x ^ 2
      + 32544129024 * x ^ 3
      + 106069753856 * x ^ 4
      + 309456863232 * x ^ 5
      + 713450586112 * x ^ 6
      + 1340397617152 * x ^ 7
      + 2086043058176 * x ^ 8
      + 2712162095104 * x ^ 9
      + 2958796709888 * x ^ 10
      + 2712239771648 * x ^ 11
      + 2086335922176 * x ^ 12
      + 1341214020608 * x ^ 13
      + 715313516544 * x ^ 14
      + 312949555072 * x ^ 15
      + 110452781824 * x ^ 16
      + 30681331824 * x ^ 17
      + 6459228512 * x ^ 18
      + 968884312 * x ^ 19
      + 92274688 * x ^ 20
      + 4194303 * x ^ 21 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 1 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_22]
  linarith only [hxp]

lemma geoBound_22_2 (x : ℝ) (hx₁ : 2 ≤ x) (hx₂ : x ≤ 4) :
    (2 : ℝ) ^ 22 * ((1 + x) ^ 22 + 1) - realPowerPoly x 22 ≥
      (2 : ℝ) ^ 21 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 2 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 4 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 65810480261758976 * (x - 2) ^ 0 * (4 - x) ^ 21
      + 2281432708785635328 * (x - 2) ^ 1 * (4 - x) ^ 20
      + 37665613775554740224 * (x - 2) ^ 2 * (4 - x) ^ 19
      + 393874464266101194752 * (x - 2) ^ 3 * (4 - x) ^ 18
      + 2926798508930229075968 * (x - 2) ^ 4 * (4 - x) ^ 17
      + 16433699128268199821312 * (x - 2) ^ 5 * (4 - x) ^ 16
      + 72378210321920021233664 * (x - 2) ^ 6 * (4 - x) ^ 15
      + 256179361696037772197888 * (x - 2) ^ 7 * (4 - x) ^ 14
      + 740565914591081837625344 * (x - 2) ^ 8 * (4 - x) ^ 13
      + 1767191940783455632097280 * (x - 2) ^ 9 * (4 - x) ^ 12
      + 3503651994853037557415936 * (x - 2) ^ 10 * (4 - x) ^ 11
      + 5789126286279285086879744 * (x - 2) ^ 11 * (4 - x) ^ 10
      + 7971850807820612175659008 * (x - 2) ^ 12 * (4 - x) ^ 9
      + 9120534915606813756882944 * (x - 2) ^ 13 * (4 - x) ^ 8
      + 8613470357255066476347392 * (x - 2) ^ 14 * (4 - x) ^ 7
      + 6643762281373989160878080 * (x - 2) ^ 15 * (4 - x) ^ 6
      + 4118196637061107471613952 * (x - 2) ^ 16 * (4 - x) ^ 5
      + 2002266335602784465846272 * (x - 2) ^ 17 * (4 - x) ^ 4
      + 735587530987580629712896 * (x - 2) ^ 18 * (4 - x) ^ 3
      + 192025007484348085043200 * (x - 2) ^ 19 * (4 - x) ^ 2
      + 31750001092691549487104 * (x - 2) ^ 20 * (4 - x) ^ 1
      + 2500000073122809118720 * (x - 2) ^ 21 * (4 - x) ^ 0 := by positivity
  have hp : 0 ≤ 962592768
      + (-9822011392) * x ^ 1
      + 30196891648 * x ^ 2
      + 32544129024 * x ^ 3
      + 106069753856 * x ^ 4
      + 309456863232 * x ^ 5
      + 713450586112 * x ^ 6
      + 1340397617152 * x ^ 7
      + 2086043058176 * x ^ 8
      + 2712162095104 * x ^ 9
      + 2958796709888 * x ^ 10
      + 2712239771648 * x ^ 11
      + 2086335922176 * x ^ 12
      + 1341214020608 * x ^ 13
      + 715313516544 * x ^ 14
      + 312949555072 * x ^ 15
      + 110452781824 * x ^ 16
      + 30681331824 * x ^ 17
      + 6459228512 * x ^ 18
      + 968884312 * x ^ 19
      + 92274688 * x ^ 20
      + 4194303 * x ^ 21 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 2097152 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_22]
  linarith only [hxp]

lemma geoBound_22_3 (x : ℝ) (hx₁ : 4 ≤ x) (hx₂ : x ≤ 8) :
    (2 : ℝ) ^ 22 * ((1 + x) ^ 22 + 1) - realPowerPoly x 22 ≥
      (2 : ℝ) ^ 21 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 4 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 8 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 2500000073122809118720 * (x - 4) ^ 0 * (8 - x) ^ 21
      + 94000002421353875505152 * (x - 4) ^ 1 * (8 - x) ^ 20
      + 1683100037016515636101120 * (x - 4) ^ 2 * (8 - x) ^ 19
      + 19087000347365694559485952 * (x - 4) ^ 3 * (8 - x) ^ 18
      + 153800862239405763136061440 * (x - 4) ^ 4 * (8 - x) ^ 17
      + 936395383294232377040044032 * (x - 4) ^ 5 * (8 - x) ^ 16
      + 4471594464459735750372491264 * (x - 4) ^ 6 * (8 - x) ^ 15
      + 17159424526209112057969639424 * (x - 4) ^ 7 * (8 - x) ^ 14
      + 53777471167612204935859404800 * (x - 4) ^ 8 * (8 - x) ^ 13
      + 139114753844892870704707403776 * (x - 4) ^ 9 * (8 - x) ^ 12
      + 298977580577314083240125923328 * (x - 4) ^ 10 * (8 - x) ^ 11
      + 535469665572797657237512257536 * (x - 4) ^ 11 * (8 - x) ^ 10
      + 799211631695586211320041570304 * (x - 4) ^ 12 * (8 - x) ^ 9
      + 991016530327602269207090167808 * (x - 4) ^ 13 * (8 - x) ^ 8
      + 1014318700243046175760864772096 * (x - 4) ^ 14 * (8 - x) ^ 7
      + 847860290140288599308021792768 * (x - 4) ^ 15 * (8 - x) ^ 6
      + 569521351524545360652488671232 * (x - 4) ^ 16 * (8 - x) ^ 5
      + 300052171662583336094903828480 * (x - 4) ^ 17 * (8 - x) ^ 4
      + 119443094236971774877991174144 * (x - 4) ^ 18 * (8 - x) ^ 3
      + 33784419510466804941502545920 * (x - 4) ^ 19 * (8 - x) ^ 2
      + 6052225144957023101827153920 * (x - 4) ^ 20 * (8 - x) ^ 1
      + 516303566731135739632812032 * (x - 4) ^ 21 * (8 - x) ^ 0 := by positivity
  have hp : 0 ≤ 962592768
      + (-9822011392) * x ^ 1
      + 30196891648 * x ^ 2
      + 32544129024 * x ^ 3
      + 106069753856 * x ^ 4
      + 309456863232 * x ^ 5
      + 713450586112 * x ^ 6
      + 1340397617152 * x ^ 7
      + 2086043058176 * x ^ 8
      + 2712162095104 * x ^ 9
      + 2958796709888 * x ^ 10
      + 2712239771648 * x ^ 11
      + 2086335922176 * x ^ 12
      + 1341214020608 * x ^ 13
      + 715313516544 * x ^ 14
      + 312949555072 * x ^ 15
      + 110452781824 * x ^ 16
      + 30681331824 * x ^ 17
      + 6459228512 * x ^ 18
      + 968884312 * x ^ 19
      + 92274688 * x ^ 20
      + 4194303 * x ^ 21 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 4398046511104 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_22]
  linarith only [hxp]

lemma geoBound_22 (x : ℝ) (hx₁ : 0 ≤ x) (hx₂ : x ≤ 8) :
    (2 : ℝ) ^ 22 * ((1 + x) ^ 22 + 1) - realPowerPoly x 22 ≥
      (2 : ℝ) ^ 21 * (x * (25 * (1 + x))) := by
  by_cases h0 : x ≤ 1
  · exact geoBound_22_0 x (by linarith) h0
  have h0 := le_of_lt (lt_of_not_ge h0)
  by_cases h1 : x ≤ 2
  · exact geoBound_22_1 x (by linarith) h1
  have h1 := le_of_lt (lt_of_not_ge h1)
  by_cases h2 : x ≤ 4
  · exact geoBound_22_2 x (by linarith) h2
  have h2 := le_of_lt (lt_of_not_ge h2)
  exact geoBound_22_3 x (by linarith) hx₂

lemma geoBound_23_0 (x : ℝ) (hx₁ : 0 ≤ x) (hx₂ : x ≤ (1 / 2 : ℝ)) :
    (2 : ℝ) ^ 23 * ((1 + x) ^ 23 + 1) - realPowerPoly x 23 ≥
      (2 : ℝ) ^ 22 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 0 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ (1 / 2 : ℝ) - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 8866461766385664 * (x - 0) ^ 0 * ((1 / 2 : ℝ) - x) ^ 22
      + 143657791238701056 * (x - 0) ^ 1 * ((1 / 2 : ℝ) - x) ^ 21
      + 1058233762246033408 * (x - 0) ^ 2 * ((1 / 2 : ℝ) - x) ^ 20
      + 4686079524918525952 * (x - 0) ^ 3 * ((1 / 2 : ℝ) - x) ^ 19
      + 14246169919673597952 * (x - 0) ^ 4 * ((1 / 2 : ℝ) - x) ^ 18
      + 35304602860695584768 * (x - 0) ^ 5 * ((1 / 2 : ℝ) - x) ^ 17
      + 96056112503163191296 * (x - 0) ^ 6 * ((1 / 2 : ℝ) - x) ^ 16
      + 320768613248038600704 * (x - 0) ^ 7 * ((1 / 2 : ℝ) - x) ^ 15
      + 1040649556633373900800 * (x - 0) ^ 8 * ((1 / 2 : ℝ) - x) ^ 14
      + 2785123134071258480640 * (x - 0) ^ 9 * ((1 / 2 : ℝ) - x) ^ 13
      + 5942456545881876332544 * (x - 0) ^ 10 * ((1 / 2 : ℝ) - x) ^ 12
      + 10172589202719937396736 * (x - 0) ^ 11 * ((1 / 2 : ℝ) - x) ^ 11
      + 14134735766368198590464 * (x - 0) ^ 12 * ((1 / 2 : ℝ) - x) ^ 10
      + 16076979504709181112320 * (x - 0) ^ 13 * ((1 / 2 : ℝ) - x) ^ 9
      + 15023891941940005699584 * (x - 0) ^ 14 * ((1 / 2 : ℝ) - x) ^ 8
      + 11519089245646598406144 * (x - 0) ^ 15 * ((1 / 2 : ℝ) - x) ^ 7
      + 7196349729351095169024 * (x - 0) ^ 16 * ((1 / 2 : ℝ) - x) ^ 6
      + 3614055762855560009728 * (x - 0) ^ 17 * ((1 / 2 : ℝ) - x) ^ 5
      + 1426651105373280361984 * (x - 0) ^ 18 * ((1 / 2 : ℝ) - x) ^ 4
      + 426937616273234088832 * (x - 0) ^ 19 * ((1 / 2 : ℝ) - x) ^ 3
      + 91147346846950615024 * (x - 0) ^ 20 * ((1 / 2 : ℝ) - x) ^ 2
      + 12377960160417199456 * (x - 0) ^ 21 * ((1 / 2 : ℝ) - x) ^ 1
      + 804004819456617199 * (x - 0) ^ 22 * ((1 / 2 : ℝ) - x) ^ 0 := by positivity
  have hp : 0 ≤ 2113929216
      + (-24511512576) * x ^ 1
      + 85423292416 * x ^ 2
      + 67118301184 * x ^ 3
      + 260846125056 * x ^ 4
      + 832599752704 * x ^ 5
      + 2049222967296 * x ^ 6
      + 4109643874304 * x ^ 7
      + 6853633130496 * x ^ 8
      + 9596590997504 * x ^ 9
      + 11341909508096 * x ^ 10
      + 11342037254144 * x ^ 11
      + 9597130526720 * x ^ 12
      + 6855092789248 * x ^ 13
      + 4113053756416 * x ^ 14
      + 2056526165760 * x ^ 15
      + 846804760256 * x ^ 16
      + 282268248512 * x ^ 17
      + 74281121632 * x ^ 18
      + 14856225136 * x ^ 19
      + 2122317916 * x ^ 20
      + 192937984 * x ^ 21
      + 8388607 * x ^ 22 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 1 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_23]
  linarith only [hxp]

lemma geoBound_23_1 (x : ℝ) (hx₁ : (1 / 2 : ℝ) ≤ x) (hx₂ : x ≤ 1) :
    (2 : ℝ) ^ 23 * ((1 + x) ^ 23 + 1) - realPowerPoly x 23 ≥
      (2 : ℝ) ^ 22 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - (1 / 2 : ℝ) := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 1 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 804004819456617199 * (x - (1 / 2 : ℝ)) ^ 0 * (1 - x) ^ 22
      + 22998251895673957300 * (x - (1 / 2 : ℝ)) ^ 1 * (1 - x) ^ 21
      + 314173473287342529748 * (x - (1 / 2 : ℝ)) ^ 2 * (1 - x) ^ 20
      + 2726809098559866860768 * (x - (1 / 2 : ℝ)) ^ 3 * (1 - x) ^ 19
      + 16874233253036327163728 * (x - (1 / 2 : ℝ)) ^ 4 * (1 - x) ^ 18
      + 79195606080586839563840 * (x - (1 / 2 : ℝ)) ^ 5 * (1 - x) ^ 17
      + 292728836791124781457856 * (x - (1 / 2 : ℝ)) ^ 6 * (1 - x) ^ 16
      + 873444874352110579460096 * (x - (1 / 2 : ℝ)) ^ 7 * (1 - x) ^ 15
      + 2139205523509435309778432 * (x - (1 / 2 : ℝ)) ^ 8 * (1 - x) ^ 14
      + 4349169979230079950039040 * (x - (1 / 2 : ℝ)) ^ 9 * (1 - x) ^ 13
      + 7393584858978176358221824 * (x - (1 / 2 : ℝ)) ^ 10 * (1 - x) ^ 12
      + 10552866442065204387856384 * (x - (1 / 2 : ℝ)) ^ 11 * (1 - x) ^ 11
      + 12662378268019427156402176 * (x - (1 / 2 : ℝ)) ^ 12 * (1 - x) ^ 10
      + 12755511635966898572787712 * (x - (1 / 2 : ℝ)) ^ 13 * (1 - x) ^ 9
      + 10742809203946904246779904 * (x - (1 / 2 : ℝ)) ^ 14 * (1 - x) ^ 8
      + 7509132340316223163596800 * (x - (1 / 2 : ℝ)) ^ 15 * (1 - x) ^ 7
      + 4307228027411010896461824 * (x - (1 / 2 : ℝ)) ^ 16 * (1 - x) ^ 6
      + 1993780797821431140581376 * (x - (1 / 2 : ℝ)) ^ 17 * (1 - x) ^ 5
      + 726591942935735706058752 * (x - (1 / 2 : ℝ)) ^ 18 * (1 - x) ^ 4
      + 200744332833431891214336 * (x - (1 / 2 : ℝ)) ^ 19 * (1 - x) ^ 3
      + 39527974606595035234304 * (x - (1 / 2 : ℝ)) ^ 20 * (1 - x) ^ 2
      + 4943137800870424477696 * (x - (1 / 2 : ℝ)) ^ 21 * (1 - x) ^ 1
      + 295106887739882078208 * (x - (1 / 2 : ℝ)) ^ 22 * (1 - x) ^ 0 := by positivity
  have hp : 0 ≤ 2113929216
      + (-24511512576) * x ^ 1
      + 85423292416 * x ^ 2
      + 67118301184 * x ^ 3
      + 260846125056 * x ^ 4
      + 832599752704 * x ^ 5
      + 2049222967296 * x ^ 6
      + 4109643874304 * x ^ 7
      + 6853633130496 * x ^ 8
      + 9596590997504 * x ^ 9
      + 11341909508096 * x ^ 10
      + 11342037254144 * x ^ 11
      + 9597130526720 * x ^ 12
      + 6855092789248 * x ^ 13
      + 4113053756416 * x ^ 14
      + 2056526165760 * x ^ 15
      + 846804760256 * x ^ 16
      + 282268248512 * x ^ 17
      + 74281121632 * x ^ 18
      + 14856225136 * x ^ 19
      + 2122317916 * x ^ 20
      + 192937984 * x ^ 21
      + 8388607 * x ^ 22 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 1 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_23]
  linarith only [hxp]

lemma geoBound_23_2 (x : ℝ) (hx₁ : 1 ≤ x) (hx₂ : x ≤ 2) :
    (2 : ℝ) ^ 23 * ((1 + x) ^ 23 + 1) - realPowerPoly x 23 ≥
      (2 : ℝ) ^ 22 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 1 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 2 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 70358964858027 * (x - 1) ^ 0 * (2 - x) ^ 22
      + 2286619899056284 * (x - 1) ^ 1 * (2 - x) ^ 21
      + 35477579862575888 * (x - 1) ^ 2 * (2 - x) ^ 20
      + 349579512560235408 * (x - 1) ^ 3 * (2 - x) ^ 19
      + 2454877461128047344 * (x - 1) ^ 4 * (2 - x) ^ 18
      + 13068467440209142080 * (x - 1) ^ 5 * (2 - x) ^ 17
      + 54766179159363693504 * (x - 1) ^ 6 * (2 - x) ^ 16
      + 185190367783297137920 * (x - 1) ^ 7 * (2 - x) ^ 15
      + 513799974404837009408 * (x - 1) ^ 8 * (2 - x) ^ 14
      + 1182881499622223752192 * (x - 1) ^ 9 * (2 - x) ^ 13
      + 2276305396697806686208 * (x - 1) ^ 10 * (2 - x) ^ 12
      + 3676602011313987334144 * (x - 1) ^ 11 * (2 - x) ^ 11
      + 4990736734235763785728 * (x - 1) ^ 12 * (2 - x) ^ 10
      + 5685970584135934246912 * (x - 1) ^ 13 * (2 - x) ^ 9
      + 5414730442085544083456 * (x - 1) ^ 14 * (2 - x) ^ 8
      + 4278639182646123560960 * (x - 1) ^ 15 * (2 - x) ^ 7
      + 2773857403508878475264 * (x - 1) ^ 16 * (2 - x) ^ 6
      + 1450959391381079982080 * (x - 1) ^ 17 * (2 - x) ^ 5
      + 597431473765000675328 * (x - 1) ^ 18 * (2 - x) ^ 4
      + 186463833195416649728 * (x - 1) ^ 19 * (2 - x) ^ 3
      + 41471435717189042176 * (x - 1) ^ 20 * (2 - x) ^ 2
      + 5857124205790756864 * (x - 1) ^ 21 * (2 - x) ^ 1
      + 394862882191310848 * (x - 1) ^ 22 * (2 - x) ^ 0 := by positivity
  have hp : 0 ≤ 2113929216
      + (-24511512576) * x ^ 1
      + 85423292416 * x ^ 2
      + 67118301184 * x ^ 3
      + 260846125056 * x ^ 4
      + 832599752704 * x ^ 5
      + 2049222967296 * x ^ 6
      + 4109643874304 * x ^ 7
      + 6853633130496 * x ^ 8
      + 9596590997504 * x ^ 9
      + 11341909508096 * x ^ 10
      + 11342037254144 * x ^ 11
      + 9597130526720 * x ^ 12
      + 6855092789248 * x ^ 13
      + 4113053756416 * x ^ 14
      + 2056526165760 * x ^ 15
      + 846804760256 * x ^ 16
      + 282268248512 * x ^ 17
      + 74281121632 * x ^ 18
      + 14856225136 * x ^ 19
      + 2122317916 * x ^ 20
      + 192937984 * x ^ 21
      + 8388607 * x ^ 22 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 1 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_23]
  linarith only [hxp]

lemma geoBound_23_3 (x : ℝ) (hx₁ : 2 ≤ x) (hx₂ : x ≤ 4) :
    (2 : ℝ) ^ 23 * ((1 + x) ^ 23 + 1) - realPowerPoly x 23 ≥
      (2 : ℝ) ^ 22 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 2 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 4 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 394862882191310848 * (x - 2) ^ 0 * (4 - x) ^ 22
      + 14346701813045002240 * (x - 2) ^ 1 * (4 - x) ^ 21
      + 248808025014856056832 * (x - 2) ^ 2 * (4 - x) ^ 20
      + 2739903050187681038336 * (x - 2) ^ 3 * (4 - x) ^ 19
      + 21499536130395456143360 * (x - 2) ^ 4 * (4 - x) ^ 18
      + 127870178727680081395712 * (x - 2) ^ 5 * (4 - x) ^ 17
      + 598606231646980014080000 * (x - 2) ^ 6 * (4 - x) ^ 16
      + 2260858140465013974892544 * (x - 2) ^ 7 * (4 - x) ^ 15
      + 7005188571549752298045440 * (x - 2) ^ 8 * (4 - x) ^ 14
      + 18008809210254753412415488 * (x - 2) ^ 9 * (4 - x) ^ 13
      + 38693827730049444050108416 * (x - 2) ^ 10 * (4 - x) ^ 12
      + 69771270947887836980838400 * (x - 2) ^ 11 * (4 - x) ^ 11
      + 105722357696066755206578176 * (x - 2) ^ 12 * (4 - x) ^ 10
      + 134441705421684042580885504 * (x - 2) ^ 13 * (4 - x) ^ 9
      + 142886159289515037207560192 * (x - 2) ^ 14 * (4 - x) ^ 8
      + 125997267628929024731906048 * (x - 2) ^ 15 * (4 - x) ^ 7
      + 91146796425979852945883136 * (x - 2) ^ 16 * (4 - x) ^ 6
      + 53195561214245076253802496 * (x - 2) ^ 17 * (4 - x) ^ 5
      + 24436187291135978640506880 * (x - 2) ^ 18 * (4 - x) ^ 4
      + 8508024987273768921464832 * (x - 2) ^ 19 * (4 - x) ^ 3
      + 2110750005816565623160832 * (x - 2) ^ 20 * (4 - x) ^ 2
      + 332500001673397695152128 * (x - 2) ^ 21 * (4 - x) ^ 1
      + 25000000149121237254144 * (x - 2) ^ 22 * (4 - x) ^ 0 := by positivity
  have hp : 0 ≤ 2113929216
      + (-24511512576) * x ^ 1
      + 85423292416 * x ^ 2
      + 67118301184 * x ^ 3
      + 260846125056 * x ^ 4
      + 832599752704 * x ^ 5
      + 2049222967296 * x ^ 6
      + 4109643874304 * x ^ 7
      + 6853633130496 * x ^ 8
      + 9596590997504 * x ^ 9
      + 11341909508096 * x ^ 10
      + 11342037254144 * x ^ 11
      + 9597130526720 * x ^ 12
      + 6855092789248 * x ^ 13
      + 4113053756416 * x ^ 14
      + 2056526165760 * x ^ 15
      + 846804760256 * x ^ 16
      + 282268248512 * x ^ 17
      + 74281121632 * x ^ 18
      + 14856225136 * x ^ 19
      + 2122317916 * x ^ 20
      + 192937984 * x ^ 21
      + 8388607 * x ^ 22 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 4194304 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_23]
  linarith only [hxp]

lemma geoBound_23_4 (x : ℝ) (hx₁ : 4 ≤ x) (hx₂ : x ≤ 8) :
    (2 : ℝ) ^ 23 * ((1 + x) ^ 23 + 1) - realPowerPoly x 23 ≥
      (2 : ℝ) ^ 22 * (x * (25 * (1 + x))) := by
  have h₁ : 0 ≤ x - 4 := sub_nonneg.mpr hx₁
  have h₂ : 0 ≤ 8 - x := sub_nonneg.mpr hx₂
  have hx : 0 ≤ x := by linarith
  have hsum : 0 ≤ 25000000149121237254144 * (x - 4) ^ 0 * (8 - x) ^ 22
      + 985000006495206268469248 * (x - 4) ^ 1 * (8 - x) ^ 21
      + 18523000122441205154840576 * (x - 4) ^ 2 * (8 - x) ^ 20
      + 221165801372803355539144704 * (x - 4) ^ 3 * (8 - x) ^ 19
      + 1881574610419793318293536768 * (x - 4) ^ 4 * (8 - x) ^ 18
      + 12132369265281311208816771072 * (x - 4) ^ 5 * (8 - x) ^ 17
      + 61571061224177923645369221120 * (x - 4) ^ 6 * (8 - x) ^ 16
      + 252082944741427792242494406656 * (x - 4) ^ 7 * (8 - x) ^ 15
      + 846644351341454558419943948288 * (x - 4) ^ 8 * (8 - x) ^ 14
      + 2359142016913471351608624283648 * (x - 4) ^ 9 * (8 - x) ^ 13
      + 5493841373285942434422505603072 * (x - 4) ^ 10 * (8 - x) ^ 12
      + 10736293108480588945141176205312 * (x - 4) ^ 11 * (8 - x) ^ 11
      + 17630570306760965284047018262528 * (x - 4) ^ 12 * (8 - x) ^ 10
      + 24295974690399266178374884655104 * (x - 4) ^ 13 * (8 - x) ^ 9
      + 27981484567657038690488177131520 * (x - 4) ^ 14 * (8 - x) ^ 8
      + 26736339521748736326899465191424 * (x - 4) ^ 15 * (8 - x) ^ 7
      + 20956698746972403284544529104896 * (x - 4) ^ 16 * (8 - x) ^ 6
      + 13251906047399642817529911443456 * (x - 4) ^ 17 * (8 - x) ^ 5
      + 6595370032751039801758714953728 * (x - 4) ^ 18 * (8 - x) ^ 4
      + 2487819891183978669844899823616 * (x - 4) ^ 19 * (8 - x) ^ 3
      + 668641802539251568799691833344 * (x - 4) ^ 20 * (8 - x) ^ 2
      + 114103088263024611793523703808 * (x - 4) ^ 21 * (8 - x) ^ 1
      + 9293464201555308432458776576 * (x - 4) ^ 22 * (8 - x) ^ 0 := by positivity
  have hp : 0 ≤ 2113929216
      + (-24511512576) * x ^ 1
      + 85423292416 * x ^ 2
      + 67118301184 * x ^ 3
      + 260846125056 * x ^ 4
      + 832599752704 * x ^ 5
      + 2049222967296 * x ^ 6
      + 4109643874304 * x ^ 7
      + 6853633130496 * x ^ 8
      + 9596590997504 * x ^ 9
      + 11341909508096 * x ^ 10
      + 11342037254144 * x ^ 11
      + 9597130526720 * x ^ 12
      + 6855092789248 * x ^ 13
      + 4113053756416 * x ^ 14
      + 2056526165760 * x ^ 15
      + 846804760256 * x ^ 16
      + 282268248512 * x ^ 17
      + 74281121632 * x ^ 18
      + 14856225136 * x ^ 19
      + 2122317916 * x ^ 20
      + 192937984 * x ^ 21
      + 8388607 * x ^ 22 := by
    apply (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 17592186044416 by norm_num)).mp
    convert hsum using 1 <;> first | rfl | ring
  have hxp := mul_nonneg hx hp
  rw [realPowerPoly_23]
  linarith only [hxp]

lemma geoBound_23 (x : ℝ) (hx₁ : 0 ≤ x) (hx₂ : x ≤ 8) :
    (2 : ℝ) ^ 23 * ((1 + x) ^ 23 + 1) - realPowerPoly x 23 ≥
      (2 : ℝ) ^ 22 * (x * (25 * (1 + x))) := by
  by_cases h0 : x ≤ (1 / 2 : ℝ)
  · exact geoBound_23_0 x (by linarith) h0
  have h0 := le_of_lt (lt_of_not_ge h0)
  by_cases h1 : x ≤ 1
  · exact geoBound_23_1 x (by linarith) h1
  have h1 := le_of_lt (lt_of_not_ge h1)
  by_cases h2 : x ≤ 2
  · exact geoBound_23_2 x (by linarith) h2
  have h2 := le_of_lt (lt_of_not_ge h2)
  by_cases h3 : x ≤ 4
  · exact geoBound_23_3 x (by linarith) h3
  have h3 := le_of_lt (lt_of_not_ge h3)
  exact geoBound_23_4 x (by linarith) hx₂

lemma geoBound_finite (x : ℝ) (hx₁ : 0 ≤ x) (hx₂ : x ≤ 8)
    (n : ℕ) (hn₁ : 5 ≤ n) (hn₂ : n < 24) :
    (2 : ℝ) ^ n * ((1 + x) ^ n + 1) - realPowerPoly x n ≥
      (2 : ℝ) ^ (n - 1) * (x * (25 * (1 + x))) := by
  interval_cases n <;> first
    | exact geoBound_5 x hx₁ hx₂
    | exact geoBound_6 x hx₁ hx₂
    | exact geoBound_7 x hx₁ hx₂
    | exact geoBound_8 x hx₁ hx₂
    | exact geoBound_9 x hx₁ hx₂
    | exact geoBound_10 x hx₁ hx₂
    | exact geoBound_11 x hx₁ hx₂
    | exact geoBound_12 x hx₁ hx₂
    | exact geoBound_13 x hx₁ hx₂
    | exact geoBound_14 x hx₁ hx₂
    | exact geoBound_15 x hx₁ hx₂
    | exact geoBound_16 x hx₁ hx₂
    | exact geoBound_17 x hx₁ hx₂
    | exact geoBound_18 x hx₁ hx₂
    | exact geoBound_19 x hx₁ hx₂
    | exact geoBound_20 x hx₁ hx₂
    | exact geoBound_21 x hx₁ hx₂
    | exact geoBound_22 x hx₁ hx₂
    | exact geoBound_23 x hx₁ hx₂

lemma boundary_finite (z : ℂ) (hz : ‖z - 2‖ = 1) (n : ℕ)
    (hn₁ : 5 ≤ n) (hn₂ : n < 24) : 5 * ‖z‖ ≤ ‖geo z n‖ := by
  by_cases he : z = 1
  · have h5 : (5 : ℝ) ≤ n := by exact_mod_cast hn₁
    simpa [he, geo_at_one] using h5
  let x := ‖z‖ ^ 2 - 1
  have ⟨hδ, hr⟩ := disk_boundary_coords z hz
  have hRe : 2 * z.re = 2 + x / 2 := by
    dsimp [x]
    linarith
  have hnorm : Complex.normSq z = 1 + x := by
    rw [Complex.normSq_eq_norm_sq]
    dsimp [x]
    ring
  have hδx : ‖z - 1‖ ^ 2 = x / 2 := by dsimp [x]; linarith
  have hxp : 0 < x := by
    linarith [sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr he))]
  have hr3 : ‖z‖ ≤ 3 := by
    calc
      ‖z‖ = ‖z - 2 + 2‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - 2‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
      _ = 3 := by rw [hz]; norm_num
  have hx8 : x ≤ 8 := by
    dsimp [x]
    have := (sq_le_sq₀ (norm_nonneg z) (by norm_num : (0 : ℝ) ≤ 3)).mpr hr3
    linarith
  have hbound := geoBound_finite x hxp.le hx8 n hn₁ hn₂
  rw [realPowerPoly_eq z x hRe hnorm] at hbound
  have hn2 : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ', show n - 1 + 1 = n by omega]
  rw [hn2, ← mul_sub, mul_assoc] at hbound
  have hp : 0 < (2 : ℝ) ^ (n - 1) := by positivity
  have hscaled : x * (25 * (1 + x)) ≤
      2 * ((1 + x) ^ n + 1 - 2 * (z ^ n).re) := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hbound]
  have heval : (1 + x) ^ n + 1 - 2 * (z ^ n).re = ‖z ^ n - 1‖ ^ 2 := by
    rw [show 1 + x = ‖z‖ ^ 2 by linarith [hr], ← pow_mul, mul_comm 2 n, pow_mul,
      ← norm_pow]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, sub_zero]
    ring
  rw [heval, ← geo_mul_sub, norm_mul, mul_pow, hδx] at hscaled
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  apply le_of_mul_le_mul_left _ hxp
  nlinarith only [hscaled, show 1 + x = ‖z‖ ^ 2 by dsimp [x]; ring]

lemma disk_geo_large (z : ℂ) (hz : ‖z - 2‖ ≤ 1) (n : ℕ) (hn : 5 ≤ n) :
    5 * ‖z‖ ≤ ‖geo z n‖ := by
  apply geo_ge_of_boundary n (by omega) differentiable_id z hz
  intro w hw
  by_cases h : n < 24
  · exact boundary_finite w hw n hn h
  · exact disk_large_boundary w hw n (by omega)

lemma parabola_iff_norm (c : ℂ) :
    inParabola c ↔ 17 * ‖c‖ ≤ 15 * c.re + 8 * c.im + 8 := by
  let A := 15 * c.re + 8 * c.im
  let T := -8 * c.re + 15 * c.im
  let r := ‖c‖
  have hr : 0 ≤ r := norm_nonneg _
  have hs : A ^ 2 + T ^ 2 = (17 * r) ^ 2 := by
    dsimp [A, T, r]
    rw [mul_pow, Complex.sq_norm, Complex.normSq_apply]
    ring
  change (-4 ≤ A ∧ T ^ 2 ≤ 16 * A + 64) ↔ 17 * r ≤ A + 8
  constructor
  · intro ⟨ha, ht⟩
    apply (sq_le_sq₀ (by positivity) (by linarith)).mp
    nlinarith only [ht, hs]
  · intro hn
    have hneg : -17 * r ≤ A := by
      have haux : (-A) ^ 2 ≤ (17 * r) ^ 2 := by nlinarith only [hs, sq_nonneg T]
      linarith only [le_of_sq_le_sq haux (by positivity : 0 ≤ 17 * r)]
    refine ⟨by linarith, ?_⟩
    have hsq := (sq_le_sq₀ (by positivity : 0 ≤ 17 * r) (by linarith)).mpr hn
    nlinarith only [hsq, hs]

lemma parabola_small (c : ℂ) (hc : ‖c‖ ≤ 1 / 5) : inParabola c := by
  rw [parabola_iff_norm]
  have hs : (15 * c.re + 8 * c.im) ^ 2 ≤ (17 * ‖c‖) ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.normSq_apply]
    nlinarith only [sq_nonneg (-8 * c.re + 15 * c.im)]
  have h' : -(15 * c.re + 8 * c.im) ≤ 17 * ‖c‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [hs]
  linarith

lemma parabola_inverse (c : ℂ) (hc : (4 / 3) * ‖c‖ ^ 2 ≤ c.re) : inParabola c := by
  rw [parabola_iff_norm]
  have him : -‖c‖ ≤ c.im := (abs_le.mp (Complex.abs_im_le_norm c)).1
  nlinarith only [hc, him, sq_nonneg (‖c‖ - 5 / 8)]

lemma parabola_right_upper (c : ℂ) (hi : 0 ≤ c.im) (hc : (1 / 3) * ‖c‖ ^ 2 ≤ c.re) :
    inParabola c := by
  by_cases hc0 : c = 0
  · exact parabola_small c (by simp [hc0])
  let r := ‖c‖
  have hr : 0 < r := norm_pos_iff.mpr hc0
  let t := c.re / r
  let s := c.im / r
  have htx : t * r = c.re := div_mul_cancel₀ _ hr.ne'
  have hsy : s * r = c.im := div_mul_cancel₀ _ hr.ne'
  have ht0 : 0 ≤ t := by apply div_nonneg _ hr.le; nlinarith only [hc, sq_nonneg ‖c‖]
  have hs0 : 0 ≤ s := div_nonneg hi hr.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hr).mpr (by simpa [r] using Complex.re_le_norm c)
  have hs1 : s ≤ 1 := (div_le_iff₀ hr).mpr (by simpa [r] using Complex.im_le_norm c)
  have hs : t ^ 2 + s ^ 2 = 1 := by
    dsimp [t, s]
    rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero _ hr.ne')]
    dsimp only [r]
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hrt : r ≤ 3 * t := by
    apply le_of_mul_le_mul_right _ hr
    nlinarith only [hc, htx]
  have hcoef : 0 ≤ 9 - 15 * t + 8 * t ^ 2 := by
    nlinarith only [sq_nonneg (t - 15 / 16)]
  have htop : 3 * t * (9 - 15 * t + 8 * t ^ 2) ≤ 6 := by
    have hpos : 0 ≤ 8 * t ^ 2 - 7 * t + 2 := by nlinarith only [sq_nonneg (t - 7 / 16)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht1) hpos]
  rw [parabola_iff_norm]
  change 17 * r ≤ 15 * c.re + 8 * c.im + 8
  have hsl : 1 - t ^ 2 ≤ s := by nlinarith only [hs, mul_nonneg hs0 (sub_nonneg.mpr hs1)]
  have := mul_le_mul_of_nonneg_right hsl hr.le
  nlinarith only [this, htx, hsy, htop, mul_le_mul_of_nonneg_right hrt hcoef]

lemma parabola_shift (a e : ℂ) (R k : ℝ) (hR : 0 ≤ R) (hk : 0 < k)
    (he : ‖e‖ ≤ R) (hA : -4 + 17 * R ≤ 15 * a.re + 8 * a.im)
    (hQ : (1 + 1 / k) * (-8 * a.re + 15 * a.im) ^ 2 - 16 * (15 * a.re + 8 * a.im) +
      (1 + k) * (17 * R) ^ 2 + 64 / (1 + k) ≤ 64) : inParabola (a + e) := by
  let A := 15 * a.re + 8 * a.im
  let T := -8 * a.re + 15 * a.im
  let U := 15 * e.re + 8 * e.im
  let V := -8 * e.re + 15 * e.im
  have hE : U ^ 2 + V ^ 2 ≤ (17 * R) ^ 2 := by
    have hsq := (sq_le_sq₀ (norm_nonneg _) hR).mpr he
    have heq : U ^ 2 + V ^ 2 = 17 ^ 2 * ‖e‖ ^ 2 := by
      dsimp [U, V]
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [heq]
    nlinarith only [hsq]
  have hu : -U ≤ 17 * R := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [hE, sq_nonneg V]
  have hk1 : 0 < 1 + k := by positivity
  have hV : 2 * T * V ≤ k * V ^ 2 + (1 / k) * T ^ 2 := by
    have h := sq_nonneg (k * V - T)
    apply le_of_mul_le_mul_left _ hk
    field_simp
    nlinarith only [h]
  have hU : -16 * U ≤ (1 + k) * U ^ 2 + 64 / (1 + k) := by
    have h := sq_nonneg ((1 + k) * U + 8)
    apply le_of_mul_le_mul_left _ hk1
    field_simp
    nlinarith only [h]
  have hE' := mul_le_mul_of_nonneg_left hE hk1.le
  change -4 + 17 * R ≤ A at hA
  change (1 + 1 / k) * T ^ 2 - 16 * A + (1 + k) * (17 * R) ^ 2 + 64 / (1 + k) ≤ 64 at hQ
  have hout : -4 ≤ A + U ∧ (T + V) ^ 2 ≤ 16 * (A + U) + 64 :=
    ⟨by linarith only [hA, hu], by nlinarith only [hQ, hV, hU, hE']⟩
  unfold inParabola
  simp only [Complex.add_re, Complex.add_im]
  dsimp [A, T, U, V] at hout
  exact ⟨by linarith only [hout.1], by nlinarith only [hout.2]⟩

lemma parabola_center_quarter (c : ℂ) (hc : ‖c - (1 / 4 : ℂ)‖ ≤ 7 / 20) : inParabola c := by
  rw [show c = (1 / 4 : ℂ) + (c - 1 / 4) by ring]
  apply parabola_shift (1 / 4 : ℂ) (c - 1 / 4) (7 / 20) 1 (by norm_num) (by norm_num) hc
  · norm_num [Complex.div_ofNat_re, Complex.div_ofNat_im]
  · norm_num [Complex.div_ofNat_re, Complex.div_ofNat_im]

lemma square_affine_le_endpoints (A B C D E : ℝ) (hA : 0 ≤ A) {l u x M : ℝ}
    (hl : l ≤ x) (hu : x ≤ u)
    (hL : A * (B * l + C) ^ 2 + D * l + E ≤ M)
    (hU : A * (B * u + C) ^ 2 + D * u + E ≤ M) :
    A * (B * x + C) ^ 2 + D * x + E ≤ M := by
  by_cases he : l = u
  · have hx : x = l := by linarith
    simpa [hx] using hL
  have hpos : 0 < u - l := sub_pos.mpr (lt_of_le_of_ne (hl.trans hu) he)
  have hconc := mul_nonneg (mul_nonneg hA (sq_nonneg B))
    (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu))
  have hconc' := mul_nonneg hconc hpos.le
  have hl' := mul_le_mul_of_nonneg_right hL (sub_nonneg.mpr hu)
  have hu' := mul_le_mul_of_nonneg_right hU (sub_nonneg.mpr hl)
  apply le_of_mul_le_mul_right _ hpos
  nlinarith only [hconc', hl', hu']

lemma shift_upper_top (l u x m c : ℝ) (hl : l ≤ x) (hu : x ≤ u)
    (hL : 2 * (-8 * l + 15 * (m * l + c)) ^ 2 - 16 * (15 * l + 8 * (m * l + c)) ≤ 222 / 25)
    (hU : 2 * (-8 * u + 15 * (m * u + c)) ^ 2 - 16 * (15 * u + 8 * (m * u + c)) ≤ 222 / 25) :
    2 * (-8 * x + 15 * (m * x + c)) ^ 2 - 16 * (15 * x + 8 * (m * x + c)) ≤ 222 / 25 := by
  have eq (w : ℝ) : 2 * (-8 * w + 15 * (m * w + c)) ^ 2 - 16 * (15 * w + 8 * (m * w + c)) =
      2 * ((-8 + 15 * m) * w + 15 * c) ^ 2 + (-240 - 128 * m) * w + (-128 * c) := by ring
  rw [eq] at hL hU ⊢
  exact square_affine_le_endpoints _ _ _ _ _ (by norm_num) hl hu hL hU

lemma shift_upper_value (x y : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 9 / 5) (hy : 0 ≤ y)
    (hy' : y ≤ 1) (hy2 : y ^ 2 ≤ 2 * x - x ^ 2) :
    2 * (-8 * x + 15 * y) ^ 2 - 16 * (15 * x + 8 * y) ≤ 222 / 25 := by
  have hbot := shift_upper_top 0 (9 / 5) x 0 0 hx hx' (by norm_num) (by norm_num)
  have strip (m c : ℝ) (hyu : y ≤ m * x + c)
      (htop : 2 * (-8 * x + 15 * (m * x + c)) ^ 2 -
        16 * (15 * x + 8 * (m * x + c)) ≤ 222 / 25) :
      2 * (-8 * x + 15 * y) ^ 2 - 16 * (15 * x + 8 * y) ≤ 222 / 25 := by
    have eq (w : ℝ) : 2 * (-8 * x + 15 * w) ^ 2 - 16 * (15 * x + 8 * w) =
        2 * (15 * w + -8 * x) ^ 2 + (-128) * w + (-240 * x) := by ring
    have hbot' : 2 * (15 * 0 + -8 * x) ^ 2 + (-128) * 0 + (-240 * x) ≤ 222 / 25 := by
      rw [← eq]
      simpa using hbot
    rw [eq] at htop ⊢
    exact square_affine_le_endpoints _ _ _ _ _ (by norm_num) hy hyu hbot' htop
  by_cases h1 : x ≤ 1 / 5
  · refine strip 2 (6 / 25) ?_ (shift_upper_top 0 (1 / 5) x 2 (6 / 25) hx h1 (by norm_num) (by norm_num))
    apply (sq_le_sq₀ hy (by positivity)).mp
    nlinarith only [hy2, sq_nonneg (x - 13 / 125)]
  by_cases h2 : x ≤ 3 / 5
  · refine strip 1 (21 / 50) ?_ (shift_upper_top (1 / 5) (3 / 5) x 1 (21 / 50)
      (le_of_lt (lt_of_not_ge h1)) h2 (by norm_num) (by norm_num))
    apply (sq_le_sq₀ hy (by positivity)).mp
    nlinarith only [hy2, sq_nonneg (x - 29 / 100)]
  · refine strip 0 1 (by simpa using hy') (shift_upper_top (3 / 5) (9 / 5) x 0 1
      (le_of_lt (lt_of_not_ge h2)) hx' (by norm_num) (by norm_num))

lemma parabola_upper_disk_add (a e : ℂ) (ha : ‖a - 1‖ ≤ 1) (hi : 0 ≤ a.im)
    (he : ‖e‖ ≤ 1 / 5) : inParabola (a + e) := by
  have haz := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr ha
  rw [Complex.sq_norm, Complex.normSq_apply] at haz
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero] at haz
  have hx0 : 0 ≤ a.re := by nlinarith only [haz, sq_nonneg a.re, sq_nonneg a.im]
  have hx2 : a.re ≤ 2 := by
    by_contra! ha2
    nlinarith only [haz, sq_nonneg (a.re - 2), sq_nonneg a.im, ha2]
  have hy1 : a.im ≤ 1 := by
    apply (sq_le_sq₀ hi zero_le_one).mp
    nlinarith only [haz, sq_nonneg (a.re - 1)]
  have hym : a.im ^ 2 ≤ 2 * a.re - a.re ^ 2 := by nlinarith only [haz]
  by_cases hx : a.re ≤ 9 / 5
  · apply parabola_shift a e (1 / 5) 1 (by norm_num) (by norm_num) he
    · linarith only [hx0, hi]
    · have := shift_upper_value a.re a.im hx0 hx hi hy1 hym
      norm_num
      linarith only [this]
  · apply parabola_shift a e (1 / 5) 4 (by norm_num) (by norm_num) he
    · linarith only [hx0, hi]
    · have hx' := lt_of_not_ge hx
      have hT : (-8 * a.re + 15 * a.im) ^ 2 ≤ (16 : ℝ) ^ 2 := by
        apply sq_le_sq' <;> linarith only [hx', hx2, hi, hy1]
      norm_num
      linarith only [hT, hx', hi]

lemma disk_z_facts (z : ℂ) (hz : ‖z - 2‖ ≤ 1) :
    1 ≤ z.re ∧ 3 * z.im ^ 2 ≤ z.re ^ 2 ∧ ‖z‖ ^ 2 ≤ 3 * z.re := by
  have hs := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hz
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.re_ofNat, Complex.im_ofNat, sub_zero] at hs
  have hx : z.re ≤ 3 := by
    by_contra! hc
    nlinarith only [hs, hc, sq_nonneg (z.re - 3), sq_nonneg z.im]
  refine ⟨(disk_coords z hz).1, ?_, ?_⟩
  · nlinarith only [hs, sq_nonneg (z.re - 3 / 2)]
  · rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith only [hs, hx]

lemma disk_z_ne_zero (z : ℂ) (hz : ‖z - 2‖ ≤ 1) : z ≠ 0 := by
  intro h
  have := (disk_coords z hz).1
  norm_num [h] at this

lemma disk_inv_facts (z : ℂ) (hz : ‖z - 2‖ ≤ 1) (hi : 0 ≤ z.im) :
    let w := z⁻¹
    1 / 3 ≤ w.re ∧ w.im ≤ 0 ∧ 3 * w.im ^ 2 ≤ w.re ^ 2 ∧ ‖w‖ ^ 2 ≤ 1 := by
  obtain ⟨hx, hy, hnorm⟩ := disk_z_facts z hz
  have h0 := disk_z_ne_zero z hz
  have hp : 0 < Complex.normSq z := Complex.normSq_pos.mpr h0
  dsimp only
  rw [Complex.inv_re, Complex.inv_im, norm_inv]
  refine ⟨?_, div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le, ?_, ?_⟩
  · rw [le_div_iff₀ hp, Complex.normSq_eq_norm_sq]
    linarith
  · rw [div_pow, div_pow, ← mul_div_assoc, neg_sq]
    exact div_le_div_of_nonneg_right hy (sq_nonneg _)
  · have hr := hx.trans (Complex.re_le_norm z)
    have h := inv_le_one_of_one_le₀ hr
    simpa only [one_pow] using (sq_le_sq₀ (by positivity) zero_le_one).mpr h

lemma square_re (z : ℂ) : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
  simp only [pow_two, Complex.mul_re]

lemma cube_re (z : ℂ) : (z ^ 3).re = z.re * (z.re ^ 2 - 3 * z.im ^ 2) := by
  simp only [pow_succ, Complex.mul_re, Complex.mul_im, pow_zero, Complex.one_re, Complex.one_im]
  ring

lemma fourth_re (z : ℂ) : (z ^ 4).re = z.re ^ 4 - 6 * z.re ^ 2 * z.im ^ 2 + z.im ^ 4 := by
  simp only [pow_succ, Complex.mul_re, Complex.mul_im, pow_zero, Complex.one_re, Complex.one_im]
  ring

lemma inv_short_re (w : ℂ) (hx : 1 / 3 ≤ w.re) (hy : 3 * w.im ^ 2 ≤ w.re ^ 2)
    (hn : ‖w‖ ^ 2 ≤ 1) :
    0 ≤ (w ^ 2).re ∧ 0 ≤ (w ^ 3).re ∧ 0 ≤ (w ^ 4).re + (w ^ 2).re := by
  have h2 : 0 ≤ (w ^ 2).re := by rw [square_re]; nlinarith only [hy, sq_nonneg w.im]
  refine ⟨h2, ?_, ?_⟩
  · rw [cube_re]
    exact mul_nonneg (by linarith) (sub_nonneg.mpr hy)
  · have hmul := mul_nonneg (sub_nonneg.mpr hn) h2
    rw [Complex.sq_norm, Complex.normSq_apply, square_re] at hmul
    rw [fourth_re, square_re]
    nlinarith only [hmul, mul_nonneg (sq_nonneg w.re) (sub_nonneg.mpr hy)]

lemma inv_short_im (w : ℂ) (hx : 0 ≤ w.re) (hI : w.im ≤ 0)
    (hy : 3 * w.im ^ 2 ≤ w.re ^ 2) :
    (w ^ 2).im ≤ 0 ∧ (w ^ 3).im ≤ 0 ∧ (w ^ 4).im ≤ 0 := by
  have h2 : (w ^ 2).im = 2 * w.re * w.im := by simp [pow_two, Complex.mul_im]; ring
  have h3 : (w ^ 3).im = w.im * (3 * w.re ^ 2 - w.im ^ 2) := by
    simp only [pow_succ, Complex.mul_re, Complex.mul_im, pow_zero, Complex.one_re, Complex.one_im]
    ring
  have h4 : (w ^ 4).im = 4 * w.re * (w.re ^ 2 - w.im ^ 2) * w.im := by
    simp only [pow_succ, Complex.mul_re, Complex.mul_im, pow_zero, Complex.one_re, Complex.one_im]
    ring
  rw [h2, h3, h4]
  refine ⟨mul_nonpos_of_nonneg_of_nonpos (by positivity) hI,
    mul_nonpos_of_nonpos_of_nonneg hI (by nlinarith only [hy, sq_nonneg w.im]), ?_⟩
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (by positivity) (by nlinarith only [hy, sq_nonneg w.im])) hI

lemma geo_div_pow (z : ℂ) (hz : z ≠ 0) (a : ℕ) :
    geo z a / z ^ a = z⁻¹ * geo z⁻¹ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [geo_succ_left, geo_succ_left, pow_succ' z a, ← ih]
    field_simp [hz]
    linear_combination geo_mul_sub z a

lemma geo_div_pow_previous (z : ℂ) (hz : z ≠ 0) (a : ℕ) (ha : 0 < a) :
    geo z a / z ^ (a - 1) = geo z⁻¹ a := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have h := geo_div_pow z hz (a + 1)
  rw [pow_succ' z a] at h
  dsimp
  field_simp [hz] at h ⊢
  linear_combination h

lemma geo_short_re_ge_one (z : ℂ) (hz : ‖z - 2‖ ≤ 1) (hi : 0 ≤ z.im)
    (a : ℕ) (h1 : 0 < a) (h4 : a ≤ 4) : 1 ≤ (geo z⁻¹ a).re := by
  have ⟨hx, _, hy, hn⟩ := disk_inv_facts z hz hi
  have ⟨hu2, hu3, _⟩ := inv_short_re z⁻¹ hx hy hn
  interval_cases a <;>
    (simp only [geo, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Complex.add_re, Complex.one_re]; linarith)

lemma norm_zpow_div_geo (z : ℂ) (hz : ‖z - 2‖ ≤ 1) (hi : 0 ≤ z.im) (a : ℕ) (h1 : 0 < a) :
    ‖z ^ a / geo z a‖ ≤ ‖z‖ := by
  have hgz := geo_disk_ne_zero z hz a h1
  have hz0 := disk_z_ne_zero z hz
  have hr : 1 ≤ ‖z‖ := (disk_coords z hz).1.trans (Complex.re_le_norm _)
  by_cases hlarge : 5 ≤ a
  · have hg := disk_geo_large z hz a hlarge
    have hid : z ^ a / geo z a = z - 1 + 1 / geo z a := by
      field_simp [hgz]
      linear_combination (geo_mul_sub z a).symm
    have hd : ‖z - 1‖ + 1 / 2 ≤ ‖z‖ := by
      have h' := (disk_coords z hz).2.2
      apply (sq_le_sq₀ (by positivity) (norm_nonneg z)).mp
      nlinarith only [h', sq_nonneg (‖z - 1‖ - 1 / 2)]
    have he : ‖(1 : ℂ) / geo z a‖ ≤ 1 / 5 := by
      rw [norm_div, norm_one, div_le_iff₀ (norm_pos_iff.mpr hgz)]
      linarith
    rw [hid]
    exact (norm_add_le _ _).trans (by linarith)
  · have h := (geo_short_re_ge_one z hz hi a h1 (by omega)).trans (Complex.re_le_norm _)
    rw [← geo_div_pow_previous z hz0 a h1, norm_div, norm_pow,
      le_div_iff₀ (pow_pos (norm_pos_iff.mpr hz0) _), one_mul] at h
    have hp : ‖z‖ ^ a = ‖z‖ * ‖z‖ ^ (a - 1) := by
      rw [← pow_succ', show a - 1 + 1 = a by omega]
    rw [norm_div, norm_pow, div_le_iff₀ (norm_pos_iff.mpr hgz), hp]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

lemma inverse_re_ball (c : ℂ) (k : ℝ) (hk : 0 < k) (hc : k * ‖c‖ ^ 2 ≤ c.re) :
    ‖c - ((1 / (2 * k) : ℝ) : ℂ)‖ ≤ 1 / (2 * k) := by
  let t : ℝ := 1 / (2 * k)
  have ht : 0 < t := by dsimp [t]; positivity
  have htk : 2 * k * t = 1 := by dsimp [t]; field_simp
  have hmul := mul_le_mul_of_nonneg_right hc (show 0 ≤ 2 * t by positivity)
  have haux : ‖c‖ ^ 2 ≤ 2 * t * c.re := by
    calc
      ‖c‖ ^ 2 = k * ‖c‖ ^ 2 * (2 * t) := by linear_combination -‖c‖ ^ 2 * htk
      _ ≤ _ := by simpa only [mul_comm c.re] using hmul
  apply (sq_le_sq₀ (norm_nonneg _) ht.le).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  rw [Complex.sq_norm, Complex.normSq_apply] at haux
  nlinarith only [haux]

lemma geo_two_re (z : ℂ) (hz : ‖z - 2‖ ≤ 1) : 2 ≤ (geo z 2).re := by
  have h := (disk_coords z hz).1
  simp only [geo, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Complex.add_re, Complex.one_re]
  linarith

lemma geo_three_four_re (z : ℂ) (hz : ‖z - 2‖ ≤ 1) (b : ℕ) (hb : b = 3 ∨ b = 4) :
    3 ≤ (geo z b).re := by
  obtain ⟨hx, hy, _⟩ := disk_z_facts z hz
  have h2 : 1 ≤ (z ^ 2).re := by
    rw [square_re]
    -- The disk gives a stronger bound near its left endpoint than the sector does.
    have hh := (disk_coords z hz).2.1
    rw [Complex.sq_norm, Complex.normSq_apply] at hh
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero] at hh
    nlinarith only [hh, sq_nonneg (z.re - 1)]
  have h3 : 0 ≤ (z ^ 3).re := by rw [cube_re]; exact mul_nonneg (by linarith) (sub_nonneg.mpr hy)
  rcases hb with rfl | rfl <;>
    (simp only [geo, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Complex.add_re, Complex.one_re]; linarith)

lemma disk_first_recip (z : ℂ) (hz : ‖z - 2‖ ≤ 1) (hz1 : z ≠ 1) :
    1 / 2 ≤ (z - 1)⁻¹.re := by
  have hp := Complex.normSq_pos.mpr (sub_ne_zero.mpr hz1)
  rw [Complex.inv_re, le_div_iff₀ hp, Complex.normSq_eq_norm_sq, Complex.sub_re, Complex.one_re]
  linarith only [(disk_coords z hz).2.1]

lemma geo_three_four_center (z : ℂ) (hz : ‖z - 2‖ ≤ 1) (b : ℕ) (hb : b = 3 ∨ b = 4) :
    ‖(z - 1) / geo z b - (1 / 9 : ℂ)‖ ≤ 1 / 9 := by
  by_cases hz1 : z = 1
  · rw [hz1, sub_self, zero_div, zero_sub, norm_neg]; norm_num
  have hgz := geo_disk_ne_zero z hz b (by omega)
  let w := z - 1
  let c := w / geo z b
  have hinv : c⁻¹ = geo z b / w := inv_div _ _
  have hx := (disk_coords z hz).1
  have hprim := disk_first_recip z hz hz1
  have hsq : 1 ≤ (z ^ 2).re := by
    rw [square_re]
    have hh := (disk_coords z hz).2.1
    rw [Complex.sq_norm, Complex.normSq_apply] at hh
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero] at hh
    nlinarith only [hh, sq_nonneg (z.re - 1)]
  have h₃ : geo z 3 / w = z + 2 + 3 * w⁻¹ := by
    simp only [w, geo, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    field_simp [sub_ne_zero.mpr hz1]
    ring
  have h₄ : geo z 4 / w = z ^ 2 + 2 * z + 3 + 4 * w⁻¹ := by
    simp only [w, geo, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    field_simp [sub_ne_zero.mpr hz1]
    ring
  have hbound : 9 / 2 ≤ (geo z b / w).re := by
    change 1 / 2 ≤ w⁻¹.re at hprim
    rcases hb with rfl | rfl <;> first | rw [h₃] | rw [h₄]
    all_goals
      simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        zero_mul, sub_zero]
      linarith
  rw [← hinv, Complex.inv_re, le_div_iff₀ (Complex.normSq_pos.mpr (div_ne_zero (sub_ne_zero.mpr hz1) hgz)),
    Complex.normSq_eq_norm_sq] at hbound
  simpa only [show (1 / (2 * (9 / 2)) : ℝ) = 1 / 9 by norm_num, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat] using
    inverse_re_ball c (9 / 2) (by norm_num) hbound

lemma geo_two_center (z : ℂ) (hz : ‖z - 2‖ ≤ 1) :
    ‖(z - 1) / geo z 2 - (1 / 4 : ℂ)‖ ≤ 1 / 4 := by
  have he : geo z 2 = z + 1 := by simp [geo, geom_sum_two]
  have hgz := geo_disk_ne_zero z hz 2 (by decide)
  have hid : (z - 1) / geo z 2 - (1 / 4 : ℂ) = (3 * z - 5) / (4 * geo z 2) := by
    rw [he] at hgz ⊢
    field_simp [hgz]
    ring
  have hgp := norm_pos_iff.mpr hgz
  rw [hid, norm_div, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num,
    div_le_iff₀ (by positivity : 0 < 4 * ‖geo z 2‖)]
  rw [show 1 / 4 * (4 * ‖geo z 2‖) = ‖geo z 2‖ by ring, he]
  have hs := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hz
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.one_re, Complex.one_im, zero_mul, sub_zero, add_zero] at hs ⊢
  nlinarith only [hs]

lemma short_coeff_reciprocal (z : ℂ) (hz : ‖z - 2‖ ≤ 1) (hi : 0 ≤ z.im)
    (a b : ℕ) (ha1 : 0 < a) (ha4 : a ≤ 4) (hb1 : 0 < b) (hb4 : b ≤ 4) :
    (if b = 1 then (1 / 3 : ℝ) else 4 / 3) ≤ (geo z a * geo z b / z ^ a).re := by
  have hz0 := disk_z_ne_zero z hz
  have ⟨hx, hy, hn⟩ := disk_z_facts z hz
  have ⟨hwx, hwi, hwy, hwn⟩ := disk_inv_facts z hz hi
  have ⟨hw2, hw3, hw4⟩ := inv_short_re z⁻¹ hwx hwy hwn
  have hz2 : 0 ≤ (z ^ 2).re := by rw [square_re]; nlinarith only [hy, sq_nonneg z.im]
  have hz3 : 0 ≤ (z ^ 3).re := by rw [cube_re]; exact mul_nonneg (by linarith) (sub_nonneg.mpr hy)
  interval_cases a <;> interval_cases b
  · have h : geo z 1 * geo z 1 / z ^ 1 = z⁻¹ := by
      simp only [geo, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      field_simp [hz0]
      <;> ring
    rw [h]
    norm_num only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.one_re, Complex.one_im, zero_mul, sub_zero, one_mul, if_true, if_false, OfNat.ofNat_ne_one,
      ↓reduceIte]
    linarith only [hwx, hw2, hw3, hw4, hx, hz2, hz3]
  · have h : geo z 1 * geo z 2 / z ^ 1 = z⁻¹ + 1 := by
      simp only [geo, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      field_simp [hz0]
      <;> ring
    rw [h]
    norm_num only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.one_re, Complex.one_im, zero_mul, sub_zero, one_mul, if_true, if_false, OfNat.ofNat_ne_one,
      ↓reduceIte]
    linarith only [hwx, hw2, hw3, hw4, hx, hz2, hz3]
  · have h : geo z 1 * geo z 3 / z ^ 1 = z⁻¹ + 1 + z := by
      simp only [geo, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      field_simp [hz0]
      <;> ring
    rw [h]
    norm_num only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.one_re, Complex.one_im, zero_mul, sub_zero, one_mul, if_true, if_false, OfNat.ofNat_ne_one,
      ↓reduceIte]
    linarith only [hwx, hw2, hw3, hw4, hx, hz2, hz3]
  · have h : geo z 1 * geo z 4 / z ^ 1 = z⁻¹ + 1 + z + z ^ 2 := by
      simp only [geo, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      field_simp [hz0]
      <;> ring
    rw [h]
    norm_num only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.one_re, Complex.one_im, zero_mul, sub_zero, one_mul, if_true, if_false, OfNat.ofNat_ne_one,
      ↓reduceIte]
    linarith only [hwx, hw2, hw3, hw4, hx, hz2, hz3]
  · have h : geo z 2 * geo z 1 / z ^ 2 = z⁻¹ ^ 2 + z⁻¹ := by
      simp only [geo, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      field_simp [hz0]
      <;> ring
    rw [h]
    norm_num only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.one_re, Complex.one_im, zero_mul, sub_zero, one_mul, if_true, if_false, OfNat.ofNat_ne_one,
      ↓reduceIte]
    linarith only [hwx, hw2, hw3, hw4, hx, hz2, hz3]
  · have h : geo z 2 * geo z 2 / z ^ 2 = z⁻¹ ^ 2 + 2 * (z⁻¹) + 1 := by
      simp only [geo, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      field_simp [hz0]
      <;> ring
    rw [h]
    norm_num only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.one_re, Complex.one_im, zero_mul, sub_zero, one_mul, if_true, if_false, OfNat.ofNat_ne_one,
      ↓reduceIte]
    linarith only [hwx, hw2, hw3, hw4, hx, hz2, hz3]
  · have h : geo z 2 * geo z 3 / z ^ 2 = z⁻¹ ^ 2 + 2 * (z⁻¹) + 2 * (1) + z := by
      simp only [geo, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      field_simp [hz0]
      <;> ring
    rw [h]
    norm_num only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.one_re, Complex.one_im, zero_mul, sub_zero, one_mul, if_true, if_false, OfNat.ofNat_ne_one,
      ↓reduceIte]
    linarith only [hwx, hw2, hw3, hw4, hx, hz2, hz3]
  · have h : geo z 2 * geo z 4 / z ^ 2 = z⁻¹ ^ 2 + 2 * (z⁻¹) + 2 * (1) + 2 * (z) + z ^ 2 := by
      simp only [geo, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      field_simp [hz0]
      <;> ring
    rw [h]
    norm_num only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.one_re, Complex.one_im, zero_mul, sub_zero, one_mul, if_true, if_false, OfNat.ofNat_ne_one,
      ↓reduceIte]
    linarith only [hwx, hw2, hw3, hw4, hx, hz2, hz3]
  · have h : geo z 3 * geo z 1 / z ^ 3 = z⁻¹ ^ 3 + z⁻¹ ^ 2 + z⁻¹ := by
      simp only [geo, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      field_simp [hz0]
      <;> ring
    rw [h]
    norm_num only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.one_re, Complex.one_im, zero_mul, sub_zero, one_mul, if_true, if_false, OfNat.ofNat_ne_one,
      ↓reduceIte]
    linarith only [hwx, hw2, hw3, hw4, hx, hz2, hz3]
  · have h : geo z 3 * geo z 2 / z ^ 3 = z⁻¹ ^ 3 + 2 * (z⁻¹ ^ 2) + 2 * (z⁻¹) + 1 := by
      simp only [geo, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      field_simp [hz0]
      <;> ring
    rw [h]
    norm_num only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.one_re, Complex.one_im, zero_mul, sub_zero, one_mul, if_true, if_false, OfNat.ofNat_ne_one,
      ↓reduceIte]
    linarith only [hwx, hw2, hw3, hw4, hx, hz2, hz3]
  · have h : geo z 3 * geo z 3 / z ^ 3 = z⁻¹ ^ 3 + 2 * (z⁻¹ ^ 2) + 3 * (z⁻¹) + 2 * (1) + z := by
      simp only [geo, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      field_simp [hz0]
      <;> ring
    rw [h]
    norm_num only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.one_re, Complex.one_im, zero_mul, sub_zero, one_mul, if_true, if_false, OfNat.ofNat_ne_one,
      ↓reduceIte]
    linarith only [hwx, hw2, hw3, hw4, hx, hz2, hz3]
  · have h : geo z 3 * geo z 4 / z ^ 3 = z⁻¹ ^ 3 + 2 * (z⁻¹ ^ 2) + 3 * (z⁻¹) + 3 * (1) + 2 * (z) + z ^ 2 := by
      simp only [geo, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      field_simp [hz0]
      <;> ring
    rw [h]
    norm_num only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.one_re, Complex.one_im, zero_mul, sub_zero, one_mul, if_true, if_false, OfNat.ofNat_ne_one,
      ↓reduceIte]
    linarith only [hwx, hw2, hw3, hw4, hx, hz2, hz3]
  · have h : geo z 4 * geo z 1 / z ^ 4 = z⁻¹ ^ 4 + z⁻¹ ^ 3 + z⁻¹ ^ 2 + z⁻¹ := by
      simp only [geo, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      field_simp [hz0]
      <;> ring
    rw [h]
    norm_num only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.one_re, Complex.one_im, zero_mul, sub_zero, one_mul, if_true, if_false, OfNat.ofNat_ne_one,
      ↓reduceIte]
    linarith only [hwx, hw2, hw3, hw4, hx, hz2, hz3]
  · have h : geo z 4 * geo z 2 / z ^ 4 = z⁻¹ ^ 4 + 2 * (z⁻¹ ^ 3) + 2 * (z⁻¹ ^ 2) + 2 * (z⁻¹) + 1 := by
      simp only [geo, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      field_simp [hz0]
      <;> ring
    rw [h]
    norm_num only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.one_re, Complex.one_im, zero_mul, sub_zero, one_mul, if_true, if_false, OfNat.ofNat_ne_one,
      ↓reduceIte]
    linarith only [hwx, hw2, hw3, hw4, hx, hz2, hz3]
  · have h : geo z 4 * geo z 3 / z ^ 4 = z⁻¹ ^ 4 + 2 * (z⁻¹ ^ 3) + 3 * (z⁻¹ ^ 2) + 3 * (z⁻¹) + 2 * (1) + z := by
      simp only [geo, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      field_simp [hz0]
      <;> ring
    rw [h]
    norm_num only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.one_re, Complex.one_im, zero_mul, sub_zero, one_mul, if_true, if_false, OfNat.ofNat_ne_one,
      ↓reduceIte]
    linarith only [hwx, hw2, hw3, hw4, hx, hz2, hz3]
  · have h : geo z 4 * geo z 4 / z ^ 4 = z⁻¹ ^ 4 + 2 * (z⁻¹ ^ 3) + 3 * (z⁻¹ ^ 2) + 4 * (z⁻¹) + 3 * (1) + 2 * (z) + z ^ 2 := by
      simp only [geo, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      field_simp [hz0]
      <;> ring
    rw [h]
    norm_num only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.one_re, Complex.one_im, zero_mul, sub_zero, one_mul, if_true, if_false, OfNat.ofNat_ne_one,
      ↓reduceIte]
    linarith only [hwx, hw2, hw3, hw4, hx, hz2, hz3]

lemma short_coeff_reciprocal_im (z : ℂ) (hz : ‖z - 2‖ ≤ 1) (hi : 0 ≤ z.im)
    (a : ℕ) (ha1 : 0 < a) (ha4 : a ≤ 4) : (geo z a / z ^ a).im ≤ 0 := by
  have hz0 := disk_z_ne_zero z hz
  have ⟨hwx, hwi, hwy, _⟩ := disk_inv_facts z hz hi
  have ⟨hw2, hw3, hw4⟩ := inv_short_im z⁻¹ (by linarith) hwi hwy
  interval_cases a
  · have h : geo z 1 / z ^ 1 = z⁻¹ := by
      simp only [geo, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      field_simp [hz0]
    rw [h]
    try simp only [Complex.add_im]
    linarith only [hwi, hw2, hw3, hw4]
  · have h : geo z 2 / z ^ 2 = z⁻¹ ^ 2 + z⁻¹ := by
      simp only [geo, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      field_simp [hz0]
    rw [h]
    try simp only [Complex.add_im]
    linarith only [hwi, hw2, hw3, hw4]
  · have h : geo z 3 / z ^ 3 = z⁻¹ ^ 3 + z⁻¹ ^ 2 + z⁻¹ := by
      simp only [geo, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      field_simp [hz0]
    rw [h]
    try simp only [Complex.add_im]
    linarith only [hwi, hw2, hw3, hw4]
  · have h : geo z 4 / z ^ 4 = z⁻¹ ^ 4 + z⁻¹ ^ 3 + z⁻¹ ^ 2 + z⁻¹ := by
      simp only [geo, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      field_simp [hz0]
    rw [h]
    try simp only [Complex.add_im]
    linarith only [hwi, hw2, hw3, hw4]

lemma coeff_parabola_upper (z : ℂ) (hz : ‖z - 2‖ ≤ 1) (hi : 0 ≤ z.im)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : inParabola (z ^ a / (geo z a * geo z b)) := by
  have hga := geo_disk_ne_zero z hz a ha
  have hgb := geo_disk_ne_zero z hz b hb
  have hz0 := disk_z_ne_zero z hz
  have hr := (disk_coords z hz).1.trans (Complex.re_le_norm _)
  by_cases hb5 : 5 ≤ b
  · have hg := disk_geo_large z hz b hb5
    apply parabola_small
    rw [← div_div, norm_div, div_le_iff₀ (norm_pos_iff.mpr hgb)]
    linarith only [norm_zpow_div_geo z hz hi a ha, hg]
  by_cases ha5 : 5 ≤ a
  · let e := (1 : ℂ) / geo z a
    have hlarge := disk_geo_large z hz a ha5
    have he : ‖e‖ ≤ 1 / 5 := by
      dsimp only [e]
      rw [norm_div, norm_one, div_le_iff₀ (norm_pos_iff.mpr hga)]
      linarith
    have hid : z ^ a / (geo z a * geo z b) = (z - 1) / geo z b + e / geo z b := by
      dsimp only [e]
      field_simp [hga, hgb]
      linear_combination (geo_mul_sub z a).symm
    rw [hid]
    by_cases hb1 : b = 1
    · subst b
      simp only [geo_one, div_one]
      apply parabola_upper_disk_add _ _ _ _ he
      · convert hz using 2
        ring
      · simpa only [Complex.sub_im, Complex.one_im, sub_zero] using hi
    by_cases hb2 : b = 2
    · subst b
      apply parabola_center_quarter
      rw [add_sub_right_comm]
      apply (norm_add_le _ _).trans
      have hn := (geo_two_re z hz).trans (Complex.re_le_norm _)
      have he' : ‖e / geo z 2‖ ≤ 1 / 10 := by
        rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hgb)]
        linarith only [he, hn]
      linarith only [geo_two_center z hz, he']
    · have hb34 : b = 3 ∨ b = 4 := by omega
      apply parabola_center_quarter
      rw [add_sub_right_comm]
      apply (norm_add_le _ _).trans
      have hn := (geo_three_four_re z hz b hb34).trans (Complex.re_le_norm _)
      have he' : ‖e / geo z b‖ ≤ 1 / 15 := by
        rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hgb)]
        linarith only [he, hn]
      have hc : ‖(z - 1) / geo z b - (1 / 4 : ℂ)‖ ≤ 1 / 9 + 5 / 36 := by
        rw [show (z - 1) / geo z b - (1 / 4 : ℂ) =
          ((z - 1) / geo z b - 1 / 9) + (1 / 9 - 1 / 4) by ring]
        apply (norm_add_le _ _).trans
        have hrat : ‖(1 / 9 : ℂ) - 1 / 4‖ = 5 / 36 := by
          rw [show (1 / 9 : ℂ) - 1 / 4 = -((5 / 36 : ℝ) : ℂ) by push_cast; norm_num]
          rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
        linarith only [geo_three_four_center z hz b hb34, hrat]
      linarith only [hc, he']
  · let c := z ^ a / (geo z a * geo z b)
    have hcnz : c ≠ 0 := div_ne_zero (pow_ne_zero _ hz0) (mul_ne_zero hga hgb)
    have hInv : c⁻¹ = geo z a * geo z b / z ^ a := inv_div _ _
    have hc := short_coeff_reciprocal z hz hi a b ha (by omega) hb (by omega)
    rw [← hInv, Complex.inv_re, le_div_iff₀ (Complex.normSq_pos.mpr hcnz),
      Complex.normSq_eq_norm_sq] at hc
    change inParabola c
    by_cases hb1 : b = 1
    · simp only [hb1, if_true] at hc
      apply parabola_right_upper c _ hc
      have him : (c⁻¹).im ≤ 0 := by
        rw [hInv, hb1, geo_one, mul_one]
        exact short_coeff_reciprocal_im z hz hi a ha (by omega)
      rw [Complex.inv_im, div_le_iff₀ (Complex.normSq_pos.mpr hcnz), zero_mul] at him
      linarith
    · simp only [hb1, if_false] at hc
      exact parabola_inverse c hc

lemma stern_eval_conj (P : ℤ[X]) (z : ℂ) :
    aeval (starRingEnd ℂ z) P = starRingEnd ℂ (aeval z P) := by
  simp only [aeval_def, hom_eval₂]
  congr 1
  exact Subsingleton.elim _ _

lemma stern_disk_ne_zero (n : ℕ) (hn : 0 < n) (z : ℂ) (hz : ‖z - 2‖ ≤ 1) :
    aeval z (B n) ≠ 0 := by
  by_cases hi : 0 ≤ z.im
  · exact eval_ne_zero_of_parabola z (disk_z_ne_zero z hz) (geo_disk_ne_zero z hz)
      (coeff_parabola_upper z hz hi) n hn
  · have hconj : ‖starRingEnd ℂ z - 2‖ ≤ 1 := by
      rw [← Complex.conj_ofNat 2, ← map_sub, Complex.norm_conj]
      exact hz
    have him : 0 ≤ (starRingEnd ℂ z).im := by
      simpa only [Complex.conj_im, neg_nonneg] using (le_of_not_ge hi)
    have h := eval_ne_zero_of_parabola _ (disk_z_ne_zero _ hconj) (geo_disk_ne_zero _ hconj)
      (coeff_parabola_upper _ hconj him) n hn
    intro he
    exact h (by rw [stern_eval_conj, he, map_zero])

end OMA.X_oeis_a389917

theorem OMA.solution : type_of% @OMA.S_oeis_a389917.main := by
  intro p hp
  apply OMA.X_oeis_a389917.irreducible_of_disk p hp
  intro z hz
  by_contra! h
  exact OMA.X_oeis_a389917.stern_disk_ne_zero p hp.pos z h hz
