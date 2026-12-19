import FormalConjectures.ErdosProblems.«860»
/-! Ruzsa: h(n)/n tends to infinity. Fix D and q, let X = (D+1)q^(D+1) and take the primes p in (X,16X]
(as primesLE (16X) minus primesLE X). Choose m by CRT with m + X - w(p) = 0 mod p, w the weighted base-q
digit sum. If h(n) < D*X the multiple of p hit in (m, m+h(n)) is m + X - w(p) + j*p with j <= D, and
(j, top part, digits except the j-th) determines p by digit cancellation, so #primes <= (D+1)(16(D+1)+1)q^D,
contradicting Chebyshev bounds on theta. Reused from the incumbent: the witness ((m+i*n)/p_i+1)*p_i for
nonemptiness of the h-set, the digit expansion, weight, its bound and the cancellation lemma, the CRT choice
of m, the band (X,16X], the theta lower/upper bound estimate with little-o of log, the eventual bound
(q+1)^d <= 2q^d, and the choice of q with f(q) <= n < f(q+1), D = 32c. New here: band via primesLE and
sum_sdiff, residue j obtained from (a-m) mod p and div, index of p via Nat.count, Nat.findGreatest for q,
and a uniformly shortened analytic part. -/
open Finset Filter Erdos860
namespace PrimeGrid

lemma h_spec (n m : ℕ) (hm : 1 ≤ m) : HasPrimeMultiples n m (h n) := by
  refine Nat.sInf_mem (s := {L | ∀ m, 1 ≤ m → HasPrimeMultiples n m L}) ⟨n*n.primeCounting+1, fun m _ => ?_⟩ m hm
  let g := fun i : Fin n.primeCounting => ((m+i*n)/Nat.nth Nat.Prime i+1)*Nat.nth Nat.Prime i
  have I (i) : m+i*n < g i ∧ g i ≤ m+(i+1)*n := by
    have := Nat.lt_succ_iff.mp (Nat.nth_lt_of_lt_count (n := n+1) i.isLt)
    have := Nat.lt_div_mul_add (a := m+i*n) (Nat.prime_nth_prime i).pos
    have := Nat.div_mul_le_self (m+i*n) (Nat.nth Nat.Prime i)
    dsimp only [g]
    constructor <;> linarith
  refine ⟨g, StrictMono.injective fun i j e => ?_, fun i => ⟨by have := I i; omega, ?_, dvd_mul_left ..⟩⟩
  · linarith [I i, I j, Nat.mul_le_mul_right n (show i.1+1 ≤ j from e)]
  · linarith [I i, Nat.mul_le_mul_right n (show i.1+1 ≤ _ from i.2)]

def digit (q p i : ℕ) := (p / q^i) % q
def term (q p i : ℕ) := digit q p i * q^i

lemma expansion (q p d : ℕ) : ∑ i : Fin d, term q p i + p/q^d*q^d = p := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc, pow_succ, ← Nat.div_div_eq_div_mul]
    simp only [term, digit, Fin.val_castSucc, Fin.val_last] at *
    linarith [congrArg (· * q^d) (Nat.mod_add_div (p/q^d) q)]

def band (x : ℕ) := (16*x).primesLE \ x.primesLE

lemma theta_gap : ∀ᶠ x : ℕ in atTop, (x:ℝ) ≤ #(band x) * Real.log (16*x) := by
  have hlim : Tendsto (fun x : ℕ => (16:ℝ)*x) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  filter_upwards [hlim.eventually ((isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).bound (c := 1/16) (by norm_num)),
    (hlim.atTop_add (tendsto_const_nhds (x := (1:ℝ)))).eventually
      (Real.isLittleO_log_id_atTop.bound (c := 1/16) (by norm_num)), eventually_ge_atTop 1] with x hs hl hx
  simp only [Real.norm_eq_abs, id, ← Real.sqrt_eq_rpow] at hs hl
  rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hs
  rw [abs_of_pos (by positivity : (0:ℝ) < 16*x+1)] at hl
  have hg := Chebyshev.theta_ge (16*x)
  rw [Chebyshev.theta_eq_sum_primesLE_log, ← sum_sdiff (Nat.primesLE_mono (by omega : x ≤ 16*x)),
    ← Chebyshev.theta_eq_sum_primesLE_log] at hg
  push_cast at hg
  have := sum_le_card_nsmul ((16*x).primesLE \ x.primesLE) (fun p : ℕ => Real.log p) (Real.log (16*x)) fun p hp => by
    have := Nat.mem_primesLE.1 (mem_sdiff.1 hp).1
    exact Real.log_le_log (by exact_mod_cast this.2.pos) (by exact_mod_cast this.1)
  rw [nsmul_eq_mul] at this
  unfold band
  linarith [le_abs_self (Real.log (16*x+1)), Chebyshev.theta_le_log4_mul_x x.cast_nonneg,
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans hs) (Real.sqrt_nonneg (16*x:ℝ)),
    Real.mul_self_sqrt (by positivity : (0:ℝ) ≤ 16*x), (by exact_mod_cast hx : (1:ℝ) ≤ x),
    mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le x.cast_nonneg,
    mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)) x.cast_nonneg]

lemma plentiful (D H C : ℕ) (hH : 0 < H) : ∀ᶠ q : ℕ in atTop, C*q^D < #(band (H*q^(D+1))) := by
  filter_upwards [(tendsto_atTop_mono (fun q => (Nat.le_self_pow D.add_one_ne_zero q).trans
      (Nat.le_mul_of_pos_left _ hH)) tendsto_id).eventually theta_gap,
    tendsto_natCast_atTop_atTop.eventually (Real.isLittleO_log_id_atTop.bound (c := 1/(2*(C+1)*(D+1))) (by positivity)),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*(C+1)*Real.log (16*H)+1), eventually_ge_atTop 1] with q hg hl hq hq1
  have hq0 : (0:ℝ) < q := Nat.cast_pos.2 hq1
  push_cast at hg
  rw [← mul_assoc, Real.log_mul (by simp; omega) (pow_pos hq0 _).ne', Real.log_pow, Nat.cast_succ, pow_succ (q:ℝ)] at hg
  simp only [Real.norm_eq_abs, id, abs_of_pos hq0] at hl
  have := (le_abs_self _).trans hl
  rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)] at this
  have hL : 0 ≤ Real.log (16*H) + (D+1)*Real.log q := add_nonneg (Real.log_nonneg (by norm_cast; omega)) (by positivity)
  have hKL : (C+1)*(Real.log (16*H) + (D+1)*Real.log q) < q := by linarith
  have := mul_lt_mul_of_pos_left hKL (pow_pos hq0 D)
  have := mul_nonneg (pow_pos hq0 D).le hL
  have := mul_le_mul_of_nonneg_right (Nat.one_le_cast.2 hH) (by positivity : (0:ℝ) ≤ q^D*q)
  exact_mod_cast lt_of_mul_lt_mul_right (by linarith : (C*q^D:ℝ)*_ < #(band (H*q^(D+1))) * _) hL

def weight (q p D : ℕ) := ∑ i : Fin (D+1), i.val * term q p i

lemma weight_bound (q p D : ℕ) (hq : 0 < q) : weight q p D ≤ (D+1)*q^(D+1) := by
  have := expansion q p (D+1)
  have := Nat.mod_lt p (pow_pos hq (D+1))
  have := Nat.mod_add_div' p (q^(D+1))
  calc weight q p D ≤ ∑ i : Fin (D+1), (D+1)*term q p i := sum_le_sum fun i _ => Nat.mul_le_mul_right _ i.isLt.le
    _ ≤ _ := by rw [← mul_sum]; gcongr; linarith

/-- The weighted digit sum cancels the j-th digit in the j-th available multiple. -/
lemma cancellation (q D : ℕ) (j : Fin (D+1)) (p r : ℕ) (ht : p/q^(D+1) = r/q^(D+1))
    (hd : ∀ i : Fin (D+1), i ≠ j → digit q p i = digit q r i) :
    j*p + weight q r D = j*r + weight q p D := by
  have e1 := congrArg (j.val * ·) (expansion q p (D+1))
  have e2 := congrArg (j.val * ·) (expansion q r (D+1))
  rw [ht] at e1
  have hs : ∑ i : Fin (D+1), (j*term q p i + i*term q r i) = ∑ i : Fin (D+1), (j*term q r i + i*term q p i) :=
    sum_congr rfl fun i _ => by
      by_cases hi : i = j
      · subst hi; omega
      · simp only [term, hd i hi]
  simp only [sum_add_distrib, ← mul_sum] at hs
  unfold weight
  linarith

lemma obstruct (q D n : ℕ) (hq : 0 < q) (hn : 16*((D+1)*q^(D+1)) ≤ n)
    (hmany : (D+1)*(16*(D+1)+1)*q^D < #(band ((D+1)*q^(D+1)))) : D*((D+1)*q^(D+1)) ≤ h n := by
  set X := (D+1)*q^(D+1) with hX
  have props {p} (hp : p ∈ band X) : p.Prime ∧ X < p ∧ p ≤ 16*X := by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hp
    rw [Nat.mem_primesLE] at h1 h2
    exact ⟨h1.2, not_le.1 fun k => h2 ⟨k, h1.2⟩, h1.1⟩
  have fst {p} (hp : p ∈ band X) : X - weight q p D < p := (Nat.sub_le ..).trans_lt (props hp).2.1
  obtain ⟨M, hM, modm⟩ : ∃ M, 0 < M ∧ ∀ p ∈ band X, p ∣ M + (X - weight q p D) := by
    obtain ⟨m, hm⟩ := Nat.chineseRemainderOfFinset (fun p => p - (X - weight q p D)) id (band X)
      (fun p hp => (props hp).1.ne_zero) fun p hp r hr e => (Nat.coprime_primes (props hp).1 (props hr).1).2 e
    exact ⟨m + ∏ p ∈ band X, p, (prod_pos fun p hp => (props hp).1.pos).trans_le (Nat.le_add_left ..), fun p hp =>
      Nat.modEq_zero_iff_dvd.1 ((((hm p hp).add (dvd_prod_of_mem id hp).modEq_zero_nat).add_right _).trans
        (by simp [Nat.sub_add_cancel (fst hp).le, Nat.ModEq]))⟩
  by_contra! hs
  obtain ⟨a, inj, ha⟩ := h_spec n M hM
  choose idx hidx using fun v : band X => (⟨⟨_, Nat.count_strict_mono (props v.2).1
    (Nat.lt_succ_of_le ((props v.2).2.2.trans hn))⟩, Nat.nth_count (props v.2).1⟩ :
      ∃ i : Fin n.primeCounting, Nat.nth Nat.Prime i = v)
  have ex (v : band X) : ∃ j : Fin (D+1), a (idx v) = M + (X - weight q v D) + j * v := by
    obtain ⟨hl, hu, hd⟩ := ha (idx v)
    rw [hidx] at hd
    have e : (a (idx v) - M) % v = X - weight q v D := by
      have := (Nat.modEq_zero_iff_dvd.2 hd).trans (Nat.modEq_zero_iff_dvd.2 (modm v v.2)).symm
      rw [← Nat.mod_eq_of_lt (fst v.2)]
      exact Nat.ModEq.add_left_cancel' M (by rwa [Nat.add_sub_of_le hl.le])
    refine ⟨⟨(a (idx v) - M)/v, Nat.div_lt_of_lt_mul ?_⟩, ?_⟩
    · have := Nat.mul_le_mul_left D (props v.2).2.1.le
      rw [Nat.mul_comm, add_one_mul]; omega
    · have := Nat.mod_add_div' (a (idx v) - M) v
      rw [e] at this; dsimp only; omega
  choose j hj using ex
  have hc : Function.Injective fun v : band X => (j v, (⟨v/q^(D+1), Nat.div_lt_of_lt_mul
      (by linarith [(props v.2).2.2, pow_pos hq (D+1)])⟩ : Fin (16*(D+1)+1)),
      fun i : Fin D => (⟨digit q v ((j v).succAbove i), Nat.mod_lt _ hq⟩ : Fin q)) := by
    intro v w e
    simp only [Prod.mk.injEq, Fin.mk.injEq, funext_iff] at e
    obtain ⟨h1, h2, h3⟩ := e
    have e1 := hj v
    have e2 := hj w
    rw [← h1] at e2 h3
    have := cancellation q D (j v) v w h2 fun i hi => by obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hi; exact congrArg Fin.val (h3 l)
    have := weight_bound q v D hq
    have := weight_bound q w D hq
    exact Subtype.ext (by rw [← hidx v, ← hidx w, inj (show a (idx v) = a (idx w) by omega)])
  have := Fintype.card_le_of_injective _ hc
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun] at this
  linarith

lemma step_bound (d : ℕ) : ∀ᶠ q : ℕ in atTop, (q+1)^d ≤ 2*q^d := by
  filter_upwards [((tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat).pow d).eventually_le_const
    (show (1+0:ℝ)^d < 2 by norm_num), eventually_ge_atTop 1] with q hq hpos
  have hh : (1+1/(q:ℝ))*q = q+1 := by field_simp
  have : ((q:ℝ)+1)^d ≤ 2*q^d := by rw [← hh, mul_pow]; gcongr
  exact_mod_cast this

lemma eventually_mul (D : ℕ) : ∀ᶠ n : ℕ in atTop, D*n ≤ 32*h n := by
  let f := fun q : ℕ => 16*((D+1)*q^(D+1))
  have hf (q) : q ≤ f q := by dsimp only [f]; linarith [Nat.le_self_pow D.add_one_ne_zero q, Nat.zero_le (D*q^(D+1))]
  obtain ⟨Q,hQ⟩ := eventually_atTop.mp ((plentiful D (D+1) ((D+1)*(16*(D+1)+1)) (by omega)).and
    ((step_bound (D+1)).and (eventually_ge_atTop 1)))
  filter_upwards [eventually_ge_atTop (f Q)] with n hn
  let q := Nat.findGreatest (fun q => f q ≤ n) n
  obtain ⟨hm,hs,hq1⟩ := hQ q (Nat.le_findGreatest ((hf Q).trans hn) hn)
  have hhi : n < 16*((D+1)*(q+1)^(D+1)) :=
    not_le.1 fun k => Nat.findGreatest_is_greatest (Nat.lt_succ_self q) ((hf _).trans k) k
  have := obstruct q D n hq1 (Nat.findGreatest_spec (P := fun q => f q ≤ n) ((hf Q).trans hn) hn) hm
  have := Nat.mul_le_mul_left (D+1) hs
  have := Nat.mul_le_mul_left D (show n ≤ 32*((D+1)*q^(D+1)) by linarith)
  linarith

end PrimeGrid

theorem OMA.solution : type_of% @Erdos860.erdos_860.variants.ruzsa := by
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨c,hc⟩ := exists_nat_gt b
  filter_upwards [PrimeGrid.eventually_mul (32*c), eventually_ge_atTop 1] with n hn hn1
  rw [le_div_iff₀ (Nat.cast_pos.2 hn1)]
  have : (32*c*n:ℝ) ≤ 32*h n := by exact_mod_cast hn
  linarith [mul_le_mul_of_nonneg_right hc.le n.cast_nonneg]
