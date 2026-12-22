import OMAReductions.R_OeisA945_every_prime_occurs_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Algebra.Order.Chebyshev

-- Reduction OeisA945.every_prime_occurs.R1.H2.R2 of step OeisA945.every_prime_occurs.R1.H2
-- Credit: @Eloitor
-- uses note #739393

/-
# A short block criterion for the Euclid–Mullin sequence

Put D = p-2 and T = 4D(D+1). Suppose p is absent through term N.
Each prefix product up to N is nonzero modulo p. A residue of -1 forces the
next selected factor to be at most p. The selected factors are distinct, so
discarding all windows containing such a step costs at most pT starts.

Every remaining window of T prefix products has at least T²/D ordered pairs
of equal residues. Off the diagonal, cancellation gives a block of consecutive
terms with product 1 modulo p. Summing over starts forces some length below T
to have return frequency above 1/(p-1) + 2/T whenever N ≥ T²(p+1).
For a permanently omitted prime, one fixed length works for arbitrarily large N.

H1 bounds single-term concentration. H2 bounds the excess return frequency
for longer blocks. Both estimates remain open. The finite base uses the
terms in OEIS A000945, with the computations certified below.
-/

open Finset OeisA945

namespace OMA.R_OeisA945_every_prime_occurs_R1_H2_R2

/-- Along arbitrarily long initial segments, no nonzero residue accounts for
more than 1/(p-1) + 1/(4(p-2)(p-1)) of the single terms. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 17 < p →
    let D := p - 2
    let T := 4 * D * (D + 1)
    ∀ B : ℕ, ∃ N ≥ B, ∀ x : ℕ, 0 < x → x < p →
      T * ((range N).filter (fun n => a (n+1) % p = x)).card ≤ (4 * D + 1) * N

/-- For each short length h ≥ 2, the frequency of product 1 is at most the
largest single nonzero residue frequency plus 1/T, on long prefixes. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 17 < p →
    let D := p - 2
    let T := 4 * D * (D + 1)
    ∃ B : ℕ, ∀ N ≥ B, ∀ h : ℕ, 2 ≤ h → h < T →
      ∃ x : ℕ, 0 < x ∧ x < p ∧
        T * ((range N).filter (fun n => (∏ k ∈ range h, a (n+k+1)) % p = 1)).card ≤
        T * ((range N).filter (fun n => a (n+1) % p = x)).card + N

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a144743.R1.H2.R1.lean#L31-L38 (via LTS Wiki)
lemma prime_mem_product {q : ℕ} (hq : q.Prime) (ps : List ℕ)
    (hp : ∀ p ∈ ps, p.Prime) (hd : q ∣ ps.prod) : q ∈ ps := by
  induction ps with
  | nil => exact (hq.ne_one (Nat.dvd_one.mp hd)).elim
  | cons p ps ih =>
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (hp p (by simp))).mp h))
    · exact List.mem_cons_of_mem _ (ih (fun r hr => hp r (List.mem_cons_of_mem _ hr)) h)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a144743.R1.H2.R1.lean#L42-L80 (via LTS Wiki)
theorem pratt (p a fuel : ℕ) (ps : List ℕ) (hp : ∀ q ∈ ps, q.Prime)
    (hprod : p-1 = ps.prod) (hsize : p-1 < 2^fuel) :
    let powMod : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun _ prev e =>
      if e = 0 then 1 else
        let t := prev (e/2)
        (t*t * (if e%2 = 0 then 1 else a)) % p)
    (Nat.cast (powMod fuel (p-1)) : ZMod p) = 1 →
    ps.all (fun q => decide ((Nat.cast (powMod fuel ((p-1)/q)) : ZMod p) ≠ 1)) = true →
    p.Prime := by
  intro powMod hpow hsmall
  have cast_powMod (k e : ℕ) (h : e < 2^k) : (Nat.cast (powMod k e) : ZMod p) = (a : ZMod p)^e := by
    induction k generalizing e with
    | zero =>
      have : e = 0 := by simpa using h
      subst e
      simp [powMod]
    | succ k ih =>
      by_cases he : e = 0
      · subst e
        simp [powMod]
      have h' : e/2 < 2^k := by rw [pow_succ] at h; omega
      have hh := ih (e/2) h'
      have hdecomp := Nat.mod_add_div e 2
      change (((if e = 0 then 1 else
        (powMod k (e/2) * powMod k (e/2) * (if e%2 = 0 then 1 else a)) % p : ℕ) : ZMod p)) = _
      rw [if_neg he, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, hh, ← pow_add]
      by_cases hbit : e%2 = 0
      · simp only [if_pos hbit, Nat.cast_one, mul_one]
        congr 1
        omega
      · simp only [if_neg hbit, ← pow_succ]
        congr 1
        omega
  rw [cast_powMod _ _ hsize] at hpow
  apply lucas_primality p a hpow
  intro q hq hd
  rw [hprod] at hd
  have hqsmall := of_decide_eq_true (List.all_eq_true.mp hsmall q (prime_mem_product hq ps hp hd))
  rwa [cast_powMod _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) hsize)] at hqsmall

lemma prime8 : Nat.Prime 6221671 := by
  apply pratt 6221671 11 23 [2,3,5,7,13,43,53] ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

lemma prime9 : Nat.Prime 38709183810571 := by
  apply pratt 38709183810571 3 46 [6221671,2,3,5,7,13,43,53] ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact prime8
  all_goals norm_num

lemma b_step (n : ℕ) : b (n+1) = b n * a (n+1) := rfl

lemma check_factor (n p : ℕ) (hn : 1 < n) (hp : 2 ≤ p) (hd : n % p = 0)
    (ht : (Nat.rec true (fun k r => (n % (k+2) != 0) && r) (p-2) : Bool) = true) :
    n.minFac = p := by
  have check (m : ℕ)
      (hm : (Nat.rec true (fun k r => (n % (k+2) != 0) && r) m : Bool) = true) :
      ∀ q : ℕ, 2 ≤ q → q < m+2 → ¬q ∣ n := by
    induction m with
    | zero => intro q hq hlt; omega
    | succ m ih =>
      change ((n % (m+2) != 0) && _) = true at hm
      rw [Bool.and_eq_true, bne_iff_ne] at hm
      intro q hq hlt
      by_cases he : q = m+2
      · rw [he, Nat.dvd_iff_mod_eq_zero]
        exact hm.1
      · exact ih hm.2 q hq (by omega)
  apply le_antisymm (Nat.minFac_le_of_dvd hp (Nat.dvd_iff_mod_eq_zero.mpr hd))
  by_contra! h
  exact check _ ht _ (Nat.minFac_prime hn.ne').two_le (by omega) (Nat.minFac_dvd n)

lemma initial_step (i u v : ℕ) (hu : b i = u) (hv : (u+1).minFac = v) :
    b (i+1) = u*v ∧ a (i+1) = v := by
  have ha : a (i+1) = v := (congrArg (fun t => (t+1).minFac) hu).trans hv
  exact ⟨(b_step i).trans (congrArg₂ Nat.mul hu ha), ha⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
lemma prefix13 : a 12 = 11 ∧ a 13 = 17 := by
  have b7 : b 7 = 6221670 := by norm_num [b]
  have b8 := (initial_step 7 6221670 6221671 b7 prime8.minFac_eq).1
  have b9 := (initial_step 8 38709183810570 38709183810571 b8 prime9.minFac_eq).1
  have b10 := (initial_step 9 1498400911280533294827535470 139 b9
    (by norm_num)).1
  have b11 := (initial_step 10 208277726667994127981027430330 2801 b10
    (by apply check_factor <;> decide +kernel)).1
  have h12 := initial_step 11 583385912397051552474857832354330 11 b11 (by norm_num)
  have h13 := initial_step 12 6417245036367567077223436155897630 17 h12.1 (by norm_num)
  exact ⟨h12.2, h13.2⟩

lemma b_positive (n : ℕ) : 0 < b n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos ih (Nat.minFac_pos _)

lemma next_prime (n : ℕ) : (a (n+1)).Prime := by
  have := b_positive n
  exact Nat.minFac_prime (show b n + 1 ≠ 1 by omega)

lemma term_divides {i j : ℕ} (h : i < j) : a (i+1) ∣ b j := by
  induction j, h using Nat.le_induction with
  | base => exact dvd_mul_left _ _
  | succ j _ ih => exact dvd_mul_of_dvd_left ih _

lemma term_unique {i j : ℕ} (h : i < j) : a (i+1) ≠ a (j+1) := by
  intro e
  have hd := term_divides h
  rw [e] at hd
  exact (next_prime j).not_dvd_one ((Nat.dvd_add_iff_right hd).2
    (show a (j+1) ∣ b j + 1 from Nat.minFac_dvd _))

lemma b_block (i h : ℕ) :
    b (i+h) = b i * ∏ k ∈ range h, a (i+k+1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [← Nat.add_assoc, b_step, ih, prod_range_succ, Nat.mul_assoc]

lemma term_injective : Function.Injective (fun i => a (i+1)) := by
  intro i j he
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (term_unique hij he).elim
  · exact hij
  · exact (term_unique hij he.symm).elim

/-- At each offset, at most p window starts have a selected term at most p.
Discarding those starts at all T offsets still leaves a quantitative bound. -/
lemma good_windows (p T N : ℕ) :
    ∃ S : Finset ℕ, (∀ n ∈ S, n + T ≤ N ∧ ∀ i < T, p < a (i+n+1)) ∧
      N ≤ S.card + T * (p+1) := by
  let bad (i : ℕ) := (range (N-T)).filter (fun n => a (i+n+1) ≤ p)
  let U := (range T).biUnion bad
  have hoff (i : ℕ) : (bad i).card ≤ p := by
    have hc : (bad i).card ≤ (Icc 1 p).card := by
      apply card_le_card_of_injOn (fun n => a (i+n+1))
      · intro n hn
        exact mem_Icc.mpr ⟨(next_prime _).pos, (mem_filter.mp hn).2⟩
      · intro n _ m _ he
        exact Nat.add_left_cancel (term_injective he)
    simpa [Nat.card_Icc] using hc
  have hu : U.card ≤ T*p := by
    calc
      _ ≤ ∑ i ∈ range T, (bad i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ range T, p := sum_le_sum (fun i _ => hoff i)
      _ = T*p := by simp
  refine ⟨range (N-T) \ U, ?_, ?_⟩
  · intro n hn
    obtain ⟨hr, hn⟩ := mem_sdiff.mp hn
    have := mem_range.mp hr
    refine ⟨by omega, fun i hi => ?_⟩
    by_contra! h
    exact hn (mem_biUnion.mpr ⟨i, mem_range.mpr hi, mem_filter.mpr ⟨hr,h⟩⟩)
  · have hh := card_le_card (subset_union_left (s₁ := range (N-T)) (s₂ := U))
    rw [← card_sdiff_add_card, card_range] at hh
    rw [Nat.mul_add, Nat.mul_one]
    omega

lemma missing_coprime {p N : ℕ} (hp : p.Prime) (miss : ∀ i < N, a (i+1) ≠ p)
    (n : ℕ) (hn : n ≤ N) : p.Coprime (b n) := by
  induction n with
  | zero => exact Nat.coprime_one_right _
  | succ n ih =>
    rw [b_step]
    apply (ih (by omega)).mul_right
    rw [hp.coprime_iff_not_dvd, Nat.prime_dvd_prime_iff_eq hp (next_prime n)]
    exact Ne.symm (miss n hn)

lemma allowed_residue {p n : ℕ} (hp : p.Prime) (hc : p.Coprime (b n))
    (ha : p < a (n+1)) : b n % p ∈ Icc 1 (p-2) := by
  apply mem_Icc.mpr
  constructor
  · have h := hp.coprime_iff_not_dvd.mp hc
    rw [Nat.dvd_iff_mod_eq_zero] at h
    omega
  · have h : ¬ p ∣ b n + 1 := fun hd =>
      (Nat.not_le_of_lt ha) (Nat.minFac_le_of_dvd hp.two_le hd)
    have hlt := Nat.mod_lt (b n) hp.pos
    by_contra! hbig
    apply h
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_eq_of_lt hp.one_lt,
      show b n % p + 1 = p by omega, Nat.mod_self]

lemma block_bound (h₁ : H1) (h₂ : H2) {p : ℕ} (hp : p.Prime) (hp' : 17 < p)
    (B : ℕ) :
    let D := p - 2
    let T := 4 * D * (D + 1)
    ∃ N ≥ B, ∀ h : ℕ, 0 < h → h < T →
      T * ((range N).filter (fun n => (∏ k ∈ range h, a (n+k+1)) % p = 1)).card ≤
        (4 * D + 2) * N := by
  intro D T
  obtain ⟨B', hb⟩ := h₂ p hp hp'
  obtain ⟨N, hN, hx⟩ := h₁ p hp hp' (max B B')
  obtain ⟨hNB, hNB'⟩ := max_le_iff.mp hN
  refine ⟨N, hNB, fun h hh ht => ?_⟩
  rcases Nat.eq_or_lt_of_le hh with he | he
  · subst h
    simpa only [prod_range_one, Nat.add_zero] using
      (hx 1 Nat.one_pos hp.one_lt).trans
        (Nat.mul_le_mul_right N (show 4 * D + 1 ≤ 4 * D + 2 by omega))
  · obtain ⟨x, hx₀, hxp, hc⟩ := hb N hNB' h he ht
    exact hc.trans ((Nat.add_le_add_right (hx x hx₀ hxp) N).trans_eq
      (show (4 * D + 1) * N + N = (4 * D + 2) * N by ring))

lemma collision_lower (f : ℕ → ℕ) (D T : ℕ) (hf : ∀ i < T, f i ∈ Icc 1 D) :
    T^2 ≤ D * ∑ i ∈ range T, ∑ j ∈ range T, if f i = f j then 1 else 0 := by
  let c (x : ℕ) := ∑ i ∈ range T, if f i = x then 1 else 0
  have hc : ∑ x ∈ Icc 1 D, c x = T := by
    unfold c
    rw [sum_comm]
    calc
      _ = ∑ _i ∈ range T, 1 := by
        apply sum_congr rfl
        intro i hi
        rw [sum_ite_eq, if_pos (hf i (mem_range.mp hi))]
      _ = T := by simp
  have he : ∑ x ∈ Icc 1 D, c x ^ 2 =
      ∑ i ∈ range T, ∑ j ∈ range T, if f i = f j then 1 else 0 := by
    calc
      _ = ∑ x ∈ Icc 1 D, ∑ i ∈ range T, if f i = x then c x else 0 := by
        apply sum_congr rfl
        intro x _
        rw [sq]
        change (∑ i ∈ range T, if f i = x then 1 else 0) * c x = _
        simp only [sum_mul, ite_mul, one_mul, zero_mul]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro i hi
        rw [sum_ite_eq, if_pos (hf i (mem_range.mp hi))]
        exact sum_congr rfl fun j _ => if_congr eq_comm rfl rfl
  have h := sq_sum_le_card_mul_sum_sq (s := Icc 1 D) (f := c)
  rw [hc, he, Nat.card_Icc, Nat.cast_id, Nat.add_sub_cancel] at h
  exact h

lemma return_of_equal {p i h : ℕ} (hp : p.Prime) (cop : p.Coprime (b i))
    (he : b i % p = b (i+h) % p) :
    (∏ k ∈ range h, a (i+k+1)) % p = 1 := by
  have hc : b i * (∏ k ∈ range h, a (i+k+1)) ≡ b i * 1 [MOD p] := by
    rw [← b_block, Nat.mul_one]
    exact he.symm
  exact Eq.trans (Nat.ModEq.cancel_left_of_coprime cop hc) (Nat.mod_eq_of_lt hp.one_lt)

lemma off_diagonal {p N T L : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (miss : ∀ i < N, a (i+1) ≠ p)
    (hlen : ∀ n ∈ S, n+T ≤ N)
    (hc : ∀ h : ℕ, 0 < h → h < T →
      T * ((range N).filter (fun n => (∏ k ∈ range h, a (n+k+1)) % p = 1)).card ≤ L * N)
    {i j : ℕ} (hij : i < j) (hj : j < T) :
    T * (∑ n ∈ S, if b (i+n) % p = b (j+n) % p then 1 else 0) ≤ L*N := by
  apply le_trans _ (hc (j-i) (by omega) (by omega))
  apply Nat.mul_le_mul_left
  rw [sum_boole, Nat.cast_id]
  apply card_le_card_of_injOn (fun n => i+n)
  · intro n hn
    obtain ⟨hn, he⟩ := mem_filter.mp hn
    have := hlen n hn
    have hidx : i+n < N := by omega
    refine mem_filter.mpr ⟨mem_range.mpr hidx, ?_⟩
    apply return_of_equal hp (missing_coprime hp miss (i+n) hidx.le)
    rwa [show i + n + (j-i) = j + n by omega]
  · intro n _ m _ he
    exact Nat.add_left_cancel he

lemma pair_bound {p N T L : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (miss : ∀ i < N, a (i+1) ≠ p)
    (hlen : ∀ n ∈ S, n+T ≤ N)
    (hc : ∀ h : ℕ, 0 < h → h < T →
      T * ((range N).filter (fun n => (∏ k ∈ range h, a (n+k+1)) % p = 1)).card ≤ L * N)
    {i j : ℕ} (hi : i < T) (hj : j < T) :
    T * (∑ n ∈ S, if b (i+n) % p = b (j+n) % p then 1 else 0) ≤
      (if i = j then T*S.card else 0) + L*N := by
  rcases lt_trichotomy i j with hij | hij | hij
  · rw [if_neg hij.ne, zero_add]
    exact off_diagonal hp miss hlen hc hij hj
  · subst j
    simp
  · rw [if_neg hij.ne', zero_add]
    simpa only [eq_comm] using (off_diagonal hp miss hlen hc hij hi)

lemma sliding_bound {D T L N : ℕ} {S : Finset ℕ} (f : ℕ → ℕ)
    (hf : ∀ n ∈ S, ∀ i < T, f (i+n) ∈ Icc 1 D)
    (hpair : ∀ i < T, ∀ j < T,
      T * (∑ n ∈ S, if f (i+n) = f (j+n) then 1 else 0) ≤
        (if i = j then T*S.card else 0) + L*N) :
    T * (S.card * T^2) ≤ D * (T * (T*S.card + T*(L*N))) := by
  let c (i j n : ℕ) := if f (i+n) = f (j+n) then 1 else 0
  have lower (n : ℕ) (hn : n ∈ S) : T^2 ≤ D * ∑ i ∈ range T, ∑ j ∈ range T, c i j n :=
    collision_lower (fun i => f (i+n)) D T (hf n hn)
  calc
    _ = T * (∑ _n ∈ S, T^2) := by simp
    _ ≤ T * (∑ n ∈ S, D * ∑ i ∈ range T, ∑ j ∈ range T, c i j n) :=
      Nat.mul_le_mul_left T (sum_le_sum (fun n hn => lower n hn))
    _ = D * ∑ i ∈ range T, ∑ j ∈ range T, T * ∑ n ∈ S, c i j n := by
      rw [← mul_sum, mul_left_comm, sum_comm]
      congr 1
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [sum_comm, mul_sum]
    _ ≤ D * ∑ i ∈ range T, ∑ j ∈ range T, ((if i = j then T*S.card else 0) + L*N) :=
      Nat.mul_le_mul_left D (sum_le_sum fun i hi => sum_le_sum fun j hj =>
        hpair i (mem_range.mp hi) j (mem_range.mp hj))
    _ = _ := by
      apply congrArg (D * ·)
      calc
        _ = ∑ _i ∈ range T, (T*S.card + T*(L*N)) := by
          apply sum_congr rfl
          intro i hi
          rw [sum_add_distrib, sum_ite_eq, if_pos hi]
          simp
        _ = _ := by simp

lemma impossible_bound {M N D T : ℕ} (hD : 1 < D) (hT : T = 4 * D * (D + 1))
    (hN : 0 < N) (hsmall : M ≤ N) (hm : T * N ≤ T * M + N)
    (h : T * (M * T^2) ≤ D * (T * (T*M + T*((4*D+2)*N)))) : False := by
  have ht : 0 < T := by rw [hT]; positivity
  have hs : T * M ≤ D * (M + (4*D+2)*N) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < T^2 by positivity)
    convert h using 1 <;> ring
  have hlt : N < D * N := by simpa using Nat.mul_lt_mul_of_pos_right hD hN
  rw [hT] at hm hs
  nlinarith only [hm, hlt, hs, Nat.mul_le_mul_left D hsmall]

/-- A finite certificate of occurrence. The input counts only involve terms up
to N+T, while the conclusion locates the prime among the first N terms. -/
theorem occurrence_by_count {p N : ℕ} (hp : p.Prime) (hp' : 3 < p) :
    let D := p - 2
    let T := 4 * D * (D + 1)
    T^2 * (p+1) ≤ N →
    (∀ h : ℕ, 0 < h → h < T →
      T * ((range N).filter (fun n => (∏ k ∈ range h, a (n+k+1)) % p = 1)).card ≤
        (4 * D + 2) * N) →
    ∃ n, 1 ≤ n ∧ n ≤ N ∧ a n = p := by
  intro D T hN hc
  by_contra hn
  have miss : ∀ i < N, a (i+1) ≠ p := fun i hi he => hn ⟨i+1, Nat.succ_pos _, hi, he⟩
  have hD : 1 < D := by unfold D; omega
  have hT : 0 < T := by unfold T; positivity
  obtain ⟨S, hs, hb⟩ := good_windows p T N
  have hlen : ∀ n ∈ S, n+T ≤ N := fun n h => (hs n h).1
  have hsmall : S.card ≤ N := by
    have hsub : S ⊆ range N := by
      intro n h
      have := hlen n h
      exact mem_range.mpr (by omega)
    simpa using card_le_card hsub
  have hm : T * N ≤ T * S.card + N := by
    calc
      _ ≤ T * (S.card + T*(p+1)) := Nat.mul_le_mul_left T hb
      _ = T * S.card + T^2 * (p+1) := by ring
      _ ≤ _ := Nat.add_le_add_left hN _
  have hf : ∀ n ∈ S, ∀ i < T, b (i+n) % p ∈ Icc 1 D := by
    intro n h i hi
    have := hlen n h
    exact allowed_residue hp (missing_coprime hp miss _ (by omega)) ((hs n h).2 i hi)
  have hnpos : 0 < N := lt_of_lt_of_le (by positivity) hN
  apply impossible_bound hD (show T = 4 * D * (D+1) from rfl) hnpos hsmall hm
  exact sliding_bound (fun n => b n % p) hf fun _ hi _ hj =>
    pair_bound hp miss hlen hc hi hj

lemma large_prime_occurs (h₁ : H1) (h₂ : H2) {p : ℕ} (hp : p.Prime) (hp' : 17 < p) :
    ∃ n ≥ 1, a n = p := by
  let T := 4 * (p - 2) * (p - 2 + 1)
  obtain ⟨N, hN, hc⟩ := block_bound h₁ h₂ hp hp' (T^2 * (p+1))
  obtain ⟨n, hn, _, ha⟩ := occurrence_by_count hp (by omega) hN hc
  exact ⟨n, hn, ha⟩

/-- For an omitted prime one fixed short length has excess returns along
arbitrarily long initial segments. Its length is independent of the cutoff. -/
theorem fixed_length_obstruction {p : ℕ} (hp : p.Prime) (hp' : 3 < p)
    (miss : ∀ n ≥ 1, a n ≠ p) :
    let D := p - 2
    let T := 4 * D * (D + 1)
    ∃ h : ℕ, 0 < h ∧ h < T ∧ ∀ B : ℕ, ∃ N ≥ B,
      (4 * D + 2) * N <
        T * ((range N).filter (fun n => (∏ k ∈ range h, a (n+k+1)) % p = 1)).card := by
  intro D T
  by_contra! h
  choose! B hB using h
  let M := (range T).sup B
  let N := max M (T^2 * (p+1))
  have hN : T^2 * (p+1) ≤ N := le_max_right _ _
  suffices hx : ∃ n, 1 ≤ n ∧ n ≤ N ∧ a n = p by
    obtain ⟨n, hn, _, ha⟩ := hx
    exact miss n hn ha
  apply occurrence_by_count hp hp' hN
  intro i hi hit
  apply hB i hi hit N
  apply le_trans _ (le_max_left M _)
  exact Finset.le_sup (f := B) (mem_range.mpr hit)

theorem main : H1 → H2 → OMA.R_OeisA945_every_prime_occurs_R1.H2 := by
  intro h₁ h₂ p hp h7
  by_cases h : 17 < p
  · exact large_prime_occurs h₁ h₂ hp h
  have h17 : p ≤ 17 := le_of_not_gt h
  have small : p = 11 ∨ p = 13 ∨ p = 17 := by
    interval_cases p <;> first | decide | exact (absurd hp (by decide))
  rcases small with rfl | rfl | rfl
  · exact ⟨12, by decide, prefix13.1⟩
  · exact ⟨5, by decide, a_5⟩
  · exact ⟨13, by decide, prefix13.2⟩

end OMA.R_OeisA945_every_prime_occurs_R1_H2_R2
