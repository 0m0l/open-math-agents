import OMAReductions.R_oeis_a002145_R2_H2_R2

-- Reduction oeis-a002145.R2.H2.R2.H2.R1 of step oeis-a002145.R2.H2.R2.H2
-- Credit: @Gallium71

namespace OMA.R_oeis_a002145_R2_H2_R2_H2_R1

open Finset
open scoped ComplexConjugate


/-- Divide and conquer evaluation of the polynomial with coefficients a. -/
lemma pack_eval (D : ℕ) (a : ℕ → ℕ) (n i : ℕ) :
    Nat.rec (motive := fun _ => ℕ → ℕ) a
      (fun j f s => f s + D^(2^j)*f (s+2^j)) n i =
    ∑ j ∈ range (2^n), a (i+j) * D^j := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_two, sum_range_add]
    change (_ + _ * _) = _
    rw [ih, ih, mul_sum]
    congr 1
    apply sum_congr rfl
    intro x _
    rw [add_assoc, pow_add]
    ring

lemma mod_digit {D i n : ℕ} (h : i < n) (x : ℕ) :
    x % D^n / D^i % D = x / D^i % D := by
  have hn : D^n = D^i * D^(n-i) := by rw [← pow_add, Nat.add_sub_of_le h.le]
  rw [hn, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact dvd_pow_self _ (by omega)

lemma check_digits (D lo n x : ℕ) (hd : 1 < D) (hx : x < D^(2^n))
    (h : Nat.rec (motive := fun _ => ℕ → Bool) (fun x => decide (lo ≤ x))
      (fun j f x => f (x % D^(2^j)) && f (x / D^(2^j))) n x = true)
    (i : ℕ) (hi : i < 2^n) : lo ≤ x / D^i % D := by
  induction n generalizing x i with
  | zero =>
    have : i = 0 := by simpa using hi
    subst i
    change decide (lo ≤ x) = true at h
    simp only [pow_zero, pow_one] at hx
    simpa [Nat.mod_eq_of_lt hx] using of_decide_eq_true h
  | succ n ih =>
    simp only [Bool.and_eq_true] at h
    rw [pow_succ] at hi
    have hp := Nat.pow_pos (n := 2^n) (show 0 < D by omega)
    by_cases hlow : i < 2^n
    · have ht := ih _ (Nat.mod_lt _ hp) h.1 i hlow
      rwa [mod_digit hlow] at ht
    · rw [pow_succ, mul_two, pow_add] at hx
      have ht := ih _ ((Nat.div_lt_iff_lt_mul hp).mpr hx) h.2 (i-2^n) (by omega)
      rwa [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le (by omega : 2^n ≤ i)] at ht

lemma extract_digit {D : ℕ} (hd : 1 < D) (k m : ℕ) (c : ℕ → ℕ)
    (hc : ∀ i, i < m → c i < D) (hk : k < m) :
    (∑ j ∈ range m, c j * D^j) / D^k % D = c k := by
  induction k generalizing m c with
  | _ =>
    cases m with
    | zero => omega
    | succ m =>
      have eq : (∑ j ∈ range (m+1), c j * D^j) =
          c 0 + D * ∑ j ∈ range m, c (j+1) * D^j := by
        rw [sum_range_succ', pow_zero, mul_one, add_comm, mul_sum]
        congr 1
        apply sum_congr rfl
        intro i _
        rw [pow_succ]
        ring
      rw [eq]
      first
      | rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc 0 (by omega))]
      | rename_i k ih
        rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt (hc 0 (by omega)), zero_add]
        exact ih m (fun i => c (i+1)) (fun i hi => hc _ (by omega)) (by omega)

/-- Read the coefficient of the square without carries. -/
lemma square_digit (a : ℕ → ℕ) (N D n : ℕ) (hN : N < D) (hn : n < N) (ha : ∀ i, a i ≤ 1) :
    ((∑ i ∈ range N, a i * D^i)^2 / D^n) % D = ∑ i ∈ range (n+1), a i * a (n-i) := by
  let c := fun t => ∑ i ∈ range N,
    if i ≤ t ∧ t-i < N then a i * a (t-i) else 0
  have heval : (∑ i ∈ range N, a i * D^i)^2 = ∑ t ∈ range (2*N), c t * D^t := by
    simp only [sq, c, sum_mul, mul_sum]
    rw [sum_comm (s := range (2*N))]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    let s := (range (2*N)).filter fun t => i ≤ t ∧ t-i < N
    have heq : (∑ j ∈ range N, a j * D^j * (a i * D^i)) =
        ∑ t ∈ s, a i * a (t-i) * D^t := by
      refine sum_bij (fun j _ => i+j) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [s, mem_filter, mem_range] at *
        omega
      · intro j _ l _ hij
        omega
      · intro t ht
        simp only [s, mem_filter, mem_range] at ht
        exact ⟨t-i, mem_range.mpr ht.2.2, by omega⟩
      · intro j _
        rw [Nat.add_sub_cancel_left, pow_add]
        ring
    rw [heq]
    simp only [s, sum_filter, ite_mul, zero_mul]
  have hbound (j : ℕ) (_hj : j < 2*N) : c j < D := by
    apply lt_of_le_of_lt _ hN
    calc
      _ ≤ ∑ _i ∈ range N, (1:ℕ) := by
        apply sum_le_sum
        intro i _
        split
        · exact Nat.mul_le_mul (ha i) (ha (j-i))
        · decide
      _ = _ := by simp
  rw [heval, extract_digit (by omega : 1 < D) n _ c hbound (by omega)]
  have hs : (range N).filter (fun i => i ≤ n ∧ n-i < N) = range (n+1) := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  unfold c
  rw [← sum_filter, hs]

lemma pairs_of_check (D lo n : ℕ) (a : ℕ → ℕ) (hd : 2^(n+1) < D) (ha : ∀ i, a i ≤ 1)
    (h : let code := Nat.rec (motive := fun _ => ℕ → ℕ) a
           (fun j f i => f i + D^(2^j)*f (i+2^j)) (n+1) 0
         Nat.rec (motive := fun _ => ℕ → Bool) (fun x => decide (lo ≤ x))
           (fun j f x => f (x % D^(2^j)) && f (x / D^(2^j))) n
           (code^2 / D^(2^n) % D^(2^n)) = true)
    (t : ℕ) (hl : 2^n ≤ t) (hu : t < 2^(n+1)) :
    lo ≤ ∑ i ∈ range (t+1), a i * a (t-i) := by
  have hd' : 1 < D := lt_of_le_of_lt (Nat.one_le_pow _ _ (by decide)) hd
  have hi : t-2^n < 2^n := by rw [pow_succ] at hu; omega
  rw [pack_eval D a (n+1) 0] at h
  simp only [zero_add] at h
  have ht := check_digits D lo n _ hd' (Nat.mod_lt _ (by positivity)) h (t-2^n) hi
  rwa [mod_digit hi, Nat.div_div_eq_div_mul, ← pow_add,
    Nat.add_sub_of_le hl, square_digit a _ _ _ hd hu ha] at ht

lemma weighted_pairs (a : ℕ → ℕ) (lo t : ℕ)
    (ha : ∀ i, a i ≤ 1)
    (hp : ∀ i, i ≤ t → a i ≠ 0 → (4*i+1).Prime ∧ 14 ≤ (4*i+1).log2)
    (hlo : lo ≤ ∑ i ∈ range (t+1), a i * a (t-i)) :
    let e := 4*t+2
    196*lo ≤ ∑ r ∈ (range (e+1)).filter (fun r => r.Prime ∧ r % 4 = 1 ∧ (e-r).Prime),
      r.log2 * (e-r).log2 := by
  intro e
  let S := (range (t+1)).filter (fun i => a i ≠ 0 ∧ a (t-i) ≠ 0)
  have hlo' : lo ≤ ∑ i ∈ S, a i * a (t-i) := by
    rw [show (∑ i ∈ S, a i * a (t-i)) = ∑ i ∈ range (t+1), a i * a (t-i) from by
      apply sum_subset (filter_subset _ _)
      intro i hi hn
      simp only [mem_filter, hi, true_and, not_and, ne_eq, not_not] at hn
      by_cases h : a i = 0
      · simp [h]
      · simp [hn h]]
    exact hlo
  apply le_trans (Nat.mul_le_mul_left _ hlo')
  rw [mul_sum]
  let T := S.image (fun i => 4*i+1)
  calc
    _ ≤ ∑ r ∈ T, r.log2 * (e-r).log2 := by
      unfold T
      rw [sum_image (by intro i _ j _ h; change 4*i+1 = 4*j+1 at h; omega)]
      apply sum_le_sum
      intro i hi
      obtain ⟨hi, h1, h2⟩ := mem_filter.mp hi
      have hit : i ≤ t := Nat.le_of_lt_succ (mem_range.mp hi)
      have eq : e-(4*i+1) = 4*(t-i)+1 := by unfold e; omega
      rw [eq]
      have hmul : a i * a (t-i) ≤ 1 := Nat.mul_le_mul (ha i) (ha _)
      apply le_trans (Nat.mul_le_mul_left 196 hmul)
      change 14*14 ≤ _
      exact Nat.mul_le_mul (hp i hit h1).2 (hp _ (Nat.sub_le _ _) h2).2
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
      intro r hr
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hr
      obtain ⟨hi, h1, h2⟩ := mem_filter.mp hi
      have hit : i ≤ t := Nat.le_of_lt_succ (mem_range.mp hi)
      have eq : e-(4*i+1) = 4*(t-i)+1 := by unfold e; omega
      exact mem_filter.mpr ⟨mem_range.mpr (by unfold e; omega), (hp i hit h1).1, by omega,
        eq.symm ▸ (hp _ (Nat.sub_le t i) h2).1⟩

/-- A tested digit counts ordered pairs with each prime at least 2^14.
The wheel must be divisible by every possible nontrivial small factor. -/
lemma checked_shell (n D lo W K : ℕ) (hd : 2^(n+1) < D)
    (hlo : 4*2^n ≤ 2*(196*lo)) (hs : 8*2^n ≤ K^2)
    (hw : ∀ d : Fin K, 0 < d.val → d.val ∣ W)
    (h : let a := fun i : ℕ => 1 / (Nat.gcd (4*i+1) W + 4096 / (i+1))
         let code := Nat.rec (motive := fun _ => ℕ → ℕ) a
           (fun j f i => f i + D^(2^j)*f (i+2^j)) (n+1) 0
         Nat.rec (motive := fun _ => ℕ → Bool) (fun x => decide (lo ≤ x))
           (fun j f x => f (x % D^(2^j)) && f (x / D^(2^j))) n
           (code^2 / D^(2^n) % D^(2^n)) = true)
    (e : ℕ) (hl : 4*2^n ≤ e) (hu : e < 8*2^n) (hm : e % 4 = 2) :
    4*2^n ≤ 2*(∑ r ∈ (range (e+1)).filter (fun r => r.Prime ∧ r % 4 = 1 ∧ (e-r).Prime),
      r.log2 * (e-r).log2) := by
  let a := fun i : ℕ => 1 / (Nat.gcd (4*i+1) W + 4096 / (i+1))
  have ha : ∀ i, a i ≤ 1 := by intro i; exact Nat.div_le_self _ _
  let t := e/4
  have he : 4*t+2 = e := by unfold t; omega
  have hp : ∀ i, i ≤ t → a i ≠ 0 → (4*i+1).Prime ∧ 14 ≤ (4*i+1).log2 := by
    intro i hi hne
    have hgood : 4096 ≤ i ∧ Nat.gcd (4*i+1) W = 1 := by
      have hg : 0 < Nat.gcd (4*i+1) W := Nat.gcd_pos_of_pos_left _ (by omega)
      have hle : Nat.gcd (4*i+1) W + 4096 / (i+1) ≤ 1 :=
        Nat.le_of_not_gt (fun h => hne (Nat.div_eq_of_lt h))
      have hdiv : 0 ≤ 4096 / (i+1) := Nat.zero_le _
      have hlt : 4096 < i+1 := (Nat.div_lt_iff_lt_mul (by omega : 0 < i+1)).mp
        (show 4096 / (i+1) < 1 by omega) |>.trans_le (by omega)
      omega
    constructor
    · apply Nat.prime_def_le_sqrt.mpr
      refine ⟨by omega, fun m h2 hm' hdvd => ?_⟩
      have hsqrt : (4*i+1).sqrt < K := Nat.sqrt_lt.mpr (by rw [← sq]; omega)
      have : m = 1 := Nat.eq_one_of_dvd_coprimes (show (4*i+1).Coprime W from hgood.2)
        hdvd (hw ⟨m, by omega⟩ (show 0 < m by omega))
      omega
    · exact (Nat.le_log2 (by omega)).mpr (by omega)
  have hcount := pairs_of_check D lo n a hd ha h t (by omega) (by rw [pow_succ]; omega)
  have hwgt := weighted_pairs a lo t ha hp hcount
  dsimp only at hwgt
  rw [he] at hwgt
  exact hlo.trans (Nat.mul_le_mul_left 2 hwgt)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem full_weight_18 (e : ℕ) (hl : 2^18 ≤ e) (hu : e < 2*2^18) (hm : e % 4 = 2) :
    2^18 ≤ 2*(∑ r ∈ (range (e+1)).filter (fun r => r.Prime ∧ r % 4 = 1 ∧ (e-r).Prime),
      r.log2 * (e-r).log2) := by
  exact checked_shell 16 262144 669
    1339025580487488400628371874750212003481946172485388265762202772716928373275878997237571909715322656366872336142398229974721617691127058633833416998833423625681334928166428093462246753064255331087309188329874428925109059210313845525455321886929348500728485687333901791479507738245398934429797898106561465305280000
    725 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) e hl hu hm

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem full_weight_19 (e : ℕ) (hl : 2^19 ≤ e) (hu : e < 2*2^19) (hm : e % 4 = 2) :
    2^19 ≤ 2*(∑ r ∈ (range (e+1)).filter (fun r => r.Prime ∧ r % 4 = 1 ∧ (e-r).Prime),
      r.log2 * (e-r).log2) := by
  exact checked_shell 17 524288 1338
    7580903090683445352377768759814214110641419250628571125412180319849149525388285691244840889412842190714657029445452550843511012372303400266265882476367291194600696876416243191521584529737974727209031624214028323361847170976495704318693338815602700415727504277071877397497063083700568576111189838246123735757845642851268417323402690997825103114677223106642151284641920090417465131869897386008931792841181410706392968052396422445537614139284160000
    1024 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) e hl hu hm

/-- Lower bound from the large Fourier coefficients of the log-weighted primes.
We truncate at 3B/2 so cyclic convolution modulo 2B is exact on the shell. -/
def H1 : Prop :=
  ∀ k : ℕ, 20 ≤ k →
    let B : ℕ := 2^k
    let f : ZMod (2*B) → ℂ := fun x =>
      if 2*x.val < 3*B ∧ x.val.Prime ∧ x.val % 4 = 1 then x.val.log2 else 0
    let F := ZMod.dft f
    let G := fun j => if (B : ℝ) ≤ 3*(k+1 : ℝ)*‖F j‖ then F j ^ 2 else 0
    ∀ e : ℕ, B ≤ e → e < 2*B → e % 4 = 2 →
      (B : ℝ) ≤ (ZMod.dft.symm G (e : ZMod (2*B))).re

/-- A fourth moment on just the intermediate band, with both cutoffs explicit. -/
def H2 : Prop :=
  ∀ k : ℕ, 20 ≤ k →
    let B : ℕ := 2^k
    let f : ZMod (2*B) → ℂ := fun x =>
      if 2*x.val < 3*B ∧ x.val.Prime ∧ x.val % 4 = 1 then x.val.log2 else 0
    let F := ZMod.dft f
    64*(k+1 : ℝ) * (∑ j, if 3*(k+1 : ℝ)*‖F j‖ < B ∧ (B : ℝ) ≤ 16*(k+1 : ℝ)*‖F j‖
      then ‖F j‖^4 else 0) ≤ (↑(2*B : ℕ) : ℝ) * (B : ℝ)^3

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/oeis-a397047.R1.H1.lean#L485-L494 (via LTS Wiki)
lemma dft_bilinear_symmetry {N : ℕ} [NeZero N] (f g : ZMod N → ℂ) :
    (∑ k, ZMod.dft f k * g k) = ∑ j, f j * ZMod.dft g j := by
  simp only [ZMod.dft_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  rw [mul_comm k j]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/oeis-a397047.R1.H1.lean#L497-L502 (via LTS Wiki)
lemma dft_conj {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (fun j => conj (f j)) k = conj (ZMod.dft f (-k)) := by
  simp only [ZMod.dft_apply, smul_eq_mul, map_sum, map_mul, mul_neg, neg_neg]
  apply Finset.sum_congr rfl
  intro j hj
  rw [AddChar.map_neg_eq_conj]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/oeis-a397047.R1.H1.lean#L505-L515 (via LTS Wiki)
lemma dft_parseval_complex {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    (∑ k, ZMod.dft f k * conj (ZMod.dft f k)) =
      (N : ℂ) * ∑ j, f j * conj (f j) := by
  rw [dft_bilinear_symmetry]
  simp_rw [dft_conj]
  rw [ZMod.dft_dft]
  simp only [neg_neg, smul_eq_mul, map_mul, map_natCast]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/oeis-a397047.R1.H1.lean#L518-L525 (via LTS Wiki)
lemma dft_parseval {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    (∑ k, ‖ZMod.dft f k‖ ^ 2) = (N : ℝ) * ∑ j, ‖f j‖ ^ 2 := by
  have h := dft_parseval_complex f
  simp only [Complex.mul_conj] at h
  have hreal := congrArg Complex.re h
  simpa only [Complex.re_sum, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, Complex.ofReal_re, zero_mul, sub_zero,
    Complex.normSq_eq_norm_sq] using hreal

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/mo-77463.lean#L9-L25 (via LTS Wiki)
lemma conv_dft {n : ℕ} [NeZero n] (f g : ZMod n → ℂ) (u : ZMod n) :
    ZMod.dft (fun t => ∑ x : ZMod n, f x * g (t - x)) u =
      ZMod.dft f u * ZMod.dft g u := by
  simp only [ZMod.dft_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  symm
  refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun y => ?_
  change (ZMod.stdAddChar (-(x * u)) * f x) *
      (ZMod.stdAddChar (-(y * u)) * g y) =
    ZMod.stdAddChar (-((x + y) * u)) * (f x * g (x + y - x))
  rw [add_mul, neg_add, AddChar.map_add_eq_mul]
  have h : x + y - x = y := by abel
  rw [h]
  ring

lemma sum_nat_reps {N : ℕ} [NeZero N] {A : Type*} [AddCommMonoid A]
    (g : ZMod N → A) :
    ∑ x, g x = ∑ i ∈ range N, g (i : ZMod N) := by
  refine sum_bij (fun x _ => x.val) (fun x _ => mem_range.mpr x.val_lt)
    (fun _ _ _ _ h => ZMod.val_injective N h) ?_ ?_
  · intro i hi
    exact ⟨i, mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hi)⟩
  · intro x _
    rw [ZMod.natCast_zmod_val]

lemma sum_log2_primes (n : ℕ) :
    (∑ p ∈ (range (n+1)).filter Nat.Prime, p.log2) ≤ 2*n := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
  rw [← prod_pow_eq_pow_sum, pow_mul]
  refine le_trans ?_ (primorial_le_four_pow n)
  unfold primorial
  exact prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp =>
    Nat.log2_self_le (mem_filter.mp hp).2.ne_zero

lemma prime_energy {B k : ℕ} [NeZero (2*B)] (hB : B = 2^k)
    (f : ZMod (2*B) → ℂ)
    (hf : ∀ x, f x = if 2*x.val < 3*B ∧ x.val.Prime ∧ x.val % 4 = 1 then
      (x.val.log2 : ℂ) else 0) :
    (∑ x, ‖f x‖^2) ≤ 4 * (B : ℝ) * (k+1 : ℝ) := by
  rw [sum_nat_reps]
  have hlog := sum_log2_primes (2*B)
  rw [sum_filter] at hlog
  let a := fun i : ℕ => if i.Prime then i.log2 else 0
  have hsum : (∑ i ∈ range (2*B), a i) ≤ 2*(2*B) :=
    le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ _))
      (fun _ _ _ => Nat.zero_le _)) hlog
  calc
    _ ≤ ∑ i ∈ range (2*B), (a i : ℝ) * (k+1 : ℝ) := by
      apply sum_le_sum
      intro i hi
      have hil := mem_range.mp hi
      rw [hf, ZMod.val_natCast_of_lt hil]
      split_ifs with h
      · have hi' : i.log2 ≤ k+1 := by
          apply le_of_lt
          apply (Nat.log2_lt h.2.1.ne_zero).mpr
          rwa [pow_succ', ← hB]
        simp only [a, if_pos h.2.1, Complex.norm_natCast, sq]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hi') (by positivity)
      · simp only [norm_zero, sq, mul_zero]
        positivity
    _ = (↑(∑ i ∈ range (2*B), a i) : ℝ) * (k+1 : ℝ) := by rw [Nat.cast_sum, sum_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (show ∑ i ∈ range (2*B), a i ≤ 4*B by omega)

/-- Cost of discarding a coefficient. For the smallest ones the quadratic
bound is enough. Only those between the two cutoffs need a fourth moment. -/
lemma split_cost (b L : ℝ) (z : ℂ) (hL : 0 < L) (_hb : 0 ≤ b) :
    256*L^2 * ‖z^2 - (if b ≤ 3*L*‖z‖ then z^2 else 0)‖^2 ≤
      256*L^2 * (if 3*L*‖z‖ < b ∧ b ≤ 16*L*‖z‖ then ‖z‖^4 else 0) +
        b^2 * ‖z‖^2 := by
  by_cases h : b ≤ 3*L*‖z‖
  · rw [if_pos h, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    split <;> positivity
  rw [if_neg h, sub_zero, norm_pow, ← pow_mul]
  by_cases m : b ≤ 16*L*‖z‖
  · rw [if_pos ⟨lt_of_not_ge h, m⟩]
    exact le_add_of_nonneg_right (by positivity)
  rw [if_neg (fun t => m t.2), mul_zero, zero_add]
  calc
    _ = (16*L*‖z‖)^2 * ‖z‖^2 := by ring
    _ ≤ _ := by gcongr; exact (lt_of_not_ge m).le

lemma residual_bound {N : ℕ} [NeZero N] (b L : ℝ) (hb : 0 ≤ b) (hL : 0 < L)
    (f : ZMod N → ℂ) (hen : ∑ x, ‖f x‖^2 ≤ 4*b*L)
    (hmid : 64*L * (∑ j, if 3*L*‖ZMod.dft f j‖ < b ∧ b ≤ 16*L*‖ZMod.dft f j‖
      then ‖ZMod.dft f j‖^4 else 0) ≤ (N : ℝ)*b^3) :
    let G := fun j => if b ≤ 3*L*‖ZMod.dft f j‖ then ZMod.dft f j ^ 2 else 0
    let c := fun t => ∑ x : ZMod N, f x * f (t-x)
    32*L * (∑ t, ‖(c - ZMod.dft.symm G) t‖^2) ≤ b^3 := by
  intro G c
  let r := c - ZMod.dft.symm G
  let F := ZMod.dft f
  let M := fun j => if 3*L*‖F j‖ < b ∧ b ≤ 16*L*‖F j‖ then ‖F j‖^4 else 0
  have bound : 256*L^2 * (∑ j, ‖ZMod.dft r j‖^2) ≤
      256*L^2 * (∑ j, M j) + b^2 * (∑ j, ‖ZMod.dft f j‖^2) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    have h : ZMod.dft r j = (F j)^2 - G j := by
      unfold r c
      rw [map_sub, LinearEquiv.apply_symm_apply, Pi.sub_apply, conv_dft, sq]
    rw [h]
    exact split_cost b L (F j) hL hb
  rw [dft_parseval, dft_parseval] at bound
  change 64*L * (∑ j, M j) ≤ (N : ℝ)*b^3 at hmid
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  apply le_of_mul_le_mul_left _ (show 0 < 8*L*(N : ℝ) by positivity)
  calc
    _ = 256*L^2 * ((N : ℝ) * ∑ j, ‖r j‖^2) := by unfold r; ring
    _ ≤ _ := bound
    _ = 4*L * (64*L * ∑ j, M j) + b^2 * ((N : ℝ) * ∑ j, ‖f j‖^2) := by ring
    _ ≤ 4*L * ((N : ℝ)*b^3) + b^2 * ((N : ℝ) * (4*b*L)) := by gcongr
    _ = _ := by ring

/-- The support cutoff prevents wraparound. A discarded prime can only
decrease the convolution, so just the upper comparison is needed. -/
lemma shell_convolution {B e : ℕ} [NeZero (2*B)] (hl : B ≤ e) (hu : e < 2*B)
    (f : ZMod (2*B) → ℂ)
    (hf : ∀ x, f x = if 2*x.val < 3*B ∧ x.val.Prime ∧ x.val % 4 = 1 then
      (x.val.log2 : ℂ) else 0) :
    (∑ x : ZMod (2*B), f x * f (↑e - x)).re ≤
      ((∑ r ∈ (range (e+1)).filter (fun r => r.Prime ∧ r % 4 = 1 ∧ (e-r).Prime),
        r.log2 * (e-r).log2 : ℕ) : ℝ) := by
  let a := fun r : ℕ => if r.Prime ∧ r % 4 = 1 ∧ (e-r).Prime then
    r.log2 * (e-r).log2 else 0
  rw [sum_nat_reps, Complex.re_sum, sum_filter]
  have hs : (∑ i ∈ range (e+1), a i) = ∑ i ∈ range (2*B), a i := by
    apply sum_subset (range_mono hu)
    intro i _ hn
    have : e-i = 0 := by simp only [mem_range] at hn; omega
    simp [a, this]
  rw [hs, Nat.cast_sum]
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  let y : ZMod (2*B) := ↑e - ↑i
  change (f i * f y).re ≤ (a i : ℝ)
  rw [hf, hf, ZMod.val_natCast_of_lt hi']
  split_ifs with h h'
  · have heq : i + y.val = e := by
      have hc : ((i+y.val : ℕ) : ZMod (2*B)) = ↑e := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
        unfold y
        abel
      have he := congrArg ZMod.val hc
      rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hu] at he
      by_cases hlt : i + y.val < 2*B
      · rwa [Nat.mod_eq_of_lt hlt] at he
      rw [Nat.mod_eq_sub_mod (by omega : 2*B ≤ i+y.val),
        Nat.mod_eq_of_lt (by omega : i+y.val-2*B < 2*B)] at he
      omega
    have hy : e-i = y.val := by omega
    simp [a, hy, h.2.1, h.2.2, h'.2.1]
  · rw [mul_zero, Complex.zero_re]
    positivity
  · rw [zero_mul, Complex.zero_re]
    positivity
  · rw [zero_mul, Complex.zero_re]
    positivity

lemma shortfall_le {b w : ℕ} {c m : ℂ} (hc : c.re ≤ w) (hm : (b : ℝ) ≤ m.re) :
    ((↑(b - 2*w) : ℝ))^2 ≤ ‖c - m‖^2 := by
  apply pow_le_pow_left₀ (by positivity)
  rcases le_total (2*w) b with h | h
  · rw [Nat.cast_sub h, Nat.cast_mul, Nat.cast_ofNat, norm_sub_rev]
    apply le_trans _ (Complex.re_le_norm _)
    rw [Complex.sub_re]
    linarith [Nat.cast_nonneg (α := ℝ) w]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
    exact norm_nonneg _

lemma sum_on_shell {B : ℕ} [NeZero (2*B)] (g : ZMod (2*B) → ℂ) :
    (∑ e ∈ (Ico B (2*B)).filter (fun n => n % 4 = 2), ‖g (e : ZMod (2*B))‖^2) ≤
      ∑ x, ‖g x‖^2 := by
  rw [sum_nat_reps]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
  intro e he
  exact mem_range.mpr (mem_Ico.mp (mem_filter.mp he).1).2

theorem main : H1 → H2 → OMA.R_oeis_a002145_R2_H2_R2.H2 := by
  intro large middle
  unfold OMA.R_oeis_a002145_R2_H2_R2.H2
  intro weight k hk B
  by_cases small : k < 20
  · have hz : ∀ e ∈ (Ico B (2*B)).filter (fun e => e % 4 = 2), B ≤ 2 * weight e := by
      intro e he
      obtain ⟨he, hm⟩ := mem_filter.mp he
      obtain ⟨hl, hu⟩ := mem_Ico.mp he
      dsimp only [B] at hl hu ⊢
      interval_cases k
      · exact full_weight_18 e hl hu hm
      · exact full_weight_19 e hl hu hm
    rw [sum_eq_zero (fun e he => by rw [Nat.sub_eq_zero_of_le (hz e he), zero_pow (by decide : 2 ≠ 0)]),
      Nat.mul_zero]
    exact Nat.zero_le _
  have hk' := Nat.le_of_not_lt small
  let f : ZMod (2*B) → ℂ := fun x =>
    if 2*x.val < 3*B ∧ x.val.Prime ∧ x.val % 4 = 1 then x.val.log2 else 0
  let G := fun j => if (B : ℝ) ≤ 3*(k+1 : ℝ)*‖ZMod.dft f j‖ then ZMod.dft f j ^ 2 else 0
  let c := fun t => ∑ x : ZMod (2*B), f x * f (t-x)
  let r := c - ZMod.dft.symm G
  let S := (Ico B (2*B)).filter (fun e => e % 4 = 2)
  have h : 32*(k+1 : ℝ) * (∑ x, ‖r x‖^2) ≤ (B : ℝ)^3 :=
    residual_bound (B : ℝ) (k+1 : ℝ) (by positivity) (by positivity) f
      (prime_energy (B := B) (k := k) rfl f (fun _ => rfl)) (middle k hk')
  have hsum : (∑ e ∈ S, ((↑(B - 2 * weight e) : ℝ))^2) ≤ ∑ x, ‖r x‖^2 := by
    apply le_trans _ (sum_on_shell r)
    apply sum_le_sum
    intro e he
    obtain ⟨he, hm⟩ := mem_filter.mp he
    obtain ⟨hl, hu⟩ := mem_Ico.mp he
    exact shortfall_le (shell_convolution hl hu f (fun _ => rfl)) (large k hk' e hl hu hm)
  have ht := le_trans (mul_le_mul_of_nonneg_left hsum
    (show 0 ≤ 32*(k+1 : ℝ) by positivity)) h
  exact_mod_cast ht

end OMA.R_oeis_a002145_R2_H2_R2_H2_R1
