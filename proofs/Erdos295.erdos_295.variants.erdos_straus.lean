import FormalConjectures.ErdosProblems.«295»
import Mathlib

/-!
Erdős–Straus bounds for `k N`, proved directly (no intermediate `H1`/`H2` statements).
Reused from the incumbent (reduction by @mrmario2202, project PR 3069; upper-bound construction
adapted from Steven Enamakel, @senamakel, project PR 1451): the split into a lower bound for any
representation and an explicit representation for the upper bound, the denominator bound
`N + i ≤ n i` by induction, the factorial divisor representation `rp`/`ky`, the harmonic block
`hb` chosen with `Nat.find`, the common-denominator remainder `cr`, the Chebyshev bound `fb`, and
the final assembly with `orderEmbOfFin`.
New here: both logarithmic comparisons use Mathlib's sum/integral comparison
(`AntitoneOn.sum_le_integral`, `AntitoneOn.integral_le_sum_Ico`) with `integral_inv_of_pos`,
`log n!` is bounded with Stirling's `le_log_factorial_stirling`, everything is over `ℝ`,
and the glue with `sInf` is done inline.
-/

open Filter Finset Real

lemma rp (n : ℕ) : ∀ x ≤ (n + 1).factorial, ∃ S : Finset ℕ, S.card ≤ n + 1 ∧
    (∀ d ∈ S, 0 < d ∧ d ∣ (n + 1).factorial) ∧ ∑ d ∈ S, d = x := by
  induction n with
  | zero =>
    intro x hx
    simp only [zero_add, Nat.factorial_one] at hx
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx with rfl | rfl
    · exact ⟨∅, by simp, by simp, by simp⟩
    · exact ⟨{1}, by simp, by simp, by simp⟩
  | succ n ih =>
    intro x hx
    have hfac : (n + 2).factorial = (n + 2) * (n + 1).factorial := Nat.factorial_succ (n + 1)
    obtain ⟨S, hcard, hS, hsum⟩ := ih (x / (n + 2)) (Nat.div_le_of_le_mul (by rw [← hfac]; exact hx))
    have hinj : Function.Injective (fun d : ℕ => d * (n + 2)) := fun u v h => by simpa using h
    set T := S.image (fun d : ℕ => d * (n + 2)) with hT
    have hTcard : T.card = S.card := card_image_of_injective _ hinj
    have hTmem : ∀ e ∈ T, 0 < e ∧ e ∣ (n + 1 + 1).factorial ∧ n + 2 ≤ e := by
      intro e he
      obtain ⟨d, hd, rfl⟩ := mem_image.mp he
      obtain ⟨hd0, hdd⟩ := hS d hd
      refine ⟨by positivity, ?_, by nlinarith⟩
      rw [show n + 1 + 1 = n + 2 from rfl, hfac, mul_comm d]
      exact Nat.mul_dvd_mul_left _ hdd
    have hTsum : ∑ e ∈ T, e = (x / (n + 2)) * (n + 2) := by
      rw [hT, sum_image (fun u _ v _ h => hinj h), ← sum_mul, hsum]
    have hdm := Nat.div_add_mod x (n + 2)
    have hr : x % (n + 2) < n + 2 := Nat.mod_lt _ (by omega)
    by_cases h0 : x % (n + 2) = 0
    · refine ⟨T, by omega, fun e he => ⟨(hTmem e he).1, (hTmem e he).2.1⟩, ?_⟩
      rw [hTsum]; rw [h0] at hdm; linarith
    · have hnot : x % (n + 2) ∉ T := fun h => by have := (hTmem _ h).2.2; omega
      refine ⟨insert (x % (n + 2)) T, ?_, ?_, ?_⟩
      · rw [card_insert_of_notMem hnot]; omega
      · intro e he
        rcases mem_insert.mp he with rfl | he
        · exact ⟨Nat.pos_of_ne_zero h0, Nat.dvd_factorial (Nat.pos_of_ne_zero h0) (by omega)⟩
        · exact ⟨(hTmem e he).1, (hTmem e he).2.1⟩
      · rw [sum_insert hnot, hTsum]; linarith

lemma ky {a b m : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ (m + 1).factorial) :
    ∃ S : Finset ℕ, S.card ≤ 2 * (m + 1) ∧ (∀ d ∈ S, 1 < d) ∧
      (a / b : ℝ) = ∑ d ∈ S, (d : ℝ)⁻¹ := by
  set M := (m + 1).factorial with hM
  have hMpos : 0 < M := Nat.factorial_pos _
  have hbpos : 0 < b := by omega
  set q := a * M / b with hqdef
  set r := a * M % b with hrdef
  have hdm : b * q + r = a * M := Nat.div_add_mod (a * M) b
  have hr : r < b := Nat.mod_lt _ hbpos
  have hqM : q < M := by
    rw [hqdef, Nat.div_lt_iff_lt_mul hbpos, mul_comm M b]
    exact Nat.mul_lt_mul_of_pos_right hab hMpos
  obtain ⟨S1, hc1, hS1, hs1⟩ := rp m q hqM.le
  obtain ⟨S2, hc2, hS2, hs2⟩ := rp m r (by omega)
  replace hS1 : ∀ d ∈ S1, 0 < d ∧ d ∣ M := hS1
  replace hS2 : ∀ d ∈ S2, 0 < d ∧ d ∣ M := hS2
  have hle1 : ∀ d ∈ S1, d ≤ q := fun d hd => by rw [← hs1]; exact single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hd
  have hle2 : ∀ e ∈ S2, e ≤ r := fun e he => by rw [← hs2]; exact single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) he
  set T1 := S1.image (fun d => M / d) with hT1
  set T2 := S2.image (fun e => b * M / e) with hT2
  have hinj1 : Set.InjOn (fun d => M / d) S1 := by
    intro u hu v hv h
    simp only at h
    rw [← Nat.div_div_self (hS1 u hu).2 hMpos.ne', h, Nat.div_div_self (hS1 v hv).2 hMpos.ne']
  have hinj2 : Set.InjOn (fun e => b * M / e) S2 := by
    intro u hu v hv h
    simp only at h
    have hbM : b * M ≠ 0 := by positivity
    rw [← Nat.div_div_self (Dvd.dvd.mul_left (hS2 u hu).2 b) hbM, h,
      Nat.div_div_self (Dvd.dvd.mul_left (hS2 v hv).2 b) hbM]
  have hT1mem : ∀ y ∈ T1, 1 < y ∧ y ≤ M := by
    intro y hy
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hy
    obtain ⟨hd0, k, hk⟩ := hS1 d hd
    have hdq := hle1 d hd
    refine ⟨?_, Nat.div_le_self _ _⟩
    rw [hk, Nat.mul_div_cancel_left _ hd0]
    by_contra! h
    interval_cases k <;> simp at hk <;> omega
  have hT2mem : ∀ y ∈ T2, M < y := by
    intro y hy
    obtain ⟨e, he, rfl⟩ := mem_image.mp hy
    obtain ⟨he0, k, hk⟩ := hS2 e he
    have her := hle2 e he
    have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; omega)
    rw [hk, show b * (e * k) = e * (b * k) by ring, Nat.mul_div_cancel_left _ he0]
    nlinarith
  have hdisj : Disjoint T1 T2 :=
    disjoint_left.2 fun y h1 h2 => by have := (hT1mem y h1).2; have := hT2mem y h2; omega
  refine ⟨T1 ∪ T2, ?_, fun y hy => ?_, ?_⟩
  · have := card_union_le T1 T2
    have h1 : T1.card ≤ S1.card := card_image_le
    have h2 : T2.card ≤ S2.card := card_image_le
    omega
  · rcases mem_union.mp hy with h | h
    · exact (hT1mem y h).1
    · have := hT2mem y h; omega
  · rw [sum_union hdisj, hT1, hT2, sum_image hinj1, sum_image hinj2]
    have e1 : ∑ d ∈ S1, (((M / d : ℕ) : ℝ))⁻¹ = (q : ℝ) / M := by
      rw [← hs1]
      push_cast
      rw [sum_div]
      refine sum_congr rfl fun d hd => ?_
      rw [Nat.cast_div (hS1 d hd).2 (by exact_mod_cast (hS1 d hd).1.ne'), inv_div]
    have e2 : ∑ e ∈ S2, (((b * M / e : ℕ) : ℝ))⁻¹ = (r : ℝ) / (b * M) := by
      rw [← hs2]
      push_cast
      rw [sum_div]
      refine sum_congr rfl fun e he => ?_
      rw [Nat.cast_div (Dvd.dvd.mul_left (hS2 e he).2 b)
        (by exact_mod_cast (hS2 e he).1.ne'), inv_div]
      push_cast
      rfl
    rw [e1, e2]
    have hdmQ : (b : ℝ) * q + r = a * M := by exact_mod_cast hdm
    have hbQ : (b : ℝ) ≠ 0 := by exact_mod_cast hbpos.ne'
    have hMQ : (M : ℝ) ≠ 0 := by exact_mod_cast hMpos.ne'
    field_simp
    linear_combination (-1 : ℝ) * hdmQ

lemma hb (N : ℕ) (hN : 2 ≤ N) :
    ∃ B : ℕ, N < B ∧ (B : ℝ) ≤ exp 1 * N ∧
      (∑ i ∈ Ico N B, (i : ℝ)⁻¹) < 1 ∧
      1 ≤ (∑ i ∈ Ico N B, (i : ℝ)⁻¹) + (B : ℝ)⁻¹ := by
  classical
  let K := ⌈exp 1 * N⌉₊
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have heK : exp 1 * N ≤ (K : ℝ) := Nat.le_ceil _
  have hNK' : (N : ℝ) ≤ K := by nlinarith [one_le_exp zero_le_one]
  have hNK : N ≤ K := by exact_mod_cast hNK'
  have hK : 1 ≤ ∑ i ∈ Ico N K, (i : ℝ)⁻¹ :=
    ((le_log_iff_exp_le (by positivity)).2 ((le_div_iff₀ hNr).2 heK)).trans
      ((integral_inv_of_pos hNr (by linarith)).symm.trans_le
        (AntitoneOn.integral_le_sum_Ico hNK (f := (·⁻¹))
          fun x hx y _ h => inv_anti₀ (by linarith [hx.1]) h))
  let P := fun j : ℕ => (1 : ℝ) ≤ ∑ i ∈ Ico N j, (i : ℝ)⁻¹
  have hex : ∃ j, P j := ⟨K, hK⟩
  let J := Nat.find hex
  have hJ : P J := Nat.find_spec hex
  have hJK : J ≤ K := Nat.find_min' hex hK
  have hNJ : N < J := by
    by_contra! h
    norm_num [P, Ico_eq_empty_of_le h] at hJ
  let B := J - 1
  have hBJ : B+1=J := by dsimp [B]; omega
  have hNB : N ≤ B := by omega
  have hB := Nat.find_min hex (show B < J by omega)
  change ¬ (1 : ℝ) ≤ ∑ i ∈ Ico N B, (i : ℝ)⁻¹ at hB
  change (1 : ℝ) ≤ ∑ i ∈ Ico N J, (i : ℝ)⁻¹ at hJ
  rw [← hBJ, sum_Ico_succ_top hNB] at hJ
  refine ⟨B, ?_, ?_, lt_of_not_ge hB, hJ⟩
  · by_contra! h
    have h' : B = N := by omega
    rw [h'] at hJ
    simp only [Ico_self, sum_empty, zero_add] at hJ
    have : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    exact (inv_lt_one_of_one_lt₀ this).not_ge hJ
  · have hBr : (B : ℝ) + 1 ≤ K := by exact_mod_cast (show B+1 ≤ K by omega)
    have hx : (K : ℝ) < exp 1 * N + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith

lemma fb : ∀ᶠ N : ℕ in atTop,
    let m := ⌈100 * (N : ℝ) / log N⌉₊
    Nat.lcmUpto (4*N) ≤ (m+1).factorial ∧
    ((2 * (m + 1) : ℕ) : ℝ) ≤ 204 * (N : ℝ) / log N := by
  have hlim := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually_ge_atTop 6, eventually_ge_atTop 2] with N hL hN
  change 6 ≤ log N at hL
  let L := log N
  let x := 100 * (N : ℝ) / L
  let m := ⌈x⌉₊
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hLN : L ≤ N := by have := log_le_sub_one_of_pos hN0; dsimp [L]; linarith
  have hx0 : 0 < x := div_pos (by positivity) hL0
  have hxle : x ≤ (m : ℝ) := Nat.le_ceil x
  have hmlt : (m : ℝ) < x+1 := Nat.ceil_lt_add_one hx0.le
  have hlogL : log L ≤ L/2 := by
    have h := log_le_sub_one_of_pos (by positivity : 0 < L/2)
    rw [log_div hL0.ne' (by norm_num)] at h
    linarith [log_two_lt_d9]
  have hlogx : log x = log 100 + L - log L := by
    rw [show x = 100 * (N : ℝ) / L from rfl,
      log_div (by positivity) hL0.ne', log_mul (by norm_num) hN0.ne']
  have hmge : x ≤ ((m+1 : ℕ) : ℝ) := by push_cast; linarith
  have hmL : L / 3 ≤ log (m+1 : ℕ) - 1 := by
    have := log_le_log hx0 hmge
    have : 6 ≤ L := hL
    linarith [log_nonneg (show (1 : ℝ) ≤ 100 by norm_num)]
  have hfac := Stirling.le_log_factorial_stirling (Nat.add_one_ne_zero m)
  have := log_nonneg (by linarith [pi_gt_three] : (1 : ℝ) ≤ 2 * π)
  have hxmul : x*(L/3) = 100*(N : ℝ)/3 := by dsimp [x]; field_simp
  have hfact : 100*(N : ℝ)/3 ≤ log ((m+1).factorial) := by
    have := mul_le_mul hmge hmL (by positivity) (by positivity)
    nlinarith
  have hpsi := Chebyshev.psi_le_const_mul_self (x := ((4*N : ℕ) : ℝ)) (by positivity)
  rw [Chebyshev.psi_eq_log_lcmUpto] at hpsi
  have h4 : log 4 ≤ 3 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  push_cast at hpsi
  constructor
  · change Nat.lcmUpto (4*N) ≤ (m+1).factorial
    apply (Nat.cast_le (α := ℝ)).mp
    apply (log_le_log_iff (by exact_mod_cast Nat.lcmUpto_pos (4*N))
      (by exact_mod_cast Nat.factorial_pos (m+1))).mp
    nlinarith [mul_le_mul_of_nonneg_right h4 hN0.le]
  · change ((2 * (m + 1) : ℕ) : ℝ) ≤ 204 * N / L
    push_cast
    rw [le_div_iff₀ hL0]
    have hxm : x * L = 100 * (N : ℝ) := by dsimp [x]; field_simp
    nlinarith [mul_lt_mul_of_pos_right hmlt hL0]

lemma cr {N B : ℕ} (hN : 2 ≤ N) (hNB : N < B) (hmax : B ≤ 4*N)
    (hlo : (∑ i ∈ Ico N B, (i : ℝ)⁻¹) < 1) :
    ∃ a : ℕ, 0 < a ∧ a < Nat.lcmUpto (4*N) ∧
      (a / Nat.lcmUpto (4*N) : ℝ) = 1 - ∑ i ∈ Ico N B, (i : ℝ)⁻¹ := by
  let b := Nat.lcmUpto (4*N)
  let v := ∑ i ∈ Ico N B, b/i
  have hb0 : 0 < b := Nat.lcmUpto_pos _
  have hbq : 0 < (b : ℝ) := by exact_mod_cast hb0
  have hv : (v : ℝ) = (∑ i ∈ Ico N B, (i : ℝ)⁻¹) * b := by
    dsimp [v]
    push_cast
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hiN, hiB⟩ := mem_Ico.mp hi
    have hid : i ∣ b := dvd_lcm (f := id) (mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [Nat.cast_div hid (by exact_mod_cast (show i ≠ 0 by omega)), div_eq_mul_inv, mul_comm]
  have hvlt : v < b := by
    exact_mod_cast (show (v : ℝ) < b by rw [hv]; simpa using (mul_lt_mul_of_pos_right hlo hbq))
  have hvpos : 0 < v := by
    have hsum : 0 < ∑ i ∈ Ico N B, (i : ℝ)⁻¹ :=
      sum_pos' (fun i hi => by positivity) ⟨N, mem_Ico.mpr ⟨le_rfl, hNB⟩,
        inv_pos.mpr (by exact_mod_cast (show 0 < N by omega))⟩
    exact_mod_cast (show 0 < (v : ℝ) by rw [hv]; positivity)
  refine ⟨b-v, by omega, by omega, ?_⟩
  rw [Nat.cast_sub hvlt.le, div_eq_iff hbq.ne', hv]
  ring

lemma lw {N m : ℕ} (n : Fin m → ℕ) (hN : 2 ≤ N) (hn : ∀ i, N ≤ n i) (hmono : StrictMono n)
    (hsum : ∑ i, (1 / n i : ℝ) = 1) : (exp 1 - 1) * N - 2 < m := by
  have hd (i : Fin m) : N + i.val ≤ n i := by
    rcases i with ⟨i, hi⟩
    induction i with
    | zero => simpa using hn ⟨0, hi⟩
    | succ i ih =>
      have hprev := ih (Nat.lt_of_succ_lt hi)
      have hstep := hmono (show (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin m) < ⟨i + 1, hi⟩ from Nat.lt_succ_self i)
      change N + i ≤ _ at hprev
      change N + (i + 1) ≤ _
      omega
  have ha : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have h : 1 ≤ log ((N - 1 + m) / (N - 1)) := calc
    (1 : ℝ) = ∑ i, (1 / n i : ℝ) := hsum.symm
    _ ≤ ∑ i : Fin m, ((N : ℝ) - 1 + ↑(i.val + 1))⁻¹ := by
      gcongr with i
      have h0 : (0 : ℝ) ≤ i.val := i.val.cast_nonneg
      have h1 : (N : ℝ) + i.val ≤ n i := by exact_mod_cast hd i
      rw [one_div]
      exact inv_anti₀ (by push_cast; linarith) (by push_cast; linarith)
    _ = ∑ i ∈ range m, ((N : ℝ) - 1 + ↑(i + 1))⁻¹ :=
      Fin.sum_univ_eq_sum_range (fun i => ((N : ℝ) - 1 + ↑(i + 1))⁻¹) m
    _ ≤ _ := (AntitoneOn.sum_le_integral (f := (·⁻¹))
      fun x hx y _ h => inv_anti₀ (by linarith [hx.1]) h).trans_eq
        (integral_inv_of_pos (by linarith) (by linarith))
  rw [le_log_iff_exp_le (div_pos (by linarith) (by linarith)), le_div_iff₀ (by linarith)] at h
  linarith [exp_one_lt_d9]

theorem OMA.solution : type_of% @Erdos295.erdos_295.variants.erdos_straus := by
  refine ⟨2, two_pos, 204, by norm_num, ?_⟩
  filter_upwards [fb, eventually_ge_atTop 2] with N hfac hN
  obtain ⟨B, hNB, hB, hlo, hhi⟩ := hb N hN
  have : (0 : ℝ) ≤ N := N.cast_nonneg
  obtain ⟨a, ha, hab, hrem⟩ :=
    cr hN hNB (by exact_mod_cast (show (B : ℝ) ≤ 4 * N by nlinarith [exp_one_lt_d9])) hlo
  obtain ⟨T, hcard, hT, heq⟩ := ky ha hab hfac.1
  have hbig (i) (hi : i ∈ T) : B ≤ i := by
    have := single_le_sum (f := fun j : ℕ => (j : ℝ)⁻¹) (fun j _ => by positivity) hi
    exact_mod_cast (inv_le_inv₀ ((Nat.cast_pos (α := ℝ)).2 (zero_lt_one.trans (hT i hi)))
      ((Nat.cast_pos (α := ℝ)).2 (by omega))).1 (by linarith)
  have hd : Disjoint (Ico N B) T :=
    disjoint_left.2 fun i h h' => (mem_Ico.1 h).2.not_ge (hbig _ h')
  set S := Ico N B ∪ T with hS
  have hc : (S.card : ℝ) = B - N + T.card := by
    rw [hS, card_union_of_disjoint hd, Nat.card_Ico, Nat.cast_add, Nat.cast_sub hNB.le]
  have hs : ∑ i ∈ S, (i : ℝ)⁻¹ = 1 := by rw [hS, sum_union hd]; linarith
  rw [← S.map_orderEmbOfFin_univ rfl, sum_map] at hs
  have h1 : ∀ i, N ≤ S.orderEmbOfFin rfl i := fun i =>
    (mem_union.1 (S.orderEmbOfFin_mem rfl i)).elim (fun h => (mem_Ico.1 h).1)
      fun h => hNB.le.trans (hbig _ h)
  have h2 : ∑ i, (1 / S.orderEmbOfFin rfl i : ℝ) = 1 := by simpa using hs
  have hk : Erdos295.k N ≤ S.card := Nat.sInf_le ⟨_, h1, (S.orderEmbOfFin rfl).strictMono, h2⟩
  obtain ⟨n, hn, hmono, hsum⟩ : Erdos295.k N ∈ _ :=
    Nat.sInf_mem ⟨_, _, h1, (S.orderEmbOfFin rfl).strictMono, h2⟩
  constructor <;> linarith [lw n hN hn hmono hsum, (Nat.cast_le (α := ℝ)).2 hk,
    (Nat.cast_le (α := ℝ)).2 hcard, hfac.2]
