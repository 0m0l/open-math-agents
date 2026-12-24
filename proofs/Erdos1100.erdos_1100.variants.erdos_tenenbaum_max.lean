import FormalConjectures.ErdosProblems.«1100»

open Real Filter Asymptotics Finset
open scoped Topology Classical

namespace E1100

structure Sorted (n N : ℕ) (a : ℕ → ℕ) : Prop where
  dvd : ∀ i < N, a i ∣ n
  mono : ∀ i j, i < j → j < N → a i < a j
  surj : ∀ x, x ∣ n → ∃ j < N, a j = x
  next : ∀ k x, x ∣ n → a k < x → a (k + 1) ≤ x
  npos : 0 < n

lemma Sorted.pos {n N : ℕ} {a : ℕ → ℕ} (hs : Sorted n N a) {i : ℕ} (hi : i < N) : 0 < a i :=
  Nat.pos_of_dvd_of_pos (hs.dvd i hi) hs.npos

lemma exists_good {n N : ℕ} {a : ℕ → ℕ} (hs : Sorted n N a) :
    ∀ i, i + 1 < N → ∃ h, h + 1 < N ∧ Nat.Coprime (a h) (a (h + 1)) ∧ a h ∣ a i ∧
      a (h + 1) * a i ≤ a (i + 1) * a h := by
  intro i; induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    by_cases hc : Nat.Coprime (a i) (a (i + 1))
    · exact ⟨i, hi, hc, dvd_rfl, le_rfl⟩
    set g := Nat.gcd (a i) (a (i + 1)) with hg
    have hai := hs.pos (show i < N by omega); have hlt := hs.mono i (i + 1) (by omega) hi
    have hg1 : 1 < g := by have : g ≠ 1 := hc; have : 0 < g := Nat.gcd_pos_of_pos_left _ hai; omega
    have hgi : g ∣ a i := Nat.gcd_dvd_left _ _; have hgi1 : g ∣ a (i + 1) := Nat.gcd_dvd_right _ _
    obtain ⟨u, hu⟩ := hgi; obtain ⟨v, hv⟩ := hgi1
    have hupos : 0 < u := by
      rcases Nat.eq_zero_or_pos u with h | h
      · rw [h, mul_zero] at hu; omega
      · exact h
    have hudvd : u ∣ n := dvd_trans (Dvd.intro_left g hu.symm) (hs.dvd i (by omega))
    have hvdvd : v ∣ n := dvd_trans (Dvd.intro_left g hv.symm) (hs.dvd (i + 1) hi)
    obtain ⟨j, hjN, hj⟩ := hs.surj u hudvd
    have hult : u < a i := by rw [hu]; nlinarith
    have hji : j < i := by
      by_contra hcon; rcases (show i = j ∨ i < j by omega) with rfl | h
      · omega
      · have := hs.mono i j h hjN; omega
    have hnext : a (j + 1) ≤ v := hs.next j v hvdvd (by rw [hj]; rw [hu, hv] at hlt; exact Nat.lt_of_mul_lt_mul_left hlt)
    obtain ⟨h, hh1, hcop, hdvd, hratio⟩ := ih j hji (by omega)
    refine ⟨h, hh1, hcop, by rw [hu, ← hj]; exact Dvd.dvd.mul_left hdvd g, Nat.le_of_mul_le_mul_right ?_ (hs.pos hjN)⟩
    have h2 : a (j + 1) * a i ≤ a (i + 1) * a j := by rw [hu, hv, hj]; nlinarith
    calc a (h + 1) * a i * a j = (a (h + 1) * a j) * a i := by ring
      _ ≤ (a (j + 1) * a h) * a i := Nat.mul_le_mul_right _ hratio
      _ = (a (j + 1) * a i) * a h := by ring
      _ ≤ (a (i + 1) * a j) * a h := Nat.mul_le_mul_right _ h2
      _ = a (i + 1) * a h * a j := by ring

lemma chain_pow (S : Finset ℕ) (f : ℕ → ℝ) (c : ℝ) (hc : 1 ≤ c)
    (hf : ∀ x ∈ S, ∀ y ∈ S, x < y → c * f x ≤ f y) (hpos : ∀ x ∈ S, 0 < f x) (hne : S.Nonempty) :
    c ^ (S.card - 1) * f (S.min' hne) ≤ f (S.max' hne) := by
  induction S using Finset.induction_on_max with
  | empty => exact absurd hne (by simp)
  | insert m S hlt ih =>
    by_cases hS : S.Nonempty
    · have hmS : m ∉ S := fun hm => lt_irrefl _ (hlt m hm)
      have hmin : (insert m S).min' hne = S.min' hS := le_antisymm (min'_le _ _ (mem_insert_of_mem (min'_mem _ _)))
        (le_min' _ _ _ fun y hy => (mem_insert.1 hy).elim (fun h => h ▸ (min'_le _ _ (min'_mem S hS)).trans (hlt _ (min'_mem S hS)).le) (min'_le _ _))
      have hmax : (insert m S).max' hne = m := le_antisymm (max'_le _ _ _ fun y hy => (mem_insert.1 hy).elim (fun h => h ▸ le_rfl) fun hy => (hlt y hy).le)
        (le_max' _ _ (mem_insert_self _ _))
      have ih' := ih (fun x hx y hy => hf x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)) (fun x hx => hpos x (mem_insert_of_mem hx)) hS
      rw [hmin, hmax, card_insert_of_notMem hmS, show S.card + 1 - 1 = (S.card - 1) + 1 by have := hS.card_pos; omega, pow_succ]
      have hstep : c * f (S.max' hS) ≤ f m := hf _ (mem_insert_of_mem (max'_mem S hS)) m (mem_insert_self _ _) (hlt _ (max'_mem S hS))
      calc c ^ (S.card - 1) * c * f (S.min' hS) = c * (c ^ (S.card - 1) * f (S.min' hS)) := by ring
        _ ≤ c * f (S.max' hS) := mul_le_mul_of_nonneg_left ih' (by linarith)
        _ ≤ f m := hstep
    · have hS0 : S = ∅ := not_nonempty_iff_eq_empty.1 hS; subst hS0; simp

lemma sqfree_count (n m : ℕ) (hn : Squarefree n) (hmn : m ∣ n) :
    (n.divisors.filter fun d => m ∣ d).card ≤ 2 ^ (n.primeFactors.card - m.primeFactors.card) := by
  have hn0 : n ≠ 0 := hn.ne_zero
  calc (n.divisors.filter fun d => m ∣ d).card ≤ (n.primeFactors \ m.primeFactors).powerset.card :=
      card_le_card_of_injOn (fun d => d.primeFactors \ m.primeFactors)
        (fun d hd => by
          simp only [coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors] at hd
          simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset]
          exact sdiff_subset_sdiff (Nat.primeFactors_mono hd.1.1 hn0) le_rfl)
        (fun d hd e he hde => by
          simp only [coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors] at hd he
          have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn0 hd.1.1
          have he0 : e ≠ 0 := ne_zero_of_dvd_ne_zero hn0 he.1.1
          have h1 : d.primeFactors = e.primeFactors := by
            rw [← sdiff_union_of_subset (Nat.primeFactors_mono hd.2 hd0), ← sdiff_union_of_subset (Nat.primeFactors_mono he.2 he0),
              show d.primeFactors \ m.primeFactors = e.primeFactors \ m.primeFactors from hde]
          rw [← Nat.prod_primeFactors_of_squarefree (hn.squarefree_of_dvd hd.1.1),
            ← Nat.prod_primeFactors_of_squarefree (hn.squarefree_of_dvd he.1.1), h1])
    _ = 2 ^ (n.primeFactors.card - m.primeFactors.card) := by rw [card_powerset, card_sdiff_of_subset (Nat.primeFactors_mono hmn hn0)]

noncomputable def psi {n N : ℕ} {a : ℕ → ℕ} (hs : Sorted n N a) (i : ℕ) : ℕ :=
  if hi : i + 1 < N then Classical.choose (exists_good hs i hi) else 0

lemma psi_spec {n N : ℕ} {a : ℕ → ℕ} (hs : Sorted n N a) (i : ℕ) (hi : i + 1 < N) :
    psi hs i + 1 < N ∧ Nat.Coprime (a (psi hs i)) (a (psi hs i + 1)) ∧ a (psi hs i) ∣ a i ∧
      a (psi hs i + 1) * a i ≤ a (i + 1) * a (psi hs i) := by
  unfold psi; rw [dif_pos hi]; exact Classical.choose_spec (exists_good hs i hi)

lemma fiber_chain {n N : ℕ} {a : ℕ → ℕ} (hs : Sorted n N a) (h : ℕ) (hh : h + 1 < N) :
    (((range (N - 1)).filter fun i => psi hs i = h).card : ℝ) ≤ 1 + (a h + 1) * log n := by
  set F := (range (N - 1)).filter fun i => psi hs i = h
  have hah : 0 < a h := hs.pos (by omega); have hlt : a h < a (h + 1) := hs.mono h (h + 1) (by omega) hh
  set c : ℝ := ((a h : ℝ) + 1) / a h; have hahR : (0 : ℝ) < a h := by exact_mod_cast hah
  have hc : 1 < c := (lt_div_iff₀ hahR).2 (by linarith)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hs.npos
  have hln : 0 ≤ log n := log_nonneg hn1
  rcases F.eq_empty_or_nonempty with hF | hne
  · rw [hF]; simp; positivity
  have hchain : c ^ (F.card - 1) * (a (F.min' hne) : ℝ) ≤ a (F.max' hne) :=
    chain_pow F (fun i => (a i : ℝ)) c hc.le (fun x hx y hy hxy => by
      have hx' := mem_filter.1 hx; have hy' := mem_filter.1 hy
      have hxN : x + 1 < N := by have := mem_range.1 hx'.1; omega
      have hyN : y + 1 < N := by have := mem_range.1 hy'.1; omega
      have hsp := psi_spec hs x hxN; rw [hx'.2] at hsp
      have h1 : a (x + 1) ≤ a y := (show x + 1 = y ∨ x + 1 < y by omega).elim (fun e => e ▸ le_rfl) fun e => (hs.mono _ _ e (by omega)).le
      have h2R : ((a h : ℝ) + 1) * a x ≤ a (x + 1) * a h := by exact_mod_cast (Nat.mul_le_mul_right _ hlt).trans hsp.2.2.2
      have h1R : (a (x + 1) : ℝ) ≤ a y := by exact_mod_cast h1
      dsimp [c]; rw [div_mul_eq_mul_div, div_le_iff₀ hahR]; nlinarith)
      (fun x hx => by have := mem_range.1 (mem_filter.1 hx).1; exact_mod_cast hs.pos (by omega)) hne
  have h1 : (1 : ℝ) ≤ a (F.min' hne) := by have := mem_range.1 (mem_filter.1 (min'_mem F hne)).1; exact_mod_cast hs.pos (by omega)
  have h2 : (a (F.max' hne) : ℝ) ≤ n := by have := mem_range.1 (mem_filter.1 (max'_mem F hne)).1; exact_mod_cast Nat.le_of_dvd hs.npos (hs.dvd _ (by omega))
  have hcp : c ^ (F.card - 1) ≤ n := by nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ c ^ (F.card - 1) by positivity)]
  have hlog := log_le_log (by positivity) hcp; rw [log_pow] at hlog
  have hcard : ((F.card - 1 : ℕ) : ℝ) = (F.card : ℝ) - 1 := by
    have := hne.card_pos; push_cast [Nat.cast_sub (show 1 ≤ F.card by omega)]; ring
  rw [hcard] at hlog
  have hlc : 1 / ((a h : ℝ) + 1) ≤ log c := by
    have := one_sub_inv_le_log_of_pos (show 0 < c by linarith)
    have : 1 - c⁻¹ = 1 / ((a h : ℝ) + 1) := by simp only [c, inv_div]; field_simp; ring
    linarith
  have hFc : (1 : ℝ) ≤ F.card := by exact_mod_cast hne.card_pos
  have : ((F.card : ℝ) - 1) * (1 / ((a h : ℝ) + 1)) ≤ log n :=
    (mul_le_mul_of_nonneg_left hlc (by linarith)).trans hlog
  have : (F.card : ℝ) - 1 ≤ ((a h : ℝ) + 1) * log n := by
    have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ (a h : ℝ) + 1 by positivity)
    rw [← mul_assoc, mul_comm ((a h : ℝ) + 1), mul_assoc, mul_one_div_cancel (by positivity), mul_one] at this; linarith
  linarith

lemma main_count {n N : ℕ} {a : ℕ → ℕ} (hs : Sorted n N a) (hsq : Squarefree n) (P r : ℕ)
    (hP : ∀ p ∈ n.primeFactors, p ≤ P) (hP1 : 1 ≤ P) :
    ((N - 1 : ℕ) : ℝ) ≤ (((range (N - 1)).filter fun i => Nat.Coprime (a i) (a (i + 1))).card : ℝ) *
      ((2 : ℝ) ^ (n.primeFactors.card - r) + 1 + ((P : ℝ) ^ r + 1) * log n) := by
  set G := (range (N - 1)).filter fun i => Nat.Coprime (a i) (a (i + 1))
  set B : ℝ := (2 : ℝ) ^ (n.primeFactors.card - r) + 1 + ((P : ℝ) ^ r + 1) * log n
  have hmaps : ∀ i ∈ range (N - 1), psi hs i ∈ G := fun i hi =>
    have hsp := psi_spec hs i (by have := mem_range.1 hi; omega)
    mem_filter.2 ⟨mem_range.2 (by omega), hsp.2.1⟩
  have hln : 0 ≤ log n := log_nonneg (by exact_mod_cast hs.npos)
  have hfib : ∀ h ∈ G, (((range (N - 1)).filter fun i => psi hs i = h).card : ℝ) ≤ B := fun h hG => by
    have hh : h + 1 < N := by have := mem_range.1 (mem_filter.1 hG).1; omega
    have hdvd : a h ∣ n := hs.dvd h (by omega); set s := (a h).primeFactors.card
    by_cases hrs : r ≤ s
    · have hfdiv : ((range (N - 1)).filter fun i => psi hs i = h).card ≤ (n.divisors.filter fun d => a h ∣ d).card :=
        card_le_card_of_injOn a
          (fun i hi => by
            simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hi
            have hsp := psi_spec hs i (by omega); rw [hi.2] at hsp
            simpa [Nat.mem_divisors] using ⟨⟨hs.dvd i (by omega), hs.npos.ne'⟩, hsp.2.2.1⟩)
          (fun i hi j hj hij => by
            simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hi hj
            by_contra hne; rcases Nat.lt_or_gt_of_ne hne with h1 | h1
            · have := hs.mono i j h1 (by omega); omega
            · have := hs.mono j i h1 (by omega); omega)
      have h3 : (((range (N - 1)).filter fun i => psi hs i = h).card : ℝ) ≤ (2 : ℝ) ^ (n.primeFactors.card - r) := by
        exact_mod_cast (hfdiv.trans (sqfree_count n (a h) hsq hdvd)).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      have : (0 : ℝ) ≤ ((P : ℝ) ^ r + 1) * log n := by positivity
      dsimp [B]; linarith
    · have h1 : a h ≤ P ^ s := by
        conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd hdvd)]
        exact prod_le_pow_card _ _ _ fun p hp => hP p (Nat.primeFactors_mono hdvd hsq.ne_zero hp)
      have h3 : (a h : ℝ) ≤ (P : ℝ) ^ r := by exact_mod_cast h1.trans (Nat.pow_le_pow_right hP1 (by omega))
      have h4 := fiber_chain hs h hh
      have h5 : ((a h : ℝ) + 1) * log n ≤ ((P : ℝ) ^ r + 1) * log n := by gcongr
      have : (0 : ℝ) ≤ (2 : ℝ) ^ (n.primeFactors.card - r) := by positivity
      dsimp [B]; linarith
  calc ((N - 1 : ℕ) : ℝ) = ((range (N - 1)).card : ℝ) := by simp
    _ = ∑ h ∈ G, (((range (N - 1)).filter fun i => psi hs i = h).card : ℝ) := by rw [card_eq_sum_card_fiberwise hmaps]; push_cast; rfl
    _ ≤ ∑ _h ∈ G, B := sum_le_sum hfib
    _ = (G.card : ℝ) * B := by rw [sum_const, nsmul_eq_mul]

def primesInWindow (L : ℕ) : Finset ℕ := Nat.primesLE (8 * L) \ Nat.primesLE L

lemma prime_window_member {L p : ℕ} (h : p ∈ primesInWindow L) : p.Prime ∧ L ≤ p ∧ p ≤ 8 * L := by
  obtain ⟨hp, hnp⟩ := mem_sdiff.1 h; obtain ⟨hhi, hprime⟩ := Nat.mem_primesLE.1 hp
  exact ⟨hprime, le_of_not_ge fun hlo => hnp (Nat.mem_primesLE.2 ⟨hlo, hprime⟩), hhi⟩

lemma prime_window_large : ∀ᶠ L : ℕ in atTop, 8 ≤ L ∧ (L : ℝ) / (2 * log (L : ℝ)) ≤ (primesInWindow L).card := by
  have hT : Tendsto (fun L : ℕ => 8 * (L : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have hlog := hT.eventually ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound (by norm_num : (0 : ℝ) < 1 / 16))
  have hlog' := (tendsto_atTop_add_const_right _ 1 hT).eventually (isLittleO_log_id_atTop.bound (by norm_num : (0 : ℝ) < 1 / 8))
  filter_upwards [eventually_ge_atTop (8 : ℕ), hlog, hlog'] with L hL hn1 hn2
  have h8 : (8 : ℝ) ≤ L := by exact_mod_cast hL
  have hlogSmall : log (8 * (L : ℝ)) ≤ 1 / 16 * Real.sqrt (8 * (L : ℝ)) := by
    change ‖log _‖ ≤ 1 / 16 * ‖(8 * (L : ℝ)) ^ ((1 : ℝ) / 2)‖ at hn1
    rw [← sqrt_eq_rpow, norm_of_nonneg (sqrt_nonneg _), norm_eq_abs] at hn1; exact (le_abs_self _).trans hn1
  have hlogSmall' : log (8 * (L : ℝ) + 1) ≤ 1 / 8 * (8 * (L : ℝ) + 1) := by
    change ‖log _‖ ≤ 1 / 8 * ‖8 * (L : ℝ) + 1‖ at hn2
    exact (le_abs_self _).trans (by simpa [norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8 * L + 1)] using hn2)
  have hmul' : 2 * Real.sqrt (8 * (L : ℝ)) * log (8 * (L : ℝ)) ≤ L := by
    nlinarith only [mul_le_mul_of_nonneg_left hlogSmall (sqrt_nonneg (8 * (L : ℝ))), sq_sqrt (show (0 : ℝ) ≤ 8 * L by positivity)]
  have hlower := Chebyshev.theta_ge (8 * L); push_cast at hlower
  have hupper := Chebyshev.theta_le_log4_mul_x (x := (L : ℝ)) (by positivity)
  rw [show log 4 = 2 * log 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num] at hupper
  have htheta : (L : ℝ) ≤ Chebyshev.theta (8 * (L : ℝ)) - Chebyshev.theta (L : ℝ) := by
    nlinarith only [hlower, hupper, hlogSmall', hmul', h8,
      mul_le_mul_of_nonneg_right (show (2 / 3 : ℝ) ≤ log 2 by linarith [log_two_gt_d9]) (show (0 : ℝ) ≤ L by positivity)]
  have hpsum : ∑ p ∈ primesInWindow L, log p = Chebyshev.theta (8 * (L : ℝ)) - Chebyshev.theta (L : ℝ) := by
    have h := sum_sdiff (f := fun p : ℕ => log p) (Nat.primesLE_mono (by omega : L ≤ 8 * L))
    change (∑ p ∈ primesInWindow L, log p) + (∑ p ∈ Nat.primesLE L, log p) = ∑ p ∈ Nat.primesLE (8 * L), log p at h
    rw [← Chebyshev.theta_eq_sum_primesLE_log, ← Chebyshev.theta_eq_sum_primesLE_log] at h; push_cast at h; linarith
  have hlog8 : log (8 * (L : ℝ)) ≤ 2 * log (L : ℝ) := by
    rw [log_mul (by norm_num) (by positivity)]; linarith [log_le_log (by norm_num : (0 : ℝ) < 8) h8]
  have hsum : (∑ p ∈ primesInWindow L, log p) ≤ (primesInWindow L).card * (2 * log (L : ℝ)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun p hp => (log_le_log (by exact_mod_cast (prime_window_member hp).1.pos) (by exact_mod_cast (prime_window_member hp).2.2)).trans hlog8
  have hlog : 0 < log (L : ℝ) := log_pos (by linarith)
  exact ⟨hL, (div_le_iff₀ (by positivity)).2 ((htheta.trans_eq hpsum.symm).trans hsum)⟩

lemma finite_count (n P k r : ℕ) (hn : Squarefree n) (hk : n.primeFactors.card = k) (hk1 : 1 ≤ k) (hrk : r ≤ k)
    (hP : ∀ p ∈ n.primeFactors, p ≤ P) (hP1 : 1 ≤ P) (T : ℝ) (hlogP : log P ≤ T) (hlogn : log n ≤ exp T)
    (hcut : (r : ℝ) * T + T ≤ ((k : ℝ) - r) * log 2) : (2 : ℝ) ^ r ≤ 8 * Erdos1100.tauPerp n := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero hn.ne_zero
  have hf : (Set.ofPred (· ∣ n)).Finite := (Set.finite_Iic n).subset fun d hd => Nat.le_of_dvd hn0 hd
  have hcard : hf.toFinset.card = n.divisors.card := by congr 1; ext d; simp [hn0.ne']
  have hsorted : Sorted n n.divisors.card (Nat.nth (· ∣ n)) :=
    ⟨fun i hi => Nat.nth_mem_of_lt_card hf (hcard ▸ hi),
     fun i j hij hj => Nat.nth_lt_nth_of_lt_card hf hij (hcard ▸ hj),
     fun x hx => let ⟨j, hj, hjx⟩ := Nat.exists_lt_card_finite_nth_eq hf hx; ⟨j, hcard ▸ hj, hjx⟩,
     fun k x hx hkx => by by_contra hc; push Not at hc; have := Nat.le_nth_of_lt_nth_succ hc hx; omega, hn0⟩
  have h := main_count hsorted hn P r hP hP1
  have htau : Erdos1100.tauPerp n = ((range (n.divisors.card - 1)).filter fun i => Nat.Coprime (Nat.nth (· ∣ n) i) (Nat.nth (· ∣ n) (i + 1))).card := by
    unfold Erdos1100.tauPerp; rw [card_filter, card_filter]
    exact Fin.sum_univ_eq_sum_range (fun i => if Nat.Coprime (Nat.nth (· ∣ n) i) (Nat.nth (· ∣ n) (i + 1)) then 1 else 0) _
  have hdiv : n.divisors.card = 2 ^ n.primeFactors.card := by
    rw [Nat.card_divisors hn.ne_zero, prod_congr rfl (g := fun _ => 2) fun p hp => by
      have := Squarefree.natFactorization_le_one p hn
      have := Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hn.ne_zero (Nat.dvd_of_mem_primeFactors hp); omega]; simp
  rw [← htau, hdiv, hk] at h; push_cast [Nat.cast_sub (Nat.one_le_two_pow : 1 ≤ 2 ^ k)] at h
  let B := (2 : ℝ) ^ (k - r); have hB : 1 ≤ B := one_le_pow₀ (by norm_num)
  have hp : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hprod : (P : ℝ) ^ r * exp T ≤ B := (log_le_log_iff (by positivity) (by dsimp [B]; positivity)).1 (by
    rw [log_mul (by positivity) (exp_pos T).ne', log_pow, log_exp]; dsimp [B]
    rw [log_pow, Nat.cast_sub hrk]; linarith [mul_le_mul_of_nonneg_left hlogP (Nat.cast_nonneg r)])
  have hPpow : 1 ≤ (P : ℝ) ^ r := one_le_pow₀ (by exact_mod_cast hP1)
  have heB : exp T ≤ B := by nlinarith [mul_nonneg (sub_nonneg.2 hPpow) (exp_nonneg T)]
  have hbound : B + 1 + ((P : ℝ) ^ r + 1) * log n ≤ 4 * B := by
    nlinarith [mul_le_mul_of_nonneg_left hlogn (by positivity : 0 ≤ (P : ℝ) ^ r + 1)]
  have h1 := h.trans (mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _))
  have h2 : (2 : ℝ) ≤ 2 ^ k := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk1
  have heq : B * (2 : ℝ) ^ r = 2 ^ k := by dsimp [B]; rw [← pow_add, Nat.sub_add_cancel hrk]
  exact le_of_mul_le_mul_left (a := B) (by nlinarith only [h1, h2, heq]) (by positivity)

lemma scales (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ t : ℝ in atTop,
    let b := log 2; let T := t + log 64; let s := b * exp t / (T * (T + b))
    1 ≤ t ∧ 5 ≤ s ∧ (b ^ 2 - δ) * exp t / t ^ 2 ≤ (s - 5) * b - log 8 := by
  have ratio (a : ℝ) : Tendsto (fun t : ℝ => t / (t + a)) atTop (𝓝 1) := by
    have h' : Tendsto (fun t : ℝ => (1 + a * t⁻¹)⁻¹) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := a)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ)))).inv₀ (by simp)
    exact h'.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; field_simp)
  let b := log 2; let c := log 64; have hb : 0 < b := log_pos (by norm_num); have hc : 0 < c := log_pos (by norm_num)
  have hh : Tendsto (fun t : ℝ => b ^ 2 * (t / (t + c)) * (t / (t + (c + b))) - (5 * b + log 8) * (t ^ 2 * exp (-t))) atTop (𝓝 (b ^ 2)) := by
    simpa using (((tendsto_const_nhds (x := b ^ 2)).mul (ratio c)).mul (ratio (c + b))).sub
      ((tendsto_const_nhds (x := 5 * b + log 8)).mul (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2))
  let η := min δ (b ^ 2 / 2); have hη : 0 < η := lt_min hδ (by positivity)
  filter_upwards [hh.eventually (lt_mem_nhds (show b ^ 2 - η < b ^ 2 by linarith)), eventually_ge_atTop (1 : ℝ)] with t ht ht1
  dsimp only at ht ⊢; change b ^ 2 - η < _ at ht
  let T := t + c; let s := b * exp t / (T * (T + b))
  rw [show b ^ 2 * (t / (t + c)) * (t / (t + (c + b))) - (5 * b + log 8) * (t ^ 2 * exp (-t)) = ((s - 5) * b - log 8) * t ^ 2 / exp t by
    dsimp [s, T]; rw [exp_neg, ← add_assoc]; field_simp [show t + c ≠ 0 by positivity, show t + c + b ≠ 0 by positivity]; ring] at ht
  have hlow : (b ^ 2 - η) * exp t / t ^ 2 < (s - 5) * b - log 8 := (div_lt_iff₀ (by positivity)).2 ((lt_div_iff₀ (exp_pos t)).1 ht)
  have hy : 0 < b ^ 2 - η := by dsimp [η]; linarith [min_le_right δ (b ^ 2 / 2)]
  have hs : 5 ≤ s := le_of_lt (by linarith [pos_of_mul_pos_left (show 0 < (s - 5) * b by linarith [lt_trans (by positivity) hlow, log_pos (by norm_num : (1 : ℝ) < 8)]) hb.le])
  exact ⟨ht1, hs, le_trans (by gcongr; exact min_le_left _ _) hlow.le⟩

end E1100

open Real Filter Finset E1100

theorem OMA.solution : type_of% @Erdos1100.erdos_1100.variants.erdos_tenenbaum_max := fun δ hδ => by
  have hw : Tendsto (fun x : ℝ => ⌈4 * log x⌉₊) atTop atTop := tendsto_nat_ceil_atTop.comp (tendsto_log_atTop.const_mul_atTop (by norm_num))
  filter_upwards [hw.eventually prime_window_large, (tendsto_log_atTop.comp tendsto_log_atTop).eventually (scales δ hδ),
    eventually_ge_atTop (exp 1)] with x hwindow hscale hx
  let u := log x; let t := log u; let c := log 64; let b := log 2; let T := t + c
  let L := ⌈4 * u⌉₊; let P := 8 * L; let k := ⌊u / T⌋₊; let s := b * u / (T * (T + b)); let r := ⌊s - 4⌋₊
  have hx0 : 0 < x := (exp_pos _).trans_le hx; have hu1 : 1 ≤ u := (le_log_iff_exp_le hx0).2 hx
  have hu : 0 < u := by linarith
  have het : exp t = u := exp_log hu; have hc : 0 < c := log_pos (by norm_num); have hb : 0 < b := log_pos (by norm_num)
  change 1 ≤ t ∧ 5 ≤ b * exp t / (T * (T + b)) ∧ (b ^ 2 - δ) * exp t / t ^ 2 ≤ (b * exp t / (T * (T + b)) - 5) * b - log 8 at hscale
  rw [het] at hscale; obtain ⟨ht, hs, hgoal⟩ := hscale
  change 5 ≤ s at hs; change (b ^ 2 - δ) * u / t ^ 2 ≤ (s - 5) * b - log 8 at hgoal
  have hT : 0 < T := by dsimp [T]; linarith
  obtain ⟨hL8, hcard⟩ := hwindow; change 8 ≤ L at hL8; change (L : ℝ) / (2 * log L) ≤ (primesInWindow L).card at hcard
  have hLlo : 4 * u ≤ L := Nat.le_ceil _; have hLhi : (L : ℝ) < 4 * u + 1 := Nat.ceil_lt_add_one (by positivity)
  have hP1 : 1 ≤ P := by dsimp [P]; omega
  have hlogP : log P ≤ T := by
    have h := log_le_log (by exact_mod_cast (show 0 < P by omega)) (show (P : ℝ) ≤ 64 * u by dsimp [P]; push_cast; linarith)
    rwa [log_mul (by norm_num) hu.ne', add_comm] at h
  have hlogL : log L ≤ T := (log_le_log (by exact_mod_cast (show 0 < L by omega)) (by exact_mod_cast (show L ≤ P by dsimp [P]; omega))).trans hlogP
  have hlogLpos : 0 < log L := log_pos (by exact_mod_cast (show 1 < L by omega))
  have hklo : u / T < (k : ℝ) + 1 := Nat.lt_floor_add_one _; have hkhi : (k : ℝ) ≤ u / T := Nat.floor_le (by positivity)
  have hkcard : k ≤ (primesInWindow L).card := (Nat.cast_le (α := ℝ)).1 (hkhi.trans (le_trans ((div_le_div_iff₀ hT (by positivity)).2
    (by nlinarith [mul_le_mul_of_nonneg_left hlogL hu.le, mul_le_mul_of_nonneg_right hLlo hT.le, mul_pos hu hT])) hcard))
  obtain ⟨S, hS, hSk⟩ := exists_subset_card_eq hkcard
  have hprime {p} (hp : p ∈ S) := (prime_window_member (hS hp)).1
  let n := ∏ p ∈ S, p
  have hfac : n.primeFactors = S := Nat.primeFactors_prod fun _ hp => hprime hp
  have hsf : Squarefree n := squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hne => Nat.coprime_iff_isRelPrime.1 ((hprime hp).coprime_iff_not_dvd.2 fun h => hne (((hprime hq).eq_one_or_self_of_dvd p h).resolve_left (hprime hp).ne_one)))
    fun _ hp => (hprime hp).squarefree
  have hln : log n ≤ u := by
    dsimp [n]; rw [Nat.cast_prod, log_prod fun p hp => by exact_mod_cast (hprime hp).ne_zero]
    calc _ ≤ ∑ _p ∈ S, T := sum_le_sum fun p hp => (log_le_log (by exact_mod_cast (hprime hp).pos) (by exact_mod_cast (prime_window_member (hS hp)).2.2)).trans hlogP
      _ = (k : ℝ) * T := by simp [hSk]
      _ ≤ u := (le_div_iff₀ hT).1 hkhi
  have hr1 : 1 ≤ r := (Nat.one_le_floor_iff _).2 (by linarith)
  have hrhi : (r : ℝ) ≤ s - 4 := Nat.floor_le (by linarith); have hrlo : s - 4 < (r : ℝ) + 1 := Nat.lt_floor_add_one _
  have hscaleid : s * (T + b) = b * (u / T) := by dsimp [s]; field_simp
  have hcut : (r : ℝ) * T + T ≤ ((k : ℝ) - r) * b := by nlinarith [mul_le_mul_of_nonneg_right hrhi (by positivity : 0 ≤ T + b), mul_lt_mul_of_pos_left hklo hb]
  have hrk : r ≤ k := (Nat.cast_le (α := ℝ)).1 (by by_contra! h; nlinarith [mul_pos (sub_pos.2 h) hb, mul_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r) hT.le])
  have hcount := finite_count n P k r hsf (hfac ▸ hSk) (hr1.trans hrk) hrk (by rw [hfac]; exact fun _ hp => (prime_window_member (hS hp)).2.2)
    hP1 T hlogP (hln.trans (het ▸ exp_le_exp.2 (by dsimp [T]; linarith))) hcut
  refine ⟨n, (log_le_log_iff (by exact_mod_cast Nat.pos_of_ne_zero hsf.ne_zero) hx0).1 hln, ?_⟩
  calc exp (((log 2) ^ 2 - δ) * log x / (log (log x)) ^ 2) ≤ exp ((r : ℝ) * b - log 8) :=
        exp_le_exp.2 (hgoal.trans (by nlinarith [mul_le_mul_of_nonneg_right (show s - 5 ≤ r by linarith) hb.le]))
    _ = (2 : ℝ) ^ r / 8 := by rw [exp_sub, exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2), exp_log (by norm_num : (0 : ℝ) < 8)]
    _ ≤ _ := (div_le_iff₀ (by norm_num)).2 (by linarith)
