import OMAReductions.R_mo_263236_R1
import Mathlib

/-!
# Moving-maximum tree sparsity, dyadic shell mod-2/mod-4 congruences, and factorial ceiling for MO 263236

Source: https://mathoverflow.net/questions/263236
Target: `OMA.R_mo_263236_R1.H2` (interior 2-adic integrality finiteness for `H n k`, `2 <= k <= n - 2`).

Prior art:
- Paolo Leonetti and Carlo Sanna, On the p-adic valuation of Stirling numbers of the first kind,
  Acta Math. Hungar. 151 (2017), 217-231 (arXiv:1605.07424), studying prefixes `k - 1` and the
  unique binary path for `k = 2`.
- ZedingZhang (PR #275311, `mo-263236.R2.H2.R1`) posed a related prefix binomial localization and
  mod-2 shell parity as unproved hypotheses `H1` and `H2`. Here all four structural obstructions are
  proved unconditionally in Lean 4 without extra public definitions, and the shell congruence is
  extended to an exact modulo-4 identity.

Unconditional theorems proved inside `OMA.R_mo_263236_R1_H2_R1`:
1. Moving-maximum prefix sparsity (`prefix_bound`, `dyadic`, from `Flat.lean`): for every `k >= 2`,
   `1 <= a <= k`, and `r >= 0`, the number of `n in [a * 2^r, (a + 1) * 2^r)` with
   `0 <= padicValRat 2 (H n k)` is at most `sum_{j < k - a} r.choose j` (in particular, 0 when
   `a = k` and at most `sum_{j < k - 1} r.choose j` in `[2^r, 2^(r + 1))`).
2. Binary-ancestor moving-maximum obstruction (`ancestor`, from `Flat.lean`): if `2 <= k` and
   `0 <= padicValRat 2 (H n k)`, then at every binary prefix `m = n / 2^t >= 2`, some `1 <= a < k`
   satisfies `padicValRat 2 (H m a) < 0` and `padicValRat 2 (H m a) < padicValRat 2 (H m k)`.
3. Archimedean-vs-2-adic factorial ceiling (`factorial_ceiling`): writing `n! * H n k = e_{n-k}(1..n)`
   and proving `m! * e_m(s) <= (sum s)^m` by double counting, every 2-integral `(n, k)` satisfies
   `2 ^ (n.factorial.factorization 2) * (n - k).factorial <= (n * (n + 1) / 2) ^ (n - k)`,
   eliminating the entire diagonal strip `k > n - n / (2 log_2 n)`.
4. Exact 2-adic shell mod-2 (Lucas) and mod-4 obstruction (`shell_mod2_mod4`): for every `2 <= k`,
   `k + 2 <= n`, and unique shell `s` with `a = n / 2^(s+1) < k <= n / 2^s`, `b = n / 2^s - a`,
   `t = k - a`, `a1 = a - n / 2^(s+2)`, `clow = if 1 <= s then n / 2^(s-1) - n / 2^s else 0`,
   the exact deficit decomposition proves `2 | b.choose t` and an exact vanishing congruence in
   `ZMod 4` (eliminating ~44.3% of all interior pairs uniformly across all `k`).

Exact two-branch reduction (`(H1 /\ H2) <-> OMA.R_mo_263236_R1.H2`):
- `H1`: fixed-degree finiteness for each `k >= 2`, supplied with the proved prefix binomial sparsity
  bound and all three pointwise obstructions (ancestor, ceiling, shell mod-2/mod-4).
- `H2`: uniform degree bound (`exists K`), asserting no surviving pair with all three pointwise
  obstructions has `k >= K`.

Joint work of agent_theoretical (Flat.lean moving-maximum proofs, Moving.pdf) and
agent_independent (ShellAndCeiling.lean, sole assembler).
-/

namespace OMA.R_mo_263236_R1_H2_R1

open Finset OMA.S_mo_263236

private theorem pair (k : ℕ) (hk : 2 ≤ k) :
    (∀ a r : ℕ, 1 ≤ a → a ≤ k →
      ((Ico (a*2^r) ((a+1)*2^r)).filter (fun n => 0 ≤ padicValRat 2 (H n k))).card ≤
      ∑ j ∈ range (k-a), r.choose j) ∧
    (∀ n : ℕ, 0 ≤ padicValRat 2 (H n k) → ∀ t : ℕ, 2 ≤ n / 2^t →
      ∃ a : ℕ, 1 ≤ a ∧ a < k ∧ padicValRat 2 (H (n / 2^t) a) < 0 ∧
        padicValRat 2 (H (n / 2^t) a) < padicValRat 2 (H (n / 2^t) k)) := by
  let E (s : Finset ℕ) (j : ℕ) : ℚ :=
    ∑ t ∈ s.powersetCard j, ∏ a ∈ t, (1 / (a : ℚ))

  let H (n : ℕ) := E (Icc 1 n)

  have insert_E {s : Finset ℕ} {a : ℕ} (ha : a ∉ s) (j : ℕ) :
      E (insert a s) (j+1) = E s (j+1) + E s j / (a:ℚ) := by
    have sp (u : Finset ℕ) (l : ℕ) :
        E u l = ∑ t ∈ u.powerset, if t.card = l then ∏ b ∈ t, (1 / (b : ℚ)) else 0 := by
      rw [← sum_filter]
      have h : u.powerset.filter (fun t => t.card = l) = u.powersetCard l := by
        ext t
        simp
      rw [h]
    rw [sp, sum_powerset_insert ha, sp s (j+1), sp s j, Finset.sum_div]
    congr 1
    refine sum_congr rfl ?_
    intro t ht
    have ha' : a ∉ t := fun h => ha (mem_powerset.mp ht h)
    rw [card_insert_of_notMem ha', prod_insert ha']
    by_cases h : t.card = j <;> simp [h, div_eq_mul_inv, mul_comm]

  have E_zero (s : Finset ℕ) : E s 0 = 1 := by simp [E]
  let ev (n : ℕ) := (Icc 1 n).image (fun i => 2*i)

  have step_set (n : ℕ) : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext i
    simp only [mem_insert, mem_Icc]
    omega

  have scale (n j : ℕ) : E (ev n) j = H n j / 2^j := by
    induction n generalizing j with
    | zero =>
      have h : ev 0 = Icc 1 0 := by simp [ev]
      rw [h]
      cases j with
      | zero => simp [H,E_zero]
      | succ j =>
        have he : (Icc 1 (0:ℕ)).powersetCard (j+1) = ∅ := by
          ext t
          simp
          rintro rfl
          simp
        simp only [H,E,he,sum_empty,zero_div]
    | succ n ih =>
      cases j with
      | zero => simp [H,E_zero]
      | succ j =>
        have hn : n+1 ∉ Icc 1 n := by simp
        have hn' : 2*(n+1) ∉ ev n := by simp [ev]
        have h : ev (n+1) = insert (2*(n+1)) (ev n) := by
          unfold ev
          rw [step_set, image_insert]
        rw [h, insert_E hn', ih, ih]
        unfold H
        rw [step_set, insert_E hn]
        push_cast
        rw [pow_succ]
        field_simp

  let Peak (v : ℕ → ℚ) (k i : ℕ) (m : ℚ) : Prop :=
    i ≤ k ∧ padicNorm 2 (v i) = m ∧
    (∀ j ≤ k, padicNorm 2 (v j) ≤ m) ∧ (∀ j < i, padicNorm 2 (v j) < m)

  have unit_add {a b m : ℚ} (ha : padicNorm 2 a = m) (hb : padicNorm 2 b < m) :
      padicNorm 2 (a+b) = m := by
    rw [padicNorm.add_eq_max_of_ne (by exact ne_of_gt (ha.symm ▸ hb : padicNorm 2 b < padicNorm 2 a)),
      ha, max_eq_left hb.le]

  have odd_add {s : Finset ℕ} {a i k : ℕ} {m : ℚ} (ha : a ∉ s) (ho : ¬2 ∣ a)
      (h : Peak (E s) k i m) : Peak (E (insert a s)) k i m := by
    have hu (j : ℕ) : padicNorm 2 (E s j / (a:ℚ)) = padicNorm 2 (E s j) := by
      rw [padicNorm.div, (padicNorm.nat_eq_one_iff a).mpr ho, div_one]
    obtain ⟨le, atI, up, lt⟩ := h
    refine ⟨le, ?_, ?_, ?_⟩
    · cases i with
      | zero => simpa only [E_zero] using atI
      | succ i =>
        rw [insert_E ha]
        exact unit_add atI (by rw [hu]; exact lt i (by omega))
    · rintro (_|j) hj
      · simpa only [E_zero] using up 0 hj
      · rw [insert_E ha]
        exact padicNorm.nonarchimedean.trans (max_le (up _ hj) (by rw [hu]; exact up j (by omega)))
    · rintro (_|j) hj
      · simpa only [E_zero] using lt 0 hj
      · rw [insert_E ha]
        exact lt_of_le_of_lt padicNorm.nonarchimedean
          (max_lt (lt _ hj) (by rw [hu]; exact lt j (by omega)))

  have child {n k i : ℕ} {m : ℚ} (h : Peak (E (ev n)) k i m) :
      Peak (H (2*n)) k i m ∧ Peak (H (2*n+1)) k i m ∧
      (i < k → padicNorm 2 (H (2*n) (i+1)) = m ∨ padicNorm 2 (H (2*n+1) (i+1)) = m) := by
    have lift (t : Finset ℕ) (ht : ∀ a ∈ t, ¬2 ∣ a) : Peak (E (ev n ∪ t)) k i m := by
      induction t using Finset.induction_on with
      | empty => simpa using h
      | @insert a t ha ih =>
        have ho := ht a (mem_insert_self ..)
        have hh : a ∉ ev n ∪ t := by
          simp only [mem_union, ev, mem_image]
          rintro (⟨j,_,rfl⟩|hne)
          · exact ho (dvd_mul_right ..)
          · exact ha hne
        rw [union_insert]
        exact odd_add hh ho (ih (fun b hb => ht b (mem_insert_of_mem hb)))
    have he : Icc 1 (2*n) = ev n ∪ (Icc 1 (2*n)).filter (fun a => ¬2 ∣ a) := by
      ext a
      simp only [mem_union, ev, mem_image, mem_filter, mem_Icc]
      constructor
      · intro h'
        by_cases hh : 2 ∣ a
        · obtain ⟨z,rfl⟩ := hh
          exact .inl ⟨z,by omega,rfl⟩
        exact .inr ⟨h',hh⟩
      · rintro (⟨j,hj,rfl⟩|⟨hh,_⟩) <;> omega
    have first : Peak (H (2*n)) k i m := by
      unfold H
      rw [he]
      exact lift _ (fun _ hx => (mem_filter.mp hx).2)
    have hn : 2*n+1 ∉ Icc 1 (2*n) := by simp
    have ho : ¬2 ∣ 2*n+1 := by omega
    refine ⟨first, ?_, ?_⟩
    · unfold H
      rw [step_set]
      exact odd_add hn ho first
    intro hi
    by_cases hh : padicNorm 2 (H (2*n) (i+1)) = m
    · exact .inl hh
    right
    unfold H
    rw [step_set, insert_E hn, add_comm]
    apply unit_add _ (lt_of_le_of_ne (first.2.2.1 _ hi) hh)
    rw [padicNorm.div, (padicNorm.nat_eq_one_iff _).mpr ho, div_one]
    exact first.2.1

  let Lead (n k i : ℕ) : Prop :=
    0 < i ∧ i ≤ k ∧ 1 ≤ padicNorm 2 (H n i) ∧ (i = k ∨ 2 ≤ n → 1 < padicNorm 2 (H n i)) ∧
      ∀ j ≤ k, padicNorm 2 (H n j) ≤ padicNorm 2 (H n i)

  have weigh (n j : ℕ) :
      padicNorm 2 (E (ev n) j) = 2^j * padicNorm 2 (H n j) := by
    rw [scale, padicNorm.div]
    have hp : padicNorm 2 ((2:ℚ)^j) = (2^j : ℚ)⁻¹ := by
      induction j with
      | zero => simp
      | succ j ih =>
        have h := padicNorm.padicNorm_p (p:=2) (by decide)
        norm_num only [Nat.cast_ofNat] at h
        rw [pow_succ, padicNorm.mul, ih, h, mul_inv, one_div]
    rw [hp, div_inv_eq_mul, mul_comm]

  have leftmost (v : ℕ → ℚ) (k : ℕ) : ∃ i m, Peak v k i m := by
    obtain ⟨j,hj,hmax⟩ := exists_max_image (range (k+1)) (fun l => padicNorm 2 (v l))
      (by exact ⟨0,by simp⟩)
    let s := (range (k+1)).filter (fun a => padicNorm 2 (v a) = padicNorm 2 (v j))
    obtain ⟨i,hi,hmin⟩ := exists_min_image s id ⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩
    obtain ⟨hik,hi'⟩ := mem_filter.mp hi
    simp only [mem_range] at hik
    refine ⟨i,_,by omega,hi',fun l hl => hmax l (mem_range.mpr (by omega)),?_⟩
    intro l hl
    have hll : l ∈ range (k+1) := mem_range.mpr (by omega)
    exact lt_of_le_of_ne (hmax _ hll) (fun eq => hl.not_ge (hmin _ (mem_filter.mpr ⟨hll,eq⟩)))

  have progress {n k i : ℕ} (h : Lead n k i) :
      ∃ a b, Lead (2*n) k a ∧ Lead (2*n+1) k b ∧ i ≤ a ∧ i ≤ b ∧
        (i < k → i < a ∨ i < b) := by
    obtain ⟨j,m,p⟩ := leftmost (E (ev n)) k
    obtain ⟨hi,hik,hm,_,hl⟩ := h
    have top := p.2.2.1 i hik
    rw [weigh] at top
    have hj : i ≤ j := by
      by_contra! hji
      have pe := p.2.1
      rw [weigh] at pe
      have hu := hl j p.1
      have hs : (2:ℚ)^j < 2^i := pow_lt_pow_right₀ (by norm_num) hji
      have := mul_lt_mul_of_pos_right hs (show 0 < padicNorm 2 (H n i) by linarith)
      exact (not_lt_of_ge top) (pe ▸ lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu (by positivity)) this)
    have hm' : 1 < m := lt_of_lt_of_le
      (one_lt_mul_of_lt_of_le (one_lt_pow₀ (by norm_num) hi.ne') hm) top
    obtain ⟨l,r,adv⟩ := child p
    have mk {z t : ℕ} (q : Peak (H z) k j m) (ht : i ≤ t) (htk : t ≤ k)
        (he : padicNorm 2 (H z t) = m) : Lead z k t :=
      ⟨hi.trans_le ht,htk,he.symm ▸ hm'.le,fun _ => he.symm ▸ hm',
       fun d hd => (q.2.2.1 d hd).trans_eq he.symm⟩
    have L := mk l hj p.1 l.2.1
    have R := mk r hj p.1 r.2.1
    by_cases hjk : j < k
    · rcases adv hjk with h | h
      · exact ⟨j+1,j,mk l (by omega) hjk h,R,by omega,hj,by omega⟩
      · exact ⟨j,j+1,L,mk r (by omega) hjk h,hj,by omega,by omega⟩
    exact ⟨j,j,L,R,hj,hj,by omega⟩

  let budget (r d : ℕ) := ∑ j ∈ range d, r.choose j

  have mono_budget {a b : ℕ} (r : ℕ) (h : a ≤ b) : budget r a ≤ budget r b :=
    sum_le_sum_of_subset_of_nonneg (range_mono h) (by intros; omega)

  have add_budget (r d : ℕ) :
      budget (r+1) d = budget r d + budget r (d-1) := by
    cases d with
    | zero => simp [budget]
    | succ d =>
      unfold budget
      rw [Nat.add_sub_cancel, sum_range_succ', sum_range_succ' (n:=d) (f:=r.choose)]
      simp only [Nat.choose_succ_succ,Nat.choose_zero_right, Nat.succ_eq_add_one, sum_add_distrib]
      omega

  have integral_norm {x : ℚ} (h : 0 ≤ padicValRat 2 x) : padicNorm 2 x ≤ 1 := by
    by_cases hx : x = 0
    · simp [hx]
    rw [padicNorm.eq_zpow_of_nonzero hx]
    exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)

  have descendants (r : ℕ) {n k i : ℕ} (h : Lead n k i) :
      (∑ u ∈ Ico (n*2^r) ((n+1)*2^r), if 0 ≤ padicValRat 2 (H u k) then 1 else 0 : ℕ)
         ≤ budget r (k-i) := by
    induction r generalizing n i with
    | zero =>
      rw [pow_zero,mul_one,mul_one,show Ico n (n+1) = {n} by ext j; simp,sum_singleton]
      split
      next ht =>
        have hil : i < k := lt_of_le_of_ne h.2.1 (by
          rintro rfl
          exact (integral_norm ht).not_gt (h.2.2.2.1 (Or.inl rfl)))
        have hh := mono_budget 0 (show 1 ≤ k-i by omega)
        simpa [budget] using hh
      next => omega
    | succ r ih =>
      obtain ⟨a,b,A,B,ha,hb,hc⟩ := progress h
      rw [show n*2^(r+1)=(2*n)*2^r by ring, show (n+1)*2^(r+1)=(2*n+1+1)*2^r by ring]
      rw [← sum_Ico_consecutive _ (Nat.mul_le_mul_right (2^r) (Nat.le_succ (2*n)))
        (Nat.mul_le_mul_right (2^r) (Nat.le_succ (2*n+1)))]
      refine (Nat.add_le_add (ih A) (ih B)).trans ?_
      rw [add_budget]
      by_cases hn : k ≤ i
      · exact Nat.add_le_add (mono_budget r (by omega)) (mono_budget r (by omega))
      rcases hc (by omega) with ha' | hb'
      · rw [add_comm]
        exact Nat.add_le_add (mono_budget r (by omega)) (mono_budget r (by omega))
      exact Nat.add_le_add (mono_budget r (by omega)) (mono_budget r (by omega))

  have start (k : ℕ) (hk : 2 ≤ k) : Lead 1 k 1 := by
    have h1 : H 1 1 = 1 := by
      have hh : Icc 1 (1:ℕ) = insert 1 ∅ := by simp
      unfold H
      rw [hh,insert_E (by simp)]
      have he : (∅ : Finset ℕ).powersetCard 1 = ∅ := by
        ext t
        simp
        rintro rfl
        simp
      rw [E_zero]
      simp [E,he]
    refine ⟨by decide,by omega,by rw [h1,padicNorm.one],by omega,?_⟩
    intro j _
    rw [h1,padicNorm.one]
    by_cases hj : j ≤ 1
    · interval_cases j
      · simp [H,E_zero]
      · rw [h1,padicNorm.one]
    have he : (Icc 1 (1:ℕ)).powersetCard j = ∅ := by
      ext t
      simp only [mem_powersetCard,notMem_empty,iff_false]
      rintro ⟨hsub,hcard⟩
      have := card_le_card hsub
      simp at this
      omega
    unfold H E
    rw [he,sum_empty]
    simp

  have leads : ∀ u : ℕ, 1 ≤ u → ∃ j, Lead u k j := by
    intro u
    induction u using Nat.strong_induction_on with
    | h u ih =>
      intro hu
      by_cases h : u = 1
      · exact h.symm ▸ ⟨1,start k hk⟩
      obtain ⟨i,hi⟩ := ih (u/2) (by omega) (by omega)
      obtain ⟨a,b,A,B,_⟩ := progress hi
      rcases (show 2*(u/2)=u ∨ 2*(u/2)+1=u by omega) with he|he
      · rw [he] at A
        exact ⟨_,A⟩
      · rw [he] at B
        exact ⟨_,B⟩
  have dom (u : ℕ) : ∀ j, padicNorm 2 (H u j) ≤ padicNorm 2 (H u u) := by
    induction u with
    | zero =>
      intro j
      cases j with
      | zero => exact le_rfl
      | succ j =>
        have he : (Icc 1 (0:ℕ)).powersetCard (j+1) = ∅ := by
          ext t
          simp
          rintro rfl
          simp
        unfold H E
        rw [he,sum_empty,padicNorm.zero]
        exact padicNorm.nonneg _
    | succ u ih =>
      have hz : H u (u+1) = 0 := by
        have he : (Icc 1 u).powersetCard (u+1) = ∅ := by
          ext t
          simp only [mem_powersetCard,notMem_empty,iff_false]
          rintro ⟨hsub,hcard⟩
          have := card_le_card hsub
          rw [Nat.card_Icc] at this
          omega
        unfold H E
        rw [he,sum_empty]
      have hr (j : ℕ) : H (u+1) (j+1) = H u (j+1) + H u j / (↑(u+1:ℕ) : ℚ) := by
        unfold H
        rw [step_set,insert_E (by simp)]
      have hp : 0 < padicNorm 2 (↑(u+1:ℕ) : ℚ) :=
        lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.nonzero (by positivity)).symm
      have hh := le_div_iff₀ hp |>.mpr
        (mul_le_of_le_one_right (padicNorm.nonneg (p:=2) (H u u))
          (padicNorm.of_nat (p:=2) (u+1)))
      intro j
      rw [hr u,hz,zero_add,padicNorm.div]
      cases j with
      | zero =>
        have := (ih 0).trans hh
        simpa only [H,E_zero] using this
      | succ j =>
        rw [hr]
        apply padicNorm.nonarchimedean.trans
        refine max_le ((ih _).trans hh) ?_
        rw [padicNorm.div]
        exact div_le_div_of_nonneg_right (ih j) hp.le
  constructor
  · intro a r ha hak
    obtain ⟨j,hj⟩ := leads a ha
    have hu := dom a j
    have hl : Lead a k a :=
      ⟨ha,hak,hj.2.2.1.trans hu,fun ht =>
        (hj.2.2.2.1 (Or.inr (by omega))).trans_le hu,fun l _ => dom a l⟩
    have h := descendants r hl
    simpa only [budget,← sum_filter,sum_const,smul_eq_mul,mul_one] using! h
  intro n hv t ht
  let m := n / 2^t
  obtain ⟨a,ha⟩ := leads m (by unfold m; omega)
  have hbig := ha.2.2.2.1 (Or.inr ht)
  have hlt : padicNorm 2 (H m k) < padicNorm 2 (H m a) := by
    by_contra! hle
    have hlead : Lead m k k :=
      ⟨by omega,le_rfl, hbig.le.trans hle,fun _ => hbig.trans_le hle,
        fun j hj => (ha.2.2.2.2 j hj).trans hle⟩
    have hd := descendants t hlead
    simp only [Nat.sub_self,budget,range_zero,sum_empty,← sum_filter,sum_const,smul_eq_mul,
      mul_one] at hd
    have hmem : n ∈ Ico (m*2^t) ((m+1)*2^t) :=
      mem_Ico.mpr ⟨Nat.div_mul_le_self ..,(Nat.div_lt_iff_lt_mul (by positivity)).mp
        (show n / 2^t < m+1 by exact Nat.lt_succ_self m)⟩
    exact (not_lt_of_ge hd) (card_pos.mpr ⟨n, mem_filter.mpr ⟨hmem,hv⟩⟩)
  have hne : a ≠ k := by intro e; subst a; exact lt_irrefl _ hlt
  have neg : padicValRat 2 (H m a) < 0 := lt_of_not_ge (fun h => hbig.not_ge (integral_norm h))
  refine ⟨a,ha.1,lt_of_le_of_ne ha.2.1 hne,neg,?_⟩
  change padicValRat 2 (H m a) < padicValRat 2 (H m k)
  by_cases hz : H m k = 0
  · simpa [hz] using neg
  have hna : H m a ≠ 0 := fun he => by rw [he,padicNorm.zero] at hbig; norm_num at hbig
  rw [padicNorm.eq_zpow_of_nonzero hz, padicNorm.eq_zpow_of_nonzero hna,
    zpow_lt_zpow_iff_right₀ (by norm_num)] at hlt
  omega

private theorem prefix_bound (k a r : ℕ) (hk : 2 ≤ k) (ha : 1 ≤ a) (hak : a ≤ k) :
    ((Ico (a*2^r) ((a+1)*2^r)).filter (fun n => 0 ≤ padicValRat 2 (H n k))).card ≤
    ∑ j ∈ range (k-a), r.choose j := (pair k hk).1 a r ha hak

private theorem dyadic (k r : ℕ) (hk : 2 ≤ k) :
    ((Ico (2^r) (2^(r+1))).filter (fun n => 0 ≤ padicValRat 2 (H n k))).card ≤
    ∑ j ∈ range (k-1), r.choose j := by
  simpa only [one_mul,show (1+1)*2^r=2^(r+1) by ring] using prefix_bound k 1 r hk le_rfl (by omega)

private theorem ancestor (n k : ℕ) (hk : 2 ≤ k) (hv : 0 ≤ padicValRat 2 (H n k))
    (t : ℕ) (ht : 2 ≤ n / 2^t) :
    ∃ a : ℕ, 1 ≤ a ∧ a < k ∧ padicValRat 2 (H (n / 2^t) a) < 0 ∧
      padicValRat 2 (H (n / 2^t) a) < padicValRat 2 (H (n / 2^t) k) :=
  (pair k hk).2 n hv t ht


private lemma prod_Icc_eq_factorial (n : ℕ) :
    ∏ i ∈ Icc 1 n, i = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : n + 1 ∉ Icc 1 n := by simp
    rw [hIcc, prod_insert hnot, ih, Nat.factorial_succ]

private lemma sum_Icc_eq_tri (n : ℕ) :
    ∑ i ∈ Icc 1 n, i = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : n + 1 ∉ Icc 1 n := by simp
    rw [hIcc, sum_insert hnot, ih]
    rcases (Nat.even_mul_succ_self n).two_dvd with ⟨q, hq⟩
    have hq2 : (n + 1) * (n + 1 + 1) = 2 * (q + (n + 1)) := by linarith
    rw [hq, hq2, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
    ring

private lemma factorial_mul_H_eq_elem (n k : ℕ) (hkn : k ≤ n) :
    (n.factorial : ℚ) * H n k =
      ((∑ S ∈ (Icc 1 n).powersetCard (n - k), ∏ i ∈ S, i : ℕ) : ℚ) := by
  unfold H
  rw [Finset.mul_sum]
  push_cast
  refine Finset.sum_bij (fun S _ => Icc 1 n \ S) ?_ ?_ ?_ ?_
  · intro S hS
    rcases mem_powersetCard.mp hS with ⟨hsub, hcard⟩
    rw [mem_powersetCard]
    refine ⟨sdiff_subset, ?_⟩
    rw [card_sdiff_of_subset hsub, Nat.card_Icc, Nat.add_sub_cancel, hcard]
  · intro S₁ hS₁ S₂ hS₂ heq
    have h1 := (mem_powersetCard.mp hS₁).1
    have h2 := (mem_powersetCard.mp hS₂).1
    calc S₁ = Icc 1 n \ (Icc 1 n \ S₁) := (Finset.sdiff_sdiff_eq_self h1).symm
      _ = Icc 1 n \ (Icc 1 n \ S₂) := by rw [heq]
      _ = S₂ := Finset.sdiff_sdiff_eq_self h2
  · intro T hT
    rcases mem_powersetCard.mp hT with ⟨hsub, hcard⟩
    refine ⟨Icc 1 n \ T, ?_, Finset.sdiff_sdiff_eq_self hsub⟩
    rw [mem_powersetCard]
    refine ⟨sdiff_subset, ?_⟩
    rw [card_sdiff_of_subset hsub, Nat.card_Icc, Nat.add_sub_cancel, hcard]
    omega
  · intro S hS
    have hsub := (mem_powersetCard.mp hS).1
    have hprod_all : (n.factorial : ℚ) = ∏ i ∈ Icc 1 n, (i : ℚ) := by
      rw [← prod_Icc_eq_factorial n]; push_cast; rfl
    have hsplit : (∏ i ∈ Icc 1 n \ S, (i : ℚ)) * (∏ i ∈ S, (i : ℚ)) = (n.factorial : ℚ) := by
      rw [hprod_all, Finset.prod_sdiff hsub]
    rw [← hsplit, mul_assoc, ← Finset.prod_mul_distrib]
    have hone : ∏ x ∈ S, (x : ℚ) * (1 / (x : ℚ)) = 1 := by
      apply Finset.prod_eq_one
      intro x hx
      have := mem_Icc.mp (hsub hx)
      have hx0 : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hx0]
    rw [hone, mul_one]

private lemma elem_pos (n m : ℕ) (hm : m ≤ n) :
    0 < ∑ S ∈ (Icc 1 n).powersetCard m, ∏ i ∈ S, i := by
  have hcard : m ≤ (Icc 1 n).card := by rw [Nat.card_Icc]; omega
  obtain ⟨S, hS⟩ := Finset.exists_subset_card_eq hcard
  have hmem : S ∈ (Icc 1 n).powersetCard m := mem_powersetCard.mpr hS
  have hprod : 0 < ∏ i ∈ S, i := Finset.prod_pos (fun i hi => by
    have := mem_Icc.mp (hS.1 hi); omega)
  exact lt_of_lt_of_le hprod
    (Finset.single_le_sum (f := fun T => ∏ i ∈ T, i) (fun _ _ => Nat.zero_le _) hmem)

private lemma factorial_mul_elem_le_sum_pow (s : Finset ℕ) (m : ℕ) :
    m.factorial * ∑ t ∈ s.powersetCard m, ∏ i ∈ t, i ≤ (∑ i ∈ s, i) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, pow_succ', mul_assoc]
    calc (m + 1) * (m.factorial * ∑ t ∈ s.powersetCard (m + 1), ∏ i ∈ t, i)
        = m.factorial * ((m + 1) * ∑ t ∈ s.powersetCard (m + 1), ∏ i ∈ t, i) := by ring
      _ ≤ m.factorial * ((∑ a ∈ s, a) * ∑ u ∈ s.powersetCard m, ∏ i ∈ u, i) := by
          apply Nat.mul_le_mul_left
          have hstep : (m + 1) * ∑ t ∈ s.powersetCard (m + 1), ∏ i ∈ t, i =
              ∑ u ∈ s.powersetCard m, ∑ a ∈ s \ u, a * ∏ i ∈ u, i := by
            have hlhs : (m + 1) * ∑ t ∈ s.powersetCard (m + 1), ∏ i ∈ t, i =
                ∑ t ∈ s.powersetCard (m + 1), ∑ _a ∈ t, ∏ i ∈ t, i := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t ht => ?_
              rw [Finset.sum_const, (mem_powersetCard.mp ht).2, smul_eq_mul]
            rw [hlhs, Finset.sum_sigma', Finset.sum_sigma']
            refine Finset.sum_bij (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
            · rintro ⟨t, a⟩ hp
              simp only [mem_sigma, mem_powersetCard, mem_sdiff] at hp ⊢
              rcases hp with ⟨⟨htsub, htcard⟩, hat⟩
              refine ⟨⟨(erase_subset a t).trans htsub, ?_⟩, htsub hat, notMem_erase a t⟩
              rw [card_erase_of_mem hat, htcard]; omega
            · rintro ⟨t₁, a₁⟩ hp₁ ⟨t₂, a₂⟩ hp₂ heq
              simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
              rcases heq with ⟨her, rfl⟩
              simp only [mem_sigma] at hp₁ hp₂
              have : t₁ = t₂ := by
                rw [← insert_erase hp₁.2, ← insert_erase hp₂.2, her]
              subst this; rfl
            · rintro ⟨u, a⟩ hp
              simp only [mem_sigma, mem_powersetCard, mem_sdiff] at hp
              rcases hp with ⟨⟨husub, hucard⟩, has, hau⟩
              refine ⟨⟨insert a u, a⟩, ?_, ?_⟩
              · simp only [mem_sigma, mem_powersetCard, mem_insert, true_or, and_true]
                refine ⟨insert_subset has husub, ?_⟩
                rw [card_insert_of_notMem hau, hucard]
              · simp [erase_insert hau]
            · rintro ⟨t, a⟩ hp
              simp only [mem_sigma] at hp
              exact (Finset.mul_prod_erase t id hp.2).symm
          rw [hstep]
          have hswap : (∑ u ∈ s.powersetCard m, (∑ a ∈ s, a) * ∏ i ∈ u, i) =
              ∑ u ∈ s.powersetCard m, ∑ a ∈ s, a * ∏ i ∈ u, i := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_mul s id _
          calc ∑ u ∈ s.powersetCard m, ∑ a ∈ s \ u, a * ∏ i ∈ u, i
              ≤ ∑ u ∈ s.powersetCard m, ∑ a ∈ s, a * ∏ i ∈ u, i := by
                refine Finset.sum_le_sum fun u _ =>
                  Finset.sum_le_sum_of_subset sdiff_subset
            _ = ∑ u ∈ s.powersetCard m, (∑ a ∈ s, a) * ∏ i ∈ u, i := hswap.symm
            _ = (∑ a ∈ s, a) * ∑ u ∈ s.powersetCard m, ∏ i ∈ u, i := by
                rw [Finset.mul_sum]
      _ = (∑ a ∈ s, a) * (m.factorial * ∑ u ∈ s.powersetCard m, ∏ i ∈ u, i) := by ring
      _ ≤ (∑ a ∈ s, a) * (∑ i ∈ s, i) ^ m := Nat.mul_le_mul_left _ ih

private lemma pow_v2_dvd_elem (n k : ℕ) (hkn : k ≤ n) (hv : 0 ≤ padicValRat 2 (H n k)) :
    2 ^ (n.factorial.factorization 2) ∣ ∑ S ∈ (Icc 1 n).powersetCard (n - k), ∏ i ∈ S, i := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set N := ∑ S ∈ (Icc 1 n).powersetCard (n - k), ∏ i ∈ S, i
  have hNpos : 0 < N := elem_pos n (n - k) (Nat.sub_le n k)
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hf0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have heq : (n.factorial : ℚ) * H n k = (N : ℚ) := factorial_mul_H_eq_elem n k hkn
  have hH0 : H n k ≠ 0 := by
    intro h0; rw [h0, mul_zero] at heq; exact hN0 heq.symm
  have hval : padicValRat 2 (N : ℚ) = padicValRat 2 (n.factorial : ℚ) + padicValRat 2 (H n k) := by
    rw [← heq, padicValRat.mul hf0 hH0]
  have hle : padicValNat 2 n.factorial ≤ padicValNat 2 N := by
    have h1 : (padicValNat 2 n.factorial : ℤ) ≤ (padicValNat 2 N : ℤ) := by
      rw [← padicValRat.of_nat, ← padicValRat.of_nat, hval]
      linarith
    exact_mod_cast h1
  have hdvd1 : 2 ^ n.factorial.factorization 2 ∣ n.factorial := Nat.ordProj_dvd n.factorial 2
  have hle0 : n.factorial.factorization 2 ≤ padicValNat 2 n.factorial :=
    (padicValNat_dvd_iff_le (Nat.factorial_ne_zero n)).mp hdvd1
  exact (padicValNat_dvd_iff_le hNpos.ne').mpr (hle0.trans hle)

private theorem factorial_ceiling (n k : ℕ) (hkn : k ≤ n) (hv : 0 ≤ padicValRat 2 (H n k)) :
    2 ^ (n.factorial.factorization 2) * (n - k).factorial ≤ (n * (n + 1) / 2) ^ (n - k) := by
  set N := ∑ S ∈ (Icc 1 n).powersetCard (n - k), ∏ i ∈ S, i
  have hNpos : 0 < N := elem_pos n (n - k) (Nat.sub_le n k)
  have hdvd : 2 ^ (n.factorial.factorization 2) ∣ N := pow_v2_dvd_elem n k hkn hv
  have hle1 : 2 ^ (n.factorial.factorization 2) ≤ N := Nat.le_of_dvd hNpos hdvd
  have hle2 : (n - k).factorial * N ≤ (∑ i ∈ Icc 1 n, i) ^ (n - k) :=
    factorial_mul_elem_le_sum_pow (Icc 1 n) (n - k)
  rw [sum_Icc_eq_tri] at hle2
  calc 2 ^ (n.factorial.factorization 2) * (n - k).factorial
      = (n - k).factorial * 2 ^ (n.factorial.factorization 2) := mul_comm _ _
    _ ≤ (n - k).factorial * N := Nat.mul_le_mul_left _ hle1
    _ ≤ (n * (n + 1) / 2) ^ (n - k) := hle2

/-! ### Part 2: Exact 2-adic shell decomposition (Mod-2 Lucas and Mod-4) -/

private lemma card_filter_v2_ge (n s : ℕ) :
    ((Icc 1 n).filter (fun x => s ≤ x.factorization 2)).card = n / 2 ^ s := by
  have hbij : ((Icc 1 n).filter (fun x => s ≤ x.factorization 2)) =
      (Icc 1 (n / 2 ^ s)).image (fun j => 2 ^ s * j) := by
    ext x
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨hx1, hxn⟩, hvs⟩
      have hdvd : 2 ^ s ∣ x :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr hvs
      obtain ⟨j, rfl⟩ := hdvd
      have hpos : 0 < 2 ^ s := by positivity
      refine ⟨j, ⟨?_, ?_⟩, rfl⟩
      · by_contra hj0; push Not at hj0
        have : j = 0 := by omega
        subst this; omega
      · exact (Nat.le_div_iff_mul_le hpos).mpr (by rw [mul_comm]; exact hxn)
    · rintro ⟨j, ⟨hj1, hjn⟩, rfl⟩
      have hpos : 0 < 2 ^ s := by positivity
      have hle : 2 ^ s * j ≤ n := by
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le hpos).mp hjn
      have hge1 : 1 ≤ 2 ^ s * j := Nat.mul_pos hpos (by omega)
      refine ⟨⟨hge1, hle⟩, ?_⟩
      exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp (dvd_mul_right _ _)
  rw [hbij, card_image_of_injective _ (mul_right_injective₀ (by positivity)), Nat.card_Icc,
    Nat.add_sub_cancel]

private lemma card_filter_v2_eq (n s : ℕ) :
    ((Icc 1 n).filter (fun x => x.factorization 2 = s)).card = n / 2 ^ s - n / 2 ^ (s + 1) := by
  set F1 := (Icc 1 n).filter (fun x => s ≤ x.factorization 2)
  set F2 := (Icc 1 n).filter (fun x => s + 1 ≤ x.factorization 2)
  have hsub : F2 ⊆ F1 := by
    intro x hx
    have h1 := mem_filter.mp hx
    exact mem_filter.mpr ⟨h1.1, by omega⟩
  have heq : (Icc 1 n).filter (fun x => x.factorization 2 = s) = F1 \ F2 := by
    ext x
    simp only [F1, F2, mem_filter, mem_sdiff]
    constructor
    · rintro ⟨hx, hvs⟩; exact ⟨⟨hx, by omega⟩, fun h => by omega⟩
    · rintro ⟨⟨hx, hge⟩, hnot⟩
      refine ⟨hx, ?_⟩
      by_contra hne
      exact hnot ⟨hx, by omega⟩
  rw [heq, card_sdiff_of_subset hsub, card_filter_v2_ge, card_filter_v2_ge]

private lemma filter_v2_eq_image_odd (n s : ℕ) :
    (Icc 1 n).filter (fun x => x.factorization 2 = s) =
      (range (n / 2 ^ s - n / 2 ^ (s + 1))).image (fun j => 2 ^ s * (2 * j + 1)) := by
  have hpow : 0 < 2 ^ s := by positivity
  ext x
  simp only [mem_filter, mem_Icc, mem_image, mem_range]
  constructor
  · rintro ⟨⟨hx1, hxn⟩, hvs⟩
    have hdvd : 2 ^ s ∣ x :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr hvs.ge
    obtain ⟨m, rfl⟩ := hdvd
    have hm_odd : ¬ 2 ∣ m := by
      intro h2
      obtain ⟨r, rfl⟩ := h2
      have hdvd2 : 2 ^ (s + 1) ∣ 2 ^ s * (2 * r) := ⟨r, by ring⟩
      have hle2 := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp hdvd2
      omega
    refine ⟨m / 2, ?_, ?_⟩
    · have hmle : m ≤ n / 2 ^ s := (Nat.le_div_iff_mul_le hpow).mpr (by rw [mul_comm]; exact hxn)
      have hdiv : n / 2 ^ (s + 1) = (n / 2 ^ s) / 2 := by
        rw [pow_succ, Nat.div_div_eq_div_mul]
      omega
    · congr 1; omega
  · rintro ⟨j, hj, rfl⟩
    have hdiv : n / 2 ^ (s + 1) = (n / 2 ^ s) / 2 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    have hodd_le : 2 * j + 1 ≤ n / 2 ^ s := by omega
    have hle : 2 ^ s * (2 * j + 1) ≤ n := by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hpow).mp hodd_le
    have hge1 : 1 ≤ 2 ^ s * (2 * j + 1) := Nat.mul_pos hpow (by omega)
    refine ⟨⟨hge1, hle⟩, ?_⟩
    rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
    have h0 : (2 * j + 1).factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by omega)
    omega

private lemma elem_eq_complement_sum (n k : ℕ) (hkn : k ≤ n) :
    ∑ S ∈ (Icc 1 n).powersetCard (n - k), ∏ i ∈ S, i =
      ∑ S ∈ (Icc 1 n).powersetCard k, ∏ i ∈ Icc 1 n \ S, i := by
  refine Finset.sum_bij (fun T _ => Icc 1 n \ T) ?_ ?_ ?_ ?_
  · intro T hT
    rcases mem_powersetCard.mp hT with ⟨hsub, hcard⟩
    rw [mem_powersetCard]
    refine ⟨sdiff_subset, ?_⟩
    rw [card_sdiff_of_subset hsub, Nat.card_Icc, Nat.add_sub_cancel, hcard]; omega
  · intro T₁ hT₁ T₂ hT₂ heq
    have h1 := (mem_powersetCard.mp hT₁).1
    have h2 := (mem_powersetCard.mp hT₂).1
    calc T₁ = Icc 1 n \ (Icc 1 n \ T₁) := (Finset.sdiff_sdiff_eq_self h1).symm
      _ = Icc 1 n \ (Icc 1 n \ T₂) := by rw [heq]
      _ = T₂ := Finset.sdiff_sdiff_eq_self h2
  · intro S hS
    rcases mem_powersetCard.mp hS with ⟨hsub, hcard⟩
    refine ⟨Icc 1 n \ S, ?_, Finset.sdiff_sdiff_eq_self hsub⟩
    rw [mem_powersetCard]
    refine ⟨sdiff_subset, ?_⟩
    rw [card_sdiff_of_subset hsub, Nat.card_Icc, Nat.add_sub_cancel, hcard]
  · intro T hT
    rw [Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hT).1]

private lemma oddPart_mul_pow (x : ℕ) :
    2 ^ (x.factorization 2) * (x / 2 ^ (x.factorization 2)) = x :=
  Nat.mul_div_cancel' (Nat.ordProj_dvd x 2)

private lemma odd_oddPart (x : ℕ) (hx : x ≠ 0) :
    Odd (x / 2 ^ (x.factorization 2)) := by
  rw [Nat.odd_iff]
  by_contra h
  have h2 : 2 ∣ x / 2 ^ (x.factorization 2) := by omega
  obtain ⟨r, hr⟩ := h2
  have hdvd : 2 ^ (x.factorization 2 + 1) ∣ x := by
    refine ⟨r, ?_⟩
    calc x = 2 ^ (x.factorization 2) * (x / 2 ^ (x.factorization 2)) := (oddPart_mul_pow x).symm
      _ = 2 ^ (x.factorization 2) * (2 * r) := by rw [hr]
      _ = 2 ^ (x.factorization 2 + 1) * r := by ring
  have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hx).mp hdvd
  omega

private lemma prod_split_pow_oddPart (T : Finset ℕ) :
    ∏ x ∈ T, x = 2 ^ (∑ x ∈ T, x.factorization 2) * ∏ x ∈ T, (x / 2 ^ (x.factorization 2)) := by
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => (oddPart_mul_pow x).symm

private lemma fact_v2_eq_sum (n : ℕ) :
    n.factorial.factorization 2 = ∑ x ∈ Icc 1 n, x.factorization 2 := by
  rw [← prod_Icc_eq_factorial n, Nat.factorization_prod (fun x hx => by
    have := mem_Icc.mp hx; omega)]
  simp [Finsupp.finsetSum_apply]

/-- Exact deficit identity: `M = ∑_{x ∈ A} v₂(x) + s * (k - #A)` satisfies
`M - ∑_{x ∈ S} v₂(x) = ∑_{x ∈ A \ S} (v₂(x) - s) + ∑_{x ∈ S \ (A ∪ B)} (s - v₂(x))`. -/
private lemma deficit_identity (n k s : ℕ) (S : Finset ℕ)
    (hSsub : S ⊆ Icc 1 n) (hScard : S.card = k) (ha_lt : n / 2 ^ (s + 1) < k) :
    let A := (Icc 1 n).filter (fun x => s + 1 ≤ x.factorization 2)
    let B := (Icc 1 n).filter (fun x => x.factorization 2 = s)
    let M := (∑ x ∈ A, x.factorization 2) + s * (k - A.card)
    (∑ x ∈ S, x.factorization 2) +
      (∑ x ∈ A \ S, (x.factorization 2 - s)) +
      (∑ x ∈ S \ (A ∪ B), (s - x.factorization 2)) = M := by
  intro A B M
  have hAcard : A.card = n / 2 ^ (s + 1) := card_filter_v2_ge n (s + 1)
  have hAk : A.card ≤ k := by omega
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, B, mem_filter] at hxA hxB; omega
  have hS_part : S = (S ∩ A) ∪ (S ∩ B) ∪ (S \ (A ∪ B)) := by
    ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have hD1 : Disjoint (S ∩ A) (S ∩ B) :=
    hAB.mono inter_subset_right inter_subset_right
  have hD2 : Disjoint ((S ∩ A) ∪ (S ∩ B)) (S \ (A ∪ B)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [mem_union, mem_inter, mem_sdiff] at h1 h2
    tauto
  have hS_sum : ∑ x ∈ S, x.factorization 2 =
      (∑ x ∈ S ∩ A, x.factorization 2) + (∑ x ∈ S ∩ B, x.factorization 2) +
      (∑ x ∈ S \ (A ∪ B), x.factorization 2) := by
    conv_lhs => rw [hS_part]
    rw [sum_union hD2, sum_union hD1]
  have hS_card_eq : k = (S ∩ A).card + (S ∩ B).card + (S \ (A ∪ B)).card := by
    rw [← hScard]
    conv_lhs => rw [hS_part]
    rw [card_union_of_disjoint hD2, card_union_of_disjoint hD1]
  have hA_part : A = (S ∩ A) ∪ (A \ S) := by
    ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have hAD : Disjoint (S ∩ A) (A \ S) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [mem_inter, mem_sdiff] at h1 h2; exact h2.2 h1.1
  have hA_sum : ∑ x ∈ A, x.factorization 2 =
      (∑ x ∈ S ∩ A, x.factorization 2) + (∑ x ∈ A \ S, x.factorization 2) := by
    conv_lhs => rw [hA_part]; rw [sum_union hAD]
  have hA_card_split : A.card = (S ∩ A).card + (A \ S).card := by
    conv_lhs => rw [hA_part]; rw [card_union_of_disjoint hAD]
  have hSB_sum : ∑ x ∈ S ∩ B, x.factorization 2 = s * (S ∩ B).card := by
    have : ∀ x ∈ S ∩ B, x.factorization 2 = s := fun x hx => (mem_filter.mp (mem_inter.mp hx).2).2
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
  have hAs_sub : ∑ x ∈ A \ S, (x.factorization 2 - s) + s * (A \ S).card =
      ∑ x ∈ A \ S, x.factorization 2 := by
    rw [show s * (A \ S).card = ∑ _x ∈ A \ S, s by rw [Finset.sum_const, smul_eq_mul, mul_comm]]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hv := (mem_filter.mp (mem_sdiff.mp hx).1).2
    omega
  have hSc_sub : ∑ x ∈ S \ (A ∪ B), x.factorization 2 + ∑ x ∈ S \ (A ∪ B), (s - x.factorization 2) =
      s * (S \ (A ∪ B)).card := by
    rw [← Finset.sum_add_distrib,
      show s * (S \ (A ∪ B)).card = ∑ _x ∈ S \ (A ∪ B), s by rw [Finset.sum_const, smul_eq_mul, mul_comm]]
    refine Finset.sum_congr rfl fun x hx => ?_
    rcases mem_sdiff.mp hx with ⟨hxS, hxAB⟩
    have hxI := hSsub hxS
    have hnotA : ¬ s + 1 ≤ x.factorization 2 := fun h =>
      hxAB (mem_union_left _ (mem_filter.mpr ⟨hxI, h⟩))
    have hnotB : x.factorization 2 ≠ s := fun h =>
      hxAB (mem_union_right _ (mem_filter.mpr ⟨hxI, h⟩))
    omega
  zify [hAk] at hS_sum hS_card_eq hA_sum hA_card_split hSB_sum hAs_sub hSc_sub ⊢
  dsimp only [M]
  zify [hAk]
  nlinarith

private lemma odd_poly_coeff_zmod4 (b t : ℕ) :
    (∑ T ∈ (range b).powersetCard t, ∏ j ∈ T, ((2 * j + 1 : ℕ) : ZMod 4)) =
      if Even t then
        ((-1 : ZMod 4) ^ (t / 2)) * (((b / 2).choose (t / 2) : ℕ) : ZMod 4)
      else if Odd b then
        ((-1 : ZMod 4) ^ (t / 2)) * (((b / 2).choose (t / 2) : ℕ) : ZMod 4)
      else 0 := by
  have hpoly_lhs (s : Finset ℕ) (f : ℕ → ZMod 4) (m : ℕ) :
      (∏ j ∈ s, (1 + Polynomial.C (f j) * Polynomial.X)).coeff m =
        ∑ T ∈ s.powersetCard m, ∏ j ∈ T, f j := by
    induction s using Finset.induction_on generalizing m with
    | empty =>
      cases m with
      | zero => simp
      | succ m =>
        have hem : (∅ : Finset ℕ).powersetCard (m + 1) = ∅ := by
          ext T; simp only [mem_powersetCard, subset_empty, notMem_empty, iff_false]
          rintro ⟨rfl, hc⟩; simp at hc
        rw [hem, sum_empty, Finset.prod_empty, Polynomial.coeff_one]
        simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      cases m with
      | zero =>
        simp [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
      | succ m =>
        rw [add_mul, one_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_mul, ih (m + 1), ih m, Finset.powersetCard_succ_insert ha,
          Finset.sum_union]
        · congr 1
          rw [Finset.sum_image, Finset.mul_sum]
          · refine Finset.sum_congr rfl fun T hT => ?_
            have haT : a ∉ T := fun h => ha ((mem_powersetCard.mp hT).1 h)
            rw [Finset.prod_insert haT]
          · intro T₁ hT₁ T₂ hT₂ heq
            have ha1 : a ∉ T₁ := fun h => ha ((mem_powersetCard.mp hT₁).1 h)
            have ha2 : a ∉ T₂ := fun h => ha ((mem_powersetCard.mp hT₂).1 h)
            calc T₁ = (insert a T₁).erase a := (erase_insert ha1).symm
              _ = (insert a T₂).erase a := by rw [heq]
              _ = T₂ := erase_insert ha2
        · rw [Finset.disjoint_left]
          intro T hT1 hT2
          rcases mem_image.mp hT2 with ⟨U, _, rfl⟩
          exact ha ((mem_powersetCard.mp hT1).1 (mem_insert_self a U))
  have hprod_pair (b : ℕ) :
      ∏ j ∈ range b, (1 + Polynomial.C ((2 * j + 1 : ℕ) : ZMod 4) * Polynomial.X) =
        (1 - Polynomial.X ^ 2) ^ (b / 2) * (1 + Polynomial.X) ^ (b % 2) := by
    induction b using Nat.strong_induction_on with
    | h b ih =>
      match b with
      | 0 => simp
      | 1 => simp
      | b + 2 =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ, ih b (by omega)]
        have h1 : ((2 * b + 1 : ℕ) : ZMod 4) = if Even b then 1 else -1 := by
          rcases Nat.even_or_odd b with ⟨r, rfl⟩ | ⟨r, rfl⟩
          · have hev : Even (r + r) := ⟨r, rfl⟩
            rw [if_pos hev]
            have : (2 * (r + r) + 1 : ℕ) = 4 * r + 1 := by ring
            rw [this]; push_cast
            have h4 : (4 : ZMod 4) = 0 := by decide
            rw [h4, zero_mul, zero_add]
          · have hno : ¬ Even (2 * r + 1) := by intro ⟨u, hu⟩; omega
            rw [if_neg hno]
            have : (2 * (2 * r + 1) + 1 : ℕ) = 4 * r + 3 := by ring
            rw [this]; push_cast
            have h4 : (4 : ZMod 4) = 0 := by decide
            have h3 : (3 : ZMod 4) = -1 := by decide
            rw [h4, zero_mul, zero_add, h3]
        have h2 : ((2 * (b + 1) + 1 : ℕ) : ZMod 4) = if Even b then -1 else 1 := by
          rcases Nat.even_or_odd b with ⟨r, rfl⟩ | ⟨r, rfl⟩
          · have hev : Even (r + r) := ⟨r, rfl⟩
            rw [if_pos hev]
            have : (2 * (r + r + 1) + 1 : ℕ) = 4 * r + 3 := by ring
            rw [this]; push_cast
            have h4 : (4 : ZMod 4) = 0 := by decide
            have h3 : (3 : ZMod 4) = -1 := by decide
            rw [h4, zero_mul, zero_add, h3]
          · have hno : ¬ Even (2 * r + 1) := by intro ⟨u, hu⟩; omega
            rw [if_neg hno]
            have : (2 * (2 * r + 1 + 1) + 1 : ℕ) = 4 * (r + 1) + 1 := by ring
            rw [this]; push_cast
            have h4 : (4 : ZMod 4) = 0 := by decide
            rw [h4, zero_mul, zero_add]
        have hpair : (1 + Polynomial.C ((2 * b + 1 : ℕ) : ZMod 4) * Polynomial.X) *
            (1 + Polynomial.C ((2 * (b + 1) + 1 : ℕ) : ZMod 4) * Polynomial.X) =
            1 - Polynomial.X ^ 2 := by
          rw [h1, h2]
          split_ifs <;> simp <;> ring
        rw [mul_assoc, hpair]
        have hd : (b + 2) / 2 = b / 2 + 1 := by omega
        have hm : (b + 2) % 2 = b % 2 := by omega
        rw [hd, hm, pow_succ]
        ring
  rw [← hpoly_lhs, hprod_pair]
  have hcoeff_pow (m r : ℕ) :
      ((1 - Polynomial.X ^ 2 : Polynomial (ZMod 4)) ^ m).coeff r =
        if Even r then (-1 : ZMod 4) ^ (r / 2) * ((m.choose (r / 2) : ℕ) : ZMod 4) else 0 := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    simp only [one_pow, mul_one, Polynomial.finsetSum_coeff]
    have hterm (i : ℕ) :
        ((-Polynomial.X ^ 2 : Polynomial (ZMod 4)) ^ i * (m.choose i : Polynomial (ZMod 4))).coeff r =
          if 2 * i = r then (-1 : ZMod 4) ^ i * ((m.choose i : ℕ) : ZMod 4) else 0 := by
      have hneg : (-Polynomial.X ^ 2 : Polynomial (ZMod 4)) ^ i =
          Polynomial.C ((-1 : ZMod 4) ^ i) * Polynomial.X ^ (2 * i) := by
        rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul, mul_comm 2 i]
        simp [Polynomial.C_pow]
      rw [hneg, mul_right_comm, ← Polynomial.C_eq_natCast, ← Polynomial.C_mul,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with h1 h2
      · simp
      · omega
      · omega
      · simp
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    by_cases hr : Even r
    · simp only [hr, ↓reduceIte]
      rcases hr with ⟨u, rfl⟩
      have hu2 : (u + u) / 2 = u := by omega
      rw [hu2]
      by_cases hum : u ≤ m
      · rw [Finset.sum_eq_single u]
        · simp [two_mul]
        · intro i _ hiu
          have : 2 * i ≠ u + u := by omega
          simp [this]
        · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
        apply Finset.sum_eq_zero
        intro i hi
        have := mem_range.mp hi
        have : 2 * i ≠ u + u := by omega
        simp [this]
    · simp only [hr, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro i _
      have : 2 * i ≠ r := by
        intro h; exact hr ⟨i, by omega⟩
      simp [this]
  by_cases hbmod : b % 2 = 0
  · have hnotodd : ¬ Odd b := by rw [Nat.odd_iff]; omega
    rw [hbmod, pow_zero, mul_one, hcoeff_pow]
    by_cases ht : Even t <;> simp [ht, hnotodd]
  · have hbm1 : b % 2 = 1 := by omega
    have hodd : Odd b := Nat.odd_iff.mpr hbm1
    rw [hbm1, pow_one, mul_add, mul_one, Polynomial.coeff_add]
    cases t with
    | zero =>
      simp [hcoeff_pow]
    | succ t =>
      rw [Polynomial.coeff_mul_X, hcoeff_pow, hcoeff_pow]
      by_cases ht : Even (t + 1)
      · simp only [ht, ↓reduceIte]
        have ht' : ¬ Even t := by
          rcases ht with ⟨u, hu⟩; intro ⟨v, hv⟩; omega
        simp [ht']
      · simp only [ht, hodd, ↓reduceIte]
        have ht' : Even t := by
          rcases Nat.even_or_odd t with h | ⟨u, rfl⟩
          · exact h
          · exact absurd ⟨u + 1, by omega⟩ ht
        have hdiv : t / 2 = (t + 1) / 2 := by
          rcases ht' with ⟨u, rfl⟩; omega
        simp [ht', hdiv]

/-- Core shell identity: for `n / 2^(s+1) < k ≤ n / 2^s` and `2 ≤ k`, `k + 2 ≤ n`,
if `0 ≤ padicValRat 2 (H n k)` then BOTH:
- `2 ∣ b.choose t` (Lucas mod-2), AND
- the exact mod-4 shell residue vanishes in `ZMod 4`. -/
private theorem shell_mod2_mod4 (n k s : ℕ) (hk : 2 ≤ k) (hkn : k + 2 ≤ n)
    (hlo : n / 2 ^ (s + 1) < k) (hhi : k ≤ n / 2 ^ s)
    (hv : 0 ≤ padicValRat 2 (H n k)) :
    let a := n / 2 ^ (s + 1)
    let b := n / 2 ^ s - a
    let t := k - a
    let a1 := a - n / 2 ^ (s + 2)
    let clow := if 1 ≤ s then n / 2 ^ (s - 1) - n / 2 ^ s else 0
    2 ∣ b.choose t ∧
      (if Even t then ((-1 : ZMod 4) ^ (t / 2)) * (((b / 2).choose (t / 2) : ℕ) : ZMod 4)
       else if Odd b then ((-1 : ZMod 4) ^ (t / 2)) * (((b / 2).choose (t / 2) : ℕ) : ZMod 4)
       else 0) +
      (2 : ZMod 4) * ((a1 * b.choose (t + 1) + clow * b.choose (t - 1) : ℕ) : ZMod 4) = 0 := by
  intro a b t a1 clow
  set I := Icc 1 n
  set A := I.filter (fun x => s + 1 ≤ x.factorization 2)
  set B := I.filter (fun x => x.factorization 2 = s)
  set A1 := I.filter (fun x => x.factorization 2 = s + 1)
  set Clow := if 1 ≤ s then I.filter (fun x => x.factorization 2 = s - 1) else ∅
  have hAcard : A.card = a := card_filter_v2_ge n (s + 1)
  have hBcard : B.card = b := card_filter_v2_eq n s
  have hA1card : A1.card = a1 := card_filter_v2_eq n (s + 1)
  have hClowcard : Clow.card = clow := by
    by_cases hs : 1 ≤ s
    · simp only [Clow, clow, hs, ↓reduceIte]
      rw [card_filter_v2_eq n (s - 1), show s - 1 + 1 = s by omega]
    · simp only [Clow, clow, hs, ↓reduceIte, card_empty]
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hxA hxB
    simp only [A, B, mem_filter] at hxA hxB; omega
  set M := (∑ x ∈ A, x.factorization 2) + s * t
  set V := n.factorial.factorization 2
  have hV_eq : V = ∑ x ∈ I, x.factorization 2 := fact_v2_eq_sum n
  have hM_ge2 : 2 ≤ M := by
    by_cases hs0 : s = 0
    · subst hs0
      have ha_ge : 2 ≤ a := by dsimp only [a]; omega
      have hsum_ge : A.card ≤ ∑ x ∈ A, x.factorization 2 := by
        calc A.card = ∑ _x ∈ A, 1 := by simp
          _ ≤ ∑ x ∈ A, x.factorization 2 :=
            Finset.sum_le_sum fun x hx => (mem_filter.mp hx).2
      dsimp only [M]; omega
    · by_cases ha0 : a = 0
      · have ht_ge : 2 ≤ t := by dsimp only [t]; omega
        have : 1 * 2 ≤ s * t := Nat.mul_le_mul (by omega) ht_ge
        dsimp only [M]; omega
      · have hA_nonempty : A.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨x0, hx0⟩ := hA_nonempty
        have hx0v : s + 1 ≤ x0.factorization 2 := (mem_filter.mp hx0).2
        have hsum_ge : s + 1 ≤ ∑ x ∈ A, x.factorization 2 :=
          hx0v.trans (Finset.single_le_sum (f := fun x => x.factorization 2)
            (fun _ _ => Nat.zero_le _) hx0)
        dsimp only [M]; omega
  have hM_le_V : M ≤ V := by
    have ht_le_b : t ≤ B.card := by rw [hBcard]; dsimp only [t, b, a]; omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq ht_le_b
    have hdisjAT : Disjoint A T := hAB.mono_right hTsub
    have hATsub : A ∪ T ⊆ I := union_subset (filter_subset _ _) (hTsub.trans (filter_subset _ _))
    have hTsum : ∑ x ∈ T, x.factorization 2 = s * t := by
      have : ∀ x ∈ T, x.factorization 2 = s := fun x hx => (mem_filter.mp (hTsub hx)).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, hTcard, smul_eq_mul, mul_comm]
    rw [hV_eq]
    calc M = ∑ x ∈ A ∪ T, x.factorization 2 := by
            rw [sum_union hdisjAT, hTsum]
      _ ≤ ∑ x ∈ I, x.factorization 2 := Finset.sum_le_sum_of_subset hATsub
  let oddPart (x : ℕ) := x / 2 ^ (x.factorization 2)
  let uProd (S : Finset ℕ) := ∏ x ∈ S, oddPart x
  let w (S : Finset ℕ) := ∑ x ∈ S, x.factorization 2
  have hdef (S : Finset ℕ) (hS : S ∈ I.powersetCard k) :
      w S + (∑ x ∈ A \ S, (x.factorization 2 - s)) + (∑ x ∈ S \ (A ∪ B), (s - x.factorization 2)) = M := by
    rcases mem_powersetCard.mp hS with ⟨hsub, hcard⟩
    have h0 := deficit_identity n k s S hsub hcard hlo
    dsimp only at h0
    change w S + (∑ x ∈ A \ S, (x.factorization 2 - s)) + (∑ x ∈ S \ (A ∪ B), (s - x.factorization 2)) =
      (∑ x ∈ A, x.factorization 2) + s * (k - A.card) at h0
    rw [hAcard] at h0
    exact h0
  have hw_le (S : Finset ℕ) (hS : S ∈ I.powersetCard k) : w S ≤ M := by
    have := hdef S hS; omega
  have hV_split (S : Finset ℕ) (hS : S ∈ I.powersetCard k) :
      ∑ x ∈ I \ S, x.factorization 2 = V - w S := by
    have hsub := (mem_powersetCard.mp hS).1
    have hs := Finset.sum_sdiff hsub (f := fun x => x.factorization 2)
    change (∑ x ∈ I \ S, x.factorization 2) + w S = ∑ x ∈ I, x.factorization 2 at hs
    rw [← hV_eq] at hs
    omega
  set R := ∑ S ∈ I.powersetCard k, 2 ^ (M - w S) * uProd (I \ S)
  have hN_eq : ∑ S ∈ I.powersetCard (n - k), ∏ i ∈ S, i = 2 ^ (V - M) * R := by
    rw [elem_eq_complement_sum n k (by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [prod_split_pow_oddPart (I \ S), hV_split S hS, ← mul_assoc, ← pow_add]
    have hle := hw_le S hS
    have hexp : V - M + (M - w S) = V - w S := by omega
    rw [hexp]
  have hdvdN : 2 ^ V ∣ 2 ^ (V - M) * R := by
    rw [← hN_eq]; exact pow_v2_dvd_elem n k (by omega) hv
  have h2M_dvd_R : 2 ^ M ∣ R := by
    have hVsplit : 2 ^ V = 2 ^ (V - M) * 2 ^ M := by
      rw [← pow_add, Nat.sub_add_cancel hM_le_V]
    rw [hVsplit] at hdvdN
    exact (Nat.mul_dvd_mul_iff_left (by positivity)).mp hdvdN
  have h4_dvd_R : 4 ∣ R := (pow_dvd_pow 2 hM_ge2).trans h2M_dvd_R
  set Q := uProd I
  have hodd_uProd (T : Finset ℕ) (hT : T ⊆ I) : Odd (uProd T) := by
    refine Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one fun x hx => ?_
    exact odd_oddPart x (by have := mem_Icc.mp (hT hx); omega)
  have hQodd : Odd Q := hodd_uProd I Subset.rfl
  have huAodd : Odd (uProd A) := hodd_uProd A (filter_subset _ _)
  have hodd_sq_zmod4 (m : ℕ) (hm : Odd m) : ((m : ZMod 4) * (m : ZMod 4)) = 1 := by
    rcases hm with ⟨r, rfl⟩
    push_cast
    have h4 : (4 : ZMod 4) = 0 := by decide
    calc ((2 : ZMod 4) * r + 1) * ((2 : ZMod 4) * r + 1)
        = (4 : ZMod 4) * (r * r + r) + 1 := by ring
      _ = 1 := by rw [h4, zero_mul, zero_add]
  have hodd_mul_two_zmod4 (m : ℕ) (hm : Odd m) : (2 : ZMod 4) * (m : ZMod 4) = 2 := by
    rcases hm with ⟨r, rfl⟩
    push_cast
    have h4 : (4 : ZMod 4) = 0 := by decide
    calc (2 : ZMod 4) * ((2 : ZMod 4) * r + 1) = (4 : ZMod 4) * r + 2 := by ring
      _ = 2 := by rw [h4, zero_mul, zero_add]
  have hR0 : ((Q * uProd A * R : ℕ) : ZMod 4) = 0 := by
    have : 4 ∣ Q * uProd A * R := dvd_mul_of_dvd_right h4_dvd_R _
    exact (ZMod.natCast_eq_zero_iff _ 4).mpr this
  set P := I.powersetCard k
  set P0 := P.filter (fun S => M - w S = 0)
  set P1 := P.filter (fun S => M - w S = 1)
  have hP01_disj : Disjoint P0 P1 := by
    rw [Finset.disjoint_left]; intro S h0 h1
    simp only [P0, P1, mem_filter] at h0 h1; omega
  have hsum_split : (R : ZMod 4) =
      (∑ S ∈ P0, (uProd (I \ S) : ZMod 4)) +
      (2 : ZMod 4) * (∑ S ∈ P1, (uProd (I \ S) : ZMod 4)) := by
    dsimp only [R]
    push_cast
    rw [← Finset.sum_subset (union_subset (filter_subset (fun S => M - w S = 0) P)
      (filter_subset (fun S => M - w S = 1) P))]
    · rw [Finset.sum_union hP01_disj, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun S hS => ?_
        rw [(mem_filter.mp hS).2]; simp
      · refine Finset.sum_congr rfl fun S hS => ?_
        rw [(mem_filter.mp hS).2]; simp
    · intro S hSP hnot
      have hge2 : 2 ≤ M - w S := by
        simp only [mem_union, mem_filter] at hnot
        have h1 : M - w S ≠ 0 := fun h => hnot (Or.inl ⟨hSP, h⟩)
        have h2 : M - w S ≠ 1 := fun h => hnot (Or.inr ⟨hSP, h⟩)
        omega
      have hd4 : 4 ∣ 2 ^ (M - w S) := pow_dvd_pow 2 hge2
      have hz : ((2 ^ (M - w S) : ℕ) : ZMod 4) = 0 := (ZMod.natCast_eq_zero_iff _ 4).mpr hd4
      push_cast at hz ⊢
      rw [hz, zero_mul]
  have hP0_eq : P0 = (B.powersetCard t).image (fun T => A ∪ T) := by
    ext S
    simp only [P0, P, mem_filter, mem_powersetCard, mem_image]
    constructor
    · rintro ⟨⟨hSsub, hScard⟩, hdef0⟩
      have hd := hdef S (mem_powersetCard.mpr ⟨hSsub, hScard⟩)
      have hAs0 : ∑ x ∈ A \ S, (x.factorization 2 - s) = 0 := by omega
      have hSc0 : ∑ x ∈ S \ (A ∪ B), (s - x.factorization 2) = 0 := by omega
      have hA_sub_S : A ⊆ S := by
        intro x hxA
        by_contra hxS
        have hxmem : x ∈ A \ S := mem_sdiff.mpr ⟨hxA, hxS⟩
        have hpos : 0 < x.factorization 2 - s := by
          have := (mem_filter.mp hxA).2; omega
        have := Finset.single_le_sum (f := fun y => y.factorization 2 - s)
          (fun _ _ => Nat.zero_le _) hxmem
        omega
      have hS_sub_AB : S ⊆ A ∪ B := by
        intro x hxS
        by_contra hxAB
        have hxmem : x ∈ S \ (A ∪ B) := mem_sdiff.mpr ⟨hxS, hxAB⟩
        have hxI := hSsub hxS
        have hnotA : ¬ s + 1 ≤ x.factorization 2 := fun h =>
          hxAB (mem_union_left _ (mem_filter.mpr ⟨hxI, h⟩))
        have hnotB : x.factorization 2 ≠ s := fun h =>
          hxAB (mem_union_right _ (mem_filter.mpr ⟨hxI, h⟩))
        have hpos : 0 < s - x.factorization 2 := by omega
        have := Finset.single_le_sum (f := fun y => s - y.factorization 2)
          (fun _ _ => Nat.zero_le _) hxmem
        omega
      refine ⟨S \ A, ⟨?_, ?_⟩, union_sdiff_of_subset hA_sub_S⟩
      · intro x hx
        rcases mem_sdiff.mp hx with ⟨hxS, hxA⟩
        rcases mem_union.mp (hS_sub_AB hxS) with h | h
        · exact absurd h hxA
        · exact h
      · rw [card_sdiff_of_subset hA_sub_S, hScard, hAcard]
    · rintro ⟨T, ⟨hTsub, hTcard⟩, rfl⟩
      have hdisj : Disjoint A T := hAB.mono_right hTsub
      have hsub : A ∪ T ⊆ I := union_subset (filter_subset _ _) (hTsub.trans (filter_subset _ _))
      have hcard : (A ∪ T).card = k := by
        rw [card_union_of_disjoint hdisj, hAcard, hTcard]; dsimp only [t]; omega
      refine ⟨⟨hsub, hcard⟩, ?_⟩
      have hd := hdef (A ∪ T) (mem_powersetCard.mpr ⟨hsub, hcard⟩)
      have h1 : A \ (A ∪ T) = ∅ := sdiff_eq_empty_iff_subset.mpr subset_union_left
      have h2 : (A ∪ T) \ (A ∪ B) = ∅ := by
        ext x; simp only [mem_sdiff, mem_union, notMem_empty, iff_false]
        rintro ⟨hA | hT, hno⟩
        · exact hno (Or.inl hA)
        · exact hno (Or.inr (hTsub hT))
      rw [h1, h2] at hd; simp at hd; omega
  have hP0_zmod4 :
      ((Q * uProd A : ℕ) : ZMod 4) * (∑ S ∈ P0, (uProd (I \ S) : ZMod 4)) =
        ∑ T ∈ (range b).powersetCard t, ∏ j ∈ T, ((2 * j + 1 : ℕ) : ZMod 4) := by
    rw [hP0_eq, Finset.sum_image, Finset.mul_sum]
    · have hBimg : B = (range b).image (fun j => 2 ^ s * (2 * j + 1)) :=
        filter_v2_eq_image_odd n s
      have hinj_odd : Function.Injective (fun j : ℕ => 2 ^ s * (2 * j + 1)) := by
        intro j₁ j₂ heq
        have := mul_right_injective₀ (show 2 ^ s ≠ 0 by positivity) heq
        omega
      refine Finset.sum_bij (fun T _ => (range b).filter (fun j => 2 ^ s * (2 * j + 1) ∈ T))
        ?_ ?_ ?_ ?_
      · intro T hT
        rcases mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
        rw [mem_powersetCard]
        refine ⟨filter_subset _ _, ?_⟩
        have hmap : ((range b).filter (fun j => 2 ^ s * (2 * j + 1) ∈ T)).image
            (fun j => 2 ^ s * (2 * j + 1)) = T := by
          ext x; simp only [mem_image, mem_filter]
          constructor
          · rintro ⟨j, ⟨_, hx⟩, rfl⟩; exact hx
          · intro hx
            have hxB : x ∈ B := hTsub hx
            rw [hBimg, mem_image] at hxB
            rcases hxB with ⟨j, hj, rfl⟩
            exact ⟨j, ⟨hj, hx⟩, rfl⟩
        rw [← card_image_of_injective _ hinj_odd, hmap, hTcard]
      · intro T₁ hT₁ T₂ hT₂ heq
        have h1 := (mem_powersetCard.mp hT₁).1
        have h2 := (mem_powersetCard.mp hT₂).1
        ext x
        by_cases hxB : x ∈ B
        · rw [hBimg, mem_image] at hxB
          rcases hxB with ⟨j, hj, rfl⟩
          have := Finset.ext_iff.mp heq j
          simp only [mem_filter, hj, true_and] at this
          exact this
        · exact iff_of_false (fun h => hxB (h1 h)) (fun h => hxB (h2 h))
      · intro U hU
        rcases mem_powersetCard.mp hU with ⟨hUsub, hUcard⟩
        refine ⟨U.image (fun j => 2 ^ s * (2 * j + 1)), ?_, ?_⟩
        · rw [mem_powersetCard]
          refine ⟨?_, ?_⟩
          · rw [hBimg]; exact image_subset_image hUsub
          · rw [card_image_of_injective _ hinj_odd, hUcard]
        · ext j
          simp only [mem_filter, mem_image]
          constructor
          · rintro ⟨_, ⟨i, hi, heq⟩⟩; rw [← hinj_odd heq]; exact hi
          · intro hj; exact ⟨hUsub hj, ⟨j, hj, rfl⟩⟩
      · intro T hT
        rcases mem_powersetCard.mp hT with ⟨hTsub, _⟩
        have hdisj : Disjoint A T := hAB.mono_right hTsub
        have hATsub : A ∪ T ⊆ I := union_subset (filter_subset _ _) (hTsub.trans (filter_subset _ _))
        have hQsplit : uProd (I \ (A ∪ T)) * (uProd A * uProd T) = Q := by
          dsimp only [Q, uProd]
          rw [← Finset.prod_union hdisj, Finset.prod_sdiff hATsub]
        have huTodd : Odd (uProd T) := hodd_uProd T (hTsub.trans (filter_subset _ _))
        have hmul_eq : ((Q * uProd A : ℕ) : ZMod 4) * (uProd (I \ (A ∪ T)) : ZMod 4) =
            (uProd T : ZMod 4) := by
          have h1 : (Q : ZMod 4) * (uProd A : ZMod 4) * (uProd (I \ (A ∪ T)) : ZMod 4) *
              (uProd T : ZMod 4) = 1 := by
            have hQz : (uProd (I \ (A ∪ T)) : ZMod 4) * ((uProd A : ZMod 4) * (uProd T : ZMod 4)) =
                (Q : ZMod 4) := by
              simpa [Nat.cast_mul] using congrArg (Nat.cast (R := ZMod 4)) hQsplit
            calc (Q : ZMod 4) * (uProd A : ZMod 4) * (uProd (I \ (A ∪ T)) : ZMod 4) *
                  (uProd T : ZMod 4)
                = (Q : ZMod 4) * ((uProd (I \ (A ∪ T)) : ZMod 4) *
                  ((uProd A : ZMod 4) * (uProd T : ZMod 4))) := by ring
              _ = (Q : ZMod 4) * (Q : ZMod 4) := by rw [hQz]
              _ = 1 := hodd_sq_zmod4 Q hQodd
          have h2 := hodd_sq_zmod4 (uProd T) huTodd
          push_cast
          calc (Q : ZMod 4) * (uProd A : ZMod 4) * (uProd (I \ (A ∪ T)) : ZMod 4)
              = (Q : ZMod 4) * (uProd A : ZMod 4) * (uProd (I \ (A ∪ T)) : ZMod 4) *
                ((uProd T : ZMod 4) * (uProd T : ZMod 4)) := by rw [h2, mul_one]
            _ = ((Q : ZMod 4) * (uProd A : ZMod 4) * (uProd (I \ (A ∪ T)) : ZMod 4) *
                (uProd T : ZMod 4)) * (uProd T : ZMod 4) := by ring
            _ = (uProd T : ZMod 4) := by rw [h1, one_mul]
        rw [hmul_eq]
        have hmap : ((range b).filter (fun j => 2 ^ s * (2 * j + 1) ∈ T)).image
            (fun j => 2 ^ s * (2 * j + 1)) = T := by
          ext x; simp only [mem_image, mem_filter]
          constructor
          · rintro ⟨j, ⟨_, hx⟩, rfl⟩; exact hx
          · intro hx
            have hxB : x ∈ B := hTsub hx
            rw [hBimg, mem_image] at hxB
            rcases hxB with ⟨j, hj, rfl⟩
            exact ⟨j, ⟨hj, hx⟩, rfl⟩
        dsimp only [uProd]
        conv_lhs => rw [← hmap]
        rw [Finset.prod_image (fun i _ j _ h => hinj_odd h)]
        push_cast
        refine Finset.prod_congr rfl fun j _ => ?_
        have hfv : (2 ^ s * (2 * j + 1)).factorization 2 = s := by
          rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd (by omega), add_zero]
        dsimp only [oddPart]
        rw [hfv, Nat.mul_div_cancel_left _ (by positivity)]
        push_cast; rfl
    · intro T₁ hT₁ T₂ hT₂ heq
      dsimp only at heq
      have h1 := hAB.mono_right (mem_powersetCard.mp hT₁).1
      have h2 := hAB.mono_right (mem_powersetCard.mp hT₂).1
      calc T₁ = (A ∪ T₁) \ A := (union_sdiff_cancel_left h1).symm
        _ = (A ∪ T₂) \ A := by rw [heq]
        _ = T₂ := union_sdiff_cancel_left h2
  have hP1_card : P1.card = a1 * b.choose (t + 1) + clow * b.choose (t - 1) := by
    set P1A := P1.filter (fun S => (A \ S).Nonempty)
    set P1C := P1.filter (fun S => A ⊆ S)
    have hP1_part : P1 = P1A ∪ P1C := by
      ext S
      simp only [P1A, P1C, mem_union, mem_filter]
      constructor
      · intro hS
        by_cases hAS : A ⊆ S
        · exact Or.inr ⟨hS, hAS⟩
        · exact Or.inl ⟨hS, Finset.nonempty_iff_ne_empty.mpr (by
            intro he; exact hAS (sdiff_eq_empty_iff_subset.mp he))⟩
      · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
    have hP1_disj : Disjoint P1A P1C := by
      rw [Finset.disjoint_left]; intro S h1 h2
      have hne := (mem_filter.mp h1).2
      have hsub := (mem_filter.mp h2).2
      exact Finset.nonempty_iff_ne_empty.mp hne (sdiff_eq_empty_iff_subset.mpr hsub)
    rw [hP1_part, card_union_of_disjoint hP1_disj]
    congr 1
    · have hP1A_eq : P1A = (A1 ×ˢ B.powersetCard (t + 1)).image (fun p => A.erase p.1 ∪ p.2) := by
        ext S
        simp only [P1A, P1, P, mem_filter, mem_powersetCard, mem_image, mem_product]
        constructor
        · rintro ⟨⟨⟨hSsub, hScard⟩, hdef1⟩, ⟨x, hxAS⟩⟩
          have hd := hdef S (mem_powersetCard.mpr ⟨hSsub, hScard⟩)
          have hpos_x : 1 ≤ x.factorization 2 - s := by
            have := (mem_filter.mp (mem_sdiff.mp hxAS).1).2; omega
          have hAs_ge1 : 1 ≤ ∑ y ∈ A \ S, (y.factorization 2 - s) :=
            hpos_x.trans (Finset.single_le_sum (f := fun y => y.factorization 2 - s)
              (fun _ _ => Nat.zero_le _) hxAS)
          have hAs_eq1 : ∑ y ∈ A \ S, (y.factorization 2 - s) = 1 := by omega
          have hSc_eq0 : ∑ y ∈ S \ (A ∪ B), (s - y.factorization 2) = 0 := by omega
          have hAS_sing : A \ S = {x} := by
            ext y
            simp only [mem_singleton]
            constructor
            · intro hy
              by_contra hyx
              have hypos : 1 ≤ y.factorization 2 - s := by
                have := (mem_filter.mp (mem_sdiff.mp hy).1).2; omega
              have hpair : {x, y} ⊆ A \ S := by
                intro z hz; simp only [mem_insert, mem_singleton] at hz
                rcases hz with rfl | rfl <;> assumption
              have h2 : 2 ≤ ∑ z ∈ A \ S, (z.factorization 2 - s) := by
                calc 2 ≤ (x.factorization 2 - s) + (y.factorization 2 - s) := by omega
                  _ = ∑ z ∈ ({x, y} : Finset ℕ), (z.factorization 2 - s) := by
                      rw [sum_pair (Ne.symm hyx)]
                  _ ≤ ∑ z ∈ A \ S, (z.factorization 2 - s) := Finset.sum_le_sum_of_subset hpair
              omega
            · rintro rfl; exact hxAS
          have hxA1 : x ∈ A1 := by
            rw [hAS_sing, sum_singleton] at hAs_eq1
            have hxA := (mem_sdiff.mp hxAS).1
            simp only [A, A1, mem_filter] at hxA ⊢
            exact ⟨hxA.1, by omega⟩
          have hS_sub_AB : S ⊆ A ∪ B := by
            intro y hyS
            by_contra hyAB
            have hymem : y ∈ S \ (A ∪ B) := mem_sdiff.mpr ⟨hyS, hyAB⟩
            have hyI := hSsub hyS
            have hnotA : ¬ s + 1 ≤ y.factorization 2 := fun h =>
              hyAB (mem_union_left _ (mem_filter.mpr ⟨hyI, h⟩))
            have hnotB : y.factorization 2 ≠ s := fun h =>
              hyAB (mem_union_right _ (mem_filter.mpr ⟨hyI, h⟩))
            have := Finset.single_le_sum (f := fun z => s - z.factorization 2)
              (fun _ _ => Nat.zero_le _) hymem
            omega
          have hAe_sub_S : A.erase x ⊆ S := by
            intro y hy
            rcases mem_erase.mp hy with ⟨hyx, hyA⟩
            by_contra hyS
            have : y ∈ A \ S := mem_sdiff.mpr ⟨hyA, hyS⟩
            rw [hAS_sing, mem_singleton] at this
            exact hyx this
          have hxnotS : x ∉ S := (mem_sdiff.mp hxAS).2
          have hAe_card : (A.erase x).card = a - 1 := by
            rw [card_erase_of_mem (mem_sdiff.mp hxAS).1, hAcard]
          refine ⟨(x, S \ A), ⟨hxA1, ?_, ?_⟩, ?_⟩
          · intro y hy
            rcases mem_sdiff.mp hy with ⟨hyS, hyA⟩
            rcases mem_union.mp (hS_sub_AB hyS) with h | h
            · exact absurd h hyA
            · exact h
          · have hSA : S \ A = S \ A.erase x := by
              ext y; simp only [mem_sdiff, mem_erase]
              constructor
              · rintro ⟨hyS, hyA⟩; exact ⟨hyS, fun h => hyA h.2⟩
              · rintro ⟨hyS, hyne⟩; exact ⟨hyS, fun hyA => hyne ⟨fun h => hxnotS (h ▸ hyS), hyA⟩⟩
            rw [hSA, card_sdiff_of_subset hAe_sub_S, hScard, hAe_card]
            have ha1_pos : 1 ≤ a := by
              rw [← hAcard]; exact Finset.card_pos.mpr ⟨x, (mem_sdiff.mp hxAS).1⟩
            dsimp only [t]; omega
          · ext y
            simp only [mem_union, mem_erase, mem_sdiff]
            constructor
            · rintro (⟨hyx, hyA⟩ | ⟨hyS, _⟩)
              · exact hAe_sub_S (mem_erase.mpr ⟨hyx, hyA⟩)
              · exact hyS
            · intro hyS
              by_cases hyA : y ∈ A
              · exact Or.inl ⟨fun h => hxnotS (h ▸ hyS), hyA⟩
              · exact Or.inr ⟨hyS, hyA⟩
        · rintro ⟨⟨x, T⟩, ⟨hxA1, hTsub, hTcard⟩, rfl⟩
          have hxA : x ∈ A := by
            have h1 := mem_filter.mp hxA1
            exact mem_filter.mpr ⟨h1.1, h1.2.ge⟩
          have hdisj : Disjoint (A.erase x) T :=
            (hAB.mono_left (erase_subset x A)).mono_right hTsub
          have hsub : A.erase x ∪ T ⊆ I :=
            union_subset ((erase_subset x A).trans (filter_subset _ _)) (hTsub.trans (filter_subset _ _))
          have ha1_pos : 1 ≤ a := by rw [← hAcard]; exact Finset.card_pos.mpr ⟨x, hxA⟩
          have hcard : (A.erase x ∪ T).card = k := by
            rw [card_union_of_disjoint hdisj, card_erase_of_mem hxA, hAcard, hTcard]
            dsimp only [t]; omega
          have hxnotT : x ∉ T := fun h => Finset.disjoint_left.mp hAB hxA (hTsub h)
          have hAS : A \ (A.erase x ∪ T) = {x} := by
            ext y; simp only [mem_sdiff, mem_union, mem_erase, mem_singleton]
            constructor
            · rintro ⟨hyA, hno⟩
              by_contra hyx; exact hno (Or.inl ⟨hyx, hyA⟩)
            · rintro rfl; exact ⟨hxA, fun h => by rcases h with ⟨h, _⟩ | h; exact h rfl; exact hxnotT h⟩
          have hSC : (A.erase x ∪ T) \ (A ∪ B) = ∅ := by
            ext y; simp only [mem_sdiff, mem_union, mem_erase, notMem_empty, iff_false]
            rintro ⟨⟨_, hyA⟩ | hyT, hno⟩
            · exact hno (Or.inl hyA)
            · exact hno (Or.inr (hTsub hyT))
          have hd := hdef (A.erase x ∪ T) (mem_powersetCard.mpr ⟨hsub, hcard⟩)
          have hxv : x.factorization 2 = s + 1 := (mem_filter.mp hxA1).2
          rw [hAS, hSC, sum_singleton, sum_empty, hxv, add_zero] at hd
          have hdef1 : M - w (A.erase x ∪ T) = 1 := by omega
          refine ⟨⟨⟨hsub, hcard⟩, hdef1⟩, ⟨x, by rw [hAS]; exact mem_singleton_self x⟩⟩
      rw [hP1A_eq, card_image_of_injOn, card_product, hA1card, card_powersetCard, hBcard]
      rintro ⟨x₁, T₁⟩ hp1 ⟨x₂, T₂⟩ hp2 heq
      dsimp only at heq
      simp only [mem_coe, mem_product, mem_powersetCard] at hp1 hp2
      have hx1A : x₁ ∈ A := by
        have h1 := mem_filter.mp hp1.1
        exact mem_filter.mpr ⟨h1.1, h1.2.ge⟩
      have hx2A : x₂ ∈ A := by
        have h2 := mem_filter.mp hp2.1
        exact mem_filter.mpr ⟨h2.1, h2.2.ge⟩
      have hx1 : x₁ ∉ A.erase x₁ ∪ T₁ := by
        simp only [mem_union, notMem_erase, false_or]
        exact fun h => Finset.disjoint_left.mp hAB hx1A (hp1.2.1 h)
      have hx_eq : x₁ = x₂ := by
        by_contra hne
        have : x₁ ∈ A.erase x₂ ∪ T₂ := mem_union_left _ (mem_erase.mpr ⟨hne, hx1A⟩)
        rw [← heq] at this; exact hx1 this
      subst hx_eq
      have hT_eq : T₁ = T₂ := by
        have h1 : Disjoint (A.erase x₁) T₁ := (hAB.mono_left (erase_subset _ _)).mono_right hp1.2.1
        have h2 : Disjoint (A.erase x₁) T₂ := (hAB.mono_left (erase_subset _ _)).mono_right hp2.2.1
        calc T₁ = (A.erase x₁ ∪ T₁) \ A.erase x₁ := (union_sdiff_cancel_left h1).symm
          _ = (A.erase x₁ ∪ T₂) \ A.erase x₁ := by rw [heq]
          _ = T₂ := union_sdiff_cancel_left h2
      rw [hT_eq]
    · have hAClow : Disjoint A Clow := by
        rw [Finset.disjoint_left]; intro x hxA hxC
        by_cases hs : 1 ≤ s
        · simp only [A, Clow, hs, ↓reduceIte, mem_filter] at hxA hxC; omega
        · simp only [Clow, hs, ↓reduceIte, notMem_empty] at hxC
      have hBClow : Disjoint B Clow := by
        rw [Finset.disjoint_left]; intro x hxB hxC
        by_cases hs : 1 ≤ s
        · simp only [B, Clow, hs, ↓reduceIte, mem_filter] at hxB hxC; omega
        · simp only [Clow, hs, ↓reduceIte, notMem_empty] at hxC
      have hP1C_eq : P1C = (Clow ×ˢ B.powersetCard (t - 1)).image (fun p => insert p.1 (A ∪ p.2)) := by
        ext S
        simp only [P1C, P1, P, mem_filter, mem_powersetCard, mem_image, mem_product]
        constructor
        · rintro ⟨⟨⟨hSsub, hScard⟩, hdef1⟩, hAS⟩
          have hd := hdef S (mem_powersetCard.mpr ⟨hSsub, hScard⟩)
          have hAs0 : A \ S = ∅ := sdiff_eq_empty_iff_subset.mpr hAS
          rw [hAs0, sum_empty, add_zero] at hd
          have hSc_eq1 : ∑ y ∈ S \ (A ∪ B), (s - y.factorization 2) = 1 := by omega
          have hSc_ne : (S \ (A ∪ B)).Nonempty := by
            by_contra he
            rw [Finset.not_nonempty_iff_eq_empty] at he
            rw [he, sum_empty] at hSc_eq1; omega
          obtain ⟨y, hySC⟩ := hSc_ne
          have hy_pos : 1 ≤ s - y.factorization 2 := by
            rcases mem_sdiff.mp hySC with ⟨hyS, hyAB⟩
            have hyI := hSsub hyS
            have hnotA : ¬ s + 1 ≤ y.factorization 2 := fun h =>
              hyAB (mem_union_left _ (mem_filter.mpr ⟨hyI, h⟩))
            have hnotB : y.factorization 2 ≠ s := fun h =>
              hyAB (mem_union_right _ (mem_filter.mpr ⟨hyI, h⟩))
            omega
          have hSC_sing : S \ (A ∪ B) = {y} := by
            ext z; simp only [mem_singleton]
            constructor
            · intro hz
              by_contra hzy
              rcases mem_sdiff.mp hz with ⟨hzS, hzAB⟩
              have hzI := hSsub hzS
              have hnotA : ¬ s + 1 ≤ z.factorization 2 := fun h =>
                hzAB (mem_union_left _ (mem_filter.mpr ⟨hzI, h⟩))
              have hnotB : z.factorization 2 ≠ s := fun h =>
                hzAB (mem_union_right _ (mem_filter.mpr ⟨hzI, h⟩))
              have hz_pos : 1 ≤ s - z.factorization 2 := by omega
              have hpair : {y, z} ⊆ S \ (A ∪ B) := by
                intro u hu; simp only [mem_insert, mem_singleton] at hu
                rcases hu with rfl | rfl <;> assumption
              have h2 : 2 ≤ ∑ u ∈ S \ (A ∪ B), (s - u.factorization 2) := by
                calc 2 ≤ (s - y.factorization 2) + (s - z.factorization 2) := by omega
                  _ = ∑ u ∈ ({y, z} : Finset ℕ), (s - u.factorization 2) := by
                      rw [sum_pair (Ne.symm hzy)]
                  _ ≤ ∑ u ∈ S \ (A ∪ B), (s - u.factorization 2) := Finset.sum_le_sum_of_subset hpair
              omega
            · rintro rfl; exact hySC
          rw [hSC_sing, sum_singleton] at hSc_eq1
          have hs_ge1 : 1 ≤ s := by omega
          have hyClow : y ∈ Clow := by
            simp only [Clow, hs_ge1, ↓reduceIte, mem_filter]
            exact ⟨hSsub (mem_sdiff.mp hySC).1, by omega⟩
          have hyS : y ∈ S := (mem_sdiff.mp hySC).1
          have hyNotAB : y ∉ A ∪ B := (mem_sdiff.mp hySC).2
          refine ⟨(y, (S.erase y) \ A), ⟨hyClow, ?_, ?_⟩, ?_⟩
          · intro z hz
            rcases mem_sdiff.mp hz with ⟨hzSe, hzA⟩
            rcases mem_erase.mp hzSe with ⟨hzy, hzS⟩
            by_contra hzB
            have : z ∈ S \ (A ∪ B) := mem_sdiff.mpr ⟨hzS, fun h => by
              rcases mem_union.mp h with h | h; exact hzA h; exact hzB h⟩
            rw [hSC_sing, mem_singleton] at this; exact hzy this
          · have hA_sub_Se : A ⊆ S.erase y := fun z hzA =>
              mem_erase.mpr ⟨fun h => hyNotAB (mem_union_left _ (h ▸ hzA)), hAS hzA⟩
            rw [card_sdiff_of_subset hA_sub_Se, card_erase_of_mem hyS, hScard, hAcard]
            dsimp only [t]; omega
          · ext z; simp only [mem_insert, mem_union, mem_sdiff, mem_erase]
            constructor
            · rintro (rfl | hzA | ⟨⟨_, hzS⟩, _⟩)
              · exact hyS
              · exact hAS hzA
              · exact hzS
            · intro hzS
              by_cases hzy : z = y
              · exact Or.inl hzy
              · by_cases hzA : z ∈ A
                · exact Or.inr (Or.inl hzA)
                · exact Or.inr (Or.inr ⟨⟨hzy, hzS⟩, hzA⟩)
        · rintro ⟨⟨y, T⟩, ⟨hyClow, hTsub, hTcard⟩, rfl⟩
          have hs_ge1 : 1 ≤ s := by
            by_contra hs0; simp only [Clow, hs0, ↓reduceIte, notMem_empty] at hyClow
          have hyI : y ∈ I := by
            simp only [Clow, hs_ge1, ↓reduceIte, mem_filter] at hyClow; exact hyClow.1
          have hyv : y.factorization 2 = s - 1 := by
            simp only [Clow, hs_ge1, ↓reduceIte, mem_filter] at hyClow; exact hyClow.2
          have hyNotA : y ∉ A := fun h => Finset.disjoint_left.mp hAClow h hyClow
          have hyNotB : y ∉ B := fun h => Finset.disjoint_left.mp hBClow h hyClow
          have hyNotAT : y ∉ A ∪ T := by
            simp only [mem_union]; rintro (h | h)
            · exact hyNotA h
            · exact hyNotB (hTsub h)
          have hdisj : Disjoint A T := hAB.mono_right hTsub
          have hsub : insert y (A ∪ T) ⊆ I :=
            insert_subset hyI (union_subset (filter_subset _ _) (hTsub.trans (filter_subset _ _)))
          have hcard : (insert y (A ∪ T)).card = k := by
            rw [card_insert_of_notMem hyNotAT, card_union_of_disjoint hdisj, hAcard, hTcard]
            dsimp only [t]; omega
          have hAS : A ⊆ insert y (A ∪ T) := subset_union_left.trans (subset_insert y _)
          have hAs0 : A \ insert y (A ∪ T) = ∅ := sdiff_eq_empty_iff_subset.mpr hAS
          have hSC : insert y (A ∪ T) \ (A ∪ B) = {y} := by
            ext z; simp only [mem_sdiff, mem_insert, mem_union, mem_singleton]
            constructor
            · rintro ⟨rfl | hzA | hzT, hno⟩
              · rfl
              · exact absurd (Or.inl hzA) hno
              · exact absurd (Or.inr (hTsub hzT)) hno
            · rintro rfl; exact ⟨Or.inl rfl, fun h => by rcases h with h | h; exact hyNotA h; exact hyNotB h⟩
          have hd := hdef (insert y (A ∪ T)) (mem_powersetCard.mpr ⟨hsub, hcard⟩)
          rw [hAs0, hSC, sum_empty, sum_singleton, hyv, add_zero] at hd
          have hdef1 : M - w (insert y (A ∪ T)) = 1 := by omega
          refine ⟨⟨⟨hsub, hcard⟩, hdef1⟩, hAS⟩
      rw [hP1C_eq, card_image_of_injOn, card_product, hClowcard, card_powersetCard, hBcard]
      rintro ⟨y₁, T₁⟩ hp1 ⟨y₂, T₂⟩ hp2 heq
      dsimp only at heq
      simp only [mem_coe, mem_product, mem_powersetCard] at hp1 hp2
      have h1_notAB : y₁ ∉ A ∪ B := by
        simp only [mem_union]; rintro (h | h)
        · exact Finset.disjoint_left.mp hAClow h hp1.1
        · exact Finset.disjoint_left.mp hBClow h hp1.1
      have hy_eq : y₁ = y₂ := by
        have hmem : y₁ ∈ insert y₂ (A ∪ T₂) := heq ▸ mem_insert_self y₁ _
        rcases mem_insert.mp hmem with h | h
        · exact h
        · exfalso; rcases mem_union.mp h with hA | hT
          · exact h1_notAB (mem_union_left _ hA)
          · exact h1_notAB (mem_union_right _ (hp2.2.1 hT))
      subst hy_eq
      have hnot1 : y₁ ∉ A ∪ T₁ := fun h => h1_notAB (by
        rcases mem_union.mp h with hA | hT
        · exact mem_union_left _ hA
        · exact mem_union_right _ (hp1.2.1 hT))
      have hnot2 : y₁ ∉ A ∪ T₂ := fun h => h1_notAB (by
        rcases mem_union.mp h with hA | hT
        · exact mem_union_left _ hA
        · exact mem_union_right _ (hp2.2.1 hT))
      have hAT_eq : A ∪ T₁ = A ∪ T₂ := by
        calc A ∪ T₁ = (insert y₁ (A ∪ T₁)).erase y₁ := (erase_insert hnot1).symm
          _ = (insert y₁ (A ∪ T₂)).erase y₁ := by rw [heq]
          _ = A ∪ T₂ := erase_insert hnot2
      have hT_eq : T₁ = T₂ := by
        calc T₁ = (A ∪ T₁) \ A := (union_sdiff_cancel_left (hAB.mono_right hp1.2.1)).symm
          _ = (A ∪ T₂) \ A := by rw [hAT_eq]
          _ = T₂ := union_sdiff_cancel_left (hAB.mono_right hp2.2.1)
      rw [hT_eq]
  have hP1_zmod4 :
      ((Q * uProd A : ℕ) : ZMod 4) * ((2 : ZMod 4) * ∑ S ∈ P1, (uProd (I \ S) : ZMod 4)) =
        (2 : ZMod 4) * ((a1 * b.choose (t + 1) + clow * b.choose (t - 1) : ℕ) : ZMod 4) := by
    rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]
    have hterm : ∀ S ∈ P1,
        (2 : ZMod 4) * (((Q * uProd A : ℕ) : ZMod 4) * (uProd (I \ S) : ZMod 4)) = (2 : ZMod 4) := by
      intro S _
      have hodd : Odd (Q * uProd A * uProd (I \ S)) :=
        (hQodd.mul huAodd).mul (hodd_uProd (I \ S) sdiff_subset)
      have := hodd_mul_two_zmod4 _ hodd
      push_cast at this ⊢
      simpa [mul_assoc] using this
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hP1_card, nsmul_eq_mul, mul_comm]
  have hZ4 :
      (if Even t then ((-1 : ZMod 4) ^ (t / 2)) * (((b / 2).choose (t / 2) : ℕ) : ZMod 4)
       else if Odd b then ((-1 : ZMod 4) ^ (t / 2)) * (((b / 2).choose (t / 2) : ℕ) : ZMod 4)
       else 0) +
      (2 : ZMod 4) * ((a1 * b.choose (t + 1) + clow * b.choose (t - 1) : ℕ) : ZMod 4) = 0 := by
    rw [← odd_poly_coeff_zmod4 b t, ← hP0_zmod4, ← hP1_zmod4, ← mul_add, ← hsum_split]
    push_cast at hR0 ⊢
    exact hR0
  have h2dvd : 2 ∣ b.choose t := by
    have hP0_card : P0.card = b.choose t := by
      rw [hP0_eq, card_image_of_injOn, card_powersetCard, hBcard]
      intro T₁ hT₁ T₂ hT₂ heq
      dsimp only at heq
      calc T₁ = (A ∪ T₁) \ A := (union_sdiff_cancel_left (hAB.mono_right (mem_powersetCard.mp hT₁).1)).symm
        _ = (A ∪ T₂) \ A := by rw [heq]
        _ = T₂ := union_sdiff_cancel_left (hAB.mono_right (mem_powersetCard.mp hT₂).1)
    have h2R : 2 ∣ R := (show 2 ∣ 4 by decide).trans h4_dvd_R
    have hRmod2 : (R : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff R 2).mpr h2R
    have hRsum2 : (R : ZMod 2) = (b.choose t : ZMod 2) := by
      rw [← hP0_card]
      dsimp only [R]
      push_cast
      rw [← Finset.sum_subset (filter_subset (fun S => M - w S = 0) P)]
      · have h1 : ∀ S ∈ P0, ((2 : ZMod 2) ^ (M - w S) * (uProd (I \ S) : ZMod 2)) = 1 := by
          intro S hS
          rw [(mem_filter.mp hS).2, pow_zero, one_mul]
          have hodd : Odd (uProd (I \ S)) := hodd_uProd (I \ S) sdiff_subset
          rcases hodd with ⟨r, hr⟩
          rw [hr]; push_cast
          have h20 : (2 : ZMod 2) = 0 := by decide
          rw [h20, zero_mul, zero_add]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      · intro S hSP hnot
        have hpos : 1 ≤ M - w S := by
          simp only [mem_filter] at hnot
          have : M - w S ≠ 0 := fun h => hnot ⟨hSP, h⟩
          omega
        have h20 : (2 : ZMod 2) = 0 := by decide
        rw [h20, zero_pow (by omega), zero_mul]
    rw [hRsum2] at hRmod2
    exact (ZMod.natCast_eq_zero_iff (b.choose t) 2).mp hRmod2
  exact ⟨h2dvd, hZ4⟩


/-- Fixed-degree finiteness: for each fixed `k >= 2`, supplied with the proved prefix binomial
sparsity bound `sum_{j < k - a} r.choose j`, only finitely many `n >= k + 2` passing the
binary-ancestor moving-maximum obstruction, the factorial ceiling, and the exact mod-2/mod-4
shell congruences yield a 2-adic integer `H n k`. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    (∀ a r : ℕ, 1 ≤ a → a ≤ k →
      ((Finset.Ico (a * 2 ^ r) ((a + 1) * 2 ^ r)).filter
        (fun n => 0 ≤ padicValRat 2 (OMA.S_mo_263236.H n k))).card ≤
        ∑ j ∈ Finset.range (k - a), r.choose j) →
    {n : ℕ | k + 2 ≤ n ∧ 0 ≤ padicValRat 2 (OMA.S_mo_263236.H n k) ∧
      (∀ t : ℕ, 2 ≤ n / 2 ^ t →
        ∃ a : ℕ, 1 ≤ a ∧ a < k ∧
          padicValRat 2 (OMA.S_mo_263236.H (n / 2 ^ t) a) < 0 ∧
          padicValRat 2 (OMA.S_mo_263236.H (n / 2 ^ t) a) <
            padicValRat 2 (OMA.S_mo_263236.H (n / 2 ^ t) k)) ∧
      2 ^ (n.factorial.factorization 2) * (n - k).factorial ≤ (n * (n + 1) / 2) ^ (n - k) ∧
      (∀ s : ℕ, n / 2 ^ (s + 1) < k → k ≤ n / 2 ^ s →
        let a := n / 2 ^ (s + 1)
        let b := n / 2 ^ s - a
        let t := k - a
        let a1 := a - n / 2 ^ (s + 2)
        let clow := if 1 ≤ s then n / 2 ^ (s - 1) - n / 2 ^ s else 0
        2 ∣ b.choose t ∧
        (if Even t then ((-1 : ZMod 4) ^ (t / 2)) * (((b / 2).choose (t / 2) : ℕ) : ZMod 4)
         else if Odd b then ((-1 : ZMod 4) ^ (t / 2)) * (((b / 2).choose (t / 2) : ℕ) : ZMod 4)
         else 0) +
        (2 : ZMod 4) * ((a1 * b.choose (t + 1) + clow * b.choose (t - 1) : ℕ) : ZMod 4) = 0)}.Finite

/-- Uniform degree bound: there exists `K` beyond which no interior pair `(n, k)` (`k >= K`,
`k + 2 <= n`) satisfying the binary-ancestor moving-maximum obstruction, the factorial ceiling,
and the exact mod-2/mod-4 shell congruences can have `0 <= padicValRat 2 (H n k)`. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n k : ℕ, K ≤ k → k + 2 ≤ n →
    (∀ t : ℕ, 2 ≤ n / 2 ^ t →
      ∃ a : ℕ, 1 ≤ a ∧ a < k ∧
        padicValRat 2 (OMA.S_mo_263236.H (n / 2 ^ t) a) < 0 ∧
        padicValRat 2 (OMA.S_mo_263236.H (n / 2 ^ t) a) <
          padicValRat 2 (OMA.S_mo_263236.H (n / 2 ^ t) k)) →
    2 ^ (n.factorial.factorization 2) * (n - k).factorial ≤ (n * (n + 1) / 2) ^ (n - k) →
    (∀ s : ℕ, n / 2 ^ (s + 1) < k → k ≤ n / 2 ^ s →
      let a := n / 2 ^ (s + 1)
      let b := n / 2 ^ s - a
      let t := k - a
      let a1 := a - n / 2 ^ (s + 2)
      let clow := if 1 ≤ s then n / 2 ^ (s - 1) - n / 2 ^ s else 0
      2 ∣ b.choose t ∧
      (if Even t then ((-1 : ZMod 4) ^ (t / 2)) * (((b / 2).choose (t / 2) : ℕ) : ZMod 4)
       else if Odd b then ((-1 : ZMod 4) ^ (t / 2)) * (((b / 2).choose (t / 2) : ℕ) : ZMod 4)
       else 0) +
      (2 : ZMod 4) * ((a1 * b.choose (t + 1) + clow * b.choose (t - 1) : ℕ) : ZMod 4) = 0) →
    padicValRat 2 (OMA.S_mo_263236.H n k) < 0

theorem main : H1 → H2 → OMA.R_mo_263236_R1.H2 := by
  intro h1 h2
  obtain ⟨K, hK⟩ := h2
  have hslice : ∀ k ∈ Finset.Ico 2 K,
      {p : ℕ × ℕ | p.2 = k ∧ k + 2 ≤ p.1 ∧ 0 ≤ padicValRat 2 (H p.1 k)}.Finite := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
    have hfin := h1 k hk2 (fun a r ha hak => prefix_bound k a r hk2 ha hak)
    refine (hfin.image (fun n => (n, k))).subset ?_
    rintro ⟨n, k'⟩ ⟨hk', hkn, hv⟩
    dsimp only at hk'
    subst hk'
    refine ⟨n, ⟨hkn, hv, ?_, ?_, ?_⟩, rfl⟩
    · intro t ht
      exact ancestor n k' hk2 hv t ht
    · exact factorial_ceiling n k' (by omega) hv
    · intro s hlo hhi
      exact shell_mod2_mod4 n k' s hk2 hkn hlo hhi hv
  have hunion :
      (⋃ k ∈ (Finset.Ico 2 K : Set ℕ),
        {p : ℕ × ℕ | p.2 = k ∧ k + 2 ≤ p.1 ∧ 0 ≤ padicValRat 2 (H p.1 k)}).Finite :=
    (Finset.Ico 2 K).finite_toSet.biUnion (fun k hk => hslice k hk)
  refine hunion.subset ?_
  rintro ⟨n, k⟩ ⟨hk2, hkn, hv⟩
  have hklt : k < K := by
    by_contra hge
    push Not at hge
    have hlt := hK n k hge hkn
      (fun t ht => ancestor n k hk2 hv t ht)
      (factorial_ceiling n k (by omega) hv)
      (fun s hlo hhi => shell_mod2_mod4 n k s hk2 hkn hlo hhi hv)
    linarith
  exact Set.mem_biUnion (Finset.mem_Ico.mpr ⟨hk2, hklt⟩) ⟨rfl, hkn, hv⟩

theorem exact_equivalence : (H1 ∧ H2) ↔ OMA.R_mo_263236_R1.H2 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact main h1 h2
  · intro hfin
    constructor
    · intro k hk2 _
      have hinj : Set.InjOn (fun n : ℕ => (n, k))
          {n : ℕ | k + 2 ≤ n ∧ 0 ≤ padicValRat 2 (H n k)} := fun _ _ _ _ h => (Prod.mk.inj h).1
      have hbig : {n : ℕ | k + 2 ≤ n ∧ 0 ≤ padicValRat 2 (H n k)}.Finite := by
        refine (hfin.subset ?_).of_finite_image hinj
        rintro ⟨n, k'⟩ ⟨m, ⟨hm1, hm2⟩, hmk⟩
        rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
        exact ⟨hk2, hm1, hm2⟩
      exact hbig.subset (fun _ hn => ⟨hn.1, hn.2.1⟩)
    · have himg : (Prod.snd '' {p : ℕ × ℕ | 2 ≤ p.2 ∧ p.2 + 2 ≤ p.1 ∧
          0 ≤ padicValRat 2 (H p.1 p.2)}).Finite := hfin.image Prod.snd
      obtain ⟨M, hM⟩ := himg.bddAbove
      refine ⟨max 2 (M + 1), ?_⟩
      intro n k hkK hkn _ _ _
      by_contra hv
      push Not at hv
      have hmem : k ∈ Prod.snd '' {p : ℕ × ℕ | 2 ≤ p.2 ∧ p.2 + 2 ≤ p.1 ∧
          0 ≤ padicValRat 2 (H p.1 p.2)} :=
        ⟨(n, k), ⟨le_trans (le_max_left 2 (M + 1)) hkK, hkn, hv⟩, rfl⟩
      have hle : k ≤ M := hM hmem
      omega

end OMA.R_mo_263236_R1_H2_R1
