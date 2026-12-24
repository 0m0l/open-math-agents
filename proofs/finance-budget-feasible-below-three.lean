import OMAStatements.S_finance_budget_feasible_below_three

/-!
# Deterministic budget-feasible procurement with approximation 2999/1000

Statement by @SkylerIreland. Proof by @brownjasonlee with Codex.
The starting point is the pruning and posted prices of Gravin, Jin,
Lu and Zhang, arXiv:1902.04635, notably their Figures 2 and 5.

Use a piecewise linear price cap. It has a plateau at half the budget
and increases the price for both small and large values. A discarded
item satisfies two density inequalities. The sharper inequality
charges a surcharge only for costs above half the budget, so an
integral benchmark pays at most one surcharge. The two large surviving
items close to the half-budget threshold get their own pricing rule.

A seller who could gain by changing one report would have true cost
strictly below the winning offer. The threshold trace therefore has
the same survivors and final clock with the truthful report. Each
surviving seller sees an offer independent of its own report.
-/
noncomputable section

open Finset
namespace Procure

variable {n : ℕ}

def cap (q : ℝ) : ℝ := min 1 (max (max q (min (1.01*q) 0.5)) (1.01*q-0.006))

def fee (c : ℝ) : ℝ := if c ≤ 0.5 then c else c + 0.006

def win (S : Finset (Fin n)) (P : (Fin n → ℝ) → Fin n → ℝ) (c : Fin n → ℝ) :=
  S.filter fun i => c i ≤ P c i

structure Ready (S : Finset (Fin n)) (q w : Fin n → ℝ) : Prop where
  pos : ∀ i ∈ S, 0 ≤ q i
  lo : ∀ i ∈ S, q i ≤ w i
  hi : ∀ i ∈ S, w i ≤ 1.01 * q i
  lim : ∀ i ∈ S, w i ≤ 1
  ident : ∀ i ∈ S, 0.5 < w i → w i ≤ 0.6 → q i = w i
  total : 1 ≤ ∑ i ∈ S, w i

structure Bound (S : Finset (Fin n)) (q w c : Fin n → ℝ) (Q : ℝ) : Prop where
  pos : ∀ i ∈ S, 0 ≤ c i
  live : ∀ i ∈ S, c i ≤ w i
  plain : Q ≤ 1 + ∑ i ∈ S, (w i - c i)
  sharp : 1.01 * Q ≤ 1.006 + ∑ i ∈ S, max 0 (1.01*q i - fee (c i))
  split : ∀ j ∈ S, Q ≤ 1 + q j - c j + ∑ i ∈ S.erase j, w i ∨
    1.01 * Q ≤ 1.006 + 1.01 * ∑ i ∈ S.erase j, w i

def Terminal (S : Finset (Fin n)) (q w : Fin n → ℝ) : Prop :=
  ∃ P : (Fin n → ℝ) → Fin n → ℝ,
    (∀ c i, i ∈ S → 0 ≤ P c i ∧ P c i ≤ w i) ∧
    (∀ c c' : Fin n → ℝ, ∀ i ∈ S, (∀ j ∈ S, j ≠ i → c j = c' j) → P c i = P c' i) ∧
    (∀ c : Fin n → ℝ, (∀ i ∈ S, c i ≤ w i) → ∑ i ∈ win S P c, P c i ≤ 1) ∧
    (∀ (c : Fin n → ℝ) (Q : ℝ), Bound S q w c Q → Q ≤ 2.999 * ∑ i ∈ win S P c, q i)

end Procure

open Finset
namespace Procure

theorem cap_limits {q : ℝ} (h : 0 ≤ q) (hh : q ≤ 1) :
    q ≤ cap q ∧ cap q ≤ 1.01*q ∧ cap q ≤ 1 ∧
    (0.5 < cap q → cap q ≤ 0.6 → q = cap q) := by
  have hl : q ≤ cap q :=
    le_min hh (le_trans (le_max_left _ _) (le_max_left _ _))
  have hu : cap q ≤ 1.01*q :=
    (min_le_right _ _).trans (max_le (max_le (by linarith) (min_le_left _ _)) (by linarith))
  refine ⟨hl,hu,min_le_left _ _,fun hp he => le_antisymm hl ?_⟩
  have hq := hl.trans he
  have ht : 0.5 < q := by
    by_contra! hn
    apply hp.not_ge
    exact (min_le_right _ _).trans (max_le (max_le hn (min_le_right _ _)) (by linarith))
  exact (min_le_right _ _).trans (max_le
    (max_le le_rfl ((min_le_right _ _).trans ht.le)) (by linarith))

theorem cap_mono : Monotone cap := by
  intro a b h
  unfold cap
  gcongr

def ask (c : ℝ) := min c (fee c / 1.01)

theorem cap_inv {c q : ℝ} (hc : c ≤ 1) :
    (c ≤ cap q ↔ ask c ≤ q) ∧ (c < cap q → ask c < q) := by
  unfold cap ask fee
  rw [le_min_iff, and_iff_right hc, le_max_iff, le_max_iff, le_min_iff, min_le_iff,
    lt_min_iff, lt_max_iff, lt_max_iff, lt_min_iff, min_lt_iff, div_le_iff₀ (show (0:ℝ) < 1.01 by norm_num), div_lt_iff₀ (show (0:ℝ) < 1.01 by norm_num)]
  split <;> constructor
  · constructor
    · rintro ((e|⟨e,_⟩)|e)
      · exact Or.inl e
      · exact Or.inr (by linarith)
      · exact Or.inr (by linarith)
    · rintro (e|e)
      · exact Or.inl (Or.inl e)
      · exact Or.inl (Or.inr ⟨by linarith,by assumption⟩)
  · rintro ⟨_,(e|⟨e,_⟩)|e⟩
    · exact Or.inl e
    · exact Or.inr (by linarith)
    · exact Or.inr (by linarith)
  · constructor
    · rintro ((e|⟨_,e⟩)|e)
      · exact Or.inl e
      · contradiction
      · exact Or.inr (by linarith)
    · rintro (e|e)
      · exact Or.inl (Or.inl e)
      · exact Or.inr (by linarith)
  · rintro ⟨_,(e|⟨_,e⟩)|e⟩
    · exact Or.inl e
    · exfalso; linarith
    · exact Or.inr (by linarith)

def score (M v c : ℝ) : ℝ := if 0 < v then ask c / v else if c ≤ 0 then 0 else M+1

theorem score_prop {v M c r : ℝ} (hv : 0 ≤ v) (hc : c ≤ 1)
    (hr : 0 < r) (hm : r ≤ M) :
    (score M v c ≤ r → c ≤ cap (r*v)) ∧
    (c < cap (r*v) → score M v c < r) ∧
    (r ≤ score M v c → r*v ≤ ask c) := by
  unfold score
  split
  next h =>
    exact ⟨fun e => (cap_inv hc).1.mpr ((div_le_iff₀ h).mp e),
      fun e => (div_lt_iff₀ h).mpr ((cap_inv hc).2 e),fun e => (le_div_iff₀ h).mp e⟩
  next h =>
    have : v = 0 := by linarith
    rw [this, mul_zero, show cap 0 = 0 by norm_num [cap]]
    split
    · exact ⟨fun _ => by assumption,fun _ => hr, fun e => (hr.not_ge e).elim⟩
    · refine ⟨fun e => by linarith,fun e => by linarith,fun _ => ?_⟩
      unfold ask fee
      split <;> apply le_min <;> first | linarith | apply div_nonneg <;> linarith

end Procure

open Finset
namespace Procure
variable {n : ℕ} {S U V : Finset (Fin n)} {t u β : Fin n → ℝ} {b : Finset (Fin n) → ℝ}
    {L r s : ℝ}

-- Remove the highest threshold, resolving ties in increasing index order.
def FirstOut (t : Fin n → ℝ) (S : Finset (Fin n)) (j : Fin n) : Prop :=
  j ∈ S ∧ (∀ k ∈ S, t k ≤ t j) ∧ ∀ k ∈ S, t k = t j → j ≤ k

theorem pickOut (t : Fin n → ℝ) (hS : S.Nonempty) : ∃ j, FirstOut t S j := by
  obtain ⟨k, hk, hm⟩ := S.exists_max_image t hS
  let H := S.filter (fun i => t i = t k)
  have hh : H.Nonempty := ⟨k, mem_filter.mpr ⟨hk,rfl⟩⟩
  obtain ⟨hj, hjk⟩ := mem_filter.mp (H.min'_mem hh)
  exact ⟨H.min' hh, hj, fun i hi => (hm i hi).trans_eq hjk.symm,
    fun i hi he => H.min'_le i (mem_filter.mpr ⟨hi, he.trans hjk⟩)⟩

inductive Trace (b : Finset (Fin n) → ℝ) (t : Fin n → ℝ) :
    Finset (Fin n) → ℝ → Finset (Fin n) → ℝ → Prop
  | stop {S : Finset (Fin n)} {L : ℝ} (h : ∀ i ∈ S, t i ≤ b S) : Trace b t S L S (min L (b S))
  | drop {S : Finset (Fin n)} {L : ℝ} {i : Fin n} {U : Finset (Fin n)} {r : ℝ} (top : FirstOut t S i) (fail : b S < t i)
      (next : Trace b t (S.erase i) (min L (t i)) U r) : Trace b t S L U r

theorem hasTrace (b : Finset (Fin n) → ℝ) (t : Fin n → ℝ) (S : Finset (Fin n)) (L : ℝ) :
    ∃ U r, Trace b t S L U r := by
  induction S using Finset.strongInductionOn generalizing L with
  | _ S ih =>
    by_cases h : ∀ i ∈ S, t i ≤ b S
    · exact ⟨_, _, Trace.stop h⟩
    push Not at h
    obtain ⟨i, hi, hf⟩ := h
    obtain ⟨j, hj⟩ := pickOut t ⟨i, hi⟩
    obtain ⟨U, r, ht⟩ := ih _ (erase_ssubset hj.1) (min L (t j))
    exact ⟨U, r, .drop hj (hf.trans_le (hj.2.1 _ hi)) ht⟩

theorem Trace.mono (h : Trace b t S L U r) : U ⊆ S ∧ r ≤ L := by
  induction h with
  | stop => exact ⟨Subset.rfl, min_le_left _ _⟩
  | drop _ _ _ ih => exact ⟨ih.1.trans (erase_subset _ _), ih.2.trans (min_le_left _ _)⟩

-- If i survives and its alternative threshold is strictly below the final
-- clock, the same items disappear in the same order under that report.
theorem Trace.stable (h : Trace b t S L U r) (g : Trace b u S L V s)
    {i : Fin n} (hi : i ∈ U) (same : ∀ k, k ≠ i → t k = u k) (lt : u i < r) :
    U = V ∧ r = s := by
  induction h generalizing V s with
  | @stop S L hs =>
    cases g with
    | stop => exact ⟨rfl, rfl⟩
    | @drop _ _ k _ _ fk bad _ =>
      by_cases e : k = i
      · subst k
        exact False.elim ((lt.trans_le (min_le_right _ _)).not_ge bad.le)
      · rw [← same k e] at bad
        exact False.elim (bad.not_ge (hs k fk.1))
  | @drop S L j U r fj bad after ih =>
    have hji : j ≠ i := (mem_erase.mp (after.mono.1 hi)).1.symm
    have uj : u j = t j := (same _ hji).symm
    cases g with
    | stop ok =>
      exact False.elim (bad.not_ge (uj ▸ ok j fj.1 : t j ≤ b S))
    | @drop _ _ k V s fk _ nxt =>
      have hkj : u j ≤ u k := fk.2.1 j fj.1
      rw [uj] at hkj
      have hki : k ≠ i := by
        intro e
        subst k
        exact (lt.trans_le (after.mono.2.trans (min_le_right _ _))).not_ge hkj
      have uk : t k = u k := same k hki
      have ht : t k = t j := le_antisymm (fj.2.1 k fk.1) (uk ▸ hkj)
      have he := le_antisymm (fj.2.2 k fk.1 ht) (fk.2.2 j fj.1 (uj.trans (ht.symm.trans uk)))
      subst k
      rw [uj] at nxt
      exact ih nxt hi lt
end Procure

open Finset
namespace Procure
variable {n : ℕ} {S U : Finset (Fin n)} {v c t : Fin n → ℝ} {b : Finset (Fin n) → ℝ}
    {M L r : ℝ}

def weights (v : Fin n → ℝ) (r : ℝ) (i : Fin n) := cap (r * v i)

def Public (v : Fin n → ℝ) (M : ℝ) (b : Finset (Fin n) → ℝ) : Prop :=
  ∀ S, S.Nonempty → 0 < b S ∧ b S ≤ M ∧
    ∃ a ∈ S, (∀ i ∈ S, v i ≤ v a) ∧
      (∑ i ∈ S.erase a, weights v (b S) i) ≤ 1 ∧
      (b S < M → 1 ≤ ∑ i ∈ S.erase a, weights v (b S) i)

theorem public_clock (v : Fin n → ℝ) (hM : 0 < M) : ∃ b, Public v M b := by
  have he : ∀ S : Finset (Fin n), ∃ d : ℝ, S.Nonempty → 0 < d ∧ d ≤ M ∧
      ∃ a ∈ S, (∀ i ∈ S, v i ≤ v a) ∧ (∑ i ∈ S.erase a, weights v d i) ≤ 1 ∧
      (d < M → 1 ≤ ∑ i ∈ S.erase a, weights v d i) := by
    intro S
    by_cases h : S.Nonempty
    · obtain ⟨a,ha,hm⟩ := S.exists_max_image v h
      let f : ℝ → ℝ := fun z => ∑ i ∈ S.erase a, weights v z i
      by_cases hf : f M ≤ 1
      · exact ⟨M, fun _ => ⟨hM, le_rfl, a,ha,hm,hf,fun e => (lt_irrefl _ e).elim⟩⟩
      have hc : Continuous f := by
        unfold f weights cap
        apply continuous_finsetSum
        intro i _
        have q : Continuous (fun z : ℝ => z * v i) := continuous_id.mul continuous_const
        have u : Continuous (fun z : ℝ => 1.01 * (z * v i)) := continuous_const.mul q
        exact continuous_const.min ((q.max (u.min continuous_const)).max (u.sub continuous_const))
      have hz : f 0 = 0 := by simp [f, weights, show cap 0 = 0 by norm_num [cap]]
      obtain ⟨d,hd,h1⟩ := intermediate_value_Icc hM.le hc.continuousOn
        (show (1 : ℝ) ∈ Set.Icc (f 0) (f M) from ⟨by linarith, by linarith⟩)
      have hp : 0 < d := lt_of_le_of_ne hd.1 (fun e => by rw [← e,hz] at h1; norm_num at h1)
      exact ⟨d,fun _ => ⟨hp, hd.2, a, ha, hm, h1.le, fun _ => h1.ge⟩⟩
    · exact ⟨0,fun hn => (h hn).elim⟩
  choose b hb using he
  exact ⟨b,hb⟩

theorem weight_pos (hv : ∀ i, 0 ≤ v i) (hr : 0 ≤ r) (i : Fin n) :
    0 ≤ weights v r i := by
  exact (show cap 0 = 0 by norm_num [cap]) ▸
    (show cap 0 ≤ weights v r i from cap_mono (mul_nonneg hr (hv i)))

theorem weight_le (hv : ∀ i, 0 ≤ v i) (hrs : r ≤ L) (i : Fin n) :
    weights v r i ≤ weights v L i :=
  cap_mono (mul_le_mul_of_nonneg_right hrs (hv i))

theorem erase_mass (hv : ∀ i, 0 ≤ v i) (pub : Public v M b) {j : Fin n}
    (hj : j ∈ S) (hr : b S < r) (hrm : r ≤ M) :
    1 ≤ ∑ i ∈ S.erase j, weights v r i := by
  obtain ⟨hp,_,a,ha,hm,_,h⟩ := pub S ⟨j,hj⟩
  have h₁ := (h (hr.trans_le hrm)).trans
    (sum_le_sum (s := S.erase a) fun i _ => weight_le hv hr.le i)
  have h₂ : weights v r j ≤ weights v r a :=
    cap_mono (mul_le_mul_of_nonneg_left (hm j hj) (hp.trans hr).le)
  linarith only [h₁,h₂,sum_erase_add S (weights v r) hj,sum_erase_add S (weights v r) ha]

structure Guard (v t : Fin n → ℝ) (M : ℝ) (S : Finset (Fin n)) (L : ℝ) : Prop where
  pos : 0 < L
  lim : L ≤ M
  mass : 1 ≤ ∑ i ∈ S, weights v L i
  absent : ∀ i, i ∉ S → L ≤ t i
  upper : (∀ i ∈ S, t i ≤ L) ∨ (L = M ∧ ∀ i, i ∉ S → M < t i)

theorem Guard.nonempty (g : Guard v t M S L) : S.Nonempty := by
  by_contra hh
  have h := g.mass
  rw [not_nonempty_iff_eq_empty.mp hh, sum_empty] at h
  norm_num at h

theorem Guard.advance (hv : ∀ i, 0 ≤ v i) (pub : Public v M b)
    (leader : ∃ k, weights v M k = 1 ∧ t k ≤ M)
    (g : Guard v t M S L) {j : Fin n} (fj : FirstOut t S j) (fail : b S < t j) :
    Guard v t M (S.erase j) (min L (t j)) := by
  have hpos := (pub S g.nonempty).1.trans fail
  have ht : t j ≤ L ∨ (L = M ∧ ∀ i, i ∉ S → M < t i) :=
    g.upper.imp (fun h => h j fj.1) id
  refine ⟨lt_min g.pos hpos, (min_le_left _ _).trans g.lim, ?_, ?_, ?_⟩
  · by_cases h : t j ≤ L
    · rw [min_eq_right h]
      exact erase_mass hv pub fj.1 fail (h.trans g.lim)
    obtain ⟨he, ho⟩ := ht.resolve_left h
    rw [min_eq_left (le_of_not_ge h), he]
    obtain ⟨k,hk,htk⟩ := leader
    have hks : k ∈ S := Classical.byContradiction fun e => (ho k e).not_ge htk
    have hkj : k ≠ j := by intro e; subst j; exact h (he.symm ▸ htk)
    rw [← hk]
    exact single_le_sum (fun i _ => weight_pos hv (g.pos.le.trans g.lim) i)
      (mem_erase.mpr ⟨hkj,hks⟩)
  · intro i hi
    by_cases h : i = j
    · subst i; exact min_le_right _ _
    exact (min_le_left _ _).trans (g.absent i fun h' => hi (mem_erase.mpr ⟨h,h'⟩))
  · by_cases h : t j ≤ L
    · left
      rw [min_eq_right h]
      exact fun i hi => fj.2.1 i (mem_erase.mp hi).2
    obtain ⟨he, ho⟩ := ht.resolve_left h
    right
    refine ⟨(min_eq_left (le_of_not_ge h)).trans he, fun i hi => ?_⟩
    by_cases h' : i = j
    · subst i; exact he ▸ lt_of_not_ge h
    exact ho i fun x => hi (mem_erase.mpr ⟨h',x⟩)

end Procure

open Finset
namespace Procure
variable {n : ℕ} {S U : Finset (Fin n)} {v c t : Fin n → ℝ} {b : Finset (Fin n) → ℝ}
    {M L r : ℝ}

structure Clears (v t : Fin n → ℝ) (M : ℝ) (S : Finset (Fin n)) (r : ℝ) : Prop where
  pos : 0 < r
  lim : r ≤ M
  mass : 1 ≤ ∑ i ∈ S, weights v r i
  keep : ∀ i ∈ S, t i ≤ r
  out : ∀ i, i ∉ S → r ≤ t i
  top : ∃ a ∈ S, (∀ i ∈ S, v i ≤ v a) ∧ (∑ i ∈ S.erase a, weights v r i) ≤ 1

theorem Trace.clears (hv : ∀ i, 0 ≤ v i) (pub : Public v M b)
    (leader : ∃ k, weights v M k = 1 ∧ t k ≤ M) (h : Trace b t S L U r)
    (g : Guard v t M S L) : Clears v t M U r := by
  induction h with
  | @stop S L hs =>
    obtain ⟨hp,hl,a,ha,hm,hy,ht⟩ := pub S g.nonempty
    have hpos := lt_min g.pos hp
    refine ⟨hpos,(min_le_left _ _).trans g.lim, ?_,?_,
      fun i hi => (min_le_left _ _).trans (g.absent i hi), a, ha,hm,?_⟩
    · rcases le_or_gt L (b S) with hL|hL
      · rw [min_eq_left hL]
        exact g.mass
      rw [min_eq_right hL.le]
      exact (ht (hL.trans_le g.lim)).trans
        (sum_le_sum_of_subset_of_nonneg (erase_subset a S) (fun i _ _ => weight_pos hv hp.le i))
    · intro i hi
      refine le_min ?_ (hs i hi)
      rcases g.upper with hu|hu
      · exact hu i hi
      exact (hs i hi).trans (hl.trans_eq hu.1.symm)
    · exact (sum_le_sum fun i _ => weight_le hv (min_le_right L (b S)) i).trans hy
  | drop fj fail _ ih => exact ih (g.advance hv pub leader fj fail)

def ratings (M : ℝ) (v c : Fin n → ℝ) (i : Fin n) := score M (v i) (c i)
def scaledV (v : Fin n → ℝ) (r : ℝ) (i : Fin n) := r * v i

theorem ready_of_clear (hv : ∀ i, 0 ≤ v i) (hm : ∀ i, M * v i ≤ 1)
    (h : Clears v t M S r) : Ready S (scaledV v r) (weights v r) := by
  have h0 := fun i => mul_nonneg h.pos.le (hv i)
  have hc := fun i => cap_limits (h0 i)
    ((mul_le_mul_of_nonneg_right h.lim (hv i)).trans (hm i))
  exact ⟨fun i _ => h0 i,fun i _ => (hc i).1,fun i _ => (hc i).2.1,
    fun i _ => (hc i).2.2.1,fun i _ => (hc i).2.2.2, h.mass⟩

theorem run_clears (hv : ∀ i, 0 ≤ v i) (hM : 0 < M)
    (hmax : ∃ k, M * v k = 1) (pub : Public v M b) (hc : ∀ i, c i ∈ Set.Icc 0 1)
    (h : Trace b (ratings M v c) univ M S r) : Clears v (ratings M v c) M S r := by
  obtain ⟨k,hk⟩ := hmax
  have hcap : weights v M k = 1 := by unfold weights; rw [hk]; norm_num [cap]
  have htv : ratings M v c k ≤ M := by
    have pos : 0 < v k := (hv k).lt_of_ne (by intro he; rw [← he,mul_zero] at hk; norm_num at hk)
    unfold ratings score
    rw [if_pos pos, div_le_iff₀ pos,hk]
    exact (min_le_left _ _).trans (hc k).2
  apply h.clears hv pub ⟨k,hcap,htv⟩
  refine ⟨hM,le_rfl,?_,fun i hi => (hi (mem_univ i)).elim,
    Or.inr ⟨rfl,fun i hi => (hi (mem_univ i)).elim⟩⟩
  exact hcap.ge.trans (single_le_sum (fun i _ => weight_pos hv hM.le i) (mem_univ k))

theorem Clears.inCost (h : Clears v (ratings M v c) M S r)
    (hv : ∀ i, 0 ≤ v i) (hc : ∀ i, c i ∈ Set.Icc 0 1) :
    ∀ i ∈ S, c i ≤ weights v r i :=
  fun i hi => (score_prop (hv i) (hc i).2 h.pos h.lim).1 (h.keep i hi)

theorem Clears.outCost (h : Clears v (ratings M v c) M S r)
    (hv : ∀ i, 0 ≤ v i) (hc : ∀ i, c i ∈ Set.Icc 0 1) :
    ∀ i, i ∉ S → scaledV v r i ≤ c i ∧ 1.01 * scaledV v r i ≤ fee (c i) := by
  intro i hi
  have he : scaledV v r i ≤ ask (c i) :=
    (score_prop (hv i) (hc i).2 h.pos h.lim).2.2 (h.out i hi)
  have hh := le_min_iff.mp he
  refine ⟨hh.1, ?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ (by norm_num : (0:ℝ) < 1.01)).mp hh.2

end Procure

open Finset
namespace Procure

variable {n : ℕ}

/-- A feasible integral comparison set pays the surcharge at most once. -/
private theorem demandFees {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (T : Finset (Fin n)) (ht : ∑ i ∈ T, c i ≤ 1) :
    ∑ i ∈ T, fee (c i) ≤ 1.006 := by
  by_cases hsmall : ∀ i ∈ T, c i ≤ 0.5
  · have e : ∑ i ∈ T, fee (c i) = ∑ i ∈ T, c i :=
      sum_congr rfl fun i hi => if_pos (hsmall i hi)
    linarith only [e, ht]
  push Not at hsmall
  obtain ⟨a, ha, ha'⟩ := hsmall
  have e : ∑ i ∈ T.erase a, fee (c i) = ∑ i ∈ T.erase a, c i := by
    apply sum_congr rfl
    intro i hi
    have hl : c i ≤ ∑ j ∈ T.erase a, c j :=
      single_le_sum (f := c) (fun j _ => hc j) hi
    apply if_pos
    linarith only [hl, ht, ha', sum_erase_add T c ha]
  have hf : fee (c a) = c a + 0.006 := if_neg (not_le.mpr ha')
  linarith only [e, ht, hf, sum_erase_add T c ha, sum_erase_add T (fun i => fee (c i)) ha]

/-- Outside the active set every comparison value is paid for by its charge.
On the active set we need only a nonnegative upper bound on the difference. -/
private theorem demandSum {S T : Finset (Fin n)} {v d f : Fin n → ℝ}
    (hn : ∀ i ∈ S, 0 ≤ f i)
    (hin : ∀ i ∈ S, v i - d i ≤ f i)
    (hout : ∀ i ∈ T, i ∉ S → v i ≤ d i) :
    ∑ i ∈ T, v i ≤ ∑ i ∈ T, d i + ∑ i ∈ S, f i := by
  have hl : ∑ i ∈ T, (v i - d i) ≤ ∑ i ∈ T, if i ∈ S then f i else 0 := by
    apply sum_le_sum
    intro i hi
    split
    · exact hin i (by assumption)
    · exact sub_nonpos.mpr (hout i hi (by assumption))
  rw [sum_sub_distrib, ← sum_filter] at hl
  have hs : T.filter (· ∈ S) ⊆ S := fun i hi => (mem_filter.mp hi).2
  have hf := sum_le_sum_of_subset_of_nonneg (f := f) hs (fun i hi _ => hn i hi)
  linarith only [hl,hf]

theorem mkBound {n : ℕ} {S : Finset (Fin n)} {q w c : Fin n → ℝ}
    (h : Ready S q w) (hc : ∀ i, 0 ≤ c i) (hs : ∀ i ∈ S, c i ≤ w i)
    (out : ∀ i, i ∉ S → q i ≤ c i ∧ 1.01*q i ≤ fee (c i))
    (T : Finset (Fin n)) (ht : ∑ i ∈ T, c i ≤ 1) :
    Bound S q w c (∑ i ∈ T, q i) := by
  have hf := demandFees hc T ht
  refine ⟨fun i _ => hc i, hs, ?_, ?_, ?_⟩
  · have hl := demandSum (S := S) (T := T) (v := q) (d := c) (f := fun i => w i - c i)
      (fun i hi => sub_nonneg.mpr (hs i hi))
      (fun i hi => sub_le_sub (h.lo i hi) le_rfl)
      (fun i _ hi => (out i hi).1)
    linarith only [hl, ht]
  · have hl := demandSum (S := S) (T := T) (v := fun i => 1.01 * q i)
      (d := fun i => fee (c i)) (f := fun i => max 0 (1.01*q i - fee (c i)))
      (fun _ _ => le_max_left _ _) (fun _ _ => le_max_right _ _)
      (fun i _ hi => (out i hi).2)
    rw [← mul_sum] at hl
    linarith only [hl, hf]
  · intro j hj
    by_cases hmem : j ∈ T
    · left
      have hl := demandSum (S := S.erase j) (T := T.erase j) (v := q) (d := c) (f := w)
        (fun i hi => (hc i).trans (hs i (mem_erase.mp hi).2))
        (fun i hi => (sub_le_self _ (hc i)).trans (h.lo i (mem_erase.mp hi).2))
        (fun i hi hn => (out i fun hsi => hn (mem_erase.mpr ⟨(mem_erase.mp hi).1, hsi⟩)).1)
      linarith only [hl, ht, sum_erase_add T q hmem, sum_erase_add T c hmem]
    · right
      have hl := demandSum (S := S.erase j) (T := T) (v := fun i => 1.01 * q i)
          (d := fun i => fee (c i)) (f := fun i => 1.01 * w i)
          (fun i hi => mul_nonneg (by norm_num) ((hc i).trans (hs i (mem_erase.mp hi).2)))
          (by
            intro i hi
            have hp : 0 ≤ fee (c i) := by
              unfold fee
              split <;> linarith only [hc i]
            linarith only [hp, h.lo i (mem_erase.mp hi).2])
          (by
            intro i hi hn
            have hij : i ≠ j := by rintro rfl; exact hmem hi
            exact (out i fun hsi => hn (mem_erase.mpr ⟨hij, hsi⟩)).2)
      rw [← mul_sum, ← mul_sum] at hl
      linarith only [hl, hf]

end Procure

open Finset
namespace Procure

variable {n : ℕ} {S : Finset (Fin n)} {q w : Fin n → ℝ} {a : Fin n}

/-- Offer one price to the distinguished item and scale the other caps
    by a common factor if that item accepts. -/
private theorem easyParameters {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1)
    (hz : 1 ≤ x + y) (hr : 1.05 ≤ x + y ∨ 0.55 ≤ x ∨ 0.55 ≤ y) :
    ∃ p d : ℝ, 0 ≤ p ∧ p ≤ x ∧ 0 ≤ d ∧ d ≤ 1 ∧ d*y = 1-p ∧
      (p < x → 1+x+y-p ≤ 2.96*y) ∧
      (d = 1 ∨ x+y+p ≤ 2.96*x) := by
  let t := 1+x-1.96*y
  let p := min x (max (1-y) t)
  have hp : p ≤ x := min_le_left _ _
  have hp0 : 1-y ≤ p := le_min (by linarith) (le_max_left _ _)
  have hp1 : 0 ≤ p := by linarith
  have reject : p < x → 1+x+y-p ≤ 2.96*y := by
    intro hlt
    have hlt' : max (1-y) t < x :=
      (min_lt_iff.mp hlt).resolve_left (lt_irrefl x)
    have hpt : t ≤ p := le_min ((le_max_right _ _).trans hlt'.le) (le_max_right _ _)
    unfold t at hpt
    linarith only [hpt]
  rcases hp0.eq_or_lt with he | hlt
  · exact ⟨p, 1, hp1, hp, zero_le_one, le_rfl, by linarith, reject, Or.inl rfl⟩
  have hyp : 0 < y := by linarith
  refine ⟨p, (1-p)/y, hp1, hp, div_nonneg (by linarith) hyp.le,
    (div_le_iff₀ hyp).mpr (by linarith), div_mul_cancel₀ _ hyp.ne', reject, Or.inr ?_⟩
  have hu : p ≤ max (1-y) t := min_le_right _ _
  have ht : p ≤ t := (le_max_iff.mp hu).resolve_left hlt.not_ge
  unfold t at ht
  rcases le_or_gt 1.05 (x+y) with hh|hh
  · linarith only [hh,ht]
  rcases hr with h|h|h
  · exact (hh.not_ge h).elim
  · linarith only [h,hh.le,hp]
  · linarith only [h,hh.le,ht,hlt]

private def easyPrice (a : Fin n) (w : Fin n → ℝ) (p d : ℝ)
    (c : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i = a then p else if c a ≤ p then d * w i else w i

private theorem easySplit (ha : a ∈ S) (p d : ℝ) (c f : Fin n → ℝ) :
    (∑ i ∈ win S (easyPrice a w p d) c, f i) =
      (∑ i ∈ S.erase a, if c i ≤ (if c a ≤ p then d * w i else w i)
                       then f i else 0) +
      (if c a ≤ p then f a else 0) := by
  rw [win, Finset.sum_filter, ← Finset.sum_erase_add _ _ ha]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [easyPrice, if_neg (Finset.mem_erase.mp hi).1]
  · simp [easyPrice]

private theorem easyBudget (h : Ready S q w) (ha : a ∈ S)
    {p d : ℝ} (hy : ∑ i ∈ S.erase a, w i ≤ 1) (hd : 0 ≤ d)
    (hdy : d * ∑ i ∈ S.erase a, w i = 1-p) (c : Fin n → ℝ)
    (hc : ∀ i ∈ S, c i ≤ w i) :
    ∑ i ∈ win S (easyPrice a w p d) c, easyPrice a w p d c i ≤ 1 := by
  rw [easySplit ha]
  by_cases hp : c a ≤ p
  · simp only [if_pos hp, easyPrice, if_true]
    have hu : (∑ i ∈ S.erase a, if c i ≤ d * w i then
        (if i = a then p else d * w i) else 0) ≤ ∑ i ∈ S.erase a, d * w i := by
      refine Finset.sum_le_sum ?_
      intro i hi
      obtain ⟨hne,hi'⟩ := Finset.mem_erase.mp hi
      rw [if_neg hne]
      split
      · exact le_rfl
      · exact mul_nonneg hd ((h.pos i hi').trans (h.lo i hi'))
    rw [← Finset.mul_sum, hdy] at hu
    linarith only [hu]
  · simp only [if_neg hp, add_zero]
    refine le_trans (Finset.sum_le_sum ?_) hy
    intro i hi
    obtain ⟨hne,hi'⟩ := Finset.mem_erase.mp hi
    simp [easyPrice, hne, hp, hc i hi']

private theorem easyCompare (h : Ready S q w) (ha : a ∈ S) {p d : ℝ}
    (hd1 : d ≤ 1) (hdy : d * ∑ i ∈ S.erase a, w i = 1-p)
    (reject : p < w a → 1+w a+(∑ i ∈ S.erase a, w i)-p ≤ 2.96*∑ i ∈ S.erase a, w i)
    (accept : d = 1 ∨ w a+(∑ i ∈ S.erase a, w i)+p ≤ 2.96*w a)
    (c : Fin n → ℝ) (Q : ℝ) (hb : Bound S q w c Q) :
    Q ≤ 2.96 * ∑ i ∈ win S (easyPrice a w p d) c, w i := by
  rw [easySplit ha]
  have hq := hb.plain
  have hz := h.total
  rw [Finset.sum_sub_distrib, ← Finset.sum_erase_add S w ha, ← Finset.sum_erase_add S c ha] at hq
  rw [← Finset.sum_erase_add S w ha] at hz
  have hc : 0 ≤ ∑ i ∈ S.erase a, c i :=
    Finset.sum_nonneg fun i hi => hb.pos i (Finset.mem_erase.mp hi).2
  have hw : (∑ i ∈ S.erase a, if c i ≤ w i then w i else 0) = ∑ i ∈ S.erase a, w i :=
    Finset.sum_congr rfl fun i hi => if_pos (hb.live i (Finset.mem_erase.mp hi).2)
  by_cases hp : c a ≤ p
  · simp only [if_pos hp]
    rcases accept with he|he
    · simp only [he, one_mul, hw]
      linarith only [hq, hz, hc, hb.pos a ha]
    let H := ∑ i ∈ S.erase a, if c i ≤ d*w i then w i else 0
    have hl : 0 ≤ H := by
      apply Finset.sum_nonneg
      intro i hi
      have hs := (Finset.mem_erase.mp hi).2
      split
      · exact (h.pos i hs).trans (h.lo i hs)
      · exact le_rfl
    have hd : 1-p ≤ (∑ i ∈ S.erase a, c i) + H := by
      unfold H
      rw [← hdy, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum ?_
      intro i hi
      have hs := (Finset.mem_erase.mp hi).2
      split
      · linarith only [hb.pos i hs, mul_le_mul_of_nonneg_right hd1
          ((h.pos i hs).trans (h.lo i hs))]
      · rename_i hn
        linarith only [lt_of_not_ge hn]
    change Q ≤ 2.96 * (H + w a)
    linarith only [hq, he, hd, hl, hb.pos a ha]
  · simp only [if_neg hp, hw, add_zero]
    have hp' := lt_of_not_ge hp
    linarith only [hq, reject (hp'.trans_le (hb.live a ha)), hp', hc]

theorem easy (h : Ready S q w) (ha : a ∈ S) (hy : ∑ i ∈ S.erase a, w i ≤ 1)
    (hr : 1.05 ≤ ∑ i ∈ S, w i ∨ 0.55 ≤ w a ∨ 0.55 ≤ ∑ i ∈ S.erase a, w i) :
    Terminal S q w := by
  have hz := h.total
  rw [← Finset.sum_erase_add S w ha, add_comm] at hz hr
  obtain ⟨p,d,hp0,hp1,hd0,hd1,hdy,reject,accept⟩ := easyParameters (h.lim a ha) hy hz hr
  refine ⟨easyPrice a w p d, ?_, ?_, easyBudget h ha hy hd0 hdy, ?_⟩
  · intro c i hi
    have hw := (h.pos i hi).trans (h.lo i hi)
    unfold easyPrice
    split
    · rename_i e; subst i; exact ⟨hp0,hp1⟩
    split
    · exact ⟨mul_nonneg hd0 hw, mul_le_of_le_one_left hw hd1⟩
    · exact ⟨hw, le_rfl⟩
  · intro c c' i _ hs
    by_cases hi : i = a
    · simp [easyPrice, hi]
    · simp [easyPrice, hi, hs a ha (Ne.symm hi)]
  · intro c Q hb
    refine (easyCompare h ha hd1 hdy reject accept c Q hb).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hs : i ∈ S := (Finset.mem_filter.mp hi).1
    linarith only [h.hi i hs, h.pos i hs]

end Procure

open Finset
namespace Procure

variable {n : ℕ} {S : Finset (Fin n)} {q w : Fin n → ℝ} {a b : Fin n}

namespace LastPair

theorem sum_pair (ha : a ∈ S) (hb : b ∈ S.erase a) (f : Fin n → ℝ) :
    ∑ i ∈ S, f i = f a + f b + ∑ i ∈ (S.erase b).erase a, f i := by
  obtain ⟨hba, hbs⟩ := mem_erase.mp hb
  have ha' : a ∈ S.erase b := mem_erase.mpr ⟨Ne.symm hba, ha⟩
  linarith only [sum_erase_add _ f hbs, sum_erase_add _ f ha']

theorem subset_value (h : Ready S q w) {T : Finset (Fin n)}
    {P : (Fin n → ℝ) → Fin n → ℝ} {c : Fin n → ℝ} (ht : T ⊆ win S P c) :
    ∑ i ∈ T, q i ≤ ∑ i ∈ win S P c, q i := by
  exact sum_le_sum_of_subset_of_nonneg ht fun i hi _ => h.pos i (mem_filter.mp hi).1

theorem all_value (h : Ready S q w) {c : Fin n → ℝ} {Q : ℝ} (B : Bound S q w c Q) :
    Q ≤ 2.999 * ∑ i ∈ S, q i := by
  have htotal : ∑ i ∈ S, w i ≤ 1.01 * ∑ i ∈ S, q i := by
    rw [mul_sum]
    exact sum_le_sum h.hi
  have hp := B.plain
  rw [sum_sub_distrib] at hp
  linarith only [htotal, hp, sum_nonneg B.pos, h.total]

/-- Give every survivor except b its cap. Offer b the residual budget. -/
theorem residual (h : Ready S q w) (ha : a ∈ S) (hb : b ∈ S.erase a)
    (hqa : q a = w a) (hab : w b ≤ w a) (hxa : w a < 0.55) (hxa' : 0.5 < w a)
    (hz : ∑ i ∈ S, w i < 1.05) (hp : 1 < w a + w b)
    (hd : 0.0008 ≤ w a - q b ∨ 0.0008 ≤ ∑ i ∈ (S.erase b).erase a, w i) :
    Terminal S q w := by
  obtain ⟨hba, hbs⟩ := mem_erase.mp hb
  have ha' : a ∈ S.erase b := mem_erase.mpr ⟨Ne.symm hba, ha⟩
  let T := (S.erase b).erase a
  have ht : T ⊆ S := Subset.trans (erase_subset _ _) (erase_subset _ _)
  have hw : 0 ≤ ∑ i ∈ T, w i :=
    sum_nonneg fun i hi => le_trans (h.pos i (ht hi)) (h.lo i (ht hi))
  have hrel : ∑ i ∈ S.erase b, w i = w a + ∑ i ∈ T, w i := by
    exact (sum_erase_add _ w ha').symm.trans (add_comm _ _)
  have hsub : ∑ i ∈ T, w i < 0.05 := by
    linarith only [sum_pair ha hb w, hz, hp]
  let p := 1 - ∑ i ∈ S.erase b, w i
  let P : (Fin n → ℝ) → Fin n → ℝ := fun _ i => if i = b then p else w i
  have hP : ∀ c i, i ∈ S → 0 ≤ P c i ∧ P c i ≤ w i := by
    intro c i hi
    by_cases he : i = b
    · subst i
      simp only [P, if_true, p]
      constructor <;> linarith only [hrel, hsub, hp, hw, hxa]
    · simpa only [P, if_neg he] using And.intro ((h.pos i hi).trans (h.lo i hi)) (le_refl (w i))
  refine ⟨P, hP, fun _ _ _ _ _ => rfl, ?_, ?_⟩
  · intro c _
    have hsum : ∑ i ∈ S.erase b, P c i = ∑ i ∈ S.erase b, w i :=
      sum_congr rfl fun i hi => if_neg (mem_erase.mp hi).1
    calc
      _ ≤ ∑ i ∈ S, P c i := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun i hi _ => (hP c i hi).1)
      _ = 1 := by
        rw [← sum_erase_add _ _ hbs, hsum]
        simp [P,p]
  · intro c Q B
    have hwin : S.erase b ⊆ win S P c := by
      intro i hi
      obtain ⟨hne, hi⟩ := mem_erase.mp hi
      exact mem_filter.mpr ⟨hi, by simpa only [P, if_neg hne] using B.live i hi⟩
    by_cases hc : c b ≤ p
    · have hfull : win S P c = S := by
        refine Subset.antisymm (filter_subset _ _) fun i hi => ?_
        by_cases he : i = b
        · subst i
          exact mem_filter.mpr ⟨hi, by simpa [P] using hc⟩
        · exact hwin (mem_erase.mpr ⟨he, hi⟩)
      rw [hfull]
      exact all_value h B
    have hq : ∑ i ∈ T, w i ≤ 1.01 * ∑ i ∈ T, q i := by
      rw [mul_sum]
      exact sum_le_sum fun i hi => h.hi i (ht hi)
    have hwinner : ∑ i ∈ T, q i + q a ≤ ∑ i ∈ win S P c, q i := by
      rw [show ∑ i ∈ T, q i + q a = ∑ i ∈ S.erase b, q i from sum_erase_add _ _ ha']
      exact subset_value h hwin
    have hc' : 1 - ∑ i ∈ S.erase b, w i < c b := lt_of_not_ge hc
    rcases B.split b hbs with hB | hB
    · rcases hd with hd | hd <;> linarith only [hB, hd, hw, hq, hwinner, hqa, hc', hrel,
        hxa, hp, hab, h.lo b hbs]
    · linarith only [hB, hw, hq, hwinner, hqa, hrel, hxa']

/-- Offer b at most half. Only when b declines does a get its whole cap. -/
theorem halves (h : Ready S q w) (ha : a ∈ S) (hb : b ∈ S.erase a)
    (hqa : q a = w a) (hab : w b ≤ w a) (hxa' : 0.5 < w a)
    (hz : ∑ i ∈ S, w i < 1.05) (he : w a - q b < 0.0008)
    (hd : ∑ i ∈ (S.erase b).erase a, w i < 0.0008) :
    Terminal S q w := by
  obtain ⟨hba, hbs⟩ := mem_erase.mp hb
  have ha' : a ∈ S.erase b := mem_erase.mpr ⟨Ne.symm hba, ha⟩
  let T := (S.erase b).erase a
  have ht : T ⊆ S := Subset.trans (erase_subset _ _) (erase_subset _ _)
  let P : (Fin n → ℝ) → Fin n → ℝ := fun c i =>
    if i = a then if c b ≤ 0.5 then 0.5 else w a
    else if i = b then min 0.5 (w b) else 0
  have pa : ∀ c, P c a = if c b ≤ 0.5 then 0.5 else w a := by simp [P]
  have pb : ∀ c, P c b = min 0.5 (w b) := by simp [P, hba]
  have pd : ∀ c, ∑ i ∈ T, P c i = 0 := by
    intro c
    apply sum_eq_zero
    intro i hi
    obtain ⟨hna, hib⟩ := mem_erase.mp hi
    simp [P, hna, (mem_erase.mp hib).1]
  have hP : ∀ c i, i ∈ S → 0 ≤ P c i ∧ P c i ≤ w i := by
    intro c i hi
    have hwi := (h.pos i hi).trans (h.lo i hi)
    by_cases hia : i = a
    · subst i
      rw [pa]
      split <;> constructor <;> linarith only [hwi, hxa']
    by_cases hib : i = b
    · subst i
      rw [pb]
      exact ⟨le_min (by norm_num) hwi, min_le_right _ _⟩
    · simp [P, hia, hib, hwi]
  refine ⟨P, hP, ?_, ?_, ?_⟩
  · intro c c' i _ hcc
    by_cases hia : i = a
    · subst i
      rw [pa, pa, hcc b hbs hba]
    · simp only [P, if_neg hia]
  · intro c _
    by_cases hc : c b ≤ 0.5
    · calc
        _ ≤ ∑ i ∈ S, P c i := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun i hi _ => (hP c i hi).1)
        _ ≤ 1 := by
          rw [sum_pair ha hb, pd, pa, pb, if_pos hc]
          linarith only [min_le_left (0.5 : ℝ) (w b)]
    · have hsub : win S P c ⊆ S.erase b := by
        intro i hi
        obtain ⟨hi, hpay⟩ := mem_filter.mp hi
        apply mem_erase.mpr
        refine ⟨?_, hi⟩
        intro heq
        subst i
        rw [pb] at hpay
        exact hc (hpay.trans (min_le_left _ _))
      calc
        _ ≤ ∑ i ∈ S.erase b, P c i := sum_le_sum_of_subset_of_nonneg hsub
          (fun i hi _ => (hP c i (mem_erase.mp hi).2).1)
        _ ≤ 1 := by
          rw [← sum_erase_add _ _ ha', pd, pa, if_neg hc, zero_add]
          exact h.lim a ha
  · intro c Q B
    let r : Fin n → ℝ := fun i => max 0 (1.01*q i - fee (c i))
    have hr : ∀ i ∈ S, r i ≤ 1.01 * w i := by
      intro i hi
      have hc : 0 ≤ fee (c i) := by
        unfold fee
        split <;> linarith only [B.pos i hi]
      exact max_le (by linarith only [h.pos i hi, h.lo i hi])
        (by linarith only [h.lo i hi, hc])
    have heavy : ∀ i ∈ S, w i ≤ w a → ¬ c i ≤ 0.5 → r i ≤ 1.01 * (w a - 0.5) := by
      intro i hi hle hc
      apply max_le
      · linarith only [hxa']
      · rw [fee, if_neg hc]
        linarith only [h.lo i hi, hle, hc]
    have htail : ∑ i ∈ T, r i ≤ 1.01 * ∑ i ∈ T, w i := by
      rw [mul_sum]
      exact sum_le_sum fun i hi => hr i (ht hi)
    have hFin : r a + r b ≤ 1.01 * w a + 1.01 * (w a - 0.5) →
        w a - 0.0008 ≤ ∑ i ∈ win S P c, q i → Q ≤ 2.999 * ∑ i ∈ win S P c, q i := by
      intro hpair hres
      have hsharp : 1.01 * Q ≤ 1.006 + ∑ i ∈ S, r i := B.sharp
      rw [sum_pair ha hb] at hsharp
      linarith only [hsharp, hpair, htail, hd, hres, hxa']
    by_cases hc : c b ≤ 0.5
    · have hbw : b ∈ win S P c :=
        mem_filter.mpr ⟨hbs, by rw [pb]; exact le_min hc (B.live b hbs)⟩
      by_cases hc' : c a ≤ 0.5
      · have haw : a ∈ win S P c :=
          mem_filter.mpr ⟨ha, by rw [pa, if_pos hc]; exact hc'⟩
        have hpair : ({a,b} : Finset (Fin n)) ⊆ win S P c := by
          intro i hi
          rcases mem_insert.mp hi with he | he
          · exact he ▸ haw
          · exact (mem_singleton.mp he) ▸ hbw
        have hwin := subset_value h hpair
        rw [sum_insert (by simpa using Ne.symm hba), sum_singleton] at hwin
        have hplain := B.plain
        rw [sum_sub_distrib] at hplain
        linarith only [hwin, hplain, sum_nonneg B.pos, hxa', hz, he, hqa]
      · apply hFin
        · linarith only [heavy a ha le_rfl hc', hr b hbs, hab]
        have hwin := subset_value h (singleton_subset_iff.mpr hbw)
        rw [sum_singleton] at hwin
        linarith only [he, hwin]
    · have haw : a ∈ win S P c :=
        mem_filter.mpr ⟨ha, by rw [pa, if_neg hc]; exact B.live a ha⟩
      apply hFin
      · linarith only [heavy b hbs hab hc, hr a ha]
      have hwin := subset_value h (singleton_subset_iff.mpr haw)
      rw [sum_singleton] at hwin
      linarith only [hqa, hwin]

end LastPair

theorem hard (h : Ready S q w) (ha : a ∈ S) (hb : b ∈ S.erase a)
    (hab : w b ≤ w a) (hxa : w a < 0.55) (hz : ∑ i ∈ S, w i < 1.05)
    (hp : 1 < w a + w b) : Terminal S q w := by
  have hxa' : 0.5 < w a := by linarith only [hab, hp]
  have hqa := h.ident a ha hxa' (by linarith only [hxa])
  by_cases hd : 0.0008 ≤ w a - q b ∨ 0.0008 ≤ ∑ i ∈ (S.erase b).erase a, w i
  · exact LastPair.residual h ha hb hqa hab hxa hxa' hz hp hd
  · push Not at hd
    exact LastPair.halves h ha hb hqa hab hxa' hz hd.1 hd.2

end Procure

open Finset
namespace Procure

/-- Any announced group with cap sum in [0.7, 1] suffices in the narrow regime.
Offers of zero off the group permit free sellers to join. -/
private theorem middleGroup {n : ℕ} {S R : Finset (Fin n)} {q w : Fin n → ℝ}
    (h : Ready S q w) (hz : ∑ i ∈ S, w i < 1.05)
    (hR : R ⊆ S) (hlo : 0.7 ≤ ∑ i ∈ R, w i) (hhi : ∑ i ∈ R, w i ≤ 1) :
    Terminal S q w := by
  let P : (Fin n → ℝ) → Fin n → ℝ := fun _ i => if i ∈ R then w i else 0
  have hp (c : Fin n → ℝ) (i : Fin n) (hi : i ∈ S) : 0 ≤ P c i ∧ P c i ≤ w i := by
    have hw := (h.pos i hi).trans (h.lo i hi)
    unfold P
    split <;> simp [hw]
  refine ⟨P, hp, fun _ _ _ _ _ => rfl, ?_, ?_⟩
  · intro c _
    calc
      _ ≤ ∑ i ∈ S, P c i :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i hi _ => (hp c i hi).1)
      _ = ∑ i ∈ R, w i := by
        simp only [P, ← sum_filter]
        have hfilter : S.filter (· ∈ R) = R := by
          ext i
          rw [mem_filter]
          exact ⟨And.right, fun hi => ⟨hR hi, hi⟩⟩
        rw [hfilter]
      _ ≤ _ := hhi
  · intro c Q hQ
    have hinc : R ⊆ win S P c := by
      intro i hi
      exact mem_filter.mpr ⟨hR hi, by simpa [P, hi] using hQ.live i (hR hi)⟩
    have hq := sum_le_sum_of_subset_of_nonneg (f := q) hinc
      (fun i hi _ => h.pos i (mem_filter.mp hi).1)
    have hR' := sum_le_sum (s := R) (fun i hi => h.hi i (hR hi))
    rw [← mul_sum] at hR'
    have hcost := sum_nonneg hQ.pos
    have hbound := hQ.plain
    rw [sum_sub_distrib] at hbound
    linarith only [hz, hbound, hcost, hR', hq, hlo]

/-- Grow the group starting at a maximum item. Unless a pair already suffices,
every possible addition has cap at most 0.3. -/
private theorem middlePick {n : ℕ} {S : Finset (Fin n)} {q w : Fin n → ℝ}
    (h : Ready S q w) (a : Fin n) (ha : a ∈ S)
    (hxa : 0.45 < w a) (hz : ∑ i ∈ S, w i < 1.05)
    (pairs : ∀ b ∈ S.erase a, w a + w b ≤ 1) : Terminal S q w := by
  classical
  let C := S.powerset.filter (fun T => a ∈ T ∧ ∑ i ∈ T, w i ≤ 1)
  have hC : C.Nonempty := by
    refine ⟨{a}, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr ha), ?_⟩⟩
    simpa using h.lim a ha
  obtain ⟨R, hR, hmax⟩ := exists_max_image C Finset.card hC
  obtain ⟨hsub, hmem, hhi⟩ := mem_filter.mp hR
  have hs : R ⊆ S := mem_powerset.mp hsub
  by_cases hlo : 0.7 ≤ ∑ i ∈ R, w i
  · exact middleGroup h hz hs hlo hhi
  obtain ⟨b,hb,hnb⟩ : ∃ b ∈ S, b ∉ R := by
    by_contra! heq
    have e : R = S := subset_antisymm hs (fun i hi => heq i hi)
    rw [e] at hlo
    linarith only [h.total, hlo]
  have hba : b ≠ a := by rintro rfl; exact hnb hmem
  by_cases hsmall : w b ≤ 0.3
  · have ins : insert b R ∈ C := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hb hs),
        mem_insert_of_mem hmem, ?_⟩
      rw [sum_insert hnb]
      linarith only [hlo,hsmall]
    have hg := hmax _ ins
    rw [card_insert_of_notMem hnb] at hg
    omega
  · apply middleGroup (R := {a,b}) h hz
    · exact insert_subset ha (singleton_subset_iff.mpr hb)
    · rw [sum_pair hba.symm]
      linarith only [hsmall, hxa]
    · rw [sum_pair hba.symm]
      exact pairs b (mem_erase.mpr ⟨hba, hb⟩)

theorem terminalReady {n : ℕ} {S : Finset (Fin n)} {q w : Fin n → ℝ}
    (h : Ready S q w) (a : Fin n) (ha : a ∈ S)
    (hm : ∀ i ∈ S, w i ≤ w a) (hy : ∑ i ∈ S.erase a, w i ≤ 1) :
    Terminal S q w := by
  by_cases hr : 1.05 ≤ ∑ i ∈ S, w i ∨ 0.55 ≤ w a ∨ 0.55 ≤ ∑ i ∈ S.erase a, w i
  · exact easy h ha hy hr
  push Not at hr
  obtain ⟨hz,hxa,hys⟩ := hr
  have hl : 0.45 < w a := by
    linarith only [h.total,hys,sum_erase_add _ w ha]
  by_cases hp : ∀ b ∈ S.erase a, w a + w b ≤ 1
  · exact middlePick h a ha hl hz hp
  push Not at hp
  obtain ⟨b,hb,hbig⟩ := hp
  exact hard h ha hb (hm b (mem_erase.mp hb).2) hxa hz hbig

end Procure

open OMA.S_finance_budget_feasible_below_three
namespace Procure

/-- Normalize each bid by the public budget and then pay in the original currency.
Updating a bid commutes with normalization, so both utilities scale by the same factor. -/
theorem scaleBack {n : ℕ} (v : Fin n → ℝ) (B : ℝ) (hB : 0 < B)
    (W : (Fin n → ℝ) → Finset (Fin n)) (p : (Fin n → ℝ) → Fin n → ℝ)
    (adm : Admissible 1 W p)
    (bound : ∀ c : Fin n → ℝ, (∀ i, c i ∈ Set.Icc 0 1) →
      ∀ T : Finset (Fin n), (∑ i ∈ T, c i) ≤ 1 → (∑ i ∈ T, v i) ≤ 2.999 * ∑ i ∈ W c, v i) :
    ∃ (Y : (Fin n → ℝ) → Finset (Fin n)) (z : (Fin n → ℝ) → Fin n → ℝ),
      Admissible B Y z ∧ ∀ c : Fin n → ℝ, (∀ i, c i ∈ Set.Icc 0 B) →
        OPT v B c ≤ 2.999 * ∑ i ∈ Y c, v i := by
  let d := fun (c : Fin n → ℝ) i => c i / B
  have hunit : ∀ x ∈ Set.Icc (0 : ℝ) B, x / B ∈ Set.Icc (0 : ℝ) 1 :=
    fun _ hx => ⟨div_nonneg hx.1 hB.le, (div_le_one hB).mpr hx.2⟩
  have hd (c : Fin n → ℝ) (i : Fin n) : B * d c i = c i := mul_div_cancel₀ _ hB.ne'
  refine ⟨fun c => W (d c), fun c i => B * p (d c) i, ?_, ?_⟩
  · intro c hc
    obtain ⟨hn, hz, hir, ht, hsum⟩ := adm (d c) (fun i => hunit _ (hc i))
    refine ⟨fun i => mul_nonneg hB.le (hn i), ?_, ?_, ?_, ?_⟩
    · intro i hi
      exact (congrArg (B * ·) (hz i hi)).trans (mul_zero B)
    · intro i hi
      exact (hd c i).ge.trans (mul_le_mul_of_nonneg_left (hir i hi) hB.le)
    · intro i x hx
      have hu : d (Function.update c i x) = Function.update (d c) i (x / B) := by
        funext j
        by_cases hji : j = i
        · subst j
          simp [d]
        · simp [d, Function.update_of_ne hji]
      have hu' := mul_le_mul_of_nonneg_left (ht i _ (hunit _ hx)) hB.le
      rw [← hu] at hu'
      simpa only [mul_sub, mul_ite, hd, mul_zero] using hu'
    · rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hsum hB.le).trans_eq (mul_one B)
  · intro c hc
    unfold OPT
    apply csSup_le
    · exact ⟨0, ∅, by simpa using hB.le, by simp⟩
    · rintro _ ⟨T, hT, rfl⟩
      apply bound (d c) (fun i => hunit _ (hc i)) T
      apply (mul_le_mul_iff_right₀ hB).mp
      simpa only [Finset.mul_sum, hd, mul_one] using hT

end Procure

open Finset
open OMA.S_finance_budget_feasible_below_three
namespace Procure

variable {n : ℕ}

def UnitSolution (v : Fin n → ℝ) : Prop :=
  ∃ (W : (Fin n → ℝ) → Finset (Fin n)) (p : (Fin n → ℝ) → Fin n → ℝ),
    Admissible 1 W p ∧
    ∀ c : Fin n → ℝ, (∀ i, c i ∈ Set.Icc 0 1) →
      ∀ T : Finset (Fin n), (∑ i ∈ T, c i) ≤ 1 → (∑ i ∈ T, v i) ≤ 2.999 * ∑ i ∈ W c, v i

-- Select a single tariff for a given surviving set and clock, independently
-- of the route by which they were reached.
def menu (v : Fin n → ℝ) (S : Finset (Fin n)) (r : ℝ) :
    (Fin n → ℝ) → Fin n → ℝ := by
  classical
  exact if h : Terminal S (scaledV v r) (weights v r) then Classical.choose h else 0

theorem menu_eq {v : Fin n → ℝ} {S : Finset (Fin n)} {r : ℝ}
    (h : Terminal S (scaledV v r) (weights v r)) :
    menu v S r = Classical.choose h := by
  classical
  exact dif_pos h

theorem clearedMenu {v t : Fin n → ℝ} {S : Finset (Fin n)} {M r : ℝ}
    (hv : ∀ i, 0 ≤ v i) (hm : ∀ i, M * v i ≤ 1) (h : Clears v t M S r) :
    Terminal S (scaledV v r) (weights v r) := by
  obtain ⟨a,ha,hmx,hy⟩ := h.top
  exact terminalReady (ready_of_clear hv hm h) a ha
    (fun i hi => cap_mono (mul_le_mul_of_nonneg_left (hmx i hi) h.pos.le)) hy

theorem unit_pos (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i) (M : ℝ)
    (hM : 0 < M) (hm : ∀ i, M * v i ≤ 1) (hmax : ∃ k, M * v k = 1) : UnitSolution v := by
  classical
  obtain ⟨b,pub⟩ := public_clock v hM
  choose S r tr using (fun c : Fin n → ℝ => hasTrace b (ratings M v c) univ M)
  let D := fun c : Fin n → ℝ => ∀ i, c i ∈ Set.Icc (0:ℝ) 1
  let P := fun c : Fin n → ℝ => menu v (S c) (r c) c
  let W := fun c : Fin n → ℝ => win (S c) (menu v (S c) (r c)) c
  let pay := fun (c : Fin n → ℝ) (i : Fin n) => if i ∈ W c then P c i else 0
  have clear (c) (hc : D c) := run_clears hv hM hmax pub hc (tr c)
  have good (c) (hc : D c) := clearedMenu hv hm (clear c hc)
  have price (c) (hc : D c) (i) (hi : i ∈ S c) : 0 ≤ P c i ∧ P c i ≤ weights v (r c) i := by
    dsimp only [P]
    rw [menu_eq (good c hc)]
    exact (Classical.choose_spec (good c hc)).1 c i hi
  have wi (c) (i) : i ∈ W c ↔ i ∈ S c ∧ c i ≤ P c i := mem_filter
  -- A profitable bid change would imply strict slack below its payment,
  -- hence below the surviving cap. Stability gives the identical offer.
  have incentive (c d : Fin n → ℝ) (hc : D c) (hd : D d)
      (i : Fin n) (he : ∀ j, j ≠ i → d j = c j)
      (hi : i ∈ W d) (hlt : c i < P d i) : i ∈ W c ∧ P d i = P c i := by
    have his := ((wi d i).mp hi).1
    have hcd := clear d hd
    have hsc : ratings M v c i < r d :=
      (score_prop (hv i) (hc i).2 hcd.pos hcd.lim).2.1
        (hlt.trans_le (price d hd i his).2)
    have ht : ∀ j, j ≠ i → ratings M v d j = ratings M v c j := by
      intro j hj
      unfold ratings
      rw [he j hj]
    obtain ⟨hs,hr⟩ := (tr d).stable (tr c) his ht hsc
    have ep : P d i = P c i := by
      dsimp only [P]
      rw [← hs,← hr,menu_eq (good d hd)]
      exact (Classical.choose_spec (good d hd)).2.1 d c i his (fun j _ hj => he j hj)
    exact ⟨(wi c i).mpr ⟨hs ▸ his, hlt.le.trans_eq ep⟩,ep⟩
  refine ⟨W,pay, ?_, ?_⟩
  · intro c hc
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i
      by_cases hi : i ∈ W c
      · rw [show pay c i = P c i from if_pos hi]; exact (price c hc i ((wi c i).mp hi).1).1
      · rw [show pay c i = 0 from if_neg hi]
    · exact fun i hi => if_neg hi
    · intro i hi
      dsimp only [pay]
      rw [if_pos hi]
      exact ((wi c i).mp hi).2
    · intro i x hx
      let d := Function.update c i x
      have he (j) (hj : j ≠ i) : d j = c j := Function.update_of_ne hj _ _
      have hd : D d := by
        intro j
        by_cases h : j = i
        · subst j; simpa [d] using hx
        · rw [he j h]; exact hc j
      have ir : 0 ≤ pay c i - (if i ∈ W c then c i else 0) := by
        dsimp only [pay]
        split
        next h => exact sub_nonneg.mpr ((wi c i).mp h).2
        next => exact sub_nonneg.mpr le_rfl
      change pay d i - (if i ∈ W d then c i else 0) ≤ _
      by_cases h : i ∈ W d
      · dsimp only [pay]
        rw [if_pos h,if_pos h]
        by_cases hlt : c i < P d i
        · obtain ⟨hi,ep⟩ := incentive c d hc hd i he h hlt
          rw [if_pos hi, if_pos hi, ep]
        exact (sub_nonpos.mpr (le_of_not_gt hlt)).trans ir
      · rw [show pay d i = 0 from if_neg h,if_neg h,sub_zero]
        exact ir
    · change (∑ i, if i ∈ W c then P c i else 0) ≤ 1
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      dsimp only [W, P]
      rw [menu_eq (good c hc)]
      exact (Classical.choose_spec (good c hc)).2.2.1 c ((clear c hc).inCost hv hc)
  · intro c hc T ht
    have hs := clear c hc
    have bd := mkBound (ready_of_clear hv hm hs) (fun i => (hc i).1)
      (hs.inCost hv hc) (hs.outCost hv hc) T ht
    have hq : (∑ i ∈ T, scaledV v (r c) i) ≤ 2.999 * ∑ i ∈ W c, scaledV v (r c) i := by
      dsimp only [W]
      rw [menu_eq (good c hc)]
      exact (Classical.choose_spec (good c hc)).2.2.2 c _ bd
    unfold scaledV at hq
    rw [← mul_sum, ← mul_sum, mul_left_comm] at hq
    exact (mul_le_mul_iff_right₀ hs.pos).mp hq

end Procure

open Finset
open OMA.S_finance_budget_feasible_below_three

namespace Procure

theorem unit_all {n : ℕ} (hn : 1 ≤ n) (v : Fin n → ℝ)
    (hv : ∀ i, 0 ≤ v i) : UnitSolution v := by
  obtain ⟨k,_,hm⟩ := univ.exists_max_image v (show (univ : Finset (Fin n)).Nonempty
    from ⟨⟨0,hn⟩,mem_univ _⟩)
  rcases (hv k).eq_or_lt with hz|hp
  · have hv0 : ∀ i, v i = 0 := fun i => le_antisymm
      ((hm i (mem_univ i)).trans_eq hz.symm) (hv i)
    refine ⟨fun _ => ∅,fun _ _ => 0,?_,?_⟩
    · simp [Admissible]
    · simp [hv0]
  have hM : 0 < (v k)⁻¹ := inv_pos.mpr hp
  have e := inv_mul_cancel₀ hp.ne'
  exact unit_pos v hv _ hM (fun i =>
    (mul_le_mul_of_nonneg_left (hm i (mem_univ i)) hM.le).trans_eq e) ⟨k,e⟩

end Procure

theorem OMA.solution : type_of% @OMA.S_finance_budget_feasible_below_three.main := by
  refine ⟨2.999, by norm_num, ?_⟩
  intro n hn v hv B hB
  obtain ⟨W,p,adm,bound⟩ := Procure.unit_all hn v hv
  exact Procure.scaleBack v B hB W p adm bound
