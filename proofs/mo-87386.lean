import OMAStatements.S_mo_87386
import Mathlib

namespace OMA.S_mo_87386
open Filter Topology

lemma mult_inc : ∀ i : Fin 3, ∀ a : Letter, multiplicity (inc i) a = if a.val = i.val + 2 then 1 else (if i.val ≤ a.val ∧ a.val ≤ i.val + 2 then 1 else 0) := by
  decide

lemma mult_zig : ∀ i : Fin 4, ∀ a : Letter, multiplicity (zig i) a = if a.val = i.val then 2 else (if a.val = i.val + 1 then 1 else 0) := by
  decide

lemma inc_inj : Function.Injective inc := by decide
lemma zig_inj : Function.Injective zig := by decide

lemma inc_ne : inc 1 ≠ inc 0 ∧ inc 2 ≠ inc 0 := by decide
lemma zig_ne : zig 1 ≠ zig 0 ∧ zig 2 ≠ zig 0 ∧ zig 3 ≠ zig 0 ∧ zig 2 ≠ zig 1 ∧ zig 3 ≠ zig 1 ∧ zig 3 ≠ zig 2 := by decide

lemma part4 : IsGreatest (objectives increasing (fun _ => 1/5)) (1/5) := by
  constructor
  · refine ⟨fun t => if t = inc 0 then 1/5 else 0, ⟨?_, ?_⟩, ?_⟩
    · intro t _; dsimp only; split_ifs <;> norm_num
    · intro a
      rw [increasing, Finset.sum_image (fun x _ y _ h => inc_inj h), Fin.sum_univ_three]
      simp only [mult_inc, inc_ne.1, inc_ne.2, if_true, if_false]
      fin_cases a <;> norm_num
    · rw [increasing, Finset.sum_image (fun x _ y _ h => inc_inj h), Fin.sum_univ_three]
      simp only [inc_ne.1, inc_ne.2, if_true, if_false]; norm_num
  · rintro r ⟨x, ⟨hx0, hx⟩, rfl⟩
    have h := hx 2
    rw [increasing, Finset.sum_image (fun x _ y _ h => inc_inj h), Fin.sum_univ_three] at h ⊢
    simp only [mult_inc] at h
    norm_num at h
    linarith

lemma part5 : IsGreatest (objectives repeated (fun _ => 1/5)) (23/80) := by
  constructor
  · refine ⟨fun t => if t = zig 0 then 1/10 else if t = zig 1 then 1/20 else if t = zig 2 then 3/40 else if t = zig 3 then 1/16 else 0, ⟨?_, ?_⟩, ?_⟩
    · intro t _; dsimp only; split_ifs <;> norm_num
    · intro a
      rw [repeated, Finset.sum_image (fun x _ y _ h => zig_inj h), Fin.sum_univ_four]
      simp only [mult_zig, zig_ne, if_true, if_false]
      fin_cases a <;> norm_num
    · rw [repeated, Finset.sum_image (fun x _ y _ h => zig_inj h), Fin.sum_univ_four]
      simp only [zig_ne, if_true, if_false]; norm_num
  · rintro r ⟨x, ⟨hx0, hx⟩, rfl⟩
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    have h3 := hx 3
    rw [repeated, Finset.sum_image (fun x _ y _ h => zig_inj h), Fin.sum_univ_four] at h0 h1 h2 h3 ⊢
    simp only [mult_zig] at h0 h1 h2 h3
    norm_num at h0 h1 h2 h3
    have := hx0 (zig 3) (by simp [repeated])
    linarith

def PD {n : ℕ} (l : List (Triple n)) (U : Finset (Fin n)) (T : Finset (Triple n)) : Prop :=
  T ⊆ l.toFinset ∧ positionDisjoint T ∧ ∀ v ∈ T, Disjoint (footprint v) U

lemma fp_disj_iff {n : ℕ} (v u : Triple n) : Disjoint (footprint v) (footprint u) ↔ ∀ i j, v i ≠ u j := by
  rw [Finset.disjoint_left]
  simp only [footprint, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro h i j e; exact h ⟨i, rfl⟩ ⟨j, e.symm⟩
  · rintro h x ⟨i, rfl⟩ ⟨j, e⟩; exact h i j e.symm

lemma best_ub {n : ℕ} : ∀ (l : List (Triple n)) (U : Finset (Fin n)) (T : Finset (Triple n)),
    PD l U T → T.card ≤ best l U := by
  classical
  intro l
  induction l with
  | nil => intro U T ⟨h1, _, _⟩; simp at h1; subst h1; simp [best]
  | cons v rest ih =>
    intro U T ⟨h1, h2, h3⟩
    by_cases hv : v ∈ T
    · have hd := h3 v hv
      simp only [best, hd, if_true]
      have : (T.erase v).card ≤ best rest (U ∪ footprint v) := by
        apply ih
        refine ⟨?_, ?_, ?_⟩
        · intro u hu
          have hu' := Finset.mem_erase.1 hu
          have := h1 hu'.2
          simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at this
          rcases this with h | h
          · exact absurd h hu'.1
          · simpa using h
        · intro a ha b hb hab; exact h2 a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab
        · intro u hu
          have hu' := Finset.mem_erase.1 hu
          rw [Finset.disjoint_union_right]
          exact ⟨h3 u hu'.2, (fp_disj_iff _ _).2 (h2 u hu'.2 v hv hu'.1)⟩
      have := Finset.card_erase_add_one hv
      omega
    · have : T.card ≤ best rest U := by
        apply ih
        refine ⟨?_, h2, h3⟩
        intro u hu
        have := h1 hu
        simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at this
        rcases this with h | h
        · subst h; exact absurd hu hv
        · simpa using h
      simp only [best]
      split_ifs <;> omega

lemma best_ach {n : ℕ} : ∀ (l : List (Triple n)) (U : Finset (Fin n)),
    ∃ T, PD l U T ∧ T.card = best l U := by
  classical
  intro l
  induction l with
  | nil => intro U; exact ⟨∅, ⟨by simp, by simp [positionDisjoint], by simp⟩, by simp [best]⟩
  | cons v rest ih =>
    intro U
    have sub : ∀ T, PD rest U T → PD (v :: rest) U T := by
      intro T ⟨h1, h2, h3⟩
      refine ⟨fun x hx => ?_, h2, h3⟩
      simp only [List.toFinset_cons, Finset.mem_insert]; exact Or.inr (h1 hx)
    obtain ⟨T1, hT1, e1⟩ := ih U
    by_cases hd : Disjoint (footprint v) U
    · obtain ⟨T2, ⟨h1, h2, h3⟩, e2⟩ := ih (U ∪ footprint v)
      have hvT : v ∉ T2 := by
        intro hv
        have := Finset.disjoint_union_right.1 (h3 v hv)
        have h0 : v 0 ∈ footprint v := by simp [footprint]
        exact Finset.disjoint_left.1 this.2 h0 h0
      simp only [best, hd, if_true]
      by_cases hc : best rest U ≤ 1 + best rest (U ∪ footprint v)
      · refine ⟨insert v T2, ⟨?_, ?_, ?_⟩, ?_⟩
        · intro x hx
          simp only [List.toFinset_cons, Finset.mem_insert] at hx ⊢
          rcases hx with h | h
          · exact Or.inl h
          · exact Or.inr (h1 h)
        · intro a ha b hb hab
          simp only [Finset.mem_insert] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact absurd rfl hab
          · intro i j e
            exact (fp_disj_iff _ _).1 (Finset.disjoint_union_right.1 (h3 b hb)).2.symm i j e
          · exact (fp_disj_iff _ _).1 (Finset.disjoint_union_right.1 (h3 a ha)).2
          · exact h2 a ha b hb hab
        · intro u hu
          simp only [Finset.mem_insert] at hu
          rcases hu with rfl | hu
          · exact hd
          · exact (Finset.disjoint_union_right.1 (h3 u hu)).1
        · rw [Finset.card_insert_of_notMem hvT]; omega
      · exact ⟨T1, sub _ hT1, by omega⟩
    · simp only [best, hd, if_false]
      exact ⟨T1, sub _ hT1, e1⟩

lemma part2 (n : ℕ) (w : Fin n → Letter) (F : Finset Pattern) (l : List (Triple n))
    (hl : l.toFinset = occurs w F) : best l ∅ = packing w F := by
  classical
  unfold packing
  apply le_antisymm
  · obtain ⟨T, ⟨h1, h2, _⟩, e⟩ := best_ach l ∅
    rw [← e]
    convert Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hl ▸ h1), h2⟩)
  · convert Finset.sup_le (fun T hT => best_ub l ∅ T ?_)
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    exact ⟨hl ▸ hT.1, hT.2, fun v _ => Finset.disjoint_empty_right _⟩

def Acnt (w : ℕ → Letter) (a : Letter) (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, if w i = a then 1 else 0
def Bc (w : ℕ → Letter) (t : Pattern) (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, if w j = t 1 then Acnt w (t 0) j else 0
def Cc (w : ℕ → Letter) (t : Pattern) (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, if w k = t 2 then Bc w t k else 0

lemma scan_eq (w : ℕ → Letter) (t : Pattern) (n : ℕ) : scan w t n = (Acnt w (t 0) n, Bc w t n, Cc w t n) := by
  induction n with
  | zero => simp [scan, Acnt, Bc, Cc]
  | succ n ih =>
    simp only [scan, ih, Acnt, Bc, Cc, Finset.sum_range_succ]

lemma sum_lt_filter (n k : ℕ) (hk : k ≤ n) (P : ℕ → Prop) [DecidablePred P] (g : ℕ → ℕ) :
    ∑ j ∈ Finset.range n, (if j < k ∧ P j then g j else 0) = ∑ j ∈ Finset.range k, (if P j then g j else 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Finset.sum_range_add]
  have : ∑ x ∈ Finset.range m, (if k + x < k ∧ P (k + x) then g (k + x) else 0) = 0 :=
    Finset.sum_eq_zero (fun x _ => by simp)
  rw [this, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_range] at hj
  simp [hj]

def e3 (α : Type) : (Fin 3 → α) ≃ α × α × α where
  toFun v := (v 2, v 1, v 0)
  invFun p := ![p.2.2, p.2.1, p.1]
  left_inv v := by funext i; fin_cases i <;> rfl
  right_inv p := rfl

lemma strictMono3 {n : ℕ} (v : Triple n) : StrictMono v ↔ v 0 < v 1 ∧ v 1 < v 2 := by
  rw [Fin.strictMono_iff_lt_succ, Fin.forall_fin_two]
  rfl

lemma card_pat (w : ℕ → Letter) (t : Pattern) (n : ℕ) :
    (Finset.univ.filter fun v : Triple n => StrictMono v ∧ (wordPrefix w n ∘ v) = t).card = Cc w t n := by
  rw [Finset.card_filter]
  rw [Fintype.sum_equiv (e3 (Fin n)) _ (fun p => if p.2.2 < p.2.1 ∧ p.2.1 < p.1 ∧ w p.2.2 = t 0 ∧ w p.2.1 = t 1 ∧ w p.1 = t 2 then 1 else 0)]
  swap
  · intro v
    have : (StrictMono v ∧ (wordPrefix w n ∘ v) = t) ↔ (v 0 < v 1 ∧ v 1 < v 2 ∧ w (v 0) = t 0 ∧ w (v 1) = t 1 ∧ w (v 2) = t 2) := by
      rw [strictMono3, funext_iff, Fin.forall_fin_succ, Fin.forall_fin_two]
      simp only [Function.comp, wordPrefix]
      tauto
    simp only [this, Fin.lt_def]; rfl
  rw [Fintype.sum_prod_type, Cc, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Fintype.sum_prod_type]
  dsimp only
  by_cases hk2 : w k = t 2
  · rw [if_pos hk2, Bc, ← sum_lt_filter n k k.isLt.le, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hj2 : (j:ℕ) < k ∧ w j = t 1
    · rw [if_pos hj2, Acnt, ← sum_lt_filter n j j.isLt.le, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [Fin.lt_def, hk2, hj2, and_true, true_and]
    · rw [if_neg hj2]; apply Finset.sum_eq_zero; intro i _; rw [if_neg]; tauto
  · rw [if_neg hk2]; apply Finset.sum_eq_zero; intro j _; apply Finset.sum_eq_zero; intro i _; rw [if_neg]; tauto

lemma part1 (w : ℕ → Letter) (F : Finset Pattern) (n : ℕ) :
    overlapCount w F n = (occurs (wordPrefix w n) F).card := by
  classical
  unfold overlapCount occurs
  rw [Finset.card_eq_sum_card_fiberwise (f := fun v : Triple n => wordPrefix w n ∘ v) (t := F)]
  · apply Finset.sum_congr rfl
    intro t _
    rw [scan_eq]
    dsimp only
    rw [← card_pat, Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro v _
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ ‹t ∈ F›⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
  · intro v hv
    exact (Finset.mem_filter.1 hv).2.2

def SO (f : ℕ → ℝ) (d : ℕ) : Prop := ∀ ε > 0, ∃ C, ∀ n : ℕ, |f n| ≤ C + ε * (n:ℝ)^d

lemma L0 (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) (d e : ℕ) (hde : d < e) :
    ∃ C', ∀ n : ℕ, C * (n:ℝ)^d ≤ C' + ε * (n:ℝ)^e := by
  refine ⟨C * (C/ε)^d, fun n => ?_⟩
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  by_cases h : (n:ℝ) ≤ C/ε
  · have h1 : (n:ℝ)^d ≤ (C/ε)^d := pow_le_pow_left₀ hn0 h d
    have h2 : 0 ≤ ε * (n:ℝ)^e := by positivity
    nlinarith
  · push Not at h
    have hCn : C < ε * n := by rwa [div_lt_iff₀ hε, mul_comm] at h
    have hn1 : (1:ℝ) ≤ n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp at hCn; linarith
      · exact_mod_cast h0
    have h3 : (n:ℝ)^(d+1) ≤ (n:ℝ)^e := pow_le_pow_right₀ hn1 hde
    have h4 : C * (n:ℝ)^d ≤ ε * n * (n:ℝ)^d := mul_le_mul_of_nonneg_right hCn.le (by positivity)
    have h5 : 0 ≤ C * (C/ε)^d := by positivity
    have : ε * n * (n:ℝ)^d = ε * (n:ℝ)^(d+1) := by ring
    nlinarith

lemma SO_pos {f : ℕ → ℝ} {d : ℕ} (h : SO f d) : ∀ ε > 0, ∃ C, 0 ≤ C ∧ ∀ n : ℕ, |f n| ≤ C + ε * (n:ℝ)^d := by
  intro ε hε
  obtain ⟨C, hC⟩ := h ε hε
  exact ⟨|C|, abs_nonneg _, fun n => (hC n).trans (by linarith [le_abs_self C])⟩

lemma SO_add {f g : ℕ → ℝ} {d : ℕ} (hf : SO f d) (hg : SO g d) : SO (fun n => f n + g n) d := by
  intro ε hε
  obtain ⟨C1, h1⟩ := hf (ε/2) (by linarith)
  obtain ⟨C2, h2⟩ := hg (ε/2) (by linarith)
  refine ⟨C1 + C2, fun n => ?_⟩
  have := abs_add_le (f n) (g n)
  have := h1 n; have := h2 n
  linarith

lemma SO_smul {f : ℕ → ℝ} {d : ℕ} (c : ℝ) (hf : SO f d) : SO (fun n => c * f n) d := by
  intro ε hε
  obtain ⟨C, h⟩ := hf (ε/(|c|+1)) (by positivity)
  refine ⟨(|c|+1) * |C|, fun n => ?_⟩
  rw [abs_mul]
  have h1 := h n
  have hc : 0 ≤ |c| := abs_nonneg c
  have hp : 0 ≤ (n:ℝ)^d := by positivity
  have e1 : |c| * |f n| ≤ (|c|+1) * |f n| := by nlinarith [abs_nonneg (f n)]
  have e2 : (|c|+1) * |f n| ≤ (|c|+1) * (C + ε / (|c|+1) * (n:ℝ)^d) := mul_le_mul_of_nonneg_left h1 (by linarith)
  have e3 : (|c|+1) * (C + ε / (|c|+1) * (n:ℝ)^d) = (|c|+1) * C + ε * (n:ℝ)^d := by
    field_simp
  have e4 : (|c|+1) * C ≤ (|c|+1) * |C| := mul_le_mul_of_nonneg_left (le_abs_self C) (by linarith)
  linarith

lemma SO_congr {f g : ℕ → ℝ} {d : ℕ} (hf : SO f d) (h : ∀ n, f n = g n) : SO g d := by
  intro ε hε; obtain ⟨C, hC⟩ := hf ε hε; exact ⟨C, fun n => h n ▸ hC n⟩

lemma SO_mono {f : ℕ → ℝ} {d e : ℕ} (hf : SO f d) (hde : d < e) : SO f e := by
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := SO_pos hf 1 one_pos
  obtain ⟨C', hC'⟩ := L0 1 ε zero_le_one hε d e hde
  exact ⟨C + C', fun n => by have := hC n; have := hC' n; linarith⟩

lemma SO_of_tendsto {f : ℕ → ℝ} {L : ℝ} (h : Tendsto (fun n => f n / n) atTop (𝓝 L)) :
    SO (fun n => f n - L * n) 1 := by
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 h) ε hε
  refine ⟨∑ k ∈ Finset.range (N+1), |f k - L * k|, fun n => ?_⟩
  have hs : 0 ≤ ∑ k ∈ Finset.range (N+1), |f k - L * k| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  by_cases hn : n < N + 1
  · have := Finset.single_le_sum (f := fun k => |f k - L * k|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hn)
    have : 0 ≤ ε * (n:ℝ)^1 := by positivity
    linarith
  · push Not at hn
    have h1 := hN n (by omega)
    rw [Real.dist_eq] at h1
    have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have : f n - L * n = n * (f n / n - L) := by field_simp
    dsimp only
    rw [this, abs_mul, abs_of_pos hnpos]
    have : (n:ℝ) * |f n / ↑n - L| ≤ n * ε := mul_le_mul_of_nonneg_left h1.le hnpos.le
    nlinarith

lemma tendsto_of_SO {f : ℕ → ℝ} {L : ℝ} {d : ℕ} (hd : 1 ≤ d) (h : SO (fun n => f n - L * (n:ℝ)^d) d) :
    Tendsto (fun n => f n / (n:ℝ)^d) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := SO_pos h (ε/2) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨N + 1, fun n hn => ?_⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnN : (N:ℝ) + 1 ≤ n := by exact_mod_cast hn
  have hpow : (n:ℝ) ≤ (n:ℝ)^d := by
    calc (n:ℝ) = (n:ℝ)^1 := (pow_one _).symm
      _ ≤ (n:ℝ)^d := pow_le_pow_right₀ hn1 hd
  have hpos : (0:ℝ) < (n:ℝ)^d := by positivity
  rw [Real.dist_eq]
  have : f n / (n:ℝ)^d - L = (f n - L * (n:ℝ)^d) / (n:ℝ)^d := by field_simp
  rw [this, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
  have h1 := hC n
  have : 2 * C < ε * N := by rw [div_lt_iff₀ hε] at hN; linarith
  have : 2 * C < ε * (n:ℝ)^d := by nlinarith
  linarith

lemma SO_sum (u e : ℕ → ℝ) {d : ℕ} (hd : 1 ≤ d) (hu : ∀ k, |u k| ≤ 1) (he : SO e d) :
    SO (fun n => ∑ k ∈ Finset.range n, u k * e k) (d+1) := by
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := SO_pos he (ε/2) (by linarith)
  obtain ⟨C', hC'⟩ := L0 C (ε/2) hC0 (by linarith) 1 (d+1) (by omega)
  refine ⟨C', fun n => ?_⟩
  have h1 : |∑ k ∈ Finset.range n, u k * e k| ≤ ∑ k ∈ Finset.range n, (C + ε/2 * (n:ℝ)^d) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k hk => ?_))
    rw [abs_mul]
    have hk' : (k:ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.1 hk).le
    have : (k:ℝ)^d ≤ (n:ℝ)^d := pow_le_pow_left₀ (Nat.cast_nonneg k) hk' d
    have := hC k
    have := hu k
    have : |u k| * |e k| ≤ 1 * |e k| := mul_le_mul_of_nonneg_right (hu k) (abs_nonneg _)
    nlinarith
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  have := hC' n
  have e : (n:ℝ) * (C + ε / 2 * ↑n ^ d) = C * (n:ℝ)^1 + ε/2 * (n:ℝ)^(d+1) := by ring
  dsimp only
  nlinarith

lemma abel_id (u : ℕ → ℝ) (q : ℝ) (d n : ℕ) :
    ∑ k ∈ Finset.range n, u k * (k:ℝ)^d - q * ∑ k ∈ Finset.range n, (k:ℝ)^d
      = (∑ k ∈ Finset.range n, u k - q * n) * (n:ℝ)^d
        - ∑ k ∈ Finset.range n, (∑ i ∈ Finset.range (k+1), u i - q * ((k:ℝ)+1)) * (((k:ℝ)+1)^d - (k:ℝ)^d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ (fun k => (∑ i ∈ Finset.range (k+1), u i - q * ((k:ℝ)+1)) * (((k:ℝ)+1)^d - (k:ℝ)^d))]
    rw [Finset.sum_range_succ u n] at *
    push_cast
    linear_combination ih

lemma SO_mid (u : ℕ → ℝ) (q : ℝ) {d : ℕ} (hd : 1 ≤ d)
    (hU : SO (fun n => ∑ k ∈ Finset.range n, u k - q * n) 1) :
    SO (fun n => ∑ k ∈ Finset.range n, u k * (k:ℝ)^d - q * ∑ k ∈ Finset.range n, (k:ℝ)^d) (d+1) := by
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := SO_pos hU (ε/4) (by linarith)
  obtain ⟨C', hC'⟩ := L0 (2*C) (ε/2) (by linarith) (by linarith) d (d+1) (by omega)
  refine ⟨C', fun n => ?_⟩
  dsimp only
  rw [abel_id]
  set E : ℕ → ℝ := fun m => ∑ k ∈ Finset.range m, u k - q * m with hE
  have hEb : ∀ m, |E m| ≤ C + ε/4 * m := fun m => by simpa using hC m
  have hnp : (0:ℝ) ≤ (n:ℝ)^d := by positivity
  have h1 : |E n * (n:ℝ)^d| ≤ (C + ε/4 * n) * (n:ℝ)^d := by
    rw [abs_mul, abs_of_nonneg hnp]; exact mul_le_mul_of_nonneg_right (hEb n) hnp
  have hΔ : ∀ k : ℕ, 0 ≤ ((k:ℝ)+1)^d - (k:ℝ)^d := fun k => by
    have := pow_le_pow_left₀ (Nat.cast_nonneg k) (show (k:ℝ) ≤ k+1 by linarith) d; linarith
  have h2 : |∑ k ∈ Finset.range n, E (k+1) * (((k:ℝ)+1)^d - (k:ℝ)^d)| ≤ (C + ε/4 * n) * (n:ℝ)^d := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ k ∈ Finset.range n, |E (k+1) * (((k:ℝ)+1)^d - (k:ℝ)^d)| ≤ (C + ε/4 * n) * (((k:ℝ)+1)^d - (k:ℝ)^d) := by
      intro k hk
      rw [abs_mul, abs_of_nonneg (hΔ k)]
      apply mul_le_mul_of_nonneg_right _ (hΔ k)
      have hk' : ((k+1:ℕ):ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.1 hk)
      have := hEb (k+1)
      nlinarith
    refine (Finset.sum_le_sum this).trans ?_
    rw [← Finset.mul_sum]
    have ht := Finset.sum_range_sub (fun k : ℕ => (k:ℝ)^d) n
    simp only [Nat.cast_add, Nat.cast_one] at ht
    rw [ht]
    have h00 : (0:ℝ) ≤ ((0:ℕ):ℝ)^d := by positivity
    have h01 : 0 ≤ C + ε/4 * n := by positivity
    nlinarith [mul_nonneg h01 h00]
  have h3 := abs_sub (E n * (n:ℝ)^d) (∑ k ∈ Finset.range n, E (k+1) * (((k:ℝ)+1)^d - (k:ℝ)^d))
  have h4 := hC' n
  have h5 : (n:ℝ) * (n:ℝ)^d = (n:ℝ)^(d+1) := by ring
  have hE' : ∀ k : ℕ, (∑ i ∈ Finset.range (k+1), u i - q * ((k:ℝ)+1)) = E (k+1) := fun k => by
    simp [hE]
  simp only [hE'] 
  nlinarith

lemma SO_pow (c : ℝ) {d e : ℕ} (hde : d < e) : SO (fun n => c * (n:ℝ)^d) e := by
  intro ε hε
  obtain ⟨C', h⟩ := L0 |c| ε (abs_nonneg c) hε d e hde
  refine ⟨C', fun n => ?_⟩
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)^d)]
  exact h n

lemma W (u g : ℕ → ℝ) (q α : ℝ) {d : ℕ} (hd : 1 ≤ d) (hu : ∀ k, |u k| ≤ 1)
    (hU : SO (fun n => ∑ k ∈ Finset.range n, u k - q * n) 1)
    (hg : SO (fun k => g k - α * (k:ℝ)^d) d)
    (hS : SO (fun n => ∑ k ∈ Finset.range n, (k:ℝ)^d - (n:ℝ)^(d+1)/(d+1)) (d+1)) :
    SO (fun n => ∑ k ∈ Finset.range n, u k * g k - q*α/(d+1) * (n:ℝ)^(d+1)) (d+1) := by
  have h1 := SO_sum u (fun k => g k - α * (k:ℝ)^d) hd hu hg
  have h2 := SO_smul α (SO_mid u q hd hU)
  have h3 := SO_smul (α * q) hS
  refine SO_congr (SO_add (SO_add h1 h2) h3) (fun n => ?_)
  have e1 : ∑ k ∈ Finset.range n, u k * (g k - α * (k:ℝ)^d)
      = ∑ k ∈ Finset.range n, u k * g k - α * ∑ k ∈ Finset.range n, u k * (k:ℝ)^d := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [e1]
  have : ((d:ℝ)+1) ≠ 0 := by positivity
  field_simp
  ring

lemma S1 : SO (fun n => ∑ k ∈ Finset.range n, (k:ℝ)^1 - (n:ℝ)^(1+1)/((1:ℕ)+1)) (1+1) := by
  refine SO_congr (SO_pow (-1/2) (d := 1) (by norm_num)) (fun n => ?_)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]; push_cast at *; linear_combination ih

lemma S2 : SO (fun n => ∑ k ∈ Finset.range n, (k:ℝ)^2 - (n:ℝ)^(2+1)/((2:ℕ)+1)) (2+1) := by
  refine SO_congr (SO_add (SO_pow (-1/2) (d := 2) (by norm_num)) (SO_pow (1/6) (d := 1) (by norm_num))) (fun n => ?_)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]; push_cast at *; linear_combination ih

lemma card_fin_filter (w : ℕ → Letter) (a : Letter) (n : ℕ) :
    (Finset.univ.filter fun i : Fin n => w i.val = a).card = Acnt w a n := by
  rw [Finset.card_filter, Acnt, Fin.sum_univ_eq_sum_range (fun i => if w i = a then 1 else 0)]

lemma Acnt_cast (w : ℕ → Letter) (a : Letter) (n : ℕ) :
    (Acnt w a n : ℝ) = ∑ k ∈ Finset.range n, (if w k = a then (1:ℝ) else 0) := by
  simp [Acnt]

lemma Bc_cast (w : ℕ → Letter) (t : Pattern) (n : ℕ) :
    (Bc w t n : ℝ) = ∑ k ∈ Finset.range n, (if w k = t 1 then (1:ℝ) else 0) * (Acnt w (t 0) k : ℝ) := by
  simp only [Bc, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  split_ifs <;> simp

lemma Cc_cast (w : ℕ → Letter) (t : Pattern) (n : ℕ) :
    (Cc w t n : ℝ) = ∑ k ∈ Finset.range n, (if w k = t 2 then (1:ℝ) else 0) * (Bc w t k : ℝ) := by
  simp only [Cc, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  split_ifs <;> simp

lemma ind_abs (w : ℕ → Letter) (a : Letter) : ∀ k, |(if w k = a then (1:ℝ) else 0)| ≤ 1 := by
  intro k; split_ifs <;> simp

lemma A_SO (w : ℕ → Letter) (p : Letter → ℝ) (hw : Freq w p) (a : Letter) :
    SO (fun n => ∑ k ∈ Finset.range n, (if w k = a then (1:ℝ) else 0) - p a * n) 1 := by
  have := hw a
  simp only [letterFreq, card_fin_filter, Acnt_cast] at this
  exact SO_of_tendsto this

lemma Cc_tendsto (w : ℕ → Letter) (p : Letter → ℝ) (hw : Freq w p) (t : Pattern) :
    Tendsto (fun n => (Cc w t n : ℝ) / (n:ℝ)^3) atTop (𝓝 (p (t 0) * p (t 1) * p (t 2) / 6)) := by
  have hA : SO (fun k => (Acnt w (t 0) k : ℝ) - p (t 0) * (k:ℝ)^1) 1 :=
    SO_congr (A_SO w p hw (t 0)) (fun n => by rw [Acnt_cast, pow_one])
  have hB := W _ _ (p (t 1)) (p (t 0)) le_rfl (ind_abs w (t 1)) (A_SO w p hw (t 1)) hA S1
  have hB' : SO (fun k => (Bc w t k : ℝ) - (p (t 1) * p (t 0) / 2) * (k:ℝ)^2) 2 :=
    SO_congr hB (fun n => by rw [Bc_cast]; push_cast; ring_nf)
  have hC := W _ _ (p (t 2)) _ (by norm_num) (ind_abs w (t 2)) (A_SO w p hw (t 2)) hB' S2
  have hC' : SO (fun n => (Cc w t n : ℝ) - (p (t 0) * p (t 1) * p (t 2) / 6) * (n:ℝ)^3) 3 :=
    SO_congr hC (fun n => by rw [Cc_cast]; push_cast; ring_nf)
  exact tendsto_of_SO (by norm_num) hC'

lemma part3a (w : ℕ → Letter) (p : Letter → ℝ) (F : Finset Pattern) (hw : Freq w p) :
    Tendsto (fun n => (overlapCount w F n : ℝ) / (n:ℝ)^3) atTop
      (𝓝 ((∑ t ∈ F, p (t 0) * p (t 1) * p (t 2)) / 6)) := by
  have : (fun n => (overlapCount w F n : ℝ) / (n:ℝ)^3) = fun n => ∑ t ∈ F, (Cc w t n : ℝ) / (n:ℝ)^3 := by
    funext n
    simp only [overlapCount, scan_eq, Nat.cast_sum, Finset.sum_div]
  rw [this, Finset.sum_div]
  exact tendsto_finsetSum _ (fun t _ => Cc_tendsto w p hw t)

lemma p_nonneg (w : ℕ → Letter) (p : Letter → ℝ) (hw : Freq w p) (a : Letter) : 0 ≤ p a :=
  ge_of_tendsto' (hw a) (fun n => by unfold letterFreq; positivity)

lemma mult_self (t : Pattern) (j : Fin 3) : 1 ≤ multiplicity t (t j) := by
  unfold multiplicity
  exact Finset.card_pos.2 ⟨j, by simp⟩

lemma feas_le (F : Finset Pattern) (p : Letter → ℝ) (x : Pattern → ℝ) (hx : feasible F p x)
    (t : Pattern) (ht : t ∈ F) : x t ≤ p (t 0) := by
  have h := hx.2 (t 0)
  have h1 := Finset.single_le_sum (f := fun s => (multiplicity s (t 0) : ℝ) * x s)
    (fun s hs => mul_nonneg (Nat.cast_nonneg _) (hx.1 s hs)) ht
  have h2 : (1:ℝ) ≤ multiplicity t (t 0) := by exact_mod_cast mult_self t 0
  have h3 := hx.1 t ht
  nlinarith

lemma lp_max (F : Finset Pattern) (p : Letter → ℝ) (hp : ∀ a, 0 ≤ p a) :
    ∃ R, IsGreatest (objectives F p) R := by
  classical
  let K : Set (Pattern → ℝ) := Set.pi Set.univ (fun t => Set.Icc 0 (p (t 0))) ∩
    ((⋂ t ∈ F, {x | 0 ≤ x t}) ∩ ⋂ a, {x | ∑ t ∈ F, (multiplicity t a : ℝ) * x t ≤ p a})
  have hK : IsCompact K := by
    apply (isCompact_univ_pi (fun t => isCompact_Icc)).inter_right
    apply IsClosed.inter
    · exact isClosed_biInter (fun t _ => isClosed_le continuous_const (continuous_apply t))
    · exact isClosed_iInter (fun a => isClosed_le
        (continuous_finsetSum _ (fun t _ => continuous_const.mul (continuous_apply t))) continuous_const)
  have memK : ∀ x, x ∈ K ↔ (∀ t, 0 ≤ x t ∧ x t ≤ p (t 0)) ∧ feasible F p x := by
    intro x
    simp only [K, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc,
      Set.mem_iInter, Set.mem_ofPred_eq, feasible]
  have hne : K.Nonempty := ⟨0, (memK 0).2 ⟨fun t => ⟨le_rfl, hp _⟩, fun t _ => le_rfl,
    fun a => by simp [hp a]⟩⟩
  obtain ⟨x, hxK, hmax⟩ := hK.exists_isMaxOn hne
    (f := fun x => ∑ t ∈ F, x t) (continuous_finsetSum _ (fun t _ => continuous_apply t)).continuousOn
  refine ⟨∑ t ∈ F, x t, ⟨x, ((memK x).1 hxK).2, rfl⟩, ?_⟩
  rintro r ⟨y, hy, rfl⟩
  let y' : Pattern → ℝ := fun t => if t ∈ F then y t else 0
  have hy'F : feasible F p y' := by
    refine ⟨fun t ht => by simp [y', ht, hy.1 t ht], fun a => ?_⟩
    have := hy.2 a
    rwa [Finset.sum_congr rfl (fun t ht => by simp [y', ht] : ∀ t ∈ F,
      (multiplicity t a : ℝ) * y' t = (multiplicity t a : ℝ) * y t)]
  have hy'K : y' ∈ K := by
    rw [memK]
    refine ⟨fun t => ?_, hy'F⟩
    by_cases ht : t ∈ F
    · simp only [y', ht, if_true]; exact ⟨hy.1 t ht, feas_le F p y hy t ht⟩
    · simp only [y', ht, if_false]; exact ⟨le_rfl, hp _⟩
  have := hmax hy'K
  simp only [Set.mem_ofPred_eq] at this
  rwa [Finset.sum_congr rfl (fun t ht => by simp [y', ht] : ∀ t ∈ F, y' t = y t)] at this

lemma clip (F : Finset Pattern) (p q : Letter → ℝ) (hp : ∀ a, 0 ≤ p a) (R : ℝ)
    (hR : IsGreatest (objectives F p) R) (δ : ℝ) (hδ : 0 ≤ δ) (hq : ∀ a, q a ≤ p a + δ)
    (x : Pattern → ℝ) (hx : feasible F q x) : ∑ t ∈ F, x t ≤ R + F.card * δ := by
  classical
  let y : Pattern → ℝ := fun t => max 0 (x t - δ)
  have hyx : ∀ t ∈ F, y t ≤ x t := fun t ht => max_le (hx.1 t ht) (by linarith)
  have hy : feasible F p y := by
    refine ⟨fun t _ => le_max_left _ _, fun a => ?_⟩
    by_cases h : ∃ t ∈ F, 1 ≤ multiplicity t a ∧ δ < x t
    · obtain ⟨t, ht, hm, hxt⟩ := h
      have hyt : y t = x t - δ := max_eq_right (by linarith)
      have h1 : ∑ s ∈ F, (multiplicity s a : ℝ) * (x s - y s) ≥ (multiplicity t a : ℝ) * (x t - y t) :=
        Finset.single_le_sum (f := fun s => (multiplicity s a : ℝ) * (x s - y s))
          (fun s hs => mul_nonneg (Nat.cast_nonneg _) (by linarith [hyx s hs])) ht
      have hm' : (1:ℝ) ≤ multiplicity t a := by exact_mod_cast hm
      rw [hyt] at h1
      simp only [mul_sub, Finset.sum_sub_distrib] at h1
      have := hx.2 a
      have := hq a
      nlinarith
    · push Not at h
      rw [Finset.sum_eq_zero]
      · exact hp a
      intro s hs
      by_cases hm : multiplicity s a = 0
      · simp [hm]
      · have : y s = 0 := max_eq_left (by linarith [h s hs (Nat.one_le_iff_ne_zero.2 hm)])
        simp [this]
  have h1 : ∑ t ∈ F, y t ≤ R := hR.2 ⟨y, hy, rfl⟩
  have h2 : ∑ t ∈ F, x t ≤ ∑ t ∈ F, (y t + δ) :=
    Finset.sum_le_sum (fun t _ => by linarith [le_max_right 0 (x t - δ)])
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h2
  linarith

lemma pack_cap {n : ℕ} (u : Fin n → Letter) (F : Finset Pattern) (S : Finset (Triple n))
    (hS : S ⊆ occurs u F) (hd : positionDisjoint S) (a : Letter) :
    ∑ t ∈ F, multiplicity t a * (S.filter (fun v => u ∘ v = t)).card
      ≤ (Finset.univ.filter fun i => u i = a).card := by
  classical
  have hSF : ∀ v ∈ S, u ∘ v ∈ F := fun v hv => by
    have := hS hv; unfold occurs at this; exact (Finset.mem_filter.1 this).2.2
  have hSM : ∀ v ∈ S, StrictMono v := fun v hv => by
    have := hS hv; unfold occurs at this; exact (Finset.mem_filter.1 this).2.1
  have step1 : ∑ t ∈ F, multiplicity t a * (S.filter (fun v => u ∘ v = t)).card
      = ∑ t ∈ F, ∑ v ∈ S.filter (fun v => u ∘ v = t), (Finset.univ.filter fun j => u (v j) = a).card := by
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    have := (Finset.mem_filter.1 hv).2
    subst this
    rfl
  rw [step1, Finset.sum_fiberwise_of_maps_to (g := fun v => u ∘ v) hSF]
  have step3 : ∑ v ∈ S, (Finset.univ.filter fun j => u (v j) = a).card
      = ((S ×ˢ (Finset.univ : Finset (Fin 3))).filter (fun q => u (q.1 q.2) = a)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.card_filter]
  rw [step3]
  apply Finset.card_le_card_of_injOn (fun q => q.1 q.2)
  · intro q hq
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product] at hq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact hq.2
  · rintro ⟨v, i⟩ hq ⟨v', j⟩ hq' e
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product] at hq hq'
    simp only at e
    by_cases hvv : v = v'
    · subst hvv
      rw [(hSM v hq.1.1).injective e]
    · exact absurd e (hd v hq.1.1 v' hq'.1.1 hvv i j)

lemma pack_sum {n : ℕ} (u : Fin n → Letter) (F : Finset Pattern) (S : Finset (Triple n))
    (hS : S ⊆ occurs u F) : S.card = ∑ t ∈ F, (S.filter (fun v => u ∘ v = t)).card := by
  classical
  apply Finset.card_eq_sum_card_fiberwise
  intro v hv
  have := hS hv; unfold occurs at this; exact (Finset.mem_filter.1 this).2.2

lemma packing_ach {n : ℕ} (u : Fin n → Letter) (F : Finset Pattern) :
    ∃ S, S ⊆ occurs u F ∧ positionDisjoint S ∧ S.card = packing u F := by
  classical
  unfold packing
  obtain ⟨S, hS, e⟩ := Finset.exists_mem_eq_sup ((occurs u F).powerset.filter positionDisjoint)
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, by simp [positionDisjoint]⟩⟩ Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  exact ⟨S, hS.1, hS.2, by rw [e]⟩

lemma packing_ge {n : ℕ} (u : Fin n → Letter) (F : Finset Pattern) (S : Finset (Triple n))
    (hS : S ⊆ occurs u F) (hd : positionDisjoint S) : S.card ≤ packing u F := by
  classical
  unfold packing
  convert Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hS, hd⟩)

lemma construct {n : ℕ} (u : Fin n → Letter) (F : Finset Pattern) (K L : ℕ) (hL : 1 ≤ L)
    (hKL : K * L ≤ n) (m : Pattern → ℕ)
    (hcap : ∀ b < K, ∀ a, ∑ t ∈ F, multiplicity t a * m t ≤
      (Finset.univ.filter fun i : Fin n => b * L ≤ i.val ∧ i.val < (b+1) * L ∧ u i = a).card) :
    (K - 2) * ∑ t ∈ F, m t ≤ packing u F := by
  classical
  rcases Nat.lt_or_ge K 3 with hK | hK
  · have : K - 2 ≤ 0 + 1 := by omega
    rcases Nat.eq_zero_or_pos (K - 2) with h0 | h0
    · rw [h0, zero_mul]; exact Nat.zero_le _
    · have hK2 : K = 3 := by omega
      omega
  have hn : 0 < n := by nlinarith
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set I := (Finset.range (K-2)) ×ˢ (F.sigma fun t => Finset.range (m t)) with hI
  set Dem := I ×ˢ (Finset.univ : Finset (Fin 3)) with hDem
  let blk : (ℕ × (Σ _ : Pattern, ℕ)) × Fin 3 → ℕ := fun d => d.1.1 + d.2.val
  let lt : (ℕ × (Σ _ : Pattern, ℕ)) × Fin 3 → Letter := fun d => d.1.2.1 d.2
  let Dcl : ℕ → Letter → Finset ((ℕ × (Σ _ : Pattern, ℕ)) × Fin 3) :=
    fun b a => Dem.filter (fun d => blk d = b ∧ lt d = a)
  let Sup : ℕ → Letter → Finset (Fin n) :=
    fun b a => Finset.univ.filter fun i : Fin n => b * L ≤ i.val ∧ i.val < (b+1) * L ∧ u i = a
  have memDem : ∀ d, d ∈ Dem ↔ d.1.1 < K - 2 ∧ d.1.2.1 ∈ F ∧ d.1.2.2 < m d.1.2.1 := by
    intro d
    simp [hDem, hI, Finset.mem_sigma]
  have hcard : ∀ b a, (Dcl b a).card ≤ (Sup b a).card := by
    intro b a
    by_cases hb : b < K
    · refine le_trans ?_ (hcap b hb a)
      let T := ((F.sigma fun t => Finset.range (m t)) ×ˢ (Finset.univ : Finset (Fin 3))).filter
        (fun q => q.1.1 q.2 = a)
      have h1 : (Dcl b a).card ≤ T.card := by
        apply Finset.card_le_card_of_injOn (fun d => (d.1.2, d.2))
        · intro d hd
          simp only [Dcl, Finset.coe_filter, Set.mem_ofPred_eq] at hd
          have := (memDem d).1 hd.1
          simp only [T, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product, Finset.mem_sigma,
            Finset.mem_range, Finset.mem_univ, and_true]
          exact ⟨⟨this.2.1, this.2.2⟩, hd.2.2⟩
        · intro d hd d' hd' e
          simp only [Dcl, Finset.coe_filter, Set.mem_ofPred_eq] at hd hd'
          simp only [Prod.mk.injEq] at e
          have : d.1.1 = d'.1.1 := by
            have h1 := hd.2.1; have h2 := hd'.2.1
            simp only [blk] at h1 h2
            rw [e.2] at h1; omega
          exact Prod.ext (Prod.ext this e.1) e.2
      refine h1.trans (le_of_eq ?_)
      simp only [T]
      rw [Finset.card_filter, Finset.sum_product, Finset.sum_sigma]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [Finset.sum_congr rfl (fun k _ => (Finset.card_filter _ _).symm)]
      rw [Finset.sum_eq_card_nsmul (b := multiplicity t a) (fun k _ => by unfold multiplicity; convert rfl),
        Finset.card_range, smul_eq_mul, mul_comm]
    · have : Dcl b a = ∅ := by
        apply Finset.filter_false_of_mem
        intro d hd hc
        have := (memDem d).1 hd
        have : d.2.val < 3 := d.2.isLt
        simp only [blk] at hc
        omega
      rw [this]; exact Nat.zero_le _
  have hex : ∀ b a, ∃ f : (ℕ × (Σ _ : Pattern, ℕ)) × Fin 3 → Fin n,
      Set.MapsTo f (Dcl b a) (Sup b a) ∧ Set.InjOn f (Dcl b a) := by
    intro b a
    obtain ⟨f, hf1, hf2⟩ := Set.Finite.exists_injOn_of_encard_le (Dcl b a).finite_toSet
      (t := (Sup b a : Set (Fin n)))
      (by rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hcard b a)
    exact ⟨f, fun x hx => hf1 hx, hf2⟩
  choose f hfm hfi using hex
  let φ : (ℕ × (Σ _ : Pattern, ℕ)) × Fin 3 → Fin n := fun d => f (blk d) (lt d) d
  have memDcl : ∀ d ∈ Dem, d ∈ Dcl (blk d) (lt d) := fun d hd => Finset.mem_filter.2 ⟨hd, rfl, rfl⟩
  have hφ : ∀ d ∈ Dem, blk d * L ≤ (φ d).val ∧ (φ d).val < (blk d + 1) * L ∧ u (φ d) = lt d := by
    intro d hd
    have := hfm (blk d) (lt d) (memDcl d hd)
    simpa [Sup] using this
  have hinj : ∀ d ∈ Dem, ∀ d' ∈ Dem, φ d = φ d' → d = d' := by
    intro d hd d' hd' e
    have h1 := hφ d hd
    have h2 := hφ d' hd'
    have hb : blk d = blk d' := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := Nat.mul_le_mul_right L (show blk d + 1 ≤ blk d' by omega)
        rw [e] at h1; omega
      · have := Nat.mul_le_mul_right L (show blk d' + 1 ≤ blk d by omega)
        rw [e] at h1; omega
    have hl : lt d = lt d' := by rw [← h1.2.2, ← h2.2.2, e]
    have e' : φ d' = f (blk d) (lt d) d' := by simp only [φ, hb, hl]
    apply hfi (blk d) (lt d) (memDcl d hd) (by rw [hb, hl]; exact memDcl d' hd')
    rw [← e']; exact e
  let V : (ℕ × (Σ _ : Pattern, ℕ)) → Triple n := fun e j => φ (e, j)
  have memD : ∀ e ∈ I, ∀ j, (e, j) ∈ Dem := fun e he j => Finset.mem_product.2 ⟨he, Finset.mem_univ _⟩
  have hV : ∀ e ∈ I, StrictMono (V e) ∧ u ∘ V e = e.2.1 ∧ e.2.1 ∈ F := by
    intro e he
    have h0 := hφ (e, 0) (memD e he 0)
    have h1 := hφ (e, 1) (memD e he 1)
    have h2 := hφ (e, 2) (memD e he 2)
    simp only [blk, lt, Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
    refine ⟨?_, ?_, ?_⟩
    · rw [strictMono3, Fin.lt_def, Fin.lt_def]
      have a1 : (e.1 + 0 + 1) * L ≤ (e.1 + 1) * L := le_of_eq (by ring)
      have a2 : (e.1 + 1 + 1) * L ≤ (e.1 + 2) * L := le_of_eq (by ring)
      exact ⟨by simp only [V]; omega, by simp only [V]; omega⟩
    · funext j
      exact (hφ (e, j) (memD e he j)).2.2
    · exact ((memDem (e, 0)).1 (memD e he 0)).2.1
  have hVinj : ∀ e ∈ I, ∀ e' ∈ I, ∀ i j, V e i = V e' j → e = e' := by
    intro e he e' he' i j h
    have := hinj (e, i) (memD e he i) (e', j) (memD e' he' j) h
    exact (Prod.mk.inj this).1
  have hsub : I.image V ⊆ occurs u F := by
    intro v hv
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hv
    unfold occurs
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hV e he).1, by rw [(hV e he).2.1]; exact (hV e he).2.2⟩
  have hpd : positionDisjoint (I.image V) := by
    intro v hv v' hv' hne i j hij
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 hv'
    exact hne (by rw [hVinj e he e' he' i j hij])
  have hcI : (I.image V).card = I.card :=
    Finset.card_image_of_injOn (fun e he e' he' h => hVinj e he e' he' 0 0 (congrFun h 0))
  have := packing_ge u F _ hsub hpd
  rw [hcI, hI, Finset.card_product, Finset.card_range, Finset.card_sigma] at this
  simpa using this

lemma supply_eq (w : ℕ → Letter) (a : Letter) (n b L : ℕ) (h : (b+1) * L ≤ n) :
    (Finset.univ.filter fun i : Fin n => b * L ≤ i.val ∧ i.val < (b+1) * L ∧ wordPrefix w n i = a).card
      + Acnt w a (b * L) = Acnt w a ((b+1) * L) := by
  have hbL : b * L ≤ (b+1) * L := Nat.mul_le_mul_right L (Nat.le_succ b)
  rw [Finset.card_filter]
  rw [show (∑ i : Fin n, if b * L ≤ i.val ∧ i.val < (b+1) * L ∧ wordPrefix w n i = a then 1 else 0)
      = ∑ i ∈ Finset.range n, (if b * L ≤ i ∧ i < (b+1) * L ∧ w i = a then 1 else 0) from
      Fin.sum_univ_eq_sum_range (fun i => if b * L ≤ i ∧ i < (b+1) * L ∧ w i = a then 1 else 0) n]
  have e1 := sum_lt_filter n (b * L) (hbL.trans h) (fun i => w i = a) (fun _ => 1)
  have e2 := sum_lt_filter n ((b+1) * L) h (fun i => w i = a) (fun _ => 1)
  unfold Acnt
  rw [← e1, ← e2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hw : w i = a
  · simp only [hw, and_true]
    split_ifs <;> omega
  · simp [hw]

lemma Acnt_mono (w : ℕ → Letter) (a : Letter) {k l : ℕ} (h : k ≤ l) : Acnt w a k ≤ Acnt w a l :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)

lemma Acnt_tendsto (w : ℕ → Letter) (p : Letter → ℝ) (hw : Freq w p) (a : Letter) :
    Tendsto (fun n => (Acnt w a n : ℝ) / n) atTop (𝓝 (p a)) := by
  have := hw a
  simp only [letterFreq, card_fin_filter] at this
  exact this

lemma Acnt_mul_tendsto (w : ℕ → Letter) (p : Letter → ℝ) (hw : Freq w p) (a : Letter) (c : ℕ) :
    Tendsto (fun L => (Acnt w a (c * L) : ℝ) / L) atTop (𝓝 (c * p a)) := by
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc; simp [Acnt]
  · have h1 : Tendsto (fun L => c * L) atTop atTop :=
      Filter.tendsto_atTop_atTop.2 (fun b => ⟨b, fun x hx => le_trans hx (Nat.le_mul_of_pos_left x hc)⟩)
    have h2 := ((Acnt_tendsto w p hw a).comp h1).const_mul (c:ℝ)
    refine h2.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    simp only [Function.comp, Nat.cast_mul]
    have : (L:ℝ) ≠ 0 := by positivity
    have : (c:ℝ) ≠ 0 := by positivity
    field_simp

lemma supply_ev (w : ℕ → Letter) (p : Letter → ℝ) (hw : Freq w p) (δ : ℝ) (hδ : 0 < δ) (K : ℕ) :
    ∀ᶠ L in atTop, ∀ b : Fin K, ∀ a : Letter,
      (1 - δ) * p a * L ≤ (Acnt w a ((b.val+1) * L) : ℝ) - Acnt w a (b.val * L) := by
  rw [Filter.eventually_all]; intro b
  rw [Filter.eventually_all]; intro a
  have hp := p_nonneg w p hw a
  rcases hp.lt_or_eq with hp | hp
  · have h := (Acnt_mul_tendsto w p hw a (b.val+1)).sub (Acnt_mul_tendsto w p hw a b.val)
    have hlim : ((b.val+1:ℕ):ℝ) * p a - (b.val:ℝ) * p a = p a := by push_cast; ring
    rw [hlim] at h
    have := h.eventually_const_lt (show (1 - δ) * p a < p a by nlinarith)
    filter_upwards [this, Filter.eventually_ge_atTop 1] with L hL hL1
    have hLpos : (0:ℝ) < L := by exact_mod_cast hL1
    rw [← sub_div, lt_div_iff₀ hLpos] at hL
    linarith
  · filter_upwards with L
    rw [← hp]
    have := Acnt_mono w a (Nat.mul_le_mul_right L (Nat.le_succ b.val))
    have : (Acnt w a (b.val * L) : ℝ) ≤ Acnt w a ((b.val + 1) * L) := by exact_mod_cast this
    simp; linarith

lemma upper_ev (w : ℕ → Letter) (p : Letter → ℝ) (F : Finset Pattern) (hw : Freq w p) (R : ℝ)
    (hR : IsGreatest (objectives F p) R) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, (packing (wordPrefix w n) F : ℝ) ≤ n * (R + F.card * δ) := by
  classical
  have hev : ∀ᶠ n in atTop, ∀ a, (Acnt w a n : ℝ) / n < p a + δ :=
    Filter.eventually_all.2 (fun a => (Acnt_tendsto w p hw a).eventually (gt_mem_nhds (by linarith)))
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with n hn hn1
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn1
  obtain ⟨S, hS, hd, hc⟩ := packing_ach (wordPrefix w n) F
  set u := wordPrefix w n with hu
  let x : Pattern → ℝ := fun t => ((S.filter fun v => u ∘ v = t).card : ℝ) / n
  let q : Letter → ℝ := fun a => (Acnt w a n : ℝ) / n
  have hfe : feasible F q x := by
    refine ⟨fun t _ => by positivity, fun a => ?_⟩
    have h1 := pack_cap u F S hS hd a
    have e : (Finset.univ.filter fun i : Fin n => u i = a).card = Acnt w a n := card_fin_filter w a n
    rw [e] at h1
    have h2 : (∑ t ∈ F, (multiplicity t a : ℝ) * ((S.filter fun v => u ∘ v = t).card : ℝ)) ≤ Acnt w a n := by
      exact_mod_cast h1
    simp only [x, q]
    rw [show (∑ t ∈ F, (multiplicity t a : ℝ) * (((S.filter fun v => u ∘ v = t).card : ℝ) / n))
        = (∑ t ∈ F, (multiplicity t a : ℝ) * ((S.filter fun v => u ∘ v = t).card : ℝ)) / n by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun _ _ => by ring)]
    exact div_le_div_of_nonneg_right h2 hnpos.le
  have h3 := clip F p q (p_nonneg w p hw) R hR δ hδ.le (fun a => (hn a).le) x hfe
  have h4 : ∑ t ∈ F, x t = (S.card : ℝ) / n := by
    rw [pack_sum u F S hS]
    push_cast
    rw [Finset.sum_div]
  rw [h4, div_le_iff₀ hnpos] at h3
  rw [← hc]
  linarith

lemma lower_ev (w : ℕ → Letter) (p : Letter → ℝ) (F : Finset Pattern) (hw : Freq w p) (R : ℝ)
    (hR : IsGreatest (objectives F p) R) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, (R - ε) * n ≤ (packing (wordPrefix w n) F : ℝ) := by
  classical
  have hp := p_nonneg w p hw
  have hR0 : 0 ≤ R := hR.2 ⟨0, ⟨fun _ _ => le_rfl, fun a => by simp [hp a]⟩, by simp⟩
  rcases le_or_gt (R - ε) 0 with hRe | hRe
  · filter_upwards with n
    have : (R - ε) * n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hRe (Nat.cast_nonneg n)
    have : (0:ℝ) ≤ packing (wordPrefix w n) F := Nat.cast_nonneg _
    linarith
  obtain ⟨xs, hxs, hRx⟩ := hR.1
  set δ : ℝ := min (1/2) (ε / (4 * (R + 1))) with hδdef
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1/2 := min_le_left _ _
  have hδR : δ * R ≤ ε / 4 := by
    have h1 : δ ≤ ε / (4 * (R + 1)) := min_le_right _ _
    have h2 : ε / (4 * (R + 1)) * R ≤ ε / 4 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    nlinarith
  set K : ℕ := ⌈8 * R / ε⌉₊ + 3 with hKdef
  have hK3 : 3 ≤ K := by omega
  have hKR : 2 * R ≤ K * ε / 4 := by
    have h1 : 8 * R / ε ≤ ⌈8 * R / ε⌉₊ := Nat.le_ceil _
    have h2 : (K:ℝ) = ⌈8 * R / ε⌉₊ + 3 := by simp [hKdef]
    rw [div_le_iff₀ hε] at h1
    nlinarith
  set m : ℕ → Pattern → ℕ := fun L t => ⌊(1 - δ) * xs t * L⌋₊ with hm
  have hev := supply_ev w p hw δ hδ0 K
  set L1 : ℕ := ⌈2 * (F.card + R) / ε⌉₊ + 1
  have hevn : ∀ᶠ n in atTop, (∀ b : Fin K, ∀ a : Letter,
      (1 - δ) * p a * (n / K : ℕ) ≤ (Acnt w a ((b.val+1) * (n / K)) : ℝ) - Acnt w a (b.val * (n / K))) ∧
      L1 ≤ n / K :=
    (Nat.tendsto_div_const_atTop (by omega)).eventually (hev.and (Filter.eventually_ge_atTop L1))
  filter_upwards [hevn] with n ⟨hcap, hL1⟩
  set L := n / K with hL
  have hL1' : 1 ≤ L := le_trans (by omega) hL1
  have hKL : K * L ≤ n := Nat.mul_div_le n K
  have hnK : (n:ℝ) ≤ K * L + K := by
    have h1 := Nat.div_add_mod n K
    have h2 := Nat.mod_lt n (show K > 0 by omega)
    have : (n:ℝ) = K * L + (n % K : ℕ) := by rw [hL]; exact_mod_cast h1.symm
    have : ((n % K : ℕ) : ℝ) ≤ K := by exact_mod_cast h2.le
    linarith
  have hcon := construct (wordPrefix w n) F K L hL1' hKL (m L) (fun b hb a => by
    have hs := supply_eq w a n b L (le_trans (Nat.mul_le_mul_right L (by omega)) hKL)
    have h1 := hcap ⟨b, hb⟩ a
    simp only at h1
    have h2 : (∑ t ∈ F, (multiplicity t a : ℝ) * (m L t : ℝ)) ≤ (1 - δ) * p a * L := by
      calc (∑ t ∈ F, (multiplicity t a : ℝ) * (m L t : ℝ))
          ≤ ∑ t ∈ F, (multiplicity t a : ℝ) * ((1 - δ) * xs t * L) := by
            refine Finset.sum_le_sum (fun t ht => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
            exact Nat.floor_le (mul_nonneg (mul_nonneg (by linarith) (hxs.1 t ht)) (Nat.cast_nonneg _))
        _ = (1 - δ) * L * ∑ t ∈ F, (multiplicity t a : ℝ) * xs t := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
        _ ≤ (1 - δ) * L * p a := by
            apply mul_le_mul_of_nonneg_left (hxs.2 a)
            have : (0:ℝ) ≤ 1 - δ := by linarith
            positivity
        _ = (1 - δ) * p a * L := by ring
    have h3 : ((∑ t ∈ F, multiplicity t a * m L t : ℕ) : ℝ) ≤
        ((Finset.univ.filter fun i : Fin n => b * L ≤ i.val ∧ i.val < (b+1) * L ∧ wordPrefix w n i = a).card : ℝ) := by
      push_cast
      have : ((Finset.univ.filter fun i : Fin n => b * L ≤ i.val ∧ i.val < (b+1) * L ∧ wordPrefix w n i = a).card : ℝ)
          = (Acnt w a ((b+1) * L) : ℝ) - Acnt w a (b * L) := by
        rw [← hs]; push_cast; ring
      rw [this]; linarith
    exact_mod_cast h3)
  have hc : ((K - 2 : ℕ) : ℝ) * ((∑ t ∈ F, m L t : ℕ) : ℝ) ≤ packing (wordPrefix w n) F := by
    exact_mod_cast hcon
  have hsum : (1 - δ) * R * L - F.card ≤ ((∑ t ∈ F, m L t : ℕ) : ℝ) := by
    push_cast
    have : ∑ t ∈ F, ((1 - δ) * xs t * L - 1) ≤ ∑ t ∈ F, (m L t : ℝ) :=
      Finset.sum_le_sum (fun t _ => by have := Nat.lt_floor_add_one ((1 - δ) * xs t * L); simp only [hm]; linarith)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_mul,
      ← Finset.mul_sum, ← hRx] at this
    linarith
  have hK2 : ((K - 2 : ℕ) : ℝ) = (K:ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  rw [hK2] at hc
  have hL1r : (2 * (F.card + R) / ε) + 1 ≤ (L:ℝ) := by
    have h1 : 2 * (F.card + R) / ε ≤ ⌈2 * (F.card + R) / ε⌉₊ := Nat.le_ceil _
    have h2 : ((⌈2 * (F.card + R) / ε⌉₊ + 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast hL1
    push_cast at h2
    linarith
  have hLε : 2 * (F.card + R) ≤ ε * L := by
    have := (div_le_iff₀ hε).1 (show 2 * (F.card + R) / ε ≤ L by linarith)
    linarith
  have hKpos : (3:ℝ) ≤ K := by exact_mod_cast hK3
  have hFc : (0:ℝ) ≤ F.card := Nat.cast_nonneg _
  have hLpos : (1:ℝ) ≤ L := by exact_mod_cast hL1'
  have hA : (K:ℝ) * (R - ε/2) ≤ ((K:ℝ) - 2) * ((1 - δ) * R) := by nlinarith
  have hB : ((K:ℝ) - 2) * ((1 - δ) * R * L - F.card) ≤ ((K:ℝ) - 2) * ((∑ t ∈ F, m L t : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hsum (by linarith)
  have hC : (R - ε) * n ≤ (R - ε) * (K * L + K) := mul_le_mul_of_nonneg_left hnK hRe.le
  nlinarith

lemma part3b (w : ℕ → Letter) (p : Letter → ℝ) (F : Finset Pattern) (hw : Freq w p) :
    ∃ R, IsGreatest (objectives F p) R ∧
      Tendsto (fun n => (packing (wordPrefix w n) F : ℝ)/(n:ℝ)) atTop (𝓝 R) := by
  obtain ⟨R, hR⟩ := lp_max F p (p_nonneg w p hw)
  refine ⟨R, hR, tendsto_order.2 ⟨fun a' ha' => ?_, fun b' hb' => ?_⟩⟩
  · filter_upwards [lower_ev w p F hw R hR ((R - a')/2) (by linarith), Filter.eventually_ge_atTop 1]
      with n hn hn1
    have hnpos : (0:ℝ) < n := by exact_mod_cast hn1
    rw [lt_div_iff₀ hnpos]
    nlinarith
  · have hF : (0:ℝ) ≤ F.card := Nat.cast_nonneg _
    set δ := (b' - R) / (2 * (F.card + 1)) with hδ
    have hδ0 : 0 < δ := by apply div_pos <;> linarith
    have hδF : F.card * δ < b' - R := by
      rw [hδ, mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    filter_upwards [upper_ev w p F hw R hR δ hδ0, Filter.eventually_ge_atTop 1] with n hn hn1
    have hnpos : (0:ℝ) < n := by exact_mod_cast hn1
    rw [div_lt_iff₀ hnpos]
    nlinarith

end OMA.S_mo_87386

theorem OMA.solution : type_of% @OMA.S_mo_87386.main := by
  open OMA.S_mo_87386 in
  exact ⟨part1, part2, fun w p F hw => ⟨part3a w p F hw, part3b w p F hw⟩, part4, part5⟩
