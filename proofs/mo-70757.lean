import OMAStatements.S_mo_70757

open Set Filter Topology
open OMA.S_mo_70757

noncomputable section
namespace ReturnWave

variable {A : Data} {u v p q e : ℝ} {i j k l n : ℕ}
  {a : Bool} {b : Option Bool} {d w z x y : ℂ}

lemma pair_valid (h : Valid A) (b : Option Bool) (a : Bool) :
    (pair A b a).1 ∈ Icc (0:ℝ) 1 ∧ (pair A b a).2 ∈ Icc (0:ℝ) 1 := by
  obtain ⟨hp,hq,hr,hs,ht⟩ := h
  rcases b with _|(_|_) <;> cases a <;> simp [pair, hp, hq, hr, hs, ht]

lemma phase_norm (u : ℝ) (a : Bool) : ‖phase u a‖ = 1 := by
  unfold phase
  exact Complex.norm_exp_ofReal_mul_I _

/-- Scalar estimate for the downward and upward recursions. -/
lemma weighted (hp : p ∈ Icc (0:ℝ) 1) (hw : ‖w‖ = 1)
    {X Y : ℝ} (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ Y) :
    ‖(p:ℂ) * x + (1-(p:ℂ)) * w * y‖ ≤ p * X + (1-p) * Y := by
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, norm_mul, hw, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hp.1, abs_of_nonneg (sub_nonneg.mpr hp.2)]
  exact add_le_add (mul_le_mul_of_nonneg_left hx hp.1)
    (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hp.2))

lemma weighted' (hq : q ∈ Icc (0:ℝ) 1) (hw : ‖w‖ = 1)
    {X Y : ℝ} (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ Y) :
    ‖w * ((1-(q:ℂ)) * x + (q:ℂ) * w * y)‖ ≤ (1-q) * X + q * Y := by
  rw [norm_mul, hw, one_mul]
  simpa using weighted (p := 1-q) ⟨sub_nonneg.mpr hq.2, sub_le_self _ hq.1⟩ hw hx hy

def massStep (A : Data) (f : Bool → ℕ → ℝ) : Bool → ℕ → ℝ
  | false, j =>
    let P := (pair A (before j) (layer j)).1
    P * f true j + (1-P) * f false (j+1)
  | true, 0 => 1
  | true, j+1 =>
    let Q := (pair A (before j) (layer j)).2
    (1-Q) * f true j + Q * f false (j+1)

def mass (A : Data) (n : ℕ) :=
  (massStep A)^[n] (fun d j => if d = true ∧ j = 0 then 1 else 0)

lemma mass_succ (A : Data) (n : ℕ) : mass A (n+1) = massStep A (mass A n) :=
  Function.iterate_succ_apply' _ _ _

lemma paths_succ (A : Data) (u : ℝ) (n : ℕ) :
    paths A u (n+1) = next A u (paths A u n) := Function.iterate_succ_apply' _ _ _

lemma paths_out (A : Data) (u : ℝ) (n : ℕ) : paths A u n true 0 = 1 := by
  cases n
  · simp [paths]
  · rw [paths_succ, next]

lemma mass_out (A : Data) (n : ℕ) : mass A n true 0 = 1 := by
  cases n
  · simp [mass]
  · rw [mass_succ, massStep]

lemma mass_le (h : Valid A) (n : ℕ) (d : Bool) (j : ℕ) : mass A n d j ≤ 1 := by
  induction n generalizing d j with
  | zero => simp only [mass, Function.iterate_zero_apply]; split <;> norm_num
  | succ n ih =>
    rw [mass_succ]
    cases d with
    | false =>
      have hp := (pair_valid h (before j) (layer j)).1
      rw [massStep]
      nlinarith [hp.1, hp.2, ih true j, ih false (j+1)]
    | true =>
      cases j with
      | zero => exact le_rfl
      | succ j =>
        have hp := (pair_valid h (before j) (layer j)).2
        rw [massStep]
        nlinarith [hp.1, hp.2, ih true j, ih false (j+1)]

lemma paths_bound (h : Valid A) (u : ℝ) (n : ℕ) (d : Bool) (j : ℕ) :
    ‖paths A u n d j‖ ≤ mass A n d j := by
  induction n generalizing d j with
  | zero => simp only [mass, paths, Function.iterate_zero_apply]; split <;> simp
  | succ n ih =>
    rw [mass_succ, paths_succ]
    rcases d with _|_
    · exact weighted (pair_valid h _ _).1 (phase_norm u _) (ih true j) (ih false (j+1))
    cases j with
    | zero => exact (norm_one (α := ℂ)).le
    | succ j =>
      exact weighted' (pair_valid h _ _).2 (phase_norm u _) (ih true j) (ih false (j+1))

/-- The additional amplitude is bounded by the additional returning mass. -/
lemma paths_diff (h : Valid A) (u : ℝ) {m n : ℕ} (hn : n ≤ m) (d : Bool) (j : ℕ) :
    ‖paths A u m d j - paths A u n d j‖ ≤ mass A m d j - mass A n d j := by
  induction n generalizing m d j with
  | zero =>
    by_cases hd : d = true ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := hd
      simp [paths_out, mass_out]
    · have hc : paths A u 0 d j = 0 := by simp [paths, hd]
      have hr : mass A 0 d j = 0 := by simp [mass, hd]
      rw [hc, hr, sub_zero, sub_zero]
      exact paths_bound h u m d j
  | succ n ih =>
    obtain _|m := m
    · omega
    have hx := ih (Nat.le_of_succ_le_succ hn) true j
    have hy := ih (Nat.le_of_succ_le_succ hn) false (j+1)
    rw [paths_succ, paths_succ, mass_succ, mass_succ]
    cases d with
    | false =>
      have hv := weighted (pair_valid h (before j) (layer j)).1 (phase_norm u (layer j)) hx hy
      simp only [next, massStep]
      convert hv using 1
      · congr 1; ring
      · ring
    | true =>
      cases j with
      | zero => simp [next, massStep]
      | succ j =>
        have hv := weighted' (pair_valid h (before j) (layer j)).2 (phase_norm u (layer j))
          (ih (Nat.le_of_succ_le_succ hn) true j) (ih (Nat.le_of_succ_le_succ hn) false (j+1))
        simp only [next, massStep]
        convert hv using 1
        · congr 1; ring
        · ring

lemma paths_limit (h : Valid A) (u : ℝ) (d : Bool) (j : ℕ) :
    ∃ z : ℂ, Tendsto (fun n => paths A u n d j) atTop (𝓝 z) := by
  have hm : Monotone (fun n => mass A n d j) := by
    intro m n hmn
    exact sub_nonneg.mp ((norm_nonneg _).trans (paths_diff h u hmn d j))
  have ht := tendsto_atTop_ciSup hm (show BddAbove (range fun n => mass A n d j) from
    ⟨1, by rintro _ ⟨n,rfl⟩; exact mass_le h n d j⟩)
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq ε hε
  refine ⟨N, fun m hm n hn => ?_⟩
  rcases le_total n m with hnm|hmn
  · rw [dist_eq_norm]
    exact (paths_diff h u hnm d j).trans_lt
      ((le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hN m hm n hn))
  · rw [dist_comm, dist_eq_norm]
    exact (paths_diff h u hmn d j).trans_lt
      ((le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hN n hn m hm))

structure Orbit (A : Data) (u : ℝ) where
  val : Bool → ℕ → ℂ
  conv : ∀ d j, Tendsto (fun n => paths A u n d j) atTop (𝓝 (val d j))

def build (h : Valid A) (u : ℝ) : Orbit A u :=
  ⟨fun d j => (paths_limit h u d j).choose, fun d j => (paths_limit h u d j).choose_spec⟩

lemma Orbit.bound (V : Orbit A u) (h : Valid A) (d : Bool) (j : ℕ) :
    ‖V.val d j‖ ≤ 1 :=
  le_of_tendsto (V.conv d j).norm (Eventually.of_forall fun n =>
    (paths_bound h u n d j).trans (mass_le h n d j))

lemma Orbit.air (V : Orbit A u) : V.val true 0 = 1 :=
  tendsto_nhds_unique (V.conv true 0) (by simp [paths_out])

lemma Orbit.fixed (V : Orbit A u) : V.val = next A u V.val := by
  have hc : Continuous (next A u) := by
    refine continuous_pi fun d => continuous_pi fun j => ?_
    rcases d with _|_
    · simp only [next]; fun_prop
    cases j <;> simp only [next] <;> fun_prop
  have ht : Tendsto (paths A u) atTop (𝓝 V.val) :=
    tendsto_pi_nhds.mpr fun d => tendsto_pi_nhds.mpr (V.conv d)
  exact tendsto_nhds_unique (ht.comp (tendsto_add_atTop_nat 1))
    ((hc.tendsto _ |>.comp ht).congr (fun n => (paths_succ A u n).symm))

/-- A reverse mirror prevents every path starting below it from emerging. -/
lemma behind (hq : (pair A (before j) (layer j)).2 = 1) (u : ℝ)
    (n : ℕ) (d : Bool) (k : ℕ) (hk : j < k) : paths A u n d k = 0 := by
  induction n generalizing d k with
  | zero => simp [paths, show k ≠ 0 by omega]
  | succ n ih =>
    rw [paths_succ]
    cases d with
    | false => simp [next, ih true k hk, ih false (k+1) (by omega)]
    | true =>
      obtain _|k := k
      · omega
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl|hlt
      · simp [next, hq, ih false (j+1) hk]
      · simp [next, ih true k hlt, ih false (k+1) hk]

lemma Orbit.mirror (V : Orbit A u) (hq : (pair A (before j) (layer j)).2 = 1) :
    V.val false (j+1) = 0 :=
  tendsto_nhds_unique (V.conv false (j+1)) (by
    exact tendsto_const_nhds.congr
      (fun n => (behind hq u n false (j+1) (Nat.lt_succ_self _)).symm))

lemma transparent_down (ha : transparent A) (u : ℝ) (n j : ℕ) :
    paths A u n false (j+1) = 0 := by
  induction n generalizing j with
  | zero => simp [paths]
  | succ n ih =>
    have h : (pair A (before (j+1)) (layer (j+1))).1 = 0 := by
      obtain ⟨hq,hr,hs⟩ := ha
      rw [before]
      cases layer j <;> cases layer (j+1) <;> simp [pair, hq, hr, hs]
    simp [paths_succ, next, h, ih]

lemma Orbit.clear (V : Orbit A u) (ha : transparent A) : V.val false 0 = (A.p:ℂ) := by
  have he : V.val false 1 = 0 := tendsto_nhds_unique (V.conv false 1)
    (by simp [transparent_down ha])
  have hd := congrFun (congrFun V.fixed false) 0
  simpa [next, before, pair, he, V.air] using hd

def denom (q : ℝ) (w z : ℂ) : ℂ := 1 - (q:ℂ) * w^2 * z

def pull (p q : ℝ) (w z : ℂ) : ℂ :=
  if q = 1 then (p:ℂ) else ((1-(p:ℂ)-(q:ℂ))*w^2*z+p) / denom q w z

def escape (p q e : ℝ) := if q = 1 then 0 else (1-p)*e / (1-q+q*e)

lemma escape_nonneg (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) (he : 0 ≤ e) :
    0 ≤ escape p q e := by
  rw [escape]
  split
  · exact le_rfl
  · exact div_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) he)
      (add_nonneg (sub_nonneg.mpr hq.2) (mul_nonneg hq.1 he))

lemma denom_lower (hq : 0 ≤ q) (hw : ‖w‖ = 1) (hz : ‖z‖ ≤ 1-e) :
    1-q+q*e ≤ ‖denom q w z‖ := by
  have h := norm_sub_norm_le (1:ℂ) ((q:ℂ) * w^2 * z)
  rw [norm_one, norm_mul, norm_mul, norm_pow, hw, one_pow, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hq] at h
  exact le_trans (by nlinarith) h

lemma denom_ne (hq : q ∈ Icc (0:ℝ) 1) (hl : q ≠ 1) (hw : ‖w‖ = 1)
    (he : 0 ≤ e) (hz : ‖z‖ ≤ 1-e) : denom q w z ≠ 0 :=
  norm_pos_iff.mp <| lt_of_lt_of_le (add_pos_of_pos_of_nonneg
    (sub_pos.mpr (hq.2.lt_of_ne hl)) (mul_nonneg hq.1 he)) (denom_lower hq.1 hw hz)

lemma pull_bound (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) (hw : ‖w‖ = 1)
    (he : 0 ≤ e) (hz : ‖z‖ ≤ 1-e) :
    ‖pull p q w z‖ ≤ 1 - escape p q e := by
  by_cases h : q = 1
  · simpa [pull, escape, h, Complex.norm_real, abs_of_nonneg hp.1] using hp.2
  have hd := denom_ne hq h hw he hz
  have hl := denom_lower hq.1 hw hz
  have ht : 0 < 1-q+q*e := add_pos_of_pos_of_nonneg (sub_pos.mpr (hq.2.lt_of_ne h))
    (mul_nonneg hq.1 he)
  have hpi := sub_nonneg.mpr hp.2
  have hqi := sub_nonneg.mpr hq.2
  have heq : pull p q w z = (p:ℂ) +
      (1-(p:ℂ))*(1-(q:ℂ))*w^2*z / denom q w z := by
    rw [pull, if_neg h]
    field_simp
    unfold denom
    ring
  rw [heq, escape, if_neg h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, hw, one_pow, mul_one,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp.1, abs_of_nonneg hpi,
    abs_of_nonneg hqi]
  calc
    _ ≤ p + (1-p)*(1-q)*(1-e)/(1-q+q*e) := by
      apply add_le_add_right
      exact (div_le_div_of_nonneg_left (by positivity) ht hl).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by positivity)) ht.le)
    _ = _ := by field_simp; ring

lemma propagated {x' y' : ℂ} (hq : q ∈ Icc (0:ℝ) 1) (hw : ‖w‖ = 1)
    (hp : p ∈ Icc (0:ℝ) 1) (he : 0 ≤ e) (hz : ‖z‖ ≤ 1-e) (h : ‖x'-z*y'‖ ≤ e)
    (hx : x = (p:ℂ)*y + (1-p)*w*x')
    (hy : y' = w*((1-(q:ℂ))*y + q*w*x')) (hm : q = 1 → x' = 0) :
    ‖x - pull p q w z * y‖ ≤ escape p q e := by
  by_cases hq' : q = 1
  · simp [pull, escape, hq', hx, hm hq']
  have hd := denom_ne hq hq' hw he hz
  have hl := denom_lower hq.1 hw hz
  have ht : 0 < 1-q+q*e := add_pos_of_pos_of_nonneg (sub_pos.mpr (hq.2.lt_of_ne hq'))
    (mul_nonneg hq.1 he)
  have hpi := sub_nonneg.mpr hp.2
  have heq : x - pull p q w z * y = (1-p)*w*(x'-z*y')/denom q w z := by
    rw [hx, hy, pull, if_neg hq']
    field_simp
    unfold denom
    ring
  rw [heq, norm_div, norm_mul, norm_mul, hw, mul_one,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hpi, escape, if_neg hq']
  exact (div_le_div_of_nonneg_left (by positivity) ht hl).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hpi) ht.le)

def amp (A : Data) (u : ℝ) : Option Bool → List Bool → ℂ
  | _, [] => 0
  | b, a::L => pull (pair A b a).1 (pair A b a).2 (phase u a) (amp A u (some a) L)

def loss (A : Data) : Option Bool → List Bool → ℝ
  | _, [] => 1
  | b, a::L => escape (pair A b a).1 (pair A b a).2 (loss A (some a) L)

lemma loss_nonneg (h : Valid A) (b : Option Bool) (L : List Bool) : 0 ≤ loss A b L := by
  induction L generalizing b with
  | nil => exact zero_le_one
  | cons a L ih => exact escape_nonneg (pair_valid h b a).1 (pair_valid h b a).2 (ih _)

lemma amp_le (h : Valid A) (u : ℝ) (b : Option Bool) (L : List Bool) :
    ‖amp A u b L‖ ≤ 1 - loss A b L := by
  induction L generalizing b with
  | nil => simp [amp, loss]
  | cons a L ih =>
    exact pull_bound (pair_valid h b a).1 (pair_valid h b a).2 (phase_norm u a)
      (loss_nonneg h _ L) (ih _)

/-- Comparison of a finite prefix with the chronological path sum.
The escape bound is propagated backwards one layer at a time. -/
lemma amp_error (h : Valid A) (V : Orbit A u) (L : List Bool) (j : ℕ)
    (ha : ∀ i, ∀ hi : i < L.length, L[i] = layer (j+i)) :
    ‖V.val false j - amp A u (before j) L * V.val true j‖ ≤ loss A (before j) L := by
  induction L generalizing j with
  | nil => simpa [amp, loss] using V.bound h false j
  | cons a L ih =>
    have he : a = layer j := ha 0 (by simp)
    subst a
    have hh := ih (j+1) (fun i hi => by
      rw [Nat.add_assoc, Nat.add_comm 1 i]
      exact ha (i+1) (by simpa using hi))
    rw [before] at hh
    rw [amp, loss]
    exact propagated (pair_valid h _ _).2 (phase_norm u _) (pair_valid h _ _).1
      (loss_nonneg h _ _) (amp_le h _ _ _) hh
      (congrFun (congrFun V.fixed false) j)
      (congrFun (congrFun V.fixed true) (j+1)) V.mirror

lemma fib_length (n : ℕ) : n < (fibWord n).length := by
  induction n using Nat.twoStepInduction with
  | zero => simp [fibWord]
  | one => simp [fibWord]
  | more n ha hb => rw [fibWord, List.length_append]; omega

lemma first_fib (n : ℕ) : ∃ L, fibWord n = false::L := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨[],rfl⟩
  | one => exact ⟨[true],rfl⟩
  | more n _ hb =>
    obtain ⟨L, hL⟩ := hb
    rw [fibWord, hL]
    exact ⟨_,rfl⟩

lemma fib_extend (n : ℕ) : List.IsPrefix (fibWord n) (fibWord (n+1)) := by
  cases n with
  | zero => exact ⟨[true],rfl⟩
  | succ n => rw [fibWord]; exact List.prefix_append _ _

lemma fib_prefix (h : i ≤ n) : List.IsPrefix (fibWord i) (fibWord n) := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ k _ ih => exact ih.trans (fib_extend _)

lemma fib_layer (n : ℕ) (i : ℕ) (hi : i < (fibWord n).length) :
    (fibWord n)[i] = layer i := by
  rw [layer, List.getElem?_eq_getElem (fib_length i), Option.getD_some]
  rcases le_total n i with h|h
  · exact (fib_prefix h).getElem hi
  · exact ((fib_prefix h).getElem (fib_length i)).symm

lemma fib_error (h : Valid A) (V : Orbit A u) (n : ℕ) :
    ‖V.val false 0 - amp A u none (fibWord n)‖ ≤ loss A none (fibWord n) := by
  simpa [before, V.air] using
    amp_error h V (fibWord n) 0 (by simpa using fib_layer n)

def wordMat (A : Data) (u : ℝ) : Option Bool → List Bool → Mat
  | _, [] => 1
  | b, a::L => transfer A u b a * wordMat A u (some a) L

lemma wordMat_append {L : List Bool} (ha : L.getLast? = some a) (M : List Bool)
    (A : Data) (u : ℝ) (b : Option Bool) :
    wordMat A u b (L++M) = wordMat A u b L * wordMat A u (some a) M := by
  induction L generalizing b with
  | nil => simp at ha
  | cons c L ih =>
    rw [List.cons_append, wordMat, wordMat]
    cases L with
    | nil => simp at ha; subst c; simp [wordMat]
    | cons d L => rw [ih (by simpa using ha), Matrix.mul_assoc]

def pick (X : Packet) : Option Bool → Mat
  | none => X.air
  | some false => X.zero
  | some true => X.one

def Represents (A : Data) (u : ℝ) (X : Packet) (L : List Bool) : Prop :=
  L.getLast? = some X.last ∧ ∀ b, pick X b = wordMat A u b L

lemma one_rep (A : Data) (u : ℝ) (a : Bool) :
    Represents A u (single A u a) [a] := by
  refine ⟨rfl, fun b => ?_⟩
  rcases b with _|(_|_) <;> simp [pick, wordMat, single]

lemma Represents.concat_rep {X Y : Packet} {L M : List Bool}
    (hx : Represents A u X L) (hy : Represents A u Y M) :
    Represents A u (concat X Y) (L++M) := by
  constructor
  · rw [List.getLast?_append, hy.1]
    rfl
  intro b
  rw [wordMat_append hx.1, ← hx.2, ← hy.2]
  rcases b with _|(_|_) <;> cases h : X.last <;> simp [concat, pick, h]

lemma packets_rep (A : Data) (u : ℝ) (n : ℕ) :
    Represents A u (packets A u n).1 (fibWord n) ∧
    Represents A u (packets A u n).2 (fibWord (n+1)) := by
  induction n with
  | zero => exact ⟨one_rep _ _ _, (one_rep _ _ false).concat_rep (one_rep _ _ true)⟩
  | succ n ih =>
    rw [packets, fibWord]
    exact ⟨ih.2, ih.2.concat_rep ih.1⟩

lemma quotient (h : Valid A) (u : ℝ) (b : Option Bool) (L : List Bool) :
    let M := wordMat A u b L
    M 1 1 ≠ 0 ∧ M 0 1 = amp A u b L * M 1 1 := by
  induction L generalizing b with
  | nil => simp [wordMat, amp]
  | cons a L ih =>
    let M := wordMat A u (some a) L
    let P := (pair A b a).1
    let Q := (pair A b a).2
    let w := phase u a
    let z := amp A u (some a) L
    have hn : M 1 1 ≠ 0 := (ih _).1
    have hz : M 0 1 = z * M 1 1 := (ih _).2
    by_cases hq : Q = 1
    · simp only [wordMat, amp, transfer, pull, show (pair A b a).2 = 1 from hq, if_true,
        Matrix.mul_apply, Fin.sum_univ_two]
      simpa [M] using hn
    have hd : denom Q w z ≠ 0 := denom_ne (pair_valid h _ _).2 hq
      (phase_norm u a) (loss_nonneg h _ L) (amp_le h u _ L)
    have hh : (transfer A u b a * M) 1 1 = denom Q w z * M 1 1 := by
      rw [transfer, if_neg hq, Matrix.mul_apply, Fin.sum_univ_two, hz]
      simp [denom, Q, w]
      ring
    change (transfer A u b a * M) 1 1 ≠ 0 ∧
      (transfer A u b a * M) 0 1 = pull P Q w z * (transfer A u b a * M) 1 1
    rw [hh]
    refine ⟨mul_ne_zero hd hn, ?_⟩
    rw [pull, if_neg hq, ← mul_assoc, div_mul_cancel₀ _ hd,
      transfer, if_neg hq, Matrix.mul_apply, Fin.sum_univ_two, hz]
    simp [P, Q, w]
    ring

lemma packet_value (h : Valid A) (u : ℝ) (n : ℕ) :
    let M := (packets A u n).1.air
    M 1 1 ≠ 0 ∧ M 0 1 / M 1 1 = amp A u none (fibWord n) := by
  have he : (packets A u n).1.air = wordMat A u none (fibWord n) :=
    (packets_rep A u n).1.2 none
  rw [he]
  have hq := quotient h u none (fibWord n)
  exact ⟨hq.1, (div_eq_iff hq.1).mpr hq.2⟩

/-- The mismatch of the two transmission probabilities telescopes
because the medium has only two layer types. -/
def weight (A : Data) : Option Bool → ℝ
  | none => (1-A.p)/(1-A.t)
  | some false => 1
  | some true => (1-A.r)/(1-A.q)

def charge (A : Data) (b : Option Bool) (a : Bool) :=
  weight A b * (pair A b a).1 / (1 - (pair A b a).1)

def resistance (A : Data) : Option Bool → List Bool → ℝ
  | _, [] => 0
  | b, a::L => charge A b a + resistance A (some a) L

def basic (A : Data) := (A.q+A.r)/(1-A.q) + A.s/(1-A.s)

lemma strict (hr : regular A) (b : Option Bool) (a : Bool) :
    (pair A b a).1 < 1 ∧ (pair A b a).2 < 1 := by
  obtain ⟨hp,hq,hr,hs,ht⟩ := hr
  rcases b with _|(_|_) <;> cases a <;> simp [pair, hp,hq,hr,hs,ht]

lemma weight_pos (hr : regular A) (b : Option Bool) : 0 < weight A b := by
  obtain ⟨hp,hq,hr,hs,ht⟩ := hr
  rcases b with _|(_|_)
  · exact div_pos (sub_pos.mpr hp) (sub_pos.mpr ht)
  · exact zero_lt_one
  · exact div_pos (sub_pos.mpr hr) (sub_pos.mpr hq)

lemma balance (hr : regular A) (h : b ≠ none ∨ a = false) :
    weight A b * (1-(pair A b a).2) = weight A (some a) * (1-(pair A b a).1) := by
  have ht := (sub_pos.mpr hr.2.2.2.2).ne'
  have hq := (sub_pos.mpr hr.2.1).ne'
  rcases b with _|(_|_) <;> cases a <;> simp [weight, pair, ht, hq] at *

lemma charge_nonneg (h : Valid A) (hr : regular A) (b : Option Bool) (a : Bool) :
    0 ≤ charge A b a := div_nonneg
      (mul_nonneg (weight_pos hr _).le (pair_valid h _ _).1.1)
      (sub_nonneg.mpr (pair_valid h _ _).1.2)

lemma resist_nonneg (h : Valid A) (hr : regular A) (b : Option Bool) (L : List Bool) :
    0 ≤ resistance A b L := by
  induction L generalizing b with
  | nil => exact le_rfl
  | cons a L ih => exact add_nonneg (charge_nonneg h hr b a) (ih _)

lemma add_resist (b : Option Bool) (L M : List Bool) :
    ∃ c, resistance A b (L++M) = resistance A b L + resistance A c M := by
  induction L generalizing b with
  | nil => exact ⟨b, by simp [resistance]⟩
  | cons a L ih =>
    obtain ⟨c,hc⟩ := ih (some a)
    exact ⟨c, by simp only [List.cons_append, resistance, hc, add_assoc]⟩

lemma transfer_real {w v R : ℝ} (hp : p < 1) (hq : q < 1) (hw : 0 < w)
    (hv : 0 < v) (hr : 0 ≤ R) (h : w*(1-q) = v*(1-p)) :
    escape p q (v/(v+R)) = w / (w + (w*p/(1-p) + R)) := by
  rw [escape, if_neg hq.ne]
  have hp' := sub_pos.mpr hp
  have he : v = w*(1-q)/(1-p) := (eq_div_iff hp'.ne').mpr h.symm
  have hm : w + (w*p/(1-p) + R) = w/(1-p)+R := by field_simp; ring
  rw [hm]
  have hv' : 0 < v+R := by positivity
  have ht : 1-q+q*(v/(v+R)) = (v+(1-q)*R)/(v+R) := by
    field_simp
    ring
  rw [ht]
  have hq' := sub_pos.mpr hq
  field_simp
  rw [he]
  field_simp

lemma loss_formula (h : Valid A) (hr : regular A) (b : Option Bool) (L : List Bool)
    (hl : b ≠ none ∨ L.head? = some false) :
    loss A b L = weight A b / (weight A b + resistance A b L) := by
  induction L generalizing b with
  | nil => simp [loss, resistance, (weight_pos hr b).ne']
  | cons a L ih =>
    rw [loss, resistance, ih _ (Or.inl (by simp))]
    exact transfer_real (strict hr b a).1 (strict hr b a).2 (weight_pos hr b)
      (weight_pos hr (some a)) (resist_nonneg h hr _ _) (balance hr (by simpa using hl))

lemma basic_pos (h : Valid A) (hr : regular A) (ht : ¬transparent A) : 0 < basic A := by
  have hq := h.2.1.1
  have hR := h.2.2.1.1
  have hs := h.2.2.2.1.1
  have h₁ := sub_pos.mpr hr.2.1
  have h₂ := sub_pos.mpr hr.2.2.2.1
  by_cases ha : 0 < A.q+A.r
  · exact add_pos_of_pos_of_nonneg (div_pos ha h₁) (div_nonneg hs h₂.le)
  have hb : 0 < A.s := lt_of_le_of_ne hs fun he =>
    ht ⟨by linarith, by linarith, he.symm⟩
  exact add_pos_of_nonneg_of_pos (div_nonneg (by linarith) h₁.le) (div_pos hb h₂)

lemma first_cost (h : Valid A) (hr : regular A) (L : List Bool) (b : Option Bool) :
    basic A ≤ resistance A b (false::true::false::false::L) := by
  have he : charge A (some false) true + charge A (some true) false +
      charge A (some false) false = basic A := by
    have hq := sub_pos.mpr hr.2.1
    have hR := sub_pos.mpr hr.2.2.1
    simp [charge, weight, pair, basic]
    field_simp
  simp only [resistance]
  linarith [charge_nonneg h hr b false, resist_nonneg h hr (some false) L]

lemma fib_four (n : ℕ) : ∃ L, fibWord (n+3) = false::true::false::false::L := by
  obtain ⟨L, hL⟩ := fib_prefix (show 3 ≤ n+3 by omega)
  exact ⟨true::L, hL.symm⟩

lemma fib_resist (h : Valid A) (hr : regular A) (n : ℕ) (b : Option Bool) :
    (Nat.fib (n+1):ℝ) * basic A ≤ resistance A b (fibWord (n+3)) := by
  induction n using Nat.twoStepInduction generalizing b with
  | zero =>
    obtain ⟨L, hL⟩ := fib_four 0
    rw [hL]
    simpa using first_cost h hr L b
  | one =>
    obtain ⟨L, hL⟩ := fib_four 1
    rw [hL]
    simpa using first_cost h hr L b
  | more n ih ih' =>
    rw [show n+2+3 = n+3+2 by omega, fibWord]
    obtain ⟨c,hc⟩ := add_resist (A := A) b (fibWord (n+3+1)) (fibWord (n+3))
    rw [hc, show n+2+1 = n+1+2 by omega, Nat.fib_add_two, Nat.cast_add, add_mul,
      add_comm (_ * basic A)]
    exact add_le_add (ih' b) (ih c)

lemma loss_zero (h : ¬ regular A) (hv : Valid A) (n : ℕ) :
    loss A none (fibWord (n+3)) = 0 := by
  obtain ⟨L,hL⟩ := fib_four n
  have hp := hv.1.2
  have hq := hv.2.1.2
  have hr := hv.2.2.1.2
  have hs := hv.2.2.2.1.2
  have ht := hv.2.2.2.2.2
  have hit : A.p = 1 ∨ A.q = 1 ∨ A.r = 1 ∨ A.s = 1 ∨ A.t = 1 := by
    by_contra! hx
    exact h ⟨hp.lt_of_ne hx.1, hq.lt_of_ne hx.2.1, hr.lt_of_ne hx.2.2.1,
      hs.lt_of_ne hx.2.2.2.1, ht.lt_of_ne hx.2.2.2.2⟩
  rw [hL]
  rcases hit with he|he|he|he|he <;> simp [loss, escape, pair, he]

lemma loss_bound (h : Valid A) (ht : ¬transparent A) (j : ℕ) :
    loss A none (fibWord (j+3)) ≤ error A j := by
  classical
  by_cases hr : regular A
  · obtain ⟨L,hL⟩ := first_fib (j+3)
    rw [loss_formula h hr _ _ (.inr (by simp [hL])), error, if_pos ⟨hr,ht⟩]
    have hc := weight_pos hr none
    have hd := basic_pos h hr ht
    exact div_le_div_of_nonneg_left hc.le
      (add_pos_of_pos_of_nonneg hc (mul_nonneg (Nat.cast_nonneg _) hd.le))
      (add_le_add_right (fib_resist h hr _ _) _)
  · rw [loss_zero hr h, error, if_neg (by simp [hr])]

lemma error_zero (h : Valid A) : Tendsto (error A) atTop (𝓝 0) := by
  classical
  by_cases hr : regular A ∧ ¬ transparent A
  · have hd := basic_pos h hr.1 hr.2
    have hf : Tendsto (fun j : ℕ => (Nat.fib (j+1) : ℝ)) atTop atTop := by
      apply tendsto_natCast_atTop_atTop.comp
      refine tendsto_atTop_mono (f := id) (fun j => ?_) tendsto_id
      have := Nat.le_fib_add_one (j+1)
      exact Nat.le_of_succ_le_succ this
    unfold error
    simp only [if_pos hr]
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_mono (fun j => le_add_of_nonneg_left (weight_pos hr.1 none).le)
        (hf.atTop_mul_const hd))
  · unfold error
    simp [hr]

lemma wave_real (z : ℂ) (ω t : ℝ) : wave z ω t = ‖z‖ * Real.cos (z.arg + ω*t) := by
  unfold wave
  nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I z]
  rw [mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re]

def primitive (z : ℂ) (ω t : ℝ) :=
  ‖z‖^2 * (t/2 + Real.sin (2*(z.arg + ω*t))/(4*ω))

lemma integrate_wave (z : ℂ) {ω : ℝ} (hω : 0 < ω) (T : ℝ) :
    (∫ t in -T..T, (wave z ω t)^2) = primitive z ω T - primitive z ω (-T) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t _
    have hi := ((((hasDerivAt_id' t).const_mul ω).const_add z.arg).const_mul 2).sin
    rw [wave_real, mul_pow, Real.cos_sq]
    unfold primitive
    apply ((((hasDerivAt_id' t).div_const 2).add (hi.div_const (4*ω))).const_mul (‖z‖^2)).congr_deriv
    field_simp
    ring
  · exact (show Continuous (fun t => wave z ω t ^ 2) by unfold wave; fun_prop).intervalIntegrable _ _

lemma time_average (z : ℂ) {ω : ℝ} (hω : 0 < ω) :
    Tendsto (rms z ω) atTop (𝓝 (‖z‖ / Real.sqrt 2)) := by
  have ht : Tendsto (fun T : ℝ => (∫ t in -T..T, (wave z ω t)^2)/(2*T))
      atTop (𝓝 (‖z‖^2/2)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hu : Tendsto (fun T : ℝ => (‖z‖^2/(4*ω))/T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hu
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    rw [integrate_wave z hω]
    have he : (primitive z ω T - primitive z ω (-T))/(2*T) - ‖z‖^2/2 =
        (‖z‖^2/(4*ω)/T) *
          ((Real.sin (2*(z.arg + ω*T)) - Real.sin (2*(z.arg + ω*(-T)))) / 2) := by
      unfold primitive
      field_simp
      ring
    rw [he, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖z‖^2/(4*ω)/T)]
    apply mul_le_of_le_one_right (by positivity)
    rw [abs_le]
    constructor <;> linarith [Real.sin_le_one (2*(z.arg + ω*T)),
      Real.neg_one_le_sin (2*(z.arg + ω*T)), Real.sin_le_one (2*(z.arg + ω*(-T))),
      Real.neg_one_le_sin (2*(z.arg + ω*(-T)))]
  rw [← Real.sqrt_sq (norm_nonneg z), ← Real.sqrt_div (sq_nonneg _)]
  exact ht.sqrt

end ReturnWave
end

open ReturnWave

theorem OMA.solution : type_of% @OMA.S_mo_70757.main := by
  classical
  intro A h
  refine ⟨error_zero h, fun u => ?_⟩
  let V := build h u
  let z := V.val false 0
  have he (j : ℕ) : ‖z - estimate A u j‖ ≤ error A j := by
    by_cases ht : transparent A
    · simp [estimate, ht, error, z, V.clear ht]
    · rw [estimate, if_neg ht, (packet_value h u (j+3)).2]
      exact (fib_error h V _).trans (loss_bound h ht j)
  refine ⟨z, V.conv false 0, fun _ hω => time_average _ hω, fun j =>
    ⟨(packet_value h u (j+3)).1, he j, ?_⟩, ?_⟩
  · rw [← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right ((abs_norm_sub_norm_le _ _).trans (he j))
      (Real.sqrt_nonneg _)
  · have ht : Tendsto (estimate A u) atTop (𝓝 z) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) (fun j => by
        rw [norm_sub_rev]; exact he j) (error_zero h)
    exact ht.norm.div_const _
