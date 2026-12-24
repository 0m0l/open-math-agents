import OMAStatements.S_mo_393003
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_393003

namespace X104W8B

def PIn (i : ℕ) (w : List ℕ) (N p : ℕ) : Prop :=
  p < N ∧ height i w (p+1) < 0 ∧ (∀ q ≤ N, height i w (p+1) ≤ height i w q) ∧
    (∀ q ≤ p, height i w (p+1) < height i w q)

def POut (i : ℕ) (w : List ℕ) (N k : ℕ) : Prop :=
  k < N ∧ (∀ q ≤ N, height i w k ≤ height i w q) ∧
    (∀ q, k < q → q ≤ N → height i w k < height i w q)

def Inv (i : ℕ) (w : List ℕ) (n : ℕ) (pos neg : List ℕ) : Prop :=
  ∃ M : ℤ, (∀ q ≤ n, M ≤ height i w q) ∧ (∃ q ≤ n, height i w q = M) ∧
    (pos.length : ℤ) = height i w n - M ∧
    (∀ p, neg.head? = some p ↔ PIn i w n p) ∧
    (∀ k, pos.getLast? = some k ↔ POut i w n k)

lemma height_zero (i : ℕ) (w : List ℕ) : height i w 0 = 0 := by simp [height]

lemma height_succ (i : ℕ) (w : List ℕ) (n : ℕ) (hn : n < w.length) :
    height i w (n+1) = height i w n + increment i w[n] := by
  unfold height
  rw [List.take_add_one, List.getElem?_eq_getElem hn, Option.toList_some, List.map_append,
    List.sum_append]
  simp

lemma PIn_succ {i : ℕ} {w : List ℕ} {n : ℕ} {M : ℤ} (hM : ∀ q ≤ n, M ≤ height i w q)
    (hq0 : ∃ q ≤ n, height i w q = M) (hge : M ≤ height i w (n+1)) (p : ℕ) :
    PIn i w (n+1) p ↔ PIn i w n p := by
  obtain ⟨q0, hq0n, hq0e⟩ := hq0
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hpn : p ≠ n := by
      rintro rfl
      have := h4 q0 hq0n
      omega
    exact ⟨by omega, h2, fun q hq => h3 q (by omega), h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨by omega, h2, fun q hq => ?_, h4⟩
    rcases Nat.lt_or_ge q (n+1) with hq' | hq'
    · exact h3 q (by omega)
    · have : q = n + 1 := by omega
      subst this
      have := h3 q0 hq0n
      have := hM q0 hq0n
      omega

lemma POut_succ {i : ℕ} {w : List ℕ} {n : ℕ} (hn : ¬ POut i w (n+1) n)
    (hext : ∀ k, POut i w n k → height i w k < height i w (n+1)) (k : ℕ) :
    POut i w (n+1) k ↔ POut i w n k := by
  constructor
  · intro hk
    have hkn : k ≠ n := by rintro rfl; exact hn hk
    obtain ⟨h1, h2, h3⟩ := hk
    exact ⟨by omega, fun q hq => h2 q (by omega), fun q hq1 hq2 => h3 q hq1 (by omega)⟩
  · intro hk
    have hl := hext k hk
    obtain ⟨h1, h2, h3⟩ := hk
    refine ⟨by omega, fun q hq => ?_, fun q hq1 hq2 => ?_⟩
    · rcases Nat.lt_or_ge q (n+1) with hq' | hq'
      · exact h2 q (by omega)
      · have : q = n + 1 := by omega
        subst this; exact hl.le
    · rcases Nat.lt_or_ge q (n+1) with hq' | hq'
      · exact h3 q hq1 (by omega)
      · have : q = n + 1 := by omega
        subst this; exact hl

lemma POut_le_M {i : ℕ} {w : List ℕ} {n : ℕ} {M : ℤ}
    (hq0 : ∃ q ≤ n, height i w q = M) {k : ℕ} (hk : POut i w n k) : height i w k ≤ M := by
  obtain ⟨q0, hq0n, hq0e⟩ := hq0
  have := hk.2.1 q0 hq0n
  omega

lemma step (i : ℕ) (w : List ℕ) (n : ℕ) (hn : n < w.length) (pos neg : List ℕ)
    (rest : List (ℕ × ℕ)) (hI : Inv i w n pos neg) :
    ∃ pos' neg', Inv i w (n+1) pos' neg' ∧
      signature i ((n, w[n]) :: rest) pos neg = signature i rest pos' neg' := by
  obtain ⟨M, hM, hq0, hlen, hneg, hpos⟩ := hI
  have hs := height_succ i w n hn
  have hM0 : M ≤ 0 := by have := hM 0 (Nat.zero_le _); rwa [height_zero] at this
  have hMn : M ≤ height i w n := hM n le_rfl
  by_cases ha : w[n] = i
  · have hinc : increment i w[n] = 1 := by simp [increment, ha]
    rw [hinc] at hs
    have hge : M ≤ height i w (n+1) := by omega
    have hM' : ∀ q ≤ n+1, M ≤ height i w q := by
      intro q hq
      rcases Nat.lt_or_ge q (n+1) with hq' | hq'
      · exact hM q (by omega)
      · have : q = n + 1 := by omega
        subst this; exact hge
    have hq0' : ∃ q ≤ n+1, height i w q = M := by
      obtain ⟨q0, h1, h2⟩ := hq0; exact ⟨q0, by omega, h2⟩
    refine ⟨n :: pos, neg, ⟨M, hM', hq0', ?_, fun p => ?_, fun k => ?_⟩, ?_⟩
    · simp; omega
    · rw [PIn_succ hM hq0 hge p]; exact hneg p
    · rcases pos with _ | ⟨x, xs⟩
      · simp only [List.length_nil, Nat.cast_zero] at hlen
        simp only [List.getLast?_singleton, Option.some.injEq]
        constructor
        · rintro rfl
          refine ⟨by omega, fun q hq => ?_, fun q hq1 hq2 => ?_⟩
          · rcases Nat.lt_or_ge q (n+1) with hq' | hq'
            · have := hM q (by omega); omega
            · have : q = n + 1 := by omega
              subst this; omega
          · have : q = n + 1 := by omega
            subst this; omega
        · rintro ⟨h1, h2, h3⟩
          by_contra hkn
          have := h3 n (by omega) (by omega)
          have := hM k (by omega)
          omega
      · simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hlen
        rw [show (n :: x :: xs).getLast? = (x :: xs).getLast? by simp [List.getLast?_cons]]
        rw [POut_succ ?_ ?_ k]
        · exact hpos k
        · rintro ⟨h1, h2, h3⟩
          obtain ⟨q0, hq0n, hq0e⟩ := hq0
          have := h2 q0 (by omega)
          omega
        · intro k hk
          have := POut_le_M hq0 hk
          omega
    · simp [signature, ha]
  by_cases hb : w[n] = i + 1
  · have hinc : increment i w[n] = -1 := by simp [increment, hb]
    rw [hinc] at hs
    rcases pos with _ | ⟨x, xs⟩
    · simp only [List.length_nil, Nat.cast_zero] at hlen
      have hM' : ∀ q ≤ n+1, M - 1 ≤ height i w q := by
        intro q hq
        rcases Nat.lt_or_ge q (n+1) with hq' | hq'
        · have := hM q (by omega); omega
        · have : q = n + 1 := by omega
          subst this; omega
      refine ⟨[], n :: neg, ⟨M - 1, hM', ⟨n+1, le_rfl, by omega⟩, by simp; omega,
        fun p => ?_, fun k => ?_⟩, ?_⟩
      · simp only [List.head?_cons, Option.some.injEq]
        constructor
        · rintro rfl
          refine ⟨by omega, by omega, fun q hq => by have := hM' q hq; omega, fun q hq => ?_⟩
          have := hM q hq; omega
        · rintro ⟨h1, h2, h3, h4⟩
          by_contra hpn
          have := h3 (n+1) le_rfl
          have := hM (p+1) (by omega)
          omega
      · simp only [List.getLast?_nil, reduceCtorEq, false_iff]
        rintro ⟨h1, h2, h3⟩
        have := h2 (n+1) le_rfl
        have := hM k (by omega)
        omega
      · simp [signature, hb]
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hlen
      have hge : M ≤ height i w (n+1) := by omega
      have hM' : ∀ q ≤ n+1, M ≤ height i w q := by
        intro q hq
        rcases Nat.lt_or_ge q (n+1) with hq' | hq'
        · exact hM q (by omega)
        · have : q = n + 1 := by omega
          subst this; exact hge
      have hq0' : ∃ q ≤ n+1, height i w q = M := by
        obtain ⟨q0, h1, h2⟩ := hq0; exact ⟨q0, by omega, h2⟩
      refine ⟨xs, neg, ⟨M, hM', hq0', by omega, fun p => ?_, fun k => ?_⟩, ?_⟩
      · rw [PIn_succ hM hq0 hge p]; exact hneg p
      · rcases xs with _ | ⟨y, ys⟩
        · simp only [List.getLast?_nil, reduceCtorEq, false_iff]
          rintro ⟨h1, h2, h3⟩
          have := h3 (n+1) (by omega) le_rfl
          have := hM' k (by omega)
          simp at hlen
          omega
        · rw [show (y :: ys).getLast? = (x :: y :: ys).getLast? by simp [List.getLast?_cons]]
          rw [hpos k]
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hlen
          refine (POut_succ ?_ ?_ k).symm
          · rintro ⟨h1, h2, h3⟩
            have := h2 (n+1) le_rfl
            omega
          · intro k hk
            have := POut_le_M hq0 hk
            have : (0:ℤ) ≤ ys.length := by positivity
            omega
      · simp [signature, hb]
  · have hinc : increment i w[n] = 0 := by simp [increment, ha, hb]
    rw [hinc] at hs
    have hge : M ≤ height i w (n+1) := by omega
    have hM' : ∀ q ≤ n+1, M ≤ height i w q := by
      intro q hq
      rcases Nat.lt_or_ge q (n+1) with hq' | hq'
      · exact hM q (by omega)
      · have : q = n + 1 := by omega
        subst this; exact hge
    have hq0' : ∃ q ≤ n+1, height i w q = M := by
      obtain ⟨q0, h1, h2⟩ := hq0; exact ⟨q0, by omega, h2⟩
    refine ⟨pos, neg, ⟨M, hM', hq0', by omega, fun p => ?_, fun k => ?_⟩, ?_⟩
    · rw [PIn_succ hM hq0 hge p]; exact hneg p
    · rw [POut_succ ?_ ?_ k]
      · exact hpos k
      · rintro ⟨h1, h2, h3⟩
        have := h3 (n+1) (by omega) le_rfl
        omega
      · intro k hk
        have := hk.2.2 n hk.1 le_rfl
        omega
    · simp [signature, ha, hb]

lemma drop_cons (w : List ℕ) (n : ℕ) (hn : n < w.length) :
    (w.zipIdx.map Prod.swap).drop n = (n, w[n]) :: (w.zipIdx.map Prod.swap).drop (n+1) := by
  rw [List.drop_eq_getElem_cons (by simpa using hn)]
  simp [List.getElem_zipIdx]

lemma key (i : ℕ) (w : List ℕ) : ∀ m n pos neg, n + m = w.length → Inv i w n pos neg →
    Inv i w w.length (signature i ((w.zipIdx.map Prod.swap).drop n) pos neg).1
      (signature i ((w.zipIdx.map Prod.swap).drop n) pos neg).2 := by
  intro m
  induction m with
  | zero =>
    intro n pos neg hn hI
    have : (w.zipIdx.map Prod.swap).drop n = [] := List.drop_eq_nil_of_le (by simp; omega)
    rw [this]
    simp only [signature]
    simpa [← hn] using hI
  | succ m ih =>
    intro n pos neg hn hI
    rw [drop_cons w n (by omega)]
    obtain ⟨pos', neg', hI', he⟩ := step i w n (by omega) pos neg _ hI
    rw [he]
    exact ih (n+1) pos' neg' (by omega) hI'

lemma part1 (i : ℕ) (w : List ℕ) (p : ℕ) :
    (stepInFirstMinimum i w p ↔ (openPositions i w).2.head? = some p) ∧
      (stepOutOfLastMinimum i w p ↔ (openPositions i w).1.getLast? = some p) := by
  have hI0 : Inv i w 0 [] [] := by
    refine ⟨0, fun q hq => ?_, ⟨0, le_rfl, height_zero i w⟩, by simp [height_zero], fun p => ?_,
      fun k => ?_⟩
    · have : q = 0 := by omega
      subst this; simp [height_zero]
    · simp [PIn]
    · simp [POut]
  have hK := key i w w.length 0 [] [] (by simp) hI0
  simp only [List.drop_zero] at hK
  obtain ⟨M, -, -, -, hneg, hpos⟩ := hK
  unfold openPositions
  rw [hneg p, hpos p]
  exact ⟨Iff.rfl, Iff.rfl⟩

end X104W8B

namespace X104W8B

def cells (μ : YoungDiagram) : List (ℕ × ℕ) :=
  (List.range (μ.rowLen 0)).reverse.flatMap (fun j => (List.range (μ.colLen j)).map (fun r => (r, j)))

def lexlt (c d : ℕ × ℕ) : Prop := d.2 < c.2 ∨ (c.2 = d.2 ∧ c.1 < d.1)

lemma mem_cells (μ : YoungDiagram) (r j : ℕ) : (r, j) ∈ cells μ ↔ (r, j) ∈ μ := by
  simp only [cells, List.mem_flatMap, List.mem_reverse, List.mem_range, List.mem_map,
    Prod.mk.injEq]
  constructor
  · rintro ⟨j', hj', r', hr', rfl, rfl⟩
    exact YoungDiagram.mem_iff_lt_colLen.2 hr'
  · intro h
    refine ⟨j, ?_, r, YoungDiagram.mem_iff_lt_colLen.1 h, rfl, rfl⟩
    exact YoungDiagram.mem_iff_lt_rowLen.1 (μ.up_left_mem (Nat.zero_le r) le_rfl h)

lemma pairwise_cells (μ : YoungDiagram) : (cells μ).Pairwise lexlt := by
  unfold cells
  rw [List.pairwise_flatMap]
  refine ⟨fun j _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    exact (List.pairwise_lt_range).imp (fun h => Or.inr ⟨rfl, h⟩)
  · rw [List.pairwise_reverse]
    refine (List.pairwise_lt_range).imp (fun h => ?_)
    intro x hx y hy
    simp only [List.mem_map, List.mem_range] at hx hy
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, rfl⟩ := hy
    exact Or.inl h

lemma nodup_cells (μ : YoungDiagram) : (cells μ).Nodup :=
  (pairwise_cells μ).imp (fun h e => by subst e; rcases h with h | h; all_goals omega)

lemma pathWord_eq {μ : YoungDiagram} (T : SemistandardYoungTableau μ) :
    pathWord T = (cells μ).map (fun c => T c.1 c.2) := by
  unfold pathWord cells
  rw [List.map_flatMap]
  simp [List.map_map, Function.comp_def]

lemma length_pathWord {μ : YoungDiagram} (T : SemistandardYoungTableau μ) :
    (pathWord T).length = (cells μ).length := by
  rw [pathWord_eq, List.length_map]

lemma getElem_pathWord {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (q : ℕ)
    (hq : q < (pathWord T).length) :
    (pathWord T)[q] = T ((cells μ)[q]'(by rwa [← length_pathWord T])).1
      ((cells μ)[q]'(by rwa [← length_pathWord T])).2 := by
  simp [pathWord_eq]

lemma lexlt_of_lt (μ : YoungDiagram) {a b : ℕ} (hab : a < b) (hb : b < (cells μ).length) :
    lexlt ((cells μ)[a]'(by omega)) ((cells μ)[b]) :=
  List.pairwise_iff_getElem.1 (pairwise_cells μ) a b (by omega) hb hab

lemma cell_mem (μ : YoungDiagram) (a : ℕ) (ha : a < (cells μ).length) :
    ((cells μ)[a].1, (cells μ)[a].2) ∈ μ := by
  rw [← mem_cells]; simp

lemma height_const (i : ℕ) (w : List ℕ) (a : ℕ) :
    ∀ b, a ≤ b → b ≤ w.length →
      (∀ k (hk : k < w.length), a ≤ k → k < b → increment i w[k] = 0) →
      height i w b = height i w a := by
  intro b
  induction b with
  | zero => intro h _ _; have : a = 0 := by omega
            subst this; rfl
  | succ b ih =>
    intro hab hb hk
    rcases Nat.eq_or_lt_of_le hab with h | h
    · rw [h]
    · rw [height_succ i w b (by omega), hk b (by omega) (by omega) (by omega), ih (by omega) (by omega)
        (fun k hk' h1 h2 => hk k hk' h1 (by omega))]
      simp

lemma incr_eq_one {i a : ℕ} (h : increment i a = 1) : a = i := by
  unfold increment at h; split_ifs at h <;> simp_all

lemma incr_eq_neg_one {i a : ℕ} (h : increment i a = -1) : a = i + 1 := by
  unfold increment at h; split_ifs at h <;> simp_all

lemma incr_zero {i a : ℕ} (h1 : a ≠ i) (h2 : a ≠ i + 1) : increment i a = 0 := by
  simp [increment, h1, h2]

/-- the updated tableau -/
def upd {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (r j v : ℕ) (hc : (r, j) ∈ μ)
    (hL : ∀ j1 < j, T r j1 ≤ v) (hR : ∀ j2, j < j2 → (r, j2) ∈ μ → v ≤ T r j2)
    (hU : ∀ r1 < r, T r1 j < v) (hD : ∀ r2, r < r2 → (r2, j) ∈ μ → v < T r2 j) :
    SemistandardYoungTableau μ where
  entry a b := if a = r ∧ b = j then v else T a b
  row_weak' := by
    intro a j1 j2 hj hmem
    by_cases h1 : a = r ∧ j1 = j
    · obtain ⟨rfl, rfl⟩ := h1
      rw [if_pos ⟨rfl, rfl⟩, if_neg (fun h => by omega)]
      exact hR j2 hj hmem
    · by_cases h2 : a = r ∧ j2 = j
      · obtain ⟨rfl, rfl⟩ := h2
        rw [if_neg h1, if_pos ⟨rfl, rfl⟩]
        exact hL j1 hj
      · rw [if_neg h1, if_neg h2]; exact T.row_weak hj hmem
  col_strict' := by
    intro a1 a2 b ha hmem
    by_cases h1 : a1 = r ∧ b = j
    · obtain ⟨rfl, rfl⟩ := h1
      rw [if_pos ⟨rfl, rfl⟩, if_neg (fun h => by omega)]
      exact hD a2 ha hmem
    · by_cases h2 : a2 = r ∧ b = j
      · obtain ⟨rfl, rfl⟩ := h2
        rw [if_neg h1, if_pos ⟨rfl, rfl⟩]
        exact hU a1 ha
      · rw [if_neg h1, if_neg h2]; exact T.col_strict ha hmem
  zeros' := by
    intro a b hab
    have : ¬ (a = r ∧ b = j) := by rintro ⟨rfl, rfl⟩; exact hab hc
    rw [if_neg this]; exact T.zeros hab

lemma upd_apply {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (r j v : ℕ) (hc : (r, j) ∈ μ)
    (hL : ∀ j1 < j, T r j1 ≤ v) (hR : ∀ j2, j < j2 → (r, j2) ∈ μ → v ≤ T r j2)
    (hU : ∀ r1 < r, T r1 j < v) (hD : ∀ r2, r < r2 → (r2, j) ∈ μ → v < T r2 j) (a b : ℕ) :
    upd T r j v hc hL hR hU hD a b = if a = r ∧ b = j then v else T a b := rfl

lemma pathWord_upd {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (p : ℕ)
    (hp : p < (cells μ).length) (v : ℕ) (hc : ((cells μ)[p].1, (cells μ)[p].2) ∈ μ)
    (hL : ∀ j1 < (cells μ)[p].2, T (cells μ)[p].1 j1 ≤ v)
    (hR : ∀ j2, (cells μ)[p].2 < j2 → ((cells μ)[p].1, j2) ∈ μ → v ≤ T (cells μ)[p].1 j2)
    (hU : ∀ r1 < (cells μ)[p].1, T r1 (cells μ)[p].2 < v)
    (hD : ∀ r2, (cells μ)[p].1 < r2 → (r2, (cells μ)[p].2) ∈ μ → v < T r2 (cells μ)[p].2) :
    pathWord (upd T ((cells μ)[p]).1 ((cells μ)[p]).2 v hc hL hR hU hD) = (pathWord T).set p v := by
  apply List.ext_getElem
  · simp [length_pathWord]
  · intro q h1 h2
    have hq' : q < (cells μ).length := by rw [← length_pathWord T]; simpa using h2
    rw [getElem_pathWord, List.getElem_set, upd_apply]
    by_cases hq : p = q
    · subst hq; simp
    · rw [if_neg hq, getElem_pathWord]
      rw [if_neg]
      intro ⟨e1, e2⟩
      apply hq
      have : (cells μ)[q] = (cells μ)[p] := Prod.ext e1 e2
      exact ((nodup_cells μ).getElem_inj_iff.1 this).symm

end X104W8B

namespace X104W8B

lemma idx (μ : YoungDiagram) (a b : ℕ) (h : (a, b) ∈ μ) :
    ∃ q, ∃ hq : q < (cells μ).length, (cells μ)[q] = (a, b) :=
  List.mem_iff_getElem.1 ((mem_cells μ a b).2 h)

lemma lt_of_lexlt (μ : YoungDiagram) {a b : ℕ} (ha : a < (cells μ).length)
    (hb : b < (cells μ).length) (h : lexlt (cells μ)[a] (cells μ)[b]) : a < b := by
  rcases Nat.lt_trichotomy a b with h' | rfl | h'
  · exact h'
  · unfold lexlt at h; omega
  · have := lexlt_of_lt μ h' ha
    unfold lexlt at h this; omega

lemma val {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (q a b : ℕ)
    (hq : q < (pathWord T).length) (e : (cells μ)[q]'(by rwa [← length_pathWord T]) = (a, b)) :
    (pathWord T)[q] = T a b := by
  rw [getElem_pathWord, e]

lemma incr_pos {i a : ℕ} (h : 0 < increment i a) : a = i := by
  unfold increment at h; split_ifs at h <;> simp_all

lemma incr_neg {i a : ℕ} (h : increment i a < 0) : a = i + 1 := by
  unfold increment at h; split_ifs at h <;> simp_all

lemma part2a {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (i p : ℕ)
    (hP : stepInFirstMinimum i (pathWord T) p) :
    ∃ T' : SemistandardYoungTableau μ, pathWord T' = (pathWord T).set p i := by
  obtain ⟨hp, hneg, hmin, hstrict⟩ := hP
  have hlen := length_pathWord T
  have hpL : p < (cells μ).length := by omega
  obtain ⟨r, j, hrj⟩ : ∃ r j, (cells μ)[p] = (r, j) := ⟨_, _, rfl⟩
  have hc : (r, j) ∈ μ := by have := cell_mem μ p hpL; rwa [hrj] at this
  have hwp : (pathWord T)[p] = i + 1 := by
    have e := height_succ i (pathWord T) p hp
    have s := hstrict p le_rfl
    exact incr_neg (by omega)
  have hTp : T r j = i + 1 := by rw [← val T p r j hp hrj]; exact hwp
  -- up neighbour
  have hU : ∀ r1 < r, T r1 j < i := by
    intro r1 hr1
    have hm : (r - 1, j) ∈ μ := μ.up_left_mem (by omega) le_rfl hc
    obtain ⟨q0, hq0, e0⟩ := idx μ _ _ hm
    have hq0p : q0 < p := by
      apply lt_of_lexlt μ hq0 hpL
      rw [e0, hrj]; unfold lexlt; simp; omega
    have hq0p' : q0 + 1 = p := by
      by_contra hne
      have h1 := lexlt_of_lt μ (show q0 < q0 + 1 by omega) (show q0 + 1 < (cells μ).length by omega)
      have h2 := lexlt_of_lt μ (show q0 + 1 < p by omega) hpL
      rw [e0] at h1; rw [hrj] at h2
      unfold lexlt at h1 h2; simp at h1 h2; omega
    have hlt : T (r - 1) j < i + 1 := hTp ▸ T.col_strict (by omega) hc
    have hne : T (r - 1) j ≠ i := by
      intro hT
      have v0 := val T q0 (r - 1) j (by omega) e0
      have e1 := height_succ i (pathWord T) q0 (by omega)
      have e2 := height_succ i (pathWord T) p hp
      rw [v0, hT] at e1
      rw [hwp] at e2
      simp [increment] at e1 e2
      have := hstrict q0 (by omega)
      rw [← hq0p'] at e2 this
      omega
    have : T r1 j ≤ T (r - 1) j := T.col_weak (by omega) hm
    omega
  -- left neighbour
  have hL : ∀ j1 < j, T r j1 ≤ i := by
    intro j1 hj1
    have hm : (r, j - 1) ∈ μ := μ.up_left_mem le_rfl (by omega) hc
    obtain ⟨q1, hq1, e1⟩ := idx μ _ _ hm
    have hpq1 : p < q1 := by
      apply lt_of_lexlt μ hpL hq1
      rw [e1, hrj]; unfold lexlt; simp; omega
    have hconst : height i (pathWord T) q1 = height i (pathWord T) (p + 1) := by
      refine height_const i (pathWord T) (p+1) q1 (by omega) (by omega) ?_
      intro k hk h1 h2
      have hkL : k < (cells μ).length := by omega
      obtain ⟨x, y, hxy⟩ : ∃ x y, (cells μ)[k] = (x, y) := ⟨_, _, rfl⟩
      have l1 := lexlt_of_lt μ (show p < k by omega) hkL
      have l2 := lexlt_of_lt μ (show k < q1 by omega) hq1
      rw [hrj, hxy] at l1; rw [hxy, e1] at l2
      unfold lexlt at l1 l2; simp at l1 l2
      have hxym : (x, y) ∈ μ := by have := cell_mem μ k hkL; rwa [hxy] at this
      rw [val T k x y hk hxy]
      have hy : y = j ∧ r < x ∨ y = j - 1 ∧ x < r := by omega
      rcases hy with ⟨rfl, hx⟩ | ⟨rfl, hx⟩
      · have := T.col_strict hx hxym
        exact incr_zero (by omega) (by omega)
      · have hxj : (x, j) ∈ μ := μ.up_left_mem hx.le le_rfl hc
        have := T.row_weak (show j - 1 < j by omega) hxj
        have := hU x hx
        exact incr_zero (by omega) (by omega)
    have hle : T r (j - 1) ≤ i + 1 := hTp ▸ T.row_weak (by omega) hc
    have hne : T r (j - 1) ≠ i + 1 := by
      intro hT
      have v1 := val T q1 r (j - 1) (by omega) e1
      have e2 := height_succ i (pathWord T) q1 (by omega)
      rw [v1, hT] at e2
      simp [increment] at e2
      have := hmin (q1 + 1) (by omega)
      omega
    have : T r j1 ≤ T r (j - 1) := T.row_weak_of_le (by omega) hm
    omega
  have hR : ∀ j2, j < j2 → (r, j2) ∈ μ → i ≤ T r j2 := by
    intro j2 hj2 hm
    have := T.row_weak hj2 hm
    omega
  have hD : ∀ r2, r < r2 → (r2, j) ∈ μ → i < T r2 j := by
    intro r2 hr2 hm
    have := T.col_strict hr2 hm
    omega
  have hc' : ((cells μ)[p].1, (cells μ)[p].2) ∈ μ := by rw [hrj]; exact hc
  refine ⟨upd T (cells μ)[p].1 (cells μ)[p].2 i hc' (by rw [hrj]; exact hL) (by rw [hrj]; exact hR)
    (by rw [hrj]; exact hU) (by rw [hrj]; exact hD), ?_⟩
  exact pathWord_upd T p hpL i _ _ _ _ _

lemma part2b {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (i p : ℕ)
    (hP : stepOutOfLastMinimum i (pathWord T) p) :
    ∃ T' : SemistandardYoungTableau μ, pathWord T' = (pathWord T).set p (i + 1) := by
  obtain ⟨hp, hmin, hstrict⟩ := hP
  have hlen := length_pathWord T
  have hpL : p < (cells μ).length := by omega
  obtain ⟨r, j, hrj⟩ : ∃ r j, (cells μ)[p] = (r, j) := ⟨_, _, rfl⟩
  have hc : (r, j) ∈ μ := by have := cell_mem μ p hpL; rwa [hrj] at this
  have hwp : (pathWord T)[p] = i := by
    have e := height_succ i (pathWord T) p hp
    have s := hstrict (p + 1) (by omega) (by omega)
    exact incr_pos (by omega)
  have hTp : T r j = i := by rw [← val T p r j hp hrj]; exact hwp
  -- down neighbour
  have hD : ∀ r2, r < r2 → (r2, j) ∈ μ → i + 1 < T r2 j := by
    intro r2 hr2 hm2
    have hm : (r + 1, j) ∈ μ := μ.up_left_mem (by omega) le_rfl hm2
    obtain ⟨q0, hq0, e0⟩ := idx μ _ _ hm
    have hpq0 : p < q0 := by
      apply lt_of_lexlt μ hpL hq0
      rw [e0, hrj]; unfold lexlt; simp
    have hq0p' : q0 = p + 1 := by
      by_contra hne
      have h1 := lexlt_of_lt μ (show p < p + 1 by omega) (show p + 1 < (cells μ).length by omega)
      have h2 := lexlt_of_lt μ (show p + 1 < q0 by omega) hq0
      rw [hrj] at h1; rw [e0] at h2
      unfold lexlt at h1 h2; simp at h1 h2; omega
    have hgt : i < T (r + 1) j := hTp ▸ T.col_strict (by omega) hm
    have hne : T (r + 1) j ≠ i + 1 := by
      intro hT
      have v0 := val T q0 (r + 1) j (by omega) e0
      have e1 := height_succ i (pathWord T) q0 (by omega)
      have e2 := height_succ i (pathWord T) p hp
      rw [v0, hT] at e1
      rw [hwp] at e2
      simp [increment] at e1 e2
      have := hstrict (q0 + 1) (by omega) (by omega)
      subst hq0p'
      omega
    have : T (r + 1) j ≤ T r2 j := T.col_weak (by omega) hm2
    omega
  -- right neighbour
  have hR : ∀ j2, j < j2 → (r, j2) ∈ μ → i + 1 ≤ T r j2 := by
    intro j2 hj2 hm2
    have hm : (r, j + 1) ∈ μ := μ.up_left_mem le_rfl (by omega) hm2
    obtain ⟨q1, hq1, e1⟩ := idx μ _ _ hm
    have hq1p : q1 < p := by
      apply lt_of_lexlt μ hq1 hpL
      rw [e1, hrj]; unfold lexlt; simp
    have hconst : height i (pathWord T) p = height i (pathWord T) (q1 + 1) := by
      refine height_const i (pathWord T) (q1+1) p (by omega) (by omega) ?_
      intro k hk h1 h2
      have hkL : k < (cells μ).length := by omega
      obtain ⟨x, y, hxy⟩ : ∃ x y, (cells μ)[k] = (x, y) := ⟨_, _, rfl⟩
      have l1 := lexlt_of_lt μ (show q1 < k by omega) hkL
      have l2 := lexlt_of_lt μ (show k < p by omega) hpL
      rw [e1, hxy] at l1; rw [hxy, hrj] at l2
      unfold lexlt at l1 l2; simp at l1 l2
      have hxym : (x, y) ∈ μ := by have := cell_mem μ k hkL; rwa [hxy] at this
      rw [val T k x y hk hxy]
      have hy : y = j + 1 ∧ r < x ∨ y = j ∧ x < r := by omega
      rcases hy with ⟨rfl, hx⟩ | ⟨rfl, hx⟩
      · have hxj : (x, j) ∈ μ := μ.up_left_mem le_rfl (by omega) hxym
        have := T.row_weak (show j < j + 1 by omega) hxym
        have := hD x hx hxj
        exact incr_zero (by omega) (by omega)
      · have := T.col_strict hx hc
        exact incr_zero (by omega) (by omega)
    have hge : i ≤ T r (j + 1) := hTp ▸ T.row_weak (by omega) hm
    have hne : T r (j + 1) ≠ i := by
      intro hT
      have v1 := val T q1 r (j + 1) (by omega) e1
      have e2 := height_succ i (pathWord T) q1 (by omega)
      rw [v1, hT] at e2
      simp [increment] at e2
      have := hmin q1 (by omega)
      omega
    have : T r (j + 1) ≤ T r j2 := T.row_weak_of_le (by omega) hm2
    omega
  have hL : ∀ j1 < j, T r j1 ≤ i + 1 := by
    intro j1 hj1
    have := T.row_weak hj1 hc
    omega
  have hU : ∀ r1 < r, T r1 j < i + 1 := by
    intro r1 hr1
    have := T.col_strict hr1 hc
    omega
  have hc' : ((cells μ)[p].1, (cells μ)[p].2) ∈ μ := by rw [hrj]; exact hc
  refine ⟨upd T (cells μ)[p].1 (cells μ)[p].2 (i + 1) hc' (by rw [hrj]; exact hL)
    (by rw [hrj]; exact hR) (by rw [hrj]; exact hU) (by rw [hrj]; exact hD), ?_⟩
  exact pathWord_upd T p hpL (i + 1) _ _ _ _ _

end X104W8B

theorem OMA.solution : type_of% @OMA.S_mo_393003.main :=
  ⟨X104W8B.part1, fun _ T i p => ⟨X104W8B.part2a T i p, X104W8B.part2b T i p⟩⟩
