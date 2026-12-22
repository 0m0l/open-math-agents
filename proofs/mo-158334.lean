import OMAStatements.S_mo_158334

open Filter Topology Set SimpleGraph
open scoped BigOperators

namespace OMA.X_mo_158334

open OMA.S_mo_158334

variable {V : Type*} {G : SimpleGraph V}

private def q0 {x : V} {n : ℕ} (p : Paths G x n) : List V := p.walk.support

private theorem q1 {x : V} {n : ℕ} :
    Function.Injective (q0 (G := G) (x := x) (n := n)) := by
  rintro ⟨v, p, hp, hl⟩ ⟨w, q, hq, hm⟩ he
  have huv : v = w := by
    apply Option.some.inj
    simpa only [q0, List.getLast?_eq_some_getLast (Walk.support_ne_nil _),
      Walk.getLast_support] using congrArg List.getLast? he
  subst w
  have hpq : p = q := Walk.support_injective he
  subst q
  rfl

private def q2 {x : V} {n : ℕ} (p : Paths G x (n + 1)) :
    Σ y : G.neighborSet x, Paths G y n := by
  rcases p with ⟨v, p, hp, hl⟩
  cases p with
  | nil => simp at hl
  | cons h q => exact ⟨⟨_, h⟩, _, q, hp.of_cons, Nat.succ.inj hl⟩

private theorem q3 {x : V} {n : ℕ} :
    Function.Injective (q2 (G := G) (x := x) (n := n)) := by
  let restore (p : Σ y : G.neighborSet x, Paths G y n) : List V :=
    x :: q0 p.2
  have h (p : Paths G x (n + 1)) : restore (q2 p) = q0 p := by
    rcases p with ⟨v, p, hp, hl⟩
    cases p with
    | nil => simp at hl
    | cons h q => rfl
  intro p q he
  apply q1
  rw [← h p, ← h q, he]

private theorem q4 [G.LocallyFinite] (n : ℕ) (x : V) : Finite (Paths G x n) := by
  induction n generalizing x with
  | zero =>
    apply Finite.of_injective (fun _ : Paths G x 0 => ())
    intro p q _
    apply q1
    have h (r : Paths G x 0) : q0 r = [x] := by
      rcases r with ⟨v, p, _, hl⟩
      cases p with
      | nil => rfl
      | cons h p => exact (Nat.succ_ne_zero _ hl).elim
    rw [h p, h q]
  | succ n ih =>
    letI (y : G.neighborSet x) : Finite (Paths G y n) := ih y
    exact Finite.of_injective q2 q3

private def q5 {x : V} {n m : ℕ} (p : Paths G x (n + m)) :
    Σ q : Paths G x n, Paths G q.endpoint m :=
  let q : Paths G x n := ⟨p.walk.getVert n, p.walk.take n, p.path.take n,
    by rw [Walk.take_length, p.length, min_eq_left (Nat.le_add_right n m)]⟩
  ⟨q, p.endpoint, p.walk.drop n, p.path.drop n, by rw [Walk.drop_length, p.length]; omega⟩

private theorem q6 {x : V} {n m : ℕ} :
    Function.Injective (q5 (G := G) (x := x) (n := n) (m := m)) := by
  let restore (q : Σ q : Paths G x n, Paths G q.endpoint m) : List V :=
    (q.1.walk.append q.2.walk).support
  have he (p : Paths G x (n + m)) : restore (q5 p) = q0 p := by
    change ((p.walk.take n).append (p.walk.drop n)).support = p.walk.support
    rw [Walk.append_take_drop_eq]
  intro p q h
  apply q1
  rw [← he p, ← he q, h]

private def q7 {x : V} {n : ℕ} (e : G ≃g G) (p : Paths G x n) :
    Paths G (e x) n :=
  ⟨e p.endpoint, p.walk.map e.toHom, p.path.map e.injective, by simpa using p.length⟩

private theorem q8 (e : G ≃g G) (x : V) (n : ℕ) :
    walkCount G (e x) n = walkCount G x n := by
  let back (p : Paths G (e x) n) : Paths G x n := e.symm_apply_apply x ▸ q7 e.symm p
  have hmap (e : G ≃g G) {v : V} (p : Paths G v n) : q0 (q7 e p) = (q0 p).map e := by
    simp [q0, q7, Walk.support_map]
  have hback (p : Paths G (e x) n) : q0 (back p) = (q0 p).map e.symm := by
    unfold back
    have hs {v w : V} (h : v = w) (p : Paths G v n) : q0 (h ▸ p : Paths G w n) = q0 p := by
      subst w
      rfl
    rw [hs, hmap]
  symm
  exact Nat.card_congr
    ⟨q7 e, back, fun p => q1 (by rw [hback, hmap, List.map_map]; simp [Function.comp_def]),
      fun p => q1 (by rw [hmap, hback, List.map_map]; simp [Function.comp_def])⟩

private noncomputable def q9 (G : SimpleGraph V) (s : Finset V) (n : ℕ) : ℕ :=
  s.sup fun x => walkCount G x n

private theorem q10 {s : Finset V}
    (hs : ∀ x : V, ∃ y ∈ s, ∃ e : G ≃g G, e y = x) (x : V) (n : ℕ) :
    walkCount G x n ≤ q9 G s n := by
  obtain ⟨y, hy, e, rfl⟩ := hs x
  rw [q8]
  exact Finset.le_sup (f := fun v : V => walkCount G v n) hy

private theorem q11 [G.LocallyFinite] (x : V) (n m : ℕ) {B : ℕ}
    (hB : ∀ y, walkCount G y m ≤ B) :
    walkCount G x (n + m) ≤ walkCount G x n * B := by
  classical
  letI : Finite (Paths G x n) := q4 n x
  letI : Fintype (Paths G x n) := Fintype.ofFinite _
  letI (p : Paths G x n) : Finite (Paths G p.endpoint m) := q4 m _
  calc
    _ ≤ Nat.card (Σ q : Paths G x n, Paths G q.endpoint m) :=
      Nat.card_le_card_of_injective q5 q6
    _ = ∑ q : Paths G x n, walkCount G q.endpoint m := Nat.card_sigma
    _ ≤ ∑ _ : Paths G x n, B := Finset.sum_le_sum (fun _ _ => hB _)
    _ = _ := by simp [walkCount, Nat.card_eq_fintype_card]

private theorem q12 [G.LocallyFinite] {s : Finset V}
    (hs : ∀ x : V, ∃ y ∈ s, ∃ e : G ≃g G, e y = x) (n m : ℕ) :
    q9 G s (n + m) ≤ q9 G s n * q9 G s m := by
  apply Finset.sup_le
  intro x _
  exact (q11 x n m (fun y => q10 hs y m)).trans
    (Nat.mul_le_mul_right _ (q10 hs x n))

private theorem q13 [G.LocallyFinite] [Infinite V] (hG : G.Connected)
    (x : V) (n : ℕ) : 0 < walkCount G x n := by
  let F : Set V := ⋃ m : Fin (n + 1), Set.range (fun p : Paths G x m => p.endpoint)
  have hF : F.Finite := by
    apply Set.finite_iUnion
    intro m
    letI : Finite (Paths G x m) := q4 _ _
    exact Set.finite_range _
  have hFn : ∃ y, y ∉ F := hF.exists_notMem
  obtain ⟨y, hy⟩ := hFn
  obtain ⟨p, hp⟩ := hG.exists_isPath x y
  have hlen : n ≤ p.length := by
    by_contra! hl
    have hy' : y ∈ F := Set.mem_iUnion.mpr
      ⟨⟨p.length, by omega⟩, ⟨⟨y, p, hp, rfl⟩, rfl⟩⟩
    exact hy hy'
  letI : Nonempty (Paths G x n) :=
    ⟨⟨p.getVert n, p.take n, hp.take n, by rw [Walk.take_length, min_eq_left hlen]⟩⟩
  letI : Finite (Paths G x n) := q4 _ _
  exact Nat.card_pos

private theorem q14 {x z y : V} {p : G.Walk x z} {q : G.Walk z y}
    (hp : p.IsPath) (hq : q.IsPath)
    (h : ∀ v ∈ p.support, v ∈ q.support → v = z) :
    (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append]
  have hq' := (Walk.isPath_def q).mp hq
  rw [← q.cons_tail_support, List.nodup_cons] at hq'
  apply ((Walk.isPath_def p).mp hp).append hq'.2
  intro v hv hw
  have hvz := h v hv (List.mem_of_mem_tail hw)
  exact hq'.1 (hvz ▸ hw)

private abbrev q15 {x y : V} (p : G.Walk x y) (N : ℕ) :=
  Σ i : Fin (p.length + 1), Σ j : Fin (N + 1),
    Paths G x ((i : ℕ) + (j : ℕ)) × Paths G x ((i : ℕ) + (N - (j : ℕ)))

private theorem q16 {x z y : V} (p : G.Walk x z) (q : G.Walk z y) :
    (p.append q).support.drop p.length = q.support := by
  rw [Walk.support_append_eq_support_dropLast_append]
  have h : p.support.dropLast.length = p.length := by simp
  nth_rw 1 [← h]
  exact List.drop_left

private noncomputable def q17 {x y : V} (p : G.Walk x y) (hp : p.IsPath)
    {N : ℕ} (q : Paths G y N) : q15 p N := by
  classical
  have hex : ∃ i, p.getVert i ∈ q.walk.support :=
    ⟨p.length, by simpa using q.walk.start_mem_support⟩
  let i := Nat.find hex
  have hi : i ≤ p.length := Nat.find_min' hex (by simpa using q.walk.start_mem_support)
  have hjoint : p.getVert i ∈ q.walk.support := Nat.find_spec hex
  let j := (q.walk.takeUntil (p.getVert i) hjoint).length
  have hj : j ≤ N := (q.walk.length_takeUntil_le_length hjoint).trans_eq q.length
  let left := (q.walk.takeUntil (p.getVert i) hjoint).reverse
  let right := q.walk.dropUntil (p.getVert i) hjoint
  have hright : right.length = N - j := by
    have hh := congrArg Walk.length (q.walk.take_spec hjoint)
    rw [Walk.length_append, q.length] at hh
    change j + right.length = N at hh
    omega
  have hprefix : ∀ v ∈ (p.take i).support, v ∈ q.walk.support → v = p.getVert i := by
    intro v hv hq
    obtain ⟨k, hk, hki⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    rw [Walk.take_length, min_eq_left hi] at hki
    rw [Walk.take_getVert, min_eq_right hki] at hk
    have hik : i ≤ k := Nat.find_min' hex (hk.symm ▸ hq)
    exact hk.symm.trans (congrArg p.getVert (hki.antisymm hik))
  refine ⟨⟨i, by omega⟩, ⟨j, by omega⟩,
    ⟨y, (p.take i).append left, q14 (hp.take i) ?_ ?_, ?_⟩,
    ⟨q.endpoint, (p.take i).append right, q14 (hp.take i) ?_ ?_, ?_⟩⟩
  · exact (Walk.isPath_reverse_iff _).2 (q.path.takeUntil hjoint)
  · intro v hv hleft
    apply hprefix v hv
    apply q.walk.support_takeUntil_subset_support hjoint
    simpa only [left, Walk.support_reverse, List.mem_reverse] using hleft
  · simp [left, Walk.take_length, min_eq_left hi, j]
  · exact q.path.dropUntil hjoint
  · intro v hv hright
    exact hprefix v hv (q.walk.support_dropUntil_subset_support hjoint hright)
  · simp [Walk.take_length, min_eq_left hi, hright]

private theorem q18 {x y : V} (p : G.Walk x y) (hp : p.IsPath)
    (N : ℕ) : Function.Injective (q17 p hp (N := N)) := by
  classical
  let restore (r : q15 p N) : List V :=
    ((q0 r.2.2.1).drop r.1).reverse ++ ((q0 r.2.2.2).drop r.1).tail
  have h (q : Paths G y N) : restore (q17 p hp q) = q0 q := by
    have hex : ∃ i, p.getVert i ∈ q.walk.support :=
      ⟨p.length, by simpa using q.walk.start_mem_support⟩
    let i := Nat.find hex
    have hi : i ≤ p.length := Nat.find_min' hex (by simpa using q.walk.start_mem_support)
    have hjoint : p.getVert i ∈ q.walk.support := Nat.find_spec hex
    have hlen : (p.take i).length = i := by rw [Walk.take_length, min_eq_left hi]
    change (((p.take i).append (q.walk.takeUntil _ hjoint).reverse).support.drop i).reverse ++
      (((p.take i).append (q.walk.dropUntil _ hjoint)).support.drop i).tail = q.walk.support
    have hL := q16 (p.take i) (q.walk.takeUntil (p.getVert i) hjoint).reverse
    have hR := q16 (p.take i) (q.walk.dropUntil (p.getVert i) hjoint)
    rw [hlen] at hL hR
    rw [hL, hR, Walk.support_reverse, List.reverse_reverse, ← Walk.support_append, Walk.take_spec]
  intro q r hqr
  apply q1
  rw [← h q, ← h r, hqr]

private theorem q19 [G.LocallyFinite] {s : Finset V}
    (hs : ∀ x : V, ∃ y ∈ s, ∃ e : G ≃g G, e y = x)
    {A C : ℝ} (hA : 1 ≤ A) (hC : 1 ≤ C)
    (hM : ∀ k, (q9 G s k : ℝ) ≤ C * A ^ k)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) (n : ℕ) :
    (walkCount G y (2 * n) : ℝ) ≤ (p.length + 1 : ℕ) * (2 * n + 1 : ℕ) *
      (C ^ 2 * A ^ (n + 2 * p.length) * (walkCount G x n : ℝ)) := by
  classical
  letI (k : ℕ) : Finite (Paths G x k) := q4 _ _
  have hcap (k : ℕ) : (walkCount G x k : ℝ) ≤ C * A ^ k :=
    (Nat.cast_le.mpr (q10 hs x k)).trans (hM _)
  have hsplit (k : ℕ) (hk : n ≤ k) :
      (walkCount G x k : ℝ) ≤ (walkCount G x n : ℝ) * (C * A ^ (k - n)) := by
    have hS := q11 x n (k - n) (fun y => q10 hs y (k - n))
    rw [Nat.add_sub_of_le hk] at hS
    calc
      _ ≤ (walkCount G x n : ℝ) * q9 G s (k - n) := by exact_mod_cast hS
      _ ≤ _ := by gcongr; exact hM _
  have hprod (i : Fin (p.length + 1)) (j : Fin (2 * n + 1)) :
      (walkCount G x ((i : ℕ) + (j : ℕ)) : ℝ) * walkCount G x ((i : ℕ) + (2 * n - (j : ℕ))) ≤
        C ^ 2 * A ^ (n + 2 * p.length) * (walkCount G x n : ℝ) := by
    let k := (i : ℕ) + (j : ℕ)
    let l := (i : ℕ) + (2 * n - (j : ℕ))
    have hkl : k + l = 2 * n + 2 * (i : ℕ) := by
      have hj := j.isLt
      dsimp [k, l]
      omega
    have hpow : A ^ (n + 2 * (i : ℕ)) ≤ A ^ (n + 2 * p.length) :=
      pow_le_pow_right₀ hA (by have := i.isLt; omega)
    have hb (u v : ℕ) (he : u + v = k + l) (hu : n ≤ u) :
        (walkCount G x u : ℝ) * walkCount G x v ≤
          C ^ 2 * A ^ (n + 2 * p.length) * (walkCount G x n : ℝ) := calc
      _ ≤ ((walkCount G x n : ℝ) * (C * A ^ (u - n))) * (C * A ^ v) :=
        mul_le_mul (hsplit u hu) (hcap v) (by positivity) (by positivity)
      _ = C ^ 2 * A ^ (n + 2 * (i : ℕ)) * (walkCount G x n : ℝ) := by
        have hexp : u - n + v = n + 2 * (i : ℕ) := by omega
        rw [← hexp, pow_add]
        ring
      _ ≤ _ := by gcongr
    change (walkCount G x k : ℝ) * (walkCount G x l : ℝ) ≤ _
    by_cases hk : n ≤ k
    · exact hb k l rfl hk
    · rw [mul_comm]
      exact hb l k (Nat.add_comm _ _) (by omega)
  calc
    _ ≤ (Nat.card (q15 p (2 * n)) : ℝ) := by
      exact_mod_cast Nat.card_le_card_of_injective (q17 p hp)
        (q18 p hp (2 * n))
    _ = ∑ i : Fin (p.length + 1), ∑ j : Fin (2 * n + 1),
        (walkCount G x ((i : ℕ) + (j : ℕ)) : ℝ) *
          walkCount G x ((i : ℕ) + (2 * n - (j : ℕ))) := by
      simp [q15, Nat.card_sigma, Nat.card_prod, walkCount]
    _ ≤ ∑ _ : Fin (p.length + 1), ∑ _ : Fin (2 * n + 1),
        C ^ 2 * A ^ (n + 2 * p.length) * (walkCount G x n : ℝ) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hprod i j))
    _ = _ := by simp [mul_assoc]

private theorem q20 {M : ℕ → ℕ} {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε)
    (hpos : ∀ n, 0 < M n)
    (hT : Tendsto (fun n : ℕ => Real.log (M n) / n) atTop (𝓝 a)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n, (M n : ℝ) ≤ C * Real.exp (a + ε) ^ n := by
  classical
  obtain ⟨T, hT'⟩ := eventually_atTop.mp (hT.eventually_lt_const (lt_add_of_pos_right _ hε))
  let N := T + 1
  let C : ℝ := 1 + ∑ i ∈ Finset.range N, (M i : ℝ)
  have hC : 1 ≤ C := by
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
  refine ⟨C, hC, fun n => ?_⟩
  by_cases hn : N ≤ n
  · have hnpos : 0 < n := (Nat.zero_lt_succ T).trans_le hn
    have hlog := (div_lt_iff₀ (Nat.cast_pos.mpr hnpos : 0 < (n : ℝ))).mp
      (hT' n ((Nat.le_succ T).trans hn))
    have hmain : (M n : ℝ) ≤ Real.exp (a + ε) ^ n := by
      rw [← Real.exp_nat_mul, mul_comm (n : ℝ)]
      exact ((Real.log_le_iff_le_exp (Nat.cast_pos.mpr (hpos n))).mp hlog.le)
    exact hmain.trans (le_mul_of_one_le_left (by positivity) hC)
  · have hsum : (M n : ℝ) ≤ ∑ i ∈ Finset.range N, (M i : ℝ) :=
      Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr (lt_of_not_ge hn))
    have hC' : (M n : ℝ) ≤ C := hsum.trans (by dsimp [C]; linarith)
    have hpow : 1 ≤ Real.exp (a + ε) ^ n :=
      one_le_pow₀ (Real.one_le_exp_iff.mpr (by linarith))
    exact hC'.trans (le_mul_of_one_le_right (zero_le_one.trans hC) hpow)

private theorem q21 (K : ℝ) :
    Tendsto (fun n : ℕ => (Real.log K + Real.log 3 + Real.log n) / (n : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (Real.log K + Real.log 3) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => Real.log n / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [pow_one, one_mul, add_zero, Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        tendsto_natCast_atTop_atTop
  simpa only [← add_div, add_zero] using h1.add h2

private theorem q22 [G.LocallyFinite] [Infinite V] (hG : G.Connected)
    (s : Finset V) (hs : ∀ x : V, ∃ y ∈ s, ∃ e : G ≃g G, e y = x) :
    ∃ a : ℝ, ∀ x : V, Tendsto (fun n : ℕ => Real.log (walkCount G x n) / n) atTop (𝓝 a) := by
  classical
  let M := q9 G s
  have hpos (n : ℕ) : 0 < M n := by
    obtain ⟨x⟩ := hG.nonempty
    exact (q13 hG x n).trans_le (q10 hs x n)
  have hposR (n : ℕ) : 0 < (M n : ℝ) := Nat.cast_pos.mpr (hpos n)
  let u : ℕ → ℝ := fun n => Real.log (M n)
  have hadd : Subadditive u := by
    intro n m
    rw [← Real.log_mul (hposR n).ne' (hposR m).ne']
    apply Real.log_le_log (hposR _)
    exact_mod_cast q12 hs n m
  have hnonneg (n : ℕ) : 0 ≤ u n / (n : ℝ) := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (hpos n))
  have hbelow : BddBelow (Set.range (fun n => u n / (n : ℝ))) := ⟨0, by
    rintro _ ⟨n, rfl⟩
    exact hnonneg n⟩
  let a := hadd.lim
  have hU : Tendsto (fun n => u n / (n : ℝ)) atTop (𝓝 a) := hadd.tendsto_lim hbelow
  have ha : 0 ≤ a := ge_of_tendsto hU (Filter.Eventually.of_forall hnonneg)
  refine ⟨a, fun x => ?_⟩
  have hxpos (n : ℕ) : 0 < (walkCount G x n : ℝ) := Nat.cast_pos.mpr (q13 hG x n)
  apply tendsto_order.2
  constructor
  · intro b hb
    let ε := (a - b) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨C, hC, hM⟩ := q20 ha hε hpos hU
    let A := Real.exp (a + ε)
    have hA : 1 ≤ A := Real.one_le_exp_iff.mpr (add_nonneg ha hε.le)
    let path (y : V) := (hG.exists_isPath x y).choose
    have hpath (y : V) : (path y).IsPath := (hG.exists_isPath x y).choose_spec
    let K : ℝ := 1 + ∑ y ∈ s, ((path y).length + 1 : ℕ) * (C ^ 2 * A ^ (2 * (path y).length))
    have hK : 0 < K := by
      exact zero_lt_one.trans_le (le_add_of_nonneg_right
        (Finset.sum_nonneg (fun _ _ => by positivity)))
    have hbound (n : ℕ) : (M (2 * n) : ℝ) ≤ K * (2 * (n : ℝ) + 1) * A ^ n *
        (walkCount G x n : ℝ) := by
      change (↑(s.sup fun y => walkCount G y (2 * n)) : ℝ) ≤ _
      have hsne : s.Nonempty := by
        obtain ⟨y, hy, _, _⟩ := hs x
        exact ⟨y, hy⟩
      obtain ⟨y, hy, heq⟩ := Finset.exists_mem_eq_sup s hsne
        (fun y => walkCount G y (2 * n))
      rw [heq]
      let term (y : V) : ℝ := ((path y).length + 1 : ℕ) * (C ^ 2 * A ^ (2 * (path y).length))
      have hterm : term y ≤ ∑ v ∈ s, term v :=
        Finset.single_le_sum (fun v _ => show 0 ≤ term v by dsimp [term]; positivity) hy
      have hk : term y ≤ K := hterm.trans (by change _ ≤ 1 + ∑ v ∈ s, term v; linarith)
      refine (q19 hs hA hC hM (path y) (hpath y) n).trans ?_
      push_cast
      rw [pow_add]
      calc
        _ = ((((path y).length + 1 : ℕ) : ℝ) * (C ^ 2 * A ^ (2 * (path y).length))) *
            (2 * (n : ℝ) + 1) * A ^ n * (walkCount G x n : ℝ) := by push_cast; ring
        _ ≤ _ := by gcongr
    have hError := (q21 K).eventually_lt_const (sub_pos.mpr (show b < a - ε by
      dsimp [ε]
      linarith))
    filter_upwards [eventually_gt_atTop (0 : ℕ), hError] with n hn herr
    have hnreal : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have h2n : (2 * n : ℕ) ≠ 0 := by omega
    have hlow : a * (2 * (n : ℝ)) ≤ Real.log (M (2 * n)) := by
      have hh := (le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h2n) :
        0 < ((2 * n : ℕ) : ℝ))).mp (hadd.lim_le_div hbelow h2n)
      simpa only [a, u, Nat.cast_mul, Nat.cast_ofNat] using hh
    have hh := hlow.trans (Real.log_le_log (hposR _) (hbound n))
    rw [Real.log_mul (by positivity) (hxpos n).ne', Real.log_mul (by positivity) (by positivity),
      Real.log_mul hK.ne' (by positivity), Real.log_pow, show Real.log A = a + ε by exact Real.log_exp _] at hh
    have hlog : Real.log (2 * (n : ℝ) + 1) ≤ Real.log 3 + Real.log (n : ℝ) := by
      rw [← Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hnreal.ne']
      apply Real.log_le_log (by positivity)
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt hn
      linarith
    apply (lt_div_iff₀ hnreal).mpr
    have herr' := (div_lt_iff₀ hnreal).mp herr
    linarith only [hh, hlog, herr']
  · intro b hb
    filter_upwards [hU.eventually_lt_const hb] with n hn
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) hn
    exact Real.log_le_log (hxpos n) (Nat.cast_le.mpr (q10 hs x n))

end OMA.X_mo_158334

open OMA.S_mo_158334 OMA.X_mo_158334 in
theorem OMA.solution : type_of% @OMA.S_mo_158334.main := by
  intro V _ G _ hG hs
  obtain ⟨s, hs⟩ := hs
  obtain ⟨a, ha⟩ := q22 hG s hs
  refine ⟨Real.exp a, fun x => ?_⟩
  apply (Real.continuous_exp.continuousAt.tendsto.comp (ha x)).congr'
  exact Filter.Eventually.of_forall fun n => by
    have hp : 0 < (walkCount G x n : ℝ) := Nat.cast_pos.mpr (q13 hG x n)
    change Real.exp (Real.log (walkCount G x n) / n) = (walkCount G x n : ℝ) ^ (n : ℝ)⁻¹
    rw [Real.rpow_def_of_pos hp, div_eq_mul_inv]
