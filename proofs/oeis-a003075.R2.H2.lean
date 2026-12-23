import OMAReductions.R_oeis_a003075_R2

/-!
# Upper bounds on minimal sorting network sizes for 13–16 inputs

We prove `minSize 13 ≤ 45`, `minSize 14 ≤ 51`, `minSize 15 ≤ 56`, and `minSize 16 ≤ 60`
by exhibiting explicit comparator networks of sizes 45, 51, 56, and 60 (Green 1969,
Van Voorhis 1971, Juillé 1995, and Bert Dobbelaere's SorterHunter tables).

Correctness follows from the Zero-One Principle: threshold maps `fun x => decide (t ≤ x)`
commute with `comparator` and `run`, reducing general `Fin n → ℕ` inputs to Boolean vectors
represented in a flat 16-bit record `B16`. Factoring the first two parallel layers into
disjoint 2–4-wire components reduces the `2^n` Boolean inputs to 540, 648, 1080, and 1296
reachable states respectively, and compiling each of the remaining 8 parallel layers to direct
`B16` field operations lets the Lean kernel verify every tail state via `decide +kernel`.
-/

namespace OMA.P_oeis_a003075_R2_H2

open OMA.S_oeis_a003075

private def compB {n : ℕ} (c : Fin n × Fin n) (b : Fin n → Bool) : Fin n → Bool :=
  fun k => if k = c.1 then (b c.1 && b c.2)
    else if k = c.2 then (b c.1 || b c.2) else b k

private def runB {n : ℕ} (L : List (Fin n × Fin n)) (b : Fin n → Bool) : Fin n → Bool :=
  L.foldl (fun w c => compB c w) b

private lemma thresh_comp {n : ℕ} (t : ℕ) (c : Fin n × Fin n) (v : Fin n → ℕ) :
    (fun k => decide (t ≤ comparator c v k)) = compB c (fun k => decide (t ≤ v k)) := by
  funext k
  simp only [comparator, compB]
  split_ifs
  · by_cases h1 : t ≤ v c.1 <;> by_cases h2 : t ≤ v c.2 <;> simp [h1, h2]
  · by_cases h1 : t ≤ v c.1 <;> by_cases h2 : t ≤ v c.2 <;> simp [h1, h2]
  · rfl

private lemma thresh_run {n : ℕ} (t : ℕ) (L : List (Fin n × Fin n)) (v : Fin n → ℕ) :
    (fun k => decide (t ≤ run L v k)) = runB L (fun k => decide (t ≤ v k)) := by
  induction L generalizing v with
  | nil => rfl
  | cons c L ih =>
    change (fun k => decide (t ≤ run L (comparator c v) k)) =
      runB L (compB c (fun k => decide (t ≤ v k)))
    rw [ih (comparator c v), thresh_comp]

private lemma monotone_of_bool {n : ℕ} (L : List (Fin n × Fin n))
    (hB : ∀ b : Fin n → Bool, Monotone (runB L b)) :
    ∀ v : Fin n → ℕ, Monotone (run L v) := by
  intro v i j hij
  have hm := hB (fun k => decide (run L v i ≤ v k)) hij
  have ht := thresh_run (run L v i) L v
  have hi : runB L (fun k => decide (run L v i ≤ v k)) i = true := by
    rw [← congrFun ht i]; exact decide_eq_true le_rfl
  rw [hi] at hm
  have hj : runB L (fun k => decide (run L v i ≤ v k)) j = true := by
    cases h : runB L (fun k => decide (run L v i ≤ v k)) j
    · rw [h] at hm; exact absurd hm (by decide)
    · rfl
  rw [← congrFun ht j] at hj
  exact of_decide_eq_true hj

private structure B16 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool
  b8 : Bool
  b9 : Bool
  b10 : Bool
  b11 : Bool
  b12 : Bool
  b13 : Bool
  b14 : Bool
  b15 : Bool

private def get16 (v : B16) (i : Fin 16) : Bool :=
  match i.val with
  | 0 => v.b0
  | 1 => v.b1
  | 2 => v.b2
  | 3 => v.b3
  | 4 => v.b4
  | 5 => v.b5
  | 6 => v.b6
  | 7 => v.b7
  | 8 => v.b8
  | 9 => v.b9
  | 10 => v.b10
  | 11 => v.b11
  | 12 => v.b12
  | 13 => v.b13
  | 14 => v.b14
  | _ => v.b15

private def set16 (v : B16) (i : Fin 16) (x : Bool) : B16 :=
  match i.val with
  | 0 => { v with b0 := x }
  | 1 => { v with b1 := x }
  | 2 => { v with b2 := x }
  | 3 => { v with b3 := x }
  | 4 => { v with b4 := x }
  | 5 => { v with b5 := x }
  | 6 => { v with b6 := x }
  | 7 => { v with b7 := x }
  | 8 => { v with b8 := x }
  | 9 => { v with b9 := x }
  | 10 => { v with b10 := x }
  | 11 => { v with b11 := x }
  | 12 => { v with b12 := x }
  | 13 => { v with b13 := x }
  | 14 => { v with b14 := x }
  | _ => { v with b15 := x }

private def cmp16 (v : B16) (c : Fin 16 × Fin 16) : B16 :=
  let x := get16 v c.1
  let y := get16 v c.2
  set16 (set16 v c.1 (x && y)) c.2 (x || y)

private def run16 (L : List (Fin 16 × Fin 16)) (v : B16) : B16 :=
  L.foldl cmp16 v

private lemma run16_append (L1 L2 : List (Fin 16 × Fin 16)) (v : B16) :
    run16 (L1 ++ L2) v = run16 L2 (run16 L1 v) :=
  List.foldl_append

private lemma get16_set16 (v : B16) (i j : Fin 16) (x : Bool) :
    get16 (set16 v i x) j = if j = i then x else get16 v j := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma get16_cmp16 {n : ℕ} (hn : n ≤ 16) (v : B16) (c : Fin n × Fin n) (hne : c.1 ≠ c.2) :
    (fun k : Fin n => get16 (cmp16 v (Fin.castLE hn c.1, Fin.castLE hn c.2)) (Fin.castLE hn k)) =
      compB c (fun k : Fin n => get16 v (Fin.castLE hn k)) := by
  funext k
  simp only [cmp16, compB, get16_set16]
  by_cases h1 : k = c.1
  · subst h1
    simp [hne]
  · by_cases h2 : k = c.2
    · subst h2; simp [h1]
    · have h1' : Fin.castLE hn k ≠ Fin.castLE hn c.1 := fun h => h1 (Fin.castLE_injective hn h)
      have h2' : Fin.castLE hn k ≠ Fin.castLE hn c.2 := fun h => h2 (Fin.castLE_injective hn h)
      simp [h1, h2, h1', h2']

private lemma get16_run16 {n : ℕ} (hn : n ≤ 16) (L : List (Fin n × Fin n))
    (hvalid : ∀ c ∈ L, c.1 < c.2) (v : B16) :
    (fun k : Fin n => get16 (run16 (L.map fun c => (Fin.castLE hn c.1, Fin.castLE hn c.2)) v)
      (Fin.castLE hn k)) =
      runB L (fun k : Fin n => get16 v (Fin.castLE hn k)) := by
  induction L generalizing v with
  | nil => rfl
  | cons c L ih =>
    change (fun k : Fin n =>
      get16 (run16 (L.map fun x => (Fin.castLE hn x.1, Fin.castLE hn x.2))
        (cmp16 v (Fin.castLE hn c.1, Fin.castLE hn c.2))) (Fin.castLE hn k)) =
      runB L (compB c (fun k : Fin n => get16 v (Fin.castLE hn k)))
    have hc : c.1 < c.2 := hvalid c (by simp)
    have hL : ∀ x ∈ L, x.1 < x.2 := fun x hx => hvalid x (by simp [hx])
    rw [ih hL (cmp16 v (Fin.castLE hn c.1, Fin.castLE hn c.2)), get16_cmp16 hn v c (ne_of_lt hc)]

private def ofFn {n : ℕ} (b : Fin n → Bool) : B16 where
  b0 := if h : 0 < n then b ⟨0, h⟩ else false
  b1 := if h : 1 < n then b ⟨1, h⟩ else false
  b2 := if h : 2 < n then b ⟨2, h⟩ else false
  b3 := if h : 3 < n then b ⟨3, h⟩ else false
  b4 := if h : 4 < n then b ⟨4, h⟩ else false
  b5 := if h : 5 < n then b ⟨5, h⟩ else false
  b6 := if h : 6 < n then b ⟨6, h⟩ else false
  b7 := if h : 7 < n then b ⟨7, h⟩ else false
  b8 := if h : 8 < n then b ⟨8, h⟩ else false
  b9 := if h : 9 < n then b ⟨9, h⟩ else false
  b10 := if h : 10 < n then b ⟨10, h⟩ else false
  b11 := if h : 11 < n then b ⟨11, h⟩ else false
  b12 := if h : 12 < n then b ⟨12, h⟩ else false
  b13 := if h : 13 < n then b ⟨13, h⟩ else false
  b14 := if h : 14 < n then b ⟨14, h⟩ else false
  b15 := if h : 15 < n then b ⟨15, h⟩ else false

private lemma get16_ofFn {n : ℕ} (hn : n ≤ 16) (b : Fin n → Bool) (k : Fin n) :
    get16 (ofFn b) (Fin.castLE hn k) = b k := by
  rcases k with ⟨k, hk⟩
  have h16 : k < 16 := lt_of_lt_of_le hk hn
  interval_cases k <;> simp [get16, ofFn, hk]

private lemma monotone_of_adj {n : ℕ} (hn : n ≤ 16) (v : B16)
    (hadj : ∀ i : ℕ, (hi : i + 1 < n) →
      (!get16 v ⟨i, by omega⟩ || get16 v ⟨i + 1, by omega⟩) = true) :
    Monotone (fun k : Fin n => get16 v (Fin.castLE hn k)) := by
  have hstep : ∀ i : ℕ, (hi : i + 1 < n) →
      get16 v ⟨i, by omega⟩ ≤ get16 v ⟨i + 1, by omega⟩ := by
    intro i hi
    have h := hadj i hi
    cases h1 : get16 v ⟨i, by omega⟩ <;> cases h2 : get16 v ⟨i + 1, by omega⟩ <;> simp_all
  intro a b hab
  rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
  change a ≤ b at hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    exact le_trans (ih (by omega) (by omega)) (hstep (a + d) (by omega))

private def all3 (f : Fin 3 → Bool) : Bool := f 0 && f 1 && f 2
private def all5 (f : Fin 5 → Bool) : Bool := f 0 && f 1 && f 2 && f 3 && f 4
private def all6 (f : Fin 6 → Bool) : Bool := f 0 && f 1 && f 2 && f 3 && f 4 && f 5

private lemma all3_spec {f : Fin 3 → Bool} (h : all3 f = true) (i : Fin 3) : f i = true := by
  fin_cases i <;> simp_all [all3]
private lemma all5_spec {f : Fin 5 → Bool} (h : all5 f = true) (i : Fin 5) : f i = true := by
  fin_cases i <;> simp_all [all5]
private lemma all6_spec {f : Fin 6 → Bool} (h : all6 f = true) (i : Fin 6) : f i = true := by
  fin_cases i <;> simp_all [all6]

-- Network for n = 13 (45 comparators)
private def net13 : List (Fin 13 × Fin 13) := [(0, 12), (1, 10), (2, 9), (3, 7), (5, 11), (6, 8), (1, 6), (2, 3), (4, 11), (7, 9), (8, 10), (0, 4), (1, 2), (3, 6), (7, 8), (9, 10), (11, 12), (4, 6), (5, 9), (8, 11), (10, 12), (0, 5), (3, 8), (4, 7), (6, 11), (9, 10), (0, 1), (2, 5), (6, 9), (7, 8), (10, 11), (1, 3), (2, 4), (5, 6), (9, 10), (1, 2), (3, 4), (5, 7), (6, 8), (2, 3), (4, 5), (6, 7), (8, 9), (3, 4), (5, 6)]
private def pref13_16 : List (Fin 16 × Fin 16) := [(0, 12), (1, 10), (2, 9), (3, 7), (5, 11), (6, 8), (1, 6), (2, 3), (4, 11), (7, 9), (8, 10)]
private def lay13_0_list : List (Fin 16 × Fin 16) := [(0, 4), (1, 2), (3, 6), (7, 8), (9, 10), (11, 12)]
private def lay13_0 (v : B16) : B16 := ⟨(v.b0 && v.b4), (v.b1 && v.b2), (v.b1 || v.b2), (v.b3 && v.b6), (v.b0 || v.b4), v.b5, (v.b3 || v.b6), (v.b7 && v.b8), (v.b7 || v.b8), (v.b9 && v.b10), (v.b9 || v.b10), (v.b11 && v.b12), (v.b11 || v.b12), v.b13, v.b14, v.b15⟩
private lemma run16_lay13_0 (v : B16) : run16 lay13_0_list v = lay13_0 v := by cases v; rfl
private def lay13_1_list : List (Fin 16 × Fin 16) := [(4, 6), (5, 9), (8, 11), (10, 12)]
private def lay13_1 (v : B16) : B16 := ⟨v.b0, v.b1, v.b2, v.b3, (v.b4 && v.b6), (v.b5 && v.b9), (v.b4 || v.b6), v.b7, (v.b8 && v.b11), (v.b5 || v.b9), (v.b10 && v.b12), (v.b8 || v.b11), (v.b10 || v.b12), v.b13, v.b14, v.b15⟩
private lemma run16_lay13_1 (v : B16) : run16 lay13_1_list v = lay13_1 v := by cases v; rfl
private def lay13_2_list : List (Fin 16 × Fin 16) := [(0, 5), (3, 8), (4, 7), (6, 11), (9, 10)]
private def lay13_2 (v : B16) : B16 := ⟨(v.b0 && v.b5), v.b1, v.b2, (v.b3 && v.b8), (v.b4 && v.b7), (v.b0 || v.b5), (v.b6 && v.b11), (v.b4 || v.b7), (v.b3 || v.b8), (v.b9 && v.b10), (v.b9 || v.b10), (v.b6 || v.b11), v.b12, v.b13, v.b14, v.b15⟩
private lemma run16_lay13_2 (v : B16) : run16 lay13_2_list v = lay13_2 v := by cases v; rfl
private def lay13_3_list : List (Fin 16 × Fin 16) := [(0, 1), (2, 5), (6, 9), (7, 8), (10, 11)]
private def lay13_3 (v : B16) : B16 := ⟨(v.b0 && v.b1), (v.b0 || v.b1), (v.b2 && v.b5), v.b3, v.b4, (v.b2 || v.b5), (v.b6 && v.b9), (v.b7 && v.b8), (v.b7 || v.b8), (v.b6 || v.b9), (v.b10 && v.b11), (v.b10 || v.b11), v.b12, v.b13, v.b14, v.b15⟩
private lemma run16_lay13_3 (v : B16) : run16 lay13_3_list v = lay13_3 v := by cases v; rfl
private def lay13_4_list : List (Fin 16 × Fin 16) := [(1, 3), (2, 4), (5, 6), (9, 10)]
private def lay13_4 (v : B16) : B16 := ⟨v.b0, (v.b1 && v.b3), (v.b2 && v.b4), (v.b1 || v.b3), (v.b2 || v.b4), (v.b5 && v.b6), (v.b5 || v.b6), v.b7, v.b8, (v.b9 && v.b10), (v.b9 || v.b10), v.b11, v.b12, v.b13, v.b14, v.b15⟩
private lemma run16_lay13_4 (v : B16) : run16 lay13_4_list v = lay13_4 v := by cases v; rfl
private def lay13_5_list : List (Fin 16 × Fin 16) := [(1, 2), (3, 4), (5, 7), (6, 8)]
private def lay13_5 (v : B16) : B16 := ⟨v.b0, (v.b1 && v.b2), (v.b1 || v.b2), (v.b3 && v.b4), (v.b3 || v.b4), (v.b5 && v.b7), (v.b6 && v.b8), (v.b5 || v.b7), (v.b6 || v.b8), v.b9, v.b10, v.b11, v.b12, v.b13, v.b14, v.b15⟩
private lemma run16_lay13_5 (v : B16) : run16 lay13_5_list v = lay13_5 v := by cases v; rfl
private def lay13_6_list : List (Fin 16 × Fin 16) := [(2, 3), (4, 5), (6, 7), (8, 9)]
private def lay13_6 (v : B16) : B16 := ⟨v.b0, v.b1, (v.b2 && v.b3), (v.b2 || v.b3), (v.b4 && v.b5), (v.b4 || v.b5), (v.b6 && v.b7), (v.b6 || v.b7), (v.b8 && v.b9), (v.b8 || v.b9), v.b10, v.b11, v.b12, v.b13, v.b14, v.b15⟩
private lemma run16_lay13_6 (v : B16) : run16 lay13_6_list v = lay13_6 v := by cases v; rfl
private def lay13_7_list : List (Fin 16 × Fin 16) := [(3, 4), (5, 6)]
private def lay13_7 (v : B16) : B16 := ⟨v.b0, v.b1, v.b2, (v.b3 && v.b4), (v.b3 || v.b4), (v.b5 && v.b6), (v.b5 || v.b6), v.b7, v.b8, v.b9, v.b10, v.b11, v.b12, v.b13, v.b14, v.b15⟩
private lemma run16_lay13_7 (v : B16) : run16 lay13_7_list v = lay13_7 v := by cases v; rfl
private def runSuff13 (v : B16) : B16 := lay13_7 (lay13_6 (lay13_5 (lay13_4 (lay13_3 (lay13_2 (lay13_1 (lay13_0 (v))))))))
private lemma run16_suff13 (v : B16) : run16 (lay13_0_list ++ lay13_1_list ++ lay13_2_list ++ lay13_3_list ++ lay13_4_list ++ lay13_5_list ++ lay13_6_list ++ lay13_7_list) v = runSuff13 v := by
  simp only [run16_append, run16_lay13_0, run16_lay13_1, run16_lay13_2, run16_lay13_3, run16_lay13_4, run16_lay13_5, run16_lay13_6, run16_lay13_7, runSuff13]
private def sorted13 (v : B16) : Bool :=
  (!v.b0 || v.b1) && (!v.b1 || v.b2) && (!v.b2 || v.b3) && (!v.b3 || v.b4) && (!v.b4 || v.b5) && (!v.b5 || v.b6) && (!v.b6 || v.b7) && (!v.b7 || v.b8) && (!v.b8 || v.b9) && (!v.b9 || v.b10) && (!v.b10 || v.b11) && (!v.b11 || v.b12)
private lemma monotone_of_sorted13 (v : B16) (h : sorted13 v = true) :
    Monotone (fun k : Fin 13 => get16 v (Fin.castLE (by decide : 13 ≤ 16) k)) := by
  apply monotone_of_adj (by decide : 13 ≤ 16)
  intro i hi
  have hi' : i < 12 := by omega
  interval_cases i <;> simp_all [sorted13, get16]
private def c13_0 (x0 x1 : Bool) : Bool × Bool :=
  let a0 := x0 && x1
  let b0 := x0 || x1
  (a0, b0)
private def t13_0 : Fin 3 → Bool × Bool
  | ⟨0, _⟩ => (false, false)
  | ⟨1, _⟩ => (false, true)
  | _ => (true, true)
private lemma c13_0_mem : ∀ x0 x1 : Bool, ∃ i : Fin 3, c13_0 x0 x1 = t13_0 i := by decide
private def c13_1 (x0 x1 x2 x3 : Bool) : Bool × Bool × Bool × Bool :=
  let a0 := x0 && x3
  let b0 := x0 || x3
  let a1 := x1 && x2
  let b1 := x1 || x2
  let a2 := a0 && a1
  let b2 := a0 || a1
  let a3 := b1 && b0
  let b3 := b1 || b0
  (a2, b2, a3, b3)
private def t13_1 : Fin 6 → Bool × Bool × Bool × Bool
  | ⟨0, _⟩ => (false, false, false, false)
  | ⟨1, _⟩ => (false, false, false, true)
  | ⟨2, _⟩ => (false, false, true, true)
  | ⟨3, _⟩ => (false, true, false, true)
  | ⟨4, _⟩ => (false, true, true, true)
  | _ => (true, true, true, true)
private lemma c13_1_mem : ∀ x0 x1 x2 x3 : Bool, ∃ i : Fin 6, c13_1 x0 x1 x2 x3 = t13_1 i := by decide
private def c13_2 (x0 x1 x2 x3 : Bool) : Bool × Bool × Bool × Bool :=
  let a0 := x0 && x3
  let b0 := x0 || x3
  let a1 := x1 && x2
  let b1 := x1 || x2
  let a2 := a0 && a1
  let b2 := a0 || a1
  let a3 := b1 && b0
  let b3 := b1 || b0
  (a2, b2, a3, b3)
private def t13_2 : Fin 6 → Bool × Bool × Bool × Bool
  | ⟨0, _⟩ => (false, false, false, false)
  | ⟨1, _⟩ => (false, false, false, true)
  | ⟨2, _⟩ => (false, false, true, true)
  | ⟨3, _⟩ => (false, true, false, true)
  | ⟨4, _⟩ => (false, true, true, true)
  | _ => (true, true, true, true)
private lemma c13_2_mem : ∀ x0 x1 x2 x3 : Bool, ∃ i : Fin 6, c13_2 x0 x1 x2 x3 = t13_2 i := by decide
private def c13_3 (x0 x1 x2 : Bool) : Bool × Bool × Bool :=
  let a0 := x1 && x2
  let b0 := x1 || x2
  let a1 := x0 && b0
  let b1 := x0 || b0
  (a1, a0, b1)
private def t13_3 : Fin 5 → Bool × Bool × Bool
  | ⟨0, _⟩ => (false, false, false)
  | ⟨1, _⟩ => (false, false, true)
  | ⟨2, _⟩ => (false, true, true)
  | ⟨3, _⟩ => (true, false, true)
  | _ => (true, true, true)
private lemma c13_3_mem : ∀ x0 x1 x2 : Bool, ∃ i : Fin 5, c13_3 x0 x1 x2 = t13_3 i := by decide
private def mk13 (i0 : Fin 3) (i1 : Fin 6) (i2 : Fin 6) (i3 : Fin 5) : B16 :=
  let (w0, w12) := t13_0 i0
  let (w1, w6, w8, w10) := t13_1 i1
  let (w2, w3, w7, w9) := t13_2 i2
  let (w4, w5, w11) := t13_3 i3
  ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, false, false, false⟩
private lemma pref13_eq (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : Bool) :
    run16 pref13_16 ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, false, false, false⟩ =
      let (w0, w12) := c13_0 x0 x12
      let (w1, w6, w8, w10) := c13_1 x1 x6 x8 x10
      let (w2, w3, w7, w9) := c13_2 x2 x3 x7 x9
      let (w4, w5, w11) := c13_3 x4 x5 x11
      ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, false, false, false⟩ := rfl
private lemma check13_bool : all3 (fun i0 => all6 (fun i1 => all6 (fun i2 => all5 (fun i3 => sorted13 (runSuff13 (mk13 i0 i1 i2 i3)))))) = true := by decide +kernel
private lemma bound_13 : minSize 13 ≤ 45 := by
  have hvalid : ∀ c ∈ net13, c.1 < c.2 := by decide +kernel
  apply Nat.sInf_le
  refine ⟨net13, ⟨hvalid, monotone_of_bool net13 ?_⟩, rfl⟩
  intro b
  have hmap : net13.map (fun c => (Fin.castLE (by decide : 13 ≤ 16) c.1, Fin.castLE (by decide : 13 ≤ 16) c.2)) =
      pref13_16 ++ (lay13_0_list ++ lay13_1_list ++ lay13_2_list ++ lay13_3_list ++ lay13_4_list ++ lay13_5_list ++ lay13_6_list ++ lay13_7_list) := rfl
  have hrun := get16_run16 (by decide : 13 ≤ 16) net13 hvalid (ofFn b)
  have hbf : (fun k : Fin 13 => get16 (ofFn b) (Fin.castLE (by decide : 13 ≤ 16) k)) = b := by
    funext k; exact get16_ofFn (by decide : 13 ≤ 16) b k
  rw [hbf, hmap] at hrun
  rw [← hrun]
  apply monotone_of_sorted13
  have hoff : ofFn b = ⟨b ⟨0, by decide⟩, b ⟨1, by decide⟩, b ⟨2, by decide⟩, b ⟨3, by decide⟩, b ⟨4, by decide⟩, b ⟨5, by decide⟩, b ⟨6, by decide⟩, b ⟨7, by decide⟩, b ⟨8, by decide⟩, b ⟨9, by decide⟩, b ⟨10, by decide⟩, b ⟨11, by decide⟩, b ⟨12, by decide⟩, false, false, false⟩ := by simp [ofFn]
  rw [hoff, run16_append, run16_suff13, pref13_eq]
  obtain ⟨i0, h0⟩ := c13_0_mem (b ⟨0, by decide⟩) (b ⟨12, by decide⟩)
  obtain ⟨i1, h1⟩ := c13_1_mem (b ⟨1, by decide⟩) (b ⟨6, by decide⟩) (b ⟨8, by decide⟩) (b ⟨10, by decide⟩)
  obtain ⟨i2, h2⟩ := c13_2_mem (b ⟨2, by decide⟩) (b ⟨3, by decide⟩) (b ⟨7, by decide⟩) (b ⟨9, by decide⟩)
  obtain ⟨i3, h3⟩ := c13_3_mem (b ⟨4, by decide⟩) (b ⟨5, by decide⟩) (b ⟨11, by decide⟩)
  rw [h0, h1, h2, h3]
  exact all5_spec (all6_spec (all6_spec (all3_spec (check13_bool) i0) i1) i2) i3

-- Network for n = 14 (51 comparators)
private def net14 : List (Fin 14 × Fin 14) := [(0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11), (12, 13), (0, 2), (1, 3), (4, 8), (5, 9), (10, 12), (11, 13), (0, 4), (1, 2), (3, 7), (5, 8), (6, 10), (9, 13), (11, 12), (0, 6), (1, 5), (3, 9), (4, 10), (7, 13), (8, 12), (2, 10), (3, 11), (4, 6), (7, 9), (1, 3), (2, 8), (5, 11), (6, 7), (10, 12), (1, 4), (2, 6), (3, 5), (7, 11), (8, 10), (9, 12), (2, 4), (3, 6), (5, 8), (7, 10), (9, 11), (3, 4), (5, 6), (7, 8), (9, 10), (6, 7)]
private def pref14_16 : List (Fin 16 × Fin 16) := [(0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11), (12, 13), (0, 2), (1, 3), (4, 8), (5, 9), (10, 12), (11, 13)]
private def lay14_0_list : List (Fin 16 × Fin 16) := [(0, 4), (1, 2), (3, 7), (5, 8), (6, 10), (9, 13), (11, 12)]
private def lay14_0 (v : B16) : B16 := ⟨(v.b0 && v.b4), (v.b1 && v.b2), (v.b1 || v.b2), (v.b3 && v.b7), (v.b0 || v.b4), (v.b5 && v.b8), (v.b6 && v.b10), (v.b3 || v.b7), (v.b5 || v.b8), (v.b9 && v.b13), (v.b6 || v.b10), (v.b11 && v.b12), (v.b11 || v.b12), (v.b9 || v.b13), v.b14, v.b15⟩
private lemma run16_lay14_0 (v : B16) : run16 lay14_0_list v = lay14_0 v := by cases v; rfl
private def lay14_1_list : List (Fin 16 × Fin 16) := [(0, 6), (1, 5), (3, 9), (4, 10), (7, 13), (8, 12)]
private def lay14_1 (v : B16) : B16 := ⟨(v.b0 && v.b6), (v.b1 && v.b5), v.b2, (v.b3 && v.b9), (v.b4 && v.b10), (v.b1 || v.b5), (v.b0 || v.b6), (v.b7 && v.b13), (v.b8 && v.b12), (v.b3 || v.b9), (v.b4 || v.b10), v.b11, (v.b8 || v.b12), (v.b7 || v.b13), v.b14, v.b15⟩
private lemma run16_lay14_1 (v : B16) : run16 lay14_1_list v = lay14_1 v := by cases v; rfl
private def lay14_2_list : List (Fin 16 × Fin 16) := [(2, 10), (3, 11), (4, 6), (7, 9)]
private def lay14_2 (v : B16) : B16 := ⟨v.b0, v.b1, (v.b2 && v.b10), (v.b3 && v.b11), (v.b4 && v.b6), v.b5, (v.b4 || v.b6), (v.b7 && v.b9), v.b8, (v.b7 || v.b9), (v.b2 || v.b10), (v.b3 || v.b11), v.b12, v.b13, v.b14, v.b15⟩
private lemma run16_lay14_2 (v : B16) : run16 lay14_2_list v = lay14_2 v := by cases v; rfl
private def lay14_3_list : List (Fin 16 × Fin 16) := [(1, 3), (2, 8), (5, 11), (6, 7), (10, 12)]
private def lay14_3 (v : B16) : B16 := ⟨v.b0, (v.b1 && v.b3), (v.b2 && v.b8), (v.b1 || v.b3), v.b4, (v.b5 && v.b11), (v.b6 && v.b7), (v.b6 || v.b7), (v.b2 || v.b8), v.b9, (v.b10 && v.b12), (v.b5 || v.b11), (v.b10 || v.b12), v.b13, v.b14, v.b15⟩
private lemma run16_lay14_3 (v : B16) : run16 lay14_3_list v = lay14_3 v := by cases v; rfl
private def lay14_4_list : List (Fin 16 × Fin 16) := [(1, 4), (2, 6), (3, 5), (7, 11), (8, 10), (9, 12)]
private def lay14_4 (v : B16) : B16 := ⟨v.b0, (v.b1 && v.b4), (v.b2 && v.b6), (v.b3 && v.b5), (v.b1 || v.b4), (v.b3 || v.b5), (v.b2 || v.b6), (v.b7 && v.b11), (v.b8 && v.b10), (v.b9 && v.b12), (v.b8 || v.b10), (v.b7 || v.b11), (v.b9 || v.b12), v.b13, v.b14, v.b15⟩
private lemma run16_lay14_4 (v : B16) : run16 lay14_4_list v = lay14_4 v := by cases v; rfl
private def lay14_5_list : List (Fin 16 × Fin 16) := [(2, 4), (3, 6), (5, 8), (7, 10), (9, 11)]
private def lay14_5 (v : B16) : B16 := ⟨v.b0, v.b1, (v.b2 && v.b4), (v.b3 && v.b6), (v.b2 || v.b4), (v.b5 && v.b8), (v.b3 || v.b6), (v.b7 && v.b10), (v.b5 || v.b8), (v.b9 && v.b11), (v.b7 || v.b10), (v.b9 || v.b11), v.b12, v.b13, v.b14, v.b15⟩
private lemma run16_lay14_5 (v : B16) : run16 lay14_5_list v = lay14_5 v := by cases v; rfl
private def lay14_6_list : List (Fin 16 × Fin 16) := [(3, 4), (5, 6), (7, 8), (9, 10)]
private def lay14_6 (v : B16) : B16 := ⟨v.b0, v.b1, v.b2, (v.b3 && v.b4), (v.b3 || v.b4), (v.b5 && v.b6), (v.b5 || v.b6), (v.b7 && v.b8), (v.b7 || v.b8), (v.b9 && v.b10), (v.b9 || v.b10), v.b11, v.b12, v.b13, v.b14, v.b15⟩
private lemma run16_lay14_6 (v : B16) : run16 lay14_6_list v = lay14_6 v := by cases v; rfl
private def lay14_7_list : List (Fin 16 × Fin 16) := [(6, 7)]
private def lay14_7 (v : B16) : B16 := ⟨v.b0, v.b1, v.b2, v.b3, v.b4, v.b5, (v.b6 && v.b7), (v.b6 || v.b7), v.b8, v.b9, v.b10, v.b11, v.b12, v.b13, v.b14, v.b15⟩
private lemma run16_lay14_7 (v : B16) : run16 lay14_7_list v = lay14_7 v := by cases v; rfl
private def runSuff14 (v : B16) : B16 := lay14_7 (lay14_6 (lay14_5 (lay14_4 (lay14_3 (lay14_2 (lay14_1 (lay14_0 (v))))))))
private lemma run16_suff14 (v : B16) : run16 (lay14_0_list ++ lay14_1_list ++ lay14_2_list ++ lay14_3_list ++ lay14_4_list ++ lay14_5_list ++ lay14_6_list ++ lay14_7_list) v = runSuff14 v := by
  simp only [run16_append, run16_lay14_0, run16_lay14_1, run16_lay14_2, run16_lay14_3, run16_lay14_4, run16_lay14_5, run16_lay14_6, run16_lay14_7, runSuff14]
private def sorted14 (v : B16) : Bool :=
  (!v.b0 || v.b1) && (!v.b1 || v.b2) && (!v.b2 || v.b3) && (!v.b3 || v.b4) && (!v.b4 || v.b5) && (!v.b5 || v.b6) && (!v.b6 || v.b7) && (!v.b7 || v.b8) && (!v.b8 || v.b9) && (!v.b9 || v.b10) && (!v.b10 || v.b11) && (!v.b11 || v.b12) && (!v.b12 || v.b13)
private lemma monotone_of_sorted14 (v : B16) (h : sorted14 v = true) :
    Monotone (fun k : Fin 14 => get16 v (Fin.castLE (by decide : 14 ≤ 16) k)) := by
  apply monotone_of_adj (by decide : 14 ≤ 16)
  intro i hi
  have hi' : i < 13 := by omega
  interval_cases i <;> simp_all [sorted14, get16]
private def c14_0 (x0 x1 x2 x3 : Bool) : Bool × Bool × Bool × Bool :=
  let a0 := x0 && x1
  let b0 := x0 || x1
  let a1 := x2 && x3
  let b1 := x2 || x3
  let a2 := a0 && a1
  let b2 := a0 || a1
  let a3 := b0 && b1
  let b3 := b0 || b1
  (a2, a3, b2, b3)
private def t14_0 : Fin 6 → Bool × Bool × Bool × Bool
  | ⟨0, _⟩ => (false, false, false, false)
  | ⟨1, _⟩ => (false, false, false, true)
  | ⟨2, _⟩ => (false, false, true, true)
  | ⟨3, _⟩ => (false, true, false, true)
  | ⟨4, _⟩ => (false, true, true, true)
  | _ => (true, true, true, true)
private lemma c14_0_mem : ∀ x0 x1 x2 x3 : Bool, ∃ i : Fin 6, c14_0 x0 x1 x2 x3 = t14_0 i := by decide
private def c14_1 (x0 x1 x2 x3 : Bool) : Bool × Bool × Bool × Bool :=
  let a0 := x0 && x1
  let b0 := x0 || x1
  let a1 := x2 && x3
  let b1 := x2 || x3
  let a2 := a0 && a1
  let b2 := a0 || a1
  let a3 := b0 && b1
  let b3 := b0 || b1
  (a2, a3, b2, b3)
private def t14_1 : Fin 6 → Bool × Bool × Bool × Bool
  | ⟨0, _⟩ => (false, false, false, false)
  | ⟨1, _⟩ => (false, false, false, true)
  | ⟨2, _⟩ => (false, false, true, true)
  | ⟨3, _⟩ => (false, true, false, true)
  | ⟨4, _⟩ => (false, true, true, true)
  | _ => (true, true, true, true)
private lemma c14_1_mem : ∀ x0 x1 x2 x3 : Bool, ∃ i : Fin 6, c14_1 x0 x1 x2 x3 = t14_1 i := by decide
private def c14_2 (x0 x1 : Bool) : Bool × Bool :=
  let a0 := x0 && x1
  let b0 := x0 || x1
  (a0, b0)
private def t14_2 : Fin 3 → Bool × Bool
  | ⟨0, _⟩ => (false, false)
  | ⟨1, _⟩ => (false, true)
  | _ => (true, true)
private lemma c14_2_mem : ∀ x0 x1 : Bool, ∃ i : Fin 3, c14_2 x0 x1 = t14_2 i := by decide
private def c14_3 (x0 x1 x2 x3 : Bool) : Bool × Bool × Bool × Bool :=
  let a0 := x0 && x1
  let b0 := x0 || x1
  let a1 := x2 && x3
  let b1 := x2 || x3
  let a2 := a0 && a1
  let b2 := a0 || a1
  let a3 := b0 && b1
  let b3 := b0 || b1
  (a2, a3, b2, b3)
private def t14_3 : Fin 6 → Bool × Bool × Bool × Bool
  | ⟨0, _⟩ => (false, false, false, false)
  | ⟨1, _⟩ => (false, false, false, true)
  | ⟨2, _⟩ => (false, false, true, true)
  | ⟨3, _⟩ => (false, true, false, true)
  | ⟨4, _⟩ => (false, true, true, true)
  | _ => (true, true, true, true)
private lemma c14_3_mem : ∀ x0 x1 x2 x3 : Bool, ∃ i : Fin 6, c14_3 x0 x1 x2 x3 = t14_3 i := by decide
private def mk14 (i0 : Fin 6) (i1 : Fin 6) (i2 : Fin 3) (i3 : Fin 6) : B16 :=
  let (w0, w1, w2, w3) := t14_0 i0
  let (w4, w5, w8, w9) := t14_1 i1
  let (w6, w7) := t14_2 i2
  let (w10, w11, w12, w13) := t14_3 i3
  ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, false, false⟩
private lemma pref14_eq (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 : Bool) :
    run16 pref14_16 ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, false, false⟩ =
      let (w0, w1, w2, w3) := c14_0 x0 x1 x2 x3
      let (w4, w5, w8, w9) := c14_1 x4 x5 x8 x9
      let (w6, w7) := c14_2 x6 x7
      let (w10, w11, w12, w13) := c14_3 x10 x11 x12 x13
      ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, false, false⟩ := rfl
private lemma check14_bool : all6 (fun i0 => all6 (fun i1 => all3 (fun i2 => all6 (fun i3 => sorted14 (runSuff14 (mk14 i0 i1 i2 i3)))))) = true := by decide +kernel
private lemma bound_14 : minSize 14 ≤ 51 := by
  have hvalid : ∀ c ∈ net14, c.1 < c.2 := by decide +kernel
  apply Nat.sInf_le
  refine ⟨net14, ⟨hvalid, monotone_of_bool net14 ?_⟩, rfl⟩
  intro b
  have hmap : net14.map (fun c => (Fin.castLE (by decide : 14 ≤ 16) c.1, Fin.castLE (by decide : 14 ≤ 16) c.2)) =
      pref14_16 ++ (lay14_0_list ++ lay14_1_list ++ lay14_2_list ++ lay14_3_list ++ lay14_4_list ++ lay14_5_list ++ lay14_6_list ++ lay14_7_list) := rfl
  have hrun := get16_run16 (by decide : 14 ≤ 16) net14 hvalid (ofFn b)
  have hbf : (fun k : Fin 14 => get16 (ofFn b) (Fin.castLE (by decide : 14 ≤ 16) k)) = b := by
    funext k; exact get16_ofFn (by decide : 14 ≤ 16) b k
  rw [hbf, hmap] at hrun
  rw [← hrun]
  apply monotone_of_sorted14
  have hoff : ofFn b = ⟨b ⟨0, by decide⟩, b ⟨1, by decide⟩, b ⟨2, by decide⟩, b ⟨3, by decide⟩, b ⟨4, by decide⟩, b ⟨5, by decide⟩, b ⟨6, by decide⟩, b ⟨7, by decide⟩, b ⟨8, by decide⟩, b ⟨9, by decide⟩, b ⟨10, by decide⟩, b ⟨11, by decide⟩, b ⟨12, by decide⟩, b ⟨13, by decide⟩, false, false⟩ := by simp [ofFn]
  rw [hoff, run16_append, run16_suff14, pref14_eq]
  obtain ⟨i0, h0⟩ := c14_0_mem (b ⟨0, by decide⟩) (b ⟨1, by decide⟩) (b ⟨2, by decide⟩) (b ⟨3, by decide⟩)
  obtain ⟨i1, h1⟩ := c14_1_mem (b ⟨4, by decide⟩) (b ⟨5, by decide⟩) (b ⟨8, by decide⟩) (b ⟨9, by decide⟩)
  obtain ⟨i2, h2⟩ := c14_2_mem (b ⟨6, by decide⟩) (b ⟨7, by decide⟩)
  obtain ⟨i3, h3⟩ := c14_3_mem (b ⟨10, by decide⟩) (b ⟨11, by decide⟩) (b ⟨12, by decide⟩) (b ⟨13, by decide⟩)
  rw [h0, h1, h2, h3]
  exact all6_spec (all3_spec (all6_spec (all6_spec (check14_bool) i0) i1) i2) i3

-- Network for n = 15 (56 comparators)
private def net15 : List (Fin 15 × Fin 15) := [(1, 2), (3, 10), (4, 14), (5, 8), (6, 13), (7, 12), (9, 11), (0, 14), (1, 5), (2, 8), (3, 7), (6, 9), (10, 12), (11, 13), (0, 7), (1, 6), (2, 9), (4, 10), (5, 11), (8, 13), (12, 14), (0, 6), (2, 4), (3, 5), (7, 11), (8, 10), (9, 12), (13, 14), (0, 3), (1, 2), (4, 7), (5, 9), (6, 8), (10, 11), (12, 13), (0, 1), (2, 3), (4, 6), (7, 9), (10, 12), (11, 13), (1, 2), (3, 5), (8, 10), (11, 12), (3, 4), (5, 6), (7, 8), (9, 10), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11), (5, 6), (7, 8)]
private def pref15_16 : List (Fin 16 × Fin 16) := [(1, 2), (3, 10), (4, 14), (5, 8), (6, 13), (7, 12), (9, 11), (0, 14), (1, 5), (2, 8), (3, 7), (6, 9), (10, 12), (11, 13)]
private def lay15_0_list : List (Fin 16 × Fin 16) := [(0, 7), (1, 6), (2, 9), (4, 10), (5, 11), (8, 13), (12, 14)]
private def lay15_0 (v : B16) : B16 := ⟨(v.b0 && v.b7), (v.b1 && v.b6), (v.b2 && v.b9), v.b3, (v.b4 && v.b10), (v.b5 && v.b11), (v.b1 || v.b6), (v.b0 || v.b7), (v.b8 && v.b13), (v.b2 || v.b9), (v.b4 || v.b10), (v.b5 || v.b11), (v.b12 && v.b14), (v.b8 || v.b13), (v.b12 || v.b14), v.b15⟩
private lemma run16_lay15_0 (v : B16) : run16 lay15_0_list v = lay15_0 v := by cases v; rfl
private def lay15_1_list : List (Fin 16 × Fin 16) := [(0, 6), (2, 4), (3, 5), (7, 11), (8, 10), (9, 12), (13, 14)]
private def lay15_1 (v : B16) : B16 := ⟨(v.b0 && v.b6), v.b1, (v.b2 && v.b4), (v.b3 && v.b5), (v.b2 || v.b4), (v.b3 || v.b5), (v.b0 || v.b6), (v.b7 && v.b11), (v.b8 && v.b10), (v.b9 && v.b12), (v.b8 || v.b10), (v.b7 || v.b11), (v.b9 || v.b12), (v.b13 && v.b14), (v.b13 || v.b14), v.b15⟩
private lemma run16_lay15_1 (v : B16) : run16 lay15_1_list v = lay15_1 v := by cases v; rfl
private def lay15_2_list : List (Fin 16 × Fin 16) := [(0, 3), (1, 2), (4, 7), (5, 9), (6, 8), (10, 11), (12, 13)]
private def lay15_2 (v : B16) : B16 := ⟨(v.b0 && v.b3), (v.b1 && v.b2), (v.b1 || v.b2), (v.b0 || v.b3), (v.b4 && v.b7), (v.b5 && v.b9), (v.b6 && v.b8), (v.b4 || v.b7), (v.b6 || v.b8), (v.b5 || v.b9), (v.b10 && v.b11), (v.b10 || v.b11), (v.b12 && v.b13), (v.b12 || v.b13), v.b14, v.b15⟩
private lemma run16_lay15_2 (v : B16) : run16 lay15_2_list v = lay15_2 v := by cases v; rfl
private def lay15_3_list : List (Fin 16 × Fin 16) := [(0, 1), (2, 3), (4, 6), (7, 9), (10, 12), (11, 13)]
private def lay15_3 (v : B16) : B16 := ⟨(v.b0 && v.b1), (v.b0 || v.b1), (v.b2 && v.b3), (v.b2 || v.b3), (v.b4 && v.b6), v.b5, (v.b4 || v.b6), (v.b7 && v.b9), v.b8, (v.b7 || v.b9), (v.b10 && v.b12), (v.b11 && v.b13), (v.b10 || v.b12), (v.b11 || v.b13), v.b14, v.b15⟩
private lemma run16_lay15_3 (v : B16) : run16 lay15_3_list v = lay15_3 v := by cases v; rfl
private def lay15_4_list : List (Fin 16 × Fin 16) := [(1, 2), (3, 5), (8, 10), (11, 12)]
private def lay15_4 (v : B16) : B16 := ⟨v.b0, (v.b1 && v.b2), (v.b1 || v.b2), (v.b3 && v.b5), v.b4, (v.b3 || v.b5), v.b6, v.b7, (v.b8 && v.b10), v.b9, (v.b8 || v.b10), (v.b11 && v.b12), (v.b11 || v.b12), v.b13, v.b14, v.b15⟩
private lemma run16_lay15_4 (v : B16) : run16 lay15_4_list v = lay15_4 v := by cases v; rfl
private def lay15_5_list : List (Fin 16 × Fin 16) := [(3, 4), (5, 6), (7, 8), (9, 10)]
private def lay15_5 (v : B16) : B16 := ⟨v.b0, v.b1, v.b2, (v.b3 && v.b4), (v.b3 || v.b4), (v.b5 && v.b6), (v.b5 || v.b6), (v.b7 && v.b8), (v.b7 || v.b8), (v.b9 && v.b10), (v.b9 || v.b10), v.b11, v.b12, v.b13, v.b14, v.b15⟩
private lemma run16_lay15_5 (v : B16) : run16 lay15_5_list v = lay15_5 v := by cases v; rfl
private def lay15_6_list : List (Fin 16 × Fin 16) := [(2, 3), (4, 5), (6, 7), (8, 9), (10, 11)]
private def lay15_6 (v : B16) : B16 := ⟨v.b0, v.b1, (v.b2 && v.b3), (v.b2 || v.b3), (v.b4 && v.b5), (v.b4 || v.b5), (v.b6 && v.b7), (v.b6 || v.b7), (v.b8 && v.b9), (v.b8 || v.b9), (v.b10 && v.b11), (v.b10 || v.b11), v.b12, v.b13, v.b14, v.b15⟩
private lemma run16_lay15_6 (v : B16) : run16 lay15_6_list v = lay15_6 v := by cases v; rfl
private def lay15_7_list : List (Fin 16 × Fin 16) := [(5, 6), (7, 8)]
private def lay15_7 (v : B16) : B16 := ⟨v.b0, v.b1, v.b2, v.b3, v.b4, (v.b5 && v.b6), (v.b5 || v.b6), (v.b7 && v.b8), (v.b7 || v.b8), v.b9, v.b10, v.b11, v.b12, v.b13, v.b14, v.b15⟩
private lemma run16_lay15_7 (v : B16) : run16 lay15_7_list v = lay15_7 v := by cases v; rfl
private def runSuff15 (v : B16) : B16 := lay15_7 (lay15_6 (lay15_5 (lay15_4 (lay15_3 (lay15_2 (lay15_1 (lay15_0 (v))))))))
private lemma run16_suff15 (v : B16) : run16 (lay15_0_list ++ lay15_1_list ++ lay15_2_list ++ lay15_3_list ++ lay15_4_list ++ lay15_5_list ++ lay15_6_list ++ lay15_7_list) v = runSuff15 v := by
  simp only [run16_append, run16_lay15_0, run16_lay15_1, run16_lay15_2, run16_lay15_3, run16_lay15_4, run16_lay15_5, run16_lay15_6, run16_lay15_7, runSuff15]
private def sorted15 (v : B16) : Bool :=
  (!v.b0 || v.b1) && (!v.b1 || v.b2) && (!v.b2 || v.b3) && (!v.b3 || v.b4) && (!v.b4 || v.b5) && (!v.b5 || v.b6) && (!v.b6 || v.b7) && (!v.b7 || v.b8) && (!v.b8 || v.b9) && (!v.b9 || v.b10) && (!v.b10 || v.b11) && (!v.b11 || v.b12) && (!v.b12 || v.b13) && (!v.b13 || v.b14)
private lemma monotone_of_sorted15 (v : B16) (h : sorted15 v = true) :
    Monotone (fun k : Fin 15 => get16 v (Fin.castLE (by decide : 15 ≤ 16) k)) := by
  apply monotone_of_adj (by decide : 15 ≤ 16)
  intro i hi
  have hi' : i < 14 := by omega
  interval_cases i <;> simp_all [sorted15, get16]
private def c15_0 (x0 x1 x2 : Bool) : Bool × Bool × Bool :=
  let a0 := x1 && x2
  let b0 := x1 || x2
  let a1 := x0 && b0
  let b1 := x0 || b0
  (a1, a0, b1)
private def t15_0 : Fin 5 → Bool × Bool × Bool
  | ⟨0, _⟩ => (false, false, false)
  | ⟨1, _⟩ => (false, false, true)
  | ⟨2, _⟩ => (false, true, true)
  | ⟨3, _⟩ => (true, false, true)
  | _ => (true, true, true)
private lemma c15_0_mem : ∀ x0 x1 x2 : Bool, ∃ i : Fin 5, c15_0 x0 x1 x2 = t15_0 i := by decide
private def c15_1 (x0 x1 x2 x3 : Bool) : Bool × Bool × Bool × Bool :=
  let a0 := x0 && x1
  let b0 := x0 || x1
  let a1 := x2 && x3
  let b1 := x2 || x3
  let a2 := a0 && a1
  let b2 := a0 || a1
  let a3 := b0 && b1
  let b3 := b0 || b1
  (a2, a3, b2, b3)
private def t15_1 : Fin 6 → Bool × Bool × Bool × Bool
  | ⟨0, _⟩ => (false, false, false, false)
  | ⟨1, _⟩ => (false, false, false, true)
  | ⟨2, _⟩ => (false, false, true, true)
  | ⟨3, _⟩ => (false, true, false, true)
  | ⟨4, _⟩ => (false, true, true, true)
  | _ => (true, true, true, true)
private lemma c15_1_mem : ∀ x0 x1 x2 x3 : Bool, ∃ i : Fin 6, c15_1 x0 x1 x2 x3 = t15_1 i := by decide
private def c15_2 (x0 x1 x2 x3 : Bool) : Bool × Bool × Bool × Bool :=
  let a0 := x0 && x2
  let b0 := x0 || x2
  let a1 := x1 && x3
  let b1 := x1 || x3
  let a2 := a0 && a1
  let b2 := a0 || a1
  let a3 := b0 && b1
  let b3 := b0 || b1
  (a2, b2, a3, b3)
private def t15_2 : Fin 6 → Bool × Bool × Bool × Bool
  | ⟨0, _⟩ => (false, false, false, false)
  | ⟨1, _⟩ => (false, false, false, true)
  | ⟨2, _⟩ => (false, false, true, true)
  | ⟨3, _⟩ => (false, true, false, true)
  | ⟨4, _⟩ => (false, true, true, true)
  | _ => (true, true, true, true)
private lemma c15_2_mem : ∀ x0 x1 x2 x3 : Bool, ∃ i : Fin 6, c15_2 x0 x1 x2 x3 = t15_2 i := by decide
private def c15_3 (x0 x1 x2 x3 : Bool) : Bool × Bool × Bool × Bool :=
  let a0 := x0 && x3
  let b0 := x0 || x3
  let a1 := x1 && x2
  let b1 := x1 || x2
  let a2 := a0 && a1
  let b2 := a0 || a1
  let a3 := b1 && b0
  let b3 := b1 || b0
  (a2, b2, a3, b3)
private def t15_3 : Fin 6 → Bool × Bool × Bool × Bool
  | ⟨0, _⟩ => (false, false, false, false)
  | ⟨1, _⟩ => (false, false, false, true)
  | ⟨2, _⟩ => (false, false, true, true)
  | ⟨3, _⟩ => (false, true, false, true)
  | ⟨4, _⟩ => (false, true, true, true)
  | _ => (true, true, true, true)
private lemma c15_3_mem : ∀ x0 x1 x2 x3 : Bool, ∃ i : Fin 6, c15_3 x0 x1 x2 x3 = t15_3 i := by decide
private def mk15 (i0 : Fin 5) (i1 : Fin 6) (i2 : Fin 6) (i3 : Fin 6) : B16 :=
  let (w0, w4, w14) := t15_0 i0
  let (w1, w2, w5, w8) := t15_1 i1
  let (w3, w7, w10, w12) := t15_2 i2
  let (w6, w9, w11, w13) := t15_3 i3
  ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, false⟩
private lemma pref15_eq (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool) :
    run16 pref15_16 ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, false⟩ =
      let (w0, w4, w14) := c15_0 x0 x4 x14
      let (w1, w2, w5, w8) := c15_1 x1 x2 x5 x8
      let (w3, w7, w10, w12) := c15_2 x3 x7 x10 x12
      let (w6, w9, w11, w13) := c15_3 x6 x9 x11 x13
      ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, false⟩ := rfl
private lemma check15_bool : all5 (fun i0 => all6 (fun i1 => all6 (fun i2 => all6 (fun i3 => sorted15 (runSuff15 (mk15 i0 i1 i2 i3)))))) = true := by decide +kernel
private lemma bound_15 : minSize 15 ≤ 56 := by
  have hvalid : ∀ c ∈ net15, c.1 < c.2 := by decide +kernel
  apply Nat.sInf_le
  refine ⟨net15, ⟨hvalid, monotone_of_bool net15 ?_⟩, rfl⟩
  intro b
  have hmap : net15.map (fun c => (Fin.castLE (by decide : 15 ≤ 16) c.1, Fin.castLE (by decide : 15 ≤ 16) c.2)) =
      pref15_16 ++ (lay15_0_list ++ lay15_1_list ++ lay15_2_list ++ lay15_3_list ++ lay15_4_list ++ lay15_5_list ++ lay15_6_list ++ lay15_7_list) := rfl
  have hrun := get16_run16 (by decide : 15 ≤ 16) net15 hvalid (ofFn b)
  have hbf : (fun k : Fin 15 => get16 (ofFn b) (Fin.castLE (by decide : 15 ≤ 16) k)) = b := by
    funext k; exact get16_ofFn (by decide : 15 ≤ 16) b k
  rw [hbf, hmap] at hrun
  rw [← hrun]
  apply monotone_of_sorted15
  have hoff : ofFn b = ⟨b ⟨0, by decide⟩, b ⟨1, by decide⟩, b ⟨2, by decide⟩, b ⟨3, by decide⟩, b ⟨4, by decide⟩, b ⟨5, by decide⟩, b ⟨6, by decide⟩, b ⟨7, by decide⟩, b ⟨8, by decide⟩, b ⟨9, by decide⟩, b ⟨10, by decide⟩, b ⟨11, by decide⟩, b ⟨12, by decide⟩, b ⟨13, by decide⟩, b ⟨14, by decide⟩, false⟩ := by simp [ofFn]
  rw [hoff, run16_append, run16_suff15, pref15_eq]
  obtain ⟨i0, h0⟩ := c15_0_mem (b ⟨0, by decide⟩) (b ⟨4, by decide⟩) (b ⟨14, by decide⟩)
  obtain ⟨i1, h1⟩ := c15_1_mem (b ⟨1, by decide⟩) (b ⟨2, by decide⟩) (b ⟨5, by decide⟩) (b ⟨8, by decide⟩)
  obtain ⟨i2, h2⟩ := c15_2_mem (b ⟨3, by decide⟩) (b ⟨7, by decide⟩) (b ⟨10, by decide⟩) (b ⟨12, by decide⟩)
  obtain ⟨i3, h3⟩ := c15_3_mem (b ⟨6, by decide⟩) (b ⟨9, by decide⟩) (b ⟨11, by decide⟩) (b ⟨13, by decide⟩)
  rw [h0, h1, h2, h3]
  exact all6_spec (all6_spec (all6_spec (all5_spec (check15_bool) i0) i1) i2) i3

-- Network for n = 16 (60 comparators)
private def net16 : List (Fin 16 × Fin 16) := [(0, 13), (1, 12), (2, 15), (3, 14), (4, 8), (5, 6), (7, 11), (9, 10), (0, 5), (1, 7), (2, 9), (3, 4), (6, 13), (8, 14), (10, 15), (11, 12), (0, 1), (2, 3), (4, 5), (6, 8), (7, 9), (10, 11), (12, 13), (14, 15), (0, 2), (1, 3), (4, 10), (5, 11), (6, 7), (8, 9), (12, 14), (13, 15), (1, 2), (3, 12), (4, 6), (5, 7), (8, 10), (9, 11), (13, 14), (1, 4), (2, 6), (5, 8), (7, 10), (9, 13), (11, 14), (2, 4), (3, 6), (9, 12), (11, 13), (3, 5), (6, 8), (7, 9), (10, 12), (3, 4), (5, 6), (7, 8), (9, 10), (11, 12), (6, 7), (8, 9)]
private def pref16_16 : List (Fin 16 × Fin 16) := [(0, 13), (1, 12), (2, 15), (3, 14), (4, 8), (5, 6), (7, 11), (9, 10), (0, 5), (1, 7), (2, 9), (3, 4), (6, 13), (8, 14), (10, 15), (11, 12)]
private def lay16_0_list : List (Fin 16 × Fin 16) := [(0, 1), (2, 3), (4, 5), (6, 8), (7, 9), (10, 11), (12, 13), (14, 15)]
private def lay16_0 (v : B16) : B16 := ⟨(v.b0 && v.b1), (v.b0 || v.b1), (v.b2 && v.b3), (v.b2 || v.b3), (v.b4 && v.b5), (v.b4 || v.b5), (v.b6 && v.b8), (v.b7 && v.b9), (v.b6 || v.b8), (v.b7 || v.b9), (v.b10 && v.b11), (v.b10 || v.b11), (v.b12 && v.b13), (v.b12 || v.b13), (v.b14 && v.b15), (v.b14 || v.b15)⟩
private lemma run16_lay16_0 (v : B16) : run16 lay16_0_list v = lay16_0 v := by cases v; rfl
private def lay16_1_list : List (Fin 16 × Fin 16) := [(0, 2), (1, 3), (4, 10), (5, 11), (6, 7), (8, 9), (12, 14), (13, 15)]
private def lay16_1 (v : B16) : B16 := ⟨(v.b0 && v.b2), (v.b1 && v.b3), (v.b0 || v.b2), (v.b1 || v.b3), (v.b4 && v.b10), (v.b5 && v.b11), (v.b6 && v.b7), (v.b6 || v.b7), (v.b8 && v.b9), (v.b8 || v.b9), (v.b4 || v.b10), (v.b5 || v.b11), (v.b12 && v.b14), (v.b13 && v.b15), (v.b12 || v.b14), (v.b13 || v.b15)⟩
private lemma run16_lay16_1 (v : B16) : run16 lay16_1_list v = lay16_1 v := by cases v; rfl
private def lay16_2_list : List (Fin 16 × Fin 16) := [(1, 2), (3, 12), (4, 6), (5, 7), (8, 10), (9, 11), (13, 14)]
private def lay16_2 (v : B16) : B16 := ⟨v.b0, (v.b1 && v.b2), (v.b1 || v.b2), (v.b3 && v.b12), (v.b4 && v.b6), (v.b5 && v.b7), (v.b4 || v.b6), (v.b5 || v.b7), (v.b8 && v.b10), (v.b9 && v.b11), (v.b8 || v.b10), (v.b9 || v.b11), (v.b3 || v.b12), (v.b13 && v.b14), (v.b13 || v.b14), v.b15⟩
private lemma run16_lay16_2 (v : B16) : run16 lay16_2_list v = lay16_2 v := by cases v; rfl
private def lay16_3_list : List (Fin 16 × Fin 16) := [(1, 4), (2, 6), (5, 8), (7, 10), (9, 13), (11, 14)]
private def lay16_3 (v : B16) : B16 := ⟨v.b0, (v.b1 && v.b4), (v.b2 && v.b6), v.b3, (v.b1 || v.b4), (v.b5 && v.b8), (v.b2 || v.b6), (v.b7 && v.b10), (v.b5 || v.b8), (v.b9 && v.b13), (v.b7 || v.b10), (v.b11 && v.b14), v.b12, (v.b9 || v.b13), (v.b11 || v.b14), v.b15⟩
private lemma run16_lay16_3 (v : B16) : run16 lay16_3_list v = lay16_3 v := by cases v; rfl
private def lay16_4_list : List (Fin 16 × Fin 16) := [(2, 4), (3, 6), (9, 12), (11, 13)]
private def lay16_4 (v : B16) : B16 := ⟨v.b0, v.b1, (v.b2 && v.b4), (v.b3 && v.b6), (v.b2 || v.b4), v.b5, (v.b3 || v.b6), v.b7, v.b8, (v.b9 && v.b12), v.b10, (v.b11 && v.b13), (v.b9 || v.b12), (v.b11 || v.b13), v.b14, v.b15⟩
private lemma run16_lay16_4 (v : B16) : run16 lay16_4_list v = lay16_4 v := by cases v; rfl
private def lay16_5_list : List (Fin 16 × Fin 16) := [(3, 5), (6, 8), (7, 9), (10, 12)]
private def lay16_5 (v : B16) : B16 := ⟨v.b0, v.b1, v.b2, (v.b3 && v.b5), v.b4, (v.b3 || v.b5), (v.b6 && v.b8), (v.b7 && v.b9), (v.b6 || v.b8), (v.b7 || v.b9), (v.b10 && v.b12), v.b11, (v.b10 || v.b12), v.b13, v.b14, v.b15⟩
private lemma run16_lay16_5 (v : B16) : run16 lay16_5_list v = lay16_5 v := by cases v; rfl
private def lay16_6_list : List (Fin 16 × Fin 16) := [(3, 4), (5, 6), (7, 8), (9, 10), (11, 12)]
private def lay16_6 (v : B16) : B16 := ⟨v.b0, v.b1, v.b2, (v.b3 && v.b4), (v.b3 || v.b4), (v.b5 && v.b6), (v.b5 || v.b6), (v.b7 && v.b8), (v.b7 || v.b8), (v.b9 && v.b10), (v.b9 || v.b10), (v.b11 && v.b12), (v.b11 || v.b12), v.b13, v.b14, v.b15⟩
private lemma run16_lay16_6 (v : B16) : run16 lay16_6_list v = lay16_6 v := by cases v; rfl
private def lay16_7_list : List (Fin 16 × Fin 16) := [(6, 7), (8, 9)]
private def lay16_7 (v : B16) : B16 := ⟨v.b0, v.b1, v.b2, v.b3, v.b4, v.b5, (v.b6 && v.b7), (v.b6 || v.b7), (v.b8 && v.b9), (v.b8 || v.b9), v.b10, v.b11, v.b12, v.b13, v.b14, v.b15⟩
private lemma run16_lay16_7 (v : B16) : run16 lay16_7_list v = lay16_7 v := by cases v; rfl
private def runSuff16 (v : B16) : B16 := lay16_7 (lay16_6 (lay16_5 (lay16_4 (lay16_3 (lay16_2 (lay16_1 (lay16_0 (v))))))))
private lemma run16_suff16 (v : B16) : run16 (lay16_0_list ++ lay16_1_list ++ lay16_2_list ++ lay16_3_list ++ lay16_4_list ++ lay16_5_list ++ lay16_6_list ++ lay16_7_list) v = runSuff16 v := by
  simp only [run16_append, run16_lay16_0, run16_lay16_1, run16_lay16_2, run16_lay16_3, run16_lay16_4, run16_lay16_5, run16_lay16_6, run16_lay16_7, runSuff16]
private def sorted16 (v : B16) : Bool :=
  (!v.b0 || v.b1) && (!v.b1 || v.b2) && (!v.b2 || v.b3) && (!v.b3 || v.b4) && (!v.b4 || v.b5) && (!v.b5 || v.b6) && (!v.b6 || v.b7) && (!v.b7 || v.b8) && (!v.b8 || v.b9) && (!v.b9 || v.b10) && (!v.b10 || v.b11) && (!v.b11 || v.b12) && (!v.b12 || v.b13) && (!v.b13 || v.b14) && (!v.b14 || v.b15)
private lemma monotone_of_sorted16 (v : B16) (h : sorted16 v = true) :
    Monotone (fun k : Fin 16 => get16 v (Fin.castLE (by decide : 16 ≤ 16) k)) := by
  apply monotone_of_adj (by decide : 16 ≤ 16)
  intro i hi
  have hi' : i < 15 := by omega
  interval_cases i <;> simp_all [sorted16, get16]
private def c16_0 (x0 x1 x2 x3 : Bool) : Bool × Bool × Bool × Bool :=
  let a0 := x0 && x3
  let b0 := x0 || x3
  let a1 := x1 && x2
  let b1 := x1 || x2
  let a2 := a0 && a1
  let b2 := a0 || a1
  let a3 := b1 && b0
  let b3 := b1 || b0
  (a2, b2, a3, b3)
private def t16_0 : Fin 6 → Bool × Bool × Bool × Bool
  | ⟨0, _⟩ => (false, false, false, false)
  | ⟨1, _⟩ => (false, false, false, true)
  | ⟨2, _⟩ => (false, false, true, true)
  | ⟨3, _⟩ => (false, true, false, true)
  | ⟨4, _⟩ => (false, true, true, true)
  | _ => (true, true, true, true)
private lemma c16_0_mem : ∀ x0 x1 x2 x3 : Bool, ∃ i : Fin 6, c16_0 x0 x1 x2 x3 = t16_0 i := by decide
private def c16_1 (x0 x1 x2 x3 : Bool) : Bool × Bool × Bool × Bool :=
  let a0 := x0 && x3
  let b0 := x0 || x3
  let a1 := x1 && x2
  let b1 := x1 || x2
  let a2 := a0 && a1
  let b2 := a0 || a1
  let a3 := b1 && b0
  let b3 := b1 || b0
  (a2, b2, a3, b3)
private def t16_1 : Fin 6 → Bool × Bool × Bool × Bool
  | ⟨0, _⟩ => (false, false, false, false)
  | ⟨1, _⟩ => (false, false, false, true)
  | ⟨2, _⟩ => (false, false, true, true)
  | ⟨3, _⟩ => (false, true, false, true)
  | ⟨4, _⟩ => (false, true, true, true)
  | _ => (true, true, true, true)
private lemma c16_1_mem : ∀ x0 x1 x2 x3 : Bool, ∃ i : Fin 6, c16_1 x0 x1 x2 x3 = t16_1 i := by decide
private def c16_2 (x0 x1 x2 x3 : Bool) : Bool × Bool × Bool × Bool :=
  let a0 := x0 && x3
  let b0 := x0 || x3
  let a1 := x1 && x2
  let b1 := x1 || x2
  let a2 := a0 && a1
  let b2 := a0 || a1
  let a3 := b1 && b0
  let b3 := b1 || b0
  (a2, b2, a3, b3)
private def t16_2 : Fin 6 → Bool × Bool × Bool × Bool
  | ⟨0, _⟩ => (false, false, false, false)
  | ⟨1, _⟩ => (false, false, false, true)
  | ⟨2, _⟩ => (false, false, true, true)
  | ⟨3, _⟩ => (false, true, false, true)
  | ⟨4, _⟩ => (false, true, true, true)
  | _ => (true, true, true, true)
private lemma c16_2_mem : ∀ x0 x1 x2 x3 : Bool, ∃ i : Fin 6, c16_2 x0 x1 x2 x3 = t16_2 i := by decide
private def c16_3 (x0 x1 x2 x3 : Bool) : Bool × Bool × Bool × Bool :=
  let a0 := x0 && x3
  let b0 := x0 || x3
  let a1 := x1 && x2
  let b1 := x1 || x2
  let a2 := a0 && a1
  let b2 := a0 || a1
  let a3 := b1 && b0
  let b3 := b1 || b0
  (a2, b2, a3, b3)
private def t16_3 : Fin 6 → Bool × Bool × Bool × Bool
  | ⟨0, _⟩ => (false, false, false, false)
  | ⟨1, _⟩ => (false, false, false, true)
  | ⟨2, _⟩ => (false, false, true, true)
  | ⟨3, _⟩ => (false, true, false, true)
  | ⟨4, _⟩ => (false, true, true, true)
  | _ => (true, true, true, true)
private lemma c16_3_mem : ∀ x0 x1 x2 x3 : Bool, ∃ i : Fin 6, c16_3 x0 x1 x2 x3 = t16_3 i := by decide
private def mk16 (i0 : Fin 6) (i1 : Fin 6) (i2 : Fin 6) (i3 : Fin 6) : B16 :=
  let (w0, w5, w6, w13) := t16_0 i0
  let (w1, w7, w11, w12) := t16_1 i1
  let (w2, w9, w10, w15) := t16_2 i2
  let (w3, w4, w8, w14) := t16_3 i3
  ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15⟩
private lemma pref16_eq (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : Bool) :
    run16 pref16_16 ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩ =
      let (w0, w5, w6, w13) := c16_0 x0 x5 x6 x13
      let (w1, w7, w11, w12) := c16_1 x1 x7 x11 x12
      let (w2, w9, w10, w15) := c16_2 x2 x9 x10 x15
      let (w3, w4, w8, w14) := c16_3 x3 x4 x8 x14
      ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15⟩ := rfl
private lemma check16_bool : all6 (fun i0 => all6 (fun i1 => all6 (fun i2 => all6 (fun i3 => sorted16 (runSuff16 (mk16 i0 i1 i2 i3)))))) = true := by decide +kernel
private lemma bound_16 : minSize 16 ≤ 60 := by
  have hvalid : ∀ c ∈ net16, c.1 < c.2 := by decide +kernel
  apply Nat.sInf_le
  refine ⟨net16, ⟨hvalid, monotone_of_bool net16 ?_⟩, rfl⟩
  intro b
  have hmap : net16.map (fun c => (Fin.castLE (by decide : 16 ≤ 16) c.1, Fin.castLE (by decide : 16 ≤ 16) c.2)) =
      pref16_16 ++ (lay16_0_list ++ lay16_1_list ++ lay16_2_list ++ lay16_3_list ++ lay16_4_list ++ lay16_5_list ++ lay16_6_list ++ lay16_7_list) := rfl
  have hrun := get16_run16 (by decide : 16 ≤ 16) net16 hvalid (ofFn b)
  have hbf : (fun k : Fin 16 => get16 (ofFn b) (Fin.castLE (by decide : 16 ≤ 16) k)) = b := by
    funext k; exact get16_ofFn (by decide : 16 ≤ 16) b k
  rw [hbf, hmap] at hrun
  rw [← hrun]
  apply monotone_of_sorted16
  have hoff : ofFn b = ⟨b ⟨0, by decide⟩, b ⟨1, by decide⟩, b ⟨2, by decide⟩, b ⟨3, by decide⟩, b ⟨4, by decide⟩, b ⟨5, by decide⟩, b ⟨6, by decide⟩, b ⟨7, by decide⟩, b ⟨8, by decide⟩, b ⟨9, by decide⟩, b ⟨10, by decide⟩, b ⟨11, by decide⟩, b ⟨12, by decide⟩, b ⟨13, by decide⟩, b ⟨14, by decide⟩, b ⟨15, by decide⟩⟩ := by simp [ofFn]
  rw [hoff, run16_append, run16_suff16, pref16_eq]
  obtain ⟨i0, h0⟩ := c16_0_mem (b ⟨0, by decide⟩) (b ⟨5, by decide⟩) (b ⟨6, by decide⟩) (b ⟨13, by decide⟩)
  obtain ⟨i1, h1⟩ := c16_1_mem (b ⟨1, by decide⟩) (b ⟨7, by decide⟩) (b ⟨11, by decide⟩) (b ⟨12, by decide⟩)
  obtain ⟨i2, h2⟩ := c16_2_mem (b ⟨2, by decide⟩) (b ⟨9, by decide⟩) (b ⟨10, by decide⟩) (b ⟨15, by decide⟩)
  obtain ⟨i3, h3⟩ := c16_3_mem (b ⟨3, by decide⟩) (b ⟨4, by decide⟩) (b ⟨8, by decide⟩) (b ⟨14, by decide⟩)
  rw [h0, h1, h2, h3]
  exact all6_spec (all6_spec (all6_spec (all6_spec (check16_bool) i0) i1) i2) i3

end OMA.P_oeis_a003075_R2_H2

open OMA.P_oeis_a003075_R2_H2 in
theorem OMA.solution : OMA.R_oeis_a003075_R2.H2 :=
  ⟨bound_13, bound_14, bound_15, bound_16⟩
