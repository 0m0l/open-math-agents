import OMAStatements.S_oeis_a284516

open OMA.S_oeis_a284516

namespace OMA.P_oeis_a284516

def tb (m n : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m n) 1) 1

def sg (M : ℕ) : ℕ :=
  Nat.xor (Nat.land (Nat.succ (Nat.mul 2 M)) (Nat.shiftRight M 1))
    (Nat.land (Nat.land (Nat.succ (Nat.mul 2 M)) (Nat.shiftRight M 1)) M)

def pr (p q : ℕ) : ℕ := Nat.lor (Nat.shiftLeft 1 p) (Nat.shiftLeft 1 (Nat.succ (Nat.add p q)))

/-- index of the lowest set bit, by table; no property of it is used -/
def lb (s : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight 841431993875546869350748981425797233488088821397513216 (Nat.mul 5 (Nat.mod (Nat.xor s (Nat.pred s)) 37))) 31

def cl : ℕ → ℕ → ℕ → Bool
  | 0, M, _ => Nat.beq (sg M) 0 && Nat.beq (Nat.shiftRight M 30) 0
  | k+1, M, U =>
    (Nat.beq (sg M) 0 && Nat.beq (Nat.shiftRight M 30) 0) ||
    (!(tb (sg M) 0) &&
      [1,2,3,4,5,6,7,8,9].any fun q => !(tb U q) &&
        ([lb (sg M), Nat.sub (lb (sg M)) (Nat.succ q)].any fun p =>
          Nat.ble q p && (Nat.beq (Nat.land M (pr p q)) 0 &&
            cl k (Nat.lor M (pr p q)) (Nat.lor U (Nat.shiftLeft 1 q)))))

def put : List ℕ → ℕ → ℕ → List ℕ
  | [], 0, v => [v]
  | [], n+1, v => 0 :: put [] n v
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n+1, v => x :: put xs n v

def chk : ℕ → List ℕ → ℕ → ℕ → Bool → Bool
  | 0, _, M, U, z => !z && cl 4 M U
  | k+1, N, M, U, z =>
    match z with
    | true => tb M 0 || chk k N.tail (Nat.shiftRight M 1) U false
    | false => cl 4 M U ||
      match tb M 0 with
      | true =>
        chk k N.tail (Nat.shiftRight M 1) (Nat.xor U (Nat.shiftLeft 1 N.headI)) false &&
        (tb M (Nat.succ N.headI) ||
          chk k (put N.tail N.headI N.headI)
            (Nat.lor (Nat.shiftRight M 1) (Nat.shiftLeft 1 N.headI)) U false)
      | false =>
        chk k N.tail (Nat.shiftRight M 1) U false &&
        (chk k N.tail (Nat.shiftRight M 1) U true &&
        [1,2,3,4,5,6,7,8,9].all fun e => tb U e || (tb M (Nat.succ e) ||
          chk k (put N.tail e e) (Nat.lor (Nat.shiftRight M 1) (Nat.shiftLeft 1 e))
            (Nat.lor U (Nat.shiftLeft 1 e)) false))

def en : ℕ → List ℕ → ℕ → ℕ → ℕ → Bool
  | 0, N, M, U, _ => chk 14 N M U false
  | d+1, N, M, U, A =>
    en d N M U A &&
    [0,1,2,3,4,5,6,7,8,9].all fun r =>
      !(Nat.ble r (Nat.succ d)) || (tb M r || (tb A (Nat.sub (Nat.succ d) r) ||
        en d (put N r (Nat.succ d)) (Nat.lor M (Nat.shiftLeft 1 r))
          (Nat.lor U (Nat.shiftLeft 1 (Nat.succ d)))
          (Nat.lor A (Nat.shiftLeft 1 (Nat.sub (Nat.succ d) r)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem start0 : chk 14 [] 0 0 false = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem startA : ([0,1,2,3,4,5,6,7].all fun d =>
    en d [d+1] 1 (Nat.shiftLeft 1 (d+1)) (Nat.shiftLeft 1 (d+1))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem startB : en 8 [9] 1 512 512 = true := by decide +kernel

/-! semantics of the bit operations -/

theorem tb_eq (m n : ℕ) : tb m n = m.testBit n := by
  have h1 : tb m n = Nat.beq ((m >>> n) &&& 1) 1 := rfl
  rw [h1, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ n) with h | h <;> rw [h] <;> rfl

theorem bit1 (n i : ℕ) : (Nat.shiftLeft 1 n).testBit i = decide (n = i) := by
  have h : Nat.shiftLeft 1 n = 2 ^ n := by
    have : Nat.shiftLeft 1 n = 1 <<< n := rfl
    rw [this, Nat.shiftLeft_eq, one_mul]
  rw [h, Nat.testBit_two_pow]

theorem bor (a b i : ℕ) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) :=
  Nat.testBit_or a b i
theorem band (a b i : ℕ) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) :=
  Nat.testBit_and a b i
theorem bxor (a b i : ℕ) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) :=
  Nat.testBit_xor a b i
theorem bshr (a k i : ℕ) : (Nat.shiftRight a k).testBit i = a.testBit (k + i) :=
  Nat.testBit_shiftRight a
theorem bdbl0 (M : ℕ) : (Nat.succ (Nat.mul 2 M)).testBit 0 = true := by
  have : Nat.succ (Nat.mul 2 M) = 2 * M + 1 := rfl
  rw [this, Nat.testBit_zero]; simp
theorem bdbl1 (M i : ℕ) : (Nat.succ (Nat.mul 2 M)).testBit (i+1) = M.testBit i := by
  have : Nat.succ (Nat.mul 2 M) = 2 * M + 1 := rfl
  rw [this, Nat.testBit_add_one]; congr 1; omega

theorem sg_spec {M : ℕ} (h : Nat.beq (sg M) 0 = true) (i : ℕ) (h1 : M.testBit (i+1) = true)
    (h0 : M.testBit i = false) : ∃ j, i = j + 1 ∧ M.testBit j = false := by
  have h' : sg M = 0 := Nat.eq_of_beq_eq_true h
  have h2 : (sg M).testBit i = false := by rw [h']; simp
  unfold sg at h2
  rw [bxor, band, band, band, bshr, Nat.add_comm 1 i, h1, h0] at h2
  cases i with
  | zero => rw [bdbl0] at h2; simp at h2
  | succ j => rw [bdbl1] at h2; exact ⟨j, rfl, by simpa using h2⟩

theorem shr30 {M : ℕ} (h : Nat.beq (Nat.shiftRight M 30) 0 = true) (i : ℕ) (hi : 30 ≤ i) :
    M.testBit i = false := by
  have h' : Nat.shiftRight M 30 = 0 := Nat.eq_of_beq_eq_true h
  have := bshr M 30 (i - 30)
  rw [h', Nat.add_sub_cancel' hi] at this
  rw [← this]; simp

/-- validity of an infinite digit string -/
def V (f : ℕ → ℕ) : Prop :=
  (∀ p, f p ≤ 9) ∧ (∀ p, ∃ q, f q = f p ∧ (q = p + f p + 1 ∨ p = q + f p + 1)) ∧
    ∀ p q, p < q → f p = f q → p + f p + 1 ≤ q

structure Gd (f : ℕ → ℕ) (t : ℕ) (g : ℕ → ℕ) (M U : ℕ) : Prop where
  hb : ∀ i, g i ≤ 9
  hM : ∀ i, M.testBit i = true ↔ g i ≠ 0
  hU : ∀ i, g i ≠ 0 → U.testBit (g i) = true
  hp : ∀ i, g i ≠ 0 → (∃ s, s < t ∧ f s = g i ∧ t + i = s + g i + 1) ∨
      (∃ j, g j = g i ∧ (j = i + g i + 1 ∨ i = j + g i + 1))
  hm : ∀ i j, i < j → g i = g j → g i ≠ 0 → i + g i + 1 ≤ j
  hq : ∀ s i, s < t → f s = g i → g i ≠ 0 → s + g i + 1 ≤ t + i
  hc : ∀ s, s < t → f s ≠ 0 → (∃ q, q < t ∧ f q = f s ∧ (q = s + f s + 1 ∨ s = q + f s + 1)) ∨
      (∃ i, g i = f s ∧ t + i = s + f s + 1)

theorem Gd.addPair {f : ℕ → ℕ} {t : ℕ} {g : ℕ → ℕ} {M U : ℕ} (G : Gd f t g M U) {p q : ℕ}
    (q1 : 1 ≤ q) (q9 : q ≤ 9) (hqp : q ≤ p) (hUq : U.testBit q = false)
    (h1 : M.testBit p = false) (h2 : M.testBit (p+q+1) = false) :
    Gd f t (fun i => if i = p ∨ i = p+q+1 then q else g i) (Nat.lor M (pr p q))
      (Nat.lor U (Nat.shiftLeft 1 q)) := by
  have gp : g p = 0 := by by_contra h; rw [(G.hM p).2 h] at h1; cases h1
  have gp2 : g (p+q+1) = 0 := by by_contra h; rw [(G.hM _).2 h] at h2; cases h2
  have nq : ∀ i, g i ≠ q := by
    intro i hi
    have := G.hU i (by omega)
    rw [hi, hUq] at this; cases this
  constructor
  · intro i; (try dsimp only); split_ifs; exacts [q9, G.hb i]
  · intro i
    have e : (pr p q).testBit i = (decide (p = i) || decide (p+q+1 = i)) := by
      unfold pr; rw [bor, bit1, bit1]; rfl
    (try dsimp only)
    rw [bor, e]
    split_ifs with h
    · have : (p = i ∨ p+q+1 = i) := by omega
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨fun _ => by omega, fun _ => Or.inr this⟩
    · have h3 : ¬ (p = i) := by omega
      have h4 : ¬ (p+q+1 = i) := by omega
      simp only [h3, h4, decide_false, Bool.or_false]
      exact G.hM i
  · intro i; (try dsimp only); rw [bor, bit1]
    split_ifs with h
    · intro _; simp
    · intro h3; rw [G.hU i h3]; rfl
  · intro i; (try dsimp only)
    split_ifs with h
    · intro _; right
      rcases h with h | h
      · exact ⟨p+q+1, by simp, by omega⟩
      · exact ⟨p, by simp, by omega⟩
    · intro h3
      rcases G.hp i h3 with h4 | ⟨j, h4, h5⟩
      · exact Or.inl h4
      · refine Or.inr ⟨j, ?_, h5⟩
        rw [if_neg]; · exact h4
        rintro (h6 | h6)
        · rw [h6, gp] at h4; exact h3 h4.symm
        · rw [h6, gp2] at h4; exact h3 h4.symm
  · intro i j hij; (try dsimp only)
    split_ifs with h h' h'
    · intro _ _; omega
    · intro h3; exact absurd h3.symm (nq j)
    · intro h3; exact absurd h3 (nq i)
    · exact G.hm i j hij
  · intro s i hs; (try dsimp only)
    split_ifs with h
    · intro _ _; omega
    · exact G.hq s i hs
  · intro s hs h3
    rcases G.hc s hs h3 with h4 | ⟨i, h4, h5⟩
    · exact Or.inl h4
    · refine Or.inr ⟨i, ?_, h5⟩
      (try dsimp only)
      rw [if_neg]; · exact h4
      rintro (h6 | h6)
      · rw [h6, gp] at h4; exact h3 h4.symm
      · rw [h6, gp2] at h4; exact h3 h4.symm

def Clo (f : ℕ → ℕ) (t : ℕ) : Prop :=
  ∃ h, V h ∧ (∀ n, n < t → h n = f n) ∧ ∀ n, t + 30 ≤ n → h n = 0

theorem Gd.fin {f : ℕ → ℕ} (hf : V f) {t : ℕ} {g : ℕ → ℕ} {M U : ℕ} (G : Gd f t g M U)
    (t1 : 1 ≤ t) (hz : f (t-1) = 0 → 2 ≤ t ∧ f (t-2) = 0)
    (h : (Nat.beq (sg M) 0 && Nat.beq (Nat.shiftRight M 30) 0) = true) : Clo f t := by
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have mz : ∀ i, M.testBit i = false ↔ g i = 0 := by
    intro i
    have := G.hM i
    cases hh : M.testBit i
    · rw [hh] at this; simp at this; simp [this]
    · rw [hh] at this; simp at this; simp [this]
  have key : ∀ i, g i = 0 → g (i+1) = 0 ∨ ∃ j, i = j+1 ∧ g j = 0 := by
    intro i hi
    by_cases h3 : g (i+1) = 0
    · exact Or.inl h3
    · obtain ⟨j, hj, hj2⟩ := sg_spec h1 i ((G.hM _).2 h3) ((mz i).2 hi)
      exact Or.inr ⟨j, hj, (mz j).1 hj2⟩
  have hl : ∀ n, n < t → (fun n => if n < t then f n else g (n - t)) n = f n := by
    intro n hn; simp [hn]
  have hr : ∀ i, (fun n => if n < t then f n else g (n - t)) (t+i) = g i := by
    intro n; simp
  refine ⟨fun n => if n < t then f n else g (n - t), ?_, hl, ?_⟩
  · generalize (fun n => if n < t then f n else g (n - t)) = h at hl hr
    refine ⟨?_, ?_, ?_⟩
    · intro p
      rcases Nat.lt_or_ge p t with hp | hp
      · rw [hl p hp]; exact hf.1 p
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hp
        rw [hr]; exact G.hb i
    · intro p
      rcases Nat.lt_or_ge p t with hp | hp
      · rw [hl p hp]
        by_cases h0 : f p = 0
        · rw [h0]
          obtain ⟨q, hq, hq2⟩ := hf.2.1 p
          rw [h0] at hq hq2
          by_cases hqt : q < t
          · exact ⟨q, by rw [hl q hqt, hq], hq2⟩
          · have hpt : p = t - 1 := by omega
            rw [hpt] at h0
            obtain ⟨h5, h6⟩ := hz h0
            exact ⟨t-2, by rw [hl _ (by omega), h6], by omega⟩
        · rcases G.hc p hp h0 with ⟨q, hq, hq2, hq3⟩ | ⟨i, hi, hi2⟩
          · exact ⟨q, by rw [hl q hq, hq2], hq3⟩
          · exact ⟨t+i, by rw [hr, hi], Or.inl hi2⟩
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hp
        rw [hr]
        by_cases h0 : g i = 0
        · rw [h0]
          rcases key i h0 with h3 | ⟨j, hj, hj2⟩
          · exact ⟨t+(i+1), by rw [hr, h3], by omega⟩
          · exact ⟨t+j, by rw [hr, hj2], by omega⟩
        · rcases G.hp i h0 with ⟨s, hs, hs2, hs3⟩ | ⟨j, hj, hj2⟩
          · exact ⟨s, by rw [hl s hs, hs2], by omega⟩
          · exact ⟨t+j, by rw [hr, hj], by omega⟩
    · intro p q hpq
      rcases Nat.lt_or_ge q t with hq | hq
      · rw [hl p (by omega), hl q hq]; exact hf.2.2 p q hpq
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hq
        rcases Nat.lt_or_ge p t with hp | hp
        · rw [hl p hp, hr]
          intro he
          by_cases h0 : g j = 0
          · rw [he, h0]; omega
          · have := G.hq p j hp he h0
            rw [he]; exact this
        · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hp
          rw [hr, hr]
          intro he
          by_cases h0 : g i = 0
          · rw [h0]; omega
          · have := G.hm i j (by omega) he h0
            omega
  · intro n hn
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ n by omega)
    rw [hr]
    exact (mz i).1 (shr30 h2 i (by omega))

theorem cl_sound {f : ℕ → ℕ} (hf : V f) {t : ℕ}
    (t1 : 1 ≤ t) (hz : f (t-1) = 0 → 2 ≤ t ∧ f (t-2) = 0) :
    ∀ (k : ℕ) (g : ℕ → ℕ) (M U : ℕ), Gd f t g M U → cl k M U = true → Clo f t := by
  intro k
  induction k with
  | zero => intro g M U G h; exact G.fin hf t1 hz h
  | succ k ih =>
    intro g M U G h
    unfold cl at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · exact G.fin hf t1 hz h
    · rw [Bool.and_eq_true, List.any_eq_true] at h
      obtain ⟨-, q, hq, h⟩ := h
      rw [Bool.and_eq_true, List.any_eq_true] at h
      obtain ⟨hUq, p, -, h⟩ := h
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3⟩ := h
      have hqp : q ≤ p := Nat.le_of_ble_eq_true h1
      have h2' : Nat.land M (pr p q) = 0 := Nat.eq_of_beq_eq_true h2
      have q1 : 1 ≤ q ∧ q ≤ 9 := by simp at hq; omega
      have hb : ∀ i, (p = i ∨ p+q+1 = i) → M.testBit i = false := by
        intro i hi
        have h5 := band M (pr p q) i
        have e : (pr p q).testBit i = true := by
          have : (pr p q).testBit i = (decide (p = i) || decide (p+q+1 = i)) := by
            unfold pr; rw [bor, bit1, bit1]; rfl
          rw [this]; simpa using hi
        rw [h2', e] at h5; simpa using h5.symm
      rw [tb_eq] at hUq
      exact ih _ _ _ (G.addPair q1.1 q1.2 hqp (by simpa using hUq) (hb p (Or.inl rfl))
        (hb _ (Or.inr rfl))) h3

/-- position `t + r` ends a link that crosses the cut at `t` -/
def Lk (f : ℕ → ℕ) (t r : ℕ) : Prop :=
  f (t+r) ≠ 0 ∧ r ≤ f (t+r) ∧ ∃ s, t + r = s + f (t+r) + 1 ∧ f s = f (t+r)

structure St (f : ℕ → ℕ) (t : ℕ) (N : List ℕ) (M U : ℕ) : Prop where
  hM : ∀ r, M.testBit r = true ↔ Lk f t r
  hN : ∀ r, Lk f t r → N.getD r 0 = f (t+r)
  hU : ∀ d, U.testBit d = true ↔ ∃ r, Lk f t r ∧ f (t+r) = d

theorem St.toGd {f : ℕ → ℕ} (hf : V f) {t : ℕ} {N : List ℕ} {M U : ℕ} (S : St f t N M U) :
    ∃ g, Gd f t g M U := by
  classical
  have e1 : ∀ i, (if Lk f t i then f (t+i) else 0) ≠ 0 → Lk f t i ∧
      (if Lk f t i then f (t+i) else 0) = f (t+i) := by
    intro i h
    by_cases h1 : Lk f t i
    · exact ⟨h1, if_pos h1⟩
    · rw [if_neg h1] at h; exact absurd rfl h
  have e2 : ∀ i, Lk f t i → (if Lk f t i then f (t+i) else 0) = f (t+i) := fun i h => if_pos h
  refine ⟨fun i => if Lk f t i then f (t+i) else 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; (try dsimp only); split_ifs; exacts [hf.1 _, by omega]
  · intro i; rw [S.hM]
    exact ⟨fun h => by (try dsimp only); rw [e2 i h]; exact h.1, fun h => (e1 i h).1⟩
  · intro i h
    obtain ⟨h1, h2⟩ := e1 i h
    (try dsimp only); rw [h2]; exact (S.hU _).2 ⟨i, h1, rfl⟩
  · intro i h
    obtain ⟨h1, h2⟩ := e1 i h
    (try dsimp only); rw [h2]
    obtain ⟨-, h4, s, h5, h6⟩ := h1
    exact Or.inl ⟨s, by omega, h6, h5⟩
  · intro i j hij h h0
    obtain ⟨h1, h2⟩ := e1 i h0
    (try dsimp only at h h0)
    obtain ⟨h3, h4⟩ := e1 j (by rw [← h]; exact h0)
    (try dsimp only)
    rw [h2, h4] at h
    rw [h2]
    have := hf.2.2 (t+i) (t+j) (by omega) h
    omega
  · intro s i hs h h0
    obtain ⟨h1, h2⟩ := e1 i h0
    (try dsimp only at h ⊢)
    rw [h2] at h ⊢
    have := hf.2.2 s (t+i) (by omega) h
    omega
  · intro s hs h0
    obtain ⟨q, hq, hq2⟩ := hf.2.1 s
    by_cases hqt : q < t
    · exact Or.inl ⟨q, hqt, hq, hq2⟩
    · right
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ q by omega)
      have : Lk f t i := ⟨by rw [hq]; exact h0, by rw [hq]; omega, s, by rw [hq]; omega, hq.symm⟩
      exact ⟨i, by (try dsimp only); rw [e2 i this, hq], by omega⟩

theorem put_getD (N : List ℕ) (n v i : ℕ) :
    (put N n v).getD i 0 = if i = n then v else N.getD i 0 := by
  induction n generalizing N i with
  | zero => cases N <;> cases i <;> simp [put]
  | succ n ih =>
    cases N with
    | nil =>
      cases i with
      | zero => simp [put]
      | succ i => have := ih [] i; simpa [put] using this
    | cons x xs =>
      cases i with
      | zero => simp [put]
      | succ i => have := ih xs i; simpa [put] using this

theorem tail_getD (N : List ℕ) (i : ℕ) : N.tail.getD i 0 = N.getD (i+1) 0 := by
  cases N <;> simp

theorem headI_getD (N : List ℕ) : N.headI = N.getD 0 0 := by cases N <;> simp

theorem Lk.uniq {f : ℕ → ℕ} (hf : V f) {t r r' : ℕ} (h : Lk f t r) (h' : Lk f t r')
    (he : f (t+r) = f (t+r')) : r = r' := by
  rcases Nat.lt_trichotomy r r' with h1 | h1 | h1
  · have := hf.2.2 (t+r) (t+r') (by omega) he
    have := h'.2.1; omega
  · exact h1
  · have := hf.2.2 (t+r') (t+r) (by omega) he.symm
    have := h.2.1; omega

theorem lk_step {f : ℕ → ℕ} {t r : ℕ} :
    Lk f (t+1) r ↔ Lk f t (r+1) ∨ (f t ≠ 0 ∧ r = f t ∧ f (t+1+r) = f t) := by
  have e : t + (r+1) = t+1+r := by omega
  constructor
  · rintro ⟨h1, h2, s, h3, h4⟩
    by_cases hr : r = f (t+1+r)
    · have hs : s = t := by omega
      rw [hs] at h4
      exact Or.inr ⟨by rw [h4]; exact h1, by rw [h4]; exact hr, h4.symm⟩
    · exact Or.inl ⟨by rw [e]; exact h1, by rw [e]; omega, s, by rw [e]; exact h3,
        by rw [e]; exact h4⟩
  · rintro (⟨h1, h2, s, h3, h4⟩ | ⟨h1, h2, h3⟩)
    · rw [e] at h1 h2 h3 h4
      exact ⟨h1, by omega, s, h3, h4⟩
    · exact ⟨by rw [h3]; exact h1, by rw [h3]; omega, t, by rw [h3]; omega, h3.symm⟩

theorem St.new {f : ℕ → ℕ} (hf : V f) {t : ℕ} {N : List ℕ} {M U U' : ℕ} (S : St f t N M U)
    (h0 : f t ≠ 0) (hn : f (t+1+f t) = f t)
    (hU' : ∀ d, U'.testBit d = true ↔ (U.testBit d = true ∨ d = f t)) :
    St f (t+1) (put N.tail (f t) (f t)) (Nat.lor (Nat.shiftRight M 1) (Nat.shiftLeft 1 (f t))) U' := by
  have e : ∀ r, t + (r+1) = t+1+r := by intro r; omega
  constructor
  · intro r
    rw [bor, bshr, bit1, Nat.add_comm 1 r, Bool.or_eq_true, S.hM, lk_step, decide_eq_true_eq]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨h0, h.symm, by rw [← h]; exact hn⟩
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr h.2.1.symm
  · intro r h
    rw [put_getD, tail_getD]
    split_ifs with h1
    · rw [h1, hn]
    · rcases lk_step.1 h with h2 | h2
      · rw [S.hN _ h2, e]
      · exact absurd h2.2.1 h1
  · intro d
    rw [hU', S.hU]
    constructor
    · rintro (⟨r, h1, h2⟩ | h)
      · cases r with
        | zero => exact ⟨f t, lk_step.2 (Or.inr ⟨h0, rfl, hn⟩), by rw [hn]; exact h2⟩
        | succ r => exact ⟨r, lk_step.2 (Or.inl h1), by rw [← e]; exact h2⟩
      · exact ⟨f t, lk_step.2 (Or.inr ⟨h0, rfl, hn⟩), by rw [hn]; exact h.symm⟩
    · rintro ⟨r, h1, h2⟩
      rcases lk_step.1 h1 with h3 | h3
      · exact Or.inl ⟨r+1, h3, by rw [e]; exact h2⟩
      · exact Or.inr (by rw [← h2, h3.2.2])

theorem St.old {f : ℕ → ℕ} {t : ℕ} {N : List ℕ} {M U U' : ℕ} (S : St f t N M U)
    (hn : ¬ (f t ≠ 0 ∧ f (t+1+f t) = f t))
    (hU' : ∀ d, U'.testBit d = true ↔ ∃ r, Lk f t (r+1) ∧ f (t+(r+1)) = d) :
    St f (t+1) N.tail (Nat.shiftRight M 1) U' := by
  have e : ∀ r, t + (r+1) = t+1+r := by intro r; omega
  have k : ∀ r, Lk f (t+1) r ↔ Lk f t (r+1) := by
    intro r; rw [lk_step]
    constructor
    · rintro (h | ⟨h1, h2, h3⟩)
      · exact h
      · exact absurd ⟨h1, by rw [← h2]; rw [h3]; exact h2.symm⟩ hn
    · exact Or.inl
  constructor
  · intro r; rw [bshr, Nat.add_comm 1 r, S.hM, k]
  · intro r h; rw [tail_getD, S.hN _ ((k r).1 h), e]
  · intro d; rw [hU']
    constructor
    · rintro ⟨r, h1, h2⟩; exact ⟨r, (k r).2 h1, by rw [← e]; exact h2⟩
    · rintro ⟨r, h1, h2⟩; exact ⟨r, (k r).1 h1, by rw [e]; exact h2⟩

def Zi (f : ℕ → ℕ) (t : ℕ) : Bool → Prop
  | false => f (t-1) = 0 → 2 ≤ t ∧ f (t-2) = 0
  | true => f (t-1) = 0 ∧ ¬ (2 ≤ t ∧ f (t-2) = 0)

theorem chk_sound {f : ℕ → ℕ} (hf : V f) : ∀ (k t : ℕ) (N : List ℕ) (M U : ℕ) (z : Bool),
    1 ≤ t → St f t N M U → Zi f t z → chk k N M U z = true → ∃ t', t ≤ t' ∧ t' ≤ t + k ∧ Clo f t' := by
  intro k
  induction k with
  | zero =>
    intro t N M U z t1 S hz h
    unfold chk at h
    rw [Bool.and_eq_true] at h
    cases z with
    | true => simp at h
    | false =>
      obtain ⟨g, G⟩ := S.toGd hf
      exact ⟨t, le_rfl, by omega, cl_sound hf t1 hz _ _ _ _ G h.2⟩
  | succ k ih =>
    intro t N M U z t1 S hz h
    have go : ∀ N' M' U' z', St f (t+1) N' M' U' → Zi f (t+1) z' → chk k N' M' U' z' = true →
        ∃ t', t ≤ t' ∧ t' ≤ t + (k+1) ∧ Clo f t' := by
      intro N' M' U' z' S' hz' h'
      obtain ⟨t', a, b, c⟩ := ih (t+1) N' M' U' z' (by omega) S' hz' h'
      exact ⟨t', by omega, by omega, c⟩
    have sh : ¬ Lk f t 0 → ∀ d, U.testBit d = true ↔ ∃ r, Lk f t (r+1) ∧ f (t+(r+1)) = d := by
      intro h0 d; rw [S.hU]
      constructor
      · rintro ⟨r, h1, h2⟩
        cases r with
        | zero => exact absurd h1 h0
        | succ r => exact ⟨r, h1, h2⟩
      · rintro ⟨r, h1, h2⟩; exact ⟨r+1, h1, h2⟩
    have znz : f t ≠ 0 → Zi f (t+1) false := by
      intro h0 h1; rw [Nat.add_sub_cancel] at h1; exact absurd h1 h0
    cases z with
    | true =>
      -- the digit before the cut is an isolated zero, so the next digit is zero
      obtain ⟨z1, z2⟩ := hz
      have ft : f t = 0 := by
        obtain ⟨q, hq, hq2⟩ := hf.2.1 (t-1)
        rw [z1] at hq hq2
        rcases hq2 with hq2 | hq2
        · have : q = t := by omega
          rw [← this]; exact hq
        · exact absurd ⟨by omega, by rw [show t - 2 = q by omega]; exact hq⟩ z2
      have nl : ¬ Lk f t 0 := fun h => h.1 ft
      have hh : (tb M 0 || chk k N.tail (Nat.shiftRight M 1) U false) = true := h
      rw [Bool.or_eq_true, tb_eq] at hh
      rcases hh with hh | hh
      · exact absurd ((S.hM 0).1 hh) nl
      · refine go _ _ _ _ (S.old (fun h => h.1 ft) (sh nl)) ?_ hh
        intro _
        exact ⟨by omega, by rw [show t+1-2 = t-1 by omega]; exact z1⟩
    | false =>
      by_cases hcl : cl 4 M U = true
      · obtain ⟨g, G⟩ := S.toGd hf
        exact ⟨t, le_rfl, by omega, cl_sound hf t1 hz _ _ _ _ G hcl⟩
      · unfold chk at h
        dsimp only at h
        rw [Bool.or_eq_true] at h
        replace h := h.resolve_left hcl
        rcases hb : tb M 0 with _ | _
        · rw [hb] at h
          dsimp only at h
          rw [tb_eq] at hb
          have nl : ¬ Lk f t 0 := fun h => by rw [(S.hM 0).2 h] at hb; cases hb
          rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
          obtain ⟨h1, h2, h3⟩ := h
          by_cases ft : f t = 0
          · have S' := S.old (fun h => h.1 ft) (sh nl)
            by_cases hp : f (t-1) = 0
            · refine go _ _ _ _ S' ?_ h1
              intro _
              exact ⟨by omega, by rw [show t+1-2 = t-1 by omega]; exact hp⟩
            · refine go _ _ _ _ S' ?_ h2
              refine ⟨by rw [Nat.add_sub_cancel]; exact ft, ?_⟩
              rintro ⟨-, h5⟩
              rw [show t+1-2 = t-1 by omega] at h5; exact hp h5
          · by_cases hn : f (t+1+f t) = f t
            · have h4 := h3 (f t) (by
                have := hf.1 t
                simp; omega)
              rw [Bool.or_eq_true, Bool.or_eq_true, tb_eq, tb_eq] at h4
              rcases h4 with h4 | h4 | h4
              · exfalso
                obtain ⟨r, hr, hr2⟩ := (S.hU _).1 h4
                cases r with
                | zero => exact nl hr
                | succ r =>
                  have := hf.2.2 t (t+(r+1)) (by omega) hr2.symm
                  have := hr.2.1; omega
              · exfalso
                have := ((S.hM _).1 h4).2.1
                rw [show t + Nat.succ (f t) = t + 1 + f t by omega, hn] at this
                omega
              · refine go _ _ _ _ (S.new hf ft hn ?_) (znz ft) h4
                intro d
                rw [bor, bit1, Bool.or_eq_true, decide_eq_true_eq]
                exact or_congr_right eq_comm
            · exact go _ _ _ _ (S.old (fun h => hn h.2) (sh nl)) (znz ft) h1
        · rw [hb] at h
          dsimp only at h
          rw [tb_eq] at hb
          have L0 := (S.hM 0).1 hb
          have ft : f t ≠ 0 := L0.1
          have hd : N.headI = f t := by rw [headI_getD]; exact S.hN 0 L0
          rw [hd, Bool.and_eq_true, Bool.or_eq_true, tb_eq] at h
          obtain ⟨h1, h2⟩ := h
          by_cases hn : f (t+1+f t) = f t
          · rcases h2 with h2 | h2
            · exfalso
              have := ((S.hM _).1 h2).2.1
              rw [show t + Nat.succ (f t) = t + 1 + f t by omega, hn] at this
              omega
            · refine go _ _ _ _ (S.new hf ft hn ?_) (znz ft) h2
              intro d
              refine ⟨Or.inl, ?_⟩
              rintro (h | h)
              · exact h
              · exact (S.hU d).2 ⟨0, L0, h.symm⟩
          · refine go _ _ _ _ (S.old (fun h => hn h.2) ?_) (znz ft) h1
            intro d
            rw [bxor, bit1]
            have key : U.testBit d = true ↔ (d = f t ∨ ∃ r, Lk f t (r+1) ∧ f (t+(r+1)) = d) := by
              rw [S.hU]
              constructor
              · rintro ⟨r, h1, h2⟩
                cases r with
                | zero => exact Or.inl h2.symm
                | succ r => exact Or.inr ⟨r, h1, h2⟩
              · rintro (h | ⟨r, h1, h2⟩)
                · exact ⟨0, L0, h.symm⟩
                · exact ⟨r+1, h1, h2⟩
            by_cases hdt : f t = d
            · have hu : U.testBit d = true := key.2 (Or.inl hdt.symm)
              rw [hu]
              simp only [hdt, decide_true, Bool.xor_self, Bool.false_eq_true, false_iff]
              rintro ⟨r, h1, h2⟩
              have := L0.uniq hf h1 (by rw [h2]; exact hdt)
              omega
            · simp only [hdt, decide_false, Bool.xor_false]
              rw [key]
              constructor
              · rintro (h | h)
                · exact absurd h.symm hdt
                · exact h
              · exact Or.inr

structure PSt (f : ℕ → ℕ) (t d : ℕ) (N : List ℕ) (M U A : ℕ) : Prop where
  hM : ∀ r, M.testBit r = true ↔ Lk f t r ∧ d < f (t+r)
  hN : ∀ r, Lk f t r → d < f (t+r) → N.getD r 0 = f (t+r)
  hU : ∀ e, U.testBit e = true ↔ ∃ r, Lk f t r ∧ d < f (t+r) ∧ f (t+r) = e
  hA : ∀ a, A.testBit a = true → ∃ r, Lk f t r ∧ d < f (t+r) ∧ a = f (t+r) - r

theorem en_sound {f : ℕ → ℕ} (hf : V f) {t : ℕ} (t1 : 1 ≤ t) (hz : Zi f t false) :
    ∀ (d : ℕ) (N : List ℕ) (M U A : ℕ), d ≤ 9 → PSt f t d N M U A → en d N M U A = true →
      ∃ t', t ≤ t' ∧ t' ≤ t + 14 ∧ Clo f t' := by
  intro d
  induction d with
  | zero =>
    intro N M U A _ P h
    have pos : ∀ r, Lk f t r → 0 < f (t+r) := fun r h => Nat.pos_of_ne_zero h.1
    refine chk_sound hf 14 t N M U false t1 ⟨?_, ?_, ?_⟩ hz h
    · intro r; rw [P.hM]; exact ⟨fun h => h.1, fun h => ⟨h, pos r h⟩⟩
    · intro r h; exact P.hN r h (pos r h)
    · intro e; rw [P.hU]
      exact ⟨fun ⟨r, a, _, c⟩ => ⟨r, a, c⟩, fun ⟨r, a, c⟩ => ⟨r, a, pos r a, c⟩⟩
  | succ d ih =>
    intro N M U A hd P h
    unfold en at h
    rw [Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    by_cases hx : ∃ r, Lk f t r ∧ f (t+r) = d+1
    · obtain ⟨r, hr, hr2⟩ := hx
      have r9 : r ≤ d+1 := by have := hr.2.1; omega
      have h3 := h2 r (by simp; omega)
      rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, tb_eq, tb_eq] at h3
      have uq : ∀ r', Lk f t r' → f (t+r') = d+1 → r' = r := fun r' a b =>
        a.uniq hf hr (by rw [b, hr2])
      rcases h3 with h3 | h3 | h3 | h3
      · exfalso
        rw [Bool.not_eq_true'] at h3
        have : Nat.ble r (Nat.succ d) = true := Nat.ble_eq_true_of_le r9
        rw [this] at h3; cases h3
      · exfalso
        have := ((P.hM r).1 h3).2; omega
      · exfalso
        obtain ⟨r', a, b, c⟩ := P.hA _ h3
        have c' : d + 1 - r = f (t+r') - r' := c
        obtain ⟨-, a2, s', a3, a4⟩ := a
        obtain ⟨-, b2, s, b3, b4⟩ := hr
        have : s = s' := by omega
        rw [this, a4, hr2] at b4
        omega
      · refine ih _ _ _ _ (by omega) ⟨?_, ?_, ?_, ?_⟩ h3
        · intro r'
          rw [bor, bit1, Bool.or_eq_true, decide_eq_true_eq, P.hM]
          constructor
          · rintro (⟨a, b⟩ | h)
            · exact ⟨a, by omega⟩
            · rw [← h]; exact ⟨hr, by omega⟩
          · rintro ⟨a, b⟩
            by_cases h5 : f (t+r') = d+1
            · exact Or.inr (uq r' a h5).symm
            · exact Or.inl ⟨a, by omega⟩
        · intro r' a b
          rw [put_getD]
          split_ifs with h5
          · rw [h5, hr2]
          · refine P.hN r' a ?_
            have : f (t+r') ≠ d+1 := fun h6 => h5 (uq r' a h6)
            omega
        · intro e
          rw [bor, bit1, Bool.or_eq_true, decide_eq_true_eq, P.hU]
          constructor
          · rintro (⟨r', a, b, c⟩ | h)
            · exact ⟨r', a, by omega, c⟩
            · exact ⟨r, hr, by omega, by rw [hr2]; exact h⟩
          · rintro ⟨r', a, b, c⟩
            by_cases h5 : f (t+r') = d+1
            · exact Or.inr (by rw [← c, h5])
            · exact Or.inl ⟨r', a, by omega, c⟩
        · intro a
          rw [bor, bit1, Bool.or_eq_true, decide_eq_true_eq]
          rintro (h | h)
          · obtain ⟨r', a, b, c⟩ := P.hA _ h
            exact ⟨r', a, by omega, c⟩
          · exact ⟨r, hr, by omega, by rw [hr2]; exact h.symm⟩
    · have eqv : ∀ r, Lk f t r → (d < f (t+r) ↔ d+1 < f (t+r)) := by
        intro r hr
        have : f (t+r) ≠ d+1 := fun h => hx ⟨r, hr, h⟩
        omega
      refine ih N M U A (by omega) ⟨?_, ?_, ?_, ?_⟩ h1
      · intro r; rw [P.hM]
        exact ⟨fun h => ⟨h.1, by omega⟩, fun h => ⟨h.1, (eqv r h.1).1 h.2⟩⟩
      · intro r a b; exact P.hN r a ((eqv r a).1 b)
      · intro e; rw [P.hU]
        exact ⟨fun ⟨r, a, b, c⟩ => ⟨r, a, by omega, c⟩, fun ⟨r, a, b, c⟩ => ⟨r, a, (eqv r a).1 b, c⟩⟩
      · intro a h
        obtain ⟨r, a, b, c⟩ := P.hA a h
        exact ⟨r, a, by omega, c⟩

theorem startAll (d : ℕ) (hd : d ≤ 8) :
    en d [d+1] 1 (Nat.shiftLeft 1 (d+1)) (Nat.shiftLeft 1 (d+1)) = true := by
  by_cases h : d = 8
  · subst h; exact startB
  · exact (List.all_eq_true.1 startA) d (by simp; omega)

theorem desc {f : ℕ → ℕ} (hf : V f) : ∀ (d t : ℕ), d ≤ 9 → 1 ≤ t → f (t-1) ≠ 0 →
    (∀ u, t ≤ u → u < t + 10*(d+1) → f u ≠ 0 → (∃ s, u = s + f u + 1 ∧ f s = f u) → f u ≤ d) →
    ∃ t', t ≤ t' ∧ t' ≤ t + 10*(d+1) + 14 ∧ Clo f t' := by
  intro d
  induction d with
  | zero =>
    intro t _ t1 h0 H
    have nl : ∀ r, ¬ Lk f t r := by
      rintro r ⟨a, b, c⟩
      have := hf.1 (t+r)
      have := H (t+r) (by omega) (by omega) a c
      omega
    obtain ⟨t', a, b, c⟩ := chk_sound hf 14 t [] 0 0 false t1
      ⟨by intro r; simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff]; exact nl r,
       fun r h => absurd h (nl r),
       by intro e; simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff]
          exact fun ⟨r, h, _⟩ => nl r h⟩ (fun h => absurd h h0) start0
    exact ⟨t', a, by omega, c⟩
  | succ d ih =>
    intro t hd t1 h0 H
    by_cases hx : ∃ u, t ≤ u ∧ u < t + 10*(d+1) ∧ (∃ s, u = s + f u + 1 ∧ f s = f u) ∧ f u = d+1
    · obtain ⟨u, u1, u2, u3, u4⟩ := hx
      have L0 : Lk f u 0 := ⟨by rw [Nat.add_zero, u4]; omega, by omega, by rw [Nat.add_zero]; exact u3⟩
      have z : Zi f u false := by
        intro h
        obtain ⟨q, hq, hq2⟩ := hf.2.1 (u-1)
        rw [h] at hq hq2
        rcases hq2 with hq2 | hq2
        · have : q = u := by omega
          rw [this, u4] at hq; omega
        · exact ⟨by omega, by rw [show u - 2 = q by omega]; exact hq⟩
      have uq : ∀ r, Lk f u r → d < f (u+r) → r = 0 ∧ f (u+r) = d+1 := by
        intro r hr h
        have h1 := hf.1 (u+r)
        have h2 := hr.2.1
        have h3 := H (u+r) (by omega) (by omega) hr.1 hr.2.2
        have h4 : f (u+r) = d+1 := by omega
        exact ⟨hr.uniq hf L0 (h4.trans u4.symm), h4⟩
      obtain ⟨t', a, b, c⟩ := en_sound hf (t := u) (by omega) z d [d+1] 1 _ _ (by omega)
        ⟨by
          intro r
          rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
          constructor
          · rintro rfl; exact ⟨L0, by rw [Nat.add_zero, u4]; omega⟩
          · rintro ⟨h1, h2⟩; exact (uq r h1 h2).1,
         by
          intro r h1 h2
          obtain ⟨h3, h4⟩ := uq r h1 h2
          rw [h4, h3]; rfl,
         by
          intro e
          rw [bit1, decide_eq_true_eq]
          constructor
          · intro h; exact ⟨0, L0, by rw [Nat.add_zero, u4]; omega, by rw [Nat.add_zero, u4]; exact h⟩
          · rintro ⟨r, h1, h2, h3⟩; rw [← h3]; exact (uq r h1 h2).2.symm,
         by
          intro a h
          rw [bit1, decide_eq_true_eq] at h
          exact ⟨0, L0, by rw [Nat.add_zero, u4]; omega, by rw [Nat.add_zero, u4]; exact h.symm⟩⟩
        (startAll d (by omega))
      exact ⟨t', by omega, by omega, c⟩
    · obtain ⟨t', a, b, c⟩ := ih t (by omega) t1 h0 (by
        intro u h1 h2 h3 h4
        have h5 := H u h1 (by omega) h3 h4
        have : f u ≠ d+1 := fun h => hx ⟨u, h1, h2, h4, h⟩
        omega)
      exact ⟨t', a, by omega, c⟩

/-- the closing lemma -/
theorem closing {f : ℕ → ℕ} (hf : V f) {T : ℕ} (h0 : f T ≠ 0) :
    ∃ h, V h ∧ (∀ n, n ≤ T → h n = f n) ∧ ∀ n, T + 150 ≤ n → h n = 0 := by
  obtain ⟨t', a, b, h, h1, h2, h3⟩ := desc hf 9 (T+1) le_rfl (by omega)
    (by rw [Nat.add_sub_cancel]; exact h0) (fun u _ _ _ _ => hf.1 u)
  exact ⟨h, h1, fun n hn => h2 n (by omega), fun n hn => h3 n (by omega)⟩

/-! sequences of numbers and their digit strings -/

theorem V.glue {f g : ℕ → ℕ} (hf : V f) (hg : V g) {Q : ℕ} (hQ : 10 ≤ Q)
    (hz : ∀ p, Q ≤ p + 10 → p < Q → f p = 0) : V (fun p => if p < Q then f p else g (p - Q)) := by
  have hl : ∀ n, n < Q → (fun p => if p < Q then f p else g (p - Q)) n = f n := by
    intro n hn; simp [hn]
  have hr : ∀ i, (fun p => if p < Q then f p else g (p - Q)) (Q+i) = g i := by
    intro n; simp
  generalize (fun p => if p < Q then f p else g (p - Q)) = h at hl hr
  refine ⟨?_, ?_, ?_⟩
  · intro p
    rcases Nat.lt_or_ge p Q with hp | hp
    · rw [hl p hp]; exact hf.1 p
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hp
      rw [hr]; exact hg.1 i
  · intro p
    rcases Nat.lt_or_ge p Q with hp | hp
    · rw [hl p hp]
      have p9 := hf.1 p
      obtain ⟨q, hq, hq2⟩ := hf.2.1 p
      by_cases hqt : q < Q
      · exact ⟨q, by rw [hl q hqt, hq], hq2⟩
      · by_cases h0 : f p = 0
        · rw [h0] at hq2 ⊢
          exact ⟨p-1, by rw [hl _ (by omega)]; exact hz _ (by omega) (by omega), by omega⟩
        · exact absurd (hz p (by omega) hp) h0
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hp
      rw [hr]
      obtain ⟨q, hq, hq2⟩ := hg.2.1 i
      exact ⟨Q+q, by rw [hr, hq], by omega⟩
  · intro p q hpq
    rcases Nat.lt_or_ge q Q with hq | hq
    · rw [hl p (by omega), hl q hq]; exact hf.2.2 p q hpq
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hq
      rcases Nat.lt_or_ge p Q with hp | hp
      · rw [hl p hp, hr]
        intro _
        have p9 := hf.1 p
        by_cases h0 : f p = 0
        · rw [h0]; omega
        · have : ¬ (Q ≤ p + 10) := fun h => h0 (hz p h hp)
          omega
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hp
        rw [hr, hr]
        intro he
        have := hg.2.2 i j (by omega) he
        omega

def dg (n : ℕ) : List ℕ := (Nat.digits 10 n).reverse

theorem dg_ne {n : ℕ} (h : 0 < n) : dg n ≠ [] := by
  unfold dg
  rw [Ne, List.reverse_eq_nil_iff, Nat.digits_eq_nil_iff_eq_zero]; omega

theorem dg_le {n x : ℕ} (h : x ∈ dg n) : x ≤ 9 := by
  unfold dg at h
  have := Nat.digits_lt_base (by norm_num : 1 < 10) (List.mem_reverse.1 h)
  omega

theorem rev_head (L : List ℕ) (h : L ≠ []) (h' : 0 < L.reverse.length) :
    L.reverse[0] = L.getLast h := by
  rw [List.getElem_reverse, List.getLast_eq_getElem]; simp

theorem dg_head {n : ℕ} (h : 0 < n) (h' : 0 < (dg n).length) : (dg n)[0] ≠ 0 := by
  have h1 : Nat.digits 10 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.2 (by omega)
  have h2 := rev_head _ h1 h'
  intro hh
  exact Nat.getLast_digit_ne_zero 10 (m := n) (by omega) (h2.symm.trans hh)

theorem num (s : List ℕ) (h9 : ∀ x ∈ s, x ≤ 9) (hs : 0 < s.length) (h0 : s[0] ≠ 0) :
    ∃ N, 0 < N ∧ dg N = s := by
  have e : Nat.digits 10 (Nat.ofDigits 10 s.reverse) = s.reverse := by
    apply Nat.digits_ofDigits 10 (by norm_num)
    · intro l hl; have := h9 l (List.mem_reverse.1 hl); omega
    · intro h
      rw [List.getLast_reverse]
      rw [List.head_eq_getElem]
      exact h0
  refine ⟨Nat.ofDigits 10 s.reverse, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (Nat.ofDigits 10 s.reverse) with h | h
    · rw [h] at e
      simp at e
      rw [e] at hs; simp at hs
    · exact h
  · unfold dg; rw [e, List.reverse_reverse]

open OMA.S_oeis_a284516

theorem wr_succ (a : ℕ → ℕ) (k : ℕ) : written a (k+1) = written a k ++ dg (a k) := by
  unfold written dg
  rw [List.range_succ, List.flatMap_append]; simp

theorem wr_congr {a b : ℕ → ℕ} {k : ℕ} (h : ∀ i, i < k → a i = b i) : written a k = written b k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [wr_succ, wr_succ, ih (fun i hi => h i (by omega)), h k (by omega)]

theorem wr_len {a : ℕ → ℕ} {k : ℕ} (h : ∀ i, i < k → 0 < a i) : k ≤ (written a k).length := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [wr_succ, List.length_append]
    have := ih (fun i hi => h i (by omega))
    have := List.length_pos_iff.2 (dg_ne (h k (by omega)))
    omega

theorem wr_add (a : ℕ → ℕ) (k j : ℕ) : ∃ s, written a (k+j) = written a k ++ s := by
  induction j with
  | zero => exact ⟨[], by simp⟩
  | succ j ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨s ++ dg (a (k+j)), by rw [← Nat.add_assoc, wr_succ, hs, List.append_assoc]⟩

/-- the list `L` agrees with the string `f` from position `t` on -/
def Pre (f : ℕ → ℕ) (t : ℕ) (L : List ℕ) : Prop := ∀ i, i < L.length → L[i]? = some (f (t+i))

theorem Pre.app {f : ℕ → ℕ} {t : ℕ} {L L' : List ℕ} (h : Pre f t L) (h' : Pre f (t+L.length) L') :
    Pre f t (L ++ L') := by
  intro i hi
  rw [List.length_append] at hi
  by_cases h1 : i < L.length
  · rw [List.getElem?_append_left h1]; exact h i h1
  · rw [List.getElem?_append_right (by omega), h' _ (by omega)]
    congr 2; omega

theorem Pre.left {f : ℕ → ℕ} {t : ℕ} {L L' : List ℕ} (h : Pre f t (L ++ L')) : Pre f t L := by
  intro i hi
  rw [← h i (by rw [List.length_append]; omega), List.getElem?_append_left hi]

theorem Pre.right {f : ℕ → ℕ} {t : ℕ} {L L' : List ℕ} (h : Pre f t (L ++ L')) :
    Pre f (t+L.length) L' := by
  intro i hi
  have := h (L.length + i) (by rw [List.length_append]; omega)
  rw [List.getElem?_append_right (by omega)] at this
  rw [Nat.add_sub_cancel_left] at this
  rw [this]; congr 2; omega

def str (a : ℕ → ℕ) (p : ℕ) : ℕ := (digitAt a p).getD 0

theorem str_some {a : ℕ → ℕ} (ha : ∀ n, 0 < a n) (p : ℕ) : digitAt a p = some (str a p) := by
  unfold str digitAt
  have := wr_len (k := p+1) (fun i _ => ha i)
  rw [List.getElem?_eq_getElem (by omega)]; rfl

theorem str_pre {a : ℕ → ℕ} (ha : ∀ n, 0 < a n) (k : ℕ) : Pre (str a) 0 (written a k) := by
  intro i hi
  rw [Nat.zero_add, ← str_some ha]
  unfold digitAt
  rcases Nat.le_total k (i+1) with h | h
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨s, hs⟩ := wr_add a k j
    rw [hj, hs, List.getElem?_append_left hi]
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨s, hs⟩ := wr_add a (i+1) j
    have := wr_len (k := i+1) (fun i _ => ha i)
    rw [hj, hs, List.getElem?_append_left (by omega)]

theorem str_eq {a : ℕ → ℕ} (ha : ∀ n, 0 < a n) {f : ℕ → ℕ} (h : ∀ k, Pre f 0 (written a k)) :
    str a = f := by
  funext p
  have h1 := h (p+1) p (by have := wr_len (k := p+1) (fun i _ => ha i); omega)
  have h2 := str_some ha p
  unfold digitAt at h2
  rw [h2, Nat.zero_add] at h1
  exact Option.some.inj h1

theorem str_congr {a b : ℕ → ℕ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) {k : ℕ}
    (h : ∀ i, i < k → a i = b i) (p : ℕ) (hp : p < k) : str a p = str b p := by
  have h1 := str_pre ha k p (by have := wr_len (k := k) (fun i _ => ha i); omega)
  have h2 := str_pre hb k p (by have := wr_len (k := k) (fun i _ => hb i); omega)
  rw [wr_congr h, h2, Nat.zero_add] at h1
  exact (Option.some.inj h1).symm

theorem str_le {a : ℕ → ℕ} (ha : ∀ n, 0 < a n) (p : ℕ) : str a p ≤ 9 := by
  have h1 := str_some ha p
  unfold digitAt at h1
  have h2 := List.mem_of_getElem? h1
  unfold written at h2
  rw [List.mem_flatMap] at h2
  obtain ⟨i, -, h3⟩ := h2
  exact dg_le h3

theorem adm_iff (a : ℕ → ℕ) : Admissible a ↔ (∀ n, 0 < a n) ∧ Function.Injective a ∧ V (str a) := by
  unfold Admissible
  refine and_congr_right fun ha => and_congr_right fun _ => ?_
  have e : ∀ q d, digitAt a q = some d ↔ str a q = d := by
    intro q d; rw [str_some ha]; exact Option.some_inj
  constructor
  · intro h
    refine ⟨str_le ha, ?_, ?_⟩
    · intro p
      obtain ⟨⟨q, h1, h2⟩, -⟩ := h p _ (str_some ha p)
      refine ⟨q, (e _ _).1 h1, ?_⟩
      unfold Nat.dist at h2; omega
    · intro p q hpq he
      have := (h p _ (str_some ha p)).2 q (by omega) ((e _ _).2 he.symm)
      unfold Nat.dist at this; omega
  · rintro ⟨-, h1, h2⟩ p d hd
    rw [e] at hd
    subst hd
    constructor
    · obtain ⟨q, h3, h4⟩ := h1 p
      refine ⟨q, (e _ _).2 h3, ?_⟩
      unfold Nat.dist; omega
    · intro q hq h3
      rw [e] at h3
      unfold Nat.dist
      rcases Nat.lt_or_gt_of_ne hq with h | h
      · have := h2 q p h h3; omega
      · have := h2 p q h h3.symm; omega

theorem str_nz {a : ℕ → ℕ} (ha : ∀ n, 0 < a n) (k : ℕ) : str a (written a k).length ≠ 0 := by
  have h1 := str_pre ha (k+1)
  rw [wr_succ] at h1
  have h2 := h1.right
  have h3 := List.length_pos_iff.2 (dg_ne (ha k))
  have h4 := h2 0 h3
  rw [List.getElem?_eq_getElem h3, Nat.zero_add, Nat.add_zero] at h4
  rw [← Option.some.inj h4]
  exact dg_head (ha k) h3

/-- a valid string that starts with given terms can be cut into new terms -/
theorem recut (c : ℕ → ℕ) (n : ℕ) (f : ℕ → ℕ) (hf : V f) (hpos : ∀ i, i < n → 0 < c i)
    (hinj : ∀ i j, i < n → j < n → c i = c j → i = j) (hpre : Pre f 0 (written c n))
    (h0 : f (written c n).length ≠ 0) (hinf : ∀ x, ∃ y, x ≤ y ∧ f y ≠ 0) :
    ∃ a, Admissible a ∧ ∀ i, i < n → a i = c i := by
  choose nx nx1 nx2 using hinf
  obtain ⟨B, hB⟩ : ∃ B, ∀ i, i < n → (dg (c i)).length ≤ B :=
    ⟨(Finset.range n).sup fun i => (dg (c i)).length, fun i hi =>
      Finset.le_sup (f := fun i => (dg (c i)).length) (Finset.mem_range.2 hi)⟩
  let t : ℕ → ℕ := fun j => Nat.rec (written c n).length (fun _ x => nx (2*x+B+1)) j
  have t0 : t 0 = (written c n).length := rfl
  have ts : ∀ j, t (j+1) = nx (2 * t j + B + 1) := fun j => rfl
  have tnz : ∀ j, f (t j) ≠ 0 := by
    intro j; cases j with
    | zero => exact h0
    | succ j => rw [ts]; exact nx2 _
  have tge : ∀ j, 2 * t j + B + 1 ≤ t (j+1) := fun j => by rw [ts]; exact nx1 _
  have hx : ∀ j, ∃ N, 0 < N ∧ dg N = (List.range (t (j+1) - t j)).map (fun i => f (t j + i)) := by
    intro j
    have := tge j
    refine num _ ?_ (by simp; omega) ?_
    · intro x hx
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact hf.1 _
    · rw [List.getElem_map, List.getElem_range]; exact tnz j
  choose x x1 x2 using hx
  have xl : ∀ j, (dg (x j)).length = t (j+1) - t j := by intro j; rw [x2]; simp
  have xpre : ∀ j, Pre f (t j) (dg (x j)) := by
    intro j i hi
    rw [xl] at hi
    rw [x2, List.getElem?_map, List.getElem?_range hi]; rfl
  have xmono : StrictMono fun j => (dg (x j)).length := by
    apply strictMono_nat_of_lt_succ
    intro j
    have := tge j; have := tge (j+1)
    show (dg (x j)).length < (dg (x (j+1))).length
    rw [xl, xl]; omega
  let a : ℕ → ℕ := fun i => if i < n then c i else x (i - n)
  have al : ∀ i, i < n → a i = c i := fun i hi => if_pos hi
  have ar : ∀ j, a (n+j) = x j := fun j => by simp [a]
  have apos : ∀ i, 0 < a i := by
    intro i
    rcases Nat.lt_or_ge i n with h | h
    · rw [al i h]; exact hpos i h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [ar]; exact x1 j
  have ainj : Function.Injective a := by
    have mix : ∀ i j, i < n → a i ≠ a (n+j) := by
      intro i j hi h
      rw [al i hi, ar] at h
      have h1 := hB i hi
      rw [h, xl] at h1
      have := tge j; omega
    intro i i' h
    rcases Nat.lt_or_ge i n with h1 | h1 <;> rcases Nat.lt_or_ge i' n with h2 | h2
    · rw [al i h1, al i' h2] at h; exact hinj i i' h1 h2 h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h2
      exact absurd h (mix i j h1)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
      exact absurd h.symm (mix i' j h2)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
      obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le h2
      rw [ar, ar] at h
      have := xmono.injective (show (dg (x j)).length = (dg (x j')).length by rw [h])
      rw [this]
  have wn : written a n = written c n := wr_congr al
  have w : ∀ j, (written a (n+j)).length = t j ∧ Pre f 0 (written a (n+j)) := by
    intro j
    induction j with
    | zero => rw [Nat.add_zero, wn]; exact ⟨rfl, hpre⟩
    | succ j ih =>
      rw [← Nat.add_assoc, wr_succ, ar]
      constructor
      · rw [List.length_append, ih.1, xl]
        have := tge j; omega
      · refine ih.2.app ?_
        rw [ih.1, Nat.zero_add]; exact xpre j
  have hs : str a = f := by
    apply str_eq apos
    intro k
    obtain ⟨s, hs⟩ := wr_add a k n
    have := (w k).2
    rw [Nat.add_comm, hs] at this
    exact this.left
  exact ⟨a, (adm_iff a).2 ⟨apos, ainj, by rw [hs]; exact hf⟩, al⟩

theorem exists_adm : ∃ a, Admissible a := by
  have hf : V (fun p => if p % 16 = 0 ∨ p % 16 = 3 then 2 else 0) := by
    refine ⟨?_, ?_, ?_⟩
    · intro p; dsimp only; split_ifs <;> omega
    · intro p; dsimp only
      by_cases h : p % 16 = 0
      · refine ⟨p+3, ?_, ?_⟩
        · rw [if_pos (by omega), if_pos (by omega)]
        · rw [if_pos (by omega)]; omega
      · by_cases h1 : p % 16 = 3
        · refine ⟨p-3, ?_, ?_⟩
          · rw [if_pos (by omega), if_pos (by omega)]
          · rw [if_pos (by omega)]; omega
        · by_cases h2 : p % 16 = 2 ∨ p % 16 = 15
          · refine ⟨p-1, ?_, ?_⟩
            · rw [if_neg (by omega), if_neg (by omega)]
            · rw [if_neg (by omega)]; omega
          · refine ⟨p+1, ?_, ?_⟩
            · rw [if_neg (by omega), if_neg (by omega)]
            · rw [if_neg (by omega)]; omega
    · intro p q hpq; dsimp only
      by_cases h1 : p % 16 = 0 ∨ p % 16 = 3
      · by_cases h2 : q % 16 = 0 ∨ q % 16 = 3
        · rw [if_pos h1]
          intro _
          by_contra hc
          have h3 : q = p+1 ∨ q = p+2 := by clear h1 h2; omega
          rcases h3 with h3 | h3 <;> rw [h3] at h2 <;> omega
        · rw [if_pos h1, if_neg h2]
          intro h; exact absurd h (by norm_num)
      · rw [if_neg h1]
        intro _; clear h1; omega
  obtain ⟨a, ha, -⟩ := recut (fun _ => 0) 0 _ hf (by omega) (by omega)
    (by intro i hi; simp [written] at hi) (by simp [written])
    (fun x => ⟨16*x, by omega, by simp⟩)
  exact ⟨a, ha⟩

/-- one step of the greedy choice -/
theorem greedy_step (n : ℕ) (b : ℕ → ℕ) (hb : Admissible b) :
    ∃ b', Admissible b' ∧ (∀ i, i < n → b' i = b i) ∧
      ∀ c, Admissible c → (∀ i, i < n → c i = b i) → b' n ≤ c n := by
  classical
  have h : ∃ v, ∃ b', Admissible b' ∧ (∀ i, i < n → b' i = b i) ∧ b' n = v :=
    ⟨b n, b, hb, fun _ _ => rfl, rfl⟩
  obtain ⟨b', h1, h2, h3⟩ := Nat.find_spec h
  refine ⟨b', h1, h2, ?_⟩
  intro c hc hc2
  rw [h3]
  exact Nat.find_min' h ⟨c, hc, hc2, rfl⟩

theorem exists_greedy : ∃ a, Admissible a ∧
    ∀ n c, Admissible c → (∀ i, i < n → c i = a i) → a n ≤ c n := by
  obtain ⟨b0, hb0⟩ := exists_adm
  choose! st s1 s2 s3 using greedy_step
  let G : ℕ → ℕ → ℕ := fun n => Nat.rec b0 (fun n b => st n b) n
  have gs : ∀ n, G (n+1) = st n (G n) := fun n => rfl
  have gA : ∀ n, Admissible (G n) := by
    intro n; induction n with
    | zero => exact hb0
    | succ n ih => rw [gs]; exact s1 n _ ih
  have g1 : ∀ n i, i < n → G (n+1) i = G n i := fun n i hi => by rw [gs]; exact s2 n _ (gA n) i hi
  have g2 : ∀ n j i, i < n → G (n+j) i = G n i := by
    intro n j i hi
    induction j with
    | zero => rfl
    | succ j ih => rw [← Nat.add_assoc, g1 _ _ (by omega), ih]
  have ga : ∀ k i, i < k → G (i+1) i = G k i := by
    intro k i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ k from hi)
    exact (g2 (i+1) j i (by omega)).symm
  refine ⟨fun n => G (n+1) n, ?_, ?_⟩
  · have pos : ∀ n, 0 < G (n+1) n := fun n => (gA (n+1)).1 n
    have sc : ∀ k p, p < k → str (fun n => G (n+1) n) p = str (G k) p := by
      intro k p hp
      exact str_congr pos (gA k).1 (k := k) (fun i hi => ga k i hi) p hp
    refine (adm_iff _).2 ⟨pos, ?_, ?_, ?_, ?_⟩
    · intro i j h
      dsimp only at h
      rw [ga (i+j+1) i (by omega), ga (i+j+1) j (by omega)] at h
      exact (gA (i+j+1)).2.1 h
    · exact str_le pos
    · intro p
      have v := ((adm_iff _).1 (gA (p+12))).2.2
      obtain ⟨q, h1, h2⟩ := v.2.1 p
      have := v.1 p
      refine ⟨q, ?_, ?_⟩
      · rw [sc (p+12) p (by omega), sc (p+12) q (by omega)]; exact h1
      · rw [sc (p+12) p (by omega)]; exact h2
    · intro p q hpq
      rw [sc (q+1) p (by omega), sc (q+1) q (by omega)]
      exact ((adm_iff _).1 (gA (q+1))).2.2.2.2 p q hpq
  · intro n c hc h
    dsimp only
    rw [gs]
    refine s3 n _ (gA n) c hc ?_
    intro i hi
    rw [h i hi]; exact ga n i hi

theorem final : type_of% @OMA.S_oeis_a284516.main := by
  classical
  obtain ⟨a, ha, hmin⟩ := exists_greedy
  refine ⟨a, ⟨ha, ?_⟩, ?_⟩
  · intro b hb hne
    have hex : ∃ n, b n ≠ a n := Function.ne_iff.1 hne
    refine ⟨Nat.find hex, ?_, ?_⟩
    · intro i hi
      have := Nat.find_min hex hi
      push Not at this; exact this.symm
    · have h1 := hmin (Nat.find hex) b hb (fun i hi => by
        have := Nat.find_min hex hi
        push Not at this; exact this)
      have h2 := Nat.find_spec hex
      omega
  · rintro m ⟨b, hb, j, hj⟩
    by_contra hno
    have hno : ∀ n, a n ≠ m := fun n h => hno ⟨n, h⟩
    obtain ⟨apos, ainj, aV⟩ := (adm_iff a).1 ha
    obtain ⟨bpos, binj, bV⟩ := (adm_iff b).1 hb
    have hcl : ∀ n, ∃ h, V h ∧ (∀ p, p ≤ (written a n).length → h p = str a p) ∧
        ∀ p, (written a n).length + 150 ≤ p → h p = 0 := fun n => closing aV (str_nz apos n)
    choose h hV hag hz using hcl
    let c : ℕ → (Fin 160 → Fin 10) := fun n i =>
      ⟨h n ((written a n).length + i), by have := (hV n).1 ((written a n).length + i); omega⟩
    obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber c
    have hS : (c ⁻¹' {y}).Infinite := Set.infinite_coe_iff.1 hy
    have hyc : ∀ n ∈ c ⁻¹' {y}, ∀ i : Fin 160, h n ((written a n).length + i) = (y i : ℕ) := by
      intro n hn i
      have : c n = y := hn
      rw [← this]
    obtain ⟨n0, hn0⟩ := hS.nonempty
    let Y : List ℕ := (List.range 160).map fun i => h n0 ((written a n0).length + i)
    have Yl : Y.length = 160 := by simp [Y]
    have Yget : ∀ i, i < 160 → Y[i]? = some (h n0 ((written a n0).length + i)) := by
      intro i hi; simp only [Y]; rw [List.getElem?_map, List.getElem?_range hi]; rfl
    have hY : ∀ n ∈ c ⁻¹' {y}, ∀ i, i < 160 →
        h n ((written a n).length + i) = h n0 ((written a n0).length + i) := by
      intro n hn i hi
      rw [hyc n hn ⟨i, hi⟩, hyc n0 hn0 ⟨i, hi⟩]
    have Y0 : h n0 (written a n0).length ≠ 0 := by
      rw [hag n0 _ le_rfl]; exact str_nz apos n0
    -- the auxiliary numbers
    have hN : ∀ k, ∃ N, 0 < N ∧ dg N = Y ++ List.replicate k 0 ++ written b j := by
      intro k
      refine num _ ?_ (by simp only [List.length_append]; omega) ?_
      · intro x hx
        rw [List.mem_append, List.mem_append] at hx
        rcases hx with (hx | hx) | hx
        · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
          exact (hV n0).1 _
        · rw [List.eq_of_mem_replicate hx]; omega
        · unfold written at hx
          rw [List.mem_flatMap] at hx
          obtain ⟨i, -, h3⟩ := hx
          exact dg_le h3
      · have e : (Y ++ List.replicate k 0 ++ written b j)[0]? =
            some (h n0 ((written a n0).length + 0)) := by
          rw [List.append_assoc, List.getElem?_append_left (by omega)]; exact Yget 0 (by omega)
        rw [List.getElem?_eq_getElem (by simp only [List.length_append]; omega)] at e
        rw [Option.some.inj e]; exact Y0
    choose N N1 N2 using hN
    have Ninj : Function.Injective N := by
      intro k k' hk
      have h1 := congrArg List.length (N2 k)
      have h2 := congrArg List.length (N2 k')
      rw [hk] at h1
      simp only [List.length_append, List.length_replicate] at h1 h2
      omega
    have binf : ∀ x, ∃ y, x ≤ y ∧ str b y ≠ 0 := fun x =>
      ⟨_, wr_len (k := x) (fun i _ => bpos i), str_nz bpos x⟩
    -- extension of `a` by one new term
    have ext : ∀ n x (F : ℕ → ℕ), V F → 0 < x → (∀ i, i < n → a i ≠ x) →
        Pre F 0 (written a n ++ dg x) → F (written a n ++ dg x).length ≠ 0 →
        (∀ x, ∃ y, x ≤ y ∧ F y ≠ 0) → a n ≤ x := by
      intro n x F hF hx hne hp h0 hinf
      have el : ∀ i, i < n → (Function.update a n x) i = a i := fun i hi =>
        Function.update_of_ne (by omega) _ _
      have en : (Function.update a n x) n = x := Function.update_self _ _ _
      have ew : written (Function.update a n x) (n+1) = written a n ++ dg x := by
        rw [wr_succ, en, wr_congr el]
      obtain ⟨d, hd, hd2⟩ := recut (Function.update a n x) (n+1) F hF
        (by
          intro i hi
          by_cases h : i = n
          · rw [h, en]; exact hx
          · rw [el i (by omega)]; exact apos i)
        (by
          intro i i' hi hi' he
          by_cases h : i = n <;> by_cases h' : i' = n
          · omega
          · rw [h, en, el i' (by omega)] at he; exact absurd he.symm (hne i' (by omega))
          · rw [h', en, el i (by omega)] at he; exact absurd he (hne i (by omega))
          · rw [el i (by omega), el i' (by omega)] at he; exact ainj he)
        (by rw [ew]; exact hp) (by rw [ew]; exact h0) hinf
      have := hmin n d hd (fun i hi => by rw [hd2 i (by omega), el i hi])
      rw [hd2 n (by omega), en] at this
      exact this
    -- glue the string of `b` behind a closed string
    have gl : ∀ (f : ℕ → ℕ) (Q : ℕ) (W : List ℕ) (k : ℕ), V f → 10 ≤ Q →
        (∀ p, Q ≤ p + 10 → p < Q → f p = 0) → W.length = Q → Pre f 0 W →
        ∃ F, V F ∧ Pre F 0 (W ++ written b k) ∧ F (W ++ written b k).length ≠ 0 ∧
          ∀ x, ∃ y, x ≤ y ∧ F y ≠ 0 := by
      intro f Q W k hf hQ hz hW hp
      have hr : ∀ i, (fun p => if p < Q then f p else str b (p - Q)) (Q+i) = str b i := by
        intro n; simp
      refine ⟨_, hf.glue bV hQ hz, Pre.app ?_ ?_, ?_, ?_⟩
      · intro i hi
        rw [hp i hi]
        simp only [Nat.zero_add]
        rw [if_pos (by omega)]
      · intro i hi
        rw [str_pre bpos k i hi, Nat.zero_add, Nat.zero_add, hW, hr]
      · rw [List.length_append, hW]; exact fun h => str_nz bpos k ((hr _).symm.trans h)
      · intro x
        obtain ⟨y, y1, y2⟩ := binf x
        exact ⟨Q+y, by omega, fun h => y2 ((hr _).symm.trans h)⟩
    -- every auxiliary number is a term of `a`
    have hA : ∀ k, ∃ i, a i = N k := by
      intro k
      by_contra hcon
      have hcon : ∀ i, a i ≠ N k := fun i hi => hcon ⟨i, hi⟩
      have hle : ∀ n ∈ c ⁻¹' {y}, a n ≤ N k := by
        intro n hn
        have zz : ∀ p, (written a n).length + 160 + k ≤ p + 10 →
            p < (written a n).length + 160 + k → h n p = 0 := fun p h1 h2 => hz n p (by omega)
        obtain ⟨F, F1, F2, F3, F4⟩ := gl (h n) ((written a n).length + 160 + k)
          (written a n ++ (Y ++ List.replicate k 0)) j (hV n) (by omega) zz
          (by simp only [List.length_append, List.length_replicate]; omega)
          (by
            refine Pre.app ?_ (Pre.app ?_ ?_)
            · intro i hi
              rw [str_pre apos n i hi, Nat.zero_add, hag n i (by omega)]
            · intro i hi
              rw [Yl] at hi
              rw [Yget i hi, Nat.zero_add, hY n hn i hi]
            · intro i hi
              rw [List.length_replicate] at hi
              rw [List.getElem?_replicate_of_lt hi, hz n _ (by omega)])
        have e : written a n ++ (Y ++ List.replicate k 0) ++ written b j = written a n ++ dg (N k) := by
          rw [N2]; simp only [List.append_assoc]
        rw [e] at F2 F3
        exact ext n (N k) F F1 (N1 k) (fun i _ => hcon i) F2 F3 F4
      have fin : (a '' (c ⁻¹' {y})).Finite :=
        (Set.finite_Iic (N k)).subset (by rintro _ ⟨n, hn, rfl⟩; exact hle n hn)
      exact hS (fin.of_finite_image ainj.injOn)
    choose I hI using hA
    have Iinj : Function.Injective I := by
      intro k k' hk
      apply Ninj; rw [← hI, ← hI, hk]
    have hle : ∀ k, a (I k + 1) ≤ m := by
      intro k
      have w1 : written a (I k + 1) = written a (I k) ++ (Y ++ List.replicate k 0) ++ written b j := by
        rw [wr_succ, hI, N2]; simp only [List.append_assoc]
      have p1 := str_pre apos (I k + 1)
      rw [w1] at p1
      have p2 := p1.left
      have hYr : Pre (str a) ((written a (I k)).length) (Y ++ List.replicate k 0) := by
        have := p2.right; rw [Nat.zero_add] at this; exact this
      have zz : ∀ p, (written a (I k)).length + 160 + k ≤ p + 10 →
          p < (written a (I k)).length + 160 + k → str a p = 0 := by
        intro p h1 h2
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show (written a (I k)).length ≤ p by omega)
        have h3 := hYr i (by simp only [List.length_append, List.length_replicate]; omega)
        by_cases h4 : i < 160
        · rw [List.getElem?_append_left (by omega), Yget i h4] at h3
          rw [← Option.some.inj h3]; exact hz n0 _ (by omega)
        · rw [List.getElem?_append_right (by omega), List.getElem?_replicate_of_lt (by omega)] at h3
          exact (Option.some.inj h3).symm
      obtain ⟨F, F1, F2, F3, F4⟩ := gl (str a) ((written a (I k)).length + 160 + k)
        (written a (I k) ++ (Y ++ List.replicate k 0)) (j+1) aV (by omega) zz
        (by simp only [List.length_append, List.length_replicate]; omega) p2
      have e : written a (I k) ++ (Y ++ List.replicate k 0) ++ written b (j+1) =
          written a (I k + 1) ++ dg m := by
        rw [w1, wr_succ, hj]; simp only [List.append_assoc]
      rw [e] at F2 F3
      exact ext (I k + 1) m F F1 (by rw [← hj]; exact bpos j) (fun i _ => hno i) F2 F3 F4
    have inj2 : Function.Injective fun k => a (I k + 1) := by
      intro k k' hk
      have := ainj hk
      exact Iinj (by omega)
    exact Set.infinite_range_of_injective inj2
      ((Set.finite_Iic m).subset (by rintro _ ⟨k, rfl⟩; exact hle k))

end OMA.P_oeis_a284516

theorem OMA.solution : type_of% @OMA.S_oeis_a284516.main :=
  OMA.P_oeis_a284516.final
