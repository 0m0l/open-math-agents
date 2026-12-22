-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2105_04673_R1

section ThueMorse

private def tm : ℕ → Bool
  | 0 => false
  | n + 1 => if (n + 1) % 2 = 0 then tm ((n + 1) / 2) else !(tm ((n + 1) / 2))

private lemma tm_two_mul (n : ℕ) : tm (2 * n) = tm n := by
  cases n with
  | zero => rfl
  | succ k =>
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1, tm]
    have hm : (2 * k + 1 + 1) % 2 = 0 := by omega
    have hd : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [if_pos hm, hd]

private lemma tm_two_mul_add_one (n : ℕ) : tm (2 * n + 1) = !(tm n) := by
  rw [tm]
  have hm : (2 * n + 1) % 2 ≠ 0 := by omega
  have hd : (2 * n + 1) / 2 = n := by omega
  rw [if_neg hm, hd]

private lemma tm_no_cube (i : ℕ) : ¬ (tm i = tm (i + 1) ∧ tm (i + 1) = tm (i + 2)) := by
  rintro ⟨h01, h12⟩
  by_cases he : i % 2 = 0
  · have hi1 : i + 1 = 2 * (i / 2) + 1 := by omega
    have hi : i = 2 * (i / 2) := by omega
    rw [hi1, tm_two_mul_add_one] at h01
    rw [hi, tm_two_mul] at h01
    cases h : tm (i / 2) <;> simp [h] at h01
  · have hi2 : i + 2 = 2 * (i / 2 + 1) + 1 := by omega
    have hi1 : i + 1 = 2 * (i / 2 + 1) := by omega
    rw [hi2, tm_two_mul_add_one] at h12
    rw [hi1, tm_two_mul] at h12
    cases h : tm (i / 2 + 1) <;> simp [h] at h12

private lemma tm_no_odd_rep4 (i p : ℕ) (hp : p % 2 = 1)
    (h : ∀ j < 4, tm (i + j) = tm (i + p + j)) : False := by
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  have h3 := h 3 (by omega)
  by_cases he : i % 2 = 0
  · set k := i / 2
    set q := (i + p) / 2
    have e0 : i + 0 = 2 * k := by omega
    have e1 : i + 1 = 2 * k + 1 := by omega
    have e2 : i + 2 = 2 * (k + 1) := by omega
    have e3 : i + 3 = 2 * (k + 1) + 1 := by omega
    have f0 : i + p + 0 = 2 * q + 1 := by omega
    have f1 : i + p + 1 = 2 * (q + 1) := by omega
    have f2 : i + p + 2 = 2 * (q + 1) + 1 := by omega
    have f3 : i + p + 3 = 2 * (q + 2) := by omega
    rw [e0, f0, tm_two_mul, tm_two_mul_add_one] at h0
    rw [e1, f1, tm_two_mul_add_one, tm_two_mul] at h1
    rw [e2, f2, tm_two_mul, tm_two_mul_add_one] at h2
    rw [e3, f3, tm_two_mul_add_one, tm_two_mul] at h3
    apply tm_no_cube q
    constructor
    · cases ha : tm k <;> cases hb : tm q <;> cases hc : tm (q + 1) <;> simp_all
    · cases ha : tm (k + 1) <;> cases hb : tm (q + 1) <;> cases hc : tm (q + 2) <;> simp_all
  · set q := i / 2
    set k := (i + p) / 2
    have e0 : i + 0 = 2 * q + 1 := by omega
    have e1 : i + 1 = 2 * (q + 1) := by omega
    have e2 : i + 2 = 2 * (q + 1) + 1 := by omega
    have e3 : i + 3 = 2 * (q + 2) := by omega
    have f0 : i + p + 0 = 2 * k := by omega
    have f1 : i + p + 1 = 2 * k + 1 := by omega
    have f2 : i + p + 2 = 2 * (k + 1) := by omega
    have f3 : i + p + 3 = 2 * (k + 1) + 1 := by omega
    rw [e0, f0, tm_two_mul_add_one, tm_two_mul] at h0
    rw [e1, f1, tm_two_mul, tm_two_mul_add_one] at h1
    rw [e2, f2, tm_two_mul_add_one, tm_two_mul] at h2
    rw [e3, f3, tm_two_mul, tm_two_mul_add_one] at h3
    apply tm_no_cube q
    constructor
    · cases ha : tm k <;> cases hb : tm q <;> cases hc : tm (q + 1) <;> simp_all
    · cases ha : tm (k + 1) <;> cases hb : tm (q + 1) <;> cases hc : tm (q + 2) <;> simp_all

private lemma tm_rep_half (i p L : ℕ) (hL : 4 ≤ L)
    (h : ∀ j < L, tm (i + j) = tm (i + p + j)) :
    p % 2 = 0 ∧
    let L' := (i + L - 1) / 2 - i / 2 + 1
    L' < L ∧ L ≤ 2 * L' ∧ 2 * (L' - 2) ≤ L - 2 ∧
    ∀ j < L', tm (i / 2 + j) = tm (i / 2 + p / 2 + j) := by
  have hpe : p % 2 = 0 := by
    by_contra hne
    have hodd : p % 2 = 1 := by omega
    exact tm_no_odd_rep4 i p hodd (fun j hj => h j (by omega))
  refine ⟨hpe, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · intro j hj
    cases j with
    | zero =>
      have hd : 2 * (i / 2) + 1 - i < L := by omega
      have h1 := h (2 * (i / 2) + 1 - i) hd
      have e1 : i + (2 * (i / 2) + 1 - i) = 2 * (i / 2) + 1 := by omega
      have e2 : i + p + (2 * (i / 2) + 1 - i) = 2 * (i / 2 + p / 2) + 1 := by omega
      rw [e1, e2, tm_two_mul_add_one, tm_two_mul_add_one] at h1
      simpa using h1
    | succ k =>
      have hd : 2 * (i / 2 + (k + 1)) - i < L := by omega
      have h1 := h (2 * (i / 2 + (k + 1)) - i) hd
      have e1 : i + (2 * (i / 2 + (k + 1)) - i) = 2 * (i / 2 + (k + 1)) := by omega
      have e2 : i + p + (2 * (i / 2 + (k + 1)) - i) = 2 * (i / 2 + p / 2 + (k + 1)) := by omega
      rw [e1, e2, tm_two_mul, tm_two_mul] at h1
      exact h1

private lemma tm_rep_reduce : ∀ L i p : ℕ, 1 ≤ p →
    (∀ j < L, tm (i + j) = tm (i + p + j)) →
    ∃ r m Lr : ℕ, 1 ≤ m ∧ p = 2 ^ r * m ∧ Lr ≤ 3 ∧ L ≤ 2 ^ r * Lr ∧
      (r = 0 ∨ 2 ^ r + 2 ≤ L) ∧
      ∀ j < Lr, tm (i / 2 ^ r + j) = tm (i / 2 ^ r + m + j) := by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro i p hp hrep
    by_cases hL4 : L < 4
    · exact ⟨0, p, L, hp, by simp, by omega, by simp, Or.inl rfl, by simpa using hrep⟩
    · have h4 : 4 ≤ L := by omega
      obtain ⟨hpe, hlt, hle, hsub, hnext⟩ := tm_rep_half i p L h4 hrep
      set L' := (i + L - 1) / 2 - i / 2 + 1
      have hp2 : 1 ≤ p / 2 := by omega
      obtain ⟨r, m, Lr, hm, hpm, hLr3, hL'le, hr0, htm'⟩ := ih L' hlt (i / 2) (p / 2) hp2 hnext
      refine ⟨r + 1, m, Lr, hm, ?_, hLr3, ?_, Or.inr ?_, ?_⟩
      · calc p = 2 * (p / 2) := by omega
          _ = 2 * (2 ^ r * m) := by rw [hpm]
          _ = 2 ^ (r + 1) * m := by ring
      · calc L ≤ 2 * L' := hle
          _ ≤ 2 * (2 ^ r * Lr) := Nat.mul_le_mul_left 2 hL'le
          _ = 2 ^ (r + 1) * Lr := by ring
      · rcases hr0 with rfl | hge
        · simp only [zero_add, pow_one]; omega
        · have : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
          omega
      · intro j hj
        have hdiv : i / 2 / 2 ^ r = i / 2 ^ (r + 1) := by
          rw [Nat.div_div_eq_div_mul, pow_succ']
        rw [← hdiv]
        exact htm' j hj

private def muWord : List Bool → List Bool
  | [] => []
  | b :: bs => b :: (!b) :: muWord bs

private def muIter : ℕ → List Bool → List Bool
  | 0, u => u
  | r + 1, u => muIter r (muWord u)

private def tmSlice (i m : ℕ) : List Bool :=
  (List.range m).map (fun j => tm (i + j))

private lemma muWord_tmSlice (q k : ℕ) : muWord (tmSlice q k) = tmSlice (2 * q) (2 * k) := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    have h1 : tmSlice q (k + 1) = tm q :: tmSlice (q + 1) k := by
      simp [tmSlice, List.range_succ_eq_map, List.map_map, Function.comp_def, Nat.add_assoc,
        Nat.add_comm 1]
    have h2 : tmSlice (2 * q) (2 * (k + 1)) =
        tm (2 * q) :: tm (2 * q + 1) :: tmSlice (2 * (q + 1)) (2 * k) := by
      apply List.ext_getElem
      · simp [tmSlice]; omega
      · intro j hj1 hj2
        simp only [tmSlice, List.getElem_map, List.getElem_range] at hj1 ⊢
        rcases j with _ | _ | j'
        · simp
        · simp
        · simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range]
          congr 1; omega
    rw [h1, muWord, h2, tm_two_mul, tm_two_mul_add_one, ih (q + 1)]

private lemma muIter_tmSlice (r q m : ℕ) :
    muIter r (tmSlice q m) = tmSlice (2 ^ r * q) (2 ^ r * m) := by
  induction r generalizing q m with
  | zero => simp [muIter]
  | succ r ih =>
    rw [muIter, muWord_tmSlice, ih]
    have h1 : 2 ^ r * (2 * q) = 2 ^ (r + 1) * q := by ring
    have h2 : 2 ^ r * (2 * m) = 2 ^ (r + 1) * m := by ring
    rw [h1, h2]

private lemma tmSlice_take (i m k : ℕ) (h : k ≤ m) :
    (tmSlice i m).take k = tmSlice i k := by
  simp only [tmSlice, ← List.map_take, List.take_range, Nat.min_eq_left h]

private lemma tmSlice_drop (i m d : ℕ) :
    (tmSlice i m).drop d = tmSlice (i + d) (m - d) := by
  apply List.ext_getElem
  · simp [tmSlice]
  · intro j hj1 hj2
    simp only [tmSlice, List.getElem_drop, List.getElem_map, List.getElem_range]
    congr 1
    omega

private lemma tmSlice_getD (i m j : ℕ) (hj : j < m) :
    (tmSlice i m).getD j false = tm (i + j) := by
  simp [tmSlice, List.getD_eq_getElem?_getD, hj]

private def tmFacsFuel : ℕ → ℕ → List (List Bool)
  | 0, _ => []
  | _ + 1, 0 => [[]]
  | _ + 1, 1 => [[false], [true]]
  | _ + 1, 2 => [[false, false], [false, true], [true, false], [true, true]]
  | _ + 1, 3 => [[false, false, true], [false, true, false], [false, true, true],
                 [true, false, false], [true, false, true], [true, true, false]]
  | fuel + 1, m + 4 =>
    (tmFacsFuel fuel ((m + 6) / 2)).flatMap fun v =>
      let w := muWord v
      [w.take (m + 4), (w.drop 1).take (m + 4)]

private lemma tmSlice_mem_tmFacsFuel : ∀ fuel m i : ℕ, m ≤ 2 ^ fuel + 2 →
    tmSlice i m ∈ tmFacsFuel (fuel + 1) m := by
  intro fuel
  induction fuel with
  | zero =>
    intro m i hm
    have hle : m ≤ 3 := by simpa using hm
    interval_cases m
    · simp [tmSlice, tmFacsFuel]
    · simp only [tmSlice, List.range_one, List.map_cons, List.map_nil, Nat.add_zero, tmFacsFuel]
      cases tm i <;> simp
    · simp only [tmSlice, show List.range 2 = [0, 1] by rfl, List.map_cons, List.map_nil,
        Nat.add_zero, tmFacsFuel]
      cases tm i <;> cases tm (i + 1) <;> simp
    · have hnc := tm_no_cube i
      simp only [tmSlice, show List.range 3 = [0, 1, 2] by rfl, List.map_cons, List.map_nil,
        Nat.add_zero, tmFacsFuel]
      cases h0 : tm i <;> cases h1 : tm (i + 1) <;> cases h2 : tm (i + 2) <;> simp_all
  | succ fuel ih =>
    intro m i hm
    match m with
    | 0 => simp [tmSlice, tmFacsFuel]
    | 1 =>
      simp only [tmSlice, List.range_one, List.map_cons, List.map_nil, Nat.add_zero, tmFacsFuel]
      cases tm i <;> simp
    | 2 =>
      simp only [tmSlice, show List.range 2 = [0, 1] by rfl, List.map_cons, List.map_nil,
        Nat.add_zero, tmFacsFuel]
      cases tm i <;> cases tm (i + 1) <;> simp
    | 3 =>
      have hnc := tm_no_cube i
      simp only [tmSlice, show List.range 3 = [0, 1, 2] by rfl, List.map_cons, List.map_nil,
        Nat.add_zero, tmFacsFuel]
      cases h0 : tm i <;> cases h1 : tm (i + 1) <;> cases h2 : tm (i + 2) <;> simp_all
    | m + 4 =>
      rw [tmFacsFuel, List.mem_flatMap]
      set k := (m + 6) / 2
      have hk : k ≤ 2 ^ fuel + 2 := by
        have hp : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      refine ⟨tmSlice (i / 2) k, ih k (i / 2) hk, ?_⟩
      dsimp only
      rw [muWord_tmSlice]
      by_cases he : i % 2 = 0
      · have hi : 2 * (i / 2) = i := by omega
        rw [hi, tmSlice_take i (2 * k) (m + 4) (by omega)]
        simp
      · have hi : 2 * (i / 2) + 1 = i := by omega
        rw [tmSlice_drop (2 * (i / 2)) (2 * k) 1, hi,
            tmSlice_take i (2 * k - 1) (m + 4) (by omega)]
        simp

private def tmFacs (m : ℕ) : List (List Bool) := tmFacsFuel 6 m

private lemma tmSlice_mem_tmFacs (m i : ℕ) (hm : m ≤ 34) : tmSlice i m ∈ tmFacs m :=
  tmSlice_mem_tmFacsFuel 5 m i (by omega)

end ThueMorse

section Pansiot6

private structure P6 where
  a0 : Fin 6
  a1 : Fin 6
  a2 : Fin 6
  a3 : Fin 6
  a4 : Fin 6
  a5 : Fin 6
  deriving DecidableEq

private def P6.get (p : P6) : Fin 6 → Fin 6
  | ⟨0, _⟩ => p.a0
  | ⟨1, _⟩ => p.a1
  | ⟨2, _⟩ => p.a2
  | ⟨3, _⟩ => p.a3
  | ⟨4, _⟩ => p.a4
  | ⟨5, _⟩ => p.a5

private def P6.id : P6 := ⟨0, 1, 2, 3, 4, 5⟩
private def P6.s0 : P6 := ⟨1, 2, 3, 4, 5, 0⟩
private def P6.s1 : P6 := ⟨0, 2, 3, 4, 5, 1⟩

private def P6.comp (p q : P6) : P6 :=
  ⟨p.get q.a0, p.get q.a1, p.get q.a2, p.get q.a3, p.get q.a4, p.get q.a5⟩

private def P6.step0 (p : P6) : P6 := ⟨p.a1, p.a2, p.a3, p.a4, p.a5, p.a0⟩
private def P6.step1 (p : P6) : P6 := ⟨p.a0, p.a2, p.a3, p.a4, p.a5, p.a1⟩
private def P6.step (b : Bool) (p : P6) : P6 := if b then p.step1 else p.step0

private lemma P6.get_comp (p q : P6) (i : Fin 6) : (p.comp q).get i = p.get (q.get i) := by
  fin_cases i <;> rfl

private lemma P6.ext_get {p q : P6} (h : ∀ i : Fin 6, p.get i = q.get i) : p = q := by
  cases p; cases q
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  have h3 := h 3; have h4 := h 4; have h5 := h 5
  simp [P6.get] at h0 h1 h2 h3 h4 h5
  subst h0 h1 h2 h3 h4 h5; rfl

private lemma P6.comp_assoc (p q r : P6) : (p.comp q).comp r = p.comp (q.comp r) := by
  apply P6.ext_get; intro i; simp [P6.get_comp]

private lemma P6.comp_id (p : P6) : p.comp P6.id = p := by
  apply P6.ext_get; intro i; fin_cases i <;> rfl

private lemma P6.id_comp (p : P6) : P6.id.comp p = p := by
  apply P6.ext_get; intro i
  rw [P6.get_comp]
  cases h : p.get i with
  | mk v hv =>
    interval_cases v <;> rfl

private lemma P6.step_eq_comp (b : Bool) (p : P6) :
    p.step b = p.comp (if b then P6.s1 else P6.s0) := by
  cases b <;> rfl

private lemma P6.step_inj (b : Bool) {p : P6} (hp : Function.Injective p.get) :
    Function.Injective (p.step b).get := by
  intro i j hij
  rw [P6.step_eq_comp, P6.get_comp, P6.get_comp] at hij
  have h := hp hij
  cases b <;> (fin_cases i <;> fin_cases j <;> simp [P6.get, P6.s0, P6.s1] at h ⊢)

private lemma P6.eq_of_last5 {p q : P6} (hp : Function.Injective p.get)
    (hq : Function.Injective q.get)
    (h1 : p.a1 = q.a1) (h2 : p.a2 = q.a2) (h3 : p.a3 = q.a3)
    (h4 : p.a4 = q.a4) (h5 : p.a5 = q.a5) : p = q := by
  have hsurj : Function.Surjective q.get := Finite.injective_iff_surjective.mp hq
  obtain ⟨k, hk⟩ := hsurj p.a0
  have hk0 : k = 0 := by
    fin_cases k
    · rfl
    · exfalso; have : p.get 0 = p.get 1 := by simp [P6.get, ← hk, h1]
      exact absurd (hp this) (by decide)
    · exfalso; have : p.get 0 = p.get 2 := by simp [P6.get, ← hk, h2]
      exact absurd (hp this) (by decide)
    · exfalso; have : p.get 0 = p.get 3 := by simp [P6.get, ← hk, h3]
      exact absurd (hp this) (by decide)
    · exfalso; have : p.get 0 = p.get 4 := by simp [P6.get, ← hk, h4]
      exact absurd (hp this) (by decide)
    · exfalso; have : p.get 0 = p.get 5 := by simp [P6.get, ← hk, h5]
      exact absurd (hp this) (by decide)
  subst hk0
  cases p; cases q
  simp [P6.get] at hk
  subst hk h1 h2 h3 h4 h5
  rfl

private def abPair : ℕ → P6 × P6
  | 0 => (P6.s0, P6.s1)
  | r + 1 => let x := abPair r; (x.1.comp x.2, x.2.comp x.1)

private lemma abPair_10 : abPair 10 = abPair 2 := by decide

private lemma abPair_add_eight (r : ℕ) (hr : 2 ≤ r) : abPair (r + 8) = abPair r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  induction k with
  | zero => exact abPair_10
  | succ k ih =>
    have h1 : 2 + (k + 1) + 8 = (2 + k + 8) + 1 := by omega
    have h2 : 2 + (k + 1) = (2 + k) + 1 := by omega
    rw [h1, h2]
    change (let x := abPair (2 + k + 8); (x.1.comp x.2, x.2.comp x.1)) =
      (let x := abPair (2 + k); (x.1.comp x.2, x.2.comp x.1))
    rw [ih (by omega)]

private lemma abPair_mod (r : ℕ) (hr : 2 ≤ r) : abPair r = abPair (2 + (r - 2) % 8) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hlt : r < 10
    · have : 2 + (r - 2) % 8 = r := by omega
      rw [this]
    · have h1 : r = (r - 8) + 8 := by omega
      rw [h1, abPair_add_eight (r - 8) (by omega), ih (r - 8) (by omega) (by omega)]
      congr 1
      omega

private def evalPair (ab : P6 × P6) (u : List Bool) : P6 :=
  u.foldl (fun acc b => acc.comp (if b then ab.2 else ab.1)) P6.id

private lemma evalPair_foldl_shift (ab : P6 × P6) (p : P6) (u : List Bool) :
    u.foldl (fun acc b => acc.comp (if b then ab.2 else ab.1)) p = p.comp (evalPair ab u) := by
  induction u generalizing p with
  | nil => simp [evalPair, P6.comp_id]
  | cons b bs ih =>
    simp only [evalPair, List.foldl_cons, P6.id_comp]
    rw [ih, ih (if b then ab.2 else ab.1), P6.comp_assoc]

private lemma evalPair_append (ab : P6 × P6) (u v : List Bool) :
    evalPair ab (u ++ v) = (evalPair ab u).comp (evalPair ab v) := by
  simp only [evalPair, List.foldl_append]
  exact evalPair_foldl_shift ab _ v

private lemma evalPair_muWord (r : ℕ) (u : List Bool) :
    evalPair (abPair r) (muWord u) = evalPair (abPair (r + 1)) u := by
  induction u with
  | nil => rfl
  | cons b bs ih =>
    have h1 : muWord (b :: bs) = [b, !b] ++ muWord bs := rfl
    have h2 : b :: bs = [b] ++ bs := rfl
    rw [h1, evalPair_append, ih, h2, evalPair_append]
    congr 1
    cases b <;> simp [evalPair, abPair, P6.id_comp]

private lemma evalPair_muIter (r : ℕ) (u : List Bool) :
    evalPair (abPair 0) (muIter r u) = evalPair (abPair r) u := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    rw [muIter, ih, evalPair_muWord]

private def pState : ℕ → P6
  | 0 => P6.id
  | n + 1 => (pState n).step (tm n)

private def pWord (n : ℕ) : Fin 6 := (pState n).a5

private lemma pState_inj (n : ℕ) : Function.Injective (pState n).get := by
  induction n with
  | zero => intro i j hij; fin_cases i <;> fin_cases j <;> simp [pState, P6.id, P6.get] at hij ⊢
  | succ n ih => exact P6.step_inj (tm n) ih

private lemma pState_add (n k : ℕ) :
    pState (n + k) = (pState n).comp (evalPair (abPair 0) (tmSlice n k)) := by
  induction k with
  | zero => simp [tmSlice, evalPair, P6.comp_id]
  | succ k ih =>
    rw [← Nat.add_assoc, pState, ih, P6.step_eq_comp]
    have hsl : tmSlice n (k + 1) = tmSlice n k ++ [tm (n + k)] := by
      simp [tmSlice, List.range_succ]
    rw [hsl, evalPair_append, P6.comp_assoc]
    congr 1
    cases tm (n + k) <;> rfl

private lemma pState_shift1 (n : ℕ) : (pState (n + 1)).a1 = (pState n).a2 := by
  rw [pState]; cases tm n <;> rfl
private lemma pState_shift2 (n : ℕ) : (pState (n + 1)).a2 = (pState n).a3 := by
  rw [pState]; cases tm n <;> rfl
private lemma pState_shift3 (n : ℕ) : (pState (n + 1)).a3 = (pState n).a4 := by
  rw [pState]; cases tm n <;> rfl
private lemma pState_shift4 (n : ℕ) : (pState (n + 1)).a4 = (pState n).a5 := by
  rw [pState]; cases tm n <;> rfl

private lemma pState_last5 (n : ℕ) :
    (pState (n + 4)).a1 = pWord n ∧
    (pState (n + 4)).a2 = pWord (n + 1) ∧
    (pState (n + 4)).a3 = pWord (n + 2) ∧
    (pState (n + 4)).a4 = pWord (n + 3) ∧
    (pState (n + 4)).a5 = pWord (n + 4) := by
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · rw [pState_shift1, pState_shift2, pState_shift3, pState_shift4]; rfl
  · rw [pState_shift2, pState_shift3, pState_shift4]; rfl
  · rw [pState_shift3, pState_shift4]; rfl
  · rw [pState_shift4]; rfl

private lemma pWord_five_distinct (n d : ℕ) (hd1 : 1 ≤ d) (hd4 : d ≤ 4) :
    pWord n ≠ pWord (n + d) := by
  have h5 := pState_last5 n
  have hinj := pState_inj (n + 4)
  have hne : ∀ a b : Fin 6, a ≠ b → (pState (n + 4)).get a ≠ (pState (n + 4)).get b :=
    fun a b hab heq => hab (hinj heq)
  interval_cases d
  · rw [← h5.1, ← h5.2.1]; exact hne 1 2 (by decide)
  · rw [← h5.1, ← h5.2.2.1]; exact hne 1 3 (by decide)
  · rw [← h5.1, ← h5.2.2.2.1]; exact hne 1 4 (by decide)
  · rw [← h5.1, ← h5.2.2.2.2]; exact hne 1 5 (by decide)

private lemma pState_eq_of_five (n m : ℕ)
    (h : ∀ j < 5, pWord (n + j) = pWord (m + j)) :
    pState (n + 4) = pState (m + 4) := by
  have hn := pState_last5 n
  have hm := pState_last5 m
  apply P6.eq_of_last5 (pState_inj (n + 4)) (pState_inj (m + 4))
  · rw [hn.1, hm.1]; exact h 0 (by omega)
  · rw [hn.2.1, hm.2.1]; exact h 1 (by omega)
  · rw [hn.2.2.1, hm.2.2.1]; exact h 2 (by omega)
  · rw [hn.2.2.2.1, hm.2.2.2.1]; exact h 3 (by omega)
  · rw [hn.2.2.2.2, hm.2.2.2.2]; exact h 4 (by omega)

private lemma tm_eq_of_pState_eq_pWord_eq (n m : ℕ)
    (hs : pState n = pState m) (hw : pWord (n + 1) = pWord (m + 1)) :
    tm n = tm m := by
  have h1 : pWord (n + 1) = (pState n).get (if tm n then 1 else 0) := by
    unfold pWord; rw [pState]; cases tm n <;> rfl
  have h2 : pWord (m + 1) = (pState m).get (if tm m then 1 else 0) := by
    unfold pWord; rw [pState]; cases tm m <;> rfl
  rw [h1, h2, hs] at hw
  have hinj := pState_inj m hw
  cases hn : tm n <;> cases hm : tm m <;> simp_all

private lemma pState_tm_of_rep (i p q : ℕ) (hq : 5 ≤ q)
    (h : ∀ j < q, pWord (i + j) = pWord (i + p + j)) :
    (∀ j ≤ q - 5, pState (i + 4 + j) = pState (i + p + 4 + j)) ∧
    (∀ j < q - 5, tm (i + 4 + j) = tm (i + p + 4 + j)) := by
  have hbase : pState (i + 4) = pState (i + p + 4) :=
    pState_eq_of_five i (i + p) (fun j hj => h j (by omega))
  have hst : ∀ j ≤ q - 5, pState (i + 4 + j) = pState (i + p + 4 + j) := by
    intro j
    induction j with
    | zero => intro _; simpa using hbase
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hw : pWord (i + 4 + j + 1) = pWord (i + p + 4 + j + 1) := by
        have := h (j + 5) (by omega)
        have e1 : i + (j + 5) = i + 4 + j + 1 := by omega
        have e2 : i + p + (j + 5) = i + p + 4 + j + 1 := by omega
        rw [e1, e2] at this
        exact this
      have htm := tm_eq_of_pState_eq_pWord_eq (i + 4 + j) (i + p + 4 + j) hprev hw
      have e1 : i + 4 + (j + 1) = (i + 4 + j) + 1 := by omega
      have e2 : i + p + 4 + (j + 1) = (i + p + 4 + j) + 1 := by omega
      rw [e1, e2, pState, pState, hprev, htm]
  refine ⟨hst, fun j hj => ?_⟩
  have hprev := hst j (by omega)
  have hw : pWord (i + 4 + j + 1) = pWord (i + p + 4 + j + 1) := by
    have := h (j + 5) (by omega)
    have e1 : i + (j + 5) = i + 4 + j + 1 := by omega
    have e2 : i + p + (j + 5) = i + p + 4 + j + 1 := by omega
    rw [e1, e2] at this
    exact this
  exact tm_eq_of_pState_eq_pWord_eq (i + 4 + j) (i + p + 4 + j) hprev hw

private lemma evalPair_eq_id_of_pState_eq (n p : ℕ) (h : pState n = pState (n + p)) :
    evalPair (abPair 0) (tmSlice n p) = P6.id := by
  rw [pState_add] at h
  apply P6.ext_get
  intro k
  have h1 : (pState n).get k = (pState n).get ((evalPair (abPair 0) (tmSlice n p)).get k) := by
    rw [← P6.get_comp, ← h]
  have h2 := pState_inj n h1
  rw [← h2]
  fin_cases k <;> rfl

private lemma evalPair_a5_of_pWord_eq (n p : ℕ) (h : pWord n = pWord (n + p)) :
    (evalPair (abPair 0) (tmSlice n p)).a5 = 5 := by
  unfold pWord at h
  rw [pState_add] at h
  have h1 : (pState n).get 5 = (pState n).get ((evalPair (abPair 0) (tmSlice n p)).a5) := by
    simpa [P6.get, P6.comp] using h
  exact (pState_inj n h1).symm

private def checkSmallQP (q p : ℕ) : Bool :=
  let ab := abPair 0
  (tmFacs (p + q - 1)).all fun u =>
    !(List.range q).all fun j =>
      (evalPair ab ((u.drop j).take p)).a5 == 5

private def checkNoId (r m : ℕ) : Bool :=
  let ab := abPair r
  (tmFacs m).all fun u => evalPair ab u != P6.id

private lemma chk_q2 : checkSmallQP 2 6 = true ∧ checkSmallQP 2 7 = true ∧ checkSmallQP 2 8 = true := by decide
private lemma chk_q3_a : checkSmallQP 3 5 = true ∧ checkSmallQP 3 6 = true ∧ checkSmallQP 3 7 = true ∧ checkSmallQP 3 8 = true := by decide
private lemma chk_q3_b : checkSmallQP 3 9 = true ∧ checkSmallQP 3 10 = true ∧ checkSmallQP 3 11 = true ∧ checkSmallQP 3 12 = true := by decide
private lemma chk_q4_a : checkSmallQP 4 6 = true ∧ checkSmallQP 4 7 = true ∧ checkSmallQP 4 8 = true ∧ checkSmallQP 4 9 = true := by decide
private lemma chk_q4_b : checkSmallQP 4 10 = true ∧ checkSmallQP 4 11 = true ∧ checkSmallQP 4 12 = true ∧ checkSmallQP 4 13 = true := by decide
private lemma chk_q4_c : checkSmallQP 4 14 = true ∧ checkSmallQP 4 15 = true ∧ checkSmallQP 4 16 = true := by decide

private lemma chk_r0_a : (List.range 7).all (fun k => checkNoId 0 (k + 5)) = true := by decide
private lemma chk_r0_b : (List.range 7).all (fun k => checkNoId 0 (k + 12)) = true := by decide
private lemma chk_r0_c : (List.range 7).all (fun k => checkNoId 0 (k + 19)) = true := by decide
private lemma chk_r0_d : (List.range 7).all (fun k => checkNoId 0 (k + 26)) = true := by decide

private lemma chk_r1_a : (List.range 11).all (fun k => checkNoId 1 (k + 1)) = true := by decide
private lemma chk_r1_b : (List.range 11).all (fun k => checkNoId 1 (k + 12)) = true := by decide

private lemma chk_r2 : (List.range 16).all (fun k => checkNoId 2 (k + 1)) = true := by decide
private lemma chk_r3 : (List.range 16).all (fun k => checkNoId 3 (k + 1)) = true := by decide
private lemma chk_r4 : (List.range 16).all (fun k => checkNoId 4 (k + 1)) = true := by decide
private lemma chk_r5 : (List.range 16).all (fun k => checkNoId 5 (k + 1)) = true := by decide
private lemma chk_r6 : (List.range 16).all (fun k => checkNoId 6 (k + 1)) = true := by decide
private lemma chk_r7 : (List.range 16).all (fun k => checkNoId 7 (k + 1)) = true := by decide
private lemma chk_r8 : (List.range 16).all (fun k => checkNoId 8 (k + 1)) = true := by decide
private lemma chk_r9 : (List.range 16).all (fun k => checkNoId 9 (k + 1)) = true := by decide

private def checkR2M17 : Bool :=
  let ab := abPair 2
  (tmFacs 19).all fun v =>
    !(v.getD 0 false == v.getD 17 false && v.getD 1 false == v.getD 18 false &&
      evalPair ab (v.take 17) == P6.id)

private lemma chk_r2_m17 : checkR2M17 = true := by decide

private lemma false_of_checkSmallQP (q p i : ℕ) (hpq : p + q - 1 ≤ 34) (_ : 1 ≤ q)
    (hchk : checkSmallQP q p = true)
    (hrep : ∀ j < q, pWord (i + j) = pWord (i + p + j)) : False := by
  unfold checkSmallQP at hchk
  rw [List.all_eq_true] at hchk
  have hmem := tmSlice_mem_tmFacs (p + q - 1) i hpq
  have h1 := hchk (tmSlice i (p + q - 1)) hmem
  have hall : ((List.range q).all fun j =>
      (evalPair (abPair 0) (((tmSlice i (p + q - 1)).drop j).take p)).a5 == 5) = true := by
    rw [List.all_eq_true]
    intro j hjmem
    rw [List.mem_range] at hjmem
    have hslice : ((tmSlice i (p + q - 1)).drop j).take p = tmSlice (i + j) p := by
      rw [tmSlice_drop, tmSlice_take (i + j) (p + q - 1 - j) p (by omega)]
    rw [hslice]
    have ha5 : (evalPair (abPair 0) (tmSlice (i + j) p)).a5 = 5 := by
      apply evalPair_a5_of_pWord_eq
      have := hrep j hjmem
      have e : i + p + j = i + j + p := by omega
      rw [e] at this
      exact this
    simp [ha5]
  simp [hall] at h1

private lemma false_of_checkNoId (r m q' : ℕ) (hm : m ≤ 34)
    (hchk : checkNoId r m = true)
    (hid : evalPair (abPair r) (tmSlice q' m) = P6.id) : False := by
  unfold checkNoId at hchk
  rw [List.all_eq_true] at hchk
  have h1 := hchk (tmSlice q' m) (tmSlice_mem_tmFacs m q' hm)
  simp [hid] at h1

private lemma checkNoId_r0 (p : ℕ) (hp5 : 5 ≤ p) (hp32 : p ≤ 32) : checkNoId 0 p = true := by
  by_cases h1 : p < 12
  · have h := List.all_eq_true.mp chk_r0_a (p - 5) (List.mem_range.mpr (by omega))
    have : p - 5 + 5 = p := by omega
    rwa [this] at h
  · by_cases h2 : p < 19
    · have h := List.all_eq_true.mp chk_r0_b (p - 12) (List.mem_range.mpr (by omega))
      have : p - 12 + 12 = p := by omega
      rwa [this] at h
    · by_cases h3 : p < 26
      · have h := List.all_eq_true.mp chk_r0_c (p - 19) (List.mem_range.mpr (by omega))
        have : p - 19 + 19 = p := by omega
        rwa [this] at h
      · have h := List.all_eq_true.mp chk_r0_d (p - 26) (List.mem_range.mpr (by omega))
        have : p - 26 + 26 = p := by omega
        rwa [this] at h

private lemma checkNoId_r1 (m : ℕ) (hm1 : 1 ≤ m) (hm22 : m ≤ 22) : checkNoId 1 m = true := by
  by_cases h1 : m < 12
  · have h := List.all_eq_true.mp chk_r1_a (m - 1) (List.mem_range.mpr (by omega))
    have : m - 1 + 1 = m := by omega
    rwa [this] at h
  · have h := List.all_eq_true.mp chk_r1_b (m - 12) (List.mem_range.mpr (by omega))
    have : m - 12 + 12 = m := by omega
    rwa [this] at h

private lemma checkNoId_r2_to_9 (r m : ℕ) (hr2 : 2 ≤ r) (hr9 : r ≤ 9) (hm1 : 1 ≤ m) (hm16 : m ≤ 16) :
    checkNoId r m = true := by
  have hmem : m - 1 ∈ List.range 16 := List.mem_range.mpr (by omega)
  have heq : m - 1 + 1 = m := by omega
  interval_cases r
  · have h := List.all_eq_true.mp chk_r2 (m - 1) hmem; rwa [heq] at h
  · have h := List.all_eq_true.mp chk_r3 (m - 1) hmem; rwa [heq] at h
  · have h := List.all_eq_true.mp chk_r4 (m - 1) hmem; rwa [heq] at h
  · have h := List.all_eq_true.mp chk_r5 (m - 1) hmem; rwa [heq] at h
  · have h := List.all_eq_true.mp chk_r6 (m - 1) hmem; rwa [heq] at h
  · have h := List.all_eq_true.mp chk_r7 (m - 1) hmem; rwa [heq] at h
  · have h := List.all_eq_true.mp chk_r8 (m - 1) hmem; rwa [heq] at h
  · have h := List.all_eq_true.mp chk_r9 (m - 1) hmem; rwa [heq] at h

private lemma pansiot6_rep_bound (i p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hrep : ∀ j < q, pWord (i + j) = pWord (i + p + j)) :
    5 ≤ p ∧ (p = 5 → q ≤ 2) ∧ (p ≠ 5 → 4 * q < p) := by
  have hp5 : 5 ≤ p := by
    by_contra hlt
    exact pWord_five_distinct i p hp (by omega) (by simpa using hrep 0 (by omega))
  have hp5q : p = 5 → q ≤ 2 := by
    intro hp5eq
    subst hp5eq
    by_contra hgt
    exact false_of_checkSmallQP 3 5 i (by omega) (by omega) chk_q3_a.1 (fun j hj => hrep j (by omega))
  refine ⟨hp5, hp5q, ?_⟩
  intro hne5
  by_contra hle
  have hple : p ≤ 4 * q := by omega
  by_cases hq1 : q = 1
  · omega
  · by_cases hq2 : q = 2
    · subst hq2
      have : p = 6 ∨ p = 7 ∨ p = 8 := by omega
      rcases this with rfl | rfl | rfl
      · exact false_of_checkSmallQP 2 6 i (by omega) (by omega) chk_q2.1 hrep
      · exact false_of_checkSmallQP 2 7 i (by omega) (by omega) chk_q2.2.1 hrep
      · exact false_of_checkSmallQP 2 8 i (by omega) (by omega) chk_q2.2.2 hrep
    · by_cases hq3 : q = 3
      · subst hq3
        have hp6 : 6 ≤ p := by omega
        have hp12 : p ≤ 12 := by omega
        interval_cases p
        · exact false_of_checkSmallQP 3 6 i (by omega) (by omega) chk_q3_a.2.1 hrep
        · exact false_of_checkSmallQP 3 7 i (by omega) (by omega) chk_q3_a.2.2.1 hrep
        · exact false_of_checkSmallQP 3 8 i (by omega) (by omega) chk_q3_a.2.2.2 hrep
        · exact false_of_checkSmallQP 3 9 i (by omega) (by omega) chk_q3_b.1 hrep
        · exact false_of_checkSmallQP 3 10 i (by omega) (by omega) chk_q3_b.2.1 hrep
        · exact false_of_checkSmallQP 3 11 i (by omega) (by omega) chk_q3_b.2.2.1 hrep
        · exact false_of_checkSmallQP 3 12 i (by omega) (by omega) chk_q3_b.2.2.2 hrep
      · by_cases hq4 : q = 4
        · subst hq4
          have hp6 : 6 ≤ p := by omega
          have hp16 : p ≤ 16 := by omega
          interval_cases p
          · exact false_of_checkSmallQP 4 6 i (by omega) (by omega) chk_q4_a.1 hrep
          · exact false_of_checkSmallQP 4 7 i (by omega) (by omega) chk_q4_a.2.1 hrep
          · exact false_of_checkSmallQP 4 8 i (by omega) (by omega) chk_q4_a.2.2.1 hrep
          · exact false_of_checkSmallQP 4 9 i (by omega) (by omega) chk_q4_a.2.2.2 hrep
          · exact false_of_checkSmallQP 4 10 i (by omega) (by omega) chk_q4_b.1 hrep
          · exact false_of_checkSmallQP 4 11 i (by omega) (by omega) chk_q4_b.2.1 hrep
          · exact false_of_checkSmallQP 4 12 i (by omega) (by omega) chk_q4_b.2.2.1 hrep
          · exact false_of_checkSmallQP 4 13 i (by omega) (by omega) chk_q4_b.2.2.2 hrep
          · exact false_of_checkSmallQP 4 14 i (by omega) (by omega) chk_q4_c.1 hrep
          · exact false_of_checkSmallQP 4 15 i (by omega) (by omega) chk_q4_c.2.1 hrep
          · exact false_of_checkSmallQP 4 16 i (by omega) (by omega) chk_q4_c.2.2 hrep
        · have hq5 : 5 ≤ q := by omega
          obtain ⟨hst, htm⟩ := pState_tm_of_rep i p q hq5 hrep
          set a0 := q - 5
          have htm' : ∀ j < a0, tm ((i + 4) + j) = tm ((i + 4) + p + j) := by
            intro j hj
            have e : (i + 4) + p + j = i + p + 4 + j := by omega
            rw [e]
            exact htm j hj
          obtain ⟨r, m, Lr, hm1, hpm, hLr3, ha0le, hr0, htmr⟩ := tm_rep_reduce a0 (i + 4) p hp htm'
          by_cases hr_zero : r = 0
          · subst hr_zero
            simp only [pow_zero, one_mul] at hpm ha0le
            have hp32 : p ≤ 32 := by omega
            have hst0 : pState (i + 4) = pState ((i + 4) + p) := by
              have := hst 0 (by omega)
              have e : i + p + 4 + 0 = (i + 4) + p := by omega
              simpa [e] using this
            have hid := evalPair_eq_id_of_pState_eq (i + 4) p hst0
            exact false_of_checkNoId 0 p (i + 4) (by omega) (checkNoId_r0 p hp5 hp32) hid
          · have hrge : 2 ^ r + 2 ≤ a0 := by
              rcases hr0 with h0 | hge
              · exact absurd h0 hr_zero
              · exact hge
            set q' := (i + 4 + 2 ^ r - 1) / 2 ^ r
            have hpow_pos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
            have hdiv : 2 ^ r * q' + (i + 4 + 2 ^ r - 1) % 2 ^ r = i + 4 + 2 ^ r - 1 :=
              Nat.div_add_mod (i + 4 + 2 ^ r - 1) (2 ^ r)
            have hmod : (i + 4 + 2 ^ r - 1) % 2 ^ r < 2 ^ r := Nat.mod_lt _ (by omega)
            have hq'_lo : i + 4 ≤ 2 ^ r * q' := by omega
            have hq'_hi : 2 ^ r * q' < i + 4 + 2 ^ r := by omega
            set d := 2 ^ r * q' - (i + 4)
            have hd_le : d ≤ a0 := by omega
            have hst_q' : pState (2 ^ r * q') = pState (2 ^ r * q' + p) := by
              have h1 := hst d hd_le
              have e1 : i + 4 + d = 2 ^ r * q' := by omega
              have e2 : i + p + 4 + d = 2 ^ r * q' + p := by omega
              rwa [e1, e2] at h1
            have hid0 : evalPair (abPair 0) (tmSlice (2 ^ r * q') (2 ^ r * m)) = P6.id := by
              rw [← hpm]
              exact evalPair_eq_id_of_pState_eq (2 ^ r * q') p hst_q'
            rw [← muIter_tmSlice, evalPair_muIter] at hid0
            by_cases hr1 : r = 1
            · subst hr1
              simp only [pow_one] at hpm ha0le
              have hm22 : m ≤ 22 := by omega
              exact false_of_checkNoId 1 m q' (by omega) (checkNoId_r1 m hm1 hm22) hid0
            · have hr2 : 2 ≤ r := by omega
              by_cases hm16 : m ≤ 16
              · have hmod := abPair_mod r hr2
                rw [hmod] at hid0
                have h29 : 2 ≤ 2 + (r - 2) % 8 ∧ 2 + (r - 2) % 8 ≤ 9 := by omega
                exact false_of_checkNoId (2 + (r - 2) % 8) m q' (by omega)
                  (checkNoId_r2_to_9 (2 + (r - 2) % 8) m h29.1 h29.2 hm1 hm16) hid0
              · have hm17 : 17 ≤ m := by omega
                by_cases hr2eq : r = 2
                · subst hr2eq
                  have ha0_12 : a0 ≤ 12 := by
                    have : 2 ^ 2 = 4 := by norm_num
                    omega
                  have hm17_eq : m = 17 := by
                    have : 2 ^ 2 = 4 := by norm_num
                    omega
                  subst hm17_eq
                  have ha0_eq : a0 = 12 := by
                    have : 2 ^ 2 = 4 := by norm_num
                    omega
                  have hLr_eq : Lr = 3 := by
                    have : 2 ^ 2 = 4 := by norm_num
                    omega
                  have hq'_cases : q' = (i + 4) / 2 ^ 2 ∨ q' = (i + 4) / 2 ^ 2 + 1 := by
                    have : 2 ^ 2 = 4 := by norm_num
                    omega
                  have htm0 : tm q' = tm (q' + 17) := by
                    rcases hq'_cases with hq0 | hq1'
                    · rw [hq0]; simpa using htmr 0 (by omega)
                    · rw [hq1']; exact htmr 1 (by omega)
                  have htm1 : tm (q' + 1) = tm (q' + 18) := by
                    rcases hq'_cases with hq0 | hq1'
                    · rw [hq0]; simpa [Nat.add_assoc] using htmr 1 (by omega)
                    · rw [hq1']
                      have := htmr 2 (by omega)
                      have e1 : (i + 4) / 2 ^ 2 + 1 + 1 = (i + 4) / 2 ^ 2 + 2 := by omega
                      have e2 : (i + 4) / 2 ^ 2 + 1 + 18 = (i + 4) / 2 ^ 2 + 17 + 2 := by omega
                      rw [e1, e2]; exact this
                  have hchk := List.all_eq_true.mp chk_r2_m17 (tmSlice q' 19) (tmSlice_mem_tmFacs 19 q' (by omega))
                  rw [tmSlice_take q' 19 17 (by omega), tmSlice_getD q' 19 0 (by omega),
                      tmSlice_getD q' 19 17 (by omega), tmSlice_getD q' 19 1 (by omega),
                      tmSlice_getD q' 19 18 (by omega)] at hchk
                  simp only [Nat.add_zero] at hchk
                  simp [htm0, htm1, hid0] at hchk
                · have hr3 : 3 ≤ r := by omega
                  have hpow8 : 8 ≤ 2 ^ r := by
                    calc 8 = 2 ^ 3 := by norm_num
                      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr3
                  have h3pow : 2 ^ r * Lr ≤ 3 * 2 ^ r := by
                    calc 2 ^ r * Lr ≤ 2 ^ r * 3 := Nat.mul_le_mul_left _ hLr3
                      _ = 3 * 2 ^ r := by ring
                  have h17pow : 17 * 2 ^ r ≤ p := by
                    calc 17 * 2 ^ r = 2 ^ r * 17 := by ring
                      _ ≤ 2 ^ r * m := Nat.mul_le_mul_left _ hm17
                      _ = p := hpm.symm
                  omega

end Pansiot6

section BinaryMorphisms

private def g1Bit (a : Fin 6) (k : ℕ) : Bool :=
  match a.1 with
  | 0 => match k with | 1|2|3|4|5|7 => true | _ => false
  | 1 => match k with | 4|7 => true | _ => false
  | 2 => match k with | 0|1|5|6 => true | _ => false
  | 3 => match k with | 0|3 => true | _ => false
  | 4 => match k with | 0|1|2|4|6 => true | _ => false
  | _ => match k with | 0|2|3|4|5 => true | _ => false

private def phase1 (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) : ℕ :=
  (cond b8 (cond b5 (cond b6 (cond b7 (cond b4 5 (cond b2 (cond b3 (cond b1 2 5) (cond b0 4 (cond b1 4 2))) (cond b3 (cond b0 (cond b1 5 4) 5) 4))) (cond b4 (cond b2 (cond b1 4 7) 4) (cond b2 2 0))) (cond b2 (cond b3 (cond b4 0 3) (cond b0 3 2)) (cond b1 (cond b0 1 3) (cond b4 1 (cond b7 3 7))))) (cond b6 (cond b7 (cond b3 (cond b0 (cond b2 (cond b4 1 2) 4) (cond b4 2 (cond b1 3 (cond b2 3 1)))) (cond b4 (cond b1 (cond b2 4 3) 4) (cond b0 3 2))) (cond b2 (cond b3 6 (cond b1 0 2)) (cond b1 2 (cond b4 2 1)))) (cond b7 (cond b2 (cond b0 (cond b1 2 (cond b3 6 2)) (cond b3 (cond b4 1 6) 1)) (cond b1 2 (cond b3 2 0))) (cond b4 (cond b1 (cond b2 1 5) 5) (cond b0 (cond b1 4 (cond b2 4 0)) (cond b1 4 (cond b2 1 4))))))) (cond b4 (cond b1 (cond b2 (cond b3 (cond b5 0 1) (cond b0 (cond b5 3 (cond b6 0 3)) (cond b5 6 4))) (cond b0 (cond b7 (cond b5 5 4) (cond b5 (cond b6 7 4) 7)) (cond b3 (cond b7 6 7) (cond b5 3 7)))) (cond b6 (cond b5 6 2) (cond b5 (cond b7 (cond b3 5 1) (cond b2 (cond b3 0 4) (cond b0 (cond b3 4 1) 4))) (cond b7 (cond b0 4 0) 2)))) (cond b7 (cond b6 (cond b5 (cond b2 (cond b0 (cond b3 2 3) (cond b3 3 2)) 3) (cond b1 (cond b2 (cond b3 2 7) 2) 1)) (cond b3 (cond b2 7 1) (cond b2 (cond b0 5 1) 5))) (cond b3 (cond b0 (cond b2 (cond b1 2 5) (cond b6 5 (cond b1 1 0))) (cond b6 (cond b5 3 5) 3)) (cond b0 (cond b1 (cond b2 3 0) (cond b2 6 (cond b5 3 (cond b6 6 3)))) (cond b1 (cond b2 6 (cond b6 6 2)) (cond b5 (cond b6 2 6) (cond b2 1 6))))))))

private def pair1Bit (a b : Fin 6) (k : ℕ) : Bool :=
  cond (Nat.blt k 8) (g1Bit a k) (g1Bit b (k - 8))

private lemma g1_prefix3_inj : ∀ a b : Fin 6,
    (g1Bit a 0 = g1Bit b 0 ∧ g1Bit a 1 = g1Bit b 1 ∧ g1Bit a 2 = g1Bit b 2) → a = b := by
  decide

private lemma g1_suffix3_inj : ∀ a b : Fin 6,
    (g1Bit a 5 = g1Bit b 5 ∧ g1Bit a 6 = g1Bit b 6 ∧ g1Bit a 7 = g1Bit b 7) → a = b := by
  decide

private lemma g1_phase_sync : ∀ a b : Fin 6, a ≠ b → ∀ r : Fin 8,
    phase1 (pair1Bit a b r.1) (pair1Bit a b (r.1 + 1)) (pair1Bit a b (r.1 + 2))
      (pair1Bit a b (r.1 + 3)) (pair1Bit a b (r.1 + 4)) (pair1Bit a b (r.1 + 5))
      (pair1Bit a b (r.1 + 6)) (pair1Bit a b (r.1 + 7)) (pair1Bit a b (r.1 + 8)) = r.1 := by
  decide

private def w1Bool (n : ℕ) : Bool := g1Bit (pWord (n / 8)) (n % 8)
private def w1 (n : ℕ) : Fin 2 := if w1Bool n then 1 else 0

private lemma w1Bool_eq_pair1Bit (m r j : ℕ) (hr : r < 8) (hj : j ≤ 8) :
    w1Bool (8 * m + r + j) = pair1Bit (pWord m) (pWord (m + 1)) (r + j) := by
  unfold w1Bool pair1Bit
  by_cases hlt : r + j < 8
  · have hblt : Nat.blt (r + j) 8 = true := by
      simp [Nat.blt, Nat.ble_eq]; omega
    rw [hblt, cond_true]
    have hd : (8 * m + r + j) / 8 = m := by omega
    have hm : (8 * m + r + j) % 8 = r + j := by omega
    rw [hd, hm]
  · have hblt : Nat.blt (r + j) 8 = false := by
      rw [Bool.eq_false_iff]; simp [Nat.blt, Nat.ble_eq]; omega
    rw [hblt, cond_false]
    have hd : (8 * m + r + j) / 8 = m + 1 := by omega
    have hm : (8 * m + r + j) % 8 = r + j - 8 := by omega
    rw [hd, hm]

private lemma w1_no_3half_ge9 (i P U : ℕ) (hU : 9 ≤ U) (hP1 : 1 ≤ P) (hP2 : P < 2 * U)
    (hrep : ∀ j < U, w1 (i + j) = w1 (i + P + j)) : False := by
  have hrepB : ∀ j < U, w1Bool (i + j) = w1Bool (i + P + j) := by
    intro j hj
    have h := hrep j hj
    unfold w1 at h
    cases ha : w1Bool (i + j) <;> cases hb : w1Bool (i + P + j) <;> simp_all
  have hdiv8 : 8 ∣ P := by
    set m1 := i / 8
    set r1 := i % 8
    set m2 := (i + P) / 8
    set r2 := (i + P) % 8
    have hr1 : r1 < 8 := Nat.mod_lt _ (by omega)
    have hr2 : r2 < 8 := Nat.mod_lt _ (by omega)
    have hne1 : pWord m1 ≠ pWord (m1 + 1) := pWord_five_distinct m1 1 (by omega) (by omega)
    have hne2 : pWord m2 ≠ pWord (m2 + 1) := pWord_five_distinct m2 1 (by omega) (by omega)
    have hs1 := g1_phase_sync (pWord m1) (pWord (m1 + 1)) hne1 ⟨r1, hr1⟩
    have hs2 := g1_phase_sync (pWord m2) (pWord (m2 + 1)) hne2 ⟨r2, hr2⟩
    have heq : ∀ j ≤ 8, pair1Bit (pWord m1) (pWord (m1 + 1)) (r1 + j) =
        pair1Bit (pWord m2) (pWord (m2 + 1)) (r2 + j) := by
      intro j hj
      rw [← w1Bool_eq_pair1Bit m1 r1 j hr1 hj, ← w1Bool_eq_pair1Bit m2 r2 j hr2 hj]
      have e1 : 8 * m1 + r1 + j = i + j := by omega
      have e2 : 8 * m2 + r2 + j = i + P + j := by omega
      rw [e1, e2]
      exact hrepB j (by omega)
    have hr12 : r1 = r2 := by
      dsimp only at hs1 hs2
      have h0 := heq 0 (by omega)
      have h1 := heq 1 (by omega)
      have h2 := heq 2 (by omega)
      have h3 := heq 3 (by omega)
      have h4 := heq 4 (by omega)
      have h5 := heq 5 (by omega)
      have h6 := heq 6 (by omega)
      have h7 := heq 7 (by omega)
      have h8 := heq 8 (by omega)
      simp only [Nat.add_zero] at h0
      rw [← hs1, ← hs2, h0, h1, h2, h3, h4, h5, h6, h7, h8]
    omega
  obtain ⟨p, hPp⟩ := hdiv8
  have hp1 : 1 ≤ p := by omega
  set mL := if i % 8 ≤ 5 then i / 8 else i / 8 + 1
  set k := (i + U - 1) / 8
  set mR := if (i + U - 1) % 8 ≥ 2 then k else k - 1
  have hmL_hi : 8 * mL ≤ i + 2 := by dsimp only [mL]; split_ifs <;> omega
  have hmR_lo : i + U - 2 ≤ 8 * (mR + 1) := by dsimp only [mR, k]; split_ifs <;> omega
  set q := mR + 1 - mL
  have hq1 : 1 ≤ q := by omega
  have h8q : U - 4 ≤ 8 * q := by omega
  have hpword_rep : ∀ j < q, pWord (mL + j) = pWord (mL + p + j) := by
    intro j hj
    set m := mL + j
    have hm_le : m ≤ mR := by omega
    by_cases hfirst : m = i / 8
    · have hr5 : i % 8 ≤ 5 := by
        by_contra hgt
        have : mL = i / 8 + 1 := by simp [mL, show ¬ i % 8 ≤ 5 by omega]
        omega
      apply g1_suffix3_inj
      refine ⟨?_, ?_, ?_⟩
      · have hd : 8 * m + 5 - i < U := by omega
        have h := hrepB (8 * m + 5 - i) hd
        have e1 : i + (8 * m + 5 - i) = 8 * m + 5 := by omega
        have e2 : i + P + (8 * m + 5 - i) = 8 * (m + p) + 5 := by omega
        rw [e1, e2] at h
        unfold w1Bool at h
        have d1 : (8 * m + 5) / 8 = m := by omega
        have o1 : (8 * m + 5) % 8 = 5 := by omega
        have d2 : (8 * (m + p) + 5) / 8 = m + p := by omega
        have o2 : (8 * (m + p) + 5) % 8 = 5 := by omega
        rw [d1, o1, d2, o2] at h
        have em : mL + p + j = m + p := by omega
        rw [em]; exact h
      · have hd : 8 * m + 6 - i < U := by omega
        have h := hrepB (8 * m + 6 - i) hd
        have e1 : i + (8 * m + 6 - i) = 8 * m + 6 := by omega
        have e2 : i + P + (8 * m + 6 - i) = 8 * (m + p) + 6 := by omega
        rw [e1, e2] at h
        unfold w1Bool at h
        have d1 : (8 * m + 6) / 8 = m := by omega
        have o1 : (8 * m + 6) % 8 = 6 := by omega
        have d2 : (8 * (m + p) + 6) / 8 = m + p := by omega
        have o2 : (8 * (m + p) + 6) % 8 = 6 := by omega
        rw [d1, o1, d2, o2] at h
        have em : mL + p + j = m + p := by omega
        rw [em]; exact h
      · have hd : 8 * m + 7 - i < U := by omega
        have h := hrepB (8 * m + 7 - i) hd
        have e1 : i + (8 * m + 7 - i) = 8 * m + 7 := by omega
        have e2 : i + P + (8 * m + 7 - i) = 8 * (m + p) + 7 := by omega
        rw [e1, e2] at h
        unfold w1Bool at h
        have d1 : (8 * m + 7) / 8 = m := by omega
        have o1 : (8 * m + 7) % 8 = 7 := by omega
        have d2 : (8 * (m + p) + 7) / 8 = m + p := by omega
        have o2 : (8 * (m + p) + 7) % 8 = 7 := by omega
        rw [d1, o1, d2, o2] at h
        have em : mL + p + j = m + p := by omega
        rw [em]; exact h
    · have hge_i : i ≤ 8 * m := by
        have hmge : i / 8 ≤ m := by dsimp only [m, mL]; split_ifs <;> omega
        omega
      have hle_end : 8 * m + 2 < i + U := by
        dsimp only [mR, k] at hm_le
        split_ifs at hm_le <;> omega
      apply g1_prefix3_inj
      refine ⟨?_, ?_, ?_⟩
      · have hd : 8 * m + 0 - i < U := by omega
        have h := hrepB (8 * m + 0 - i) hd
        have e1 : i + (8 * m + 0 - i) = 8 * m + 0 := by omega
        have e2 : i + P + (8 * m + 0 - i) = 8 * (m + p) + 0 := by omega
        rw [e1, e2] at h
        unfold w1Bool at h
        have d1 : (8 * m + 0) / 8 = m := by omega
        have o1 : (8 * m + 0) % 8 = 0 := by omega
        have d2 : (8 * (m + p) + 0) / 8 = m + p := by omega
        have o2 : (8 * (m + p) + 0) % 8 = 0 := by omega
        rw [d1, o1, d2, o2] at h
        have em : mL + p + j = m + p := by omega
        rw [em]; exact h
      · have hd : 8 * m + 1 - i < U := by omega
        have h := hrepB (8 * m + 1 - i) hd
        have e1 : i + (8 * m + 1 - i) = 8 * m + 1 := by omega
        have e2 : i + P + (8 * m + 1 - i) = 8 * (m + p) + 1 := by omega
        rw [e1, e2] at h
        unfold w1Bool at h
        have d1 : (8 * m + 1) / 8 = m := by omega
        have o1 : (8 * m + 1) % 8 = 1 := by omega
        have d2 : (8 * (m + p) + 1) / 8 = m + p := by omega
        have o2 : (8 * (m + p) + 1) % 8 = 1 := by omega
        rw [d1, o1, d2, o2] at h
        have em : mL + p + j = m + p := by omega
        rw [em]; exact h
      · have hd : 8 * m + 2 - i < U := by omega
        have h := hrepB (8 * m + 2 - i) hd
        have e1 : i + (8 * m + 2 - i) = 8 * m + 2 := by omega
        have e2 : i + P + (8 * m + 2 - i) = 8 * (m + p) + 2 := by omega
        rw [e1, e2] at h
        unfold w1Bool at h
        have d1 : (8 * m + 2) / 8 = m := by omega
        have o1 : (8 * m + 2) % 8 = 2 := by omega
        have d2 : (8 * (m + p) + 2) / 8 = m + p := by omega
        have o2 : (8 * (m + p) + 2) % 8 = 2 := by omega
        rw [d1, o1, d2, o2] at h
        have em : mL + p + j = m + p := by omega
        rw [em]; exact h
  obtain ⟨_, hp5q, hne5q⟩ := pansiot6_rep_bound mL p q hp1 hq1 hpword_rep
  by_cases hp5 : p = 5
  · have hq2 := hp5q hp5
    omega
  · have h4q := hne5q hp5
    omega

-- Second binary morphism g2: L = 12, S = 12, p_max = 4, s_max = 4, avoids abcbabc
private def g2Code : Fin 6 → ℕ
  | ⟨0, _⟩ => 506
  | ⟨1, _⟩ => 1974
  | ⟨2, _⟩ => 1492
  | ⟨3, _⟩ => 222
  | ⟨4, _⟩ => 1660
  | ⟨5, _⟩ => 850

private def g2Bit (a : Fin 6) (k : ℕ) : Bool :=
  match a.1 with
  | 0 => match k with | 1|3|4|5|6|7|8 => true | _ => false
  | 1 => match k with | 1|2|4|5|7|8|9|10 => true | _ => false
  | 2 => match k with | 2|4|6|7|8|10 => true | _ => false
  | 3 => match k with | 1|2|3|4|6|7 => true | _ => false
  | 4 => match k with | 2|3|4|5|6|9|10 => true | _ => false
  | _ => match k with | 1|4|6|8|9 => true | _ => false

private lemma g2Bit_eq_code_bit : ∀ (a : Fin 6) (k : Fin 12),
    g2Bit a k.1 = Nat.beq ((g2Code a / 2 ^ k.1) % 2) 1 := by
  decide

private lemma g2Code_lt : ∀ a : Fin 6, g2Code a < 2 ^ 12 := by decide

private def phase2 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Bool) : ℕ :=
  (cond b0 (cond b3 (cond b1 (cond b4 (cond b7 (cond b2 2 1) (cond b9 4 (cond b6 4 (cond b2 (cond b5 3 4) 3)))) (cond b9 (cond b6 7 (cond b7 7 5)) (cond b7 3 (cond b5 1 5)))) (cond b5 (cond b6 (cond b2 (cond b4 1 2) 10) (cond b2 5 1)) (cond b2 (cond b4 4 (cond b8 6 (cond b7 6 4))) (cond b6 10 6)))) (cond b2 (cond b5 (cond b4 (cond b10 4 (cond b9 4 2)) (cond b8 8 4)) (cond b6 8 6)) (cond b4 (cond b6 (cond b1 9 (cond b7 (cond b9 9 10) 10)) (cond b7 9 5)) (cond b5 (cond b7 (cond b8 (cond b10 8 9) 9) 8) (cond b6 (cond b8 (cond b9 (cond b11 7 8) 8) 7) (cond b9 (cond b1 (cond b7 (cond b8 7 (cond b10 6 7)) 6) 7) 6)))))) (cond b1 (cond b3 (cond b10 (cond b2 (cond b4 6 5) (cond b5 3 5)) (cond b11 (cond b2 (cond b4 2 5) (cond b5 3 5)) (cond b9 1 (cond b7 0 2)))) (cond b4 (cond b2 (cond b6 3 0) (cond b7 9 0)) (cond b5 (cond b2 8 9) (cond b6 (cond b9 7 8) (cond b7 7 5))))) (cond b2 (cond b4 (cond b10 0 (cond b5 11 2)) (cond b5 11 7)) (cond b3 (cond b5 (cond b11 11 10) 10) (cond b4 (cond b6 (cond b7 (cond b9 9 10) 10) 9) (cond b7 (cond b5 (cond b6 9 (cond b8 8 9)) 8) 8))))))

private def pair2Bit (a b : Fin 6) (k : ℕ) : Bool :=
  cond (Nat.blt k 12) (g2Bit a k) (g2Bit b (k - 12))

private lemma g2_prefix4_inj : ∀ a b : Fin 6,
    (g2Bit a 0 = g2Bit b 0 ∧ g2Bit a 1 = g2Bit b 1 ∧ g2Bit a 2 = g2Bit b 2 ∧ g2Bit a 3 = g2Bit b 3) →
    a = b := by
  decide

private lemma g2_suffix4_inj : ∀ a b : Fin 6,
    (g2Bit a 8 = g2Bit b 8 ∧ g2Bit a 9 = g2Bit b 9 ∧ g2Bit a 10 = g2Bit b 10 ∧ g2Bit a 11 = g2Bit b 11) →
    a = b := by
  decide

private lemma g2_phase_sync : ∀ a b : Fin 6, a ≠ b → ∀ r : Fin 12,
    phase2 (pair2Bit a b r.1) (pair2Bit a b (r.1 + 1)) (pair2Bit a b (r.1 + 2))
      (pair2Bit a b (r.1 + 3)) (pair2Bit a b (r.1 + 4)) (pair2Bit a b (r.1 + 5))
      (pair2Bit a b (r.1 + 6)) (pair2Bit a b (r.1 + 7)) (pair2Bit a b (r.1 + 8))
      (pair2Bit a b (r.1 + 9)) (pair2Bit a b (r.1 + 10)) (pair2Bit a b (r.1 + 11)) = r.1 := by
  decide

private def w2Bool (n : ℕ) : Bool := g2Bit (pWord (n / 12)) (n % 12)
private def w2 (n : ℕ) : Fin 2 := if w2Bool n then 1 else 0

private lemma w2Bool_eq_pair2Bit (m r j : ℕ) (hr : r < 12) (hj : j ≤ 11) :
    w2Bool (12 * m + r + j) = pair2Bit (pWord m) (pWord (m + 1)) (r + j) := by
  unfold w2Bool pair2Bit
  by_cases hlt : r + j < 12
  · have hblt : Nat.blt (r + j) 12 = true := by
      simp [Nat.blt, Nat.ble_eq]; omega
    rw [hblt, cond_true]
    have hd : (12 * m + r + j) / 12 = m := by omega
    have hm : (12 * m + r + j) % 12 = r + j := by omega
    rw [hd, hm]
  · have hblt : Nat.blt (r + j) 12 = false := by
      rw [Bool.eq_false_iff]; simp [Nat.blt, Nat.ble_eq]; omega
    rw [hblt, cond_false]
    have hd : (12 * m + r + j) / 12 = m + 1 := by omega
    have hm : (12 * m + r + j) % 12 = r + j - 12 := by omega
    rw [hd, hm]

private lemma w2_no_3half_ge12 (i P U : ℕ) (hU : 12 ≤ U) (hP1 : 1 ≤ P) (hP2 : P < 2 * U)
    (hrep : ∀ j < U, w2 (i + j) = w2 (i + P + j)) : False := by
  have hrepB : ∀ j < U, w2Bool (i + j) = w2Bool (i + P + j) := by
    intro j hj
    have h := hrep j hj
    unfold w2 at h
    cases ha : w2Bool (i + j) <;> cases hb : w2Bool (i + P + j) <;> simp_all
  have hdiv12 : 12 ∣ P := by
    set m1 := i / 12
    set r1 := i % 12
    set m2 := (i + P) / 12
    set r2 := (i + P) % 12
    have hr1 : r1 < 12 := Nat.mod_lt _ (by omega)
    have hr2 : r2 < 12 := Nat.mod_lt _ (by omega)
    have hne1 : pWord m1 ≠ pWord (m1 + 1) := pWord_five_distinct m1 1 (by omega) (by omega)
    have hne2 : pWord m2 ≠ pWord (m2 + 1) := pWord_five_distinct m2 1 (by omega) (by omega)
    have hs1 := g2_phase_sync (pWord m1) (pWord (m1 + 1)) hne1 ⟨r1, hr1⟩
    have hs2 := g2_phase_sync (pWord m2) (pWord (m2 + 1)) hne2 ⟨r2, hr2⟩
    have heq : ∀ j ≤ 11, pair2Bit (pWord m1) (pWord (m1 + 1)) (r1 + j) =
        pair2Bit (pWord m2) (pWord (m2 + 1)) (r2 + j) := by
      intro j hj
      rw [← w2Bool_eq_pair2Bit m1 r1 j hr1 hj, ← w2Bool_eq_pair2Bit m2 r2 j hr2 hj]
      have e1 : 12 * m1 + r1 + j = i + j := by omega
      have e2 : 12 * m2 + r2 + j = i + P + j := by omega
      rw [e1, e2]
      exact hrepB j (by omega)
    have hr12 : r1 = r2 := by
      dsimp only at hs1 hs2
      have h0 := heq 0 (by omega)
      have h1 := heq 1 (by omega)
      have h2 := heq 2 (by omega)
      have h3 := heq 3 (by omega)
      have h4 := heq 4 (by omega)
      have h5 := heq 5 (by omega)
      have h6 := heq 6 (by omega)
      have h7 := heq 7 (by omega)
      have h8 := heq 8 (by omega)
      have h9 := heq 9 (by omega)
      have h10 := heq 10 (by omega)
      have h11 := heq 11 (by omega)
      simp only [Nat.add_zero] at h0
      rw [← hs1, ← hs2, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    omega
  obtain ⟨p, hPp⟩ := hdiv12
  have hp1 : 1 ≤ p := by omega
  set mL := if i % 12 ≤ 8 then i / 12 else i / 12 + 1
  set k := (i + U - 1) / 12
  set mR := if (i + U - 1) % 12 ≥ 3 then k else k - 1
  have hmL_hi : 12 * mL ≤ i + 3 := by dsimp only [mL]; split_ifs <;> omega
  have hmR_lo : i + U - 3 ≤ 12 * (mR + 1) := by dsimp only [mR, k]; split_ifs <;> omega
  set q := mR + 1 - mL
  have hq1 : 1 ≤ q := by omega
  have h12q : U - 6 ≤ 12 * q := by omega
  have hpword_rep : ∀ j < q, pWord (mL + j) = pWord (mL + p + j) := by
    intro j hj
    set m := mL + j
    have hm_le : m ≤ mR := by omega
    have hbit : ∀ t < 12, i ≤ 12 * m + t → 12 * m + t < i + U →
        g2Bit (pWord m) t = g2Bit (pWord (mL + p + j)) t := by
      intro t ht hlo hhi
      have hd : 12 * m + t - i < U := by omega
      have h := hrepB (12 * m + t - i) hd
      have e1 : i + (12 * m + t - i) = 12 * m + t := by omega
      have e2 : i + P + (12 * m + t - i) = 12 * (m + p) + t := by omega
      rw [e1, e2] at h
      unfold w2Bool at h
      have d1 : (12 * m + t) / 12 = m := by omega
      have o1 : (12 * m + t) % 12 = t := by omega
      have d2 : (12 * (m + p) + t) / 12 = m + p := by omega
      have o2 : (12 * (m + p) + t) % 12 = t := by omega
      rw [d1, o1, d2, o2] at h
      have em : mL + p + j = m + p := by omega
      rw [em]; exact h
    by_cases hfirst : m = i / 12
    · have hr8 : i % 12 ≤ 8 := by
        by_contra hgt
        have : mL = i / 12 + 1 := by simp [mL, show ¬ i % 12 ≤ 8 by omega]
        omega
      apply g2_suffix4_inj
      exact ⟨hbit 8 (by omega) (by omega) (by omega),
             hbit 9 (by omega) (by omega) (by omega),
             hbit 10 (by omega) (by omega) (by omega),
             hbit 11 (by omega) (by omega) (by omega)⟩
    · have hge_i : i ≤ 12 * m := by
        have hmge : i / 12 ≤ m := by dsimp only [m, mL]; split_ifs <;> omega
        omega
      have hle_end : 12 * m + 3 < i + U := by
        dsimp only [mR, k] at hm_le
        split_ifs at hm_le <;> omega
      apply g2_prefix4_inj
      exact ⟨hbit 0 (by omega) (by omega) (by omega),
             hbit 1 (by omega) (by omega) (by omega),
             hbit 2 (by omega) (by omega) (by omega),
             hbit 3 (by omega) (by omega) (by omega)⟩
  obtain ⟨_, hp5q, hne5q⟩ := pansiot6_rep_bound mL p q hp1 hq1 hpword_rep
  by_cases hp5 : p = 5
  · have hq2 := hp5q hp5
    omega
  · have h4q := hne5q hp5
    omega

-- GMP-accelerated short abcbabc check for w2 (3 <= lx <= 11)
private def sliceEqNat (val p1 p2 lx : ℕ) : Bool :=
  let m := 2 ^ lx
  Nat.beq ((val / 2 ^ p1) % m) ((val / 2 ^ p2) % m)

private def hasAbcbabcNat (val r lx lb : ℕ) : Bool :=
  sliceEqNat val r (r + lx + lb) lx &&
    (List.range (lx - lb - 1)).any fun d => sliceEqNat val (r + 1 + d) (r + lx) lb

private def noAbcbabcTripleNat (a b c : Fin 6) : Bool :=
  let val := g2Code a + 4096 * g2Code b + 16777216 * g2Code c
  (List.range 12).all fun r =>
    (List.range 9).all fun dlx =>
      let lx := dlx + 3
      (List.range (lx - 2)).all fun dlb =>
        let lb := dlb + 1
        cond (Nat.ble (r + 2 * lx + lb) 36) (!hasAbcbabcNat val r lx lb) true

private def quadTailCases : List (ℕ × ℕ × ℕ) :=
  [(6, 11, 9), (7, 11, 8), (7, 11, 9), (8, 11, 7), (8, 11, 8), (8, 11, 9), (9, 10, 8), (9, 11, 6), (9, 11, 7), (9, 11, 8), (9, 11, 9), (10, 10, 7), (10, 10, 8), (10, 11, 5), (10, 11, 6), (10, 11, 7), (10, 11, 8), (10, 11, 9), (11, 10, 6), (11, 10, 7), (11, 10, 8), (11, 11, 4), (11, 11, 5), (11, 11, 6), (11, 11, 7), (11, 11, 8), (11, 11, 9)]

private def noAbcbabcQuadNat (a b c d : Fin 6) : Bool :=
  let val := g2Code a + 4096 * g2Code b + 16777216 * g2Code c + 68719476736 * g2Code d
  quadTailCases.all fun t => !hasAbcbabcNat val t.1 t.2.1 t.2.2

private def checkTripleForA (a : Fin 6) : Bool :=
  (List.finRange 6).all fun b =>
    cond (Nat.beq a.1 b.1) true <|
      (List.finRange 6).all fun c =>
        cond (Nat.beq a.1 c.1 || Nat.beq b.1 c.1) true (noAbcbabcTripleNat a b c)

private def checkQuadForA (a : Fin 6) : Bool :=
  (List.finRange 6).all fun b =>
    cond (Nat.beq a.1 b.1) true <|
      (List.finRange 6).all fun c =>
        cond (Nat.beq a.1 c.1 || Nat.beq b.1 c.1) true <|
          (List.finRange 6).all fun d =>
            cond (Nat.beq a.1 d.1 || Nat.beq b.1 d.1 || Nat.beq c.1 d.1) true
              (noAbcbabcQuadNat a b c d)

private lemma g2_triple_0 : checkTripleForA 0 = true := by decide
private lemma g2_triple_1 : checkTripleForA 1 = true := by decide
private lemma g2_triple_2 : checkTripleForA 2 = true := by decide
private lemma g2_triple_3 : checkTripleForA 3 = true := by decide
private lemma g2_triple_4 : checkTripleForA 4 = true := by decide
private lemma g2_triple_5 : checkTripleForA 5 = true := by decide

private lemma g2_quad_0 : checkQuadForA 0 = true := by decide
private lemma g2_quad_1 : checkQuadForA 1 = true := by decide
private lemma g2_quad_2 : checkQuadForA 2 = true := by decide
private lemma g2_quad_3 : checkQuadForA 3 = true := by decide
private lemma g2_quad_4 : checkQuadForA 4 = true := by decide
private lemma g2_quad_5 : checkQuadForA 5 = true := by decide

private lemma mem_quadTailCases (r lx lb : ℕ) (hr : r < 12) (hlx1 : 10 ≤ lx) (hlx2 : lx ≤ 11)
    (hlb1 : 1 ≤ lb) (hlb2 : lb + 2 ≤ lx) (htail : 37 ≤ r + 2 * lx + lb) :
    (r, lx, lb) ∈ quadTailCases := by
  have hlb9 : lb ≤ 9 := by omega
  interval_cases lx <;> interval_cases r <;> interval_cases lb <;> first | omega | decide

private lemma mod_pow2_eq_of_bits (x y : ℕ) :
    ∀ n : ℕ, (∀ j < n, (x / 2 ^ j) % 2 = (y / 2 ^ j) % 2) → x % 2 ^ n = y % 2 ^ n := by
  intro n
  induction n generalizing x y with
  | zero => intro _; simp [Nat.mod_one]
  | succ n ih =>
    intro h
    have h0 := h 0 (by omega)
    simp only [pow_zero, Nat.div_one] at h0
    have hdiv : (x / 2) % 2 ^ n = (y / 2) % 2 ^ n := by
      apply ih
      intro j hj
      have hj1 := h (j + 1) (by omega)
      rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hj1
      exact hj1
    have hsplit : ∀ z : ℕ, z % 2 ^ (n + 1) = z % 2 + 2 * ((z / 2) % 2 ^ n) := by
      intro z
      have h1 := Nat.div_add_mod z 2
      have h2 := Nat.div_add_mod (z / 2) (2 ^ n)
      have h3 : z = 2 ^ (n + 1) * (z / 2 / 2 ^ n) + (z % 2 + 2 * ((z / 2) % 2 ^ n)) := by
        rw [pow_succ']; linarith
      have hlt : z % 2 + 2 * ((z / 2) % 2 ^ n) < 2 ^ (n + 1) := by
        have hlt1 : z % 2 < 2 := Nat.mod_lt _ (by omega)
        have hlt2 : (z / 2) % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
        rw [pow_succ']; omega
      conv_lhs => rw [h3]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hsplit x, hsplit y, h0, hdiv]

private lemma sliceEqNat_of_bits (val p1 p2 lx : ℕ)
    (h : ∀ j < lx, (val / 2 ^ (p1 + j)) % 2 = (val / 2 ^ (p2 + j)) % 2) :
    sliceEqNat val p1 p2 lx = true := by
  unfold sliceEqNat
  dsimp only
  have heq : (val / 2 ^ p1) % 2 ^ lx = (val / 2 ^ p2) % 2 ^ lx := by
    apply mod_pow2_eq_of_bits
    intro j hj
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add, ← pow_add]
    exact h j hj
  rw [heq]
  exact Nat.beq_refl _

private lemma bit_add_mul_pow (a b n k : ℕ) (ha : a < 2 ^ n) :
    ((a + 2 ^ n * b) / 2 ^ k) % 2 =
      if k < n then (a / 2 ^ k) % 2 else (b / 2 ^ (k - n)) % 2 := by
  split_ifs with hlt
  · have hpow : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
    have h2 : 2 ∣ 2 ^ (n - k) := by
      have : 1 ≤ n - k := by omega
      exact dvd_pow_self 2 (by omega)
    obtain ⟨t, ht⟩ := h2
    rw [ht, mul_assoc, Nat.add_mul_mod_self_left]
  · have hpow : 2 ^ k = 2 ^ n * 2 ^ (k - n) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos n),
        Nat.div_eq_of_lt ha, zero_add]

private lemma bit_triple (c0 c1 c2 : Fin 6) (k : ℕ) (hk : k < 36) :
    let val := g2Code c0 + 4096 * g2Code c1 + 16777216 * g2Code c2
    Nat.beq ((val / 2 ^ k) % 2) 1 =
      if k < 12 then g2Bit c0 k
      else if k < 24 then g2Bit c1 (k - 12)
      else g2Bit c2 (k - 24) := by
  dsimp only
  have hval : g2Code c0 + 4096 * g2Code c1 + 16777216 * g2Code c2 =
      g2Code c0 + 2 ^ 12 * (g2Code c1 + 2 ^ 12 * g2Code c2) := by ring
  rw [hval, bit_add_mul_pow _ _ 12 k (g2Code_lt c0)]
  by_cases h1 : k < 12
  · rw [if_pos h1, if_pos h1]
    exact (g2Bit_eq_code_bit c0 ⟨k, h1⟩).symm
  · rw [if_neg h1, if_neg h1, bit_add_mul_pow _ _ 12 (k - 12) (g2Code_lt c1)]
    by_cases h2 : k < 24
    · have h2' : k - 12 < 12 := by omega
      rw [if_pos h2', if_pos h2]
      exact (g2Bit_eq_code_bit c1 ⟨k - 12, h2'⟩).symm
    · have h2' : ¬ k - 12 < 12 := by omega
      have h3 : k - 12 - 12 = k - 24 := by omega
      rw [if_neg h2', if_neg h2, h3]
      exact (g2Bit_eq_code_bit c2 ⟨k - 24, by omega⟩).symm

private lemma bit_quad (c0 c1 c2 c3 : Fin 6) (k : ℕ) (hk : k < 48) :
    let val := g2Code c0 + 4096 * g2Code c1 + 16777216 * g2Code c2 + 68719476736 * g2Code c3
    Nat.beq ((val / 2 ^ k) % 2) 1 =
      if k < 12 then g2Bit c0 k
      else if k < 24 then g2Bit c1 (k - 12)
      else if k < 36 then g2Bit c2 (k - 24)
      else g2Bit c3 (k - 36) := by
  dsimp only
  have hval : g2Code c0 + 4096 * g2Code c1 + 16777216 * g2Code c2 + 68719476736 * g2Code c3 =
      g2Code c0 + 2 ^ 12 * (g2Code c1 + 2 ^ 12 * (g2Code c2 + 2 ^ 12 * g2Code c3)) := by ring
  rw [hval, bit_add_mul_pow _ _ 12 k (g2Code_lt c0)]
  by_cases h1 : k < 12
  · rw [if_pos h1, if_pos h1]
    exact (g2Bit_eq_code_bit c0 ⟨k, h1⟩).symm
  · rw [if_neg h1, if_neg h1, bit_add_mul_pow _ _ 12 (k - 12) (g2Code_lt c1)]
    by_cases h2 : k < 24
    · have h2' : k - 12 < 12 := by omega
      rw [if_pos h2', if_pos h2]
      exact (g2Bit_eq_code_bit c1 ⟨k - 12, h2'⟩).symm
    · have h2' : ¬ k - 12 < 12 := by omega
      have h3 : k - 12 - 12 = k - 24 := by omega
      rw [if_neg h2', if_neg h2, h3, bit_add_mul_pow _ _ 12 (k - 24) (g2Code_lt c2)]
      by_cases h4 : k < 36
      · have h4' : k - 24 < 12 := by omega
        rw [if_pos h4', if_pos h4]
        exact (g2Bit_eq_code_bit c2 ⟨k - 24, h4'⟩).symm
      · have h4' : ¬ k - 24 < 12 := by omega
        have h5 : k - 24 - 12 = k - 36 := by omega
        rw [if_neg h4', if_neg h4, h5]
        exact (g2Bit_eq_code_bit c3 ⟨k - 36, by omega⟩).symm

private lemma w2Bool_eq_triple_bit (m k : ℕ) (hk : k < 36) :
    let val := g2Code (pWord m) + 4096 * g2Code (pWord (m + 1)) + 16777216 * g2Code (pWord (m + 2))
    Nat.beq ((val / 2 ^ k) % 2) 1 = w2Bool (12 * m + k) := by
  dsimp only
  rw [bit_triple _ _ _ k hk]
  unfold w2Bool
  by_cases h1 : k < 12
  · rw [if_pos h1]
    have hd : (12 * m + k) / 12 = m := by omega
    have hm : (12 * m + k) % 12 = k := by omega
    rw [hd, hm]
  · rw [if_neg h1]
    by_cases h2 : k < 24
    · rw [if_pos h2]
      have hd : (12 * m + k) / 12 = m + 1 := by omega
      have hm : (12 * m + k) % 12 = k - 12 := by omega
      rw [hd, hm]
    · rw [if_neg h2]
      have hd : (12 * m + k) / 12 = m + 2 := by omega
      have hm : (12 * m + k) % 12 = k - 24 := by omega
      rw [hd, hm]

private lemma w2Bool_eq_quad_bit (m k : ℕ) (hk : k < 48) :
    let val := g2Code (pWord m) + 4096 * g2Code (pWord (m + 1)) +
      16777216 * g2Code (pWord (m + 2)) + 68719476736 * g2Code (pWord (m + 3))
    Nat.beq ((val / 2 ^ k) % 2) 1 = w2Bool (12 * m + k) := by
  dsimp only
  rw [bit_quad _ _ _ _ k hk]
  unfold w2Bool
  by_cases h1 : k < 12
  · rw [if_pos h1]
    have hd : (12 * m + k) / 12 = m := by omega
    have hm : (12 * m + k) % 12 = k := by omega
    rw [hd, hm]
  · rw [if_neg h1]
    by_cases h2 : k < 24
    · rw [if_pos h2]
      have hd : (12 * m + k) / 12 = m + 1 := by omega
      have hm : (12 * m + k) % 12 = k - 12 := by omega
      rw [hd, hm]
    · rw [if_neg h2]
      by_cases h3 : k < 36
      · rw [if_pos h3]
        have hd : (12 * m + k) / 12 = m + 2 := by omega
        have hm : (12 * m + k) % 12 = k - 24 := by omega
        rw [hd, hm]
      · rw [if_neg h3]
        have hd : (12 * m + k) / 12 = m + 3 := by omega
        have hm : (12 * m + k) % 12 = k - 36 := by omega
        rw [hd, hm]

private lemma nat_beq_false_of_ne {x y : ℕ} (h : x ≠ y) : Nat.beq x y = false := by
  cases hq : Nat.beq x y with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true hq) h

private lemma eq_of_mod2_beq_eq {x y : ℕ} (hx : x < 2) (hy : y < 2)
    (h : Nat.beq x 1 = Nat.beq y 1) : x = y := by
  interval_cases x <;> interval_cases y <;> simp_all

private lemma g2_no_triple_abcbabc (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    noAbcbabcTripleNat a b c = true := by
  have hA : checkTripleForA a = true := by
    fin_cases a
    · exact g2_triple_0
    · exact g2_triple_1
    · exact g2_triple_2
    · exact g2_triple_3
    · exact g2_triple_4
    · exact g2_triple_5
  unfold checkTripleForA at hA
  have hB := List.all_eq_true.mp hA b (List.mem_finRange b)
  have hne1 : Nat.beq a.1 b.1 = false := nat_beq_false_of_ne (fun h => hab (Fin.ext h))
  rw [hne1, cond_false] at hB
  have hC := List.all_eq_true.mp hB c (List.mem_finRange c)
  have hne2 : Nat.beq a.1 c.1 = false := nat_beq_false_of_ne (fun h => hac (Fin.ext h))
  have hne3 : Nat.beq b.1 c.1 = false := nat_beq_false_of_ne (fun h => hbc (Fin.ext h))
  simpa [hne2, hne3] using hC

private lemma g2_no_quad_abcbabc (a b c d : Fin 6)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    noAbcbabcQuadNat a b c d = true := by
  have hA : checkQuadForA a = true := by
    fin_cases a
    · exact g2_quad_0
    · exact g2_quad_1
    · exact g2_quad_2
    · exact g2_quad_3
    · exact g2_quad_4
    · exact g2_quad_5
  unfold checkQuadForA at hA
  have hB := List.all_eq_true.mp hA b (List.mem_finRange b)
  have hne1 : Nat.beq a.1 b.1 = false := nat_beq_false_of_ne (fun h => hab (Fin.ext h))
  rw [hne1, cond_false] at hB
  have hC := List.all_eq_true.mp hB c (List.mem_finRange c)
  have hne2 : Nat.beq a.1 c.1 = false := nat_beq_false_of_ne (fun h => hac (Fin.ext h))
  have hne3 : Nat.beq b.1 c.1 = false := nat_beq_false_of_ne (fun h => hbc (Fin.ext h))
  rw [hne2, hne3] at hC; simp only [Bool.or_false, cond_false] at hC
  have hD := List.all_eq_true.mp hC d (List.mem_finRange d)
  have hne4 : Nat.beq a.1 d.1 = false := nat_beq_false_of_ne (fun h => had (Fin.ext h))
  have hne5 : Nat.beq b.1 d.1 = false := nat_beq_false_of_ne (fun h => hbd (Fin.ext h))
  have hne6 : Nat.beq c.1 d.1 = false := nat_beq_false_of_ne (fun h => hcd (Fin.ext h))
  simpa [hne4, hne5, hne6] using hD

private lemma w2_no_abcbabc (i lx lb d : ℕ)
    (hlx : 3 ≤ lx) (hlb : 1 ≤ lb) (hd : d + lb + 2 ≤ lx)
    (hX : ∀ j < lx, w2 (i + j) = w2 (i + (lx + lb) + j))
    (hB : ∀ j < lb, w2 (i + 1 + d + j) = w2 (i + lx + j)) : False := by
  by_cases h12 : 12 ≤ lx
  · exact w2_no_3half_ge12 i (lx + lb) lx h12 (by omega) (by omega) hX
  · have hlx11 : lx ≤ 11 := by omega
    have hXB : ∀ j < lx, w2Bool (i + j) = w2Bool (i + (lx + lb) + j) := by
      intro j hj
      have h := hX j hj
      unfold w2 at h
      cases ha : w2Bool (i + j) <;> cases hb : w2Bool (i + (lx + lb) + j) <;> simp_all
    have hBB : ∀ j < lb, w2Bool (i + 1 + d + j) = w2Bool (i + lx + j) := by
      intro j hj
      have h := hB j hj
      unfold w2 at h
      cases ha : w2Bool (i + 1 + d + j) <;> cases hb : w2Bool (i + lx + j) <;> simp_all
    set m := i / 12
    set r := i % 12
    have hr : r < 12 := Nat.mod_lt _ (by omega)
    have h01 : pWord m ≠ pWord (m + 1) := pWord_five_distinct m 1 (by omega) (by omega)
    have h02 : pWord m ≠ pWord (m + 2) := pWord_five_distinct m 2 (by omega) (by omega)
    have h03 : pWord m ≠ pWord (m + 3) := pWord_five_distinct m 3 (by omega) (by omega)
    have h12' : pWord (m + 1) ≠ pWord (m + 2) := pWord_five_distinct (m + 1) 1 (by omega) (by omega)
    have h13 : pWord (m + 1) ≠ pWord (m + 3) := pWord_five_distinct (m + 1) 2 (by omega) (by omega)
    have h23 : pWord (m + 2) ≠ pWord (m + 3) := pWord_five_distinct (m + 2) 1 (by omega) (by omega)
    by_cases hle36 : r + 2 * lx + lb ≤ 36
    · have hno := g2_no_triple_abcbabc (pWord m) (pWord (m + 1)) (pWord (m + 2)) h01 h02 h12'
      unfold noAbcbabcTripleNat at hno
      have hr' := List.all_eq_true.mp hno r (List.mem_range.mpr hr)
      have hlx' := List.all_eq_true.mp hr' (lx - 3) (List.mem_range.mpr (by omega))
      have heqlx : lx - 3 + 3 = lx := by omega
      dsimp only at hlx'
      rw [heqlx] at hlx'
      have hlb' := List.all_eq_true.mp hlx' (lb - 1) (List.mem_range.mpr (by omega))
      have heqlb : lb - 1 + 1 = lb := by omega
      rw [heqlb] at hlb'
      have hble : Nat.ble (r + 2 * lx + lb) 36 = true := Nat.ble_eq.mpr hle36
      rw [hble, cond_true] at hlb'
      set val := g2Code (pWord m) + 4096 * g2Code (pWord (m + 1)) + 16777216 * g2Code (pWord (m + 2))
      have hbit_eq : ∀ k1 k2 : ℕ, k1 < 36 → k2 < 36 → w2Bool (12 * m + k1) = w2Bool (12 * m + k2) →
          (val / 2 ^ k1) % 2 = (val / 2 ^ k2) % 2 := by
        intro k1 k2 hk1 hk2 hwb
        have e1 := w2Bool_eq_triple_bit m k1 hk1
        have e2 := w2Bool_eq_triple_bit m k2 hk2
        dsimp only at e1 e2
        rw [hwb] at e1
        exact eq_of_mod2_beq_eq (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (e1.trans e2.symm)
      have hsegX : sliceEqNat val r (r + lx + lb) lx = true := by
        apply sliceEqNat_of_bits
        intro j hj
        apply hbit_eq (r + j) (r + lx + lb + j) (by omega) (by omega)
        have e1 : 12 * m + (r + j) = i + j := by omega
        have e2 : 12 * m + (r + lx + lb + j) = i + (lx + lb) + j := by omega
        rw [e1, e2]
        exact hXB j hj
      have hsegB : sliceEqNat val (r + 1 + d) (r + lx) lb = true := by
        apply sliceEqNat_of_bits
        intro j hj
        apply hbit_eq (r + 1 + d + j) (r + lx + j) (by omega) (by omega)
        have e1 : 12 * m + (r + 1 + d + j) = i + 1 + d + j := by omega
        have e2 : 12 * m + (r + lx + j) = i + lx + j := by omega
        rw [e1, e2]
        exact hBB j hj
      have hhas : hasAbcbabcNat val r lx lb = true := by
        unfold hasAbcbabcNat
        rw [hsegX, Bool.true_and, List.any_eq_true]
        exact ⟨d, List.mem_range.mpr (by omega), hsegB⟩
      simp [hhas] at hlb'
    · have htail : 37 ≤ r + 2 * lx + lb := by omega
      have hlx10 : 10 ≤ lx := by omega
      have hno := g2_no_quad_abcbabc (pWord m) (pWord (m + 1)) (pWord (m + 2)) (pWord (m + 3))
        h01 h02 h03 h12' h13 h23
      unfold noAbcbabcQuadNat at hno
      have hmem := mem_quadTailCases r lx lb hr hlx10 hlx11 hlb (by omega) htail
      have hq' := List.all_eq_true.mp hno (r, lx, lb) hmem
      set val := g2Code (pWord m) + 4096 * g2Code (pWord (m + 1)) +
        16777216 * g2Code (pWord (m + 2)) + 68719476736 * g2Code (pWord (m + 3))
      have hbit_eq : ∀ k1 k2 : ℕ, k1 < 48 → k2 < 48 → w2Bool (12 * m + k1) = w2Bool (12 * m + k2) →
          (val / 2 ^ k1) % 2 = (val / 2 ^ k2) % 2 := by
        intro k1 k2 hk1 hk2 hwb
        have e1 := w2Bool_eq_quad_bit m k1 hk1
        have e2 := w2Bool_eq_quad_bit m k2 hk2
        dsimp only at e1 e2
        rw [hwb] at e1
        exact eq_of_mod2_beq_eq (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (e1.trans e2.symm)
      have hsegX : sliceEqNat val r (r + lx + lb) lx = true := by
        apply sliceEqNat_of_bits
        intro j hj
        apply hbit_eq (r + j) (r + lx + lb + j) (by omega) (by omega)
        have e1 : 12 * m + (r + j) = i + j := by omega
        have e2 : 12 * m + (r + lx + lb + j) = i + (lx + lb) + j := by omega
        rw [e1, e2]
        exact hXB j hj
      have hsegB : sliceEqNat val (r + 1 + d) (r + lx) lb = true := by
        apply sliceEqNat_of_bits
        intro j hj
        apply hbit_eq (r + 1 + d + j) (r + lx + j) (by omega) (by omega)
        have e1 : 12 * m + (r + 1 + d + j) = i + 1 + d + j := by omega
        have e2 : 12 * m + (r + lx + j) = i + lx + j := by omega
        rw [e1, e2]
        exact hBB j hj
      have hhas : hasAbcbabcNat val r lx lb = true := by
        unfold hasAbcbabcNat
        rw [hsegX, Bool.true_and, List.any_eq_true]
        exact ⟨d, List.mem_range.mpr (by omega), hsegB⟩
      simp [hhas] at hq'

end BinaryMorphisms

section PatternLifting

private lemma length_le_flatMap_length (l : List ℕ) (h : ℕ → List (Fin 2))
    (hh : ∀ x ∈ l, h x ≠ []) : l.length ≤ (l.flatMap h).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    have hx : 1 ≤ (h x).length := List.length_pos_iff.mpr (hh x List.mem_cons_self)
    have hxs : xs.length ≤ (xs.flatMap h).length :=
      ih (fun y hy => hh y (List.mem_cons_of_mem x hy))
    omega

private lemma flatMap_length_erase (u : List ℕ) (a : ℕ) (h : ℕ → List (Fin 2)) (ha : a ∈ u) :
    (u.flatMap h).length = (h a).length + ((u.erase a).flatMap h).length := by
  induction u with
  | nil => simp at ha
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa
      simp [List.erase_cons_head, List.flatMap_cons]
    · have hxs : a ∈ xs := by
        rcases List.mem_cons.mp ha with rfl | hmem
        · exact absurd rfl hxa
        · exact hmem
      have hbeq : (x == a) = false := beq_false_of_ne hxa
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.length_append]
      rw [ih hxs]
      omega

private lemma flatMap_length_lt_of_count_le (v : List ℕ) :
    ∀ u : List ℕ, ∀ h : ℕ → List (Fin 2),
      (∀ x ∈ u, h x ≠ []) →
      (∀ x : ℕ, v.count x ≤ u.count x) →
      v.length < u.length →
      (v.flatMap h).length < (u.flatMap h).length := by
  induction v with
  | nil =>
    intro u h hh _ hlen
    have hle := length_le_flatMap_length u h hh
    simp only [List.flatMap_nil, List.length_nil] at hlen ⊢
    omega
  | cons a vs ih =>
    intro u h hh hcnt hlen
    have hca : 1 ≤ u.count a := by
      have := hcnt a
      simp [List.count_cons_self] at this
      omega
    have ha : a ∈ u := List.count_pos_iff.mp (by omega)
    have hu'len : (u.erase a).length + 1 = u.length := by
      rw [List.length_erase_of_mem ha]
      have : 1 ≤ u.length := List.length_pos_iff_exists_mem.mpr ⟨a, ha⟩
      omega
    have hcnt' : ∀ x : ℕ, vs.count x ≤ (u.erase a).count x := by
      intro x
      have hx := hcnt x
      by_cases hxa : x = a
      · subst hxa
        rw [List.count_erase_self]
        simp [List.count_cons_self] at hx
        omega
      · rw [List.count_erase_of_ne hxa]
        have hbeq : (a == x) = false := beq_false_of_ne (Ne.symm hxa)
        simp only [List.count_cons, beq_iff_eq, if_neg (Ne.symm hxa)] at hx
        omega
    have hh' : ∀ x ∈ u.erase a, h x ≠ [] := fun x hx => hh x (List.mem_of_mem_erase hx)
    have hlt := ih (u.erase a) h hh' hcnt' (by simp only [List.length_cons] at hlen; omega)
    rw [flatMap_length_erase u a h ha, List.flatMap_cons, List.length_append]
    omega

private lemma word_eq_of_factor_match (w : ℕ → Fin 2) (l : List (Fin 2)) (i idx : ℕ)
    (heq : (List.range l.length).map (fun j => w (i + j)) = l) (hidx : idx < l.length) :
    w (i + idx) = l[idx] := by
  have hget := congrArg (fun xs => xs[idx]?) heq
  rw [List.getElem?_map, List.getElem?_range hidx, List.getElem?_eq_getElem hidx] at hget
  simpa using hget

private lemma avoids_w1_of_dominated_3half (p s t u v : List ℕ)
    (hp : p = s ++ u ++ v ++ u ++ t)
    (hu9 : 9 ≤ u.length) (hvu : v.length < u.length)
    (hcnt : ∀ x : ℕ, v.count x ≤ u.count x) :
    OMA.S_arxiv_2105_04673.Avoids w1 p := by
  intro h hh i heq
  have hhu : ∀ x ∈ u, h x ≠ [] := by
    intro x hx
    apply hh x
    rw [hp]
    simp [hx]
  set S := s.flatMap h
  set U := u.flatMap h
  set V := v.flatMap h
  set T := t.flatMap h
  have hpf : p.flatMap h = S ++ U ++ V ++ U ++ T := by
    rw [hp]
    simp [S, U, V, T, List.flatMap_append]
  have hU9 : 9 ≤ U.length := le_trans hu9 (length_le_flatMap_length u h hhu)
  have hVU : V.length < U.length := flatMap_length_lt_of_count_le v u h hhu hcnt hvu
  apply w1_no_3half_ge9 (i + S.length) (U.length + V.length) U.length hU9 (by omega) (by omega)
  intro j hj
  have hlen1 : S.length + j < (p.flatMap h).length := by rw [hpf]; simp; omega
  have hlen2 : S.length + (U.length + V.length) + j < (p.flatMap h).length := by rw [hpf]; simp; omega
  have hw1 := word_eq_of_factor_match w1 (p.flatMap h) i (S.length + j) heq hlen1
  have hw2 := word_eq_of_factor_match w1 (p.flatMap h) i (S.length + (U.length + V.length) + j) heq hlen2
  have e1 : i + S.length + j = i + (S.length + j) := by omega
  have e2 : i + S.length + (U.length + V.length) + j = i + (S.length + (U.length + V.length) + j) := by omega
  rw [e1, e2, hw1, hw2]
  have hg1 : (p.flatMap h)[S.length + j]? = some U[j] := by
    rw [hpf]
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
  have hg2 : (p.flatMap h)[S.length + (U.length + V.length) + j]? = some U[j] := by
    rw [hpf]
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by omega),
        show S.length + (U.length + V.length) + j - S.length = U.length + (V.length + j) by omega,
        List.getElem?_append_right (by omega),
        show U.length + (V.length + j) - U.length = V.length + j by omega,
        List.getElem?_append_right (by omega),
        show V.length + j - V.length = j by omega,
        List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
  rw [List.getElem?_eq_getElem hlen1] at hg1
  rw [List.getElem?_eq_getElem hlen2] at hg2
  exact Option.some.inj (hg1.trans hg2.symm)

private lemma avoids_w2_of_abcbabc (p s t : List ℕ) (a b c : ℕ)
    (hp : p = s ++ [a, b, c, b, a, b, c] ++ t) :
    OMA.S_arxiv_2105_04673.Avoids w2 p := by
  intro h hh i heq
  have ha1 : 1 ≤ (h a).length := List.length_pos_iff.mpr (hh a (by rw [hp]; simp))
  have hb1 : 1 ≤ (h b).length := List.length_pos_iff.mpr (hh b (by rw [hp]; simp))
  have hc1 : 1 ≤ (h c).length := List.length_pos_iff.mpr (hh c (by rw [hp]; simp))
  set S := s.flatMap h
  set A := h a
  set B := h b
  set C := h c
  set X := A ++ B ++ C
  set T := t.flatMap h
  have hpf : p.flatMap h = S ++ X ++ B ++ X ++ T := by
    rw [hp]
    simp [S, A, B, C, X, T, List.flatMap_append, List.append_assoc]
  have hXlen : X.length = A.length + B.length + C.length := by
    simp only [X, List.length_append]
  apply w2_no_abcbabc (i + S.length) X.length B.length (A.length - 1)
    (by omega) hb1 (by omega)
  · intro j hj
    have hlen1 : S.length + j < (p.flatMap h).length := by rw [hpf]; simp; omega
    have hlen2 : S.length + (X.length + B.length) + j < (p.flatMap h).length := by rw [hpf]; simp; omega
    have hw1 := word_eq_of_factor_match w2 (p.flatMap h) i (S.length + j) heq hlen1
    have hw2 := word_eq_of_factor_match w2 (p.flatMap h) i (S.length + (X.length + B.length) + j) heq hlen2
    have e1 : i + S.length + j = i + (S.length + j) := by omega
    have e2 : i + S.length + (X.length + B.length) + j = i + (S.length + (X.length + B.length) + j) := by omega
    rw [e1, e2, hw1, hw2]
    have hg1 : (p.flatMap h)[S.length + j]? = some X[j] := by
      rw [hpf]
      simp only [List.append_assoc]
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
          List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
    have hg2 : (p.flatMap h)[S.length + (X.length + B.length) + j]? = some X[j] := by
      rw [hpf]
      simp only [List.append_assoc]
      rw [List.getElem?_append_right (by omega),
          show S.length + (X.length + B.length) + j - S.length = X.length + (B.length + j) by omega,
          List.getElem?_append_right (by omega),
          show X.length + (B.length + j) - X.length = B.length + j by omega,
          List.getElem?_append_right (by omega),
          show B.length + j - B.length = j by omega,
          List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
    rw [List.getElem?_eq_getElem hlen1] at hg1
    rw [List.getElem?_eq_getElem hlen2] at hg2
    exact Option.some.inj (hg1.trans hg2.symm)
  · intro j hj
    have hlen1 : S.length + (A.length + j) < (p.flatMap h).length := by rw [hpf]; simp; omega
    have hlen2 : S.length + (X.length + j) < (p.flatMap h).length := by rw [hpf]; simp; omega
    have hw1 := word_eq_of_factor_match w2 (p.flatMap h) i (S.length + (A.length + j)) heq hlen1
    have hw2 := word_eq_of_factor_match w2 (p.flatMap h) i (S.length + (X.length + j)) heq hlen2
    have e1 : i + S.length + 1 + (A.length - 1) + j = i + (S.length + (A.length + j)) := by omega
    have e2 : i + S.length + X.length + j = i + (S.length + (X.length + j)) := by omega
    rw [e1, e2, hw1, hw2]
    have hg1 : (p.flatMap h)[S.length + (A.length + j)]? = some B[j] := by
      rw [hpf]
      simp only [X, List.append_assoc]
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
          List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
          List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
    have hg2 : (p.flatMap h)[S.length + (X.length + j)]? = some B[j] := by
      rw [hpf]
      simp only [List.append_assoc]
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
          List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
          List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
    rw [List.getElem?_eq_getElem hlen1] at hg1
    rw [List.getElem?_eq_getElem hlen2] at hg2
    exact Option.some.inj (hg1.trans hg2.symm)

end PatternLifting

theorem OMA.solution : OMA.R_arxiv_2105_04673_R1.H1 := by
  intro p _ _ _ _ hcase
  rcases hcase with ⟨s, t, u, v, hp, hu9, hvu, hcnt⟩ | ⟨s, t, a, b, c, hp⟩
  · exact ⟨w1, avoids_w1_of_dominated_3half p s t u v hp hu9 hvu hcnt⟩
  · exact ⟨w2, avoids_w2_of_abcbabc p s t a b c hp⟩
