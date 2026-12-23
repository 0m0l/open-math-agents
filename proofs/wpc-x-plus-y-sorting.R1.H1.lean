import OMAReductions.R_wpc_x_plus_y_sorting_R1

/-!
# Proof of H1 for `wpc-x-plus-y-sorting.8`

Explicit word-RAM compiler that reduces general `X + Y` sorting to monotone-input `X + Y`
sorting with quadratic preprocessing overhead `O(n^2)` and constant-factor simulation overhead.

Given a program `P` solving monotone `X + Y` sorting with word-size multiplier `c` in `T n`
steps, we construct `Q` with multiplier `c' = c + Nat.log 2 (maxAddr P + 1) + 6` that:
1. Handles `n = 0` in 1 step by halting immediately with empty output `[]`.
2. Computes `2^(Nat.log 2 n + 1)` and `M = 2^(c * (Nat.log 2 n + 1))` in `O(log n + c)` steps.
3. Initializes index arrays `πX, πY` at `16 .. 16 + 2n - 1` and virtual memory `mem_P[0] := n`
   at `16 + 2n` in `O(n)` steps.
4. Bubble-sorts `πX` by `X` and `πY` by `Y` in `O(n^2)` steps using `cmp` with dummy index `0`.
5. Executes a 40-instruction-per-instruction compiled copy of `P` on virtual memory starting at
   `16 + 2n`, reducing `const` and `bin` modulo `M = 2^w` (exact since `2^w ∣ 2^w'`) and
   translating all `cmp` and `out` indices through `πX` and `πY` (mapping out-of-range indices
   to `n`).
-/

open OMA.S_wpc_x_plus_y_sorting

namespace OMA.P_wpc_x_plus_y_sorting_R1_H1


private inductive Steps (P : List Instr) {n : ℕ} (w : ℕ) (X Y : Fin n → ℝ) :
    ℕ → State → State → Prop
  | zero (s : State) : Steps P w X Y 0 s s
  | succ {k : ℕ} {s₁ s₂ : State} {ins : Instr} :
      current P s₁ = some ins →
      Steps P w X Y k (exec w X Y s₁ ins) s₂ →
      Steps P w X Y (k + 1) s₁ s₂

private lemma Steps.one {P : List Instr} {n w : ℕ} {X Y : Fin n → ℝ} {s : State} {ins : Instr}
    (h : current P s = some ins) : Steps P w X Y 1 s (exec w X Y s ins) :=
  .succ h (.zero _)

private lemma Steps.trans {P : List Instr} {n w : ℕ} {X Y : Fin n → ℝ}
    {k₁ k₂ : ℕ} {s₁ s₂ s₃ : State}
    (h₁ : Steps P w X Y k₁ s₁ s₂) (h₂ : Steps P w X Y k₂ s₂ s₃) :
    Steps P w X Y (k₁ + k₂) s₁ s₃ := by
  induction h₁ with
  | zero s => simpa using h₂
  | succ hcur _ ih =>
    rw [Nat.succ_add]
    exact .succ hcur (ih h₂)

private lemma Steps.run_of_halt {P : List Instr} {n w : ℕ} {X Y : Fin n → ℝ}
    {k fuel : ℕ} {s₁ s₂ : State}
    (h : Steps P w X Y k s₁ s₂) (hhalt : current P s₂ = none) (hle : k ≤ fuel) :
    run P w X Y fuel s₁ = some s₂ := by
  induction h generalizing fuel with
  | zero s =>
    unfold run
    simp [hhalt]
  | succ hcur _ ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      unfold run
      rw [hcur]
      exact ih hhalt (by omega)

private lemma run_some_implies_steps {P : List Instr} {n w : ℕ} {X Y : Fin n → ℝ}
    {fuel : ℕ} {s₁ s₂ : State} (h : run P w X Y fuel s₁ = some s₂) :
    ∃ k ≤ fuel, Steps P w X Y k s₁ s₂ ∧ current P s₂ = none := by
  induction fuel generalizing s₁ with
  | zero =>
    unfold run at h
    cases hcur : current P s₁ with
    | none =>
      simp [hcur] at h
      subst h
      exact ⟨0, le_rfl, .zero _, hcur⟩
    | some ins =>
      simp [hcur] at h
  | succ f ih =>
    unfold run at h
    cases hcur : current P s₁ with
    | none =>
      simp [hcur] at h
      subst h
      exact ⟨0, Nat.zero_le _, .zero _, hcur⟩
    | some ins =>
      simp [hcur] at h
      obtain ⟨k, hk, hs, hh⟩ := ih h
      exact ⟨k + 1, by omega, .succ hcur hs, hh⟩

private def shiftInstr (off : ℕ) : Instr → Instr
  | .jz a t => .jz a (off + t)
  | ins => ins

private def shiftProg (off : ℕ) (seg : List Instr) : List Instr :=
  seg.map (shiftInstr off)

private lemma shiftProg_length (off : ℕ) (seg : List Instr) :
    (shiftProg off seg).length = seg.length := by
  simp [shiftProg]

private lemma current_relocate (pref seg suff : List Instr) (s : State) (ins : Instr)
    (hcur : current seg s = some ins) :
    current (pref ++ shiftProg pref.length seg ++ suff) { s with pc := pref.length + s.pc } =
      some (shiftInstr pref.length ins) := by
  unfold current at hcur ⊢
  cases hget : seg[s.pc]? with
  | none => simp [hget] at hcur
  | some i =>
    have hlt : s.pc < seg.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
      cases hget
    have hget' : (pref ++ shiftProg pref.length seg ++ suff)[pref.length + s.pc]? =
        some (shiftInstr pref.length i) := by
      rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _)]
      rw [Nat.add_sub_cancel_left]
      rw [List.getElem?_append_left (by rw [shiftProg_length]; exact hlt)]
      simp [shiftProg, hget]
    cases i with
    | halt => simp [hget] at hcur
    | const d k | bin op d a b | load d a | store a src | jz a t | cmp d i j k l | out a b =>
      simp [hget] at hcur
      subst hcur
      rw [hget']
      rfl

private lemma exec_shiftInstr {n : ℕ} (w off : ℕ) (X Y : Fin n → ℝ) (s : State) (ins : Instr) :
    exec w X Y { s with pc := off + s.pc } (shiftInstr off ins) =
      { exec w X Y s ins with pc := off + (exec w X Y s ins).pc } := by
  cases ins with
  | jz a t =>
    simp only [shiftInstr, exec]
    split_ifs <;> simp [Nat.add_assoc]
  | const d k => simp [shiftInstr, exec, Nat.add_assoc]
  | bin op d a b => simp [shiftInstr, exec, Nat.add_assoc]
  | load d a => simp [shiftInstr, exec, Nat.add_assoc]
  | store a src => simp [shiftInstr, exec, Nat.add_assoc]
  | cmp d i j k l => simp [shiftInstr, exec, Nat.add_assoc]
  | out a b => simp [shiftInstr, exec, Nat.add_assoc]
  | halt => simp [shiftInstr, exec]

private lemma Steps.relocate {seg : List Instr} {n w : ℕ} {X Y : Fin n → ℝ}
    {k : ℕ} {s₁ s₂ : State}
    (h : Steps seg w X Y k s₁ s₂) (pref suff : List Instr) :
    Steps (pref ++ shiftProg pref.length seg ++ suff) w X Y k
      { s₁ with pc := pref.length + s₁.pc } { s₂ with pc := pref.length + s₂.pc } := by
  induction h with
  | zero s => exact .zero _
  | @succ k s₁ s₂ ins hcur _ ih =>
    have hcur' := current_relocate pref seg suff s₁ ins hcur
    have hexec := exec_shiftInstr w pref.length X Y s₁ ins
    refine .succ hcur' ?_
    rw [hexec]
    exact ih

private def maxAddrInstr : Instr → ℕ
  | .const d _ => d
  | .bin _ d a b => max d (max a b)
  | .load d a => max d a
  | .store a s => max a s
  | .jz a _ => a
  | .cmp d i j k l => max d (max i (max j (max k l)))
  | .out a b => max a b
  | .halt => 0

private def maxAddr (P : List Instr) : ℕ :=
  P.foldl (fun acc ins => max acc (maxAddrInstr ins)) 0

private lemma maxAddrInstr_le_maxAddr_aux (l : List Instr) (initAcc : ℕ) :
    initAcc ≤ l.foldl (fun acc ins => max acc (maxAddrInstr ins)) initAcc ∧
    ∀ ins ∈ l, maxAddrInstr ins ≤ l.foldl (fun acc ins => max acc (maxAddrInstr ins)) initAcc := by
  induction l generalizing initAcc with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih (max initAcc (maxAddrInstr hd))
    refine ⟨le_trans (le_max_left _ _) h1, ?_⟩
    rintro ins (rfl | hmem)
    · exact le_trans (le_max_right _ _) h1
    · exact h2 ins hmem

private lemma maxAddrInstr_le_maxAddr (P : List Instr) (ins : Instr) (hmem : ins ∈ P) :
    maxAddrInstr ins ≤ maxAddr P :=
  (maxAddrInstr_le_maxAddr_aux P 0).2 ins hmem

private def cExtra (P : List Instr) (c : ℕ) : ℕ :=
  c + Nat.log 2 (maxAddr P + 1) + 6

private lemma width_bounds (P : List Instr) (c n : ℕ) :
    let L := Nat.log 2 n + 1
    let w := c * L
    let w' := cExtra P c * L
    w ≤ w' ∧
    2 ^ w ∣ 2 ^ w' ∧
    16 + 3 * n + maxAddr P + 2 ^ w < 2 ^ w' ∧
    2 ^ L < 2 ^ w' := by
  intro L w w'
  have hL : 1 ≤ L := Nat.succ_pos _
  have hww' : w ≤ w' := Nat.mul_le_mul_right L (by dsimp [cExtra]; omega)
  have hdvd : 2 ^ w ∣ 2 ^ w' := Nat.pow_dvd_pow 2 hww'
  have hn : n < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num) n
  have h2L : 2 ≤ 2 ^ L := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
  let kM := Nat.log 2 (maxAddr P + 1) + 1
  have hM : maxAddr P + 1 < 2 ^ kM := Nat.lt_pow_succ_log_self (by norm_num) (maxAddr P + 1)
  have hML : maxAddr P + 1 < 2 ^ (kM * L) := by
    exact lt_of_lt_of_le hM (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right kM hL))
  have h5L : 16 * 2 ^ L ≤ 2 ^ (5 * L) := by
    have h4 : 16 ≤ 2 ^ (4 * L) := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (4 * L) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 16 * 2 ^ L ≤ 2 ^ (4 * L) * 2 ^ L := Nat.mul_le_mul_right _ h4
      _ = 2 ^ (4 * L + L) := (pow_add 2 (4 * L) L).symm
      _ = 2 ^ (5 * L) := by ring_nf
  have hw'_eq : 2 ^ w' = 2 ^ w * 2 ^ (kM * L) * 2 ^ (5 * L) := by
    have he : w' = w + kM * L + 5 * L := by
      dsimp [w', w, kM, cExtra]
      ring
    rw [he, pow_add, pow_add]
  have hA : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hB : 1 ≤ 2 ^ (kM * L) := Nat.one_le_two_pow
  have hprod : 16 * (2 ^ w * 2 ^ (kM * L) * 2 ^ L) ≤ 2 ^ w' := by
    rw [hw'_eq]
    calc 16 * (2 ^ w * 2 ^ (kM * L) * 2 ^ L)
        = 2 ^ w * 2 ^ (kM * L) * (16 * 2 ^ L) := by ring
      _ ≤ 2 ^ w * 2 ^ (kM * L) * 2 ^ (5 * L) := Nat.mul_le_mul_left _ h5L
  have hbig : 16 + 3 * n + maxAddr P + 2 ^ w < 2 ^ w' := by
    have h1 : 16 ≤ 8 * 2 ^ L := by omega
    have h2 : 8 * 2 ^ L ≤ 8 * (2 ^ w * 2 ^ (kM * L) * 2 ^ L) := by
      have : 1 ≤ 2 ^ w * 2 ^ (kM * L) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      nlinarith
    have h3 : 3 * n < 3 * (2 ^ w * 2 ^ (kM * L) * 2 ^ L) := by
      have : 1 ≤ 2 ^ w * 2 ^ (kM * L) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      nlinarith
    have h4 : maxAddr P < 2 ^ w * 2 ^ (kM * L) * 2 ^ L := by
      have : 1 ≤ 2 ^ w * 2 ^ L := Nat.one_le_iff_ne_zero.mpr (by positivity)
      nlinarith
    have h5 : 2 ^ w ≤ 2 ^ w * 2 ^ (kM * L) * 2 ^ L := by
      have : 1 ≤ 2 ^ (kM * L) * 2 ^ L := Nat.one_le_iff_ne_zero.mpr (by positivity)
      nlinarith
    omega
  have h2L_lt : 2 ^ L < 2 ^ w' := by
    have : 1 ≤ 2 ^ w * 2 ^ (kM * L) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  exact ⟨hww', hdvd, hbig, h2L_lt⟩

private lemma write_self (m : ℕ → ℕ) (a v : ℕ) : write m a v a = v := by
  simp [write]

private lemma write_ne (m : ℕ → ℕ) (a b v : ℕ) (h : b ≠ a) : write m a v b = m b := by
  simp [write, h]

/-! ### Setup segments -/

private def segInitConsts : List Instr :=
  [ .const 2 1
  , .const 4 16
  , .bin .add 5 4 0
  , .bin .add 6 5 0
  , .const 7 1
  ]

private lemma run_segInitConsts {n w' : ℕ} (X Y : Fin n → ℝ) (hbig : 16 + 2 * n < 2 ^ w') :
    ∃ m1 : ℕ → ℕ,
      Steps segInitConsts w' X Y 5 ⟨0, (init n).mem, []⟩ ⟨5, m1, []⟩ ∧
      m1 0 = n ∧ m1 1 = 0 ∧ m1 2 = 1 ∧
      m1 4 = 16 ∧ m1 5 = 16 + n ∧ m1 6 = 16 + 2 * n ∧
      m1 7 = 1 ∧ (∀ a, 16 ≤ a → m1 a = 0) := by
  let m0 := (init n).mem
  let m1 := write m0 2 (1 % 2 ^ w')
  let m2 := write m1 4 (16 % 2 ^ w')
  let m3 := write m2 5 ((m2 4 + m2 0) % 2 ^ w')
  let m4 := write m3 6 ((m3 5 + m3 0) % 2 ^ w')
  let m5 := write m4 7 (1 % 2 ^ w')
  have hsteps : Steps segInitConsts w' X Y 5 ⟨0, m0, []⟩ ⟨5, m5, []⟩ := by
    refine .succ (by rfl) (.succ (by rfl) (.succ (by rfl) (.succ (by rfl)
      (.succ (by rfl) (.zero _)))))
  refine ⟨m5, hsteps, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [m5, m4, m3, m2, m1, m0, write, init]
  · simp [m5, m4, m3, m2, m1, m0, write, init]
  · simp [m5, m4, m3, m2, m1, write, Nat.mod_eq_of_lt (show 1 < 2 ^ w' by omega)]
  · simp [m5, m4, m3, m2, write, Nat.mod_eq_of_lt (show 16 < 2 ^ w' by omega)]
  · simp [m5, m4, m3, m2, m1, m0, write, init, Nat.mod_eq_of_lt (show 16 < 2 ^ w' by omega),
      Nat.mod_eq_of_lt (show 16 + n < 2 ^ w' by omega)]
  · simp [m5, m4, m3, m2, m1, m0, write, init, Nat.mod_eq_of_lt (show 16 < 2 ^ w' by omega),
      Nat.mod_eq_of_lt (show 16 + n < 2 ^ w' by omega), show 16 + n + n = 16 + 2 * n by omega,
      Nat.mod_eq_of_lt (show 16 + 2 * n < 2 ^ w' by omega)]
  · simp [m5, write, Nat.mod_eq_of_lt (show 1 < 2 ^ w' by omega)]
  · intro a ha
    have h0 : a ≠ 0 := by omega
    have h2 : a ≠ 2 := by omega
    have h4 : a ≠ 4 := by omega
    have h5 : a ≠ 5 := by omega
    have h6 : a ≠ 6 := by omega
    have h7 : a ≠ 7 := by omega
    simp [m5, m4, m3, m2, m1, m0, write, init, h0, h2, h4, h5, h6, h7]

private def segPow2L : List Instr :=
  [ .bin .div 8 0 7
  , .jz 8 4
  , .bin .add 7 7 7
  , .jz 1 0
  ]

private lemma run_segPow2L_loop {n w' : ℕ} (X Y : Fin n → ℝ) (hn : 1 ≤ n)
    (h2L : 2 ^ (Nat.log 2 n + 1) < 2 ^ w') (hnlt : n < 2 ^ w') :
    ∀ (d : ℕ) (m : ℕ → ℕ) (out : List (ℕ × ℕ)),
      d ≤ Nat.log 2 n + 1 →
      m 0 = n → m 1 = 0 →
      m 7 = 2 ^ (Nat.log 2 n + 1 - d) →
      ∃ m' : ℕ → ℕ,
        Steps segPow2L w' X Y (4 * d + 2) ⟨0, m, out⟩ ⟨4, m', out⟩ ∧
        m' 7 = 2 ^ (Nat.log 2 n + 1) ∧
        (∀ a, a ≠ 7 → a ≠ 8 → m' a = m a) := by
  intro d
  induction d with
  | zero =>
    intro m out _ hN hZ hR0
    have hdiv : n / 2 ^ (Nat.log 2 n + 1) = 0 :=
      Nat.div_eq_of_lt (Nat.lt_pow_succ_log_self (by norm_num) n)
    let m1 := write m 8 ((m 0 / m 7) % 2 ^ w')
    have hm1R1 : m1 8 = 0 := by simp [m1, write, hN, hR0, hdiv]
    have hsteps : Steps segPow2L w' X Y 2 ⟨0, m, out⟩ ⟨4, m1, out⟩ := by
      refine .succ (by rfl) ?_
      change Steps segPow2L w' X Y 1 ⟨1, m1, out⟩ ⟨4, m1, out⟩
      have h2 := Steps.one (P := segPow2L) (w := w') (X := X) (Y := Y) (s := ⟨1, m1, out⟩)
        (ins := .jz 8 4) (by rfl)
      simpa [exec, hm1R1] using h2
    refine ⟨m1, hsteps, ?_, ?_⟩
    · simp [m1, write, hR0]
    · intro a _ hR1; simp [m1, write, hR1]
  | succ d ih =>
    intro m out hd hN hZ hR0
    set k := Nat.log 2 n + 1 - (d + 1)
    have hk_le : k ≤ Nat.log 2 n := by omega
    have hpow_le : 2 ^ k ≤ n := by
      calc 2 ^ k ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by norm_num) hk_le
        _ ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hdiv_pos : 0 < n / 2 ^ k := Nat.div_pos hpow_le (Nat.pos_of_ne_zero (by positivity))
    have hdiv_lt : n / 2 ^ k < 2 ^ w' := lt_of_le_of_lt (Nat.div_le_self n _) hnlt
    let m1 := write m 8 ((m 0 / m 7) % 2 ^ w')
    have hm1R1 : m1 8 ≠ 0 := by
      simp [m1, write, hN, hR0, Nat.mod_eq_of_lt hdiv_lt]
      omega
    let m2 := write m1 7 ((m1 7 + m1 7) % 2 ^ w')
    have hpow_succ : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
    have hk1_le : k + 1 ≤ Nat.log 2 n + 1 := by omega
    have hpow_succ_lt : 2 ^ (k + 1) < 2 ^ w' :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hk1_le) h2L
    have hm2R0 : m2 7 = 2 ^ (Nat.log 2 n + 1 - d) := by
      have hk1_eq : k + 1 = Nat.log 2 n + 1 - d := by omega
      simp only [m2, m1, write, hR0]
      simp only [show (7 : ℕ) ≠ 8 by decide, ↓reduceIte, hpow_succ, hk1_eq]
      exact Nat.mod_eq_of_lt (by simpa [hk1_eq] using hpow_succ_lt)
    have hm2N : m2 0 = n := by simp [m2, m1, write, hN]
    have hm2Z : m2 1 = 0 := by simp [m2, m1, write, hZ]
    have h4 : Steps segPow2L w' X Y 4 ⟨0, m, out⟩ ⟨0, m2, out⟩ := by
      refine .succ (by rfl) ?_
      change Steps segPow2L w' X Y 3 ⟨1, m1, out⟩ ⟨0, m2, out⟩
      refine .succ (by rfl) ?_
      have h12 : exec w' X Y ⟨1, m1, out⟩ (.jz 8 4) = ⟨2, m1, out⟩ := by
        simp [exec, hm1R1]
      rw [h12]
      refine .succ (by rfl) ?_
      change Steps segPow2L w' X Y 1 ⟨3, m2, out⟩ ⟨0, m2, out⟩
      have h34 := Steps.one (P := segPow2L) (w := w') (X := X) (Y := Y) (s := ⟨3, m2, out⟩)
        (ins := .jz 1 0) (by rfl)
      simpa [exec, hm2Z] using h34
    obtain ⟨m', hrest, hm'7, hm'eq⟩ := ih m2 out (by omega) hm2N hm2Z hm2R0
    refine ⟨m', ?_, hm'7, ?_⟩
    · have htot := h4.trans hrest
      rwa [show 4 + (4 * d + 2) = 4 * (d + 1) + 2 by omega] at htot
    · intro a ha0 ha1
      rw [hm'eq a ha0 ha1]
      simp [m2, m1, write, ha0, ha1]

private def segPowC (c : ℕ) : List Instr :=
  [.const 3 1] ++ List.replicate c (.bin .mul 3 3 7)

private lemma run_segPowC_mul {n w' : ℕ} (X Y : Fin n → ℝ) (base : ℕ) :
    ∀ (k : ℕ) (m : ℕ → ℕ) (out : List (ℕ × ℕ)) (acc : ℕ),
      m 7 = base →
      m 3 = acc →
      acc * base ^ k < 2 ^ w' →
      Steps (List.replicate k (.bin .mul 3 3 7)) w' X Y k ⟨0, m, out⟩
        ⟨k, write m 3 (acc * base ^ k), out⟩ := by
  intro k
  induction k with
  | zero =>
    intro m out acc _ hM _
    have hm : write m 3 (acc * base ^ 0) = m := by
      funext a
      by_cases ha : a = 3
      · subst ha; simp [write, hM]
      · simp [write, ha]
    rw [hm]
    exact .zero _
  | succ k ih =>
    intro m out acc hR0 hM hlt
    have hstep1 : acc * base < 2 ^ w' := by
      cases base with
      | zero =>
        simp only [mul_zero]
        exact lt_of_le_of_lt (Nat.zero_le _) hlt
      | succ b =>
        have hpos : 1 ≤ (b + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have : acc * (b + 1) ≤ acc * (b + 1) ^ (k + 1) := by
          rw [pow_succ', ← mul_assoc]
          exact Nat.le_mul_of_pos_right _ hpos
        exact lt_of_le_of_lt this hlt
    let m1 := write m 3 (acc * base)
    have h1 : Steps (List.replicate (k + 1) (.bin .mul 3 3 7)) w' X Y 1
        ⟨0, m, out⟩ ⟨1, m1, out⟩ := by
      have hcur : current (List.replicate (k + 1) (.bin .mul 3 3 7)) ⟨0, m, out⟩ =
          some (.bin .mul 3 3 7) := by
        simp [current, List.replicate_succ]
      have ho := Steps.one (w := w') (X := X) (Y := Y) hcur
      simpa [exec, BinOp.eval, hM, hR0, Nat.mod_eq_of_lt hstep1, m1] using ho
    have hrest_raw := ih m1 out (acc * base) (by simp [m1, write, hR0]) (by simp [m1, write])
      (by rwa [mul_assoc, ← pow_succ'])
    have hrel := hrest_raw.relocate [.bin .mul 3 3 7] []
    have hprog_eq : [Instr.bin BinOp.mul 3 3 7] ++
        shiftProg ([Instr.bin BinOp.mul 3 3 7]).length (List.replicate k (Instr.bin BinOp.mul 3 3 7)) ++ [] =
        List.replicate (k + 1) (.bin .mul 3 3 7) := by
      simp [shiftProg, shiftInstr, List.replicate_succ, List.map_replicate]
    rw [hprog_eq] at hrel
    simp only [List.length_singleton, Nat.add_zero] at hrel
    have htot := h1.trans hrel
    have hmem_eq : write m1 3 (acc * base * base ^ k) = write m 3 (acc * base ^ (k + 1)) := by
      funext a
      by_cases ha : a = 3
      · subst ha; simp [m1, write, mul_assoc, pow_succ']
      · simp [m1, write, ha]
    rw [show 1 + k = k + 1 by omega, hmem_eq] at htot
    exact htot

private lemma run_segPowC {n w' : ℕ} (X Y : Fin n → ℝ) (c : ℕ) (m : ℕ → ℕ) (out : List (ℕ × ℕ))
    (hR0 : m 7 = 2 ^ (Nat.log 2 n + 1))
    (hpow : 2 ^ (c * (Nat.log 2 n + 1)) < 2 ^ w') :
    Steps (segPowC c) w' X Y (c + 1) ⟨0, m, out⟩
      ⟨c + 1, write m 3 (2 ^ (c * (Nat.log 2 n + 1))), out⟩ := by
  have h1lt : 1 < 2 ^ w' := lt_of_le_of_lt Nat.one_le_two_pow hpow
  let m1 := write m 3 1
  have h1 : Steps (segPowC c) w' X Y 1 ⟨0, m, out⟩ ⟨1, m1, out⟩ := by
    have hcur : current (segPowC c) ⟨0, m, out⟩ = some (.const 3 1) := by
      simp [segPowC, current]
    have ho := Steps.one (w := w') (X := X) (Y := Y) hcur
    simpa [exec, Nat.mod_eq_of_lt h1lt, m1] using ho
  have hmul_lt : 1 * (2 ^ (Nat.log 2 n + 1)) ^ c < 2 ^ w' := by
    simpa [one_mul, ← pow_mul, Nat.mul_comm] using hpow
  have hrest := run_segPowC_mul (w' := w') X Y (2 ^ (Nat.log 2 n + 1)) c m1 out 1
    (by simp [m1, write, hR0]) (by simp [m1, write]) hmul_lt
  have hrel := hrest.relocate [.const 3 1] []
  have hprog_eq : [Instr.const 3 1] ++
      shiftProg ([Instr.const 3 1]).length (List.replicate c (Instr.bin BinOp.mul 3 3 7)) ++ [] =
      segPowC c := by
    simp [segPowC, shiftProg, shiftInstr, List.map_replicate]
  rw [hprog_eq] at hrel
  simp only [List.length_singleton, Nat.add_zero] at hrel
  have htot := h1.trans hrel
  have hmem_eq : write m1 3 (1 * (2 ^ (Nat.log 2 n + 1)) ^ c) =
      write m 3 (2 ^ (c * (Nat.log 2 n + 1))) := by
    funext a
    by_cases ha : a = 3
    · subst ha; simp [m1, write, ← pow_mul, Nat.mul_comm]
    · simp [m1, write, ha]
  rw [show 1 + c = c + 1 by omega, hmem_eq] at htot
  exact htot

private def segInitPerms : List Instr :=
  [ .const 7 0
  , .bin .sub 8 0 7
  , .jz 8 9
  , .bin .add 9 4 7
  , .store 9 7
  , .bin .add 9 5 7
  , .store 9 7
  , .bin .add 7 7 2
  , .jz 1 1
  , .store 6 0
  ]

private lemma run_segInitPerms_loop {n w' : ℕ} (X Y : Fin n → ℝ)
    (hbig : 16 + 2 * n < 2 ^ w') :
    ∀ (d : ℕ) (m : ℕ → ℕ) (out : List (ℕ × ℕ)),
      d ≤ n →
      m 0 = n → m 1 = 0 → m 2 = 1 →
      m 4 = 16 → m 5 = 16 + n → m 6 = 16 + 2 * n →
      m 7 = n - d →
      (∀ i, i < n - d → m (16 + i) = i ∧ m (16 + n + i) = i) →
      (∀ a, 16 + 2 * n ≤ a → m a = 0) →
      ∃ m' : ℕ → ℕ,
        Steps segInitPerms w' X Y (8 * d + 2) ⟨1, m, out⟩ ⟨9, m', out⟩ ∧
        (∀ a, a < 7 → m' a = m a) ∧
        (∀ i, i < n → m' (16 + i) = i ∧ m' (16 + n + i) = i) ∧
        (∀ a, 16 + 2 * n ≤ a → m' a = 0) := by
  intro d
  induction d with
  | zero =>
    intro m out _ hN hZ hO hBX hBY hBP hR0 hinv hzero
    let m1 := write m 8 ((m 0 - m 7) % 2 ^ w')
    have hm1R1 : m1 8 = 0 := by simp [m1, write, hN, hR0]
    have h2 : Steps segInitPerms w' X Y 2 ⟨1, m, out⟩ ⟨9, m1, out⟩ := by
      refine .succ (by rfl) ?_
      change Steps segInitPerms w' X Y 1 ⟨2, m1, out⟩ ⟨9, m1, out⟩
      have ho := Steps.one (P := segInitPerms) (w := w') (X := X) (Y := Y) (s := ⟨2, m1, out⟩)
        (ins := .jz 8 9) (by rfl)
      simpa [exec, hm1R1] using ho
    refine ⟨m1, h2, ?_, ?_, ?_⟩
    · intro a ha; simp [m1, write, show a ≠ 8 by omega]
    · intro i hi
      have h1 : 16 + i ≠ 8 := by omega
      have h2 : 16 + n + i ≠ 8 := by omega
      simpa [m1, write, h1, h2] using hinv i (by omega)
    · intro a ha
      simpa [m1, write, show a ≠ 8 by omega] using hzero a ha
  | succ d ih =>
    intro m out hd hN hZ hO hBX hBY hBP hR0 hinv hzero
    set i := n - (d + 1)
    have hi : i < n := by omega
    let m1 := write m 8 ((m 0 - m 7) % 2 ^ w')
    have hm1R1 : m1 8 ≠ 0 := by
      simp [m1, write, hN, hR0, Nat.mod_eq_of_lt (show n - i < 2 ^ w' by omega)]
      omega
    let m2 := write m1 9 (16 + i)
    let m3 := write m2 (16 + i) i
    let m4 := write m3 9 (16 + n + i)
    let m5 := write m4 (16 + n + i) i
    let m6 := write m5 7 (i + 1)
    have h8 : Steps segInitPerms w' X Y 8 ⟨1, m, out⟩ ⟨1, m6, out⟩ := by
      refine .succ (by rfl) ?_
      change Steps segInitPerms w' X Y 7 ⟨2, m1, out⟩ ⟨1, m6, out⟩
      refine .succ (by rfl) ?_
      have hs2 : exec w' X Y ⟨2, m1, out⟩ (.jz 8 9) = ⟨3, m1, out⟩ := by simp [exec, hm1R1]
      rw [hs2]
      refine .succ (by rfl) ?_
      have hs3 : exec w' X Y ⟨3, m1, out⟩ (.bin .add 9 4 7) = ⟨4, m2, out⟩ := by
        simp [exec, BinOp.eval, m1, write, hBX, hR0, Nat.mod_eq_of_lt (show 16 + i < 2 ^ w' by omega), m2]
      rw [hs3]
      refine .succ (by rfl) ?_
      have hs4 : exec w' X Y ⟨4, m2, out⟩ (.store 9 7) = ⟨5, m3, out⟩ := by
        simp [exec, m2, m1, write, hR0, m3]
      rw [hs4]
      refine .succ (by rfl) ?_
      have hs5 : exec w' X Y ⟨5, m3, out⟩ (.bin .add 9 5 7) = ⟨6, m4, out⟩ := by
        have h1 : (16 + i : ℕ) ≠ 5 := by omega
        have h2 : (16 + i : ℕ) ≠ 7 := by omega
        simp [exec, BinOp.eval, m3, m2, m1, write, h1.symm, h2.symm, hBY, hR0,
          Nat.mod_eq_of_lt (show 16 + n + i < 2 ^ w' by omega), m4]
      rw [hs5]
      refine .succ (by rfl) ?_
      have hs6 : exec w' X Y ⟨6, m4, out⟩ (.store 9 7) = ⟨7, m5, out⟩ := by
        have h2 : (16 + i : ℕ) ≠ 7 := by omega
        simp [exec, m4, m3, m2, m1, write, h2.symm, hR0, m5]
      rw [hs6]
      refine .succ (by rfl) ?_
      have hs7 : exec w' X Y ⟨7, m5, out⟩ (.bin .add 7 7 2) = ⟨8, m6, out⟩ := by
        have h1 : (16 + n + i : ℕ) ≠ 7 := by omega
        have h2 : (16 + i : ℕ) ≠ 7 := by omega
        have h3 : (16 + n + i : ℕ) ≠ 2 := by omega
        have h4 : (16 + i : ℕ) ≠ 2 := by omega
        simp [exec, BinOp.eval, m5, m4, m3, m2, m1, write, h1.symm, h2.symm, h3.symm, h4.symm,
          hR0, hO, Nat.mod_eq_of_lt (show i + 1 < 2 ^ w' by omega), m6]
      rw [hs7]
      have ho := Steps.one (P := segInitPerms) (w := w') (X := X) (Y := Y) (s := ⟨8, m6, out⟩)
        (ins := .jz 1 1) (by rfl)
      have hm6Z : m6 1 = 0 := by
        have h1 : (16 + n + i : ℕ) ≠ 1 := by omega
        have h2 : (16 + i : ℕ) ≠ 1 := by omega
        simp [m6, m5, m4, m3, m2, m1, write, h1.symm, h2.symm, hZ]
      simpa [exec, hm6Z] using ho
    have hfix : ∀ a, a < 7 → m6 a = m a := by
      intro a ha
      simp [m6, m5, m4, m3, m2, m1, write, show a ≠ 7 by omega, show a ≠ 8 by omega,
        show a ≠ 9 by omega, show a ≠ 16 + i by omega, show a ≠ 16 + n + i by omega]
    obtain ⟨m', hrest, hfix', hinv', hzero'⟩ := ih m6 out (by omega)
      (by rw [hfix _ (by omega), hN]) (by rw [hfix _ (by omega), hZ])
      (by rw [hfix _ (by omega), hO]) (by rw [hfix _ (by omega), hBX])
      (by rw [hfix _ (by omega), hBY]) (by rw [hfix _ (by omega), hBP])
      (by simp [m6, write]; omega)
      (by
        intro j hj
        by_cases hji : j = i
        · rw [hji]
          have hne : 16 + i ≠ 16 + n + i := by omega
          constructor
          · simp [m6, m5, m4, m3, write, show 16 + i ≠ 7 by omega,
              show 16 + i ≠ 9 by omega, hne]
          · simp [m6, m5, write, show 16 + n + i ≠ 7 by omega]
        · have hlt : j < n - (d + 1) := by omega
          obtain ⟨hx, hy⟩ := hinv j hlt
          constructor
          · simp [m6, m5, m4, m3, m2, m1, write, show 16 + j ≠ 7 by omega,
              show 16 + j ≠ 8 by omega, show 16 + j ≠ 9 by omega,
              show 16 + j ≠ 16 + i by omega, show 16 + j ≠ 16 + n + i by omega, hx]; omega
          · simp [m6, m5, m4, m3, m2, m1, write, show 16 + n + j ≠ 7 by omega,
              show 16 + n + j ≠ 8 by omega, show 16 + n + j ≠ 9 by omega,
              show 16 + n + j ≠ 16 + i by omega, show 16 + n + j ≠ 16 + n + i by omega, hy]; omega)
      (by
        intro a ha
        simp [m6, m5, m4, m3, m2, m1, write, show a ≠ 7 by omega, show a ≠ 8 by omega,
          show a ≠ 9 by omega, show a ≠ 16 + i by omega, show a ≠ 16 + n + i by omega,
          hzero a ha])
    refine ⟨m', ?_, fun a ha => by rw [hfix' a ha, hfix a ha], hinv', hzero'⟩
    have htot := h8.trans hrest
    rwa [show 8 + (8 * d + 2) = 8 * (d + 1) + 2 by omega] at htot

private lemma run_segInitPerms {n w' : ℕ} (X Y : Fin n → ℝ) (m : ℕ → ℕ) (out : List (ℕ × ℕ))
    (hbig : 16 + 2 * n < 2 ^ w')
    (hN : m 0 = n) (hZ : m 1 = 0) (hO : m 2 = 1)
    (hBX : m 4 = 16) (hBY : m 5 = 16 + n) (hBP : m 6 = 16 + 2 * n)
    (hzero : ∀ a, 16 ≤ a → m a = 0) :
    ∃ m' : ℕ → ℕ,
      Steps segInitPerms w' X Y (8 * n + 4) ⟨0, m, out⟩ ⟨10, m', out⟩ ∧
      (∀ a, a < 7 → m' a = m a) ∧
      (∀ i, i < n → m' (16 + i) = i ∧ m' (16 + n + i) = i) ∧
      m' (16 + 2 * n) = n ∧
      (∀ a, 1 ≤ a → m' (16 + 2 * n + a) = 0) := by
  let m0 := write m 7 0
  have h1 : Steps segInitPerms w' X Y 1 ⟨0, m, out⟩ ⟨1, m0, out⟩ := by
    have ho := Steps.one (P := segInitPerms) (w := w') (X := X) (Y := Y) (s := ⟨0, m, out⟩)
      (ins := .const 7 0) (by rfl)
    simpa [exec, m0] using ho
  obtain ⟨m1, hloop, hfix1, hinv1, hzero1⟩ := run_segInitPerms_loop (w' := w') X Y hbig n m0 out
    le_rfl (by simp [m0, write, hN]) (by simp [m0, write, hZ]) (by simp [m0, write, hO])
    (by simp [m0, write, hBX]) (by simp [m0, write, hBY]) (by simp [m0, write, hBP])
    (by simp [m0, write]) (by intro i hi; omega)
    (by intro a ha; simp [m0, write, show a ≠ 7 by omega, hzero a (by omega)])
  let m2 := write m1 (16 + 2 * n) n
  have hlast : Steps segInitPerms w' X Y 1 ⟨9, m1, out⟩ ⟨10, m2, out⟩ := by
    have ho := Steps.one (P := segInitPerms) (w := w') (X := X) (Y := Y) (s := ⟨9, m1, out⟩)
      (ins := .store 6 0) (by rfl)
    have hbp1 : m1 6 = 16 + 2 * n := by rw [hfix1 _ (by omega)]; simp [m0, write, hBP]
    have hn1 : m1 0 = n := by rw [hfix1 _ (by omega)]; simp [m0, write, hN]
    simpa [exec, hbp1, hn1, m2] using ho
  have htot := (h1.trans hloop).trans hlast
  refine ⟨m2, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [show 1 + (8 * n + 2) + 1 = 8 * n + 4 by omega] at htot
  · intro a ha
    dsimp only [m2]
    rw [write_ne _ _ _ _ (by omega), hfix1 a ha]
    dsimp only [m0]
    rw [write_ne _ _ _ _ (by omega)]
  · intro i hi
    obtain ⟨hx, hy⟩ := hinv1 i hi
    exact ⟨by simp only [m2, write]; rw [if_neg (by omega)]; exact hx,
           by simp only [m2, write]; rw [if_neg (by omega)]; exact hy⟩
  · simp [m2, write]
  · intro a ha
    simp only [m2]
    rw [write_ne _ _ _ _ (by omega)]
    exact hzero1 (16 + 2 * n + a) (by omega)

/-! ### Bubble sort segment -/

private def segBubbleSort (baseCell : ℕ) (isX : Bool) : List Instr :=
  [ .bin .add 7 0 1
  , .jz 7 19
  , .const 8 0
  , .bin .sub 9 7 2
  , .bin .sub 9 9 8
  , .jz 9 17
  , .bin .add 10 baseCell 8
  , .bin .add 11 10 2
  , .load 12 10
  , .load 13 11
  , if isX then .cmp 9 12 1 13 1 else .cmp 9 1 12 1 13
  , .jz 9 13
  , .jz 1 15
  , .store 10 13
  , .store 11 12
  , .bin .add 8 8 2
  , .jz 1 3
  , .bin .sub 7 7 2
  , .jz 1 1
  ]

private def arrOf (m : ℕ → ℕ) (base len : ℕ) : List ℕ :=
  (List.range len).map (fun i => m (base + i))

private lemma arrOf_swap_perm (m : ℕ → ℕ) (base len j : ℕ) (hj : j + 1 < len) :
    List.Perm (arrOf (write (write m (base + j) (m (base + j + 1))) (base + j + 1) (m (base + j))) base len)
      (arrOf m base len) := by
  let m' := write (write m (base + j) (m (base + j + 1))) (base + j + 1) (m (base + j))
  have hsplit : List.range len =
      List.range j ++ [j, j + 1] ++ (List.range (len - (j + 2))).map (fun t => j + 2 + t) := by
    have h1 : len = j + (2 + (len - (j + 2))) := by omega
    conv_lhs => rw [h1]
    rw [List.range_add, List.range_add]
    have h2 : List.range 2 = [0, 1] := rfl
    rw [h2]
    simp [List.map_map, Function.comp_def, Nat.add_assoc]
  unfold arrOf
  rw [hsplit]
  simp only [List.map_append, List.map_cons, List.map_nil]
  have hp1 : (List.range j).map (fun i => m' (base + i)) =
      (List.range j).map (fun i => m (base + i)) := by
    refine List.map_congr_left ?_
    intro i hi
    rw [List.mem_range] at hi
    simp only [m', write]
    rw [if_neg (by omega), if_neg (by omega)]
  have hp2 : ((List.range (len - (j + 2))).map (fun t => j + 2 + t)).map (fun i => m' (base + i)) =
      ((List.range (len - (j + 2))).map (fun t => j + 2 + t)).map (fun i => m (base + i)) := by
    refine List.map_congr_left ?_
    intro i hi
    simp only [List.mem_map, List.mem_range] at hi
    obtain ⟨t, _, rfl⟩ := hi
    simp only [m', write]
    rw [if_neg (by omega), if_neg (by omega)]
  have hmid : List.Perm [m' (base + j), m' (base + (j + 1))] [m (base + j), m (base + (j + 1))] := by
    have ha : m' (base + j) = m (base + j + 1) := by
      simp [m', write, show base + j ≠ base + j + 1 by omega]
    have hb : m' (base + (j + 1)) = m (base + j) := by
      rw [show base + (j + 1) = base + j + 1 by omega]
      simp [m', write]
    rw [ha, hb, show base + (j + 1) = base + j + 1 by omega]
    exact List.Perm.swap _ _ []
  rw [hp1, hp2]
  exact ((List.Perm.refl _).append hmid).append (List.Perm.refl _)

private lemma cmp_key_iff {n : ℕ} (X Y : Fin n → ℝ) (isX : Bool) (a b : ℕ) :
    (if isX then readIn X a + readIn Y 0 ≤ readIn X b + readIn Y 0
     else readIn X 0 + readIn Y a ≤ readIn X 0 + readIn Y b) ↔
    (if isX then readIn X a else readIn Y a) ≤ (if isX then readIn X b else readIn Y b) := by
  cases isX <;> simp

private lemma run_bubble_inner {n w' : ℕ} (X Y : Fin n → ℝ)
    (baseCell : ℕ) (isX : Bool) (base m0 : ℕ)
    (hbc_lt : baseCell < 7) (hbase_ge : 16 ≤ base) (hbig : base + n < 2 ^ w')
    (hm0 : 1 ≤ m0) (hm0_le : m0 ≤ n) :
    ∀ (d : ℕ) (m : ℕ → ℕ) (out : List (ℕ × ℕ)),
      d ≤ m0 - 1 →
      m 1 = 0 → m 2 = 1 → m baseCell = base →
      m 7 = m0 → m 8 = m0 - 1 - d →
      (∀ i, i ≤ m0 - 1 - d →
        (if isX then readIn X (m (base + i)) else readIn Y (m (base + i))) ≤
        (if isX then readIn X (m (base + (m0 - 1 - d))) else readIn Y (m (base + (m0 - 1 - d))))) →
      ∃ (k : ℕ) (m' : ℕ → ℕ),
        k ≤ 14 * d + 3 ∧
        Steps (segBubbleSort baseCell isX) w' X Y k ⟨3, m, out⟩ ⟨17, m', out⟩ ∧
        (∀ a, a < 7 → m' a = m a) ∧
        m' 7 = m0 ∧
        (∀ a, a < base ∨ base + m0 ≤ a → a ∉ ({8, 9, 10, 11, 12, 13} : Finset ℕ) → m' a = m a) ∧
        List.Perm (arrOf m' base m0) (arrOf m base m0) ∧
        (∀ i, i < m0 →
          (if isX then readIn X (m' (base + i)) else readIn Y (m' (base + i))) ≤
          (if isX then readIn X (m' (base + (m0 - 1))) else readIn Y (m' (base + (m0 - 1))))) := by
  intro d
  induction d with
  | zero =>
    intro m out _ hZ hO hB hR0 hR1 hmax
    let m1 := write m 9 ((m 7 - m 2) % 2 ^ w')
    let m2 := write m1 9 ((m1 9 - m1 8) % 2 ^ w')
    have hm2R2 : m2 9 = 0 := by
      simp [m2, m1, write, hR0, hO, hR1, Nat.mod_eq_of_lt (show m0 - 1 < 2 ^ w' by omega)]
    have h3 : Steps (segBubbleSort baseCell isX) w' X Y 3 ⟨3, m, out⟩ ⟨17, m2, out⟩ := by
      refine .succ (by rfl) ?_
      change Steps (segBubbleSort baseCell isX) w' X Y 2 ⟨4, m1, out⟩ ⟨17, m2, out⟩
      refine .succ (by rfl) ?_
      change Steps (segBubbleSort baseCell isX) w' X Y 1 ⟨5, m2, out⟩ ⟨17, m2, out⟩
      have ho := Steps.one (P := segBubbleSort baseCell isX) (w := w') (X := X) (Y := Y)
        (s := ⟨5, m2, out⟩) (ins := .jz 9 17) (by rfl)
      simpa [exec, hm2R2] using ho
    refine ⟨3, m2, by omega, h3, ?_, ?_, ?_, ?_, ?_⟩
    · intro a ha; simp [m2, m1, write, show a ≠ 9 by omega]
    · simp [m2, m1, write, hR0]
    · intro a _ hnot
      have hne : a ≠ 9 := by intro h; exact hnot (by simp [h])
      simp [m2, m1, write, hne]
    · have heq : arrOf m2 base m0 = arrOf m base m0 := by
        unfold arrOf
        refine List.map_congr_left ?_
        intro i _
        simp [m2, m1, write, show base + i ≠ 9 by omega]
      rw [heq]
    · intro i hi
      have heq : ∀ x, m2 (base + x) = m (base + x) := fun x => by
        simp [m2, m1, write, show base + x ≠ 9 by omega]
      simp only [heq]
      exact hmax i (by omega)
  | succ d ih =>
    intro m out hd hZ hO hB hR0 hR1 hmax
    set j := m0 - 1 - (d + 1)
    have hj1 : j + 1 < m0 := by omega
    let key : ℕ → ℝ := fun idx => if isX then readIn X idx else readIn Y idx
    let m1 := write m 9 (m0 - 1)
    let m2 := write m1 9 (m0 - 1 - j)
    let m3 := write m2 10 (base + j)
    let m4 := write m3 11 (base + j + 1)
    let m5 := write m4 12 (m (base + j))
    let m6 := write m5 13 (m (base + j + 1))
    let cmpVal : ℕ := if key (m (base + j)) ≤ key (m (base + j + 1)) then 1 else 0
    let m7 := write m6 9 cmpVal
    have hprefix : Steps (segBubbleSort baseCell isX) w' X Y 8 ⟨3, m, out⟩ ⟨11, m7, out⟩ := by
      refine .succ (by rfl) ?_
      have hs3 : exec w' X Y ⟨3, m, out⟩ (.bin .sub 9 7 2) = ⟨4, m1, out⟩ := by
        simp [exec, BinOp.eval, hR0, hO, Nat.mod_eq_of_lt (show m0 - 1 < 2 ^ w' by omega), m1]
      rw [hs3]
      refine .succ (by rfl) ?_
      have hs4 : exec w' X Y ⟨4, m1, out⟩ (.bin .sub 9 9 8) = ⟨5, m2, out⟩ := by
        simp [exec, BinOp.eval, m1, write, hR1,
          Nat.mod_eq_of_lt (show m0 - 1 - j < 2 ^ w' by omega), m2]
      rw [hs4]
      refine .succ (by rfl) ?_
      have hm2R2 : m2 9 ≠ 0 := by simp [m2, write]; omega
      have hs5 : exec w' X Y ⟨5, m2, out⟩ (.jz 9 17) = ⟨6, m2, out⟩ := by simp [exec, hm2R2]
      rw [hs5]
      refine .succ (by rfl) ?_
      have hs6 : exec w' X Y ⟨6, m2, out⟩ (.bin .add 10 baseCell 8) = ⟨7, m3, out⟩ := by
        simp [exec, BinOp.eval, m2, m1, write, show baseCell ≠ 9 by omega, hB, hR1,
          Nat.mod_eq_of_lt (show base + j < 2 ^ w' by omega), m3]
      rw [hs6]
      refine .succ (by rfl) ?_
      have hs7 : exec w' X Y ⟨7, m3, out⟩ (.bin .add 11 10 2) = ⟨8, m4, out⟩ := by
        simp [exec, BinOp.eval, m3, m2, m1, write, hO,
          Nat.mod_eq_of_lt (show base + j + 1 < 2 ^ w' by omega), m4]
      rw [hs7]
      refine .succ (by rfl) ?_
      have hs8 : exec w' X Y ⟨8, m4, out⟩ (.load 12 10) = ⟨9, m5, out⟩ := by
        simp [exec, m4, m3, m2, m1, write, show base + j ≠ 11 by omega,
          show base + j ≠ 10 by omega, show base + j ≠ 9 by omega, m5]
      rw [hs8]
      refine .succ (by rfl) ?_
      have hs9 : exec w' X Y ⟨9, m5, out⟩ (.load 13 11) = ⟨10, m6, out⟩ := by
        simp [exec, m5, m4, m3, m2, m1, write, show base + j + 1 ≠ 12 by omega,
          show base + j + 1 ≠ 11 by omega, show base + j + 1 ≠ 10 by omega,
          show base + j + 1 ≠ 9 by omega, m6]
      rw [hs9]
      have ho := Steps.one (P := segBubbleSort baseCell isX) (w := w') (X := X) (Y := Y)
        (s := ⟨10, m6, out⟩)
        (ins := if isX then .cmp 9 12 1 13 1 else .cmp 9 1 12 1 13)
        (by cases isX <;> rfl)
      have hm6Z : m6 1 = 0 := by simp [m6, m5, m4, m3, m2, m1, write, hZ]
      have hm6R5 : m6 12 = m (base + j) := by simp [m6, m5, write]
      have hm6R6 : m6 13 = m (base + j + 1) := by simp [m6, write]
      have hcmp_eq : exec w' X Y ⟨10, m6, out⟩
          (if isX then .cmp 9 12 1 13 1 else .cmp 9 1 12 1 13) =
          ⟨11, m7, out⟩ := by
        cases isX <;> simp [exec, hm6Z, hm6R5, hm6R6, m7, cmpVal, key]
      rwa [hcmp_eq] at ho
    have hlt_j1 : j + 1 < 2 ^ w' := by omega
    by_cases hle : key (m (base + j)) ≤ key (m (base + j + 1))
    · -- No swap: 11 -> 12 -> 15 -> 16 -> 3 (4 steps; total 12 steps)
      have hm7R2 : m7 9 = 1 := by simp [m7, write, cmpVal, hle]
      let m8 := write m7 8 (j + 1)
      have hmid : Steps (segBubbleSort baseCell isX) w' X Y 4 ⟨11, m7, out⟩ ⟨3, m8, out⟩ := by
        refine .succ (by rfl) ?_
        have hs11 : exec w' X Y ⟨11, m7, out⟩ (.jz 9 13) = ⟨12, m7, out⟩ := by
          simp [exec, hm7R2]
        rw [hs11]
        refine .succ (by rfl) ?_
        have hm7Z : m7 1 = 0 := by simp [m7, m6, m5, m4, m3, m2, m1, write, hZ]
        have hs12 : exec w' X Y ⟨12, m7, out⟩ (.jz 1 15) = ⟨15, m7, out⟩ := by
          simp [exec, hm7Z]
        rw [hs12]
        refine .succ (by rfl) ?_
        have hs15 : exec w' X Y ⟨15, m7, out⟩ (.bin .add 8 8 2) = ⟨16, m8, out⟩ := by
          simp [exec, BinOp.eval, m7, m6, m5, m4, m3, m2, m1, write, hR1, hO,
            Nat.mod_eq_of_lt hlt_j1, m8]
        rw [hs15]
        have ho := Steps.one (P := segBubbleSort baseCell isX) (w := w') (X := X) (Y := Y)
          (s := ⟨16, m8, out⟩) (ins := .jz 1 3) (by rfl)
        have hm8Z : m8 1 = 0 := by simp [m8, m7, m6, m5, m4, m3, m2, m1, write, hZ]
        simpa [exec, hm8Z] using ho
      have hm8_eq : ∀ a, a ∉ ({8, 9, 10, 11, 12, 13} : Finset ℕ) → m8 a = m a := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ha
        simp [m8, m7, m6, m5, m4, m3, m2, m1, write, h1, h2, h3, h4, h5, h6]
      have hm8_arr : ∀ i, m8 (base + i) = m (base + i) := fun i =>
        hm8_eq (base + i) (by simp; omega)
      obtain ⟨k', m', hk', hrest, hfix', hR0', hout', hperm', hmax'⟩ :=
        ih m8 out (by omega)
          (by rw [hm8_eq _ (by simp), hZ]) (by rw [hm8_eq _ (by simp), hO])
          (by rw [hm8_eq _ (by simp; omega), hB]) (by rw [hm8_eq _ (by simp), hR0])
          (by simp [m8, write]; omega)
          (by
            intro i hi
            rw [show m0 - 1 - d = j + 1 by omega] at hi ⊢
            simp only [hm8_arr]
            by_cases hij : i ≤ j
            · exact le_trans (hmax i hij) hle
            · have : i = j + 1 := by omega
              subst this; exact le_rfl)
      refine ⟨8 + 4 + k', m', by omega, (hprefix.trans hmid).trans hrest, ?_, hR0', ?_, ?_, hmax'⟩
      · intro a ha; rw [hfix' a ha, hm8_eq a (by simp; omega)]
      · intro a ha hnot; rw [hout' a ha hnot, hm8_eq a hnot]
      · have : arrOf m8 base m0 = arrOf m base m0 := by
          unfold arrOf; exact List.map_congr_left (fun i _ => hm8_arr i)
        rwa [this] at hperm'
    · -- Swap: 11 -> 13 -> 14 -> 15 -> 16 -> 3 (5 steps; total 13 steps)
      have hm7R2 : m7 9 = 0 := by simp [m7, write, cmpVal, hle]
      let m8 := write m7 (base + j) (m (base + j + 1))
      let m9 := write m8 (base + j + 1) (m (base + j))
      let m10 := write m9 8 (j + 1)
      have hmid : Steps (segBubbleSort baseCell isX) w' X Y 5 ⟨11, m7, out⟩ ⟨3, m10, out⟩ := by
        refine .succ (by rfl) ?_
        have hs11 : exec w' X Y ⟨11, m7, out⟩ (.jz 9 13) = ⟨13, m7, out⟩ := by
          simp [exec, hm7R2]
        rw [hs11]
        refine .succ (by rfl) ?_
        have hs13 : exec w' X Y ⟨13, m7, out⟩ (.store 10 13) = ⟨14, m8, out⟩ := by
          simp [exec, m7, m6, m5, m4, m3, write, m8]
        rw [hs13]
        refine .succ (by rfl) ?_
        have hs14 : exec w' X Y ⟨14, m8, out⟩ (.store 11 12) = ⟨15, m9, out⟩ := by
          simp [exec, m8, m7, m6, m5, m4, write, show 11 ≠ base + j by omega,
            show 12 ≠ base + j by omega, m9]
        rw [hs14]
        refine .succ (by rfl) ?_
        have hs15 : exec w' X Y ⟨15, m9, out⟩ (.bin .add 8 8 2) = ⟨16, m10, out⟩ := by
          simp [exec, BinOp.eval, m9, m8, m7, m6, m5, m4, m3, m2, m1, write,
            show 8 ≠ base + j + 1 by omega, show 8 ≠ base + j by omega,
            show 2 ≠ base + j + 1 by omega, show 2 ≠ base + j by omega,
            hR1, hO, Nat.mod_eq_of_lt hlt_j1, m10]
        rw [hs15]
        have ho := Steps.one (P := segBubbleSort baseCell isX) (w := w') (X := X) (Y := Y)
          (s := ⟨16, m10, out⟩) (ins := .jz 1 3) (by rfl)
        have hm10Z : m10 1 = 0 := by
          simp [m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, write,
            show 1 ≠ base + j + 1 by omega, show 1 ≠ base + j by omega, hZ]; omega
        simpa [exec, hm10Z] using ho
      have hm10_out : ∀ a, a ≠ base + j → a ≠ base + j + 1 →
          a ∉ ({8, 9, 10, 11, 12, 13} : Finset ℕ) → m10 a = m a := by
        intro a ha1 ha2 hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hnot
        simp [m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, write, ha1, ha2, h1, h2, h3, h4, h5, h6]
      have hm10_arr_eq : arrOf m10 base m0 =
          arrOf (write (write m (base + j) (m (base + j + 1))) (base + j + 1) (m (base + j))) base m0 := by
        unfold arrOf
        refine List.map_congr_left ?_
        intro i _
        by_cases h1 : base + i = base + j + 1
        · rw [h1]; simp only [m10, m9, write]; rw [if_neg (by omega)]; simp
        · by_cases h2 : base + i = base + j
          · rw [h2]; simp [m10, m9, m8, write, show base + j ≠ 8 by omega, show base + j ≠ base + j + 1 by omega]
          · rw [hm10_out (base + i) h2 h1 (by simp; omega)]
            simp only [write]; rw [if_neg h1, if_neg h2]
      have hswap_perm : List.Perm (arrOf m10 base m0) (arrOf m base m0) := by
        rw [hm10_arr_eq]
        exact arrOf_swap_perm m base m0 j hj1
      have hgt : key (m (base + j + 1)) ≤ key (m (base + j)) := le_of_lt (not_le.mp hle)
      obtain ⟨k', m', hk', hrest, hfix', hR0', hout', hperm', hmax'⟩ :=
        ih m10 out (by omega)
          (by rw [hm10_out _ (by omega) (by omega) (by simp), hZ])
          (by rw [hm10_out _ (by omega) (by omega) (by simp), hO])
          (by rw [hm10_out _ (by omega) (by omega) (by simp; omega), hB])
          (by rw [hm10_out _ (by omega) (by omega) (by simp), hR0])
          (by simp [m10, write]; omega)
          (by
            intro i hi
            rw [show m0 - 1 - d = j + 1 by omega] at hi ⊢
            have hm10_j1 : m10 (base + (j + 1)) = m (base + j) := by
              rw [show base + (j + 1) = base + j + 1 by omega]
              simp [m10, m9, write, show base + j + 1 ≠ 8 by omega]
            rw [hm10_j1]
            by_cases hij1 : i = j + 1
            · rw [hij1, hm10_j1]
            · by_cases hij : i = j
              · rw [hij]
                have hm10_j : m10 (base + j) = m (base + j + 1) := by
                  simp [m10, m9, m8, write, show base + j ≠ 8 by omega,
                    show base + j ≠ base + j + 1 by omega]
                rw [hm10_j]
                exact hgt
              · have : m10 (base + i) = m (base + i) :=
                  hm10_out (base + i) (by omega) (by omega) (by simp; omega)
                rw [this]
                exact hmax i (by omega))
      refine ⟨8 + 5 + k', m', by omega, (hprefix.trans hmid).trans hrest, ?_, hR0', ?_, ?_, hmax'⟩
      · intro a ha; rw [hfix' a ha, hm10_out a (by omega) (by omega) (by simp; omega)]
      · intro a ha hnot
        rw [hout' a ha hnot, hm10_out a (by omega) (by omega) hnot]
      · exact hperm'.trans hswap_perm

private lemma arrOf_perm_prefix_extend (m m' : ℕ → ℕ) (base len k : ℕ) (hk : k ≤ len)
    (hpref : List.Perm (arrOf m' base k) (arrOf m base k))
    (hsuff : ∀ i, k ≤ i → i < len → m' (base + i) = m (base + i)) :
    List.Perm (arrOf m' base len) (arrOf m base len) := by
  have hsplit : List.range len = List.range k ++ (List.range (len - k)).map (fun t => k + t) := by
    have : len = k + (len - k) := by omega
    conv_lhs => rw [this]
    exact List.range_add
  unfold arrOf at hpref ⊢
  rw [hsplit, List.map_append, List.map_append]
  have hsuff_eq : ((List.range (len - k)).map (fun t => k + t)).map (fun i => m' (base + i)) =
      ((List.range (len - k)).map (fun t => k + t)).map (fun i => m (base + i)) := by
    refine List.map_congr_left ?_
    intro i hi
    simp only [List.mem_map, List.mem_range] at hi
    obtain ⟨t, ht, rfl⟩ := hi
    exact hsuff (k + t) (by omega) (by omega)
  rw [hsuff_eq]
  exact hpref.append (List.Perm.refl _)

private lemma run_bubble_outer {n w' : ℕ} (X Y : Fin n → ℝ)
    (baseCell : ℕ) (isX : Bool) (base : ℕ)
    (hbc_lt : baseCell < 7) (hbase_ge : 16 ≤ base) (hbig : base + n < 2 ^ w') :
    ∀ (m0 : ℕ) (m : ℕ → ℕ) (out : List (ℕ × ℕ)),
      m0 ≤ n →
      m 1 = 0 → m 2 = 1 → m baseCell = base → m 7 = m0 →
      (∀ i j, m0 ≤ i → i ≤ j → j < n →
        (if isX then readIn X (m (base + i)) else readIn Y (m (base + i))) ≤
        (if isX then readIn X (m (base + j)) else readIn Y (m (base + j)))) →
      (∀ i j, i < m0 → m0 ≤ j → j < n →
        (if isX then readIn X (m (base + i)) else readIn Y (m (base + i))) ≤
        (if isX then readIn X (m (base + j)) else readIn Y (m (base + j)))) →
      ∃ (k : ℕ) (m' : ℕ → ℕ),
        k ≤ (14 * n + 7) * m0 + 1 ∧
        Steps (segBubbleSort baseCell isX) w' X Y k ⟨1, m, out⟩ ⟨19, m', out⟩ ∧
        (∀ a, a < 7 → m' a = m a) ∧
        (∀ a, a < base ∨ base + n ≤ a → a ∉ ({7, 8, 9, 10, 11, 12, 13} : Finset ℕ) → m' a = m a) ∧
        List.Perm (arrOf m' base n) (arrOf m base n) ∧
        (∀ i j, i ≤ j → j < n →
          (if isX then readIn X (m' (base + i)) else readIn Y (m' (base + i))) ≤
          (if isX then readIn X (m' (base + j)) else readIn Y (m' (base + j)))) := by
  intro m0
  induction m0 with
  | zero =>
    intro m out _ _ _ _ hR0 hsort _
    have h1 : Steps (segBubbleSort baseCell isX) w' X Y 1 ⟨1, m, out⟩ ⟨19, m, out⟩ := by
      have ho := Steps.one (P := segBubbleSort baseCell isX) (w := w') (X := X) (Y := Y)
        (s := ⟨1, m, out⟩) (ins := .jz 7 19) (by rfl)
      simpa [exec, hR0] using ho
    exact ⟨1, m, by omega, h1, fun _ _ => rfl, fun _ _ _ => rfl, List.Perm.refl _,
      fun i j hij hj => hsort i j (Nat.zero_le _) hij hj⟩
  | succ m0 ih =>
    intro m out hm0 hZ hO hB hR0 hsort hsplit
    let m1 := write m 8 0
    have hstart : Steps (segBubbleSort baseCell isX) w' X Y 2 ⟨1, m, out⟩ ⟨3, m1, out⟩ := by
      refine .succ (by rfl) ?_
      have hs1 : exec w' X Y ⟨1, m, out⟩ (.jz 7 19) = ⟨2, m, out⟩ := by
        simp [exec, hR0]
      rw [hs1]
      have ho := Steps.one (P := segBubbleSort baseCell isX) (w := w') (X := X) (Y := Y)
        (s := ⟨2, m, out⟩) (ins := .const 8 0) (by rfl)
      simpa [exec, m1] using ho
    obtain ⟨kIn, m2, hkIn, hIn, hfix2, hR0_2, hout2, hperm2, hmax2⟩ :=
      run_bubble_inner (w' := w') X Y baseCell isX base (m0 + 1) hbc_lt hbase_ge hbig
        (Nat.succ_pos _) hm0 m0 m1 out le_rfl
        (by simp [m1, write, hZ]) (by simp [m1, write, hO])
        (by simp [m1, write, show baseCell ≠ 8 by omega, hB])
        (by simp [m1, write, hR0]) (by simp [m1, write])
        (by
          intro i hi
          have hi0 : i = 0 := by omega
          have h0 : m0 + 1 - 1 - m0 = 0 := by omega
          rw [hi0, h0])
    let m3 := write m2 7 m0
    have hend : Steps (segBubbleSort baseCell isX) w' X Y 2 ⟨17, m2, out⟩ ⟨1, m3, out⟩ := by
      refine .succ (by rfl) ?_
      have hs17 : exec w' X Y ⟨17, m2, out⟩ (.bin .sub 7 7 2) = ⟨18, m3, out⟩ := by
        have hO2 : m2 2 = 1 := by rw [hfix2 _ (by omega)]; simp [m1, write, hO]
        simp [exec, BinOp.eval, hR0_2, hO2, Nat.mod_eq_of_lt (show m0 < 2 ^ w' by omega), m3]
      rw [hs17]
      have ho := Steps.one (P := segBubbleSort baseCell isX) (w := w') (X := X) (Y := Y)
        (s := ⟨18, m3, out⟩) (ins := .jz 1 1) (by rfl)
      have hZ3 : m3 1 = 0 := by
        dsimp only [m3]; rw [write_ne _ _ _ _ (by omega), hfix2 _ (by omega)]; simp [m1, write, hZ]
      simpa [exec, hZ3] using ho
    have hm3_eq_m2 : ∀ a, a ≠ 7 → m3 a = m2 a := fun a ha => write_ne _ _ _ _ ha
    have hm3_arr : ∀ i, m3 (base + i) = m2 (base + i) := fun i => hm3_eq_m2 _ (by omega)
    have hm2_suff : ∀ i, m0 + 1 ≤ i → m2 (base + i) = m (base + i) := by
      intro i hi
      rw [hout2 (base + i) (Or.inr (by omega)) (by simp; omega)]
      simp [m1, write, show base + i ≠ 8 by omega]
    have hm2_mem : ∀ i, i < m0 + 1 → ∃ idx < m0 + 1, m2 (base + i) = m (base + idx) := by
      intro i hi
      have hmem : m2 (base + i) ∈ arrOf m2 base (m0 + 1) := by
        unfold arrOf
        exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
      have hmem1 : m2 (base + i) ∈ arrOf m1 base (m0 + 1) := hperm2.mem_iff.mp hmem
      unfold arrOf at hmem1
      obtain ⟨idx, hidx, heq⟩ := List.mem_map.mp hmem1
      rw [List.mem_range] at hidx
      exact ⟨idx, hidx, by simpa [m1, write, show base + idx ≠ 8 by omega] using heq.symm⟩
    have hperm_full : List.Perm (arrOf m3 base n) (arrOf m base n) := by
      have hpref3 : List.Perm (arrOf m3 base (m0 + 1)) (arrOf m base (m0 + 1)) := by
        have h1 : arrOf m3 base (m0 + 1) = arrOf m2 base (m0 + 1) := by
          unfold arrOf; exact List.map_congr_left (fun i _ => hm3_arr i)
        have h2 : arrOf m1 base (m0 + 1) = arrOf m base (m0 + 1) := by
          unfold arrOf
          exact List.map_congr_left (fun i _ => by simp [m1, write, show base + i ≠ 8 by omega])
        rw [h1, ← h2]
        exact hperm2
      exact arrOf_perm_prefix_extend m m3 base n (m0 + 1) hm0 hpref3
        (fun i hi _ => by rw [hm3_arr, hm2_suff i hi])
    obtain ⟨kRest, m', hkRest, hrest, hfix', hout', hperm', hsort'⟩ :=
      ih m3 out (by omega)
        (by rw [hm3_eq_m2 _ (by omega), hfix2 _ (by omega)]; simp [m1, write, hZ])
        (by rw [hm3_eq_m2 _ (by omega), hfix2 _ (by omega)]; simp [m1, write, hO])
        (by rw [hm3_eq_m2 _ (by omega), hfix2 _ (by omega)]; simp [m1, write, show baseCell ≠ 8 by omega, hB])
        (by simp [m3, write])
        (by
          intro i j hi hij hj
          simp only [hm3_arr]
          by_cases hj' : j = m0
          · have : i = m0 := by omega
            subst this; subst hj'; exact le_rfl
          · have hj1 : m0 + 1 ≤ j := by omega
            rw [hm2_suff j hj1]
            by_cases hi' : i = m0
            · rw [hi']
              obtain ⟨idx, hidx, hval⟩ := hm2_mem m0 (by omega)
              rw [hval]
              exact hsplit idx j hidx hj1 hj
            · rw [hm2_suff i (by omega)]
              exact hsort i j (by omega) hij hj)
        (by
          intro i j hi hj hjn
          simp only [hm3_arr]
          by_cases hj' : j = m0
          · subst hj'
            simpa using hmax2 i (by omega)
          · have hj1 : m0 + 1 ≤ j := by omega
            rw [hm2_suff j hj1]
            obtain ⟨idx, hidx, hval⟩ := hm2_mem i (by omega)
            rw [hval]
            exact hsplit idx j hidx hj1 hjn)
    refine ⟨2 + kIn + 2 + kRest, m', ?_, ((hstart.trans hIn).trans hend).trans hrest,
      ?_, ?_, hperm'.trans hperm_full, hsort'⟩
    · have : kIn ≤ 14 * n + 3 := by omega
      have hmul : (14 * n + 7) * (m0 + 1) = (14 * n + 7) * m0 + (14 * n + 7) := by ring
      omega
    · intro a ha
      rw [hfix' a ha, hm3_eq_m2 a (by omega), hfix2 a ha]; dsimp only [m1]; rw [write_ne _ _ _ _ (by omega)]
    · intro a ha hnot
      have hnot6 : a ∉ ({8, 9, 10, 11, 12, 13} : Finset ℕ) := by
        intro h; exact hnot (by simp at h ⊢; tauto)
      have haR0 : a ≠ 7 := by intro h; exact hnot (by simp [h])
      have haR1 : a ≠ 8 := by intro h; exact hnot (by simp [h])
      rw [hout' a ha hnot, hm3_eq_m2 a haR0, hout2 a (by omega) hnot6]; dsimp only [m1]; rw [write_ne _ _ _ _ haR1]

private lemma run_segBubbleSort {n w' : ℕ} (X Y : Fin n → ℝ)
    (baseCell : ℕ) (isX : Bool) (base : ℕ) (m : ℕ → ℕ) (out : List (ℕ × ℕ))
    (hbc_lt : baseCell < 7) (hbase_ge : 16 ≤ base) (hbig : base + n < 2 ^ w')
    (hN : m 0 = n) (hZ : m 1 = 0) (hO : m 2 = 1) (hB : m baseCell = base) :
    ∃ (k : ℕ) (m' : ℕ → ℕ),
      k ≤ 14 * n ^ 2 + 7 * n + 2 ∧
      Steps (segBubbleSort baseCell isX) w' X Y k ⟨0, m, out⟩ ⟨19, m', out⟩ ∧
      (∀ a, a < 7 → m' a = m a) ∧
      (∀ a, a < base ∨ base + n ≤ a → a ∉ ({7, 8, 9, 10, 11, 12, 13} : Finset ℕ) → m' a = m a) ∧
      List.Perm (arrOf m' base n) (arrOf m base n) ∧
      (∀ i j, i ≤ j → j < n →
        (if isX then readIn X (m' (base + i)) else readIn Y (m' (base + i))) ≤
        (if isX then readIn X (m' (base + j)) else readIn Y (m' (base + j)))) := by
  let m0 := write m 7 n
  have h1 : Steps (segBubbleSort baseCell isX) w' X Y 1 ⟨0, m, out⟩ ⟨1, m0, out⟩ := by
    have ho := Steps.one (P := segBubbleSort baseCell isX) (w := w') (X := X) (Y := Y)
      (s := ⟨0, m, out⟩) (ins := .bin .add 7 0 1) (by rfl)
    simpa [exec, BinOp.eval, hN, hZ, Nat.mod_eq_of_lt (show n < 2 ^ w' by omega), m0] using ho
  obtain ⟨kOut, m', hkOut, hOut, hfix, hout, hperm, hsort⟩ :=
    run_bubble_outer (w' := w') X Y baseCell isX base hbc_lt hbase_ge hbig n m0 out le_rfl
      (by simp [m0, write, hZ]) (by simp [m0, write, hO])
      (by simp [m0, write, show baseCell ≠ 7 by omega, hB]) (by simp [m0, write])
      (fun _ _ hi _ hj => by omega) (fun _ _ _ hj hjn => by omega)
  have hm0_arr : arrOf m0 base n = arrOf m base n := by
    unfold arrOf; exact List.map_congr_left (fun i _ => by simp [m0, write, show base + i ≠ 7 by omega])
  refine ⟨1 + kOut, m', ?_, h1.trans hOut, ?_, ?_, ?_, hsort⟩
  · have : (14 * n + 7) * n = 14 * n ^ 2 + 7 * n := by ring
    omega
  · intro a ha; rw [hfix a ha]; dsimp only [m0]; rw [write_ne _ _ _ _ (by omega)]
  · intro a ha hnot
    have haR0 : a ≠ 7 := by intro h; exact hnot (by simp [h])
    rw [hout a ha hnot]; dsimp only [m0]; rw [write_ne _ _ _ _ haR0]
  · rwa [hm0_arr] at hperm

/-! ### Compiled program body -/

private def translateIdx (basePC pAddr baseCell dstReg : ℕ) : List Instr :=
  [ .const 14 pAddr
  , .bin .add 14 6 14
  , .load dstReg 14
  , .bin .sub 14 0 dstReg
  , .jz 14 (basePC + 8)
  , .bin .add 14 baseCell dstReg
  , .load dstReg 14
  , .jz 1 (basePC + 9)
  , .bin .add dstReg 0 1
  ]

private def padBlock (nextPC : ℕ) (body : List Instr) : List Instr :=
  if body.length = 40 then body
  else body ++ [.jz 1 nextPC] ++ List.replicate (39 - body.length) .halt

private def compileInstr (bodyOff pc : ℕ) : Instr → List Instr
  | .const d k =>
      padBlock (bodyOff + 40 * (pc + 1))
        [ .const 7 k
        , .bin .mod 7 7 3
        , .const 14 d
        , .bin .add 14 6 14
        , .store 14 7
        ]
  | .bin op d a b =>
      padBlock (bodyOff + 40 * (pc + 1))
        [ .const 14 a, .bin .add 14 6 14, .load 7 14
        , .const 14 b, .bin .add 14 6 14, .load 8 14
        , .bin op 7 7 8
        , .bin .mod 7 7 3
        , .const 14 d, .bin .add 14 6 14, .store 14 7
        ]
  | .load d a =>
      padBlock (bodyOff + 40 * (pc + 1))
        [ .const 14 a, .bin .add 14 6 14, .load 7 14
        , .bin .add 14 6 7, .load 7 14
        , .const 14 d, .bin .add 14 6 14, .store 14 7
        ]
  | .store a s =>
      padBlock (bodyOff + 40 * (pc + 1))
        [ .const 14 a, .bin .add 14 6 14, .load 7 14
        , .const 14 s, .bin .add 14 6 14, .load 8 14
        , .bin .add 14 6 7, .store 14 8
        ]
  | .jz a t =>
      padBlock (bodyOff + 40 * (pc + 1))
        [ .const 14 a, .bin .add 14 6 14, .load 7 14
        , .jz 7 (bodyOff + 40 * t)
        ]
  | .cmp d i j k l =>
      let b := bodyOff + 40 * pc
      translateIdx b i 4 7 ++
      translateIdx (b + 9) j 5 8 ++
      translateIdx (b + 18) k 4 9 ++
      translateIdx (b + 27) l 5 10 ++
      [ .cmp 11 7 8 9 10
      , .const 14 d
      , .bin .add 14 6 14
      , .store 14 11
      ]
  | .out a b =>
      let bpc := bodyOff + 40 * pc
      padBlock (bodyOff + 40 * (pc + 1))
        (translateIdx bpc a 4 7 ++
         translateIdx (bpc + 9) b 5 8 ++
         [.out 7 8])
  | .halt => List.replicate 40 .halt

private lemma compileInstr_length (bodyOff pc : ℕ) (ins : Instr) :
    (compileInstr bodyOff pc ins).length = 40 := by
  cases ins <;> simp [compileInstr, padBlock, translateIdx]

private def compileBodyAux (bodyOff : ℕ) : ℕ → List Instr → List Instr
  | _, [] => []
  | pc, ins :: tl => compileInstr bodyOff pc ins ++ compileBodyAux bodyOff (pc + 1) tl

private lemma compileBodyAux_length (bodyOff start : ℕ) (l : List Instr) :
    (compileBodyAux bodyOff start l).length = 40 * l.length := by
  induction l generalizing start with
  | nil => simp [compileBodyAux]
  | cons ins tl ih =>
    simp [compileBodyAux, compileInstr_length, ih]
    omega

private lemma compileBodyAux_getElem? (bodyOff start : ℕ) (l : List Instr) (i j : ℕ)
    (hi : i < l.length) (hj : j < 40) :
    (compileBodyAux bodyOff start l)[40 * i + j]? =
      (compileInstr bodyOff (start + i) l[i])[j]? := by
  induction l generalizing start i with
  | nil => cases hi
  | cons ins tl ih =>
    cases i with
    | zero =>
      simp only [compileBodyAux, Nat.mul_zero, Nat.zero_add, Nat.add_zero, List.getElem_cons_zero]
      rw [List.getElem?_append_left (by rw [compileInstr_length]; exact hj)]
    | succ i =>
      simp only [compileBodyAux, List.getElem_cons_succ]
      have hge : (compileInstr bodyOff start ins).length ≤ 40 * (i + 1) + j := by
        rw [compileInstr_length]; omega
      rw [List.getElem?_append_right hge, compileInstr_length]
      have hidx : 40 * (i + 1) + j - 40 = 40 * i + j := by omega
      rw [hidx, ih (start + 1) i (Nat.lt_of_succ_lt_succ hi)]
      have hst : start + 1 + i = start + (i + 1) := by omega
      rw [hst]

private def setupSegs (c : ℕ) : List Instr :=
  let s1 := shiftProg 1 segInitConsts
  let o2 := 1 + s1.length
  let s2 := shiftProg o2 segPow2L
  let o3 := o2 + s2.length
  let s3 := shiftProg o3 (segPowC c)
  let o4 := o3 + s3.length
  let s4 := shiftProg o4 segInitPerms
  let o5 := o4 + s4.length
  let s5 := shiftProg o5 (segBubbleSort 4 true)
  let o6 := o5 + s5.length
  let s6 := shiftProg o6 (segBubbleSort 5 false)
  s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6

private def compileProgram (P : List Instr) (c : ℕ) : List Instr :=
  let setup := setupSegs c
  let bodyOff := 1 + setup.length
  let body := compileBodyAux bodyOff 0 P
  [.jz 0 (bodyOff + body.length)] ++ setup ++ body

private lemma setupSegs_length (c : ℕ) : (setupSegs c).length = c + 58 := by
  simp [setupSegs, shiftProg_length, segInitConsts, segPow2L, segPowC, segInitPerms, segBubbleSort]
  omega

private lemma compileProgram_length (P : List Instr) (c : ℕ) :
    (compileProgram P c).length = 1 + (setupSegs c).length + 40 * P.length := by
  simp [compileProgram, compileBodyAux_length, Nat.add_assoc]; omega

private lemma compileProgram_body_getElem? (P : List Instr) (c i j : ℕ)
    (hi : i < P.length) (hj : j < 40) :
    (compileProgram P c)[1 + (setupSegs c).length + 40 * i + j]? =
      (compileInstr (1 + (setupSegs c).length) i P[i])[j]? := by
  unfold compileProgram
  set bodyOff := 1 + (setupSegs c).length
  have h1 : ([Instr.jz 0 (bodyOff + (compileBodyAux bodyOff 0 P).length)] ++ setupSegs c).length =
      bodyOff := by simp [bodyOff]; omega
  rw [List.getElem?_append_right (by rw [h1]; omega), h1]
  have hidx : bodyOff + 40 * i + j - bodyOff = 40 * i + j := by omega
  rw [hidx]
  simpa using compileBodyAux_getElem? bodyOff 0 P i j hi hj

private def transIdx (n : ℕ) (π : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < n then π i else n

private structure SimInv (P : List Instr) (c n : ℕ) (πX πY : ℕ → ℕ)
    (sP sQ : State) : Prop where
  pc_eq : sQ.pc = 1 + (setupSegs c).length + 40 * sP.pc
  out_eq : sQ.out = sP.out.map (fun p => (transIdx n πX p.1, transIdx n πY p.2))
  hN : sQ.mem 0 = n
  hZ : sQ.mem 1 = 0
  hO : sQ.mem 2 = 1
  hM : sQ.mem 3 = 2 ^ (c * (Nat.log 2 n + 1))
  hBX : sQ.mem 4 = 16
  hBY : sQ.mem 5 = 16 + n
  hBP : sQ.mem 6 = 16 + 2 * n
  hπX : ∀ i < n, sQ.mem (16 + i) = πX i
  hπY : ∀ i < n, sQ.mem (16 + n + i) = πY i
  hmemP : ∀ a, sQ.mem (16 + 2 * n + a) = sP.mem a
  hboundP : ∀ a, sP.mem a ≤ max n (2 ^ (c * (Nat.log 2 n + 1)))

private lemma step_translateIdx {n : ℕ} (Q : List Instr) (w' : ℕ) (X Y : Fin n → ℝ)
    (basePC pAddr baseCell dstReg : ℕ) (base : ℕ) (π : ℕ → ℕ)
    (m0 : ℕ → ℕ) (out0 : List (ℕ × ℕ)) (sPmem : ℕ → ℕ)
    (hcode : ∀ j < 9, Q[basePC + j]? = (translateIdx basePC pAddr baseCell dstReg)[j]?)
    (hdst_ge : 7 ≤ dstReg) (hdst_lt : dstReg < 14)
    (hbc_val : m0 baseCell = base) (hbc_lt : baseCell < 7)
    (hN : m0 0 = n) (hZ : m0 1 = 0) (hBP : m0 6 = 16 + 2 * n)
    (hπ : ∀ i < n, m0 (base + i) = π i) (hbase_ge : 16 ≤ base)
    (hmemP : m0 (16 + 2 * n + pAddr) = sPmem pAddr)
    (hpAddr_lt : 16 + 2 * n + pAddr < 2 ^ w')
    (hbig : base + n < 2 ^ w') (hnlt : n < 2 ^ w') :
    ∃ (k : ℕ) (m' : ℕ → ℕ),
      k ≤ 9 ∧
      Steps Q w' X Y k ⟨basePC, m0, out0⟩ ⟨basePC + 9, m', out0⟩ ∧
      m' dstReg = transIdx n π (sPmem pAddr) ∧
      (∀ a, a ≠ dstReg → a ≠ 14 → m' a = m0 a) := by
  have hcur : ∀ (j : ℕ) (m : ℕ → ℕ) (ins : Instr), j < 9 →
      (translateIdx basePC pAddr baseCell dstReg)[j]? = some ins → ins ≠ .halt →
      current Q ⟨basePC + j, m, out0⟩ = some ins := by
    intro j m ins hj hget hne
    unfold current
    rw [hcode j hj, hget]
    cases ins <;> simp at hne ⊢
  let m1 := write m0 14 pAddr
  let m2 := write m1 14 (16 + 2 * n + pAddr)
  let m3 := write m2 dstReg (sPmem pAddr)
  let m4 := write m3 14 (n - sPmem pAddr)
  have h4 : Steps Q w' X Y 4 ⟨basePC, m0, out0⟩ ⟨basePC + 4, m4, out0⟩ := by
    refine .succ (hcur 0 m0 (.const 14 pAddr) (by omega) rfl (by rintro ⟨⟩)) ?_
    have hs0 : exec w' X Y ⟨basePC, m0, out0⟩ (.const 14 pAddr) = ⟨basePC + 1, m1, out0⟩ := by
      simp [exec, Nat.mod_eq_of_lt (show pAddr < 2 ^ w' by omega), m1]
    rw [hs0]
    refine .succ (hcur 1 m1 (.bin .add 14 6 14) (by omega) rfl (by rintro ⟨⟩)) ?_
    have hs1 : exec w' X Y ⟨basePC + 1, m1, out0⟩ (.bin .add 14 6 14) = ⟨basePC + 2, m2, out0⟩ := by
      simp [exec, BinOp.eval, m1, write, hBP, Nat.mod_eq_of_lt hpAddr_lt, m2]
    rw [hs1]
    refine .succ (hcur 2 m2 (.load dstReg 14) (by omega) rfl (by rintro ⟨⟩)) ?_
    have hs2 : exec w' X Y ⟨basePC + 2, m2, out0⟩ (.load dstReg 14) = ⟨basePC + 3, m3, out0⟩ := by
      simp [exec, m2, m1, write, show 16 + 2 * n + pAddr ≠ 14 by omega, hmemP, m3]
    rw [hs2]
    have ho := Steps.one (P := Q) (w := w') (X := X) (Y := Y) (s := ⟨basePC + 3, m3, out0⟩)
      (ins := .bin .sub 14 0 dstReg)
      (hcur 3 m3 (.bin .sub 14 0 dstReg) (by omega) rfl (by rintro ⟨⟩))
    have hs3 : exec w' X Y ⟨basePC + 3, m3, out0⟩ (.bin .sub 14 0 dstReg) = ⟨basePC + 4, m4, out0⟩ := by
      simp [exec, BinOp.eval, m3, m2, m1, write, show 0 ≠ dstReg by omega, hN,
        Nat.mod_eq_of_lt (show n - sPmem pAddr < 2 ^ w' by omega), m4]
    rwa [hs3] at ho
  by_cases hlt : sPmem pAddr < n
  · -- In-range branch: 4 -> 5 -> 6 -> 7 -> 9 (4 more steps, total 8)
    have hm4R7 : m4 14 ≠ 0 := by simp [m4, write]; omega
    let m5 := write m4 14 (base + sPmem pAddr)
    let m6 := write m5 dstReg (π (sPmem pAddr))
    have hrest : Steps Q w' X Y 4 ⟨basePC + 4, m4, out0⟩ ⟨basePC + 9, m6, out0⟩ := by
      refine .succ (hcur 4 m4 (.jz 14 (basePC + 8)) (by omega) rfl (by rintro ⟨⟩)) ?_
      have hs4 : exec w' X Y ⟨basePC + 4, m4, out0⟩ (.jz 14 (basePC + 8)) = ⟨basePC + 5, m4, out0⟩ := by
        simp [exec, hm4R7]
      rw [hs4]
      refine .succ (hcur 5 m4 (.bin .add 14 baseCell dstReg) (by omega) rfl (by rintro ⟨⟩)) ?_
      have hs5 : exec w' X Y ⟨basePC + 5, m4, out0⟩ (.bin .add 14 baseCell dstReg) =
          ⟨basePC + 6, m5, out0⟩ := by
        simp [exec, BinOp.eval, m4, m3, m2, m1, write, show baseCell ≠ 14 by omega,
          show baseCell ≠ dstReg by omega, show dstReg ≠ 14 by omega, hbc_val,
          Nat.mod_eq_of_lt (show base + sPmem pAddr < 2 ^ w' by omega), m5]
      rw [hs5]
      refine .succ (hcur 6 m5 (.load dstReg 14) (by omega) rfl (by rintro ⟨⟩)) ?_
      have hs6 : exec w' X Y ⟨basePC + 6, m5, out0⟩ (.load dstReg 14) = ⟨basePC + 7, m6, out0⟩ := by
        simp [exec, m5, m4, m3, m2, m1, write, show base + sPmem pAddr ≠ 14 by omega,
          show base + sPmem pAddr ≠ dstReg by omega, hπ (sPmem pAddr) hlt, m6]
      rw [hs6]
      have ho := Steps.one (P := Q) (w := w') (X := X) (Y := Y) (s := ⟨basePC + 7, m6, out0⟩)
        (ins := .jz 1 (basePC + 9))
        (hcur 7 m6 (.jz 1 (basePC + 9)) (by omega) rfl (by rintro ⟨⟩))
      have hm6Z : m6 1 = 0 := by
        simp [m6, m5, m4, m3, m2, m1, write, show 1 ≠ dstReg by omega, hZ]
      simpa [exec, hm6Z] using ho
    refine ⟨8, m6, by omega, h4.trans hrest, ?_, ?_⟩
    · simp [m6, write, transIdx, hlt]
    · intro a ha1 ha2; simp [m6, m5, m4, m3, m2, m1, write, ha1, ha2]
  · -- Out-of-range branch: 4 -> 8 -> 9 (2 more steps, total 6)
    have hm4R7 : m4 14 = 0 := by simp [m4, write]; omega
    let m5 := write m4 dstReg n
    have hrest : Steps Q w' X Y 2 ⟨basePC + 4, m4, out0⟩ ⟨basePC + 9, m5, out0⟩ := by
      refine .succ (hcur 4 m4 (.jz 14 (basePC + 8)) (by omega) rfl (by rintro ⟨⟩)) ?_
      have hs4 : exec w' X Y ⟨basePC + 4, m4, out0⟩ (.jz 14 (basePC + 8)) = ⟨basePC + 8, m4, out0⟩ := by
        simp [exec, hm4R7]
      rw [hs4]
      have ho := Steps.one (P := Q) (w := w') (X := X) (Y := Y) (s := ⟨basePC + 8, m4, out0⟩)
        (ins := .bin .add dstReg 0 1)
        (hcur 8 m4 (.bin .add dstReg 0 1) (by omega) rfl (by rintro ⟨⟩))
      have hs8 : exec w' X Y ⟨basePC + 8, m4, out0⟩ (.bin .add dstReg 0 1) =
          ⟨basePC + 9, m5, out0⟩ := by
        simp [exec, BinOp.eval, m4, m3, m2, m1, write, show 0 ≠ dstReg by omega,
          show 1 ≠ dstReg by omega, hN, hZ, Nat.mod_eq_of_lt hnlt, m5]
      rwa [hs8] at ho
    refine ⟨6, m5, by omega, h4.trans hrest, ?_, ?_⟩
    · simp [m5, write, transIdx, hlt]
    · intro a ha1 ha2; simp [m5, m4, m3, m2, m1, write, ha1, ha2]

private lemma sim_one_step {n : ℕ} (P : List Instr) (c : ℕ) (X Y X' Y' : Fin n → ℝ)
    (πX πY : ℕ → ℕ)
    (hX' : ∀ i, readIn X (transIdx n πX i) = readIn X' i)
    (hY' : ∀ j, readIn Y (transIdx n πY j) = readIn Y' j)
    (sP sQ : State) (ins : Instr)
    (hinv : SimInv P c n πX πY sP sQ)
    (hcur : current P sP = some ins) :
    ∃ (k : ℕ) (sQ' : State),
      k ≤ 40 ∧
      Steps (compileProgram P c) (cExtra P c * (Nat.log 2 n + 1)) X Y k sQ sQ' ∧
      SimInv P c n πX πY (exec (c * (Nat.log 2 n + 1)) X' Y' sP ins) sQ' := by
  set L := Nat.log 2 n + 1
  set w := c * L
  set w' := cExtra P c * L
  set Q := compileProgram P c
  set bodyOff := 1 + (setupSegs c).length
  obtain ⟨hww', hdvd, hbig, _⟩ := width_bounds P c n
  change 2 ^ w ∣ 2 ^ w' at hdvd
  change 16 + 3 * n + maxAddr P + 2 ^ w < 2 ^ w' at hbig
  have hgetP : P[sP.pc]? = some ins ∧ ins ≠ .halt := by
    unfold current at hcur
    cases hg : P[sP.pc]? with
    | none => simp [hg] at hcur
    | some i =>
      cases i with
      | halt => simp [hg] at hcur
      | _ =>
        simp [hg] at hcur
        subst hcur
        exact ⟨rfl, by intro h; cases h⟩
  have hpc_lt : sP.pc < P.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hgetP
    cases hgetP.1
  have hmem_ins : ins ∈ P := by
    have : P[sP.pc] = ins := by
      have := hgetP.1
      rw [List.getElem?_eq_getElem hpc_lt] at this
      exact Option.some.inj this
    rw [← this]
    exact List.getElem_mem hpc_lt
  have hmax_ins : maxAddrInstr ins ≤ maxAddr P := maxAddrInstr_le_maxAddr P ins hmem_ins
  have hPget_eq : P[sP.pc] = ins := by
    have := hgetP.1
    rw [List.getElem?_eq_getElem hpc_lt] at this
    exact Option.some.inj this
  have hblock : ∀ j < 40, Q[bodyOff + 40 * sP.pc + j]? = (compileInstr bodyOff sP.pc ins)[j]? := by
    intro j hj
    rw [← hPget_eq]
    exact compileProgram_body_getElem? P c sP.pc j hpc_lt hj
  have hqcur : ∀ (j : ℕ) (m : ℕ → ℕ) (out : List (ℕ × ℕ)) (ci : Instr), j < 40 →
      (compileInstr bodyOff sP.pc ins)[j]? = some ci → ci ≠ .halt →
      current Q ⟨bodyOff + 40 * sP.pc + j, m, out⟩ = some ci := by
    intro j m out ci hj hg hne
    unfold current
    rw [hblock j hj, hg]
    cases ci <;> simp at hne ⊢
  let b := bodyOff + 40 * sP.pc
  let nextPC := bodyOff + 40 * (sP.pc + 1)
  have hsQ_eq : sQ = ⟨b, sQ.mem, sQ.out⟩ := by cases sQ; simpa [b] using hinv.pc_eq
  rw [hsQ_eq]
  cases ins with
  | halt => exact absurd rfl hgetP.2
  | const d k =>
    have hd_le : d ≤ maxAddr P := hmax_ins
    have hbd_lt : 16 + 2 * n + d < 2 ^ w' := by omega
    let m1 := write sQ.mem 7 (k % 2 ^ w')
    let m2 := write m1 7 (k % 2 ^ w)
    let m3 := write m2 14 d
    let m4 := write m3 14 (16 + 2 * n + d)
    let m5 := write m4 (16 + 2 * n + d) (k % 2 ^ w)
    have hsteps : Steps Q w' X Y 6 ⟨b, sQ.mem, sQ.out⟩ ⟨nextPC, m5, sQ.out⟩ := by
      refine .succ (hqcur 0 _ _ _ (by omega) rfl (by rintro ⟨⟩)) ?_
      have hs0 : exec w' X Y ⟨b, sQ.mem, sQ.out⟩ (.const 7 k) = ⟨b + 1, m1, sQ.out⟩ := rfl
      rw [hs0]
      refine .succ (hqcur 1 _ _ _ (by omega) rfl (by rintro ⟨⟩)) ?_
      have hs1 : exec w' X Y ⟨b + 1, m1, sQ.out⟩ (.bin .mod 7 7 3) = ⟨b + 2, m2, sQ.out⟩ := by
        have hmod : (k % 2 ^ w') % 2 ^ w % 2 ^ w' = k % 2 ^ w := by
          rw [Nat.mod_mod_of_dvd k hdvd]
          exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt k (by positivity)) (by omega))
        have hM' : sQ.mem 3 = 2 ^ w := hinv.hM
        simp [exec, BinOp.eval, m1, write, hM', hmod, m2]
      rw [hs1]
      refine .succ (hqcur 2 _ _ _ (by omega) rfl (by rintro ⟨⟩)) ?_
      have hs2 : exec w' X Y ⟨b + 2, m2, sQ.out⟩ (.const 14 d) = ⟨b + 3, m3, sQ.out⟩ := by
        simp [exec, Nat.mod_eq_of_lt (show d < 2 ^ w' by omega), m3]
      rw [hs2]
      refine .succ (hqcur 3 _ _ _ (by omega) rfl (by rintro ⟨⟩)) ?_
      have hs3 : exec w' X Y ⟨b + 3, m3, sQ.out⟩ (.bin .add 14 6 14) = ⟨b + 4, m4, sQ.out⟩ := by
        simp [exec, BinOp.eval, m3, m2, m1, write, hinv.hBP, Nat.mod_eq_of_lt hbd_lt, m4]
      rw [hs3]
      refine .succ (hqcur 4 _ _ _ (by omega) rfl (by rintro ⟨⟩)) ?_
      have hs4 : exec w' X Y ⟨b + 4, m4, sQ.out⟩ (.store 14 7) = ⟨b + 5, m5, sQ.out⟩ := by
        simp [exec, m4, m3, m2, write, m5]
      rw [hs4]
      have ho := Steps.one (P := Q) (w := w') (X := X) (Y := Y) (s := ⟨b + 5, m5, sQ.out⟩)
        (ins := .jz 1 nextPC) (hqcur 5 _ _ _ (by omega) rfl (by rintro ⟨⟩))
      have hm5Z : m5 1 = 0 := by
        simp [m5, m4, m3, m2, m1, write, show 1 ≠ 16 + 2 * n + d by omega, hinv.hZ]
      simpa [exec, hm5Z] using ho
    refine ⟨6, ⟨nextPC, m5, sQ.out⟩, by omega, hsteps, ?_⟩
    refine ⟨rfl, hinv.out_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [m5, m4, m3, m2, m1, write, show 0 ≠ 16 + 2 * n + d by omega, hinv.hN]
    · simp [m5, m4, m3, m2, m1, write, show 1 ≠ 16 + 2 * n + d by omega, hinv.hZ]
    · simp [m5, m4, m3, m2, m1, write, show 2 ≠ 16 + 2 * n + d by omega, hinv.hO]
    · simp [m5, m4, m3, m2, m1, write, show 3 ≠ 16 + 2 * n + d by omega, hinv.hM]
    · simp [m5, m4, m3, m2, m1, write, show 4 ≠ 16 + 2 * n + d by omega, hinv.hBX]
    · simp [m5, m4, m3, m2, m1, write, show 5 ≠ 16 + 2 * n + d by omega, hinv.hBY]
    · simp [m5, m4, m3, m2, m1, write, show 6 ≠ 16 + 2 * n + d by omega, hinv.hBP]
    · intro i hi
      simp [m5, m4, m3, m2, m1, write, show 16 + i ≠ 16 + 2 * n + d by omega,
        show 16 + i ≠ 14 by omega, show 16 + i ≠ 7 by omega, hinv.hπX i hi]
    · intro i hi
      simp [m5, m4, m3, m2, m1, write, show 16 + n + i ≠ 16 + 2 * n + d by omega,
        show 16 + n + i ≠ 14 by omega, show 16 + n + i ≠ 7 by omega, hinv.hπY i hi]
    · intro a
      by_cases had : a = d
      · subst had; simp [exec, m5, write]
      · simp [exec, m5, m4, m3, m2, m1, write, show 16 + 2 * n + a ≠ 16 + 2 * n + d by omega,
          show 16 + 2 * n + a ≠ 14 by omega, show 16 + 2 * n + a ≠ 7 by omega, had, hinv.hmemP a]
    · intro a
      by_cases had : a = d
      · subst had
        simp only [exec, write, ↓reduceIte]
        exact le_trans (le_of_lt (Nat.mod_lt k (by positivity))) (le_max_right _ _)
      · simp only [exec, write, had, ↓reduceIte]
        exact hinv.hboundP a
  | bin op d a bAddr =>
    have hd_le : d ≤ maxAddr P := le_trans (le_max_left _ _) hmax_ins
    have ha_le : a ≤ maxAddr P := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hmax_ins
    have hb_le : bAddr ≤ maxAddr P := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hmax_ins
    let m1 := write sQ.mem 14 a
    let m2 := write m1 14 (16 + 2 * n + a)
    let m3 := write m2 7 (sP.mem a)
    let m4 := write m3 14 bAddr
    let m5 := write m4 14 (16 + 2 * n + bAddr)
    let m6 := write m5 8 (sP.mem bAddr)
    let val := op.eval (sP.mem a) (sP.mem bAddr)
    let m7 := write m6 7 (val % 2 ^ w')
    let m8 := write m7 7 (val % 2 ^ w)
    let m9 := write m8 14 d
    let m10 := write m9 14 (16 + 2 * n + d)
    let m11 := write m10 (16 + 2 * n + d) (val % 2 ^ w)
    have hsteps : Steps Q w' X Y 12 ⟨b, sQ.mem, sQ.out⟩ ⟨nextPC, m11, sQ.out⟩ := by
      refine .succ (hqcur 0 _ _ _ (by omega) rfl (by rintro ⟨⟩)) ?_
      have hs0 : exec w' X Y ⟨b, sQ.mem, sQ.out⟩ (.const 14 a) = ⟨b + 1, m1, sQ.out⟩ := by
        simp [exec, Nat.mod_eq_of_lt (show a < 2 ^ w' by omega), m1]
      rw [hs0]
      refine .succ (hqcur 1 _ _ _ (by omega) rfl (by rintro ⟨⟩)) ?_
      have hs1 : exec w' X Y ⟨b + 1, m1, sQ.out⟩ (.bin .add 14 6 14) = ⟨b + 2, m2, sQ.out⟩ := by
        simp [exec, BinOp.eval, m1, write, hinv.hBP,
          Nat.mod_eq_of_lt (show 16 + 2 * n + a < 2 ^ w' by omega), m2]
      rw [hs1]
      refine .succ (hqcur 2 _ _ _ (by omega) rfl (by rintro ⟨⟩)) ?_
      have hs2 : exec w' X Y ⟨b + 2, m2, sQ.out⟩ (.load 7 14) = ⟨b + 3, m3, sQ.out⟩ := by
        simp [exec, m2, m1, write, show 16 + 2 * n + a ≠ 14 by omega, hinv.hmemP a, m3]
      rw [hs2]
      refine .succ (hqcur 3 _ _ _ (by omega) rfl (by rintro ⟨⟩)) ?_
      have hs3 : exec w' X Y ⟨b + 3, m3, sQ.out⟩ (.const 14 bAddr) = ⟨b + 4, m4, sQ.out⟩ := by
        simp [exec, Nat.mod_eq_of_lt (show bAddr < 2 ^ w' by omega), m4]
      rw [hs3]
      refine .succ (hqcur 4 _ _ _ (by omega) rfl (by rintro ⟨⟩)) ?_
      have hs4 : exec w' X Y ⟨b + 4, m4, sQ.out⟩ (.bin .add 14 6 14) = ⟨b + 5, m5, sQ.out⟩ := by
        simp [exec, BinOp.eval, m4, m3, m2, m1, write, hinv.hBP,
          Nat.mod_eq_of_lt (show 16 + 2 * n + bAddr < 2 ^ w' by omega), m5]
      rw [hs4]
      refine .succ (hqcur 5 _ _ _ (by omega) rfl (by rintro ⟨⟩)) ?_
      have hs5 : exec w' X Y ⟨b + 5, m5, sQ.out⟩ (.load 8 14) = ⟨b + 6, m6, sQ.out⟩ := by
        simp [exec, m5, m4, m3, m2, m1, write, show 16 + 2 * n + bAddr ≠ 14 by omega,
          show 16 + 2 * n + bAddr ≠ 7 by omega, hinv.hmemP bAddr, m6]
      rw [hs5]
      refine .succ (hqcur 6 _ _ _ (by omega) rfl (by rintro ⟨⟩)) ?_
      have hs6 : exec w' X Y ⟨b + 6, m6, sQ.out⟩ (.bin op 7 7 8) = ⟨b + 7, m7, sQ.out⟩ := by
        simp [exec, m6, m5, m4, m3, write, m7, val]
      rw [hs6]
      refine .succ (hqcur 7 _ _ _ (by omega) rfl (by rintro ⟨⟩)) ?_
      have hs7 : exec w' X Y ⟨b + 7, m7, sQ.out⟩ (.bin .mod 7 7 3) = ⟨b + 8, m8, sQ.out⟩ := by
        have hmod : (val % 2 ^ w') % 2 ^ w % 2 ^ w' = val % 2 ^ w := by
          rw [Nat.mod_mod_of_dvd val hdvd]
          exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt val (by positivity)) (by omega))
        have hM' : sQ.mem 3 = 2 ^ w := hinv.hM
        simp [exec, BinOp.eval, m7, m6, m5, m4, m3, m2, m1, write, hM', hmod, m8]
      rw [hs7]
      refine .succ (hqcur 8 _ _ _ (by omega) rfl (by rintro ⟨⟩)) ?_
      have hs8 : exec w' X Y ⟨b + 8, m8, sQ.out⟩ (.const 14 d) = ⟨b + 9, m9, sQ.out⟩ := by
        simp [exec, Nat.mod_eq_of_lt (show d < 2 ^ w' by omega), m9]
      rw [hs8]
      refine .succ (hqcur 9 _ _ _ (by omega) rfl (by rintro ⟨⟩)) ?_
      have hs9 : exec w' X Y ⟨b + 9, m9, sQ.out⟩ (.bin .add 14 6 14) = ⟨b + 10, m10, sQ.out⟩ := by
        simp [exec, BinOp.eval, m9, m8, m7, m6, m5, m4, m3, m2, m1, write, hinv.hBP,
          Nat.mod_eq_of_lt (show 16 + 2 * n + d < 2 ^ w' by omega), m10]
      rw [hs9]
      refine .succ (hqcur 10 _ _ _ (by omega) rfl (by rintro ⟨⟩)) ?_
      have hs10 : exec w' X Y ⟨b + 10, m10, sQ.out⟩ (.store 14 7) = ⟨b + 11, m11, sQ.out⟩ := by
        simp [exec, m10, m9, m8, write, m11]
      rw [hs10]
      have ho := Steps.one (P := Q) (w := w') (X := X) (Y := Y) (s := ⟨b + 11, m11, sQ.out⟩)
        (ins := .jz 1 nextPC) (hqcur 11 _ _ _ (by omega) rfl (by rintro ⟨⟩))
      have hm11Z : m11 1 = 0 := by
        simp [m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, write,
          show 1 ≠ 16 + 2 * n + d by omega, hinv.hZ]
      simpa [exec, hm11Z] using ho
    refine ⟨12, ⟨nextPC, m11, sQ.out⟩, by omega, hsteps, ?_⟩
    have hout_eq : ∀ x, x ≠ 16 + 2 * n + d → x ≠ 14 → x ≠ 7 → x ≠ 8 → m11 x = sQ.mem x := by
      intro x h1 h2 h3 h4
      simp [m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, write, h1, h2, h3, h4]
    refine ⟨rfl, hinv.out_eq,
      by dsimp only; rw [hout_eq _ (by omega) (by omega) (by omega) (by omega), hinv.hN],
      by dsimp only; rw [hout_eq _ (by omega) (by omega) (by omega) (by omega), hinv.hZ],
      by dsimp only; rw [hout_eq _ (by omega) (by omega) (by omega) (by omega), hinv.hO],
      by dsimp only; rw [hout_eq _ (by omega) (by omega) (by omega) (by omega), hinv.hM],
      by dsimp only; rw [hout_eq _ (by omega) (by omega) (by omega) (by omega), hinv.hBX],
      by dsimp only; rw [hout_eq _ (by omega) (by omega) (by omega) (by omega), hinv.hBY],
      by dsimp only; rw [hout_eq _ (by omega) (by omega) (by omega) (by omega), hinv.hBP],
      fun i hi => by dsimp only; rw [hout_eq _ (by omega) (by omega) (by omega) (by omega), hinv.hπX i hi],
      fun i hi => by dsimp only; rw [hout_eq _ (by omega) (by omega) (by omega) (by omega), hinv.hπY i hi],
      ?_, ?_⟩
    · intro x
      by_cases hxd : x = d
      · subst hxd; simp [exec, m11, write, val]
      · dsimp only; rw [hout_eq _ (by omega) (by omega) (by omega) (by omega), hinv.hmemP x]
        simp [exec, write, hxd]
    · intro x
      by_cases hxd : x = d
      · subst hxd
        simp only [exec, write, ↓reduceIte]
        exact le_trans (le_of_lt (Nat.mod_lt _ (by positivity))) (le_max_right _ _)
      · simp only [exec, write, hxd, ↓reduceIte]
        exact hinv.hboundP x
  | load d a =>
    have hd_le : d ≤ maxAddr P := le_trans (le_max_left _ _) hmax_ins
    have ha_le : a ≤ maxAddr P := le_trans (le_max_right _ _) hmax_ins
    have hind_lt : 16 + 2 * n + sP.mem a < 2 ^ w' := by
      have hb := hinv.hboundP a
      change sP.mem a ≤ max n (2 ^ w) at hb
      have : sP.mem a ≤ n + 2 ^ w := by omega
      omega
    let m1 := write sQ.mem 14 a
    let m2 := write m1 14 (16 + 2 * n + a)
    let m3 := write m2 7 (sP.mem a)
    let m4 := write m3 14 (16 + 2 * n + sP.mem a)
    let m5 := write m4 7 (sP.mem (sP.mem a))
    let m6 := write m5 14 d
    let m7 := write m6 14 (16 + 2 * n + d)
    let m8 := write m7 (16 + 2 * n + d) (sP.mem (sP.mem a))
    have hsteps : Steps Q w' X Y 9 ⟨b, sQ.mem, sQ.out⟩ ⟨nextPC, m8, sQ.out⟩ := by
      refine .succ (hqcur 0 _ _ _ (by omega) rfl (by rintro ⟨⟩)) ?_
      have hs0 : exec w' X Y ⟨b, sQ.mem, sQ.out⟩ (.const 14 a) = ⟨b + 1, m1, sQ.out⟩ := by
        simp [exec, Nat.mod_eq_of_lt (show a < 2 ^ w' by omega), m1]
      rw [hs0]
      refine .succ (hqcur 1 _ _ _ (by omega) rfl (by rintro ⟨⟩)) ?_
      have hs1 : exec w' X Y ⟨b + 1, m1, sQ.out⟩ (.bin .add 14 6 14) = ⟨b + 2, m2, sQ.out⟩ := by
        simp [exec, BinOp.eval, m1, write, hinv.hBP,
          Nat.mod_eq_of_lt (show 16 + 2 * n + a < 2 ^ w' by omega), m2]
      rw [hs1]
      refine .succ (hqcur 2 _ _ _ (by omega) rfl (by rintro ⟨⟩)) ?_
      have hs2 : exec w' X Y ⟨b + 2, m2, sQ.out⟩ (.load 7 14) = ⟨b + 3, m3, sQ.out⟩ := by
        simp [exec, m2, m1, write, show 16 + 2 * n + a ≠ 14 by omega, hinv.hmemP a, m3]
      rw [hs2]
      refine .succ (hqcur 3 _ _ _ (by omega) rfl (by rintro ⟨⟩)) ?_
      have hs3 : exec w' X Y ⟨b + 3, m3, sQ.out⟩ (.bin .add 14 6 7) = ⟨b + 4, m4, sQ.out⟩ := by
        simp [exec, BinOp.eval, m3, m2, m1, write, hinv.hBP, Nat.mod_eq_of_lt hind_lt, m4]
      rw [hs3]
      refine .succ (hqcur 4 _ _ _ (by omega) rfl (by rintro ⟨⟩)) ?_
      have hs4 : exec w' X Y ⟨b + 4, m4, sQ.out⟩ (.load 7 14) = ⟨b + 5, m5, sQ.out⟩ := by
        simp [exec, m4, m3, m2, m1, write, show 16 + 2 * n + sP.mem a ≠ 14 by omega,
          show 16 + 2 * n + sP.mem a ≠ 7 by omega, hinv.hmemP (sP.mem a), m5]
      rw [hs4]
      refine .succ (hqcur 5 _ _ _ (by omega) rfl (by rintro ⟨⟩)) ?_
      have hs5 : exec w' X Y ⟨b + 5, m5, sQ.out⟩ (.const 14 d) = ⟨b + 6, m6, sQ.out⟩ := by
        simp [exec, Nat.mod_eq_of_lt (show d < 2 ^ w' by omega), m6]
      rw [hs5]
      refine .succ (hqcur 6 _ _ _ (by omega) rfl (by rintro ⟨⟩)) ?_
      have hs6 : exec w' X Y ⟨b + 6, m6, sQ.out⟩ (.bin .add 14 6 14) = ⟨b + 7, m7, sQ.out⟩ := by
        simp [exec, BinOp.eval, m6, m5, m4, m3, m2, m1, write, hinv.hBP,
          Nat.mod_eq_of_lt (show 16 + 2 * n + d < 2 ^ w' by omega), m7]
      rw [hs6]
      refine .succ (hqcur 7 _ _ _ (by omega) rfl (by rintro ⟨⟩)) ?_
      have hs7 : exec w' X Y ⟨b + 7, m7, sQ.out⟩ (.store 14 7) = ⟨b + 8, m8, sQ.out⟩ := by
        simp [exec, m7, m6, m5, write, m8]
      rw [hs7]
      have ho := Steps.one (P := Q) (w := w') (X := X) (Y := Y) (s := ⟨b + 8, m8, sQ.out⟩)
        (ins := .jz 1 nextPC) (hqcur 8 _ _ _ (by omega) rfl (by rintro ⟨⟩))
      have hm8Z : m8 1 = 0 := by
        simp [m8, m7, m6, m5, m4, m3, m2, m1, write,
          show 1 ≠ 16 + 2 * n + d by omega, hinv.hZ]
      simpa [exec, hm8Z] using ho
    refine ⟨9, ⟨nextPC, m8, sQ.out⟩, by omega, hsteps, ?_⟩
    have hout_eq : ∀ x, x ≠ 16 + 2 * n + d → x ≠ 14 → x ≠ 7 → m8 x = sQ.mem x := by
      intro x h1 h2 h3
      simp [m8, m7, m6, m5, m4, m3, m2, m1, write, h1, h2, h3]
    refine ⟨rfl, hinv.out_eq,
      by dsimp only; rw [hout_eq _ (by omega) (by omega) (by omega), hinv.hN],
      by dsimp only; rw [hout_eq _ (by omega) (by omega) (by omega), hinv.hZ],
      by dsimp only; rw [hout_eq _ (by omega) (by omega) (by omega), hinv.hO],
      by dsimp only; rw [hout_eq _ (by omega) (by omega) (by omega), hinv.hM],
      by dsimp only; rw [hout_eq _ (by omega) (by omega) (by omega), hinv.hBX],
      by dsimp only; rw [hout_eq _ (by omega) (by omega) (by omega), hinv.hBY],
      by dsimp only; rw [hout_eq _ (by omega) (by omega) (by omega), hinv.hBP],
      fun i hi => by dsimp only; rw [hout_eq _ (by omega) (by omega) (by omega), hinv.hπX i hi],
      fun i hi => by dsimp only; rw [hout_eq _ (by omega) (by omega) (by omega), hinv.hπY i hi],
      ?_, ?_⟩
    · intro x
      by_cases hxd : x = d
      · subst hxd; simp [exec, m8, write]
      · dsimp only; rw [hout_eq _ (by omega) (by omega) (by omega), hinv.hmemP x]
        simp [exec, write, hxd]
    · intro x
      by_cases hxd : x = d
      · subst hxd; simp only [exec, write, ↓reduceIte]; exact hinv.hboundP (sP.mem a)
      · simp only [exec, write, hxd, ↓reduceIte]; exact hinv.hboundP x
  | store a s =>
    have ha_le : a ≤ maxAddr P := le_trans (le_max_left _ _) hmax_ins
    have hs_le : s ≤ maxAddr P := le_trans (le_max_right _ _) hmax_ins
    have hind_lt : 16 + 2 * n + sP.mem a < 2 ^ w' := by
      have hb := hinv.hboundP a
      change sP.mem a ≤ max n (2 ^ w) at hb
      have : sP.mem a ≤ n + 2 ^ w := by omega
      omega
    let m1 := write sQ.mem 14 a
    let m2 := write m1 14 (16 + 2 * n + a)
    let m3 := write m2 7 (sP.mem a)
    let m4 := write m3 14 s
    let m5 := write m4 14 (16 + 2 * n + s)
    let m6 := write m5 8 (sP.mem s)
    let m7 := write m6 14 (16 + 2 * n + sP.mem a)
    let m8 := write m7 (16 + 2 * n + sP.mem a) (sP.mem s)
    have hsteps : Steps Q w' X Y 9 ⟨b, sQ.mem, sQ.out⟩ ⟨nextPC, m8, sQ.out⟩ := by
      refine .succ (hqcur 0 _ _ _ (by omega) rfl (by rintro ⟨⟩)) ?_
      have hs0 : exec w' X Y ⟨b, sQ.mem, sQ.out⟩ (.const 14 a) = ⟨b + 1, m1, sQ.out⟩ := by
        simp [exec, Nat.mod_eq_of_lt (show a < 2 ^ w' by omega), m1]
      rw [hs0]
      refine .succ (hqcur 1 _ _ _ (by omega) rfl (by rintro ⟨⟩)) ?_
      have hs1 : exec w' X Y ⟨b + 1, m1, sQ.out⟩ (.bin .add 14 6 14) = ⟨b + 2, m2, sQ.out⟩ := by
        simp [exec, BinOp.eval, m1, write, hinv.hBP,
          Nat.mod_eq_of_lt (show 16 + 2 * n + a < 2 ^ w' by omega), m2]
      rw [hs1]
      refine .succ (hqcur 2 _ _ _ (by omega) rfl (by rintro ⟨⟩)) ?_
      have hs2 : exec w' X Y ⟨b + 2, m2, sQ.out⟩ (.load 7 14) = ⟨b + 3, m3, sQ.out⟩ := by
        simp [exec, m2, m1, write, show 16 + 2 * n + a ≠ 14 by omega, hinv.hmemP a, m3]
      rw [hs2]
      refine .succ (hqcur 3 _ _ _ (by omega) rfl (by rintro ⟨⟩)) ?_
      have hs3 : exec w' X Y ⟨b + 3, m3, sQ.out⟩ (.const 14 s) = ⟨b + 4, m4, sQ.out⟩ := by
        simp [exec, Nat.mod_eq_of_lt (show s < 2 ^ w' by omega), m4]
      rw [hs3]
      refine .succ (hqcur 4 _ _ _ (by omega) rfl (by rintro ⟨⟩)) ?_
      have hs4 : exec w' X Y ⟨b + 4, m4, sQ.out⟩ (.bin .add 14 6 14) = ⟨b + 5, m5, sQ.out⟩ := by
        simp [exec, BinOp.eval, m4, m3, m2, m1, write, hinv.hBP,
          Nat.mod_eq_of_lt (show 16 + 2 * n + s < 2 ^ w' by omega), m5]
      rw [hs4]
      refine .succ (hqcur 5 _ _ _ (by omega) rfl (by rintro ⟨⟩)) ?_
      have hs5 : exec w' X Y ⟨b + 5, m5, sQ.out⟩ (.load 8 14) = ⟨b + 6, m6, sQ.out⟩ := by
        simp [exec, m5, m4, m3, m2, m1, write, show 16 + 2 * n + s ≠ 14 by omega,
          show 16 + 2 * n + s ≠ 7 by omega, hinv.hmemP s, m6]
      rw [hs5]
      refine .succ (hqcur 6 _ _ _ (by omega) rfl (by rintro ⟨⟩)) ?_
      have hs6 : exec w' X Y ⟨b + 6, m6, sQ.out⟩ (.bin .add 14 6 7) = ⟨b + 7, m7, sQ.out⟩ := by
        simp [exec, BinOp.eval, m6, m5, m4, m3, m2, m1, write, hinv.hBP,
          Nat.mod_eq_of_lt hind_lt, m7]
      rw [hs6]
      refine .succ (hqcur 7 _ _ _ (by omega) rfl (by rintro ⟨⟩)) ?_
      have hs7 : exec w' X Y ⟨b + 7, m7, sQ.out⟩ (.store 14 8) = ⟨b + 8, m8, sQ.out⟩ := by
        simp [exec, m7, m6, write, m8]
      rw [hs7]
      have ho := Steps.one (P := Q) (w := w') (X := X) (Y := Y) (s := ⟨b + 8, m8, sQ.out⟩)
        (ins := .jz 1 nextPC) (hqcur 8 _ _ _ (by omega) rfl (by rintro ⟨⟩))
      have hm8Z : m8 1 = 0 := by
        simp [m8, m7, m6, m5, m4, m3, m2, m1, write,
          show 1 ≠ 16 + 2 * n + sP.mem a by omega, hinv.hZ]
      simpa [exec, hm8Z] using ho
    refine ⟨9, ⟨nextPC, m8, sQ.out⟩, by omega, hsteps, ?_⟩
    have hout_eq : ∀ x, x ≠ 16 + 2 * n + sP.mem a → x ≠ 14 → x ≠ 7 → x ≠ 8 → m8 x = sQ.mem x := by
      intro x h1 h2 h3 h4
      simp [m8, m7, m6, m5, m4, m3, m2, m1, write, h1, h2, h3, h4]
    refine ⟨rfl, hinv.out_eq,
      by dsimp only; rw [hout_eq _ (by omega) (by omega) (by omega) (by omega), hinv.hN],
      by dsimp only; rw [hout_eq _ (by omega) (by omega) (by omega) (by omega), hinv.hZ],
      by dsimp only; rw [hout_eq _ (by omega) (by omega) (by omega) (by omega), hinv.hO],
      by dsimp only; rw [hout_eq _ (by omega) (by omega) (by omega) (by omega), hinv.hM],
      by dsimp only; rw [hout_eq _ (by omega) (by omega) (by omega) (by omega), hinv.hBX],
      by dsimp only; rw [hout_eq _ (by omega) (by omega) (by omega) (by omega), hinv.hBY],
      by dsimp only; rw [hout_eq _ (by omega) (by omega) (by omega) (by omega), hinv.hBP],
      fun i hi => by dsimp only; rw [hout_eq _ (by omega) (by omega) (by omega) (by omega), hinv.hπX i hi],
      fun i hi => by dsimp only; rw [hout_eq _ (by omega) (by omega) (by omega) (by omega), hinv.hπY i hi],
      ?_, ?_⟩
    · intro x
      by_cases hxa : x = sP.mem a
      · subst hxa; simp [exec, m8, write]
      · dsimp only; rw [hout_eq _ (by omega) (by omega) (by omega) (by omega), hinv.hmemP x]
        simp [exec, write, hxa]
    · intro x
      by_cases hxa : x = sP.mem a
      · subst hxa; simp only [exec, write, ↓reduceIte]; exact hinv.hboundP s
      · simp only [exec, write, hxa, ↓reduceIte]; exact hinv.hboundP x
  | jz a t =>
    have ha_le : a ≤ maxAddr P := hmax_ins
    let m1 := write sQ.mem 14 a
    let m2 := write m1 14 (16 + 2 * n + a)
    let m3 := write m2 7 (sP.mem a)
    have h3 : Steps Q w' X Y 3 ⟨b, sQ.mem, sQ.out⟩ ⟨b + 3, m3, sQ.out⟩ := by
      refine .succ (hqcur 0 _ _ _ (by omega) rfl (by rintro ⟨⟩)) ?_
      have hs0 : exec w' X Y ⟨b, sQ.mem, sQ.out⟩ (.const 14 a) = ⟨b + 1, m1, sQ.out⟩ := by
        simp [exec, Nat.mod_eq_of_lt (show a < 2 ^ w' by omega), m1]
      rw [hs0]
      refine .succ (hqcur 1 _ _ _ (by omega) rfl (by rintro ⟨⟩)) ?_
      have hs1 : exec w' X Y ⟨b + 1, m1, sQ.out⟩ (.bin .add 14 6 14) = ⟨b + 2, m2, sQ.out⟩ := by
        simp [exec, BinOp.eval, m1, write, hinv.hBP,
          Nat.mod_eq_of_lt (show 16 + 2 * n + a < 2 ^ w' by omega), m2]
      rw [hs1]
      have ho := Steps.one (P := Q) (w := w') (X := X) (Y := Y) (s := ⟨b + 2, m2, sQ.out⟩)
        (ins := .load 7 14) (hqcur 2 _ _ _ (by omega) rfl (by rintro ⟨⟩))
      have hs2 : exec w' X Y ⟨b + 2, m2, sQ.out⟩ (.load 7 14) = ⟨b + 3, m3, sQ.out⟩ := by
        simp [exec, m2, m1, write, show 16 + 2 * n + a ≠ 14 by omega, hinv.hmemP a, m3]
      rwa [hs2] at ho
    have hout_eq : ∀ x, x ≠ 14 → x ≠ 7 → m3 x = sQ.mem x := by
      intro x h1 h2; simp [m3, m2, m1, write, h1, h2]
    by_cases hz : sP.mem a = 0
    · have h4 : Steps Q w' X Y 1 ⟨b + 3, m3, sQ.out⟩ ⟨bodyOff + 40 * t, m3, sQ.out⟩ := by
        have ho := Steps.one (P := Q) (w := w') (X := X) (Y := Y) (s := ⟨b + 3, m3, sQ.out⟩)
          (ins := .jz 7 (bodyOff + 40 * t)) (hqcur 3 _ _ _ (by omega) rfl (by rintro ⟨⟩))
        simpa [exec, m3, write, hz] using ho
      refine ⟨4, ⟨bodyOff + 40 * t, m3, sQ.out⟩, by omega, h3.trans h4, ?_⟩
      refine ⟨by simp [exec, hz, bodyOff], hinv.out_eq,
        by dsimp only; rw [hout_eq _ (by omega) (by omega), hinv.hN],
        by dsimp only; rw [hout_eq _ (by omega) (by omega), hinv.hZ],
        by dsimp only; rw [hout_eq _ (by omega) (by omega), hinv.hO],
        by dsimp only; rw [hout_eq _ (by omega) (by omega), hinv.hM],
        by dsimp only; rw [hout_eq _ (by omega) (by omega), hinv.hBX],
        by dsimp only; rw [hout_eq _ (by omega) (by omega), hinv.hBY],
        by dsimp only; rw [hout_eq _ (by omega) (by omega), hinv.hBP],
        fun i hi => by dsimp only; rw [hout_eq _ (by omega) (by omega), hinv.hπX i hi],
        fun i hi => by dsimp only; rw [hout_eq _ (by omega) (by omega), hinv.hπY i hi],
        fun x => by dsimp only; rw [hout_eq _ (by omega) (by omega), hinv.hmemP x]; rfl, hinv.hboundP⟩
    · have h4 : Steps Q w' X Y 2 ⟨b + 3, m3, sQ.out⟩ ⟨nextPC, m3, sQ.out⟩ := by
        refine .succ (hqcur 3 _ _ _ (by omega) rfl (by rintro ⟨⟩)) ?_
        have hs3 : exec w' X Y ⟨b + 3, m3, sQ.out⟩ (.jz 7 (bodyOff + 40 * t)) =
            ⟨b + 4, m3, sQ.out⟩ := by simp [exec, m3, write, hz]
        rw [hs3]
        have ho := Steps.one (P := Q) (w := w') (X := X) (Y := Y) (s := ⟨b + 4, m3, sQ.out⟩)
          (ins := .jz 1 nextPC) (hqcur 4 _ _ _ (by omega) rfl (by rintro ⟨⟩))
        have hm3Z : m3 1 = 0 := by rw [hout_eq _ (by omega) (by omega), hinv.hZ]
        simpa [exec, hm3Z] using ho
      refine ⟨5, ⟨nextPC, m3, sQ.out⟩, by omega, h3.trans h4, ?_⟩
      refine ⟨by simp [exec, hz, nextPC, bodyOff], hinv.out_eq,
        by dsimp only; rw [hout_eq _ (by omega) (by omega), hinv.hN],
        by dsimp only; rw [hout_eq _ (by omega) (by omega), hinv.hZ],
        by dsimp only; rw [hout_eq _ (by omega) (by omega), hinv.hO],
        by dsimp only; rw [hout_eq _ (by omega) (by omega), hinv.hM],
        by dsimp only; rw [hout_eq _ (by omega) (by omega), hinv.hBX],
        by dsimp only; rw [hout_eq _ (by omega) (by omega), hinv.hBY],
        by dsimp only; rw [hout_eq _ (by omega) (by omega), hinv.hBP],
        fun i hi => by dsimp only; rw [hout_eq _ (by omega) (by omega), hinv.hπX i hi],
        fun i hi => by dsimp only; rw [hout_eq _ (by omega) (by omega), hinv.hπY i hi],
        fun x => by dsimp only; rw [hout_eq _ (by omega) (by omega), hinv.hmemP x]; rfl, hinv.hboundP⟩
  | cmp d i j k l =>
    have hd_le : d ≤ maxAddr P := le_trans (le_max_left _ _) hmax_ins
    have hi_le : i ≤ maxAddr P := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hmax_ins
    have hj_le : j ≤ maxAddr P :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hmax_ins
    have hk_le : k ≤ maxAddr P :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))) hmax_ins
    have hl_le : l ≤ maxAddr P :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))) hmax_ins
    have hlenTr : ∀ a0 b0 c0 d0, (translateIdx a0 b0 c0 d0).length = 9 := fun _ _ _ _ => rfl
    have htr0 : ∀ t < 9, Q[b + t]? = (translateIdx b i 4 7)[t]? := by
      intro t ht
      rw [hblock t (by omega)]
      simp only [compileInstr]
      rw [List.append_assoc, List.append_assoc, List.append_assoc,
        List.getElem?_append_left (by rw [hlenTr]; omega)]
    obtain ⟨k0, m1, hk0, hs0, hm1R0, hm1eq⟩ := step_translateIdx Q w' X Y b i 4 7 16 πX
      sQ.mem sQ.out sP.mem htr0 (by decide) (by decide) hinv.hBX (by decide)
      hinv.hN hinv.hZ hinv.hBP hinv.hπX (by omega) (hinv.hmemP i) (by omega) (by omega) (by omega)
    have htr1 : ∀ t < 9, Q[(b + 9) + t]? = (translateIdx (b + 9) j 5 8)[t]? := by
      intro t ht
      rw [show b + 9 + t = b + (9 + t) by omega, hblock (9 + t) (by omega)]
      simp only [compileInstr]
      rw [List.append_assoc, List.append_assoc, List.append_assoc,
        List.getElem?_append_right (by rw [hlenTr]; omega)]
      rw [hlenTr, Nat.add_sub_cancel_left, List.getElem?_append_left (by rw [hlenTr]; omega)]
    obtain ⟨k1, m2, hk1, hs1, hm2R1, hm2eq⟩ := step_translateIdx Q w' X Y (b + 9) j 5 8 (16 + n) πY
      m1 sQ.out sP.mem htr1 (by decide) (by decide)
      (by rw [hm1eq _ (by omega) (by omega), hinv.hBY]) (by decide)
      (by rw [hm1eq _ (by omega) (by omega), hinv.hN])
      (by rw [hm1eq _ (by omega) (by omega), hinv.hZ])
      (by rw [hm1eq _ (by omega) (by omega), hinv.hBP])
      (fun idx hidx => by rw [hm1eq _ (by omega) (by omega), hinv.hπY idx hidx]) (by omega)
      (by rw [hm1eq _ (by omega) (by omega), hinv.hmemP j]) (by omega) (by omega) (by omega)
    have htr2 : ∀ t < 9, Q[(b + 18) + t]? = (translateIdx (b + 18) k 4 9)[t]? := by
      intro t ht
      rw [show b + 18 + t = b + (18 + t) by omega, hblock (18 + t) (by omega)]
      simp only [compileInstr]
      rw [List.append_assoc, List.append_assoc, List.append_assoc,
        List.getElem?_append_right (by rw [hlenTr]; omega)]
      rw [hlenTr, show 18 + t - 9 = 9 + t by omega,
        List.getElem?_append_right (by rw [hlenTr]; omega)]
      rw [hlenTr, Nat.add_sub_cancel_left, List.getElem?_append_left (by rw [hlenTr]; omega)]
    obtain ⟨k2, m3, hk2, hs2, hm3R2, hm3eq⟩ := step_translateIdx Q w' X Y (b + 18) k 4 9 16 πX
      m2 sQ.out sP.mem htr2 (by decide) (by decide)
      (by rw [hm2eq _ (by omega) (by omega), hm1eq _ (by omega) (by omega), hinv.hBX]) (by decide)
      (by rw [hm2eq _ (by omega) (by omega), hm1eq _ (by omega) (by omega), hinv.hN])
      (by rw [hm2eq _ (by omega) (by omega), hm1eq _ (by omega) (by omega), hinv.hZ])
      (by rw [hm2eq _ (by omega) (by omega), hm1eq _ (by omega) (by omega), hinv.hBP])
      (fun idx hidx => by rw [hm2eq _ (by omega) (by omega), hm1eq _ (by omega) (by omega), hinv.hπX idx hidx])
      (by omega) (by rw [hm2eq _ (by omega) (by omega), hm1eq _ (by omega) (by omega), hinv.hmemP k])
      (by omega) (by omega) (by omega)
    have htr3 : ∀ t < 9, Q[(b + 27) + t]? = (translateIdx (b + 27) l 5 10)[t]? := by
      intro t ht
      rw [show b + 27 + t = b + (27 + t) by omega, hblock (27 + t) (by omega)]
      simp only [compileInstr]
      rw [List.append_assoc, List.append_assoc, List.append_assoc,
        List.getElem?_append_right (by rw [hlenTr]; omega)]
      rw [hlenTr, show 27 + t - 9 = 18 + t by omega,
        List.getElem?_append_right (by rw [hlenTr]; omega)]
      rw [hlenTr, show 18 + t - 9 = 9 + t by omega,
        List.getElem?_append_right (by rw [hlenTr]; omega)]
      rw [hlenTr, Nat.add_sub_cancel_left, List.getElem?_append_left (by rw [hlenTr]; omega)]
    obtain ⟨k3, m4, hk3, hs3, hm4R3, hm4eq⟩ := step_translateIdx Q w' X Y (b + 27) l 5 10 (16 + n) πY
      m3 sQ.out sP.mem htr3 (by decide) (by decide)
      (by rw [hm3eq _ (by omega) (by omega), hm2eq _ (by omega) (by omega), hm1eq _ (by omega) (by omega), hinv.hBY])
      (by decide)
      (by rw [hm3eq _ (by omega) (by omega), hm2eq _ (by omega) (by omega), hm1eq _ (by omega) (by omega), hinv.hN])
      (by rw [hm3eq _ (by omega) (by omega), hm2eq _ (by omega) (by omega), hm1eq _ (by omega) (by omega), hinv.hZ])
      (by rw [hm3eq _ (by omega) (by omega), hm2eq _ (by omega) (by omega), hm1eq _ (by omega) (by omega), hinv.hBP])
      (fun idx hidx => by rw [hm3eq _ (by omega) (by omega), hm2eq _ (by omega) (by omega),
        hm1eq _ (by omega) (by omega), hinv.hπY idx hidx])
      (by omega) (by rw [hm3eq _ (by omega) (by omega), hm2eq _ (by omega) (by omega),
        hm1eq _ (by omega) (by omega), hinv.hmemP l])
      (by omega) (by omega) (by omega)
    have hm4_preserve : ∀ x, x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 10 → x ≠ 14 → m4 x = sQ.mem x := by
      intro x h0 h1 h2 h3 h7
      rw [hm4eq x h3 h7, hm3eq x h2 h7, hm2eq x h1 h7, hm1eq x h0 h7]
    have hm4R0 : m4 7 = transIdx n πX (sP.mem i) := by
      rw [hm4eq _ (by omega) (by omega), hm3eq _ (by omega) (by omega), hm2eq _ (by omega) (by omega), hm1R0]
    have hm4R1 : m4 8 = transIdx n πY (sP.mem j) := by
      rw [hm4eq _ (by omega) (by omega), hm3eq _ (by omega) (by omega), hm2R1]
    have hm4R2 : m4 9 = transIdx n πX (sP.mem k) := by
      rw [hm4eq _ (by omega) (by omega), hm3R2]
    let cmpRes : ℕ :=
      if readIn X' (sP.mem i) + readIn Y' (sP.mem j) ≤
         readIn X' (sP.mem k) + readIn Y' (sP.mem l) then 1 else 0
    let m5 := write m4 11 cmpRes
    let m6 := write m5 14 d
    let m7 := write m6 14 (16 + 2 * n + d)
    let m8 := write m7 (16 + 2 * n + d) cmpRes
    have htail : Steps Q w' X Y 4 ⟨b + 36, m4, sQ.out⟩ ⟨nextPC, m8, sQ.out⟩ := by
      have hq36 : (compileInstr bodyOff sP.pc (.cmp d i j k l))[36]? = some (.cmp 11 7 8 9 10) := rfl
      have hq37 : (compileInstr bodyOff sP.pc (.cmp d i j k l))[37]? = some (.const 14 d) := rfl
      have hq38 : (compileInstr bodyOff sP.pc (.cmp d i j k l))[38]? = some (.bin .add 14 6 14) := rfl
      have hq39 : (compileInstr bodyOff sP.pc (.cmp d i j k l))[39]? = some (.store 14 11) := rfl
      refine .succ (hqcur 36 _ _ _ (by omega) hq36 (by rintro ⟨⟩)) ?_
      have hs36 : exec w' X Y ⟨b + 36, m4, sQ.out⟩ (.cmp 11 7 8 9 10) = ⟨b + 37, m5, sQ.out⟩ := by
        simp [exec, hm4R0, hm4R1, hm4R2, hm4R3, hX', hY', m5, cmpRes]
      rw [hs36]
      refine .succ (hqcur 37 _ _ _ (by omega) hq37 (by rintro ⟨⟩)) ?_
      have hs37 : exec w' X Y ⟨b + 37, m5, sQ.out⟩ (.const 14 d) = ⟨b + 38, m6, sQ.out⟩ := by
        simp [exec, Nat.mod_eq_of_lt (show d < 2 ^ w' by omega), m6]
      rw [hs37]
      refine .succ (hqcur 38 _ _ _ (by omega) hq38 (by rintro ⟨⟩)) ?_
      have hs38 : exec w' X Y ⟨b + 38, m6, sQ.out⟩ (.bin .add 14 6 14) = ⟨b + 39, m7, sQ.out⟩ := by
        have hbp : m6 6 = 16 + 2 * n := by
          simp [m6, m5, write, hm4_preserve 6 (by omega) (by omega) (by omega) (by omega) (by omega), hinv.hBP]
        simp [exec, BinOp.eval, m6, write, hbp, Nat.mod_eq_of_lt (show 16 + 2 * n + d < 2 ^ w' by omega),
          m7]
      rw [hs38]
      have ho := Steps.one (P := Q) (w := w') (X := X) (Y := Y) (s := ⟨b + 39, m7, sQ.out⟩)
        (ins := .store 14 11) (hqcur 39 _ _ _ (by omega) hq39 (by rintro ⟨⟩))
      have hs39 : exec w' X Y ⟨b + 39, m7, sQ.out⟩ (.store 14 11) = ⟨nextPC, m8, sQ.out⟩ := by
        have hnext : b + 39 + 1 = nextPC := by dsimp [b, nextPC]; omega
        simp [exec, m7, m6, m5, write, m8, hnext]
      rwa [hs39] at ho
    have hs1' : Steps Q w' X Y k1 ⟨b + 9, m1, sQ.out⟩ ⟨b + 18, m2, sQ.out⟩ := by
      simpa [Nat.add_assoc] using hs1
    have hs2' : Steps Q w' X Y k2 ⟨b + 18, m2, sQ.out⟩ ⟨b + 27, m3, sQ.out⟩ := by
      simpa [Nat.add_assoc] using hs2
    have hs3' : Steps Q w' X Y k3 ⟨b + 27, m3, sQ.out⟩ ⟨b + 36, m4, sQ.out⟩ := by
      simpa [Nat.add_assoc] using hs3
    refine ⟨k0 + k1 + k2 + k3 + 4, ⟨nextPC, m8, sQ.out⟩, by omega,
      (((hs0.trans hs1').trans hs2').trans hs3').trans htail, ?_⟩
    have hm8_eq : ∀ x, x ≠ 16 + 2 * n + d → x < 7 ∨ 16 ≤ x → m8 x = sQ.mem x := by
      intro x hxd hx
      simp only [m8, m7, m6, m5, write, hxd, show x ≠ 14 by omega, show x ≠ 11 by omega, ↓reduceIte]
      exact hm4_preserve x (by omega) (by omega) (by omega) (by omega) (by omega)
    refine ⟨rfl, hinv.out_eq,
      by dsimp only; rw [hm8_eq _ (by omega) (Or.inl (by omega)), hinv.hN],
      by dsimp only; rw [hm8_eq _ (by omega) (Or.inl (by omega)), hinv.hZ],
      by dsimp only; rw [hm8_eq _ (by omega) (Or.inl (by omega)), hinv.hO],
      by dsimp only; rw [hm8_eq _ (by omega) (Or.inl (by omega)), hinv.hM],
      by dsimp only; rw [hm8_eq _ (by omega) (Or.inl (by omega)), hinv.hBX],
      by dsimp only; rw [hm8_eq _ (by omega) (Or.inl (by omega)), hinv.hBY],
      by dsimp only; rw [hm8_eq _ (by omega) (Or.inl (by omega)), hinv.hBP],
      fun idx hidx => by dsimp only; rw [hm8_eq _ (by omega) (Or.inr (by omega)), hinv.hπX idx hidx],
      fun idx hidx => by dsimp only; rw [hm8_eq _ (by omega) (Or.inr (by omega)), hinv.hπY idx hidx],
      ?_, ?_⟩
    · intro x
      by_cases hxd : x = d
      · subst hxd; simp [exec, m8, write, cmpRes]
      · dsimp only; rw [hm8_eq _ (by omega) (Or.inr (by omega)), hinv.hmemP x]
        simp [exec, write, hxd]
    · intro x
      by_cases hxd : x = d
      · subst hxd
        simp only [exec, write, ↓reduceIte]
        have h1 : (if readIn X' (sP.mem i) + readIn Y' (sP.mem j) ≤
            readIn X' (sP.mem k) + readIn Y' (sP.mem l) then 1 else 0) ≤ 1 := by
          split_ifs <;> omega
        exact le_trans h1 (le_trans Nat.one_le_two_pow (le_max_right _ _))
      · simp only [exec, write, hxd, ↓reduceIte]; exact hinv.hboundP x
  | out a bAddr =>
    have ha_le : a ≤ maxAddr P := le_trans (le_max_left _ _) hmax_ins
    have hb_le : bAddr ≤ maxAddr P := le_trans (le_max_right _ _) hmax_ins
    have hlenTr : ∀ a0 b0 c0 d0, (translateIdx a0 b0 c0 d0).length = 9 := fun _ _ _ _ => rfl
    have hcompOut : compileInstr bodyOff sP.pc (.out a bAddr) =
        translateIdx b a 4 7 ++ (translateIdx (b + 9) bAddr 5 8 ++
          ([Instr.out 7 8] ++ ([Instr.jz 1 nextPC] ++ List.replicate 20 Instr.halt))) := by
      have hlen19 : (translateIdx b a 4 7 ++ translateIdx (b + 9) bAddr 5 8 ++ [Instr.out 7 8]).length = 19 := by
        simp [List.length_append, hlenTr]
      dsimp only [compileInstr, padBlock, b, nextPC] at hlen19 ⊢
      rw [hlen19]
      simp [List.append_assoc]
    have htr0 : ∀ t < 9, Q[b + t]? = (translateIdx b a 4 7)[t]? := by
      intro t ht
      rw [hblock t (by omega), hcompOut, List.getElem?_append_left (by rw [hlenTr]; omega)]
    obtain ⟨k0, m1, hk0, hs0, hm1R0, hm1eq⟩ := step_translateIdx Q w' X Y b a 4 7 16 πX
      sQ.mem sQ.out sP.mem htr0 (by decide) (by decide) hinv.hBX (by decide)
      hinv.hN hinv.hZ hinv.hBP hinv.hπX (by omega) (hinv.hmemP a) (by omega) (by omega) (by omega)
    have htr1 : ∀ t < 9, Q[(b + 9) + t]? = (translateIdx (b + 9) bAddr 5 8)[t]? := by
      intro t ht
      rw [show b + 9 + t = b + (9 + t) by omega, hblock (9 + t) (by omega), hcompOut,
        List.getElem?_append_right (by rw [hlenTr]; omega)]
      simp only [hlenTr, Nat.add_sub_cancel_left]
      rw [List.getElem?_append_left (by rw [hlenTr]; omega)]
    obtain ⟨k1, m2, hk1, hs1, hm2R1, hm2eq⟩ := step_translateIdx Q w' X Y (b + 9) bAddr 5 8 (16 + n) πY
      m1 sQ.out sP.mem htr1 (by decide) (by decide)
      (by rw [hm1eq _ (by omega) (by omega), hinv.hBY]) (by decide)
      (by rw [hm1eq _ (by omega) (by omega), hinv.hN])
      (by rw [hm1eq _ (by omega) (by omega), hinv.hZ])
      (by rw [hm1eq _ (by omega) (by omega), hinv.hBP])
      (fun idx hidx => by rw [hm1eq _ (by omega) (by omega), hinv.hπY idx hidx]) (by omega)
      (by rw [hm1eq _ (by omega) (by omega), hinv.hmemP bAddr]) (by omega) (by omega) (by omega)
    have hm2R0 : m2 7 = transIdx n πX (sP.mem a) := by
      rw [hm2eq _ (by omega) (by omega), hm1R0]
    let out' := sQ.out ++ [(transIdx n πX (sP.mem a), transIdx n πY (sP.mem bAddr))]
    have htail : Steps Q w' X Y 2 ⟨b + 18, m2, sQ.out⟩ ⟨nextPC, m2, out'⟩ := by
      have hq18 : (compileInstr bodyOff sP.pc (.out a bAddr))[18]? = some (.out 7 8) := rfl
      have hq19 : (compileInstr bodyOff sP.pc (.out a bAddr))[19]? = some (.jz 1 nextPC) := rfl
      refine .succ (hqcur 18 _ _ _ (by omega) hq18 (by rintro ⟨⟩)) ?_
      have hs18 : exec w' X Y ⟨b + 18, m2, sQ.out⟩ (.out 7 8) = ⟨b + 19, m2, out'⟩ := by
        simp [exec, hm2R0, hm2R1, out']
      rw [hs18]
      have ho := Steps.one (P := Q) (w := w') (X := X) (Y := Y) (s := ⟨b + 19, m2, out'⟩)
        (ins := .jz 1 nextPC) (hqcur 19 _ _ _ (by omega) hq19 (by rintro ⟨⟩))
      have hm2Z : m2 1 = 0 := by
        rw [hm2eq _ (by omega) (by omega), hm1eq _ (by omega) (by omega), hinv.hZ]
      simpa [exec, hm2Z] using ho
    have hs1' : Steps Q w' X Y k1 ⟨b + 9, m1, sQ.out⟩ ⟨b + 18, m2, sQ.out⟩ := by
      simpa [Nat.add_assoc] using hs1
    refine ⟨k0 + k1 + 2, ⟨nextPC, m2, out'⟩, by omega, (hs0.trans hs1').trans htail, ?_⟩
    have hm2_preserve : ∀ x, x ≠ 7 → x ≠ 8 → x ≠ 14 → m2 x = sQ.mem x := by
      intro x h0 h1 h7; rw [hm2eq x h1 h7, hm1eq x h0 h7]
    refine ⟨rfl, ?_,
      by dsimp only; rw [hm2_preserve _ (by omega) (by omega) (by omega), hinv.hN],
      by dsimp only; rw [hm2_preserve _ (by omega) (by omega) (by omega), hinv.hZ],
      by dsimp only; rw [hm2_preserve _ (by omega) (by omega) (by omega), hinv.hO],
      by dsimp only; rw [hm2_preserve _ (by omega) (by omega) (by omega), hinv.hM],
      by dsimp only; rw [hm2_preserve _ (by omega) (by omega) (by omega), hinv.hBX],
      by dsimp only; rw [hm2_preserve _ (by omega) (by omega) (by omega), hinv.hBY],
      by dsimp only; rw [hm2_preserve _ (by omega) (by omega) (by omega), hinv.hBP],
      fun idx hidx => by dsimp only; rw [hm2_preserve _ (by omega) (by omega) (by omega), hinv.hπX idx hidx],
      fun idx hidx => by dsimp only; rw [hm2_preserve _ (by omega) (by omega) (by omega), hinv.hπY idx hidx],
      fun x => by dsimp only; rw [hm2_preserve _ (by omega) (by omega) (by omega), hinv.hmemP x]; rfl, hinv.hboundP⟩
    simp [exec, out', hinv.out_eq]

private lemma sim_steps {n : ℕ} (P : List Instr) (c : ℕ) (X Y X' Y' : Fin n → ℝ)
    (πX πY : ℕ → ℕ)
    (hX' : ∀ i, readIn X (transIdx n πX i) = readIn X' i)
    (hY' : ∀ j, readIn Y (transIdx n πY j) = readIn Y' j)
    {k : ℕ} {sP sP' : State}
    (hsteps : Steps P (c * (Nat.log 2 n + 1)) X' Y' k sP sP') :
    ∀ sQ : State, SimInv P c n πX πY sP sQ →
      ∃ (kQ : ℕ) (sQ' : State),
        kQ ≤ 40 * k ∧
        Steps (compileProgram P c) (cExtra P c * (Nat.log 2 n + 1)) X Y kQ sQ sQ' ∧
        SimInv P c n πX πY sP' sQ' := by
  induction hsteps with
  | zero s =>
    intro sQ hinv
    exact ⟨0, sQ, by omega, .zero _, hinv⟩
  | succ hcur _ ih =>
    intro sQ hinv
    obtain ⟨k1, sQ1, hk1, hs1, hinv1⟩ := sim_one_step P c X Y X' Y' πX πY hX' hY' _ sQ _ hinv hcur
    obtain ⟨k2, sQ2, hk2, hs2, hinv2⟩ := ih sQ1 hinv1
    exact ⟨k1 + k2, sQ2, by omega, hs1.trans hs2, hinv2⟩

private lemma sim_halt {n : ℕ} (P : List Instr) (c : ℕ) (πX πY : ℕ → ℕ) (sP sQ : State)
    (hinv : SimInv P c n πX πY sP sQ) (hhalt : current P sP = none) :
    current (compileProgram P c) sQ = none := by
  unfold current at hhalt ⊢
  rw [hinv.pc_eq]
  cases hg : P[sP.pc]? with
  | none =>
    have hge : P.length ≤ sP.pc := by
      by_contra hlt
      rw [List.getElem?_eq_getElem (Nat.lt_of_not_le hlt)] at hg
      cases hg
    have hgeQ : (compileProgram P c).length ≤ 1 + (setupSegs c).length + 40 * sP.pc := by
      rw [compileProgram_length]; omega
    rw [List.getElem?_eq_none hgeQ]
  | some ins =>
    cases ins with
    | halt =>
      have hlt : sP.pc < P.length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hg
        cases hg
      have hget0 := compileProgram_body_getElem? P c sP.pc 0 hlt (by omega)
      have hPe : P[sP.pc] = .halt := by
        rw [List.getElem?_eq_getElem hlt] at hg
        exact Option.some.inj hg
      rw [Nat.add_zero, hPe] at hget0
      simp only [compileInstr, List.getElem?_replicate, show (0 : ℕ) < 40 by omega, ↓reduceIte] at hget0
      rw [hget0]
    | _ => simp [hg] at hhalt

/-! ### Putting setup and simulation together -/

private lemma run_full_setup {n : ℕ} (P : List Instr) (c : ℕ) (X Y : Fin n → ℝ) (hn : 1 ≤ n) :
    let Q := compileProgram P c
    let w' := cExtra P c * (Nat.log 2 n + 1)
    ∃ (k : ℕ) (m : ℕ → ℕ),
      k ≤ 54 * n ^ 2 + c + 25 ∧
      Steps Q w' X Y k (init n) ⟨1 + (setupSegs c).length, m, []⟩ ∧
      m 0 = n ∧ m 1 = 0 ∧ m 2 = 1 ∧
      m 3 = 2 ^ (c * (Nat.log 2 n + 1)) ∧
      m 4 = 16 ∧ m 5 = 16 + n ∧ m 6 = 16 + 2 * n ∧
      List.Perm (arrOf m 16 n) (List.range n) ∧
      List.Perm (arrOf m (16 + n) n) (List.range n) ∧
      (∀ i j, i ≤ j → j < n → readIn X (m (16 + i)) ≤ readIn X (m (16 + j))) ∧
      (∀ i j, i ≤ j → j < n → readIn Y (m (16 + n + i)) ≤ readIn Y (m (16 + n + j))) ∧
      (∀ a, m (16 + 2 * n + a) = (init n).mem a) := by
  intro Q w'
  obtain ⟨_, _, hbig, h2L⟩ := width_bounds P c n
  change 16 + 3 * n + maxAddr P + 2 ^ (c * (Nat.log 2 n + 1)) < 2 ^ w' at hbig
  change 2 ^ (Nat.log 2 n + 1) < 2 ^ w' at h2L
  set bodyOff := 1 + (setupSegs c).length
  set body := compileBodyAux bodyOff 0 P
  set jz0 : List Instr := [.jz 0 (bodyOff + body.length)]
  set s1 := shiftProg 1 segInitConsts
  set o2 := 1 + s1.length
  set s2 := shiftProg o2 segPow2L
  set o3 := o2 + s2.length
  set s3 := shiftProg o3 (segPowC c)
  set o4 := o3 + s3.length
  set s4 := shiftProg o4 segInitPerms
  set o5 := o4 + s4.length
  set s5 := shiftProg o5 (segBubbleSort 4 true)
  set o6 := o5 + s5.length
  set s6 := shiftProg o6 (segBubbleSort 5 false)
  have hQ_decomp : Q = jz0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ body := by
    simp [Q, compileProgram, setupSegs, jz0, s1, s2, s3, s4, s5, s6, o2, o3, o4, o5, o6, body, bodyOff,
      List.append_assoc]
  -- Step 0: guard n ≠ 0
  have hstep0 : Steps Q w' X Y 1 (init n) ⟨1, (init n).mem, []⟩ := by
    have hcur : current Q (init n) = some (.jz 0 (bodyOff + body.length)) := by
      simp [Q, compileProgram, current, init, bodyOff, body]
    have ho := Steps.one (w := w') (X := X) (Y := Y) hcur
    have hn0 : n ≠ 0 := by omega
    simpa [exec, init, hn0] using ho
  -- Step 1: segInitConsts
  obtain ⟨m1, hs1_raw, h1N, h1Z, h1O, h1BX, h1BY, h1BP, h1R0, h1zero⟩ :=
    run_segInitConsts (w' := w') X Y (by omega)
  have hs1 : Steps Q w' X Y 5 ⟨1, (init n).mem, []⟩ ⟨o2, m1, []⟩ := by
    have hrel := hs1_raw.relocate jz0 (s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ body)
    have hpe : jz0 ++ shiftProg jz0.length segInitConsts ++ (s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ body) = Q := by
      rw [hQ_decomp]; simp [jz0, s1, List.append_assoc]
    rw [hpe] at hrel
    simpa [jz0, o2, s1, shiftProg_length, segInitConsts] using hrel
  -- Step 2: segPow2L
  obtain ⟨m2, hs2_raw, h2R0, h2eq⟩ :=
    run_segPow2L_loop (w' := w') X Y hn h2L (by omega) (Nat.log 2 n + 1) m1 [] le_rfl h1N h1Z
      (by simpa using h1R0)
  have hs2 : Steps Q w' X Y (4 * (Nat.log 2 n + 1) + 2) ⟨o2, m1, []⟩ ⟨o3, m2, []⟩ := by
    have hrel := hs2_raw.relocate (jz0 ++ s1) (s3 ++ s4 ++ s5 ++ s6 ++ body)
    have hlen : (jz0 ++ s1).length = o2 := by simp [jz0, o2]; omega
    have hpe : (jz0 ++ s1) ++ shiftProg (jz0 ++ s1).length segPow2L ++
        (s3 ++ s4 ++ s5 ++ s6 ++ body) = Q := by
      rw [hQ_decomp, hlen]; simp [s2, List.append_assoc]
    rw [hpe, hlen] at hrel
    simpa [o3, s2, shiftProg_length, segPow2L] using hrel
  -- Step 3: segPowC
  have hs3_raw := run_segPowC (w' := w') X Y c m2 [] h2R0 (by omega)
  let m3 := write m2 3 (2 ^ (c * (Nat.log 2 n + 1)))
  have hs3 : Steps Q w' X Y (c + 1) ⟨o3, m2, []⟩ ⟨o4, m3, []⟩ := by
    have hrel := hs3_raw.relocate (jz0 ++ s1 ++ s2) (s4 ++ s5 ++ s6 ++ body)
    have hlen : (jz0 ++ s1 ++ s2).length = o3 := by simp [jz0, o3, o2, Nat.add_assoc]; omega
    have hpe : (jz0 ++ s1 ++ s2) ++ shiftProg (jz0 ++ s1 ++ s2).length (segPowC c) ++
        (s4 ++ s5 ++ s6 ++ body) = Q := by
      rw [hQ_decomp, hlen]; simp [s3, List.append_assoc]
    rw [hpe, hlen] at hrel
    have hlen3 : s3.length = c + 1 := by simp [s3, shiftProg_length, segPowC]
    simpa [o4, hlen3, m3] using hrel
  -- Step 4: segInitPerms
  have hm3_eq : ∀ a, a ≠ 3 → a ≠ 7 → a ≠ 8 → m3 a = m1 a := by
    intro a hM h0 h1; dsimp only [m3]; rw [write_ne _ _ _ _ hM, h2eq a h0 h1]
  obtain ⟨m4, hs4_raw, h4fix, h4perms, h4bp0, h4zero⟩ :=
    run_segInitPerms (w' := w') X Y m3 [] (by omega)
      (by rw [hm3_eq _ (by omega) (by omega) (by omega), h1N])
      (by rw [hm3_eq _ (by omega) (by omega) (by omega), h1Z])
      (by rw [hm3_eq _ (by omega) (by omega) (by omega), h1O])
      (by rw [hm3_eq _ (by omega) (by omega) (by omega), h1BX])
      (by rw [hm3_eq _ (by omega) (by omega) (by omega), h1BY])
      (by rw [hm3_eq _ (by omega) (by omega) (by omega), h1BP])
      (fun a ha => by rw [hm3_eq _ (by omega) (by omega) (by omega), h1zero a ha])
  have hs4 : Steps Q w' X Y (8 * n + 4) ⟨o4, m3, []⟩ ⟨o5, m4, []⟩ := by
    have hrel := hs4_raw.relocate (jz0 ++ s1 ++ s2 ++ s3) (s5 ++ s6 ++ body)
    have hlen : (jz0 ++ s1 ++ s2 ++ s3).length = o4 := by simp [jz0, o4, o3, o2, Nat.add_assoc]; omega
    have hpe : (jz0 ++ s1 ++ s2 ++ s3) ++ shiftProg (jz0 ++ s1 ++ s2 ++ s3).length segInitPerms ++
        (s5 ++ s6 ++ body) = Q := by
      rw [hQ_decomp, hlen]; simp [s4, List.append_assoc]
    rw [hpe, hlen] at hrel
    simpa [o5, s4, shiftProg_length, segInitPerms] using hrel
  have hm4_fix : ∀ a, a < 7 → a ≠ 3 → m4 a = m1 a := fun a ha hM => by
    rw [h4fix a ha, hm3_eq a hM (by omega) (by omega)]
  have hm4_mod : m4 3 = 2 ^ (c * (Nat.log 2 n + 1)) := by
    rw [h4fix 3 (by omega)]; simp [m3, write]
  -- Step 5: segBubbleSort 4 true
  obtain ⟨k5, m5, hk5, hs5_raw, h5fix, h5out, h5perm, h5sort⟩ :=
    run_segBubbleSort (w' := w') X Y 4 true 16 m4 [] (by decide) (by omega) (by omega)
      (by rw [hm4_fix _ (by omega) (by omega), h1N])
      (by rw [hm4_fix _ (by omega) (by omega), h1Z])
      (by rw [hm4_fix _ (by omega) (by omega), h1O])
      (by rw [hm4_fix _ (by omega) (by omega), h1BX])
  have hs5 : Steps Q w' X Y k5 ⟨o5, m4, []⟩ ⟨o6, m5, []⟩ := by
    have hrel := hs5_raw.relocate (jz0 ++ s1 ++ s2 ++ s3 ++ s4) (s6 ++ body)
    have hlen : (jz0 ++ s1 ++ s2 ++ s3 ++ s4).length = o5 := by simp [jz0, o5, o4, o3, o2, Nat.add_assoc]; omega
    have hpe : (jz0 ++ s1 ++ s2 ++ s3 ++ s4) ++
        shiftProg (jz0 ++ s1 ++ s2 ++ s3 ++ s4).length (segBubbleSort 4 true) ++
        (s6 ++ body) = Q := by
      rw [hQ_decomp, hlen]; simp [s5, List.append_assoc]
    rw [hpe, hlen] at hrel
    simpa [o6, s5, shiftProg_length, segBubbleSort] using hrel
  -- Step 6: segBubbleSort 5 false
  obtain ⟨k6, m6, hk6, hs6_raw, h6fix, h6out, h6perm, h6sort⟩ :=
    run_segBubbleSort (w' := w') X Y 5 false (16 + n) m5 [] (by decide) (by omega) (by omega)
      (by rw [h5fix _ (by omega), hm4_fix _ (by omega) (by omega), h1N])
      (by rw [h5fix _ (by omega), hm4_fix _ (by omega) (by omega), h1Z])
      (by rw [h5fix _ (by omega), hm4_fix _ (by omega) (by omega), h1O])
      (by rw [h5fix _ (by omega), hm4_fix _ (by omega) (by omega), h1BY])
  have hs6 : Steps Q w' X Y k6 ⟨o6, m5, []⟩ ⟨bodyOff, m6, []⟩ := by
    have hrel := hs6_raw.relocate (jz0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5) body
    have hlen : (jz0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5).length = o6 := by
      simp [jz0, o6, o5, o4, o3, o2, Nat.add_assoc]; omega
    have hpe : (jz0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5) ++
        shiftProg (jz0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5).length (segBubbleSort 5 false) ++
        body = Q := by
      rw [hQ_decomp, hlen]
    rw [hpe, hlen] at hrel
    have hbo : o6 + 19 = bodyOff := by
      simp [bodyOff, setupSegs, o6, o5, o4, o3, o2, s1, s2, s3, s4, s5, shiftProg_length,
        segInitConsts, segPow2L, segPowC, segInitPerms, segBubbleSort]
      omega
    simpa [hbo] using hrel
  have hlog_le : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  have hn_le_sq : n ≤ n ^ 2 := by nlinarith
  have htot := (((((hstep0.trans hs1).trans hs2).trans hs3).trans hs4).trans hs5).trans hs6
  refine ⟨1 + 5 + (4 * (Nat.log 2 n + 1) + 2) + (c + 1) + (8 * n + 4) + k5 + k6, m6, ?_, htot,
    by rw [h6fix _ (by omega), h5fix _ (by omega), hm4_fix _ (by omega) (by omega), h1N],
    by rw [h6fix _ (by omega), h5fix _ (by omega), hm4_fix _ (by omega) (by omega), h1Z],
    by rw [h6fix _ (by omega), h5fix _ (by omega), hm4_fix _ (by omega) (by omega), h1O],
    by rw [h6fix _ (by omega), h5fix _ (by omega), hm4_mod],
    by rw [h6fix _ (by omega), h5fix _ (by omega), hm4_fix _ (by omega) (by omega), h1BX],
    by rw [h6fix _ (by omega), h5fix _ (by omega), hm4_fix _ (by omega) (by omega), h1BY],
    by rw [h6fix _ (by omega), h5fix _ (by omega), hm4_fix _ (by omega) (by omega), h1BP],
    ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · have h6X : arrOf m6 16 n = arrOf m5 16 n := by
      unfold arrOf
      refine List.map_congr_left ?_
      intro i hi
      rw [List.mem_range] at hi
      exact h6out (16 + i) (Or.inl (by omega)) (by simp; omega)
    have h4X : arrOf m4 16 n = List.range n := by
      unfold arrOf
      conv_rhs => rw [← List.map_id (List.range n)]
      exact List.map_congr_left (fun i hi => (h4perms i (List.mem_range.mp hi)).1)
    rw [h6X, ← h4X]
    exact h5perm
  · have h5Y : arrOf m5 (16 + n) n = List.range n := by
      unfold arrOf
      conv_rhs => rw [← List.map_id (List.range n)]
      refine List.map_congr_left ?_
      intro i hi
      rw [List.mem_range] at hi
      rw [h5out (16 + n + i) (Or.inr (by omega)) (by simp; omega)]
      exact (h4perms i hi).2
    rw [← h5Y]
    exact h6perm
  · intro i j hij hj
    rw [h6out (16 + i) (Or.inl (by omega)) (by simp; omega),
      h6out (16 + j) (Or.inl (by omega)) (by simp; omega)]
    simpa using h5sort i j hij hj
  · intro i j hij hj
    simpa using h6sort i j hij hj
  · intro a
    rw [h6out (16 + 2 * n + a) (Or.inr (by omega)) (by simp; omega),
      h5out (16 + 2 * n + a) (Or.inr (by omega)) (by simp; omega)]
    cases a with
    | zero => simpa [init] using h4bp0
    | succ a => simpa [init] using h4zero (a + 1) (Nat.succ_pos a)

private lemma perm_product_map {α : Type} (l1 l2 : List α) (f g : α → α)
    (h1 : List.Perm (l1.map f) l1) (h2 : List.Perm (l2.map g) l2) :
    List.Perm ((List.product l1 l2).map (fun p => (f p.1, g p.2))) (List.product l1 l2) := by
  have hprod : (List.product l1 l2).map (fun p => (f p.1, g p.2)) =
      List.product (l1.map f) (l2.map g) := by
    unfold List.product
    clear h1 h2
    induction l1 with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_map, Function.comp_def]
      rw [ih]
      simp [List.map_map, Function.comp_def]
  rw [hprod]
  unfold List.product
  have step1 : List.Perm ((l1.map f).flatMap (fun a => (l2.map g).map (fun b => (a, b))))
      ((l1.map f).flatMap (fun a => l2.map (fun b => (a, b)))) := by
    induction (l1.map f) with
    | nil => exact .refl _
    | cons a tl ih => exact (h2.map (fun b => (a, b))).append ih
  have step2 : ∀ {a b : List α}, List.Perm a b →
      List.Perm (a.flatMap (fun x => l2.map (fun y => (x, y))))
        (b.flatMap (fun x => l2.map (fun y => (x, y)))) := by
    intro a b hab
    induction hab with
    | nil => exact .refl _
    | cons x _ ih => exact (List.Perm.refl _).append ih
    | swap x y l =>
      simp only [List.flatMap_cons, ← List.append_assoc]
      exact List.perm_append_comm.append (List.Perm.refl _)
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  exact step1.trans (step2 h1)

end OMA.P_wpc_x_plus_y_sorting_R1_H1

theorem OMA.solution : OMA.R_wpc_x_plus_y_sorting_R1.H1 := by
  intro P c T hMono
  refine ⟨OMA.P_wpc_x_plus_y_sorting_R1_H1.compileProgram P c,
    OMA.P_wpc_x_plus_y_sorting_R1_H1.cExtra P c, 54, 40, c + 25, ?_⟩
  intro n X Y
  let Q := OMA.P_wpc_x_plus_y_sorting_R1_H1.compileProgram P c
  let w' := OMA.P_wpc_x_plus_y_sorting_R1_H1.cExtra P c * (Nat.log 2 n + 1)
  by_cases hn : n = 0
  · subst hn
    let haltPC := Q.length
    have hstep : OMA.P_wpc_x_plus_y_sorting_R1_H1.Steps Q w' X Y 1 (init 0) ⟨haltPC, (init 0).mem, []⟩ := by
      have hcur : current Q (init 0) =
          some (.jz 0 (1 + (OMA.P_wpc_x_plus_y_sorting_R1_H1.setupSegs c).length +
            (OMA.P_wpc_x_plus_y_sorting_R1_H1.compileBodyAux
              (1 + (OMA.P_wpc_x_plus_y_sorting_R1_H1.setupSegs c).length) 0 P).length)) := by
        simp [Q, OMA.P_wpc_x_plus_y_sorting_R1_H1.compileProgram, current, init]
      have ho := OMA.P_wpc_x_plus_y_sorting_R1_H1.Steps.one (w := w') (X := X) (Y := Y) hcur
      have hlen : 1 + (OMA.P_wpc_x_plus_y_sorting_R1_H1.setupSegs c).length +
          (OMA.P_wpc_x_plus_y_sorting_R1_H1.compileBodyAux
            (1 + (OMA.P_wpc_x_plus_y_sorting_R1_H1.setupSegs c).length) 0 P).length = haltPC := by
        simp [haltPC, Q, OMA.P_wpc_x_plus_y_sorting_R1_H1.compileProgram_length,
          OMA.P_wpc_x_plus_y_sorting_R1_H1.compileBodyAux_length]
      simpa [exec, init, hlen] using ho
    have hhalt : current Q ⟨haltPC, (init 0).mem, []⟩ = none := by
      simp [current, List.getElem?_eq_none (le_refl haltPC)]
    refine ⟨⟨haltPC, (init 0).mem, []⟩, ?_, ?_, ?_⟩
    · exact hstep.run_of_halt hhalt (by dsimp only; omega)
    · simp [List.product]
    · simp
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    obtain ⟨kSet, mSet, hkSet, hsSet, hN, hZ, hO, hM, hBX, hBY, hBP,
      hpermX, hpermY, hsortX, hsortY, hmemP⟩ :=
      OMA.P_wpc_x_plus_y_sorting_R1_H1.run_full_setup P c X Y hn1
    let πX : ℕ → ℕ := fun i => mSet (16 + i)
    let πY : ℕ → ℕ := fun i => mSet (16 + n + i)
    have hπX_lt : ∀ i < n, πX i < n := by
      intro i hi
      have hmem : πX i ∈ OMA.P_wpc_x_plus_y_sorting_R1_H1.arrOf mSet 16 n :=
        List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
      exact List.mem_range.mp (hpermX.mem_iff.mp hmem)
    have hπY_lt : ∀ i < n, πY i < n := by
      intro i hi
      have hmem : πY i ∈ OMA.P_wpc_x_plus_y_sorting_R1_H1.arrOf mSet (16 + n) n :=
        List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
      exact List.mem_range.mp (hpermY.mem_iff.mp hmem)
    let X' : Fin n → ℝ := fun i => X ⟨πX i.1, hπX_lt i.1 i.2⟩
    let Y' : Fin n → ℝ := fun i => Y ⟨πY i.1, hπY_lt i.1 i.2⟩
    have hX'_mono : Monotone X' := by
      intro i j hij
      have h := hsortX i.1 j.1 hij j.2
      simpa [readIn, hπX_lt i.1 i.2, hπX_lt j.1 j.2, X', πX] using h
    have hY'_mono : Monotone Y' := by
      intro i j hij
      have h := hsortY i.1 j.1 hij j.2
      simpa [readIn, hπY_lt i.1 i.2, hπY_lt j.1 j.2, Y', πY] using h
    have hX'_read : ∀ i, readIn X (OMA.P_wpc_x_plus_y_sorting_R1_H1.transIdx n πX i) = readIn X' i := by
      intro i
      by_cases hi : i < n
      · simp [OMA.P_wpc_x_plus_y_sorting_R1_H1.transIdx, readIn, hi, hπX_lt i hi, X']
      · simp [OMA.P_wpc_x_plus_y_sorting_R1_H1.transIdx, readIn, hi]
    have hY'_read : ∀ j, readIn Y (OMA.P_wpc_x_plus_y_sorting_R1_H1.transIdx n πY j) = readIn Y' j := by
      intro j
      by_cases hj : j < n
      · simp [OMA.P_wpc_x_plus_y_sorting_R1_H1.transIdx, readIn, hj, hπY_lt j hj, Y']
      · simp [OMA.P_wpc_x_plus_y_sorting_R1_H1.transIdx, readIn, hj]
    obtain ⟨sP, hrunP, hpermP, hpairP⟩ := hMono n X' Y' hX'_mono hY'_mono
    obtain ⟨kP, hkP, hsP, hhaltP⟩ := OMA.P_wpc_x_plus_y_sorting_R1_H1.run_some_implies_steps hrunP
    have hinitInv : OMA.P_wpc_x_plus_y_sorting_R1_H1.SimInv P c n πX πY
        (init n) ⟨1 + (OMA.P_wpc_x_plus_y_sorting_R1_H1.setupSegs c).length, mSet, []⟩ := by
      refine ⟨by simp [init], rfl, hN, hZ, hO, hM, hBX, hBY, hBP,
        fun _ _ => rfl, fun _ _ => rfl, hmemP, ?_⟩
      intro a
      by_cases ha : a = 0
      · subst ha; simp [init]
      · simp [init, ha]
    obtain ⟨kQ, sQ, hkQ, hsQ, hinvEnd⟩ :=
      OMA.P_wpc_x_plus_y_sorting_R1_H1.sim_steps P c X Y X' Y' πX πY hX'_read hY'_read hsP _ hinitInv
    have hhaltQ := OMA.P_wpc_x_plus_y_sorting_R1_H1.sim_halt P c πX πY sP sQ hinvEnd hhaltP
    refine ⟨sQ, (hsSet.trans hsQ).run_of_halt hhaltQ (by dsimp only; omega), ?_, ?_⟩
    · rw [hinvEnd.out_eq]
      let f : ℕ × ℕ → ℕ × ℕ := fun p =>
        (OMA.P_wpc_x_plus_y_sorting_R1_H1.transIdx n πX p.1,
         OMA.P_wpc_x_plus_y_sorting_R1_H1.transIdx n πY p.2)
      have h1 : List.Perm (sP.out.map f) ((List.product (List.range n) (List.range n)).map f) := hpermP.map f
      have hmapX : List.Perm ((List.range n).map (OMA.P_wpc_x_plus_y_sorting_R1_H1.transIdx n πX)) (List.range n) := by
        have heq : (List.range n).map (OMA.P_wpc_x_plus_y_sorting_R1_H1.transIdx n πX) =
            OMA.P_wpc_x_plus_y_sorting_R1_H1.arrOf mSet 16 n := by
          unfold OMA.P_wpc_x_plus_y_sorting_R1_H1.arrOf
          exact List.map_congr_left (fun i hi => by
            simp [OMA.P_wpc_x_plus_y_sorting_R1_H1.transIdx, List.mem_range.mp hi, πX])
        rw [heq]; exact hpermX
      have hmapY : List.Perm ((List.range n).map (OMA.P_wpc_x_plus_y_sorting_R1_H1.transIdx n πY)) (List.range n) := by
        have heq : (List.range n).map (OMA.P_wpc_x_plus_y_sorting_R1_H1.transIdx n πY) =
            OMA.P_wpc_x_plus_y_sorting_R1_H1.arrOf mSet (16 + n) n := by
          unfold OMA.P_wpc_x_plus_y_sorting_R1_H1.arrOf
          exact List.map_congr_left (fun i hi => by
            simp [OMA.P_wpc_x_plus_y_sorting_R1_H1.transIdx, List.mem_range.mp hi, πY])
        rw [heq]; exact hpermY
      exact h1.trans (OMA.P_wpc_x_plus_y_sorting_R1_H1.perm_product_map
        (List.range n) (List.range n) _ _ hmapX hmapY)
    · rw [hinvEnd.out_eq, List.pairwise_map]
      exact hpairP.imp (fun {p q} h => by simpa [hX'_read, hY'_read] using h)
