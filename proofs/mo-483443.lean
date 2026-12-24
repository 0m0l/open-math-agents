import OMAStatements.S_mo_483443
open OMA.S_mo_483443

namespace MO

/-! ## Shared definitions: finite/infinite words with a tree relation, and the pebble game on them -/

/-- A word: positions `i < len` (or all of `ℕ` when `inf`), a relation `E`, a label `P`, root flags `R`. -/
structure Wd where
  len : ℕ
  inf : Bool
  E : ℕ → ℕ → Prop
  P : ℕ → Prop
  R : ℕ → Prop

def Wd.dom (u : Wd) (i : ℕ) : Prop := u.inf = true ∨ i < u.len

/-- marks: an infinite list of optional positions -/
abbrev Mk := ℕ → Option ℕ

def push (i : Option ℕ) (x : Mk) : Mk
  | 0 => i
  | n + 1 => x n

def Wd.ok (u : Wd) (i : Option ℕ) : Prop := ∀ n, i = some n → u.dom n

/-- moves: spoiler plays left, right, or chooses the side -/
inductive Mv
  | ex | al | bo
  deriving DecidableEq

/-- matching of marks inside words, gaps truncated at `G`, residues modulo `m` -/
structure Bs (G m : ℕ) (u : Wd) (x : Mk) (v : Wd) (y : Mk) : Prop where
  inf : u.inf = v.inf
  len : u.inf = false → u.len ≡ v.len [MOD m] ∧ min u.len G = min v.len G
  none : ∀ a, x a = none ↔ y a = none
  one : ∀ a i j, x a = some i → y a = some j →
    u.dom i ∧ v.dom j ∧ i ≡ j [MOD m] ∧ min i G = min j G ∧
    (u.inf = false → min (u.len - i) G = min (v.len - j) G) ∧
    (u.P i ↔ v.P j) ∧ (u.R i ↔ v.R j)
  two : ∀ a b i i' j j', x a = some i → x b = some i' → y a = some j → y b = some j' →
    min (i' - i) G = min (j' - j) G ∧ (u.E i i' ↔ v.E j j')

/-- the game -/
def Pr (G m : ℕ) : List Mv → Wd → Mk → Wd → Mk → Prop
  | [], u, x, v, y => Bs G m u x v y
  | .ex :: p, u, x, v, y =>
      ∀ i, u.ok i → ∃ j, v.ok j ∧ Pr G m p u (push i x) v (push j y)
  | .al :: p, u, x, v, y =>
      ∀ j, v.ok j → ∃ i, u.ok i ∧ Pr G m p u (push i x) v (push j y)
  | .bo :: p, u, x, v, y =>
      (∀ i, u.ok i → ∃ j, v.ok j ∧ Pr G m p u (push i x) v (push j y)) ∧
      (∀ j, v.ok j → ∃ i, u.ok i ∧ Pr G m p u (push i x) v (push j y))

/-- concatenation (first word finite) without edges across -/
def app (u v : Wd) : Wd where
  len := u.len + v.len
  inf := v.inf
  E i j := (i < u.len ∧ j < u.len ∧ u.E i j) ∨ (u.len ≤ i ∧ u.len ≤ j ∧ v.E (i - u.len) (j - u.len))
  P i := (i < u.len ∧ u.P i) ∨ (u.len ≤ i ∧ v.P (i - u.len))
  R i := (i < u.len ∧ u.R i) ∨ (u.len ≤ i ∧ v.R (i - u.len))

def emp : Wd := ⟨0, false, fun _ _ => False, fun _ => False, fun _ => False⟩

/-- `n`-fold power -/
def pw (u : Wd) : ℕ → Wd
  | 0 => emp
  | n + 1 => app u (pw u n)

/-- put a root on top of a word; its children are the roots of the word -/
def nd (u : Wd) : Wd where
  len := u.len + 1
  inf := u.inf
  E i j := (i = 0 ∧ 1 ≤ j ∧ u.R (j - 1)) ∨ (1 ≤ i ∧ 1 ≤ j ∧ u.E (i - 1) (j - 1))
  P i := 1 ≤ i ∧ u.P (i - 1)
  R i := i = 0

/-- the two families: `X M d true = T_d`, `X M d false = F_d` -/
def X (M : ℕ) : ℕ → Bool → Wd
  | 0, b => ⟨1, false, fun _ _ => False, fun i => i = 0 ∧ b = true, fun i => i = 0⟩
  | d + 1, true => nd (pw (X M d false) (2 * M + 1))
  | d + 1, false => nd (app (pw (X M d false) M) (app (X M d true) (pw (X M d false) M)))

/-- start of block `k` in the infinite product of `w` -/
def off (w : ℕ → Wd) : ℕ → ℕ
  | 0 => 0
  | k + 1 => off w k + (w k).len

/-- infinite product of finite words -/
def prod (w : ℕ → Wd) : Wd where
  len := 0
  inf := true
  E i j := ∃ k, off w k ≤ i ∧ i < off w (k + 1) ∧ off w k ≤ j ∧ j < off w (k + 1) ∧
    (w k).E (i - off w k) (j - off w k)
  P i := ∃ k, off w k ≤ i ∧ i < off w (k + 1) ∧ (w k).P (i - off w k)
  R i := ∃ k, off w k ≤ i ∧ i < off w (k + 1) ∧ (w k).R (i - off w k)

/-- the word on `ℕ` used in the construction -/
def bl (k : ℕ) : Wd := X k.factorial k.factorial false
def Om : Wd := prod bl

/-! ## The structure on `ℕ` -/

abbrev L0 : FirstOrder.Language.{0, 0} :=
  ⟨fun | 2 => Unit | _ => Empty, fun | 1 => Bool | 2 => Unit | _ => Empty⟩

def SN (x : ℕ) : Prop := ∃ i, x = 2 ^ i
def PN (W : Wd) (x : ℕ) : Prop := ∃ i, x = 2 ^ i ∧ W.P i
def EN (W : Wd) (x y : ℕ) : Prop := ∃ i j, x = 2 ^ i ∧ y = 2 ^ j ∧ W.E i j

def strN (W : Wd) : L0.Structure ℕ where
  funMap {n} f a := match n, f, a with
    | 2, _, a => a 0 + a 1
  RelMap {n} r a := match n, r, a with
    | 1, false, a => SN (a 0)
    | 1, true, a => PN W (a 0)
    | 2, _, a => EN W (a 0) (a 1)

/-- value of a linear form -/
def lin {k : ℕ} (c : Fin k → ℕ) (x : Fin k → ℕ) : ℕ := ∑ i, c i * x i

/-- agreement of atomic formulas whose terms have coefficients at most `h` -/
structure AM (W : Wd) (h : ℕ) {k : ℕ} (x y : Fin k → ℕ) : Prop where
  eq : ∀ c d : Fin k → ℕ, (∀ i, c i ≤ h) → (∀ i, d i ≤ h) → (lin c x = lin d x ↔ lin c y = lin d y)
  s : ∀ c : Fin k → ℕ, (∀ i, c i ≤ h) → (SN (lin c x) ↔ SN (lin c y))
  p : ∀ c : Fin k → ℕ, (∀ i, c i ≤ h) → (PN W (lin c x) ↔ PN W (lin c y))
  e : ∀ c d : Fin k → ℕ, (∀ i, c i ≤ h) → (∀ i, d i ≤ h) →
    (EN W (lin c x) (lin d x) ↔ EN W (lin c y) (lin d y))

/-- the game on `ℕ` -/
def PM (W : Wd) (h : ℕ) : List Mv → {k : ℕ} → (Fin k → ℕ) → (Fin k → ℕ) → Prop
  | [], _, x, y => AM W h x y
  | .ex :: p, _, x, y =>
      ∀ z : ℕ, ∃ w : ℕ, PM W h p (Fin.snoc (α := fun _ => ℕ) x z) (Fin.snoc (α := fun _ => ℕ) y w)
  | .al :: p, _, x, y =>
      ∀ w : ℕ, ∃ z : ℕ, PM W h p (Fin.snoc (α := fun _ => ℕ) x z) (Fin.snoc (α := fun _ => ℕ) y w)
  | .bo :: p, _, x, y =>
      (∀ z : ℕ, ∃ w : ℕ, PM W h p (Fin.snoc (α := fun _ => ℕ) x z) (Fin.snoc (α := fun _ => ℕ) y w)) ∧
      (∀ w : ℕ, ∃ z : ℕ, PM W h p (Fin.snoc (α := fun _ => ℕ) x z) (Fin.snoc (α := fun _ => ℕ) y w))

/-- every move of `p` repeated `Q` times -/
def dup (Q : ℕ) (p : List Mv) : List Mv := p.flatMap (fun a => List.replicate Q a)

/-- number of alternation blocks of a prefix after a previous move -/
def blk : Option Mv → List Mv → ℕ
  | _, [] => 0
  | prev, a :: p => (if prev = some a then 0 else 1) + blk (some a) p

end MO


namespace MO

/-! ## Module A (helper 1): arithmetic reduction, parameters and statements -/

/-- coefficient / modulus tower: stage `n` (moves remaining) uses weight bound `ar_T h n`
and residue modulus `(ar_T h n)!` -/
def ar_T (h : ℕ) : ℕ → ℕ
  | 0 => h + 2
  | n + 1 => 8 * ar_T h n ^ 3 * (ar_T h n).factorial *
      2 ^ (ar_T h n + ar_T h n ^ 2 * (ar_T h n).factorial + 1) + 2 * ar_T h n

/-- positions Spoiler marks per move: `N1 = H + L` for the minimal form plus top two bits of all forms -/
def ar_Q (h q k : ℕ) : ℕ := 4 * ar_T h q ^ 2 * (ar_T h q).factorial + 2 * (h + 1) ^ (k + q)

/-- gap truncation -/
def ar_G (h q k : ℕ) : ℕ := 2 * ar_T h q + 2 * k + (ar_T h q).factorial

/-- residue modulus for positions -/
def ar_m (h q _k : ℕ) : ℕ := ((ar_T h q).factorial).factorial

theorem ar_T_pos (h n : ℕ) : 1 ≤ ar_T h n := by
  cases n with
  | zero => simp [ar_T]
  | succ n => simp only [ar_T]; have := ar_T_pos h n; omega

theorem ar_m_pos (h q k : ℕ) : 1 ≤ ar_m h q k := Nat.factorial_pos _

/-- marks: all positions `0..B` -/
def ar_X0 (B : ℕ) : Mk := fun a => if a ≤ B then some a else none

/-- extend marks by a block of `n` new marks (index `0` first) -/
def ar_ext (n : ℕ) (s : Fin n → Option ℕ) (X : Mk) : Mk :=
  fun a => if ha : a < n then s ⟨a, ha⟩ else X (a - n)

/-- bound for Duplicator's answer in `ar_red2` -/
def ar_wb (h k q B β : ℕ) : ℕ :=
  (ar_T h (q + 1) * (ar_T h (q + 1)).factorial + ar_T h (q + 1) * k + ar_Q h (q + 1) k) * 2 ^ (B + β)

/-- adding a final move to the `ℕ`-game only makes it harder for Duplicator -/
theorem ar_AM_snoc (W : Wd) (h : ℕ) {k : ℕ} (x y : Fin k → ℕ) (z w : ℕ)
    (H : AM W h (Fin.snoc (α := fun _ => ℕ) x z) (Fin.snoc (α := fun _ => ℕ) y w)) : AM W h x y := by
  have key : ∀ (c : Fin k → ℕ) (x : Fin k → ℕ) (z : ℕ),
      lin (Fin.snoc (α := fun _ => ℕ) c 0) (Fin.snoc (α := fun _ => ℕ) x z) = lin c x := by
    intro c x z
    simp [lin, Fin.sum_univ_castSucc]
  have hb : ∀ c : Fin k → ℕ, (∀ i, c i ≤ h) → ∀ i, (Fin.snoc (α := fun _ => ℕ) c 0) i ≤ h := by
    intro c hc i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simpa using hc j
  refine ⟨fun c d hc hd => ?_, fun c hc => ?_, fun c hc => ?_, fun c d hc hd => ?_⟩
  · have := H.eq _ _ (hb c hc) (hb d hd); rwa [key, key, key, key] at this
  · have := H.s _ (hb c hc); rwa [key, key] at this
  · have := H.p _ (hb c hc); rwa [key, key] at this
  · have := H.e _ _ (hb c hc) (hb d hd); rwa [key, key, key, key] at this

theorem ar_PM_append (W : Wd) (h : ℕ) (a : Mv) :
    ∀ (p : List Mv) {k : ℕ} (x y : Fin k → ℕ), PM W h (p ++ [a]) x y → PM W h p x y
  | [], k, x, y, H => by
    cases a with
    | ex => obtain ⟨w, hw⟩ := H 0; exact ar_AM_snoc W h x y 0 w hw
    | al => obtain ⟨z, hz⟩ := H 0; exact ar_AM_snoc W h x y z 0 hz
    | bo => obtain ⟨w, hw⟩ := H.1 0; exact ar_AM_snoc W h x y 0 w hw
  | .ex :: p, k, x, y, H => fun z => by
    obtain ⟨w, hw⟩ := H z; exact ⟨w, ar_PM_append W h a p _ _ hw⟩
  | .al :: p, k, x, y, H => fun w => by
    obtain ⟨z, hz⟩ := H w; exact ⟨z, ar_PM_append W h a p _ _ hz⟩
  | .bo :: p, k, x, y, H => by
    refine ⟨fun z => ?_, fun w => ?_⟩
    · obtain ⟨w, hw⟩ := H.1 z; exact ⟨w, ar_PM_append W h a p _ _ hw⟩
    · obtain ⟨z, hz⟩ := H.2 w; exact ⟨z, ar_PM_append W h a p _ _ hz⟩

/-- residues of powers of two: positions matched by `Bs` (same residue mod `R!`, same truncation at
`G ≥ R`) give the same residue of `2 ^ i` mod `R` -/
theorem ar_pow_modEq (R G i j : ℕ) (hR : 1 ≤ R) (hG : R ≤ G) (hm : i ≡ j [MOD R.factorial])
    (hmin : min i G = min j G) : 2 ^ i ≡ 2 ^ j [MOD R] := by
  wlog hij : i ≤ j generalizing i j
  · exact (this j i hm.symm hmin.symm (by omega)).symm
  by_cases hiG : i < G
  · have : i = j := by omega
    subst this
    exact Nat.ModEq.refl _
  obtain ⟨a, b, hb2, hRab⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : R ≠ 0) 2 (by norm_num)
  have hb0 : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hRab; omega)
  have h1 : 2 ^ a ≤ R := by rw [hRab]; exact Nat.le_mul_of_pos_right _ hb0
  have h2 : ∀ n : ℕ, n < 2 ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; omega
  have ha : a ≤ i := by have := h2 a; omega
  have hcb : Nat.Coprime 2 b := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hb2
  have hcop : Nat.Coprime (2 ^ a) b := Nat.Coprime.pow_left a hcb
  rw [hRab, ← Nat.modEq_and_modEq_iff_modEq_mul hcop]
  constructor
  · have e1 : 2 ^ i ≡ 0 [MOD 2 ^ a] := Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 2 ha)
    have e2 : 2 ^ j ≡ 0 [MOD 2 ^ a] := Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 2 (by omega))
    exact e1.trans e2.symm
  · have hbR : b ≤ R := by rw [hRab]; exact Nat.le_mul_of_pos_left _ (by positivity)
    have htp : 0 < Nat.totient b :=
      Nat.pos_of_ne_zero (fun h0 => by rw [Nat.totient_eq_zero] at h0; omega)
    have htot : Nat.totient b ∣ R.factorial :=
      Nat.dvd_factorial htp (le_trans (Nat.totient_le b) hbR)
    obtain ⟨t, ht⟩ : Nat.totient b ∣ j - i := htot.trans ((Nat.modEq_iff_dvd' hij).mp hm)
    have he : 2 ^ Nat.totient b ≡ 1 [MOD b] := Nat.ModEq.pow_totient hcb
    have hj : 2 ^ j = 2 ^ i * (2 ^ Nat.totient b) ^ t := by
      rw [← pow_mul, ← pow_add, ← ht]; congr 1; omega
    rw [hj]
    calc 2 ^ i ≡ 2 ^ i * 1 ^ t [MOD b] := by rw [one_pow, mul_one]
    _ ≡ 2 ^ i * (2 ^ Nat.totient b) ^ t [MOD b] := Nat.ModEq.mul_left _ (Nat.ModEq.pow _ he.symm)

/-- top part of a number: `u = a * 2 ^ s + r` with `a < 2 ^ L` and `2 ^ (L - 1) * r ≤ u` -/
theorem ar_top (u L : ℕ) (hL : 1 ≤ L) :
    ∃ s a : ℕ, a < 2 ^ L ∧ a * 2 ^ s ≤ u ∧ 2 ^ (L - 1) * (u - a * 2 ^ s) ≤ u := by
  by_cases hu : u < 2 ^ L
  · exact ⟨0, u, hu, by simp, by simp⟩
  have h2L : 0 < 2 ^ L := by positivity
  have hu0 : u ≠ 0 := by omega
  have hb1 : 2 ^ Nat.log 2 u ≤ u := Nat.pow_log_le_self 2 hu0
  have hb2 : u < 2 ^ (Nat.log 2 u + 1) := Nat.lt_pow_succ_log_self (by norm_num) u
  have hLb : L ≤ Nat.log 2 u := by
    by_contra hc
    have : 2 ^ (Nat.log 2 u + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine ⟨Nat.log 2 u + 1 - L, u / 2 ^ (Nat.log 2 u + 1 - L), ?_, Nat.div_mul_le_self u _, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add,
      show L + (Nat.log 2 u + 1 - L) = Nat.log 2 u + 1 by omega]
    exact hb2
  · have hr : u - u / 2 ^ (Nat.log 2 u + 1 - L) * 2 ^ (Nat.log 2 u + 1 - L) =
        u % 2 ^ (Nat.log 2 u + 1 - L) := by
      have := Nat.div_add_mod' u (2 ^ (Nat.log 2 u + 1 - L))
      omega
    rw [hr]
    have hm : u % 2 ^ (Nat.log 2 u + 1 - L) < 2 ^ (Nat.log 2 u + 1 - L) := Nat.mod_lt _ (by positivity)
    calc 2 ^ (L - 1) * (u % 2 ^ (Nat.log 2 u + 1 - L))
        ≤ 2 ^ (L - 1) * 2 ^ (Nat.log 2 u + 1 - L) := Nat.mul_le_mul_left _ hm.le
      _ = 2 ^ Nat.log 2 u := by rw [← pow_add]; congr 1; omega
      _ ≤ u := hb1

theorem ar_dom (d N Wr : ℤ) (hWr : 0 ≤ Wr) (h : Wr + |d| < |N|) :
    Int.sign (d + N) = Int.sign N ∧ Wr < |d + N| := by
  have h1 := neg_abs_le d
  have h2 := le_abs_self d
  rcases lt_trichotomy N 0 with hN | hN | hN
  · rw [abs_of_neg hN] at h
    have : d + N < 0 := by linarith
    rw [Int.sign_eq_neg_one_of_neg this, Int.sign_eq_neg_one_of_neg hN, abs_of_neg this]
    exact ⟨rfl, by linarith⟩
  · subst hN
    rw [abs_zero] at h
    linarith [abs_nonneg d]
  · rw [abs_of_pos hN] at h
    have : 0 < d + N := by linarith
    rw [Int.sign_eq_one_of_pos this, Int.sign_eq_one_of_pos hN, abs_of_pos this]
    exact ⟨rfl, by linarith⟩

/-- sign from order (Horner from the top, by induction removing the lowest position): positions with equal
truncated gaps, total weight below `2 ^ G`; value relative to an anchor below all positions -/
theorem ar_order (G : ℕ) (hG : 1 ≤ G) (v v' : ℕ → ℕ) (d : ℕ → ℤ)
    (hg : ∀ i j, min (v j - v i) G = min (v' j - v' i) G) (s : Finset ℕ) :
    ∀ a, (∀ j ∈ s, v a ≤ v j) → ∀ Wr : ℤ, 0 ≤ Wr → Wr + ∑ j ∈ s, |d j| < 2 ^ G →
      (∑ j ∈ s, d j * 2 ^ (v j - v a) = ∑ j ∈ s, d j * 2 ^ (v' j - v' a)) ∨
      (Int.sign (∑ j ∈ s, d j * 2 ^ (v j - v a)) = Int.sign (∑ j ∈ s, d j * 2 ^ (v' j - v' a)) ∧
        Wr < |∑ j ∈ s, d j * 2 ^ (v j - v a)| ∧ Wr < |∑ j ∈ s, d j * 2 ^ (v' j - v' a)|) := by
  induction s using Finset.induction_on_min_value (f := v)
  next => intro a _ Wr _ _; left; simp
  next a0 s ha0 hmin ih =>
    intro a ha Wr hWr hW
    have hga : v a ≤ v a0 := ha a0 (Finset.mem_insert_self a0 s)
    have hp : ∀ i j, v i ≤ v j → v' i ≤ v' j := by
      intro i j hij
      have := hg j i
      omega
    have hsplit : ∀ (u : ℕ → ℕ), u a ≤ u a0 → (∀ j ∈ s, u a0 ≤ u j) →
        ∑ j ∈ insert a0 s, d j * 2 ^ (u j - u a) =
          2 ^ (u a0 - u a) * (d a0 + ∑ j ∈ s, d j * 2 ^ (u j - u a0)) := by
      intro u h1 h2
      rw [Finset.sum_insert ha0, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro j hj
        rw [show u j - u a = (u j - u a0) + (u a0 - u a) by have := h2 j hj; omega, pow_add]
        ring
    have hcases := ih a0 hmin (Wr + |d a0|) (by have := abs_nonneg (d a0); linarith)
      (by rw [Finset.sum_insert ha0] at hW; linarith)
    rw [hsplit v hga hmin, hsplit v' (hp a a0 hga) (fun j hj => hp a0 j (hmin j hj))]
    have hM : (d a0 + ∑ j ∈ s, d j * 2 ^ (v j - v a0) = d a0 + ∑ j ∈ s, d j * 2 ^ (v' j - v' a0)) ∨
        (Int.sign (d a0 + ∑ j ∈ s, d j * 2 ^ (v j - v a0)) =
          Int.sign (d a0 + ∑ j ∈ s, d j * 2 ^ (v' j - v' a0)) ∧
          Wr < |d a0 + ∑ j ∈ s, d j * 2 ^ (v j - v a0)| ∧
          Wr < |d a0 + ∑ j ∈ s, d j * 2 ^ (v' j - v' a0)|) := by
      rcases hcases with e | ⟨e1, e2, e3⟩
      · left; rw [e]
      · right
        obtain ⟨f1, f2⟩ := ar_dom (d a0) _ Wr hWr e2
        obtain ⟨g1, g2⟩ := ar_dom (d a0) _ Wr hWr e3
        exact ⟨by rw [f1, g1, e1], f2, g2⟩
    have hWG : Wr < 2 ^ G := by
      have : 0 ≤ ∑ j ∈ insert a0 s, |d j| := Finset.sum_nonneg (fun j _ => abs_nonneg (d j))
      linarith
    have hgap := hg a a0
    have hpos : ∀ g : ℕ, (0:ℤ) < 2 ^ g := fun g => by positivity
    have hsg : ∀ (g : ℕ) (M : ℤ), Int.sign (2 ^ g * M) = Int.sign M := by
      intro g M; rw [Int.sign_mul, Int.sign_eq_one_of_pos (hpos g), one_mul]
    have habs : ∀ (g : ℕ) (M : ℤ), |M| ≤ |2 ^ g * M| := by
      intro g M
      rw [abs_mul, abs_of_pos (hpos g)]
      have h1 : (1:ℤ) ≤ 2 ^ g := one_le_pow₀ (by norm_num)
      nlinarith [abs_nonneg M]
    by_cases hlt : v a0 - v a < G
    · have hgg : v' a0 - v' a = v a0 - v a := by omega
      rw [hgg]
      rcases hM with e | ⟨e1, e2, e3⟩
      · left; rw [e]
      · right
        exact ⟨by rw [hsg, hsg, e1], lt_of_lt_of_le e2 (habs _ _), lt_of_lt_of_le e3 (habs _ _)⟩
    · have hge : G ≤ v' a0 - v' a := by omega
      rcases hM with e | ⟨e1, e2, e3⟩
      · rw [← e]
        by_cases hM0 : d a0 + ∑ j ∈ s, d j * 2 ^ (v j - v a0) = 0
        · left; simp [hM0]
        · right
          have h1 : 1 ≤ |d a0 + ∑ j ∈ s, d j * 2 ^ (v j - v a0)| := Int.one_le_abs hM0
          have hbig : ∀ g : ℕ, G ≤ g → Wr < |2 ^ g * (d a0 + ∑ j ∈ s, d j * 2 ^ (v j - v a0))| := by
            intro g hg'
            rw [abs_mul, abs_of_pos (hpos g)]
            have : (2:ℤ) ^ G ≤ 2 ^ g := pow_le_pow_right₀ (by norm_num) hg'
            nlinarith
          exact ⟨by rw [hsg, hsg], hbig _ (by omega), hbig _ hge⟩
      · right
        exact ⟨by rw [hsg, hsg, e1], lt_of_lt_of_le e2 (habs _ _), lt_of_lt_of_le e3 (habs _ _)⟩

/-- the sign comparison in the extension step: `k0 u - k (δ - ρ)` has the sign of `u` -/
theorem ar_core (u δ ρ k k0 H R P : ℤ) (hk0 : 1 ≤ k0) (hk0H : k0 ≤ H) (hk : |k| ≤ H) (hρ0 : 0 ≤ ρ)
    (hρ : ρ < k0 * R) (hR : 0 ≤ R) (hP : H * (1 + H * R) < P) (hδ : δ ≠ 0) (hu : P * |δ| ≤ |u|) :
    Int.sign (k0 * u - k * (δ - ρ)) = Int.sign u := by
  have h1 : |δ - ρ| ≤ |δ| + k0 * R :=
    abs_le.mpr ⟨by linarith [neg_abs_le δ], by linarith [le_abs_self δ]⟩
  have hδ1 : 1 ≤ |δ| := Int.one_le_abs hδ
  have hH : 0 ≤ H := le_trans (abs_nonneg k) hk
  have h2 : |k * (δ - ρ)| ≤ H * (|δ| + k0 * R) := by
    rw [abs_mul]; exact mul_le_mul hk h1 (abs_nonneg _) hH
  have e1 : k0 * R ≤ H * R := mul_le_mul_of_nonneg_right hk0H hR
  have e2 : H * R ≤ H * R * |δ| := le_mul_of_one_le_right (mul_nonneg hH hR) hδ1
  have e3 : H * (k0 * R) ≤ H * (H * R * |δ|) := mul_le_mul_of_nonneg_left (e1.trans e2) hH
  have h3 : H * (|δ| + k0 * R) ≤ H * (1 + H * R) * |δ| := by nlinarith [e3]
  have h4 : H * (1 + H * R) * |δ| < P * |δ| := mul_lt_mul_of_pos_right hP (by linarith)
  have h5 : |u| ≤ |k0 * u| := by
    rw [abs_mul, abs_of_pos (by linarith : (0:ℤ) < k0)]; nlinarith [abs_nonneg u]
  have hlt : 0 + |-(k * (δ - ρ))| < |k0 * u| := by rw [abs_neg]; linarith
  obtain ⟨hs, -⟩ := ar_dom (-(k * (δ - ρ))) (k0 * u) 0 le_rfl hlt
  rw [sub_eq_neg_add, hs, Int.sign_mul, Int.sign_eq_one_of_pos (by linarith : (0:ℤ) < k0), one_mul]

/-- two top bits rule out powers of two -/
theorem ar_not_pow (V a b : ℕ) (h1 : 2 ^ a + 2 ^ b ≤ V) (h2 : V < 2 * 2 ^ a) : ¬ SN V := by
  rintro ⟨c, rfl⟩
  have hb : 0 < 2 ^ b := by positivity
  have l1 : 2 ^ a < 2 ^ c := by omega
  have l2 : 2 ^ c < 2 ^ (a + 1) := by rw [pow_succ]; omega
  have := (Nat.pow_lt_pow_iff_right (by norm_num)).mp l1
  have := (Nat.pow_lt_pow_iff_right (by norm_num)).mp l2
  omega

/-- top two bits of a positive number -/
theorem ar_bits (V : ℕ) (hV : 0 < V) : ∃ a b, 2 ^ a ≤ V ∧ V < 2 * 2 ^ a ∧
    (V = 2 ^ a ∨ (b < a ∧ 2 ^ a + 2 ^ b ≤ V)) := by
  have hle : 2 ^ Nat.log 2 V ≤ V := Nat.pow_log_le_self 2 hV.ne'
  have hlt : V < 2 ^ (Nat.log 2 V + 1) := Nat.lt_pow_succ_log_self (by norm_num) V
  rw [pow_succ] at hlt
  refine ⟨Nat.log 2 V, Nat.log 2 (V - 2 ^ Nat.log 2 V), hle, by omega, ?_⟩
  by_cases hp : V = 2 ^ Nat.log 2 V
  · exact Or.inl hp
  · right
    have hr : V - 2 ^ Nat.log 2 V ≠ 0 := by omega
    have h3 := Nat.pow_log_le_self 2 hr
    refine ⟨?_, by omega⟩
    have h4 : 2 ^ Nat.log 2 (V - 2 ^ Nat.log 2 V) < 2 ^ Nat.log 2 V := by omega
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h4

/-- a nonempty set of integers has an element of least absolute value (choice of `δ`) -/
theorem ar_min (S : ℤ → Prop) (hS : ∃ x, S x) : ∃ x, S x ∧ ∀ y, S y → x.natAbs ≤ y.natAbs := by
  classical
  have hex : ∃ n : ℕ, ∃ x, S x ∧ x.natAbs = n := by
    obtain ⟨x, hx⟩ := hS; exact ⟨_, x, hx, rfl⟩
  obtain ⟨x, hx, hxn⟩ := Nat.find_spec hex
  refine ⟨x, hx, fun y hy => ?_⟩
  rw [hxn]; exact Nat.find_min' hex ⟨y, hy, rfl⟩

/-! ## Invariant and skeleton -/

/-- position at a mark (default `0`) -/
def ar_pos (X : Mk) (j : ℕ) : ℕ := (X j).getD 0

/-- the invariant: for all final marks extending `X`, `Y` and matched by `Bs`, residues agree mod `R` and every
form with coefficients at most `H` on the numbers and total weight at most `H` on marks has the same sign -/
def ar_S (W : Wd) (G m H R : ℕ) {k : ℕ} (x y : Fin k → ℕ) (X Y : Mk) : Prop :=
  ∀ (e : ℕ) (X' Y' : Mk), (∀ a, X' (a + e) = X a) → (∀ a, Y' (a + e) = Y a) → Bs G m W X' W Y' →
    (∀ i, x i ≡ y i [MOD R]) ∧
    ∀ (c : Fin k → ℤ) (s : Finset ℕ) (d : ℕ → ℤ), (∀ i, |c i| ≤ (H : ℤ)) → ∑ j ∈ s, |d j| ≤ (H : ℤ) →
      (∀ j ∈ s, X' j ≠ none) →
      Int.sign (∑ i, c i * (x i : ℤ) + ∑ j ∈ s, d j * 2 ^ ar_pos X' j) =
        Int.sign (∑ i, c i * (y i : ℤ) + ∑ j ∈ s, d j * 2 ^ ar_pos Y' j)

/-- top bits of `V` are marked in `X` -/
def ar_TB (X : Mk) (V : ℕ) : Prop :=
  V = 0 ∨ ∃ a b ja jb, X ja = some a ∧ X jb = some b ∧ 2 ^ a ≤ V ∧ V < 2 * 2 ^ a ∧
    (V = 2 ^ a ∨ (b < a ∧ 2 ^ a + 2 ^ b ≤ V))

/-- top bits of every value of the numbers are marked on one side -/
def ar_TM (h : ℕ) {k : ℕ} (x y : Fin k → ℕ) (X Y : Mk) : Prop :=
  ∀ c : Fin k → ℕ, (∀ i, c i ≤ h) → ar_TB X (lin c x) ∨ ar_TB Y (lin c y)

theorem ar_TM_symm (h : ℕ) {k : ℕ} (x y : Fin k → ℕ) (X Y : Mk) (hT : ar_TM h x y X Y) :
    ar_TM h y x Y X := fun c hc => (hT c hc).symm

end MO

namespace MO

theorem ar_ext_succ (Q : ℕ) (s : Fin (Q + 1) → Option ℕ) (X : Mk) :
    ar_ext (Q + 1) s X = ar_ext Q (fun a => s a.castSucc) (push (s (Fin.last Q)) X) := by
  funext a
  unfold ar_ext
  by_cases h1 : a < Q
  · rw [dif_pos (show a < Q + 1 by omega), dif_pos h1]
    rfl
  · by_cases h2 : a = Q
    · subst h2
      rw [dif_pos (Nat.lt_succ_self a), dif_neg h1, Nat.sub_self]
      rfl
    · rw [dif_neg (show ¬ a < Q + 1 by omega), dif_neg h1,
        show a - Q = (a - (Q + 1)) + 1 by omega]
      rfl

theorem ar_ext_zero (s : Fin 0 → Option ℕ) (X : Mk) : ar_ext 0 s X = X := by
  funext a
  unfold ar_ext
  rw [dif_neg (Nat.not_lt_zero a), Nat.sub_zero]

theorem ar_Bs_symm (G m : ℕ) (W : Wd) (X Y : Mk) (hB : Bs G m W X W Y) : Bs G m W Y W X where
  inf := rfl
  len := fun _ => ⟨Nat.ModEq.refl _, rfl⟩
  none := fun a => (hB.none a).symm
  one := fun a i j h1 h2 => by
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hB.one a j i h2 h1
    exact ⟨c2, c1, c3.symm, c4.symm, fun h => (c5 h).symm, c6.symm, c7.symm⟩
  two := fun a b i i' j j' h1 h2 h3 h4 => by
    obtain ⟨c1, c2⟩ := hB.two a b j j' i i' h3 h4 h1 h2
    exact ⟨c1.symm, c2.symm⟩

theorem ar_S_symm (W : Wd) (G m H R : ℕ) {k : ℕ} (x y : Fin k → ℕ) (X Y : Mk)
    (hS : ar_S W G m H R x y X Y) : ar_S W G m H R y x Y X := by
  intro e X' Y' hX hY hB
  obtain ⟨h1, h2⟩ := hS e Y' X' hY hX (ar_Bs_symm G m W X' Y' hB)
  refine ⟨fun i => (h1 i).symm, fun c s d hc hd hn => ?_⟩
  exact (h2 c s d hc hd (fun j hj h => hn j hj ((hB.none j).2 h))).symm

end MO


namespace MO
/-- step (i.a): the minimal form `δ`; every form `u` with a `z` coefficient has `2 ^ (L - 1) |δ| ≤ |u|` -/
theorem ar_choice (H L : ℕ) (hH : 1 ≤ H) (hL : 1 ≤ L) {k : ℕ} (x : Fin k → ℕ) (z : ℕ) :
    ∃ (k0 : ℕ) (t : Fin k → ℤ) (F : Finset ℕ) (π : ℕ → ℕ) (e : ℕ → ℤ),
      1 ≤ k0 ∧ k0 ≤ H ∧ (∀ i, |t i| ≤ (H : ℤ)) ∧ F.card ≤ H + 1 ∧ ∑ j ∈ F, |e j| ≤ (H : ℤ) + 2 ^ L ∧
      ∀ (κ : ℤ) (c : Fin k → ℤ) (s : Finset ℕ) (d : ℕ → ℤ) (v : ℕ → ℕ), 1 ≤ |κ| → |κ| ≤ (H : ℤ) →
        (∀ i, |c i| ≤ (H : ℤ)) → ∑ j ∈ s, |d j| ≤ (H : ℤ) →
        2 ^ (L - 1) * |(k0 : ℤ) * z + ∑ i, t i * (x i : ℤ) + ∑ j ∈ F, e j * 2 ^ π j| ≤
          |κ * z + ∑ i, c i * (x i : ℤ) + ∑ j ∈ s, d j * 2 ^ v j| := by
  classical
  let Cls : ℤ → Prop := fun δ => ∃ (k0 : ℕ) (t : Fin k → ℤ) (F : Finset ℕ) (π : ℕ → ℕ) (e : ℕ → ℤ),
    1 ≤ k0 ∧ k0 ≤ H ∧ (∀ i, |t i| ≤ (H : ℤ)) ∧ F.card ≤ H + 1 ∧ ∑ j ∈ F, |e j| ≤ (H : ℤ) + 2 ^ L ∧
    δ = (k0 : ℤ) * z + ∑ i, t i * (x i : ℤ) + ∑ j ∈ F, e j * 2 ^ π j
  have hne : ∃ δ, Cls δ :=
    ⟨_, 1, 0, ∅, id, 0, le_rfl, hH, by simp, by simp, by simp; positivity, rfl⟩
  obtain ⟨δ, ⟨k0, t, F, π, e, h1, h2, h3, h4, h5, hδ⟩, hmin⟩ := ar_min Cls hne
  refine ⟨k0, t, F, π, e, h1, h2, h3, h4, h5, ?_⟩
  rw [← hδ]
  intro κ c s d v hκ1 hκH hc hd
  obtain ⟨σ, a, ha, hle, hr⟩ := ar_top (κ * z + ∑ i, c i * (x i : ℤ) + ∑ j ∈ s, d j * 2 ^ v j).natAbs L hL
  set u := κ * z + ∑ i, c i * (x i : ℤ) + ∑ j ∈ s, d j * 2 ^ v j with hu
  set sg : ℤ := if 0 ≤ u then 1 else -1 with hsg
  set ε : ℤ := if 0 ≤ κ then 1 else -1 with hε
  have hε1 : |ε| = 1 := by rw [hε]; split_ifs <;> simp
  have hεκ : ε * κ = (κ.natAbs : ℤ) := by
    rw [hε, Int.natCast_natAbs]; split_ifs with h0
    · rw [abs_of_nonneg h0]; ring
    · rw [abs_of_neg (by omega)]; ring
  have hua : (a : ℤ) * 2 ^ σ ≤ |u| := by
    rw [← Int.natCast_natAbs]; exact_mod_cast hle
  have habs' : |u - sg * a * 2 ^ σ| = |u| - a * 2 ^ σ := by
    rw [hsg]; split_ifs with h0
    · rw [abs_of_nonneg h0] at hua ⊢; rw [abs_of_nonneg (by linarith)]; ring
    · push Not at h0
      rw [abs_of_neg h0] at hua ⊢; rw [abs_of_nonpos (by linarith)]; ring
  set F' : Finset ℕ := insert 0 ((s.filter (fun j => d j ≠ 0)).map (addRightEmbedding 1)) with hF'
  let π' : ℕ → ℕ := fun j => if j = 0 then σ else v (j - 1)
  let e' : ℕ → ℤ := fun j => if j = 0 then -(ε * sg * a) else ε * d (j - 1)
  have h0F : (0 : ℕ) ∉ (s.filter (fun j => d j ≠ 0)).map (addRightEmbedding 1) := by simp
  have hsum : ∑ j ∈ F', e' j * 2 ^ π' j = -(ε * sg * a) * 2 ^ σ + ε * ∑ j ∈ s, d j * 2 ^ v j := by
    rw [hF', Finset.sum_insert h0F, Finset.sum_map]
    congr 1
    rw [Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    simp only [e', π', addRightEmbedding_apply, Nat.add_sub_cancel, Nat.succ_ne_zero, if_false]
    split_ifs with hdj
    · ring
    · push Not at hdj; rw [hdj]; ring
  have hfilt : ∑ j ∈ s.filter (fun j => d j ≠ 0), |d j| ≤ ∑ j ∈ s, |d j| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ => abs_nonneg _)
  have hcard : ((s.filter (fun j => d j ≠ 0)).card : ℤ) ≤ ∑ j ∈ s.filter (fun j => d j ≠ 0), |d j| := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro j hj
    have := (Finset.mem_filter.mp hj).2
    have : 1 ≤ |d j| := Int.one_le_abs this
    simpa using this
  have hC : Cls (ε * (u - sg * a * 2 ^ σ)) := by
    refine ⟨κ.natAbs, fun i => ε * c i, F', π', e', (by have h := Int.natCast_natAbs κ; omega),
      (by have h := Int.natCast_natAbs κ; omega), ?_, ?_, ?_, ?_⟩
    · intro i; rw [abs_mul, hε1, one_mul]; exact hc i
    · have := Finset.card_insert_le 0 ((s.filter (fun j => d j ≠ 0)).map (addRightEmbedding 1))
      rw [Finset.card_map] at this
      have : ((s.filter (fun j => d j ≠ 0)).card : ℤ) ≤ H := by linarith
      rw [hF']
      omega
    · rw [hF', Finset.sum_insert h0F, Finset.sum_map]
      have e0 : |e' 0| ≤ 2 ^ L := by
        simp only [e', if_pos rfl, abs_neg, abs_mul, hε1, one_mul]
        have : |sg| = 1 := by rw [hsg]; split_ifs <;> simp
        rw [this, one_mul, abs_of_nonneg (by positivity)]
        exact_mod_cast ha.le
      have e1 : ∑ j ∈ s.filter (fun j => d j ≠ 0), |e' ((addRightEmbedding 1) j)| =
          ∑ j ∈ s.filter (fun j => d j ≠ 0), |d j| := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [e', addRightEmbedding_apply, Nat.add_sub_cancel, Nat.succ_ne_zero, if_false, abs_mul,
          hε1, one_mul]
      rw [e1]
      linarith
    · have : (κ.natAbs : ℤ) = ε * κ := hεκ.symm
      rw [hsum, this]
      have hs2 : ∑ i, ε * c i * (x i : ℤ) = ε * ∑ i, c i * (x i : ℤ) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      beta_reduce
      rw [hs2, hu]; ring
  have hm := hmin _ hC
  have hm' : |δ| ≤ |u| - a * 2 ^ σ := by
    rw [← habs']
    have hh : |ε * (u - sg * a * 2 ^ σ)| = |u - sg * a * 2 ^ σ| := by rw [abs_mul, hε1, one_mul]
    rw [← hh, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
    exact_mod_cast hm
  have hr' : (2 : ℤ) ^ (L - 1) * (|u| - a * 2 ^ σ) ≤ |u| := by
    have : ((u.natAbs - a * 2 ^ σ : ℕ) : ℤ) = |u| - a * 2 ^ σ := by
      rw [Nat.cast_sub hle, ← Int.natCast_natAbs]; push_cast; ring
    rw [← this, ← Int.natCast_natAbs]
    exact_mod_cast hr
  have hp : (0 : ℤ) ≤ 2 ^ (L - 1) := by positivity
  calc (2 : ℤ) ^ (L - 1) * |δ|
      ≤ 2 ^ (L - 1) * (|u| - a * 2 ^ σ) := mul_le_mul_of_nonneg_left hm' hp
    _ ≤ |u| := hr'

/-- step (i.b): the sign comparison for one form with a `z` coefficient `κ`; `ρ = δ mod k0 R`,
the right side is exact (`δ' = ρ`) -/
theorem ar_signstep (u u' δ ρ κ k0 H R : ℤ) (L : ℕ) (hk0 : 1 ≤ k0) (hk0H : k0 ≤ H) (hκ : |κ| ≤ H)
    (hρ0 : 0 ≤ ρ) (hρ : ρ < k0 * R) (hR : 0 ≤ R) (hδρ : δ = 0 → ρ = 0)
    (hP : H * (1 + H * R) < 2 ^ (L - 1)) (hu : 2 ^ (L - 1) * |δ| ≤ |u|)
    (hF : Int.sign (k0 * u - κ * (δ - ρ)) = Int.sign (k0 * u')) : Int.sign u = Int.sign u' := by
  have hs : ∀ v : ℤ, Int.sign (k0 * v) = Int.sign v := by
    intro v; rw [Int.sign_mul, Int.sign_eq_one_of_pos (by linarith), one_mul]
  rw [hs] at hF
  by_cases hδ : δ = 0
  · rw [hδ, hδρ hδ, sub_zero, mul_zero, sub_zero, hs] at hF
    exact hF
  · rw [← ar_core u δ ρ κ k0 H R (2 ^ (L - 1)) hk0 hk0H hκ hρ0 hρ hR hP hδ hu]
    exact hF

/-- step (i.c): Duplicator's number `w = (ρ - t·y - Σ e 2^s') / k0` is integral and `w ≡ z mod R` -/
theorem ar_wdiv (k0 R z X Y P P' : ℤ) (hk0 : 0 < k0) (hX : X ≡ Y [ZMOD k0 * R])
    (hP : P ≡ P' [ZMOD k0 * R]) :
    k0 ∣ (k0 * z + X + P) % (k0 * R) - Y - P' ∧
      ((k0 * z + X + P) % (k0 * R) - Y - P') / k0 ≡ z [ZMOD R] := by
  have hρ : (k0 * z + X + P) % (k0 * R) ≡ k0 * z + X + P [ZMOD k0 * R] := Int.mod_modEq _ _
  have h1 : (k0 * z + X + P) % (k0 * R) - Y - P' ≡ k0 * z + X + P - X - P [ZMOD k0 * R] :=
    (hρ.sub hX.symm).sub hP.symm
  have e : k0 * z + X + P - X - P = k0 * z := by ring
  rw [e] at h1
  obtain ⟨q, hq⟩ := h1.symm.dvd
  have heq : (k0 * z + X + P) % (k0 * R) - Y - P' = k0 * (z + R * q) := by
    rw [mul_add, ← mul_assoc]; linarith
  refine ⟨⟨z + R * q, heq⟩, ?_⟩
  rw [heq, mul_div_cancel_left₀ _ hk0.ne']
  exact Int.modEq_iff_dvd.mpr ⟨-q, by ring⟩

/-- final marks of the new state extend the old marks -/
theorem ar_ext_extend (Q : ℕ) (s : Fin Q → Option ℕ) (X X' : Mk) (e : ℕ)
    (hX : ∀ a, X' (a + e) = ar_ext Q s X a) : ∀ a, X' (a + (e + Q)) = X a := by
  intro a
  rw [show a + (e + Q) = (a + Q) + e by omega, hX]
  simp only [ar_ext]
  rw [dif_neg (by omega), Nat.add_sub_cancel]

/-- a form over `snoc x z` splits into the `z` coefficient and a form over `x` -/
theorem ar_sum_snoc {k : ℕ} (c : Fin (k + 1) → ℤ) (x : Fin k → ℕ) (z : ℕ) :
    ∑ i, c i * ((Fin.snoc (α := fun _ => ℕ) x z i : ℕ) : ℤ) =
      ∑ i : Fin k, c i.castSucc * (x i : ℤ) + c (Fin.last k) * z := by
  rw [Fin.sum_univ_castSucc]
  simp

/-- merging two mark sums into one (the same coefficients serve both sides) -/
theorem ar_union (s1 s2 : Finset ℕ) (d1 d2 : ℕ → ℤ) :
    ∃ D : ℕ → ℤ, ∑ j ∈ s1 ∪ s2, |D j| ≤ ∑ j ∈ s1, |d1 j| + ∑ j ∈ s2, |d2 j| ∧
      ∀ g : ℕ → ℤ, ∑ j ∈ s1, d1 j * g j + ∑ j ∈ s2, d2 j * g j = ∑ j ∈ s1 ∪ s2, D j * g j := by
  classical
  refine ⟨fun j => (if j ∈ s1 then d1 j else 0) + (if j ∈ s2 then d2 j else 0), ?_, ?_⟩
  · have h1 : ∀ (t : Finset ℕ) (d : ℕ → ℤ), t ⊆ s1 ∪ s2 →
        ∑ j ∈ s1 ∪ s2, |if j ∈ t then d j else 0| = ∑ j ∈ t, |d j| := by
      intro t d ht
      rw [← Finset.sum_subset ht (fun j _ hj => by simp [hj])]
      apply Finset.sum_congr rfl; intro j hj; simp [hj]
    calc ∑ j ∈ s1 ∪ s2, |(if j ∈ s1 then d1 j else 0) + (if j ∈ s2 then d2 j else 0)|
        ≤ ∑ j ∈ s1 ∪ s2, (|if j ∈ s1 then d1 j else 0| + |if j ∈ s2 then d2 j else 0|) :=
          Finset.sum_le_sum (fun j _ => abs_add_le _ _)
      _ = _ := by
          rw [Finset.sum_add_distrib, h1 s1 d1 Finset.subset_union_left,
            h1 s2 d2 Finset.subset_union_right]
  · intro g
    have h2 : ∀ (t : Finset ℕ) (d : ℕ → ℤ), t ⊆ s1 ∪ s2 →
        ∑ j ∈ s1 ∪ s2, (if j ∈ t then d j else 0) * g j = ∑ j ∈ t, d j * g j := by
      intro t d ht
      rw [← Finset.sum_subset ht (fun j _ hj => by simp [hj])]
      apply Finset.sum_congr rfl; intro j hj; simp [hj]
    simp only [add_mul]
    rw [Finset.sum_add_distrib, h2 s1 d1 Finset.subset_union_left, h2 s2 d2 Finset.subset_union_right]

/-- moving a sum over slots to a sum over mark indices -/
theorem ar_reindex (F : Finset ℕ) (ι ιi : ℕ → ℕ) (hι : ∀ f ∈ F, ιi (ι f) = f) (e : ℕ → ℤ)
    (g : ℕ → ℤ) :
    ∑ f ∈ F, e f * g (ι f) = ∑ j ∈ F.image ι, e (ιi j) * g j := by
  classical
  rw [Finset.sum_image (fun a ha b hb hab => by rw [← hι a ha, ← hι b hb, hab])]
  apply Finset.sum_congr rfl; intro f hf; rw [hι f hf]

/-- slot layout of Spoiler's block: the elements of `F` (positions `π f`, injective slots) then the set `P` -/
theorem ar_slots (Q : ℕ) (F P : Finset ℕ) (π : ℕ → ℕ) (hQ : F.card + P.card ≤ Q) :
    ∃ s : Fin Q → Option ℕ, ∃ ι ιi : ℕ → ℕ,
      (∀ f ∈ F, ιi (ι f) = f ∧ ∃ hlt : ι f < Q, s ⟨ι f, hlt⟩ = some (π f)) ∧
      ∀ p ∈ P, ∃ a : Fin Q, s a = some p := by
  classical
  refine ⟨fun a => if h : a.val < F.card then some (π (F.equivFin.symm ⟨a.val, h⟩).val)
      else if h2 : a.val - F.card < P.card then some (P.equivFin.symm ⟨a.val - F.card, h2⟩).val
      else none,
    fun f => if h : f ∈ F then (F.equivFin ⟨f, h⟩).val else 0,
    fun j => if h : j < F.card then (F.equivFin.symm ⟨j, h⟩).val else 0, ?_, ?_⟩
  · intro f hf
    have hlt : (F.equivFin ⟨f, hf⟩).val < F.card := (F.equivFin ⟨f, hf⟩).isLt
    refine ⟨?_, ⟨by simp only [dif_pos hf]; omega, ?_⟩⟩
    · simp only [dif_pos hf, dif_pos hlt, Fin.eta, Equiv.symm_apply_apply]
    · simp only [dif_pos hf, dif_pos hlt, Fin.eta, Equiv.symm_apply_apply]
  · intro p hp
    have hlt : (P.equivFin ⟨p, hp⟩).val < P.card := (P.equivFin ⟨p, hp⟩).isLt
    refine ⟨⟨F.card + (P.equivFin ⟨p, hp⟩).val, by omega⟩, ?_⟩
    have h1 : ¬ (F.card + (P.equivFin ⟨p, hp⟩).val < F.card) := by omega
    have h2 : F.card + (P.equivFin ⟨p, hp⟩).val - F.card = (P.equivFin ⟨p, hp⟩).val := by omega
    simp only [dif_neg h1, h2, dif_pos hlt, Fin.eta, Equiv.symm_apply_apply]

/-- `ar_bits` with explicit witnesses -/
theorem ar_bits' (V : ℕ) (hV : 0 < V) : 2 ^ Nat.log 2 V ≤ V ∧ V < 2 * 2 ^ Nat.log 2 V ∧
    (V = 2 ^ Nat.log 2 V ∨ (Nat.log 2 (V - 2 ^ Nat.log 2 V) < Nat.log 2 V ∧
      2 ^ Nat.log 2 V + 2 ^ Nat.log 2 (V - 2 ^ Nat.log 2 V) ≤ V)) := by
  have hle : 2 ^ Nat.log 2 V ≤ V := Nat.pow_log_le_self 2 hV.ne'
  have hlt : V < 2 ^ (Nat.log 2 V + 1) := Nat.lt_pow_succ_log_self (by norm_num) V
  rw [pow_succ] at hlt
  refine ⟨hle, by omega, ?_⟩
  by_cases hp : V = 2 ^ Nat.log 2 V
  · exact Or.inl hp
  · right
    have hr : V - 2 ^ Nat.log 2 V ≠ 0 := by omega
    have h3 := Nat.pow_log_le_self 2 hr
    refine ⟨?_, by omega⟩
    have h4 : 2 ^ Nat.log 2 (V - 2 ^ Nat.log 2 V) < 2 ^ Nat.log 2 V := by omega
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h4

/-- the positions to mark for the atoms: top two bits of every value `lin c x`, `c ≤ h` -/
theorem ar_TMset (h k : ℕ) (x : Fin k → ℕ) : ∃ P : Finset ℕ, P.card ≤ 2 * (h + 1) ^ k ∧
    ∀ X : Mk, (∀ p ∈ P, ∃ j, X j = some p) → ∀ c : Fin k → ℕ, (∀ i, c i ≤ h) → ar_TB X (lin c x) := by
  classical
  let val : (Fin k → Fin (h + 1)) → ℕ := fun c => lin (fun i => (c i : ℕ)) x
  refine ⟨Finset.univ.image (fun c => Nat.log 2 (val c)) ∪
      Finset.univ.image (fun c => Nat.log 2 (val c - 2 ^ Nat.log 2 (val c))), ?_, ?_⟩
  · calc _ ≤ (Finset.univ.image (fun c => Nat.log 2 (val c))).card +
          (Finset.univ.image (fun c => Nat.log 2 (val c - 2 ^ Nat.log 2 (val c)))).card :=
          Finset.card_union_le _ _
      _ ≤ (Finset.univ : Finset (Fin k → Fin (h + 1))).card +
          (Finset.univ : Finset (Fin k → Fin (h + 1))).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * (h + 1) ^ k := by simp [Finset.card_univ]; ring
  · intro X hX c hc
    let c' : Fin k → Fin (h + 1) := fun i => ⟨c i, by have := hc i; omega⟩
    have hv : val c' = lin c x := rfl
    by_cases h0 : lin c x = 0
    · exact Or.inl h0
    · right
      obtain ⟨ja, hja⟩ := hX (Nat.log 2 (val c')) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      obtain ⟨jb, hjb⟩ := hX (Nat.log 2 (val c' - 2 ^ Nat.log 2 (val c')))
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      rw [hv] at hja hjb
      exact ⟨_, _, ja, jb, hja, hjb, ar_bits' (lin c x) (Nat.pos_of_ne_zero h0)⟩

/-- matched marks have matching powers of two modulo `R'` -/
theorem ar_mark_mod (G m R' : ℕ) (W : Wd) (X Y : Mk) (hB : Bs G m W X W Y) (hR : 1 ≤ R') (hG : R' ≤ G)
    (hm : R'.factorial ∣ m) (j : ℕ) (hj : X j ≠ none) :
    2 ^ ar_pos X j ≡ 2 ^ ar_pos Y j [MOD R'] := by
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hj
  have hq : Y j ≠ none := fun h => hj ((hB.none j).mpr h)
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hq
  obtain ⟨-, -, hmod, hmin, -⟩ := hB.one j p q hp hq
  simp only [ar_pos, hp, hq, Option.getD_some]
  exact ar_pow_modEq R' G p q hR hG (Nat.ModEq.of_dvd hm hmod) hmin

/-- the mark of position `0` is matched with position `0` -/
theorem ar_mark_zero (G m : ℕ) (W : Wd) (X Y : Mk) (hB : Bs G m W X W Y) (hG : 1 ≤ G) (j : ℕ)
    (hj : X j = some 0) : Y j = some 0 := by
  have hq : Y j ≠ none := fun h => by
    have h' := (hB.none j).mpr h
    rw [hj] at h'
    cases h'
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hq
  obtain ⟨-, -, -, hmin, -⟩ := hB.one j 0 q hj hq
  rw [hq]
  congr 1
  omega

/-- sums over matched marks agree modulo `M ∣ R'` -/
theorem ar_sum_mod (G m R' : ℕ) (W : Wd) (X Y : Mk) (hB : Bs G m W X W Y) (hR : 1 ≤ R') (hG : R' ≤ G)
    (hm : R'.factorial ∣ m) (M : ℤ) (hM : M ∣ (R' : ℤ)) (S : Finset ℕ) (hS : ∀ j ∈ S, X j ≠ none)
    (e : ℕ → ℤ) :
    ∑ j ∈ S, e j * 2 ^ ar_pos X j ≡ ∑ j ∈ S, e j * 2 ^ ar_pos Y j [ZMOD M] := by
  apply Int.modEq_iff_dvd.mpr
  rw [← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro j hj
  have h1 := (Nat.modEq_iff_dvd.mp (ar_mark_mod G m R' W X Y hB hR hG hm j (hS j hj)))
  push_cast at h1
  rw [← mul_sub]
  exact Dvd.dvd.mul_left (hM.trans h1) _

/-- parameter arithmetic of the step -/
theorem ar_par (H R : ℕ) (hH : 1 ≤ H) (hR : 1 ≤ R) :
    H * (1 + H * R) < 2 ^ (H + H ^ 2 * R + 1 - 1) ∧
    2 * H ^ 2 ≤ 8 * H ^ 3 * R * 2 ^ (H + H ^ 2 * R + 1) ∧
    H * H + H * (H + 2 ^ (H + H ^ 2 * R + 1)) + H * (H * R) ≤ 8 * H ^ 3 * R * 2 ^ (H + H ^ 2 * R + 1) := by
  have h2 : ∀ n : ℕ, n < 2 ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; omega
  have hX : 1 ≤ 2 ^ (H + H ^ 2 * R + 1) := Nat.one_le_two_pow
  set X := 2 ^ (H + H ^ 2 * R + 1) with hXdef
  have hH3 : H ^ 2 ≤ H ^ 3 := Nat.pow_le_pow_right hH (by norm_num)
  have hH1 : H ≤ H ^ 2 := by nlinarith
  have hA : H ^ 3 ≤ H ^ 3 * R * X := by
    calc H ^ 3 = H ^ 3 * 1 * 1 := by ring
      _ ≤ H ^ 3 * R * X := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hR) hX
  have hB : H * X ≤ H ^ 3 * R * X := by
    calc H * X = H * 1 * X := by ring
      _ ≤ H ^ 3 * R * X := Nat.mul_le_mul (Nat.mul_le_mul (le_trans hH1 hH3) hR) le_rfl
  have hC : H ^ 2 * R ≤ H ^ 3 * R * X := by
    calc H ^ 2 * R = H ^ 2 * R * 1 := by ring
      _ ≤ H ^ 3 * R * X := Nat.mul_le_mul (Nat.mul_le_mul hH3 le_rfl) hX
  refine ⟨?_, ?_, ?_⟩
  · rw [show H + H ^ 2 * R + 1 - 1 = H + H ^ 2 * R by omega]
    have := h2 (H + H ^ 2 * R)
    have e : H * (1 + H * R) = H + H ^ 2 * R := by ring
    omega
  · have e : 8 * H ^ 3 * R * X = 8 * (H ^ 3 * R * X) := by ring
    nlinarith
  · have e : 8 * H ^ 3 * R * X = 8 * (H ^ 3 * R * X) := by ring
    have e2 : H * H + H * (H + X) + H * (H * R) = H ^ 2 + H ^ 2 + H * X + H ^ 2 * R := by ring
    rw [e, e2]
    nlinarith

/-- bound for Duplicator's number `w = toNat (num / k0)` -/
theorem ar_toNat_div_le (num k0 b : ℤ) (hk0 : 1 ≤ k0) (hb : 0 ≤ b) (hnum : num ≤ b) :
    ((num / k0).toNat : ℤ) ≤ b := by
  rcases le_or_gt (num / k0) 0 with h | h
  · rw [Int.toNat_of_nonpos h]; simpa using hb
  · rw [Int.toNat_of_nonneg h.le]
    have h1 : num / k0 * k0 ≤ num := Int.ediv_mul_le num (by omega)
    nlinarith

/-- (i) the extension step, Spoiler picks `z` on the left -/
theorem ar_step (W : Wd) (hW : W.inf = true) (h G m H R H' R' Q : ℕ) {k : ℕ} (x y : Fin k → ℕ)
    (X Y : Mk) (z : ℕ) (hH : 1 ≤ H) (hR : 1 ≤ R) (hR' : 1 ≤ R') (hG : R' ≤ G) (hG1 : 1 ≤ G)
    (hm : R'.factorial ∣ m)
    (hRR : H.factorial * R ∣ R') (hH' : 8 * H ^ 3 * R * 2 ^ (H + H ^ 2 * R + 1) ≤ H')
    (hQ : H + 2 + 2 * (h + 1) ^ (k + 1) ≤ Q) (hS : ar_S W G m H' R' x y X Y) :
    ∃ s : Fin Q → Option ℕ, ∀ t : Fin Q → Option ℕ, ∃ w : ℕ,
      ar_S W G m H R (Fin.snoc (α := fun _ => ℕ) x z) (Fin.snoc (α := fun _ => ℕ) y w)
        (ar_ext Q s X) (ar_ext Q t Y) ∧
      ar_TM h (Fin.snoc (α := fun _ => ℕ) x z) (Fin.snoc (α := fun _ => ℕ) y w)
        (ar_ext Q s X) (ar_ext Q t Y) ∧
      ∀ β, (∀ a n, t a = some n → n ≤ β) →
        w ≤ H * R + H * ∑ i, y i + (H + 2 ^ (H + H ^ 2 * R + 1)) * 2 ^ β := by
  classical
  obtain ⟨k0, t, F, π, e, hk01, hk0H, ht, hFc, hFe, hmin⟩ :=
    ar_choice H (H + H ^ 2 * R + 1) hH (by omega) x z
  obtain ⟨P, hPc, hPm⟩ := ar_TMset h (k + 1) (Fin.snoc (α := fun _ => ℕ) x z)
  obtain ⟨s, ι, ιi, hFs, hPs⟩ :=
    ar_slots Q F (insert 0 P) π (by have := Finset.card_insert_le 0 P; omega)
  refine ⟨s, fun tt => ?_⟩
  let ρ : ℤ := ((k0 : ℤ) * z + ∑ i, t i * (x i : ℤ) + ∑ j ∈ F, e j * 2 ^ π j) % ((k0 : ℤ) * R)
  let P' : ℤ := ∑ f ∈ F, e f * 2 ^ ar_pos (ar_ext Q tt Y) (ι f)
  let wI : ℤ := (ρ - ∑ i, t i * (y i : ℤ) - P') / k0
  refine ⟨wI.toNat, ?_, ?_, ?_⟩
  · -- the invariant for the new state: see helper-1.md (assembly plan)
    intro e' X'' Y'' hX'' hY'' hB
    have hk0pos : (0:ℤ) < k0 := by omega
    have hXo := ar_ext_extend Q s X X'' e' hX''
    have hYo := ar_ext_extend Q tt Y Y'' e' hY''
    obtain ⟨hres, hsg⟩ := hS (e' + Q) X'' Y'' hXo hYo hB
    have hsX : ∀ f ∈ F, X'' (ι f + e') = some (π f) := by
      intro f hf
      obtain ⟨_, hlt, hsl⟩ := hFs f hf
      rw [hX'']; simp only [ar_ext, dif_pos hlt]; exact hsl
    have hk0R : ((k0 : ℤ) * R) ∣ (R' : ℤ) := by
      have : k0 * R ∣ R' := dvd_trans (Nat.mul_dvd_mul_right (Nat.dvd_factorial (by omega) hk0H) R) hRR
      exact_mod_cast this
    have hxy : ∑ i, t i * (x i : ℤ) ≡ ∑ i, t i * (y i : ℤ) [ZMOD (k0 : ℤ) * R] := by
      apply Int.modEq_iff_dvd.mpr
      rw [← Finset.sum_sub_distrib]
      apply Finset.dvd_sum; intro i _
      rw [← mul_sub]
      exact Dvd.dvd.mul_left (hk0R.trans (Nat.modEq_iff_dvd.mp (hres i))) _
    have hιe : ∀ f ∈ F, (fun j => ιi (j - e')) ((fun f => ι f + e') f) = f :=
      fun f hf => by simp [(hFs f hf).1]
    have h1 : ∑ j ∈ F, e j * 2 ^ π j =
        ∑ j ∈ F.image (fun f => ι f + e'), e (ιi (j - e')) * 2 ^ ar_pos X'' j := by
      refine Eq.trans ?_ (ar_reindex F (fun f => ι f + e') (fun j => ιi (j - e')) hιe e
        (fun j => 2 ^ ar_pos X'' j))
      apply Finset.sum_congr rfl; intro f hf; simp [ar_pos, hsX f hf]
    have h2 : P' = ∑ j ∈ F.image (fun f => ι f + e'), e (ιi (j - e')) * 2 ^ ar_pos Y'' j := by
      refine Eq.trans ?_ (ar_reindex F (fun f => ι f + e') (fun j => ιi (j - e')) hιe e
        (fun j => 2 ^ ar_pos Y'' j))
      show ∑ f ∈ F, e f * 2 ^ ar_pos (ar_ext Q tt Y) (ι f) = _
      apply Finset.sum_congr rfl; intro f _; simp only [ar_pos, hY'']
    have hPP : ∑ j ∈ F, e j * 2 ^ π j ≡ P' [ZMOD (k0 : ℤ) * R] := by
      rw [h1, h2]
      exact ar_sum_mod G m R' W X'' Y'' hB hR' hG hm _ hk0R _ (by
        intro j hj; obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hj; simp [hsX f hf]) _
    obtain ⟨hdvd, hwz⟩ := ar_wdiv k0 R z _ _ _ _ hk0pos hxy hPP
    have hHH' : H ≤ H' := by
      have h3 : H ≤ H ^ 3 := Nat.le_self_pow (by norm_num) H
      have hX1 : 1 ≤ 2 ^ (H + H ^ 2 * R + 1) := Nat.one_le_two_pow
      have : H ^ 3 ≤ 8 * H ^ 3 * R * 2 ^ (H + H ^ 2 * R + 1) := by
        calc H ^ 3 = 1 * H ^ 3 * 1 * 1 := by ring
          _ ≤ 8 * H ^ 3 * R * 2 ^ (H + H ^ 2 * R + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) le_rfl) hR) hX1
      omega
    -- the transfer with the integer `wI`
    have key : ∀ (c : Fin (k + 1) → ℤ) (sm : Finset ℕ) (d : ℕ → ℤ), (∀ i, |c i| ≤ (H : ℤ)) →
        ∑ j ∈ sm, |d j| ≤ (H : ℤ) → (∀ j ∈ sm, X'' j ≠ none) →
        Int.sign (∑ i : Fin k, c i.castSucc * (x i : ℤ) + c (Fin.last k) * z +
            ∑ j ∈ sm, d j * 2 ^ ar_pos X'' j) =
          Int.sign (∑ i : Fin k, c i.castSucc * (y i : ℤ) + c (Fin.last k) * wI +
            ∑ j ∈ sm, d j * 2 ^ ar_pos Y'' j) := by
      intro c sm d hc hd hsm
      by_cases hκ : c (Fin.last k) = 0
      · rw [hκ, zero_mul, zero_mul, add_zero, add_zero]
        exact hsg (fun i => c i.castSucc) sm d (fun i => le_trans (hc _) (by exact_mod_cast hHH'))
          (le_trans hd (by exact_mod_cast hHH')) hsm
      · -- κ ≠ 0: z-free form k0 u - κ (δ - ρ) via ar_reindex/ar_union, hS, ar_signstep, hmin
        have hκ1 : 1 ≤ |c (Fin.last k)| := Int.one_le_abs hκ
        have hmu := hmin (c (Fin.last k)) (fun i => c i.castSucc) sm d (ar_pos X'') hκ1 (hc _)
          (fun i => hc _) hd
        obtain ⟨a, ha⟩ := hPs 0 (Finset.mem_insert_self _ _)
        have hXa : X'' (a.val + e') = some 0 := by
          rw [hX'']; simp only [ar_ext, dif_pos a.isLt]; exact ha
        have hYa : Y'' (a.val + e') = some 0 := ar_mark_zero G m W X'' Y'' hB hG1 _ hXa
        have hRpos : (0:ℤ) < R := by omega
        have hρ0 : 0 ≤ ρ := Int.emod_nonneg _ (mul_pos hk0pos hRpos).ne'
        have hρlt : ρ < (k0 : ℤ) * R := Int.emod_lt_of_pos _ (mul_pos hk0pos hRpos)
        have hρH : ρ ≤ (H : ℤ) * R :=
          le_trans hρlt.le (mul_le_mul_of_nonneg_right (by exact_mod_cast hk0H) hRpos.le)
        obtain ⟨p1, p2, p3⟩ := ar_par H R hH hR
        have hk0H' : (k0 : ℤ) ≤ H := by exact_mod_cast hk0H
        have hH0 : (0:ℤ) ≤ H := by positivity
        obtain ⟨D1, hD1, hg1⟩ := ar_union sm (F.image (fun f => ι f + e')) (fun j => (k0 : ℤ) * d j)
          (fun j => -c (Fin.last k) * e (ιi (j - e')))
        obtain ⟨D2, hD2, hg2⟩ := ar_union (sm ∪ F.image (fun f => ι f + e')) {a.val + e'} D1
          (fun _ => c (Fin.last k) * ρ)
        have w1 : ∑ j ∈ sm, |(k0 : ℤ) * d j| ≤ (H : ℤ) * H := by
          have : ∑ j ∈ sm, |(k0 : ℤ) * d j| = (k0 : ℤ) * ∑ j ∈ sm, |d j| := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
            rw [abs_mul, abs_of_pos hk0pos]
          rw [this]
          exact mul_le_mul hk0H' hd (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) hH0
        have w2 : ∑ j ∈ F.image (fun f => ι f + e'), |-c (Fin.last k) * e (ιi (j - e'))| ≤
            (H : ℤ) * (H + 2 ^ (H + H ^ 2 * R + 1)) := by
          have h3 : ∑ f ∈ F, |e f| = ∑ j ∈ F.image (fun f => ι f + e'), |e (ιi (j - e'))| := by
            have := ar_reindex F (fun f => ι f + e') (fun j => ιi (j - e')) hιe (fun f => |e f|)
              (fun _ => 1)
            simpa only [mul_one] using this
          have : ∑ j ∈ F.image (fun f => ι f + e'), |-c (Fin.last k) * e (ιi (j - e'))| =
              |c (Fin.last k)| * ∑ f ∈ F, |e f| := by
            rw [h3, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
            rw [abs_mul, abs_neg]
          rw [this]
          exact mul_le_mul (hc _) hFe (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) hH0
        have w3 : ∑ _j ∈ ({a.val + e'} : Finset ℕ), |c (Fin.last k) * ρ| ≤ (H : ℤ) * (H * R) := by
          rw [Finset.sum_singleton, abs_mul, abs_of_nonneg hρ0]
          exact mul_le_mul (hc _) hρH hρ0 hH0
        have hH'z : (8 * (H:ℤ) ^ 3 * R * 2 ^ (H + H ^ 2 * R + 1)) ≤ H' := by exact_mod_cast hH'
        have p2z : 2 * (H:ℤ) ^ 2 ≤ 8 * (H:ℤ) ^ 3 * R * 2 ^ (H + H ^ 2 * R + 1) := by exact_mod_cast p2
        have p3z : (H:ℤ) * H + H * (H + 2 ^ (H + H ^ 2 * R + 1)) + H * (H * R) ≤
            8 * (H:ℤ) ^ 3 * R * 2 ^ (H + H ^ 2 * R + 1) := by exact_mod_cast p3
        have lhs : ∀ (x : Fin k → ℕ) (g : ℕ → ℤ), g (a.val + e') = 1 →
            ∑ i, ((k0 : ℤ) * c i.castSucc - c (Fin.last k) * t i) * (x i : ℤ) +
              ∑ j ∈ (sm ∪ F.image (fun f => ι f + e')) ∪ {a.val + e'}, D2 j * g j =
            (k0 : ℤ) * (∑ i : Fin k, c i.castSucc * (x i : ℤ) + ∑ j ∈ sm, d j * g j) -
              c (Fin.last k) * (∑ i, t i * (x i : ℤ) +
                ∑ j ∈ F.image (fun f => ι f + e'), e (ιi (j - e')) * g j - ρ) := by
          intro x g hg
          have e1 : ∑ i, ((k0 : ℤ) * c i.castSucc - c (Fin.last k) * t i) * (x i : ℤ) =
              (k0 : ℤ) * ∑ i : Fin k, c i.castSucc * (x i : ℤ) -
                c (Fin.last k) * ∑ i, t i * (x i : ℤ) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro i _; ring
          have e2 : ∑ j ∈ sm, ((k0 : ℤ) * d j) * g j = (k0 : ℤ) * ∑ j ∈ sm, d j * g j := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
          have e3 : ∑ j ∈ F.image (fun f => ι f + e'), (-c (Fin.last k) * e (ιi (j - e'))) * g j =
              -c (Fin.last k) * ∑ j ∈ F.image (fun f => ι f + e'), e (ιi (j - e')) * g j := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
          have g1 := hg1 g
          have g2 := hg2 g
          simp only [Finset.sum_singleton, hg] at g2
          simp only [e2, e3] at g1
          rw [← g2, ← g1, e1]; ring
        have hF := hsg (fun i => (k0 : ℤ) * c i.castSucc - c (Fin.last k) * t i)
          ((sm ∪ F.image (fun f => ι f + e')) ∪ {a.val + e'}) D2 (by
            intro i
            have a1 : |(k0 : ℤ) * c i.castSucc| ≤ (H : ℤ) * H := by
              rw [abs_mul, abs_of_pos hk0pos]; exact mul_le_mul hk0H' (hc _) (abs_nonneg _) hH0
            have a2 : |c (Fin.last k) * t i| ≤ (H : ℤ) * H := by
              rw [abs_mul]; exact mul_le_mul (hc _) (ht i) (abs_nonneg _) hH0
            have b1 := abs_le.mp a1
            have b2 := abs_le.mp a2
            exact abs_le.mpr ⟨by linarith [b1.1, b2.2], by linarith [b1.2, b2.1]⟩) (by
            refine le_trans hD2 (le_trans (add_le_add (le_trans hD1 (add_le_add w1 w2)) w3) ?_)
            linarith) (by
            intro j hj
            rcases Finset.mem_union.mp hj with hj | hj
            · rcases Finset.mem_union.mp hj with hj | hj
              · exact hsm j hj
              · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hj
                simp [hsX f hf]
            · rw [Finset.mem_singleton.mp hj, hXa]; simp)
        rw [lhs x (fun j => 2 ^ ar_pos X'' j) (by simp [ar_pos, hXa]),
          lhs y (fun j => 2 ^ ar_pos Y'' j) (by simp [ar_pos, hYa]), ← h1, ← h2] at hF
        have hwI : wI * k0 = ρ - ∑ i, t i * (y i : ℤ) - P' := Int.ediv_mul_cancel hdvd
        refine ar_signstep _ _ ((k0 : ℤ) * z + ∑ i, t i * (x i : ℤ) + ∑ j ∈ F, e j * 2 ^ π j) ρ
          (c (Fin.last k)) k0 H R (H + H ^ 2 * R + 1) (by omega) hk0H' (hc _) hρ0 hρlt hRpos.le ?_
          (by exact_mod_cast p1) ?_ ?_
        · intro h0
          show (_ : ℤ) % _ = 0
          rw [h0]; exact Int.zero_emod _
        · refine le_trans hmu (le_of_eq ?_)
          congr 1; ring
        · refine Eq.trans ?_ (hF.trans ?_)
          · congr 1; ring
          · congr 1; linear_combination (-c (Fin.last k)) * hwI
    have hw0 : 0 ≤ wI := by
      have hc0 : ∀ i : Fin k, i.castSucc ≠ Fin.last k := fun i => (Fin.castSucc_lt_last i).ne
      have hk := key (fun i => if i = Fin.last k then 1 else 0) ∅ (fun _ => 0)
        (fun i => by split_ifs <;> simp <;> omega) (by simp) (by simp)
      simp only [hc0, if_false, if_true, zero_mul, Finset.sum_const_zero, zero_add, one_mul,
        add_zero] at hk
      by_contra hneg
      push Not at hneg
      rw [Int.sign_eq_neg_one_of_neg hneg] at hk
      rcases Nat.eq_zero_or_pos z with hz | hz
      · rw [hz] at hk; simp at hk
      · rw [Int.sign_eq_one_of_pos (by exact_mod_cast hz)] at hk; omega
    refine ⟨fun i => ?_, fun c sm d hc hd hsm => ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Fin.snoc_last]
        have hzw : ((z : ℕ) : ℤ) ≡ ((wI.toNat : ℕ) : ℤ) [ZMOD (R : ℤ)] := by
          rw [Int.toNat_of_nonneg hw0]; exact hwz.symm
        unfold Nat.ModEq; unfold Int.ModEq at hzw; exact_mod_cast hzw
      · simp only [Fin.snoc_castSucc]
        exact (hres i).of_dvd (dvd_trans (Dvd.intro_left _ rfl) hRR)
    · rw [ar_sum_snoc, ar_sum_snoc]
      have := key c sm d hc hd hsm
      rw [Int.toNat_of_nonneg hw0]
      exact this
  · intro c hc
    left
    refine hPm _ (fun p hp => ?_) c hc
    obtain ⟨a, ha⟩ := hPs p (Finset.mem_insert_of_mem hp)
    exact ⟨a.val, by simp only [ar_ext, dif_pos a.isLt]; exact ha⟩
  · intro β hβ
    have hk0pos : (0:ℤ) < k0 := by omega
    have hRpos : (0:ℤ) < R := by omega
    have hρlt : ρ < (k0 : ℤ) * R := Int.emod_lt_of_pos _ (mul_pos hk0pos hRpos)
    have hρ' : ρ ≤ (H : ℤ) * R :=
      le_trans hρlt.le (mul_le_mul_of_nonneg_right (by exact_mod_cast hk0H) hRpos.le)
    have hy : -∑ i, t i * (y i : ℤ) ≤ (H : ℤ) * ∑ i, (y i : ℤ) := by
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      apply Finset.sum_le_sum; intro i _
      have := neg_abs_le (t i); have := ht i
      have hy0 : (0:ℤ) ≤ y i := by positivity
      nlinarith
    have hP' : -P' ≤ ((H : ℤ) + 2 ^ (H + H ^ 2 * R + 1)) * 2 ^ β := by
      have h1 : -P' ≤ ∑ f ∈ F, |e f| * 2 ^ β := by
        simp only [P']
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_le_sum; intro f hf
        have hpos : ar_pos (ar_ext Q tt Y) (ι f) ≤ β := by
          obtain ⟨_, hlt, _⟩ := hFs f hf
          simp only [ar_pos, ar_ext, dif_pos hlt]
          cases hq : tt ⟨ι f, hlt⟩ with
          | none => simp
          | some n => simpa using hβ _ n hq
        have h2 : (2:ℤ) ^ ar_pos (ar_ext Q tt Y) (ι f) ≤ 2 ^ β := pow_le_pow_right₀ (by norm_num) hpos
        have h3 := neg_abs_le (e f)
        have h4 : (0:ℤ) < 2 ^ ar_pos (ar_ext Q tt Y) (ι f) := by positivity
        nlinarith [abs_nonneg (e f)]
      calc -P' ≤ ∑ f ∈ F, |e f| * 2 ^ β := h1
        _ = (∑ f ∈ F, |e f|) * 2 ^ β := by rw [Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hFe (by positivity)
    have hb := ar_toNat_div_le (ρ - ∑ i, t i * (y i : ℤ) - P') k0
      ((H : ℤ) * R + H * ∑ i, (y i : ℤ) + ((H : ℤ) + 2 ^ (H + H ^ 2 * R + 1)) * 2 ^ β)
      (by omega) (by positivity) (by linarith)
    have : ((wI.toNat : ℕ) : ℤ) ≤ ((H * R + H * ∑ i, y i + (H + 2 ^ (H + H ^ 2 * R + 1)) * 2 ^ β : ℕ) : ℤ) := by
      push_cast; exact hb
    exact_mod_cast this


end MO


namespace MO

/-- sign transfer in the initial state: all positions `≤ B` are marks, `L` is a common part of size at most `E * 2^B`. -/
theorem le_init (G B : ℕ) (hG : 1 ≤ G) (L E : ℤ) (hE : 0 ≤ E) (hL : |L| ≤ E * 2 ^ B)
    (v v' : ℕ → ℕ) (d : ℕ → ℤ) (hg : ∀ i j, min (v j - v i) G = min (v' j - v' i) G)
    (s : Finset ℕ) (hB : ∀ b ≤ B, ∃ a, v a = b ∧ v' a = b)
    (hw : E + 2 * ∑ j ∈ s, |d j| < 2 ^ G) :
    Int.sign (L + ∑ j ∈ s, d j * 2 ^ v j) = Int.sign (L + ∑ j ∈ s, d j * 2 ^ v' j) := by
  classical
  obtain ⟨a, ha, ha'⟩ := hB B le_rfl
  have h1 : ∀ j, (v j ≤ B ↔ v' j ≤ B) := by
    intro j
    have := hg a j
    rw [ha, ha'] at this
    omega
  have h2 : ∀ j, v j ≤ B → v' j = v j := by
    intro j hj
    obtain ⟨b, hb, hb'⟩ := hB (v j) hj
    have h3 := hg b j
    have h4 := hg j b
    rw [hb, hb'] at h3 h4
    omega
  have hlow : ∑ j ∈ s with v j ≤ B, d j * 2 ^ v' j = ∑ j ∈ s with v j ≤ B, d j * 2 ^ v j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_filter] at hj
    rw [h2 j hj.2]
  have hhi : ∀ u : ℕ → ℕ, (∀ j, B ≤ u j ∨ u j ≤ B) → u a = B → (∀ j, ¬ v j ≤ B → B ≤ u j) →
      ∑ j ∈ s with ¬ v j ≤ B, d j * 2 ^ u j = 2 ^ B * ∑ j ∈ s with ¬ v j ≤ B, d j * 2 ^ (u j - u a) := by
    intro u _ hu hu'
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_filter] at hj
    rw [hu]
    have := pow_sub_mul_pow (2 : ℤ) (hu' j hj.2)
    rw [← this]
    ring
  rw [← Finset.sum_filter_add_sum_filter_not s (fun j => v j ≤ B) (fun j => d j * 2 ^ v j),
    ← Finset.sum_filter_add_sum_filter_not s (fun j => v j ≤ B) (fun j => d j * 2 ^ v' j), hlow,
    hhi v (fun j => by omega) ha (fun j hj => by omega),
    hhi v' (fun j => by omega) ha' (fun j hj => by have := (h1 j).not.1 hj; omega),
    ← add_assoc, ← add_assoc]
  set S := ∑ j ∈ s, |d j| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hSf : ∀ (q : ℕ → Prop) [DecidablePred q], ∑ j ∈ s with q j, |d j| ≤ S := fun q _ =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => abs_nonneg _
  have h2B : (0 : ℤ) < 2 ^ B := by positivity
  have hL1 : |L + ∑ j ∈ s with v j ≤ B, d j * 2 ^ v j| ≤ (E + S) * 2 ^ B := by
    refine (abs_add_le _ _).trans ?_
    rw [add_mul]
    refine add_le_add hL ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hSf (fun j => v j ≤ B)) h2B.le)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_filter] at hj
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ v j)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj.2) (abs_nonneg _)
  set L1 := L + ∑ j ∈ s with v j ≤ B, d j * 2 ^ v j with hL1d
  have hord := ar_order G hG v v' d hg (s.filter fun j => ¬ v j ≤ B) a
    (fun j hj => by rw [Finset.mem_filter] at hj; omega) (E + S) (by omega)
    (by have := hSf (fun j => ¬ v j ≤ B); omega)
  have dom : ∀ T : ℤ, E + S < |T| → Int.sign (L1 + 2 ^ B * T) = Int.sign T := by
    intro T hT
    have h5 : |L1| < |2 ^ B * T| := by
      rw [abs_mul, abs_of_pos h2B]
      calc |L1| ≤ (E + S) * 2 ^ B := hL1
        _ < |T| * 2 ^ B := mul_lt_mul_of_pos_right hT h2B
        _ = 2 ^ B * |T| := mul_comm _ _
    rw [(ar_dom L1 (2 ^ B * T) 0 le_rfl (by simpa using h5)).1, Int.sign_mul,
      Int.sign_eq_one_of_pos h2B, one_mul]
  rcases hord with h | ⟨h3, h4, h5⟩
  · rw [h]
  · rw [dom _ h4, dom _ h5, h3]

end MO


namespace MO

/-- every index has the position of a genuine mark, provided `0` is marked on both sides -/
theorem le_mark {G m : ℕ} {W : Wd} {X Y : Mk} (hB : Bs G m W X W Y) (o : ℕ) (hX : X o = some 0)
    (hY : Y o = some 0) (j : ℕ) : ∃ a, X a = some (ar_pos X j) ∧ Y a = some (ar_pos Y j) := by
  by_cases h : X j = none
  · have h' := (hB.none j).1 h
    exact ⟨o, by simp [ar_pos, h, hX], by simp [ar_pos, h', hY]⟩
  · have h' := (hB.none j).not.1 h
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 h
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 h'
    exact ⟨j, by simp [ar_pos, ha], by simp [ar_pos, hb]⟩

theorem le_gap {G m : ℕ} {W : Wd} {X Y : Mk} (hB : Bs G m W X W Y) (o : ℕ) (hX : X o = some 0)
    (hY : Y o = some 0) (i j : ℕ) :
    min (ar_pos X j - ar_pos X i) G = min (ar_pos Y j - ar_pos Y i) G := by
  obtain ⟨a, ha, ha'⟩ := le_mark hB o hX hY i
  obtain ⟨b, hb, hb'⟩ := le_mark hB o hX hY j
  exact (hB.two a b _ _ _ _ ha hb ha' hb').1

theorem le_two_pow (T : ℕ) : T < 2 ^ T := Nat.lt_two_pow_self

/-- (iii) initial state for `ar_red1` -/
theorem ar_init1 (W : Wd) (h q i j : ℕ) :
    ar_S W (ar_G h q 1) (ar_m h q 1) (ar_T h q) (ar_T h q).factorial ![2 ^ i] ![2 ^ j]
      (push (some i) (push (some 0) fun _ => none)) (push (some j) (push (some 0) fun _ => none)) := by
  classical
  intro e X' Y' hX hY hB
  have hT := ar_T_pos h q
  have hx0 : X' e = some i := by have := hX 0; rwa [zero_add] at this
  have hy0 : Y' e = some j := by have := hY 0; rwa [zero_add] at this
  have hx1 : X' (1 + e) = some 0 := hX 1
  have hy1 : Y' (1 + e) = some 0 := hY 1
  have hone := hB.one e i j hx0 hy0
  refine ⟨fun a => ?_, fun c s d hc hd _ => ?_⟩
  · have ha : a = 0 := Subsingleton.elim _ _
    subst ha
    exact ar_pow_modEq _ (ar_G h q 1) i j (Nat.factorial_pos _) (by unfold ar_G; omega) hone.2.2.1 hone.2.2.2.1
  · have hgap := le_gap hB (1 + e) hx1 hy1
    have hpx : ar_pos X' e = i := by simp [ar_pos, hx0]
    have hpy : ar_pos Y' e = j := by simp [ar_pos, hy0]
    have key : ∀ v : ℕ → ℕ, c 0 * 2 ^ v e + ∑ a ∈ s, d a * 2 ^ v a =
        0 + ∑ a ∈ insert e s, ((if a = e then c 0 else 0) + (if a ∈ s then d a else 0)) * 2 ^ v a := by
      intro v
      rw [zero_add]
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq' (insert e s) e, if_pos (Finset.mem_insert_self _ _),
        Finset.sum_ite_mem, Finset.inter_eq_right.2 (Finset.subset_insert _ _)]
    have hsum : ∑ a ∈ insert e s, |(if a = e then c 0 else 0) + (if a ∈ s then d a else 0)| ≤
        2 * (ar_T h q : ℤ) := by
      calc _ ≤ ∑ a ∈ insert e s, ((if a = e then |c 0| else 0) + (if a ∈ s then |d a| else 0)) := by
            refine Finset.sum_le_sum fun a _ => (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · split_ifs <;> simp
            · split_ifs <;> simp
        _ = |c 0| + ∑ a ∈ s, |d a| := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (insert e s) e,
              if_pos (Finset.mem_insert_self _ _), Finset.sum_ite_mem,
              Finset.inter_eq_right.2 (Finset.subset_insert _ _)]
        _ ≤ _ := by have := hc 0; omega
    have hpw : (4 * (ar_T h q : ℤ)) < 2 ^ ar_G h q 1 := by
      have h1 := le_two_pow (ar_T h q)
      have h2 : 2 ^ (ar_T h q + 2) ≤ 2 ^ ar_G h q 1 :=
        Nat.pow_le_pow_right (by norm_num) (by unfold ar_G; omega)
      have h3 : 4 * ar_T h q < 2 ^ ar_G h q 1 := by
        rw [pow_add] at h2
        omega
      exact_mod_cast h3
    have H := le_init (ar_G h q 1) 0 (by unfold ar_G; omega) 0 0 le_rfl (by simp) (ar_pos X') (ar_pos Y')
      (fun a => (if a = e then c 0 else 0) + (if a ∈ s then d a else 0)) hgap (insert e s)
      (fun b hb => ⟨1 + e, by simp [ar_pos, hx1]; omega, by simp [ar_pos, hy1]; omega⟩) (by omega)
    rw [← key, ← key, hpx, hpy] at H
    simpa using H

/-- (iii) initial state for `ar_red2` -/
theorem ar_init2 (W : Wd) (h k q B : ℕ) (x : Fin k → ℕ) (hx : ∀ i, x i < 2 ^ B) :
    ar_S W (ar_G h (q + 1) k) (ar_m h (q + 1) k) (ar_T h (q + 1)) (ar_T h (q + 1)).factorial x x
      (ar_X0 B) (ar_X0 B) := by
  intro e X' Y' hX hY hB
  have hT := ar_T_pos h (q + 1)
  have hx1 : ∀ b ≤ B, X' (b + e) = some b := fun b hb => by rw [hX]; simp [ar_X0, hb]
  have hy1 : ∀ b ≤ B, Y' (b + e) = some b := fun b hb => by rw [hY]; simp [ar_X0, hb]
  refine ⟨fun a => Nat.ModEq.refl _, fun c s d hc hd _ => ?_⟩
  have hgap := le_gap hB (0 + e) (hx1 0 (Nat.zero_le _)) (hy1 0 (Nat.zero_le _))
  refine le_init (ar_G h (q + 1) k) B (by unfold ar_G; omega) _ (k * ar_T h (q + 1)) (by positivity) ?_
    (ar_pos X') (ar_pos Y') d hgap s
    (fun b hb => ⟨b + e, by simp [ar_pos, hx1 b hb], by simp [ar_pos, hy1 b hb]⟩) ?_
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |c i * (x i : ℤ)| ≤ ∑ _i : Fin k, (ar_T h (q + 1) : ℤ) * 2 ^ B := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (x i : ℤ))]
          have : (x i : ℤ) ≤ 2 ^ B := by exact_mod_cast (hx i).le
          exact mul_le_mul (hc i) this (by positivity) (by positivity)
      _ = _ := by simp [mul_assoc]
  · have h1 := le_two_pow (ar_T h (q + 1))
    have h2 := le_two_pow (k + 1)
    have h3 : (k + 2) * ar_T h (q + 1) < 2 ^ ar_G h (q + 1) k := by
      calc (k + 2) * ar_T h (q + 1) < 2 ^ (k + 1) * 2 ^ ar_T h (q + 1) :=
            Nat.mul_lt_mul_of_le_of_lt h2 h1 (by positivity)
        _ = 2 ^ (k + 1 + ar_T h (q + 1)) := (pow_add _ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by unfold ar_G; omega)
    have h4 : (((k + 2) * ar_T h (q + 1) : ℕ) : ℤ) < 2 ^ ar_G h (q + 1) k := by exact_mod_cast h3
    push_cast at h4
    linarith [hd]

/-- one side of the analysis of the value of a term at the end -/
theorem le_val (W : Wd) (G m H R h : ℕ) {k : ℕ} (x y : Fin k → ℕ) (X Y : Mk) (hH : h + 2 ≤ H)
    (hB : Bs G m W X W Y) (hS : ar_S W G m H R x y X Y) (c : Fin k → ℕ) (hc : ∀ i, c i ≤ h)
    (hT : ar_TB X (lin c x)) :
    (¬ SN (lin c x) ∧ ¬ SN (lin c y)) ∨
      ∃ j a a', X j = some a ∧ Y j = some a' ∧ lin c x = 2 ^ a ∧ lin c y = 2 ^ a' := by
  classical
  have hs := (hS 0 X Y (fun _ => rfl) (fun _ => rfl) hB).2 (fun i => (c i : ℤ))
  have hcast : ∀ x : Fin k → ℕ, ∑ i, (c i : ℤ) * (x i : ℤ) = (lin c x : ℤ) := by
    intro x; simp [lin]
  simp only [hcast] at hs
  have hc' : ∀ i, |(c i : ℤ)| ≤ (H : ℤ) := by
    intro i
    rw [abs_of_nonneg (by positivity)]
    have := hc i
    omega
  have n0 : ¬ SN 0 := by
    rintro ⟨i, hi⟩
    have : 0 < 2 ^ i := by positivity
    omega
  rcases hT with h0 | ⟨a, b, ja, jb, hja, hjb, h1, h2, h3⟩
  · left
    have := hs ∅ (fun _ => 0) hc' (by simp) (by simp)
    simp only [Finset.sum_empty, add_zero, h0, Nat.cast_zero, Int.sign_zero] at this
    have h4 : lin c y = 0 := by exact_mod_cast Int.sign_eq_zero_iff_zero.1 this.symm
    rw [h0, h4]
    exact ⟨n0, n0⟩
  · obtain ⟨a', ha'⟩ := Option.ne_none_iff_exists'.1 ((hB.none ja).not.1 (by rw [hja]; simp))
    obtain ⟨b', hb'⟩ := Option.ne_none_iff_exists'.1 ((hB.none jb).not.1 (by rw [hjb]; simp))
    have pa : ar_pos X ja = a := by simp [ar_pos, hja]
    have pb : ar_pos X jb = b := by simp [ar_pos, hjb]
    have pa' : ar_pos Y ja = a' := by simp [ar_pos, ha']
    have pb' : ar_pos Y jb = b' := by simp [ar_pos, hb']
    have s1 : ∀ D : ℤ, |D| ≤ 2 → Int.sign ((lin c x : ℤ) + D * 2 ^ a) = Int.sign ((lin c y : ℤ) + D * 2 ^ a') := by
      intro D hD
      have := hs {ja} (fun _ => D) hc' (by rw [Finset.sum_singleton]; omega)
        (by intro j hj; rw [Finset.mem_singleton] at hj; subst hj; rw [hja]; simp)
      simpa [pa, pa'] using this
    have e1 := s1 (-1) (by norm_num)
    have e2 := s1 (-2) (by norm_num)
    have g2 : lin c y < 2 * 2 ^ a' := by
      have : (lin c x : ℤ) + -2 * 2 ^ a < 0 := by
        have : (lin c x : ℤ) < 2 * 2 ^ a := by exact_mod_cast h2
        linarith
      rw [Int.sign_eq_neg_one_of_neg this] at e2
      have := Int.neg_of_sign_eq_neg_one e2.symm
      have : (lin c y : ℤ) < 2 * 2 ^ a' := by linarith
      exact_mod_cast this
    rcases h3 with h3 | ⟨hba, h3⟩
    · right
      refine ⟨ja, a, a', hja, ha', h3, ?_⟩
      have : (lin c x : ℤ) + -1 * 2 ^ a = 0 := by rw [h3]; push_cast; ring
      rw [this, Int.sign_zero] at e1
      have := Int.sign_eq_zero_iff_zero.1 e1.symm
      have : (lin c y : ℤ) = 2 ^ a' := by linarith
      exact_mod_cast this
    · left
      have hne : ja ≠ jb := by
        rintro rfl
        rw [hja] at hjb
        simp at hjb
        omega
      refine ⟨ar_not_pow _ a b h3 h2, ar_not_pow _ a' b' ?_ g2⟩
      have := hs {ja, jb} (fun _ => -1) hc' (by rw [Finset.sum_pair hne]; norm_num; omega)
        (by
          intro j hj
          rw [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · rw [hja]; simp
          · rw [hjb]; simp)
      rw [Finset.sum_pair hne, Finset.sum_pair hne, pa, pb, pa', pb'] at this
      have h5 : (0 : ℤ) ≤ (lin c x : ℤ) + (-1 * 2 ^ a + -1 * 2 ^ b) := by
        have : (2 ^ a + 2 ^ b : ℤ) ≤ (lin c x : ℤ) := by exact_mod_cast h3
        linarith
      have h6 : (0 : ℤ) ≤ (lin c y : ℤ) + (-1 * 2 ^ a' + -1 * 2 ^ b') := by
        by_contra hneg
        rw [not_le] at hneg
        rw [Int.sign_eq_neg_one_of_neg hneg] at this
        have := Int.neg_of_sign_eq_neg_one this
        omega
      have : (2 ^ a' + 2 ^ b' : ℤ) ≤ (lin c y : ℤ) := by linarith
      exact_mod_cast this

/-- (ii) atoms at the end -/
theorem ar_final (W : Wd) (G m H R h : ℕ) {k : ℕ} (x y : Fin k → ℕ) (X Y : Mk) (hH : h + 2 ≤ H)
    (hB : Bs G m W X W Y) (hS : ar_S W G m H R x y X Y) (hT : ar_TM h x y X Y) : AM W h x y := by
  have hv : ∀ c : Fin k → ℕ, (∀ i, c i ≤ h) → (¬ SN (lin c x) ∧ ¬ SN (lin c y)) ∨
      ∃ j a a', X j = some a ∧ Y j = some a' ∧ lin c x = 2 ^ a ∧ lin c y = 2 ^ a' := by
    intro c hc
    rcases hT c hc with h1 | h1
    · exact le_val W G m H R h x y X Y hH hB hS c hc h1
    · rcases le_val W G m H R h y x Y X hH (ar_Bs_symm G m W X Y hB) (ar_S_symm W G m H R x y X Y hS) c hc h1 with
        ⟨h2, h3⟩ | ⟨j, a, a', h2, h3, h4, h5⟩
      · exact Or.inl ⟨h3, h2⟩
      · exact Or.inr ⟨j, a', a, h3, h2, h5, h4⟩
  have inj : ∀ {a b : ℕ}, 2 ^ a = 2 ^ b → a = b := fun h => Nat.pow_right_injective (le_refl 2) h
  have pn : ∀ {z : ℕ}, PN W z → SN z := fun ⟨i, hi, _⟩ => ⟨i, hi⟩
  refine ⟨fun c d hc hd => ?_, fun c hc => ?_, fun c hc => ?_, fun c d hc hd => ?_⟩
  · have hs := (hS 0 X Y (fun _ => rfl) (fun _ => rfl) hB).2 (fun i => (c i : ℤ) - (d i : ℤ)) ∅ (fun _ => 0)
      (fun i => by have := hc i; have := hd i; rw [abs_le]; omega) (by simp) (by simp)
    have hcast : ∀ x : Fin k → ℕ, ∑ i, ((c i : ℤ) - (d i : ℤ)) * (x i : ℤ) = (lin c x : ℤ) - (lin d x : ℤ) := by
      intro x; simp [lin, sub_mul, Finset.sum_sub_distrib]
    simp only [hcast, Finset.sum_empty, add_zero] at hs
    constructor
    · intro he
      rw [he, sub_self, Int.sign_zero] at hs
      have := Int.sign_eq_zero_iff_zero.1 hs.symm
      omega
    · intro he
      rw [he, sub_self, Int.sign_zero] at hs
      have := Int.sign_eq_zero_iff_zero.1 hs
      omega
  · rcases hv c hc with ⟨h1, h2⟩ | ⟨j, a, a', h1, h2, h3, h4⟩
    · exact ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩
    · exact ⟨fun _ => ⟨a', h4⟩, fun _ => ⟨a, h3⟩⟩
  · rcases hv c hc with ⟨h1, h2⟩ | ⟨j, a, a', h1, h2, h3, h4⟩
    · exact ⟨fun h => (h1 (pn h)).elim, fun h => (h2 (pn h)).elim⟩
    · have hp := (hB.one j a a' h1 h2).2.2.2.2.2.1
      constructor
      · rintro ⟨i, hi, hi'⟩
        have := inj (h3.symm.trans hi)
        subst this
        exact ⟨a', h4, hp.1 hi'⟩
      · rintro ⟨i, hi, hi'⟩
        have := inj (h4.symm.trans hi)
        subst this
        exact ⟨a, h3, hp.2 hi'⟩
  · rcases hv c hc with ⟨h1, h2⟩ | ⟨j, a, a', h1, h2, h3, h4⟩
    · exact ⟨fun ⟨i, _, hi, _⟩ => (h1 ⟨i, hi⟩).elim, fun ⟨i, _, hi, _⟩ => (h2 ⟨i, hi⟩).elim⟩
    · rcases hv d hd with ⟨g1, g2⟩ | ⟨j', b, b', g1, g2, g3, g4⟩
      · exact ⟨fun ⟨_, i, _, hi, _⟩ => (g1 ⟨i, hi⟩).elim, fun ⟨_, i, _, hi, _⟩ => (g2 ⟨i, hi⟩).elim⟩
      · have he := (hB.two j j' a b a' b' h1 g1 h2 g2).2
        constructor
        · rintro ⟨i, i', hi, hi', hE⟩
          have e1 := inj (h3.symm.trans hi)
          have e2 := inj (g3.symm.trans hi')
          subst e1 e2
          exact ⟨a', b', h4, g4, he.1 hE⟩
        · rintro ⟨i, i', hi, hi', hE⟩
          have e1 := inj (h4.symm.trans hi)
          have e2 := inj (g4.symm.trans hi')
          subst e1 e2
          exact ⟨a, b, h3, g3, he.2 hE⟩

end MO

namespace MO

/-- Spoiler plays a block of `Q` moves on the left -/
theorem ar_play_ex (G m : ℕ) (W : Wd) (hW : W.inf = true) (a : Mv) (ha : a = Mv.ex ∨ a = Mv.bo)
    (p : List Mv) : ∀ (Q : ℕ) (X Y : Mk), Pr G m (List.replicate Q a ++ p) W X W Y →
      ∀ s : Fin Q → Option ℕ, ∃ t : Fin Q → Option ℕ, Pr G m p W (ar_ext Q s X) W (ar_ext Q t Y) := by
  intro Q
  induction Q with
  | zero =>
    intro X Y hP s
    refine ⟨s, ?_⟩
    rw [ar_ext_zero, ar_ext_zero]
    exact hP
  | succ Q ih =>
    intro X Y hP s
    rw [List.replicate_succ, List.cons_append] at hP
    have hok : W.ok (s (Fin.last Q)) := fun _ _ => Or.inl hW
    have h1 : ∃ j, W.ok j ∧ Pr G m (List.replicate Q a ++ p) W (push (s (Fin.last Q)) X) W (push j Y) := by
      rcases ha with rfl | rfl
      · exact hP _ hok
      · exact hP.1 _ hok
    obtain ⟨j, _, hj⟩ := h1
    obtain ⟨t, ht⟩ := ih _ _ hj (fun b => s b.castSucc)
    refine ⟨Fin.snoc (α := fun _ => Option ℕ) t j, ?_⟩
    rw [ar_ext_succ, ar_ext_succ]
    simpa only [Fin.snoc_castSucc, Fin.snoc_last] using ht

/-- Spoiler plays a block of `Q` moves on the right -/
theorem ar_play_al (G m : ℕ) (W : Wd) (hW : W.inf = true) (a : Mv) (ha : a = Mv.al ∨ a = Mv.bo)
    (p : List Mv) : ∀ (Q : ℕ) (X Y : Mk), Pr G m (List.replicate Q a ++ p) W X W Y →
      ∀ t : Fin Q → Option ℕ, ∃ s : Fin Q → Option ℕ, Pr G m p W (ar_ext Q s X) W (ar_ext Q t Y) := by
  intro Q
  induction Q with
  | zero =>
    intro X Y hP s
    refine ⟨s, ?_⟩
    rw [ar_ext_zero, ar_ext_zero]
    exact hP
  | succ Q ih =>
    intro X Y hP t
    rw [List.replicate_succ, List.cons_append] at hP
    have hok : W.ok (t (Fin.last Q)) := fun _ _ => Or.inl hW
    have h1 : ∃ i, W.ok i ∧ Pr G m (List.replicate Q a ++ p) W (push i X) W (push (t (Fin.last Q)) Y) := by
      rcases ha with rfl | rfl
      · exact hP _ hok
      · exact hP.2 _ hok
    obtain ⟨i, _, hi⟩ := h1
    obtain ⟨s, hs⟩ := ih _ _ hi (fun b => t b.castSucc)
    refine ⟨Fin.snoc (α := fun _ => Option ℕ) s i, ?_⟩
    rw [ar_ext_succ, ar_ext_succ]
    simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hs

theorem ar_T_mono (h : ℕ) {a b : ℕ} (hab : a ≤ b) : ar_T h a ≤ ar_T h b := by
  refine monotone_nat_of_le_succ (f := ar_T h) (fun n => ?_) hab
  simp only [ar_T]
  omega

theorem ar_fact_dvd (h n : ℕ) :
    (ar_T h n).factorial * (ar_T h n).factorial ∣ (ar_T h (n + 1)).factorial := by
  refine (Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans (Nat.factorial_dvd_factorial ?_)
  simp only [ar_T]
  omega

/-- (iv) induction on the game -/
theorem ar_main (W : Wd) (hW : W.inf = true) (h N G m Q : ℕ) (hG : (ar_T h N).factorial ≤ G)
    (hm : (ar_T h N).factorial.factorial ∣ m) :
    ∀ (p : List Mv) {k : ℕ} (x y : Fin k → ℕ) (X Y : Mk), p.length ≤ N →
      ar_T h N + 2 + 2 * (h + 1) ^ (k + p.length) ≤ Q → Pr G m (dup Q p) W X W Y →
      ar_S W G m (ar_T h p.length) (ar_T h p.length).factorial x y X Y →
      (p = [] → ar_TM h x y X Y) → PM W h p x y := by
  intro p
  induction p with
  | nil =>
    intro k x y X Y _ _ hP hS hT
    exact ar_final W G m _ _ h x y X Y (le_refl (h + 2)) hP hS (hT rfl)
  | cons a p ih =>
    intro k x y X Y hN hQ hP hS _
    rw [List.length_cons] at hN hQ hS
    have hP' : Pr G m (List.replicate Q a ++ dup Q p) W X W Y := hP
    have hfac : (ar_T h (p.length + 1)).factorial ≤ (ar_T h N).factorial :=
      Nat.factorial_le (ar_T_mono h hN)
    have hG' : (ar_T h (p.length + 1)).factorial ≤ G := hfac.trans hG
    have hG1 : 1 ≤ G := (Nat.factorial_pos _).trans_le hG
    have hm' : (ar_T h (p.length + 1)).factorial.factorial ∣ m :=
      (Nat.factorial_dvd_factorial hfac).trans hm
    have hTN : ar_T h p.length ≤ ar_T h N := ar_T_mono h (by omega)
    have hpw : (h + 1) ^ (k + 1) ≤ (h + 1) ^ (k + (p.length + 1)) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hQ' : ar_T h p.length + 2 + 2 * (h + 1) ^ (k + 1) ≤ Q := by omega
    have hQ2 : ar_T h N + 2 + 2 * (h + 1) ^ (k + 1 + p.length) ≤ Q := by
      rw [show k + 1 + p.length = k + (p.length + 1) by omega]
      exact hQ
    have hH' : 8 * ar_T h p.length ^ 3 * (ar_T h p.length).factorial *
        2 ^ (ar_T h p.length + ar_T h p.length ^ 2 * (ar_T h p.length).factorial + 1) ≤
        ar_T h (p.length + 1) := by
      simp only [ar_T]
      omega
    have left : (a = Mv.ex ∨ a = Mv.bo) → ∀ z : ℕ, ∃ w : ℕ, PM W h p
        (Fin.snoc (α := fun _ => ℕ) x z) (Fin.snoc (α := fun _ => ℕ) y w) := by
      intro ha z
      obtain ⟨s, hs⟩ := ar_step W hW h G m _ _ _ _ Q x y X Y z (ar_T_pos h p.length)
        (Nat.factorial_pos _) (Nat.factorial_pos _) hG' hG1 hm' (ar_fact_dvd h p.length) hH' hQ' hS
      obtain ⟨t, ht⟩ := ar_play_ex G m W hW a ha _ Q X Y hP' s
      obtain ⟨w, h1, h2, _⟩ := hs t
      exact ⟨w, ih _ _ _ _ (by omega) hQ2 ht h1 (fun _ => h2)⟩
    have right : (a = Mv.al ∨ a = Mv.bo) → ∀ w : ℕ, ∃ z : ℕ, PM W h p
        (Fin.snoc (α := fun _ => ℕ) x z) (Fin.snoc (α := fun _ => ℕ) y w) := by
      intro ha w
      obtain ⟨t, ht⟩ := ar_step W hW h G m _ _ _ _ Q y x Y X w (ar_T_pos h p.length)
        (Nat.factorial_pos _) (Nat.factorial_pos _) hG' hG1 hm' (ar_fact_dvd h p.length) hH' hQ'
        (ar_S_symm W G m _ _ x y X Y hS)
      obtain ⟨s, hs⟩ := ar_play_al G m W hW a ha _ Q X Y hP' t
      obtain ⟨z, h1, h2, _⟩ := ht s
      exact ⟨z, ih _ _ _ _ (by omega) hQ2 hs (ar_S_symm W G m _ _ _ _ _ _ h1)
        (fun _ => ar_TM_symm h _ _ _ _ h2)⟩
    cases a with
    | ex => exact left (Or.inl rfl)
    | al => exact right (Or.inl rfl)
    | bo => exact ⟨left (Or.inr rfl), right (Or.inr rfl)⟩

theorem ar_Q_ge (h q : ℕ) : ar_T h q + 2 ≤ 4 * ar_T h q ^ 2 * (ar_T h q).factorial := by
  have h1 := ar_T_pos h q
  have h2 : 1 ≤ (ar_T h q).factorial := Nat.factorial_pos _
  have h3 : ar_T h q ≤ ar_T h q ^ 2 * (ar_T h q).factorial :=
    calc ar_T h q ≤ ar_T h q ^ 2 := by nlinarith
      _ ≤ _ := Nat.le_mul_of_pos_right _ h2
  have e : 4 * ar_T h q ^ 2 * (ar_T h q).factorial = 4 * (ar_T h q ^ 2 * (ar_T h q).factorial) := by ring
  omega

/-- the bound of `ar_red2` -/
theorem ar_wb_le (h k q B β : ℕ) (x : Fin k → ℕ) (hx : ∀ i, x i < 2 ^ B) (w : ℕ)
    (hw : w ≤ ar_T h q * (ar_T h q).factorial + ar_T h q * ∑ i, x i +
      (ar_T h q + 2 ^ (ar_T h q + ar_T h q ^ 2 * (ar_T h q).factorial + 1)) * 2 ^ β) :
    w ≤ ar_wb h k q B β := by
  have hTT : ar_T h q ≤ ar_T h (q + 1) := ar_T_mono h (Nat.le_succ q)
  have hfac : (ar_T h q).factorial ≤ (ar_T h (q + 1)).factorial := Nat.factorial_le hTT
  have hQ1 : ar_T h (q + 1) ≤ ar_Q h (q + 1) k := by
    have := ar_Q_ge h (q + 1)
    simp only [ar_Q]
    omega
  have hstep : ar_T h q + 2 ^ (ar_T h q + ar_T h q ^ 2 * (ar_T h q).factorial + 1) ≤
      ar_T h (q + 1) := by
    have h1 : 1 ≤ 8 * ar_T h q ^ 3 * (ar_T h q).factorial :=
      Nat.mul_pos (Nat.mul_pos (by omega) (pow_pos (ar_T_pos h q) 3)) (Nat.factorial_pos _)
    have h2 := Nat.le_mul_of_pos_left
      (2 ^ (ar_T h q + ar_T h q ^ 2 * (ar_T h q).factorial + 1)) h1
    simp only [ar_T]
    omega
  have hsum : ∑ i, x i ≤ k * 2 ^ B := by
    calc ∑ i, x i ≤ ∑ _i : Fin k, 2 ^ B := Finset.sum_le_sum fun i _ => (hx i).le
      _ = k * 2 ^ B := by simp
  have hP1 : 1 ≤ 2 ^ (B + β) := Nat.one_le_two_pow
  have hPB : 2 ^ B ≤ 2 ^ (B + β) := Nat.pow_le_pow_right (by omega) (by omega)
  have hPβ : 2 ^ β ≤ 2 ^ (B + β) := Nat.pow_le_pow_right (by omega) (by omega)
  have a1 : ar_T h q * (ar_T h q).factorial ≤
      ar_T h (q + 1) * (ar_T h (q + 1)).factorial * 2 ^ (B + β) :=
    (Nat.mul_le_mul hTT hfac).trans (Nat.le_mul_of_pos_right _ hP1)
  have a2 : ar_T h q * ∑ i, x i ≤ ar_T h (q + 1) * k * 2 ^ (B + β) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul hTT (hsum.trans (Nat.mul_le_mul_left k hPB))
  have a3 : (ar_T h q + 2 ^ (ar_T h q + ar_T h q ^ 2 * (ar_T h q).factorial + 1)) * 2 ^ β ≤
      ar_Q h (q + 1) k * 2 ^ (B + β) := Nat.mul_le_mul (hstep.trans hQ1) hPβ
  unfold ar_wb
  rw [add_mul, add_mul]
  exact hw.trans (add_le_add (add_le_add a1 a2) a3)

/-- Target 2 (needs `p ≠ []`: for `p = []`, `h ≥ 2` it is false, since `Bs` on the marks `i, 0`
says nothing about `W.P (i + 1)`, which decides `PN W (2 * 2 ^ i)`). -/
theorem ar_red1 (W : Wd) (hW : W.inf = true) (h : ℕ) (p : List Mv) (hp : p ≠ []) (i j : ℕ) :
    Pr (ar_G h p.length 1) (ar_m h p.length 1) (dup (ar_Q h p.length 1) p)
      W (push (some i) (push (some 0) fun _ => none))
      W (push (some j) (push (some 0) fun _ => none)) →
    PM W h p ![2 ^ i] ![2 ^ j] := by
  intro hP
  refine ar_main W hW h p.length (ar_G h p.length 1) (ar_m h p.length 1) (ar_Q h p.length 1)
    (by simp only [ar_G]; omega) (dvd_refl _) p _ _ _ _ le_rfl ?_ hP (ar_init1 W h p.length i j)
    (fun hp' => absurd hp' hp)
  have := ar_Q_ge h p.length
  show ar_T h p.length + 2 + 2 * (h + 1) ^ (1 + p.length) ≤ ar_Q h p.length 1
  simp only [ar_Q]
  omega

/-- Target 3 -/
theorem ar_red2 (W : Wd) (hW : W.inf = true) (h k q B β : ℕ) (x : Fin k → ℕ)
    (hx : ∀ i, x i < 2 ^ B) (z : ℕ)
    (H : ∀ s : Fin (ar_Q h (q + 1) k) → Option ℕ, ∃ t : Fin (ar_Q h (q + 1) k) → Option ℕ,
      (∀ a n, t a = some n → n ≤ β) ∧
      Pr (ar_G h (q + 1) k) (ar_m h (q + 1) k) (dup (ar_Q h (q + 1) k) (List.replicate q Mv.bo))
        W (ar_ext _ s (ar_X0 B)) W (ar_ext _ t (ar_X0 B))) :
    ∃ w ≤ ar_wb h k q B β, PM W h (List.replicate q Mv.bo)
      (Fin.snoc (α := fun _ => ℕ) x z) (Fin.snoc (α := fun _ => ℕ) x w) := by
  have hT := ar_T_pos h (q + 1)
  have hTq : ar_T h q ≤ ar_T h (q + 1) := ar_T_mono h (Nat.le_succ q)
  have hQge := ar_Q_ge h (q + 1)
  have hpow : (h + 1) ^ (k + 1) ≤ (h + 1) ^ (k + (q + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨s, hs⟩ := ar_step W hW h (ar_G h (q + 1) k) (ar_m h (q + 1) k) (ar_T h q) (ar_T h q).factorial
    (ar_T h (q + 1)) (ar_T h (q + 1)).factorial (ar_Q h (q + 1) k) x x (ar_X0 B) (ar_X0 B) z
    (ar_T_pos h q) (Nat.factorial_pos _) (Nat.factorial_pos _) (by simp only [ar_G]; omega) (by simp only [ar_G]; omega)
    (dvd_refl _) (ar_fact_dvd h q) (by simp only [ar_T]; omega) (by simp only [ar_Q]; omega)
    (ar_init2 W h k q B x hx)
  obtain ⟨t, htb, hPr⟩ := H s
  obtain ⟨w, hSw, hTw, hbw⟩ := hs t
  refine ⟨w, ar_wb_le h k q B β x hx w (hbw β htb), ?_⟩
  refine ar_main W hW h (q + 1) (ar_G h (q + 1) k) (ar_m h (q + 1) k) (ar_Q h (q + 1) k)
    (by simp only [ar_G]; omega) (dvd_refl _) (List.replicate q Mv.bo) _ _ _ _ (by simp) ?_ hPr
    (by rw [List.length_replicate]; exact hSw) (fun _ => hTw)
  rw [List.length_replicate, show k + 1 + q = k + (q + 1) by omega]
  simp only [ar_Q]
  omega

end MO


namespace MO

abbrev wd_nm : Mk := fun _ => none

theorem wd_push_nm : push none wd_nm = wd_nm := by funext a; cases a <;> rfl

theorem wd_ok_none (u : Wd) : u.ok none := by intro n h; cases h

theorem wd_ok_some {u : Wd} {i : ℕ} : u.ok (some i) ↔ u.dom i :=
  ⟨fun h => h i rfl, fun h n hn => by cases hn; exact h⟩

theorem wd_cons0 {G m : ℕ} {a : Mv} {p : List Mv} {u v : Wd} {x y : Mk} :
    Pr G m (a :: p) u x v y ↔
    (a ≠ .al → ∀ i, u.ok i → ∃ j, v.ok j ∧ Pr G m p u (push i x) v (push j y)) ∧
    (a ≠ .ex → ∀ j, v.ok j → ∃ i, u.ok i ∧ Pr G m p u (push i x) v (push j y)) := by
  cases a <;> simp [Pr]

theorem wd_none {G m : ℕ} (p : List Mv) : ∀ {u v : Wd} {x y : Mk}, Pr G m p u x v y →
    ∀ a, x a = none ↔ y a = none := by
  induction p with
  | nil => intro u v x y h a; exact Bs.none h a
  | cons b p ih =>
    intro u v x y h a
    rw [wd_cons0] at h
    by_cases hb : b = .al
    · obtain ⟨j, _, hj⟩ := h.2 (by rw [hb]; decide) none (wd_ok_none _)
      exact ih hj (a + 1)
    · obtain ⟨j, _, hj⟩ := h.1 hb none (wd_ok_none _)
      exact ih hj (a + 1)

/-- normal form of one move -/
theorem wd_cons {G m : ℕ} {a : Mv} {p : List Mv} {u v : Wd} {x y : Mk} :
    Pr G m (a :: p) u x v y ↔
    Pr G m p u (push none x) v (push none y) ∧
    (a ≠ .al → ∀ i, u.dom i → ∃ j, v.dom j ∧ Pr G m p u (push (some i) x) v (push (some j) y)) ∧
    (a ≠ .ex → ∀ j, v.dom j → ∃ i, u.dom i ∧ Pr G m p u (push (some i) x) v (push (some j) y)) := by
  rw [wd_cons0]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · by_cases hb : a = .al
      · obtain ⟨j, _, hj⟩ := h2 (by rw [hb]; decide) none (wd_ok_none _)
        have : j = none := (wd_none p hj 0).2 rfl
        rwa [this] at hj
      · obtain ⟨j, _, hj⟩ := h1 hb none (wd_ok_none _)
        have : j = none := (wd_none p hj 0).1 rfl
        rwa [this] at hj
    · intro ha i hi
      obtain ⟨j, hj, hh⟩ := h1 ha (some i) (wd_ok_some.2 hi)
      cases j with
      | none => exact absurd ((wd_none p hh 0).2 rfl) (by simp [push])
      | some j => exact ⟨j, wd_ok_some.1 hj, hh⟩
    · intro ha i hi
      obtain ⟨j, hj, hh⟩ := h2 ha (some i) (wd_ok_some.2 hi)
      cases j with
      | none => exact absurd ((wd_none p hh 0).1 rfl) (by simp [push])
      | some j => exact ⟨j, wd_ok_some.1 hj, hh⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro ha i hi
      cases i with
      | none => exact ⟨none, wd_ok_none _, h0⟩
      | some i =>
        obtain ⟨j, hj, hh⟩ := h1 ha i (wd_ok_some.1 hi)
        exact ⟨some j, wd_ok_some.2 hj, hh⟩
    · intro ha i hi
      cases i with
      | none => exact ⟨none, wd_ok_none _, h0⟩
      | some i =>
        obtain ⟨j, hj, hh⟩ := h2 ha i (wd_ok_some.1 hi)
        exact ⟨some j, wd_ok_some.2 hj, hh⟩

theorem wd_refl {G m : ℕ} (p : List Mv) : ∀ {u : Wd} {x : Mk}, (∀ a, u.ok (x a)) →
    Pr G m p u x u x := by
  induction p with
  | nil =>
    intro u x h
    refine Bs.mk rfl (fun _ => ⟨Nat.ModEq.refl _, rfl⟩) (fun _ => Iff.rfl) ?_ ?_
    · intro a i j h1 h2
      rw [h1] at h2
      cases h2
      exact ⟨h a i h1, h a i h1, Nat.ModEq.refl _, rfl, fun _ => rfl, Iff.rfl, Iff.rfl⟩
    · intro a b i i' j j' h1 h2 h3 h4
      rw [h1] at h3; rw [h2] at h4
      cases h3; cases h4; exact ⟨rfl, Iff.rfl⟩
  | cons a p ih =>
    intro u x h
    have key : ∀ i, u.ok i → Pr G m p u (push i x) u (push i x) := fun i hi =>
      ih (by intro a; cases a with
        | zero => exact hi
        | succ a => exact h a)
    rw [wd_cons0]
    exact ⟨fun _ i hi => ⟨i, hi, key i hi⟩, fun _ i hi => ⟨i, hi, key i hi⟩⟩

theorem wd_refl_nm {G m : ℕ} (p : List Mv) (u : Wd) : Pr G m p u wd_nm u wd_nm :=
  wd_refl p (fun _ => wd_ok_none _)

theorem wd_refl_one {G m : ℕ} (p : List Mv) (u : Wd) (i : ℕ) (hi : u.dom i) :
    Pr G m p u (push (some i) wd_nm) u (push (some i) wd_nm) :=
  wd_refl p (fun a => by cases a with
    | zero => exact wd_ok_some.2 hi
    | succ a => exact wd_ok_none _)

def wd_fl : Mv → Mv
  | .ex => .al
  | .al => .ex
  | .bo => .bo

theorem wd_symm {G m : ℕ} (p : List Mv) : ∀ {u v : Wd} {x y : Mk}, Pr G m p u x v y →
    Pr G m (p.map wd_fl) v y u x := by
  induction p with
  | nil =>
    intro u v x y h
    have h : Bs G m u x v y := h
    refine Bs.mk h.inf.symm (fun hv => ?_) (fun a => (h.none a).symm) ?_ ?_
    · have := h.len (h.inf.trans hv)
      exact ⟨this.1.symm, this.2.symm⟩
    · intro a i j h1 h2
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h.one a j i h2 h1
      exact ⟨a2, a1, a3.symm, a4.symm, fun hv => (a5 (h.inf.trans hv)).symm, a6.symm, a7.symm⟩
    · intro a b i i' j j' h1 h2 h3 h4
      obtain ⟨a1, a2⟩ := h.two a b j j' i i' h3 h4 h1 h2
      exact ⟨a1.symm, a2.symm⟩
  | cons a p ih =>
    intro u v x y h
    rw [wd_cons] at h
    obtain ⟨h0, h1, h2⟩ := h
    show Pr G m (wd_fl a :: p.map wd_fl) v y u x
    rw [wd_cons]
    refine ⟨ih h0, ?_, ?_⟩
    · intro ha i hi
      obtain ⟨j, hj, hh⟩ := h2 (by rintro rfl; exact ha rfl) i hi
      exact ⟨j, hj, ih hh⟩
    · intro ha i hi
      obtain ⟨j, hj, hh⟩ := h1 (by rintro rfl; exact ha rfl) i hi
      exact ⟨j, hj, ih hh⟩

theorem wd_trans {G m : ℕ} (p : List Mv) : ∀ {u v w : Wd} {x y z : Mk}, Pr G m p u x v y →
    Pr G m p v y w z → Pr G m p u x w z := by
  induction p with
  | nil =>
    intro u v w x y z h k
    have h : Bs G m u x v y := h
    have k : Bs G m v y w z := k
    refine Bs.mk (h.inf.trans k.inf) (fun hv => ?_) (fun a => (h.none a).trans (k.none a)) ?_ ?_
    · have h1 := h.len hv
      have h2 := k.len (h.inf.symm.trans hv)
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
    · intro a i j h1 h2
      cases hy : y a with
      | none => rw [(h.none a).2 hy] at h1; cases h1
      | some l =>
        obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h.one a i l h1 hy
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := k.one a l j hy h2
        exact ⟨a1, b2, a3.trans b3, a4.trans b4,
          fun hv => (a5 hv).trans (b5 (h.inf.symm.trans hv)), a6.trans b6, a7.trans b7⟩
    · intro a b i i' j j' h1 h2 h3 h4
      cases hy : y a with
      | none => rw [(h.none a).2 hy] at h1; cases h1
      | some l =>
        cases hy' : y b with
        | none => rw [(h.none b).2 hy'] at h2; cases h2
        | some l' =>
          obtain ⟨a1, a2⟩ := h.two a b i i' l l' h1 h2 hy hy'
          obtain ⟨b1, b2⟩ := k.two a b l l' j j' hy hy' h3 h4
          exact ⟨a1.trans b1, a2.trans b2⟩
  | cons a p ih =>
    intro u v w x y z h k
    rw [wd_cons] at h k ⊢
    refine ⟨ih h.1 k.1, ?_, ?_⟩
    · intro ha i hi
      obtain ⟨j, hj, h1⟩ := h.2.1 ha i hi
      obtain ⟨l, hl, h2⟩ := k.2.1 ha j hj
      exact ⟨l, hl, ih h1 h2⟩
    · intro ha i hi
      obtain ⟨j, hj, h1⟩ := k.2.2 ha i hi
      obtain ⟨l, hl, h2⟩ := h.2.2 ha j hj
      exact ⟨l, hl, ih h2 h1⟩

theorem wd_reindex {G m : ℕ} (p : List Mv) : ∀ {u v : Wd} {x y : Mk} (σ : ℕ → ℕ),
    Pr G m p u x v y → Pr G m p u (x ∘ σ) v (y ∘ σ) := by
  induction p with
  | nil =>
    intro u v x y σ h
    have h : Bs G m u x v y := h
    exact Bs.mk h.inf h.len (fun a => h.none (σ a)) (fun a => h.one (σ a))
      (fun a b => h.two (σ a) (σ b))
  | cons a p ih =>
    intro u v x y σ h
    have key : ∀ (i : Option ℕ) (x : Mk), push i (x ∘ σ) =
        push i x ∘ (fun n => match n with | 0 => 0 | n + 1 => σ n + 1) := by
      intro i x; funext a; cases a <;> rfl
    rw [wd_cons] at h ⊢
    simp only [key]
    refine ⟨ih _ h.1, ?_, ?_⟩
    · intro ha i hi
      obtain ⟨j, hj, h1⟩ := h.2.1 ha i hi
      exact ⟨j, hj, ih _ h1⟩
    · intro ha i hi
      obtain ⟨j, hj, h1⟩ := h.2.2 ha i hi
      exact ⟨j, hj, ih _ h1⟩

/-! ### concatenation -/

/-- marks of a concatenation, `n` the length of the first word -/
def wd_comb (n : ℕ) (x y : Mk) : Mk := fun a => match x a with
  | some i => some i
  | none => (y a).map (· + n)

theorem wd_comb_some {n : ℕ} {x y : Mk} {a i : ℕ} : wd_comb n x y a = some i ↔
    x a = some i ∨ (x a = none ∧ ∃ i0, y a = some i0 ∧ i = i0 + n) := by
  unfold wd_comb
  cases h : x a <;> cases h' : y a <;> simp [eq_comm]

theorem wd_comb_none {n : ℕ} {x y : Mk} {a : ℕ} : wd_comb n x y a = none ↔
    x a = none ∧ y a = none := by
  unfold wd_comb
  cases h : x a <;> cases h' : y a <;> simp

theorem wd_comb_nn (n : ℕ) (x y : Mk) : wd_comb n (push none x) (push none y) =
    push none (wd_comb n x y) := by funext a; cases a <;> rfl
theorem wd_comb_sn (n i : ℕ) (x y : Mk) : wd_comb n (push (some i) x) (push none y) =
    push (some i) (wd_comb n x y) := by funext a; cases a <;> rfl
theorem wd_comb_ns (n i : ℕ) (x y : Mk) : wd_comb n (push none x) (push (some i) y) =
    push (some (i + n)) (wd_comb n x y) := by funext a; cases a <;> rfl

theorem wd_dom_lt {u : Wd} (hu : u.inf = false) {i : ℕ} (h : u.dom i) : i < u.len := by
  rcases h with h | h
  · rw [hu] at h; cases h
  · exact h

theorem wd_app {G m : ℕ} (p : List Mv) : ∀ {u1 u2 v1 v2 : Wd} {x1 x2 y1 y2 : Mk},
    u1.inf = false → v1.inf = false → (∀ a, x1 a = none ∨ x2 a = none) →
    Pr G m p u1 x1 v1 y1 → Pr G m p u2 x2 v2 y2 →
    Pr G m p (app u1 u2) (wd_comb u1.len x1 x2) (app v1 v2) (wd_comb v1.len y1 y2) := by
  induction p with
  | nil =>
    intro u1 u2 v1 v2 x1 x2 y1 y2 hu hv hd h1 h2
    have h1 : Bs G m u1 x1 v1 y1 := h1
    have h2 : Bs G m u2 x2 v2 y2 := h2
    obtain ⟨l1, l2⟩ := h1.len hu
    refine Bs.mk h2.inf (fun hi => ?_) (fun a => ?_) ?_ ?_
    · obtain ⟨l3, l4⟩ := h2.len hi
      refine ⟨Nat.ModEq.add l1 l3, ?_⟩
      show min (u1.len + u2.len) G = min (v1.len + v2.len) G
      omega
    · rw [wd_comb_none, wd_comb_none, h1.none a, h2.none a]
    · intro a i j hi hj
      rw [wd_comb_some] at hi hj
      rcases hi with hi | ⟨hi0, i0, hi, rfl⟩ <;> rcases hj with hj | ⟨hj0, j0, hj, rfl⟩
      · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1.one a i j hi hj
        have b1 := wd_dom_lt hu a1
        have b2 := wd_dom_lt hv a2
        have a5 := a5 hu
        have c1 := Nat.not_le.mpr b1
        have c2 := Nat.not_le.mpr b2
        refine ⟨Or.inr (show i < u1.len + u2.len by omega),
          Or.inr (show j < v1.len + v2.len by omega), a3, a4, fun hh => ?_, ?_, ?_⟩
        · have := (h2.len hh).2
          show min (u1.len + u2.len - i) G = min (v1.len + v2.len - j) G
          omega
        · simp [app, b1, b2, c1, c2, a6]
        · simp [app, b1, b2, c1, c2, a7]
      · rw [(h1.none a).2 hj0] at hi; cases hi
      · rw [(h1.none a).1 hi0] at hj; cases hj
      · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h2.one a i0 j0 hi hj
        refine ⟨?_, ?_, Nat.ModEq.add a3 l1, by omega, fun hh => ?_, ?_, ?_⟩
        · rcases a1 with a1 | a1
          · exact Or.inl a1
          · exact Or.inr (show i0 + u1.len < u1.len + u2.len by omega)
        · rcases a2 with a1 | a1
          · exact Or.inl a1
          · exact Or.inr (show j0 + v1.len < v1.len + v2.len by omega)
        · have := a5 hh
          show min (u1.len + u2.len - (i0 + u1.len)) G = min (v1.len + v2.len - (j0 + v1.len)) G
          omega
        · simp [app, a6]
        · simp [app, a7]
    · intro a b i i' j j' hi hi' hj hj'
      rw [wd_comb_some] at hi hi' hj hj'
      rcases hi with hi | ⟨hi0, i0, hi, rfl⟩ <;> rcases hj with hj | ⟨hj0, j0, hj, rfl⟩
      · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1.one a i j hi hj
        have b1 := wd_dom_lt hu a1
        have b2 := wd_dom_lt hv a2
        have a5 := a5 hu
        have c1 := Nat.not_le.mpr b1
        have c2 := Nat.not_le.mpr b2
        rcases hi' with hi' | ⟨hi0', i0', hi', rfl⟩ <;> rcases hj' with hj' | ⟨hj0', j0', hj', rfl⟩
        · obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := h1.one b i' j' hi' hj'
          have e1 := wd_dom_lt hu d1
          have e2 := wd_dom_lt hv d2
          obtain ⟨f1, f2⟩ := h1.two a b i i' j j' hi hi' hj hj'
          refine ⟨f1, ?_⟩
          simp [app, b1, b2, c1, c2, e1, e2, f2]
        · rw [(h1.none b).2 hj0'] at hi'; cases hi'
        · rw [(h1.none b).1 hi0'] at hj'; cases hj'
        · obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := h2.one b i0' j0' hi' hj'
          refine ⟨by omega, ?_⟩
          simp [app, c1, c2]
      · rw [(h1.none a).2 hj0] at hi; cases hi
      · rw [(h1.none a).1 hi0] at hj; cases hj
      · rcases hi' with hi' | ⟨hi0', i0', hi', rfl⟩ <;> rcases hj' with hj' | ⟨hj0', j0', hj', rfl⟩
        · obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := h1.one b i' j' hi' hj'
          have e1 := wd_dom_lt hu d1
          have e2 := wd_dom_lt hv d2
          have c1 := Nat.not_le.mpr e1
          have c2 := Nat.not_le.mpr e2
          refine ⟨by omega, ?_⟩
          simp [app, c1, c2]
        · rw [(h1.none b).2 hj0'] at hi'; cases hi'
        · rw [(h1.none b).1 hi0'] at hj'; cases hj'
        · obtain ⟨f1, f2⟩ := h2.two a b i0 i0' j0 j0' hi hi' hj hj'
          refine ⟨by omega, ?_⟩
          simp [app, f2]
  | cons a p ih =>
    intro u1 u2 v1 v2 x1 x2 y1 y2 hu hv hd h1 h2
    rw [wd_cons] at h1 h2 ⊢
    have d0 : ∀ a, push none x1 a = none ∨ push none x2 a = none := by
      intro a; cases a with
      | zero => exact Or.inl rfl
      | succ a => exact hd a
    have d1 : ∀ i a, push (some i) x1 a = none ∨ push none x2 a = none := by
      intro i a; cases a with
      | zero => exact Or.inr rfl
      | succ a => exact hd a
    have d2 : ∀ i a, push none x1 a = none ∨ push (some i) x2 a = none := by
      intro i a; cases a with
      | zero => exact Or.inl rfl
      | succ a => exact hd a
    refine ⟨?_, ?_, ?_⟩
    · have := ih hu hv d0 h1.1 h2.1
      rwa [wd_comb_nn, wd_comb_nn] at this
    · intro ha i hi
      by_cases hl : i < u1.len
      · obtain ⟨j, hj, hh⟩ := h1.2.1 ha i (Or.inr hl)
        have := ih hu hv (d1 i) hh h2.1
        rw [wd_comb_sn, wd_comb_sn] at this
        refine ⟨j, Or.inr ?_, this⟩
        have := wd_dom_lt hv hj
        show j < v1.len + v2.len
        omega
      · have hi' : u2.dom (i - u1.len) := by
          rcases hi with hi | hi
          · exact Or.inl hi
          · have hi : i < u1.len + u2.len := hi
            exact Or.inr (by omega)
        obtain ⟨j, hj, hh⟩ := h2.2.1 ha _ hi'
        have := ih hu hv (d2 _) h1.1 hh
        rw [wd_comb_ns, wd_comb_ns, Nat.sub_add_cancel (by omega)] at this
        refine ⟨_, ?_, this⟩
        rcases hj with hj | hj
        · exact Or.inl hj
        · exact Or.inr (show j + v1.len < v1.len + v2.len by omega)
    · intro ha i hi
      by_cases hl : i < v1.len
      · obtain ⟨j, hj, hh⟩ := h1.2.2 ha i (Or.inr hl)
        have := ih hu hv (d1 j) hh h2.1
        rw [wd_comb_sn, wd_comb_sn] at this
        refine ⟨j, Or.inr ?_, this⟩
        have := wd_dom_lt hu hj
        show j < u1.len + u2.len
        omega
      · have hi' : v2.dom (i - v1.len) := by
          rcases hi with hi | hi
          · exact Or.inl hi
          · have hi : i < v1.len + v2.len := hi
            exact Or.inr (by omega)
        obtain ⟨j, hj, hh⟩ := h2.2.2 ha _ hi'
        have := ih hu hv (d2 _) h1.1 hh
        rw [wd_comb_ns, wd_comb_ns, Nat.sub_add_cancel (by omega)] at this
        refine ⟨_, ?_, this⟩
        rcases hj with hj | hj
        · exact Or.inl hj
        · exact Or.inr (show j + u1.len < u1.len + u2.len by omega)

theorem wd_comb_nm (n : ℕ) : wd_comb n wd_nm wd_nm = wd_nm := by funext a; rfl

theorem wd_app0 {G m : ℕ} (p : List Mv) {a a' b b' : Wd} (ha : a.inf = false) (ha' : a'.inf = false)
    (h1 : Pr G m p a wd_nm a' wd_nm) (h2 : Pr G m p b wd_nm b' wd_nm) :
    Pr G m p (app a b) wd_nm (app a' b') wd_nm := by
  have := wd_app p ha ha' (fun _ => Or.inl rfl) h1 h2
  rwa [wd_comb_nm, wd_comb_nm] at this

/-- one marked factor between two unmarked ones -/
theorem wd_mid {G m : ℕ} (p : List Mv) {a a' b b' c c' : Wd} {i j : ℕ}
    (ha : a.inf = false) (ha' : a'.inf = false) (hb : b.inf = false) (hb' : b'.inf = false)
    (h1 : Pr G m p a wd_nm a' wd_nm) (h2 : Pr G m p b (push (some i) wd_nm) b' (push (some j) wd_nm))
    (h3 : Pr G m p c wd_nm c' wd_nm) :
    Pr G m p (app a (app b c)) (push (some (i + a.len)) wd_nm)
      (app a' (app b' c')) (push (some (j + a'.len)) wd_nm) := by
  have h4 := wd_app p hb hb' (fun _ => Or.inr rfl) h2 h3
  have h5 := wd_app p ha ha' (fun _ => Or.inl rfl) h1 h4
  have key : ∀ n l i, wd_comb n wd_nm (wd_comb l (push (some i) wd_nm) wd_nm) = push (some (i + n)) wd_nm := by
    intro n l i; funext a; cases a <;> rfl
  rwa [key, key] at h5

/-! ### adding a root -/

/-- marks of `nd u`: indices with `r` sit at the root, the others are shifted -/
def wd_ndm (r : ℕ → Bool) (x : Mk) : Mk := fun a => if r a = true then some 0 else (x a).map (· + 1)

def wd_pushB (b : Bool) (r : ℕ → Bool) : ℕ → Bool
  | 0 => b
  | n + 1 => r n

theorem wd_ndm_some {r : ℕ → Bool} {x : Mk} {a i : ℕ} : wd_ndm r x a = some i ↔
    (r a = true ∧ i = 0) ∨ (r a = false ∧ ∃ i0, x a = some i0 ∧ i = i0 + 1) := by
  unfold wd_ndm
  cases h : r a <;> cases h' : x a <;> simp [eq_comm]

theorem wd_ndm_none {r : ℕ → Bool} {x : Mk} {a : ℕ} : wd_ndm r x a = none ↔
    r a = false ∧ x a = none := by
  unfold wd_ndm
  cases h : r a <;> cases h' : x a <;> simp

theorem wd_ndm_n (r : ℕ → Bool) (x : Mk) : wd_ndm (wd_pushB false r) (push none x) =
    push none (wd_ndm r x) := by funext a; cases a <;> rfl
theorem wd_ndm_r (r : ℕ → Bool) (x : Mk) : wd_ndm (wd_pushB true r) (push none x) =
    push (some 0) (wd_ndm r x) := by funext a; cases a <;> rfl
theorem wd_ndm_s (r : ℕ → Bool) (x : Mk) (i : ℕ) : wd_ndm (wd_pushB false r) (push (some i) x) =
    push (some (i + 1)) (wd_ndm r x) := by funext a; cases a <;> rfl

theorem wd_nd_dom {u : Wd} {i : ℕ} (h : u.dom i) : (nd u).dom (i + 1) := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (show i + 1 < u.len + 1 by omega)

theorem wd_nd {G m : ℕ} (p : List Mv) : ∀ {u v : Wd} {x y : Mk} (r : ℕ → Bool),
    Pr G m p u x v y → Pr G m p (nd u) (wd_ndm r x) (nd v) (wd_ndm r y) := by
  induction p with
  | nil =>
    intro u v x y r h
    have h : Bs G m u x v y := h
    have hr : ∀ w : Wd, (nd w).dom 0 := fun w => Or.inr (Nat.succ_pos _)
    refine Bs.mk h.inf (fun hi => ?_) (fun a => ?_) ?_ ?_
    · obtain ⟨l3, l4⟩ := h.len hi
      refine ⟨Nat.ModEq.add_right 1 l3, ?_⟩
      show min (u.len + 1) G = min (v.len + 1) G
      omega
    · rw [wd_ndm_none, wd_ndm_none, h.none a]
    · intro a i j hi hj
      rw [wd_ndm_some] at hi hj
      rcases hi with ⟨hi0, rfl⟩ | ⟨hi0, i0, hi, rfl⟩ <;> rcases hj with ⟨hj0, rfl⟩ | ⟨hj0, j0, hj, rfl⟩
      · refine ⟨hr _, hr _, Nat.ModEq.refl _, rfl, fun hh => ?_, ?_, ?_⟩
        · have := (h.len hh).2
          show min (u.len + 1 - 0) G = min (v.len + 1 - 0) G
          omega
        · simp [nd]
        · simp [nd]
      · rw [hi0] at hj0; cases hj0
      · rw [hi0] at hj0; cases hj0
      · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h.one a i0 j0 hi hj
        refine ⟨wd_nd_dom a1, wd_nd_dom a2, Nat.ModEq.add_right 1 a3, by omega, fun hh => ?_, ?_, ?_⟩
        · have := a5 hh
          show min (u.len + 1 - (i0 + 1)) G = min (v.len + 1 - (j0 + 1)) G
          omega
        · simp [nd, a6]
        · simp [nd]
    · intro a b i i' j j' hi hi' hj hj'
      rw [wd_ndm_some] at hi hi' hj hj'
      rcases hi with ⟨hi0, rfl⟩ | ⟨hi0, i0, hi, rfl⟩ <;>
      rcases hj with ⟨hj0, rfl⟩ | ⟨hj0, j0, hj, rfl⟩ <;>
      rcases hi' with ⟨hi0', rfl⟩ | ⟨hi0', i0', hi', rfl⟩ <;>
      rcases hj' with ⟨hj0', rfl⟩ | ⟨hj0', j0', hj', rfl⟩ <;>
      first
      | (exfalso; rw [hi0] at hj0; cases hj0; done)
      | (exfalso; rw [hi0'] at hj0'; cases hj0'; done)
      | skip
      · exact ⟨rfl, by simp [nd]⟩
      · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h.one b i0' j0' hi' hj'
        exact ⟨by omega, by simp [nd, a7]⟩
      · exact ⟨by omega, by simp [nd]⟩
      · obtain ⟨f1, f2⟩ := h.two a b i0 i0' j0 j0' hi hi' hj hj'
        exact ⟨by omega, by simp [nd, f2]⟩
  | cons a p ih =>
    intro u v x y r h
    rw [wd_cons] at h ⊢
    have h0 : ∀ w : Wd, (nd w).dom 0 := fun w => Or.inr (Nat.succ_pos _)
    have hs : ∀ (w : Wd) i, (nd w).dom (i + 1) → w.dom i := by
      intro w i hi
      rcases hi with hi | hi
      · exact Or.inl hi
      · exact Or.inr (Nat.lt_of_succ_lt_succ hi)
    have hr := ih (wd_pushB true r) h.1
    rw [wd_ndm_r, wd_ndm_r] at hr
    refine ⟨?_, ?_, ?_⟩
    · have := ih (wd_pushB false r) h.1
      rwa [wd_ndm_n, wd_ndm_n] at this
    · intro ha i hi
      cases i with
      | zero => exact ⟨0, h0 _, hr⟩
      | succ i =>
        obtain ⟨j, hj, hh⟩ := h.2.1 ha i (hs _ _ hi)
        have := ih (wd_pushB false r) hh
        rw [wd_ndm_s, wd_ndm_s] at this
        exact ⟨j + 1, wd_nd_dom hj, this⟩
    · intro ha i hi
      cases i with
      | zero => exact ⟨0, h0 _, hr⟩
      | succ i =>
        obtain ⟨j, hj, hh⟩ := h.2.2 ha i (hs _ _ hi)
        have := ih (wd_pushB false r) hh
        rw [wd_ndm_s, wd_ndm_s] at this
        exact ⟨j + 1, wd_nd_dom hj, this⟩

theorem wd_nd0 {G m : ℕ} (p : List Mv) {u v : Wd} (h : Pr G m p u wd_nm v wd_nm) :
    Pr G m p (nd u) wd_nm (nd v) wd_nm := by
  have := wd_nd p (fun _ => false) h
  have key : wd_ndm (fun _ => false) wd_nm = wd_nm := by funext a; rfl
  rwa [key] at this

theorem wd_nd_root {G m : ℕ} (p : List Mv) {u v : Wd} (h : Pr G m p u wd_nm v wd_nm) :
    Pr G m p (nd u) (push (some 0) wd_nm) (nd v) (push (some 0) wd_nm) := by
  have := wd_nd p (wd_pushB true fun _ => false) h
  have key : wd_ndm (wd_pushB true fun _ => false) wd_nm = push (some 0) wd_nm := by
    funext a; cases a <;> rfl
  rwa [key] at this

theorem wd_nd_one {G m : ℕ} (p : List Mv) {u v : Wd} {i j : ℕ}
    (h : Pr G m p u (push (some i) wd_nm) v (push (some j) wd_nm)) :
    Pr G m p (nd u) (push (some (i + 1)) wd_nm) (nd v) (push (some (j + 1)) wd_nm) := by
  have := wd_nd p (fun _ => false) h
  have key : ∀ i, wd_ndm (fun _ => false) (push (some i) wd_nm) = push (some (i + 1)) wd_nm := by
    intro i; funext a; cases a <;> rfl
  rwa [key, key] at this

end MO

namespace MO

/-! ### associativity and powers -/

theorem wd_ext {u v : Wd} (h1 : u.len = v.len) (h2 : u.inf = v.inf)
    (h3 : ∀ i j, u.E i j ↔ v.E i j) (h4 : ∀ i, u.P i ↔ v.P i) (h5 : ∀ i, u.R i ↔ v.R i) : u = v := by
  cases u; cases v
  simp only at h1 h2 h3 h4 h5
  subst h1; subst h2
  have e3 := funext fun i => funext fun j => propext (h3 i j)
  have e4 := funext fun i => propext (h4 i)
  have e5 := funext fun i => propext (h5 i)
  subst e3; subst e4; subst e5
  rfl

theorem wd_app_assoc (u v w : Wd) : app (app u v) w = app u (app v w) := by
  refine wd_ext (Nat.add_assoc _ _ _) rfl ?_ ?_ ?_
  · intro i j
    simp only [app, Nat.sub_sub]
    constructor
    · rintro (⟨h1, h2, (⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩)⟩ | ⟨h1, h2, h3⟩)
      · exact Or.inl ⟨h3, h4, h5⟩
      · exact Or.inr ⟨h3, h4, Or.inl ⟨by omega, by omega, h5⟩⟩
      · exact Or.inr ⟨by omega, by omega, Or.inr ⟨by omega, by omega, h3⟩⟩
    · rintro (⟨h3, h4, h5⟩ | ⟨h3, h4, (⟨h1, h2, h5⟩ | ⟨h1, h2, h5⟩)⟩)
      · exact Or.inl ⟨by omega, by omega, Or.inl ⟨h3, h4, h5⟩⟩
      · exact Or.inl ⟨by omega, by omega, Or.inr ⟨h3, h4, h5⟩⟩
      · exact Or.inr ⟨by omega, by omega, h5⟩
  all_goals
    intro i
    simp only [app, Nat.sub_sub]
    constructor
    · rintro (⟨h1, (⟨h3, h5⟩ | ⟨h3, h5⟩)⟩ | ⟨h1, h3⟩)
      · exact Or.inl ⟨h3, h5⟩
      · exact Or.inr ⟨h3, Or.inl ⟨by omega, h5⟩⟩
      · exact Or.inr ⟨by omega, Or.inr ⟨by omega, h3⟩⟩
    · rintro (⟨h3, h5⟩ | ⟨h3, (⟨h1, h5⟩ | ⟨h1, h5⟩)⟩)
      · exact Or.inl ⟨by omega, Or.inl ⟨h3, h5⟩⟩
      · exact Or.inl ⟨by omega, Or.inr ⟨h3, h5⟩⟩
      · exact Or.inr ⟨by omega, h5⟩

theorem wd_emp_app (u : Wd) : app emp u = u := by
  refine wd_ext (Nat.zero_add _) rfl ?_ ?_ ?_ <;> simp [app, emp]

theorem wd_pw_add (u : Wd) (a b : ℕ) : pw u (a + b) = app (pw u a) (pw u b) := by
  induction a with
  | zero => rw [Nat.zero_add]; exact (wd_emp_app _).symm
  | succ a ih =>
    rw [Nat.add_right_comm]
    show app u (pw u (a + b)) = app (app u (pw u a)) (pw u b)
    rw [ih, wd_app_assoc]

theorem wd_pw_split (u : Wd) (e f : ℕ) : pw u (e + (f + 1)) = app (pw u e) (app u (pw u f)) :=
  wd_pw_add u e (f + 1)

theorem wd_pw_len (u : Wd) (n : ℕ) : (pw u n).len = n * u.len := by
  induction n with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih =>
    show u.len + (pw u n).len = _
    rw [ih]; ring

theorem wd_pw_inf {u : Wd} (_hu : u.inf = false) (n : ℕ) : (pw u n).inf = false := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

def wd_Nn (G m : ℕ) : ℕ → ℕ
  | 0 => G
  | q + 1 => 2 * wd_Nn G m q + m + 1

theorem wd_Nn_mono {G m a b : ℕ} (h : a ≤ b) : wd_Nn G m a ≤ wd_Nn G m b :=
  monotone_nat_of_le_succ (f := wd_Nn G m) (fun n => by simp only [wd_Nn]; omega) h

/-- equal, or congruent and both large -/
def wd_Cl (G m q a b : ℕ) : Prop := a ≡ b [MOD m] ∧ (a = b ∨ wd_Nn G m q ≤ a ∧ wd_Nn G m q ≤ b)

theorem wd_cl_refl (G m q a : ℕ) : wd_Cl G m q a a := ⟨Nat.ModEq.refl _, Or.inl rfl⟩

theorem wd_cl_symm {G m q a b : ℕ} (h : wd_Cl G m q a b) : wd_Cl G m q b a :=
  ⟨h.1.symm, h.2.elim (fun h => Or.inl h.symm) (fun h => Or.inr ⟨h.2, h.1⟩)⟩

theorem wd_cl_mono {G m q q' a b : ℕ} (hq : q ≤ q') (h : wd_Cl G m q' a b) : wd_Cl G m q a b :=
  ⟨h.1, h.2.imp id (fun h => ⟨(wd_Nn_mono hq).trans h.1, (wd_Nn_mono hq).trans h.2⟩)⟩

theorem wd_small {G m : ℕ} (hm : 1 ≤ m) (q e : ℕ) :
    ∃ e', wd_Cl G m q e e' ∧ e' ≤ wd_Nn G m q + m ∧ (wd_Nn G m q ≤ e → wd_Nn G m q ≤ e') := by
  by_cases h : e < wd_Nn G m q
  · exact ⟨e, wd_cl_refl _ _ _ _, by omega, id⟩
  · have h1 : (e - wd_Nn G m q) % m < m := Nat.mod_lt _ hm
    have h2 : wd_Nn G m q + (e - wd_Nn G m q) ≡ wd_Nn G m q + (e - wd_Nn G m q) % m [MOD m] :=
      Nat.ModEq.add_left _ (Nat.mod_modEq _ _).symm
    rw [Nat.add_sub_cancel' (by omega)] at h2
    exact ⟨_, ⟨h2, Or.inr ⟨by omega, Nat.le_add_right _ _⟩⟩, by omega, fun _ => Nat.le_add_right _ _⟩

theorem wd_split {G m q A B e f : ℕ} (hm : 1 ≤ m) (h : wd_Cl G m (q + 1) A B) (hA : A = e + (f + 1)) :
    ∃ e' f', B = e' + (f' + 1) ∧ wd_Cl G m q e e' ∧ wd_Cl G m q f f' := by
  obtain ⟨h0, h | ⟨h1, h2⟩⟩ := h
  · exact ⟨e, f, by omega, wd_cl_refl _ _ _ _, wd_cl_refl _ _ _ _⟩
  · simp only [wd_Nn] at h1 h2
    by_cases hf : f < wd_Nn G m q
    · refine ⟨B - 1 - f, f, by omega, ⟨?_, Or.inr ⟨by omega, by omega⟩⟩, wd_cl_refl _ _ _ _⟩
      have h3 : e + (f + 1) ≡ (B - 1 - f) + (f + 1) [MOD m] := by
        rw [← hA, show B - 1 - f + (f + 1) = B by omega]; exact h0
      exact Nat.ModEq.add_right_cancel' _ h3
    · obtain ⟨e', he, hs, hl⟩ := wd_small (G := G) hm q e
      have h3 : e + (f + 1) ≡ e' + ((B - 1 - e') + 1) [MOD m] := by
        rw [← hA, show e' + ((B - 1 - e') + 1) = B by omega]; exact h0
      exact ⟨e', B - 1 - e', by omega, he,
        Nat.ModEq.add_right_cancel' 1 (Nat.ModEq.add_left_cancel he.1 h3),
        Or.inr ⟨by omega, by omega⟩⟩

theorem wd_pw_loc {u : Wd} (hu : u.inf = false) (h1 : 1 ≤ u.len) {A i : ℕ} (hi : (pw u A).dom i) :
    ∃ e f i0, A = e + (f + 1) ∧ i0 < u.len ∧ i = i0 + (pw u e).len := by
  have hi := wd_dom_lt (wd_pw_inf hu A) hi
  rw [wd_pw_len] at hi
  have h2 : i / u.len < A := (Nat.div_lt_iff_lt_mul h1).2 hi
  refine ⟨i / u.len, A - 1 - i / u.len, i % u.len, by omega, Nat.mod_lt _ h1, ?_⟩
  rw [wd_pw_len]
  have := Nat.mod_add_div i u.len
  rw [Nat.mul_comm] at this
  exact this.symm

theorem wd_mid_dom {a b c : Wd} {i : ℕ} (hi : i < b.len) : (app a (app b c)).dom (i + a.len) :=
  Or.inr (show i + a.len < a.len + (b.len + c.len) by omega)

theorem wd_nil_nm {G m : ℕ} {u v : Wd} (h : u.inf = v.inf)
    (hl : u.len ≡ v.len [MOD m] ∧ min u.len G = min v.len G) : Pr G m [] u wd_nm v wd_nm :=
  Bs.mk h (fun _ => hl) (fun _ => Iff.rfl) (fun _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)

theorem wd_len_mul {G m A B L : ℕ} (hL : 1 ≤ L) (h : A ≡ B [MOD m]) (h2 : A = B ∨ G ≤ A ∧ G ≤ B) :
    A * L ≡ B * L [MOD m] ∧ min (A * L) G = min (B * L) G := by
  refine ⟨Nat.ModEq.mul_right _ h, ?_⟩
  rcases h2 with rfl | ⟨h1, h2⟩
  · rfl
  · have := Nat.le_mul_of_pos_right A hL
    have := Nat.le_mul_of_pos_right B hL
    omega

theorem wd_pow {G m : ℕ} (hm : 1 ≤ m) {u : Wd} (hu : u.inf = false) (h1 : 1 ≤ u.len) (p : List Mv) :
    ∀ A B, wd_Cl G m p.length A B → Pr G m p (pw u A) wd_nm (pw u B) wd_nm := by
  induction p with
  | nil =>
    intro A B h
    refine wd_nil_nm (by rw [wd_pw_inf hu, wd_pw_inf hu]) ?_
    rw [wd_pw_len, wd_pw_len]
    exact wd_len_mul h1 h.1 h.2
  | cons a p ih =>
    intro A B h
    have key : ∀ A B, wd_Cl G m (p.length + 1) A B → ∀ i, (pw u A).dom i → ∃ e f e' f' i0,
        i0 < u.len ∧ i = i0 + (pw u e).len ∧ A = e + (f + 1) ∧ B = e' + (f' + 1) ∧
        wd_Cl G m p.length e e' ∧ wd_Cl G m p.length f f' := by
      intro A B h i hi
      obtain ⟨e, f, i0, hA, hi0, hi⟩ := wd_pw_loc hu h1 hi
      obtain ⟨e', f', hB, h3, h4⟩ := wd_split hm h hA
      exact ⟨e, f, e', f', i0, hi0, hi, hA, hB, h3, h4⟩
    rw [wd_cons]
    refine ⟨?_, ?_, ?_⟩
    · rw [wd_push_nm]; exact ih _ _ (wd_cl_mono (Nat.le_succ _) h)
    · intro _ i hi
      obtain ⟨e, f, e', f', i0, hi0, rfl, rfl, rfl, h3, h4⟩ := key A B h i hi
      refine ⟨i0 + (pw u e').len, ?_, ?_⟩
      · rw [wd_pw_split]; exact wd_mid_dom hi0
      · rw [wd_pw_split, wd_pw_split]
        exact wd_mid p (wd_pw_inf hu _) (wd_pw_inf hu _) hu hu (ih _ _ h3)
          (wd_refl_one p u i0 (Or.inr hi0)) (ih _ _ h4)
    · intro _ i hi
      obtain ⟨e, f, e', f', i0, hi0, rfl, rfl, rfl, h3, h4⟩ := key B A (wd_cl_symm h) i hi
      refine ⟨i0 + (pw u e').len, ?_, ?_⟩
      · rw [wd_pw_split]; exact wd_mid_dom hi0
      · rw [wd_pw_split, wd_pw_split]
        exact wd_mid p (wd_pw_inf hu _) (wd_pw_inf hu _) hu hu (ih _ _ (wd_cl_symm h3))
          (wd_refl_one p u i0 (Or.inr hi0)) (ih _ _ (wd_cl_symm h4))

theorem wd_pow2 {G m : ℕ} (p : List Mv) {u v : Wd} (hu : u.inf = false) (hv : v.inf = false)
    (h : Pr G m p u wd_nm v wd_nm) (A : ℕ) : Pr G m p (pw u A) wd_nm (pw v A) wd_nm := by
  induction A with
  | zero => exact wd_refl_nm p _
  | succ A ih => exact wd_app0 p hu hv h ih

/-! ### the hierarchy -/

theorem wd_re1 (F T : Wd) (e b C : ℕ) : app (pw F (e + (b + 1))) (app T (pw F C)) =
    app (pw F e) (app F (app (pw F b) (app T (pw F C)))) := by
  rw [wd_pw_add]
  show app (app (pw F e) (app F (pw F b))) _ = _
  rw [wd_app_assoc, wd_app_assoc]

theorem wd_re2 (F T : Wd) (B c f : ℕ) : app (pw F B) (app T (pw F (c + (f + 1)))) =
    app (app (pw F B) (app T (pw F c))) (app F (pw F f)) := by
  rw [wd_pw_add]
  show app (pw F B) (app T (app (pw F c) (app F (pw F f)))) = _
  rw [wd_app_assoc, wd_app_assoc]

theorem wd_lvl {G m : ℕ} (hm : 1 ≤ m) {F T : Wd} (hF : F.inf = false) (hT : T.inf = false)
    (hl : T.len = F.len) (h1 : 1 ≤ F.len) {Q d : ℕ}
    (hB : ∀ p, Mv.bo ∉ p → p.length ≤ Q → blk (some .al) p < d → Pr G m p F wd_nm T wd_nm) (p : List Mv) :
    Mv.bo ∉ p → p.length ≤ Q → blk (some .ex) p ≤ d → ∀ A B C, A ≡ B + (C + 1) [MOD m] →
    wd_Nn G m p.length ≤ A → wd_Nn G m p.length ≤ B → wd_Nn G m p.length ≤ C →
    Pr G m p (pw F A) wd_nm (app (pw F B) (app T (pw F C))) wd_nm := by
  induction p with
  | nil =>
    intro _ _ _ A B C hA h2 h3 h4
    simp only [wd_Nn, List.length_nil] at h2 h3 h4
    refine wd_nil_nm ?_ ?_
    · rw [wd_pw_inf hF]; exact (wd_pw_inf hF C).symm
    · have : (app (pw F B) (app T (pw F C))).len = (B + (C + 1)) * F.len := by
        show (pw F B).len + (T.len + (pw F C).len) = _
        rw [wd_pw_len, wd_pw_len, hl]; ring
      rw [this, wd_pw_len]
      exact wd_len_mul h1 hA (Or.inr ⟨h2, by omega⟩)
  | cons a p ih =>
    intro hb hQ hd A B C hA h2 h3 h4
    have hb' : Mv.bo ∉ p := fun h => hb (List.mem_cons_of_mem _ h)
    have hQ' : p.length ≤ Q := by simp only [List.length_cons] at hQ; omega
    cases a with
    | bo => exact absurd (List.mem_cons_self) hb
    | al =>
      have h5 : blk (some .al) (.al :: p) < d := by
        simp [blk] at hd ⊢; omega
      have h6 := hB _ hb hQ h5
      have h7 := wd_pow (G := G) hm hF h1 (.al :: p) A (B + (C + 1)) ⟨hA, Or.inr ⟨h2, by omega⟩⟩
      refine wd_trans _ h7 ?_
      rw [wd_pw_add]
      exact wd_app0 _ (wd_pw_inf hF _) (wd_pw_inf hF _) (wd_refl_nm _ _)
        (wd_app0 _ hF hT h6 (wd_refl_nm _ _))
    | ex =>
      have hd' : blk (some .ex) p ≤ d := by simpa [blk] using hd
      have ih := ih hb' hQ' hd'
      simp only [wd_Nn, List.length_cons] at h2 h3 h4
      rw [wd_cons]
      refine ⟨?_, ?_, fun h => absurd rfl h⟩
      · rw [wd_push_nm]
        exact ih A B C hA (by omega) (by omega) (by omega)
      · intro _ i hi
        obtain ⟨e, f, i0, rfl, hi0, rfl⟩ := wd_pw_loc hF h1 hi
        by_cases hf : wd_Nn G m p.length ≤ f
        · obtain ⟨e', he, hs, _⟩ := wd_small (G := G) hm p.length e
          obtain ⟨b, rfl⟩ : ∃ b, B = e' + (b + 1) := ⟨B - 1 - e', by omega⟩
          refine ⟨i0 + (pw F e').len, ?_, ?_⟩
          · rw [wd_re1]; exact wd_mid_dom hi0
          · rw [wd_re1, wd_pw_add]
            refine wd_mid p (wd_pw_inf hF _) (wd_pw_inf hF _) hF hF (wd_pow hm hF h1 p _ _ he)
              (wd_refl_one p F i0 (Or.inr hi0)) (ih f b C ?_ hf (by omega) (by omega))
            have h5 : e + (f + 1) ≡ e' + ((b + (C + 1)) + 1) [MOD m] := by
              rw [show e' + ((b + (C + 1)) + 1) = e' + (b + 1) + (C + 1) by omega]; exact hA
            exact Nat.ModEq.add_right_cancel' 1 (Nat.ModEq.add_left_cancel he.1 h5)
        · obtain ⟨c, rfl⟩ : ∃ c, C = c + (f + 1) := ⟨C - 1 - f, by omega⟩
          refine ⟨i0 + (app (pw F B) (app T (pw F c))).len, ?_, ?_⟩
          · rw [wd_re2]; exact wd_mid_dom hi0
          · rw [wd_re2, wd_pw_add]
            refine wd_mid p (wd_pw_inf hF _) (wd_pw_inf hF c) hF hF
              (ih e B c ?_ (by omega) (by omega) (by omega))
              (wd_refl_one p F i0 (Or.inr hi0)) (wd_refl_nm p _)
            have h5 : e + (f + 1) ≡ (B + (c + 1)) + (f + 1) [MOD m] := by
              rw [show (B + (c + 1)) + (f + 1) = B + (c + (f + 1) + 1) by omega]; exact hA
            exact Nat.ModEq.add_right_cancel' _ h5

theorem wd_X_inf (M d : ℕ) : ∀ b, (X M d b).inf = false := by
  induction d with
  | zero => intro b; rfl
  | succ d ih =>
    intro b
    cases b
    · exact wd_pw_inf (ih _) _
    · exact wd_pw_inf (ih _) _

theorem wd_X_len (M d : ℕ) : (X M d true).len = (X M d false).len ∧ 1 ≤ (X M d false).len := by
  induction d with
  | zero => exact ⟨rfl, le_refl 1⟩
  | succ d ih =>
    refine ⟨?_, Nat.succ_pos _⟩
    show (pw (X M d false) (2 * M + 1)).len + 1 =
      (pw (X M d false) M).len + ((X M d true).len + (pw (X M d false) M).len) + 1
    rw [wd_pw_len, wd_pw_len, ih.1]; ring

theorem wd_fl_fl (p : List Mv) : (p.map wd_fl).map wd_fl = p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    show wd_fl (wd_fl a) :: (p.map wd_fl).map wd_fl = a :: p
    rw [ih]; cases a <;> rfl

theorem wd_blk_fl (p : List Mv) : ∀ c, blk (some (wd_fl c)) (p.map wd_fl) = blk (some c) p := by
  induction p with
  | nil => intro c; rfl
  | cons a p ih =>
    intro c
    show (if some (wd_fl c) = some (wd_fl a) then 0 else 1) + blk (some (wd_fl a)) (p.map wd_fl) = _
    rw [ih]
    cases a <;> cases c <;> rfl

theorem wd_bo_fl (p : List Mv) (h : Mv.bo ∉ p) : Mv.bo ∉ p.map wd_fl := by
  intro h1
  obtain ⟨a, ha, h2⟩ := List.mem_map.1 h1
  cases a
  · cases h2
  · cases h2
  · exact h ha

theorem wd_blk_le (p : List Mv) (c : Mv) : blk (some c) p ≤ blk none p := by
  cases p with
  | nil => exact le_refl _
  | cons a p => simp only [blk]; split <;> simp

/-- `T_d` against `F_d`, prefix read as continuing an `ex` block -/
theorem wd_hA {G m Q M : ℕ} (hm : 1 ≤ m) (hM : wd_Nn G m Q ≤ M) : ∀ d (p : List Mv), Mv.bo ∉ p →
    p.length ≤ Q → blk (some .ex) p < d → Pr G m p (X M d true) wd_nm (X M d false) wd_nm := by
  intro d
  induction d with
  | zero => intro p _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ d ih =>
    intro p hb hQ hd
    have hN := (wd_Nn_mono (G := G) (m := m) hQ).trans hM
    refine wd_nd0 p (wd_lvl hm (wd_X_inf M d _) (wd_X_inf M d _) (wd_X_len M d).1 (wd_X_len M d).2
      (Q := Q) (d := d) ?_ p hb hQ (by omega) (2 * M + 1) M M ?_ (by omega) hN hN)
    · intro p hb hQ hd
      have := wd_symm _ (ih (p.map wd_fl) (wd_bo_fl p hb) (by rwa [List.length_map])
        (by rw [show Mv.ex = wd_fl Mv.al from rfl, wd_blk_fl]; exact hd))
      rwa [wd_fl_fl] at this
    · rw [show 2 * M + 1 = M + (M + 1) by ring]

theorem wd_hB {G m Q M : ℕ} (hm : 1 ≤ m) (hM : wd_Nn G m Q ≤ M) (d : ℕ) (p : List Mv) (hb : Mv.bo ∉ p)
    (hQ : p.length ≤ Q) (hd : blk (some .al) p < d) : Pr G m p (X M d false) wd_nm (X M d true) wd_nm := by
  have := wd_symm _ (wd_hA hm hM d (p.map wd_fl) (wd_bo_fl p hb) (by rwa [List.length_map])
    (by rw [show Mv.ex = wd_fl Mv.al from rfl, wd_blk_fl]; exact hd))
  rwa [wd_fl_fl] at this

/-- (a) -/
theorem wd_hier_a {G m Q M : ℕ} (hm : 1 ≤ m) (hM : wd_Nn G m Q ≤ M) (d : ℕ) (p : List Mv)
    (hb : Mv.bo ∉ p) (hQ : p.length ≤ Q) (hs : p.head? ≠ some .al) (hd : blk none p ≤ d) :
    Pr G m p (X M d true) wd_nm (X M d false) wd_nm := by
  cases p with
  | nil =>
    refine wd_nil_nm (by rw [wd_X_inf, wd_X_inf]) ?_
    rw [(wd_X_len M d).1]
    exact ⟨Nat.ModEq.refl _, rfl⟩
  | cons a p =>
    cases a with
    | bo => exact absurd List.mem_cons_self hb
    | al => exact absurd rfl hs
    | ex =>
      refine wd_hA hm hM d _ hb hQ ?_
      simp [blk] at hd ⊢; omega

/-- (b) -/
theorem wd_hier_b {G m Q M : ℕ} (hm : 1 ≤ m) (hM : wd_Nn G m Q ≤ M) (d : ℕ) (p : List Mv)
    (hb : Mv.bo ∉ p) (hQ : p.length ≤ Q) (hs : p.head? ≠ some .ex) (hd : blk none p ≤ d) :
    Pr G m p (X M d false) wd_nm (X M d true) wd_nm := by
  cases p with
  | nil =>
    refine wd_nil_nm (by rw [wd_X_inf, wd_X_inf]) ?_
    rw [(wd_X_len M d).1]
    exact ⟨Nat.ModEq.refl _, rfl⟩
  | cons a p =>
    cases a with
    | bo => exact absurd List.mem_cons_self hb
    | ex => exact absurd rfl hs
    | al =>
      refine wd_hB hm hM d _ hb hQ ?_
      simp [blk] at hd ⊢; omega

/-- (c) -/
theorem wd_hier_c {G m Q M : ℕ} (hm : 1 ≤ m) (hM : wd_Nn G m Q ≤ M) (d : ℕ) (p : List Mv)
    (hb : Mv.bo ∉ p) (hQ : p.length ≤ Q) (hd : blk none p < d) :
    Pr G m p (X M d true) wd_nm (X M d false) wd_nm ∧ Pr G m p (X M d false) wd_nm (X M d true) wd_nm :=
  ⟨wd_hA hm hM d p hb hQ ((wd_blk_le p _).trans_lt hd),
   wd_hB hm hM d p hb hQ ((wd_blk_le p _).trans_lt hd)⟩

/-- the statement below the root -/
theorem wd_inner {G m Q M : ℕ} (hm : 1 ≤ m) (hM : wd_Nn G m Q ≤ M) (d : ℕ) (p : List Mv)
    (hb : Mv.bo ∉ p) (hQ : p.length ≤ Q) (hd : blk (some .ex) p ≤ d) (A B C : ℕ)
    (hA : A ≡ B + (C + 1) [MOD m]) (h1 : wd_Nn G m Q ≤ A) (h2 : wd_Nn G m Q ≤ B) (h3 : wd_Nn G m Q ≤ C) :
    Pr G m p (pw (X M d false) A) wd_nm
      (app (pw (X M d false) B) (app (X M d true) (pw (X M d false) C))) wd_nm :=
  have hN := wd_Nn_mono (G := G) (m := m) hQ
  wd_lvl hm (wd_X_inf M d _) (wd_X_inf M d _) (wd_X_len M d).1 (wd_X_len M d).2
    (Q := Q) (d := d) (fun p hb hQ hd => wd_hB hm hM d p hb hQ hd) p hb hQ hd A B C hA
    (hN.trans h1) (hN.trans h2) (hN.trans h3)

end MO

namespace MO

/-! ### infinite products -/

theorem wd_off_lt (w : ℕ → Wd) {k k' : ℕ} (h : k < k') : off w k + (w k).len ≤ off w k' := by
  induction k' with
  | zero => omega
  | succ n ih =>
    show _ ≤ off w n + (w n).len
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · have := ih h; omega
    · exact le_refl _

theorem wd_off_uniq (w : ℕ → Wd) {k k' i i' : ℕ} (hi : i < (w k).len) (hi' : i' < (w k').len)
    (h : i + off w k = i' + off w k') : k = k' ∧ i = i' := by
  rcases Nat.lt_trichotomy k k' with h1 | h1 | h1
  · have := wd_off_lt w h1; omega
  · subst h1; exact ⟨rfl, by omega⟩
  · have := wd_off_lt w h1; omega

theorem wd_off_ex (w : ℕ → Wd) (hl : ∀ k, 1 ≤ (w k).len) (i : ℕ) :
    ∃ k i0, i0 < (w k).len ∧ i = i0 + off w k := by
  induction i with
  | zero => exact ⟨0, 0, hl 0, rfl⟩
  | succ i ih =>
    obtain ⟨k, i0, h1, h2⟩ := ih
    by_cases h : i0 + 1 < (w k).len
    · exact ⟨k, i0 + 1, h, by omega⟩
    · refine ⟨k + 1, 0, hl _, ?_⟩
      show i + 1 = 0 + (off w k + (w k).len)
      omega

theorem wd_prod_P (w : ℕ → Wd) {k i : ℕ} (hi : i < (w k).len) :
    (prod w).P (i + off w k) ↔ (w k).P i := by
  constructor
  · rintro ⟨k', h1, h2, h3⟩
    have h2' : i + off w k < off w k' + (w k').len := h2
    obtain ⟨h4, _⟩ := wd_off_uniq w hi (show i + off w k - off w k' < (w k').len by omega) (by omega)
    subst h4
    rwa [Nat.add_sub_cancel] at h3
  · intro h
    exact ⟨k, Nat.le_add_left _ _, (show i + off w k < off w k + (w k).len by omega),
      by rwa [Nat.add_sub_cancel]⟩

theorem wd_prod_R (w : ℕ → Wd) {k i : ℕ} (hi : i < (w k).len) :
    (prod w).R (i + off w k) ↔ (w k).R i := by
  constructor
  · rintro ⟨k', h1, h2, h3⟩
    have h2' : i + off w k < off w k' + (w k').len := h2
    obtain ⟨h4, _⟩ := wd_off_uniq w hi (show i + off w k - off w k' < (w k').len by omega) (by omega)
    subst h4
    rwa [Nat.add_sub_cancel] at h3
  · intro h
    exact ⟨k, Nat.le_add_left _ _, (show i + off w k < off w k + (w k).len by omega),
      by rwa [Nat.add_sub_cancel]⟩

theorem wd_prod_E (w : ℕ → Wd) {k k' i j : ℕ} (hi : i < (w k).len) (hj : j < (w k').len) :
    (prod w).E (i + off w k) (j + off w k') ↔ k = k' ∧ (w k).E i j := by
  constructor
  · rintro ⟨l, h1, h2, h3, h4, h5⟩
    have h2' : i + off w k < off w l + (w l).len := h2
    have h4' : j + off w k' < off w l + (w l).len := h4
    obtain ⟨h6, _⟩ := wd_off_uniq w hi (show i + off w k - off w l < (w l).len by omega) (by omega)
    obtain ⟨h7, _⟩ := wd_off_uniq w hj (show j + off w k' - off w l < (w l).len by omega) (by omega)
    subst h6; subst h7
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel] at h5
    exact ⟨rfl, h5⟩
  · rintro ⟨rfl, h⟩
    exact ⟨k, Nat.le_add_left _ _, (show i + off w k < off w k + (w k).len by omega),
      Nat.le_add_left _ _, (show j + off w k < off w k + (w k).len by omega),
      by rwa [Nat.add_sub_cancel, Nat.add_sub_cancel]⟩

/-- every index is used in at most one block -/
def wd_Uq (x : ℕ → Mk) : Prop := ∀ a k k', x k a ≠ none → x k' a ≠ none → k = k'

/-- `z` is the combination of the marks `x k` of the blocks -/
def wd_Cm (w : ℕ → Wd) (x : ℕ → Mk) (z : Mk) : Prop :=
  ∀ a i, z a = some i ↔ ∃ k i0, x k a = some i0 ∧ i = i0 + off w k

/-- a new mark `i0` in block `k0` -/
def wd_pk (k0 i0 : ℕ) (x : ℕ → Mk) : ℕ → Mk := fun k => push (if k = k0 then some i0 else none) (x k)

theorem wd_uq_none {x : ℕ → Mk} (h : wd_Uq x) : wd_Uq (fun k => push none (x k)) := by
  intro a k k' h1 h2
  cases a with
  | zero => exact absurd rfl h1
  | succ a => exact h a k k' h1 h2

theorem wd_uq_pk {x : ℕ → Mk} (h : wd_Uq x) (k0 i0 : ℕ) : wd_Uq (wd_pk k0 i0 x) := by
  intro a k k' h1 h2
  cases a with
  | zero =>
    have e1 : k = k0 := by
      by_contra h3; exact h1 (if_neg h3)
    have e2 : k' = k0 := by
      by_contra h3; exact h2 (if_neg h3)
    rw [e1, e2]
  | succ a => exact h a k k' h1 h2

theorem wd_cm_none {w : ℕ → Wd} {x : ℕ → Mk} {z : Mk} (h : wd_Cm w x z) :
    wd_Cm w (fun k => push none (x k)) (push none z) := by
  intro a i
  cases a with
  | zero =>
    constructor
    · intro h; cases h
    · rintro ⟨k, i0, h, _⟩; cases h
  | succ a => exact h a i

theorem wd_cm_pk {w : ℕ → Wd} {x : ℕ → Mk} {z : Mk} (h : wd_Cm w x z) (k0 i0 : ℕ) :
    wd_Cm w (wd_pk k0 i0 x) (push (some (i0 + off w k0)) z) := by
  intro a i
  cases a with
  | zero =>
    constructor
    · intro h; cases h; exact ⟨k0, i0, if_pos rfl, rfl⟩
    · rintro ⟨k, i1, h, rfl⟩
      have h : (if k = k0 then some i0 else none) = some i1 := h
      by_cases hk : k = k0
      · rw [if_pos hk] at h; cases h; subst hk; rfl
      · rw [if_neg hk] at h; cases h
  | succ a => exact h a i

theorem wd_prod_nil {G m : ℕ} {w w' : ℕ → Wd} (hw : ∀ k, (w k).inf = false)
    (hw' : ∀ k, (w' k).inf = false) {x y : ℕ → Mk} {z z' : Mk} (hx : wd_Uq x) (hz : wd_Cm w x z)
    (hz' : wd_Cm w' y z') (h : ∀ k, Bs G m (w k) (x k) (w' k) (y k)) : Bs G m (prod w) z (prod w') z' := by
  have hoff : ∀ k, off w k ≡ off w' k [MOD m] ∧ min (off w k) G = min (off w' k) G := by
    intro k
    induction k with
    | zero => exact ⟨Nat.ModEq.refl _, rfl⟩
    | succ k ih =>
      obtain ⟨h1, h2⟩ := (h k).len (hw k)
      refine ⟨Nat.ModEq.add ih.1 h1, ?_⟩
      show min (off w k + (w k).len) G = min (off w' k + (w' k).len) G
      omega
  have hgap : ∀ k n, off w (k + 1) ≤ off w (k + 1 + n) ∧ off w' (k + 1) ≤ off w' (k + 1 + n) ∧
      min (off w (k + 1 + n) - off w (k + 1)) G = min (off w' (k + 1 + n) - off w' (k + 1)) G := by
    intro k n
    induction n with
    | zero => exact ⟨le_refl _, le_refl _, by simp⟩
    | succ n ih =>
      obtain ⟨h1, h2⟩ := (h (k + 1 + n)).len (hw _)
      have e1 : off w (k + 1 + (n + 1)) = off w (k + 1 + n) + (w (k + 1 + n)).len := rfl
      have e2 : off w' (k + 1 + (n + 1)) = off w' (k + 1 + n) + (w' (k + 1 + n)).len := rfl
      rw [e1, e2]
      omega
  have hget : ∀ a i j, z a = some i → z' a = some j → ∃ k i0 j0, x k a = some i0 ∧ y k a = some j0 ∧
      i = i0 + off w k ∧ j = j0 + off w' k ∧ i0 < (w k).len ∧ j0 < (w' k).len := by
    intro a i j hi hj
    obtain ⟨k, i0, h1, rfl⟩ := (hz a i).1 hi
    obtain ⟨k', j0, h2, rfl⟩ := (hz' a j).1 hj
    have h3 : k = k' := hx a k k' (by rw [h1]; simp) (by
      intro h4; rw [((h k').none a).1 h4] at h2; cases h2)
    subst h3
    obtain ⟨a1, a2, _⟩ := (h k).one a i0 j0 h1 h2
    exact ⟨k, i0, j0, h1, h2, rfl, rfl, wd_dom_lt (hw k) a1, wd_dom_lt (hw' k) a2⟩
  refine Bs.mk rfl (fun hh => by cases hh) ?_ ?_ ?_
  · intro a
    constructor
    · intro h1
      cases h2 : z' a with
      | none => rfl
      | some j =>
        obtain ⟨k, j0, h3, _⟩ := (hz' a j).1 h2
        cases h4 : x k a with
        | none => rw [((h k).none a).1 h4] at h3; cases h3
        | some i0 =>
          rw [(hz a _).2 ⟨k, i0, h4, rfl⟩] at h1; cases h1
    · intro h1
      cases h2 : z a with
      | none => rfl
      | some j =>
        obtain ⟨k, j0, h3, _⟩ := (hz a j).1 h2
        cases h4 : y k a with
        | none => rw [((h k).none a).2 h4] at h3; cases h3
        | some i0 =>
          rw [(hz' a _).2 ⟨k, i0, h4, rfl⟩] at h1; cases h1
  · intro a i j hi hj
    obtain ⟨k, i0, j0, h1, h2, rfl, rfl, hi0, hj0⟩ := hget a i j hi hj
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := (h k).one a i0 j0 h1 h2
    have := (hoff k).2
    refine ⟨Or.inl rfl, Or.inl rfl, Nat.ModEq.add a3 (hoff k).1, by omega, fun hh => (by cases hh), ?_, ?_⟩
    · rw [wd_prod_P w hi0, wd_prod_P w' hj0, a6]
    · rw [wd_prod_R w hi0, wd_prod_R w' hj0, a7]
  · intro a b i i' j j' hi hi' hj hj'
    obtain ⟨k, i0, j0, h1, h2, rfl, rfl, hi0, hj0⟩ := hget a i j hi hj
    obtain ⟨k', i1, j1, h1', h2', rfl, rfl, hi1, hj1⟩ := hget b i' j' hi' hj'
    rw [wd_prod_E w hi0 hi1, wd_prod_E w' hj0 hj1]
    rcases Nat.lt_trichotomy k k' with hk | hk | hk
    · refine ⟨?_, by simp [Nat.ne_of_lt hk]⟩
      obtain ⟨n, rfl⟩ : ∃ n, k' = k + 1 + n := ⟨k' - (k + 1), by omega⟩
      obtain ⟨g1, g2, g3⟩ := hgap k n
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := (h k).one a i0 j0 h1 h2
      obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := (h _).one b i1 j1 h1' h2'
      have a5 := a5 (hw k)
      have e1 : off w (k + 1) = off w k + (w k).len := rfl
      have e2 : off w' (k + 1) = off w' k + (w' k).len := rfl
      omega
    · subst hk
      obtain ⟨f1, f2⟩ := (h k).two a b i0 i1 j0 j1 h1 h1' h2 h2'
      exact ⟨by omega, by rw [f2]⟩
    · refine ⟨?_, by simp [Nat.ne_of_gt hk]⟩
      have g1 := wd_off_lt w hk
      have g2 := wd_off_lt w' hk
      omega

theorem wd_prod {G m : ℕ} {w w' : ℕ → Wd} (hw : ∀ k, (w k).inf = false)
    (hw' : ∀ k, (w' k).inf = false) (hl : ∀ k, 1 ≤ (w k).len) (hl' : ∀ k, 1 ≤ (w' k).len)
    (p : List Mv) : ∀ {x y : ℕ → Mk} {z z' : Mk}, wd_Uq x → wd_Cm w x z → wd_Cm w' y z' →
    (∀ k, Pr G m p (w k) (x k) (w' k) (y k)) → Pr G m p (prod w) z (prod w') z' := by
  induction p with
  | nil =>
    intro x y z z' hx hz hz' h
    exact wd_prod_nil hw hw' hx hz hz' h
  | cons a p ih =>
    intro x y z z' hx hz hz' h
    have h := fun k => wd_cons.1 (h k)
    have key : ∀ k0 i0 j0, Pr G m p (w k0) (push (some i0) (x k0)) (w' k0) (push (some j0) (y k0)) →
        Pr G m p (prod w) (push (some (i0 + off w k0)) z) (prod w') (push (some (j0 + off w' k0)) z') := by
      intro k0 i0 j0 h1
      refine ih (wd_uq_pk hx k0 i0) (wd_cm_pk hz k0 i0) (wd_cm_pk hz' k0 j0) (fun k => ?_)
      by_cases hk : k = k0
      · subst hk
        simp only [wd_pk, if_true]
        exact h1
      · simp only [wd_pk, if_neg hk]
        exact (h k).1
    rw [wd_cons]
    refine ⟨ih (wd_uq_none hx) (wd_cm_none hz) (wd_cm_none hz') (fun k => (h k).1), ?_, ?_⟩
    · intro ha i _
      obtain ⟨k0, i0, hi0, rfl⟩ := wd_off_ex w hl i
      obtain ⟨j0, _, hh⟩ := (h k0).2.1 ha i0 (Or.inr hi0)
      exact ⟨_, Or.inl rfl, key k0 i0 j0 hh⟩
    · intro ha i _
      obtain ⟨k0, i0, hi0, rfl⟩ := wd_off_ex w' hl' i
      obtain ⟨j0, _, hh⟩ := (h k0).2.2 ha i0 (Or.inr hi0)
      exact ⟨_, Or.inl rfl, key k0 j0 i0 hh⟩

/-! ### the separating formula -/

def sepW (W : Wd) : ℕ → ℕ → Prop
  | 0, i => W.P i
  | n + 1, i => ∀ j, W.E i j → ¬ sepW W n j

/-- edges and roots stay inside the word -/
def wd_Wf (u : Wd) : Prop := (∀ i j, u.E i j → j < u.len) ∧ ∀ i, u.R i → i < u.len

theorem wd_emb {s : ℕ} {u W : Wd} (hwf : wd_Wf u) (hP : ∀ i, i < u.len → (W.P (i + s) ↔ u.P i))
    (hE : ∀ i, i < u.len → ∀ j, W.E (i + s) j ↔ ∃ j0, j = j0 + s ∧ u.E i j0) :
    ∀ n i, i < u.len → (sepW W n (i + s) ↔ sepW u n i) := by
  intro n
  induction n with
  | zero => exact hP
  | succ n ih =>
    intro i hi
    constructor
    · intro h j0 he hs
      exact h (j0 + s) ((hE i hi _).2 ⟨j0, rfl, he⟩) ((ih j0 (hwf.1 _ _ he)).2 hs)
    · intro h j he hs
      obtain ⟨j0, rfl, he'⟩ := (hE i hi _).1 he
      exact h j0 he' ((ih j0 (hwf.1 _ _ he')).1 hs)

theorem wd_sep_l {u v : Wd} (hwf : wd_Wf u) (n : ℕ) {i : ℕ} (hi : i < u.len) :
    sepW (app u v) n i ↔ sepW u n i := by
  refine wd_emb (s := 0) hwf (fun i hi => ?_) (fun i hi j => ?_) n i hi
  · constructor
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact h
      · exact absurd hi (Nat.not_lt.mpr h)
    · intro h; exact Or.inl ⟨hi, h⟩
  · constructor
    · rintro (⟨_, _, h⟩ | ⟨h, _⟩)
      · exact ⟨j, rfl, h⟩
      · exact absurd hi (Nat.not_lt.mpr h)
    · rintro ⟨j0, rfl, h⟩; exact Or.inl ⟨hi, hwf.1 _ _ h, h⟩

theorem wd_sep_r {u v : Wd} (hwf : wd_Wf v) (n : ℕ) {i : ℕ} (hi : i < v.len) :
    sepW (app u v) n (i + u.len) ↔ sepW v n i := by
  refine wd_emb (s := u.len) hwf (fun i hi => ?_) (fun i hi j => ?_) n i hi
  · constructor
    · rintro (⟨h, _⟩ | ⟨_, h⟩)
      · omega
      · rwa [Nat.add_sub_cancel] at h
    · intro h; exact Or.inr ⟨by omega, by rwa [Nat.add_sub_cancel]⟩
  · constructor
    · rintro (⟨h, _⟩ | ⟨_, h2, h⟩)
      · omega
      · exact ⟨j - u.len, by omega, by rwa [Nat.add_sub_cancel] at h⟩
    · rintro ⟨j0, rfl, h⟩
      exact Or.inr ⟨by omega, by omega, by rwa [Nat.add_sub_cancel, Nat.add_sub_cancel]⟩

theorem wd_sep_nd {u : Wd} (hwf : wd_Wf u) (n : ℕ) {i : ℕ} (hi : i < u.len) :
    sepW (nd u) n (i + 1) ↔ sepW u n i := by
  refine wd_emb (s := 1) hwf (fun i hi => ?_) (fun i hi j => ?_) n i hi
  · constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨by omega, h⟩
  · constructor
    · rintro (⟨h, _⟩ | ⟨_, h2, h⟩)
      · omega
      · exact ⟨j - 1, by omega, h⟩
    · rintro ⟨j0, rfl, h⟩
      exact Or.inr ⟨by omega, by omega, h⟩

theorem wd_sep_prod {w : ℕ → Wd} {k : ℕ} (hwf : wd_Wf (w k)) (n : ℕ) {i : ℕ} (hi : i < (w k).len) :
    sepW (prod w) n (i + off w k) ↔ sepW (w k) n i := by
  refine wd_emb (s := off w k) hwf (fun i hi => wd_prod_P w hi) (fun i hi j => ?_) n i hi
  constructor
  · rintro ⟨l, h1, h2, h3, h4, h5⟩
    have h2' : i + off w k < off w l + (w l).len := h2
    obtain ⟨h6, _⟩ := wd_off_uniq w hi (show i + off w k - off w l < (w l).len by omega) (by omega)
    subst h6
    rw [Nat.add_sub_cancel] at h5
    exact ⟨j - off w k, by omega, h5⟩
  · rintro ⟨j0, rfl, h⟩
    exact (wd_prod_E w hi (hwf.1 _ _ h)).2 ⟨rfl, h⟩

theorem wd_wf_app {u v : Wd} (hu : wd_Wf u) (hv : wd_Wf v) : wd_Wf (app u v) := by
  constructor
  · rintro i j (⟨_, _, h⟩ | ⟨_, h2, h⟩)
    · have := hu.1 _ _ h; show j < u.len + v.len; omega
    · have := hv.1 _ _ h; show j < u.len + v.len; omega
  · rintro i (⟨_, h⟩ | ⟨_, h⟩)
    · have := hu.2 _ h; show i < u.len + v.len; omega
    · have := hv.2 _ h; show i < u.len + v.len; omega

theorem wd_wf_pw {u : Wd} (hu : wd_Wf u) (n : ℕ) : wd_Wf (pw u n) := by
  induction n with
  | zero => exact ⟨fun _ _ h => h.elim, fun _ h => h.elim⟩
  | succ n ih => exact wd_wf_app hu ih

theorem wd_wf_nd {u : Wd} (hu : wd_Wf u) : wd_Wf (nd u) := by
  constructor
  · rintro i j (⟨_, _, h⟩ | ⟨_, h2, h⟩)
    · have := hu.2 _ h; show j < u.len + 1; omega
    · have := hu.1 _ _ h; show j < u.len + 1; omega
  · rintro i h
    have h : i = 0 := h
    show i < u.len + 1; omega

theorem wd_wf_X (M d : ℕ) : ∀ b, wd_Wf (X M d b) := by
  induction d with
  | zero =>
    intro b
    refine ⟨fun _ _ h => h.elim, fun i h => ?_⟩
    have h : i = 0 := h
    show i < 1; omega
  | succ d ih =>
    intro b
    cases b
    · exact wd_wf_nd (wd_wf_app (wd_wf_pw (ih _) _) (wd_wf_app (ih _) (wd_wf_pw (ih _) _)))
    · exact wd_wf_nd (wd_wf_pw (ih _) _)

theorem wd_X_R (M d : ℕ) (b : Bool) (i : ℕ) : (X M d b).R i ↔ i = 0 := by
  cases d <;> cases b <;> exact Iff.rfl

theorem wd_X_pos (M d : ℕ) (b : Bool) : 0 < (X M d b).len := by
  cases b
  · exact (wd_X_len M d).2
  · rw [(wd_X_len M d).1]; exact (wd_X_len M d).2

theorem wd_ar_pw {u : Wd} (hu : wd_Wf u) (k : ℕ) (h : ∀ i, u.R i → ¬ sepW u k i) (n : ℕ) :
    ∀ i, (pw u n).R i → ¬ sepW (pw u n) k i := by
  induction n with
  | zero => intro i h; exact h.elim
  | succ n ih =>
    rintro i (⟨h1, h2⟩ | ⟨h1, h2⟩) hs
    · exact h i h2 ((wd_sep_l hu k h1).1 hs)
    · have h3 := (wd_wf_pw hu n).2 _ h2
      have h4 := wd_sep_r (u := u) (wd_wf_pw hu n) k h3
      rw [Nat.sub_add_cancel h1] at h4
      exact ih _ h2 (h4.1 hs)

theorem wd_sep_X (M d : ℕ) : sepW (X M d true) d 0 ∧ ¬ sepW (X M d false) d 0 := by
  induction d with
  | zero =>
    refine ⟨⟨rfl, rfl⟩, ?_⟩
    rintro ⟨_, h⟩; cases h
  | succ d ih =>
    have hF := wd_wf_X M d false
    have hT := wd_wf_X M d true
    constructor
    · rintro j (⟨_, h1, h2⟩ | ⟨h1, _⟩) hs
      · obtain ⟨j, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
        refine wd_ar_pw hF d (fun i hi => ?_) (2 * M + 1) j h2
          ((wd_sep_nd (wd_wf_pw hF _) d ((wd_wf_pw hF _).2 _ h2)).1 hs)
        rw [(wd_X_R M d false i).1 hi]; exact ih.2
      · omega
    · intro h
      have hW := wd_wf_app hT (wd_wf_pw hF M)
      have hp := wd_X_pos M d true
      have h1 : 0 < (app (X M d true) (pw (X M d false) M)).len := by
        show 0 < (X M d true).len + _; omega
      have h2 : 0 + (pw (X M d false) M).len <
          (app (pw (X M d false) M) (app (X M d true) (pw (X M d false) M))).len := by
        show _ < (pw (X M d false) M).len + (app (X M d true) (pw (X M d false) M)).len; omega
      refine h (0 + (pw (X M d false) M).len + 1) (Or.inl ⟨rfl, by omega, ?_⟩) ?_
      · refine Or.inr ⟨by omega, ?_⟩
        rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
        exact Or.inl ⟨hp, (wd_X_R M d true 0).2 rfl⟩
      · exact (wd_sep_nd (wd_wf_app (wd_wf_pw hF M) hW) d h2).2
          ((wd_sep_r hW d h1).2 ((wd_sep_l hT d hp).2 ih.1))

/-! ### the final statement -/

/-- roots of `T_n` and `F_n` cannot be told apart by few blocks -/
theorem wd_roots {G m Q M : ℕ} (hm : 1 ≤ m) (hM : wd_Nn G m Q ≤ M) (n : ℕ) (p : List Mv)
    (hb : Mv.bo ∉ p) (hQ : p.length ≤ Q) (hd : blk none p < n) :
    Pr G m p (X M n true) (push (some 0) wd_nm) (X M n false) (push (some 0) wd_nm) := by
  cases n with
  | zero => exact absurd hd (Nat.not_lt_zero _)
  | succ n =>
    refine wd_nd_root p (wd_inner hm hM n p hb hQ ?_ (2 * M + 1) M M ?_ (by omega) hM hM)
    · have := wd_blk_le p .ex; omega
    · rw [show 2 * M + 1 = M + (M + 1) by ring]

theorem wd_loc {G m Q M : ℕ} (hm : 1 ≤ m) (hM : wd_Nn G m (Q + 1) ≤ M) (n D : ℕ) :
    ∃ i j, i < (X M (n + 1 + D) false).len ∧ j < (X M (n + 1 + D) false).len ∧
      sepW (X M (n + 1 + D) false) n i ∧ ¬ sepW (X M (n + 1 + D) false) n j ∧
      ∀ p, Mv.bo ∉ p → p.length ≤ Q → blk none p < n →
        Pr G m p (X M (n + 1 + D) false) (push (some i) wd_nm)
          (X M (n + 1 + D) false) (push (some j) wd_nm) := by
  have hM0 : wd_Nn G m Q ≤ M := (wd_Nn_mono (Nat.le_succ _)).trans hM
  induction D with
  | zero =>
    have hF := wd_wf_X M n false
    have hT := wd_wf_X M n true
    have hpF := wd_X_pos M n false
    have hpT := wd_X_pos M n true
    have hiF := wd_X_inf M n false
    have hiT := wd_X_inf M n true
    obtain ⟨e, he, hs, hl⟩ := wd_small (G := G) hm Q M
    have hl := hl hM0
    have hM' := hM
    simp only [wd_Nn] at hM'
    obtain ⟨f, hf⟩ : ∃ f, M = e + (f + 1) := ⟨M - 1 - e, by omega⟩
    have hf0 : wd_Nn G m Q ≤ f := by omega
    have eqW : app (pw (X M n false) M) (app (X M n true) (pw (X M n false) M)) =
        app (pw (X M n false) e) (app (X M n false) (app (pw (X M n false) f)
          (app (X M n true) (pw (X M n false) M)))) := by
      have := wd_re1 (X M n false) (X M n true) e f M
      rwa [← hf] at this
    have hX : X M (n + 1 + 0) false =
      nd (app (pw (X M n false) M) (app (X M n true) (pw (X M n false) M))) := rfl
    have w1 := wd_wf_app hT (wd_wf_pw hF M)
    have w2 := wd_wf_app hF (wd_wf_app (wd_wf_pw hF f) w1)
    have l1 : 0 < (app (X M n true) (pw (X M n false) M)).len := by
      show 0 < (X M n true).len + _; omega
    have l2 : 0 < (app (X M n false) (app (pw (X M n false) f)
          (app (X M n true) (pw (X M n false) M)))).len := by
      show 0 < (X M n false).len + _; omega
    have l3 : 0 + (pw (X M n false) M).len <
        (app (pw (X M n false) M) (app (X M n true) (pw (X M n false) M))).len := by
      show _ < (pw (X M n false) M).len + (app (X M n true) (pw (X M n false) M)).len; omega
    have l4 : 0 + (pw (X M n false) e).len <
        (app (pw (X M n false) M) (app (X M n true) (pw (X M n false) M))).len := by
      rw [eqW]
      show _ < (pw (X M n false) e).len + (app (X M n false) (app (pw (X M n false) f)
          (app (X M n true) (pw (X M n false) M)))).len
      omega
    have w3 := wd_wf_app (wd_wf_pw hF M) w1
    rw [hX]
    refine ⟨0 + (pw (X M n false) M).len + 1, 0 + (pw (X M n false) e).len + 1,
      Nat.succ_lt_succ l3, Nat.succ_lt_succ l4, ?_, ?_, ?_⟩
    · exact (wd_sep_nd w3 n l3).2 ((wd_sep_r w1 n l1).2 ((wd_sep_l hT n hpT).2 (wd_sep_X M n).1))
    · intro h
      have h := (wd_sep_nd w3 n l4).1 h
      rw [eqW] at h
      exact (wd_sep_X M n).2 ((wd_sep_l hF n hpF).1 ((wd_sep_r w2 n l2).1 h))
    · intro p hb hQ hd
      have hN := wd_Nn_mono (G := G) (m := m) hQ
      have h1 := wd_mid p (wd_pw_inf hiF M) (wd_pw_inf hiF e) hiT hiF
        (wd_pow hm hiF hpF p M e (wd_cl_mono hQ he))
        (wd_roots hm hM0 n p hb hQ hd)
        (wd_inner hm hM0 n p hb hQ (by have := wd_blk_le p .ex; omega) M f M (by
          have h2 : e + (f + 1) ≡ e + 0 [MOD m] := by rw [← hf]; exact he.1
          have h3 := Nat.ModEq.add_left_cancel' e h2
          have h4 := (h3.symm).add_left M
          rw [show f + (M + 1) = M + (f + 1) by omega]
          exact h4) hM0 hf0 hM0)
      rw [← eqW] at h1
      exact wd_nd_one p h1
  | succ D ih =>
    obtain ⟨i, j, hi, hj, h1, h2, h3⟩ := ih
    obtain ⟨f, hf⟩ : ∃ f, M = 0 + (f + 1) := ⟨M - 1, by simp only [wd_Nn] at hM; omega⟩
    have eqW : app (pw (X M (n + 1 + D) false) M) (app (X M (n + 1 + D) true)
        (pw (X M (n + 1 + D) false) M)) = app (pw (X M (n + 1 + D) false) 0)
        (app (X M (n + 1 + D) false) (app (pw (X M (n + 1 + D) false) f)
          (app (X M (n + 1 + D) true) (pw (X M (n + 1 + D) false) M)))) := by
      have := wd_re1 (X M (n + 1 + D) false) (X M (n + 1 + D) true) 0 f M
      rwa [← hf] at this
    have hX : X M (n + 1 + (D + 1)) false =
      nd (app (pw (X M (n + 1 + D) false) M) (app (X M (n + 1 + D) true)
        (pw (X M (n + 1 + D) false) M))) := rfl
    have hF := wd_wf_X M (n + 1 + D) false
    have hT := wd_wf_X M (n + 1 + D) true
    have hiF := wd_X_inf M (n + 1 + D) false
    rw [hX, eqW]
    generalize X M (n + 1 + D) false = F at *
    generalize X M (n + 1 + D) true = T at *
    have w1 := wd_wf_app (wd_wf_pw hF f) (wd_wf_app hT (wd_wf_pw hF M))
    have w2 := wd_wf_app hF w1
    have w3 := wd_wf_app (wd_wf_pw hF 0) w2
    have l1 : ∀ i, i < F.len → i < (app F (app (pw F f) (app T (pw F M)))).len := by
      intro i hi; show i < F.len + _; omega
    have l2 : ∀ i, i < F.len → i + (pw F 0).len <
        (app (pw F 0) (app F (app (pw F f) (app T (pw F M))))).len := by
      intro i hi
      have := l1 i hi
      show _ < (pw F 0).len + (app F (app (pw F f) (app T (pw F M)))).len; omega
    have l3 : ∀ i, i < F.len → (sepW (nd (app (pw F 0) (app F (app (pw F f) (app T (pw F M)))))) n
        (i + (pw F 0).len + 1) ↔ sepW F n i) := fun i hi =>
      (wd_sep_nd w3 n (l2 i hi)).trans ((wd_sep_r w2 n (l1 i hi)).trans (wd_sep_l hF n hi))
    refine ⟨i + (pw F 0).len + 1, j + (pw F 0).len + 1, Nat.succ_lt_succ (l2 i hi),
      Nat.succ_lt_succ (l2 j hj), (l3 i hi).2 h1, fun h => h2 ((l3 j hj).1 h), ?_⟩
    intro p hb hQ hd
    exact wd_nd_one p (wd_mid p (wd_pw_inf hiF 0) (wd_pw_inf hiF 0) hiF hiF (wd_refl_nm p _)
      (h3 p hb hQ hd) (wd_refl_nm p _))

theorem wd_hier (n Q G m : ℕ) (hm : 1 ≤ m) : ∃ i j : ℕ, sepW Om n i ∧ ¬ sepW Om n j ∧
    ∀ p : List Mv, Mv.bo ∉ p → p.length ≤ Q → blk none p < n →
      Pr G m p Om (push (some i) (push (some 0) fun _ => none))
        Om (push (some j) (push (some 0) fun _ => none)) := by
  obtain ⟨k, hk0, hk1, hk2⟩ : ∃ k : ℕ, k ≠ 0 ∧ wd_Nn G m (Q + 1) ≤ k.factorial ∧ n + 1 ≤ k.factorial := by
    have := Nat.self_le_factorial (n + 1 + wd_Nn G m (Q + 1))
    exact ⟨n + 1 + wd_Nn G m (Q + 1), by omega, by omega, by omega⟩
  obtain ⟨i, j, hi, hj, h1, h2, h3⟩ := wd_loc hm hk1 n (k.factorial - (n + 1))
  rw [show n + 1 + (k.factorial - (n + 1)) = k.factorial by omega] at hi hj h1 h2 h3
  have hwf : wd_Wf (bl k) := wd_wf_X _ _ _
  refine ⟨i + off bl k, j + off bl k, (wd_sep_prod (w := bl) hwf n hi).2 h1,
    fun h => h2 ((wd_sep_prod (w := bl) hwf n hj).1 h), ?_⟩
  intro p hb hQ hd
  have hinf : ∀ l, (bl l).inf = false := fun l => wd_X_inf _ _ _
  have hlen : ∀ l, 1 ≤ (bl l).len := fun l => wd_X_pos _ _ _
  have u0 : wd_Uq (fun _ => wd_nm) := fun _ _ _ h => absurd rfl h
  have c0 : wd_Cm bl (fun _ => wd_nm) wd_nm := by
    intro a i
    constructor
    · intro h; cases h
    · rintro ⟨_, _, h, _⟩; cases h
  refine wd_prod hinf hinf hlen hlen p (wd_uq_pk (wd_uq_pk u0 0 0) k i)
    (wd_cm_pk (wd_cm_pk c0 0 0) k i) (wd_cm_pk (wd_cm_pk c0 0 0) k j) (fun l => ?_)
  by_cases hl : l = k
  · subst hl
    simp only [wd_pk, if_true, if_neg hk0, wd_push_nm]
    exact h3 p hb hQ hd
  · simp only [wd_pk, if_neg hl]
    refine wd_refl p (fun a => ?_)
    match a with
    | 0 => exact wd_ok_none _
    | 1 =>
      show (bl l).ok (if l = 0 then some 0 else none)
      split
      · exact wd_ok_some.2 (Or.inr (hlen l))
      · exact wd_ok_none _
    | a + 2 => exact wd_ok_none _

end MO


namespace MO
namespace cp_V
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-483443.R2.H1.lean (via LTS Wiki)
open FirstOrder FirstOrder.Language
lemma primrec_or {α : Type} [Primcodable α] {f g : α→Bool}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a || g a) :=
  (Primrec.cond hf (Primrec.const true) hg).of_eq fun a => by
    cases f a <;> cases g a <;> rfl
lemma primrec_list_any {α β : Type} [Primcodable α] [Primcodable β] {f : α→List β} {g : α→β→Bool} (hf : Primrec f) (hg : Primrec₂ g) : Primrec (fun a => (f a).any (g a)) := by
  have hs : Primrec₂ (fun (a : α) (s : Bool×β) => s.1 || g a s.2) :=
    primrec_or (Primrec.fst.comp Primrec.snd) (hg.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
  exact (Primrec.list_foldl hf (Primrec.const false) hs).of_eq fun a => by
    have : ∀ (l : List β) (c : Bool), l.foldl (fun b x => b || g a x) c = (c || l.any (g a)) := by
      intro l;induction l with
      | nil => intro c;simp
      | cons x xs ih => intro c;simp [ih,Bool.or_assoc]
    simp [this]
abbrev VState := Bool × ℕ × ℕ × List ℕ
def hasArityId (tbl : List (List ℕ)) (k id : ℕ) : Bool :=
  tbl.any (fun r => decide (r.length = 3) && decide (r.getD 0 0 = k) && decide (r.getD 1 0 = id))
def stepV (funTbl relTbl : List (List ℕ)) (st : VState) (tok : ℕ) : VState :=
  let ok := st.1
  let phase := st.2.1
  let k := st.2.2.1
  let stk := st.2.2.2
  if !ok then (false,0,0,[])
  else
    match stk with
    | [] => (false,0,0,[])
    | top :: rest =>
        let d := top / 2
        let isF := top % 2
        if phase == 0 then
          if isF == 0 then
            if tok == 0 then (true,1,0,stk)
            else if tok == 1 then (true,2,0,stk)
            else (false,0,0,[])
          else
            if tok == 0 then (true,0,0,rest)
            else if tok == 1 then (true,0,0,(2 * d) :: (2 * d) :: rest)
            else if tok == 2 then (true,4,0,stk)
            else if tok == 3 then (true,0,0,(2 * d + 1) :: (2 * d + 1) :: rest)
            else if tok == 4 then (true,0,0,(2 * (d + 1) + 1) :: rest)
            else (false,0,0,[])
        else if phase == 1 then
          if tok < d then (true,0,0,rest) else (false,0,0,[])
        else if phase == 2 then
          (true,3,tok,stk)
        else if phase == 3 then
          if hasArityId funTbl k tok then (true,0,0,List.replicate k (2 * d) ++ rest)
          else (false,0,0,[])
        else if phase == 4 then
          (true,5,tok,stk)
        else if phase == 5 then
          if hasArityId relTbl k tok then (true,0,0,List.replicate k (2 * d) ++ rest)
          else (false,0,0,[])
        else (false,0,0,[])
def runV (funTbl relTbl : List (List ℕ)) (stk : List ℕ) (code : List ℕ) : VState :=
  code.foldl (stepV funTbl relTbl) (true,0,0,stk)
def isValidSentCode (funTbl relTbl : List (List ℕ)) (code : List ℕ) : Bool :=
  let st := runV funTbl relTbl [1] code
  st.1 && (st.2.1 == 0) && st.2.2.2.isEmpty
lemma runV_false (funTbl relTbl : List (List ℕ)) (code : List ℕ) :
    (code.foldl (stepV funTbl relTbl) (false,0,0,[])).1 = false := by
  induction code with
  | nil => rfl
  | cons a as ih =>
      simp only [List.foldl_cons,stepV,Bool.not_false,ite_true]
      exact ih
lemma runV_append (funTbl relTbl : List (List ℕ)) (stk : List ℕ) (c₁ c₂ : List ℕ) :
    runV funTbl relTbl stk (c₁ ++ c₂) =
      c₂.foldl (stepV funTbl relTbl) (runV funTbl relTbl stk c₁) := by
  simp [runV,List.foldl_append]
lemma primrec_list_replicate_nat : Primrec₂ (fun (n x : ℕ) => List.replicate n x) := by
  have hrep : ∀ (n x : ℕ),List.replicate n x = (List.range n).foldl (fun acc _ => x :: acc) [] := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih =>
        rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,← ih,
            List.replicate_succ]
  have hstep : Primrec₂ (fun (a : ℕ × ℕ) (s : List ℕ × ℕ) => a.2 :: s.1) :=
    Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  exact (Primrec.list_foldl (Primrec.list_range.comp Primrec.fst) (Primrec.const []) hstep).of_eq
    fun ⟨n,x⟩ => (hrep n x).symm
lemma primrec_getD_zero (k : ℕ) : Primrec (fun (r : List ℕ) => r.getD k 0) :=
  (Primrec.option_casesOn (Primrec.list_getElem?.comp Primrec.id (Primrec.const k))
    (Primrec.const 0)
    (Primrec₂.right : Primrec₂ fun (_ : List ℕ) (n : ℕ) => n)).of_eq fun r => by
      simp only [List.getD_eq_getElem?_getD,id_eq]
      cases r[k]? <;> rfl
lemma primrec_hasArityId (tbl : List (List ℕ)) :
    Primrec₂ (fun (k id : ℕ) => hasArityId tbl k id) := by
  unfold hasArityId
  have hpred : Primrec₂ (fun (a : ℕ × ℕ) (r : List ℕ) =>
      decide (r.length = 3) && decide (r.getD 0 0 = a.1) && decide (r.getD 1 0 = a.2)) := by
    have h1 : Primrec (fun (p : (ℕ × ℕ) × List ℕ) => decide (p.2.length = 3)) :=
      (Primrec.eq (α := ℕ)).decide.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 3)
    have h2 : Primrec (fun (p : (ℕ × ℕ) × List ℕ) => decide (p.2.getD 0 0 = p.1.1)) :=
      (Primrec.eq (α := ℕ)).decide.comp ((primrec_getD_zero 0).comp Primrec.snd) (Primrec.fst.comp Primrec.fst)
    have h3 : Primrec (fun (p : (ℕ × ℕ) × List ℕ) => decide (p.2.getD 1 0 = p.1.2)) :=
      (Primrec.eq (α := ℕ)).decide.comp ((primrec_getD_zero 1).comp Primrec.snd) (Primrec.snd.comp Primrec.fst)
    exact (Primrec.cond (Primrec.cond h1 h2 (Primrec.const false)) h3 (Primrec.const false)).of_eq
      fun p => by
        dsimp only
        cases decide (p.2.length = 3) <;> cases decide (p.2.getD 0 0 = p.1.1) <;>
        cases decide (p.2.getD 1 0 = p.1.2) <;> rfl
  exact primrec_list_any (Primrec.const tbl) hpred
lemma primrec_stepV (funTbl relTbl : List (List ℕ)) :
    Primrec₂ (stepV funTbl relTbl) := by
  let Q := VState × ℕ
  have hok : Primrec (fun (q : Q) => q.1.1) := Primrec.fst.comp Primrec.fst
  have hph : Primrec (fun (q : Q) => q.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hk : Primrec (fun (q : Q) => q.1.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hstk : Primrec (fun (q : Q) => q.1.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have htok : Primrec (fun (q : Q) => q.2) := Primrec.snd
  have hfail : Primrec (fun (_ : Q) => ((false,0,0,[]) : VState)) := Primrec.const (false,0,0,[])
  have hhead : Primrec (fun (q : Q) => q.1.2.2.2.head?) := Primrec.list_head?.comp hstk
  have hrest : Primrec (fun (q : Q) => q.1.2.2.2.tail) := Primrec.list_tail.comp hstk
  have htop : Primrec (fun (q : Q) => q.1.2.2.2.head?.getD 0) :=
    (Primrec.option_casesOn hhead (Primrec.const 0)
      (Primrec₂.right : Primrec₂ fun (_ : Q) (n : ℕ) => n)).of_eq fun q => by
        cases q.1.2.2.2.head? <;> rfl
  have hd : Primrec (fun (q : Q) => q.1.2.2.2.head?.getD 0 / 2) :=
    Primrec.nat_div.comp htop (Primrec.const 2)
  have h2d : Primrec (fun (q : Q) => 2 * (q.1.2.2.2.head?.getD 0 / 2)) :=
    Primrec.nat_mul.comp (Primrec.const 2) hd
  have h2d1 : Primrec (fun (q : Q) => 2 * (q.1.2.2.2.head?.getD 0 / 2) + 1) :=
    Primrec.succ.comp h2d
  have h2ds1 : Primrec (fun (q : Q) => 2 * (q.1.2.2.2.head?.getD 0 / 2 + 1) + 1) :=
    Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp hd))
  have hisF : Primrec (fun (q : Q) => q.1.2.2.2.head?.getD 0 % 2) :=
    Primrec.nat_mod.comp htop (Primrec.const 2)
  have mkSt {p : Q→ℕ} {kv : Q→ℕ} {s : Q→List ℕ}
      (hp : Primrec p) (hkv : Primrec kv) (hs : Primrec s) :
      Primrec (fun (q : Q) => ((true,p q,kv q,s q) : VState)) :=
    Primrec.pair (Primrec.const true) (Primrec.pair hp (Primrec.pair hkv hs))
  have hcond {c : Q→Bool} {t f : Q→VState} (hc : Primrec c) (ht : Primrec t) (hf : Primrec f) :
      Primrec (fun (q : Q) => if c q then t q else f q) :=
    (Primrec.cond hc ht hf).of_eq fun q => by cases c q <;> rfl
  have hterm := hcond ((Primrec.eq (α := ℕ)).decide.comp htok (Primrec.const 0))
    (mkSt (Primrec.const 1) (Primrec.const 0) hstk)
    (hcond ((Primrec.eq (α := ℕ)).decide.comp htok (Primrec.const 1))
      (mkSt (Primrec.const 2) (Primrec.const 0) hstk) hfail)
  have hform := hcond ((Primrec.eq (α := ℕ)).decide.comp htok (Primrec.const 0))
    (mkSt (Primrec.const 0) (Primrec.const 0) hrest)
    (hcond ((Primrec.eq (α := ℕ)).decide.comp htok (Primrec.const 1))
      (mkSt (Primrec.const 0) (Primrec.const 0)
        (Primrec.list_cons.comp h2d (Primrec.list_cons.comp h2d hrest)))
      (hcond ((Primrec.eq (α := ℕ)).decide.comp htok (Primrec.const 2))
        (mkSt (Primrec.const 4) (Primrec.const 0) hstk)
        (hcond ((Primrec.eq (α := ℕ)).decide.comp htok (Primrec.const 3))
          (mkSt (Primrec.const 0) (Primrec.const 0)
            (Primrec.list_cons.comp h2d1 (Primrec.list_cons.comp h2d1 hrest)))
          (hcond ((Primrec.eq (α := ℕ)).decide.comp htok (Primrec.const 4))
            (mkSt (Primrec.const 0) (Primrec.const 0)
              (Primrec.list_cons.comp h2ds1 hrest)) hfail))))
  have hph0 := hcond ((Primrec.eq (α := ℕ)).decide.comp hisF (Primrec.const 0)) hterm hform
  have hph1 := hcond (Primrec.nat_lt.decide.comp htok hd)
    (mkSt (Primrec.const 0) (Primrec.const 0) hrest) hfail
  have hph2 := mkSt (Primrec.const 3) htok hstk
  have hph3 := hcond ((primrec_hasArityId funTbl).comp hk htok)
    (mkSt (Primrec.const 0) (Primrec.const 0)
      (Primrec.list_append.comp (primrec_list_replicate_nat.comp hk h2d) hrest)) hfail
  have hph4 := mkSt (Primrec.const 5) htok hstk
  have hph5 := hcond ((primrec_hasArityId relTbl).comp hk htok)
    (mkSt (Primrec.const 0) (Primrec.const 0)
      (Primrec.list_append.comp (primrec_list_replicate_nat.comp hk h2d) hrest)) hfail
  have hnonempty :=
    hcond ((Primrec.eq (α := ℕ)).decide.comp hph (Primrec.const 0)) hph0
      (hcond ((Primrec.eq (α := ℕ)).decide.comp hph (Primrec.const 1)) hph1
        (hcond ((Primrec.eq (α := ℕ)).decide.comp hph (Primrec.const 2)) hph2
          (hcond ((Primrec.eq (α := ℕ)).decide.comp hph (Primrec.const 3)) hph3
            (hcond ((Primrec.eq (α := ℕ)).decide.comp hph (Primrec.const 4)) hph4
              (hcond ((Primrec.eq (α := ℕ)).decide.comp hph (Primrec.const 5)) hph5 hfail)))))
  have htotal := hcond hok
    (hcond (Primrec.option_isSome.comp hhead) hnonempty hfail) hfail
  exact htotal.of_eq fun ⟨⟨ok,ph,k,stk⟩,tok⟩ => by
    cases ok
    · simp [stepV]
    · cases stk with
      | nil => simp [stepV]
      | cons top rest =>
          unfold stepV
          dsimp only
          have eq_dec : ∀ a b : ℕ,(a == b) = decide (a = b) := fun a b => by
            by_cases h : a = b <;> simp [h]
          simp only [List.head?_cons,List.tail_cons,Option.isSome_some,Option.getD_some,
            Bool.not_true,Bool.false_eq_true,ite_false,ite_true,eq_dec]
          by_cases e0 : ph = 0
          · simp only [e0,decide_true,ite_true];congr
          · simp only [e0,decide_false,Bool.false_eq_true,ite_false]
            by_cases e1 : ph = 1
            · simp only [e1,decide_true,ite_true]
              by_cases hlt : tok < top / 2 <;> simp [hlt]
            · simp only [e1,decide_false,Bool.false_eq_true,ite_false]
lemma primrec_isValidSentCode (funTbl relTbl : List (List ℕ)) :
    Primrec (isValidSentCode funTbl relTbl) := by
  have hstep : Primrec₂ (fun (_ : List ℕ) (s : VState × ℕ) => stepV funTbl relTbl s.1 s.2) :=
    (primrec_stepV funTbl relTbl).comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have hrun : Primrec (fun code : List ℕ => runV funTbl relTbl [1] code) :=
    Primrec.list_foldl Primrec.id (Primrec.const (true,0,0,[1])) hstep
  have h1 : Primrec (fun code : List ℕ => (runV funTbl relTbl [1] code).1) := Primrec.fst.comp hrun
  have h2 : Primrec (fun code : List ℕ => decide ((runV funTbl relTbl [1] code).2.1 = 0)) :=
    (Primrec.eq (α := ℕ)).decide.comp (Primrec.fst.comp (Primrec.snd.comp hrun)) (Primrec.const 0)
  have h3 : Primrec (fun code : List ℕ => (runV funTbl relTbl [1] code).2.2.2.isEmpty) :=
    ((Primrec.eq (α := List ℕ)).decide.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hrun))) (Primrec.const [])).of_eq
      fun code => by cases (runV funTbl relTbl [1] code).2.2.2 <;> simp
  exact (Primrec.cond (Primrec.cond h1 h2 (Primrec.const false)) h3 (Primrec.const false)).of_eq
    fun code => by
      simp only [isValidSentCode]
      by_cases e : (runV funTbl relTbl [1] code).2.1 = 0 <;>
      cases (runV funTbl relTbl [1] code).1 <;>
      cases (runV funTbl relTbl [1] code).2.2.2.isEmpty <;>
      simp [e]
def mkSymTbl {S : ℕ→Type} (l : List (Σ k,S k)) (symId : (k : ℕ)→S k→ℕ)
    (idxOf : (Σ k,S k)→ℕ) : List (List ℕ) :=
  l.map fun s => [s.1,symId s.1 s.2,idxOf s]
lemma hasArityId_mkSymTbl_complete {S : ℕ→Type}
    (l : List (Σ k,S k)) (symId : (k : ℕ)→S k→ℕ) (idxOf : (Σ k,S k)→ℕ)
    (hl : ∀ s,s ∈ l) (k : ℕ) (s : S k) :
    hasArityId (mkSymTbl l symId idxOf) k (symId k s) = true := by
  unfold hasArityId mkSymTbl
  rw [List.any_eq_true]
  refine ⟨[k,symId k s,idxOf ⟨k,s⟩],?_,by simp⟩
  exact List.mem_map.mpr ⟨⟨k,s⟩,hl ⟨k,s⟩,rfl⟩
lemma hasArityId_mkSymTbl_sound {S : ℕ→Type}
    (l : List (Σ k,S k)) (symId : (k : ℕ)→S k→ℕ) (idxOf : (Σ k,S k)→ℕ)
    (k id : ℕ) (h : hasArityId (mkSymTbl l symId idxOf) k id = true) :
    ∃ s : S k,symId k s = id := by
  unfold hasArityId mkSymTbl at h
  rw [List.any_eq_true] at h
  obtain ⟨row,hmem,hcond⟩ := h
  obtain ⟨⟨k',s'⟩,_,rfl⟩ := List.mem_map.mp hmem
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.getD_cons_zero,List.getD_cons_succ] at hcond
  rcases hcond with ⟨⟨_,hk⟩,hid⟩
  subst hk
  exact ⟨s',hid⟩
private lemma half_two_mul_add_one (d : ℕ) : (2 * d + 1) / 2 = d := by omega
private lemma foldl_stepV_nil_stk (funTbl relTbl : List (List ℕ)) (ph k : ℕ) (a : ℕ) (as : List ℕ) :
    ((a :: as).foldl (stepV funTbl relTbl) (true,ph,k,[])).1 = false := by
  simp only [List.foldl_cons,stepV,Bool.not_true,Bool.false_eq_true,ite_false]
  exact runV_false funTbl relTbl as
private lemma foldl_stepV_append (funTbl relTbl : List (List ℕ)) (st : VState) (c₁ c₂ : List ℕ) :
    (c₁ ++ c₂).foldl (stepV funTbl relTbl) st =
      c₂.foldl (stepV funTbl relTbl) (c₁.foldl (stepV funTbl relTbl) st) := by
  simp [List.foldl_append]
private lemma runV_termCode {L : FirstOrder.Language.{0,0}}
    (funTbl relTbl : List (List ℕ))
    (fId : (k : ℕ)→L.Functions k→ℕ)
    (hf : ∀ k (f : L.Functions k),hasArityId funTbl k (fId k f) = true)
    {d : ℕ} (t : L.Term (Empty ⊕ Fin d)) (rest : List ℕ) :
    (termCode fId (Sum.elim Empty.elim Fin.val) t).foldl (stepV funTbl relTbl) (true,0,0,(2 * d) :: rest) =
      (true,0,0,rest) := by
  induction t generalizing rest with
  | var x =>
      cases x with
      | inl e => exact Empty.elim e
      | inr i => simp [termCode,stepV,i.isLt]
  | func f args ih =>
      rename_i k
      have hpre :
          ([1,k,fId k f] : List ℕ).foldl (stepV funTbl relTbl) (true,0,0,(2 * d) :: rest) =
            (true,0,0,List.replicate k (2 * d) ++ rest) := by
        simp [stepV,hf k f]
      show ([1,k,fId k f] ++ (List.ofFn fun i => termCode fId (Sum.elim Empty.elim Fin.val) (args i)).flatten).foldl
          (stepV funTbl relTbl) (true,0,0,(2 * d) :: rest) = (true,0,0,rest)
      rw [foldl_stepV_append,hpre]
      have hlist : ∀ (m : ℕ) (ts : Fin m→L.Term (Empty ⊕ Fin d)) (r : List ℕ),
          (∀ i,∀ r',(termCode fId (Sum.elim Empty.elim Fin.val) (ts i)).foldl
              (stepV funTbl relTbl) (true,0,0,(2 * d) :: r') = (true,0,0,r')) →
          (List.ofFn fun i => termCode fId (Sum.elim Empty.elim Fin.val) (ts i)).flatten.foldl
              (stepV funTbl relTbl) (true,0,0,List.replicate m (2 * d) ++ r) = (true,0,0,r) := by
        intro m
        induction m with
        | zero => intro ts r _;simp
        | succ m ihm =>
            intro ts r hts
            rw [List.ofFn_succ,List.flatten_cons,foldl_stepV_append,List.replicate_succ,List.cons_append]
            rw [hts 0]
            exact ihm (fun i => ts i.succ) r (fun i => hts i.succ)
      exact hlist k args rest ih
private lemma runV_sentenceCode {L : FirstOrder.Language.{0,0}}
    (funTbl relTbl : List (List ℕ))
    (fId : (k : ℕ)→L.Functions k→ℕ)
    (rId : (k : ℕ)→L.Relations k→ℕ)
    (hf : ∀ k (f : L.Functions k),hasArityId funTbl k (fId k f) = true)
    (hr : ∀ k (r : L.Relations k),hasArityId relTbl k (rId k r) = true)
    {d : ℕ} (φ : L.BoundedFormula Empty d) (rest : List ℕ) :
    (sentenceCode fId rId φ).foldl (stepV funTbl relTbl) (true,0,0,(2 * d + 1) :: rest) =
      (true,0,0,rest) := by
  induction φ generalizing rest with
  | falsum => simp [sentenceCode,stepV]
  | equal lhs rhs =>
      rename_i d'
      simp only [sentenceCode,List.cons_append,List.nil_append]
      rw [List.foldl_cons]
      have h0 : stepV funTbl relTbl (true,0,0,(2 * d' + 1) :: rest) 1 =
          (true,0,0,(2 * d') :: (2 * d') :: rest) := by
        simp [stepV,half_two_mul_add_one]
      rw [h0,foldl_stepV_append,runV_termCode funTbl relTbl fId hf lhs,
          runV_termCode funTbl relTbl fId hf rhs]
  | rel r args =>
      rename_i d' k
      have hpre :
          ([2,k,rId k r] : List ℕ).foldl (stepV funTbl relTbl) (true,0,0,(2 * d' + 1) :: rest) =
            (true,0,0,List.replicate k (2 * d') ++ rest) := by
        simp [stepV,hr k r,half_two_mul_add_one]
      show ([2,k,rId k r] ++ (List.ofFn fun i => termCode fId (Sum.elim Empty.elim Fin.val) (args i)).flatten).foldl
          (stepV funTbl relTbl) (true,0,0,(2 * d' + 1) :: rest) = (true,0,0,rest)
      rw [foldl_stepV_append,hpre]
      have hlist : ∀ (m : ℕ) (ts : Fin m→L.Term (Empty ⊕ Fin d')) (r' : List ℕ),
          (List.ofFn fun i => termCode fId (Sum.elim Empty.elim Fin.val) (ts i)).flatten.foldl
              (stepV funTbl relTbl) (true,0,0,List.replicate m (2 * d') ++ r') = (true,0,0,r') := by
        intro m
        induction m with
        | zero => intro ts r';simp
        | succ m ihm =>
            intro ts r'
            rw [List.ofFn_succ,List.flatten_cons,foldl_stepV_append,List.replicate_succ,List.cons_append]
            rw [runV_termCode funTbl relTbl fId hf (ts 0)]
            exact ihm (fun i => ts i.succ) r'
      exact hlist k args rest
  | imp φ ψ ihφ ihψ =>
      rename_i d'
      simp only [sentenceCode,List.cons_append,List.nil_append]
      rw [List.foldl_cons]
      have h0 : stepV funTbl relTbl (true,0,0,(2 * d' + 1) :: rest) 3 =
          (true,0,0,(2 * d' + 1) :: (2 * d' + 1) :: rest) := by
        simp [stepV,half_two_mul_add_one]
      rw [h0,foldl_stepV_append,ihφ,ihψ]
  | all φ ih =>
      rename_i d'
      simp only [sentenceCode]
      rw [List.foldl_cons]
      have h0 : stepV funTbl relTbl (true,0,0,(2 * d' + 1) :: rest) 4 =
          (true,0,0,(2 * (d' + 1) + 1) :: rest) := by
        simp [stepV,half_two_mul_add_one]
      rw [h0,ih]
theorem isValidSentCode_complete {L : FirstOrder.Language.{0,0}}
    (funTbl relTbl : List (List ℕ))
    (fId : (k : ℕ)→L.Functions k→ℕ)
    (rId : (k : ℕ)→L.Relations k→ℕ)
    (hf : ∀ k (f : L.Functions k),hasArityId funTbl k (fId k f) = true)
    (hr : ∀ k (r : L.Relations k),hasArityId relTbl k (rId k r) = true)
    (φ : L.Sentence) :
    isValidSentCode funTbl relTbl (sentenceCode fId rId φ) = true := by
  have h := runV_sentenceCode funTbl relTbl fId rId hf hr φ []
  simp only [isValidSentCode,runV]
  rw [h]
  rfl
private def runV_sound_prop {L : FirstOrder.Language.{0,0}}
    (funTbl relTbl : List (List ℕ))
    (fId : (k : ℕ)→L.Functions k→ℕ)
    (rId : (k : ℕ)→L.Relations k→ℕ)
    (n : ℕ) : Prop :=
  ∀ (code : List ℕ),code.length ≤ n →
    (∀ (d : ℕ) (rest : List ℕ),
      (code.foldl (stepV funTbl relTbl) (true,0,0,(2 * d) :: rest)).1 = true ∧
      (code.foldl (stepV funTbl relTbl) (true,0,0,(2 * d) :: rest)).2.1 = 0 ∧
      (code.foldl (stepV funTbl relTbl) (true,0,0,(2 * d) :: rest)).2.2.2 = [] →
      ∃ (t : L.Term (Empty ⊕ Fin d)) (suf : List ℕ),
        code = termCode fId (Sum.elim Empty.elim Fin.val) t ++ suf ∧
        suf.length < code.length ∧
        suf.foldl (stepV funTbl relTbl) (true,0,0,rest) =
          code.foldl (stepV funTbl relTbl) (true,0,0,(2 * d) :: rest)) ∧
    (∀ (d : ℕ) (rest : List ℕ),
      (code.foldl (stepV funTbl relTbl) (true,0,0,(2 * d + 1) :: rest)).1 = true ∧
      (code.foldl (stepV funTbl relTbl) (true,0,0,(2 * d + 1) :: rest)).2.1 = 0 ∧
      (code.foldl (stepV funTbl relTbl) (true,0,0,(2 * d + 1) :: rest)).2.2.2 = [] →
      ∃ (φ : L.BoundedFormula Empty d) (suf : List ℕ),
        code = sentenceCode fId rId φ ++ suf ∧
        suf.length < code.length ∧
        suf.foldl (stepV funTbl relTbl) (true,0,0,rest) =
          code.foldl (stepV funTbl relTbl) (true,0,0,(2 * d + 1) :: rest))
private lemma runV_terms_sound {L : FirstOrder.Language.{0,0}}
    (funTbl relTbl : List (List ℕ))
    (fId : (k : ℕ)→L.Functions k→ℕ)
    (rId : (k : ℕ)→L.Relations k→ℕ)
    (n : ℕ) (ih : ∀ m < n,runV_sound_prop funTbl relTbl fId rId m)
    (k d : ℕ) (rest : List ℕ) (code : List ℕ) (hlen : code.length < n)
    (hok : (code.foldl (stepV funTbl relTbl) (true,0,0,List.replicate k (2 * d) ++ rest)).1 = true ∧
           (code.foldl (stepV funTbl relTbl) (true,0,0,List.replicate k (2 * d) ++ rest)).2.1 = 0 ∧
           (code.foldl (stepV funTbl relTbl) (true,0,0,List.replicate k (2 * d) ++ rest)).2.2.2 = []) :
    ∃ (args : Fin k→L.Term (Empty ⊕ Fin d)) (suf : List ℕ),
      code = (List.ofFn fun i => termCode fId (Sum.elim Empty.elim Fin.val) (args i)).flatten ++ suf ∧
      suf.length ≤ code.length ∧
      suf.foldl (stepV funTbl relTbl) (true,0,0,rest) =
        code.foldl (stepV funTbl relTbl) (true,0,0,List.replicate k (2 * d) ++ rest) := by
  induction k generalizing code with
  | zero => exact ⟨Fin.elim0,code,by simp,le_rfl,by simp⟩
  | succ k ihk =>
      rw [List.replicate_succ,List.cons_append] at hok ⊢
      obtain ⟨t,suf₁,hcode₁,hlt₁,hst₁⟩ :=
        (ih code.length hlen code le_rfl).1 d (List.replicate k (2 * d) ++ rest) hok
      have hok₁ : (suf₁.foldl (stepV funTbl relTbl) (true,0,0,List.replicate k (2 * d) ++ rest)).1 = true ∧
                  (suf₁.foldl (stepV funTbl relTbl) (true,0,0,List.replicate k (2 * d) ++ rest)).2.1 = 0 ∧
                  (suf₁.foldl (stepV funTbl relTbl) (true,0,0,List.replicate k (2 * d) ++ rest)).2.2.2 = [] := by
        rw [hst₁];exact hok
      obtain ⟨ts,suf₂,hsuf₁,hle₂,hst₂⟩ := ihk suf₁ (lt_trans hlt₁ hlen) hok₁
      refine ⟨Fin.cons t ts,suf₂,?_,le_trans hle₂ (le_of_lt hlt₁),by rw [hst₂,hst₁]⟩
      rw [hcode₁,hsuf₁,List.ofFn_succ,List.flatten_cons,List.append_assoc];simp
private lemma runV_sound_all {L : FirstOrder.Language.{0,0}}
    (funTbl relTbl : List (List ℕ))
    (fId : (k : ℕ)→L.Functions k→ℕ)
    (rId : (k : ℕ)→L.Relations k→ℕ)
    (hf : ∀ k id,hasArityId funTbl k id = true→∃ f : L.Functions k,fId k f = id)
    (hr : ∀ k id,hasArityId relTbl k id = true→∃ r : L.Relations k,rId k r = id) :
    ∀ n,runV_sound_prop funTbl relTbl fId rId n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro code hlen
    constructor
    · intro d rest hok
      cases code with
      | nil => exact absurd hok.2.2 (by simp)
      | cons tok cs =>
          simp only [List.foldl_cons] at hok ⊢
          have hstep_tok : tok = 0∨tok = 1 := by
            by_cases h0 : tok = 0
            · exact Or.inl h0
            · by_cases h1 : tok = 1
              · exact Or.inr h1
              · have : stepV funTbl relTbl (true,0,0,(2 * d) :: rest) tok = (false,0,0,[]) := by
                  simp [stepV,h0,h1]
                rw [this,runV_false] at hok
                cases hok.1
          rcases hstep_tok with rfl | rfl
          · have h0 : stepV funTbl relTbl (true,0,0,(2 * d) :: rest) 0 = (true,1,0,(2 * d) :: rest) := by
              simp [stepV]
            rw [h0] at hok ⊢
            cases cs with
            | nil => simp [List.foldl_nil] at hok
            | cons x suf =>
                simp only [List.foldl_cons] at hok ⊢
                by_cases hxd : x < d
                · have h1 : stepV funTbl relTbl (true,1,0,(2 * d) :: rest) x = (true,0,0,rest) := by
                    simp [stepV,hxd]
                  rw [h1] at hok ⊢
                  exact ⟨.var (Sum.inr ⟨x,hxd⟩),suf,by simp [termCode],by simp,rfl⟩
                · have h1 : stepV funTbl relTbl (true,1,0,(2 * d) :: rest) x = (false,0,0,[]) := by
                    simp [stepV,hxd]
                  rw [h1,runV_false] at hok
                  cases hok.1
          · have h0 : stepV funTbl relTbl (true,0,0,(2 * d) :: rest) 1 = (true,2,0,(2 * d) :: rest) := by
              simp [stepV]
            rw [h0] at hok ⊢
            cases cs with
            | nil => simp [List.foldl_nil] at hok
            | cons k cs1 =>
                simp only [List.foldl_cons] at hok ⊢
                have h1 : stepV funTbl relTbl (true,2,0,(2 * d) :: rest) k = (true,3,k,(2 * d) :: rest) := by
                  simp [stepV]
                rw [h1] at hok ⊢
                cases cs1 with
                | nil => simp [List.foldl_nil] at hok
                | cons fid cs2 =>
                    simp only [List.foldl_cons] at hok ⊢
                    by_cases hfid : hasArityId funTbl k fid = true
                    · have h2 : stepV funTbl relTbl (true,3,k,(2 * d) :: rest) fid =
                          (true,0,0,List.replicate k (2 * d) ++ rest) := by
                        simp [stepV,hfid]
                      rw [h2] at hok ⊢
                      obtain ⟨f,rfl⟩ := hf k fid hfid
                      have hlt2 : cs2.length < n := by simp at hlen;omega
                      obtain ⟨args,suf,hcs2,hle,hst⟩ :=
                        runV_terms_sound funTbl relTbl fId rId n ih k d rest cs2 hlt2 hok
                      refine ⟨.func f args,suf,?_,by simp;omega,hst⟩
                      rw [hcs2];simp [termCode]
                    · have h2 : stepV funTbl relTbl (true,3,k,(2 * d) :: rest) fid = (false,0,0,[]) := by
                        simp [stepV,hfid]
                      rw [h2,runV_false] at hok
                      cases hok.1
    · intro d rest hok
      cases code with
      | nil => exact absurd hok.2.2 (by simp)
      | cons tok cs =>
          simp only [List.foldl_cons] at hok ⊢
          by_cases h0 : tok = 0
          · subst h0
            have hs : stepV funTbl relTbl (true,0,0,(2 * d + 1) :: rest) 0 = (true,0,0,rest) := by
              simp [stepV]
            rw [hs] at hok ⊢
            exact ⟨.falsum,cs,by simp [sentenceCode],by simp,rfl⟩
          · by_cases h1 : tok = 1
            · subst h1
              have hs : stepV funTbl relTbl (true,0,0,(2 * d + 1) :: rest) 1 =
                  (true,0,0,(2 * d) :: (2 * d) :: rest) := by
                simp [stepV,half_two_mul_add_one]
              rw [hs] at hok ⊢
              have hlt1 : cs.length < n := by simp at hlen;omega
              obtain ⟨t₁,suf₁,hcs,hlt₁,hst₁⟩ := (ih cs.length hlt1 cs le_rfl).1 d ((2 * d) :: rest) hok
              have hok₁ : (suf₁.foldl (stepV funTbl relTbl) (true,0,0,(2 * d) :: rest)).1 = true ∧
                          (suf₁.foldl (stepV funTbl relTbl) (true,0,0,(2 * d) :: rest)).2.1 = 0 ∧
                          (suf₁.foldl (stepV funTbl relTbl) (true,0,0,(2 * d) :: rest)).2.2.2 = [] := by
                rw [hst₁];exact hok
              obtain ⟨t₂,suf₂,hsuf₁,hlt₂,hst₂⟩ := (ih suf₁.length (lt_trans hlt₁ hlt1) suf₁ le_rfl).1 d rest hok₁
              refine ⟨.equal t₁ t₂,suf₂,?_,by simp;omega,by rw [hst₂,hst₁]⟩
              rw [hcs,hsuf₁];simp [sentenceCode,List.append_assoc]
            · by_cases h2 : tok = 2
              · subst h2
                have hs : stepV funTbl relTbl (true,0,0,(2 * d + 1) :: rest) 2 =
                    (true,4,0,(2 * d + 1) :: rest) := by
                  simp [stepV]
                rw [hs] at hok ⊢
                cases cs with
                | nil => simp [List.foldl_nil] at hok
                | cons k cs1 =>
                    simp only [List.foldl_cons] at hok ⊢
                    have hs1 : stepV funTbl relTbl (true,4,0,(2 * d + 1) :: rest) k =
                        (true,5,k,(2 * d + 1) :: rest) := by
                      simp [stepV]
                    rw [hs1] at hok ⊢
                    cases cs1 with
                    | nil => simp [List.foldl_nil] at hok
                    | cons rid cs2 =>
                        simp only [List.foldl_cons] at hok ⊢
                        by_cases hrid : hasArityId relTbl k rid = true
                        · have hs2 : stepV funTbl relTbl (true,5,k,(2 * d + 1) :: rest) rid =
                              (true,0,0,List.replicate k (2 * d) ++ rest) := by
                            simp [stepV,hrid,half_two_mul_add_one]
                          rw [hs2] at hok ⊢
                          obtain ⟨r,rfl⟩ := hr k rid hrid
                          have hlt2 : cs2.length < n := by simp at hlen;omega
                          obtain ⟨args,suf,hcs2,hle,hst⟩ :=
                            runV_terms_sound funTbl relTbl fId rId n ih k d rest cs2 hlt2 hok
                          refine ⟨.rel r args,suf,?_,by simp;omega,hst⟩
                          rw [hcs2];simp [sentenceCode]
                        · have hs2 : stepV funTbl relTbl (true,5,k,(2 * d + 1) :: rest) rid = (false,0,0,[]) := by
                            simp [stepV,hrid]
                          rw [hs2,runV_false] at hok
                          cases hok.1
              · by_cases h3 : tok = 3
                · subst h3
                  have hs : stepV funTbl relTbl (true,0,0,(2 * d + 1) :: rest) 3 =
                      (true,0,0,(2 * d + 1) :: (2 * d + 1) :: rest) := by
                    simp [stepV,half_two_mul_add_one]
                  rw [hs] at hok ⊢
                  have hlt1 : cs.length < n := by simp at hlen;omega
                  obtain ⟨φ,suf₁,hcs,hlt₁,hst₁⟩ := (ih cs.length hlt1 cs le_rfl).2 d ((2 * d + 1) :: rest) hok
                  have hok₁ : (suf₁.foldl (stepV funTbl relTbl) (true,0,0,(2 * d + 1) :: rest)).1 = true ∧
                              (suf₁.foldl (stepV funTbl relTbl) (true,0,0,(2 * d + 1) :: rest)).2.1 = 0 ∧
                              (suf₁.foldl (stepV funTbl relTbl) (true,0,0,(2 * d + 1) :: rest)).2.2.2 = [] := by
                    rw [hst₁];exact hok
                  obtain ⟨ψ,suf₂,hsuf₁,hlt₂,hst₂⟩ := (ih suf₁.length (lt_trans hlt₁ hlt1) suf₁ le_rfl).2 d rest hok₁
                  refine ⟨.imp φ ψ,suf₂,?_,by simp;omega,by rw [hst₂,hst₁]⟩
                  rw [hcs,hsuf₁];simp [sentenceCode,List.append_assoc]
                · by_cases h4 : tok = 4
                  · subst h4
                    have hs : stepV funTbl relTbl (true,0,0,(2 * d + 1) :: rest) 4 =
                        (true,0,0,(2 * (d + 1) + 1) :: rest) := by
                      simp [stepV,half_two_mul_add_one]
                    rw [hs] at hok ⊢
                    have hlt1 : cs.length < n := by simp at hlen;omega
                    obtain ⟨φ,suf,hcs,hlt,hst⟩ := (ih cs.length hlt1 cs le_rfl).2 (d + 1) rest hok
                    refine ⟨.all φ,suf,?_,by simp;omega,hst⟩
                    rw [hcs];simp [sentenceCode]
                  · have hs : stepV funTbl relTbl (true,0,0,(2 * d + 1) :: rest) tok = (false,0,0,[]) := by
                      simp [stepV,h0,h1,h2,h3,h4]
                    rw [hs,runV_false] at hok
                    cases hok.1
theorem isValidSentCode_sound {L : FirstOrder.Language.{0,0}}
    (funTbl relTbl : List (List ℕ))
    (fId : (k : ℕ)→L.Functions k→ℕ)
    (rId : (k : ℕ)→L.Relations k→ℕ)
    (hf : ∀ k id,hasArityId funTbl k id = true→∃ f : L.Functions k,fId k f = id)
    (hr : ∀ k id,hasArityId relTbl k id = true→∃ r : L.Relations k,rId k r = id)
    (code : List ℕ) (hval : isValidSentCode funTbl relTbl code = true) :
    ∃ φ : L.Sentence,sentenceCode fId rId φ = code := by
  simp only [isValidSentCode,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff,runV] at hval
  have hok : (code.foldl (stepV funTbl relTbl) (true,0,0,(2 * 0 + 1) :: [])).1 = true ∧
             (code.foldl (stepV funTbl relTbl) (true,0,0,(2 * 0 + 1) :: [])).2.1 = 0 ∧
             (code.foldl (stepV funTbl relTbl) (true,0,0,(2 * 0 + 1) :: [])).2.2.2 = [] :=
    ⟨hval.1.1,hval.1.2,hval.2⟩
  obtain ⟨φ,suf,hcode,_,hst⟩ :=
    (runV_sound_all funTbl relTbl fId rId hf hr code.length code le_rfl).2 0 [] hok
  cases suf with
  | nil => exact ⟨φ,by simpa using hcode.symm⟩
  | cons a as =>
      have := congrArg Prod.fst hst
      rw [foldl_stepV_nil_stk] at this
      simp [hok.1] at this
lemma termCode_prefix_inj {L : FirstOrder.Language.{0,0}}
    {fId : (k : ℕ)→L.Functions k→ℕ}
    (hf : ∀ k,Function.Injective (fId k))
    {d : ℕ} :
    ∀ (t₁ t₂ : L.Term (Empty ⊕ Fin d)) (r₁ r₂ : List ℕ),
      termCode fId (Sum.elim Empty.elim Fin.val) t₁ ++ r₁ =
      termCode fId (Sum.elim Empty.elim Fin.val) t₂ ++ r₂ →
      t₁ = t₂∧r₁ = r₂ := by
  intro t₁
  induction t₁ with
  | var x₁ =>
      intro t₂ r₁ r₂ h
      cases x₁ with
      | inl e => exact Empty.elim e
      | inr i₁ =>
          cases t₂ with
          | var x₂ =>
              cases x₂ with
              | inl e => exact Empty.elim e
              | inr i₂ =>
                  simp only [termCode,List.cons_append,List.nil_append,List.cons.injEq] at h
                  have : i₁ = i₂ := Fin.ext h.2.1
                  exact ⟨by rw [this],h.2.2⟩
          | func f₂ a₂ =>
              simp [termCode] at h
  | func f₁ a₁ ih₁ =>
      rename_i k₁
      intro t₂ r₁ r₂ h
      cases t₂ with
      | var x₂ => simp [termCode] at h
      | func f₂ a₂ =>
          rename_i k₂
          simp only [termCode,List.cons_append,List.nil_append,List.cons.injEq] at h
          rcases h with ⟨_,hk,hf_eq,hrest⟩
          subst hk
          have hfeq : f₁ = f₂ := hf k₁ hf_eq
          subst hfeq
          have hlist : ∀ (m : ℕ) (u₁ u₂ : Fin m→L.Term (Empty ⊕ Fin d)) (s₁ s₂ : List ℕ),
              (∀ i,∀ t₂ s₁ s₂,
                termCode fId (Sum.elim Empty.elim Fin.val) (u₁ i) ++ s₁ =
                termCode fId (Sum.elim Empty.elim Fin.val) t₂ ++ s₂ →
                u₁ i = t₂∧s₁ = s₂) →
              (List.ofFn fun i => termCode fId (Sum.elim Empty.elim Fin.val) (u₁ i)).flatten ++ s₁ =
              (List.ofFn fun i => termCode fId (Sum.elim Empty.elim Fin.val) (u₂ i)).flatten ++ s₂ →
              (∀ i,u₁ i = u₂ i)∧s₁ = s₂ := by
            intro m
            induction m with
            | zero =>
                intro u₁ u₂ s₁ s₂ _ hl
                exact ⟨fun i => Fin.elim0 i,by simpa using hl⟩
            | succ m ihm =>
                intro u₁ u₂ s₁ s₂ hih hl
                rw [List.ofFn_succ,List.ofFn_succ,List.flatten_cons,List.flatten_cons,
                    List.append_assoc,List.append_assoc] at hl
                obtain ⟨h0,htail⟩ := hih 0 (u₂ 0) _ _ hl
                obtain ⟨ht,hs⟩ := ihm (fun i => u₁ i.succ) (fun i => u₂ i.succ) s₁ s₂
                  (fun i => hih i.succ) htail
                refine ⟨fun i => Fin.cases h0 ht i,hs⟩
          obtain ⟨haeq,hreq⟩ := hlist k₁ a₁ a₂ r₁ r₂ ih₁ hrest
          exact ⟨by congr 1;exact funext haeq,hreq⟩
lemma sentenceCode_prefix_inj {L : FirstOrder.Language.{0,0}}
    {fId : (k : ℕ)→L.Functions k→ℕ} {rId : (k : ℕ)→L.Relations k→ℕ}
    (hf : ∀ k,Function.Injective (fId k)) (hr : ∀ k,Function.Injective (rId k))
    {d : ℕ} :
    ∀ (φ₁ φ₂ : L.BoundedFormula Empty d) (r₁ r₂ : List ℕ),
      sentenceCode fId rId φ₁ ++ r₁ = sentenceCode fId rId φ₂ ++ r₂ →
      φ₁ = φ₂∧r₁ = r₂ := by
  intro φ₁
  induction φ₁ with
  | falsum =>
      intro φ₂ r₁ r₂ h
      cases φ₂ <;> simp [sentenceCode] at h
      exact ⟨rfl,h⟩
  | equal l₁ t₁ =>
      intro φ₂ r₁ r₂ h
      cases φ₂ <;> simp [sentenceCode] at h
      rename_i l₂ t₂
      obtain ⟨hl,h'⟩ := termCode_prefix_inj hf l₁ l₂ _ _ h
      obtain ⟨ht,hr'⟩ := termCode_prefix_inj hf t₁ t₂ _ _ h'
      exact ⟨by rw [hl,ht],hr'⟩
  | rel rel₁ a₁ =>
      rename_i d' k₁
      intro φ₂ r₁ r₂ h
      cases φ₂ <;> simp [sentenceCode] at h
      rename_i k₂ rel₂ a₂
      rcases h with ⟨hk,hrel,hrest⟩
      subst hk
      have hreq : rel₁ = rel₂ := hr k₁ hrel
      subst hreq
      have hlist : ∀ (m : ℕ) (u₁ u₂ : Fin m→L.Term (Empty ⊕ Fin d')) (s₁ s₂ : List ℕ),
          (List.ofFn fun i => termCode fId (Sum.elim Empty.elim Fin.val) (u₁ i)).flatten ++ s₁ =
          (List.ofFn fun i => termCode fId (Sum.elim Empty.elim Fin.val) (u₂ i)).flatten ++ s₂ →
          (∀ i,u₁ i = u₂ i)∧s₁ = s₂ := by
        intro m
        induction m with
        | zero => intro u₁ u₂ s₁ s₂ hl;exact ⟨fun i => Fin.elim0 i,by simpa using hl⟩
        | succ m ihm =>
            intro u₁ u₂ s₁ s₂ hl
            rw [List.ofFn_succ,List.ofFn_succ,List.flatten_cons,List.flatten_cons,
                List.append_assoc,List.append_assoc] at hl
            obtain ⟨h0,htail⟩ := termCode_prefix_inj hf (u₁ 0) (u₂ 0) _ _ hl
            obtain ⟨ht,hs⟩ := ihm (fun i => u₁ i.succ) (fun i => u₂ i.succ) s₁ s₂ htail
            exact ⟨fun i => Fin.cases h0 ht i,hs⟩
      obtain ⟨haeq,hrest'⟩ := hlist k₁ a₁ a₂ r₁ r₂ hrest
      exact ⟨by congr 1;exact funext haeq,hrest'⟩
  | imp φ₁ ψ₁ ihφ ihψ =>
      intro φ₂ r₁ r₂ h
      cases φ₂ <;> simp [sentenceCode] at h
      rename_i φ₂' ψ₂'
      obtain ⟨h1,h'⟩ := ihφ φ₂' _ _ h
      obtain ⟨h2,hr'⟩ := ihψ ψ₂' _ _ h'
      exact ⟨by rw [h1,h2],hr'⟩
  | all φ₁ ih =>
      intro φ₂ r₁ r₂ h
      cases φ₂ <;> simp [sentenceCode] at h
      rename_i φ₂'
      obtain ⟨h1,hr'⟩ := ih φ₂' r₁ r₂ h
      exact ⟨by rw [h1],hr'⟩
end cp_V
end MO

namespace MO
open FirstOrder FirstOrder.Language

def cp_fId : (k : ℕ) → L0.Functions k → ℕ :=
  fun | 2, () => 0 | 0, e => e.elim | 1, e => e.elim | _ + 3, e => e.elim
def cp_rId : (k : ℕ) → L0.Relations k → ℕ :=
  fun | 1, false => 0 | 1, true => 1 | 2, () => 2 | 0, e => e.elim | _ + 3, e => e.elim

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-483443.R2.H2.R1.lean (via LTS Wiki)
theorem cp_fInj : ∀ k, Function.Injective (cp_fId k) := by
  intro k a b _
  cases k with
  | zero => exact a.elim
  | succ k' => cases k' with
    | zero => exact a.elim
    | succ k'' => cases k'' with | zero => cases a; cases b; rfl | succ _ => exact a.elim
theorem cp_rInj : ∀ k, Function.Injective (cp_rId k) := by
  intro k a b h
  cases k with
  | zero => exact a.elim
  | succ k' => cases k' with
    | zero => cases a <;> cases b <;> simp [cp_rId] at h <;> rfl
    | succ k'' => cases k'' with | zero => cases a; cases b; rfl | succ _ => exact a.elim

/-! ### syntax of `L0` -/

def cp_add {α : Type} (s t : L0.Term α) : L0.Term α := Term.func (l := 2) (() : Unit) ![s, t]
def cp_S {k : ℕ} (t : L0.Term (Empty ⊕ Fin k)) : L0.BoundedFormula Empty k :=
  BoundedFormula.rel (l := 1) (false : Bool) ![t]
def cp_P {k : ℕ} (t : L0.Term (Empty ⊕ Fin k)) : L0.BoundedFormula Empty k :=
  BoundedFormula.rel (l := 1) (true : Bool) ![t]
def cp_E {k : ℕ} (s t : L0.Term (Empty ⊕ Fin k)) : L0.BoundedFormula Empty k :=
  BoundedFormula.rel (l := 2) (() : Unit) ![s, t]

def cp_tc {k : ℕ} (t : L0.Term (Empty ⊕ Fin k)) : List ℕ :=
  termCode cp_fId (Sum.elim Empty.elim Fin.val) t
def cp_fc {k : ℕ} (φ : L0.BoundedFormula Empty k) : List ℕ := sentenceCode cp_fId cp_rId φ

def cp_tr (W : Wd) {k : ℕ} (x : Fin k → ℕ) (t : L0.Term (Empty ⊕ Fin k)) : ℕ :=
  @Term.realize L0 ℕ (strN W) _ (Sum.elim Empty.elim x) t
def cp_rz (W : Wd) {k : ℕ} (φ : L0.BoundedFormula Empty k) (x : Fin k → ℕ) : Prop :=
  @BoundedFormula.Realize L0 ℕ (strN W) Empty k φ Empty.elim x

theorem cp_term_ind {α : Type} {motive : L0.Term α → Prop} (hv : ∀ x, motive (.var x))
    (ha : ∀ s t, motive s → motive t → motive (cp_add s t)) : ∀ t, motive t := by
  intro t
  induction t with
  | var x => exact hv x
  | @func l f ts ih =>
    match l, f, ts, ih with
    | 0, f, _, _ => exact f.elim
    | 1, f, _, _ => exact f.elim
    | _ + 3, f, _, _ => exact f.elim
    | 2, (), ts, ih =>
      have h : (Term.func (L := L0) (l := 2) (() : Unit) ts) = cp_add (ts 0) (ts 1) := by
        unfold cp_add
        congr 1
        funext i
        fin_cases i <;> rfl
      have h2 := ha _ _ (ih 0) (ih 1)
      rw [← h] at h2
      exact h2

theorem cp_form_ind {motive : (k : ℕ) → L0.BoundedFormula Empty k → Prop}
    (h0 : ∀ k, motive k .falsum) (h1 : ∀ k s t, motive k (.equal s t))
    (h2 : ∀ k t, motive k (cp_S t)) (h3 : ∀ k t, motive k (cp_P t))
    (h4 : ∀ k s t, motive k (cp_E s t))
    (h5 : ∀ k φ ψ, motive k φ → motive k ψ → motive k (.imp φ ψ))
    (h6 : ∀ k φ, motive (k + 1) φ → motive k (.all φ)) : ∀ k φ, motive k φ := by
  intro k φ
  induction φ with
  | falsum => exact h0 _
  | equal s t => exact h1 _ s t
  | @rel n l r ts =>
    match l, r, ts with
    | 0, r, _ => exact r.elim
    | _ + 3, r, _ => exact r.elim
    | 1, false, ts =>
      have h : (BoundedFormula.rel (L := L0) (l := 1) (false : Bool) ts) = cp_S (ts 0) := by
        unfold cp_S
        congr 1
        funext i
        fin_cases i
        rfl
      have h' := h2 _ (ts 0)
      rw [← h] at h'
      exact h'
    | 1, true, ts =>
      have h : (BoundedFormula.rel (L := L0) (l := 1) (true : Bool) ts) = cp_P (ts 0) := by
        unfold cp_P
        congr 1
        funext i
        fin_cases i
        rfl
      have h' := h3 _ (ts 0)
      rw [← h] at h'
      exact h'
    | 2, (), ts =>
      have h : (BoundedFormula.rel (L := L0) (l := 2) (() : Unit) ts) = cp_E (ts 0) (ts 1) := by
        unfold cp_E
        congr 1
        funext i
        fin_cases i <;> rfl
      have h' := h4 _ (ts 0) (ts 1)
      rw [← h] at h'
      exact h'
  | imp φ ψ ih1 ih2 => exact h5 _ _ _ ih1 ih2
  | all φ ih => exact h6 _ _ ih

theorem cp_tc_var {k : ℕ} (i : Fin k) : cp_tc (.var (.inr i)) = [0, i.val] := rfl
theorem cp_tc_add {k : ℕ} (s t : L0.Term (Empty ⊕ Fin k)) :
    cp_tc (cp_add s t) = [1, 2, 0] ++ cp_tc s ++ cp_tc t := by
  simp [cp_tc, cp_add, termCode, cp_fId, List.ofFn_succ]
theorem cp_fc_0 (k : ℕ) : cp_fc (.falsum : L0.BoundedFormula Empty k) = [0] := rfl
theorem cp_fc_1 {k : ℕ} (s t : L0.Term (Empty ⊕ Fin k)) :
    cp_fc (.equal s t) = [1] ++ cp_tc s ++ cp_tc t := rfl
theorem cp_fc_S {k : ℕ} (t : L0.Term (Empty ⊕ Fin k)) : cp_fc (cp_S t) = [2, 1, 0] ++ cp_tc t := by
  simp [cp_fc, cp_tc, cp_S, sentenceCode, cp_rId, List.ofFn_succ]
theorem cp_fc_P {k : ℕ} (t : L0.Term (Empty ⊕ Fin k)) : cp_fc (cp_P t) = [2, 1, 1] ++ cp_tc t := by
  simp [cp_fc, cp_tc, cp_P, sentenceCode, cp_rId, List.ofFn_succ]
theorem cp_fc_E {k : ℕ} (s t : L0.Term (Empty ⊕ Fin k)) :
    cp_fc (cp_E s t) = [2, 2, 2] ++ cp_tc s ++ cp_tc t := by
  simp [cp_fc, cp_tc, cp_E, sentenceCode, cp_rId, List.ofFn_succ]
theorem cp_fc_imp {k : ℕ} (φ ψ : L0.BoundedFormula Empty k) :
    cp_fc (.imp φ ψ) = [3] ++ cp_fc φ ++ cp_fc ψ := rfl
theorem cp_fc_all {k : ℕ} (φ : L0.BoundedFormula Empty (k + 1)) :
    cp_fc (.all φ) = 4 :: cp_fc φ := rfl

theorem cp_tr_var (W : Wd) {k : ℕ} (x : Fin k → ℕ) (i : Fin k) : cp_tr W x (.var (.inr i)) = x i := rfl
theorem cp_tr_add (W : Wd) {k : ℕ} (x : Fin k → ℕ) (s t : L0.Term (Empty ⊕ Fin k)) :
    cp_tr W x (cp_add s t) = cp_tr W x s + cp_tr W x t := rfl
theorem cp_rz_0 (W : Wd) {k : ℕ} (x : Fin k → ℕ) : cp_rz W .falsum x ↔ False := Iff.rfl
theorem cp_rz_1 (W : Wd) {k : ℕ} (x : Fin k → ℕ) (s t : L0.Term (Empty ⊕ Fin k)) :
    cp_rz W (.equal s t) x ↔ cp_tr W x s = cp_tr W x t := Iff.rfl
theorem cp_rz_S (W : Wd) {k : ℕ} (x : Fin k → ℕ) (t : L0.Term (Empty ⊕ Fin k)) :
    cp_rz W (cp_S t) x ↔ SN (cp_tr W x t) := Iff.rfl
theorem cp_rz_P (W : Wd) {k : ℕ} (x : Fin k → ℕ) (t : L0.Term (Empty ⊕ Fin k)) :
    cp_rz W (cp_P t) x ↔ PN W (cp_tr W x t) := Iff.rfl
theorem cp_rz_E (W : Wd) {k : ℕ} (x : Fin k → ℕ) (s t : L0.Term (Empty ⊕ Fin k)) :
    cp_rz W (cp_E s t) x ↔ EN W (cp_tr W x s) (cp_tr W x t) := Iff.rfl
theorem cp_rz_imp (W : Wd) {k : ℕ} (x : Fin k → ℕ) (φ ψ : L0.BoundedFormula Empty k) :
    cp_rz W (.imp φ ψ) x ↔ (cp_rz W φ x → cp_rz W ψ x) := Iff.rfl
theorem cp_rz_all (W : Wd) {k : ℕ} (x : Fin k → ℕ) (φ : L0.BoundedFormula Empty (k + 1)) :
    cp_rz W (.all φ) x ↔ ∀ z : ℕ, cp_rz W φ (Fin.snoc (α := fun _ => ℕ) x z) := Iff.rfl

/-! ### transfer along the game -/

theorem cp_lin (W : Wd) {k : ℕ} (t : L0.Term (Empty ⊕ Fin k)) :
    ∃ c : Fin k → ℕ, (∀ i, c i ≤ (cp_tc t).length) ∧ ∀ x, cp_tr W x t = lin c x := by
  induction t using cp_term_ind with
  | hv x =>
    rcases x with e | i
    · exact e.elim
    · refine ⟨fun j => if j = i then 1 else 0, fun j => ?_, fun x => ?_⟩
      · rw [cp_tc_var]
        dsimp only
        split_ifs <;> simp
      · rw [cp_tr_var]
        simp [lin]
  | ha s t hs ht =>
    obtain ⟨c, hc, hc'⟩ := hs
    obtain ⟨d, hd, hd'⟩ := ht
    refine ⟨fun j => c j + d j, fun j => ?_, fun x => ?_⟩
    · have := hc j
      have := hd j
      rw [cp_tc_add]
      simp only [List.length_append]
      omega
    · rw [cp_tr_add, hc', hd']
      simp [lin, add_mul, Finset.sum_add_distrib]

theorem cp_lin_snoc {k : ℕ} (c x : Fin k → ℕ) (z : ℕ) :
    lin (Fin.snoc (α := fun _ => ℕ) c 0) (Fin.snoc (α := fun _ => ℕ) x z) = lin c x := by
  simp [lin, Fin.sum_univ_castSucc]

theorem cp_snoc_le {k h : ℕ} (c : Fin k → ℕ) (hc : ∀ i, c i ≤ h) :
    ∀ i, (Fin.snoc (α := fun _ => ℕ) c 0 : Fin (k + 1) → ℕ) i ≤ h := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simpa using hc j

theorem cp_drop (W : Wd) (h : ℕ) : ∀ (s k : ℕ) (x y : Fin k → ℕ),
    PM W h (List.replicate s Mv.bo) x y → AM W h x y := by
  intro s
  induction s with
  | zero => intro k x y H; exact H
  | succ s ih =>
    intro k x y H
    rw [List.replicate_succ] at H
    obtain ⟨w, hw⟩ := H.1 0
    have A := ih _ _ _ hw
    refine ⟨fun c d hc hd => ?_, fun c hc => ?_, fun c hc => ?_, fun c d hc hd => ?_⟩
    · have := A.eq _ _ (cp_snoc_le c hc) (cp_snoc_le d hd)
      simpa only [cp_lin_snoc] using this
    · have := A.s _ (cp_snoc_le c hc)
      simpa only [cp_lin_snoc] using this
    · have := A.p _ (cp_snoc_le c hc)
      simpa only [cp_lin_snoc] using this
    · have := A.e _ _ (cp_snoc_le c hc) (cp_snoc_le d hd)
      simpa only [cp_lin_snoc] using this

theorem cp_transfer (W : Wd) (h : ℕ) : ∀ (k : ℕ) (φ : L0.BoundedFormula Empty k) (s : ℕ)
    (x y : Fin k → ℕ), PM W h (List.replicate s Mv.bo) x y → (cp_fc φ).length ≤ h →
    (cp_fc φ).length ≤ s → (cp_rz W φ x ↔ cp_rz W φ y) := by
  intro k φ
  induction k, φ using cp_form_ind with
  | h0 k => intro s x y _ _ _; exact Iff.rfl
  | h1 k a b =>
    intro s x y H hh _
    have A := cp_drop W h _ _ _ _ H
    obtain ⟨c, hc, hc'⟩ := cp_lin W a
    obtain ⟨d, hd, hd'⟩ := cp_lin W b
    rw [cp_fc_1] at hh
    simp only [List.length_append] at hh
    rw [cp_rz_1, cp_rz_1, hc', hd', hc', hd']
    exact A.eq c d (fun i => (hc i).trans (by omega)) (fun i => (hd i).trans (by omega))
  | h2 k a =>
    intro s x y H hh _
    have A := cp_drop W h _ _ _ _ H
    obtain ⟨c, hc, hc'⟩ := cp_lin W a
    rw [cp_fc_S] at hh
    simp only [List.length_append] at hh
    rw [cp_rz_S, cp_rz_S, hc', hc']
    exact A.s c (fun i => (hc i).trans (by omega))
  | h3 k a =>
    intro s x y H hh _
    have A := cp_drop W h _ _ _ _ H
    obtain ⟨c, hc, hc'⟩ := cp_lin W a
    rw [cp_fc_P] at hh
    simp only [List.length_append] at hh
    rw [cp_rz_P, cp_rz_P, hc', hc']
    exact A.p c (fun i => (hc i).trans (by omega))
  | h4 k a b =>
    intro s x y H hh _
    have A := cp_drop W h _ _ _ _ H
    obtain ⟨c, hc, hc'⟩ := cp_lin W a
    obtain ⟨d, hd, hd'⟩ := cp_lin W b
    rw [cp_fc_E] at hh
    simp only [List.length_append] at hh
    rw [cp_rz_E, cp_rz_E, hc', hd', hc', hd']
    exact A.e c d (fun i => (hc i).trans (by omega)) (fun i => (hd i).trans (by omega))
  | h5 k φ ψ ih1 ih2 =>
    intro s x y H hh hs
    rw [cp_fc_imp] at hh hs
    simp only [List.length_append] at hh hs
    rw [cp_rz_imp, cp_rz_imp, ih1 s x y H (by omega) (by omega), ih2 s x y H (by omega) (by omega)]
  | h6 k φ ih =>
    intro s x y H hh hs
    rw [cp_fc_all, List.length_cons] at hh hs
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rw [List.replicate_succ] at H
    rw [cp_rz_all, cp_rz_all]
    constructor
    · intro hx w
      obtain ⟨z, hz⟩ := H.2 w
      exact (ih s _ _ hz (by omega) (by omega)).1 (hx z)
    · intro hy z
      obtain ⟨w, hw⟩ := H.1 z
      exact (ih s _ _ hw (by omega) (by omega)).2 (hy w)

/-! ### certificates -/

/-- kind (0 term, 1 formula), assignment, code, value -/
abbrev cp_En := ℕ × List ℕ × List ℕ × ℕ

def cp_tv (v : ℕ) (X : Prop) : Prop := (v = 1 ∧ X) ∨ (v = 0 ∧ ¬ X)
def cp_sS (a : ℕ) : Prop := ∃ i ∈ List.range (a + 1), a = 2 ^ i
def cp_sP (pr : ℕ → Bool) (a : ℕ) : Prop := ∃ i ∈ List.range (a + 1), a = 2 ^ i ∧ pr i = true
def cp_sE (e : ℕ → ℕ → Bool) (a b : ℕ) : Prop :=
  ∃ i ∈ List.range (a + 1), ∃ j ∈ List.range (b + 1), a = 2 ^ i ∧ b = 2 ^ j ∧ e i j = true

def cp_base (a : cp_En) : Prop :=
  (a.1 = 0 ∧ a.2.2.1 = [0, a.2.2.1.getD 1 0] ∧ a.2.2.1.getD 1 0 < a.2.1.length ∧
    a.2.2.2 = a.2.1.getD (a.2.2.1.getD 1 0) 0) ∨ (a.1 = 1 ∧ a.2.2.1 = [0] ∧ a.2.2.2 = 0)

def cp_step (e : ℕ → ℕ → Bool) (pr : ℕ → Bool) (a r q : cp_En) : Prop :=
  r.2.1 = a.2.1 ∧ q.2.1 = a.2.1 ∧
  ((a.1 = 0 ∧ r.1 = 0 ∧ q.1 = 0 ∧ a.2.2.1 = [1, 2, 0] ++ r.2.2.1 ++ q.2.2.1 ∧
      a.2.2.2 = r.2.2.2 + q.2.2.2) ∨
   (a.1 = 1 ∧ r.1 = 0 ∧ q.1 = 0 ∧
      ((a.2.2.1 = [1] ++ r.2.2.1 ++ q.2.2.1 ∧ cp_tv a.2.2.2 (r.2.2.2 = q.2.2.2)) ∨
       (a.2.2.1 = [2, 1, 0] ++ r.2.2.1 ∧ cp_tv a.2.2.2 (cp_sS r.2.2.2)) ∨
       (a.2.2.1 = [2, 1, 1] ++ r.2.2.1 ∧ cp_tv a.2.2.2 (cp_sP pr r.2.2.2)) ∨
       (a.2.2.1 = [2, 2, 2] ++ r.2.2.1 ++ q.2.2.1 ∧ cp_tv a.2.2.2 (cp_sE e r.2.2.2 q.2.2.2)))) ∨
   (a.1 = 1 ∧ r.1 = 1 ∧ q.1 = 1 ∧ a.2.2.1 = [3] ++ r.2.2.1 ++ q.2.2.1 ∧
      cp_tv a.2.2.2 (¬ r.2.2.2 = 1 ∨ q.2.2.2 = 1)))

def cp_all (β : ℕ → ℕ → ℕ) (T : List cp_En) (a : cp_En) : Prop :=
  a.1 = 1 ∧ a.2.2.1 = 4 :: a.2.2.1.tail ∧
  ((a.2.2.2 = 1 ∧ ∀ w ∈ List.range (β (a.2.1.length + a.2.2.1.length) a.2.1.sum + 1),
      ∃ r ∈ T, r = (1, a.2.1 ++ [w], a.2.2.1.tail, 1)) ∨
   (a.2.2.2 = 0 ∧ ∃ r ∈ T, r = (1, a.2.1 ++ [r.2.1.getD a.2.1.length 0], a.2.2.1.tail, 0)))

def cp_J (e : ℕ → ℕ → Bool) (pr : ℕ → Bool) (β : ℕ → ℕ → ℕ) (T : List cp_En) (a : cp_En) : Prop :=
  cp_base a ∨ (∃ r ∈ T, ∃ q ∈ T, cp_step e pr a r q) ∨ cp_all β T a

def cp_cl (e : ℕ → ℕ → Bool) (pr : ℕ → Bool) (β : ℕ → ℕ → ℕ) (T : List cp_En) : Prop :=
  ∀ a ∈ T, cp_J e pr β T a

/-! ### computability of the check -/

theorem _root_.ComputablePred.cp_and {α : Type} [Primcodable α] {p q : α → Prop} (hp : ComputablePred p)
    (hq : ComputablePred q) : ComputablePred fun a => p a ∧ q a := by
  classical
  have hp' : Computable fun a => decide (p a) := hp.decide
  have hq' : Computable fun a => decide (q a) := hq.decide
  exact ⟨inferInstance, (Computable.cond hp' hq' (Computable.const false)).of_eq fun a => by
    by_cases h1 : p a <;> by_cases h2 : q a <;> simp [h1, h2]⟩

theorem _root_.ComputablePred.cp_or {α : Type} [Primcodable α] {p q : α → Prop} (hp : ComputablePred p)
    (hq : ComputablePred q) : ComputablePred fun a => p a ∨ q a := by
  classical
  have hp' : Computable fun a => decide (p a) := hp.decide
  have hq' : Computable fun a => decide (q a) := hq.decide
  exact ⟨inferInstance, (Computable.cond hp' (Computable.const true) hq').of_eq fun a => by
    by_cases h1 : p a <;> by_cases h2 : q a <;> simp [h1, h2]⟩

theorem cp_cmp {α β : Type} [Primcodable α] [Primcodable β] {p : β → Prop} {f : α → β}
    (hp : ComputablePred p) (hf : Computable f) : ComputablePred fun a => p (f a) := by
  classical
  have hp' : Computable fun a => decide (p a) := hp.decide
  exact ⟨inferInstance, hp'.comp hf⟩

theorem cp_eq {α β : Type} [Primcodable α] [Primcodable β] {f g : α → β}
    (hf : Computable f) (hg : Computable g) : ComputablePred fun a => f a = g a :=
  cp_cmp (p := fun p : β × β => p.1 = p.2) (PrimrecPred.computablePred Primrec.eq) (hf.pair hg)

theorem cp_lt {α : Type} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : ComputablePred fun a => f a < g a :=
  cp_cmp (p := fun p : ℕ × ℕ => p.1 < p.2) (PrimrecPred.computablePred Primrec.nat_lt) (hf.pair hg)

theorem cp_exm {α β : Type} [Primcodable α] [Primcodable β] {L : α → List β} {R : β → α → Prop}
    (hL : Computable L) (hR : ComputablePred fun p : β × α => R p.1 p.2) :
    ComputablePred fun a => ∃ b ∈ L a, R b a := by
  classical
  have hR' : Computable fun p : β × α => decide (R p.1 p.2) := hR.decide
  have hg : Computable₂ fun (a : α) (q : ℕ × Bool) =>
      (Option.casesOn ((L a)[q.1]?) q.2 (fun b => q.2 || decide (R b a)) : Bool) := by
    refine Computable.option_casesOn
      (Computable.list_getElem?.comp (hL.comp Computable.fst) (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd) ?_
    exact Primrec.or.to_comp.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
      (hR'.comp (Computable.snd.pair (Computable.fst.comp Computable.fst)))
  have h := Computable.nat_rec (Computable.list_length.comp hL) (Computable.const false) hg
  refine ⟨inferInstance, h.of_eq fun a => ?_⟩
  have key : ∀ n, ((Nat.rec false (fun n r =>
      (Option.casesOn ((L a)[n]?) r (fun b => r || decide (R b a)) : Bool)) n : Bool) = true) ↔
      ∃ i < n, ∃ b, (L a)[i]? = some b ∧ R b a := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hs : (∃ i < n + 1, ∃ b, (L a)[i]? = some b ∧ R b a) ↔
          (∃ i < n, ∃ b, (L a)[i]? = some b ∧ R b a) ∨ ∃ b, (L a)[n]? = some b ∧ R b a := by
        constructor
        · rintro ⟨i, hi, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · exact Or.inl ⟨i, hi, h⟩
          · exact Or.inr h
        · rintro (⟨i, hi, h⟩ | h)
          · exact ⟨i, by omega, h⟩
          · exact ⟨n, by omega, h⟩
      rw [hs, ← ih]
      cases hc : (L a)[n]? with
      | none => simp [hc]
      | some b => simp [hc]
  rw [Bool.eq_iff_iff]
  refine (key _).trans ?_
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨i, _, b, h1, h2⟩
    exact ⟨b, List.mem_of_getElem? h1, h2⟩
  · rintro ⟨b, h1, h2⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h1
    exact ⟨i, (List.getElem?_eq_some_iff.1 hi).1, b, hi, h2⟩

theorem cp_alm {α β : Type} [Primcodable α] [Primcodable β] {L : α → List β} {R : β → α → Prop}
    (hL : Computable L) (hR : ComputablePred fun p : β × α => R p.1 p.2) :
    ComputablePred fun a => ∀ b ∈ L a, R b a :=
  (cp_exm (R := fun b a => ¬ R b a) hL hR.not).not.of_eq fun a => by simp

theorem cp_pow2 : Computable fun i : ℕ => 2 ^ i :=
  ((Primrec.nat_rec₁ (f := fun _ r => 2 * r) 1
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).of_eq fun i => by
      induction i with
      | zero => rfl
      | succ i ih => rw [pow_succ', ← ih]).to_comp

theorem cp_sum : Computable fun l : List ℕ => l.sum :=
  ((Primrec.list_foldr (f := fun l : List ℕ => l) (g := fun _ => 0)
    (h := fun _ (p : ℕ × ℕ) => p.1 + p.2) Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))).of_eq
    fun l => by
      induction l with
      | nil => rfl
      | cons a l ih => rw [List.foldr_cons, List.sum_cons, ← ih]).to_comp

theorem cp_ptv {α : Type} [Primcodable α] {f : α → ℕ} {X : α → Prop} (hf : Computable f)
    (hX : ComputablePred X) : ComputablePred fun a => cp_tv (f a) (X a) :=
  ((cp_eq hf (Computable.const 1)).cp_and hX).cp_or ((cp_eq hf (Computable.const 0)).cp_and hX.not)

theorem cp_rng {α : Type} [Primcodable α] {f : α → ℕ} (hf : Computable f) :
    Computable fun a => List.range (f a + 1) :=
  Primrec.list_range.to_comp.comp (Computable.succ.comp hf)

theorem cp_pS : ComputablePred cp_sS :=
  cp_exm (R := fun i a => a = 2 ^ i) (cp_rng Computable.id)
    (cp_eq Computable.snd (cp_pow2.comp Computable.fst))

theorem cp_pP {pr : ℕ → Bool} (hpr : Computable pr) : ComputablePred (cp_sP pr) :=
  cp_exm (R := fun i a => a = 2 ^ i ∧ pr i = true) (cp_rng Computable.id)
    ((cp_eq Computable.snd (cp_pow2.comp Computable.fst)).cp_and
      (cp_eq (hpr.comp Computable.fst) (Computable.const true)))

theorem cp_pE {e : ℕ → ℕ → Bool} (he : Computable₂ e) :
    ComputablePred fun p : ℕ × ℕ => cp_sE e p.1 p.2 :=
  cp_exm (R := fun i (p : ℕ × ℕ) => ∃ j ∈ List.range (p.2 + 1),
      p.1 = 2 ^ i ∧ p.2 = 2 ^ j ∧ e i j = true) (cp_rng Computable.fst)
    (cp_exm (R := fun j (p : ℕ × ℕ × ℕ) => p.2.1 = 2 ^ p.1 ∧ p.2.2 = 2 ^ j ∧ e p.1 j = true)
      (cp_rng (Computable.snd.comp Computable.snd))
      ((cp_eq (Computable.fst.comp (Computable.snd.comp Computable.snd))
          (cp_pow2.comp (Computable.fst.comp Computable.snd))).cp_and
        ((cp_eq (Computable.snd.comp (Computable.snd.comp Computable.snd)) (cp_pow2.comp Computable.fst)).cp_and
          (cp_eq (he.comp (Computable.fst.comp Computable.snd) Computable.fst) (Computable.const true)))))

section
variable {α : Type} [Primcodable α] {a r q : α → cp_En}

theorem cp_c1 (ha : Computable a) : Computable fun x => (a x).1 := Computable.fst.comp ha
theorem cp_c2 (ha : Computable a) : Computable fun x => (a x).2.1 := Computable.fst.comp (Computable.snd.comp ha)
theorem cp_c3 (ha : Computable a) : Computable fun x => (a x).2.2.1 :=
  Computable.fst.comp (Computable.snd.comp (Computable.snd.comp ha))
theorem cp_c4 (ha : Computable a) : Computable fun x => (a x).2.2.2 :=
  Computable.snd.comp (Computable.snd.comp (Computable.snd.comp ha))

theorem cp_pbase (ha : Computable a) : ComputablePred fun x => cp_base (a x) := by
  have hg : Computable fun x => (a x).2.2.1.getD 1 0 :=
    (Primrec.list_getD 0).to_comp.comp (cp_c3 ha) (Computable.const 1)
  exact ((cp_eq (cp_c1 ha) (Computable.const 0)).cp_and
    ((cp_eq (cp_c3 ha) (Computable.list_cons.comp (Computable.const 0)
        (Computable.list_cons.comp hg (Computable.const [])))).cp_and
      ((cp_lt hg (Computable.list_length.comp (cp_c2 ha))).cp_and
        (cp_eq (cp_c4 ha) ((Primrec.list_getD 0).to_comp.comp (cp_c2 ha) hg))))).cp_or
    ((cp_eq (cp_c1 ha) (Computable.const 1)).cp_and
      ((cp_eq (cp_c3 ha) (Computable.const [0])).cp_and (cp_eq (cp_c4 ha) (Computable.const 0))))

theorem cp_pstep {e : ℕ → ℕ → Bool} {pr : ℕ → Bool} (he : Computable₂ e) (hpr : Computable pr)
    (ha : Computable a) (hr : Computable r) (hq : Computable q) :
    ComputablePred fun x => cp_step e pr (a x) (r x) (q x) := by
  have k1 (l : List ℕ) : ComputablePred fun x => (a x).2.2.1 = l ++ (r x).2.2.1 :=
    cp_eq (cp_c3 ha) (Computable.list_append.comp (Computable.const l) (cp_c3 hr))
  have k2 (l : List ℕ) : ComputablePred fun x => (a x).2.2.1 = l ++ (r x).2.2.1 ++ (q x).2.2.1 :=
    cp_eq (cp_c3 ha) (Computable.list_append.comp
      (Computable.list_append.comp (Computable.const l) (cp_c3 hr)) (cp_c3 hq))
  have c (n : ℕ) {b : α → cp_En} (hb : Computable b) : ComputablePred fun x => (b x).1 = n :=
    cp_eq (cp_c1 hb) (Computable.const n)
  exact (cp_eq (cp_c2 hr) (cp_c2 ha)).cp_and ((cp_eq (cp_c2 hq) (cp_c2 ha)).cp_and
    (((c 0 ha).cp_and ((c 0 hr).cp_and ((c 0 hq).cp_and ((k2 _).cp_and
      (cp_eq (cp_c4 ha) (Primrec.nat_add.to_comp.comp (cp_c4 hr) (cp_c4 hq))))))).cp_or
    (((c 1 ha).cp_and ((c 0 hr).cp_and ((c 0 hq).cp_and
      (((k2 _).cp_and (cp_ptv (cp_c4 ha) (cp_eq (cp_c4 hr) (cp_c4 hq)))).cp_or
      (((k1 _).cp_and (cp_ptv (cp_c4 ha) (cp_cmp cp_pS (cp_c4 hr)))).cp_or
      (((k1 _).cp_and (cp_ptv (cp_c4 ha) (cp_cmp (cp_pP hpr) (cp_c4 hr)))).cp_or
      ((k2 _).cp_and (cp_ptv (cp_c4 ha) (cp_cmp (cp_pE he) ((cp_c4 hr).pair (cp_c4 hq))))))))))).cp_or
    ((c 1 ha).cp_and ((c 1 hr).cp_and ((c 1 hq).cp_and ((k2 _).cp_and
      (cp_ptv (cp_c4 ha) ((cp_eq (cp_c4 hr) (Computable.const 1)).not.cp_or
        (cp_eq (cp_c4 hq) (Computable.const 1)))))))))))

theorem cp_pall {β : ℕ → ℕ → ℕ} (hβ : Computable₂ β) {T : α → List cp_En} (hT : Computable T)
    (ha : Computable a) : ComputablePred fun x => cp_all β (T x) (a x) := by
  have ht : Computable fun x => (a x).2.2.1.tail := Primrec.list_tail.to_comp.comp (cp_c3 ha)
  refine (cp_eq (cp_c1 ha) (Computable.const 1)).cp_and
    ((cp_eq (cp_c3 ha) (Computable.list_cons.comp (Computable.const 4) ht)).cp_and
    (((cp_eq (cp_c4 ha) (Computable.const 1)).cp_and ?_).cp_or
      ((cp_eq (cp_c4 ha) (Computable.const 0)).cp_and ?_)))
  · refine cp_alm (R := fun w x => ∃ r ∈ T x, r = (1, (a x).2.1 ++ [w], (a x).2.2.1.tail, 1))
      (cp_rng (hβ.comp (Primrec.nat_add.to_comp.comp (Computable.list_length.comp (cp_c2 ha))
        (Computable.list_length.comp (cp_c3 ha))) (cp_sum.comp (cp_c2 ha)))) ?_
    refine cp_exm (R := fun (r : cp_En) (p : ℕ × α) =>
      r = (1, (a p.2).2.1 ++ [p.1], (a p.2).2.2.1.tail, 1)) (hT.comp Computable.snd) ?_
    refine cp_eq Computable.fst ((Computable.const 1).pair (Computable.pair ?_ (Computable.pair ?_ (Computable.const 1))))
    · exact Computable.list_concat.comp ((cp_c2 ha).comp (Computable.snd.comp Computable.snd))
        (Computable.fst.comp Computable.snd)
    · exact ht.comp (Computable.snd.comp Computable.snd)
  · refine cp_exm (R := fun (r : cp_En) x =>
      r = (1, (a x).2.1 ++ [r.2.1.getD (a x).2.1.length 0], (a x).2.2.1.tail, 0)) hT ?_
    refine cp_eq Computable.fst ((Computable.const 1).pair (Computable.pair ?_ (Computable.pair ?_ (Computable.const 0))))
    · exact Computable.list_concat.comp ((cp_c2 ha).comp Computable.snd)
        ((Primrec.list_getD 0).to_comp.comp (cp_c2 Computable.fst)
          (Computable.list_length.comp ((cp_c2 ha).comp Computable.snd)))
    · exact ht.comp Computable.snd

end

theorem cp_pcl {e : ℕ → ℕ → Bool} {pr : ℕ → Bool} {β : ℕ → ℕ → ℕ} (he : Computable₂ e)
    (hpr : Computable pr) (hβ : Computable₂ β) : ComputablePred (cp_cl e pr β) := by
  refine cp_alm (R := fun a T => cp_J e pr β T a) Computable.id ?_
  refine (cp_pbase Computable.fst).cp_or (ComputablePred.cp_or ?_ (cp_pall hβ Computable.snd Computable.fst))
  refine cp_exm (R := fun r (p : cp_En × List cp_En) => ∃ q ∈ p.2, cp_step e pr p.1 r q)
    Computable.snd ?_
  exact cp_exm (R := fun q (p : cp_En × cp_En × List cp_En) => cp_step e pr p.2.1 p.1 q)
    (Computable.snd.comp Computable.snd)
    (cp_pstep he hpr (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.fst.comp Computable.snd) Computable.fst)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-483443.R2.H1.lean (via LTS Wiki)
theorem cp_re_ex {α σ : Type} [Primcodable α] [Primcodable σ] {R : α → σ → Prop}
    (h : ComputablePred fun p : α × σ => R p.1 p.2) : REPred fun a => ∃ s, R a s := by
  classical
  have h' : Computable fun p : α × σ => decide (R p.1 p.2) := h.decide
  let g : α × ℕ → Bool := fun p =>
    Option.casesOn (Encodable.decode (α := σ) p.2) false fun s => decide (R p.1 s)
  have hg : Computable g :=
    Computable.option_casesOn (Computable.decode.comp Computable.snd) (Computable.const false)
      (Computable.to₂ (h'.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)))
  have hre_ex : REPred (fun a : α => (Nat.rfind (fun n => Part.some (g (a, n)))).Dom) :=
    Partrec.dom_re (Partrec.rfind (hg.partrec))
  refine hre_ex.of_eq fun a => ?_
  have key : (∃ s, R a s) ↔ ∃ n, g (a, n) = true := by
    constructor
    · rintro ⟨s, hs⟩
      refine ⟨Encodable.encode s, ?_⟩
      simp only [g, Encodable.encodek]
      simpa using hs
    · rintro ⟨n, hn⟩
      simp only [g] at hn
      cases hd : Encodable.decode (α := σ) n with
      | none => rw [hd] at hn; cases hn
      | some s => rw [hd] at hn; exact ⟨s, by simpa using hn⟩
  rw [key]
  constructor
  · intro hdom
    obtain ⟨n, hn⟩ := Part.dom_iff_mem.mp hdom
    exact ⟨n, by simpa using (Nat.mem_rfind.mp hn).1⟩
  · intro hne
    refine Part.dom_iff_mem.mpr ⟨Nat.find hne, Nat.mem_rfind.mpr ⟨by simpa using Nat.find_spec hne, ?_⟩⟩
    intro m hm
    have := Nat.find_min hne hm
    simpa using Bool.eq_false_iff.mpr this

/-! ### soundness and completeness of certificates -/

theorem cp_snoc_ofFn {k : ℕ} (x : Fin k → ℕ) (w : ℕ) :
    List.ofFn (Fin.snoc (α := fun _ => ℕ) x w : Fin (k + 1) → ℕ) = List.ofFn x ++ [w] := by
  rw [List.ofFn_succ']
  simp [List.concat_eq_append]

theorem cp_tv_iff {v : ℕ} {X : Prop} (h : cp_tv v X) : v = 1 ↔ X := by
  rcases h with ⟨h, hx⟩ | ⟨h, hx⟩
  · exact ⟨fun _ => hx, fun _ => h⟩
  · exact ⟨fun h' => by omega, fun h' => absurd h' hx⟩

theorem cp_sS_iff (a : ℕ) : cp_sS a ↔ SN a := by
  constructor
  · rintro ⟨i, _, h⟩; exact ⟨i, h⟩
  · rintro ⟨i, h⟩
    have := Nat.lt_two_pow_self (n := i)
    exact ⟨i, List.mem_range.2 (by omega), h⟩

theorem cp_sP_iff {W : Wd} {pr : ℕ → Bool} (hpW : ∀ i, W.P i ↔ pr i = true) (a : ℕ) :
    cp_sP pr a ↔ PN W a := by
  constructor
  · rintro ⟨i, _, h, h'⟩; exact ⟨i, h, (hpW i).2 h'⟩
  · rintro ⟨i, h, h'⟩
    have := Nat.lt_two_pow_self (n := i)
    exact ⟨i, List.mem_range.2 (by omega), h, (hpW i).1 h'⟩

theorem cp_sE_iff {W : Wd} {e : ℕ → ℕ → Bool} (heW : ∀ i j, W.E i j ↔ e i j = true) (a b : ℕ) :
    cp_sE e a b ↔ EN W a b := by
  constructor
  · rintro ⟨i, _, j, _, h1, h2, h3⟩; exact ⟨i, j, h1, h2, (heW i j).2 h3⟩
  · rintro ⟨i, j, h1, h2, h3⟩
    have := Nat.lt_two_pow_self (n := i)
    have := Nat.lt_two_pow_self (n := j)
    exact ⟨i, List.mem_range.2 (by omega), j, List.mem_range.2 (by omega), h1, h2, (heW i j).1 h3⟩

/-- bounded witnesses for the quantifier over all numbers -/
def cp_Bd (W : Wd) (β : ℕ → ℕ → ℕ) : Prop :=
  ∀ (s b k : ℕ) (x : Fin k → ℕ), k ≤ s → (∀ i, x i ≤ b) → ∀ z : ℕ, ∃ w ≤ β s b,
    PM W s (List.replicate s Mv.bo) (Fin.snoc (α := fun _ => ℕ) x z) (Fin.snoc (α := fun _ => ℕ) x w)

theorem cp_all_bd {W : Wd} {β : ℕ → ℕ → ℕ} (hbd : cp_Bd W β) {k : ℕ}
    (φ : L0.BoundedFormula Empty (k + 1)) (x : Fin k → ℕ) (s b : ℕ) (hk : k ≤ s)
    (hs : (cp_fc φ).length ≤ s) (hb : ∀ i, x i ≤ b)
    (H : ∀ w ≤ β s b, cp_rz W φ (Fin.snoc (α := fun _ => ℕ) x w)) (z : ℕ) :
    cp_rz W φ (Fin.snoc (α := fun _ => ℕ) x z) := by
  obtain ⟨w, hw, hP⟩ := hbd s b k x hk hb z
  exact (cp_transfer W s _ φ s _ _ hP hs hs).2 (H w hw)

theorem cp_fc_inj {k : ℕ} {φ ψ : L0.BoundedFormula Empty k} (h : cp_fc φ = cp_fc ψ) : φ = ψ :=
  (cp_V.sentenceCode_prefix_inj cp_fInj cp_rInj φ ψ [] [] (by simpa [cp_fc] using h)).1

theorem cp_sound_t (W : Wd) {e : ℕ → ℕ → Bool} {pr : ℕ → Bool} {β : ℕ → ℕ → ℕ} {T : List cp_En}
    (hT : cp_cl e pr β T) : ∀ (n k : ℕ) (x : Fin k → ℕ) (c : List ℕ) (v : ℕ), c.length < n →
    (0, List.ofFn x, c, v) ∈ T →
    ∃ t : L0.Term (Empty ⊕ Fin k), cp_tc t = c ∧ cp_tr W x t = v := by
  intro n
  induction n with
  | zero => intro k x c v h; omega
  | succ n ih =>
    intro k x c v hn hm
    rcases hT _ hm with (⟨_, h2, h3, h4⟩ | ⟨h1, _⟩) | ⟨⟨r1, r2, r3, r4⟩, hr, ⟨q1, q2, q3, q4⟩, hq, hst⟩ | ⟨h1, _⟩
    · dsimp only at h2 h3 h4
      rw [List.length_ofFn] at h3
      refine ⟨.var (.inr ⟨c.getD 1 0, h3⟩), ?_, ?_⟩
      · rw [cp_tc_var]; exact h2.symm
      · have key : ∀ (j : ℕ) (hj : j < k), x ⟨j, hj⟩ = (List.ofFn x).getD j 0 := by
          intro j hj
          simp [List.getD_eq_getElem?_getD, hj]
        rw [cp_tr_var, h4]
        exact key _ h3
    · exact absurd h1 (by simp)
    · obtain ⟨he1, he2, hst⟩ := hst
      dsimp only at he1 he2 hst
      subst he1 he2
      rcases hst with ⟨_, h1, h2, h3, h4⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · subst h1 h2
        have hl := congrArg List.length h3
        simp only [List.length_append, List.length_cons, List.length_nil] at hl
        obtain ⟨s, hs, hs'⟩ := ih k x r3 r4 (by omega) hr
        obtain ⟨t, ht, ht'⟩ := ih k x q3 q4 (by omega) hq
        exact ⟨cp_add s t, by rw [cp_tc_add, hs, ht, h3], by rw [cp_tr_add, hs', ht', h4]⟩
      · exact absurd h1 (by simp)
      · exact absurd h1 (by simp)
    · exact absurd h1 (by simp)

theorem cp_sound_f {W : Wd} {e : ℕ → ℕ → Bool} {pr : ℕ → Bool} {β : ℕ → ℕ → ℕ}
    (heW : ∀ i j, W.E i j ↔ e i j = true) (hpW : ∀ i, W.P i ↔ pr i = true) (hbd : cp_Bd W β)
    {T : List cp_En} (hT : cp_cl e pr β T) :
    ∀ (n k : ℕ) (x : Fin k → ℕ) (c : List ℕ) (v : ℕ), c.length < n →
    (1, List.ofFn x, c, v) ∈ T →
    ∃ φ : L0.BoundedFormula Empty k, cp_fc φ = c ∧ (v = 1 ↔ cp_rz W φ x) := by
  intro n
  induction n with
  | zero => intro k x c v h; omega
  | succ n ih =>
    intro k x c v hn hm
    rcases hT _ hm with (⟨h1, _⟩ | ⟨_, h2, h3⟩) | ⟨⟨r1, r2, r3, r4⟩, hr, ⟨q1, q2, q3, q4⟩, hq, hst⟩ | ⟨_, h2, h3⟩
    · exact absurd h1 (by simp)
    · dsimp only at h2 h3
      refine ⟨.falsum, by rw [cp_fc_0, h2], ?_⟩
      rw [cp_rz_0, h3]
      simp
    · obtain ⟨he1, he2, hst⟩ := hst
      dsimp only at he1 he2 hst
      subst he1 he2
      rcases hst with ⟨h1, _⟩ | ⟨_, h1, h2, h3⟩ | ⟨_, h1, h2, h3, h4⟩
      · exact absurd h1 (by simp)
      · subst h1 h2
        obtain ⟨s, hs, hs'⟩ := cp_sound_t W hT _ k x r3 r4 (Nat.lt_succ_self _) hr
        obtain ⟨t, ht, ht'⟩ := cp_sound_t W hT _ k x q3 q4 (Nat.lt_succ_self _) hq
        rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
        · refine ⟨.equal s t, by rw [cp_fc_1, hs, ht, h3], ?_⟩
          rw [cp_rz_1, hs', ht']
          exact cp_tv_iff h4
        · refine ⟨cp_S s, by rw [cp_fc_S, hs, h3], ?_⟩
          rw [cp_rz_S, hs', ← cp_sS_iff]
          exact cp_tv_iff h4
        · refine ⟨cp_P s, by rw [cp_fc_P, hs, h3], ?_⟩
          rw [cp_rz_P, hs', ← cp_sP_iff hpW]
          exact cp_tv_iff h4
        · refine ⟨cp_E s t, by rw [cp_fc_E, hs, ht, h3], ?_⟩
          rw [cp_rz_E, hs', ht', ← cp_sE_iff heW]
          exact cp_tv_iff h4
      · subst h1 h2
        have hl := congrArg List.length h3
        simp only [List.length_append, List.length_cons, List.length_nil] at hl
        obtain ⟨φ, hs, hs'⟩ := ih k x r3 r4 (by omega) hr
        obtain ⟨ψ, ht, ht'⟩ := ih k x q3 q4 (by omega) hq
        refine ⟨.imp φ ψ, by rw [cp_fc_imp, hs, ht, h3], ?_⟩
        rw [cp_rz_imp, ← hs', ← ht', cp_tv_iff h4]
        tauto
    · dsimp only at h2 h3
      obtain ⟨d, hd⟩ : ∃ d, d = c.tail := ⟨_, rfl⟩
      rw [← hd] at h2 h3
      have hl := congrArg List.length h2
      rw [List.length_cons] at hl
      rcases h3 with ⟨h3, h4⟩ | ⟨h3, r, hr, h4⟩
      · have H : ∀ w ≤ β ((List.ofFn x).length + c.length) (List.ofFn x).sum,
            ∃ φ : L0.BoundedFormula Empty (k + 1), cp_fc φ = d ∧
              cp_rz W φ (Fin.snoc (α := fun _ => ℕ) x w) := by
          intro w hw
          obtain ⟨r, hr, h5⟩ := h4 w (List.mem_range.2 (by omega))
          rw [h5, ← cp_snoc_ofFn] at hr
          obtain ⟨φ, h6, h7⟩ := ih (k + 1) _ d 1 (by omega) hr
          exact ⟨φ, h6, h7.1 rfl⟩
        obtain ⟨φ, h6, _⟩ := H 0 (Nat.zero_le _)
        refine ⟨.all φ, by rw [cp_fc_all, h6, h2], ?_⟩
        rw [cp_rz_all]
        refine ⟨fun _ => ?_, fun _ => h3⟩
        refine cp_all_bd hbd φ x ((List.ofFn x).length + c.length) (List.ofFn x).sum
          (by rw [List.length_ofFn]; omega) (by rw [h6]; omega) ?_ ?_
        · intro i
          exact List.le_sum_of_mem (List.mem_ofFn.2 ⟨i, rfl⟩)
        · intro w hw
          obtain ⟨ψ, h8, h9⟩ := H w hw
          rw [cp_fc_inj (h6.trans h8.symm)]
          exact h9
      · obtain ⟨w, hw⟩ : ∃ w, w = r.2.1.getD (List.ofFn x).length 0 := ⟨_, rfl⟩
        rw [← hw] at h4
        rw [h4, ← cp_snoc_ofFn] at hr
        obtain ⟨φ, h6, h7⟩ := ih (k + 1) _ d 0 (by omega) hr
        refine ⟨.all φ, by rw [cp_fc_all, h6, h2], ?_⟩
        rw [cp_rz_all, h3]
        exact ⟨fun h => absurd h (by simp), fun h => h7.2 (h w)⟩

open Classical in
noncomputable def cp_vl (P : Prop) : ℕ := if P then 1 else 0

theorem cp_vl_tv {P X : Prop} (h : P ↔ X) : cp_tv (cp_vl P) X := by
  unfold cp_vl cp_tv
  by_cases hP : P
  · left; exact ⟨if_pos hP, h.1 hP⟩
  · right; exact ⟨if_neg hP, fun hx => hP (h.2 hx)⟩

theorem cp_J_mono {e : ℕ → ℕ → Bool} {pr : ℕ → Bool} {β : ℕ → ℕ → ℕ} {T T' : List cp_En}
    (h : ∀ a ∈ T, a ∈ T') {a : cp_En} (H : cp_J e pr β T a) : cp_J e pr β T' a := by
  rcases H with H | ⟨r, hr, q, hq, H⟩ | ⟨h1, h2, ⟨h3, h4⟩ | ⟨h3, r, hr, h4⟩⟩
  · exact Or.inl H
  · exact Or.inr (Or.inl ⟨r, h r hr, q, h q hq, H⟩)
  · refine Or.inr (Or.inr ⟨h1, h2, Or.inl ⟨h3, fun w hw => ?_⟩⟩)
    obtain ⟨r, hr, h5⟩ := h4 w hw
    exact ⟨r, h r hr, h5⟩
  · exact Or.inr (Or.inr ⟨h1, h2, Or.inr ⟨h3, r, h r hr, h4⟩⟩)

theorem cp_add_en {e : ℕ → ℕ → Bool} {pr : ℕ → Bool} {β : ℕ → ℕ → ℕ} {T : List cp_En}
    {a : cp_En} (hT : cp_cl e pr β T) (H : cp_J e pr β T a) : ∃ T', cp_cl e pr β T' ∧ a ∈ T' := by
  refine ⟨a :: T, ?_, List.mem_cons_self⟩
  intro b hb
  have hm : ∀ a' ∈ T, a' ∈ a :: T := fun _ h => List.mem_cons_of_mem _ h
  rcases List.mem_cons.1 hb with rfl | hb
  · exact cp_J_mono hm H
  · exact cp_J_mono hm (hT b hb)

theorem cp_two {e : ℕ → ℕ → Bool} {pr : ℕ → Bool} {β : ℕ → ℕ → ℕ} {r q a : cp_En}
    (h1 : ∃ T, cp_cl e pr β T ∧ r ∈ T) (h2 : ∃ T, cp_cl e pr β T ∧ q ∈ T)
    (H : cp_step e pr a r q) : ∃ T, cp_cl e pr β T ∧ a ∈ T := by
  obtain ⟨T, hT, hr⟩ := h1
  obtain ⟨T', hT', hq⟩ := h2
  refine cp_add_en (T := T ++ T') ?_ (Or.inr (Or.inl ⟨r, List.mem_append_left _ hr, q,
    List.mem_append_right _ hq, H⟩))
  intro b hb
  rcases List.mem_append.1 hb with hb | hb
  · exact cp_J_mono (fun _ h => List.mem_append_left _ h) (hT b hb)
  · exact cp_J_mono (fun _ h => List.mem_append_right _ h) (hT' b hb)

theorem cp_nil {e : ℕ → ℕ → Bool} {pr : ℕ → Bool} {β : ℕ → ℕ → ℕ} : cp_cl e pr β [] :=
  fun _ h => absurd h List.not_mem_nil

theorem cp_compl_t (W : Wd) (e : ℕ → ℕ → Bool) (pr : ℕ → Bool) (β : ℕ → ℕ → ℕ) {k : ℕ}
    (x : Fin k → ℕ) (t : L0.Term (Empty ⊕ Fin k)) :
    ∃ T, cp_cl e pr β T ∧ ((0, List.ofFn x, cp_tc t, cp_tr W x t) : cp_En) ∈ T := by
  induction t using cp_term_ind with
  | hv y =>
    rcases y with y | i
    · exact y.elim
    · refine cp_add_en cp_nil (Or.inl (Or.inl ⟨rfl, rfl, ?_, ?_⟩))
      · simp [cp_tc_var]
      · simp [cp_tc_var, cp_tr_var, List.getD_eq_getElem?_getD]
  | ha s t hs ht =>
    refine cp_two hs ht ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl, ?_, ?_⟩⟩
    · exact cp_tc_add s t
    · exact cp_tr_add W x s t

theorem cp_compl_f {W : Wd} {e : ℕ → ℕ → Bool} {pr : ℕ → Bool} (β : ℕ → ℕ → ℕ)
    (heW : ∀ i j, W.E i j ↔ e i j = true) (hpW : ∀ i, W.P i ↔ pr i = true) :
    ∀ (k : ℕ) (φ : L0.BoundedFormula Empty k) (x : Fin k → ℕ),
    ∃ T, cp_cl e pr β T ∧ ((1, List.ofFn x, cp_fc φ, cp_vl (cp_rz W φ x)) : cp_En) ∈ T := by
  intro k φ
  induction k, φ using cp_form_ind with
  | h0 k =>
    intro x
    exact cp_add_en cp_nil (Or.inl (Or.inr ⟨rfl, rfl, if_neg (fun h => h)⟩))
  | h1 k s t =>
    intro x
    exact cp_two (cp_compl_t W e pr β x s) (cp_compl_t W e pr β x t)
      ⟨rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl, Or.inl ⟨cp_fc_1 s t, cp_vl_tv (cp_rz_1 W x s t)⟩⟩)⟩
  | h2 k t =>
    intro x
    exact cp_two (cp_compl_t W e pr β x t) (cp_compl_t W e pr β x t)
      ⟨rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl, Or.inr (Or.inl ⟨cp_fc_S t,
        cp_vl_tv ((cp_rz_S W x t).trans (cp_sS_iff _).symm)⟩)⟩)⟩
  | h3 k t =>
    intro x
    exact cp_two (cp_compl_t W e pr β x t) (cp_compl_t W e pr β x t)
      ⟨rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl, Or.inr (Or.inr (Or.inl ⟨cp_fc_P t,
        cp_vl_tv ((cp_rz_P W x t).trans (cp_sP_iff hpW _).symm)⟩))⟩)⟩
  | h4 k s t =>
    intro x
    exact cp_two (cp_compl_t W e pr β x s) (cp_compl_t W e pr β x t)
      ⟨rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl, Or.inr (Or.inr (Or.inr ⟨cp_fc_E s t,
        cp_vl_tv ((cp_rz_E W x s t).trans (cp_sE_iff heW _ _).symm)⟩))⟩)⟩
  | h5 k φ ψ ih1 ih2 =>
    intro x
    refine cp_two (ih1 x) (ih2 x)
      ⟨rfl, rfl, Or.inr (Or.inr ⟨rfl, rfl, rfl, cp_fc_imp φ ψ, cp_vl_tv ?_⟩)⟩
    dsimp only
    rw [cp_rz_imp, cp_tv_iff (cp_vl_tv (Iff.refl (cp_rz W φ x))),
      cp_tv_iff (cp_vl_tv (Iff.refl (cp_rz W ψ x)))]
    tauto
  | h6 k φ ih =>
    intro x
    by_cases hx : cp_rz W (.all φ) x
    · choose T hT hm using fun w : ℕ => ih (Fin.snoc (α := fun _ => ℕ) x w)
      refine cp_add_en (T := (List.range (β ((List.ofFn x).length +
        (cp_fc (.all φ)).length) (List.ofFn x).sum + 1)).flatMap T) ?_
        (Or.inr (Or.inr ⟨rfl, rfl, Or.inl ⟨if_pos hx, ?_⟩⟩))
      · intro a ha
        obtain ⟨w, hw, ha⟩ := List.mem_flatMap.1 ha
        exact cp_J_mono (fun b hb => List.mem_flatMap.2 ⟨w, hw, hb⟩) (hT w a ha)
      · intro w hw
        refine ⟨_, List.mem_flatMap.2 ⟨w, hw, hm w⟩, ?_⟩
        rw [cp_snoc_ofFn]
        have : cp_vl (cp_rz W φ (Fin.snoc (α := fun _ => ℕ) x w)) = 1 :=
          if_pos ((cp_rz_all W x φ).1 hx w)
        rw [this]
        rfl
    · have hx' := hx
      rw [cp_rz_all, not_forall] at hx'
      obtain ⟨w, hw⟩ := hx'
      obtain ⟨T, hT, hm⟩ := ih (Fin.snoc (α := fun _ => ℕ) x w)
      refine cp_add_en hT (Or.inr (Or.inr ⟨rfl, rfl, Or.inr ⟨if_neg hx, _, hm, ?_⟩⟩))
      have : cp_vl (cp_rz W φ (Fin.snoc (α := fun _ => ℕ) x w)) = 0 := if_neg hw
      rw [this, cp_snoc_ofFn]
      simp [cp_fc_all]

/-! ### decision -/

theorem cp_mem (W : Wd) (φ : L0.Sentence) :
    φ ∈ @completeTheory L0 ℕ (strN W) ↔ cp_rz W φ Fin.elim0 := by
  let _ := strN W
  rw [mem_completeTheory]
  unfold Sentence.Realize Formula.Realize cp_rz
  exact iff_of_eq (congrArg₂ (fun a b => BoundedFormula.Realize φ a b)
    (Subsingleton.elim _ _) (Subsingleton.elim _ _))

theorem cp_true_iff {W : Wd} {e : ℕ → ℕ → Bool} {pr : ℕ → Bool} {β : ℕ → ℕ → ℕ}
    (heW : ∀ i j, W.E i j ↔ e i j = true) (hpW : ∀ i, W.P i ↔ pr i = true) (hbd : cp_Bd W β)
    (c : List ℕ) : (∃ φ ∈ @completeTheory L0 ℕ (strN W), sentenceCode cp_fId cp_rId φ = c) ↔
      ∃ T : List cp_En, cp_cl e pr β T ∧ ∃ a ∈ T, a = (1, [], c, 1) := by
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    rw [cp_mem] at hφ
    obtain ⟨T, hT, hm⟩ := cp_compl_f β heW hpW 0 φ Fin.elim0
    refine ⟨T, hT, _, hm, ?_⟩
    have : cp_vl (cp_rz W φ Fin.elim0) = 1 := if_pos hφ
    rw [this]
    rfl
  · rintro ⟨T, hT, a, hm, rfl⟩
    obtain ⟨φ, h1, h2⟩ := cp_sound_f heW hpW hbd hT _ 0 Fin.elim0 c 1 (Nat.lt_succ_self _) hm
    exact ⟨φ, (cp_mem W φ).2 (h2.1 rfl), h1⟩

def cp_ft : List (List ℕ) := [ [2, 0, 0] ]
def cp_rt : List (List ℕ) := [ [1, 0, 0], [1, 1, 0], [2, 2, 0] ]

theorem cp_ft_c : ∀ k (f : L0.Functions k), cp_V.hasArityId cp_ft k (cp_fId k f) = true
  | 0, f => f.elim
  | 1, f => f.elim
  | 2, () => rfl
  | _ + 3, f => f.elim
theorem cp_rt_c : ∀ k (r : L0.Relations k), cp_V.hasArityId cp_rt k (cp_rId k r) = true
  | 0, f => f.elim
  | 1, false => rfl
  | 1, true => rfl
  | 2, () => rfl
  | _ + 3, f => f.elim
theorem cp_ft_s (k id : ℕ) (h : cp_V.hasArityId cp_ft k id = true) :
    ∃ f : L0.Functions k, cp_fId k f = id := by
  simp [cp_V.hasArityId, cp_ft] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨(), rfl⟩
theorem cp_rt_s (k id : ℕ) (h : cp_V.hasArityId cp_rt k id = true) :
    ∃ r : L0.Relations k, cp_rId k r = id := by
  simp [cp_V.hasArityId, cp_rt] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩
  · exact ⟨(), rfl⟩

theorem cp_neg_iff (W : Wd) (c : List ℕ) :
    (¬ ∃ φ ∈ @completeTheory L0 ℕ (strN W), sentenceCode cp_fId cp_rId φ = c) ↔
      (¬ cp_V.isValidSentCode cp_ft cp_rt c = true ∨
        ∃ φ ∈ @completeTheory L0 ℕ (strN W), sentenceCode cp_fId cp_rId φ = [3] ++ c ++ [0]) := by
  constructor
  · intro h
    by_cases hv : cp_V.isValidSentCode cp_ft cp_rt c = true
    · right
      obtain ⟨φ, rfl⟩ := cp_V.isValidSentCode_sound (L := L0) cp_ft cp_rt cp_fId cp_rId
        cp_ft_s cp_rt_s c hv
      refine ⟨BoundedFormula.imp φ .falsum, ?_, rfl⟩
      rw [cp_mem]
      intro hφ
      exact h ⟨φ, (cp_mem W φ).2 hφ, rfl⟩
    · exact Or.inl hv
  · rintro (h | ⟨ψ, hψ, h⟩) ⟨φ, hφ, rfl⟩
    · exact h (cp_V.isValidSentCode_complete (L := L0) cp_ft cp_rt cp_fId cp_rId cp_ft_c cp_rt_c φ)
    · have h' : ψ = BoundedFormula.imp φ .falsum := cp_fc_inj h
      subst h'
      rw [cp_mem] at hψ hφ
      exact hψ hφ

theorem cp_main (W : Wd) (e : ℕ → ℕ → Bool) (pr : ℕ → Bool) (he : Computable₂ e) (hpr : Computable pr)
    (heW : ∀ i j, W.E i j ↔ e i j = true) (hpW : ∀ i, W.P i ↔ pr i = true)
    (β : ℕ → ℕ → ℕ) (hβ : Computable₂ β)
    (hbd : ∀ (s b k : ℕ) (x : Fin k → ℕ), k ≤ s → (∀ i, x i ≤ b) → ∀ z : ℕ, ∃ w ≤ β s b,
      PM W s (List.replicate s Mv.bo) (Fin.snoc (α := fun _ => ℕ) x z)
        (Fin.snoc (α := fun _ => ℕ) x w)) :
    @hasComputableCompleteTheory L0 (strN W) := by
  refine ⟨cp_fId, cp_rId, cp_fInj, cp_rInj, ComputablePred.computable_iff_re_compl_re'.2 ⟨?_, ?_⟩⟩
  · refine REPred.of_eq (cp_re_ex (R := fun (c : List ℕ) (T : List cp_En) =>
      cp_cl e pr β T ∧ ∃ a ∈ T, a = (1, [], c, 1)) ?_)
      fun c => (cp_true_iff heW hpW hbd c).symm
    refine (cp_cmp (cp_pcl he hpr hβ) Computable.snd).cp_and (cp_exm
      (R := fun (a : cp_En) (p : List ℕ × List cp_En) => a = (1, [], p.1, 1)) Computable.snd ?_)
    exact cp_eq Computable.fst ((Computable.const 1).pair ((Computable.const []).pair
      ((Computable.fst.comp Computable.snd).pair (Computable.const 1))))
  · refine REPred.of_eq (cp_re_ex (R := fun (c : List ℕ) (T : List cp_En) =>
      ¬ cp_V.isValidSentCode cp_ft cp_rt c = true ∨
        (cp_cl e pr β T ∧ ∃ a ∈ T, a = (1, [], [3] ++ c ++ [0], 1))) ?_) fun c => ?_
    · refine (cp_eq ((cp_V.primrec_isValidSentCode cp_ft cp_rt).to_comp.comp Computable.fst)
        (Computable.const true)).not.cp_or ((cp_cmp (cp_pcl he hpr hβ) Computable.snd).cp_and (cp_exm
        (R := fun (a : cp_En) (p : List ℕ × List cp_En) => a = (1, [], [3] ++ p.1 ++ [0], 1))
        Computable.snd ?_))
      exact cp_eq Computable.fst ((Computable.const 1).pair ((Computable.const []).pair
        ((Computable.list_append.comp (Computable.list_append.comp (Computable.const [3])
          (Computable.fst.comp Computable.snd)) (Computable.const [0])).pair (Computable.const 1))))
    · rw [cp_neg_iff, cp_true_iff heW hpW hbd, exists_or, exists_const]

end MO

namespace MO

/-- number of classes of finite words with marks at indices < n, no moves -/
def bd_C0 (G m n : ℕ) : ℕ :=
  m * (G + 1) * ((2 * (m * ((G + 1) * ((G + 1) * (2 * 2))))) ^ n * (((G + 1) * 2) ^ n) ^ n)

/-- tower of 2 of height q over c -/
def bd_tow (c : ℕ) : ℕ → ℕ
  | 0 => c
  | q + 1 => 2 ^ bd_tow c q

/-- number of classes for q moves -/
def bd_C (G m q n : ℕ) : ℕ := bd_tow (bd_C0 G m (n + q)) q

/-- the words bl k, bl l are equivalent for q moves when k, l are at least this -/
def bd_K (G m q : ℕ) : ℕ := m + wd_Nn G m q + (bd_C G m q 0 * bd_C G m q 0).factorial

/-- bound of one more pick, when q moves remain after it and all marks are at most b -/
def bd_f (G m q b : ℕ) : ℕ := off bl (b + 1 + bd_K G m (q + 1) + wd_Nn G m q + m + 1)

def bd_g (G m Q B : ℕ) : ℕ → ℕ
  | 0 => B
  | j + 1 => bd_f G m (Q - (j + 1)) (bd_g G m Q B j)

def bd_b (G m q n B : ℕ) : ℕ := bd_g G m (q + n) B n

end MO

namespace MO

/-! ### class count -/

def bd_r {m : ℕ} (hm : 1 ≤ m) (a : ℕ) : Fin m := ⟨a % m, Nat.mod_lt _ hm⟩
def bd_t (G a : ℕ) : Fin (G + 1) := ⟨min a G, by omega⟩

theorem bd_r_eq {m : ℕ} {hm : 1 ≤ m} {a b : ℕ} : bd_r hm a = bd_r hm b ↔ a ≡ b [MOD m] := by
  simp only [bd_r, Fin.mk.injEq]; exact Iff.rfl
theorem bd_t_eq {G a b : ℕ} : bd_t G a = bd_t G b ↔ min a G = min b G := by
  simp only [bd_t, Fin.mk.injEq]

/-- finite word, marks at indices `< n` inside the word -/
def bd_Ok (n : ℕ) (u : Wd) (x : Mk) : Prop :=
  u.inf = false ∧ (∀ a, n ≤ a → x a = none) ∧ ∀ a, u.ok (x a)

abbrev bd_T (G m n : ℕ) : Type :=
  (Fin m × Fin (G + 1)) × ((Fin n → Bool × (Fin m × (Fin (G + 1) × (Fin (G + 1) × (Bool × Bool))))) ×
    (Fin n → Fin n → Fin (G + 1) × Bool))

theorem bd_T_card (G m n : ℕ) : Fintype.card (bd_T G m n) = bd_C0 G m n := by
  simp only [bd_T, bd_C0, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_fun]

open Classical in
noncomputable def bd_d0 (G : ℕ) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (u : Wd) (x : Mk) : bd_T G m n :=
  ((bd_r hm u.len, bd_t G u.len),
    (fun a => ((x a).isSome, (bd_r hm ((x a).getD 0), (bd_t G ((x a).getD 0),
      (bd_t G (u.len - (x a).getD 0), (decide (u.P ((x a).getD 0)), decide (u.R ((x a).getD 0))))))),
     fun a b => (bd_t G ((x b).getD 0 - (x a).getD 0), decide (u.E ((x a).getD 0) ((x b).getD 0)))))

theorem bd_cls0 (G : ℕ) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) {u v : Wd} {x y : Mk} (hx : bd_Ok n u x)
    (hy : bd_Ok n v y) (h : bd_d0 G hm n u x = bd_d0 G hm n v y) : Bs G m u x v y := by
  have h1 := congrArg (fun z => z.1) h
  have h2 := fun a : Fin n => congrFun (congrArg (fun z => z.2.1) h) a
  have h3 := fun a b : Fin n => congrFun (congrFun (congrArg (fun z => z.2.2) h) a) b
  clear h
  simp only [bd_d0, Prod.mk.injEq, decide_eq_decide, bd_r_eq, bd_t_eq] at h1 h2 h3
  have hlt : ∀ a i, x a = some i → a < n := by
    intro a i h
    by_contra h4
    rw [hx.2.1 a (by omega)] at h; cases h
  refine Bs.mk (hx.1.trans hy.1.symm) (fun _ => h1) ?_ ?_ ?_
  · intro a
    by_cases ha : a < n
    · have := (h2 ⟨a, ha⟩).1
      simp only at this
      cases h4 : x a <;> cases h5 : y a <;> simp [h4, h5] at this ⊢
    · rw [hx.2.1 a (by omega), hy.2.1 a (by omega)]
  · intro a i j hi hj
    obtain ⟨_, a1, a2, a3, a4, a5⟩ := h2 ⟨a, hlt a i hi⟩
    simp only [hi, hj, Option.getD_some] at a1 a2 a3 a4 a5
    exact ⟨hx.2.2 a i hi, hy.2.2 a j hj, a1, a2, fun _ => a3, a4, a5⟩
  · intro a b i i' j j' hi hi' hj hj'
    have := h3 ⟨a, hlt a i hi⟩ ⟨b, hlt b i' hi'⟩
    simp only [hi, hj, hi', hj', Option.getD_some] at this
    exact this

theorem bd_C_succ (G m q n : ℕ) : bd_C G m (q + 1) n = 2 ^ bd_C G m q (n + 1) := by
  show 2 ^ bd_tow (bd_C0 G m (n + (q + 1))) q = 2 ^ bd_tow (bd_C0 G m (n + 1 + q)) q
  rw [show n + (q + 1) = n + 1 + q by omega]

open Classical in
theorem bd_cls (G : ℕ) {m : ℕ} (hm : 1 ≤ m) (q : ℕ) : ∀ n, ∃ f : Wd → Mk → Fin (bd_C G m q n),
    ∀ u v x y, bd_Ok n u x → bd_Ok n v y → f u x = f v y →
      Pr G m (List.replicate q Mv.bo) u x v y := by
  induction q with
  | zero =>
    intro n
    have e := Fintype.equivFinOfCardEq (bd_T_card G m n)
    exact ⟨fun u x => e (bd_d0 G hm n u x), fun u v x y hx hy h =>
      bd_cls0 G hm n hx hy (e.injective h)⟩
  | succ q ih =>
    intro n
    obtain ⟨f, hf⟩ := ih (n + 1)
    have hc : Fintype.card (Fin (bd_C G m q (n + 1)) → Bool) = bd_C G m (q + 1) n := by
      rw [bd_C_succ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have e := Fintype.equivFinOfCardEq hc
    refine ⟨fun u x => e (fun c => decide (∃ i, u.ok i ∧ f u (push i x) = c)), ?_⟩
    intro u v x y hx hy h
    have h1 := fun c => congrFun (e.injective h) c
    simp only [decide_eq_decide] at h1
    have hs : ∀ (u : Wd) (x : Mk) i, bd_Ok n u x → u.ok i → bd_Ok (n + 1) u (push i x) := by
      intro u x i hx hi
      refine ⟨hx.1, fun a ha => ?_, fun a => ?_⟩
      · cases a with
        | zero => omega
        | succ a => exact hx.2.1 a (by omega)
      · cases a with
        | zero => exact hi
        | succ a => exact hx.2.2 a
    show Pr G m (Mv.bo :: List.replicate q Mv.bo) u x v y
    rw [wd_cons0]
    refine ⟨fun _ i hi => ?_, fun _ j hj => ?_⟩
    · obtain ⟨j, hj, h2⟩ := (h1 _).1 ⟨i, hi, rfl⟩
      exact ⟨j, hj, hf _ _ _ _ (hs u x i hx hi) (hs v y j hy hj) h2.symm⟩
    · obtain ⟨i, hi, h2⟩ := (h1 _).2 ⟨j, hj, rfl⟩
      exact ⟨i, hi, hf _ _ _ _ (hs u x i hx hi) (hs v y j hy hj) h2⟩

/-! ### the blocks are eventually equivalent -/

theorem bd_sym {G m q : ℕ} {u v : Wd} {x y : Mk} (h : Pr G m (List.replicate q Mv.bo) u x v y) :
    Pr G m (List.replicate q Mv.bo) v y u x := by
  have := wd_symm _ h
  rw [List.map_replicate] at this
  exact this

theorem bd_pw {G m : ℕ} (hm : 1 ≤ m) (p : List Mv) {u v : Wd} (hu : u.inf = false)
    (hv : v.inf = false) (hl : 1 ≤ v.len) (h : Pr G m p u wd_nm v wd_nm) {A B : ℕ}
    (hA : wd_Cl G m p.length A B) : Pr G m p (pw u A) wd_nm (pw v B) wd_nm :=
  wd_trans p (wd_pow2 p hu hv h A) (wd_pow hm hv hl p A B hA)

theorem bd_up {G m : ℕ} (hm : 1 ≤ m) (p : List Mv) {M M' d e : ℕ} (hM : wd_Cl G m p.length M M')
    (h : ∀ b, Pr G m p (X M d b) wd_nm (X M' e b) wd_nm) :
    ∀ b, Pr G m p (X M (d + 1) b) wd_nm (X M' (e + 1) b) wd_nm := by
  have hi := wd_X_inf M d
  have hi' := wd_X_inf M' e
  have h1 := bd_pw hm p (hi false) (hi' false) (wd_X_pos M' e false) (h false) hM
  intro b
  cases b with
  | true =>
    refine wd_nd0 p (bd_pw hm p (hi false) (hi' false) (wd_X_pos M' e false) (h false) ?_)
    refine ⟨Nat.ModEq.add_right 1 (Nat.ModEq.mul_left 2 hM.1), ?_⟩
    rcases hM.2 with h | h
    · left; rw [h]
    · right; omega
  | false =>
    exact wd_nd0 p (wd_app0 p (wd_pw_inf (hi _) _) (wd_pw_inf (hi' _) _) h1
      (wd_app0 p (hi _) (hi' _) (h true) h1))

theorem bd_chM {G m : ℕ} (hm : 1 ≤ m) (p : List Mv) {M M' : ℕ} (hM : wd_Cl G m p.length M M')
    (d : ℕ) : ∀ b, Pr G m p (X M d b) wd_nm (X M' d b) wd_nm := by
  induction d with
  | zero => intro b; exact wd_refl_nm p _
  | succ d ih => exact bd_up hm p hM ih

theorem bd_shift {G m : ℕ} (hm : 1 ≤ m) (p : List Mv) {M d e : ℕ}
    (h : ∀ b, Pr G m p (X M d b) wd_nm (X M e b) wd_nm) (j : ℕ) :
    ∀ b, Pr G m p (X M (d + j) b) wd_nm (X M (e + j) b) wd_nm := by
  induction j with
  | zero => exact h
  | succ j ih => exact bd_up hm p (wd_cl_refl _ _ _ _) ih

theorem bd_per (G : ℕ) {m : ℕ} (hm : 1 ≤ m) (q M : ℕ) : ∃ d r, 1 ≤ r ∧
    d + r ≤ bd_C G m q 0 * bd_C G m q 0 ∧
    ∀ b, Pr G m (List.replicate q Mv.bo) (X M d b) wd_nm (X M (d + r) b) wd_nm := by
  obtain ⟨f, hf⟩ := bd_cls G hm q 0
  have hO : ∀ d b, bd_Ok 0 (X M d b) wd_nm := fun d b =>
    ⟨wd_X_inf M d b, fun _ _ => rfl, fun _ => wd_ok_none _⟩
  let g : Fin (bd_C G m q 0 * bd_C G m q 0 + 1) → Fin (bd_C G m q 0) × Fin (bd_C G m q 0) :=
    fun d => (f (X M d true) wd_nm, f (X M d false) wd_nm)
  obtain ⟨a, b, hab, h⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
  have key : ∀ a b : Fin (bd_C G m q 0 * bd_C G m q 0 + 1), a.val < b.val → g a = g b →
      ∃ d r, 1 ≤ r ∧ d + r ≤ bd_C G m q 0 * bd_C G m q 0 ∧
      ∀ b, Pr G m (List.replicate q Mv.bo) (X M d b) wd_nm (X M (d + r) b) wd_nm := by
    intro a b hab h
    have hb := b.isLt
    refine ⟨a.val, b.val - a.val, by omega, by omega, fun c => ?_⟩
    rw [Nat.add_sub_cancel' (Nat.le_of_lt hab)]
    refine hf _ _ _ _ (hO _ _) (hO _ _) ?_
    cases c with
    | true => exact congrArg Prod.fst h
    | false => exact congrArg Prod.snd h
  have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hne with h1 | h1
  · exact key a b h1 h
  · exact key b a h1 h.symm

theorem bd_perd (G : ℕ) {m : ℕ} (hm : 1 ≤ m) (q M : ℕ) {e e' : ℕ}
    (he : bd_C G m q 0 * bd_C G m q 0 ≤ e) (hee : e ≤ e')
    (hd : (bd_C G m q 0 * bd_C G m q 0).factorial ∣ e' - e) (b : Bool) :
    Pr G m (List.replicate q Mv.bo) (X M e b) wd_nm (X M e' b) wd_nm := by
  obtain ⟨d, r, h1, h2, h3⟩ := bd_per G hm q M
  have h4 : ∀ k, Pr G m (List.replicate q Mv.bo) (X M e b) wd_nm (X M (e + r * k) b) wd_nm := by
    intro k
    induction k with
    | zero => exact wd_refl_nm _ _
    | succ k ih =>
      have h5 := bd_shift hm _ h3 (e + r * k - d) b
      rw [show d + (e + r * k - d) = e + r * k by omega,
        show d + r + (e + r * k - d) = e + r * (k + 1) by rw [Nat.mul_succ]; omega] at h5
      exact wd_trans _ ih h5
  obtain ⟨k, hk⟩ := (Nat.dvd_factorial h1 (show r ≤ _ by omega)).trans hd
  have := h4 k
  rwa [← hk, Nat.add_sub_cancel' hee] at this

theorem bd_bl {G m : ℕ} (hm : 1 ≤ m) (q : ℕ) {k l : ℕ} (hk : bd_K G m q ≤ k) (hl : bd_K G m q ≤ l) :
    Pr G m (List.replicate q Mv.bo) (bl k) wd_nm (bl l) wd_nm := by
  have key : ∀ k l, bd_K G m q ≤ k → bd_K G m q ≤ l → k.factorial ≤ l.factorial →
      Pr G m (List.replicate q Mv.bo) (bl k) wd_nm (bl l) wd_nm := by
    intro k l hk hl hkl
    unfold bd_K at hk hl
    have f1 := Nat.self_le_factorial k
    have f2 := Nat.self_le_factorial l
    have f3 := Nat.self_le_factorial (bd_C G m q 0 * bd_C G m q 0)
    have m1 : m ∣ k.factorial := Nat.dvd_factorial hm (by omega)
    have m2 : m ∣ l.factorial := Nat.dvd_factorial hm (by omega)
    have c1 : (bd_C G m q 0 * bd_C G m q 0).factorial ∣ k.factorial :=
      Nat.factorial_dvd_factorial (by omega)
    have c2 : (bd_C G m q 0 * bd_C G m q 0).factorial ∣ l.factorial :=
      Nat.factorial_dvd_factorial (by omega)
    have hC : wd_Cl G m (List.replicate q Mv.bo).length k.factorial l.factorial := by
      rw [List.length_replicate]
      exact ⟨((Nat.modEq_zero_iff_dvd).2 m1).trans ((Nat.modEq_zero_iff_dvd).2 m2).symm,
        Or.inr ⟨by omega, by omega⟩⟩
    exact wd_trans _ (bd_chM hm _ hC k.factorial false)
      (bd_perd G hm q l.factorial (by omega) hkl (Nat.dvd_sub c2 c1) false)
  rcases Nat.le_total k.factorial l.factorial with h | h
  · exact key k l hk hl h
  · exact bd_sym (key l k hl hk h)

/-! ### splitting the product -/

/-- infinite words with the same letters -/
structure bd_S (u v : Wd) : Prop where
  iu : u.inf = true
  iv : v.inf = true
  E : ∀ i j, u.E i j ↔ v.E i j
  P : ∀ i, u.P i ↔ v.P i
  R : ∀ i, u.R i ↔ v.R i

theorem bd_S_tr {u v w : Wd} (h : bd_S u v) (k : bd_S v w) : bd_S u w :=
  ⟨h.iu, k.iv, fun i j => (h.E i j).trans (k.E i j), fun i => (h.P i).trans (k.P i),
    fun i => (h.R i).trans (k.R i)⟩

theorem bd_S_app (a : Wd) {u v : Wd} (h : bd_S u v) : bd_S (app a u) (app a v) := by
  refine ⟨h.iu, h.iv, fun i j => ?_, fun i => ?_, fun i => ?_⟩
  · simp only [app, h.E]
  · simp only [app, h.P]
  · simp only [app, h.R]

theorem bd_S_pr {G m : ℕ} {u v : Wd} (h : bd_S u v) (p : List Mv) :
    ∀ x : Mk, Pr G m p u x v x := by
  induction p with
  | nil =>
    intro x
    refine Bs.mk (h.iu.trans h.iv.symm) (fun h1 => ?_) (fun _ => Iff.rfl) ?_ ?_
    · rw [h.iu] at h1; cases h1
    · intro a i j hi hj
      rw [hi] at hj; cases hj
      exact ⟨Or.inl h.iu, Or.inl h.iv, Nat.ModEq.refl _, rfl,
        fun h1 => (by rw [h.iu] at h1; cases h1), h.P i, h.R i⟩
    · intro a b i i' j j' hi hi' hj hj'
      rw [hi] at hj; rw [hi'] at hj'; cases hj; cases hj'
      exact ⟨rfl, h.E i i'⟩
  | cons a p ih =>
    intro x
    rw [wd_cons0]
    exact ⟨fun _ i _ => ⟨i, fun _ _ => Or.inl h.iv, ih _⟩, fun _ i _ => ⟨i, fun _ _ => Or.inl h.iu, ih _⟩⟩

theorem bd_off_cons (v : ℕ → Wd) (k : ℕ) :
    off v (k + 1) = (v 0).len + off (fun j => v (j + 1)) k := by
  induction k with
  | zero => show 0 + (v 0).len = (v 0).len + 0; omega
  | succ k ih =>
    show off v (k + 1) + (v (k + 1)).len = (v 0).len + (off (fun j => v (j + 1)) k + (v (k + 1)).len)
    omega

theorem bd_S_cons (v : ℕ → Wd) : bd_S (prod v) (app (v 0) (prod (fun j => v (j + 1)))) := by
  have h0 : off v 0 = 0 := rfl
  have key : ∀ (T : Wd → ℕ → Prop) (i : ℕ),
      (∃ k, off v k ≤ i ∧ i < off v (k + 1) ∧ T (v k) (i - off v k)) ↔
      ((i < (v 0).len ∧ T (v 0) i) ∨ ((v 0).len ≤ i ∧ ∃ k, off (fun j => v (j + 1)) k ≤ i - (v 0).len ∧
        i - (v 0).len < off (fun j => v (j + 1)) (k + 1) ∧
        T (v (k + 1)) (i - (v 0).len - off (fun j => v (j + 1)) k))) := by
    intro T i
    constructor
    · rintro ⟨k, h1, h2, h3⟩
      cases k with
      | zero =>
        rw [bd_off_cons] at h2
        have e : off (fun j => v (j + 1)) 0 = 0 := rfl
        exact Or.inl ⟨by omega, h3⟩
      | succ k =>
        rw [bd_off_cons] at h1 h2 h3
        rw [← Nat.sub_sub] at h3
        exact Or.inr ⟨by omega, k, by omega, by omega, h3⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, k, h2, h3, h4⟩)
      · refine ⟨0, Nat.zero_le _, ?_, h2⟩
        rw [bd_off_cons]; omega
      · refine ⟨k + 1, ?_, ?_, ?_⟩
        · rw [bd_off_cons]; omega
        · rw [bd_off_cons]; omega
        · rw [bd_off_cons, ← Nat.sub_sub]; exact h4
  refine ⟨rfl, rfl, fun i j => ?_, fun i => key (fun u i => u.P i) i, fun i => key (fun u i => u.R i) i⟩
  constructor
  · rintro ⟨k, h1, h2, h3, h4, h5⟩
    cases k with
    | zero =>
      rw [bd_off_cons] at h2 h4
      have e : off (fun j => v (j + 1)) 0 = 0 := rfl
      exact Or.inl ⟨by omega, by omega, h5⟩
    | succ k =>
      rw [bd_off_cons] at h1 h2 h3 h4 h5
      rw [← Nat.sub_sub, ← Nat.sub_sub] at h5
      exact Or.inr ⟨by omega, by omega, k, by omega, by omega, by omega, by omega, h5⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, k, h3, h4, h5, h6, h7⟩)
    · refine ⟨0, Nat.zero_le _, ?_, Nat.zero_le _, ?_, h3⟩
      · rw [bd_off_cons]; omega
      · rw [bd_off_cons]; omega
    · refine ⟨k + 1, ?_, ?_, ?_, ?_, ?_⟩
      · rw [bd_off_cons]; omega
      · rw [bd_off_cons]; omega
      · rw [bd_off_cons]; omega
      · rw [bd_off_cons]; omega
      · rw [bd_off_cons, ← Nat.sub_sub, ← Nat.sub_sub]; exact h7

/-- the first `k` factors -/
def bd_pre : ℕ → (ℕ → Wd) → Wd
  | 0, _ => emp
  | k + 1, w => app (w 0) (bd_pre k (fun j => w (j + 1)))

theorem bd_pre_len (k : ℕ) : ∀ w, (bd_pre k w).len = off w k := by
  induction k with
  | zero => intro w; rfl
  | succ k ih =>
    intro w
    show (w 0).len + (bd_pre k (fun j => w (j + 1))).len = _
    rw [ih, bd_off_cons]

theorem bd_pre_inf (k : ℕ) : ∀ w, (bd_pre k w).inf = false := by
  induction k with
  | zero => intro w; rfl
  | succ k ih => intro w; exact ih _

theorem bd_S_split (k : ℕ) : ∀ w, bd_S (prod w) (app (bd_pre k w) (prod (fun j => w (k + j)))) := by
  induction k with
  | zero =>
    intro w
    have : (fun j => w (0 + j)) = w := by funext j; rw [Nat.zero_add]
    rw [this]
    show bd_S _ (app emp _)
    rw [wd_emp_app]
    exact ⟨rfl, rfl, fun _ _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  | succ k ih =>
    intro w
    have h1 := bd_S_tr (bd_S_cons w) (bd_S_app (w 0) (ih (fun j => w (j + 1))))
    rw [← wd_app_assoc] at h1
    have : (fun j => w (k + 1 + j)) = (fun j => w (k + j + 1)) := by
      funext j; rw [show k + 1 + j = k + j + 1 by omega]
    rw [this]
    exact h1

theorem bd_off_add (w : ℕ → Wd) (k e : ℕ) : off w (k + e) = off (fun j => w (k + j)) e + off w k := by
  induction e with
  | zero => show off w k = 0 + off w k; omega
  | succ e ih =>
    show off w (k + e) + (w (k + e)).len = off (fun j => w (k + j)) e + (w (k + e)).len + off w k
    omega

theorem bd_pre_pw {G m : ℕ} (p : List Mv) {u : Wd} (hu : u.inf = false) (e : ℕ) : ∀ w : ℕ → Wd,
    (∀ j, (w j).inf = false) → (∀ j, Pr G m p (w j) wd_nm u wd_nm) →
    Pr G m p (bd_pre e w) wd_nm (pw u e) wd_nm := by
  induction e with
  | zero => intro w _ _; exact wd_refl_nm p _
  | succ e ih =>
    intro w hw h
    exact wd_app0 p (hw 0) hu (h 0) (ih _ (fun j => hw (j + 1)) (fun j => h (j + 1)))

/-! ### one pick -/

theorem bd_bl_inf (l : ℕ) : (bl l).inf = false := wd_X_inf _ _ _
theorem bd_bl_len (l : ℕ) : 1 ≤ (bl l).len := wd_X_pos _ _ _

theorem bd_off_ge (k : ℕ) : k ≤ off bl k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have := bd_bl_len k
    show k + 1 ≤ off bl k + (bl k).len
    omega

theorem bd_f_ge (G m q b : ℕ) : b ≤ bd_f G m q b := by
  have := bd_off_ge (b + 1 + bd_K G m (q + 1) + wd_Nn G m q + m + 1)
  unfold bd_f; omega

theorem bd_off_f (G m q b l i : ℕ) (hi : i < (bl l).len)
    (hl : l ≤ b + 1 + bd_K G m (q + 1) + wd_Nn G m q + m) : i + off bl l ≤ bd_f G m q b := by
  have := wd_off_lt bl (show l < b + 1 + bd_K G m (q + 1) + wd_Nn G m q + m + 1 by omega)
  unfold bd_f; omega

/-- `Om` cut around block `k + e` -/
def bd_W (k e : ℕ) : Wd := app (bd_pre k bl) (app (bd_pre e (fun j => bl (k + j)))
  (app (bl (k + e)) (prod (fun j => bl (k + (e + (j + 1)))))))

theorem bd_S_W (k e : ℕ) : bd_S Om (bd_W k e) :=
  bd_S_tr (bd_S_split k bl) (bd_S_app _ (bd_S_tr (bd_S_split e (fun j => bl (k + j)))
    (bd_S_app _ (bd_S_cons (fun j => bl (k + (e + j)))))))

theorem bd_Om_ok (i : Option ℕ) : Om.ok i := fun _ _ => Or.inl rfl

theorem bd_comb_nm (n : ℕ) (Z : Mk) : wd_comb n Z wd_nm = Z := by
  funext a; unfold wd_comb; cases h : Z a <;> rfl

theorem bd_one {G m : ℕ} (hm : 1 ≤ m) (q b : ℕ) {Z : Mk} (hZ : ∀ a j, Z a = some j → j ≤ b)
    (i : Option ℕ) : ∃ i', (∀ j, i' = some j → j ≤ bd_f G m q b) ∧
      Pr G m (List.replicate q Mv.bo) Om (push i Z) Om (push i' Z) := by
  cases i with
  | none => exact ⟨none, fun j h => (by cases h), wd_refl _ (fun _ => bd_Om_ok _)⟩
  | some i =>
    obtain ⟨l, i0, hi0, rfl⟩ := wd_off_ex bl bd_bl_len i
    by_cases hl : l < b + 1 + bd_K G m (q + 1)
    · refine ⟨_, fun j h => ?_, wd_refl _ (fun _ => bd_Om_ok _)⟩
      cases h
      exact bd_off_f G m q b l i0 hi0 (by omega)
    · obtain ⟨k, hk⟩ : ∃ k, k = b + 1 + bd_K G m (q + 1) := ⟨_, rfl⟩
      obtain ⟨e, rfl⟩ : ∃ e, l = k + e := ⟨l - k, by omega⟩
      obtain ⟨e', he, hs, _⟩ := wd_small (G := G) hm q e
      have hKK : ∀ j, bd_K G m (q + 1) ≤ k + j := fun j => by omega
      have hblock : ∀ j j', Pr G m (Mv.bo :: List.replicate q Mv.bo) (bl (k + j)) wd_nm
          (bl (k + j')) wd_nm := fun j j' => bd_bl hm (q + 1) (hKK j) (hKK j')
      obtain ⟨j0, hj0, hh⟩ := (wd_cons.1 (hblock e e')).2.1 (by decide) i0 (Or.inr hi0)
      have hj0 := wd_dom_lt (bd_bl_inf _) hj0
      have hq : ∀ j j', Pr G m (List.replicate q Mv.bo) (bl (k + j)) wd_nm (bl (k + j')) wd_nm := by
        intro j j'
        have := (wd_cons.1 (hblock j j')).1
        rwa [wd_push_nm] at this
      refine ⟨some (j0 + off bl (k + e')), fun j h => ?_, ?_⟩
      · cases h
        exact bd_off_f G m q b _ j0 hj0 (by omega)
      · have hpre : Pr G m (List.replicate q Mv.bo) (bd_pre e (fun j => bl (k + j))) wd_nm
            (bd_pre e' (fun j => bl (k + j))) wd_nm := by
          have hu := bd_bl_inf (k + 0)
          have h1 := bd_pre_pw (List.replicate q Mv.bo) hu e (fun j => bl (k + j))
            (fun j => bd_bl_inf _) (fun j => hq j 0)
          have h2 := bd_pre_pw (List.replicate q Mv.bo) hu e' (fun j => bl (k + j))
            (fun j => bd_bl_inf _) (fun j => hq j 0)
          have h3 := wd_pow hm hu (bd_bl_len (k + 0)) (List.replicate q Mv.bo) e e'
            (by rw [List.length_replicate]; exact he)
          exact wd_trans _ (wd_trans _ h1 h3) (bd_sym h2)
        have htail : Pr G m (List.replicate q Mv.bo) (prod (fun j => bl (k + (e + (j + 1))))) wd_nm
            (prod (fun j => bl (k + (e' + (j + 1))))) wd_nm := by
          have c0 : ∀ w, wd_Cm w (fun _ => wd_nm) wd_nm := by
            intro w a i
            constructor
            · intro h; cases h
            · rintro ⟨_, _, h, _⟩; cases h
          exact wd_prod (fun _ => bd_bl_inf _) (fun _ => bd_bl_inf _) (fun _ => bd_bl_len _)
            (fun _ => bd_bl_len _) _ (fun _ _ _ h => absurd rfl h) (c0 _) (c0 _) (fun j => hq _ _)
        have hmid := wd_mid _ (bd_pre_inf e _) (bd_pre_inf e' _) (bd_bl_inf _) (bd_bl_inf _)
          hpre hh htail
        have hZ0 : Pr G m (List.replicate q Mv.bo) (bd_pre k bl) (push none Z) (bd_pre k bl)
            (push none Z) := by
          refine wd_refl _ (fun a => ?_)
          cases a with
          | zero => exact wd_ok_none _
          | succ a =>
            intro j hj
            have h1 := hZ a j hj
            have h2 := bd_off_ge k
            refine Or.inr ?_
            rw [bd_pre_len]; omega
        have hall := wd_app _ (bd_pre_inf k bl) (bd_pre_inf k bl) (fun a => by
          cases a with
          | zero => exact Or.inl rfl
          | succ a => exact Or.inr rfl) hZ0 hmid
        rw [wd_comb_ns, wd_comb_ns, bd_comb_nm, bd_pre_len, bd_pre_len, bd_pre_len, Nat.add_assoc,
          Nat.add_assoc, ← bd_off_add, ← bd_off_add] at hall
        exact wd_trans _ (bd_S_pr (bd_S_W k e) _ _) (wd_trans _ hall (bd_sym (bd_S_pr (bd_S_W k e') _ _)))

/-! ### several picks -/

theorem bd_b_succ (G m q n B : ℕ) : bd_b G m q (n + 1) B = bd_f G m q (bd_b G m (q + 1) n B) := by
  show bd_f G m (q + (n + 1) - (n + 1)) (bd_g G m (q + (n + 1)) B n) =
    bd_f G m q (bd_g G m (q + 1 + n) B n)
  rw [Nat.add_sub_cancel, show q + (n + 1) = q + 1 + n by omega]

theorem bd_b_ge (G m B n : ℕ) : ∀ q, B ≤ bd_b G m q n B := by
  induction n with
  | zero => intro q; exact le_refl _
  | succ n ih => intro q; rw [bd_b_succ]; exact (ih _).trans (bd_f_ge _ _ _ _)

theorem bd_ext_succ (n : ℕ) (s : Fin (n + 1) → Option ℕ) (X : Mk) :
    ar_ext (n + 1) s X = push (s 0) (ar_ext n (fun a => s a.succ) X) := by
  funext a
  cases a with
  | zero => simp [ar_ext, push]
  | succ a =>
    by_cases h : a < n
    · simp [ar_ext, push, h]
    · simp [ar_ext, push, h]

theorem bd_pick (G m q n B : ℕ) (hm : 1 ≤ m) (s : Fin n → Option ℕ) : ∃ t : Fin n → Option ℕ,
    (∀ a j, t a = some j → j ≤ bd_b G m q n B) ∧
    Pr G m (List.replicate q Mv.bo) Om (ar_ext n s (ar_X0 B)) Om (ar_ext n t (ar_X0 B)) := by
  induction n generalizing q with
  | zero => exact ⟨s, fun a => a.elim0, wd_refl _ (fun _ => bd_Om_ok _)⟩
  | succ n ih =>
    obtain ⟨t', h1, h2⟩ := ih (q + 1) (fun a => s a.succ)
    have h2 : Pr G m (Mv.bo :: List.replicate q Mv.bo) _ _ _ _ := h2
    obtain ⟨i0, _, h3⟩ := (wd_cons0.1 h2).1 (by decide) (s 0) (bd_Om_ok _)
    have hZ : ∀ a j, ar_ext n t' (ar_X0 B) a = some j → j ≤ bd_b G m (q + 1) n B := by
      intro a j h
      unfold ar_ext at h
      split at h
      · exact h1 _ j h
      · unfold ar_X0 at h
        split at h
        · cases h
          have := bd_b_ge G m B n (q + 1)
          omega
        · cases h
    obtain ⟨i', h4, h5⟩ := bd_one (G := G) hm q _ hZ i0
    refine ⟨Fin.cons i' t', ?_, ?_⟩
    · rw [bd_b_succ]
      intro a
      refine Fin.cases ?_ (fun a => ?_) a
      · intro j h; exact h4 j h
      · intro j h; exact (h1 a j h).trans (bd_f_ge _ _ _ _)
    · rw [bd_ext_succ, bd_ext_succ]
      exact wd_trans _ h3 h5

end MO

namespace MO

/-! ## Module E: the structure `strN Om` has a decidable theory -/

/-- finite data of a word: length, edges, labels, roots -/
abbrev be_D := ℕ × List (ℕ × ℕ) × List ℕ × List ℕ

def be_app (u v : be_D) : be_D :=
  (u.1 + v.1, u.2.1 ++ v.2.1.map (fun p => (p.1 + u.1, p.2 + u.1)),
    u.2.2.1 ++ v.2.2.1.map (fun p => p + u.1), u.2.2.2 ++ v.2.2.2.map (fun p => p + u.1))
def be_nd (u : be_D) : be_D :=
  (u.1 + 1, u.2.2.2.map (fun r => (0, r + 1)) ++ u.2.1.map (fun p => (p.1 + 1, p.2 + 1)),
    u.2.2.1.map (fun p => p + 1), [0])
def be_emp : be_D := (0, [], [], [])
def be_pw (u : be_D) (n : ℕ) : be_D := Nat.rec be_emp (fun _ r => be_app u r) n
def be_X0 : be_D × be_D := ((1, [], [0], [0]), (1, [], [], [0]))
def be_Xs (M : ℕ) (r : be_D × be_D) : be_D × be_D :=
  (be_nd (be_pw r.2 (2 * M + 1)), be_nd (be_app (be_pw r.2 M) (be_app r.1 (be_pw r.2 M))))
def be_X (M d : ℕ) : be_D × be_D := Nat.rec be_X0 (fun _ r => be_Xs M r) d

structure be_Rep (d : be_D) (u : Wd) : Prop where
  len : d.1 = u.len
  E : ∀ i j, u.E i j ↔ (i, j) ∈ d.2.1
  P : ∀ i, u.P i ↔ i ∈ d.2.2.1
  R : ∀ i, u.R i ↔ i ∈ d.2.2.2
  hE : ∀ i j, u.E i j → i < u.len ∧ j < u.len
  hP : ∀ i, u.P i → i < u.len
  hR : ∀ i, u.R i → i < u.len

theorem be_shift {S : ℕ → Prop} {l : List ℕ} (h : ∀ i, S i ↔ i ∈ l) (n i : ℕ) :
    (n ≤ i ∧ S (i - n)) ↔ i ∈ l.map (fun p => p + n) := by
  rw [List.mem_map]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨i - n, (h _).1 h2, by omega⟩
  · rintro ⟨a, h1, rfl⟩
    refine ⟨by omega, ?_⟩
    rw [Nat.add_sub_cancel]
    exact (h _).2 h1

theorem be_shift2 {S : ℕ → ℕ → Prop} {l : List (ℕ × ℕ)} (h : ∀ i j, S i j ↔ (i, j) ∈ l) (n i j : ℕ) :
    (n ≤ i ∧ n ≤ j ∧ S (i - n) (j - n)) ↔ (i, j) ∈ l.map (fun p => (p.1 + n, p.2 + n)) := by
  rw [List.mem_map]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(i - n, j - n), (h _ _).1 h3, ?_⟩
    ext <;> dsimp only <;> omega
  · rintro ⟨⟨a, b⟩, h1, h2⟩
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    refine ⟨by omega, by omega, ?_⟩
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
    exact (h _ _).2 h1

theorem be_rapp {a b : be_D} {u v : Wd} (hu : be_Rep a u) (hv : be_Rep b v) :
    be_Rep (be_app a b) (app u v) where
  len := by simp only [be_app, app, hu.len, hv.len]
  E i j := by
    simp only [be_app, app]
    rw [List.mem_append, ← hu.E, ← be_shift2 hv.E, hu.len]
    exact or_congr_left ⟨fun h => h.2.2, fun h => ⟨(hu.hE _ _ h).1, (hu.hE _ _ h).2, h⟩⟩
  P i := by
    simp only [be_app, app]
    rw [List.mem_append, ← hu.P, ← be_shift hv.P, hu.len]
    exact or_congr_left ⟨fun h => h.2, fun h => ⟨hu.hP _ h, h⟩⟩
  R i := by
    simp only [be_app, app]
    rw [List.mem_append, ← hu.R, ← be_shift hv.R, hu.len]
    exact or_congr_left ⟨fun h => h.2, fun h => ⟨hu.hR _ h, h⟩⟩
  hE i j := by
    simp only [app]
    rintro (⟨h1, h2, _⟩ | ⟨h1, h2, h3⟩)
    · omega
    · have := hv.hE _ _ h3
      omega
  hP i := by
    simp only [app]
    rintro (⟨h1, _⟩ | ⟨h1, h3⟩)
    · omega
    · have := hv.hP _ h3
      omega
  hR i := by
    simp only [app]
    rintro (⟨h1, _⟩ | ⟨h1, h3⟩)
    · omega
    · have := hv.hR _ h3
      omega

theorem be_remp : be_Rep be_emp emp where
  len := rfl
  E i j := by simp [be_emp, emp]
  P i := by simp [be_emp, emp]
  R i := by simp [be_emp, emp]
  hE i j h := h.elim
  hP i h := h.elim
  hR i h := h.elim

theorem be_rpw {a : be_D} {u : Wd} (hu : be_Rep a u) : ∀ n, be_Rep (be_pw a n) (pw u n)
  | 0 => be_remp
  | n + 1 => be_rapp hu (be_rpw hu n)

theorem be_rnd {a : be_D} {u : Wd} (hu : be_Rep a u) : be_Rep (be_nd a) (nd u) where
  len := by simp only [be_nd, nd, hu.len]
  E i j := by
    simp only [be_nd, nd]
    rw [List.mem_append, ← be_shift2 hu.E 1]
    refine or_congr_left ?_
    rw [List.mem_map]
    constructor
    · rintro ⟨rfl, h1, h2⟩
      refine ⟨j - 1, (hu.R _).1 h2, ?_⟩
      ext <;> dsimp only
      omega
    · rintro ⟨r, h1, h2⟩
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact ⟨rfl, by omega, (hu.R _).2 h1⟩
  P i := by
    simp only [be_nd, nd]
    exact be_shift hu.P 1 i
  R i := by simp [be_nd, nd]
  hE i j := by
    simp only [nd]
    rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · have := hu.hR _ h3
      omega
    · have := hu.hE _ _ h3
      omega
  hP i := by
    simp only [nd]
    rintro ⟨h1, h2⟩
    have := hu.hP _ h2
    omega
  hR i := by
    simp only [nd]
    omega

theorem be_rX (M : ℕ) : ∀ d, be_Rep (be_X M d).1 (X M d true) ∧ be_Rep (be_X M d).2 (X M d false)
  | 0 => by
    constructor
    · exact ⟨rfl, fun i j => by simp [be_X, be_X0, X], fun i => by simp [be_X, be_X0, X],
        fun i => by simp [be_X, be_X0, X], fun i j h => h.elim,
        fun i h => by have h' : i = 0 := h.1; subst h'; exact Nat.one_pos,
        fun i h => by have h' : i = 0 := h; subst h'; exact Nat.one_pos⟩
    · exact ⟨rfl, fun i j => by simp [be_X, be_X0, X], fun i => by simp [be_X, be_X0, X],
        fun i => by simp [be_X, be_X0, X], fun i j h => h.elim,
        fun i h => by have h' : i = 0 := h.1; subst h'; exact Nat.one_pos,
        fun i h => by have h' : i = 0 := h; subst h'; exact Nat.one_pos⟩
  | d + 1 => by
    obtain ⟨h1, h2⟩ := be_rX M d
    exact ⟨be_rnd (be_rpw h2 _), be_rnd (be_rapp (be_rpw h2 _) (be_rapp h1 (be_rpw h2 _)))⟩

def be_bl (k : ℕ) : be_D := (be_X k.factorial k.factorial).2
theorem be_rbl (k : ℕ) : be_Rep (be_bl k) (bl k) := (be_rX _ _).2
def be_off (k : ℕ) : ℕ := Nat.rec 0 (fun k r => r + (be_bl k).1) k
theorem be_off_eq : ∀ k, be_off k = off bl k
  | 0 => rfl
  | k + 1 => by
    show be_off k + (be_bl k).1 = off bl k + (bl k).len
    rw [be_off_eq k, (be_rbl k).len]

theorem be_len_pos (M d : ℕ) (b : Bool) : 1 ≤ (X M d b).len := by
  cases d with
  | zero => exact le_refl 1
  | succ d => cases b <;> exact Nat.succ_le_succ (Nat.zero_le _)

theorem be_le_off : ∀ k, k ≤ off bl k
  | 0 => Nat.zero_le _
  | k + 1 => by
    have h1 := be_le_off k
    have h2 : 1 ≤ (bl k).len := be_len_pos _ _ _
    show k + 1 ≤ off bl k + (bl k).len
    omega

theorem be_E_iff (i j : ℕ) : (∃ k ∈ List.range (i + 1), be_off k ≤ i ∧ i < be_off (k + 1) ∧
    be_off k ≤ j ∧ j < be_off (k + 1) ∧ ∃ p ∈ (be_bl k).2.1, p = (i - be_off k, j - be_off k)) ↔
    Om.E i j := by
  show _ ↔ ∃ k, _
  constructor
  · rintro ⟨k, _, h1, h2, h3, h4, p, h5, rfl⟩
    rw [be_off_eq] at h1 h2 h3 h4 h5
    exact ⟨k, h1, h2, h3, h4, ((be_rbl k).E _ _).2 h5⟩
  · rintro ⟨k, h1, h2, h3, h4, h5⟩
    refine ⟨k, List.mem_range.2 (Nat.lt_succ_of_le ((be_le_off k).trans h1)), ?_⟩
    simp only [be_off_eq]
    exact ⟨h1, h2, h3, h4, _, ((be_rbl k).E _ _).1 h5, rfl⟩

theorem be_P_iff (i : ℕ) : (∃ k ∈ List.range (i + 1), be_off k ≤ i ∧ i < be_off (k + 1) ∧
    ∃ p ∈ (be_bl k).2.2.1, p = i - be_off k) ↔ Om.P i := by
  show _ ↔ ∃ k, _
  constructor
  · rintro ⟨k, _, h1, h2, p, h5, rfl⟩
    rw [be_off_eq] at h1 h2 h5
    exact ⟨k, h1, h2, ((be_rbl k).P _).2 h5⟩
  · rintro ⟨k, h1, h2, h5⟩
    refine ⟨k, List.mem_range.2 (Nat.lt_succ_of_le ((be_le_off k).trans h1)), ?_⟩
    simp only [be_off_eq]
    exact ⟨h1, h2, _, ((be_rbl k).P _).1 h5, rfl⟩

/-! ### primitive recursiveness -/

section
variable {α : Type} [Primcodable α]

theorem be_fact {f : α → ℕ} (hf : Primrec f) : Primrec fun a => (f a).factorial :=
  ((Primrec.nat_rec₁ (f := fun n r => (n + 1) * r) 1
    (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)).of_eq fun i => by
      induction i with
      | zero => rfl
      | succ i ih => rw [Nat.factorial_succ, ← ih]).comp hf

theorem be_pow {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a ^ g a :=
  (Primrec.nat_rec' (h := fun a (p : ℕ × ℕ) => p.2 * f a) hg (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (hf.comp Primrec.fst))).of_eq fun a => by
      dsimp only
      induction g a with
      | zero => rfl
      | succ i ih => rw [pow_succ, ← ih]

theorem be_add {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a + g a :=
  Primrec.nat_add.comp hf hg
theorem be_mul {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a * g a :=
  Primrec.nat_mul.comp hf hg
theorem be_max {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => max (f a) (g a) :=
  Primrec.nat_max.comp hf hg

theorem be_c1 {a : α → be_D} (ha : Primrec a) : Primrec fun x => (a x).1 := Primrec.fst.comp ha
theorem be_c2 {a : α → be_D} (ha : Primrec a) : Primrec fun x => (a x).2.1 :=
  Primrec.fst.comp (Primrec.snd.comp ha)
theorem be_c3 {a : α → be_D} (ha : Primrec a) : Primrec fun x => (a x).2.2.1 :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp ha))
theorem be_c4 {a : α → be_D} (ha : Primrec a) : Primrec fun x => (a x).2.2.2 :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp ha))

theorem be_map1 {l : α → List ℕ} {n : α → ℕ} (hl : Primrec l) (hn : Primrec n) :
    Primrec fun a => (l a).map (fun p => p + n a) :=
  Primrec.list_map hl (Primrec.nat_add.comp Primrec.snd (hn.comp Primrec.fst))
theorem be_map2 {l : α → List (ℕ × ℕ)} {n : α → ℕ} (hl : Primrec l) (hn : Primrec n) :
    Primrec fun a => (l a).map (fun p => (p.1 + n a, p.2 + n a)) :=
  Primrec.list_map hl (Primrec.pair
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (hn.comp Primrec.fst))
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (hn.comp Primrec.fst)))

theorem be_papp {a b : α → be_D} (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => be_app (a x) (b x) :=
  (be_add (be_c1 ha) (be_c1 hb)).pair
    ((Primrec.list_append.comp (be_c2 ha) (be_map2 (be_c2 hb) (be_c1 ha))).pair
    ((Primrec.list_append.comp (be_c3 ha) (be_map1 (be_c3 hb) (be_c1 ha))).pair
    (Primrec.list_append.comp (be_c4 ha) (be_map1 (be_c4 hb) (be_c1 ha)))))

theorem be_pnd {a : α → be_D} (ha : Primrec a) : Primrec fun x => be_nd (a x) := by
  have hr : Primrec₂ fun (_ : α) (r : ℕ) => ((0, r + 1) : ℕ × ℕ) :=
    (Primrec.const 0).pair (Primrec.succ.comp Primrec.snd)
  exact (be_add (be_c1 ha) (Primrec.const 1)).pair
    ((Primrec.list_append.comp
      (Primrec.list_map (be_c4 ha) hr)
      (be_map2 (be_c2 ha) (Primrec.const 1))).pair
    ((be_map1 (be_c3 ha) (Primrec.const 1)).pair (Primrec.const [0])))

theorem be_ppw {a : α → be_D} {n : α → ℕ} (ha : Primrec a) (hn : Primrec n) :
    Primrec fun x => be_pw (a x) (n x) :=
  Primrec.nat_rec' (h := fun x (p : ℕ × be_D) => be_app (a x) p.2) hn (Primrec.const be_emp)
    (be_papp (ha.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

theorem be_pXs {M : α → ℕ} {r : α → be_D × be_D} (hM : Primrec M) (hr : Primrec r) :
    Primrec fun x => be_Xs (M x) (r x) := by
  have h1 := Primrec.fst.comp hr
  have h2 := Primrec.snd.comp hr
  exact (be_pnd (be_ppw h2 (be_add (be_mul (Primrec.const 2) hM) (Primrec.const 1)))).pair
    (be_pnd (be_papp (be_ppw h2 hM) (be_papp h1 (be_ppw h2 hM))))

theorem be_pX {M d : α → ℕ} (hM : Primrec M) (hd : Primrec d) :
    Primrec fun x => be_X (M x) (d x) :=
  Primrec.nat_rec' (h := fun x (p : ℕ × (be_D × be_D)) => be_Xs (M x) p.2) hd (Primrec.const be_X0)
    (be_pXs (hM.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

theorem be_pbl {k : α → ℕ} (hk : Primrec k) : Primrec fun x => be_bl (k x) :=
  Primrec.snd.comp (be_pX (be_fact hk) (be_fact hk))

theorem be_poff {k : α → ℕ} (hk : Primrec k) : Primrec fun x => be_off (k x) :=
  (Primrec.nat_rec₁ (f := fun k r => r + (be_bl k).1) 0
    (be_add Primrec.snd (be_c1 (be_pbl Primrec.fst)))).comp hk

theorem be_poff' {k : α → ℕ} (hk : Primrec k) : Primrec fun x => off bl (k x) :=
  (be_poff hk).of_eq fun _ => be_off_eq _

theorem be_eq {β : Type} [Primcodable β] {f g : α → β}
    (hf : Primrec f) (hg : Primrec g) : PrimrecPred fun a => f a = g a :=
  PrimrecRel.comp Primrec.eq hf hg

theorem be_exm {β : Type} [Primcodable β] {L : α → List β} {R : β → α → Prop}
    (hL : Primrec L) (hR : PrimrecPred fun p : β × α => R p.1 p.2) :
    PrimrecPred fun a => ∃ b ∈ L a, R b a :=
  (PrimrecRel.exists_mem_list (R := R) hR).comp hL Primrec.id
end

theorem be_pE : PrimrecPred fun p : ℕ × ℕ => Om.E p.1 p.2 := by
  refine PrimrecPred.of_eq ?_ fun p => be_E_iff p.1 p.2
  refine be_exm (R := fun k (p : ℕ × ℕ) => be_off k ≤ p.1 ∧ p.1 < be_off (k + 1) ∧
    be_off k ≤ p.2 ∧ p.2 < be_off (k + 1) ∧
    ∃ q ∈ (be_bl k).2.1, q = (p.1 - be_off k, p.2 - be_off k))
    (Primrec.list_range.comp (Primrec.succ.comp Primrec.fst)) ?_
  have hk : Primrec fun x : ℕ × ℕ × ℕ => x.1 := Primrec.fst
  have hi : Primrec fun x : ℕ × ℕ × ℕ => x.2.1 := Primrec.fst.comp Primrec.snd
  have hj : Primrec fun x : ℕ × ℕ × ℕ => x.2.2 := Primrec.snd.comp Primrec.snd
  have h0 := be_poff hk
  have h1 := be_poff (Primrec.succ.comp hk)
  refine (Primrec.nat_le.comp h0 hi).and ((Primrec.nat_lt.comp hi h1).and
    ((Primrec.nat_le.comp h0 hj).and ((Primrec.nat_lt.comp hj h1).and ?_)))
  refine be_exm (R := fun (q : ℕ × ℕ) (x : ℕ × ℕ × ℕ) =>
    q = (x.2.1 - be_off x.1, x.2.2 - be_off x.1)) (be_c2 (be_pbl hk)) ?_
  exact be_eq Primrec.fst (((Primrec.nat_sub.comp hi h0).pair (Primrec.nat_sub.comp hj h0)).comp
    Primrec.snd)

theorem be_pP : PrimrecPred fun i : ℕ => Om.P i := by
  refine PrimrecPred.of_eq ?_ be_P_iff
  refine be_exm (R := fun k (i : ℕ) => be_off k ≤ i ∧ i < be_off (k + 1) ∧
    ∃ q ∈ (be_bl k).2.2.1, q = i - be_off k)
    (Primrec.list_range.comp Primrec.succ) ?_
  have hk : Primrec fun x : ℕ × ℕ => x.1 := Primrec.fst
  have hi : Primrec fun x : ℕ × ℕ => x.2 := Primrec.snd
  have h0 := be_poff hk
  have h1 := be_poff (Primrec.succ.comp hk)
  refine (Primrec.nat_le.comp h0 hi).and ((Primrec.nat_lt.comp hi h1).and ?_)
  refine be_exm (R := fun (q : ℕ) (x : ℕ × ℕ) => q = x.2 - be_off x.1) (be_c3 (be_pbl hk)) ?_
  exact be_eq Primrec.fst ((Primrec.nat_sub.comp hi h0).comp Primrec.snd)

open Classical in
noncomputable def be_e (i j : ℕ) : Bool := decide (Om.E i j)
open Classical in
noncomputable def be_p (i : ℕ) : Bool := decide (Om.P i)
theorem be_e_iff (i j : ℕ) : Om.E i j ↔ be_e i j = true := by simp [be_e]
theorem be_p_iff (i : ℕ) : Om.P i ↔ be_p i = true := by simp [be_p]
theorem be_ce : Computable₂ be_e := by
  classical
  exact (PrimrecPred.decide be_pE).to_comp
theorem be_cp : Computable be_p := by
  classical
  exact (PrimrecPred.decide be_pP).to_comp

/-! ### parameters of the arithmetic reduction -/

section
variable {α : Type} [Primcodable α]

theorem be_pT {h q : α → ℕ} (hh : Primrec h) (hq : Primrec q) : Primrec fun a => ar_T (h a) (q a) :=
  (Primrec.nat_rec' (h := fun _ (p : ℕ × ℕ) => 8 * p.2 ^ 3 * p.2.factorial *
      2 ^ (p.2 + p.2 ^ 2 * p.2.factorial + 1) + 2 * p.2) hq (be_add hh (Primrec.const 2)) (by
    have hx : Primrec fun p : α × ℕ × ℕ => p.2.2 := Primrec.snd.comp Primrec.snd
    have hf := be_fact hx
    exact be_add (be_mul (be_mul (be_mul (Primrec.const 8) (be_pow hx (Primrec.const 3))) hf)
      (be_pow (Primrec.const 2) (be_add (be_add hx (be_mul (be_pow hx (Primrec.const 2)) hf))
        (Primrec.const 1)))) (be_mul (Primrec.const 2) hx))).of_eq fun a => by
    dsimp only
    induction q a with
    | zero => rfl
    | succ n ih => rw [ar_T, ← ih]

theorem be_pQ {h q k : α → ℕ} (hh : Primrec h) (hq : Primrec q) (hk : Primrec k) :
    Primrec fun a => ar_Q (h a) (q a) (k a) := by
  have hT := be_pT hh hq
  exact be_add (be_mul (be_mul (Primrec.const 4) (be_pow hT (Primrec.const 2))) (be_fact hT))
    (be_mul (Primrec.const 2) (be_pow (be_add hh (Primrec.const 1)) (be_add hk hq)))

theorem be_pG {h q k : α → ℕ} (hh : Primrec h) (hq : Primrec q) (hk : Primrec k) :
    Primrec fun a => ar_G (h a) (q a) (k a) := by
  have hT := be_pT hh hq
  exact be_add (be_add (be_mul (Primrec.const 2) hT) (be_mul (Primrec.const 2) hk)) (be_fact hT)

theorem be_pm {h q k : α → ℕ} (hh : Primrec h) (hq : Primrec q) :
    Primrec fun a => ar_m (h a) (q a) (k a) := be_fact (be_fact (be_pT hh hq))

theorem be_pwb {h k q B β : α → ℕ} (hh : Primrec h) (hk : Primrec k) (hq : Primrec q)
    (hB : Primrec B) (hβ : Primrec β) :
    Primrec fun a => ar_wb (h a) (k a) (q a) (B a) (β a) := by
  have hq' := be_add hq (Primrec.const 1)
  have hT := be_pT hh hq'
  exact be_mul (be_add (be_add (be_mul hT (be_fact hT)) (be_mul hT hk)) (be_pQ hh hq' hk))
    (be_pow (Primrec.const 2) (be_add hB hβ))
end

theorem be_dup (Q : ℕ) : ∀ q, dup Q (List.replicate q Mv.bo) = List.replicate (Q * q) Mv.bo
  | 0 => rfl
  | q + 1 => by
    rw [List.replicate_succ]
    show List.replicate Q Mv.bo ++ dup Q (List.replicate q Mv.bo) = _
    rw [be_dup Q q, List.replicate_append_replicate]
    congr 1
    ring

/-- bound for one number `k` of free variables -/
def be_b1 (s b k : ℕ) : ℕ :=
  ar_wb s k s b (bd_b (ar_G s (s + 1) k) (ar_m s (s + 1) k) (ar_Q s (s + 1) k * s) (ar_Q s (s + 1) k) b)

def be_bt (s b : ℕ) : ℕ := Nat.rec 0 (fun k r => r + be_b1 s b k) (s + 1)

theorem be_b1_le (s b : ℕ) : ∀ n k, k < n →
    be_b1 s b k ≤ (Nat.rec 0 (fun k r => r + be_b1 s b k) n : ℕ) := by
  intro n
  induction n with
  | zero => intro k h; omega
  | succ n ih =>
    intro k h
    show _ ≤ (Nat.rec 0 (fun k r => r + be_b1 s b k) n : ℕ) + be_b1 s b n
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · exact (ih k h).trans (Nat.le_add_right _ _)
    · exact Nat.le_add_left _ _

theorem be_hbd (s b k : ℕ) (x : Fin k → ℕ) (hk : k ≤ s) (hx : ∀ i, x i ≤ b) (z : ℕ) :
    ∃ w ≤ be_bt s b, PM Om s (List.replicate s Mv.bo) (Fin.snoc (α := fun _ => ℕ) x z)
      (Fin.snoc (α := fun _ => ℕ) x w) := by
  obtain ⟨w, hw, H⟩ := ar_red2 Om rfl s k s b
    (bd_b (ar_G s (s + 1) k) (ar_m s (s + 1) k) (ar_Q s (s + 1) k * s) (ar_Q s (s + 1) k) b) x
    (fun i => lt_of_le_of_lt (hx i) Nat.lt_two_pow_self) z (fun σ => by
      rw [be_dup]
      exact bd_pick _ _ _ _ b (ar_m_pos _ _ _) σ)
  exact ⟨w, hw.trans (be_b1_le s b (s + 1) k (by omega)), H⟩

/-! ### parameters of the pick bound -/

section
variable {α : Type} [Primcodable α]

theorem be_pNn {G m q : α → ℕ} (hG : Primrec G) (hm : Primrec m) (hq : Primrec q) :
    Primrec fun a => wd_Nn (G a) (m a) (q a) :=
  (Primrec.nat_rec' (h := fun a (p : ℕ × ℕ) => 2 * p.2 + m a + 1) hq hG
    (be_add (be_add (be_mul (Primrec.const 2) (Primrec.snd.comp Primrec.snd))
      (hm.comp Primrec.fst)) (Primrec.const 1))).of_eq fun a => by
    dsimp only
    induction q a with
    | zero => rfl
    | succ n ih => rw [wd_Nn, ← ih]

theorem be_pC0 {G m n : α → ℕ} (hG : Primrec G) (hm : Primrec m) (hn : Primrec n) :
    Primrec fun a => bd_C0 (G a) (m a) (n a) := by
  have hG1 := be_add hG (Primrec.const 1)
  have h2 : Primrec fun _ : α => 2 := Primrec.const 2
  exact be_mul (be_mul hm hG1) (be_mul
    (be_pow (be_mul h2 (be_mul hm (be_mul hG1 (be_mul hG1 (be_mul h2 h2))))) hn)
    (be_pow (be_pow (be_mul hG1 h2) hn) hn))

theorem be_ptow {c q : α → ℕ} (hc : Primrec c) (hq : Primrec q) :
    Primrec fun a => bd_tow (c a) (q a) :=
  (Primrec.nat_rec' (h := fun _ (p : ℕ × ℕ) => 2 ^ p.2) hq hc
    (be_pow (Primrec.const 2) (Primrec.snd.comp Primrec.snd))).of_eq fun a => by
    dsimp only
    induction q a with
    | zero => rfl
    | succ n ih => rw [bd_tow, ← ih]

theorem be_pC {G m q n : α → ℕ} (hG : Primrec G) (hm : Primrec m) (hq : Primrec q)
    (hn : Primrec n) : Primrec fun a => bd_C (G a) (m a) (q a) (n a) :=
  be_ptow (be_pC0 hG hm (be_add hn hq)) hq

theorem be_pK {G m q : α → ℕ} (hG : Primrec G) (hm : Primrec m) (hq : Primrec q) :
    Primrec fun a => bd_K (G a) (m a) (q a) := by
  have hC := be_pC hG hm hq (Primrec.const 0)
  exact be_add (be_add hm (be_pNn hG hm hq)) (be_fact (be_mul hC hC))

theorem be_pf {G m q b : α → ℕ} (hG : Primrec G) (hm : Primrec m) (hq : Primrec q)
    (hb : Primrec b) : Primrec fun a => bd_f (G a) (m a) (q a) (b a) := by
  have h1 : Primrec fun _ : α => 1 := Primrec.const 1
  exact be_poff' (be_add (be_add (be_add (be_add (be_add hb h1) (be_pK hG hm (be_add hq h1)))
    (be_pNn hG hm hq)) hm) h1)

theorem be_pb {G m q n B : α → ℕ} (hG : Primrec G) (hm : Primrec m) (hq : Primrec q)
    (hn : Primrec n) (hB : Primrec B) :
    Primrec fun a => bd_b (G a) (m a) (q a) (n a) (B a) :=
  (Primrec.nat_rec' (h := fun a (p : ℕ × ℕ) => bd_f (G a) (m a) (q a + n a - (p.1 + 1)) p.2) hn hB
    (be_pf (hG.comp Primrec.fst) (hm.comp Primrec.fst)
      (Primrec.nat_sub.comp ((be_add hq hn).comp Primrec.fst)
        (be_add (Primrec.fst.comp Primrec.snd) (Primrec.const 1)))
      (Primrec.snd.comp Primrec.snd))).of_eq fun a => by
    dsimp only
    rw [bd_b]
    generalize q a + n a = Q
    induction n a with
    | zero => rfl
    | succ n ih => rw [bd_g, ← ih]

theorem be_pb1 {s b k : α → ℕ} (hs : Primrec s) (hb : Primrec b) (hk : Primrec k) :
    Primrec fun a => be_b1 (s a) (b a) (k a) := by
  have hq := be_add hs (Primrec.const 1)
  have hQ := be_pQ hs hq hk
  exact be_pwb hs hk hs hb (be_pb (be_pG hs hq hk) (be_pm (k := k) hs hq) (be_mul hQ hs) hQ hb)
end

theorem be_pbt : Primrec₂ be_bt :=
  Primrec.nat_rec' (h := fun (a : ℕ × ℕ) (p : ℕ × ℕ) => p.2 + be_b1 a.1 a.2 p.1)
    (be_add Primrec.fst (Primrec.const 1)) (Primrec.const 0)
    (be_add (Primrec.snd.comp Primrec.snd)
      (be_pb1 (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
        (Primrec.fst.comp Primrec.snd)))

theorem be_main : @hasComputableCompleteTheory L0 (strN Om) :=
  cp_main Om be_e be_p be_ce be_cp be_e_iff be_p_iff be_bt be_pbt.to_comp be_hbd

end MO


namespace MO
section
open FirstOrder FirstOrder.Language
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-483443.R2.H2.R1.H2.R1.lean (via LTS Wiki)
def fP0 {α : Type} {k : ℕ} (t : L0.Term (α ⊕ Fin k)) : L0.BoundedFormula α k :=
  .rel (l := 1) true ![t]

def fE0 {α : Type} {k : ℕ} (t₁ t₂ : L0.Term (α ⊕ Fin k)) : L0.BoundedFormula α k :=
  .rel (l := 2) () ![t₁, t₂]

def fAnd0 {α : Type} {k : ℕ} (φ ψ : L0.BoundedFormula α k) : L0.BoundedFormula α k :=
  (φ.imp ψ.not).not

def bv0 {α : Type} {k : ℕ} (i : Fin k) : L0.Term (α ⊕ Fin k) :=
  .var (Sum.inr i)

def sepOf {X : Type} (N : L0.Structure X) : ℕ → X → Prop :=
  Nat.rec (fun x => N.RelMap (n := 1) true ![x])
    (fun _ h x => ∀ y, N.RelMap (n := 2) () ![x, y] → ¬ h y)

def castBF0 {a b : ℕ} (h : a = b) (φ : L0.BoundedFormula (Fin 1) a) :
    L0.BoundedFormula (Fin 1) b := h ▸ φ

lemma castBF0_isQF {a b : ℕ} (h : a = b) {φ : L0.BoundedFormula (Fin 1) a} (hφ : φ.IsQF) :
    (castBF0 h φ).IsQF := by subst h; exact hφ

lemma castBF0_isPrenex {a b : ℕ} (h : a = b) {φ : L0.BoundedFormula (Fin 1) a} (hφ : φ.IsPrenex) :
    (castBF0 h φ).IsPrenex := by subst h; exact hφ

lemma castBF0_freeVarFinset {a b : ℕ} (h : a = b) (φ : L0.BoundedFormula (Fin 1) a) :
    (castBF0 h φ).freeVarFinset = φ.freeVarFinset := by subst h; rfl

lemma castBF0_imp {a b : ℕ} (h : a = b) (φ ψ : L0.BoundedFormula (Fin 1) a) :
    castBF0 h (φ.imp ψ) = (castBF0 h φ).imp (castBF0 h ψ) := by subst h; rfl

lemma castBF0_fAnd {a b : ℕ} (h : a = b) (φ ψ : L0.BoundedFormula (Fin 1) a) :
    castBF0 h (fAnd0 φ ψ) = fAnd0 (castBF0 h φ) (castBF0 h ψ) := by subst h; rfl

lemma castBF0_symm_self {a b : ℕ} (h : a = b) (φ : L0.BoundedFormula (Fin 1) a) :
    castBF0 h.symm (castBF0 h φ) = φ := by subst h; rfl

lemma realize_castBF0 {X : Type} [L0.Structure X] {a b : ℕ} (h : a = b)
    (x : X) (φ : L0.BoundedFormula (Fin 1) a) (xs : Fin b → X) :
    (castBF0 h φ).Realize (fun _ => x) xs ↔
      φ.Realize (fun _ => x) (fun i => xs ⟨i.1, h ▸ i.2⟩) := by
  subst h; rfl

def chainTerm0 {k : ℕ} : ℕ → L0.Term (Fin 1 ⊕ Fin k)
  | 0 => .var (Sum.inl 0)
  | j + 1 => if h : j < k then bv0 ⟨j, h⟩ else .var (Sum.inl 0)

lemma add_step0 (j d : ℕ) : j + 1 + d = j + (d + 1) := by omega

def sepMatrix0 (pos : Bool) (d j : ℕ) : L0.BoundedFormula (Fin 1) (j + d) :=
  match d with
  | 0 => if pos then fP0 (chainTerm0 j) else (fP0 (chainTerm0 j)).not
  | d' + 1 =>
      let rest : L0.BoundedFormula (Fin 1) (j + (d' + 1)) :=
        castBF0 (add_step0 j d') (sepMatrix0 (!pos) d' (j + 1))
      let eTerm := fE0 (chainTerm0 j) (chainTerm0 (j + 1))
      if pos then eTerm.imp rest else fAnd0 eTerm rest

def wrapAlt0 : (pos : Bool) → (d : ℕ) → {j : ℕ} →
    L0.BoundedFormula (Fin 1) (j + d) → L0.BoundedFormula (Fin 1) j
  | _, 0, _, φ => φ
  | true, d' + 1, j, φ =>
      .all (wrapAlt0 false d' (j := j + 1) (castBF0 (add_step0 j d').symm φ))
  | false, d' + 1, j, φ =>
      .ex (wrapAlt0 true d' (j := j + 1) (castBF0 (add_step0 j d').symm φ))

def prenexSep0 (n : ℕ) : L0.Formula (Fin 1) :=
  wrapAlt0 true n (j := 0) (sepMatrix0 true n 0)

lemma sepMatrix0_isQF (pos : Bool) (d j : ℕ) : (sepMatrix0 pos d j).IsQF := by
  induction d generalizing pos j with
  | zero =>
      unfold sepMatrix0
      cases pos with
      | true => exact .of_isAtomic (.rel _ _)
      | false => exact .imp (.of_isAtomic (.rel _ _)) .falsum
  | succ d' ih =>
      unfold sepMatrix0
      have hrest := castBF0_isQF (add_step0 j d') (ih (!pos) (j + 1))
      have he : (fE0 (chainTerm0 (k := j + (d' + 1)) j) (chainTerm0 (j + 1))).IsQF :=
        .of_isAtomic (.rel _ _)
      cases pos with
      | true => exact .imp he hrest
      | false => exact .imp (.imp he (.imp hrest .falsum)) .falsum

lemma wrapAlt0_isPrenex (pos : Bool) (d : ℕ) :
    ∀ {j : ℕ} {φ : L0.BoundedFormula (Fin 1) (j + d)},
      φ.IsPrenex → (wrapAlt0 pos d φ).IsPrenex := by
  induction d generalizing pos with
  | zero => intro _ _ h; exact h
  | succ d' ih =>
      intro j φ hφ
      cases pos with
      | true => exact .all (ih false (castBF0_isPrenex (add_step0 j d').symm hφ))
      | false => exact .ex (ih true (castBF0_isPrenex (add_step0 j d').symm hφ))

lemma qb_qf0 {α : Type} {k : ℕ} {φ : L0.BoundedFormula α k}
    (h : φ.IsQF) (prev : Option Quantifier) : quantifierBlocks prev φ = 0 := by
  cases h with
  | falsum => rfl
  | of_isAtomic ha => cases ha with | equal _ _ => rfl | rel _ _ => rfl
  | imp h₁ _ =>
      cases h₁ with
      | falsum => rfl
      | of_isAtomic ha => cases ha with | equal _ _ => rfl | rel _ _ => rfl
      | imp _ _ => rfl

lemma wrapAlt0_qb (pos : Bool) (d : ℕ) :
    ∀ {j : ℕ} {φ : L0.BoundedFormula (Fin 1) (j + d)}, φ.IsQF →
      quantifierBlocks (if pos then some .existential else some .universal) (wrapAlt0 pos d φ) = d ∧
      (d > 0 → quantifierBlocks none (wrapAlt0 pos d φ) = d) := by
  induction d generalizing pos with
  | zero => intro j φ hφ; exact ⟨qb_qf0 hφ _, fun h => absurd h (by omega)⟩
  | succ d' ih =>
      intro j φ hφ
      have hcast := castBF0_isQF (add_step0 j d').symm hφ
      cases pos with
      | true =>
          have hrec := (ih false hcast).1
          simp only [Bool.false_eq_true, ↓reduceIte] at hrec
          constructor <;> (try intro _) <;>
            (unfold wrapAlt0 quantifierBlocks; simp only [↓reduceIte, Option.some.injEq, reduceCtorEq, hrec]; omega)
      | false =>
          have hrec := (ih true hcast).1
          simp only [↓reduceIte] at hrec
          constructor
          · unfold wrapAlt0 quantifierBlocks
            show (if (some Quantifier.universal = some Quantifier.existential) then 0 else 1) +
              quantifierBlocks (some Quantifier.existential) _ = d' + 1
            simp only [Option.some.injEq, reduceCtorEq, ↓reduceIte, hrec]; omega
          · intro _
            unfold wrapAlt0 quantifierBlocks
            show (if (none = some Quantifier.existential) then 0 else 1) +
              quantifierBlocks (some Quantifier.existential) _ = d' + 1
            simp only [reduceCtorEq, ↓reduceIte, hrec]; omega

lemma wrapAlt0_fv (pos : Bool) (d : ℕ) :
    ∀ {j : ℕ} (φ : L0.BoundedFormula (Fin 1) (j + d)),
      (wrapAlt0 pos d φ).freeVarFinset = φ.freeVarFinset := by
  induction d generalizing pos with
  | zero => intro _ _; rfl
  | succ d' ih =>
      intro j φ
      cases pos with
      | true =>
          unfold wrapAlt0
          change (wrapAlt0 false d' (j := j + 1) (castBF0 (add_step0 j d').symm φ)).freeVarFinset = φ.freeVarFinset
          rw [ih, castBF0_freeVarFinset]
      | false =>
          unfold wrapAlt0
          change ((wrapAlt0 true d' (j := j + 1) (castBF0 (add_step0 j d').symm φ)).freeVarFinset ∪ ∅) ∪ ∅ = φ.freeVarFinset
          rw [Finset.union_empty, Finset.union_empty, ih, castBF0_freeVarFinset]

lemma realize_wrapAlt0_imp {X : Type} [L0.Structure X] (hX : Nonempty X) (m : ℕ) :
    ∀ (pos : Bool) {i : ℕ} (A B : L0.BoundedFormula (Fin 1) (i + m))
      (x : X) (ys : Fin i → X) (P : Prop)
      (_ : ∀ (zs : Fin (i + m) → X), (∀ t : Fin i, zs ⟨t.1, by omega⟩ = ys t) → (A.Realize (fun _ => x) zs ↔ P)),
      (wrapAlt0 pos m (j := i) (A.imp B)).Realize (fun _ => x) ys ↔
        (P → (wrapAlt0 pos m (j := i) B).Realize (fun _ => x) ys) := by
  induction m with
  | zero =>
      intro pos i A B x ys P hA
      simp only [wrapAlt0, BoundedFormula.realize_imp]
      rw [hA ys (fun _ => rfl)]
  | succ m' ih =>
      intro pos i A B x ys P hA
      cases pos with
      | true =>
          unfold wrapAlt0; simp only [BoundedFormula.realize_all]
          have hstep : ∀ w : X,
              (wrapAlt0 false m' (j := i + 1) (castBF0 (add_step0 i m').symm (A.imp B))).Realize (fun _ => x) (Fin.snoc ys w) ↔
                (P → (wrapAlt0 false m' (j := i + 1) (castBF0 (add_step0 i m').symm B)).Realize (fun _ => x) (Fin.snoc ys w)) := by
            intro w; rw [castBF0_imp]
            apply ih false _ _ x (Fin.snoc ys w) P
            intro zs hzs; rw [realize_castBF0 (add_step0 i m').symm]; apply hA
            intro t; have ht := hzs t.castSucc
            simpa only [Fin.val_castSucc, Fin.snoc_castSucc (α := fun _ => X) w ys t] using ht
          simp only [hstep]; exact ⟨fun h hp w => h w hp, fun h w hp => h hp w⟩
      | false =>
          unfold wrapAlt0; simp only [BoundedFormula.realize_ex]
          have hstep : ∀ w : X,
              (wrapAlt0 true m' (j := i + 1) (castBF0 (add_step0 i m').symm (A.imp B))).Realize (fun _ => x) (Fin.snoc ys w) ↔
                (P → (wrapAlt0 true m' (j := i + 1) (castBF0 (add_step0 i m').symm B)).Realize (fun _ => x) (Fin.snoc ys w)) := by
            intro w; rw [castBF0_imp]
            apply ih true _ _ x (Fin.snoc ys w) P
            intro zs hzs; rw [realize_castBF0 (add_step0 i m').symm]; apply hA
            intro t; have ht := hzs t.castSucc
            simpa only [Fin.val_castSucc, Fin.snoc_castSucc (α := fun _ => X) w ys t] using ht
          simp only [hstep]
          constructor
          · rintro ⟨w, hw⟩ hp; exact ⟨w, hw hp⟩
          · intro h
            by_cases hp : P
            · obtain ⟨w, hw⟩ := h hp; exact ⟨w, fun _ => hw⟩
            · obtain ⟨w₀⟩ := hX; exact ⟨w₀, fun h' => absurd h' hp⟩

lemma realize_wrapAlt0_and {X : Type} [L0.Structure X] (hX : Nonempty X) (m : ℕ) :
    ∀ (pos : Bool) {i : ℕ} (A B : L0.BoundedFormula (Fin 1) (i + m))
      (x : X) (ys : Fin i → X) (P : Prop)
      (_ : ∀ (zs : Fin (i + m) → X), (∀ t : Fin i, zs ⟨t.1, by omega⟩ = ys t) → (A.Realize (fun _ => x) zs ↔ P)),
      (wrapAlt0 pos m (j := i) (fAnd0 A B)).Realize (fun _ => x) ys ↔
        (P ∧ (wrapAlt0 pos m (j := i) B).Realize (fun _ => x) ys) := by
  induction m with
  | zero =>
      intro pos i A B x ys P hA
      show (A.Realize (fun _ => x) ys → (B.Realize (fun _ => x) ys → False)) → False ↔ _
      rw [hA ys (fun _ => rfl)]; tauto
  | succ m' ih =>
      intro pos i A B x ys P hA
      cases pos with
      | true =>
          unfold wrapAlt0; simp only [BoundedFormula.realize_all]
          have hstep : ∀ w : X,
              (wrapAlt0 false m' (j := i + 1) (castBF0 (add_step0 i m').symm (fAnd0 A B))).Realize (fun _ => x) (Fin.snoc ys w) ↔
                (P ∧ (wrapAlt0 false m' (j := i + 1) (castBF0 (add_step0 i m').symm B)).Realize (fun _ => x) (Fin.snoc ys w)) := by
            intro w; rw [castBF0_fAnd]
            apply ih false _ _ x (Fin.snoc ys w) P
            intro zs hzs; rw [realize_castBF0 (add_step0 i m').symm]; apply hA
            intro t; have ht := hzs t.castSucc
            simpa only [Fin.val_castSucc, Fin.snoc_castSucc (α := fun _ => X) w ys t] using ht
          simp only [hstep]
          exact ⟨fun h => let ⟨w₀⟩ := hX; ⟨(h w₀).1, fun w => (h w).2⟩, fun ⟨hp, h⟩ w => ⟨hp, h w⟩⟩
      | false =>
          unfold wrapAlt0; simp only [BoundedFormula.realize_ex]
          have hstep : ∀ w : X,
              (wrapAlt0 true m' (j := i + 1) (castBF0 (add_step0 i m').symm (fAnd0 A B))).Realize (fun _ => x) (Fin.snoc ys w) ↔
                (P ∧ (wrapAlt0 true m' (j := i + 1) (castBF0 (add_step0 i m').symm B)).Realize (fun _ => x) (Fin.snoc ys w)) := by
            intro w; rw [castBF0_fAnd]
            apply ih true _ _ x (Fin.snoc ys w) P
            intro zs hzs; rw [realize_castBF0 (add_step0 i m').symm]; apply hA
            intro t; have ht := hzs t.castSucc
            simpa only [Fin.val_castSucc, Fin.snoc_castSucc (α := fun _ => X) w ys t] using ht
          simp only [hstep]
          exact ⟨fun ⟨w, hp, hw⟩ => ⟨hp, w, hw⟩, fun ⟨hp, w, hw⟩ => ⟨w, hp, hw⟩⟩

lemma realize_chainTerm0_prefix {X : Type} [L0.Structure X] {i k : ℕ}
    (x : X) (ys : Fin i → X) (zs : Fin k → X)
    (hik : i ≤ k) (hzs : ∀ t : Fin i, zs ⟨t.1, lt_of_lt_of_le t.2 hik⟩ = ys t)
    (idx : ℕ) (hidx : idx ≤ i) :
    (chainTerm0 (k := k) idx).realize (Sum.elim (fun _ => x) zs) =
      (chainTerm0 (k := i) idx).realize (Sum.elim (fun _ => x) ys) := by
  cases idx with
  | zero => rfl
  | succ r =>
      have hr : r < i := by omega
      have hrk : r < k := lt_of_lt_of_le hr hik
      simp only [chainTerm0, dif_pos hr, dif_pos hrk, bv0]
      exact hzs ⟨r, hr⟩

lemma realize_fE0_pair {X : Type} [S : L0.Structure X] {α : Type} {k : ℕ}
    (v : α → X) (xs : Fin k → X) (t₁ t₂ : L0.Term (α ⊕ Fin k)) :
    (fE0 t₁ t₂).Realize v xs ↔
      S.RelMap (n := 2) () ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] := by
  show S.RelMap (n := 2) () (fun i => (![t₁, t₂] i).realize (Sum.elim v xs)) ↔ _
  have hfun : (fun i : Fin 2 => (![t₁, t₂] i).realize (Sum.elim v xs)) =
      ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  rw [hfun]

lemma realize_prenexSep0 {X : Type} [S : L0.Structure X] (hX : Nonempty X) (n : ℕ) (x : X) :
    (prenexSep0 n).Realize (fun _ => x) ↔ sepOf S n x := by
  have hgen : ∀ (d : ℕ) (pos : Bool) (j : ℕ) (xs : Fin j → X),
      (wrapAlt0 pos d (j := j) (sepMatrix0 pos d j)).Realize (fun _ => x) xs ↔
        (if pos then sepOf S d ((chainTerm0 (k := j) j).realize (Sum.elim (fun _ => x) xs))
         else ¬ sepOf S d ((chainTerm0 (k := j) j).realize (Sum.elim (fun _ => x) xs))) := by
    intro d
    induction d with
    | zero =>
        intro pos j xs
        have hfun : (fun i : Fin 1 => (![chainTerm0 (k := j) j] i).realize (Sum.elim (fun _ => x) xs)) =
            ![(chainTerm0 (k := j) j).realize (Sum.elim (fun _ => x) xs)] := by
          funext i; have := Subsingleton.elim i 0; subst this; rfl
        cases pos with
        | true =>
            show S.RelMap (n := 1) true (fun i => (![chainTerm0 j] i).realize _) ↔
              S.RelMap (n := 1) true ![(chainTerm0 j).realize _]
            rw [hfun]
        | false =>
            show ¬ S.RelMap (n := 1) true (fun i => (![chainTerm0 j] i).realize _) ↔
              ¬ S.RelMap (n := 1) true ![(chainTerm0 j).realize _]
            rw [hfun]
    | succ d' ih =>
        intro pos j xs
        cases pos with
        | true =>
            unfold wrapAlt0
            simp only [BoundedFormula.realize_all, ↓reduceIte]
            refine forall_congr' (fun z => ?_)
            have hlast : (chainTerm0 (k := j + 1) (j + 1)).realize (Sum.elim (fun _ => x) (Fin.snoc xs z)) = z := by
              simp only [chainTerm0, dif_pos (Nat.lt_succ_self j), bv0]
              exact Fin.snoc_last (α := fun _ => X) z xs
            have hprev : (chainTerm0 (k := j + 1) j).realize (Sum.elim (fun _ => x) (Fin.snoc xs z)) =
                (chainTerm0 (k := j) j).realize (Sum.elim (fun _ => x) xs) :=
              realize_chainTerm0_prefix x xs (Fin.snoc xs z) (Nat.le_succ j)
                (fun t => Fin.snoc_castSucc (α := fun _ => X) z xs t) j (Nat.le_refl j)
            have hstep : castBF0 (add_step0 j d').symm (sepMatrix0 true (d' + 1) j) =
                (castBF0 (add_step0 j d').symm (fE0 (chainTerm0 (k := j + (d' + 1)) j) (chainTerm0 (j + 1)))).imp
                  (sepMatrix0 false d' (j + 1)) := by
              show castBF0 (add_step0 j d').symm
                ((fE0 (chainTerm0 (k := j + (d' + 1)) j) (chainTerm0 (j + 1))).imp
                  (castBF0 (add_step0 j d') (sepMatrix0 false d' (j + 1)))) = _
              rw [castBF0_imp, castBF0_symm_self]
            rw [hstep, realize_wrapAlt0_imp hX d' false _ _ x (Fin.snoc xs z)
              (S.RelMap (n := 2) () ![(chainTerm0 (k := j) j).realize (Sum.elim (fun _ => x) xs), z])]
            · have hrec := ih false (j + 1) (Fin.snoc xs z)
              simp only [Bool.false_eq_true, ↓reduceIte, hlast] at hrec; rw [hrec]; rfl
            · intro zs hzs
              rw [realize_castBF0 (add_step0 j d').symm, realize_fE0_pair]
              have h1 := realize_chainTerm0_prefix (k := j + (d' + 1)) x (Fin.snoc xs z)
                (fun i => zs ⟨i.1, (add_step0 j d').symm ▸ i.2⟩) (by omega) (fun t => hzs t) j (Nat.le_succ j)
              have h2 := realize_chainTerm0_prefix (k := j + (d' + 1)) x (Fin.snoc xs z)
                (fun i => zs ⟨i.1, (add_step0 j d').symm ▸ i.2⟩) (by omega) (fun t => hzs t) (j + 1) (Nat.le_refl (j + 1))
              rw [h1, h2, hprev, hlast]
        | false =>
            unfold wrapAlt0
            simp only [BoundedFormula.realize_ex, Bool.false_eq_true, ↓reduceIte]
            show (∃ z, _) ↔ ¬ ∀ z, S.RelMap (n := 2) () ![(chainTerm0 j).realize (Sum.elim (fun _ => x) xs), z] → ¬ sepOf S d' z
            push Not
            refine exists_congr (fun z => ?_)
            have hlast : (chainTerm0 (k := j + 1) (j + 1)).realize (Sum.elim (fun _ => x) (Fin.snoc xs z)) = z := by
              simp only [chainTerm0, dif_pos (Nat.lt_succ_self j), bv0]
              exact Fin.snoc_last (α := fun _ => X) z xs
            have hprev : (chainTerm0 (k := j + 1) j).realize (Sum.elim (fun _ => x) (Fin.snoc xs z)) =
                (chainTerm0 (k := j) j).realize (Sum.elim (fun _ => x) xs) :=
              realize_chainTerm0_prefix x xs (Fin.snoc xs z) (Nat.le_succ j)
                (fun t => Fin.snoc_castSucc (α := fun _ => X) z xs t) j (Nat.le_refl j)
            have hstep : castBF0 (add_step0 j d').symm (sepMatrix0 false (d' + 1) j) =
                fAnd0 (castBF0 (add_step0 j d').symm (fE0 (chainTerm0 (k := j + (d' + 1)) j) (chainTerm0 (j + 1))))
                  (sepMatrix0 true d' (j + 1)) := by
              show castBF0 (add_step0 j d').symm
                (fAnd0 (fE0 (chainTerm0 (k := j + (d' + 1)) j) (chainTerm0 (j + 1)))
                  (castBF0 (add_step0 j d') (sepMatrix0 true d' (j + 1)))) = _
              rw [castBF0_fAnd, castBF0_symm_self]
            rw [hstep, realize_wrapAlt0_and hX d' true _ _ x (Fin.snoc xs z)
              (S.RelMap (n := 2) () ![(chainTerm0 (k := j) j).realize (Sum.elim (fun _ => x) xs), z])]
            · have hrec := ih true (j + 1) (Fin.snoc xs z)
              simp only [↓reduceIte, hlast] at hrec; rw [hrec]
            · intro zs hzs
              rw [realize_castBF0 (add_step0 j d').symm, realize_fE0_pair]
              have h1 := realize_chainTerm0_prefix (k := j + (d' + 1)) x (Fin.snoc xs z)
                (fun i => zs ⟨i.1, (add_step0 j d').symm ▸ i.2⟩) (by omega) (fun t => hzs t) j (Nat.le_succ j)
              have h2 := realize_chainTerm0_prefix (k := j + (d' + 1)) x (Fin.snoc xs z)
                (fun i => zs ⟨i.1, (add_step0 j d').symm ▸ i.2⟩) (by omega) (fun t => hzs t) (j + 1) (Nat.le_refl (j + 1))
              rw [h1, h2, hprev, hlast]
  exact hgen n true 0 Fin.elim0

end
end MO


namespace MO
section
open FirstOrder FirstOrder.Language

/-! ### prenex formulas and the game -/

theorem fi_AM_mono {W : Wd} {h h' : ℕ} (hh : h' ≤ h) {k : ℕ} {x y : Fin k → ℕ} (H : AM W h x y) :
    AM W h' x y where
  eq c d hc hd := H.eq c d (fun i => (hc i).trans hh) (fun i => (hd i).trans hh)
  s c hc := H.s c (fun i => (hc i).trans hh)
  p c hc := H.p c (fun i => (hc i).trans hh)
  e c d hc hd := H.e c d (fun i => (hc i).trans hh) (fun i => (hd i).trans hh)

def fi_v {k : ℕ} (x : Fin (k + 1) → ℕ) : Fin 1 ⊕ Fin k → ℕ :=
  Sum.elim (fun _ => x 0) (fun i => x i.succ)

theorem fi_lin (W : Wd) {k : ℕ} (t : L0.Term (Fin 1 ⊕ Fin k)) :
    ∃ (h : ℕ) (c : Fin (k + 1) → ℕ), (∀ i, c i ≤ h) ∧
      ∀ x, @Term.realize L0 ℕ (strN W) _ (fi_v x) t = lin c x := by
  induction t using cp_term_ind with
  | hv v =>
    obtain ⟨j, hj⟩ : ∃ j : Fin (k + 1), ∀ x, fi_v x v = x j := by
      rcases v with e | i
      · exact ⟨0, fun x => rfl⟩
      · exact ⟨i.succ, fun x => rfl⟩
    refine ⟨1, fun i => if i = j then 1 else 0, fun i => ?_, fun x => ?_⟩
    · dsimp only
      split_ifs <;> simp
    · have : @Term.realize L0 ℕ (strN W) _ (fi_v x) (.var v) = fi_v x v := rfl
      rw [this, hj]
      simp [lin]
  | ha s t hs ht =>
    obtain ⟨h1, c, hc, hc'⟩ := hs
    obtain ⟨h2, d, hd, hd'⟩ := ht
    refine ⟨h1 + h2, fun i => c i + d i, fun i => Nat.add_le_add (hc i) (hd i), fun x => ?_⟩
    have : @Term.realize L0 ℕ (strN W) _ (fi_v x) (cp_add s t) =
      @Term.realize L0 ℕ (strN W) _ (fi_v x) s + @Term.realize L0 ℕ (strN W) _ (fi_v x) t := rfl
    rw [this, hc', hd']
    simp [lin, add_mul, Finset.sum_add_distrib]

def fi_rz (W : Wd) {k : ℕ} (ψ : L0.BoundedFormula (Fin 1) k) (x : Fin (k + 1) → ℕ) : Prop :=
  @BoundedFormula.Realize L0 ℕ (strN W) (Fin 1) k ψ (fun _ => x 0) (fun i => x i.succ)

theorem fi_qf {k : ℕ} {ψ : L0.BoundedFormula (Fin 1) k} (hψ : ψ.IsQF) (W : Wd) :
    ∃ h : ℕ, ∀ x y : Fin (k + 1) → ℕ, AM W h x y → (fi_rz W ψ x ↔ fi_rz W ψ y) := by
  induction hψ with
  | falsum => exact ⟨0, fun x y _ => Iff.rfl⟩
  | of_isAtomic ha =>
    cases ha with
    | equal s t =>
      obtain ⟨h1, c, hc, hc'⟩ := fi_lin W s
      obtain ⟨h2, d, hd, hd'⟩ := fi_lin W t
      refine ⟨max h1 h2, fun x y H => ?_⟩
      have e : ∀ x, fi_rz W (.equal s t) x ↔ lin c x = lin d x := by
        intro x
        rw [← hc', ← hd']
        exact Iff.rfl
      rw [show s.bdEqual t = .equal s t from rfl, e, e]
      exact H.eq c d (fun i => (hc i).trans (le_max_left _ _)) (fun i => (hd i).trans (le_max_right _ _))
    | @rel l r ts =>
      match l, r, ts with
      | 0, r, _ => exact r.elim
      | _ + 3, r, _ => exact r.elim
      | 1, false, ts =>
        obtain ⟨h1, c, hc, hc'⟩ := fi_lin W (ts 0)
        refine ⟨h1, fun x y H => ?_⟩
        have e : ∀ x, fi_rz W (BoundedFormula.rel (L := L0) (α := Fin 1) (n := k) (l := 1) (false : Bool) ts) x ↔ SN (lin c x) := by
          intro x
          rw [← hc']
          exact Iff.rfl
        refine (e x).trans (Iff.trans ?_ (e y).symm)
        exact H.s c hc
      | 1, true, ts =>
        obtain ⟨h1, c, hc, hc'⟩ := fi_lin W (ts 0)
        refine ⟨h1, fun x y H => ?_⟩
        have e : ∀ x, fi_rz W (BoundedFormula.rel (L := L0) (α := Fin 1) (n := k) (l := 1) (true : Bool) ts) x ↔ PN W (lin c x) := by
          intro x
          rw [← hc']
          exact Iff.rfl
        refine (e x).trans (Iff.trans ?_ (e y).symm)
        exact H.p c hc
      | 2, (), ts =>
        obtain ⟨h1, c, hc, hc'⟩ := fi_lin W (ts 0)
        obtain ⟨h2, d, hd, hd'⟩ := fi_lin W (ts 1)
        refine ⟨max h1 h2, fun x y H => ?_⟩
        have e : ∀ x, fi_rz W (BoundedFormula.rel (L := L0) (α := Fin 1) (n := k) (l := 2) (() : Unit) ts) x ↔
            EN W (lin c x) (lin d x) := by
          intro x
          rw [← hc', ← hd']
          exact Iff.rfl
        refine (e x).trans (Iff.trans ?_ (e y).symm)
        exact H.e c d (fun i => (hc i).trans (le_max_left _ _)) (fun i => (hd i).trans (le_max_right _ _))
  | imp _ _ ih1 ih2 =>
    obtain ⟨h1, H1⟩ := ih1
    obtain ⟨h2, H2⟩ := ih2
    refine ⟨max h1 h2, fun x y H => ?_⟩
    exact imp_congr (H1 x y (fi_AM_mono (le_max_left _ _) H)) (H2 x y (fi_AM_mono (le_max_right _ _) H))

def fi_mv : Quantifier → Mv
  | .universal => .al
  | .existential => .ex

theorem fi_snoc {k : ℕ} (x : Fin (k + 1) → ℕ) (z : ℕ) :
    (fun i : Fin (k + 1) => (Fin.snoc (α := fun _ => ℕ) x z : Fin (k + 1 + 1) → ℕ) i.succ) =
      Fin.snoc (α := fun _ => ℕ) (fun i : Fin k => x i.succ) z := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last, Fin.succ_last, Fin.snoc_last]
  · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]

theorem fi_snoc0 {k : ℕ} (x : Fin (k + 1) → ℕ) (z : ℕ) :
    (Fin.snoc (α := fun _ => ℕ) x z : Fin (k + 1 + 1) → ℕ) 0 = x 0 := by
  rw [← Fin.castSucc_zero, Fin.snoc_castSucc]

theorem fi_all (W : Wd) {k : ℕ} (φ : L0.BoundedFormula (Fin 1) (k + 1)) (x : Fin (k + 1) → ℕ) :
    fi_rz W φ.all x ↔ ∀ z, fi_rz W φ (Fin.snoc (α := fun _ => ℕ) x z) := by
  letI := strN W
  unfold fi_rz
  rw [BoundedFormula.realize_all]
  refine forall_congr' fun z => ?_
  rw [fi_snoc, fi_snoc0]

theorem fi_ex (W : Wd) {k : ℕ} (φ : L0.BoundedFormula (Fin 1) (k + 1)) (x : Fin (k + 1) → ℕ) :
    fi_rz W φ.ex x ↔ ∃ z, fi_rz W φ (Fin.snoc (α := fun _ => ℕ) x z) := by
  letI := strN W
  unfold fi_rz
  rw [BoundedFormula.realize_ex]
  refine exists_congr fun z => ?_
  rw [fi_snoc, fi_snoc0]

theorem fi_link (W : Wd) {k : ℕ} {ψ : L0.BoundedFormula (Fin 1) k} (hψ : ψ.IsPrenex) :
    ∃ (h : ℕ) (p : List Mv), Mv.bo ∉ p ∧
      (∀ prev, blk (prev.map fi_mv) p = quantifierBlocks prev ψ) ∧
      ∀ x y : Fin (k + 1) → ℕ, PM W h p x y → fi_rz W ψ x → fi_rz W ψ y := by
  induction hψ with
  | of_isQF hq =>
    obtain ⟨h, H⟩ := fi_qf hq W
    exact ⟨h, [], by simp, fun prev => (qb_qf0 hq prev).symm, fun x y hxy => (H x y hxy).1⟩
  | @all n φ hφ ih =>
    obtain ⟨h, p, hb, hq, H⟩ := ih
    refine ⟨h, .al :: p, by simp [hb], fun prev => ?_, fun x y hxy hx => ?_⟩
    · have h1 := hq (some .universal)
      simp only [Option.map_some, fi_mv] at h1
      rcases prev with _ | _ | _ <;> simp [blk, quantifierBlocks, fi_mv, h1]
    · rw [fi_all] at hx ⊢
      intro w
      obtain ⟨z, hz⟩ := hxy w
      exact H _ _ hz (hx z)
  | @ex n φ hφ ih =>
    obtain ⟨h, p, hb, hq, H⟩ := ih
    refine ⟨h, .ex :: p, by simp [hb], fun prev => ?_, fun x y hxy hx => ?_⟩
    · have h1 := hq (some .existential)
      simp only [Option.map_some, fi_mv] at h1
      rcases prev with _ | _ | _ <;> simp [blk, quantifierBlocks, fi_mv, h1]
    · rw [fi_ex] at hx ⊢
      obtain ⟨z, hz⟩ := hx
      obtain ⟨w, hw⟩ := hxy z
      exact ⟨w, H _ _ hw hz⟩

theorem fi_blk_rep (a : Mv) (r : List Mv) : ∀ (Q : ℕ) (prev : Option Mv),
    blk prev (List.replicate (Q + 1) a ++ r) = (if prev = some a then 0 else 1) + blk (some a) r
  | 0, prev => by simp [blk]
  | Q + 1, prev => by
    rw [List.replicate_succ, List.cons_append]
    show (if prev = some a then 0 else 1) + blk (some a) _ = _
    rw [fi_blk_rep a r Q (some a)]
    simp

theorem fi_blk_dup (Q : ℕ) : ∀ (p : List Mv) (prev : Option Mv), blk prev (dup Q p) ≤ blk prev p
  | [], prev => by simp [dup]
  | a :: p, prev => by
    rcases Q with _ | Q
    · have : dup 0 (a :: p) = [] := by simp [dup]
      rw [this]
      simp [blk]
    · have h1 : dup (Q + 1) (a :: p) = List.replicate (Q + 1) a ++ dup (Q + 1) p := by simp [dup]
      rw [h1, fi_blk_rep]
      exact Nat.add_le_add_left (fi_blk_dup (Q + 1) p _) _

theorem fi_dup_bo {Q : ℕ} {p : List Mv} (hb : Mv.bo ∉ p) : Mv.bo ∉ dup Q p := by
  intro h
  unfold dup at h
  rw [List.mem_flatMap] at h
  obtain ⟨a, ha, h'⟩ := h
  rw [List.mem_replicate] at h'
  exact hb (h'.2 ▸ ha)

theorem fi_dup_len (Q : ℕ) (p : List Mv) : (dup Q p).length ≤ Q * p.length := by
  induction p with
  | nil => simp [dup]
  | cons a p ih =>
    have h1 : dup Q (a :: p) = List.replicate Q a ++ dup Q p := by simp [dup]
    rw [h1, List.length_append, List.length_replicate, List.length_cons, Nat.mul_add]
    omega

theorem fi_sep (W : Wd) : ∀ (n i : ℕ), sepOf (strN W) n (2 ^ i) ↔ sepW W n i := by
  intro n
  induction n with
  | zero =>
    intro i
    show PN W (2 ^ i) ↔ W.P i
    constructor
    · rintro ⟨j, hj, h⟩
      rwa [Nat.pow_right_injective (le_refl 2) hj]
    · exact fun h => ⟨i, rfl, h⟩
  | succ n ih =>
    intro i
    show (∀ y, EN W (2 ^ i) y → ¬ sepOf (strN W) n y) ↔ ∀ j, W.E i j → ¬ sepW W n j
    constructor
    · intro h j hj
      rw [← ih]
      exact h _ ⟨i, j, rfl, rfl, hj⟩
    · rintro h y ⟨i', j, h1, rfl, h2⟩
      rw [ih]
      rw [← Nat.pow_right_injective (le_refl 2) h1] at h2
      exact h j h2

/-! ### rank one: odd numbers -/

def fi_odd : L0.Formula (Fin 1) :=
  BoundedFormula.all (BoundedFormula.imp
    (BoundedFormula.equal (cp_add (.var (.inr 0)) (.var (.inr 0))) (.var (.inl 0))) .falsum)

theorem fi_odd_rz (W : Wd) (x : ℕ) :
    @Formula.Realize L0 ℕ (strN W) (Fin 1) fi_odd (fun _ => x) ↔ ∀ y, y + y ≠ x := by
  letI := strN W
  unfold fi_odd Formula.Realize
  rw [BoundedFormula.realize_all]
  exact Iff.rfl

theorem fi_AM36 (W : Wd) (h : ℕ) : AM W h (![3] : Fin 1 → ℕ) (![6] : Fin 1 → ℕ) := by
  have l3 : ∀ c : Fin 1 → ℕ, lin c ![3] = c 0 * 3 := fun c => by simp [lin]
  have l6 : ∀ c : Fin 1 → ℕ, lin c ![6] = c 0 * 6 := fun c => by simp [lin]
  have n3 : ∀ a i : ℕ, a * 3 ≠ 2 ^ i := by
    intro a i hh
    have h1 : 3 ∣ 2 ^ i := ⟨a, by omega⟩
    have h2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h1
    omega
  have n6 : ∀ a i : ℕ, a * 6 ≠ 2 ^ i := fun a i hh => n3 (a * 2) i (by omega)
  refine ⟨fun c d _ _ => ?_, fun c _ => ?_, fun c _ => ?_, fun c d _ _ => ?_⟩
  · rw [l3, l3, l6, l6]
    omega
  · rw [l3, l6]
    exact ⟨fun ⟨i, hi⟩ => (n3 _ _ hi).elim, fun ⟨i, hi⟩ => (n6 _ _ hi).elim⟩
  · rw [l3, l6]
    exact ⟨fun ⟨i, hi, _⟩ => (n3 _ _ hi).elim, fun ⟨i, hi, _⟩ => (n6 _ _ hi).elim⟩
  · rw [l3, l3, l6, l6]
    exact ⟨fun ⟨i, _, hi, _⟩ => (n3 _ _ hi).elim, fun ⟨i, _, hi, _⟩ => (n6 _ _ hi).elim⟩

/-! ### the hierarchy -/

theorem fi_rz_one (W : Wd) (ψ : L0.Formula (Fin 1)) (a : ℕ) :
    fi_rz W ψ (![a] : Fin 1 → ℕ) ↔ @Formula.Realize L0 ℕ (strN W) (Fin 1) ψ (fun _ => a) := by
  letI := strN W
  unfold fi_rz Formula.Realize
  exact iff_of_eq (congrArg (BoundedFormula.Realize ψ (fun _ => a)) (Subsingleton.elim _ _))

theorem fi_hier (n : ℕ) : ∃ φ : L0.Formula (Fin 1),
    (0 : Fin 1) ∈ φ.freeVarFinset ∧ φ.IsPrenex ∧ quantifierBlocks none φ = n ∧
    ∀ ψ : L0.Formula (Fin 1), ((ψ.IsPrenex ∧ quantifierBlocks none ψ < n) →
      ¬ (∀ x : ℕ, (@Formula.Realize L0 ℕ (strN Om) (Fin 1) φ (fun _ => x) ↔
        @Formula.Realize L0 ℕ (strN Om) (Fin 1) ψ (fun _ => x)))) := by
  have hmem_fv : ∀ k, (0 : Fin 1) ∈ (prenexSep0 k).freeVarFinset := by
    intro k; unfold prenexSep0; rw [wrapAlt0_fv]
    cases k with
    | zero => simp [sepMatrix0, fP0, chainTerm0, BoundedFormula.freeVarFinset]
    | succ k' => simp [sepMatrix0, fE0, chainTerm0, BoundedFormula.freeVarFinset]
  have hpre : ∀ k, (prenexSep0 k).IsPrenex :=
    fun k => wrapAlt0_isPrenex true k (sepMatrix0_isQF true k 0).isPrenex
  have hqb : ∀ k, quantifierBlocks none (prenexSep0 k) = k := fun k => by
    cases k with
    | zero => exact qb_qf0 (sepMatrix0_isQF true 0 0) none
    | succ k' => exact (wrapAlt0_qb true (k' + 1) (sepMatrix0_isQF true (k' + 1) 0)).2 (Nat.succ_pos k')
  rcases n with _ | _ | n
  · exact ⟨prenexSep0 0, hmem_fv 0, hpre 0, hqb 0, fun ψ hψ => absurd hψ.2 (by omega)⟩
  · refine ⟨fi_odd, ?_, ?_, ?_, ?_⟩
    · simp [fi_odd, cp_add, BoundedFormula.freeVarFinset]
    · exact .all (BoundedFormula.IsPrenex.of_isQF (.imp (.of_isAtomic (.equal _ _)) .falsum))
    · simp [fi_odd, quantifierBlocks]
    · rintro ψ ⟨hP, hq⟩ hiff
      obtain ⟨h, p, hb, hbl, H⟩ := fi_link Om hP
      have h0 : p = [] := by
        rcases p with _ | ⟨a, p⟩
        · rfl
        · have := hbl none
          simp [blk] at this
          omega
      subst h0
      have h3 := (hiff 3).1 ((fi_odd_rz _ _).2 (by intro y; omega))
      have h6 := H ![3] ![6] (fi_AM36 Om h) ((fi_rz_one _ _ _).2 h3)
      exact (fi_odd_rz _ _).1 ((hiff 6).2 ((fi_rz_one _ _ _).1 h6)) 3 rfl
  · refine ⟨prenexSep0 (n + 2), hmem_fv _, hpre _, hqb _, ?_⟩
    rintro ψ ⟨hP, hq⟩ hiff
    obtain ⟨h, p, hb, hbl, H⟩ := fi_link Om hP
    obtain ⟨p', hp', hb', hbl', H'⟩ : ∃ p' : List Mv, p' ≠ [] ∧ Mv.bo ∉ p' ∧ blk none p' < n + 2 ∧
        ∀ x y : Fin 1 → ℕ, PM Om h p' x y → PM Om h p x y := by
      rcases p with _ | ⟨a, p⟩
      · exact ⟨[.al], by simp, by simp, by simp [blk], fun x y hxy => ar_PM_append Om h .al [] x y hxy⟩
      · refine ⟨a :: p, by simp, hb, ?_, fun x y hxy => hxy⟩
        have := hbl none
        simp only [Option.map_none] at this
        omega
    obtain ⟨i, j, hi, hj, hg⟩ := wd_hier (n + 2) (ar_Q h p'.length 1 * p'.length)
      (ar_G h p'.length 1) (ar_m h p'.length 1) (ar_m_pos _ _ _)
    have hPM := ar_red1 Om rfl h p' hp' i j
      (hg _ (fi_dup_bo hb') (fi_dup_len _ _) ((fi_blk_dup _ _ _).trans_lt hbl'))
    letI := strN Om
    have r1 : ∀ a, (prenexSep0 (n + 2)).Realize (fun _ => a) ↔ sepOf (strN Om) (n + 2) a :=
      fun a => realize_prenexSep0 ⟨0⟩ (n + 2) a
    have h1 := (hiff (2 ^ i)).1 ((r1 _).2 ((fi_sep Om _ _).2 hi))
    have h2 := H _ _ (H' _ _ hPM) ((fi_rz_one _ _ _).2 h1)
    exact hj ((fi_sep Om _ _).1 ((r1 _).1 ((hiff _).2 ((fi_rz_one _ _ _).1 h2))))

theorem fi_finF : Finite (Σ k, L0.Functions k) := by
  refine Finite.of_surjective (fun _ : Unit => (⟨2, ()⟩ : Σ k, L0.Functions k)) ?_
  rintro ⟨k, f⟩
  match k, f with
  | 0, f => exact f.elim
  | 1, f => exact f.elim
  | 2, () => exact ⟨(), rfl⟩
  | _ + 3, f => exact f.elim

theorem fi_finR : Finite (Σ k, L0.Relations k) := by
  let g : Option Bool → Σ k, L0.Relations k
    | some b => ⟨1, b⟩
    | none => ⟨2, ()⟩
  refine Finite.of_surjective g ?_
  rintro ⟨k, r⟩
  match k, r with
  | 0, r => exact r.elim
  | 1, b => exact ⟨some b, rfl⟩
  | 2, () => exact ⟨none, rfl⟩
  | _ + 3, r => exact r.elim

end
end MO

theorem OMA.solution : type_of% @OMA.S_mo_483443.main :=
  ⟨MO.L0, (() : MO.L0.Functions 2), MO.strN MO.Om, MO.fi_finF, MO.fi_finR, fun _ => rfl, MO.be_main, MO.fi_hier⟩
