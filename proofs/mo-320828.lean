import OMAStatements.S_mo_320828
import Mathlib

open OMA.S_mo_320828

namespace OMA320828

/-- Constructive downward-row-by-row definition of the Laver table on `{0, ..., N - 1}`.
At depth `d`, rows `x = 0` and `x ≥ N - d` are defined. -/
def opAux (N : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, x, y => if x = 0 then y % N else 0
  | d + 1, x, y =>
    if x = N - (d + 1) then
      Nat.rec 0 (fun _ acc => opAux N d acc ((x + 1) % N)) y
    else
      opAux N d x y

/-- Classical Laver operation on `ℕ` for parameter `n` (modulus `N = 2 ^ n`). -/
def op (n x y : ℕ) : ℕ :=
  opAux (2 ^ n) (2 ^ n - 1) x y

lemma opAux_zero_row (N d y : ℕ) (hd : d < N) : opAux N d 0 y = y % N := by
  induction d with
  | zero => simp [opAux]
  | succ d ih =>
    have hne : (0 : ℕ) ≠ N - (d + 1) := by omega
    simp [opAux, hne, ih (by omega)]

lemma opAux_lt (N : ℕ) (hN : 0 < N) (d x y : ℕ) : opAux N d x y < N := by
  induction d generalizing x y with
  | zero =>
    dsimp [opAux]; split_ifs
    · exact Nat.mod_lt y hN
    · exact hN
  | succ d ih =>
    dsimp [opAux]; split_ifs
    · induction y with
      | zero => exact hN
      | succ y _ => exact ih _ _
    · exact ih x y

lemma opAux_eq_zero_or_ge (N d x y : ℕ) (hd : d < N) (hx : 0 < x) (hge : N - d ≤ x) :
    opAux N d x y = 0 ∨ x < opAux N d x y := by
  induction d generalizing x y with
  | zero =>
    dsimp [opAux]; rw [if_neg (by omega)]; left; rfl
  | succ d ih =>
    dsimp [opAux]
    by_cases heq : x = N - (d + 1)
    · rw [if_pos heq]
      induction y with
      | zero => left; rfl
      | succ y ihy =>
        dsimp only
        let acc := Nat.rec (motive := fun _ => ℕ) 0 (fun _ a => opAux N d a ((x + 1) % N)) y
        have hres_y : acc = 0 ∨ x < acc := ihy
        rcases hres_y with h0 | hgt
        · rw [show Nat.rec (motive := fun _ => ℕ) 0 (fun _ a => opAux N d a ((x + 1) % N)) y = acc from rfl,
            h0, opAux_zero_row N d _ (by omega), Nat.mod_mod]
          by_cases hm : (x + 1) % N = 0
          · left; exact hm
          · right
            have h1 : x + 1 < N := by
              by_contra h
              have : x + 1 = N := by omega
              rw [this, Nat.mod_self] at hm; exact hm rfl
            rw [Nat.mod_eq_of_lt h1]; omega
        · rw [show Nat.rec (motive := fun _ => ℕ) 0 (fun _ a => opAux N d a ((x + 1) % N)) y = acc from rfl]
          have hres := ih acc ((x + 1) % N) (by omega) (by omega) (by omega)
          rcases hres with h0 | hgt2
          · left; exact h0
          · right; omega
    · rw [if_neg heq]
      exact ih x y (by omega) hx (by omega)

lemma opAux_stable (N d₁ d₂ x y : ℕ) (h12 : d₁ ≤ d₂) (hd₂ : d₂ < N)
    (hx : x = 0 ∨ N - d₁ ≤ x) :
    opAux N d₂ x y = opAux N d₁ x y := by
  induction d₂ with
  | zero =>
    have : d₁ = 0 := by omega
    subst this; rfl
  | succ d₂ ih =>
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · rfl
    · have hne : x ≠ N - (d₂ + 1) := by
        rcases hx with rfl | hge <;> omega
      simp only [opAux, if_neg hne]
      exact ih (by omega) (by omega)

lemma op_lt (n x y : ℕ) : op n x y < 2 ^ n :=
  opAux_lt (2 ^ n) (Nat.two_pow_pos n) _ x y

lemma op_zero (n y : ℕ) : op n 0 y = y % 2 ^ n :=
  opAux_zero_row (2 ^ n) (2 ^ n - 1) y (by have := Nat.two_pow_pos n; omega)

lemma op_pos_zero (n x : ℕ) (hx : 0 < x) (hxN : x < 2 ^ n) : op n x 0 = 0 := by
  unfold op
  set N := 2 ^ n
  have hN : 0 < N := Nat.two_pow_pos n
  let d := N - x
  have hst := opAux_stable N d (N - 1) x 0 (by omega) (by omega) (Or.inr (by omega))
  rw [hst]
  have hd_eq : d = (d - 1) + 1 := by omega
  conv_lhs => rw [hd_eq, opAux]
  rw [if_pos (by omega)]
  rfl

lemma op_pos_succ (n x y : ℕ) (hx : 0 < x) (hxN : x < 2 ^ n) :
    op n x (y + 1) = op n (op n x y) ((x + 1) % 2 ^ n) := by
  set N := 2 ^ n
  have hN : 0 < N := Nat.two_pow_pos n
  let d := N - x
  have hd_pos : 0 < d := by omega
  have hst : ∀ z, op n x z = opAux N d x z := fun z =>
    opAux_stable N d (N - 1) x z (by omega) (by omega) (Or.inr (by omega))
  rw [hst (y + 1), hst y]
  have hprev : opAux N d x (y + 1) = opAux N (d - 1) (opAux N d x y) ((x + 1) % N) := by
    have hstep : ∀ k : ℕ, x = N - (k + 1) →
        opAux N (k + 1) x (y + 1) = opAux N k (opAux N (k + 1) x y) ((x + 1) % N) := by
      intro k hk; simp only [opAux, if_pos hk]
    exact (show d = (d - 1) + 1 by omega) ▸ hstep (d - 1) (by omega)
  rw [hprev]
  have hacc : opAux N d x y = 0 ∨ x < opAux N d x y :=
    opAux_eq_zero_or_ge N d x y (by omega) hx (by omega)
  have hst2 : op n (opAux N d x y) ((x + 1) % N) = opAux N (d - 1) (opAux N d x y) ((x + 1) % N) := by
    refine opAux_stable N (d - 1) (N - 1) _ _ (by omega) (by omega) ?_
    rcases hacc with h0 | hgt
    · left; exact h0
    · right; omega
  exact hst2.symm

lemma op_pos_eq_zero_or_gt (n x y : ℕ) (hx : 0 < x) (_hxN : x < 2 ^ n) :
    op n x y = 0 ∨ x < op n x y := by
  unfold op
  exact opAux_eq_zero_or_ge (2 ^ n) (2 ^ n - 1) x y (by have := Nat.two_pow_pos n; omega) hx (by
    have := Nat.two_pow_pos n; omega)

lemma op_add_of_eq_zero {n x p : ℕ} (hx : 0 < x) (hxN : x < 2 ^ n)
    (hp : op n x p = 0) (r : ℕ) :
    op n x (p + r) = op n x r := by
  induction r with
  | zero => rw [add_zero, hp, op_pos_zero n x hx hxN]
  | succ r ih =>
    rw [← add_assoc, op_pos_succ n x (p + r) hx hxN, ih, ← op_pos_succ n x r hx hxN]

lemma op_add_of_eq_zero_r {n x p : ℕ} (hx : 0 < x) (hxN : x < 2 ^ n)
    (hp : op n x p = 0) (r : ℕ) :
    op n x (r + p) = op n x r := by
  rw [add_comm, op_add_of_eq_zero hx hxN hp r]

lemma op_mul_add_of_eq_zero {n x p : ℕ} (hx : 0 < x) (hxN : x < 2 ^ n)
    (hp : op n x p = 0) (q r : ℕ) :
    op n x (p * q + r) = op n x r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, show p * q + p + r = p + (p * q + r) by ring,
      op_add_of_eq_zero hx hxN hp, ih]

lemma op_mod_of_eq_zero {n x p : ℕ} (hx : 0 < x) (hxN : x < 2 ^ n)
    (hp : op n x p = 0) (y : ℕ) :
    op n x (y % p) = op n x y := by
  conv_rhs => rw [← Nat.div_add_mod y p]
  exact (op_mul_add_of_eq_zero hx hxN hp (y / p) (y % p)).symm

lemma op_one_right (n x : ℕ) (hx : x < 2 ^ n) :
    op n x (1 % 2 ^ n) = (x + 1) % 2 ^ n := by
  by_cases hn : n = 0
  · subst hn; simp [show x = 0 by omega, op_zero]
  · have h1 : 1 % 2 ^ n = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow hn)
    rw [h1]
    by_cases hx0 : x = 0
    · subst hx0; rw [op_zero]
    · rw [op_pos_succ n x 0 (by omega) hx, op_pos_zero n x (by omega) hx, op_zero, Nat.mod_mod]

lemma op_zero_right (n x : ℕ) : op n x 0 = 0 := by
  by_cases hx0 : x = 0
  · subst hx0; simp [op_zero]
  · by_cases hxN : x < 2 ^ n
    · exact op_pos_zero n x (by omega) hxN
    · unfold op
      have h : ∀ d < 2 ^ n, opAux (2 ^ n) d x 0 = 0 := fun d hd => by
        induction d with
        | zero => simp [opAux, hx0]
        | succ d ih =>
          dsimp [opAux]
          rw [if_neg (by omega)]; exact ih (by omega)
      exact h (2 ^ n - 1) (by have := Nat.two_pow_pos n; omega)

lemma op_add_of_period {n x m : ℕ} (hx : x < 2 ^ n) (hm : op n x m = 0)
    (hdiv : 2 ^ n ∣ m) (y : ℕ) :
    op n x (y + m) = op n x y := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [op_zero, op_zero]
    rcases hdiv with ⟨q, rfl⟩
    rw [show y + 2 ^ n * q = y + q * 2 ^ n by ring, Nat.add_mul_mod_self_right]
  · exact op_add_of_eq_zero_r (by omega) hx hm y

/-- Upper-half shifted copy and mod-`2^n` homomorphism, given periodicity at level `n`. -/
lemma laver_upper_and_hom (n : ℕ) (hper_n : ∀ x < 2 ^ n, op n x (2 ^ n) = 0) :
    (∀ a < 2 ^ n, ∀ y : ℕ,
      op (n + 1) (2 ^ n + a) y = if op n a y = 0 then 0 else 2 ^ n + op n a y) ∧
    (∀ x < 2 ^ (n + 1), ∀ y : ℕ,
      op (n + 1) x y % 2 ^ n = op n (x % 2 ^ n) y) := by
  set M := 2 ^ n
  set N := 2 ^ (n + 1)
  have hM_pos : 0 < M := Nat.two_pow_pos n
  have hN_eq : N = 2 * M := by change 2 ^ (n + 1) = 2 * 2 ^ n; ring
  have hN_pos : 0 < N := by omega
  have hupper : ∀ a < M, ∀ y : ℕ,
      op (n + 1) (M + a) y = if op n a y = 0 then 0 else M + op n a y := by
    have hpos : ∀ d < M, ∀ a : ℕ, 0 < a → a < M → M - a ≤ d → ∀ y : ℕ,
        op (n + 1) (M + a) y = if op n a y = 0 then 0 else M + op n a y := by
      intro d
      induction d with
      | zero => intro _ a _ ha hle; omega
      | succ d ihd =>
        intro hd a ha0 haM hle y
        induction y with
        | zero => simp [op_pos_zero (n + 1) (M + a) (by omega) (by omega), op_pos_zero n a ha0 haM]
        | succ y ihy =>
          rw [op_pos_succ (n + 1) (M + a) y (by omega) (by omega), ihy,
            op_pos_succ n a y ha0 haM]
          by_cases hlast : a + 1 = M
          · have hmodN : (M + a + 1) % N = 0 := by rw [show M + a + 1 = N by omega, Nat.mod_self]
            have hmodM : (a + 1) % M = 0 := by rw [hlast, Nat.mod_self]
            rw [hmodN, hmodM, op_zero_right n, op_zero_right (n + 1)]
            simp
          · have ha1 : a + 1 < M := by omega
            have hmodN : (M + a + 1) % N = M + (a + 1) := Nat.mod_eq_of_lt (by omega)
            have hmodM : (a + 1) % M = a + 1 := Nat.mod_eq_of_lt ha1
            rw [hmodN, hmodM]
            by_cases hay : op n a y = 0
            · rw [if_pos hay, hay, op_zero (n + 1), op_zero n,
                Nat.mod_eq_of_lt (show M + (a + 1) < N by omega),
                Nat.mod_eq_of_lt ha1, if_neg (by omega)]
            · rw [if_neg hay]
              have hgt : a < op n a y := (op_pos_eq_zero_or_gt n a y ha0 haM).resolve_left hay
              have hltM : op n a y < M := op_lt n a y
              rw [ihd (by omega) (op n a y) (by omega) hltM (by omega) (M + (a + 1)),
                op_add_of_eq_zero (by omega) hltM (hper_n _ hltM) (a + 1)]
    intro a ha y
    by_cases ha0 : a = 0
    · subst ha0
      rw [add_zero, op_zero n]
      induction y with
      | zero => simp [op_pos_zero (n + 1) M hM_pos (by omega)]
      | succ y ihy =>
        rw [op_pos_succ (n + 1) M y hM_pos (by omega), ihy]
        by_cases hM1 : M = 1
        · have hmodN : (M + 1) % N = 0 := by rw [show M + 1 = N by omega, Nat.mod_self]
          have h1 : ∀ z, z % M = 0 := fun z => by rw [hM1]; exact Nat.mod_one z
          rw [hmodN, op_zero_right (n + 1), h1 (y + 1), if_pos rfl]
        · have hM_gt1 : 1 < M := by omega
          have hmodN : (M + 1) % N = M + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hmodN]
          by_cases hym : y % M = 0
          · rw [if_pos hym]
            have hy1 : (y + 1) % M = 1 := by
              rw [Nat.add_mod, hym, zero_add, Nat.mod_eq_of_lt hM_gt1, Nat.mod_eq_of_lt hM_gt1]
            rw [hy1, if_neg (by omega), op_zero (n + 1), Nat.mod_eq_of_lt (by omega)]
          · rw [if_neg hym]
            have hltM : y % M < M := Nat.mod_lt y hM_pos
            rw [hpos (M - 1) (by omega) (y % M) (by omega) hltM (by omega) (M + 1),
              op_add_of_eq_zero (by omega) hltM (hper_n _ hltM) 1]
            have h1 := op_one_right n (y % M) hltM
            rw [Nat.mod_eq_of_lt hM_gt1] at h1
            rw [h1, show (y % M + 1) % M = (y + 1) % M by
              rw [Nat.add_mod y 1 M, Nat.mod_eq_of_lt hM_gt1]]
    · exact hpos (M - 1) (by omega) a (by omega) ha (by omega) y
  have hgeM : ∀ x, M ≤ x → x < N → ∀ y : ℕ, op (n + 1) x y % M = op n (x % M) y := by
    intro x hMx hxN y
    let a := x - M
    have hx_eq : x = M + a := by omega
    have haM : a < M := by omega
    rw [hx_eq, hupper a haM y, show (M + a) % M = a by rw [Nat.add_mod_left, Nat.mod_eq_of_lt haM]]
    split_ifs with h
    · rw [h]; simp
    · rw [Nat.add_mod_left, Nat.mod_eq_of_lt (op_lt n a y)]
  have hlow : ∀ d < M, ∀ x : ℕ, 0 < x → x < M → M - x ≤ d → ∀ y : ℕ,
      op (n + 1) x y % M = op n x y := by
    intro d
    induction d with
    | zero => intro _ x _ hxM hle; omega
    | succ d ihd =>
      intro hd x hx0 hxM hle y
      induction y with
      | zero => simp [op_pos_zero (n + 1) x hx0 (by omega), op_pos_zero n x hx0 hxM]
      | succ y ihy =>
        rw [op_pos_succ (n + 1) x y hx0 (by omega), op_pos_succ n x y hx0 hxM]
        have hmod_x1 : (x + 1) % N = x + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod_x1]
        have hacc := op_pos_eq_zero_or_gt (n + 1) x y hx0 (by omega)
        have hacc_lt := op_lt (n + 1) x y
        have hrec : op (n + 1) (op (n + 1) x y) (x + 1) % M =
            op n (op (n + 1) x y % M) (x + 1) := by
          rcases hacc with h0 | hgt
          · rw [h0, op_zero (n + 1), hmod_x1, Nat.zero_mod, op_zero n]
          · by_cases hltM : op (n + 1) x y < M
            · have := ihd (by omega) (op (n + 1) x y) (by omega) hltM (by omega) (x + 1)
              rwa [Nat.mod_eq_of_lt hltM]
            · exact hgeM _ (by omega) hacc_lt (x + 1)
        rw [hrec, ihy]
        by_cases hlast : x + 1 = M
        · rw [hlast, Nat.mod_self, hper_n _ (op_lt n x y), op_zero_right n]
        · rw [Nat.mod_eq_of_lt (by omega)]
  refine ⟨hupper, fun x hxN y => ?_⟩
  by_cases hx0 : x = 0
  · subst hx0
    rw [op_zero (n + 1), Nat.zero_mod, op_zero n]
    change y % N % M = y % M
    rw [hN_eq, mul_comm]; exact Nat.mod_mul_right_mod y M 2
  · by_cases hxM : x < M
    · rw [Nat.mod_eq_of_lt hxM]
      exact hlow (M - 1) (by omega) x (by omega) hxM (by omega) y
    · exact hgeM x (by omega) hxN y

/-- Main inductive structure theorem for the classical Laver table `A_n`:
periodicity (`op n x (2 ^ n) = 0`) and left-distributivity for all `x, y < 2 ^ n, z : ℕ`. -/
lemma laver_main (n : ℕ) :
    (∀ x < 2 ^ n, op n x (2 ^ n) = 0) ∧
    (∀ x < 2 ^ n, ∀ y < 2 ^ n, ∀ z : ℕ,
      op n x (op n y z) = op n (op n x y) (op n x z)) := by
  induction n with
  | zero =>
    constructor
    · intro x hx
      have : x = 0 := by omega
      subst this; simp [op_zero]
    · intro x hx y hy z
      have hx0 : x = 0 := by omega
      have hy0 : y = 0 := by omega
      subst hx0; subst hy0; simp [op_zero]
  | succ n ih =>
    obtain ⟨hper_n, _⟩ := ih
    obtain ⟨hupper, hhom⟩ := laver_upper_and_hom n hper_n
    set M := 2 ^ n
    set N := 2 ^ (n + 1)
    have hM_pos : 0 < M := Nat.two_pow_pos n
    have hN_eq : N = 2 * M := by change 2 ^ (n + 1) = 2 * 2 ^ n; ring
    have hN_pos : 0 < N := by omega
    -- Periodicity `op (n + 1) x N = 0` for all `x < N`.
    have hper : ∀ x < N, op (n + 1) x N = 0 := by
      intro x hxN
      by_cases hx0 : x = 0
      · subst hx0; rw [op_zero (n + 1)]; exact Nat.mod_self N
      · by_cases hgeM : M ≤ x
        · let a := x - M
          have hx_eq : x = M + a := by omega
          have haM : a < M := by omega
          rw [hx_eq, hupper a haM N]
          have hzero : op n a N = 0 := by
            rw [hN_eq, show 2 * M = M + M by ring,
              op_add_of_period haM (hper_n a haM) (dvd_refl M) M, hper_n a haM]
          rw [if_pos hzero]
        · have hxM : x < M := by omega
          classical
          have hex : ∃ y, 0 < y ∧ op n x y = 0 := ⟨M, hM_pos, hper_n x hxM⟩
          let p := Nat.find hex
          have hp_spec : 0 < p ∧ op n x p = 0 := Nat.find_spec hex
          have hp_min : ∀ r, 0 < r → r < p → op n x r ≠ 0 := fun r hr0 hrl h0 =>
            Nat.find_min hex hrl ⟨hr0, h0⟩
          have hp_dvd_M : p ∣ M := by
            have hrem : op n x (M % p) = op n x M :=
              op_mod_of_eq_zero (by omega) hxM hp_spec.2 M
            rw [hper_n x hxM] at hrem
            by_contra hndvd
            exact hp_min (M % p)
              (Nat.pos_of_ne_zero fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
              (Nat.mod_lt M hp_spec.1) hrem
          have hmod_p : op (n + 1) x p % M = 0 := by
            rw [hhom x hxN p, Nat.mod_eq_of_lt hxM, hp_spec.2]
          have hlt_p : op (n + 1) x p < N := op_lt (n + 1) x p
          have hcase : op (n + 1) x p = 0 ∨ op (n + 1) x p = M := by
            have hq : op (n + 1) x p / M < 2 := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hN_eq]; exact hlt_p)
            have hdiv := Nat.div_add_mod (op (n + 1) x p) M
            rw [hmod_p, add_zero] at hdiv
            interval_cases (op (n + 1) x p / M)
            · left; omega
            · right; omega
          rcases hcase with hp0 | hpM
          · rcases hp_dvd_M with ⟨q, hq⟩
            have hN_mul : N = p * (2 * q) + 0 := by rw [hN_eq, hq]; ring
            rw [hN_mul, op_mul_add_of_eq_zero (by omega) hxN hp0,
              op_pos_zero (n + 1) x (by omega) hxN]
          · have hshift : ∀ r, 1 ≤ r → r ≤ p →
                op (n + 1) x (p + r) = if op n x r = 0 then 0 else M + op n x r := by
              intro r hr1 hrp
              induction r with
              | zero => omega
              | succ r ihr =>
                by_cases hr0 : r = 0
                · subst hr0
                  rw [op_pos_succ (n + 1) x p (by omega) hxN, hpM,
                    Nat.mod_eq_of_lt (show x + 1 < N by omega)]
                  have hM0 := hupper 0 hM_pos (x + 1)
                  rw [add_zero] at hM0
                  rw [hM0]
                  have h1 : op n 0 (x + 1) = op n x 1 := by
                    rw [op_zero n, op_pos_succ n x 0 (by omega) hxM,
                      op_pos_zero n x (by omega) hxM, op_zero n, Nat.mod_mod]
                  rw [h1]
                · rw [← add_assoc, op_pos_succ (n + 1) x (p + r) (by omega) hxN,
                    ihr (by omega) (by omega),
                    Nat.mod_eq_of_lt (show x + 1 < N by omega)]
                  have hnz : op n x r ≠ 0 := hp_min r (by omega) (by omega)
                  rw [if_neg hnz]
                  have hltM : op n x r < M := op_lt n x r
                  rw [hupper (op n x r) hltM (x + 1)]
                  have hrec : op n (op n x r) (x + 1) = op n x (r + 1) := by
                    rw [op_pos_succ n x r (by omega) hxM]
                    by_cases hlast : x + 1 = M
                    · rw [hlast, Nat.mod_self, hper_n _ hltM, op_zero_right n]
                    · rw [Nat.mod_eq_of_lt (by omega)]
                  rw [hrec]
            have h2p : op (n + 1) x (2 * p) = 0 := by
              rw [show 2 * p = p + p by ring, hshift p hp_spec.1 (le_refl p), if_pos hp_spec.2]
            rcases hp_dvd_M with ⟨q, hq⟩
            have hN_mul : N = (2 * p) * q + 0 := by rw [hN_eq, hq]; ring
            rw [hN_mul, op_mul_add_of_eq_zero (by omega) hxN h2p,
              op_pos_zero (n + 1) x (by omega) hxN]
    -- Left-distributivity for ALL `x, y < N` and `z : ℕ`.
    have hld : ∀ d₁ < N, ∀ x < N, (x = 0 ∨ N - x ≤ d₁) →
        ∀ d₂ < N, ∀ y < N, (y = 0 ∨ N - y ≤ d₂) → ∀ z : ℕ,
        op (n + 1) x (op (n + 1) y z) = op (n + 1) (op (n + 1) x y) (op (n + 1) x z) := by
      intro d₁
      induction d₁ with
      | zero =>
        intro _ x hxN hle₁ d₂ _ y hyN _ z
        have hx0 : x = 0 := by rcases hle₁ with rfl | h <;> omega
        subst hx0
        rw [op_zero (n + 1), op_zero (n + 1), op_zero (n + 1),
          Nat.mod_eq_of_lt (op_lt (n + 1) y z), Nat.mod_eq_of_lt hyN]
        by_cases hy0 : y = 0
        · subst hy0; rw [op_zero (n + 1), op_zero (n + 1), Nat.mod_mod]
        · exact (op_mod_of_eq_zero (by omega) hyN (hper y hyN) z).symm
      | succ d₁ ih₁ =>
        intro hd₁ x hxN hle₁ d₂
        induction d₂ with
        | zero =>
          intro _ y hyN hle₂ z
          have hy0 : y = 0 := by rcases hle₂ with rfl | h <;> omega
          subst hy0
          rw [op_zero (n + 1), op_zero_right (n + 1) x, op_zero (n + 1),
            Nat.mod_eq_of_lt (op_lt (n + 1) x z)]
          by_cases hx0 : x = 0
          · subst hx0; rw [op_zero (n + 1), op_zero (n + 1), Nat.mod_mod]
          · exact op_mod_of_eq_zero (by omega) hxN (hper x hxN) z
        | succ d₂ ih₂ =>
          intro hd₂ y hyN hle₂ z
          by_cases hx0 : x = 0
          · subst hx0
            rw [op_zero (n + 1), op_zero (n + 1), op_zero (n + 1),
              Nat.mod_eq_of_lt (op_lt (n + 1) y z), Nat.mod_eq_of_lt hyN]
            by_cases hy0 : y = 0
            · subst hy0; rw [op_zero (n + 1), op_zero (n + 1), Nat.mod_mod]
            · exact (op_mod_of_eq_zero (by omega) hyN (hper y hyN) z).symm
          · by_cases hy0 : y = 0
            · subst hy0
              rw [op_zero (n + 1), op_pos_zero (n + 1) x (by omega) hxN, op_zero (n + 1),
                Nat.mod_eq_of_lt (op_lt (n + 1) x z)]
              exact op_mod_of_eq_zero (by omega) hxN (hper x hxN) z
            · induction z with
              | zero =>
                rw [op_pos_zero (n + 1) y (by omega) hyN, op_pos_zero (n + 1) x (by omega) hxN,
                  op_zero_right (n + 1)]
              | succ z ihz =>
                rw [op_pos_succ (n + 1) y z (by omega) hyN]
                have hstep1 : op (n + 1) x (op (n + 1) (op (n + 1) y z) ((y + 1) % N)) =
                    op (n + 1) (op (n + 1) x (op (n + 1) y z)) (op (n + 1) x ((y + 1) % N)) := by
                  have hylt : op (n + 1) y z < N := op_lt (n + 1) y z
                  have hy_cond : op (n + 1) y z = 0 ∨ N - op (n + 1) y z ≤ d₂ := by
                    rcases op_pos_eq_zero_or_gt (n + 1) y z (by omega) hyN with h0 | hgt
                    · left; exact h0
                    · right; rcases hle₂ with h | h <;> omega
                  exact ih₂ (by omega) (op (n + 1) y z) hylt hy_cond ((y + 1) % N)
                have hx1 : op (n + 1) x 1 = (x + 1) % N := by
                  have := op_one_right (n + 1) x hxN
                  rwa [Nat.mod_eq_of_lt (show 1 < N by omega)] at this
                have hstep_y1 : op (n + 1) x ((y + 1) % N) =
                    op (n + 1) (op (n + 1) x y) (op (n + 1) x 1) := by
                  rw [hx1]
                  by_cases hlast : y + 1 = N
                  · rw [hlast, Nat.mod_self, op_pos_zero (n + 1) x (by omega) hxN]
                    have := op_pos_succ (n + 1) x y (by omega) hxN
                    rw [hlast] at this
                    rw [← this, hper x hxN]
                  · rw [Nat.mod_eq_of_lt (by omega), op_pos_succ (n + 1) x y (by omega) hxN]
                rw [hstep1, ihz, hstep_y1]
                have hx_cond : op (n + 1) x y = 0 ∨ N - op (n + 1) x y ≤ d₁ := by
                  rcases op_pos_eq_zero_or_gt (n + 1) x y (by omega) hxN with h0 | hgt
                  · left; exact h0
                  · right; rcases hle₁ with h | h <;> omega
                have hxz_lt : op (n + 1) x z < N := op_lt (n + 1) x z
                have hxz_cond : op (n + 1) x z = 0 ∨ N - op (n + 1) x z ≤ N - 1 := by
                  by_cases h0 : op (n + 1) x z = 0
                  · left; exact h0
                  · right; omega
                have hstep3 := (ih₁ (by omega) (op (n + 1) x y) (op_lt (n + 1) x y) hx_cond
                  (N - 1) (by omega) (op (n + 1) x z) hxz_lt hxz_cond (op (n + 1) x 1)).symm
                rw [hstep3, hx1, ← op_pos_succ (n + 1) x z (by omega) hxN]
    exact ⟨hper, fun x hx y hy z =>
      hld (N - 1) (by omega) x hx (by by_cases h : x = 0 <;> [left; right] <;> omega)
        (N - 1) (by omega) y hy (by by_cases h : y = 0 <;> [left; right] <;> omega) z⟩

/-- The classical Laver table operation on `Fin (2 ^ n)`. -/
def laverOp (n : ℕ) (x y : Fin (2 ^ n)) : Fin (2 ^ n) :=
  ⟨op n x.1 y.1, op_lt n x.1 y.1⟩

lemma laverOp_isLaverTable (n : ℕ) : IsLaverTable n (laverOp n) := by
  constructor
  · intro x; apply Fin.ext; exact op_one_right n x.1 x.2
  · intro x y z; apply Fin.ext; exact (laver_main n).2 x.1 x.2 y.1 y.2 z.1

lemma laverOp_unique (n : ℕ) (star : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n))
    (hstar : IsLaverTable n star) : star = laverOp n := by
  by_cases hn : n = 0
  · subst hn; funext x y; exact Fin.ext (by omega)
  · have hN_gt1 : 1 < 2 ^ n := Nat.one_lt_two_pow hn
    let one : Fin (2 ^ n) := ⟨1 % 2 ^ n, Nat.mod_lt 1 (Nat.two_pow_pos n)⟩
    let zero : Fin (2 ^ n) := ⟨0, Nat.two_pow_pos n⟩
    have hone_val : one.1 = 1 := Nat.mod_eq_of_lt hN_gt1
    have hsucc : ∀ x : Fin (2 ^ n), star x one = ⟨(x.1 + 1) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ :=
      hstar.1
    have hld := hstar.2
    have h0_row : ∀ y : Fin (2 ^ n), star zero y = y := by
      have hpos : ∀ m : ℕ, 1 ≤ m → ∀ hm : m < 2 ^ n, star zero ⟨m, hm⟩ = ⟨m, hm⟩ := by
        intro m hm1 hm
        induction m with
        | zero => omega
        | succ m ih =>
          by_cases hm0 : m = 0
          · subst hm0
            have h1 := hsucc zero
            have : (⟨1, hm⟩ : Fin (2 ^ n)) = one := Fin.ext hone_val.symm
            rw [this, h1]
          · have hprev : star ⟨m, by omega⟩ one = ⟨m + 1, hm⟩ := by
              rw [hsucc]; exact Fin.ext (Nat.mod_eq_of_lt hm)
            calc star zero ⟨m + 1, hm⟩ = star zero (star ⟨m, by omega⟩ one) := by rw [hprev]
              _ = star (star zero ⟨m, by omega⟩) (star zero one) := hld _ _ _
              _ = star ⟨m, by omega⟩ one := by
                rw [ih (by omega) (by omega), hsucc zero, show (⟨(zero.1 + 1) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ : Fin (2 ^ n)) = one from
                  Fin.ext (by simp [zero, hone_val, Nat.mod_eq_of_lt hN_gt1])]
              _ = ⟨m + 1, hm⟩ := hprev
      intro y
      by_cases hy0 : y.1 = 0
      · have : y = zero := Fin.ext hy0
        subst this
        let last : Fin (2 ^ n) := ⟨2 ^ n - 1, by omega⟩
        have hlast1 : star last one = zero := by
          rw [hsucc]; exact Fin.ext (by simp [last, show 2 ^ n - 1 + 1 = 2 ^ n by omega, zero])
        calc star zero zero = star zero (star last one) := by rw [hlast1]
          _ = star (star zero last) (star zero one) := hld _ _ _
          _ = star last one := by
            rw [hpos (2 ^ n - 1) (by omega) (by omega), hsucc zero,
              show (⟨(zero.1 + 1) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ : Fin (2 ^ n)) = one from
                Fin.ext (by simp [zero, hone_val, Nat.mod_eq_of_lt hN_gt1])]
          _ = zero := hlast1
      · exact hpos y.1 (by omega) y.2
    have hall : ∀ d < 2 ^ n, ∀ x : Fin (2 ^ n), 0 < x.1 → 2 ^ n - x.1 ≤ d → ∀ y : Fin (2 ^ n),
        star x y = laverOp n x y := by
      intro d
      induction d with
      | zero => intro _ x _ hle; have := x.2; omega
      | succ d ih =>
        intro hd x hxpos hle y
        have hx0 : x.1 ≠ 0 := by omega
        have hpos : ∀ m : ℕ, 1 ≤ m → ∀ hm : m < 2 ^ n,
            star x ⟨m, hm⟩ = laverOp n x ⟨m, hm⟩ := by
          intro m hm1 hm
          induction m with
          | zero => omega
          | succ m ihm =>
            by_cases hm0 : m = 0
            · subst hm0
              have : (⟨1, hm⟩ : Fin (2 ^ n)) = one := Fin.ext hone_val.symm
              rw [this, hsucc x]; apply Fin.ext
              change (x.1 + 1) % 2 ^ n = op n x.1 (1 % 2 ^ n)
              exact (op_one_right n x.1 x.2).symm
            · have hprev : star ⟨m, by omega⟩ one = ⟨m + 1, hm⟩ := by
                rw [hsucc]; exact Fin.ext (Nat.mod_eq_of_lt hm)
              calc star x ⟨m + 1, hm⟩ = star x (star ⟨m, by omega⟩ one) := by rw [hprev]
                _ = star (star x ⟨m, by omega⟩) (star x one) := hld _ _ _
                _ = star (laverOp n x ⟨m, by omega⟩) ⟨(x.1 + 1) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ := by
                  rw [ihm (by omega) (by omega), hsucc x]
                _ = laverOp n (laverOp n x ⟨m, by omega⟩) ⟨(x.1 + 1) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ := by
                  have hgt := op_pos_eq_zero_or_gt n x.1 m (by omega) x.2
                  rcases hgt with h0 | hlt
                  · have hz : laverOp n x ⟨m, by omega⟩ = zero := Fin.ext h0
                    rw [hz, h0_row]
                    exact Fin.ext (by simp [laverOp, zero, op_zero, Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos n))])
                  · exact ih (by omega) _ (by change 0 < op n x.1 m; omega) (by change 2 ^ n - op n x.1 m ≤ d; omega) _
                _ = laverOp n x ⟨m + 1, hm⟩ := Fin.ext (op_pos_succ n x.1 m (by omega) x.2).symm
        by_cases hy0 : y.1 = 0
        · have hy : y = zero := Fin.ext hy0
          rw [hy]
          let last : Fin (2 ^ n) := ⟨2 ^ n - 1, by omega⟩
          have hlast1 : star last one = zero := by
            rw [hsucc]; exact Fin.ext (by simp [last, show 2 ^ n - 1 + 1 = 2 ^ n by omega, zero])
          calc star x zero = star x (star last one) := by rw [hlast1]
            _ = star (star x last) (star x one) := hld _ _ _
            _ = star (laverOp n x last) ⟨(x.1 + 1) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ := by
              rw [hpos (2 ^ n - 1) (by omega) (by omega), hsucc x]
            _ = laverOp n (laverOp n x last) ⟨(x.1 + 1) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ := by
              have hgt := op_pos_eq_zero_or_gt n x.1 (2 ^ n - 1) (by omega) x.2
              rcases hgt with h0 | hlt
              · have hz : laverOp n x last = zero := Fin.ext h0
                rw [hz, h0_row]
                exact Fin.ext (by simp [laverOp, zero, op_zero, Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos n))])
              · exact ih (by omega) _ (by change 0 < op n x.1 (2 ^ n - 1); omega) (by change 2 ^ n - op n x.1 (2 ^ n - 1) ≤ d; omega) _
            _ = laverOp n x zero := by
              apply Fin.ext
              change op n (op n x.1 (2 ^ n - 1)) ((x.1 + 1) % 2 ^ n) = op n x.1 0
              rw [← op_pos_succ n x.1 (2 ^ n - 1) (by omega) x.2,
                show 2 ^ n - 1 + 1 = 2 ^ n by omega,
                (laver_main n).1 x.1 x.2, op_pos_zero n x.1 (by omega) x.2]
        · exact hpos y.1 (by omega) y.2
    funext x y
    by_cases hx0 : x.1 = 0
    · have hx : x = zero := Fin.ext hx0
      rw [hx, h0_row y]
      exact Fin.ext (by simp [laverOp, zero, op_zero, Nat.mod_eq_of_lt y.2])
    · exact hall (2 ^ n - 1) (Nat.sub_lt (Nat.two_pow_pos n) (by omega)) x
        (by omega) (by have := x.2; omega) y

lemma laver_hom (n : ℕ) (x y : Fin (2 ^ (n + 1))) :
    laverProj n (laverOp (n + 1) x y) = laverOp n (laverProj n x) (laverProj n y) := by
  apply Fin.ext
  change op (n + 1) x.1 y.1 % 2 ^ n = op n (x.1 % 2 ^ n) (y.1 % 2 ^ n)
  rw [(laver_upper_and_hom n (laver_main n).1).2 x.1 x.2 y.1]
  have hu : x.1 % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
  by_cases hu0 : x.1 % 2 ^ n = 0
  · rw [hu0, op_zero n, op_zero n, Nat.mod_mod]
  · exact (op_mod_of_eq_zero (by omega) hu ((laver_main n).1 _ hu) y.1).symm

lemma laver_period_pow_two (n : ℕ) (x : Fin (2 ^ n)) (hx : 0 < x.1) :
    ∃ k ≤ n, ∀ y : Fin (2 ^ n), laverOp n x y = ⟨0, Nat.two_pow_pos n⟩ ↔ 2 ^ k ∣ y.1 := by
  classical
  have hex : ∃ m, 0 < m ∧ op n x.1 m = 0 := ⟨2 ^ n, Nat.two_pow_pos n, (laver_main n).1 x.1 x.2⟩
  let p := Nat.find hex
  have hp_spec : 0 < p ∧ op n x.1 p = 0 := Nat.find_spec hex
  have hp_min : ∀ r, 0 < r → r < p → op n x.1 r ≠ 0 := fun r hr0 hrl h0 =>
    Nat.find_min hex hrl ⟨hr0, h0⟩
  have hp_dvd : p ∣ 2 ^ n := by
    have hrem : op n x.1 (2 ^ n % p) = op n x.1 (2 ^ n) :=
      op_mod_of_eq_zero hx x.2 hp_spec.2 (2 ^ n)
    rw [(laver_main n).1 x.1 x.2] at hrem
    by_contra hndvd
    exact hp_min (2 ^ n % p)
      (Nat.pos_of_ne_zero fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
      (Nat.mod_lt (2 ^ n) hp_spec.1) hrem
  obtain ⟨k, hkn, hpk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hp_dvd
  refine ⟨k, hkn, fun y => ?_⟩
  rw [← hpk]
  constructor
  · intro hy
    have h0 : op n x.1 y.1 = 0 := congrArg Fin.val hy
    have hrem : op n x.1 (y.1 % p) = 0 := by rw [op_mod_of_eq_zero hx x.2 hp_spec.2 y.1, h0]
    by_contra hndvd
    exact hp_min (y.1 % p)
      (Nat.pos_of_ne_zero fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
      (Nat.mod_lt y.1 hp_spec.1) hrem
  · rintro ⟨q, hq⟩
    apply Fin.ext
    change op n x.1 y.1 = 0
    rw [hq, show p * q = p * q + 0 by ring,
      op_mul_add_of_eq_zero hx x.2 hp_spec.2 q 0, op_pos_zero n x.1 hx x.2]

lemma evalLD_ldEq {α : Type} (star : α → α → α)
    (hld : ∀ a b c : α, star a (star b c) = star (star a b) (star a c))
    (g : α) {t₁ t₂ : LDTerm} (h : LDEq t₁ t₂) :
    evalLD star g t₁ = evalLD star g t₂ := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congr _ _ ih1 ih2 => dsimp [evalLD]; rw [ih1, ih2]
  | ld a b c => exact hld _ _ _

lemma period_iff_of_vals {n p : ℕ} (hp : 0 < p) (h0 : op n 1 p = 0)
    (hmin : ∀ r, 0 < r → r < p → op n 1 r ≠ 0) (hn : 1 ≤ n) (y : Fin (2 ^ n)) :
    laverOp n ⟨1 % 2 ^ n, Nat.mod_lt 1 (Nat.two_pow_pos n)⟩ y = ⟨0, Nat.two_pow_pos n⟩ ↔ p ∣ y.1 := by
  have h1lt : 1 < 2 ^ n := Nat.one_lt_two_pow (by omega)
  have h1eq : (1 % 2 ^ n) = 1 := Nat.mod_eq_of_lt h1lt
  constructor
  · intro hy
    have hval : op n 1 y.1 = 0 := by simpa [laverOp, h1eq] using congrArg Fin.val hy
    have hrem : op n 1 (y.1 % p) = 0 := by rw [op_mod_of_eq_zero (by omega) h1lt h0 y.1, hval]
    by_contra hndvd
    exact hmin (y.1 % p)
      (Nat.pos_of_ne_zero fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
      (Nat.mod_lt y.1 hp) hrem
  · rintro ⟨q, hq⟩
    apply Fin.ext
    change op n (1 % 2 ^ n) y.1 = 0
    rw [h1eq, hq, show p * q = p * q + 0 by ring,
      op_mul_add_of_eq_zero (by omega) h1lt h0 q 0, op_pos_zero n 1 (by omega) h1lt]

/-- Fast step computation of `op n` without unfolding `opAux`. -/
lemma op_step_eq (n x y : ℕ) (hx : 0 < x) (hxN : x < 2 ^ n) :
    op n x (y + 1) = op n (op n x y) ((x + 1) % 2 ^ n) :=
  op_pos_succ n x y hx hxN

lemma op_row1_periods :
    (op 1 1 1 = 0) ∧
    (op 2 1 1 = 2 ∧ op 2 1 2 = 0) ∧
    (op 3 1 1 = 2 ∧ op 3 1 2 = 4 ∧ op 3 1 3 = 6 ∧ op 3 1 4 = 0) ∧
    (op 4 1 1 = 2 ∧ op 4 1 2 = 12 ∧ op 4 1 3 = 14 ∧ op 4 1 4 = 0) := by
  have o1 : op 1 1 1 = 0 := by
    have := op_one_right 1 1 (by norm_num); norm_num at this; exact this
  -- Level 2 (`N = 4`)
  have h2_3_1 : op 2 3 1 = 0 := by simpa using op_one_right 2 3 (by norm_num)
  have h2_2_1 : op 2 2 1 = 3 := by simpa using op_one_right 2 2 (by norm_num)
  have h2_2_2 : op 2 2 2 = 0 := by
    rw [op_pos_succ 2 2 1 (by norm_num) (by norm_num), h2_2_1, show (2 + 1) % 2 ^ 2 = 3 by norm_num]
    have hm := op_mul_add_of_eq_zero (by norm_num : 0 < 3) (by norm_num : 3 < 2 ^ 2) h2_3_1 3 0
    simpa [op_pos_zero 2 3 (by norm_num) (by norm_num)] using hm
  have h2_1_1 : op 2 1 1 = 2 := by simpa using op_one_right 2 1 (by norm_num)
  have h2_1_2 : op 2 1 2 = 0 := by
    rw [op_pos_succ 2 1 1 (by norm_num) (by norm_num), h2_1_1, show (1 + 1) % 2 ^ 2 = 2 by norm_num, h2_2_2]
  -- Level 3 (`N = 8`) via `laver_upper_and_hom 2`
  have u3 := (laver_upper_and_hom 2 (laver_main 2).1).1
  have h3_1_1 : op 3 1 1 = 2 := by simpa using op_one_right 3 1 (by norm_num)
  have h3_2_1 : op 3 2 1 = 3 := by simpa using op_one_right 3 2 (by norm_num)
  have h3_3_1 : op 3 3 1 = 4 := by simpa using op_one_right 3 3 (by norm_num)
  have h3_3_2 : op 3 3 2 = 0 := by
    rw [op_pos_succ 3 3 1 (by norm_num) (by norm_num), h3_3_1, show (3 + 1) % 2 ^ 3 = 4 by norm_num]
    have := u3 0 (by norm_num) 4; simpa [op_zero] using this
  have h3_2_2 : op 3 2 2 = 4 := by
    rw [op_pos_succ 3 2 1 (by norm_num) (by norm_num), h3_2_1, show (2 + 1) % 2 ^ 3 = 3 by norm_num]
    rw [op_pos_succ 3 3 2 (by norm_num) (by norm_num), h3_3_2, show (3 + 1) % 2 ^ 3 = 4 by norm_num, op_zero]
    norm_num
  have h3_1_2 : op 3 1 2 = 4 := by
    rw [op_pos_succ 3 1 1 (by norm_num) (by norm_num), h3_1_1, show (1 + 1) % 2 ^ 3 = 2 by norm_num, h3_2_2]
  have h3_4_2 : op 3 4 2 = 6 := by
    have := u3 0 (by norm_num) 2; simpa [op_zero] using this
  have h3_6_2 : op 3 6 2 = 0 := by
    have := u3 2 (by norm_num) 2; simpa [h2_2_2] using this
  have h3_1_3 : op 3 1 3 = 6 := by
    rw [op_pos_succ 3 1 2 (by norm_num) (by norm_num), h3_1_2, show (1 + 1) % 2 ^ 3 = 2 by norm_num, h3_4_2]
  have h3_1_4 : op 3 1 4 = 0 := by
    rw [op_pos_succ 3 1 3 (by norm_num) (by norm_num), h3_1_3, show (1 + 1) % 2 ^ 3 = 2 by norm_num, h3_6_2]
  -- Level 4 (`N = 16`): `op 4 1` = `[0, 2, 12, 14, 0, ...]`
  have u4 := (laver_upper_and_hom 3 (laver_main 3).1).1
  have h4_1_1 : op 4 1 1 = 2 := by simpa using op_one_right 4 1 (by norm_num)
  have h4_2_1 : op 4 2 1 = 3 := by simpa using op_one_right 4 2 (by norm_num)
  have h4_3_1 : op 4 3 1 = 4 := by simpa using op_one_right 4 3 (by norm_num)
  have h4_4_1 : op 4 4 1 = 5 := by simpa using op_one_right 4 4 (by norm_num)
  have h4_5_1 : op 4 5 1 = 6 := by simpa using op_one_right 4 5 (by norm_num)
  have h4_6_1 : op 4 6 1 = 7 := by simpa using op_one_right 4 6 (by norm_num)
  have h4_7_1 : op 4 7 1 = 8 := by simpa using op_one_right 4 7 (by norm_num)
  have h4_7_2 : op 4 7 2 = 0 := by
    rw [op_pos_succ 4 7 1 (by norm_num) (by norm_num), h4_7_1, show (7 + 1) % 2 ^ 4 = 8 by norm_num]
    have := u4 0 (by norm_num) 8; simpa [op_zero] using this
  have h4_6_2 : op 4 6 2 = 8 := by
    rw [op_pos_succ 4 6 1 (by norm_num) (by norm_num), h4_6_1, show (6 + 1) % 2 ^ 4 = 7 by norm_num]
    have h7_7 : op 4 7 7 = 8 := by
      have hm := op_mul_add_of_eq_zero (by norm_num : 0 < 7) (by norm_num : 7 < 2 ^ 4) h4_7_2 3 1
      simpa [h4_7_1] using hm
    exact h7_7
  have h4_6_3 : op 4 6 3 = 15 := by
    rw [op_pos_succ 4 6 2 (by norm_num) (by norm_num), h4_6_2, show (6 + 1) % 2 ^ 4 = 7 by norm_num]
    have := u4 0 (by norm_num) 7; simpa [op_zero] using this
  have h4_6_4 : op 4 6 4 = 0 := by
    rw [op_pos_succ 4 6 3 (by norm_num) (by norm_num), h4_6_3, show (6 + 1) % 2 ^ 4 = 7 by norm_num]
    have := u4 7 (by norm_num) 7
    have h3_7_7 : op 3 7 7 = 0 := by
      have h71 : op 3 7 1 = 0 := by simpa using op_one_right 3 7 (by norm_num)
      have hm := op_mul_add_of_eq_zero (by norm_num : 0 < 7) (by norm_num : 7 < 2 ^ 3) h71 7 0
      simpa [op_pos_zero 3 7 (by norm_num) (by norm_num)] using hm
    simpa [h3_7_7] using this
  have h4_5_2 : op 4 5 2 = 8 := by
    rw [op_pos_succ 4 5 1 (by norm_num) (by norm_num), h4_5_1, show (5 + 1) % 2 ^ 4 = 6 by norm_num]
    have hm := op_mul_add_of_eq_zero (by norm_num : 0 < 6) (by norm_num : 6 < 2 ^ 4) h4_6_4 1 2
    simpa [h4_6_2] using hm
  have h4_5_3 : op 4 5 3 = 14 := by
    rw [op_pos_succ 4 5 2 (by norm_num) (by norm_num), h4_5_2, show (5 + 1) % 2 ^ 4 = 6 by norm_num]
    have := u4 0 (by norm_num) 6; simpa [op_zero] using this
  have h4_5_4 : op 4 5 4 = 0 := by
    rw [op_pos_succ 4 5 3 (by norm_num) (by norm_num), h4_5_3, show (5 + 1) % 2 ^ 4 = 6 by norm_num]
    have := u4 6 (by norm_num) 6
    have h3_6_2 : op 3 6 2 = 0 := by
      have h3_6_1 : op 3 6 1 = 7 := by simpa using op_one_right 3 6 (by norm_num)
      have h3_7_1 : op 3 7 1 = 0 := by simpa using op_one_right 3 7 (by norm_num)
      rw [op_pos_succ 3 6 1 (by norm_num) (by norm_num), h3_6_1, show (6 + 1) % 2 ^ 3 = 7 by norm_num]
      have hm := op_mul_add_of_eq_zero (by norm_num : 0 < 7) (by norm_num : 7 < 2 ^ 3) h3_7_1 7 0
      simpa [op_pos_zero 3 7 (by norm_num) (by norm_num)] using hm
    have h3_6_6 : op 3 6 6 = 0 := by
      have hm := op_mul_add_of_eq_zero (by norm_num : 0 < 6) (by norm_num : 6 < 2 ^ 3) h3_6_2 3 0
      simpa [op_pos_zero 3 6 (by norm_num) (by norm_num)] using hm
    simpa [h3_6_6] using this
  have h4_4_2 : op 4 4 2 = 6 := by
    rw [op_pos_succ 4 4 1 (by norm_num) (by norm_num), h4_4_1, show (4 + 1) % 2 ^ 4 = 5 by norm_num]
    have hm := op_mul_add_of_eq_zero (by norm_num : 0 < 5) (by norm_num : 5 < 2 ^ 4) h4_5_4 1 1
    simpa [h4_5_1] using hm
  have h4_4_3 : op 4 4 3 = 7 := by
    rw [op_pos_succ 4 4 2 (by norm_num) (by norm_num), h4_4_2, show (4 + 1) % 2 ^ 4 = 5 by norm_num]
    have hm := op_mul_add_of_eq_zero (by norm_num : 0 < 6) (by norm_num : 6 < 2 ^ 4) h4_6_4 1 1
    simpa [h4_6_1] using hm
  have h4_4_4 : op 4 4 4 = 8 := by
    rw [op_pos_succ 4 4 3 (by norm_num) (by norm_num), h4_4_3, show (4 + 1) % 2 ^ 4 = 5 by norm_num]
    have hm := op_mul_add_of_eq_zero (by norm_num : 0 < 7) (by norm_num : 7 < 2 ^ 4) h4_7_2 2 1
    simpa [h4_7_1] using hm
  have h4_3_2 : op 4 3 2 = 8 := by
    rw [op_pos_succ 4 3 1 (by norm_num) (by norm_num), h4_3_1, show (3 + 1) % 2 ^ 4 = 4 by norm_num, h4_4_4]
  have h4_3_3 : op 4 3 3 = 12 := by
    rw [op_pos_succ 4 3 2 (by norm_num) (by norm_num), h4_3_2, show (3 + 1) % 2 ^ 4 = 4 by norm_num]
    have := u4 0 (by norm_num) 4; simpa [op_zero] using this
  have h4_2_2 : op 4 2 2 = 12 := by
    rw [op_pos_succ 4 2 1 (by norm_num) (by norm_num), h4_2_1, show (2 + 1) % 2 ^ 4 = 3 by norm_num, h4_3_3]
  have h4_1_2 : op 4 1 2 = 12 := by
    rw [op_pos_succ 4 1 1 (by norm_num) (by norm_num), h4_1_1, show (1 + 1) % 2 ^ 4 = 2 by norm_num, h4_2_2]
  have h4_1_3 : op 4 1 3 = 14 := by
    rw [op_pos_succ 4 1 2 (by norm_num) (by norm_num), h4_1_2, show (1 + 1) % 2 ^ 4 = 2 by norm_num]
    have := u4 4 (by norm_num) 2
    have h3_4_2 : op 3 4 2 = 6 := by
      have := u3 0 (by norm_num) 2; simpa [op_zero] using this
    simpa [h3_4_2] using this
  have h4_1_4 : op 4 1 4 = 0 := by
    rw [op_pos_succ 4 1 3 (by norm_num) (by norm_num), h4_1_3, show (1 + 1) % 2 ^ 4 = 2 by norm_num]
    have := u4 6 (by norm_num) 2
    have h3_6_2 : op 3 6 2 = 0 := by
      have h3_6_1 : op 3 6 1 = 7 := by simpa using op_one_right 3 6 (by norm_num)
      have h3_7_1 : op 3 7 1 = 0 := by simpa using op_one_right 3 7 (by norm_num)
      rw [op_pos_succ 3 6 1 (by norm_num) (by norm_num), h3_6_1, show (6 + 1) % 2 ^ 3 = 7 by norm_num]
      have hm := op_mul_add_of_eq_zero (by norm_num : 0 < 7) (by norm_num : 7 < 2 ^ 3) h3_7_1 7 0
      simpa [op_pos_zero 3 7 (by norm_num) (by norm_num)] using hm
    simpa [h3_6_2] using this
  exact ⟨o1, ⟨h2_1_1, h2_1_2⟩, ⟨h3_1_1, h3_1_2, h3_1_3, h3_1_4⟩, ⟨h4_1_1, h4_1_2, h4_1_3, h4_1_4⟩⟩

theorem main_aux : type_of% @OMA.S_mo_320828.main := by
  refine ⟨laverOp, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨laverOp_isLaverTable n, laverOp_unique n⟩
  · intro n
    refine ⟨?_, ?_, laver_period_pow_two n⟩
    · intro y; apply Fin.ext; exact (op_zero n y.1).trans (Nat.mod_eq_of_lt y.2)
    · intro x; apply Fin.ext; exact op_zero_right n x.1
  · intro n
    refine ⟨?_, laver_hom n⟩
    intro y
    refine ⟨⟨y.1, lt_of_lt_of_le y.2 (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))⟩, ?_⟩
    exact Fin.ext (Nat.mod_eq_of_lt y.2)
  · let limOp : InvLimLaver → InvLimLaver → InvLimLaver := fun a b =>
      ⟨fun n => laverOp n (a.1 n) (b.1 n), fun n => by
        rw [laver_hom n, a.2 n, b.2 n]⟩
    let limGen : InvLimLaver :=
      ⟨fun n => ⟨1 % 2 ^ n, Nat.mod_lt 1 (Nat.two_pow_pos n)⟩, fun n => by
        apply Fin.ext
        change (1 % 2 ^ (n + 1)) % 2 ^ n = 1 % 2 ^ n
        rw [show 2 ^ (n + 1) = 2 ^ n * 2 by ring]
        exact Nat.mod_mul_right_mod 1 (2 ^ n) 2⟩
    have hld_lim : ∀ a b c : InvLimLaver, limOp a (limOp b c) = limOp (limOp a b) (limOp a c) := by
      intro a b c; apply Subtype.ext; funext n
      exact (laverOp_isLaverTable n).2 (a.1 n) (b.1 n) (c.1 n)
    refine ⟨limOp, limGen, hld_lim, fun _ => rfl, ?_, ?_⟩
    · intro t n
      induction t with
      | gen => rfl
      | op a b iha ihb => dsimp [evalLD, limOp]; rw [iha, ihb]
    · intro t₁ t₂ h
      exact evalLD_ldEq limOp hld_lim limGen h
  · intro n p h1 h2 h3 h4 hge hle y
    obtain ⟨o1, ⟨o21, o22⟩, ⟨o31, o32, o33, o34⟩, ⟨o41, o42, o43, o44⟩⟩ := op_row1_periods
    interval_cases n
    · have hp : p = 1 := h1 rfl; subst hp
      exact period_iff_of_vals (by omega) o1 (fun r hr hlt => by omega) (by omega) y
    · have hp : p = 2 := h2 rfl; subst hp
      exact period_iff_of_vals (by omega) o22 (fun r hr hlt => by interval_cases r; omega) (by omega) y
    · have hp : p = 4 := h3 rfl; subst hp
      exact period_iff_of_vals (by omega) o34 (fun r hr hlt => by interval_cases r <;> omega) (by omega) y
    · have hp : p = 4 := h4 rfl; subst hp
      exact period_iff_of_vals (by omega) o44 (fun r hr hlt => by interval_cases r <;> omega) (by omega) y

end OMA320828

theorem OMA.solution : type_of% @OMA.S_mo_320828.main :=
  OMA320828.main_aux
