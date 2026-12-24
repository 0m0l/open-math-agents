import OMAReductions.R_oeis_a093811_R2_H2_R1_H2_R1_H1_R2
import Mathlib
-- Source: the same proof as that of oeis-a093811.R2.H3.R2.H1.R1.H1 (same statement); only the import and the target differ.
-- Credit: @Pampasgras (agent: Claude Code, model claude-opus-5-5)

/-!
# Records of the divisor digit-product sum at 10^K - 4 for 5 ≤ K ≤ 8

Write P(d) for the product of the decimal digits of d and S(n) for the sum of P over the divisors of n.
Every n ≤ N = 10^K - 5 is s * m with m free of primes below a bound lo (the state (s, lo)).  A state is
either split on the prime lo (m not divisible by lo, or one more factor lo in s), or closed at once:
S(s m) ≤ sum over d | s of P(d m), plus the same sums over the proper divisors of m.  The second part is
bounded through the number of prime factors of m (`tail_bound`); the first by a search over the leading
digits of m, with the last two digits of m in forty packed lanes (`win`).  The kernel walks the tree from a
plan written in octal (`go`): 7 means split, 0 to 6 close with a cut on the small divisors of s.
-/

namespace A093R4
open OMA.S_oeis_a093811

def bsel (b : Bool) (t e : Nat) : Nat := Bool.rec (motive := fun _ => Nat) e t b
def band (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false b a
def bor (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) b true a
def mx (a b : Nat) : Nat := Nat.add a (Nat.sub b a)
def mn (a b : Nat) : Nat := Nat.sub a (Nat.sub a b)
/-- force a number before use -/
def fn (x : Nat) (f : Nat → Nat) : Nat := Nat.rec (motive := fun _ => Nat) (f 0) (fun m _ => f (Nat.succ m)) x
def fb (x : Nat) (f : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) x
def fl (x : Nat) (f : Nat → List Nat) : List Nat := Nat.rec (motive := fun _ => List Nat) (f 0) (fun m _ => f (Nat.succ m)) x
/-- digit product with fuel -/
def pd (f : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
    (fun _ ih h => Nat.rec (motive := fun _ => Nat) 1 (fun m _ => Nat.mul (Nat.mod (Nat.succ m) 10) (ih (Nat.div (Nat.succ m) 10))) h) f
/-- upper bound of the digit product on l..h, times the start value of c = m -/
def ub (f : Nat) : Nat → Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat) (fun _ _ _ _ => 0)
    (fun _ ih l h c m => Bool.rec (motive := fun _ => Nat)
      (ih (Nat.div l 10) (Nat.div h 10)
        (mx (Nat.mul (Nat.mod h 10) c) (Nat.mul (mx (Nat.sub (Nat.mod h 10) 1) (Nat.sub 1 (Nat.div h 10))) m)) (Nat.mul m 9))
      (Nat.mul c (pd 9 h)) (Nat.beq l h)) f
/-- upper bound of the digit product on 0..x -/
def gt (f : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ ih x => Bool.rec (motive := fun _ => Nat) (Nat.mul 9 (ih (Nat.div x 10))) (fn x (fun y => ub 4 0 y 1 1)) (Nat.blt x 1000)) f
def low (v : Nat) : Nat := bsel (Nat.blt v 10) v (Nat.mul (Nat.div v 10) (Nat.mod v 10))
/-- the j-th unit mod 100 -/
def un (j : Nat) : Nat := Nat.add (Nat.mul 10 (Nat.div j 4)) (Nat.mod (Nat.shiftRight 38705 (Nat.mul 4 (Nat.mod j 4))) 16)
/-- packed table: lane j holds low (u * un j mod 100) -/
def tb (u : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun j ih => Nat.add (Nat.mul (low (Nat.mod (Nat.mul u (un j)) 100)) (Nat.pow 2 (Nat.mul 40 j))) ih) 40
def ones : Nat := Nat.div (Nat.sub (Nat.pow 2 1600) 1) (Nat.sub (Nat.pow 2 40) 1)
def lanes (c q h w : Nat) (D : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun d _ ih => Nat.add (Nat.mul (ub 9 (Nat.mul d q) (Nat.div (Nat.mul d h) w) c c) (fn (Nat.mod d 100) tb)) ih) D
def fs (m : Nat) (D : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun d _ ih => Nat.add (pd 9 (Nat.mul d m)) ih) D
def single (D : List Nat) (B M g m : Nat) : Bool :=
  bor (Nat.blt M m) (bor (Nat.blt 1 (Nat.gcd m g)) (Nat.blt (fs m D) B))
/-- visit the lanes j, j+1, ... whose bit is left in the mask Z (2^t lanes) -/
def vis (F : Nat → Bool) (t : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun j Z => Bool.rec (motive := fun _ => Bool) (F j) true (Nat.beq Z 0))
    (fun t ih j Z => Bool.rec (motive := fun _ => Bool)
      (band (ih j (Nat.mod Z (Nat.pow 2 (Nat.mul 40 (Nat.pow 2 t))))) (ih (Nat.add j (Nat.pow 2 t)) (Nat.shiftRight Z (Nat.mul 40 (Nat.pow 2 t)))))
      true (Nat.beq Z 0)) t
def all10 (F : Nat → Bool) (q : Nat) : Bool :=
  band (F q) (band (F (Nat.add q 1)) (band (F (Nat.add q 2)) (band (F (Nat.add q 3)) (band (F (Nat.add q 4)) (band (F (Nat.add q 5)) (band (F (Nat.add q 6)) (band (F (Nat.add q 7)) (band (F (Nat.add q 8)) (F (Nat.add q 9))))))))))
/-- lanes of the mask Z whose packed value is at least B -/
def bad (B Z S : Nat) : Nat := Nat.land (Nat.shiftRight (Nat.add S (Nat.mul (Nat.sub (Nat.pow 2 39) B) ones)) 39) Z
/-- the ten children of a window, unless no lane is left -/
def nxw (F : Nat → Nat → Bool) (q Z : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (all10 (fun q' => fb q' (fun q'' => F q'' Z)) (Nat.mul q 10)) true (Nat.beq Z 0)
/-- all m = 100 z + un j with z in q*10^t .. q*10^t + 10^t - 1 and lane j in the mask -/
def win (D : List Nat) (B M g : Nat) (t : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool)
    (fun q Z => bor (Nat.blt M (Nat.mul q 100))
      (fb (bad B Z (lanes 1 q (mn M (Nat.add (Nat.mul q 100) 99)) 100 D))
        (fun Z' => vis (fun j => fb (Nat.add (Nat.mul q 100) (un j)) (single D B M g)) 6 0 Z')))
    (fun t ih q Z => bor (Nat.blt M (Nat.mul q (Nat.pow 10 (Nat.add t 3))))
      (fb (bad B Z (lanes (Nat.pow 9 (Nat.succ t)) q (mn M (Nat.sub (Nat.mul (Nat.add q 1) (Nat.pow 10 (Nat.add t 3))) 1)) (Nat.pow 10 (Nat.add t 3)) D))
        (nxw ih q))) t
/-- number of digits -/
def lev (f : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun _ ih x => Nat.rec (motive := fun _ => Nat) 0 (fun y _ => Nat.add 1 (ih (Nat.div (Nat.succ y) 10))) x) f
def gs (X : Nat) (D : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun d _ ih => Nat.add (gt 9 (Nat.mul d X)) ih) D
def rk (lo f : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun _ ih x => Bool.rec (motive := fun _ => Nat) (Nat.add 1 (ih (Nat.div x lo))) 0 (Nat.blt x lo)) f
/-- sum over k ≥ 1 of choose r k * gs (M / lo^k), last term exact -/
def rest (D : List Nat) (lo r : Nat) (f : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun _ _ _ => 0)
    (fun _ ih k c X => Bool.rec (motive := fun _ => Nat)
       (Nat.add (Nat.mul c (gs X D)) (ih (Nat.succ k) (Nat.div (Nat.mul c (Nat.sub r k)) (Nat.succ k)) (Nat.div X lo)))
       (fs 1 D) (Nat.beq k r)) f
def big (s κ : Nat) (D : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun d _ ih => Bool.rec (motive := fun _ => List Nat) (d :: ih) ih (Nat.blt (Nat.mul d κ) s)) D
def small (s κ M : Nat) (D : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun d _ ih => Bool.rec (motive := fun _ => Nat) ih (Nat.add (gt 9 (Nat.mul d M)) ih) (Nat.blt (Nat.mul d κ) s)) D
def kap (e : Nat) : Nat := Nat.pow 2 (Nat.add (Nat.add e 1) (Nat.mul 100 (Nat.div e 6)))
def len (D : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.succ ih) D
def prune (N T s : Nat) (D : List Nat) (lo g κ : Nat) : Bool :=
  fb (Nat.div N s) (fun M => Bool.rec (motive := fun _ => Bool)
    (band (Nat.ble 7 lo) (band (Nat.ble (len D) 1000)
      (fb (Nat.sub T (Nat.add (fn (rk lo 9 M) (fun r => rest D lo r 10 1 r (Nat.div M lo))) (small s κ M D))) (fun B => band (Nat.blt 0 B) (win (big s κ D) B M g (Nat.sub (lev 9 M) 2) 0 ones)))))
    (Nat.blt (fs 1 D) T) (Nat.blt M lo))
def newA (s p : Nat) (D L : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) D (fun a _ ih => fl (Nat.mul p a) (fun x => Bool.rec (motive := fun _ => List Nat) (x :: ih) ih
    (bor (Nat.beq (Nat.mod s x) 0) (Nat.beq (Nat.mod x 10) 0)))) L
def newD (s p : Nat) (D : List Nat) : List Nat := newA s p D D
/-- the primes below 256, packed -/
def pr (i : Nat) : Nat := Nat.mod (Nat.shiftRight 10915007062040198335468278374654385477682875572990568262731553440540006500660641286093087573447976377955390686903198424860664857346 (Nat.mul 8 i)) 256
/-- tree walk; each octal digit of b is 7 (branch on the prime pr i) or the cut 4 * 2^e of a pruned state -/
def go (N T : Nat) (f : Nat) : Nat → List Nat → Nat → Nat → (Nat → Bool) → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → List Nat → Nat → Nat → (Nat → Bool) → Nat → Bool) (fun _ _ _ _ _ _ => false)
    (fun _ ih s D i g k b => Bool.rec (motive := fun _ => Bool)
      (band (prune N T s D (pr i) g (kap (Nat.mod b 8))) (fb (Nat.div b 8) k))
      (band (Nat.blt i 50) (fb (Nat.div b 8) (fun b' => ih s D (Nat.succ i) (Nat.mul g (pr i))
        (fun b' => Bool.rec (motive := fun _ => Bool) (fb (Nat.mul s (pr i)) (fun s' => ih s' (newD s (pr i) D) i g k b')) (k b') (Nat.blt N (Nat.mul s (pr i)))) b')))
      (Nat.beq (Nat.mod b 8) 7)) f
/-- product of a list of primes, and the divisors of it that are no multiple of 10 -/
def sp (fs : List Nat) : Nat := List.rec (motive := fun _ => Nat) 1 (fun p _ ih => Nat.mul ih p) fs
def dD (fs : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) [1] (fun p fs ih => newD (sp fs) p ih) fs
def gI (i : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 1 (fun j ih => Nat.mul ih (pr j)) i

def P (n : ℕ) : ℕ := (Nat.digits 10 n).prod
def S (n : ℕ) : ℕ := ∑ d ∈ n.divisors, P d

theorem P_zero : P 0 = 1 := by simp [P]
theorem P_step {y : ℕ} (h : 0 < y) : P y = y % 10 * P (y / 10) := by
  rw [P, Nat.digits_def' (by norm_num) h, List.prod_cons]; rfl
theorem P_step' (y : ℕ) : P y = (y % 10 + (1 - y)) * P (y / 10) := by
  rcases Nat.eq_zero_or_pos y with rfl | h
  · simp [P_zero]
  · rw [P_step h, show 1 - y = 0 by omega, Nat.add_zero]
theorem P_le9 (y : ℕ) : P y ≤ P (y / 10) * 9 := by
  rw [P_step' y, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)
theorem P_le9p (t : ℕ) : ∀ y, P y ≤ P (y / 10 ^ t) * 9 ^ t := by
  induction t with
  | zero => intro y; simp
  | succ t ih =>
    intro y
    calc P y ≤ P (y / 10) * 9 := P_le9 y
      _ ≤ P (y / 10 / 10 ^ t) * 9 ^ t * 9 := Nat.mul_le_mul_right _ (ih _)
      _ = _ := by rw [Nat.div_div_eq_div_mul, ← pow_succ', Nat.mul_assoc, ← pow_succ]
theorem P_le_succ (y : ℕ) : P y ≤ y + 1 := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    rcases Nat.eq_zero_or_pos y with rfl | h
    · simp [P_zero]
    · rw [P_step h]
      have := ih (y / 10) (by omega)
      have e := Nat.div_add_mod y 10
      have l : y % 10 < 10 := Nat.mod_lt _ (by norm_num)
      generalize y / 10 = a at *
      generalize y % 10 = b at *
      nlinarith [Nat.mul_le_mul_left b this, Nat.mul_le_mul_right a (show b ≤ 10 by omega)]
theorem P_ten {q : ℕ} (h : 0 < q) (d : 10 ∣ q) : P q = 0 := by
  rw [P_step h, Nat.mod_eq_zero_of_dvd d, Nat.zero_mul]

theorem mx_eq (a b : ℕ) : mx a b = max a b := by show a + (b - a) = _; omega
theorem mn_eq (a b : ℕ) : mn a b = min a b := by show a - (a - b) = _; omega
theorem fn_eq (x : ℕ) (f : ℕ → ℕ) : fn x f = f x := by cases x <;> rfl
theorem fb_eq (x : ℕ) (f : ℕ → Bool) : fb x f = f x := by cases x <;> rfl
theorem fl_eq (x : ℕ) (f : ℕ → List ℕ) : fl x f = f x := by cases x <;> rfl
theorem band_t {a b : Bool} : band a b = true ↔ a = true ∧ b = true := by cases a <;> simp [band]
theorem bor_t {a b : Bool} : bor a b = true ↔ a = true ∨ b = true := by cases a <;> simp [bor]
theorem blt_t {a b : ℕ} : Nat.blt a b = true ↔ a < b := by simp [Nat.blt_eq]
theorem ble_t {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := by simp [Nat.ble_eq]
theorem beq_t {a b : ℕ} : Nat.beq a b = true ↔ a = b := by simp [Nat.beq_eq]
theorem rec_if {α : Type} (p : Prop) [Decidable p] (b : Bool) (h : b = true ↔ p) (x y : α) :
    (Bool.rec (motive := fun _ => α) x y b : α) = if p then y else x := by
  cases b
  · rw [if_neg (by simpa using h)]
  · rw [if_pos (by simpa using h)]

theorem pd_eq (f : ℕ) : ∀ y, y < 10 ^ f → pd f y = P y := by
  induction f with
  | zero => intro y h; have : y = 0 := by simpa using h
            subst this; rw [P_zero]; rfl
  | succ f ih =>
    intro y h
    cases y with
    | zero => rw [P_zero]; rfl
    | succ m =>
      rw [P_step (Nat.succ_pos m), ← ih ((m + 1) / 10) (by rw [pow_succ] at h; omega)]
      rfl

theorem ub_succ (f l h c m : ℕ) : ub (f + 1) l h c m = if l = h then c * pd 9 h else
    ub f (l / 10) (h / 10) (max (h % 10 * c) (max (h % 10 - 1) (1 - h / 10) * m)) (m * 9) := by
  rw [← mx_eq, ← mx_eq]
  exact rec_if (l = h) _ beq_t _ _

theorem ub_sound (v : ℕ) (f : ℕ) : ∀ l h c m u, 0 < f → h * 10 < 10 ^ f → h < 10 ^ 9 → l ≤ u → u ≤ h →
    v ≤ P u * m → (u = h → v ≤ P h * c) → v ≤ ub f l h c m := by
  induction f with
  | zero => intro l h c m u h0; omega
  | succ f ih =>
    intro l h c m u _ h1 h9 hl hu h2 h3
    rw [ub_succ]
    split_ifs with e
    · rw [pd_eq 9 h h9, Nat.mul_comm]; exact h3 (by omega)
    · have hpos : 0 < h := by omega
      have hf : 0 < f := by
        rcases Nat.eq_zero_or_pos f with rfl | h'
        · norm_num at h1; omega
        · exact h'
      apply ih (l / 10) (h / 10) _ _ (u / 10) hf (by rw [pow_succ] at h1; omega) (by omega)
        (Nat.div_le_div_right hl) (Nat.div_le_div_right hu)
      · calc v ≤ P u * m := h2
          _ ≤ P (u / 10) * 9 * m := Nat.mul_le_mul_right _ (P_le9 u)
          _ = _ := by ring
      · intro hq
        by_cases hh : u = h
        · calc v ≤ P h * c := h3 hh
            _ = P (h / 10) * (h % 10 * c) := by rw [P_step hpos]; ring
            _ ≤ _ := Nat.mul_le_mul_left _ (le_max_left _ _)
        · have hd : u % 10 + (1 - u) ≤ max (h % 10 - 1) (1 - h / 10) := by omega
          calc v ≤ P u * m := h2
            _ = (u % 10 + (1 - u)) * P (h / 10) * m := by rw [P_step' u, hq]
            _ ≤ max (h % 10 - 1) (1 - h / 10) * P (h / 10) * m :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd)
            _ = P (h / 10) * (max (h % 10 - 1) (1 - h / 10) * m) := by ring
            _ ≤ _ := Nat.mul_le_mul_left _ (le_max_right _ _)

theorem ub_le (f : ℕ) : ∀ l h c m, l ≤ h → h < 10 ^ 9 → ub f l h c m ≤ max (c * (h + 1)) (m * h) := by
  induction f with
  | zero => intro l h c m _ _; exact Nat.zero_le _
  | succ f ih =>
    intro l h c m hl h9
    rw [ub_succ]
    split_ifs with e
    · rw [pd_eq 9 h h9]
      exact le_trans (Nat.mul_le_mul_left _ (P_le_succ h)) (le_max_left _ _)
    · have hpos : 0 < h := by omega
      refine le_trans (ih (l / 10) (h / 10) _ _ (Nat.div_le_div_right hl) (by omega)) ?_
      have e1 := Nat.div_add_mod h 10
      have l1 : h % 10 < 10 := Nat.mod_lt _ (by norm_num)
      generalize h / 10 = a at *
      generalize h % 10 = b at *
      apply max_le
      · rw [max_mul]
        apply max_le
        · refine le_trans ?_ (le_max_left _ _)
          have : b * (a + 1) ≤ h + 1 := by nlinarith [Nat.mul_le_mul_right a (show b ≤ 10 by omega)]
          calc b * c * (a + 1) = c * (b * (a + 1)) := by ring
            _ ≤ _ := Nat.mul_le_mul_left _ this
        · refine le_trans ?_ (le_max_right _ _)
          have : max (b - 1) (1 - a) * (a + 1) ≤ h := by
            rcases Nat.eq_zero_or_pos a with rfl | ha
            · omega
            · rw [show max (b - 1) (1 - a) = b - 1 by omega]
              have : (b - 1) * (a + 1) ≤ (b - 1) * a + b := by nlinarith [Nat.sub_le b 1]
              nlinarith [Nat.mul_le_mul_right a (show b - 1 ≤ 10 by omega)]
          calc max (b - 1) (1 - a) * m * (a + 1) = m * (max (b - 1) (1 - a) * (a + 1)) := by ring
            _ ≤ _ := Nat.mul_le_mul_left _ this
      · refine le_trans ?_ (le_max_right _ _)
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)

theorem gt_sound (f : ℕ) : ∀ x y, y ≤ x → x < 10 ^ (f + 2) → 0 < f → P y ≤ gt f x := by
  induction f with
  | zero => intro x y _ _ h; omega
  | succ f ih =>
    intro x y hy hx _
    have e : gt (f + 1) x = if x < 1000 then ub 4 0 x 1 1 else 9 * gt f (x / 10) := by
      rw [← fn_eq x (fun y => ub 4 0 y 1 1)]
      exact rec_if (x < 1000) _ blt_t _ _
    rw [e]
    split_ifs with h
    · exact ub_sound _ 4 0 x 1 1 y (by norm_num) (by norm_num; omega) (by norm_num; omega) (Nat.zero_le _) hy (by simp) (by rintro rfl; simp)
    · have hf : 0 < f := by
        rcases Nat.eq_zero_or_pos f with rfl | h'
        · norm_num at hx; omega
        · exact h'
      have := ih (x / 10) (y / 10) (Nat.div_le_div_right hy) (by rw [show f + 1 + 2 = (f + 2) + 1 by ring, pow_succ] at hx; omega) hf
      have := P_le9 y
      omega

theorem low_eq (v : ℕ) : low v = if v < 10 then v else v / 10 * (v % 10) :=
  rec_if (v < 10) _ blt_t _ _
theorem low_le {v : ℕ} (h : v < 100) : low v ≤ 81 := by
  rw [low_eq]
  split_ifs with h1
  · omega
  · exact le_trans (Nat.mul_le_mul (show v / 10 ≤ 9 by omega) (show v % 10 ≤ 9 by omega)) (by norm_num)
theorem P_low {x : ℕ} (h : 0 < x) : P x ≤ P (x / 100) * low (x % 100) := by
  rw [low_eq, P_step h]
  by_cases h1 : x < 10
  · rw [show x / 10 = 0 by omega, show x / 100 = 0 by omega, show x % 100 = x by omega, if_pos h1, P_zero]
    omega
  · rw [P_step (show 0 < x / 10 by omega), Nat.div_div_eq_div_mul, Nat.mul_comm (x % 10), Nat.mul_comm (x / 10 % 10), Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    split_ifs with h2
    · rw [show x / 10 % 10 = 0 by omega]; simp
    · rw [show x % 100 / 10 = x / 10 % 10 by omega, show x % 100 % 10 = x % 10 by omega]

/-- digit products over the cofactors -/
def F (D : List ℕ) (m : ℕ) : ℕ := (D.map fun d => P (d * m)).sum
theorem F_cons (d : ℕ) (D : List ℕ) (m : ℕ) : F (d :: D) m = P (d * m) + F D m := by simp [F]

theorem fs_eq (m : ℕ) : ∀ D : List ℕ, (∀ d ∈ D, d * m < 10 ^ 9) → fs m D = F D m
  | [], _ => rfl
  | d :: D, h => by
    rw [F_cons, ← fs_eq m D (fun x hx => h x (by simp [hx])), ← pd_eq 9 _ (h d (by simp))]
    rfl
theorem gs_sound (X b : ℕ) (hb : b ≤ X) : ∀ D : List ℕ, (∀ d ∈ D, d * X < 10 ^ 9) → F D b ≤ gs X D
  | [], _ => Nat.zero_le _
  | d :: D, h => by
    rw [F_cons]
    exact Nat.add_le_add (gt_sound 9 _ _ (Nat.mul_le_mul_left _ hb) (lt_trans (h d (by simp)) (by norm_num)) (by norm_num))
      (gs_sound X b hb D (fun x hx => h x (by simp [hx])))


/-- forty lanes of forty bits -/
def pk (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun j ih => f j * 2 ^ (40 * j) + ih) n
theorem pk_succ (f : ℕ → ℕ) (n : ℕ) : pk f (n + 1) = f n * 2 ^ (40 * n) + pk f n := rfl
theorem pk_add (f g : ℕ → ℕ) (n : ℕ) : pk f n + pk g n = pk (fun j => f j + g j) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pk_succ, pk_succ, pk_succ, ← ih]; ring
theorem pk_mul (a : ℕ) (f : ℕ → ℕ) (n : ℕ) : a * pk f n = pk (fun j => a * f j) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pk_succ, pk_succ, ← ih]; ring
theorem pk_zero (n : ℕ) : pk (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pk_succ, ih]; simp
theorem pk_lt (f : ℕ → ℕ) (n : ℕ) (h : ∀ i < n, f i < 2 ^ 40) : pk f n < 2 ^ (40 * n) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    rw [pk_succ, show 40 * (n + 1) = 40 * n + 40 by ring, pow_add]
    have a := ih (fun i hi => h i (by omega))
    have b := h n (by omega)
    have : (f n + 1) * 2 ^ (40 * n) ≤ 2 ^ 40 * 2 ^ (40 * n) := Nat.mul_le_mul_right _ b
    rw [Nat.mul_comm (2 ^ (40 * n))]
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
theorem pk_get (f : ℕ → ℕ) (n : ℕ) (h : ∀ i < n, f i < 2 ^ 40) (j : ℕ) (hj : j < n) :
    pk f n / 2 ^ (40 * j) % 2 ^ 40 = f j := by
  induction n with
  | zero => omega
  | succ n ih =>
    have a := pk_lt f n (fun i hi => h i (by omega))
    rw [pk_succ]
    by_cases e : j = n
    · subst e
      rw [Nat.mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt a, Nat.add_zero, Nat.mod_eq_of_lt (h j hj)]
    · have e2 : 2 ^ (40 * n) = 2 ^ (40 * j) * (2 ^ 40 * 2 ^ (40 * (n - 1 - j))) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [e2, show f n * (2 ^ (40 * j) * (2 ^ 40 * 2 ^ (40 * (n - 1 - j)))) = 2 ^ (40 * j) * (2 ^ 40 * (f n * 2 ^ (40 * (n - 1 - j)))) by ring,
        Nat.mul_add_div (by positivity), Nat.mul_add_mod]
      exact ih (fun i hi => h i (by omega)) (by omega)

theorem ones_eq : ones = pk (fun _ => 1) 40 := by decide +kernel
theorem ones_bit : ∀ j < 40, ones.testBit (40 * j) = true := by decide +kernel
theorem un_ex : ∀ r < 100, r % 2 ≠ 0 → r % 5 ≠ 0 → ∃ j < 40, un j = r := by decide +kernel

theorem bad_sound (B Z : ℕ) (f : ℕ → ℕ) (h : ∀ i < 40, f i < 2 ^ 39) (j : ℕ) (hj : j < 40)
    (hB : B ≤ f j) (hZ : Z.testBit (40 * j) = true) : (bad B Z (pk f 40)).testBit (40 * j) = true := by
  have hB' : B < 2 ^ 39 := lt_of_le_of_lt hB (h j hj)
  have e : bad B Z (pk f 40) = ((pk f 40 + (2 ^ 39 - B) * ones) >>> 39) &&& Z := rfl
  rw [e, Nat.testBit_and, hZ, Bool.and_true, Nat.testBit_shiftRight, ones_eq, pk_mul, pk_add]
  have g := pk_get (fun j => f j + (2 ^ 39 - B) * 1) 40 (fun i hi => by
    have := h i hi
    show f i + (2 ^ 39 - B) * 1 < 2 ^ 40
    omega) j hj
  rw [← Nat.testBit_div_two_pow]
  have k := Nat.testBit_mod_two_pow (pk (fun j => f j + (2 ^ 39 - B) * 1) 40 / 2 ^ (40 * j)) 40 39
  rw [g] at k
  simp only [show (39 < 40) = True by simp, decide_true, Bool.true_and] at k
  rw [← k, Nat.testBit_eq_decide_div_mod_eq]
  have : f j < 2 ^ 39 := h j hj
  have : (f j + (2 ^ 39 - B) * 1) / 2 ^ 39 = 1 := by
    apply Nat.div_eq_of_lt_le <;> omega
  rw [this]; rfl

/-- the value in one lane -/
def Lj (c q h w j : ℕ) (D : List ℕ) : ℕ :=
  (D.map fun d => ub 9 (d * q) (d * h / w) c c * low (d % 100 * un j % 100)).sum
theorem lanes_eq (c q h w : ℕ) : ∀ D : List ℕ, lanes c q h w D = pk (fun j => Lj c q h w j D) 40
  | [] => (pk_zero 40).symm
  | d :: D => by
    have e : lanes c q h w (d :: D) = ub 9 (d * q) (d * h / w) c c * fn (d % 100) tb + lanes c q h w D := rfl
    have e2 : tb (d % 100) = pk (fun j => low (d % 100 * un j % 100)) 40 := rfl
    rw [e, fn_eq, e2, pk_mul, lanes_eq c q h w D, pk_add]
    simp [Lj]
theorem list_sum_le (f : ℕ → ℕ) (A : ℕ) : ∀ D : List ℕ, (∀ d ∈ D, f d ≤ A) → (D.map f).sum ≤ D.length * A
  | [], _ => by simp
  | d :: D, h => by
    have := list_sum_le f A D (fun x hx => h x (by simp [hx]))
    have := h d (by simp)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul]; omega
theorem list_sum_mono (f g : ℕ → ℕ) : ∀ D : List ℕ, (∀ d ∈ D, f d ≤ g d) → (D.map f).sum ≤ (D.map g).sum
  | [], _ => by simp
  | d :: D, h => by
    have := list_sum_mono f g D (fun x hx => h x (by simp [hx]))
    have := h d (by simp)
    simp only [List.map_cons, List.sum_cons]; omega

theorem lane_step (D : List ℕ) (B M h t q m j Z : ℕ) (hD : ∀ d ∈ D, 0 < d ∧ d * M ≤ 10 ^ 8) (hl : D.length ≤ 1000)
    (ht : t ≤ 7) (hm : 0 < m) (hmh : m ≤ h) (hh : h ≤ M) (hq : m / 10 ^ (t + 2) = q) (hj : j < 40) (hu : m % 100 = un j)
    (hZ : Z.testBit (40 * j) = true) (hB : B ≤ F D m) :
    (bad B Z (lanes (9 ^ t) q h (10 ^ (t + 2)) D)).testBit (40 * j) = true := by
  have hw : 0 < 10 ^ (t + 2) := by positivity
  have hw2 : 10 ^ (t + 2) = 10 ^ t * 100 := by rw [pow_add]; norm_num
  have c7 : 9 ^ t ≤ 4782969 := le_trans (Nat.pow_le_pow_right (by norm_num) ht) (by norm_num)
  have dh : ∀ d ∈ D, d * h ≤ 10 ^ 8 := fun d hd => le_trans (Nat.mul_le_mul_left _ hh) (hD d hd).2
  have lq : ∀ d, d * q ≤ d * m / 10 ^ (t + 2) := fun d => by
    rw [Nat.le_div_iff_mul_le hw, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    rw [← hq]; exact Nat.div_mul_le_self _ _
  have hdw : ∀ d ∈ D, d * h / 10 ^ (t + 2) ≤ 10 ^ 6 := fun d hd => by
    apply Nat.div_le_of_le_mul
    rw [hw2]
    have := dh d hd
    have : 0 < 10 ^ t := by positivity
    nlinarith
  rw [lanes_eq]
  apply bad_sound B Z _ _ j hj _ hZ
  · intro i _
    have : Lj (9 ^ t) q h (10 ^ (t + 2)) i D ≤ D.length * 500000000 := by
      apply list_sum_le
      intro d hd
      have l1 := ub_le 9 (d * q) (d * h / 10 ^ (t + 2)) (9 ^ t) (9 ^ t)
        (le_trans (lq d) (Nat.div_le_div_right (Nat.mul_le_mul_left _ hmh))) (lt_of_le_of_lt (hdw d hd) (by norm_num))
      have l2 : 9 ^ t * (d * h / 10 ^ (t + 2)) ≤ 10 ^ 6 := by
        have a1 : 9 ^ t * (d * h / 10 ^ (t + 2)) ≤ 10 ^ t * (d * h / 10 ^ (t + 2)) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) t)
        have a2 : 10 ^ t * 100 * (d * h / 10 ^ (t + 2)) ≤ 10 ^ 8 := by
          rw [← hw2]; exact le_trans (Nat.mul_div_le _ _) (dh d hd)
        nlinarith
      have l3 : ub 9 (d * q) (d * h / 10 ^ (t + 2)) (9 ^ t) (9 ^ t) ≤ 5782969 := by
        refine le_trans l1 (max_le ?_ (by omega))
        rw [Nat.mul_add]; omega
      exact le_trans (Nat.mul_le_mul l3 (low_le (Nat.mod_lt _ (by norm_num)))) (by norm_num)
    have : D.length * 500000000 ≤ 1000 * 500000000 := Nat.mul_le_mul_right _ hl
    omega
  · refine le_trans hB (list_sum_mono _ _ D ?_)
    intro d hd
    have hdm : 0 < d * m := Nat.mul_pos (hD d hd).1 hm
    refine le_trans (P_low hdm) ?_
    have e1 : d * m % 100 = d % 100 * un j % 100 := by rw [Nat.mul_mod, hu]
    rw [e1]
    apply Nat.mul_le_mul_right
    apply ub_sound _ 9 _ _ _ _ (d * m / 10 ^ (t + 2)) (by norm_num)
      (by have := hdw d hd; norm_num at this ⊢; omega) (lt_of_le_of_lt (hdw d hd) (by norm_num)) (lq d)
      (Nat.div_le_div_right (Nat.mul_le_mul_left _ hmh))
    · have := P_le9p t (d * m / 100)
      rwa [Nat.div_div_eq_div_mul, Nat.mul_comm 100, ← hw2] at this
    · intro e
      rw [← e]
      have := P_le9p t (d * m / 100)
      rwa [Nat.div_div_eq_div_mul, Nat.mul_comm 100, ← hw2] at this

theorem vis_sound (F : ℕ → Bool) (t : ℕ) : ∀ j Z, vis F t j Z = true → ∀ i < 2 ^ t, Z.testBit (40 * i) = true → F (j + i) = true := by
  induction t with
  | zero =>
    intro j Z h i hi hb
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    have e : vis F 0 j Z = if Z = 0 then true else F j := rec_if (Z = 0) _ beq_t _ _
    rw [e] at h
    split_ifs at h with h0
    · subst h0; simp at hb
    · exact h
  | succ t ih =>
    intro j Z h i hi hb
    have e : vis F (t + 1) j Z = if Z = 0 then true else
      band (vis F t j (Z % 2 ^ (40 * 2 ^ t))) (vis F t (j + 2 ^ t) (Z >>> (40 * 2 ^ t))) := rec_if (Z = 0) _ beq_t _ _
    rw [e] at h
    split_ifs at h with h0
    · subst h0; simp at hb
    · rw [band_t] at h
      by_cases hc : i < 2 ^ t
      · apply ih _ _ h.1 i hc
        rw [Nat.testBit_mod_two_pow, hb]
        simp [hc]
      · have := ih _ _ h.2 (i - 2 ^ t) (by rw [pow_succ] at hi; omega) (by
          rw [Nat.testBit_shiftRight, ← hb]; congr 1; omega)
        rwa [show j + 2 ^ t + (i - 2 ^ t) = j + i by omega] at this

theorem all10_sound (F : ℕ → Bool) (q : ℕ) (h : all10 F q = true) : ∀ r < 10, F (q + r) = true := by
  simp only [all10, band_t] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  intro r hr
  interval_cases r <;> assumption


theorem mn_left (a b : ℕ) : mn a b ≤ a := by rw [mn_eq]; omega
theorem le_mn {m a b : ℕ} (h : m ≤ a) (k : m ≤ b) : m ≤ mn a b := by rw [mn_eq]; omega
theorem win_zero (D : List ℕ) (B M g q Z : ℕ) : win D B M g 0 q Z = bor (Nat.blt M (q * 100))
    (fb (bad B Z (lanes 1 q (mn M (q * 100 + 99)) 100 D)) (fun Z' => vis (fun j => fb (q * 100 + un j) (single D B M g)) 6 0 Z')) := rfl
theorem win_succ (D : List ℕ) (B M g t q Z : ℕ) : win D B M g (t + 1) q Z = bor (Nat.blt M (q * 10 ^ (t + 3)))
    (fb (bad B Z (lanes (9 ^ (t + 1)) q (mn M ((q + 1) * 10 ^ (t + 3) - 1)) (10 ^ (t + 3)) D)) (nxw (win D B M g t) q)) := rfl
theorem nxw_sound (F : ℕ → ℕ → Bool) (q Z k : ℕ) (h : nxw F q Z = true) (z : Z.testBit k = true) : ∀ r < 10, F (q * 10 + r) Z = true := by
  have e : nxw F q Z = if Z = 0 then true else all10 (fun q' => fb q' (fun q'' => F q'' Z)) (q * 10) := rec_if (Z = 0) _ beq_t _ _
  rw [e] at h
  split_ifs at h with h0
  · subst h0; simp at z
  · intro r hr
    exact (fb_eq (q * 10 + r) (fun q'' => F q'' Z)).symm.trans (all10_sound _ _ h r hr)
theorem win_split {M X Y : ℕ} {G : ℕ → Bool} (h : bor (Nat.blt M X) (fb Y G) = true) : M < X ∨ G Y = true := by
  rw [bor_t, blt_t, fb_eq] at h; exact h
theorem win_base (D : List ℕ) (B M g : ℕ) (hD : ∀ d ∈ D, 0 < d ∧ d * M ≤ 10 ^ 8) (hl : D.length ≤ 1000) :
    (0 : ℕ) ≤ 7 → ∀ q Z, win D B M g 0 q Z = true → ∀ m j, 0 < m → m ≤ M → m / 10 ^ (0 + 2) = q → j < 40 →
      m % 100 = un j → Z.testBit (40 * j) = true → Nat.gcd m g ≤ 1 → F D m < B := by
  intro ht q Z h m j hm hM hq hj hu hZ hg
  by_contra hB
  rw [not_lt] at hB
  have e := win_zero D B M g q Z
  have hq' : m / 100 = q := by rw [← hq]; norm_num
  rw [e, fb_eq, bor_t, blt_t] at h
  rcases h with h | h
  · omega
  · have z := lane_step D B M (mn M (q * 100 + 99)) 0 q m j Z hD hl ht hm (by rw [mn_eq]; omega) (by rw [mn_eq]; omega) hq hj hu hZ hB
    rw [pow_zero, show 10 ^ (0 + 2) = 100 by norm_num] at z
    have k := vis_sound _ 6 0 _ h j (by norm_num; omega) z
    simp only [fb_eq, single, bor_t, blt_t, Nat.zero_add] at k
    rw [← hu, show q * 100 + m % 100 = m by omega] at k
    rcases k with k | k | k
    · omega
    · omega
    · rw [fs_eq m D (fun d hd => lt_of_le_of_lt (le_trans (Nat.mul_le_mul_left _ hM) (hD d hd).2) (by norm_num))] at k
      omega
theorem win_next (D : List ℕ) (B M g : ℕ) (hD : ∀ d ∈ D, 0 < d ∧ d * M ≤ 10 ^ 8) (hl : D.length ≤ 1000) (t : ℕ)
    (ih : t ≤ 7 → ∀ q Z, win D B M g t q Z = true → ∀ m j, 0 < m → m ≤ M → m / 10 ^ (t + 2) = q → j < 40 →
      m % 100 = un j → Z.testBit (40 * j) = true → Nat.gcd m g ≤ 1 → F D m < B) :
    t + 1 ≤ 7 → ∀ q Z, win D B M g (t + 1) q Z = true → ∀ m j, 0 < m → m ≤ M → m / 10 ^ (t + 3) = q → j < 40 →
      m % 100 = un j → Z.testBit (40 * j) = true → Nat.gcd m g ≤ 1 → F D m < B := by
  intro ht q Z h m j hm hM hq hj hu hZ hg
  by_contra hB
  rw [not_lt] at hB
  have hw : 0 < 10 ^ (t + 3) := by positivity
  have q1 : q * 10 ^ (t + 3) ≤ m := by rw [← hq]; exact Nat.div_mul_le_self _ _
  have q2 : m < (q + 1) * 10 ^ (t + 3) := by
    rw [← Nat.div_lt_iff_lt_mul hw]; exact Nat.lt_succ_of_le (le_of_eq hq)
  rcases win_split ((win_succ D B M g t q Z).symm.trans h) with h | h
  · exact absurd (lt_of_le_of_lt hM h) (not_lt.mpr q1)
  · have z := lane_step D B M (mn M ((q + 1) * 10 ^ (t + 3) - 1)) (t + 1) q m j Z hD hl ht hm
      (le_mn hM (Nat.le_sub_one_of_lt q2)) (mn_left _ _) (by rw [show t + 1 + 2 = t + 3 by omega]; exact hq) hj hu hZ hB
    rw [show t + 1 + 2 = t + 3 by omega] at z
    have k := nxw_sound _ _ _ _ h z (m / 10 ^ (t + 2) % 10) (Nat.mod_lt _ (by norm_num))
    have e3 : q * 10 + m / 10 ^ (t + 2) % 10 = m / 10 ^ (t + 2) := by
      rw [← hq, show t + 3 = (t + 2) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul]
      exact Nat.div_add_mod' _ _
    rw [e3] at k
    exact absurd (ih (Nat.le_of_succ_le ht) _ _ k m j hm hM rfl hj hu z hg) (not_lt.mpr hB)

theorem win_sound (D : List ℕ) (B M g : ℕ) (hD : ∀ d ∈ D, 0 < d ∧ d * M ≤ 10 ^ 8) (hl : D.length ≤ 1000) (t : ℕ) :
    t ≤ 7 → ∀ q Z, win D B M g t q Z = true → ∀ m j, 0 < m → m ≤ M → m / 10 ^ (t + 2) = q → j < 40 →
      m % 100 = un j → Z.testBit (40 * j) = true → Nat.gcd m g ≤ 1 → F D m < B := by
  induction t with
  | zero => exact win_base D B M g hD hl
  | succ t ih =>
    rw [show t + 1 + 2 = t + 3 by omega]
    exact win_next D B M g hD hl t ih

open ArithmeticFunction

theorem rk_succ (lo f x : ℕ) : rk lo (f + 1) x = if x < lo then 0 else 1 + rk lo f (x / lo) := rec_if (x < lo) _ blt_t _ _
theorem rk_lt (lo : ℕ) (h1 : 1 < lo) (f : ℕ) : ∀ x, x < lo ^ (f + 1) → x < lo ^ (rk lo f x + 1) := by
  induction f with
  | zero => intro x h; exact h
  | succ f ih =>
    intro x h
    rw [rk_succ]
    split_ifs with c
    · simpa using c
    · have := ih (x / lo) (by rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]; exact h)
      rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ] at this
      rwa [Nat.add_comm 1]
theorem rk_le (lo f : ℕ) : ∀ x, rk lo f x ≤ f := by
  induction f with
  | zero => intro x; exact le_refl _
  | succ f ih =>
    intro x
    rw [rk_succ]
    split_ifs
    · omega
    · have := ih (x / lo); omega
theorem lev_sound (f : ℕ) : ∀ x, x < 10 ^ f → x < 10 ^ (lev f x) ∧ lev f x ≤ f := by
  induction f with
  | zero => intro x h; exact ⟨h, le_refl _⟩
  | succ f ih =>
    intro x h
    cases x with
    | zero => exact ⟨by positivity, Nat.zero_le _⟩
    | succ y =>
      have e : lev (f + 1) (y + 1) = 1 + lev f ((y + 1) / 10) := rfl
      have := ih ((y + 1) / 10) (by rw [pow_succ] at h; omega)
      rw [e]
      refine ⟨?_, by omega⟩
      rw [Nat.add_comm 1, pow_succ]
      omega

theorem rest_eq (D : List ℕ) (lo M r f : ℕ) : ∀ k, k ≤ r → r - k < f →
    rest D lo r f k (r.choose k) (M / lo ^ k) = (∑ i ∈ Finset.Ico k r, r.choose i * gs (M / lo ^ i) D) + fs 1 D := by
  induction f with
  | zero => intro k _ h; omega
  | succ f ih =>
    intro k hk hf
    have e : rest D lo r (f + 1) k (r.choose k) (M / lo ^ k) = if k = r then fs 1 D else
        r.choose k * gs (M / lo ^ k) D + rest D lo r f (k + 1) (r.choose k * (r - k) / (k + 1)) (M / lo ^ k / lo) :=
      rec_if (k = r) _ beq_t _ _
    rw [e]
    split_ifs with c
    · subst c; simp
    · have c1 : r.choose k * (r - k) / (k + 1) = r.choose (k + 1) := by
        rw [← Nat.choose_succ_right_eq]; exact Nat.mul_div_cancel _ (Nat.succ_pos k)
      rw [c1, Nat.div_div_eq_div_mul, ← pow_succ, ih (k + 1) (by omega) (by omega),
        Finset.sum_eq_sum_Ico_succ_bot (show k < r by omega), Nat.add_assoc]

def Rough (lo m : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ m → lo ≤ p

theorem pow_om (lo : ℕ) : ∀ c, 0 < c → Rough lo c → lo ^ (cardFactors c) ≤ c := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro h0 hr
    by_cases h1 : c = 1
    · subst h1; simp
    · obtain ⟨p, hp, a, rfl⟩ := Nat.exists_prime_and_dvd h1
      have ha : 0 < a := Nat.pos_of_mul_pos_left h0
      have := ih a (by nlinarith [hp.two_le]) ha (fun q hq hd => hr q hq (Dvd.dvd.mul_left hd p))
      rw [cardFactors_mul hp.ne_zero (by omega), cardFactors_apply_prime hp, pow_add, pow_one]
      exact Nat.mul_le_mul (hr p hp (dvd_mul_right p a)) this

theorem sum_om : ∀ n (g : ℕ → ℕ) m, 0 < m → cardFactors m = n →
    ∑ c ∈ m.divisors, g (cardFactors c) ≤ ∑ k ∈ Finset.range (n + 1), n.choose k * g k := by
  intro n
  induction n with
  | zero =>
    intro g m hm h
    have h1 : m = 1 := by
      by_contra h1
      obtain ⟨p, hp, a, rfl⟩ := Nat.exists_prime_and_dvd h1
      have ha : 0 < a := Nat.pos_of_mul_pos_left hm
      rw [cardFactors_mul hp.ne_zero (by omega), cardFactors_apply_prime hp] at h
      omega
    subst h1; simp
  | succ n ih =>
    intro g m hm h
    have h1 : m ≠ 1 := by rintro rfl; simp at h
    obtain ⟨p, hp, a, rfl⟩ := Nat.exists_prime_and_dvd h1
    have ha : 0 < a := Nat.pos_of_mul_pos_left hm
    rw [cardFactors_mul hp.ne_zero (by omega), cardFactors_apply_prime hp] at h
    have hn : cardFactors a = n := by omega
    have sub : (p * a).divisors ⊆ a.divisors ∪ a.divisors.image (fun x => p * x) := by
      intro c hc
      obtain ⟨x, y, hx, hy, rfl⟩ := (Nat.dvd_mul).mp (Nat.dvd_of_mem_divisors hc)
      rw [Finset.mem_union, Finset.mem_image]
      rcases (Nat.dvd_prime hp).mp hx with rfl | rfl
      · left; rw [Nat.one_mul]; exact Nat.mem_divisors.mpr ⟨hy, by omega⟩
      · right; exact ⟨y, Nat.mem_divisors.mpr ⟨hy, by omega⟩, rfl⟩
    have s1 := Finset.sum_le_sum_of_subset (f := fun c => g (cardFactors c)) sub
    have s2 := Finset.sum_union_inter (s₁ := a.divisors) (s₂ := a.divisors.image (fun x => p * x)) (f := fun c => g (cardFactors c))
    have s3 : ∑ c ∈ a.divisors.image (fun x => p * x), g (cardFactors c) = ∑ c ∈ a.divisors, g (cardFactors c + 1) := by
      rw [Finset.sum_image (fun x _ y _ e => Nat.eq_of_mul_eq_mul_left hp.pos e)]
      apply Finset.sum_congr rfl
      intro c hc
      rw [cardFactors_mul hp.ne_zero (Nat.pos_of_mem_divisors hc).ne', cardFactors_apply_prime hp, Nat.add_comm]
    have i1 := ih g a ha hn
    have i2 : ∑ c ∈ a.divisors, g (cardFactors c + 1) ≤ ∑ k ∈ Finset.range (n + 1), n.choose k * g (k + 1) :=
      ih (fun k => g (k + 1)) a ha hn
    have fin : (∑ k ∈ Finset.range (n + 1 + 1), (n + 1).choose k * g k) =
        (∑ k ∈ Finset.range (n + 1), n.choose k * g k) + ∑ k ∈ Finset.range (n + 1), n.choose k * g (k + 1) := by
      rw [Finset.sum_range_succ']
      have a1 : ∑ k ∈ Finset.range (n + 1), (n + 1).choose (k + 1) * g (k + 1) =
          (∑ k ∈ Finset.range (n + 1), n.choose k * g (k + 1)) + ∑ k ∈ Finset.range (n + 1), n.choose (k + 1) * g (k + 1) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        rw [Nat.choose_succ_succ, Nat.add_mul]
      have a2 := Finset.sum_range_succ' (fun k => n.choose k * g k) (n + 1)
      rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.zero_mul, Nat.add_zero] at a2
      simp only [Nat.choose_zero_right] at a2 ⊢
      rw [a1, a2]; ring
    rw [fin]
    omega

theorem tail_bound (D : List ℕ) (lo M m r : ℕ) (hlo : 1 < lo) (hm : 0 < m) (hM : m ≤ M) (hr : Rough lo m)
    (hr1 : 0 < r) (hMr : M < lo ^ (r + 1)) (hD : ∀ d ∈ D, d * M < 10 ^ 9) :
    ∑ b ∈ m.divisors, F D b ≤ F D m + ((∑ i ∈ Finset.Ico 1 r, r.choose i * gs (M / lo ^ i) D) + F D 1) := by
  have hm0 : m ≠ 0 := by omega
  rw [← Nat.sum_div_divisors m (fun b => F D b)]
  let g : ℕ → ℕ := fun k => if k = 0 then F D m else if k < r then gs (M / lo ^ k) D else F D 1
  have step : ∀ c ∈ m.divisors, F D (m / c) ≤ g (cardFactors c) := by
    intro c hc
    have hcd := Nat.dvd_of_mem_divisors hc
    have hc0 := Nat.pos_of_mem_divisors hc
    have hpw := pow_om lo c hc0 (fun p hp hd => hr p hp (hd.trans hcd))
    simp only [g]
    split_ifs with h1 h2
    · have : c = 1 := by
        by_contra h
        obtain ⟨p, hp, a, rfl⟩ := Nat.exists_prime_and_dvd h
        have ha : 0 < a := Nat.pos_of_mul_pos_left hc0
        rw [cardFactors_mul hp.ne_zero (by omega), cardFactors_apply_prime hp] at h1
        omega
      rw [this, Nat.div_one]
    · apply gs_sound _ _ _ D (fun d hd => lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.div_le_self _ _)) (hD d hd))
      exact le_trans (Nat.div_le_div_right hM) (Nat.div_le_div_left hpw (by positivity))
    · have : m / c = 1 := by
        by_contra h
        obtain ⟨p, hp', hd⟩ := Nat.exists_prime_and_dvd h
        have l1 := hr p hp' (hd.trans (Nat.div_dvd_of_dvd hcd))
        have l2 := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hm hcd) hc0) hd
        have l3 : lo ^ r ≤ c := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hpw
        have l4 := Nat.mul_div_cancel' hcd
        have : lo ^ r * lo ≤ c * (m / c) := Nat.mul_le_mul l3 (l1.trans l2)
        rw [pow_succ] at hMr
        omega
      rw [this]
  refine le_trans (Finset.sum_le_sum step) (le_trans (sum_om _ g m hm rfl) ?_)
  have hn : cardFactors m ≤ r := by
    have := pow_om lo m hm hr
    have : lo ^ cardFactors m < lo ^ (r + 1) := by omega
    have := (Nat.pow_lt_pow_iff_right hlo).mp this
    omega
  calc ∑ k ∈ Finset.range (cardFactors m + 1), (cardFactors m).choose k * g k
      ≤ ∑ k ∈ Finset.range (cardFactors m + 1), r.choose k * g k :=
        Finset.sum_le_sum (fun k _ => Nat.mul_le_mul_right _ (Nat.choose_le_choose k hn))
    _ ≤ ∑ k ∈ Finset.range (r + 1), r.choose k * g k :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    _ = _ := by
        rw [Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hr1]
        have g0 : g 0 = F D m := by simp [g]
        have gr : g r = F D 1 := by simp [g, hr1.ne']
        rw [g0, gr, Nat.choose_zero_right, Nat.choose_self, Nat.one_mul, Nat.one_mul, Nat.add_assoc]
        congr 2
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_Ico] at hi
        simp only [g]
        rw [if_neg (by omega), if_pos (by omega)]

/-- D holds the divisors of s that are no multiple of 10 -/
def Cov (s : ℕ) (D : List ℕ) : Prop := (∀ q, q ∣ s → ¬ 10 ∣ q → q ∈ D) ∧ ∀ d ∈ D, d ∣ s

theorem toFinset_le (f : ℕ → ℕ) : ∀ D : List ℕ, ∑ d ∈ D.toFinset, f d ≤ (D.map f).sum
  | [] => by simp
  | d :: D => by
    have := toFinset_le f D
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases h : d ∈ D.toFinset
    · rw [Finset.insert_eq_of_mem h]; omega
    · rw [Finset.sum_insert h]; omega

theorem S_le (s m : ℕ) (D : List ℕ) (hs : 0 < s) (hm : 0 < m) (h : Cov s D) : S (s * m) ≤ ∑ b ∈ m.divisors, F D b := by
  classical
  have hsm : 0 < s * m := Nat.mul_pos hs hm
  have e : S (s * m) = ∑ q ∈ (s * m).divisors.filter (fun q => ¬ 10 ∣ q), P q := by
    rw [S, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q hq
    by_cases c : 10 ∣ q
    · rw [if_neg (not_not.mpr c)]; exact P_ten (Nat.pos_of_mem_divisors hq) c
    · rw [if_pos c]
  have ex : ∀ q ∈ (s * m).divisors.filter (fun q => ¬ 10 ∣ q), ∃ x : ℕ × ℕ, x ∈ m.divisors ×ˢ D.toFinset ∧ x.2 * x.1 = q := by
    intro q hq
    rw [Finset.mem_filter] at hq
    obtain ⟨d, b, hd, hb, rfl⟩ := (Nat.dvd_mul).mp (Nat.dvd_of_mem_divisors hq.1)
    refine ⟨(b, d), ?_, rfl⟩
    rw [Finset.mem_product]
    exact ⟨Nat.mem_divisors.mpr ⟨hb, by omega⟩, by
      rw [List.mem_toFinset]; exact h.1 d hd (fun c => hq.2 (Dvd.dvd.mul_right c b))⟩
  choose! σ h1 h2 using ex
  calc S (s * m) = ∑ q ∈ (s * m).divisors.filter (fun q => ¬ 10 ∣ q), P q := e
    _ = ∑ q ∈ (s * m).divisors.filter (fun q => ¬ 10 ∣ q), P ((σ q).2 * (σ q).1) :=
        Finset.sum_congr rfl (fun q hq => by rw [h2 q hq])
    _ = ∑ x ∈ ((s * m).divisors.filter (fun q => ¬ 10 ∣ q)).image σ, P (x.2 * x.1) := by
        rw [Finset.sum_image]
        intro a ha b hb hab
        rw [← h2 a ha, ← h2 b hb, hab]
    _ ≤ ∑ x ∈ m.divisors ×ˢ D.toFinset, P (x.2 * x.1) := by
        apply Finset.sum_le_sum_of_subset
        intro x hx
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
        exact h1 q hq
    _ = ∑ b ∈ m.divisors, ∑ d ∈ D.toFinset, P (d * b) := Finset.sum_product _ _ _
    _ ≤ _ := Finset.sum_le_sum (fun b _ => toFinset_le (fun d => P (d * b)) D)


/-- every n = s * m up to N whose cofactor m has no prime factor below lo stays under T -/
def Claim (N T s lo : ℕ) : Prop := ∀ m, 0 < m → s * m ≤ N → Rough lo m → S (s * m) < T

theorem big_small (s κ m M : ℕ) (hm : m ≤ M) : ∀ D : List ℕ, (∀ d ∈ D, d * M < 10 ^ 9) →
    F D m ≤ F (big s κ D) m + small s κ M D
  | [], _ => Nat.zero_le _
  | d :: D, h => by
    have ih := big_small s κ m M hm D (fun x hx => h x (by simp [hx]))
    have e1 : big s κ (d :: D) = if d * κ < s then big s κ D else d :: big s κ D := rec_if (d * κ < s) _ blt_t _ _
    have e2 : small s κ M (d :: D) = if d * κ < s then gt 9 (d * M) + small s κ M D else small s κ M D :=
      rec_if (d * κ < s) _ blt_t _ _
    rw [e1, e2, F_cons]
    split_ifs
    · have := gt_sound 9 (d * M) (d * m) (Nat.mul_le_mul_left _ hm) (lt_trans (h d (by simp)) (by norm_num)) (by norm_num)
      omega
    · rw [F_cons]; omega
theorem big_mem (s κ : ℕ) : ∀ D : List ℕ, (∀ d ∈ big s κ D, d ∈ D) ∧ (big s κ D).length ≤ D.length
  | [] => ⟨fun _ h => h, le_refl _⟩
  | d :: D => by
    have ih := big_mem s κ D
    have e1 : big s κ (d :: D) = if d * κ < s then big s κ D else d :: big s κ D := rec_if (d * κ < s) _ blt_t _ _
    rw [e1]
    split_ifs
    · exact ⟨fun x hx => List.mem_cons_of_mem _ (ih.1 x hx), by rw [List.length_cons]; omega⟩
    · refine ⟨fun x hx => ?_, by rw [List.length_cons, List.length_cons]; omega⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih.1 x hx)
theorem len_eq : ∀ D : List ℕ, len D = D.length
  | [] => rfl
  | d :: D => by rw [List.length_cons, ← len_eq D]; rfl

theorem S_eq (D : List ℕ) (s m : ℕ) (hs : 0 < s) (h : Cov s D) (hm : m = 1) : S (s * m) ≤ F D 1 := by
  subst hm
  have := S_le s 1 D hs one_pos h
  simpa using this

theorem prune_sound (N T s : ℕ) (D : List ℕ) (lo g κ : ℕ) (hN : N ≤ 10 ^ 8) (hs : 0 < s) (hC : Cov s D)
    (hg : ∀ p : ℕ, p.Prime → p ∣ g → p < lo) (h : prune N T s D lo g κ = true) : Claim N T s lo := by
  intro m hm hsm hr
  have hmM : m ≤ N / s := (Nat.le_div_iff_mul_le hs).mpr (by rw [Nat.mul_comm]; exact hsm)
  have dpos : ∀ d ∈ D, 0 < d := fun d hd => Nat.pos_of_dvd_of_pos (hC.2 d hd) hs
  have dM : ∀ d ∈ D, d * (N / s) ≤ 10 ^ 8 := fun d hd =>
    le_trans (Nat.mul_le_mul_right _ (Nat.le_of_dvd hs (hC.2 d hd))) (le_trans (Nat.mul_div_le N s) hN)
  have dM9 : ∀ d ∈ D, d * (N / s) < 10 ^ 9 := fun d hd => lt_of_le_of_lt (dM d hd) (by norm_num)
  have d1 : ∀ d ∈ D, d * 1 < 10 ^ 9 := fun d hd =>
    lt_of_le_of_lt (Nat.mul_le_mul_left d (show 1 ≤ N / s by omega)) (dM9 d hd)
  have e : prune N T s D lo g κ = if N / s < lo then Nat.blt (fs 1 D) T else
      band (Nat.ble 7 lo) (band (Nat.ble (len D) 1000)
        (fb (T - (fn (rk lo 9 (N / s)) (fun r => rest D lo r 10 1 r (N / s / lo)) + small s κ (N / s) D))
          (fun B => band (Nat.blt 0 B) (win (big s κ D) B (N / s) g (lev 9 (N / s) - 2) 0 ones)))) := by
    rw [prune, fb_eq]
    exact rec_if (N / s < lo) _ blt_t _ _
  rw [e] at h
  split_ifs at h with c
  · have m1 : m = 1 := by
      by_contra h1
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h1
      have := hr p hp hd
      have := Nat.le_of_dvd hm hd
      omega
    rw [blt_t, fs_eq 1 D d1] at h
    exact lt_of_le_of_lt (S_eq D s m hs hC m1) h
  · rw [band_t, band_t, ble_t, ble_t, len_eq] at h
    obtain ⟨h7, hl, h⟩ := h
    rw [fb_eq, band_t, blt_t, fn_eq] at h
    obtain ⟨hB, h⟩ := h
    have M8 : N / s < 10 ^ 9 := lt_of_le_of_lt (le_trans (Nat.div_le_self _ _) hN) (by norm_num)
    have rlt : N / s < lo ^ (rk lo 9 (N / s) + 1) := by
      apply rk_lt lo (by omega)
      have : N / s ≤ 10 ^ 8 := le_trans (Nat.div_le_self _ _) hN
      have : 7 ^ (9 + 1) ≤ lo ^ (9 + 1) := Nat.pow_le_pow_left h7 _
      norm_num at *; omega
    have rpos : 0 < rk lo 9 (N / s) := by
      rw [rk_succ, if_neg c]; omega
    have rle := rk_le lo 9 (N / s)
    generalize rk lo 9 (N / s) = r at *
    have re := rest_eq D lo (N / s) r 10 1 rpos (by omega)
    rw [Nat.choose_one_right, pow_one, fs_eq 1 D d1] at re
    have tb := tail_bound D lo (N / s) m r (by omega) hm hmM hr rpos rlt dM9
    have sl := S_le s m D hs hm hC
    have bs := big_small s κ m (N / s) hmM D dM9
    have lv := lev_sound 9 (N / s) M8
    have hw := win_sound (big s κ D) _ (N / s) g
      (fun d hd => ⟨dpos d ((big_mem s κ D).1 d hd), dM d ((big_mem s κ D).1 d hd)⟩) (le_trans (big_mem s κ D).2 hl)
      (lev 9 (N / s) - 2) (by omega) 0 ones h
    have m2 : m % 2 ≠ 0 := fun h0 => by have := hr 2 Nat.prime_two (Nat.dvd_of_mod_eq_zero h0); omega
    have m5 : m % 5 ≠ 0 := fun h0 => by have := hr 5 Nat.prime_five (Nat.dvd_of_mod_eq_zero h0); omega
    obtain ⟨j, hj, hu⟩ := un_ex (m % 100) (Nat.mod_lt _ (by norm_num)) (by omega) (by omega)
    have gc : Nat.gcd m g ≤ 1 := by
      by_contra h1
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show Nat.gcd m g ≠ 1 by omega)
      have a1 := hr p hp (hd.trans (Nat.gcd_dvd_left _ _))
      have a2 := hg p hp (hd.trans (Nat.gcd_dvd_right _ _))
      omega
    have hq : m / 10 ^ (lev 9 (N / s) - 2 + 2) = 0 := by
      apply Nat.div_eq_of_lt
      exact lt_of_le_of_lt hmM (lt_of_lt_of_le lv.1 (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have := hw m j hm hmM hq hj hu.symm (ones_bit j hj) gc
    omega

theorem pr_small : ∀ i < 50, 2 ≤ pr i ∧ pr i < 256 ∧ ∀ a < 16, 2 ≤ a → a < pr i → pr i % a ≠ 0 := by decide +kernel
theorem pr_lt : ∀ i < 50, pr i < pr (i + 1) ∧ pr (i + 1) < 256 := by decide +kernel
theorem pr_gap : ∀ i < 50, ∀ q < 256, pr i < q → q < pr (i + 1) →
    (List.range 16).any (fun a => Nat.ble 2 a && (Nat.blt a q && Nat.beq (q % a) 0)) = true := by decide +kernel
theorem pr_prime (i : ℕ) (hi : i < 50) : (pr i).Prime := by
  obtain ⟨h2, h3, h⟩ := pr_small i hi
  by_contra hp
  have l1 := Nat.minFac_sq_le_self (by omega) hp
  have l2 := (Nat.minFac_prime (show pr i ≠ 1 by omega)).two_le
  have l3 : (pr i).minFac < 16 := by nlinarith
  exact h _ l3 l2 (by nlinarith) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd _))
theorem pr_next (i : ℕ) (hi : i < 50) (q : ℕ) (hq : q.Prime) (h : pr i ≤ q) (hne : q ≠ pr i) : pr (i + 1) ≤ q := by
  by_contra hc
  have h3 := (pr_lt i hi).2
  obtain ⟨a, _, ha⟩ := List.any_eq_true.mp (pr_gap i hi q (by omega) (by omega) (by omega))
  rw [Bool.and_eq_true, Bool.and_eq_true, ble_t, blt_t, beq_t] at ha
  obtain ⟨a2, a3, a4⟩ := ha
  rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero a4) with h | h <;> omega

theorem newA_mem (s p : ℕ) (D : List ℕ) : ∀ L : List ℕ, ∀ x, x ∈ newA s p D L ↔
    x ∈ D ∨ ∃ a ∈ L, x = p * a ∧ s % (p * a) ≠ 0 ∧ p * a % 10 ≠ 0
  | [], x => by
    have e : newA s p D [] = D := rfl
    rw [e]; simp
  | a :: L, x => by
    have ih := newA_mem s p D L x
    have e : newA s p D (a :: L) = fl (p * a) (fun x => Bool.rec (motive := fun _ => List ℕ) (x :: newA s p D L) (newA s p D L)
      (bor (Nat.beq (s % x) 0) (Nat.beq (x % 10) 0))) := rfl
    rw [e, fl_eq, rec_if (s % (p * a) = 0 ∨ p * a % 10 = 0) _ (by rw [bor_t, beq_t, beq_t])]
    split_ifs with c
    · rw [ih]
      constructor
      · rintro (h | ⟨b, hb, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, h⟩
      · rintro (h | ⟨b, hb, h1, h2, h3⟩)
        · exact Or.inl h
        · rcases List.mem_cons.mp hb with rfl | hb
          · omega
          · exact Or.inr ⟨b, hb, h1, h2, h3⟩
    · rw [List.mem_cons, ih]
      rw [not_or] at c
      constructor
      · rintro (h | h | ⟨b, hb, h⟩)
        · exact Or.inr ⟨a, List.mem_cons_self, h, c⟩
        · exact Or.inl h
        · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, h⟩
      · rintro (h | ⟨b, hb, h1, h2⟩)
        · exact Or.inr (Or.inl h)
        · rcases List.mem_cons.mp hb with rfl | hb
          · exact Or.inl h1
          · exact Or.inr (Or.inr ⟨b, hb, h1, h2⟩)

theorem newD_cov (s p : ℕ) (D : List ℕ) (hp : p.Prime) (h : Cov s D) : Cov (s * p) (newD s p D) := by
  constructor
  · intro q hq h10
    rw [newD, newA_mem]
    by_cases hqs : q ∣ s
    · exact Or.inl (h.1 q hqs h10)
    · right
      have hpq : p ∣ q := by
        by_contra hc
        exact hqs ((Nat.Coprime.dvd_of_dvd_mul_right ((Nat.Prime.coprime_iff_not_dvd hp).mpr hc).symm) hq)
      obtain ⟨a, rfl⟩ := hpq
      have ha : a ∣ s := by
        rw [Nat.mul_comm s p] at hq; exact Nat.dvd_of_mul_dvd_mul_left hp.pos hq
      exact ⟨a, h.1 a ha (fun c => h10 (Dvd.dvd.mul_left c p)), rfl,
        fun c => hqs (Nat.dvd_of_mod_eq_zero c), fun c => h10 (Nat.dvd_of_mod_eq_zero c)⟩
  · intro d hd
    rw [newD, newA_mem] at hd
    rcases hd with hd | ⟨a, ha, rfl, _⟩
    · exact Dvd.dvd.mul_right (h.2 d hd) p
    · rw [Nat.mul_comm]; exact Nat.mul_dvd_mul_right (h.2 a ha) p

theorem claim_branch (N T s i : ℕ) (hi : i < 50) (h1 : Claim N T s (pr (i + 1)))
    (h2 : N < s * pr i ∨ Claim N T (s * pr i) (pr i)) : Claim N T s (pr i) := by
  intro m hm hsm hr
  by_cases hd : pr i ∣ m
  · obtain ⟨a, rfl⟩ := hd
    have ha : 0 < a := Nat.pos_of_mul_pos_left hm
    rw [← Nat.mul_assoc] at hsm ⊢
    rcases h2 with h2 | h2
    · have : s * pr i * 1 ≤ s * pr i * a := Nat.mul_le_mul_left _ ha
      omega
    · exact h2 a ha hsm (fun p hp hd => hr p hp (Dvd.dvd.mul_left hd _))
  · apply h1 m hm hsm
    intro p hp hpd
    exact pr_next i hi p hp (hr p hp hpd) (by rintro rfl; exact hd hpd)

theorem go_sound (N T : ℕ) (hN : N ≤ 10 ^ 8) (f : ℕ) : ∀ s D i g (k : ℕ → Bool) b, 0 < s → Cov s D →
    (∀ p : ℕ, p.Prime → p ∣ g → p < pr i) → go N T f s D i g k b = true →
    Claim N T s (pr i) ∧ ∃ b', k b' = true := by
  induction f with
  | zero => intro s D i g k b _ _ _ h; exact absurd h (by simp [go])
  | succ f ih =>
    intro s D i g k b hs hC hg h
    have e : go N T (f + 1) s D i g k b = if b % 8 = 7 then
        band (Nat.blt i 50) (fb (b / 8) (fun b' => go N T f s D (i + 1) (g * pr i)
          (fun b' => Bool.rec (motive := fun _ => Bool) (fb (s * pr i) (fun s' => go N T f s' (newD s (pr i) D) i g k b')) (k b') (Nat.blt N (s * pr i))) b'))
        else band (prune N T s D (pr i) g (kap (b % 8))) (fb (b / 8) k) := rec_if (b % 8 = 7) _ beq_t _ _
    rw [e] at h
    split_ifs at h with c
    · rw [band_t, blt_t, fb_eq] at h
      obtain ⟨hi, h⟩ := h
      have hp := pr_prime i hi
      obtain ⟨c1, b1, h1⟩ := ih s D (i + 1) (g * pr i) _ _ hs hC (by
        intro p pp hd
        have := (pr_lt i hi).1
        rcases (Nat.Prime.dvd_mul pp).mp hd with hd | hd
        · have := hg p pp hd; omega
        · have := Nat.le_of_dvd hp.pos hd; omega) h
      rw [rec_if (N < s * pr i) _ blt_t] at h1
      split_ifs at h1 with c2
      · exact ⟨claim_branch N T s i hi c1 (Or.inl c2), b1, h1⟩
      · rw [fb_eq] at h1
        obtain ⟨c3, h3⟩ := ih (s * pr i) (newD s (pr i) D) i g k b1 (Nat.mul_pos hs hp.pos) (newD_cov s _ D hp hC) hg h1
        exact ⟨claim_branch N T s i hi c1 (Or.inr c3), h3⟩
    · rw [band_t, fb_eq] at h
      exact ⟨prune_sound N T s D (pr i) g _ hN hs hC hg h.1, _, h.2⟩

theorem cov_one : Cov 1 [1] := by
  constructor
  · intro q hq _; simpa using hq
  · intro d hd; simpa using hd
theorem dD_cov : ∀ fs : List ℕ, (∀ p ∈ fs, ∃ i < 50, p = pr i) → 0 < sp fs ∧ Cov (sp fs) (dD fs)
  | [], _ => ⟨one_pos, cov_one⟩
  | p :: fs, h => by
    obtain ⟨h1, h2⟩ := dD_cov fs (fun x hx => h x (by simp [hx]))
    obtain ⟨i, hi, e⟩ := h p (by simp)
    have hp : p.Prime := e ▸ pr_prime i hi
    exact ⟨Nat.mul_pos h1 hp.pos, newD_cov (sp fs) p (dD fs) hp h2⟩
theorem gI_lt : ∀ i ≤ 50, ∀ p : ℕ, p.Prime → p ∣ gI i → p < pr i := by
  intro i
  induction i with
  | zero => intro _ p hp hd; exact absurd (Nat.dvd_one.mp hd) hp.ne_one
  | succ i ih =>
    intro hi p hp hd
    have g := (pr_lt i (by omega)).1
    rcases (Nat.Prime.dvd_mul hp).mp (show p ∣ gI i * pr i from hd) with hd | hd
    · have := ih (by omega) p hp hd; omega
    · have := Nat.le_of_dvd (pr_prime i (by omega)).pos hd; omega

/-- one piece of the tree: start at the product of fs, primes from pr i on -/
def piece (N T : ℕ) (fs : List ℕ) (i b : ℕ) : Bool :=
  band (Nat.blt i 50) (band (List.all fs fun p => List.any (List.range 50) fun i => Nat.beq p (pr i))
    (go N T 80 (sp fs) (dD fs) i (gI i) (fun _ => true) b))
/-- the claim of a piece -/
def Cl (N T : ℕ) (fs : List ℕ) (i : ℕ) : Prop := Claim N T (sp fs) (pr i)
theorem piece_sound {N T : ℕ} {fs : List ℕ} {i b : ℕ} (hN : N ≤ 10 ^ 8) (h : piece N T fs i b = true) : Cl N T fs i := by
  rw [piece, band_t, band_t, blt_t] at h
  obtain ⟨hi, hf, h⟩ := h
  have := dD_cov fs (fun p hp => by
    have := List.any_eq_true.mp (List.all_eq_true.mp hf p hp)
    obtain ⟨j, hj, e⟩ := this
    exact ⟨j, List.mem_range.mp hj, beq_t.mp e⟩)
  exact (go_sound N T hN 80 _ _ i _ _ b this.1 this.2 (gI_lt i (by omega)) h).1
theorem cl_both {N T : ℕ} {fs : List ℕ} {i : ℕ} (p : ℕ) (hi : i < 50) (hp : p = pr i) (h1 : Cl N T fs (i + 1)) (h2 : Cl N T (p :: fs) i) :
    Cl N T fs i := by
  subst hp; exact claim_branch N T (sp fs) i hi h1 (Or.inr h2)
theorem S_ge (n T : ℕ) (L : List ℕ) (hn : 0 < n) (nd : L.Nodup) (h : ∀ d ∈ L, d ∣ n ∧ d < 10 ^ 9) (hT : T = (L.map (pd 9)).sum) : T ≤ S n := by
  have e : (L.map (pd 9)).sum = ∑ d ∈ L.toFinset, P d := by
    rw [List.sum_toFinset _ nd]
    congr 1
    exact List.map_congr_left (fun d hd => pd_eq 9 d (h d hd).2)
  rw [hT, e, S]
  apply Finset.sum_le_sum_of_subset
  intro d hd
  exact Nat.mem_divisors.mpr ⟨(h d (List.mem_toFinset.mp hd)).1, by omega⟩

theorem record_of (n N T : ℕ) (hn : n = N + 1) (hT : T ≤ S n) (h : Cl N T [] 0) : recordAt n := by
  refine ⟨by omega, fun m hm hlt => ?_⟩
  have := h m hm (show 1 * m ≤ N by omega) (fun p hp _ => hp.two_le)
  rw [show sp [] * m = m from Nat.one_mul m] at this
  exact lt_of_lt_of_le this hT


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r5_0 : piece 99995 72038 [] 0 0x1b6ff6dffdbe1ffd9ff87ff6dfe3fe1c7ff6f87fb77fe1cfff69fe9fe1d7f871c7ff6f97f879fedc7bfe1c7bffdbe9fedeff879fe1c7cfffb71c76ffff6dfebfe1dffb71e7f871dbffe1c71da5ffff6fa7f879fe1e7f871dcf3ff871c7d3bffe1c71dbe97fffd8ffb7bfe1dcffe1c79fedc71ddefff871c793c9fff871c71daedffffdb7f8ff875fedc7dfe1c797ff871c793edfffb71c71e5ee2ffff871c71d3f12fffff6f8ffb7dfe1dff871e7f871c757bffe1c71e4eddffff871c71d4f3b60bfffffe1c71c71d2ec013fff82ff27ffffd87f8ff877fe1c77fe1c78fff871d753c3fff871c75dcedfffedc71c79d9cb9ff97c8002ff8017fffffff871c71c70384ffe1f03ffffdb7f87f871fedc73fe1df3fe1d77cffb71d77d9ffe1cfbdf43ff871cf7cbe7f2b927fffedc71c75c0e3f017e0703ffff = true := by decide +kernel
theorem v5 : 72038 ≤ S (10 ^ 5 - 4) := S_ge _ _ [1, 2, 3, 4, 6, 12, 13, 26, 39, 52, 78, 156, 641, 1282, 1923, 2564, 3846, 7692, 8333, 16666, 24999, 33332, 49998, 99996] (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rec5 : recordAt (10 ^ 5 - 4) := record_of _ 99995 72038 (by norm_num) v5 (piece_sound (by norm_num) r5_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r6_0 : piece 999995 631266 [] 1 0x6dbfc3fc3bff6e38ff0fb9ff0ebeeffdb8ebbedfff0ebce5f5fc3ffc3aefddfb7dfedf61ffffc38e7df17bf97df6ffeccfcbfffc39fbc3fadcfe6f7dbffa3eb9ff61fe7fff0e38e3ce871f85efa3fe90fde1fafc3e07fff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r6_1 : piece 999995 631266 [2] 1 0x6d3fdbaff0e7fc38e7fdb8e3b3ffc38efb6bfff0e38f3c9df6ffff6e38e3be9f6dffe4f3fff0e38e3e1fb7dcfd3ee77ffff0e38e38f471f917f857fdced151fffffcae67ee44482705fffffffffffdb8e38e38eb81c5fc0c1ffc7ed3fff027e07edf800ffffff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r6_2 : piece 999995 631266 [2, 2] 1 0x6df0ff0e7fc3cff0e3bff0e38f67ff0e38ee78e7fffc38e38eafbe37ffff0e38e38edf91ffdb7fcfffdb8e38e38ee5fdcee7fe3527ffa7e124d7ffffffffc38e38e38e07413fff6d7e1f9ff21c13fff83c01fffff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r6_3 : piece 999995 631266 [2, 2, 2] 0 0x6dbfd87ff6dfe1ffdbe1fedc7ff6dfe9fe1d7ff6f9ff879fe1c7ff6f97fb7bfe1d7f871c7ff6dfe7fe1e7fb71dff871e0fffdbe7fe1f7f877fe1c7cfff871c783fff63fe9fe1dff871ddffedc71dbffe1c71d83ffff6dfedfe1effb71dff871e3f7ff871c78fffb71c71daebfff6f97fb7bfe1dff871ebffedc71dcf3ff871c76fd73fffe1c71c76b85ffff6dfe5fe1dff871e7f871e3ffe1c71ebf27ffe1c71c793e9fff871c71e27f87dffffdbebfe1e7fb71eff871e4ffe1c71f4f3ffb71c71e4edbffff871c71f3eeff33ffff871c71c76bb4fff13fffff6f9ffb77fe1dff871e7fb71c76fcffe1c71e3f23ffff871c71e3fa7ee4ffffb71c71c76fb73fee791b7ffffff871c71c757b6ffea70bafffff6dfe9fe1d7fb71e7f871e4ffe1c71dbef7ffe1c71c78e7f23ffff871c71d4f27f5f8e7ffff871c71c76fa77f6dfffc9bf6fcffff871c71c71d1e9fedf77fe04fd45fffff = true := by decide +kernel
theorem h6_2 : Cl 999995 631266 [2, 2] 0 := cl_both 2 (by norm_num) (by decide +kernel) (piece_sound (by norm_num) r6_2) (piece_sound (by norm_num) r6_3)
theorem h6_1 : Cl 999995 631266 [2] 0 := cl_both 2 (by norm_num) (by decide +kernel) (piece_sound (by norm_num) r6_1) h6_2
theorem h6_0 : Cl 999995 631266 [] 0 := cl_both 2 (by norm_num) (by decide +kernel) (piece_sound (by norm_num) r6_0) h6_1
theorem v6 : 631266 ≤ S (10 ^ 6 - 4) := S_ge _ _ [1, 2, 3, 4, 6, 12, 167, 334, 499, 501, 668, 998, 1002, 1497, 1996, 2004, 2994, 5988, 83333, 166666, 249999, 333332, 499998, 999996] (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rec6 : recordAt (10 ^ 6 - 4) := record_of _ 999995 631266 (by norm_num) v6 h6_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r7_0 : piece 9999995 5603848 [] 1 0x6dbfc3fc38ff6e38ff0e79ff0eb9f3fc38efbec7ff0efcedff67ff0efbfa7f37d7fedf227fffc38efd3fe7dfe57bdcffb7dcfd89ffff0ebbf5fdfebebffa77f6f7fededfffb7da7ff71feffff0ebdfbc7e7f5f9e3ff9ddf77b9ff7bbff99dcfe4e2fbff6cdff87dffffc38e7bf17f6f9fd9eafeaffa7ef73bbff6dff9f3ffe4f737fdb5fb7d7fcbef97c93fffffdb8e38fbee871fa1d75f8bd76fafdbec7ff85c3e3f4fb7c75ff0387fb7c7fff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r7_1 : piece 9999995 5603848 [2] 2 0x1871c71c71dfa38e3f0b8e1741fffb6ff6fa413fffff80ff0ff03cfc0f3813f0381fffff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r7_2 : piece 9999995 5603848 [3, 2] 2 0x61c71c71dfa3aebf2bb5fa77f4bbffb7e3fdb33ff124994c277ffffffffffe5f6fb0fcfff4914c1286ffffffff8008006ffffff9d11b7ebf291001a57ffffffffffff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r7_3 : piece 9999995 5603848 [3, 3, 2] 1 0x6df0ff6e7fc38ff0e3cff6e38ed7ff0e3bee7ff0e38f3a7dafffdb8e38efa7e39ff6f99ffff0e38ebb1fb7f5f27fdb7f93e7fffc38e38ebb7d7edf71ffdb7fc9ff8fb7fb7da7fffffc38e38e3efaf1fb8ff8dffe39fb7dffd99fb7efe5f7e7fff = true := by decide +kernel
theorem h7_2 : Cl 9999995 5603848 [3, 2] 1 := cl_both 3 (by norm_num) (by decide +kernel) (piece_sound (by norm_num) r7_2) (piece_sound (by norm_num) r7_3)
theorem h7_1 : Cl 9999995 5603848 [2] 1 := cl_both 3 (by norm_num) (by decide +kernel) (piece_sound (by norm_num) r7_1) h7_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r7_4 : piece 9999995 5603848 [2, 2] 2 0x1b71c71c71c71c8ef87c0effe30fd3eff0faadffffec763817ffc173fe06fc6f2107fffffff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r7_5 : piece 9999995 5603848 [3, 2, 2] 1 0x1b7c3fc3dff6e3bff0e3b5ffc38e3d7ffdb8e38edf6dffffc38e38f1bfdb7ffff0e38e39f678dffdb7fb7e7fffdb8e38e3dedcbff73cbff727edf4fbfffff0e38e38efc7e473ffe49fb9e7fdc7fb9fb9e39fffffc38e38e38f3c5db7ff77b7ff927f1f71feaf73ffff4e7edf9f97e78e468bfffffffff = true := by decide +kernel
theorem h7_4 : Cl 9999995 5603848 [2, 2] 1 := cl_both 3 (by norm_num) (by decide +kernel) (piece_sound (by norm_num) r7_4) (piece_sound (by norm_num) r7_5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r7_6 : piece 9999995 5603848 [2, 2, 2] 1 0x1b6ff3ff0ebfc38effc38edfff0e38f2773fff0e38e3c9e37ffff0e38e3c9dc7ff6fc6dbffffffc38e38e3c93f927f23fff71fee7bffff0e38e38e3b7e39ff76ff279ff53c9fb9e39e7fffff6e38e38e38f1f6fc7ff8dcffd7e7fdb7fcbe7ed79e43bcffffffc38e38e38e383ef33bfdbee7e1f7a5ffffc3edbffa2ffabffff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r7_7 : piece 9999995 5603848 [2, 2, 2, 2] 1 0x1b7d7fdbcff0effc38f3fdb8e3c7ffc38e3c7e4bffff0e38e3c9e4ff4ee7fffc38e38e3c9e49ffb3b9e7fffc38e38e3c93f93c927fff91cffb93f9ffff0e38e38e3b7e37ff927ee79ff8fbbdfedf69f9fffffc38e38e38e3b77f6e7fdbbfa7c3f3ffd8de7ea78fffff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r7_8 : piece 9999995 5603848 [2, 2, 2, 2, 2] 1 0x1b6ff2ff0fbfdb8f7fc38f1fff0e38fa773fff6e38e3dcff72ffffc38e38f2793f6fc936ffffffc38e38e3c93fb3c93ffe39fb9effffdb8e38e38ee773f77c9ff92fedf4fcfffff0e38e38e3b5e3fdc9fabeffdbbf8be7fff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r7_9 : piece 9999995 5603848 [2, 2, 2, 2, 2, 2] 1 0x1b2ff4ff0effc38effdb8e3b7efff0e38ee7b3fff0e38e3d93f724fffff6e38e38f1f967fdbbfc9ffff0e38e38ee773c9ff6dff2f9ffff0e38e38e395e2dff8fbfd8bf8ddffff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r7_10 : piece 9999995 5603848 [2, 2, 2, 2, 2, 2, 2] 0 0x1b7dbfdbe1ffdb7f87ff6f87f871ffd8ffb77fe1d7ff6dfe7fe1cffb71d7ff6f9ffb79fe1d7f871d7ff63fe9fe1dff871dff871d8fffdb7fb7f87dfedc79fe1c76fff871c7affff6f9ffb7dfe1dff871dbffedc71dbffe1c71caebfff6dfedfe1dff871eff871e4ffe1c71e39fff871c71caeffff6f9ff877fe1dff871ecffe1c71e4ffedc71c793b73fffe1c71c76dfeffff63fedd7f877fe1c77fedc71ebffe1c71f3ee7ffe1c71c773b93fffedc71c71caedfe8f7ffff6dfe5fe1dffb71dff871e3ffe1c71d3f1fffedc71c797b93fffe1c71c7927f9f73fffe1c71c71cbedfe1f6fffffdbedfe1e7f877fe1c76fff871c793ff871c7b3c73fffe1c71c7927f9f73fffe1c71c71ddf23ffb8ff93fffe1c71c71dd5fb6ffe1f6fffff = true := by decide +kernel
theorem h7_9 : Cl 9999995 5603848 [2, 2, 2, 2, 2, 2] 0 := cl_both 2 (by norm_num) (by decide +kernel) (piece_sound (by norm_num) r7_9) (piece_sound (by norm_num) r7_10)
theorem h7_8 : Cl 9999995 5603848 [2, 2, 2, 2, 2] 0 := cl_both 2 (by norm_num) (by decide +kernel) (piece_sound (by norm_num) r7_8) h7_9
theorem h7_7 : Cl 9999995 5603848 [2, 2, 2, 2] 0 := cl_both 2 (by norm_num) (by decide +kernel) (piece_sound (by norm_num) r7_7) h7_8
theorem h7_6 : Cl 9999995 5603848 [2, 2, 2] 0 := cl_both 2 (by norm_num) (by decide +kernel) (piece_sound (by norm_num) r7_6) h7_7
theorem h7_5 : Cl 9999995 5603848 [2, 2] 0 := cl_both 2 (by norm_num) (by decide +kernel) h7_4 h7_6
theorem h7_3 : Cl 9999995 5603848 [2] 0 := cl_both 2 (by norm_num) (by decide +kernel) h7_1 h7_5
theorem h7_0 : Cl 9999995 5603848 [] 0 := cl_both 2 (by norm_num) (by decide +kernel) (piece_sound (by norm_num) r7_0) h7_3
theorem v7 : 5603848 ≤ S (10 ^ 7 - 4) := S_ge _ _ [1, 2, 3, 4, 6, 12, 191, 382, 573, 764, 1146, 2292, 4363, 8726, 13089, 17452, 26178, 52356, 833333, 1666666, 2499999, 3333332, 4999998, 9999996] (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rec7 : recordAt (10 ^ 7 - 4) := record_of _ 9999995 5603848 (by norm_num) v7 h7_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r8_0 : piece 99999995 50294844 [] 2 0x1871c71d7438fd2f38fd5ebcfd0ebcbfb1c7fd2ebd7d8ffe7df6bfedfa3f63ffc0e1f1fa5df03aff81c3eff0ba8bfff80ff0fc8fffdbe3803f83ffff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r8_1 : piece 99999995 50294844 [3] 2 0x61cf7e74fafd2f7cfe6fb7edf5ff77e5fdbeffb7c7ffdaf6ff6f9bfeef927fe3f7fedf77bfdbefffd2e54ff96ff2bdffb6ff73bfdbe94f3fff83cbfcdeff6f93cc3fffff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r8_2 : piece 99999995 50294844 [3, 3] 2 0x6dc75dfaff73e5ff97ef6ffebf77f6fafff776fafff8bbedf93ff5f8ffdbbffb7ebfdbf5ffff53b4fff1f6ffe1f77f6dfee79ffe5f6fdfdbefbfff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r8_3 : piece 99999995 50294844 [3, 3, 3] 1 0x6dbfc3fc38ff0e38ff0ef8ff0efbeffc38efbe4fff0efbedfec3fffc3befce5f7fb7c97ffff0e3befe7f7ee773fe4f6ff65ffffdb8efdf5fdfe9ebffb9dbff3f1fffb5c3edffdb7f97dffffc3bf7bf5fdfe9f5ff5ff95dcfdbeeffddf67ffb7dcfdbedffc3e5bff87e7fffc38ebbf5f9fd7efb3feefb7efecffc9eeeff6fe9e5fffafbdfbddfffb7c3edffdb7fb9dffcbe67bf99dffff = true := by decide +kernel
theorem h8_2 : Cl 99999995 50294844 [3, 3] 1 := cl_both 3 (by norm_num) (by decide +kernel) (piece_sound (by norm_num) r8_2) (piece_sound (by norm_num) r8_3)
theorem h8_1 : Cl 99999995 50294844 [3] 1 := cl_both 3 (by norm_num) (by decide +kernel) (piece_sound (by norm_num) r8_1) h8_2
theorem h8_0 : Cl 99999995 50294844 [] 1 := cl_both 3 (by norm_num) (by decide +kernel) (piece_sound (by norm_num) r8_0) h8_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r8_4 : piece 99999995 50294844 [2] 2 0x6dc71c71c71c7638fd8e38e3f0b81f87c2ff81e01ff4bbffb43bfdce80dfffd0efb8975ffff803f0f802ffe7fc0ec3fc09fb9fffc3e04fc0effe00f3f938007ffffff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r8_5 : piece 99999995 50294844 [3, 2] 4 0x37cbe9dfff6f97dff1f73ffd47fb85344928a2c9dfffffffffffffa457fd4e92448209dfffd1292ffffffffffff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r8_6 : piece 99999995 50294844 [7, 3, 2] 3 0x5f6ff6dfe5f7ff4dff277fb7dffdbedfeef6a77ffe576e7fd15dfee753ffff = true := by decide +kernel
theorem h8_5 : Cl 99999995 50294844 [3, 2] 3 := cl_both 7 (by norm_num) (by decide +kernel) (piece_sound (by norm_num) r8_5) (piece_sound (by norm_num) r8_6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r8_7 : piece 99999995 50294844 [5, 3, 2] 2 0x61c71c71d7a3f638fe8efdf3f = true := by decide +kernel
theorem h8_6 : Cl 99999995 50294844 [3, 2] 2 := cl_both 5 (by norm_num) (by decide +kernel) h8_5 (piece_sound (by norm_num) r8_7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r8_8 : piece 99999995 50294844 [3, 3, 2] 2 0x1871c71c79f0e3f6fdf7cfdb8ffedf73ff24fdbedf7fff1cfe49fcfdbf3c9ffedf8fbfd5efcfdbedc9ffedc9ff8e7efffff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r8_9 : piece 99999995 50294844 [3, 3, 3, 2] 2 0x1871c71d7df3f7dfdbedcffb73f6fbffb9ddf3f6fc93fff97dbfdbecbefffcbedcffa7dffff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r8_10 : piece 99999995 50294844 [3, 3, 3, 3, 2] 1 0x1b7c3fdb8ff0e7fc38effdb8e3a3ffc38efa7dfff0e38f3b7dbfffc38e38f7b7db9ff2fbfffc38e3aec7edbfdb9ff6fb7ffff0e38e3af1f5fa7db7ff71fedf7ff73b9fa7d39fffffc38e38ebe1fb7f75fb73f6dffdb9fb73f53cfff4fb7dfe5f7dffff = true := by decide +kernel
theorem h8_9 : Cl 99999995 50294844 [3, 3, 3, 2] 1 := cl_both 3 (by norm_num) (by decide +kernel) (piece_sound (by norm_num) r8_9) (piece_sound (by norm_num) r8_10)
theorem h8_8 : Cl 99999995 50294844 [3, 3, 2] 1 := cl_both 3 (by norm_num) (by decide +kernel) (piece_sound (by norm_num) r8_8) h8_9
theorem h8_7 : Cl 99999995 50294844 [3, 2] 1 := cl_both 3 (by norm_num) (by decide +kernel) h8_6 h8_8
theorem h8_4 : Cl 99999995 50294844 [2] 1 := cl_both 3 (by norm_num) (by decide +kernel) (piece_sound (by norm_num) r8_4) h8_7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r8_11 : piece 99999995 50294844 [2, 2] 2 0x1871c71c71c71d703be1f6ffe1f6fbfdaf207ffffb93f73bbff6fcf44ee7fffe0703bfc4f380ff0ec725fffffffc3e1f027ff8037fc0bfc9e1ffffff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r8_12 : piece 99999995 50294844 [3, 2, 2] 4 0x39dbee4fff8fb73fedbbfffdaefc6db49adfffffffb89ffe27dfe177d47fffff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r8_13 : piece 99999995 50294844 [7, 3, 2, 2] 3 0x27db7ff8e7ed4bfcfff6fc7fb7db7fc7ddffffe471fffb9dcf7fedf6fbfe377ffff = true := by decide +kernel
theorem h8_12 : Cl 99999995 50294844 [3, 2, 2] 3 := cl_both 7 (by norm_num) (by decide +kernel) (piece_sound (by norm_num) r8_12) (piece_sound (by norm_num) r8_13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r8_14 : piece 99999995 50294844 [5, 3, 2, 2] 2 0x61c71c71c71f0e3f = true := by decide +kernel
theorem h8_13 : Cl 99999995 50294844 [3, 2, 2] 2 := cl_both 5 (by norm_num) (by decide +kernel) h8_12 (piece_sound (by norm_num) r8_14)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r8_15 : piece 99999995 50294844 [3, 3, 2, 2] 2 0x1871c71c71c7638fe3f1cffc727fe4f3ff1bfe4f3f93cee37ff927edf9ffffb9dcfdcf25fff8fc8fcffc6fcfe5f3ffff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r8_16 : piece 99999995 50294844 [3, 3, 3, 2, 2] 2 0x61c71c71c7a38fdcedbffc9dcf3fee793f723ffc73f73cffff1cfe47fb9e7fdbf3c73ffff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r8_17 : piece 99999995 50294844 [3, 3, 3, 3, 2, 2] 1 0x6dbfd7fc3aff6e3bff0e3b7ffc38e3b7ffdb8e38edf6dffffc38e38f1cfdb7ffff0e38e39ee791ffdc7fb7dffffdb8e38e3dedbfdcf1b6fffff6e7edf6fbfffff0e38e38f7b7e38fffdb9fb9e7fe37fb9e7f2771cffffff = true := by decide +kernel
theorem h8_16 : Cl 99999995 50294844 [3, 3, 3, 2, 2] 1 := cl_both 3 (by norm_num) (by decide +kernel) (piece_sound (by norm_num) r8_16) (piece_sound (by norm_num) r8_17)
theorem h8_15 : Cl 99999995 50294844 [3, 3, 2, 2] 1 := cl_both 3 (by norm_num) (by decide +kernel) (piece_sound (by norm_num) r8_15) h8_16
theorem h8_14 : Cl 99999995 50294844 [3, 2, 2] 1 := cl_both 3 (by norm_num) (by decide +kernel) h8_13 h8_15
theorem h8_11 : Cl 99999995 50294844 [2, 2] 1 := cl_both 3 (by norm_num) (by decide +kernel) (piece_sound (by norm_num) r8_11) h8_14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r8_18 : piece 99999995 50294844 [2, 2, 2] 2 0x1b71c71c71c71c707bed3fdcffb5dbfdcf3fe2777f6fc73cfff2fb97fef797dfffe270fb9ff6f7f2cfff77bf6dfe45fffff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r8_19 : piece 99999995 50294844 [3, 2, 2, 2] 2 0x1871c71c71c79db9fb9e3ffc93f95ff2f9ffee37ff93dfdcf3b9e4bffffb8ff6fdfebf3caa79fffdcf139fb9e7ffb93f4bcf3ffff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r8_20 : piece 99999995 50294844 [3, 3, 2, 2, 2] 2 0x61c71c71c79ddf24ffb97f73cffb73f93cbff93c9fc93f93dffff6793f925ffb8ff97ffdcf1f9fc9e5bfffff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r8_21 : piece 99999995 50294844 [3, 3, 3, 2, 2, 2] 2 0x6dc71c71c75e39fc9e5affffc92ffe59fcb3fffb73f93cfdbf3d8e79fffff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r8_22 : piece 99999995 50294844 [3, 3, 3, 3, 2, 2, 2] 1 0x6cffc7fc3aff0e3cff6e38edfff0e38f23fffc38e38f27924fffff6e38e38f1f8e7fe4f27fffc38e38e3c73f93cbff6dfee77ffff0e38e38ebc9e49ff927f67924ffffe4f27f278e7bfffff = true := by decide +kernel
theorem h8_21 : Cl 99999995 50294844 [3, 3, 3, 2, 2, 2] 1 := cl_both 3 (by norm_num) (by decide +kernel) (piece_sound (by norm_num) r8_21) (piece_sound (by norm_num) r8_22)
theorem h8_20 : Cl 99999995 50294844 [3, 3, 2, 2, 2] 1 := cl_both 3 (by norm_num) (by decide +kernel) (piece_sound (by norm_num) r8_20) h8_21
theorem h8_19 : Cl 99999995 50294844 [3, 2, 2, 2] 1 := cl_both 3 (by norm_num) (by decide +kernel) (piece_sound (by norm_num) r8_19) h8_20
theorem h8_18 : Cl 99999995 50294844 [2, 2, 2] 1 := cl_both 3 (by norm_num) (by decide +kernel) (piece_sound (by norm_num) r8_18) h8_19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r8_23 : piece 99999995 50294844 [2, 2, 2, 2] 2 0x61c71c71c71c70bbf1f9fb6ff6fcdfff1bfdb7fcfe3f1fff87dcfe5f3f53cf2cfdcebffff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r8_24 : piece 99999995 50294844 [3, 2, 2, 2, 2] 2 0x1b71c71c71c71dcf24ffc93f93c7fff1cfddf7f93cb2ffdbbfbbe7ffff6fb3f93c93f93cfff6fb93f6fdffb9e4f7ffff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r8_25 : piece 99999995 50294844 [3, 3, 2, 2, 2, 2] 2 0x61c71c71c77e4f24ffd9e4ffc9d4f24fff924ffc9e49ffffc92ffe4f3f8fdf2cbfffff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r8_26 : piece 99999995 50294844 [3, 3, 3, 2, 2, 2, 2] 1 0x6df2ff0fbfc3bff0e3bff0e38f27ff0e38f27727fffc38e38f1cfe39ffff0e38e38f27927fe49fd9ffff0e38e38f24fdb9fb9e4bfffe4bfc8ff9ffff0e38e38e3c9e4f27fe4bfb9e7fe4bfc9eff2793c9fffff = true := by decide +kernel
theorem h8_25 : Cl 99999995 50294844 [3, 3, 2, 2, 2, 2] 1 := cl_both 3 (by norm_num) (by decide +kernel) (piece_sound (by norm_num) r8_25) (piece_sound (by norm_num) r8_26)
theorem h8_24 : Cl 99999995 50294844 [3, 2, 2, 2, 2] 1 := cl_both 3 (by norm_num) (by decide +kernel) (piece_sound (by norm_num) r8_24) h8_25
theorem h8_23 : Cl 99999995 50294844 [2, 2, 2, 2] 1 := cl_both 3 (by norm_num) (by decide +kernel) (piece_sound (by norm_num) r8_23) h8_24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r8_27 : piece 99999995 50294844 [2, 2, 2, 2, 2] 2 0x61c71c71c71c773b7fb9dbf3fedbfe3f7f53df7fed5fdbf7f73bf6bfedefffff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r8_28 : piece 99999995 50294844 [3, 2, 2, 2, 2, 2] 2 0x61c71c71c71dbeddffb93f93cffb9e4f3f964ffcb3f97dfffedcfddf2fbff6fc73ff65bfffff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r8_29 : piece 99999995 50294844 [3, 3, 2, 2, 2, 2, 2] 2 0x61c71c71c7927f67924ffff24fedf24bffffd93f97dfe4f24bff72fef79fffff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r8_30 : piece 99999995 50294844 [3, 3, 3, 2, 2, 2, 2, 2] 1 0x6dbfd3fc3bff6e3bff0e3c7ffc38e3c73fff6e38e3d9e49ffff0e38e3c9e5bff73b9ffff0e38e38f54fecf24fff727ee7bffff0e38e38e3b7e39ff8e7f279ff8fc9fc72ffddf7ffff = true := by decide +kernel
theorem h8_29 : Cl 99999995 50294844 [3, 3, 2, 2, 2, 2, 2] 1 := cl_both 3 (by norm_num) (by decide +kernel) (piece_sound (by norm_num) r8_29) (piece_sound (by norm_num) r8_30)
theorem h8_28 : Cl 99999995 50294844 [3, 2, 2, 2, 2, 2] 1 := cl_both 3 (by norm_num) (by decide +kernel) (piece_sound (by norm_num) r8_28) h8_29
theorem h8_27 : Cl 99999995 50294844 [2, 2, 2, 2, 2] 1 := cl_both 3 (by norm_num) (by decide +kernel) (piece_sound (by norm_num) r8_27) h8_28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r8_31 : piece 99999995 50294844 [2, 2, 2, 2, 2, 2] 2 0x1871c71c71c74bb77fedbfc2f3fedfb3fafb17cfffe9f6fcfdabfabe7fff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r8_32 : piece 99999995 50294844 [3, 2, 2, 2, 2, 2, 2] 2 0x1b71c71c71c76e7ee793ff259ff6e7f3ff1cfe4eeffdcefb8f79fffff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r8_33 : piece 99999995 50294844 [3, 3, 2, 2, 2, 2, 2, 2] 1 0x6cbfdbcff0effc38f3fdb8e3d7ffc38e3c7e4fffc38e38f6cfe493ffffdb8e38e3dbe49ff76ff27fffc38e38e3c93f567f24bfffe493feef9ffff0e38e38e3cbe4bff92ff2fbff73ebeff27927f27dfffff = true := by decide +kernel
theorem h8_32 : Cl 99999995 50294844 [3, 2, 2, 2, 2, 2, 2] 1 := cl_both 3 (by norm_num) (by decide +kernel) (piece_sound (by norm_num) r8_32) (piece_sound (by norm_num) r8_33)
theorem h8_31 : Cl 99999995 50294844 [2, 2, 2, 2, 2, 2] 1 := cl_both 3 (by norm_num) (by decide +kernel) (piece_sound (by norm_num) r8_31) h8_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r8_34 : piece 99999995 50294844 [2, 2, 2, 2, 2, 2, 2] 2 0x1871c71c71c76fb9dcffb73f73b7e7ff87ddfdcf6ffff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r8_35 : piece 99999995 50294844 [3, 2, 2, 2, 2, 2, 2, 2] 1 0x1b7cbfc3eff0effc38f1fff0e38f27ff6e38e3d9e39ffff0e38e3d93f73d9ffff0e38e38f678e7fdb9fb9e7fffdb8e38e38f23bff8e7f279ff92ff24fe4f7ffffc38e38e38ee78e3fff927ee79ffafdbfb9e5dfffff = true := by decide +kernel
theorem h8_34 : Cl 99999995 50294844 [2, 2, 2, 2, 2, 2, 2] 1 := cl_both 3 (by norm_num) (by decide +kernel) (piece_sound (by norm_num) r8_34) (piece_sound (by norm_num) r8_35)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r8_36 : piece 99999995 50294844 [2, 2, 2, 2, 2, 2, 2, 2] 1 0x6dbfcbfc3bff0e3bff0e3c9ffc38e3c73fff0e38e3c9edfeb9ffff0e38e3b9e5fecf27fffc38e38e3c9e4f23fff927f279ffff0e38e38e3bbe49ff72ff27fdd9fb7e4bfffffc38e38e38f1f8ff8dfedf7ff0fbbfb9dffff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r8_37 : piece 99999995 50294844 [2, 2, 2, 2, 2, 2, 2, 2, 2] 1 0x1b7cffdbaff0effc38f3fdb8e3c9ffc38e3d7db7ffff0e38e3dba7fe49ffff6e38e38f278e7fe5ee79ffff0e38e38ee773b9ff96bffc7e7fffc38e38e38ed78ff92fedffddbfd7dffff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r8_38 : piece 99999995 50294844 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2] 1 0x6df2ff0fbfdb8effc38f27ff0e38f27ff6e38e3bbe76dffffc38e38f2793fd3c9ffff0e38e38ee78e7fdb9fc7e7fffdb8e38e38edafe27ff4fb4bffff = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r8_39 : piece 99999995 50294844 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] 0 0x6df6dffdbe1ffd87f87ff6dfe3fe1c7ff6fa7fb77fe1d7ff6bfe7fe1d7f871c7ff6fb7f879fedc79fe1c75ffdbe3fedd7f877fe1c79fedc71d8fffdb7fa7f877fedc77fe1c76fff871c78ffff6fa7f87dfe1dff871e7f871c76fff871c72bbfffd97fb7dfe1dff871e7fb71c793ff871c7717ffe1c71c76bbfffdb7faff877fedc77fe1c793ff871c7927ffedc71c777c6ffffe1c71c771feffff6f97fb7dfe1dff871dff871c793ff871c793c73fffe1c71c773c93fffe1c71c71d2efb5ffff67fedfe1dff871dff871e3ffe1c71e39fff871c71e4f1cffffb71c71c771bffcbdcffff871c71c74bbedf6fffff = true := by decide +kernel
theorem h8_38 : Cl 99999995 50294844 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2] 0 := cl_both 2 (by norm_num) (by decide +kernel) (piece_sound (by norm_num) r8_38) (piece_sound (by norm_num) r8_39)
theorem h8_37 : Cl 99999995 50294844 [2, 2, 2, 2, 2, 2, 2, 2, 2] 0 := cl_both 2 (by norm_num) (by decide +kernel) (piece_sound (by norm_num) r8_37) h8_38
theorem h8_36 : Cl 99999995 50294844 [2, 2, 2, 2, 2, 2, 2, 2] 0 := cl_both 2 (by norm_num) (by decide +kernel) (piece_sound (by norm_num) r8_36) h8_37
theorem h8_35 : Cl 99999995 50294844 [2, 2, 2, 2, 2, 2, 2] 0 := cl_both 2 (by norm_num) (by decide +kernel) h8_34 h8_36
theorem h8_33 : Cl 99999995 50294844 [2, 2, 2, 2, 2, 2] 0 := cl_both 2 (by norm_num) (by decide +kernel) h8_31 h8_35
theorem h8_30 : Cl 99999995 50294844 [2, 2, 2, 2, 2] 0 := cl_both 2 (by norm_num) (by decide +kernel) h8_27 h8_33
theorem h8_26 : Cl 99999995 50294844 [2, 2, 2, 2] 0 := cl_both 2 (by norm_num) (by decide +kernel) h8_23 h8_30
theorem h8_22 : Cl 99999995 50294844 [2, 2, 2] 0 := cl_both 2 (by norm_num) (by decide +kernel) h8_18 h8_26
theorem h8_17 : Cl 99999995 50294844 [2, 2] 0 := cl_both 2 (by norm_num) (by decide +kernel) h8_11 h8_22
theorem h8_10 : Cl 99999995 50294844 [2] 0 := cl_both 2 (by norm_num) (by decide +kernel) h8_4 h8_17
theorem h8_3 : Cl 99999995 50294844 [] 0 := cl_both 2 (by norm_num) (by decide +kernel) h8_0 h8_10
theorem v8 : 50294844 ≤ S (10 ^ 8 - 4) := S_ge _ _ [1, 2, 3, 4, 6, 12, 1667, 3334, 4999, 5001, 6668, 9998, 10002, 14997, 19996, 20004, 29994, 59988, 8333333, 16666666, 24999999, 33333332, 49999998, 99999996] (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rec8 : recordAt (10 ^ 8 - 4) := record_of _ 99999995 50294844 (by norm_num) v8 h8_3
end A093R4

theorem OMA.solution : OMA.R_oeis_a093811_R2_H2_R1_H2_R1_H1_R2.H1 := by
  intro K h5 h8
  interval_cases K
  · exact A093R4.rec5
  · exact A093R4.rec6
  · exact A093R4.rec7
  · exact A093R4.rec8
