import OMAStatements.S_mo_221409
import Mathlib


namespace OMA.Aux221409

def lv (N : ℕ) (x : ℕ) (y : ℕ) : ℕ :=
  if hx : x < N then
    Nat.rec (motive := fun _ => ℕ) (x + 1)
      (fun _ acc => if h : x < acc ∧ acc ≤ N then lv N acc (x + 1) else 0) (y - 1)
  else y
termination_by N - x
decreasing_by omega

theorem lv_ge {N x : ℕ} (h : N ≤ x) (y : ℕ) : lv N x y = y := by
  rw [lv]; simp [show ¬ x < N by omega]

theorem lv_one {N x : ℕ} (h : x < N) : lv N x 1 = x + 1 := by
  rw [lv]; simp [h]

theorem lv_succ {N x y : ℕ} (h : x < N) (hy : 1 ≤ y) :
    lv N x (y + 1) = if x < lv N x y ∧ lv N x y ≤ N then lv N (lv N x y) (x + 1) else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, y = k + 1 := ⟨y - 1, by omega⟩
  conv_lhs => rw [lv]
  conv_rhs => rw [lv]
  simp [h]


theorem lv_range (N : ℕ) : ∀ x, x < N → ∀ y, 1 ≤ y → x < lv N x y ∧ lv N x y ≤ N := by
  intro x
  induction' hk : N - x using Nat.strong_induction_on with k ih generalizing x
  intro hx y hy
  induction y with
  | zero => omega
  | succ y ihy =>
    rcases Nat.eq_zero_or_pos y with rfl | hy'
    · rw [lv_one hx]; omega
    · rw [lv_succ hx hy']
      obtain ⟨h1, h2⟩ := ihy hy'
      rw [if_pos ⟨h1, h2⟩]
      rcases lt_or_eq_of_le h2 with h3 | h3
      · have := ih (N - lv N x y) (by omega) (lv N x y) rfl h3 (x + 1) (by omega)
        omega
      · rw [h3, lv_ge le_rfl]; omega

theorem lv_rec {N x y : ℕ} (h : x < N) (hy : 1 ≤ y) :
    lv N x (y + 1) = lv N (lv N x y) (x + 1) := by
  rw [lv_succ h hy, if_pos (lv_range N x h y hy)]

theorem lv_periodic {N x p : ℕ} (h : x < N) (hp : 1 ≤ p) (hN : lv N x p = N) :
    ∀ y, 1 ≤ y → lv N x (y + p) = lv N x y := by
  intro y hy
  induction y with
  | zero => omega
  | succ y ihy =>
    rcases Nat.eq_zero_or_pos y with rfl | hy'
    · rw [show 0 + 1 + p = p + 1 by omega, lv_rec h hp, hN, lv_ge le_rfl, lv_one h]
    · rw [show y + 1 + p = (y + p) + 1 by omega, lv_rec h (by omega), ihy hy', lv_rec h hy']

def pr (N z : ℕ) : ℕ := (z - 1) % N + 1

def HP (N : ℕ) : Prop := ∀ x, 1 ≤ x → x ≤ N → lv N x N = N

theorem pr_le {N z : ℕ} (hN : 0 < N) : 1 ≤ pr N z ∧ pr N z ≤ N := by
  unfold pr; have := Nat.mod_lt (z - 1) hN; omega

theorem pr_eq_self {N z : ℕ} (h1 : 1 ≤ z) (h2 : z ≤ N) : pr N z = z := by
  unfold pr; rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem pr_add {N z : ℕ} (h1 : 1 ≤ z) : pr N (z + N) = pr N z := by
  unfold pr; rw [show z + N - 1 = z - 1 + N by omega, Nat.add_mod_right]

theorem pr_succ {N z : ℕ} (hN : 0 < N) (h1 : 1 ≤ z) :
    pr N (z + 1) = if pr N z < N then pr N z + 1 else 1 := by
  unfold pr
  have := Nat.mod_lt (z - 1) hN
  rw [show z + 1 - 1 = (z - 1) + 1 by omega]
  split_ifs with h
  · rw [Nat.add_mod, Nat.mod_eq_of_lt (a := 1) (by omega)]
    rw [Nat.mod_eq_of_lt (by omega)]
  · have h' : (z - 1) % N = N - 1 := by omega
    rw [Nat.add_mod, h']
    rcases Nat.lt_or_ge 1 N with h2 | h2
    · rw [Nat.mod_eq_of_lt (a := 1) h2, show N - 1 + 1 = N by omega, Nat.mod_self]
    · have : N = 1 := by omega
      subst this; simp

theorem lv_pr {N x y : ℕ} (hH : HP N) (hx1 : 1 ≤ x) (hx : x < N) (hy : 1 ≤ y) :
    lv N x y = lv N x (pr N y) := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
  rcases le_or_gt y N with h | h
  · rw [pr_eq_self hy h]
  · have e := lv_periodic hx (by omega) (hH x hx1 hx.le) (y - N) (by omega)
    rw [show y - N + N = y by omega] at e
    rw [e, ih (y - N) (by omega) (by omega)]
    rw [← pr_add (N := N) (z := y - N) (by omega), show y - N + N = y by omega]


theorem lv_hom {N : ℕ} (hN : 0 < N) (hH : HP N) :
    ∀ x, 1 ≤ x → x ≤ 2 * N → ∀ y, 1 ≤ y →
      pr N (lv (2 * N) x y) = lv N (pr N x) (pr N y) := by
  intro x
  induction' hk : 2 * N - x using Nat.strong_induction_on with k ih generalizing x
  intro hx1 hx2 y hy
  rcases eq_or_lt_of_le hx2 with rfl | hx
  · rw [lv_ge le_rfl, show pr N (2 * N) = N by unfold pr; rw [show 2 * N - 1 = (N - 1) + N by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega, lv_ge le_rfl]
  have hu := pr_le (N := N) (z := x) hN
  induction y with
  | zero => omega
  | succ y ihy =>
    rcases Nat.eq_zero_or_pos y with rfl | hy'
    · rw [lv_one hx, pr_succ hN hx1, show pr N (0 + 1) = 1 by unfold pr; simp]
      split_ifs with h
      · rw [lv_one h]
      · rw [show pr N x = N by omega, lv_ge le_rfl]
    · rw [lv_rec hx hy']
      have hr := lv_range (2 * N) x hx y hy'
      rw [ih (2 * N - lv (2 * N) x y) (by omega) _ rfl (by omega) hr.2 (x + 1) (by omega),
        ihy hy', pr_succ hN hx1, pr_succ hN hy']
      have hw := pr_le (N := N) (z := y) hN
      split_ifs with h1 h2 h2
      · rw [lv_rec h1 hw.1]
      · rw [show pr N y = N by omega, hH _ hu.1 hu.2, lv_ge le_rfl, lv_one h1]
      · rw [show pr N x = N by omega, lv_ge le_rfl, lv_one h2, lv_ge le_rfl]
      · rw [show pr N x = N by omega, lv_ge le_rfl, show pr N y = N by omega, lv_ge le_rfl]

theorem lv_mul_top {M x p : ℕ} (h : x < M) (hp : 1 ≤ p) (hM : lv M x p = M) :
    ∀ k, 1 ≤ k → lv M x (k * p) = M := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ihk =>
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · simpa using hM
    · rw [Nat.succ_mul, lv_periodic h hp hM _ (by nlinarith), ihk hk']

theorem lv_dvd {M x p : ℕ} (h : x < M) (hp : 1 ≤ p) (hM : lv M x p = M)
    (hmin : ∀ y, 1 ≤ y → y < p → lv M x y ≠ M) : ∀ y, 1 ≤ y → lv M x y = M → p ∣ y := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
  intro hy hyM
  rcases lt_trichotomy y p with h1 | rfl | h1
  · exact absurd hyM (hmin y hy h1)
  · exact dvd_rfl
  · have e := lv_periodic h hp hM (y - p) (by omega)
    rw [show y - p + p = y by omega] at e
    have := ih (y - p) (by omega) (by omega) (by rw [← e, hyM])
    have := (Nat.dvd_add_right this).2 (dvd_refl p)
    rwa [show y - p + p = y by omega] at this

theorem lv_upper {N : ℕ} (hN : 0 < N) (hH : HP N) {b : ℕ} (hb1 : 1 ≤ b) (hb : b < N)
    {z : ℕ} (hz : 1 ≤ z) : lv (2 * N) (N + b) z = N + lv N b (pr N z) := by
  have e := lv_hom hN hH (N + b) (by omega) (by omega) z hz
  have r := lv_range (2 * N) (N + b) (by omega) z hz
  have : pr N (N + b) = b := by
    rw [add_comm, pr_add hb1, pr_eq_self hb1 hb.le]
  rw [this] at e
  rw [← e]
  unfold pr
  rw [show lv (2 * N) (N + b) z - 1 = (lv (2 * N) (N + b) z - 1 - N) + N by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

theorem HP_double {N : ℕ} (hN : 0 < N) (hH : HP N) : HP (2 * N) := by
  intro x hx1 hx2
  rcases eq_or_lt_of_le hx2 with rfl | hx
  · exact lv_ge le_rfl _
  have hu := pr_le (N := N) (z := x) hN
  set u := pr N x with hu_def
  have hex : ∃ p, 1 ≤ p ∧ lv N u p = N := ⟨N, hN, hH u hu.1 hu.2⟩
  classical
  let p := Nat.find hex
  have hp : 1 ≤ p ∧ lv N u p = N := Nat.find_spec hex
  have hmin : ∀ y, 1 ≤ y → y < p → lv N u y ≠ N := fun y hy hyp h =>
    Nat.find_min hex hyp ⟨hy, h⟩
  have hpN : p ∣ N := by
    rcases eq_or_lt_of_le hu.2 with h | h
    · -- identity row: p = N
      have : p = N := by
        rw [h, lv_ge le_rfl] at hp
        exact hp.2
      rw [this]
    · exact lv_dvd h hp.1 hp.2 hmin N hN (hH u hu.1 hu.2)
  obtain ⟨k, hk⟩ := hpN
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; omega
    · exact h
  have e := lv_hom hN hH x hx1 hx2 p hp.1
  rw [pr_eq_self hp.1 (by rw [hk]; nlinarith), hp.2] at e
  have r := lv_range (2 * N) x hx p hp.1
  have hc : lv (2 * N) x p = N ∨ lv (2 * N) x p = 2 * N := by
    unfold pr at e
    have := Nat.mod_lt (lv (2 * N) x p - 1) hN
    rcases lt_or_ge (lv (2 * N) x p) (N + 1) with h | h
    · rw [Nat.mod_eq_of_lt (by omega)] at e; omega
    · rw [show lv (2 * N) x p - 1 = (lv (2 * N) x p - 1 - N) + N by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at e
      omega
  rcases hc with hc | hc
  · -- doubling
    have hxN : x < N := by omega
    have hux : u = x := by rw [hu_def, pr_eq_self hx1 hxN.le]
    rw [hux] at hp hmin
    have key : ∀ j, 1 ≤ j → j ≤ p → lv (2 * N) x (p + j) = N + lv N x j := by
      intro j hj1 hj2
      induction j with
      | zero => omega
      | succ j ihj =>
        rcases Nat.eq_zero_or_pos j with rfl | hj'
        · rw [show p + (0 + 1) = p + 1 by omega, lv_rec hx hp.1, hc, lv_one hxN]
          have e2 := lv_hom hN hH N hN (by omega) (x + 1) (by omega)
          have r2 := lv_range (2 * N) N (by omega) (x + 1) (by omega)
          rw [pr_eq_self (z := N) hN le_rfl, lv_ge le_rfl, pr_eq_self (z := x + 1) (by omega) (by omega)] at e2
          unfold pr at e2
          rw [show lv (2 * N) N (x + 1) - 1 = (lv (2 * N) N (x + 1) - 1 - N) + N by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at e2
          omega
        · rw [show p + (j + 1) = (p + j) + 1 by omega, lv_rec hx (by omega), ihj hj' (by omega)]
          have rb := lv_range N x hxN j hj'
          have hb : lv N x j < N := lt_of_le_of_ne rb.2 (hmin j hj' (by omega))
          rw [lv_upper hN hH (by omega) hb (by omega), pr_eq_self (by omega) (by omega),
            lv_rec hxN hj']
    have h2p' : lv (2 * N) x (2 * p) = 2 * N := by
      rw [two_mul p, key p hp.1 le_rfl, hp.2]; ring
    have e3 : k * (2 * p) = 2 * N := by rw [hk]; ring
    have := lv_mul_top hx (by omega) h2p' k hk1
    rwa [e3] at this
  · have := lv_mul_top hx hp.1 hc (2 * k) (by omega)
    rwa [show 2 * k * p = 2 * N by rw [hk]; ring] at this

theorem HP_pow (n : ℕ) : HP (2 ^ n) := by
  induction n with
  | zero => intro x h1 h2; rw [lv_ge (by simpa using h1)]
  | succ n ih => rw [pow_succ, mul_comm]; exact HP_double (by positivity) ih


theorem lv_ld {N : ℕ} (hH : HP N) : ∀ x, 1 ≤ x → x ≤ N → ∀ y, 1 ≤ y → y ≤ N → ∀ z, 1 ≤ z → z ≤ N →
    lv N x (lv N y z) = lv N (lv N x y) (lv N x z) := by
  intro x
  induction' hk : N - x using Nat.strong_induction_on with k ih generalizing x
  intro hx1 hx2
  rcases eq_or_lt_of_le hx2 with rfl | hx
  · intro y _ _ z _ _; rw [lv_ge le_rfl, lv_ge le_rfl, lv_ge le_rfl]
  intro y
  induction' hk' : N - y using Nat.strong_induction_on with k' ihy generalizing y
  intro hy1 hy2
  rcases eq_or_lt_of_le hy2 with rfl | hy
  · intro z _ _; rw [lv_ge le_rfl, hH x hx1 hx2, lv_ge le_rfl]
  intro z hz1 hz2
  induction z with
  | zero => omega
  | succ z ihz =>
    rcases Nat.eq_zero_or_pos z with rfl | hz'
    · rw [lv_one hy, lv_rec hx hy1, lv_one hx]
    · have rz := lv_range N y hy z hz'
      have ra := lv_range N x hx y hy1
      have rb := lv_range N x hx z hz'
      rw [lv_rec hy hz', ihy (N - lv N y z) (by omega) _ rfl (by omega) rz.2 (y + 1) (by omega) (by omega),
        ihz hz' (by omega), lv_rec hx hy1, lv_rec hx hz']
      rw [← ih (N - lv N x y) (by omega) _ rfl (by omega) ra.2 _ (by omega) rb.2 (x + 1) (by omega) (by omega)]


def RowP (N x : ℕ) (g : ℕ → ℕ) (e : ℕ) : Prop :=
  x < N ∧ 2 ^ e ∣ N ∧ (∀ y, 1 ≤ y → x < g y ∧ g y ≤ N) ∧ g 1 = x + 1 ∧
  (∀ a b, 1 ≤ a → a < b → b ≤ 2 ^ e → g a < g b) ∧
  (∀ y, 1 ≤ y → g (y + 2 ^ e) = g y) ∧ g (2 ^ e) = N

theorem RowP.add_mul {N x e : ℕ} {g : ℕ → ℕ} (h : RowP N x g e) :
    ∀ k y, 1 ≤ y → g (y + k * 2 ^ e) = g y := by
  intro k
  induction k with
  | zero => intro y _; simp
  | succ k ih =>
    intro y hy
    rw [Nat.succ_mul, ← add_assoc, h.2.2.2.2.2.1 _ (by omega), ih y hy]

theorem RowP.pr_eq {N x e : ℕ} {g : ℕ → ℕ} (h : RowP N x g e) {M : ℕ} (hM : 2 ^ e ∣ M)
    {y : ℕ} (hy : 1 ≤ y) : g (pr M y) = g y := by
  obtain ⟨c, rfl⟩ := hM
  have h2 : 0 < 2 ^ e := by positivity
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp [pr]; congr 1; omega
  have := h.add_mul (((y - 1) / (2 ^ e * c)) * c) (pr (2 ^ e * c) y) (by unfold pr; omega)
  rw [← this]
  congr 1
  unfold pr
  have := Nat.mod_add_div (y - 1) (2 ^ e * c)
  rw [mul_comm (2 ^ e) c] at this ⊢
  have h3 : (y - 1) / (c * 2 ^ e) * c * 2 ^ e = c * 2 ^ e * ((y - 1) / (c * 2 ^ e)) := by ring
  omega

theorem RowP.lt_top {N x e : ℕ} {g : ℕ → ℕ} (h : RowP N x g e) {y : ℕ} (hy1 : 1 ≤ y)
    (hy : y < 2 ^ e) : g y < N := by
  have := h.2.2.2.2.1 y (2 ^ e) hy1 hy le_rfl
  rw [h.2.2.2.2.2.2] at this; exact this

theorem lv_rowP {n x : ℕ} (hx1 : 1 ≤ x) (hx : x < 2 ^ n) : ∃ e, RowP (2 ^ n) x (lv (2 ^ n) x) e := by
  have hH := HP_pow n
  have hex : ∃ p, 1 ≤ p ∧ lv (2 ^ n) x p = 2 ^ n := ⟨2 ^ n, Nat.one_le_two_pow, hH x hx1 hx.le⟩
  classical
  let p := Nat.find hex
  have hp : 1 ≤ p ∧ lv (2 ^ n) x p = 2 ^ n := Nat.find_spec hex
  have hmin : ∀ y, 1 ≤ y → y < p → lv (2 ^ n) x y ≠ 2 ^ n := fun y hy hyp h =>
    Nat.find_min hex hyp ⟨hy, h⟩
  have hpN : p ∣ 2 ^ n := lv_dvd hx hp.1 hp.2 hmin _ Nat.one_le_two_pow (hH x hx1 hx.le)
  obtain ⟨e, he, hpe⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hpN
  refine ⟨e, hx, hpe ▸ hpN, fun y hy => lv_range _ x hx y hy, lv_one hx, ?_, ?_, ?_⟩
  · intro a b ha hab hb
    induction b with
    | zero => omega
    | succ b ihb =>
      have rb := lv_range _ x hx b (by omega)
      have hlt : lv (2 ^ n) x b < 2 ^ n := lt_of_le_of_ne rb.2 (hmin b (by omega) (by omega))
      rw [lv_rec hx (by omega)]
      have := lv_range _ (lv (2 ^ n) x b) hlt (x + 1) (by omega)
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hab) with h | h
      · subst h; omega
      · have := ihb h (by omega); omega
  · intro y hy; rw [← hpe]; exact lv_periodic hx hp.1 hp.2 y hy
  · rw [← hpe]; exact hp.2

def keepR (N : ℕ) (g : ℕ → ℕ) (y : ℕ) : ℕ := if g (pr N y) = N then 2 * N else g (pr N y)
def copyR (N : ℕ) (g : ℕ → ℕ) (y : ℕ) : ℕ := N + g (pr N y)
def dblR (N P : ℕ) (g : ℕ → ℕ) (y : ℕ) : ℕ :=
  g (pr P y) + (if ((y - 1) / P) % 2 = 1 then N else 0)

theorem keep_rowP {N x e : ℕ} {g : ℕ → ℕ} (h : RowP N x g e) (hx : x + 1 < N) :
    RowP (2 * N) x (keepR N g) e := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  have hP : RowP N x g e := ⟨h0, h1, h2, h3, h4, h5, h6⟩
  have he : 2 ^ e ≤ N := Nat.le_of_dvd (by omega) h1
  have hpe : 0 < 2 ^ e := by positivity
  refine ⟨by omega, Dvd.dvd.mul_left h1 2, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy; unfold keepR; have := h2 (pr N y) (pr_le (by omega)).1; split_ifs <;> omega
  · unfold keepR; rw [pr_eq_self le_rfl (by omega), h3]; simp; omega
  · intro a b ha hab hb
    have e1 : keepR N g a = g a := by
      unfold keepR; rw [pr_eq_self ha (by omega), if_neg (hP.lt_top ha (by omega)).ne]
    rw [e1]
    rcases eq_or_lt_of_le hb with rfl | hb'
    · unfold keepR; rw [pr_eq_self (by omega) he, h6, if_pos rfl]; have := h2 a ha; omega
    · unfold keepR; rw [pr_eq_self (by omega) (by omega), if_neg (hP.lt_top (by omega) hb').ne]
      exact h4 a b ha hab hb
  · intro y hy; unfold keepR
    rw [hP.pr_eq h1 (by omega), hP.pr_eq h1 hy, h5 y hy]
  · unfold keepR; rw [pr_eq_self hpe he, h6, if_pos rfl]

theorem keep_pr {N x e : ℕ} {g : ℕ → ℕ} (h : RowP N x g e) (y : ℕ) :
    pr N (keepR N g y) = g (pr N y) := by
  have hN : 0 < N := by have := h.1; omega
  have := h.2.2.1 (pr N y) (pr_le hN).1
  unfold keepR; split_ifs with h'
  · rw [h']; unfold pr; rw [show 2 * N - 1 = (N - 1) + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]; omega
  · exact pr_eq_self (by omega) this.2

theorem copy_rowP {N x e : ℕ} {g : ℕ → ℕ} (h : RowP N x g e) :
    RowP (2 * N) (N + x) (copyR N g) e := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  have hP : RowP N x g e := ⟨h0, h1, h2, h3, h4, h5, h6⟩
  have he : 2 ^ e ≤ N := Nat.le_of_dvd (by omega) h1
  have hpe : 0 < 2 ^ e := by positivity
  refine ⟨by omega, Dvd.dvd.mul_left h1 2, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy; unfold copyR; have := h2 (pr N y) (pr_le (by omega)).1; omega
  · unfold copyR; rw [pr_eq_self le_rfl (by omega), h3]; ring
  · intro a b ha hab hb; unfold copyR
    rw [pr_eq_self ha (by omega), pr_eq_self (by omega) (by omega)]
    have := h4 a b ha hab hb; omega
  · intro y hy; unfold copyR
    rw [hP.pr_eq h1 (by omega), hP.pr_eq h1 hy, h5 y hy]
  · unfold copyR; rw [pr_eq_self hpe he, h6]; ring

theorem copy_pr {N x e : ℕ} {g : ℕ → ℕ} (h : RowP N x g e) (y : ℕ) :
    pr N (copyR N g y) = g (pr N y) := by
  have hN : 0 < N := by have := h.1; omega
  have := h.2.2.1 (pr N y) (pr_le hN).1
  unfold copyR; rw [add_comm, pr_add (by omega), pr_eq_self (by omega) this.2]

theorem dbl_rowP {N x e : ℕ} {g : ℕ → ℕ} (h : RowP N x g e) :
    RowP (2 * N) x (dblR N (2 ^ e) g) (e + 1) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  have hP : RowP N x g e := ⟨h0, h1, h2, h3, h4, h5, h6⟩
  have he : 2 ^ e ≤ N := Nat.le_of_dvd (by omega) h1
  have hpe : 0 < 2 ^ e := by positivity
  have first : ∀ y, 1 ≤ y → y ≤ 2 ^ e → dblR N (2 ^ e) g y = g y := by
    intro y hy1 hy2; unfold dblR
    rw [pr_eq_self hy1 hy2, Nat.div_eq_of_lt (by omega)]; simp
  have second : ∀ y, 2 ^ e < y → y ≤ 2 ^ (e + 1) → dblR N (2 ^ e) g y = g (y - 2 ^ e) + N := by
    intro y hy1 hy2; rw [pow_succ] at hy2; unfold dblR
    have : (y - 1) / 2 ^ e = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [this]; simp
    rw [hP.pr_eq (dvd_refl _) (by omega)]
    rw [← h5 (y - 2 ^ e) (by omega), show y - 2 ^ e + 2 ^ e = y by omega]
  refine ⟨by omega, by rw [pow_succ, mul_comm]; exact Nat.mul_dvd_mul_left 2 h1, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy; unfold dblR; have := h2 (pr (2 ^ e) y) (pr_le hpe).1; split_ifs <;> omega
  · rw [first 1 le_rfl hpe, h3]
  · intro a b ha hab hb
    rcases le_or_gt b (2 ^ e) with hb' | hb'
    · rw [first a ha (by omega), first b (by omega) hb']; exact h4 a b ha hab hb'
    · rw [second b hb' hb]
      rcases le_or_gt a (2 ^ e) with ha' | ha'
      · rw [first a ha ha']; have := h2 a ha; have := h2 (b - 2 ^ e) (by omega); omega
      · rw [second a ha' (by omega)]
        have := h4 (a - 2 ^ e) (b - 2 ^ e) (by omega) (by omega) (by rw [pow_succ] at hb; omega)
        omega
  · intro y hy; unfold dblR
    rw [pow_succ, show y + 2 ^ e * 2 = (y + 2 ^ e) + 2 ^ e by ring, pr_add (by omega), pr_add hy]
    have : (y + 2 ^ e + 2 ^ e - 1) / 2 ^ e % 2 = (y - 1) / 2 ^ e % 2 := by
      rw [show y + 2 ^ e + 2 ^ e - 1 = (y - 1) + 2 * 2 ^ e by omega, Nat.add_mul_div_right _ _ hpe]
      omega
    rw [this]
  · rw [second _ (by rw [pow_succ]; omega) le_rfl, pow_succ, show 2 ^ e * 2 - 2 ^ e = 2 ^ e by omega, h6]
    ring

theorem dbl_pr {N x e : ℕ} {g : ℕ → ℕ} (h : RowP N x g e) {y : ℕ} (hy : 1 ≤ y) :
    pr N (dblR N (2 ^ e) g y) = g (pr N y) := by
  have hN : 0 < N := by have := h.1; omega
  have hpe : 0 < 2 ^ e := by positivity
  have := h.2.2.1 (pr (2 ^ e) y) (pr_le hpe).1
  unfold dblR
  rw [h.pr_eq (dvd_refl _) hy, h.pr_eq h.2.1 hy]
  rw [h.pr_eq (dvd_refl _) hy] at this
  split_ifs
  · rw [pr_add (by omega), pr_eq_self (by omega) this.2]
  · rw [add_zero, pr_eq_self (by omega) this.2]


theorem pr_add_mul {M z : ℕ} (hz : 1 ≤ z) (c : ℕ) : pr M (z + M * c) = pr M z := by
  unfold pr; rw [show z + M * c - 1 = z - 1 + M * c by omega, Nat.add_mul_mod_self_left]

theorem pr_mul_sub {M c j : ℕ} (hc : 1 ≤ c) (hj : j < M) : pr M (M * c - j) = M - j := by
  unfold pr
  have : M * c - j - 1 = (M - j - 1) + M * (c - 1) := by
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    rw [Nat.mul_succ]; simp; omega
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega

theorem pr_pr {M c z : ℕ} (hc : 1 ≤ c) (hz : 1 ≤ z) : pr M (pr (M * c) z) = pr M z := by
  unfold pr
  rw [show (z - 1) % (M * c) + 1 - 1 = (z - 1) % (M * c) by omega, Nat.mod_mod_of_dvd _ (dvd_mul_right M c)]

def isMod (k0 v n x : ℕ) : Prop := k0 + 1 ≤ n ∧ pr (2 * 2 ^ k0) x = v

instance (k0 v n x : ℕ) : Decidable (isMod k0 v n x) := by unfold isMod; infer_instance

def Fam (k0 v m0 : ℕ) (dbl : Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, x, y => lv 1 x y
  | n + 1, x, y =>
    if isMod k0 v (n + 1) x then
      (if 2 ^ n < x then copyR (2 ^ n) (Fam k0 v m0 dbl n (x - 2 ^ n)) y
       else if x = v ∧ dbl = true then dblR (2 ^ n) (2 ^ (m0 + (n - k0))) (Fam k0 v m0 dbl n v) y
       else keepR (2 ^ n) (Fam k0 v m0 dbl n x) y)
    else lv (2 ^ (n + 1)) x y

theorem Fam_unmod {k0 v m0 : ℕ} {dbl : Bool} {n x : ℕ} (h : ¬ isMod k0 v n x) (y : ℕ) :
    Fam k0 v m0 dbl n x y = lv (2 ^ n) x y := by
  cases n with
  | zero => rfl
  | succ n => rw [Fam, if_neg h]

def Eexp (k0 m0 : ℕ) (dbl : Bool) (n : ℕ) : ℕ := if dbl = true then m0 + (n - k0) else m0

theorem pow_dvd_of_le {a b : ℕ} (h : a ≤ b) : 2 * 2 ^ a ∣ 2 ^ (b + 1) := by
  rw [← pow_succ']; exact Nat.pow_dvd_pow 2 (by omega)

theorem Fam_rows {k0 v m0 : ℕ} {dbl : Bool} (hv : 1 ≤ v) (hvD : v + 1 < 2 ^ k0)
    (hm0 : RowP (2 ^ k0) v (lv (2 ^ k0) v) m0) :
    ∀ n, k0 ≤ n → RowP (2 ^ n) v (Fam k0 v m0 dbl n v) (Eexp k0 m0 dbl n) ∧
      ∀ x, isMod k0 v n x → 1 ≤ x → x ≤ 2 ^ n → ∃ e, RowP (2 ^ n) x (Fam k0 v m0 dbl n x) e := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨?_, fun x hx _ _ => absurd hx.1 (by omega)⟩
    have : Fam k0 v m0 dbl k0 v = lv (2 ^ k0) v := by
      funext y; exact Fam_unmod (fun h => by have := h.1; omega) y
    rw [this]; unfold Eexp; split_ifs <;> simpa using hm0
  | succ n hn ih =>
    obtain ⟨hA, hB⟩ := ih
    have hM : 2 * 2 ^ k0 ∣ 2 ^ (n + 1) := pow_dvd_of_le hn
    have hk : 2 ^ k0 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    have hvmod : isMod k0 v (n + 1) v := ⟨by omega, pr_eq_self hv (by omega)⟩
    have hA' : RowP (2 ^ (n + 1)) v (Fam k0 v m0 dbl (n + 1) v) (Eexp k0 m0 dbl (n + 1)) := by
      have e1 : Fam k0 v m0 dbl (n + 1) v = fun y =>
          (if dbl = true then dblR (2 ^ n) (2 ^ (m0 + (n - k0))) (Fam k0 v m0 dbl n v) y
           else keepR (2 ^ n) (Fam k0 v m0 dbl n v) y) := by
        funext y; rw [Fam, if_pos hvmod, if_neg (by omega)]
        by_cases hd : dbl = true <;> simp [hd]
      rw [e1, pow_succ']
      cases dbl with
      | true =>
        simp only [if_true]; unfold Eexp at hA ⊢; simp only [if_true] at hA ⊢
        rw [show m0 + (n + 1 - k0) = m0 + (n - k0) + 1 by omega]; exact dbl_rowP hA
      | false =>
        simp only [Bool.false_eq_true, if_false]; unfold Eexp at hA ⊢
        simp only [Bool.false_eq_true, if_false] at hA ⊢
        exact keep_rowP hA (by omega)
    refine ⟨hA', ?_⟩
    intro x hx hx1 hx2
    by_cases hxv : x = v
    · subst hxv; exact ⟨_, hA'⟩
    rcases lt_or_ge (2 ^ n) x with hup | hlow
    · -- copy
      have hnk : k0 + 1 ≤ n := by
        by_contra hc
        have : n = k0 := by omega
        subst this
        have := hx.2; rw [pr_eq_self hx1 (by rw [← pow_succ']; exact hx2)] at this; omega
      obtain ⟨c, hc⟩ : 2 * 2 ^ k0 ∣ 2 ^ n := by
        have := pow_dvd_of_le (show k0 ≤ n - 1 by omega); rwa [show n - 1 + 1 = n by omega] at this
      have hc1 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with h | h
        · rw [h] at hc; simp at hc
        · exact h
      have hx' : isMod k0 v n (x - 2 ^ n) := by
        refine ⟨hnk, ?_⟩
        have := pr_add_mul (M := 2 * 2 ^ k0) (z := x - 2 ^ n) (by omega) c
        rw [← hc, show x - 2 ^ n + 2 ^ n = x by omega] at this
        rw [← this]; exact hx.2
      obtain ⟨e, he⟩ := hB (x - 2 ^ n) hx' (by omega) (by rw [pow_succ] at hx2; omega)
      refine ⟨e, ?_⟩
      have e1 : Fam k0 v m0 dbl (n + 1) x = copyR (2 ^ n) (Fam k0 v m0 dbl n (x - 2 ^ n)) := by
        funext y; rw [Fam, if_pos hx, if_pos hup]
      rw [e1, pow_succ']
      have := copy_rowP he
      rwa [show 2 ^ n + (x - 2 ^ n) = x by omega] at this
    · -- keep
      have hxM : 2 * 2 ^ k0 < x := by
        by_contra hc
        have := hx.2; rw [pr_eq_self hx1 (by omega)] at this; exact hxv this
      have hnk : k0 + 1 ≤ n := by
        by_contra hc
        have : n ≤ k0 := by omega
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) this
        omega
      have hx' : isMod k0 v n x := ⟨hnk, hx.2⟩
      obtain ⟨e, he⟩ := hB x hx' hx1 hlow
      obtain ⟨c, hc⟩ : 2 * 2 ^ k0 ∣ 2 ^ n := by
        have := pow_dvd_of_le (show k0 ≤ n - 1 by omega); rwa [show n - 1 + 1 = n by omega] at this
      have hc1 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with h | h
        · rw [h] at hc; simp at hc
        · exact h
      have hx3 : x + 1 < 2 ^ n := by
        by_contra hcon
        have hx4 : x = 2 ^ n - 0 ∨ x = 2 ^ n - 1 := by omega
        have h2 := hx.2
        rcases hx4 with h | h
        · rw [h, hc, pr_mul_sub hc1 (by positivity)] at h2; omega
        · rw [h, hc, pr_mul_sub hc1 (by omega)] at h2; omega
      refine ⟨e, ?_⟩
      have e1 : Fam k0 v m0 dbl (n + 1) x = keepR (2 ^ n) (Fam k0 v m0 dbl n x) := by
        funext y; rw [Fam, if_pos hx, if_neg (by omega), if_neg (by tauto)]
      rw [e1, pow_succ']
      exact keep_rowP he hx3


open OMA.S_mo_221409

theorem project_eq {n z : ℕ} (h1 : 1 ≤ z) (h2 : z ≤ 2 ^ (n + 1)) : project n z = pr (2 ^ n) z := by
  unfold project
  split_ifs with h
  · rw [pr_eq_self h1 h]
  · have := pr_add (N := 2 ^ n) (z := z - 2 ^ n) (by omega)
    rw [show z - 2 ^ n + 2 ^ n = z by omega,
      pr_eq_self (z := z - 2 ^ n) (by omega) (by rw [pow_succ] at h2; omega)] at this
    exact this.symm

section fam
variable {k0 v m0 : ℕ} {dbl : Bool} (hv : 1 ≤ v) (hvD : v + 1 < 2 ^ k0)
  (hm0 : RowP (2 ^ k0) v (lv (2 ^ k0) v) m0)
include hv hvD hm0

theorem top_not_mod {n : ℕ} : ¬ isMod k0 v n (2 ^ n) := by
  intro h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨c, hc⟩ : 2 * 2 ^ k0 ∣ 2 ^ n := by
    have := pow_dvd_of_le (show k0 ≤ n - 1 by omega); rwa [show n - 1 + 1 = n by omega] at this
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h] at hc; simp at hc
    · exact h
  rw [hc, show 2 * 2 ^ k0 * c = 2 * 2 ^ k0 * c - 0 by omega, pr_mul_sub hc1 (by positivity)] at h2
  omega

theorem fam_top (n y : ℕ) : Fam k0 v m0 dbl n (2 ^ n) y = y := by
  rw [Fam_unmod (top_not_mod hv hvD hm0), lv_ge le_rfl]

theorem fam_row {n x : ℕ} (hx1 : 1 ≤ x) (hx : x < 2 ^ n) :
    ∃ e, RowP (2 ^ n) x (Fam k0 v m0 dbl n x) e := by
  by_cases h : isMod k0 v n x
  · exact (Fam_rows hv hvD hm0 n (by have := h.1; omega)).2 x h hx1 hx.le
  · have : Fam k0 v m0 dbl n x = lv (2 ^ n) x := funext (Fam_unmod h)
    rw [this]; exact lv_rowP hx1 hx

theorem fam_proj (n x y : ℕ) (hx1 : 1 ≤ x) (hx2 : x ≤ 2 ^ (n + 1)) (hy1 : 1 ≤ y) :
    pr (2 ^ n) (Fam k0 v m0 dbl (n + 1) x y) = Fam k0 v m0 dbl n (pr (2 ^ n) x) (pr (2 ^ n) y) := by
  by_cases hm : isMod k0 v (n + 1) x
  · have hn : k0 ≤ n := by have := hm.1; omega
    have hxlt : x < 2 ^ (n + 1) := lt_of_le_of_ne hx2 (fun h => top_not_mod hv hvD hm0 (h ▸ hm))
    rcases lt_or_ge (2 ^ n) x with hup | hlow
    · have e1 : Fam k0 v m0 dbl (n + 1) x y = copyR (2 ^ n) (Fam k0 v m0 dbl n (x - 2 ^ n)) y := by
        rw [Fam, if_pos hm, if_pos hup]
      obtain ⟨e, he⟩ := fam_row (dbl := dbl) hv hvD hm0 (n := n) (x := x - 2 ^ n) (by omega)
        (by rw [pow_succ] at hxlt; omega)
      rw [e1, copy_pr he]
      congr 1
      have := pr_add (N := 2 ^ n) (z := x - 2 ^ n) (by omega)
      rw [show x - 2 ^ n + 2 ^ n = x by omega,
        pr_eq_self (z := x - 2 ^ n) (by omega) (by rw [pow_succ] at hxlt; omega)] at this
      exact this.symm
    · have hxn : x < 2 ^ n := by
        refine lt_of_le_of_ne hlow (fun h => ?_)
        have h2 := hm.2
        rw [h] at h2
        rcases eq_or_lt_of_le hn with h3 | h3
        · subst h3; rw [pr_eq_self Nat.one_le_two_pow (by omega)] at h2; omega
        · have := top_not_mod hv hvD hm0 (n := n); exact this ⟨by omega, h2⟩
      rw [pr_eq_self hx1 hlow]
      by_cases hd : x = v ∧ dbl = true
      · have e1 : Fam k0 v m0 dbl (n + 1) x y =
            dblR (2 ^ n) (2 ^ (m0 + (n - k0))) (Fam k0 v m0 dbl n v) y := by
          rw [Fam, if_pos hm, if_neg (by omega), if_pos hd]
        have hA := (Fam_rows (dbl := dbl) hv hvD hm0 n hn).1
        unfold Eexp at hA; rw [if_pos hd.2] at hA
        rw [e1, dbl_pr hA hy1, hd.1]
      · have e1 : Fam k0 v m0 dbl (n + 1) x y = keepR (2 ^ n) (Fam k0 v m0 dbl n x) y := by
          rw [Fam, if_pos hm, if_neg (by omega), if_neg hd]
        obtain ⟨e, he⟩ := fam_row (dbl := dbl) hv hvD hm0 hx1 hxn
        rw [e1, keep_pr he]
  · rw [Fam_unmod hm]
    have hm' : ¬ isMod k0 v n (pr (2 ^ n) x) := by
      intro h
      apply hm
      refine ⟨by have := h.1; omega, ?_⟩
      have hd : 2 * 2 ^ k0 ∣ 2 ^ n := by
        have := pow_dvd_of_le (show k0 ≤ n - 1 by have := h.1; omega)
        rwa [show n - 1 + 1 = n by have := h.1; omega] at this
      obtain ⟨c, hc⟩ := hd
      have hc1 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with h' | h'
        · rw [h'] at hc; simp at hc
        · exact h'
      have := h.2; rw [hc, pr_pr hc1 hx1] at this; exact this
    rw [Fam_unmod hm', pow_succ', lv_hom (by positivity) (HP_pow n) x hx1 (by rw [← pow_succ']; exact hx2) y hy1]

theorem fam_laver : IsLaverFamily (Fam k0 v m0 dbl) := by
  have entry : ∀ n x y, IsEntry n x → IsEntry n y → IsEntry n (Fam k0 v m0 dbl n x y) := by
    intro n x y hx hy
    rcases eq_or_lt_of_le hx.2 with h | h
    · rw [h, fam_top hv hvD hm0]; exact hy
    · obtain ⟨e, he⟩ := fam_row (dbl := dbl) hv hvD hm0 hx.1 h
      have := he.2.2.1 y hy.1; exact ⟨by omega, this.2⟩
  refine ⟨entry, ?_, ?_, ?_, ?_, ?_⟩
  · intro n x _; exact fam_top hv hvD hm0 n x
  · intro n x hx1 hx
    obtain ⟨e, he⟩ := fam_row (dbl := dbl) hv hvD hm0 hx1 hx
    exact he.2.2.2.1
  · intro n x hx
    rcases eq_or_lt_of_le hx.2 with h | h
    · rw [h, fam_top hv hvD hm0]
    · obtain ⟨e, he⟩ := fam_row (dbl := dbl) hv hvD hm0 hx.1 h
      obtain ⟨c, hc⟩ := he.2.1
      have hc1 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with h' | h'
        · rw [h'] at hc; simp at hc
        · exact h'
      have := he.add_mul (c - 1) (2 ^ e) Nat.one_le_two_pow
      have e2 : 2 ^ e + (c - 1) * 2 ^ e = 2 ^ n := by
        rw [hc]; obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩; simp; ring
      rw [e2, he.2.2.2.2.2.2] at this; exact this
  · intro n x y hx hy
    have h1 := entry (n + 1) x y hx hy
    rw [project_eq h1.1 h1.2, project_eq hx.1 hx.2, project_eq hy.1 hy.2]
    exact fam_proj hv hvD hm0 n x y hx.1 hx.2 hy.1
  · intro n x hx
    rcases eq_or_lt_of_le hx.2 with h | h
    · refine ⟨n, hx, le_rfl, ?_, ?_⟩
      · intro a b _ hab _; rw [h, fam_top hv hvD hm0, fam_top hv hvD hm0]; exact hab
      · intro y hy1 hy; omega
    · obtain ⟨e, he⟩ := fam_row (dbl := dbl) hv hvD hm0 hx.1 h
      refine ⟨e, hx, ?_, he.2.2.2.2.1, ?_⟩
      · exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 he.2.1
      · intro y hy1 _; exact (he.2.2.2.2.2.1 y hy1).symm


end fam

theorem lv_pos {N x y : ℕ} (hx1 : 1 ≤ x) (hy : 1 ≤ y) : 1 ≤ lv N x y := by
  rcases lt_or_ge x N with h | h
  · have := lv_range N x h y hy; omega
  · rw [lv_ge h]; exact hy

theorem lv_iter_hom (j : ℕ) : ∀ n, j ≤ n → ∀ x y, 1 ≤ x → x ≤ 2 ^ n → 1 ≤ y → y ≤ 2 ^ n →
    pr (2 ^ j) (lv (2 ^ n) x y) = lv (2 ^ j) (pr (2 ^ j) x) (pr (2 ^ j) y) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro x y hx1 hx2 hy1 hy2
    rw [pr_eq_self hx1 hx2, pr_eq_self hy1 hy2]
    apply pr_eq_self (lv_pos hx1 hy1)
    rcases lt_or_ge x (2 ^ j) with h | h
    · exact (lv_range _ x h y hy1).2
    · rw [lv_ge h]; exact hy2
  | succ n hn ih =>
    intro x y hx1 hx2 hy1 hy2
    have hc : 2 ^ n = 2 ^ j * 2 ^ (n - j) := by rw [← pow_add]; congr 1; omega
    have hc1 : 1 ≤ 2 ^ (n - j) := Nat.one_le_two_pow
    rw [← pr_pr hc1 (lv_pos hx1 hy1), ← hc, pow_succ', lv_hom (by positivity) (HP_pow n) x hx1
      (by rw [← pow_succ']; exact hx2) y hy1]
    have px := pr_le (N := 2 ^ n) (z := x) (by positivity)
    have py := pr_le (N := 2 ^ n) (z := y) (by positivity)
    rw [ih _ _ px.1 px.2 py.1 py.2, hc, pr_pr hc1 hx1, pr_pr hc1 hy1]

theorem card_res (M Q : ℕ) (hM : 0 < M) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.Icc 1 (M * Q)).filter (fun x => P (pr M x))).card ≤
      ((Finset.Icc 1 M).filter P).card * Q := by
  calc _ ≤ (((Finset.Icc 1 M).filter P) ×ˢ Finset.range Q).card := by
        apply Finset.card_le_card_of_injOn (fun x => (pr M x, (x - 1) / M))
        · intro x hx
          simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at hx
          simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_Icc, Finset.coe_range,
            Set.mem_prod, Set.mem_setOf_eq, Set.mem_Iio]
          refine ⟨⟨pr_le hM, hx.2⟩, ?_⟩
          rw [Nat.div_lt_iff_lt_mul hM, mul_comm Q M]; omega
        · intro x hx x' hx' h
          simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at hx hx'
          simp only [Prod.mk.injEq] at h
          unfold pr at h
          have e1 := Nat.mod_add_div (x - 1) M
          have e2 := Nat.mod_add_div (x' - 1) M
          rw [h.2] at e1
          have : (x - 1) % M = (x' - 1) % M := by omega
          omega
    _ = _ := by rw [Finset.card_product, Finset.card_range]

section fam2
variable {k0 v m0 : ℕ} {dbl : Bool} (hv : 1 ≤ v) (hvD : v + 1 < 2 ^ k0)
  (hm0 : RowP (2 ^ k0) v (lv (2 ^ k0) v) m0)
include hv hvD hm0

theorem fam_good (n x y z : ℕ) (hx : x ∈ Finset.Icc 1 (2 ^ n)) (hy : y ∈ Finset.Icc 1 (2 ^ n))
    (hz : z ∈ Finset.Icc 1 (2 ^ n))
    (hb : ¬ (k0 + 1 ≤ n ∧ (pr (2 * 2 ^ k0) x ≤ v ∨ pr (2 * 2 ^ k0) x = 2 * 2 ^ k0 ∨
      pr (2 * 2 ^ k0) y = v))) :
    Fam k0 v m0 dbl n x (Fam k0 v m0 dbl n y z) =
      Fam k0 v m0 dbl n (Fam k0 v m0 dbl n x y) (Fam k0 v m0 dbl n x z) := by
  simp only [Finset.mem_Icc] at hx hy hz
  have hx' : ¬ isMod k0 v n x := fun h => hb ⟨h.1, Or.inl h.2.le⟩
  have hy' : ¬ isMod k0 v n y := fun h => hb ⟨h.1, Or.inr (Or.inr h.2)⟩
  have hxy : ¬ isMod k0 v n (lv (2 ^ n) x y) := by
    intro h
    apply hb
    refine ⟨h.1, Or.inr (Or.inl ?_)⟩
    have h2 := h.2
    rw [← pow_succ', lv_iter_hom (k0 + 1) n h.1 x y hx.1 hx.2 hy.1 hy.2, pow_succ'] at h2
    by_contra hne
    have hp := pr_le (N := 2 * 2 ^ k0) (z := x) (by positivity)
    have hp2 := pr_le (N := 2 * 2 ^ k0) (z := y) (by positivity)
    have := lv_range (2 * 2 ^ k0) (pr (2 * 2 ^ k0) x) (lt_of_le_of_ne hp.2 hne) _ hp2.1
    by_cases hle : pr (2 * 2 ^ k0) x ≤ v
    · exact hb ⟨h.1, Or.inl hle⟩
    · omega
  rw [Fam_unmod hx', Fam_unmod hy', Fam_unmod hx', Fam_unmod hxy, Fam_unmod hx']
  have := lv_range (2 ^ n)
  exact lv_ld (HP_pow n) x hx.1 hx.2 y hy.1 hy.2 z hz.1 hz.2

theorem fam_density (n : ℕ) :
    1 - ((v : ℝ) + 2) / (2 * 2 ^ k0) ≤ density (Fam k0 v m0 dbl) n := by
  unfold density
  simp only []
  set E := Finset.Icc 1 (2 ^ n) with hEdef
  set F := Fam k0 v m0 dbl n with hF
  set T := E.product (E.product E) with hT
  set P : ℕ × ℕ × ℕ → Prop := fun t => F t.1 (F t.2.1 t.2.2) = F (F t.1 t.2.1) (F t.1 t.2.2) with hP
  have hE : E.card = 2 ^ n := by simp [E]
  have hTc : T.card = (2 ^ n) ^ 3 := by
    rw [hT, show E.product (E.product E) = E ×ˢ (E ×ˢ E) from rfl, Finset.card_product,
      Finset.card_product, hE]; ring
  have h8 : ((8 : ℝ)) ^ n = ((2 : ℝ) ^ n) ^ 3 := by
    rw [← pow_mul, show (8:ℝ) = 2 ^ 3 by norm_num, ← pow_mul, mul_comm]
  have hpos : (0 : ℝ) < 8 ^ n := by positivity
  have hsplit := Finset.card_filter_add_card_filter_not (s := T) P
  by_cases hn : k0 + 1 ≤ n
  · obtain ⟨Q, hQ⟩ : 2 * 2 ^ k0 ∣ 2 ^ n := by
      have := pow_dvd_of_le (show k0 ≤ n - 1 by omega); rwa [show n - 1 + 1 = n by omega] at this
    set M := 2 * 2 ^ k0 with hM
    have hMpos : 0 < M := by positivity
    have hbad : T.filter (fun t => ¬ P t) ⊆
        (E.filter (fun x => pr M x ≤ v ∨ pr M x = M)) ×ˢ (E ×ˢ E) ∪
          E ×ˢ ((E.filter (fun y => pr M y = v)) ×ˢ E) := by
      intro t ht
      rw [Finset.mem_filter] at ht
      obtain ⟨ht, hnP⟩ := ht
      rw [hT, show E.product (E.product E) = E ×ˢ (E ×ˢ E) from rfl] at ht
      simp only [Finset.mem_product] at ht
      by_contra hcon
      apply hnP
      apply fam_good hv hvD hm0 n t.1 t.2.1 t.2.2 ht.1 ht.2.1 ht.2.2
      rintro ⟨_, hb⟩
      apply hcon
      simp only [Finset.mem_union, Finset.mem_product, Finset.mem_filter]
      rcases hb with hb | hb | hb
      · exact Or.inl ⟨⟨ht.1, Or.inl hb⟩, ht.2.1, ht.2.2⟩
      · exact Or.inl ⟨⟨ht.1, Or.inr hb⟩, ht.2.1, ht.2.2⟩
      · exact Or.inr ⟨ht.1, ⟨ht.2.1, hb⟩, ht.2.2⟩
    have c1 : (E.filter (fun x => pr M x ≤ v ∨ pr M x = M)).card ≤ (v + 1) * Q := by
      rw [hEdef, hQ]
      refine (card_res M Q hMpos (fun w => w ≤ v ∨ w = M)).trans ?_
      apply Nat.mul_le_mul_right
      calc _ ≤ (Finset.Icc 1 v ∪ {M}).card := by
            apply Finset.card_le_card
            intro w hw
            simp only [Finset.mem_filter, Finset.mem_Icc] at hw
            simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]
            omega
        _ ≤ (Finset.Icc 1 v).card + ({M} : Finset ℕ).card := Finset.card_union_le _ _
        _ = v + 1 := by simp
    have c2 : (E.filter (fun y => pr M y = v)).card ≤ Q := by
      rw [hEdef, hQ]
      refine (card_res M Q hMpos (fun w => w = v)).trans ?_
      calc _ ≤ 1 * Q := by
            apply Nat.mul_le_mul_right
            calc _ ≤ ({v} : Finset ℕ).card := by
                  apply Finset.card_le_card
                  intro w hw
                  simp only [Finset.mem_filter] at hw
                  simp [hw.2]
              _ = 1 := by simp
        _ = Q := one_mul Q
    have cb := Finset.card_le_card hbad
    have cu := Finset.card_union_le ((E.filter (fun x => pr M x ≤ v ∨ pr M x = M)) ×ˢ (E ×ˢ E))
      (E ×ˢ ((E.filter (fun y => pr M y = v)) ×ˢ E))
    rw [Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_product, hE] at cu
    have key : (2 ^ n) ^ 3 ≤ (T.filter P).card + (v + 2) * Q * (2 ^ n) ^ 2 := by
      have := Nat.mul_le_mul_right ((2 ^ n) * (2 ^ n)) c1
      have := Nat.mul_le_mul_right ((2 ^ n) * (2 ^ n)) c2
      have := Nat.mul_le_mul_left (2 ^ n) (Nat.mul_le_mul_right (2 ^ n) c2)
      nlinarith
    have keyR : ((2 : ℝ) ^ n) ^ 3 ≤ ((T.filter P).card : ℝ) + ((v : ℝ) + 2) * Q * ((2 : ℝ) ^ n) ^ 2 := by
      exact_mod_cast key
    have hQR : ((2 : ℝ) ^ n) = 2 * 2 ^ k0 * Q := by exact_mod_cast hQ
    rw [le_div_iff₀ hpos, h8]
    have hMR : (0 : ℝ) < 2 * 2 ^ k0 := by positivity
    rw [hQR] at keyR ⊢
    have : (1 - ((v : ℝ) + 2) / (2 * 2 ^ k0)) * (2 * 2 ^ k0 * Q) ^ 3 =
        (2 * 2 ^ k0 * Q) ^ 3 - ((v : ℝ) + 2) * Q * (2 * 2 ^ k0 * Q) ^ 2 := by
      field_simp
    rw [this]; linarith
  · have hall : T.filter P = T := by
      apply Finset.filter_true_of_mem
      intro t ht
      rw [hT, show E.product (E.product E) = E ×ˢ (E ×ˢ E) from rfl] at ht
      simp only [Finset.mem_product] at ht
      exact fam_good hv hvD hm0 n t.1 t.2.1 t.2.2 ht.1 ht.2.1 ht.2.2 (fun h => hn h.1)
    rw [hall, hTc, le_div_iff₀ hpos, h8]
    push_cast
    have : (0 : ℝ) ≤ ((v : ℝ) + 2) / (2 * 2 ^ k0) := by positivity
    nlinarith [pow_pos (show (0:ℝ) < 2 ^ n by positivity) 3]

end fam2


theorem rowP_hrp {op : ℕ → ℕ → ℕ → ℕ} {n x e : ℕ} (hx1 : 1 ≤ x) (h : RowP (2 ^ n) x (op n x) e) :
    HasRowPeriod op n x e :=
  ⟨⟨hx1, h.1.le⟩, (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 h.2.1, h.2.2.2.2.1,
    fun y hy1 _ => (h.2.2.2.2.2.1 y hy1).symm⟩

theorem choose_k0 (v : ℕ) (δ : ℝ) (hδ : δ < 1) :
    ∃ k0 : ℕ, v + 1 < 2 ^ k0 ∧ ((v : ℝ) + 2) / (2 * 2 ^ k0) < 1 - δ := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (((v : ℝ) + 2) / (1 - δ) + v + 2) (by norm_num : (1:ℝ) < 2)
  have h1 : (0 : ℝ) < 1 - δ := by linarith
  have h2 : (0 : ℝ) ≤ ((v : ℝ) + 2) / (1 - δ) := by positivity
  refine ⟨k, ?_, ?_⟩
  · have : ((v : ℝ) + 1) < 2 ^ k := by linarith
    exact_mod_cast this
  · rw [div_lt_iff₀ (by positivity)]
    have h3 : ((v : ℝ) + 2) / (1 - δ) < 2 ^ k := by linarith
    rw [div_lt_iff₀ h1] at h3
    nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) k]

theorem part1 : ∀ δ : ℝ, δ < 1 → ∀ v : ℕ, 1 ≤ v →
      ∃ op : ℕ → ℕ → ℕ → ℕ, IsLaverFamily op ∧ (∀ n : ℕ, δ ≤ density op n) ∧
        ∃ f : ℕ → ℕ, Nat.Primrec f ∧
          ∀ n : ℕ, ∃ m : ℕ, n ≤ m ∧ HasRowPeriod op (f n) v m := by
  intro δ hδ v hv
  obtain ⟨k0, hvD, hk⟩ := choose_k0 v δ hδ
  obtain ⟨m0, hm0⟩ := lv_rowP hv (show v < 2 ^ k0 by omega)
  refine ⟨Fam k0 v m0 true, fam_laver hv hvD hm0, fun n => ?_, fun n => n + (k0 + 1), ?_, ?_⟩
  · have := fam_density (dbl := true) hv hvD hm0 n; linarith
  · exact Primrec.nat_iff.1 (Primrec.nat_add.comp Primrec.id (Primrec.const _))
  · intro n
    have hA := (Fam_rows (dbl := true) hv hvD hm0 (n + (k0 + 1)) (by omega)).1
    unfold Eexp at hA; simp only [if_true] at hA
    exact ⟨_, by omega, rowP_hrp hv hA⟩

theorem part2 : ∀ δ : ℝ, δ < 1 →
      ∃ op : ℕ → ℕ → ℕ → ℕ, IsLaverFamily op ∧
        (∃ n : ℕ, density op n < 1) ∧ (∀ n : ℕ, δ < density op n) := by
  intro δ hδ
  obtain ⟨k0, hvD, hk⟩ := choose_k0 1 δ hδ
  have hv : 1 ≤ 1 := le_rfl
  obtain ⟨m0, hm0⟩ := lv_rowP hv (show 1 < 2 ^ k0 by omega)
  set D := 2 ^ k0 with hD
  set dbl : Bool := !(decide (lv (2 * D) 1 (2 ^ m0) = D)) with hdbl
  have hfam := fam_laver (dbl := dbl) hv hvD hm0
  refine ⟨Fam k0 1 m0 dbl, hfam, ⟨k0 + 1, ?_⟩, fun n => ?_⟩
  · -- the row of 1 at level k0+1 differs from the Laver row
    have hp0 : 2 ^ m0 ≤ D := Nat.le_of_dvd (by positivity) hm0.2.1
    have hp1 : 1 ≤ 2 ^ m0 := Nat.one_le_two_pow
    have hdiff : Fam k0 1 m0 dbl (k0 + 1) 1 (2 ^ m0) ≠ lv (2 * D) 1 (2 ^ m0) := by
      have hmod : isMod k0 1 (k0 + 1) 1 := ⟨le_rfl, pr_eq_self le_rfl (by omega)⟩
      have hF0 : Fam k0 1 m0 dbl k0 1 = lv (2 ^ k0) 1 :=
        funext (Fam_unmod (fun h => by have := h.1; omega))
      rw [Fam, if_pos hmod, if_neg (by omega)]
      by_cases hL : lv (2 * D) 1 (2 ^ m0) = D
      · have hd : dbl = false := by rw [hdbl, hL]; simp
        rw [if_neg (by rw [hd]; simp), hF0, hL]
        unfold keepR
        rw [pr_eq_self hp1 hp0, hm0.2.2.2.2.2.2, if_pos rfl]; omega
      · have hd : dbl = true := by rw [hdbl]; simpa using hL
        rw [if_pos ⟨rfl, hd⟩, hF0]
        unfold dblR
        rw [show k0 - k0 = 0 by omega, add_zero, show (2 ^ m0 - 1) / 2 ^ m0 = 0 from
          Nat.div_eq_of_lt (by omega), pr_eq_self hp1 le_rfl, hm0.2.2.2.2.2.2]
        simpa [eq_comm] using hL
    unfold density
    simp only []
    rw [div_lt_one (by positivity)]
    have hlt : ((Finset.Icc 1 (2 ^ (k0 + 1))).product ((Finset.Icc 1 (2 ^ (k0 + 1))).product
        (Finset.Icc 1 (2 ^ (k0 + 1))))).filter (fun t =>
          Fam k0 1 m0 dbl (k0 + 1) t.1 (Fam k0 1 m0 dbl (k0 + 1) t.2.1 t.2.2) =
          Fam k0 1 m0 dbl (k0 + 1) (Fam k0 1 m0 dbl (k0 + 1) t.1 t.2.1)
            (Fam k0 1 m0 dbl (k0 + 1) t.1 t.2.2)) ⊂
        (Finset.Icc 1 (2 ^ (k0 + 1))).product ((Finset.Icc 1 (2 ^ (k0 + 1))).product
        (Finset.Icc 1 (2 ^ (k0 + 1)))) := by
      refine Finset.filter_ssubset.2 ?_
      by_contra hall
      simp only [not_exists, not_and, not_not] at hall
      apply hdiff
      have hK : 2 ^ (k0 + 1) = 2 * D := by rw [pow_succ']
      have key : ∀ y, 1 ≤ y → y ≤ 2 ^ (k0 + 1) →
          Fam k0 1 m0 dbl (k0 + 1) 1 y = lv (2 ^ (k0 + 1)) 1 y := by
        intro y hy1 hy2
        induction y with
        | zero => omega
        | succ y ihy =>
          rcases Nat.eq_zero_or_pos y with rfl | hy'
          · rw [hfam.2.2.1 (k0 + 1) 1 le_rfl (by omega), lv_one (by omega)]
          · have h := hall (1, y, 1) (by
              rw [show (Finset.Icc 1 (2 ^ (k0 + 1))).product ((Finset.Icc 1 (2 ^ (k0 + 1))).product
                (Finset.Icc 1 (2 ^ (k0 + 1)))) = (Finset.Icc 1 (2 ^ (k0 + 1))) ×ˢ
                ((Finset.Icc 1 (2 ^ (k0 + 1))) ×ˢ (Finset.Icc 1 (2 ^ (k0 + 1)))) from rfl]
              simp only [Finset.mem_product, Finset.mem_Icc]; omega)
            simp only at h
            rw [hfam.2.2.1 (k0 + 1) y hy' (by omega), hfam.2.2.1 (k0 + 1) 1 le_rfl (by omega),
              ihy hy' (by omega)] at h
            have hr := lv_range (2 ^ (k0 + 1)) 1 (by omega) y hy'
            have hum : ¬ isMod k0 1 (k0 + 1) (lv (2 ^ (k0 + 1)) 1 y) := by
              intro hm
              have := hm.2
              rw [← hK, pr_eq_self (by omega) hr.2] at this; omega
            rw [Fam_unmod hum, ← lv_rec (by omega) hy'] at h
            exact h
      rw [← hK]; exact key _ hp1 (by omega)
    have := Finset.card_lt_card hlt
    have hc : ((Finset.Icc 1 (2 ^ (k0 + 1))).product ((Finset.Icc 1 (2 ^ (k0 + 1))).product
        (Finset.Icc 1 (2 ^ (k0 + 1))))).card = 8 ^ (k0 + 1) := by
      rw [show (Finset.Icc 1 (2 ^ (k0 + 1))).product ((Finset.Icc 1 (2 ^ (k0 + 1))).product
        (Finset.Icc 1 (2 ^ (k0 + 1)))) = (Finset.Icc 1 (2 ^ (k0 + 1))) ×ˢ
        ((Finset.Icc 1 (2 ^ (k0 + 1))) ×ˢ (Finset.Icc 1 (2 ^ (k0 + 1)))) from rfl,
        Finset.card_product, Finset.card_product]
      simp; rw [show (8:ℕ) = 2 * (2 * 2) by norm_num, mul_pow, mul_pow]
    rw [hc] at this
    exact_mod_cast this
  · have := fam_density (dbl := dbl) hv hvD hm0 n
    push_cast at hk this
    linarith

theorem final : (∀ δ : ℝ, δ < 1 → ∀ v : ℕ, 1 ≤ v →
      ∃ op : ℕ → ℕ → ℕ → ℕ, IsLaverFamily op ∧ (∀ n : ℕ, δ ≤ density op n) ∧
        ∃ f : ℕ → ℕ, Nat.Primrec f ∧
          ∀ n : ℕ, ∃ m : ℕ, n ≤ m ∧ HasRowPeriod op (f n) v m) ∧
    (∀ δ : ℝ, δ < 1 →
      ∃ op : ℕ → ℕ → ℕ → ℕ, IsLaverFamily op ∧
        (∃ n : ℕ, density op n < 1) ∧ (∀ n : ℕ, δ < density op n)) := ⟨part1, part2⟩


end OMA.Aux221409

theorem OMA.solution : type_of% @OMA.S_mo_221409.main := OMA.Aux221409.final
