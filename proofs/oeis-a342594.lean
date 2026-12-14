import OMAStatements.S_oeis_a342594
import Mathlib.Tactic

-- Problem: A342594: Earliest occurrence of the next distinct width pattern (as listed in A342592) in the symmetric representation of sigma(n) not yet 
-- Upstream: formal-conjectures statements/oeis-a342594.lean:0 (declaration OMA.S_oeis_a342594.main)
-- Credit: @pat198707 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_oeis_a342594

/-- Partial sums starting after `c`. -/
def ps : ℤ → List ℤ → List ℤ
  | _, [] => []
  | c, x :: s => (c + x) :: ps (c + x) s

lemma ps_append (l : List ℤ) (x : ℤ) : ∀ c, ps c (l ++ [x]) = ps c l ++ [c + l.sum + x] := by
  induction l with
  | nil => intro c; simp [ps]
  | cons y l ih => intro c; simp [ps, ih, add_assoc]

lemma destutter_ps (s : List ℤ) : ∀ c, List.destutter' (· ≠ ·) c (ps c s) =
    List.destutter' (· ≠ ·) c (ps c (s.filter (fun x => x ≠ 0))) := by
  induction s with
  | nil => intro c; rfl
  | cons x s ih =>
    intro c
    by_cases hx : x = 0
    · subst hx
      have : (0 :: s).filter (fun x : ℤ => decide (x ≠ 0)) = s.filter (fun x => decide (x ≠ 0)) := by simp
      rw [this, ← ih c, ps, add_zero, List.destutter'_cons_neg _ (by simp)]
    · have : (x :: s).filter (fun x : ℤ => decide (x ≠ 0)) = x :: s.filter (fun x => decide (x ≠ 0)) := by simp [hx]
      rw [this, ps, ps, List.destutter'_cons_pos _ (by simp [hx]),
        List.destutter'_cons_pos _ (by simp [hx]), ih]

def st (n i : ℕ) : ℤ := (-1) ^ (i + 1 + 1) * A237048 n (i + 1)

lemma widths_eq (n : ℕ) : widths n = ps 0 ((List.range (rowLen n)).map (st n)) := by
  unfold widths
  generalize rowLen n = R
  induction R with
  | zero => rfl
  | succ R ih =>
    rw [List.range_succ, List.map_append, List.map_append, ih]
    simp only [List.map_cons, List.map_nil]
    rw [ps_append]
    congr 2
    rw [zero_add]
    have key : ∀ k, T n k = ((List.range k).map (st n)).sum := by
      intro k
      induction k with
      | zero => rfl
      | succ k ihk =>
        have : T n (k + 1) = T n k + st n k := by
          unfold T st; rw [Finset.sum_Icc_succ_top (by omega)]
        rw [this, ihk, List.range_succ, List.map_append, List.sum_append]; simp
    rw [key (R + 1), List.range_succ, List.map_append, List.sum_append]; simp

lemma le_rowLen (n j : ℕ) : j ≤ rowLen n ↔ j * (j + 1) ≤ 2 * n := by
  unfold rowLen
  have hs : 1 ≤ Nat.sqrt (8 * n + 1) := Nat.le_sqrt.mpr (by omega)
  have h1 : j ≤ (Nat.sqrt (8 * n + 1) - 1) / 2 ↔ 2 * j + 1 ≤ Nat.sqrt (8 * n + 1) := by omega
  rw [h1, Nat.le_sqrt]
  constructor <;> intro h <;> nlinarith

def F (n : ℕ) : List ℤ := ((List.range (rowLen n)).map (st n)).filter (fun x => x ≠ 0)

lemma pattern_congr (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (h : F n = F m) : pattern n = pattern m := by
  have key : ∀ n, 1 ≤ n → (widths n).destutter (· ≠ ·) =
      List.destutter' (· ≠ ·) 1 (ps 1 (F n).tail) := by
    intro n hn
    have hR : 1 ≤ rowLen n := (le_rowLen n 1).mpr (by omega)
    obtain ⟨R, hR'⟩ : ∃ R, rowLen n = R + 1 := ⟨rowLen n - 1, by omega⟩
    have h0 : st n 0 = 1 := by simp [st, A237048]
    rw [widths_eq]
    unfold F
    rw [hR', List.range_succ_eq_map, List.map_cons, h0]
    simp only [ps, zero_add]
    rw [List.destutter_cons', destutter_ps]
    simp
  unfold pattern
  rw [key n hn, key m hm, h]

/-- Nonzero positions. -/
def L (n : ℕ) : List ℕ := (List.range (rowLen n)).filter (fun i => A237048 n (i + 1) ≠ 0)

lemma A_cases (n j : ℕ) : A237048 n j = 0 ∨ A237048 n j = 1 := by
  unfold A237048; split_ifs <;> simp

lemma F_eq (n : ℕ) : F n = (L n).map (fun i => (-1 : ℤ) ^ (i + 1 + 1)) := by
  unfold F L
  rw [List.filter_map]
  have : (fun x : ℤ => decide (x ≠ 0)) ∘ st n = fun i => decide (A237048 n (i + 1) ≠ 0) := by
    funext i; simp [st]
  rw [this]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_filter] at hi
  rcases A_cases n (i + 1) with h | h
  · simp [h] at hi
  · simp [st, h]

lemma mem_L (a q j : ℕ) (hq : q % 2 = 1) :
    j ∈ L (2 ^ a * q) ↔ ∃ d c, d * c = q ∧ ((j + 1 = d ∧ d < 2 ^ (a + 1) * c) ∨
      (j + 1 = 2 ^ (a + 1) * d ∧ 2 ^ (a + 1) * d < c)) := by
  have hq0 : 0 < q := by omega
  have hpa : 0 < 2 ^ a := by positivity
  have e2 : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
  unfold L
  rw [List.mem_filter, List.mem_range]
  have hlt : j < rowLen (2 ^ a * q) ↔ (j + 1) * (j + 1 + 1) ≤ 2 * (2 ^ a * q) :=
    (Nat.lt_iff_add_one_le).trans (le_rowLen _ _)
  rw [hlt]
  simp only [decide_not, Bool.not_eq_true', decide_eq_false_iff_not]
  have hodd : ∀ d c, d * c = q → (d * (d + 1) ≤ 2 * (2 ^ a * q) ↔ d < 2 ^ (a + 1) * c) := by
    intro d c h
    have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; omega)
    rw [← h, e2, show 2 * (2 ^ a * (d * c)) = d * (2 * 2 ^ a * c) by ring, Nat.mul_le_mul_left_iff hd]
    omega
  have heven : ∀ d c, d * c = q → (2 ^ (a+1) * d * (2 ^ (a+1) * d + 1) ≤ 2 * (2 ^ a * q) ↔ 2 ^ (a + 1) * d < c) := by
    intro d c h
    have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; omega)
    rw [show 2 * (2 ^ a * q) = 2 ^ (a+1) * d * c by rw [← h]; ring, Nat.mul_le_mul_left_iff (by positivity)]
    omega
  constructor
  · rintro ⟨hle, hA⟩
    unfold A237048 at hA
    split_ifs at hA with h1 h2 h2
    · have hc : Nat.Coprime (j + 1) (2 ^ a) :=
        Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr h1))
      obtain ⟨c, hcq⟩ := hc.dvd_of_dvd_mul_left h2
      exact ⟨j + 1, c, hcq.symm, Or.inl ⟨rfl, (hodd _ _ hcq.symm).mp hle⟩⟩
    · exact absurd rfl hA
    · obtain ⟨h, hh⟩ : ∃ h, j + 1 = 2 * h := ⟨(j + 1) / 2, by omega⟩
      rw [hh, Nat.mul_div_cancel_left _ two_pos] at h2
      obtain ⟨k, hk⟩ := h2
      have hhn : h ≤ 2 ^ a * q := by rw [hh] at hle; nlinarith
      have hn : 2 ^ a * q = h * (2 * k + 1) := by
        have : 2 ^ a * q = 2 * h * k + h := by omega
        rw [this]; ring
      have hd : 2 ^ a ∣ h := by
        have hc : Nat.Coprime (2 ^ a) (2 * k + 1) :=
          Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr ⟨k, rfl⟩)
        exact hc.dvd_of_dvd_mul_right ⟨q, hn.symm⟩
      obtain ⟨d, rfl⟩ := hd
      have hdc : d * (2 * k + 1) = q := by
        have : 2 ^ a * q = 2 ^ a * (d * (2 * k + 1)) := by rw [hn]; ring
        exact (Nat.eq_of_mul_eq_mul_left hpa this).symm
      have hj : j + 1 = 2 ^ (a + 1) * d := by rw [hh, e2]; ring
      rw [hj] at hle
      exact ⟨d, 2 * k + 1, hdc, Or.inr ⟨hj, (heven _ _ hdc).mp hle⟩⟩
    · exact absurd rfl hA
  · rintro ⟨d, c, hdc, ⟨hj, hlt⟩ | ⟨hj, hlt⟩⟩
    · have hdo : d % 2 = 1 := by
        have : Odd (d * c) := by rw [hdc]; exact Nat.odd_iff.mpr hq
        exact Nat.odd_iff.mp (Nat.odd_mul.mp this).1
      refine ⟨by rw [hj]; exact (hodd _ _ hdc).mpr hlt, ?_⟩
      unfold A237048
      rw [hj, if_pos hdo, if_pos ⟨2 ^ a * c, by rw [← hdc]; ring⟩]
      exact one_ne_zero
    · have hco : Odd c := by
        have : Odd (d * c) := by rw [hdc]; exact Nat.odd_iff.mpr hq
        exact (Nat.odd_mul.mp this).2
      refine ⟨by rw [hj]; exact (heven _ _ hdc).mpr hlt, ?_⟩
      obtain ⟨k, rfl⟩ := hco
      unfold A237048
      have h3 : 2 ^ (a + 1) * d / 2 = 2 ^ a * d := by
        rw [e2, mul_assoc, Nat.mul_div_cancel_left _ two_pos]
      rw [hj, if_neg (by rw [e2, mul_assoc]; omega), h3, if_pos]
      · exact one_ne_zero
      · refine ⟨k, ?_⟩
        rw [← hdc, e2]
        have : 2 ^ a * (d * (2 * k + 1)) = 2 * 2 ^ a * d * k + 2 ^ a * d := by ring
        omega

/-- The multiplicative transport. -/
def Ph (g : ℕ → ℕ) (x : ℕ) : ℕ := (x.primeFactorsList.map g).prod

lemma Ph_one (g : ℕ → ℕ) : Ph g 1 = 1 := by simp [Ph]

lemma Ph_mul (g : ℕ → ℕ) {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) : Ph g (x * y) = Ph g x * Ph g y := by
  unfold Ph
  rw [((Nat.perm_primeFactorsList_mul hx hy).map g).prod_eq, List.map_append, List.prod_append]

lemma Ph_prime (g : ℕ → ℕ) {p : ℕ} (hp : p.Prime) : Ph g p = g p := by
  simp [Ph, Nat.primeFactorsList_prime hp]

lemma Ph_bounds (g : ℕ → ℕ) (t : ℕ) (hg : ∀ p, p.Prime → p ^ t ≤ g p ∧ g p ≤ 2 * p ^ t) (x : ℕ) :
    x ≠ 0 → x ^ t ≤ Ph g x ∧ Ph g x ≤ x * x ^ t := by
  induction x using Nat.recOnMul with
  | zero => intro h; exact absurd rfl h
  | one => intro _; simp [Ph_one]
  | prime p hp =>
    intro _
    rw [Ph_prime g hp]
    exact ⟨(hg p hp).1, (hg p hp).2.trans (Nat.mul_le_mul_right _ hp.two_le)⟩
  | mul a b iha ihb =>
    intro h
    have ha : a ≠ 0 := left_ne_zero_of_mul h
    have hb : b ≠ 0 := right_ne_zero_of_mul h
    rw [Ph_mul g ha hb, mul_pow]
    refine ⟨Nat.mul_le_mul (iha ha).1 (ihb hb).1, (Nat.mul_le_mul (iha ha).2 (ihb hb).2).trans (le_of_eq (by ring))⟩

lemma pow_gap (x t : ℕ) (hx : 1 ≤ x) (ht : x ^ 2 ≤ t) : x * x ^ t < (x + 1) ^ t := by
  have key : ∀ t : ℕ, x ^ t * (x + t) ≤ (x + 1) ^ t * x := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      calc x ^ (t + 1) * (x + (t + 1)) = x ^ t * (x * (x + t + 1)) := by ring
        _ ≤ x ^ t * ((x + 1) * (x + t)) := Nat.mul_le_mul_left _ (by nlinarith)
        _ = (x + 1) * (x ^ t * (x + t)) := by ring
        _ ≤ (x + 1) * ((x + 1) ^ t * x) := Nat.mul_le_mul_left _ ih
        _ = (x + 1) ^ (t + 1) * x := by ring
  have h1 := key t
  have hp : 0 < x ^ t := by positivity
  have h2 : x ^ t * (x * x) < x ^ t * (x + t) := Nat.mul_lt_mul_of_pos_left (by nlinarith) hp
  have h3 : (x * x ^ t) * x < (x + 1) ^ t * x := by
    calc (x * x ^ t) * x = x ^ t * (x * x) := by ring
      _ < _ := h2
      _ ≤ _ := h1
  exact lt_of_mul_lt_mul_right h3 (Nat.zero_le _)

lemma Ph_lt (g : ℕ → ℕ) (t B : ℕ) (hg : ∀ p, p.Prime → p ^ t ≤ g p ∧ g p ≤ 2 * p ^ t)
    (ht : B ^ 2 ≤ t) {x y : ℕ} (hx : 1 ≤ x) (hxy : x < y) (hy : y ≤ B) : Ph g x < Ph g y := by
  have h1 := (Ph_bounds g t hg x (by omega)).2
  have h2 := (Ph_bounds g t hg y (by omega)).1
  have h3 := pow_gap x t hx ((Nat.pow_le_pow_left (by omega) 2).trans ht)
  have h4 : (x + 1) ^ t ≤ y ^ t := Nat.pow_le_pow_left (by omega) t
  omega

lemma Ph_dvd (g : ℕ → ℕ) (hg : ∀ p, p.Prime → (g p).Prime ∨ p = 2) (q : ℕ) :
    q % 2 = 1 → ∀ x y, x * y = Ph g q → ∃ d c, d * c = q ∧ Ph g d = x ∧ Ph g c = y := by
  induction q using Nat.recOnMul with
  | zero => intro h; omega
  | one =>
    intro _ x y h
    rw [Ph_one] at h
    have := Nat.eq_one_of_mul_eq_one_right h
    have := Nat.eq_one_of_mul_eq_one_left h
    exact ⟨1, 1, rfl, by rw [Ph_one]; omega, by rw [Ph_one]; omega⟩
  | prime p hp =>
    intro h x y hxy
    rw [Ph_prime g hp] at hxy
    have hgp : (g p).Prime := (hg p hp).resolve_right (by rintro rfl; omega)
    rcases (Nat.dvd_prime hgp).mp ⟨y, hxy.symm⟩ with rfl | rfl
    · exact ⟨1, p, by simp, Ph_one g, by rw [Ph_prime g hp]; omega⟩
    · refine ⟨p, 1, by simp, Ph_prime g hp, ?_⟩
      rw [Ph_one]
      exact (Nat.eq_of_mul_eq_mul_left hgp.pos (by rw [hxy, mul_one])).symm
  | mul a b iha ihb =>
    intro h x y hxy
    have hab : Odd (a * b) := Nat.odd_iff.mpr h
    have ha : a % 2 = 1 := Nat.odd_iff.mp (Nat.odd_mul.mp hab).1
    have hb : b % 2 = 1 := Nat.odd_iff.mp (Nat.odd_mul.mp hab).2
    rw [Ph_mul g (by omega) (by omega)] at hxy
    obtain ⟨x1, x2, y1, y2, rfl, rfl, h1, h2⟩ : ∃ x1 x2 y1 y2, x = x1 * x2 ∧ y = y1 * y2 ∧
        x1 * y1 = Ph g a ∧ x2 * y2 = Ph g b := by
      by_cases hz : Ph g a * Ph g b = 0
      · have : ∀ c : ℕ, c % 2 = 1 → Ph g c ≠ 0 := by
          intro c hc h0
          unfold Ph at h0
          rw [List.prod_eq_zero_iff, List.mem_map] at h0
          obtain ⟨p, hp, hp0⟩ := h0
          have hpp := Nat.prime_of_mem_primeFactorsList hp
          rcases hg p hpp with h | h
          · rw [hp0] at h; exact Nat.not_prime_zero h
          · have := Nat.dvd_of_mem_primeFactorsList hp
            rw [h] at this; omega
        rcases Nat.mul_eq_zero.mp hz with h0 | h0
        · exact absurd h0 (this a ha)
        · exact absurd h0 (this b hb)
      · obtain ⟨x1, x2, ⟨y1, hy1⟩, ⟨y2, hy2⟩, hx⟩ := exists_dvd_and_dvd_of_dvd_mul (Dvd.intro y hxy)
        refine ⟨x1, x2, y1, y2, hx, ?_, hy1.symm, hy2.symm⟩
        have hx0 : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; exact hz (by rw [← hxy, zero_mul]))
        apply Nat.eq_of_mul_eq_mul_left hx0
        rw [hxy, hy1, hy2, hx]; ring
    obtain ⟨d1, c1, e1, e2, e3⟩ := iha ha x1 y1 h1
    obtain ⟨d2, c2, f1, f2, f3⟩ := ihb hb x2 y2 h2
    have n1 : d1 * c1 ≠ 0 := by omega
    have n2 : d2 * c2 ≠ 0 := by omega
    refine ⟨d1 * d2, c1 * c2, by rw [← e1, ← f1]; ring, ?_, ?_⟩
    · rw [Ph_mul g (left_ne_zero_of_mul n1) (left_ne_zero_of_mul n2), e2, f2]
    · rw [Ph_mul g (right_ne_zero_of_mul n1) (right_ne_zero_of_mul n2), e3, f3]

lemma exists_g (t : ℕ) (ht : 1 ≤ t) : ∃ g : ℕ → ℕ, g 2 = 2 ^ t ∧
    (∀ p, p.Prime → p ^ t ≤ g p ∧ g p ≤ 2 * p ^ t) ∧
    (∀ p, p.Prime → (g p).Prime ∨ p = 2) ∧ (∀ p, p.Prime → p ≠ 2 → Odd (g p)) := by
  have h : ∀ p : ℕ, ∃ r : ℕ, p.Prime → r.Prime ∧ p ^ t < r ∧ r ≤ 2 * p ^ t := by
    intro p
    by_cases hp : p.Prime
    · obtain ⟨r, h1, h2, h3⟩ := Nat.exists_prime_lt_and_le_two_mul (p ^ t)
        (pow_ne_zero _ hp.ne_zero)
      exact ⟨r, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose f hf using h
  refine ⟨fun p => if p = 2 then 2 ^ t else f p, by simp, ?_, ?_, ?_⟩
  · intro p hp
    by_cases h2 : p = 2
    · subst h2; simp
    · simp only [h2, if_false]; exact ⟨(hf p hp).2.1.le, (hf p hp).2.2⟩
  · intro p hp
    by_cases h2 : p = 2
    · exact Or.inr h2
    · left; simp only [h2, if_false]; exact (hf p hp).1
  · intro p hp h2
    simp only [h2, if_false]
    refine (hf p hp).1.odd_of_ne_two ?_
    have h3 := (hf p hp).2.1
    have h4 : p ^ 1 ≤ p ^ t := Nat.pow_le_pow_right hp.pos ht
    rw [pow_one] at h4
    have := hp.two_le
    omega

lemma Ph_odd (g : ℕ → ℕ) (hg : ∀ p, p.Prime → p ≠ 2 → Odd (g p)) (d : ℕ) :
    Odd d → Odd (Ph g d) := by
  induction d using Nat.recOnMul with
  | zero => intro h; simp at h
  | one => intro _; rw [Ph_one]; exact odd_one
  | prime p hp => intro h; rw [Ph_prime g hp]; exact hg p hp (by rintro rfl; revert h; decide)
  | mul a b iha ihb =>
    intro h
    have ⟨ha, hb⟩ := Nat.odd_mul.mp h
    rw [Ph_mul g (by rintro rfl; simp at ha) (by rintro rfl; simp at hb)]
    exact Nat.odd_mul.mpr ⟨iha ha, ihb hb⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a342594.main := by
  intro n hn
  obtain ⟨a, q, hqo, hnq⟩ := Nat.exists_eq_two_pow_mul_odd (n := n) (by omega)
  have hq : q % 2 = 1 := Nat.odd_iff.mp hqo
  apply Set.infinite_of_forall_exists_gt
  intro N
  set B := 2 * n with hB
  set t := B ^ 2 + N + 2 with ht
  obtain ⟨g, g2, gb, gp, go⟩ := exists_g t (by omega)
  have hBt : B ^ 2 ≤ t := by omega
  have hBq : 2 ^ (a + 1) * q = B := by rw [hB, hnq]; ring
  have hM : Ph g (2 ^ (a + 1)) = 2 ^ ((a + 1) * t) := by
    have : ∀ k, Ph g (2 ^ k) = 2 ^ (k * t) := by
      intro k
      induction k with
      | zero => simp [Ph_one]
      | succ k ih => rw [pow_succ, Ph_mul g (by positivity) two_ne_zero, ih,
          Ph_prime g Nat.prime_two, g2, ← pow_add]; congr 1; ring
    exact this _
  obtain ⟨b, hb⟩ : ∃ b, (a + 1) * t = b + 1 := ⟨(a + 1) * t - 1, by
    have : 0 < (a + 1) * t := by positivity
    omega⟩
  have hQ : Ph g q % 2 = 1 := Nat.odd_iff.mp (Ph_odd g go q hqo)
  have hMd : ∀ d, d ≠ 0 → Ph g (2 ^ (a + 1) * d) = 2 ^ (b + 1) * Ph g d := by
    intro d hd; rw [Ph_mul g (by positivity) hd, hM, hb]
  have lt_iff : ∀ x y, 1 ≤ x → x ≤ B → 1 ≤ y → y ≤ B → (x < y ↔ Ph g x < Ph g y) := by
    intro x y hx hxB hy hyB
    constructor
    · intro h; exact Ph_lt g t B gb hBt hx h hyB
    · intro h
      rcases lt_trichotomy x y with h1 | h1 | h1
      · exact h1
      · subst h1; omega
      · have := Ph_lt g t B gb hBt hy h1 hxB; omega
  have bd : ∀ d c, d * c = q → 1 ≤ d ∧ 1 ≤ c ∧ d ≤ B ∧ c ≤ B ∧
      1 ≤ 2 ^ (a+1) * d ∧ 2 ^ (a + 1) * d ≤ B ∧ 1 ≤ 2 ^ (a+1) * c ∧ 2 ^ (a + 1) * c ≤ B := by
    intro d c h
    have hd : 1 ≤ d := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have hc : 1 ≤ c := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have hp : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
    have d1 : d ≤ q := by rw [← h]; exact Nat.le_mul_of_pos_right _ hc
    have c1 : c ≤ q := by rw [← h]; exact Nat.le_mul_of_pos_left _ hd
    have d2 := Nat.mul_le_mul_left (2 ^ (a + 1)) d1
    have c2 := Nat.mul_le_mul_left (2 ^ (a + 1)) c1
    have d3 := Nat.le_mul_of_pos_left d hp
    have c3 := Nat.le_mul_of_pos_left c hp
    rw [hBq] at d2 c2
    exact ⟨hd, hc, by omega, by omega, by omega, d2, by omega, c2⟩
  have hLB : ∀ j ∈ L (2 ^ a * q), j + 1 ≤ B ∧ (j % 2 = (Ph g (j + 1) - 1) % 2) ∧ 1 ≤ Ph g (j + 1) := by
    intro j hj
    obtain ⟨d, c, hdc, ⟨h1, _⟩ | ⟨h1, _⟩⟩ := (mem_L a q j hq).mp hj
    · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := bd d c hdc
      have hdo : Odd d := (Nat.odd_mul.mp (by rw [hdc]; exact hqo : Odd (d * c))).1
      have h2 := Nat.odd_iff.mp (Ph_odd g go d hdo)
      have h3 := Nat.odd_iff.mp hdo
      rw [h1]
      exact ⟨b3, by omega, by omega⟩
    · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := bd d c hdc
      have hdo : Odd d := (Nat.odd_mul.mp (by rw [hdc]; exact hqo : Odd (d * c))).1
      have h2 := Nat.odd_iff.mp (Ph_odd g go d hdo)
      have h4 : 1 ≤ 2 ^ (b + 1) * Ph g d := Nat.mul_pos (by positivity) (by omega)
      have h5 : 2 ^ (b + 1) * Ph g d = 2 * (2 ^ b * Ph g d) := by ring
      have h6 : 2 ^ (a + 1) * d = 2 * (2 ^ a * d) := by ring
      rw [h1, hMd d (by omega)]
      exact ⟨b6, by omega, h4⟩
  have hL : L (2 ^ b * Ph g q) = (L (2 ^ a * q)).map (fun i => Ph g (i + 1) - 1) := by
    have hs : ∀ n, (L n).Pairwise (· < ·) := fun n => (List.pairwise_lt_range).filter _
    have hs2 : ((L (2 ^ a * q)).map (fun i => Ph g (i + 1) - 1)).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      refine (hs _).imp_of_mem ?_
      intro i j hi hj hij
      have := Ph_lt g t B gb hBt (by omega) (by omega : i + 1 < j + 1) (hLB j hj).1
      have := (hLB i hi).2.2
      omega
    refine List.Perm.eq_of_pairwise' ((hs _).imp le_of_lt) (hs2.imp le_of_lt) ?_
    rw [List.perm_ext_iff_of_nodup ((hs _).imp ne_of_lt) (hs2.imp ne_of_lt)]
    intro j
    rw [mem_L b (Ph g q) j hQ, List.mem_map]
    constructor
    · rintro ⟨x, y, hxy, hor⟩
      obtain ⟨d, c, hdc, rfl, rfl⟩ := Ph_dvd g gp q hq x y hxy
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := bd d c hdc
      rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← hMd c (by omega)] at h2
        refine ⟨d - 1, (mem_L a q _ hq).mpr ⟨d, c, hdc, Or.inl ⟨by omega, (lt_iff _ _ b1 b3 b7 b8).mpr h2⟩⟩, ?_⟩
        rw [Nat.sub_add_cancel b1]; omega
      · rw [← hMd d (by omega)] at h1 h2
        refine ⟨2 ^ (a + 1) * d - 1, (mem_L a q _ hq).mpr ⟨d, c, hdc, Or.inr ⟨by omega, (lt_iff _ _ b5 b6 b2 b4).mpr h2⟩⟩, ?_⟩
        rw [Nat.sub_add_cancel b5]; omega
    · rintro ⟨i, hi, rfl⟩
      have h0 := (hLB i hi).2.2
      obtain ⟨d, c, hdc, hor⟩ := (mem_L a q i hq).mp hi
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := bd d c hdc
      refine ⟨Ph g d, Ph g c, by rw [← Ph_mul g (by omega) (by omega), hdc], ?_⟩
      rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        rw [← hMd c (by omega), Nat.sub_add_cancel h0, h1]
        exact ⟨rfl, (lt_iff _ _ b1 b3 b7 b8).mp h2⟩
      · right
        rw [← hMd d (by omega), Nat.sub_add_cancel h0, h1]
        exact ⟨rfl, (lt_iff _ _ b5 b6 b2 b4).mp h2⟩
  have hm1 : 1 ≤ 2 ^ b * Ph g q := Nat.mul_pos (by positivity) (by omega)
  refine ⟨2 ^ b * Ph g q, ⟨hm1, ?_⟩, ?_⟩
  · apply pattern_congr _ _ hm1 hn
    rw [F_eq, F_eq, hL, hnq, List.map_map]
    apply List.map_congr_left
    intro i hi
    obtain ⟨_, h2, h3⟩ := hLB i hi
    simp only [Function.comp]
    exact neg_one_pow_congr (by rw [Nat.even_iff, Nat.even_iff]; omega)
  · have h1 : t ≤ (a + 1) * t := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : b < 2 ^ b := Nat.lt_two_pow_self
    have h3 : 2 ^ b ≤ 2 ^ b * Ph g q := Nat.le_mul_of_pos_right _ (by omega)
    omega
