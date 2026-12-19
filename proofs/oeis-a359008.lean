import OMAStatements.S_oeis_a359008
import Mathlib

namespace OMA.Aux359008
open OMA.S_oeis_a359008

def ps (k : ℕ) : ℕ := (walkState k).1
def vs (k : ℕ) : Finset ℕ := (walkState k).2
def fw (n : ℕ) : ℕ := n + (n / 2 + 1)
def bw (n : ℕ) : ℕ := n - (n / 2 + 1)

lemma ws_succ (k : ℕ) : walkState (k + 1) =
    (greedyNext (walkState k).1 (walkState k).2, insert (walkState k).1 (walkState k).2) := by
  unfold walkState
  rw [Function.iterate_succ_apply']

lemma ps_zero : ps 0 = 0 := rfl
lemma vs_zero : vs 0 = {0} := rfl
lemma ps_succ (k : ℕ) : ps (k + 1) = greedyNext (ps k) (vs k) := by
  simp only [ps, vs, ws_succ]
lemma vs_succ (k : ℕ) : vs (k + 1) = insert (ps k) (vs k) := by
  simp only [ps, vs, ws_succ]

lemma mem_vs (k y : ℕ) : y ∈ vs k ↔ y = 0 ∨ ∃ j < k, ps j = y := by
  induction k with
  | zero => simp [vs_zero]
  | succ k ih =>
    rw [vs_succ, Finset.mem_insert, ih]
    constructor
    · rintro (h | h | ⟨j, hj, h⟩)
      · exact Or.inr ⟨k, by omega, h.symm⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, by omega, h⟩
    · rintro (h | ⟨j, hj, h⟩)
      · exact Or.inr (Or.inl h)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
        · exact Or.inr (Or.inr ⟨j, hj, h⟩)
        · subst hj; exact Or.inl h.symm

lemma ps_succ_cases (k : ℕ) :
    (bw (ps k) ∉ vs k ∧ ps (k + 1) = bw (ps k)) ∨ (bw (ps k) ∈ vs k ∧ ps (k + 1) = fw (ps k)) := by
  rw [ps_succ]; unfold greedyNext
  by_cases h : backward (ps k) ∈ vs k
  · right; exact ⟨h, by rw [if_pos h]; rfl⟩
  · left; exact ⟨h, by rw [if_neg h]; rfl⟩

lemma down (j z : ℕ) (hz : ps j = z) : ∃ i ≤ j + 1, ps i = bw z := by
  rcases ps_succ_cases j with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact ⟨j + 1, le_rfl, by rw [h2, hz]⟩
  · rw [hz] at h1
    rcases (mem_vs j _).1 h1 with h | ⟨i, hi, h⟩
    · exact ⟨0, by omega, by rw [h]; rfl⟩
    · exact ⟨i, by omega, h⟩

lemma fw_pre (p : ℕ) (hp : p % 3 ≠ 0) : ∃ p', fw p' = p := by
  have : fw (2 * (p / 3)) = p ∨ fw (2 * (p / 3) + 1) = p := by unfold fw; omega
  rcases this with h | h
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩

theorem keyP : ∀ k x, ps k = fw x → ∃ j < k, ps j = x := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro x hx
  rcases k with _ | m
  · rw [ps_zero] at hx; unfold fw at hx; omega
  rcases ps_succ_cases m with ⟨_, h2⟩ | ⟨_, h2⟩
  · rw [h2] at hx
    by_cases hp : ps m % 3 = 0
    · rcases m with _ | m'
      · rw [ps_zero] at hx; unfold bw fw at hx; omega
      rcases ps_succ_cases m' with ⟨_, g2⟩ | ⟨_, g2⟩
      · have hq : ps m' % 3 ≠ 0 := by
          rw [g2] at hx hp; unfold bw fw at *; omega
        obtain ⟨q', hq'⟩ := fw_pre _ hq
        obtain ⟨j, hj, hjq⟩ := ih m' (by omega) q' hq'.symm
        obtain ⟨i1, hi1, h1⟩ := down j q' hjq
        obtain ⟨i2, hi2, h2'⟩ := down i1 _ h1
        refine ⟨i2, by omega, ?_⟩
        rw [h2']; rw [g2] at hx; rw [← hq'] at hx; unfold bw fw at *; omega
      · rw [g2] at hp; unfold fw at hp; omega
    · obtain ⟨p', hp'⟩ := fw_pre _ hp
      obtain ⟨j, hj, hjp⟩ := ih m (by omega) p' hp'.symm
      obtain ⟨i, hi, h⟩ := down j p' hjp
      refine ⟨i, by omega, ?_⟩
      rw [h]; rw [← hp'] at hx; unfold bw fw at *; omega
  · rw [h2] at hx
    exact ⟨m, by omega, by unfold fw at hx; omega⟩

theorem inj : ∀ k, ∀ i < k, ps i ≠ ps k := by
  intro k
  induction k with
  | zero => intro i hi; omega
  | succ m ih =>
    intro i hi heq
    rcases ps_succ_cases m with ⟨h1, h2⟩ | ⟨_, h2⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · exact h1 ((mem_vs m _).2 (Or.inr ⟨i, hi, by rw [heq, h2]⟩))
      · subst hi
        rw [h2] at heq
        have h0 : ps i = 0 := by unfold bw at heq; omega
        exact h1 ((mem_vs i _).2 (Or.inl (by rw [h0]; rfl)))
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · rw [h2] at heq
        obtain ⟨j, hj, hjm⟩ := keyP i _ heq
        exact ih j (by omega) hjm
      · subst hi
        rw [h2] at heq; unfold fw at heq; omega

theorem noblock (k : ℕ) : ¬ blockedAt (ps k) (vs k) := by
  rintro ⟨_, h2⟩
  rcases (mem_vs k _).1 h2 with h | ⟨j, hj, h⟩
  · unfold forward label at h; omega
  · obtain ⟨i, hi, hik⟩ := keyP j _ h
    exact inj k i (by omega) hik

def Cset (y : ℕ) : Prop := ∀ k, ps k ≠ y

lemma C1 (y : ℕ) (h : Cset y) : Cset (2 * y + 1) ∧ Cset (2 * y + 2) := by
  constructor
  · intro k hk
    obtain ⟨i, _, hi⟩ := down k _ hk
    exact h i (by rw [hi]; unfold bw; omega)
  · intro k hk
    obtain ⟨i, _, hi⟩ := down k _ hk
    exact h i (by rw [hi]; unfold bw; omega)

lemma C2 (x : ℕ) (h : Cset x) : Cset (fw x) := by
  intro k hk
  obtain ⟨j, _, hj⟩ := keyP k x hk
  exact h j hj

lemma C3 (y : ℕ) (h3 : y % 3 = 0) (h0 : y ≠ 0) (ha : Cset (2 * y + 1)) (hb : Cset (2 * y + 2)) :
    Cset y := by
  intro k hk
  rcases k with _ | m
  · rw [ps_zero] at hk; omega
  rcases ps_succ_cases m with ⟨_, h2⟩ | ⟨_, h2⟩
  · rw [h2] at hk
    have : ps m = 2 * y + 1 ∨ ps m = 2 * y + 2 := by unfold bw at hk; omega
    rcases this with h | h
    · exact ha m h
    · exact hb m h
  · rw [h2] at hk; unfold fw at hk; omega

def IntC (A B : ℕ) : Prop := ∀ m, A < m + 2 → m + 2 ≤ B → Cset m

lemma I2 (A B : ℕ) (hA : 1 ≤ A) (h : IntC A B) : IntC (2 * A) (2 * B) := by
  intro m h1 h2
  rcases Nat.even_or_odd' m with ⟨t, rfl | rfl⟩
  · have := (C1 (t - 1) (h (t - 1) (by omega) (by omega))).2
    rwa [show 2 * (t - 1) + 2 = 2 * t by omega] at this
  · exact (C1 t (h t (by omega) (by omega))).1

lemma I3 (A B : ℕ) (hA : 1 ≤ A) (h : IntC A B) : IntC (3 * A) (3 * B) := by
  have h2 := I2 A B hA h
  have h4 := I2 (2 * A) (2 * B) (by omega) h2
  intro m g1 g2
  have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hm with hm | hm | hm
  · obtain ⟨t, rfl⟩ : ∃ t, m = 3 * t := ⟨m / 3, by omega⟩
    apply C3 _ (by omega) (by omega)
    · have := C2 _ (h4 (4 * t) (by omega) (by omega))
      rwa [show fw (4 * t) = 2 * (3 * t) + 1 by unfold fw; omega] at this
    · have := C2 _ (h4 (4 * t + 1) (by omega) (by omega))
      rwa [show fw (4 * t + 1) = 2 * (3 * t) + 2 by unfold fw; omega] at this
  · obtain ⟨t, rfl⟩ : ∃ t, m = 3 * t + 1 := ⟨m / 3, by omega⟩
    have := C2 _ (h2 (2 * t) (by omega) (by omega))
    rwa [show fw (2 * t) = 3 * t + 1 by unfold fw; omega] at this
  · obtain ⟨t, rfl⟩ : ∃ t, m = 3 * t + 2 := ⟨m / 3, by omega⟩
    have := C2 _ (h2 (2 * t + 1) (by omega) (by omega))
    rwa [show fw (2 * t + 1) = 3 * t + 2 by unfold fw; omega] at this

end OMA.Aux359008

namespace OMA.Aux359008
open OMA.S_oeis_a359008

def Sm (s : ℕ) : Prop := ∃ a b, s = 2 ^ a * 3 ^ b

lemma Sm_mul {s t : ℕ} (hs : Sm s) (ht : Sm t) : Sm (s * t) := by
  obtain ⟨a, b, rfl⟩ := hs
  obtain ⟨c, d, rfl⟩ := ht
  exact ⟨a + c, b + d, by rw [pow_add, pow_add]; ring⟩

lemma Sm_pos {s : ℕ} (hs : Sm s) : 1 ≤ s := by
  obtain ⟨a, b, rfl⟩ := hs
  exact Nat.one_le_iff_ne_zero.2 (by positivity)

lemma ISm (A B : ℕ) (hA : 1 ≤ A) (h : IntC A B) : ∀ s, Sm s → IntC (s * A) (s * B) := by
  rintro s ⟨a, b, rfl⟩
  induction a with
  | zero =>
    induction b with
    | zero => simpa using h
    | succ b ih =>
      have hpos : 1 ≤ 2 ^ 0 * 3 ^ b * A := by
        have : 1 ≤ 2 ^ 0 * 3 ^ b := Sm_pos ⟨0, b, rfl⟩
        nlinarith
      have := I3 _ _ hpos ih
      rw [show 2 ^ 0 * 3 ^ (b + 1) * A = 3 * (2 ^ 0 * 3 ^ b * A) by ring,
        show 2 ^ 0 * 3 ^ (b + 1) * B = 3 * (2 ^ 0 * 3 ^ b * B) by ring]
      exact this
  | succ a ih =>
    have hpos : 1 ≤ 2 ^ a * 3 ^ b * A := by
      have : 1 ≤ 2 ^ a * 3 ^ b := Sm_pos ⟨a, b, rfl⟩
      nlinarith
    have := I2 _ _ hpos ih
    rw [show 2 ^ (a + 1) * 3 ^ b * A = 2 * (2 ^ a * 3 ^ b * A) by ring,
      show 2 ^ (a + 1) * 3 ^ b * B = 2 * (2 ^ a * 3 ^ b * B) by ring]
    exact this

lemma chain (A B p q : ℕ) (hA : 1 ≤ A) (h : IntC A B) (hq : Sm q) (hp : Sm p) (hqp : q ≤ p)
    (hpq : p * A ≤ q * B) : ∀ k s, Sm s → IntC (s * q ^ k * A) (s * p ^ k * B) := by
  intro k
  induction k with
  | zero => intro s hs; simpa using ISm A B hA h s hs
  | succ k ih =>
    intro s hs m h1 h2
    by_cases hc : m + 2 ≤ s * q * p ^ k * B
    · exact ih (s * q) (Sm_mul hs hq) m
        (by rw [show s * q * q ^ k * A = s * q ^ (k + 1) * A by ring]; exact h1) hc
    · have hqk : q ^ k ≤ p ^ k := Nat.pow_le_pow_left hqp k
      have hle : s * p * q ^ k * A ≤ s * q * p ^ k * B :=
        calc s * p * q ^ k * A = s * (q ^ k * (p * A)) := by ring
          _ ≤ s * (q ^ k * (q * B)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpq)
          _ ≤ s * (p ^ k * (q * B)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hqk)
          _ = s * q * p ^ k * B := by ring
      exact ih (s * p) (Sm_mul hs hp) m (by omega)
        (by rw [show s * p * p ^ k * B = s * p ^ (k + 1) * B by ring]; exact h2)

lemma bern (q : ℕ) : ∀ k, q ^ k * (q + k) ≤ (q + 1) ^ k * q := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    calc q ^ (k + 1) * (q + (k + 1)) = q ^ k * (q * (q + k + 1)) := by ring
      _ ≤ q ^ k * ((q + 1) * (q + k)) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = (q + 1) * (q ^ k * (q + k)) := by ring
      _ ≤ (q + 1) * ((q + 1) ^ k * q) := Nat.mul_le_mul_left _ ih
      _ = (q + 1) ^ (k + 1) * q := by ring

lemma two_le (p q : ℕ) (hq : 1 ≤ q) (hqp : q < p) : 2 * q ^ q ≤ p ^ q := by
  have h1 := bern q q
  have h2 : 2 * q ^ q ≤ (q + 1) ^ q := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < q by omega)
    calc 2 * q ^ q * q = q ^ q * (q + q) := by ring
      _ ≤ _ := h1
  exact h2.trans (Nat.pow_le_pow_left (by omega) q)

lemma cof (A B p q : ℕ) (hA : 1 ≤ A) (hAB : A ≤ B) (h : IntC A B) (hq : Sm q) (hp : Sm p)
    (hqp : q < p) (hpq : p * A ≤ q * B) : ∀ m, q ^ q * A < m + 2 → Cset m := by
  have hq1 := Sm_pos hq
  have h2q := two_le p q hq1 hqp
  have ch := chain A B p q hA h hq hp hqp.le hpq q
  have inner : ∀ j m, q ^ q * A < m + 2 → m + 2 ≤ 2 ^ j * (q ^ q * A) → Cset m := by
    intro j
    induction j with
    | zero => intro m h1 h2; simp at h2; omega
    | succ j ih =>
      intro m h1 h2
      by_cases hc : m + 2 ≤ 2 ^ j * (q ^ q * A)
      · exact ih m h1 hc
      · have hs : Sm (2 ^ j) := ⟨j, 0, by simp⟩
        have hb : 2 ^ (j + 1) * (q ^ q * A) ≤ 2 ^ j * p ^ q * B :=
          calc 2 ^ (j + 1) * (q ^ q * A) = 2 ^ j * (2 * q ^ q) * A := by ring
            _ ≤ 2 ^ j * p ^ q * A := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2q)
            _ ≤ 2 ^ j * p ^ q * B := Nat.mul_le_mul_left _ hAB
        exact ch (2 ^ j) hs m (by rw [mul_assoc]; omega) (by omega)
  intro m hm
  have hW : 1 ≤ q ^ q * A := Nat.mul_le_mul (Nat.one_le_pow _ _ (by omega)) hA
  have hlt : m + 2 < 2 ^ (m + 2) := Nat.lt_two_pow_self
  exact inner (m + 2) m hm (by nlinarith)

lemma core (N T1 T2 X1 X2 : ℕ) (hX1 : 0 < X1) (hX2 : 0 < X2) (hT : X1 ≤ T1)
    (he : N * T1 / X1 = N * T2 / X2) : N * (T2 * X1) < (N + 1) * (T1 * X2) := by
  have e1 := Nat.div_add_mod (N * T1) X1
  have e2 := Nat.div_add_mod (N * T2) X2
  have r1 := Nat.mod_lt (N * T1) hX1
  have r2 := Nat.mod_lt (N * T2) hX2
  set i := N * T2 / X2
  rw [he] at e1
  set s1 := N * T1 % X1
  set s2 := N * T2 % X2
  have f2 : N * T2 * X1 = (X2 * i + s2) * X1 := by rw [e2]
  have f1 : N * T1 * X2 = (X1 * i + s1) * X2 := by rw [e1]
  have g1 : s2 * X1 < X2 * X1 := Nat.mul_lt_mul_of_pos_right r2 hX1
  have g2 : X1 * X2 ≤ T1 * X2 := Nat.mul_le_mul_right _ hT
  nlinarith

lemma ne3 (b1 b2 a1 a2 : ℕ) (hb : b1 < b2) : 3 ^ b2 * 2 ^ a1 ≠ 3 ^ b1 * 2 ^ a2 := by
  intro h
  have e : 3 ^ b2 = 3 ^ b1 * 3 ^ (b2 - b1) := by rw [← pow_add]; congr 1; omega
  rw [e, mul_assoc] at h
  have h' := Nat.eq_of_mul_eq_mul_left (by positivity) h
  have hd : 3 ∣ 2 ^ a2 := by
    rw [← h']
    exact Dvd.dvd.mul_right (dvd_pow_self 3 (by omega)) _
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hd
  omega

lemma pigeon (N : ℕ) (hN : 1 ≤ N) : ∃ p q, Sm p ∧ Sm q ∧ q < p ∧ N * p < (N + 1) * q := by
  let L : ℕ → ℕ := fun b => Nat.log 2 (3 ^ b)
  have hL1 : ∀ b, 2 ^ L b ≤ 3 ^ b := fun b => Nat.pow_log_le_self 2 (by positivity)
  have hL2 : ∀ b, 3 ^ b < 2 ^ (L b + 1) := fun b => Nat.lt_pow_succ_log_self (by norm_num) _
  let box : ℕ → ℕ := fun b => N * 3 ^ b / 2 ^ L b
  have hmap : ∀ b ∈ Finset.range (N + 1), box b ∈ Finset.Ico N (2 * N) := by
    intro b _
    rw [Finset.mem_Ico]
    constructor
    · rw [Nat.le_div_iff_mul_le (by positivity)]
      exact Nat.mul_le_mul_left _ (hL1 b)
    · rw [Nat.div_lt_iff_lt_mul (by positivity)]
      have := hL2 b
      rw [pow_succ] at this
      nlinarith
  have hcard : (Finset.Ico N (2 * N)).card < (Finset.range (N + 1)).card := by
    simp; omega
  obtain ⟨b1, _, b2, _, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmap
  have c12 := core N (3 ^ b1) (3 ^ b2) (2 ^ L b1) (2 ^ L b2) (by positivity) (by positivity)
    (hL1 b1) heq
  have c21 := core N (3 ^ b2) (3 ^ b1) (2 ^ L b2) (2 ^ L b1) (by positivity) (by positivity)
    (hL1 b2) heq.symm
  have hne' : 3 ^ b2 * 2 ^ L b1 ≠ 3 ^ b1 * 2 ^ L b2 := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ne3 _ _ _ _ h
    · exact fun e => ne3 _ _ _ _ h e.symm
  have sm1 : Sm (3 ^ b2 * 2 ^ L b1) := ⟨L b1, b2, by ring⟩
  have sm2 : Sm (3 ^ b1 * 2 ^ L b2) := ⟨L b2, b1, by ring⟩
  rcases lt_or_gt_of_ne hne' with h | h
  · exact ⟨_, _, sm2, sm1, h, c21⟩
  · exact ⟨_, _, sm1, sm2, h, c12⟩

theorem final : ∀ n : ℕ, ∃ k : ℕ,
    (∀ j, j < k → ¬ blockedAt (walkState j).1 (walkState j).2) ∧ (walkState k).1 = n := by
  intro n
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  have hC : Cset n := fun k hk => hcon k (fun j _ => noblock j) hk
  have hI : IntC (n + 1) (n + 2) := by
    intro m h1 h2
    have : m = n := by omega
    subst this
    exact hC
  obtain ⟨p, q, hp, hq, hqp, hpq⟩ := pigeon (n + 1) (by omega)
  have hpq' : p * (n + 1) ≤ q * (n + 2) := by nlinarith
  have hcof := cof (n + 1) (n + 2) p q (by omega) (by omega) hI hq hp hqp hpq'
  set W := q ^ q * (n + 1)
  have hmaps : ∀ k ∈ Finset.range (W + 1), ps k ∈ Finset.range W := by
    intro k _
    rw [Finset.mem_range]
    by_contra hk
    exact hcof (ps k) (by omega) k rfl
  have hcard : (Finset.range W).card < (Finset.range (W + 1)).card := by simp
  obtain ⟨i, _, j, _, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rcases lt_or_gt_of_ne hij with h | h
  · exact inj j i h heq
  · exact inj i j h heq.symm

end OMA.Aux359008

theorem OMA.solution : type_of% @OMA.S_oeis_a359008.main := OMA.Aux359008.final
