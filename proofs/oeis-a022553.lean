import OMAStatements.S_oeis_a022553
import Mathlib

namespace A022553Proof

open OMA.S_oeis_a022553

theorem lex_iff : ∀ a b : List Bool, lexLess a b ↔ a < b
  | [], [] => by simp [lexLess]
  | [], _ :: _ => by simp [lexLess, List.nil_lt_cons]
  | _ :: _, [] => by simp [lexLess, List.not_lt_nil]
  | x :: xs, y :: ys => by
      cases x <;> cases y <;> simp [lexLess, lex_iff xs ys, List.cons_lt_cons_iff]

theorem lt_append_of_not_prefix :
    ∀ (a b s t : List Bool), a < b → ¬ a <+: b → a ++ s < b ++ t
  | [], b, s, t, _, hp => absurd (List.nil_prefix) hp
  | x :: xs, [], s, t, h, _ => absurd h (List.not_lt_nil _)
  | x :: xs, y :: ys, s, t, h, hp => by
      rw [List.cons_lt_cons_iff] at h
      simp only [List.cons_append, List.cons_lt_cons_iff]
      rcases h with h | ⟨rfl, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨rfl, lt_append_of_not_prefix xs ys s t h
          (fun hh => hp (List.cons_prefix_cons.2 ⟨rfl, hh⟩))⟩

theorem append_lt_append_left_iff : ∀ (v x u : List Bool), v ++ x < v ++ u ↔ x < u
  | [], x, u => by simp
  | a :: v, x, u => by simp [append_lt_append_left_iff v x u]

theorem lt_of_append_lt_eqlen (u x a b : List Bool) (hl : u.length = x.length)
    (h : u ++ a < x ++ b) : u < x ∨ u = x := by
  rcases lt_trichotomy u x with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr h1
  · exfalso
    have hp : ¬ x <+: u := fun hp => h1.ne' (hp.eq_of_length hl.symm).symm
    exact lt_asymm h (lt_append_of_not_prefix x u b a h1 hp)

theorem lyndon_lt_rotate {w : List Bool} (hw : isLyndonWord w) {i : ℕ} (h0 : 0 < i)
    (hi : i < w.length) : w < w.rotate i := by
  have h := hw.2 ⟨i, hi⟩ h0
  rw [lex_iff] at h
  rw [List.rotate_eq_drop_append_take hi.le]
  have hp : ¬ w <+: w.drop i := fun hp => by
    have := hp.length_le
    simp at this
    omega
  simpa using lt_append_of_not_prefix w (w.drop i) [] (w.take i) h hp

theorem lyndon_of_min {w : List Bool} (hne : w ≠ [])
    (h : ∀ i, 0 < i → i < w.length → w < w.rotate i) : isLyndonWord w := by
  refine ⟨hne, ?_⟩
  rintro ⟨i, hi⟩ h0
  change 0 < i at h0
  change lexLess w (w.drop i)
  rw [lex_iff]
  have hw : w.take i ++ w.drop i = w := List.take_append_drop i w
  have hrot : w.rotate i = w.drop i ++ w.take i := List.rotate_eq_drop_append_take hi.le
  have hvl : (w.drop i).length = w.length - i := List.length_drop ..
  have hul : (w.take i).length = i := by simp; omega
  rcases lt_trichotomy w (w.drop i) with h1 | h1 | h1
  · exact h1
  · exfalso
    have := congrArg List.length h1
    omega
  · exfalso
    by_cases hp : w.drop i <+: w
    · obtain ⟨x, hx⟩ := hp
      have hxl : x.length = i := by
        have := congrArg List.length hx
        simp only [List.length_append] at this
        omega
      have r1 := h i h0 hi
      rw [hrot] at r1
      have r1' : x < w.take i := by
        rw [← append_lt_append_left_iff (w.drop i), hx]
        exact r1
      have r2 := h (w.drop i).length (by omega) (by omega)
      have e : w.rotate (w.drop i).length = x ++ w.drop i := by
        have := List.rotate_append_length_eq (w.drop i) x
        rwa [hx] at this
      rw [e] at r2
      conv_lhs at r2 => rw [← hw]
      rcases lt_of_append_lt_eqlen (w.take i) x _ _ (by omega) r2 with h3 | h3
      · exact lt_asymm h3 r1'
      · rw [h3] at r1'
        exact lt_irrefl _ r1'
    · have := lt_append_of_not_prefix (w.drop i) w (w.take i) [] h1 hp
      rw [List.append_nil, ← hrot] at this
      exact lt_asymm this (h i h0 hi)

def ct (l : List Bool) : ℕ := (l.filter (fun b => b)).length

theorem ct_append (a b : List Bool) : ct (a ++ b) = ct a + ct b := by
  simp [ct, List.filter_append]

theorem ct_rotate (l : List Bool) (k : ℕ) : ct (l.rotate k) = ct l := by
  unfold ct
  exact ((List.rotate_perm l k).filter _).length_eq

def pw (u : List Bool) (k : ℕ) : List Bool := (List.replicate k u).flatten

theorem pw_succ (u : List Bool) (k : ℕ) : pw u (k + 1) = u ++ pw u k := by
  simp [pw, List.replicate_succ]

theorem pw_length (u : List Bool) (k : ℕ) : (pw u k).length = k * u.length := by
  induction k with
  | zero => simp [pw]
  | succ k ih => rw [pw_succ, List.length_append, ih]; ring

theorem pw_ct (u : List Bool) (k : ℕ) : ct (pw u k) = k * ct u := by
  induction k with
  | zero => simp [pw, ct]
  | succ k ih => rw [pw_succ, ct_append, ih]; ring

theorem pw_take (u : List Bool) (k : ℕ) (hk : 0 < k) : (pw u k).take u.length = u := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [pw_succ]
  simp

theorem pw_shift (a b : List Bool) (k : ℕ) : pw (a ++ b) k ++ a = a ++ pw (b ++ a) k := by
  induction k with
  | zero => simp [pw]
  | succ k ih => rw [pw_succ, pw_succ, List.append_assoc, ih]; simp

theorem pw_rotate (u : List Bool) (k j : ℕ) (hj : j ≤ u.length) :
    (pw u k).rotate j = pw (u.rotate j) k := by
  cases k with
  | zero => simp [pw]
  | succ k =>
    rw [List.rotate_eq_drop_append_take hj]
    have hu : u = u.take j ++ u.drop j := (List.take_append_drop j u).symm
    have ha : (u.take j).length = j := by simp; omega
    generalize u.take j = a at hu ha
    generalize u.drop j = b at hu
    subst hu ha
    rw [pw_succ, List.append_assoc, List.rotate_append_length_eq, List.append_assoc, pw_shift,
      pw_succ, List.append_assoc]

theorem comm_pw (x : List Bool) :
    ∀ (k : ℕ) (y : List Bool), y.length = k * x.length → y ++ x = x ++ y → y = pw x k
  | 0, y, hl, _ => by
    simp at hl
    simp [hl, pw]
  | k + 1, y, hl, h => by
    have hle : x.length ≤ y.length := by rw [hl, Nat.succ_mul]; omega
    have h1 : y.take x.length = x := by
      have := congrArg (List.take x.length) h
      simpa [List.take_append_of_le_length hle] using this
    have hy : y = x ++ y.drop x.length := by
      conv_lhs => rw [← List.take_append_drop x.length y, h1]
    have h2 : y.drop x.length ++ x = x ++ y.drop x.length := by
      rw [hy] at h
      simpa using h
    have hl' : (y.drop x.length).length = k * x.length := by
      rw [List.length_drop, hl, Nat.succ_mul]
      omega
    rw [hy, comm_pw x k _ hl' h2, pw_succ]

theorem exists_per (w : List Bool) : ∃ k, 0 < k ∧ w.rotate k = w := by
  by_cases hw : w = []
  · exact ⟨1, one_pos, by simp [hw]⟩
  · exact ⟨w.length, List.length_pos_of_ne_nil hw, List.rotate_length w⟩

noncomputable def per (w : List Bool) : ℕ := Nat.find (exists_per w)

theorem per_pos (w : List Bool) : 0 < per w := (Nat.find_spec (exists_per w)).1

theorem rotate_per (w : List Bool) : w.rotate (per w) = w := (Nat.find_spec (exists_per w)).2

theorem per_min (w : List Bool) (j : ℕ) (h0 : 0 < j) (hj : j < per w) : w.rotate j ≠ w :=
  fun h => Nat.find_min (exists_per w) hj ⟨h0, h⟩

theorem per_eq_iff (w : List Bool) (r : ℕ) :
    per w = r ↔ (0 < r ∧ w.rotate r = w) ∧ ∀ j, 0 < j → j < r → w.rotate j ≠ w := by
  constructor
  · rintro rfl
    exact ⟨⟨per_pos w, rotate_per w⟩, fun j h0 hj => per_min w j h0 hj⟩
  · rintro ⟨h1, h2⟩
    unfold per
    rw [Nat.find_eq_iff]
    exact ⟨h1, fun n hn hp => h2 n hp.1 hn hp.2⟩

theorem rotate_mul (w : List Bool) (r : ℕ) (h : w.rotate r = w) : ∀ q, w.rotate (r * q) = w
  | 0 => by simp
  | q + 1 => by rw [Nat.mul_succ, ← List.rotate_rotate, rotate_mul w r h q, h]

theorem per_dvd (w : List Bool) (p : ℕ) (hp : w.rotate p = w) : per w ∣ p := by
  have key : w.rotate (per w * (p / per w) + p % per w) = w := by rw [Nat.div_add_mod]; exact hp
  rw [← List.rotate_rotate, rotate_mul w _ (rotate_per w)] at key
  apply Nat.dvd_of_mod_eq_zero
  by_contra hne
  exact per_min w _ (Nat.pos_of_ne_zero hne) (Nat.mod_lt _ (per_pos w)) key

theorem decomp (w : List Bool) (hw : w ≠ []) :
    ∃ q, 0 < q ∧ w.length = q * per w ∧ (w.take (per w)).length = per w ∧
      w = pw (w.take (per w)) q := by
  have hd : per w ∣ w.length := per_dvd w _ (List.rotate_length w)
  have hlpos : 0 < w.length := List.length_pos_of_ne_nil hw
  have hle : per w ≤ w.length := Nat.le_of_dvd hlpos hd
  obtain ⟨q, hq⟩ := hd
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h] at hq; omega
    · exact h
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have hxl : (w.take (per w)).length = per w := by simp; omega
  refine ⟨q + 1, hq0, by rw [hq]; ring, hxl, ?_⟩
  have hrot : w.rotate (per w) = w.drop (per w) ++ w.take (per w) :=
    List.rotate_eq_drop_append_take hle
  have hcomm : w.drop (per w) ++ w.take (per w) = w.take (per w) ++ w.drop (per w) := by
    rw [← hrot, rotate_per, List.take_append_drop]
  have hyl : (w.drop (per w)).length = q * (w.take (per w)).length := by
    rw [List.length_drop, hxl, hq]
    rw [Nat.mul_succ, Nat.mul_comm]
    omega
  have := comm_pw (w.take (per w)) q _ hyl hcomm
  conv_lhs => rw [← List.take_append_drop (per w) w]
  rw [this, pw_succ]

def W : ℕ → Finset (List Bool)
  | 0 => {[]}
  | m + 1 => (W m).image (List.cons false) ∪ (W m).image (List.cons true)

theorem mem_W : ∀ (m : ℕ) (l : List Bool), l ∈ W m ↔ l.length = m
  | 0, l => by simp [W]
  | m + 1, l => by
    cases l with
    | nil => simp [W]
    | cons b l => cases b <;> simp [W, mem_W m]

theorem card_W_ct : ∀ m c : ℕ, ((W m).filter (fun l => ct l = c)).card = m.choose c
  | 0, 0 => by simp [W, ct, Finset.filter_singleton]
  | 0, c + 1 => by
    simp only [W, Nat.choose_zero_succ]
    exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (by simp [ct]))
  | m + 1, c => by
    have hdisj : Disjoint (((W m).image (List.cons false)).filter (fun l => ct l = c))
        (((W m).image (List.cons true)).filter (fun l => ct l = c)) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_filter, Finset.mem_image] at ha hb
      obtain ⟨⟨l, _, rfl⟩, _⟩ := ha
      obtain ⟨⟨l', _, h⟩, _⟩ := hb
      simp at h
    rw [W, Finset.filter_union, Finset.card_union_of_disjoint hdisj, Finset.filter_image,
      Finset.filter_image, Finset.card_image_of_injective _ List.cons_injective,
      Finset.card_image_of_injective _ List.cons_injective]
    have e1 : ∀ l, ct (false :: l) = ct l := by simp [ct]
    have e2 : ∀ l, ct (true :: l) = ct l + 1 := by simp [ct]
    simp only [e1, e2]
    cases c with
    | zero => simp [card_W_ct m 0]
    | succ c =>
      simp only [Nat.add_right_cancel_iff]
      rw [card_W_ct m (c + 1), card_W_ct m c, Nat.choose_succ_succ, add_comm]

noncomputable def T (d : ℕ) : Finset (List Bool) := (W (2 * d)).filter (fun u => ct u = d ∧ per u = 2 * d)

theorem S_decomp (n d : ℕ) (hd : d ∣ n) (hn : 0 < n) (w : List Bool) (hl : w.length = 2 * n)
    (hct : ct w = n) (hper : per w = 2 * d) :
    w = pw (w.take (2 * d)) (n / d) ∧ (w.take (2 * d)).length = 2 * d ∧ ct (w.take (2 * d)) = d := by
  have hw : w ≠ [] := by intro h; rw [h] at hl; simp at hl; omega
  obtain ⟨q, hq0, hql, hxl, hdec⟩ := decomp w hw
  rw [hper] at hql hxl hdec
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hd; omega)
  have hk : n / d * d = n := Nat.div_mul_cancel hd
  have hqk : q = n / d := by
    have : q * d = n / d * d := by rw [hk]; linarith
    exact Nat.eq_of_mul_eq_mul_right hd0 this
  subst hqk
  refine ⟨hdec, hxl, ?_⟩
  have h1 := congrArg ct hdec
  rw [pw_ct, hct] at h1
  have h2 : n / d * ct (w.take (2 * d)) = n / d * d := by rw [← h1, hk]
  exact Nat.eq_of_mul_eq_mul_left hq0 h2

theorem card_S (n d : ℕ) (hd : d ∣ n) (hn : 0 < n) :
    ((W (2 * n)).filter (fun w => ct w = n ∧ per w = 2 * d)).card = (T d).card := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hd; omega)
  have hk : n / d * d = n := Nat.div_mul_cancel hd
  have hk0 : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd) hd0
  apply Finset.card_nbij' (fun w => w.take (2 * d)) (fun u => pw u (n / d))
  · intro w hw
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_W] at hw
    obtain ⟨hl, hct, hper⟩ := hw
    obtain ⟨hdec, hxl, hxc⟩ := S_decomp n d hd hn w hl hct hper
    simp only [T, Finset.coe_filter, Set.mem_ofPred_eq, mem_W]
    refine ⟨hxl, hxc, ?_⟩
    rw [per_eq_iff]
    refine ⟨⟨by omega, by have := List.rotate_length (w.take (2 * d)); rwa [hxl] at this⟩, ?_⟩
    intro j h0 hj hrot
    apply per_min w j h0 (by omega)
    conv_lhs => rw [hdec]
    rw [pw_rotate _ _ _ (by omega), hrot, ← hdec]
  · intro u hu
    simp only [T, Finset.coe_filter, Set.mem_ofPred_eq, mem_W] at hu
    obtain ⟨hl, hct, hper⟩ := hu
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_W]
    refine ⟨?_, ?_, ?_⟩
    · rw [pw_length, hl, mul_left_comm, hk]
    · rw [pw_ct, hct, hk]
    · rw [per_eq_iff]
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · rw [pw_rotate _ _ _ (by omega), ← hl, List.rotate_length]
      · intro j h0 hj hrot
        rw [pw_rotate _ _ _ (by omega)] at hrot
        have := congrArg (List.take (2 * d)) hrot
        rw [← hl] at this
        conv_lhs at this => rw [← List.length_rotate u j]
        rw [pw_take _ _ hk0, pw_take _ _ hk0] at this
        exact per_min u j h0 (by omega) this
  · intro w hw
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_W] at hw
    obtain ⟨hl, hct, hper⟩ := hw
    exact (S_decomp n d hd hn w hl hct hper).1.symm
  · intro u hu
    simp only [T, Finset.coe_filter, Set.mem_ofPred_eq, mem_W] at hu
    obtain ⟨hl, hct, hper⟩ := hu
    show (pw u (n / d)).take (2 * d) = u
    rw [← hl]
    exact pw_take _ _ hk0

theorem per_even (n : ℕ) (hn : 0 < n) (w : List Bool) (hl : w.length = 2 * n) (hct : ct w = n) :
    ∃ c, per w = 2 * c ∧ c ∣ n := by
  have hw : w ≠ [] := by intro h; rw [h] at hl; simp at hl; omega
  obtain ⟨q, hq0, hql, hxl, hdec⟩ := decomp w hw
  have h1 := congrArg ct hdec
  rw [pw_ct, hct] at h1
  refine ⟨ct (w.take (per w)), ?_, ⟨q, by rw [h1]; ring⟩⟩
  have : q * per w = q * (2 * ct (w.take (per w))) := by
    rw [← hql, hl]
    nth_rewrite 1 [h1]
    ring
  exact Nat.eq_of_mul_eq_mul_left hq0 this

theorem sum_T (n : ℕ) (hn : 0 < n) : ∑ d ∈ n.divisors, (T d).card = (2 * n).choose n := by
  rw [← card_W_ct (2 * n) n]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun w => per w / 2) (t := n.divisors)]
  · apply Finset.sum_congr rfl
    intro d hd
    rw [← card_S n d (Nat.dvd_of_mem_divisors hd) hn]
    congr 1
    ext w
    simp only [Finset.mem_filter, mem_W, and_assoc]
    apply and_congr_right
    intro hl
    apply and_congr_right
    intro hct
    obtain ⟨c, hc, _⟩ := per_even n hn w hl hct
    rw [hc]
    constructor <;> intro h <;> omega
  · intro w hw
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_W] at hw
    obtain ⟨c, hc, hcd⟩ := per_even n hn w hw.1 hw.2
    simp only [Finset.mem_coe, Nat.mem_divisors]
    refine ⟨?_, by omega⟩
    rw [hc]
    simpa using hcd

theorem T_moebius (n : ℕ) (hn : 0 < n) :
    ((T n).card : ℤ) = ∑ d ∈ n.divisors,
      (ArithmeticFunction.moebius (n / d) : ℤ) * (((2 * d).choose d : ℕ) : ℤ) := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ)
    (f := fun d => ((T d).card : ℤ)) (g := fun n => (((2 * n).choose n : ℕ) : ℤ))).1
    (fun n hn => by exact_mod_cast sum_T n hn) n hn
  rw [← h]
  simp only [Int.cast_id]
  exact Nat.sum_divisorsAntidiagonal' (fun a b =>
    (ArithmeticFunction.moebius a : ℤ) * (((2 * b).choose b : ℕ) : ℤ))

theorem prim_rotate (u : List Bool) (hu : ∀ j, 0 < j → j < u.length → u.rotate j ≠ u) (k : ℕ) :
    ∀ j, 0 < j → j < (u.rotate k).length → (u.rotate k).rotate j ≠ u.rotate k := by
  intro j h0 hj h
  rw [List.length_rotate] at hj
  rw [List.rotate_rotate, add_comm, ← List.rotate_rotate, List.rotate_eq_rotate] at h
  exact hu j h0 hj h

theorem rot_inj (u : List Bool) (hu : ∀ j, 0 < j → j < u.length → u.rotate j ≠ u)
    (a b : ℕ) (ha : a < u.length) (hb : b < u.length) (h : u.rotate a = u.rotate b) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exfalso
    have e : u.rotate b = (u.rotate (b - a)).rotate a := by
      rw [List.rotate_rotate]; congr 1; omega
    rw [e, List.rotate_eq_rotate] at h
    exact hu (b - a) (by omega) (by omega) h.symm
  · exact hab
  · exfalso
    have e : u.rotate a = (u.rotate (a - b)).rotate b := by
      rw [List.rotate_rotate]; congr 1; omega
    rw [e, List.rotate_eq_rotate] at h
    exact hu (a - b) (by omega) (by omega) h

theorem rot_back (u : List Bool) (k : ℕ) (hk : k ≤ u.length) :
    (u.rotate k).rotate (u.length - k) = u := by
  rw [List.rotate_rotate, Nat.add_sub_cancel' hk, List.rotate_length]

open Classical in
noncomputable def Lyn (n : ℕ) : Finset (List Bool) :=
  (W (2 * n)).filter (fun l => ct l = n ∧ isLyndonWord l)

theorem mem_Lyn (n : ℕ) (l : List Bool) :
    l ∈ Lyn n ↔ l.length = 2 * n ∧ ct l = n ∧ isLyndonWord l := by
  simp [Lyn, mem_W]

theorem mem_T (n : ℕ) (l : List Bool) :
    l ∈ T n ↔ l.length = 2 * n ∧ ct l = n ∧ per l = 2 * n := by
  simp [T, mem_W]

theorem lyndon_prim {L : List Bool} (hL : isLyndonWord L) :
    ∀ j, 0 < j → j < L.length → L.rotate j ≠ L := by
  intro j h0 hj h
  have := lyndon_lt_rotate hL h0 hj
  rw [h] at this
  exact lt_irrefl _ this

theorem card_Lyn (n : ℕ) (hn : 0 < n) : (Lyn n).card * (2 * n) = (T n).card := by
  rw [← Finset.card_range (2 * n), ← Finset.card_product]
  apply Finset.card_bij (fun p _ => p.1.rotate p.2)
  · rintro ⟨L, k⟩ hp
    dsimp only
    rw [Finset.mem_product, mem_Lyn, Finset.mem_range] at hp
    dsimp only at hp
    obtain ⟨⟨hl, hct, hL⟩, hk⟩ := hp
    rw [mem_T]
    refine ⟨by rw [List.length_rotate, hl], by rw [ct_rotate, hct], ?_⟩
    rw [per_eq_iff]
    refine ⟨⟨by omega, by rw [← hl, ← List.length_rotate L k, List.rotate_length]⟩, ?_⟩
    have := prim_rotate L (lyndon_prim hL) k
    rw [List.length_rotate, hl] at this
    exact this
  · rintro ⟨L, k⟩ hp ⟨L', k'⟩ hp' h
    dsimp only at hp hp' h ⊢
    rw [Finset.mem_product, mem_Lyn, Finset.mem_range] at hp hp'
    dsimp only at hp hp'
    obtain ⟨⟨hl, hct, hL⟩, hk⟩ := hp
    obtain ⟨⟨hl', hct', hL'⟩, hk'⟩ := hp'
    have e1 : L' = L.rotate ((k + (2 * n - k')) % (2 * n)) := by
      rw [← hl, List.rotate_mod, ← List.rotate_rotate, h, hl, ← hl', rot_back _ _ (by omega)]
    have hjlt : (k + (2 * n - k')) % (2 * n) < 2 * n := Nat.mod_lt _ (by omega)
    set j := (k + (2 * n - k')) % (2 * n) with hj
    by_cases hj0 : j = 0
    · rw [hj0, List.rotate_zero] at e1
      subst L'
      have := rot_inj L (lyndon_prim hL) k k' (by omega) (by omega) h
      rw [this]
    · exfalso
      have c1 : L < L' := by
        rw [e1]; exact lyndon_lt_rotate hL (by omega) (by omega)
      have e2 : L = L'.rotate (2 * n - j) := by
        rw [e1, ← hl, rot_back _ _ (by omega)]
      have c2 : L' < L := by
        rw [e2]; exact lyndon_lt_rotate hL' (by omega) (by omega)
      exact lt_asymm c1 c2
  · intro u hu
    rw [mem_T] at hu
    obtain ⟨hl, hct, hper⟩ := hu
    have hprim : ∀ j, 0 < j → j < u.length → u.rotate j ≠ u := by
      intro j h0 hj
      exact per_min u j h0 (by omega)
    set R := (Finset.range (2 * n)).image (fun i => u.rotate i) with hR
    have hRne : R.Nonempty := ⟨u, Finset.mem_image.2 ⟨0, by simp; omega, by simp⟩⟩
    set L := R.min' hRne with hLdef
    have hLR : L ∈ R := Finset.min'_mem R hRne
    obtain ⟨j0, hj0, hj0L⟩ := Finset.mem_image.1 hLR
    rw [Finset.mem_range] at hj0
    have hLl : L.length = 2 * n := by rw [← hj0L, List.length_rotate, hl]
    have hLprim := prim_rotate u hprim j0
    rw [hj0L] at hLprim
    have hLmin : ∀ i, 0 < i → i < L.length → L < L.rotate i := by
      intro i h0 hi
      have hmem : L.rotate i ∈ R := by
        refine Finset.mem_image.2 ⟨(j0 + i) % (2 * n), Finset.mem_range.2 (Nat.mod_lt _ (by omega)), ?_⟩
        rw [← hj0L, List.rotate_rotate, ← hl, List.rotate_mod]
      exact lt_of_le_of_ne (Finset.min'_le R _ hmem) (hLprim i h0 hi).symm
    have hLne : L ≠ [] := by intro h; rw [h] at hLl; simp at hLl; omega
    have hLyn := lyndon_of_min hLne hLmin
    refine ⟨(L, (2 * n - j0) % (2 * n)), ?_, ?_⟩
    · rw [Finset.mem_product, mem_Lyn, Finset.mem_range]
      refine ⟨⟨hLl, by rw [← hj0L, ct_rotate, hct], hLyn⟩, Nat.mod_lt _ (by omega)⟩
    · show L.rotate ((2 * n - j0) % (2 * n)) = u
      rw [← hLl, List.rotate_mod, ← hj0L, List.length_rotate, rot_back _ _ (by omega)]

theorem wordCount_eq (n : ℕ) : a022553WordCount n = (Lyn n).card := by
  unfold a022553WordCount
  rw [← Finset.card_image_of_injective _ List.ofFn_injective]
  congr 1
  ext l
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_Lyn]
  constructor
  · rintro ⟨f, ⟨h1, h2⟩, rfl⟩
    exact ⟨by simp, h1, h2⟩
  · rintro ⟨hl, h1, h2⟩
    refine ⟨fun i => l.get (Fin.cast hl.symm i), ?_, ?_⟩
    · have e : List.ofFn (fun i : Fin (2 * n) => l.get (Fin.cast hl.symm i)) = l := by
        apply List.ext_getElem (by simp [hl])
        intro i h1 h2
        simp
      rw [e]
      exact ⟨h1, h2⟩
    · apply List.ext_getElem (by simp [hl])
      intro i h1 h2
      simp

end A022553Proof

open A022553Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a022553.main := by
  refine ⟨by simp [OMA.S_oeis_a022553.a022553], fun n hn => ?_⟩
  have h1 : OMA.S_oeis_a022553.a022553 n = (Lyn n).card := by
    simp [OMA.S_oeis_a022553.a022553, Nat.pos_iff_ne_zero.1 hn, wordCount_eq]
  rw [h1]
  have h2 : (((2 * n : ℕ) : ℚ)) * ((Lyn n).card : ℚ) = ((T n).card : ℚ) := by
    rw [← card_Lyn n hn]; push_cast; ring
  rw [h2]
  have h3 := congrArg (Int.cast : ℤ → ℚ) (T_moebius n hn)
  push_cast at h3
  rw [h3]
  unfold OMA.S_oeis_a022553.a022553MobiusSum
  push_cast
  rfl
