import OMAReductions.R_oeis_a133501_R1
import Mathlib

-- Credit: @qwe75983
-- Agent: codex
-- Model: gpt-6

/-!
Conway's powertrain, up to a million. After one step any five- or six-digit
input gives the product of three numbers in the same 61-element alphabet
(the last unpaired digit can use exponent one). Check only sorted triples.
This uses the digit-pair observation in desk note #3071541 by @k-karthik-pai.
We evaluate trajectories directly, reading two digits at a time from the right.
-/

open OMA.S_oeis_a133501

namespace PowertrainBound

private theorem twoDigits {n : ℕ} (h : 10 ≤ n) :
    Nat.digits 10 n = n % 10 :: n / 10 % 10 :: Nat.digits 10 (n / 100) := by
  rw [Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < n),
    Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < n / 10),
    Nat.div_div_eq_div_mul]

private theorem train_append (ys : List ℕ) :
    ∀ xs : List ℕ, xs.length % 2 = 0 → train (xs ++ ys) = train xs * train ys
  | [], _ => by simp [train]
  | [_], h => by simp at h
  | a :: b :: xs, h => by
    simp only [List.length_cons] at h
    simp only [List.cons_append, train, train_append ys xs (by omega), Nat.mul_assoc]

private def parity (small : ℕ → Bool) : Bool :=
  bif small 42
    then (bif small 21 then (bif small 11 then (bif small 6
    then (bif small 3 then (bif small 2 then (bif small 1 then true else false) else true) else (bif small 5 then (bif small 4 then false else true) else false))
    else (bif small 9 then (bif small 8 then (bif small 7 then true else false) else true) else (bif small 10 then false else true)))
    else (bif small 16 then (bif small 14 then (bif small 13 then (bif small 12 then false else true) else false) else (bif small 15 then true else false))
    else (bif small 19 then (bif small 18 then (bif small 17 then true else false) else true) else (bif small 20 then false else true))))
    else (bif small 32 then (bif small 27 then (bif small 24 then (bif small 23 then (bif small 22 then false else true) else false) else (bif small 26 then (bif small 25 then true else false) else true))
    else (bif small 30 then (bif small 29 then (bif small 28 then false else true) else false) else (bif small 31 then true else false)))
    else (bif small 37 then (bif small 35 then (bif small 34 then (bif small 33 then true else false) else true) else (bif small 36 then false else true))
    else (bif small 40 then (bif small 39 then (bif small 38 then false else true) else false) else (bif small 41 then true else false)))))
    else (bif small 63 then (bif small 53 then (bif small 48
    then (bif small 45 then (bif small 44 then (bif small 43 then true else false) else true) else (bif small 47 then (bif small 46 then false else true) else false))
    else (bif small 51 then (bif small 50 then (bif small 49 then true else false) else true) else (bif small 52 then false else true)))
    else (bif small 58 then (bif small 56 then (bif small 55 then (bif small 54 then false else true) else false) else (bif small 57 then true else false))
    else (bif small 61 then (bif small 60 then (bif small 59 then true else false) else true) else (bif small 62 then false else true))))
    else (bif small 74 then (bif small 69 then (bif small 66 then (bif small 65 then (bif small 64 then false else true) else false) else (bif small 68 then (bif small 67 then true else false) else true))
    else (bif small 72 then (bif small 71 then (bif small 70 then false else true) else false) else (bif small 73 then true else false)))
    else (bif small 79 then (bif small 77 then (bif small 76 then (bif small 75 then true else false) else true) else (bif small 78 then false else true))
    else (bif small 82 then (bif small 81 then (bif small 80 then false else true) else false) else (bif small 83 then true else false)))))

private def oddLen (n : ℕ) := parity (fun k => Nat.ble n (10^k - 1))

private theorem oddLen_spec (n : ℕ) (hn : n ≠ 0)
    (h : (Nat.digits 10 n).length ≤ 84) :
    oddLen n = true ↔ (Nat.digits 10 n).length % 2 = 1 := by
  have le : (fun k => Nat.ble n (10^k - 1)) =
      fun k => Nat.ble (Nat.digits 10 n).length k := by
    funext k
    apply Bool.eq_iff_iff.mpr
    rw [Nat.ble_eq, Nat.ble_eq, Nat.digits_length_le_iff (by decide : 1 < 10)]
    omega
  have table : ∀ i : Fin 85, 0 < i.val →
      (parity (fun k => Nat.ble i.val k) = true ↔ i.val % 2 = 1) := by decide +kernel
  rw [oddLen, le]
  exact table ⟨_, Nat.lt_succ_of_le h⟩
    ((Nat.lt_digits_length_iff (by decide : 1 < 10) n).mpr (by simp; omega))

private def pairs : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f+1, n => bif Nat.beq n 0 then 1 else
      Nat.mul (Nat.pow (Nat.mod (Nat.div n 10) 10) (Nat.mod n 10)) (pairs f (Nat.div n 100))

private theorem pairs_spec (f n : ℕ) (h : (Nat.digits 10 n).length ≤ 2*f)
    (he : (Nat.digits 10 n).length % 2 = 0) :
    pairs f n = train (Nat.digits 10 n).reverse := by
  induction f generalizing n with
  | zero =>
    rw [List.length_eq_zero_iff.mp (show (Nat.digits 10 n).length = 0 by omega)]
    rfl
  | succ f ih =>
    rw [pairs]
    simp only [Bool.cond_eq_ite, Nat.beq_eq]
    split
    · subst n
      simp [train]
    · have h10 : 10 ≤ n := by
        by_contra! hn
        rw [Nat.digits_of_lt 10 n (by omega) hn] at he
        simp at he
      rw [twoDigits h10] at h he ⊢
      simp only [List.length_cons] at h he
      change (n / 10 % 10) ^ (n % 10) * pairs f (n / 100) = _
      rw [ih _ (by omega) (by omega), List.reverse_cons, List.reverse_cons, List.append_assoc,
        train_append _ _ (by rw [List.length_reverse]; omega)]
      simp [train, Nat.mul_comm]

private def pt (n : ℕ) : ℕ :=
  bif oddLen n then (n%10) * pairs 42 (n/10) else pairs 42 n

private theorem pt_spec {n : ℕ} (hn : n ≠ 0) (h : n < 10^84) :
    pt n = powertrain n := by
  have hl := (Nat.digits_length_le_iff (k := 84) (by decide : 1 < 10) n).mpr h
  simp only [pt, powertrain, if_neg hn, Bool.cond_eq_ite, oddLen_spec n hn hl]
  split
  · rename_i ho
    rw [Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < n)] at ho hl ⊢
    simp only [List.length_cons] at ho hl
    rw [pairs_spec _ _ (by omega) (by omega), List.reverse_cons,
      train_append _ _ (by rw [List.length_reverse]; omega), train, Nat.mul_comm]
  · exact pairs_spec _ _ (by omega) (by omega)

private def reaches : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, n => bif Nat.ble n 9 then true else bif Nat.ble n (10^84 - 1) then
      let v := pt n
      Nat.beq n v || reaches f v
    else false

private def Stable (n : ℕ) : Prop := ∃ k : ℕ, powertrain (powertrain^[k] n) = powertrain^[k] n

private theorem of_step {n : ℕ} (h : Stable (powertrain n)) : Stable n := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k+1, by rw [Function.iterate_succ_apply]; exact hk⟩

private theorem sound (f n : ℕ) (h : reaches f n = true) : Stable n := by
  induction f generalizing n with
  | zero => simp [reaches] at h
  | succ f ih =>
    rw [reaches] at h
    simp only [Bool.cond_eq_ite, Nat.ble_eq] at h
    split at h
    · refine ⟨0, ?_⟩
      change powertrain n = n
      by_cases hn : n = 0
      · simp [hn, powertrain]
      · rw [powertrain, if_neg hn, Nat.digits_of_lt 10 n hn (by omega)]
        simp [train]
    split at h
    · change (Nat.beq n (pt n) || reaches f (pt n)) = true at h
      rw [Bool.or_eq_true, Nat.beq_eq, pt_spec (by omega) (by omega)] at h
      exact h.elim (fun e => ⟨0, e.symm⟩) (fun e => of_step (ih _ e))
    · contradiction


private def vals : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 25, 27, 32, 36, 49, 64, 81, 125, 128,
   216, 243, 256, 343, 512, 625, 729, 1024, 1296, 2187, 2401, 3125, 4096, 6561,
   7776, 15625, 16384, 16807, 19683, 32768, 46656, 59049, 65536, 78125, 117649,
   262144, 279936, 390625, 531441, 823543, 1679616, 1953125, 2097152, 4782969,
   5764801, 10077696, 16777216, 40353607, 43046721, 134217728, 387420489]

private theorem digit_pow {a b : ℕ} (ha : a < 10) (hb : b < 10) : a^b ∈ vals := by
  have all : ∀ i j : Fin 10, i.val ^ j.val ∈ vals := by decide +kernel
  exact all ⟨a, ha⟩ ⟨b, hb⟩

private def row (a : ℕ) : Bool :=
  (vals.filter (fun i => Nat.ble i a)).all fun b =>
    (vals.filter (fun i => Nat.ble i b)).all fun c => reaches 14 (Nat.mul (Nat.mul a b) c)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem rows0 {a : ℕ} (ha : a ∈ (((vals.drop 0).take 23) ++
    (((vals.drop 23).take 6) ++
    (((vals.drop 29).take 5) ++
    (((vals.drop 34).take 4) ++
    (((vals.drop 38).take 3) ++
    (((vals.drop 41).take 3) ++
    (((vals.drop 44).take 2) ++
    ((vals.drop 46).take 2))))))))) : row a = true := by
  rcases List.mem_append.mp ha with h | ha
  · have cert : ((vals.drop 0).take 23).all row = true := by decide +kernel
    exact List.all_eq_true.mp cert a h
  rcases List.mem_append.mp ha with h | ha
  · have cert : ((vals.drop 23).take 6).all row = true := by decide +kernel
    exact List.all_eq_true.mp cert a h
  rcases List.mem_append.mp ha with h | ha
  · have cert : ((vals.drop 29).take 5).all row = true := by decide +kernel
    exact List.all_eq_true.mp cert a h
  rcases List.mem_append.mp ha with h | ha
  · have cert : ((vals.drop 34).take 4).all row = true := by decide +kernel
    exact List.all_eq_true.mp cert a h
  rcases List.mem_append.mp ha with h | ha
  · have cert : ((vals.drop 38).take 3).all row = true := by decide +kernel
    exact List.all_eq_true.mp cert a h
  rcases List.mem_append.mp ha with h | ha
  · have cert : ((vals.drop 41).take 3).all row = true := by decide +kernel
    exact List.all_eq_true.mp cert a h
  rcases List.mem_append.mp ha with h | ha
  · have cert : ((vals.drop 44).take 2).all row = true := by decide +kernel
    exact List.all_eq_true.mp cert a h
  have cert : ((vals.drop 46).take 2).all row = true := by decide +kernel
  exact List.all_eq_true.mp cert a ha

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem rows1 {a : ℕ} (ha : a ∈ (((vals.drop 48).take 2) ++
    (((vals.drop 50).take 2) ++
    (((vals.drop 52).take 2) ++
    (((vals.drop 54).take 2) ++
    (((vals.drop 56).take 2) ++
    (((vals.drop 58).take 1) ++
    (((vals.drop 59).take 1) ++
    ((vals.drop 60).take 1))))))))) : row a = true := by
  rcases List.mem_append.mp ha with h | ha
  · have cert : ((vals.drop 48).take 2).all row = true := by decide +kernel
    exact List.all_eq_true.mp cert a h
  rcases List.mem_append.mp ha with h | ha
  · have cert : ((vals.drop 50).take 2).all row = true := by decide +kernel
    exact List.all_eq_true.mp cert a h
  rcases List.mem_append.mp ha with h | ha
  · have cert : ((vals.drop 52).take 2).all row = true := by decide +kernel
    exact List.all_eq_true.mp cert a h
  rcases List.mem_append.mp ha with h | ha
  · have cert : ((vals.drop 54).take 2).all row = true := by decide +kernel
    exact List.all_eq_true.mp cert a h
  rcases List.mem_append.mp ha with h | ha
  · have cert : ((vals.drop 56).take 2).all row = true := by decide +kernel
    exact List.all_eq_true.mp cert a h
  rcases List.mem_append.mp ha with h | ha
  · have cert : ((vals.drop 58).take 1).all row = true := by decide +kernel
    exact List.all_eq_true.mp cert a h
  rcases List.mem_append.mp ha with h | ha
  · have cert : ((vals.drop 59).take 1).all row = true := by decide +kernel
    exact List.all_eq_true.mp cert a h
  have cert : ((vals.drop 60).take 1).all row = true := by decide +kernel
  exact List.all_eq_true.mp cert a ha

private theorem checked {a : ℕ} (ha : a ∈ vals) : row a = true := by
  have hs : vals = ((((vals.drop 0).take 23) ++
    (((vals.drop 23).take 6) ++
    (((vals.drop 29).take 5) ++
    (((vals.drop 34).take 4) ++
    (((vals.drop 38).take 3) ++
    (((vals.drop 41).take 3) ++
    (((vals.drop 44).take 2) ++
    ((vals.drop 46).take 2)))))))) ++
    (((vals.drop 48).take 2) ++
    (((vals.drop 50).take 2) ++
    (((vals.drop 52).take 2) ++
    (((vals.drop 54).take 2) ++
    (((vals.drop 56).take 2) ++
    (((vals.drop 58).take 1) ++
    (((vals.drop 59).take 1) ++
    ((vals.drop 60).take 1))))))))) := by rfl
  rw [hs] at ha
  rcases List.mem_append.mp ha with h | ha
  · exact rows0 h
  exact rows1 ha

private theorem ordered {a b c : ℕ} (ha : a ∈ vals) (hb : b ∈ vals) (hc : c ∈ vals)
    (h : b ≤ a) (g : c ≤ b) : Stable (a*b*c) := by
  have u := checked ha
  have v := List.all_eq_true.mp u b (List.mem_filter.mpr ⟨hb, Nat.ble_eq_true_of_le h⟩)
  exact sound 14 _ (List.all_eq_true.mp v c (List.mem_filter.mpr ⟨hc, Nat.ble_eq_true_of_le g⟩))

private theorem triple {a b c : ℕ} (ha : a ∈ vals) (hb : b ∈ vals) (hc : c ∈ vals) :
    Stable (a*b*c) := by
  rcases le_total b a with h | h
  · rcases le_total c b with g | g
    · exact ordered ha hb hc h g
    rcases le_total c a with k | k
    · rw [show a*b*c = a*c*b by ac_rfl]
      exact ordered ha hc hb k g
    · rw [show a*b*c = c*a*b by ac_rfl]
      exact ordered hc ha hb k h
  · rcases le_total c a with g | g
    · rw [Nat.mul_comm a b]
      exact ordered hb ha hc h g
    rcases le_total c b with k | k
    · rw [show a*b*c = b*c*a by ac_rfl]
      exact ordered hb hc ha k g
    · rw [show a*b*c = c*b*a by ac_rfl]
      exact ordered hc hb ha k h

private theorem short (l : List ℕ) (hl : l.length = 5 ∨ l.length = 6)
    (hd : ∀ x ∈ l, x < 10) : Stable (train l) := by
  match l with
  | [a,b,c,d,e] =>
    simp at hd
    obtain ⟨ha,hb,hc,hd,he⟩ := hd
    have he' : e ∈ vals := by simpa using digit_pow he (by decide : 1 < 10)
    rw [train, train, train, ← Nat.mul_assoc]
    exact triple (digit_pow ha hb) (digit_pow hc hd) he'
  | [a,b,c,d,e,f] =>
    simp at hd
    obtain ⟨ha,hb,hc,hd,he,hf⟩ := hd
    simp only [train, Nat.mul_one, ← Nat.mul_assoc]
    exact triple (digit_pow ha hb) (digit_pow hc hd) (digit_pow he hf)
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_::_ =>
    simp at hl

end PowertrainBound

open PowertrainBound

theorem OMA.solution : OMA.R_oeis_a133501_R1.H1 := by
  intro n hn hn'
  rcases eq_or_lt_of_le hn' with rfl | h
  · exact sound 14 _ (by decide +kernel : reaches 14 1000000 = true)
  apply of_step
  rw [powertrain, if_neg (by omega)]
  apply short
  · rw [List.length_reverse]
    have h₁ := (Nat.lt_digits_length_iff (k := 4) (by decide : 1 < 10) n).mpr (by omega)
    have h₂ := (Nat.digits_length_le_iff (k := 6) (by decide : 1 < 10) n).mpr (by omega)
    omega
  · exact fun x hx => Nat.digits_lt_base (by decide) (List.mem_reverse.mp hx)
