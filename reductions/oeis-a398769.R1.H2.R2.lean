import OMAReductions.R_oeis_a398769_R1
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring

-- OEIS A398769, mixed-digit branch. Credit: @wanghaozong88.

namespace A398769

lemma sum_count_five_mod_three (L : List ℕ)
    (h : ∀ d ∈ L, d = 3 ∨ d = 5 ∨ d = 9) :
    (L.sum + L.count 5) % 3 = 0 := by
  induction L with
  | nil => decide
  | cons d L ih =>
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem d hx))
    rcases h d List.mem_cons_self with rfl | rfl | rfl <;>
      simp <;> omega

lemma twentyfive_dvd_prod_of_fives (L : List ℕ) (h : 2 ≤ L.count 5) :
    25 ∣ L.prod := by
  induction L with
  | nil => simp at h
  | cons d L ih =>
    by_cases hd : d = 5
    · subst d
      simp only [List.count_cons_self] at h
      have hm : 5 ∈ L := List.count_pos_iff.mp (by omega)
      obtain ⟨q, hq⟩ := List.dvd_prod hm
      refine ⟨q, ?_⟩
      simp [hq, List.prod_cons]
      omega
    · rw [List.count_cons_of_ne hd] at h
      exact (ih h).trans (dvd_mul_left _ _)

lemma seven_mem_of_five_and_nine_dvd_sum {k : ℕ} {L : List ℕ}
    (hL : L = Nat.digits 10 k)
    (hdigits : ∀ d ∈ L, d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9)
    (hdiv : L.prod * L.sum ∣ k) (hsum : 9 ∣ L.sum) (hfive : 5 ∈ L) :
    7 ∈ L := by
  by_contra hseven
  have alphabet (d : ℕ) (hd : d ∈ L) : d = 3 ∨ d = 5 ∨ d = 9 := by
    rcases hdigits d hd with h | h | rfl | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact False.elim (hseven hd)
    · exact Or.inr (Or.inr h)
  have hm := sum_count_five_mod_three L alphabet
  have hc := List.count_pos_iff.mpr hfive
  have h25 : 25 ∣ k :=
    (twentyfive_dvd_prod_of_fives L (by omega)).trans
      ((dvd_mul_right L.prod L.sum).trans hdiv)
  have hvalue : Nat.ofDigits 10 L = k := hL ▸ Nat.ofDigits_digits 10 k
  cases L with
  | nil => simp at hfive
  | cons u rest =>
    have hu := alphabet u List.mem_cons_self
    cases rest with
    | nil =>
      simp only [Nat.ofDigits_singleton] at hvalue
      omega
    | cons t rest =>
      have ht := alphabet t (List.mem_cons_of_mem _ List.mem_cons_self)
      simp only [Nat.ofDigits_cons] at hvalue
      omega

end A398769

namespace ThreeNine

theorem exists_mask {L : List ℕ} (h : ∀ d ∈ L, d = 3 ∨ d = 9) :
    ∃ w : List ℕ, (∀ b ∈ w, b = 0 ∨ b = 1) ∧ (w.map (fun b => 3 + 6*b)) = L := by
  induction L with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons d L ih =>
    obtain ⟨w, hw, he⟩ := ih (fun e he => h e (by simp [he]))
    rcases h d (by simp) with rfl | rfl
    · exact ⟨0 :: w, by simpa using hw, congrArg (List.cons 3) he⟩
    · exact ⟨1 :: w, by simpa using hw, congrArg (List.cons 9) he⟩

theorem mask_formulas {w : List ℕ} (hw : ∀ b ∈ w, b = 0 ∨ b = 1) :
    (w.map (fun b => 3 + 6*b)).count 9 = w.sum ∧
    (w.map (fun b => 3 + 6*b)).prod = 3^(w.length + w.sum) ∧
    (w.map (fun b => 3 + 6*b)).sum = 3*(w.length + 2*w.sum) ∧
    Nat.ofDigits 10 (w.map (fun b => 3 + 6*b)) =
      3*(Nat.ofDigits 10 (List.replicate w.length 1) + 2*Nat.ofDigits 10 w) := by
  induction w with
  | nil => simp [Nat.ofDigits_nil]
  | cons b w ih =>
    obtain ⟨hc, hp, hs, hv⟩ := ih (fun e he => hw e (by simp [he]))
    rcases hw b (by simp) with rfl | rfl
    · change (3 :: (w.map (fun b => 3 + 6*b))).count 9 = _ ∧ (3 :: (w.map (fun b => 3 + 6*b))).prod = _ ∧
        (3 :: (w.map (fun b => 3 + 6*b))).sum = _ ∧ Nat.ofDigits 10 (3 :: (w.map (fun b => 3 + 6*b))) = _
      simp only [List.count_cons, List.length_cons, List.sum_cons, List.prod_cons,
        List.replicate_succ, Nat.ofDigits_cons, hc, hp, hs, hv]
      have hexp : w.length + 1 + (0 + w.sum) = (w.length+w.sum)+1 := by omega
      rw [hexp, pow_succ]
      simp
      omega
    · change (9 :: (w.map (fun b => 3 + 6*b))).count 9 = _ ∧ (9 :: (w.map (fun b => 3 + 6*b))).prod = _ ∧
        (9 :: (w.map (fun b => 3 + 6*b))).sum = _ ∧ Nat.ofDigits 10 (9 :: (w.map (fun b => 3 + 6*b))) = _
      simp only [List.count_cons, List.length_cons, List.sum_cons, List.prod_cons,
        List.replicate_succ, Nat.ofDigits_cons, hc, hp, hs, hv]
      have hexp : w.length + 1 + (1 + w.sum) = (w.length+w.sum)+1+1 := by omega
      simp [hexp, pow_succ]
      omega

theorem mask_test {w : List ℕ} (hw : ∀ b ∈ w, b = 0 ∨ b = 1) :
    (w.map (fun b => 3 + 6*b)).prod * (w.map (fun b => 3 + 6*b)).sum ∣ Nat.ofDigits 10 (w.map (fun b => 3 + 6*b)) ↔
      3^(w.length+w.sum) * (w.length + 2*w.sum) ∣
        Nat.ofDigits 10 (List.replicate w.length 1) + 2*Nat.ofDigits 10 w := by
  obtain ⟨_, hp, hs, hv⟩ := mask_formulas hw
  rw [hp, hs, hv, Nat.mul_left_comm (3^_) 3, Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)]

theorem mask_sum_filter {w : List ℕ} (hn : 0 < w.length)
    (hit : 3^(w.length+w.sum) * (w.length + 2*w.sum) ∣
      Nat.ofDigits 10 (List.replicate w.length 1) + 2*Nat.ofDigits 10 w) :
    9 ∣ w.length + 2*w.sum := by
  let s := w.length + 2*w.sum
  let a := Nat.ofDigits 10 (List.replicate w.length 1) + 2*Nat.ofDigits 10 w
  have digits_mod (v : List ℕ) : Nat.ofDigits 10 v ≡ v.sum [MOD 9] := by
    simpa only [show 10 % 9 = 1 by decide, Nat.ofDigits_one] using Nat.ofDigits_modEq 10 9 v
  have ha : a ≡ s [MOD 9] := by
    simpa [a, s, List.sum_replicate] using
      (digits_mod (List.replicate w.length 1)).add ((Nat.ModEq.refl (n := 9) 2).mul (digits_mod w))
  have hp : 3 ∣ 3^(w.length+w.sum) := dvd_pow_self 3 (by omega)
  have hprod : 3*s ∣ a := (Nat.mul_dvd_mul_right hp s).trans hit
  have hthree : 3 ∣ a := (Nat.dvd_mul_right 3 s).trans hprod
  have ha' : a % 9 = s % 9 := ha
  have hs : 3 ∣ s := by omega
  have hnine : 3*3 ∣ a := (Nat.mul_dvd_mul_left 3 hs).trans hprod
  change 9 ∣ s
  omega

end ThreeNine

namespace TwoExceptions

theorem split_word (L : List ℕ)
    (halphabet : ∀ d ∈ L, d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9)
    (htwo : (L.filter (· != 7)).length = 2) :
    ∃ u v w a b : ℕ,
      (a = 3 ∨ a = 5 ∨ a = 9) ∧ (b = 3 ∨ b = 5 ∨ b = 9) ∧
      L = List.replicate u 7 ++ a :: (List.replicate v 7 ++ b :: List.replicate w 7) := by
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp htwo
  obtain ⟨U, tail, he, hU, ha, hrest⟩ := List.filter_eq_cons_iff.mp hab
  obtain ⟨V, W, he', hV, hb, hW⟩ := List.filter_eq_cons_iff.mp hrest
  have hmem (x : ℕ) (hx : x ∈ [a,b]) : x ∈ L := by
    rw [← hab] at hx
    exact (List.mem_filter.mp hx).1
  have hadd (x : ℕ) (hx : x ∈ [a,b]) (hne : x ≠ 7) : x = 3 ∨ x = 5 ∨ x = 9 := by
    rcases halphabet x (hmem x hx) with h | h | h | h <;> omega
  have rep (T : List ℕ) (h : ∀ d ∈ T, ¬ (!(d == 7)) = true) :
      T = List.replicate T.length 7 := by
    apply List.eq_replicate_iff.mpr
    exact ⟨rfl, fun d hd => by simpa using h d hd⟩
  refine ⟨U.length, V.length, W.length, a, b,
    hadd a (by simp) (by simpa using ha), hadd b (by simp) (by simpa using hb), ?_⟩
  rw [he, he', ← rep U hU, ← rep V hV, ← rep W (List.filter_eq_nil_iff.mp hW)]

theorem repdigit_value (t : ℕ) :
    Nat.ofDigits 10 (List.replicate t 7) = 7 * 10^t / 9 := by
  suffices h : 9 * Nat.ofDigits 10 (List.replicate t 7) + 7 = 7 * 10^t by omega
  induction t with
  | zero => decide
  | succ t ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    omega

theorem word_formulas (u v w a b : ℕ) :
    let L := List.replicate u 7 ++ a :: (List.replicate v 7 ++ b :: List.replicate w 7)
    L.length = u + v + w + 2 ∧
      L.prod = 7^(u + v + w) * a * b ∧
      L.sum = 7*(u + v + w) + a + b ∧
      Nat.ofDigits 10 L = 7*10^u/9 + 10^u *
        (a + 10 * (7*10^v/9 + 10^v * (b + 10*(7*10^w/9)))) := by
  dsimp only
  simp only [List.length_append, List.length_cons, List.length_replicate,
    List.prod_append, List.prod_cons, List.prod_replicate, List.sum_append, List.sum_cons,
    List.sum_const_nat, Nat.ofDigits_append, Nat.ofDigits_cons, repdigit_value, pow_add]
  exact ⟨by omega, by ring, by omega, True.intro⟩

theorem parameters {k : ℕ} {L : List ℕ} (hL : L = Nat.digits 10 k)
    (halphabet : ∀ d ∈ L, d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9)
    (htwo : (L.filter (· != 7)).length = 2) :
    ∃ u v w a b : ℕ,
      (a = 3 ∨ a = 5 ∨ a = 9) ∧ (b = 3 ∨ b = 5 ∨ b = 9) ∧
      L.length = u+v+w+2 ∧ L.prod = 7^(u+v+w)*a*b ∧
      L.sum = 7*(u+v+w)+a+b ∧
      k = 7*10^u/9 + 10^u*(a + 10*(7*10^v/9 + 10^v*(b + 10*(7*10^w/9)))) := by
  obtain ⟨u, v, w, a, b, ha, hb, he⟩ := split_word L halphabet htwo
  refine ⟨u, v, w, a, b, ha, hb, ?_⟩
  have hv : Nat.ofDigits 10 L = k := hL ▸ Nat.ofDigits_digits 10 k
  rw [← hv, he]
  exact word_formulas u v w a b

theorem repdigit_dvd (t : ℕ) : 7 ∣ 7 * 10^t / 9 := by
  rw [← repdigit_value]
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨1 + 10*q, ?_⟩
    rw [List.replicate_succ, Nat.ofDigits_cons, hq]
    omega

theorem ten_pow_period (n : ℕ) : Nat.ModEq 7 (10^n) (10^(n%6)) := by
  calc
    10^n ≡ 10^(n%6)*((10^6)^(n/6)) [MOD 7] := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ 10^(n%6) [MOD 7] := by
      have h : Nat.ModEq 7 (10^6) 1 := by decide
      simpa using (h.pow (n/6)).mul_left (10^(n%6))

theorem spacing_mod_six {k u v w a b : ℕ}
    (hvalue : k = 7*10^u/9 + 10^u*(a + 10*(7*10^v/9 + 10^v*(b + 10*(7*10^w/9)))))
    (hseven : 7 ∣ k) :
    (a + b*10^((v+1)%6)) % 7 = 0 := by
  obtain ⟨x, hx⟩ := repdigit_dvd u
  obtain ⟨y, hy⟩ := repdigit_dvd v
  obtain ⟨z, hz⟩ := repdigit_dvd w
  have h : k = 7*(x + 10^u*10*y + 10^u*10*10^v*10*z) +
      10^u*(a+b*10^(v+1)) := by
    rw [hvalue, hx, hy, hz, pow_succ]
    ring
  have hd : 7 ∣ 10^u*(a+b*10^(v+1)) := by omega
  have hcop : Nat.Coprime 7 10 := by decide
  have hd' := (hcop.pow_right u).dvd_of_dvd_mul_left hd
  exact (((ten_pow_period (v+1)).symm.mul_left b).add_left a).trans
    (Nat.modEq_zero_iff_dvd.mpr hd')

end TwoExceptions

namespace SevenPositions

lemma at_least_two_exceptions (L : List ℕ)
    (ha : ∀ d ∈ L, d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9) :
    ((L.filter (· != 7)).length = 0 → 7 ∣ Nat.ofDigits 10 L) ∧
    ((L.filter (· != 7)).length = 1 → ¬ 7 ∣ Nat.ofDigits 10 L) := by
  induction L with
  | nil => simp
  | cons d L ih =>
    obtain ⟨hz, ho⟩ := ih (fun x hx => ha x (List.mem_cons_of_mem d hx))
    by_cases hd : d = 7
    · subst d
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, if_false,
        Nat.ofDigits_cons]
      refine ⟨fun h => Nat.dvd_add (dvd_refl 7) (dvd_mul_of_dvd_right (hz h) 10), ?_⟩
      intro h divides
      have hmul := (Nat.dvd_add_iff_right (dvd_refl 7)).mpr divides
      exact ho h ((by decide : Nat.Coprime 7 10).dvd_of_dvd_mul_left hmul)
    · have bad : ¬ 7 ∣ d := by
        rcases ha d List.mem_cons_self with rfl | rfl | rfl | rfl <;> omega
      have hf : (d != 7) = true := by simpa using hd
      simp only [List.filter_cons, hf, if_true, List.length_cons, Nat.ofDigits_cons]
      constructor
      · intro h; omega
      · intro h divides
        have hmul := dvd_mul_of_dvd_right (hz (by omega)) 10
        exact bad ((Nat.dvd_add_iff_left hmul).mpr divides)

end SevenPositions

namespace DecimalMoments

theorem shift_positions (L : List ℕ) (p : ℕ) :
    (L.mapIdx (fun i d => (p+i+1)*d)).sum =
      (L.mapIdx (fun i d => (p+i)*d)).sum + L.sum := by
  induction L generalizing p with
  | nil => rfl
  | cons d L ih =>
    simp only [List.mapIdx_cons, List.sum_cons, Nat.add_zero]
    have e (i : ℕ) : p+(i+1) = (p+1)+i := by omega
    rw [show (fun i d : ℕ => (p+(i+1)+1)*d) = (fun i d => (p+1+i+1)*d) by
      funext i d
      exact congrArg (fun j => (j+1)*d) (e i)]
    rw [show (fun i d : ℕ => (p+(i+1))*d) = (fun i d => (p+1+i)*d) by
      funext i d
      exact congrArg (fun j => j*d) (e i)]
    rw [ih (p+1)]
    simp only [Nat.add_mul, Nat.one_mul]
    omega

theorem value_mod_81 (L : List ℕ) :
    Nat.ofDigits 10 L ≡ L.sum + 9*(L.mapIdx (fun i d => i*d)).sum [MOD 81] := by
  induction L with
  | nil => rfl
  | cons d L ih =>
    have shift := shift_positions L 0
    simp only [Nat.zero_add] at shift
    simp only [Nat.ofDigits_cons, List.mapIdx_cons, List.sum_cons,
      Nat.zero_mul, Nat.zero_add, shift]
    apply ((Nat.ModEq.refl (n := 81) d).add ((Nat.ModEq.refl (n := 81) 10).mul ih)).trans
    let m := (L.mapIdx (fun i d => i*d)).sum
    change d+10*(L.sum+9*m) ≡ d+L.sum+9*(m+L.sum) [MOD 81]
    rw [show d+10*(L.sum+9*m) = (d+L.sum+9*(m+L.sum)) + 81*m by omega]
    simp [Nat.ModEq]

theorem hit_filters {L : List ℕ} {k : ℕ} (code : Nat.ofDigits 10 L = k)
    (nine : 9 ∣ L.sum) (three : 3 ∣ L.prod) (hit : L.prod * L.sum ∣ k) :
    27 ∣ k ∧ (9 ∣ L.prod → 81 ∣ k) ∧
    27 ∣ L.sum + 9*(L.mapIdx (fun i d => i*d)).sum ∧
    (9 ∣ L.prod → 81 ∣ L.sum + 9*(L.mapIdx (fun i d => i*d)).sum) := by
  have value := value_mod_81 L
  rw [code] at value
  have h27 : 3*9 ∣ k := (Nat.mul_dvd_mul three nine).trans hit
  have h81 (hp : 9 ∣ L.prod) : 9*9 ∣ k := (Nat.mul_dvd_mul hp nine).trans hit
  exact ⟨h27, h81, (value.dvd_iff (by decide : 27 ∣ 81)).mp h27,
    fun hp => (value.dvd_iff (dvd_refl 81)).mp (h81 hp)⟩

end DecimalMoments

namespace OMA.R_oeis_a398769_R1_H2_R2

/-- For a word on {3,9}, mark each 9 with a one and each 3 with a zero.
The length and the number of ones satisfy an additional congruence modulo nine. -/
def H1 : Prop := ∀ w : List ℕ, (∀ b ∈ w, b = 0 ∨ b = 1) →
    w.length % 2 = 1 → 9 ∣ w.length + 2*w.sum →
    ¬ 3^(w.length+w.sum) * (w.length+2*w.sum) ∣
      Nat.ofDigits 10 (List.replicate w.length 1) + 2*Nat.ofDigits 10 w

/-- Two exceptional digits separate three runs of sevens of lengths u, v, w,
read from the units place. Their values determine the middle run modulo six. -/
def H2 : Prop := ∀ u v w a b : ℕ, let m := u+v+w
    let R := fun t : ℕ => 7*10^t/9
    (a = 3 ∨ a = 5 ∨ a = 9) → (b = 3 ∨ b = 5 ∨ b = 9) →
    3 ∣ a*b → (m+2)%2 = 1 → 9 ∣ 7*m+a+b → (a+b*10^((v+1)%6))%7 = 0 →
    ¬ 7^m*a*b*(7*m+a+b) ∣ R u + 10^u*(a+10*(R v+10^v*(b+10*R w)))

/-- Remaining words contain a seven and at least three other digit positions.
The first positional moment gives a congruence using only the digits. -/
def H3 : Prop := ∀ w : List ℕ, let k := Nat.ofDigits 10 w
    let total := w.sum + 9*(w.mapIdx (fun i d => i*d)).sum
    (∀ d ∈ w, d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9) → w.length%2 = 1 →
    7 ∈ w → (3 ∈ w ∨ 9 ∈ w) → 3 ≤ (w.filter (· != 7)).length →
    9 ∣ w.sum → (5 ∈ w → k%10 = 5) → w.count 5 ≤ 8 → (¬ 1953125 ∣ k) →
    27 ∣ total → (9 ∣ w.prod → 81 ∣ total) → ¬ w.prod*w.sum ∣ k

theorem main : H1 → H2 → H3 → OMA.R_oeis_a398769_R1.H2 := by
  intro noSeven twoExceptions manyExceptions k L hlen alphabet mixed nine endsFive boundFive noHighFive hit
  have value : Nat.ofDigits 10 L = k := Nat.ofDigits_digits 10 k
  have three : 3 ∣ L.prod := by
    rcases mixed with h | h
    · exact List.dvd_prod h
    · exact (by decide : 3 ∣ 9).trans (List.dvd_prod h)
  by_cases seven : 7 ∈ L
  · have sevenDvd : 7 ∣ k := (List.dvd_prod seven).trans ((dvd_mul_right L.prod L.sum).trans hit)
    have pos : 0 < (L.filter (· != 7)).length := by
      rcases mixed with h | h
      · exact List.length_pos_of_mem (List.mem_filter.mpr ⟨h, by decide⟩ : 3 ∈ L.filter (· != 7))
      · exact List.length_pos_of_mem (List.mem_filter.mpr ⟨h, by decide⟩ : 9 ∈ L.filter (· != 7))
    have notOne : (L.filter (· != 7)).length ≠ 1 := fun h =>
      (SevenPositions.at_least_two_exceptions L alphabet).2 h (value.symm ▸ sevenDvd)
    by_cases two : (L.filter (· != 7)).length = 2
    · obtain ⟨u,v,w,a,b,ha,hb,hl,hp,hs,hv⟩ := TwoExceptions.parameters rfl alphabet two
      have hm := TwoExceptions.spacing_mod_six hv sevenDvd
      rw [hp, Nat.mul_assoc] at three
      have h3 := ((by decide : Nat.Coprime 3 7).pow_right _).dvd_of_dvd_mul_left three
      have ho : (u+v+w+2)%2 = 1 := hl ▸ hlen
      have h9 : 9 ∣ 7*(u+v+w)+a+b := hs ▸ nine
      apply twoExceptions u v w a b ha hb h3 ho h9 hm
      change L.prod*L.sum ∣ k at hit
      rwa [hp, hs, hv] at hit
    · obtain ⟨_,_,h27,h81⟩ := DecimalMoments.hit_filters value nine three hit
      apply manyExceptions L alphabet hlen seven mixed (by omega) nine
        (by simpa only [value] using endsFive) boundFive (by simpa only [value] using noHighFive) h27 h81
      rwa [value]
  · have noFive : 5 ∉ L := fun h => seven (A398769.seven_mem_of_five_and_nine_dvd_sum
        rfl alphabet hit nine h)
    have h39 (d : ℕ) (hd : d ∈ L) : d = 3 ∨ d = 9 := by
      rcases alphabet d hd with h | h | h | h
      · exact Or.inl h
      · exact False.elim (noFive (h ▸ hd))
      · exact False.elim (seven (h ▸ hd))
      · exact Or.inr h
    obtain ⟨w, bits, encoded⟩ := ThreeNine.exists_mask h39
    have hw : w.length = L.length := by simpa using congrArg List.length encoded
    have hodd : w.length%2 = 1 := hw.symm ▸ hlen
    have htest := (ThreeNine.mask_test bits).mp (by rwa [encoded, value])
    exact noSeven w bits hodd (ThreeNine.mask_sum_filter (by omega) htest) htest

end OMA.R_oeis_a398769_R1_H2_R2
