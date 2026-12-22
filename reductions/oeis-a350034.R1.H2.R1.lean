import OMAReductions.R_oeis_a350034_R1

/-!
For the 5n+1 / gcd(n,6) iteration, certify strict descent on 403 residue
classes modulo 432 using short affine transitions. The two remaining
hypotheses ask only for a smaller iterate, on the unresolved portions of
the residue classes five and eleven modulo twelve. Strong induction on the
state then gives termination.
-/

namespace OMA.R_oeis_a350034_R1_H2_R1

open OMA.S_oeis_a350034 Function

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem certified_descent {n : ℕ} (hn : 100 < n)
    (hres : n % 432 ∉ ([5,23,47,71,77,95,119,137,143,149,167,173,191,215,221,239,263,281,287,
    293,311,317,335,359,365,383,407,425,431] : List ℕ)) :
    ∃ i : ℕ, (a^[i]) n < n := by
  let evalAffine (p : ℕ × ℕ) (u : ℕ) : ℕ := p.1 * u + p.2
  let advance (p : ℕ × ℕ) : Option (ℕ × ℕ) :=
    if p.1 % 6 = 0 then
      let d := p.2.gcd 6
      if 1 < d then some (p.1 / d, p.2 / d) else some (5 * p.1, 5 * p.2 + 1)
    else none
  have advance_sound {p q : ℕ × ℕ} (h : advance p = some q) (u : ℕ) :
      a (evalAffine p u) = evalAffine q u := by
    rcases p with ⟨c, b⟩
    have hc : c % 6 = 0 := by
      by_contra hc
      simp [advance, hc] at h
    have hd6 : 6 ∣ c := Nat.dvd_of_mod_eq_zero hc
    have hg : (c*u+b).gcd 6 = b.gcd 6 := by
      obtain ⟨j, hj⟩ := hd6
      rw [hj, Nat.mul_assoc, Nat.gcd_mul_left_add_left]
    simp only [advance, if_pos hc] at h
    by_cases hd : 1 < b.gcd 6
    · rw [if_pos hd] at h
      injection h with hq
      subst q
      change (if 1 < (c*u+b).gcd 6 then (c*u+b) / (c*u+b).gcd 6 else
        5*(c*u+b)+1) = c / b.gcd 6 * u + b / b.gcd 6
      rw [hg, if_pos hd]
      let d := b.gcd 6
      have hdc : d ∣ c := Nat.dvd_trans (Nat.gcd_dvd_right b 6) hd6
      have hdb : d ∣ b := Nat.gcd_dvd_left b 6
      have hdcb : d ∣ c*u+b := Nat.dvd_add (Nat.dvd_mul_right_of_dvd hdc u) hdb
      change (c*u+b) / d = c / d * u + b / d
      apply Nat.eq_of_mul_eq_mul_left (show 0 < d from lt_trans Nat.zero_lt_one hd)
      calc
        d * ((c*u+b) / d) = c*u+b := Nat.mul_div_cancel' hdcb
        _ = d * (c / d * u + b / d) := by
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_div_cancel' hdc, Nat.mul_div_cancel' hdb]
    · rw [if_neg hd] at h
      injection h with hq
      subst q
      change (if 1 < (c*u+b).gcd 6 then (c*u+b) / (c*u+b).gcd 6 else
        5*(c*u+b)+1) = 5*c*u+(5*b+1)
      rw [hg, if_neg hd]
      ring

  let lower (r : ℕ) (q : ℕ × ℕ) : Bool :=
    decide (q.1 < 432) && (decide (q.2 ≤ r) && (decide (r ≤ 100) || decide (q.2 < r)))
  let search (r fuel : ℕ) : (ℕ × ℕ) → Option (ℕ × (ℕ × ℕ)) :=
    Nat.rec (fun _ => none)
      (fun _ previous p =>
        match advance p with
        | none => none
        | some q =>
            if lower r q = true then some (1, q)
            else (previous q).map (fun w => (w.1 + 1, w.2))) fuel
  have search_sound {r fuel : ℕ} {p q : ℕ × ℕ} {i : ℕ}
      (h : search r fuel p = some (i, q)) (u : ℕ) :
      (a^[i]) (evalAffine p u) = evalAffine q u ∧ lower r q = true := by
    induction fuel generalizing p q i with
    | zero => simp [search] at h
    | succ f ih =>
      cases hstep : advance p with
      | none => simp [search, hstep] at h
      | some v =>
        have he := advance_sound hstep u
        by_cases hv : lower r v = true
        · simp only [search, hstep, if_pos hv] at h
          cases h
          exact ⟨by simpa only [Function.iterate_one] using he, hv⟩
        · cases hw : search r f v with
          | none => simp [search, hstep, hv, hw] at h
          | some w =>
            rcases w with ⟨j, w⟩
            simp only [search, hstep, if_neg hv, hw, Option.map_some] at h
            cases h
            have out := ih hw
            exact ⟨by rw [Function.iterate_succ_apply, he, out.1], out.2⟩

  let certificate (r : ℕ) := search r 12 (432, r)
  have certificate_none_iff : ∀ r : Fin 432, certificate r.val = none ↔
      r.val ∈ ([5,23,47,71,77,95,119,137,143,149,167,173,191,215,221,239,263,281,287,
    293,311,317,335,359,365,383,407,425,431] : List ℕ) := by
    decide +kernel
  have use_certificate {n i : ℕ} {q : ℕ × ℕ} (hn : 100 < n)
      (h : certificate (n % 432) = some (i, q)) : (a^[i]) n < n := by
    let u := n / 432
    let r := n % 432
    have he : 432*u+r = n := by have := Nat.mod_add_div n 432; omega
    have hc : search r 12 (432,r) = some (i,q) := h
    obtain ⟨hi, hq⟩ := search_sound (r := r) (fuel := 12) (p := (432, r)) (q := q) (i := i) hc u
    change (a^[i]) (432*u+r) = q.1*u+q.2 at hi
    rw [he] at hi
    have hq' : q.1 < 432 ∧ q.2 ≤ r ∧ (r ≤ 100 ∨ q.2 < r) := by
      simpa [lower, Bool.and_eq_true, Bool.or_eq_true, and_assoc] using hq
    rw [hi]
    by_cases hu : u = 0
    · have hr : 100 < r := by rw [hu, Nat.mul_zero, Nat.zero_add] at he; omega
      have hqr : q.2 < r := hq'.2.2.resolve_left (by omega)
      rw [hu, Nat.mul_zero, Nat.zero_add]
      omega
    · have hm := Nat.mul_lt_mul_of_pos_right hq'.1 (Nat.pos_of_ne_zero hu)
      omega

  cases hc : certificate (n % 432) with
  | none =>
    exact (hres ((certificate_none_iff ⟨n % 432, Nat.mod_lt _ (by decide)⟩).mp hc)).elim
  | some w =>
    obtain ⟨i,q⟩ := w
    exact ⟨i, use_certificate hn hc⟩

private theorem step_pos {n : ℕ} (hn : 0 < n) : 0 < a n := by
  unfold a
  split
  · exact Nat.div_gcd_pos_of_pos_left 6 hn
  · omega

private theorem iterate_pos {n : ℕ} (hn : 0 < n) (i : ℕ) : 0 < (a^[i]) n := by
  induction i with
  | zero => exact hn
  | succ i ih => rw [Function.iterate_succ_apply']; exact step_pos ih

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem base_reach {n : ℕ} (hn : 1 ≤ n) (hb : n ≤ 100) :
    ∃ i : ℕ, (a^[i]) n = 1 := by
  let reachTime (fuel : ℕ) : ℕ → ℕ :=
    Nat.rec (fun _ => 0) (fun _ previous x => if x = 1 then 0 else previous (a x) + 1) fuel
  have base_cases : ∀ n : Fin 101, 1 ≤ n.val →
      (a^[reachTime 45 n.val]) n.val = 1 := by
    decide +kernel
  exact ⟨_, base_cases ⟨n, by omega⟩ hn⟩

/-- Smaller-state witnesses on uncertified classes in the first residue family. -/
def H1 : Prop := ∀ n : ℕ, 100 < n → n % 12 = 5 →
  n % 432 ∈ ([5,23,47,71,77,95,119,137,143,149,167,173,191,215,221,239,263,281,287,
    293,311,317,335,359,365,383,407,425,431] : List ℕ) →
  ∃ k : ℕ, (a^[k]) n < n

/-- Smaller-state witnesses on uncertified classes in the second residue family. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → n % 12 = 11 →
  n % 432 ∈ ([5,23,47,71,77,95,119,137,143,149,167,173,191,215,221,239,263,281,287,
    293,311,317,335,359,365,383,407,425,431] : List ℕ) →
  ∃ k : ℕ, (a^[k]) n < n

theorem main : H1 → H2 → OMA.R_oeis_a350034_R1.H2 := by
  intro hfive heleven
  have class_split : ∀ r : ℕ, r ∈ ([5,23,47,71,77,95,119,137,143,149,167,173,191,215,221,239,263,281,287,
    293,311,317,335,359,365,383,407,425,431] : List ℕ) →
      r % 12 = 5 ∨ r % 12 = 11 := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have total (n : ℕ) : 1 ≤ n → ∃ k : ℕ, (a^[k]) n = 1 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hb : n ≤ 100
      · exact base_reach hn hb
      · have hb' : 100 < n := by omega
        have hdesc : ∃ k : ℕ, (a^[k]) n < n := by
          by_cases hc : n % 432 ∈ ([5,23,47,71,77,95,119,137,143,149,167,173,191,215,221,239,263,281,287,
    293,311,317,335,359,365,383,407,425,431] : List ℕ)
          · have hr := class_split (n % 432) hc
            rw [Nat.mod_mod_of_dvd _ (by decide : 12 ∣ 432)] at hr
            exact hr.elim (fun h => hfive n hb' h hc) (fun h => heleven n hb' h hc)
          · exact certified_descent hb' hc
        obtain ⟨i, hi⟩ := hdesc
        obtain ⟨j, hj⟩ := ih _ hi (by have := iterate_pos (by omega : 0 < n) i; omega)
        exact ⟨j+i, by rw [Function.iterate_add_apply]; exact hj⟩
  intro n _ hn
  exact total n hn

end OMA.R_oeis_a350034_R1_H2_R1
