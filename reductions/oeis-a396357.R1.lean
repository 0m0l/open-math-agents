import OMAStatements.S_oeis_a396357
import Mathlib

/-!
# Prime neighbourhoods in the hexagonal spiral A396357

Credit: @qixingyiguan. The first-appearance argument builds on the observation
of @wzwzwz9394 in the problem notes. It does not require estimating ring sizes.

H1 is proved below. Every positive d divides arbitrarily large labels: force
a new large prime using a factorial, then replace it at its first appearance.
H2 asks for the remaining geometric step, simultaneous divisibility of the
earlier neighbours. Once this happens at a label larger than the requested
integer, greediness forces that integer to have appeared already.
-/

namespace OMA.R_oeis_a396357_R1
open OMA.S_oeis_a396357

/-- Existence of the greedy labelling, without any coverage assumption. -/
def H1 : Prop :=
  ∃ a : ℕ → ℕ, a 0 = 2 ∧ ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)

/-- From arbitrarily large multiples in the spiral to a simultaneous
neighbourhood of multiples at a label above any prescribed threshold. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 2 →
    (∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∀ p : ℕ, p.Prime → (∀ B : ℕ, ∃ i : ℕ, B < a i ∧ p ∣ a i) →
    ∀ B : ℕ, ∃ n : ℕ, 0 < n ∧ B < a n ∧
      ∀ j < n, Adjacent (position j) (position n) → p ∣ a j

lemma consecutive (n : ℕ) : Adjacent (position n) (position (n+1)) := by
  rw [position]
  generalize position n = u
  obtain ⟨x,y⟩ := u
  change Adjacent (x,y) (nextPosition x y)
  unfold nextPosition
  split_ifs <;> simp [Adjacent]

lemma common {p v w : ℕ} (hp : 1 < p) (hv : 0 < v) (h : p ∣ v) (k : p ∣ w) :
    1 < Nat.gcd v w :=
  lt_of_lt_of_le hp (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left w hv) (Nat.dvd_gcd h k))

lemma bound (a : ℕ → ℕ) (n : ℕ) : ∃ b, ∀ j < n, a j < b := by
  induction n with
  | zero => exact ⟨0, by omega⟩
  | succ n ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨b + a n + 1, fun j hj => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with e|e
    · have := h j e
      omega
    · subst j
      omega

lemma available (a : ℕ → ℕ) (n : ℕ) (h : ∀ j < n, 1 < a j) :
    ∃ v, Eligible a n v := by
  obtain ⟨b,hb⟩ := bound a n
  let v := Nat.factorial b * (b+1)
  have hv : 0 < v := Nat.mul_pos (Nat.factorial_pos b) (Nat.succ_pos b)
  have hvb := Nat.le_of_dvd hv (Nat.dvd_mul_left (b+1) (Nat.factorial b))
  refine ⟨v,hv,fun j hj => ?_,fun j hj _ => ?_⟩
  · have := hb j hj
    omega
  · exact common (h j hj) hv
      (dvd_trans (Nat.dvd_factorial (by have := h j hj; omega) (hb j hj).le)
        (Nat.dvd_mul_right _ _)) (dvd_refl _)

theorem H1_holds : H1 := by
  classical
  let chooseLabel (n : ℕ) (b : ℕ → ℕ) :=
    if n = 0 then 2 else if h : ∃ v, Eligible b n v then Nat.find h else 0
  let step (n : ℕ) (f : ∀ j : ℕ, j < n → ℕ) :=
    chooseLabel n (fun j => if h : j < n then f j h else 0)
  let a : ℕ → ℕ := Nat.lt_wfRel.wf.fix (C := fun _ => ℕ) step
  have eqn (n : ℕ) : a n = chooseLabel n (fun j => if j < n then a j else 0) :=
    WellFounded.fix_eq (C := fun _ => ℕ) Nat.lt_wfRel.wf step n
  have init : a 0 = 2 := by rw [eqn 0]; simp [chooseLabel]
  have good (n : ℕ) : 1 < a n ∧ (0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => exact ⟨by omega, by omega⟩
      | succ n =>
        let b := fun j => if j < n+1 then a j else 0
        have hb (j) (hj : j < n+1) : b j = a j := if_pos hj
        have same (v) : Eligible b (n+1) v ↔ Eligible a (n+1) v := by
          unfold Eligible
          simp only [b]
          refine and_congr_right fun _ => and_congr ?_ ?_
          · exact forall_congr' fun j => forall_congr' fun hj => by rw [if_pos hj]
          · exact forall_congr' fun j => forall_congr' fun hj => by rw [if_pos hj]
        have ex := available b (n+1) (fun j hj => by rw [hb j hj]; exact (ih j hj).1)
        have val : a (n+1) = Nat.find ex := by
          rw [eqn (n+1)]
          change chooseLabel (n+1) b = _
          simp only [chooseLabel, Nat.succ_ne_zero, if_false, dif_pos ex]
        have he : Eligible a (n+1) (a (n+1)) := (same _).mp (by rw [val]; exact Nat.find_spec ex)
        have hgt := he.2.2 n (Nat.lt_succ_self n) (consecutive n)
        refine ⟨lt_of_lt_of_le hgt (Nat.le_of_dvd he.1 (Nat.gcd_dvd_left _ _)),
          fun _ => ⟨he, ?_⟩⟩
        intro v hv
        exact val.le.trans (Nat.find_min' ex ((same v).mpr hv))
  exact ⟨a,init,fun n => (good n).2⟩

variable {a : ℕ → ℕ}

/-- A tail avoids any given initial segment of possible labels. -/
lemma escape (g : ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n))
    (B : ℕ) : ∃ N, ∀ n ≥ N, B ≤ a n := by
  induction B with
  | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
  | succ B ih =>
    obtain ⟨N,h⟩ := ih
    by_cases e : ∃ i, a i = B
    · obtain ⟨i,hi⟩ := e
      refine ⟨N+i+1,fun n hn => ?_⟩
      have el : Eligible a n (a n) := (g n (by omega)).1
      have := el.2.1 i (by omega)
      have := h n (by omega)
      omega
    · push Not at e
      exact ⟨N,fun n hn => by have := h n hn; have := e n; omega⟩

lemma fresh (g : ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n))
    (B : ℕ) : ∃ q : ℕ, q.Prime ∧ B < q ∧ ∃ i, q ∣ a i := by
  by_contra! small
  obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes (B+1)
  let v := p * Nat.factorial B
  have hv : 0 < v := Nat.mul_pos prime.pos (Nat.factorial_pos B)
  obtain ⟨N,hN⟩ := escape g (v+1)
  have hn := hN (N+1) (by omega)
  have el : Eligible a (N+1) (a (N+1)) := (g _ (Nat.succ_pos N)).1
  have ok : Eligible a (N+1) v := by
    refine ⟨hv,fun j _ e => small p prime hp j (by rw [e]; exact Nat.dvd_mul_right p _),
      fun j hj adj => ?_⟩
    have gt := el.2.2 j hj adj
    obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt gt)
    have dj := dvd_trans hd (Nat.gcd_dvd_right _ _)
    have rb : r ≤ B := le_of_not_gt fun h => small r hr h j dj
    exact common hr.one_lt hv (dvd_trans (Nat.dvd_factorial hr.pos rb)
      (Nat.dvd_mul_left _ p)) dj
  exact (Nat.not_lt_of_ge ((g _ (Nat.succ_pos N)).2 ok)) hn

/-- Replace the first new prime q in q*k by a large multiple of d below q. -/
lemma multiples (init : a 0 = 2)
    (g : ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n))
    (d : ℕ) (hd : 0 < d) (B : ℕ) : ∃ i, B < a i ∧ d ∣ a i := by
  classical
  let m := d * (B+1)
  have hm : 0 < m := Nat.mul_pos hd (Nat.succ_pos B)
  have lo : B+1 ≤ m := Nat.le_of_dvd hm (Nat.dvd_mul_left _ d)
  obtain ⟨q,hq,big,ex⟩ := fresh g (m+2)
  let n := Nat.find ex
  have qn : q ∣ a n := Nat.find_spec ex
  have hn : 0 < n := by
    by_contra! z
    rw [show n = 0 by omega,init] at qn
    have := Nat.le_of_dvd (by decide : 0 < 2) qn
    omega
  have el : Eligible a n (a n) := (g n hn).1
  obtain ⟨k,hk⟩ := qn
  have pos : 0 < k := Nat.pos_of_ne_zero fun e => by
    have := el.1
    rw [e,mul_zero] at hk
    omega
  have vm := Nat.mul_pos hm pos
  have lt : m*k < a n := by rw [hk]; exact Nat.mul_lt_mul_of_pos_right (by omega : m < q) pos
  have used : ∃ i, a i = m*k := by
    by_contra! absent
    refine (Nat.not_lt_of_ge ((g n hn).2 (show Eligible a n (m*k) from ?_))) lt
    refine ⟨vm,fun j _ => absent j,fun j hj adj => ?_⟩
    obtain ⟨r,hr,rd⟩ := Nat.exists_prime_and_dvd (ne_of_gt (el.2.2 j hj adj))
    have dj := dvd_trans rd (Nat.gcd_dvd_right _ _)
    have dn := dvd_trans rd (Nat.gcd_dvd_left _ _)
    rw [hk] at dn
    rcases hr.dvd_mul.mp dn with rq|rk
    · have eq : r = q := (Nat.dvd_prime hq).mp rq |>.resolve_left hr.ne_one
      exact False.elim (Nat.find_min ex hj (eq ▸ dj))
    · exact common hr.one_lt vm (dvd_trans rk (Nat.dvd_mul_left _ m)) dj
  obtain ⟨i,hi⟩ := used
  refine ⟨i,?_,?_⟩ <;> rw [hi]
  · exact lt_of_lt_of_le (show B < m from lo) (Nat.le_of_dvd vm (Nat.dvd_mul_right _ k))
  · exact dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a396357.main := by
  rintro ⟨a,init,g⟩ cluster
  refine ⟨a,init,g,fun v hv => ?_⟩
  obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd (ne_of_gt hv)
  obtain ⟨n,hn,gt,touch⟩ := cluster a init g p hp (multiples init g p hp.pos) v
  by_contra! missing
  have ok : Eligible a n v :=
    ⟨by omega,fun j _ => missing j,fun j hj adj =>
      common hp.one_lt (by omega) dv (touch j hj adj)⟩
  exact (Nat.not_lt_of_ge ((g n hn).2 ok)) gt

end OMA.R_oeis_a396357_R1

