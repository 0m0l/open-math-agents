import FormalConjectures.Arxiv.«1207.5099».SubprimeFibonacci

-- Reduction of Conway's subprime Fibonacci sequences via repeated divisor words.
-- Credit: @gabrielmartinezwp
-- The overlap hypothesis is open. This file proves the conditional implication only.

namespace OMA.R_Arxiv_1207_5099_conjecture_R3

open Arxiv.«1207.5099»

private theorem restore (s : ℕ × ℕ) :
    (if (s.1 + s.2).Prime then 1 else (s.1 + s.2).minFac) * (step s).2 = s.1 + s.2 := by
  change _ * subprimePart (s.1 + s.2) = _
  generalize s.1 + s.2 = n
  by_cases h : n < 2
  · interval_cases n <;> norm_num [subprimePart]
  by_cases hp : n.Prime
  · simp [subprimePart, h, hp]
  simp only [subprimePart, if_neg h, if_neg hp]
  exact Nat.mul_div_cancel' (Nat.minFac_dvd n)

private theorem pos_iter (s : ℕ × ℕ) (ha : 0 < s.1) (hb : 0 < s.2) (n : ℕ) :
    0 < ((step^[n]) s).1 ∧ 0 < ((step^[n]) s).2 := by
  induction n with
  | zero => exact ⟨ha,hb⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨ih.2, Nat.pos_of_ne_zero fun hz => ?_⟩
    have h := restore ((step^[n]) s)
    rw [hz, Nat.mul_zero] at h
    omega

private theorem gcd_step (s : ℕ × ℕ) (ha : 0 < s.1) :
    Nat.gcd (step s).1 (step s).2 ≤ Nat.gcd s.1 s.2 := by
  let g := Nat.gcd (step s).1 (step s).2
  have hv : g ∣ s.2 := Nat.gcd_dvd_left _ _
  have hs : g ∣ s.1 + s.2 := by
    rw [← restore s]
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  have hu : g ∣ s.1 := by
    simpa using Nat.dvd_sub hs hv
  exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ ha) (Nat.dvd_gcd hu hv)

private theorem gcd_tail (s : ℕ × ℕ) (ha : 0 < s.1) (hb : 0 < s.2) :
    ∃ k : ℕ, ∀ n : ℕ,
      let a := (step^[k]) s
      let b := (step^[n]) a
      Nat.gcd b.1 b.2 = Nat.gcd a.1 a.2 := by
  classical
  let G := fun t : ℕ × ℕ => Nat.gcd t.1 t.2
  have ex : ∃ g : ℕ, ∃ n : ℕ, G ((step^[n]) s) = g := ⟨_,0,rfl⟩
  obtain ⟨k,hk⟩ := Nat.find_spec ex
  refine ⟨k, fun n => ?_⟩
  change G ((step^[n]) ((step^[k]) s)) = G ((step^[k]) s)
  rw [← Function.iterate_add_apply]
  induction n with
  | zero => simp
  | succ n ih =>
    apply le_antisymm
    · rw [Nat.succ_add, Function.iterate_succ_apply']
      exact le_trans (gcd_step _ (pos_iter s ha hb (n+k)).1) ih.le
    · rw [hk]
      exact Nat.find_min' ex ⟨n.succ+k,rfl⟩

private theorem wedge_step (a b : ℕ × ℕ) (d : ℕ)
    (ha : d * (step a).2 = a.1 + a.2) (hb : d * (step b).2 = b.1 + b.2) :
    d * Nat.dist ((step a).1 * (step b).2) ((step a).2 * (step b).1) =
    Nat.dist (a.1 * b.2) (a.2 * b.1) := by
  change d * Nat.dist (a.2 * (step b).2) ((step a).2 * b.2) = _
  rw [← Nat.dist_mul_left, Nat.mul_left_comm d a.2, hb, ← Nat.mul_assoc, ha,
      Nat.mul_add, Nat.add_mul, Nat.dist_add_add_right, Nat.dist_comm]

private theorem wedge_dvd (a b : ℕ × ℕ) (m : ℕ) :
    let d := fun s : ℕ × ℕ => if (s.1 + s.2).Prime then 1 else (s.1 + s.2).minFac
    (∀ i < m, d ((step^[i]) a) = d ((step^[i]) b)) →
    (∏ i ∈ Finset.range m, d ((step^[i]) a)) ∣ Nat.dist (a.1*b.2) (a.2*b.1) := by
  intro d
  let W := fun x y : ℕ × ℕ => Nat.dist (x.1*y.2) (x.2*y.1)
  have h : ∀ n : ℕ, (∀ i < n, d ((step^[i]) a) = d ((step^[i]) b)) →
      W a b = (∏ i ∈ Finset.range n, d ((step^[i]) a)) * W ((step^[n]) a) ((step^[n]) b) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      rw [ih (fun i hi => hn i (by omega)), Finset.prod_range_succ, Nat.mul_assoc,
          Function.iterate_succ_apply', Function.iterate_succ_apply']
      congr 1
      apply Eq.symm
      apply wedge_step _ _ (d ((step^[n]) a)) (restore _)
      rw [hn n (by omega)]
      exact restore _
  exact fun hmatch => ⟨_, h m hmatch⟩

private theorem rigid (a b : ℕ × ℕ) (ha : 0 < a.1) (hb : 0 < a.2)
    (hg : Nat.gcd b.1 b.2 = Nat.gcd a.1 a.2) (hw : a.1*b.2 = a.2*b.1) : b = a := by
  have hh : b.2 * Nat.gcd a.1 a.2 = a.2 * Nat.gcd a.1 a.2 := by
    calc
      _ = Nat.gcd (b.2*a.1) (b.2*a.2) := (Nat.gcd_mul_left _ _ _).symm
      _ = Nat.gcd (a.2*b.1) (a.2*b.2) := by rw [Nat.mul_comm b.2 a.1, hw, Nat.mul_comm b.2 a.2]
      _ = _ := by rw [Nat.gcd_mul_left, hg]
  have hy := Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left _ ha) hh
  rw [hy, Nat.mul_comm a.1] at hw
  exact Prod.ext (Nat.eq_of_mul_eq_mul_left hb hw.symm) hy

/-- Some suffix of the divisor sequence agrees with its shifts by arbitrarily
large p for at least 63 percent of p steps. -/
def H1 : Prop :=
  ∀ x y : ℕ, 0 < x → 0 < y →
    let d := fun s : ℕ × ℕ => if (s.1 + s.2).Prime then 1 else (s.1 + s.2).minFac
    ∃ k : ℕ, ∀ N : ℕ, ∃ p > N,
      let a := (step^[k]) (x,y)
      ∀ i < (63*p+99)/100, d ((step^[i]) a) = d ((step^[i]) ((step^[p]) a))

/-- The product of divisors on the first 63 percent of a segment eventually
dominates any fixed multiple of the height at its endpoint. -/
def H2 : Prop :=
  ∀ x y : ℕ, 0 < x → 0 < y →
    let d := fun s : ℕ × ℕ => if (s.1 + s.2).Prime then 1 else (s.1 + s.2).minFac
    ∀ C : ℕ, ∃ N : ℕ, ∀ p > N,
      let b := (step^[p]) (x,y)
      C * max b.1 b.2 < ∏ i ∈ Finset.range ((63*p+99)/100), d ((step^[i]) (x,y))

theorem main : H1 → H2 → type_of% @Arxiv.«1207.5099».conjecture := by
  intro h1 h2 x y hx hy
  obtain ⟨k,hk⟩ := gcd_tail (x,y) hx hy
  let t := (step^[k]) (x,y)
  have ht := pos_iter (x,y) hx hy k
  obtain ⟨s,hs⟩ := h1 t.1 t.2 ht.1 ht.2
  let a := (step^[s]) t
  have ha := pos_iter t ht.1 ht.2 s
  obtain ⟨N,hN⟩ := h2 a.1 a.2 ha.1 ha.2 (max a.1 a.2)
  obtain ⟨p,hp,hmatch⟩ := hs N
  let b := (step^[p]) a
  have hd := wedge_dvd a b ((63*p+99)/100) hmatch
  have hw : Nat.dist (a.1*b.2) (a.2*b.1) = 0 := by
    by_contra hne
    have hlt : max a.1 a.2 * max b.1 b.2 < Nat.dist (a.1*b.2) (a.2*b.1) :=
      lt_of_lt_of_le (hN p hp) (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd)
    have hL := Nat.mul_le_mul (le_max_left a.1 a.2) (le_max_right b.1 b.2)
    have hR := Nat.mul_le_mul (le_max_right a.1 a.2) (le_max_left b.1 b.2)
    unfold Nat.dist at hlt
    omega
  have hg : Nat.gcd b.1 b.2 = Nat.gcd a.1 a.2 := by
    have h := hk (p+s)
    simp only [Function.iterate_add_apply] at h
    exact h.trans (hk s).symm
  refine ⟨s+k,p, by omega, ?_⟩
  rw [Function.iterate_add_apply]
  exact rigid a b ha.1 ha.2 hg (Nat.eq_of_dist_eq_zero hw)

end OMA.R_Arxiv_1207_5099_conjecture_R3

