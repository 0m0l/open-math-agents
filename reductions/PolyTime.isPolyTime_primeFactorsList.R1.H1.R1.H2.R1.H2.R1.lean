import OMAReductions.R_PolyTime_isPolyTime_primeFactorsList_R1_H1_R1_H2_R1
import Mathlib.Data.Nat.Size

/-!
A collision of squaring on the lower half of the residue interval
gives a proper split even for prime powers. Iterate simultaneous splits
for one round per bit. The product of the list stays fixed, so even
though both children are kept, the list length stays below the input
bit length. Each nonprime entry has at least halved in every round.
-/

namespace OMA.R_PolyTime_isPolyTime_primeFactorsList_R1_H1_R1_H2_R1_H2_R1

open ComplexityTheory

/-- Only a search task on odd composites. No threshold, promise test,
or choice of which collision to return is required. -/
def H1 : Prop :=
  ∃ c : ℕ → ℕ × ℕ, IsPolyTime c ∧
    ∀ n : ℕ, 3 ≤ n → ¬ 2 ∣ n → ¬ n.Prime →
      let (a, b) := c n
      a < b ∧ b ≤ n / 2 ∧ a ^ 2 % n = b ^ 2 % n

/-- One pass of gcd and exact division for arbitrary proposed pairs. -/
def H2 : Prop :=
  ∀ c : ℕ → ℕ × ℕ, IsPolyTime c →
    IsPolyTime (fun xs : List ℕ => xs.flatMap fun x =>
      let d := x.gcd (if 2 ∣ x then 2 else (c x).2 - (c x).1)
      if 2 ≤ d ∧ d < x then [d, x / d] else [x])

/-- Bounded iteration of a list machine, with explicit bounds on the
number and magnitudes of the entries of every intermediate list. -/
def H3 : Prop :=
  ∀ s : List ℕ → List ℕ, IsPolyTime s →
    (∀ n k : ℕ, k ≤ n.size →
      let xs := s^[k] (if 2 ≤ n then [n] else [])
      xs.length ≤ n.size ∧ ∀ x ∈ xs, x ≤ n) →
    IsPolyTime (fun n : ℕ => s^[n.size] (if 2 ≤ n then [n] else []))

/-- Compare a supplied bound against the entries of a computed list. -/
def H4 : Prop :=
  ∀ f : ℕ → List ℕ, IsPolyTime f →
    IsPolyTime (fun p : ℕ × ℕ => (f p.1).any fun x => decide (x ≤ p.2))

section

private lemma collision {n a b : ℕ} (hn : 0 < n) (hab : a < b) (hb : b ≤ n / 2)
    (eq : a ^ 2 % n = b ^ 2 % n) :
    2 ≤ n.gcd (b - a) ∧ n.gcd (b - a) < n := by
  have h := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hab.le 2)).mp
    (show a ^ 2 ≡ b ^ 2 [MOD n] from eq)
  rw [Nat.sq_sub_sq] at h
  have hpos := Nat.gcd_pos_of_pos_left (b - a) hn
  constructor
  · by_contra! hsmall
    have hc : n.Coprime (b - a) := Nat.coprime_iff_gcd_eq_one.mpr (by omega)
    have := Nat.le_of_dvd (by omega : 0 < b + a) (hc.dvd_of_dvd_mul_right h)
    omega
  · have := Nat.le_of_dvd (by omega : 0 < b - a) (Nat.gcd_dvd_right n (b - a))
    omega

private lemma small_list {xs : List ℕ} (hs : ∀ x ∈ xs, 2 ≤ x) :
    2 ^ xs.length ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.prod_cons, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (hs x (by simp)) (ih fun y hy => hs y (by simp [hy]))

private lemma preserve (g : ℕ → List ℕ) (hg : ∀ x, (g x).prod = x)
    (xs : List ℕ) : (xs.flatMap g).prod = xs.prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.prod_append, hg, ih, List.prod_cons]

private lemma find_prime {p : ℕ} (hp : p.Prime) (xs : List ℕ)
    (hs : ∀ x ∈ xs, x.Prime) (hd : p ∣ xs.prod) : p ∈ xs := by
  induction xs with
  | nil => exact absurd (Nat.eq_one_of_dvd_one hd) hp.ne_one
  | cons x xs ih =>
    rw [List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with hx | ht
    · exact List.mem_cons.mpr (.inl (((hs x (by simp)).eq_one_or_self_of_dvd p hx).resolve_left
        hp.ne_one))
    · exact List.mem_cons.mpr (.inr (ih (fun y hy => hs y (by simp [hy])) ht))

end

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_PolyTime_isPolyTime_primeFactorsList_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨c, hc, hit⟩ pass loop test
  let d (x : ℕ) := x.gcd (if 2 ∣ x then 2 else (c x).2 - (c x).1)
  let g (x : ℕ) := if 2 ≤ d x ∧ d x < x then [d x, x / d x] else [x]
  let s (xs : List ℕ) := xs.flatMap g
  let run (n k : ℕ) := s^[k] (if 2 ≤ n then [n] else [])
  have hd (x : ℕ) : d x ∣ x := Nat.gcd_dvd_left _ _
  have prod (x : ℕ) : (g x).prod = x := by
    unfold g
    split
    · simpa using Nat.mul_div_cancel' (hd x)
    · simp
  have split_ok (x : ℕ) (hx : 2 ≤ x) (h : ¬ x.Prime) : 2 ≤ d x ∧ d x < x := by
    have hx3 : 3 ≤ x := by
      have ne : x ≠ 2 := fun e => h (e.symm ▸ Nat.prime_two)
      omega
    by_cases he : 2 ∣ x
    · have : d x = 2 := by simp only [d, if_pos he, Nat.gcd_eq_right_iff_dvd.mpr he]
      omega
    · have hh := hit x hx3 he h
      simp only [d, if_neg he]
      exact collision (by omega) hh.1 hh.2.1 hh.2.2
  have child (x y : ℕ) (hx : 2 ≤ x) (hy : y ∈ g x) :
      2 ≤ y ∧ (y.Prime ∨ (¬ x.Prime ∧ 2 * y ≤ x)) := by
    unfold g at hy
    split at hy
    next hv =>
      have hn : ¬ x.Prime := fun hp => by
        rcases hp.eq_one_or_self_of_dvd _ (hd x) with h | h <;> omega
      have hm := Nat.mul_div_cancel' (hd x)
      have hq : 2 ≤ x / d x := by
        by_contra! h
        have := Nat.mul_le_mul_left (d x) (show x / d x ≤ 1 by omega)
        omega
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact ⟨hv.1, .inr ⟨hn, by rw [Nat.mul_comm]; exact (Nat.mul_le_mul_left _ hq).trans_eq hm⟩⟩
      · exact ⟨hq, .inr ⟨hn, (Nat.mul_le_mul_right _ hv.1).trans_eq hm⟩⟩
    next hv =>
      simp only [List.mem_singleton] at hy
      subst y
      exact ⟨hx, .inl (by_contra fun h => hv (split_ok x hx h))⟩
  have inv (n k : ℕ) (hn : 2 ≤ n) :
      (run n k).prod = n ∧ ∀ x ∈ run n k, 2 ≤ x ∧ (x.Prime ∨ 2 ^ k * x ≤ n) := by
    induction k with
    | zero => simp [run, hn]
    | succ k ih =>
      have he : run n (k+1) = (run n k).flatMap g := Function.iterate_succ_apply' _ _ _
      rw [he, preserve g prod, ih.1]
      refine ⟨rfl, ?_⟩
      intro y hy
      obtain ⟨x, hx, hxy⟩ := List.mem_flatMap.mp hy
      obtain ⟨hx2, hxp⟩ := ih.2 x hx
      obtain ⟨hy2, hys⟩ := child x y hx2 hxy
      refine ⟨hy2, ?_⟩
      rcases hys with hp | ⟨hnp, hle⟩
      · exact .inl hp
      · right
        rw [pow_succ, Nat.mul_assoc]
        exact (Nat.mul_le_mul_left _ hle).trans (hxp.resolve_left hnp)
  have bound (n k : ℕ) : (run n k).length ≤ n.size ∧ ∀ x ∈ run n k, x ≤ n := by
    by_cases hn : 2 ≤ n
    · obtain ⟨he, hs⟩ := inv n k hn
      constructor
      · exact (Nat.lt_size.mpr ((small_list fun x hx => (hs x hx).1).trans_eq he)).le
      · intro x hx
        exact Nat.le_of_dvd (by omega) (he ▸ List.dvd_prod hx : x ∣ n)
    · have he : run n k = [] := by
        unfold run
        rw [if_neg hn]
        exact Function.iterate_fixed (f := s) (x := []) rfl k
      simp [he]
  let f (n : ℕ) := run n n.size
  have hf : IsPolyTime f := loop s (pass c hc) (fun n k _ => bound n k)
  refine ⟨_, test f hf, ?_⟩
  intro n b hn _ _ _
  obtain ⟨he, hs⟩ := inv n n.size (by omega)
  have allp (x : ℕ) (hx : x ∈ f n) : x.Prime := by
    obtain ⟨hx2, hp⟩ := hs x hx
    apply hp.resolve_right
    intro hle
    have hlt : n < 2 ^ n.size := Nat.size_le.mp le_rfl
    have := Nat.mul_le_mul_left (2 ^ n.size) (show 1 ≤ x by omega)
    omega
  simp only [List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, hxb⟩
    have hdv : x ∣ n := by rw [← he]; exact List.dvd_prod hx
    exact (Nat.minFac_le_of_dvd (allp x hx).two_le hdv).trans hxb
  · intro hb
    refine ⟨n.minFac, find_prime (Nat.minFac_prime (by omega)) (f n) allp ?_, hb⟩
    change n.minFac ∣ (run n n.size).prod
    rw [he]
    exact Nat.minFac_dvd _

end OMA.R_PolyTime_isPolyTime_primeFactorsList_R1_H1_R1_H2_R1_H2_R1
