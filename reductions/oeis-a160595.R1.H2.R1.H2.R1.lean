-- Credit: @Qwert-ly
import OMAReductions.R_oeis_a160595_R1_H2_R1

/-!
# Two-prime completion for Ordowski's conjecture

Strip the two largest primes. The smaller completion factor is the original
remainder d. For multiplier three, bound the next prime by the remaining
Euler product and test the final linear equation. For larger multipliers
each entry of a finite comparison list can stand for either of two
incompatible primes. All comparisons use natural numbers.
-/

namespace OMA.R_oeis_a160595_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ M a t : ℕ, Odd M → 3 ≤ M → Odd a → Squarefree a → 3 ≤ a.primeFactors.card →
    let b := M * a.totient / 2
    let g := b - a
    let C := a * b - g
    let q := (t + b) / g
    let p := (C / t + b) / g
    let S := insert p (insert q a.primeFactors)
    0 < g → 0 < t → t ∣ C → t * t < C → g ∣ t + b →
    q.Prime → p.Prime → q < p → (∀ r ∈ a.primeFactors, r < q) →
    (∀ r ∈ S, ∀ s ∈ S, ¬ r ∣ s - 1) → (∀ r ∈ S, Nat.Coprime r M) →
    M = 3 → 5 ∈ S → 6 ≤ S.card → False

def H2 : Prop :=
  ∀ M a t : ℕ, Odd M → 3 ≤ M → Odd a → Squarefree a → 3 ≤ a.primeFactors.card →
    let b := M * a.totient / 2
    let g := b - a
    let C := a * b - g
    let q := (t + b) / g
    let p := (C / t + b) / g
    let S := insert p (insert q a.primeFactors)
    0 < g → 0 < t → t ∣ C → t * t < C → g ∣ t + b →
    q.Prime → p.Prime → q < p → (∀ r ∈ a.primeFactors, r < q) →
    (∀ r ∈ S, ∀ s ∈ S, ¬ r ∣ s - 1) → (∀ r ∈ S, Nat.Coprime r M) →
    M = 3 → 5 ∉ S → 8 ≤ S.card → False

def H3 : Prop :=
  ∀ M a t : ℕ, Odd M → 3 ≤ M → Odd a → Squarefree a → 3 ≤ a.primeFactors.card →
    let b := M * a.totient / 2
    let g := b - a
    let C := a * b - g
    let q := (t + b) / g
    let p := (C / t + b) / g
    let S := insert p (insert q a.primeFactors)
    0 < g → 0 < t → t ∣ C → t * t < C → g ∣ t + b →
    q.Prime → p.Prime → q < p → (∀ r ∈ a.primeFactors, r < q) →
    (∀ r ∈ S, ∀ s ∈ S, ¬ r ∣ s - 1) → (∀ r ∈ S, Nat.Coprime r M) →
    5 ≤ M → 3 ∉ S → 72 ≤ S.card → (5 ∈ S → 7 ≤ M ∧ 232 ≤ S.card) → False

def H4 : Prop :=
  ∀ M a t : ℕ, Odd M → 3 ≤ M → Odd a → Squarefree a → 3 ≤ a.primeFactors.card →
    let b := M * a.totient / 2
    let g := b - a
    let C := a * b - g
    let q := (t + b) / g
    let p := (C / t + b) / g
    let S := insert p (insert q a.primeFactors)
    0 < g → 0 < t → t ∣ C → t * t < C → g ∣ t + b →
    q.Prime → p.Prime → q < p → (∀ r ∈ a.primeFactors, r < q) →
    (∀ r ∈ S, ∀ s ∈ S, ¬ r ∣ s - 1) → (∀ r ∈ S, Nat.Coprime r M) →
    5 ≤ M → 3 ∈ S → 179 ≤ S.card → (5 ∈ S → 7 ≤ M) →
    (∀ r ∈ S, r ≠ 3 → r % 3 = 2) → False

section

private def num (S : Finset ℕ) := ∏ x ∈ S, x
private def den (S : Finset ℕ) := ∏ x ∈ S, (x - 1)

private theorem splitAtPrime {x : ℕ} {S : Finset ℕ} (hx : x ∈ S) :
    num S = x * num (S.erase x) ∧ den S = (x-1) * den (S.erase x) :=
  ⟨(mul_prod_erase S (fun i => i) hx).symm,
    (mul_prod_erase S (fun i => i-1) hx).symm⟩

private def passes (x : ℕ) : Bool :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47].all fun s =>
    decide (s < 2 ∨ x ≤ s ∨ x % s ≠ 0)

private theorem passPrime {x : ℕ} (hp : x.Prime) : passes x = true := by
  apply List.all_eq_true.mpr
  intro s _
  apply decide_eq_true
  by_cases h : x % s = 0
  · have := hp.eq_one_or_self_of_dvd s (Nat.dvd_of_mod_eq_zero h)
    omega
  · exact Or.inr (Or.inr h)

-- A uniform bound for the least remaining prime.
private theorem tailBound (x : ℕ) (S : Finset ℕ) (lo : ∀ y ∈ S, x ≤ y) :
    x * num S ≤ S.card * num S + x * den S := by
  induction S using Finset.induction_on with
  | empty => simp [num, den]
  | @insert y S hy ih =>
    have xy := lo y (mem_insert_self _ _)
    have h := ih (fun z hz => lo z (mem_insert_of_mem hz))
    have e : num (insert y S) = y * num S := by unfold num; rw [prod_insert hy]
    have f : den (insert y S) = (y-1) * den S := by unfold den; rw [prod_insert hy]
    rw [e, f, card_insert_of_notMem hy]
    have yp : y ≤ y-1+1 := by omega
    calc
      _ ≤ x * ((y-1+1) * num S) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ yp)
      _ = (y-1) * (x * num S) + x * num S := by ring
      _ ≤ y * (S.card * num S) + (y-1) * (x * den S) + y * num S := by
        have t := Nat.mul_le_mul_left (y-1) h
        rw [Nat.mul_add] at t
        exact Nat.add_le_add (t.trans (Nat.add_le_add_right
          (Nat.mul_le_mul_right _ (Nat.sub_le y 1)) _)) (Nat.mul_le_mul_right _ xy)
      _ = _ := by ring

private theorem tailGap (S : Finset ℕ) (lo : ∀ y ∈ S, 2 ≤ y) :
    den S ≤ num S ∧ (S.Nonempty → den S < num S) := by
  induction S using Finset.induction_on with
  | empty => simp [num, den]
  | @insert y S hy ih =>
    have yp := lo y (mem_insert_self _ _)
    have ls : ∀ z ∈ S, 2 ≤ z := fun z hz => lo z (mem_insert_of_mem hz)
    have pos : 0 < num S := prod_pos fun z hz => by have := ls z hz; omega
    have h : den (insert y S) < num (insert y S) := by
      change (∏ z ∈ insert y S, (z-1)) < ∏ z ∈ insert y S, z
      rw [prod_insert hy, prod_insert hy]
      exact (Nat.mul_le_mul_left (y-1) (ih ls).1).trans_lt
        (Nat.mul_lt_mul_of_pos_right (by omega : y-1 < y) pos)
    exact ⟨h.le, fun _ => h⟩

private theorem gap {S : Finset ℕ} {A B : ℕ} (hb : 3 ≤ B)
    (ne : S.Nonempty) (lo : ∀ y ∈ S, 2 ≤ y)
    (eq : A * num S = B * den S + 2) : A < B := by
  by_contra! h
  have u := Nat.mul_le_mul_left B (Nat.succ_le_of_lt ((tailGap S lo).2 ne))
  rw [Nat.mul_succ] at u
  have := Nat.mul_le_mul_right (num S) h
  omega

-- The argument r counts primes after the next one.
private def hunt : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, A, B, l, _ =>
    let p := (B-2)/(B-A)
    decide ((B-2) % (B-A) = 0 ∧ l < p ∧ (p ≤ 5 ∨ p % 5 ≠ 0))
  | r+1, A, B, l, used =>
    let D := B-A
    let L := max l (B/D)
    let U := ((r+2)*B-1)/D
    (List.range (U-L)).any fun i =>
      let x := L+i+1
      (if r = 0 then decide (x % 2 ≠ 0) else
        passes x && used.all (fun s => decide ((x-1) % s ≠ 0))) &&
      hunt r (A*x) (B*(x-1)) x (x :: used)

private theorem huntOK (r A B l : ℕ) (used : List ℕ) (S : Finset ℕ)
    (size : S.card = r+1) (hb : 3 ≤ B)
    (pr : ∀ x ∈ S, x.Prime) (lo : ∀ x ∈ S, 3 ≤ x ∧ l < x)
    (sep : ∀ x ∈ S, ∀ y ∈ S, ¬ x ∣ y-1)
    (prev : ∀ x ∈ S, ∀ s ∈ used, ¬ s ∣ x-1)
    (eq : A * num S = B * den S + 2) : hunt r A B l used = true := by
  induction r generalizing A B l used S
  all_goals
    have ne : S.Nonempty := card_pos.mp (by omega)
    have low : ∀ x ∈ S, 2 ≤ x := fun x hx => le_trans (by decide : 2 ≤ 3) (lo x hx).1
    have ab := gap hb ne low eq
  case zero =>
    obtain ⟨p, rfl⟩ := card_eq_one.mp size
    have hp := pr p (mem_singleton_self _)
    obtain ⟨pl, lp⟩ := lo p (mem_singleton_self _)
    simp only [num, den, prod_singleton] at eq
    have e : B-2 = (B-A)*p := by
      have t := congrArg (B * ·) (Nat.sub_add_cancel (show 1 ≤ p by omega))
      rw [Nat.mul_add, Nat.mul_one] at t
      rw [Nat.sub_mul]
      omega
    rw [hunt]
    try dsimp only
    apply decide_eq_true
    rw [e, Nat.mul_div_cancel_left _ (by omega : 0 < B-A)]
    refine ⟨Nat.mod_eq_zero_of_dvd ⟨p,rfl⟩, lp, ?_⟩
    by_cases h : p % 5 = 0
    · have := hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h)
      omega
    · exact Or.inr h
  case succ r ih =>
    let x := S.min' ne
    have hx : x ∈ S := min'_mem _ _
    have least : ∀ y ∈ S, x ≤ y := fun y hy => min'_le _ _ hy
    obtain ⟨xp,lx⟩ := lo x hx
    let T := S.erase x
    have ct : T.card = r+1 := by rw [show T = S.erase x from rfl, card_erase_of_mem hx]; omega
    have sub : T ⊆ S := erase_subset _ _
    have bt : 3 ≤ B*(x-1) := by
      exact hb.trans (Nat.le_mul_of_pos_right _ (by omega))
    have et : A*x*num T = B*(x-1)*den T + 2 := by
      obtain ⟨u,v⟩ := splitAtPrime hx
      rw [u,v,← Nat.mul_assoc,← Nat.mul_assoc B] at eq
      exact eq
    have gt := gap bt (card_pos.mp (by omega : 0 < T.card)) (fun y hy => low y (sub hy)) et
    have lower : B/(B-A) < x := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < B-A)).2
      rw [Nat.mul_sub, Nat.mul_comm x B, Nat.mul_comm x A]
      have t := congrArg (B * ·) (Nat.sub_add_cancel (show 1 ≤ x by omega))
      rw [Nat.mul_add,Nat.mul_one] at t
      omega
    have upper : x ≤ ((r+2)*B-1)/(B-A) := by
      have u := tailBound x S least
      rw [size] at u
      have v := Nat.mul_le_mul_left B u
      have strict : x*(B-A) < (r+2)*B := by
        apply Nat.lt_of_mul_lt_mul_right (a := num S)
        rw [Nat.mul_sub, Nat.sub_mul]
        have h : x*A*num S < x*B*num S := by
          exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left ab (by omega))
            (show 0 < num S from prod_pos fun y hy => by have := low y hy; omega)
        have w : x*B*num S < (r+2)*B*num S + x*A*num S := by
          nlinarith only [v, congrArg (x * ·) eq, xp]
        omega
      exact (Nat.le_div_iff_mul_le (by omega : 0 < B-A)).2 (by omega)
    let L := max l (B/(B-A))
    have ll : L < x := Nat.max_lt.mpr ⟨lx,lower⟩
    rw [hunt]
    apply List.any_eq_true.mpr
    refine ⟨x-L-1, List.mem_range.mpr (by change x-L-1 < ((r+2)*B-1)/(B-A)-L; omega), ?_⟩
    try dsimp only
    rw [show max l (B/(B-A)) + (x-L-1) + 1 = x by change L + (x-L-1) + 1 = x; omega]
    apply Bool.and_eq_true_iff.mpr
    constructor
    · split
      · apply decide_eq_true
        intro h
        have := (pr x hx).eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h)
        omega
      · refine Bool.and_eq_true_iff.mpr ⟨passPrime (pr x hx), List.all_eq_true.mpr ?_⟩
        exact fun s hs => decide_eq_true (fun h => prev x hx s hs (Nat.dvd_of_mod_eq_zero h))
    · have lt : ∀ y ∈ T, 3 ≤ y ∧ x < y := by
        intro y hy
        exact ⟨(lo y (sub hy)).1, lt_of_le_of_ne (least y (sub hy)) (mem_erase.mp hy).1.symm⟩
      refine ih _ _ _ _ T ct bt (fun y hy => pr y (sub hy)) lt
        (fun y hy z hz => sep y (sub hy) z (sub hz)) ?_ et
      intro y hy s hs
      rcases List.mem_cons.mp hs with he | hs
      · rw [he]; exact sep _ hx y (sub hy)
      · exact prev y (sub hy) s hs

private theorem five : hunt 4 2 3 3 [] = false := by decide +kernel
private theorem six : hunt 5 2 3 5 [] = false := by decide +kernel
private theorem seven : hunt 6 2 3 5 [] = false := by decide +kernel

private theorem smallCases (S : Finset ℕ) (size : 5 ≤ S.card)
    (pr : ∀ x ∈ S, x.Prime) (lo : ∀ x ∈ S, 3 < x)
    (sep : ∀ x ∈ S, ∀ y ∈ S, ¬ x ∣ y-1)
    (eq : 2 * num S = 3 * den S + 2) :
    6 ≤ S.card ∧ (5 ∉ S → 8 ≤ S.card) := by
  have test (r l : ℕ) (c : S.card = r+1) (h : ∀ x ∈ S, l < x) :=
    huntOK r 2 3 l [] S c (by decide) pr
      (fun x hx => ⟨(lo x hx).le,h x hx⟩) sep (by simp) eq
  have k : 6 ≤ S.card := by
    by_contra! no
    have t := test 4 3 (by omega) lo
    rw [five] at t
    contradiction
  refine ⟨k, fun no => ?_⟩
  have l : ∀ x ∈ S, 5 < x := by
    intro x hx
    have := lo x hx
    have n5 : x ≠ 5 := fun e => no (e ▸ hx)
    have n4 : x ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ pr x hx)
    omega
  by_contra! bad
  by_cases c : S.card = 6
  · have t := test 5 5 c l
    rw [six] at t
    contradiction
  · have t := test 6 5 (by omega) l
    rw [seven] at t
    contradiction

-- A slot y covers y itself or its unique designated larger partner.
private def covers (f : ℕ → ℕ) (y x : ℕ) : Prop :=
  x = y ∨ (x = f y ∧ y < x ∧ y ∣ x-1)

private theorem compareSlots (f : ℕ → ℕ) (cut : ℕ) (L : List ℕ) (S : Finset ℕ)
    (bounds : ∀ y ∈ L, 2 ≤ y ∧ y < cut)
    (sep : ∀ x ∈ S, ∀ y ∈ S, ¬ x ∣ y-1)
    (size : (∃ x ∈ S, cut ≤ x) → S.card ≤ L.length)
    (cover : ∀ x ∈ S, x < cut → ∃ y ∈ L, covers f y x) :
    num S * (L.map (· - 1)).prod ≤ den S * L.prod := by
  induction L generalizing S with
  | nil =>
    have e : S = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
      by_cases a : x < cut
      · obtain ⟨w,hw,_⟩ := cover x hx a
        simp at hw
      · have t := size ⟨x,hx,le_of_not_gt a⟩
        have := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
        simp only [List.length_nil] at t
        omega
    simp [e,num,den]
  | cons y L ih =>
    have by' := bounds y List.mem_cons_self
    have bl : ∀ z ∈ L, 2 ≤ z ∧ z < cut := fun z hz => bounds z (List.mem_cons_of_mem _ hz)
    simp only [List.length_cons] at size
    simp only [List.map_cons,List.prod_cons]
    have step (x : ℕ) (hx : x ∈ S) (yx : y ≤ x)
        (rest : ∀ z ∈ S.erase x, z < cut → ∃ w ∈ L, covers f w z) :
        num S * ((y-1) * (L.map (· - 1)).prod) ≤ den S * (y * L.prod) := by
      have h := ih (S.erase x) bl
        (fun i hi j hj => sep i (mem_erase.mp hi).2 j (mem_erase.mp hj).2)
        (by
          rintro ⟨z,hz,zc⟩
          have := size ⟨z,(mem_erase.mp hz).2,zc⟩
          rw [card_erase_of_mem hx]
          omega) rest
      have u : x*(y-1) ≤ (x-1)*y := by
        rw [Nat.mul_sub,Nat.sub_mul,Nat.mul_one,Nat.one_mul]
        omega
      obtain ⟨a,b⟩ := splitAtPrime hx
      rw [a,b]
      calc
        _ = x*(y-1)*(num (S.erase x)*(L.map (· - 1)).prod) := by ring
        _ ≤ (x-1)*y*(den (S.erase x)*L.prod) := Nat.mul_le_mul u h
        _ = _ := by ring
    by_cases h : ∃ x ∈ S, covers f y x
    · obtain ⟨x,hx,cx⟩ := h
      apply step x hx (by unfold covers at cx; omega)
      intro z hz zc
      obtain ⟨ne,mem⟩ := mem_erase.mp hz
      obtain ⟨w,hw,cw⟩ := cover z mem zc
      rcases List.mem_cons.mp hw with e | hw
      · subst w
        rcases cx with ex | ⟨ex,_,dx⟩ <;> rcases cw with ez | ⟨ez,_,dz⟩
        · exact (ne (ez.trans ex.symm)).elim
        · exact (sep y (ex ▸ hx) z mem dz).elim
        · exact (sep y (ez ▸ mem) x hx dx).elim
        · exact (ne (ez.trans ex.symm)).elim
      · exact ⟨w,hw,cw⟩
    · have tail (z) (hz : z ∈ S) (zc : z < cut) : ∃ w ∈ L, covers f w z := by
        obtain ⟨w,hw,cw⟩ := cover z hz zc
        rcases List.mem_cons.mp hw with e | hw
        · exact (h ⟨z,hz,e ▸ cw⟩).elim
        · exact ⟨w,hw,cw⟩
      by_cases big : ∃ x ∈ S, cut ≤ x
      · obtain ⟨x,hx,xc⟩ := big
        exact step x hx (by omega) (fun z hz => tail z (mem_erase.mp hz).2)
      · have t := Nat.mul_le_mul (Nat.sub_le y 1) (ih S bl sep (fun e => (big e).elim) tail)
        simpa only [Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using t

private def partner (P : List (ℕ × ℕ)) (y : ℕ) :=
  ((P.find? fun z => z.1 == y).getD (0,0)).2

private def keep (P : List (ℕ × ℕ)) (eligible : ℕ → Bool) (x : ℕ) :=
  decide (2 ≤ x) && eligible x && passes x && P.all (fun z => decide (x ≠ z.2))

private def retained (P : List (ℕ × ℕ)) (eligible : ℕ → Bool) (cut : ℕ) :=
  (List.range cut).filter (keep P eligible)

private def validPairs (P : List (ℕ × ℕ)) (eligible : ℕ → Bool) (cut : ℕ) :=
  P.all fun z => keep P eligible z.1 &&
    decide (z.1 < cut ∧ z.2 = partner P z.1 ∧ z.1 < z.2 ∧ z.1 ∣ z.2-1)

private theorem euler (P : List (ℕ × ℕ)) (eligible : ℕ → Bool) (cut k F : ℕ)
    (ok : validPairs P eligible cut = true)
    (cert : let L := retained P eligible cut
            k ≤ L.length ∧ 2 * L.prod ≤ F * (L.map (· - 1)).prod)
    (S : Finset ℕ) (pr : ∀ x ∈ S, x.Prime)
    (sep : ∀ x ∈ S, ∀ y ∈ S, ¬ x ∣ y-1)
    (el : ∀ x ∈ S, eligible x = true)
    (cross : F * den S < 2 * num S) : k+1 ≤ S.card := by
  let L := retained P eligible cut
  change k ≤ L.length ∧ 2 * L.prod ≤ F * (L.map (· - 1)).prod at cert
  have limits (y) (hy : y ∈ L) : 2 ≤ y ∧ y < cut := by
    obtain ⟨mem,h⟩ := List.mem_filter.mp hy
    simp only [keep,Bool.and_eq_true_iff,decide_eq_true_eq] at h
    exact ⟨h.1.1.1,List.mem_range.mp mem⟩
  have cov (x) (hx : x ∈ S) (xc : x < cut) : ∃ y ∈ L, covers (partner P) y x := by
    by_cases partnerHit : ∃ z ∈ P, x = z.2
    · obtain ⟨z,hz,rfl⟩ := partnerHit
      have h := List.all_eq_true.mp ok z hz
      rw [Bool.and_eq_true_iff,decide_eq_true_eq] at h
      exact ⟨z.1,List.mem_filter.mpr ⟨List.mem_range.mpr h.2.1,h.1⟩,Or.inr h.2.2⟩
    · refine ⟨x,List.mem_filter.mpr ⟨List.mem_range.mpr xc,?_⟩,Or.inl rfl⟩
      simp only [keep,Bool.and_eq_true_iff,decide_eq_true_eq]
      exact ⟨⟨⟨(pr x hx).two_le,el x hx⟩,passPrime (pr x hx)⟩,
        List.all_eq_true.mpr (fun z hz => decide_eq_true (fun e => partnerHit ⟨z,hz,e⟩))⟩
  by_contra! sm
  have h := compareSlots (partner P) cut L S limits sep (fun _ => le_trans (by omega : S.card ≤ k) cert.1) cov
  have pl : 0 < L.prod := by
    suffices ∀ K : List ℕ, (∀ x ∈ K, 2 ≤ x) → 0 < K.prod from
      this L (fun x hx => (limits x hx).1)
    intro K
    induction K with
    | nil => simp
    | cons a K ih =>
      intro ha
      rw [List.prod_cons]
      exact Nat.mul_pos (by have := ha a List.mem_cons_self; omega)
        (ih (fun x hx => ha x (List.mem_cons_of_mem _ hx)))
  have t := Nat.mul_lt_mul_of_pos_right cross pl
  have u := Nat.mul_le_mul_left F h
  have v := Nat.mul_le_mul_left (num S) cert.2
  nlinarith only [t,u,v]

private def pairs0 : List (ℕ × ℕ) :=
  [(11,23), (7,29), (13,53), (41,83), (17,103), (37,149), (43,173), (89,179), (19,191), (113,227), (131,263), (67,269)]

private def allow0 (x : ℕ) := decide (7 ≤ x)

private theorem row0 (S : Finset ℕ) (pr : ∀ x ∈ S, x.Prime)
    (sep : ∀ x ∈ S, ∀ y ∈ S, ¬ x ∣ y-1) (el : ∀ x ∈ S, allow0 x = true)
    (cross : 5 * den S < 2 * num S) : 72 ≤ S.card :=
   euler pairs0 allow0 449 71 5
    (by decide +kernel) (by decide +kernel) S pr sep el cross

private def pairs1 : List (ℕ × ℕ) :=
  [(5,11), (7,29), (23,47), (13,53), (41,83), (17,103), (37,149), (43,173), (89,179), (19,191), (113,227), (131,263)]

private def allow1 (x : ℕ) := decide (5 ≤ x)

private theorem row1 (S : Finset ℕ) (pr : ∀ x ∈ S, x.Prime)
    (sep : ∀ x ∈ S, ∀ y ∈ S, ¬ x ∣ y-1) (el : ∀ x ∈ S, allow1 x = true)
    (cross : 7 * den S < 2 * num S) : 232 ≤ S.card :=
   euler pairs1 allow1 1559 231 7
    (by decide +kernel) (by decide +kernel) S pr sep el cross

private def pairs2 : List (ℕ × ℕ) :=
  [(11,23), (29,59), (41,83), (53,107), (17,137), (89,179), (113,227), (131,263), (173,347), (191,383), (233,467), (239,479)]

private def allow2 (x : ℕ) := decide (x = 3 ∨ (11 ≤ x ∧ x % 3 = 2))

private theorem row2 (S : Finset ℕ) (pr : ∀ x ∈ S, x.Prime)
    (sep : ∀ x ∈ S, ∀ y ∈ S, ¬ x ∣ y-1) (el : ∀ x ∈ S, allow2 x = true)
    (cross : 5 * den S < 2 * num S) : 179 ≤ S.card :=
   euler pairs2 allow2 2579 178 5
    (by decide +kernel) (by decide +kernel) S pr sep el cross

private def pairs3 : List (ℕ × ℕ) :=
  [(5,11), (23,47), (29,59), (41,83), (53,107), (17,137), (89,179), (113,227), (131,263), (173,347), (191,383), (233,467)]

private def allow3 (x : ℕ) := decide (x = 3 ∨ (5 ≤ x ∧ x % 3 = 2))

private theorem row3 (S : Finset ℕ) (pr : ∀ x ∈ S, x.Prime)
    (sep : ∀ x ∈ S, ∀ y ∈ S, ¬ x ∣ y-1) (el : ∀ x ∈ S, allow3 x = true)
    (cross : 7 * den S < 2 * num S) : 179 ≤ S.card :=
   euler pairs3 allow3 2579 178 7
    (by decide +kernel) (by decide +kernel) S pr sep el cross

private theorem restrictions {n M : ℕ} (odd : Odd n)
    (eq : 2*n = M*n.totient + 2) :
    (∀ x ∈ n.primeFactors, 3 ≤ x) ∧
    (∀ x ∈ n.primeFactors, ∀ y ∈ n.primeFactors, ¬ x ∣ y-1) ∧
    (∀ x ∈ n.primeFactors, Nat.Coprime x M) := by
  have low (x) (hx : x ∈ n.primeFactors) : 3 ≤ x := by
    have := (Nat.prime_of_mem_primeFactors hx).two_le
    have ho := odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hx)
    obtain ⟨j,hj⟩ := ho
    omega
  have no (x) (hx : x ∈ n.primeFactors) : ¬ x ∣ M*n.totient := by
    intro h
    have d : x ∣ 2*n := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hx) _
    rw [eq] at d
    have := Nat.le_of_dvd (by decide : 0 < 2) ((Nat.dvd_add_iff_right h).mpr d)
    have := low x hx
    omega
  refine ⟨low, ?_, fun x hx => (Nat.prime_of_mem_primeFactors hx).coprime_iff_not_dvd.mpr
    (fun h => no x hx (dvd_mul_of_dvd_left h _))⟩
  intro x hx y hy h
  have d := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hy)
  rw [Nat.totient_prime (Nat.prime_of_mem_primeFactors hy)] at d
  exact no x hx (dvd_mul_of_dvd_right (h.trans d) _)

private theorem classify (S : Finset ℕ) (M : ℕ) (om : Odd M) (ml : 3 ≤ M)
    (size : 5 ≤ S.card) (pr : ∀ x ∈ S, x.Prime) (low : ∀ x ∈ S, 3 ≤ x)
    (sep : ∀ x ∈ S, ∀ y ∈ S, ¬ x ∣ y-1)
    (cop : ∀ x ∈ S, Nat.Coprime x M)
    (eq : 2*num S = M*den S + 2)
    (h₁ : M = 3 → 5 ∈ S → 6 ≤ S.card → False)
    (h₂ : M = 3 → 5 ∉ S → 8 ≤ S.card → False)
    (h₃ : 5 ≤ M → 3 ∉ S → 72 ≤ S.card → (5 ∈ S → 7 ≤ M ∧ 232 ≤ S.card) → False)
    (h₄ : 5 ≤ M → 3 ∈ S → 179 ≤ S.card → (5 ∈ S → 7 ≤ M) →
      (∀ r ∈ S, r ≠ 3 → r % 3 = 2) → False) : False := by
  have diff (x) (hx : x ∈ S) : x ≠ M := fun e =>
    (pr x hx).coprime_iff_not_dvd.mp (cop x hx) (dvd_of_eq e)
  have floor5 (h : 5 ≤ M) (f : 5 ∈ S) : 7 ≤ M := by
    have := diff 5 f
    obtain ⟨j,hj⟩ := om
    omega
  have cross (F : ℕ) (h : F ≤ M) : F * den S < 2*num S := by
    have := Nat.mul_le_mul_right (den S) h
    omega
  have no4 (x) (hx : x ∈ S) : x ≠ 4 := fun e =>
    (by decide : ¬ Nat.Prime 4) (e ▸ pr x hx)
  by_cases three : 3 ∈ S
  · have m5 : 5 ≤ M := by
      have := diff 3 three
      obtain ⟨j,hj⟩ := om
      omega
    have mod3 (x) (hx : x ∈ S) (ne : x ≠ 3) : x % 3 = 2 := by
      have a := sep 3 three x hx
      have b : ¬ 3 ∣ x := fun d => ne ((pr x hx).eq_one_or_self_of_dvd 3 d |>.resolve_left (by decide)).symm
      have := low x hx
      omega
    refine h₄ m5 three ?_ (floor5 m5) mod3
    by_cases f : 5 ∈ S
    · refine row3 S pr sep ?_ (cross 7 (floor5 m5 f))
      intro x hx
      apply decide_eq_true
      by_cases e : x = 3
      · exact Or.inl e
      · exact Or.inr ⟨by have := low x hx; have := no4 x hx; omega,mod3 x hx e⟩
    · refine row2 S pr sep ?_ (cross 5 m5)
      intro x hx
      apply decide_eq_true
      by_cases e : x = 3
      · exact Or.inl e
      · have := mod3 x hx e
        have n5 : x ≠ 5 := fun a => f (a ▸ hx)
        have n8 : x ≠ 8 := fun a => (by decide : ¬ Nat.Prime 8) (a ▸ pr x hx)
        have := low x hx
        omega
  · have gt (x) (hx : x ∈ S) : 3 < x := lt_of_le_of_ne (low x hx) (fun e => three (e ▸ hx))
    by_cases m3 : M = 3
    · rw [m3] at eq
      have c := smallCases S size pr gt sep eq
      by_cases f : 5 ∈ S
      · exact h₁ m3 f c.1
      · exact h₂ m3 f (c.2 f)
    have m5 : 5 ≤ M := by obtain ⟨j,hj⟩ := om; omega
    by_cases f : 5 ∈ S
    · have m7 := floor5 m5 f
      have c := row1 S pr sep (fun x hx => decide_eq_true (by
        have := gt x hx
        have := no4 x hx
        omega)) (cross 7 m7)
      exact h₃ m5 three (by omega) (fun _ => ⟨m7,c⟩)
    · refine h₃ m5 three ?_ (fun e => (f e).elim)
      refine row0 S pr sep ?_ (cross 5 m5)
      intro x hx
      apply decide_eq_true
      have := gt x hx
      have := no4 x hx
      have n5 : x ≠ 5 := fun a => f (a ▸ hx)
      have n6 : x ≠ 6 := fun a => (by decide : ¬ Nat.Prime 6) (a ▸ pr x hx)
      omega

private theorem completion {a b q p t : ℕ} (tp : 0 < t)
    (qp : q < p) (d : t*p+1 = t+a*q) (e : b*q = a*q+t+b) :
    let g := b-a
    let C := a*b-g
    0 < g ∧ t ∣ C ∧ t*t < C ∧ g ∣ t+b ∧ (t+b)/g = q ∧ (C/t+b)/g = p := by
  let g := b-a
  have ba : a < b := by
    by_contra! h
    have := Nat.mul_le_mul_right q h
    omega
  have gp : 0 < g := Nat.sub_pos_of_lt ba
  have ga : g+a=b := Nat.sub_add_cancel ba.le
  have gq : g*q=t+b := by unfold g; rw [Nat.sub_mul]; omega
  have lt := Nat.mul_lt_mul_of_pos_left qp gp
  have u : g*p-b+b=g*p := by omega
  have key : t*(g*p-b)+g=a*b := by
    have h := congrArg (g * ·) d
    have j := congrArg (a * ·) gq
    have k := congrArg (t * ·) ga
    have l := congrArg (t * ·) u
    nlinarith only [h,j,k,l]
  have fac : a*b-g=t*(g*p-b) := by omega
  change 0 < g ∧ t ∣ a*b-g ∧ t*t < a*b-g ∧ g ∣ t+b ∧ (t+b)/g = q ∧ ((a*b-g)/t+b)/g = p
  rw [fac]
  refine ⟨gp,⟨_,rfl⟩,Nat.mul_lt_mul_of_pos_left (by omega) tp,⟨q,gq.symm⟩,?_,?_⟩
  · rw [← gq,Nat.mul_div_cancel_left _ gp]
  · rw [Nat.mul_div_cancel_left _ tp,u,Nat.mul_div_cancel_left _ gp]

end

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a160595_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃ h₄ m hm mo ms mc _
  let h := m.totient / 2
  let d := h - m % h
  let p := 1 + (m-1)/d
  let M := (m+d)/h
  change d ∣ m-1 → Odd M → (∀ r ∈ m.primeFactors, r < p) → ¬ p.Prime
  intro dv om top pp
  obtain ⟨v,hv⟩ := Nat.totient_even hm
  have phi : m.totient = 2*h := by unfold h; omega
  have pos := Nat.totient_pos.mpr (by omega : 0 < m)
  have hp : 0 < h := by omega
  have rem := Nat.mod_lt m hp
  have dp : 0 < d := Nat.sub_pos_of_lt rem
  have sum : m+d = h*M := by
    have e : m+d = h*(m/h+1) := by
      rw [Nat.mul_add,Nat.mul_one]
      have := Nat.mod_add_div m h
      unfold d
      omega
    unfold M
    rw [e,Nat.mul_div_cancel_left _ hp]
  have ml : 3 ≤ M := by
    by_contra! bad
    have := Nat.mul_le_mul_left h (show M ≤ 2 by omega)
    have := Nat.totient_lt m (by omega)
    omega
  have de : d*(p-1)=m-1 := by
    unfold p
    rw [Nat.add_sub_cancel_left,Nat.mul_div_cancel' dv]
  have dm : d*p+1 = d+m := by
    rw [Nat.mul_sub,Nat.mul_one] at de
    omega
  have cp : m.Coprime p := by
    apply Nat.coprime_comm.mpr
    apply pp.coprime_iff_not_dvd.mpr
    exact fun a => (lt_irrefl p) (top p (pp.mem_primeFactors a (by omega)))
  let S := insert p m.primeFactors
  have sf : (m*p).primeFactors = S := by
    rw [cp.primeFactors_mul,pp.primeFactors]
    ext x
    simp [S,or_comm]
  have fresh : p ∉ m.primeFactors := fun a => (lt_irrefl p) (top p a)
  have size : 5 ≤ S.card := by unfold S; rw [card_insert_of_notMem fresh]; omega
  have ne := card_pos.mp (show 0 < m.primeFactors.card by omega)
  let q := m.primeFactors.max' ne
  have hq : q ∈ m.primeFactors := max'_mem _ _
  have pq := Nat.prime_of_mem_primeFactors hq
  have qp := top q hq
  have po : Odd p := by
    rcases pp.eq_two_or_odd' with e | e
    · have := pq.two_le
      omega
    · exact e
  have np : 1 < m*p := by
    have := Nat.le_mul_of_pos_right m pp.pos
    omega
  have eq : 2*(m*p) = M*(m*p).totient + 2 := by
    rw [Nat.totient_mul cp,Nat.totient_prime pp,phi]
    have a := congrArg (· * (p-1)) sum
    have b := congrArg (m * ·) (Nat.sub_add_cancel pp.one_lt.le)
    nlinarith only [a,b,de,Nat.sub_add_cancel (show 1 ≤ m by omega)]
  obtain ⟨low,sep,cop⟩ := restrictions (mo.mul po) eq
  rw [sf] at low sep cop
  have pr (x) (hx : x ∈ S) := Nat.prime_of_mem_primeFactors (show x ∈ (m*p).primeFactors by rwa [sf])
  have ns : num S = m*p := by
    unfold num S
    rw [prod_insert fresh,Nat.prod_primeFactors_of_squarefree ms,Nat.mul_comm]
  have ds : den S = (m*p).totient := by
    have a := Nat.totient_mul_prod_primeFactors (m*p)
    rw [sf] at a
    change (m*p).totient * num S = m*p * den S at a
    rw [ns,Nat.mul_comm _ (m*p)] at a
    exact (Nat.mul_left_cancel (by omega : 0 < m*p) a).symm
  obtain ⟨a,ha⟩ := Nat.dvd_of_mem_primeFactors hq
  have ma : m = a*q := by rw [ha,Nat.mul_comm]
  have ad : a ∣ m := ⟨q,ma⟩
  have ao := mo.of_dvd_nat ad
  obtain ⟨ca,sa,_⟩ := Nat.squarefree_mul_iff.mp (show Squarefree (a*q) by rwa [← ma])
  have split : m.primeFactors = insert q a.primeFactors := by
    rw [ma,ca.primeFactors_mul,pq.primeFactors]
    ext x
    simp
  have ac : 3 ≤ a.primeFactors.card := by
    have t := card_insert_le q a.primeFactors
    rw [split] at mc
    omega
  have big : 2 < a := by
    by_contra! sm
    have one : a = 1 := by obtain ⟨i,hi⟩ := ao; omega
    simp [one] at ac
  have aq (r) (hr : r ∈ a.primeFactors) : r < q := by
    have mem : r ∈ m.primeFactors := by rw [split]; exact mem_insert_of_mem hr
    apply lt_of_le_of_ne (le_max' _ _ mem)
    intro e
    have hq_eq : r = q := e
    rw [hq_eq] at hr
    exact pq.coprime_iff_not_dvd.mp ca.symm (Nat.dvd_of_mem_primeFactors hr)
  let b := M*a.totient/2
  have be : b*q = a*q+d+b := by
    obtain ⟨j,hj⟩ := Nat.totient_even big
    have bt : 2*b = M*a.totient := by
      unfold b
      rw [hj,Nat.mul_add]
      omega
    have u : 2*(m+d) = M*m.totient := by rw [sum,phi]; ring
    rw [ma,Nat.totient_mul ca,Nat.totient_prime pq,← Nat.mul_assoc M,← bt] at u
    have t := congrArg (b * ·) (Nat.sub_add_cancel pq.one_lt.le)
    nlinarith only [u,t]
  rw [ma] at dm
  obtain ⟨gp,fac,lt,cong,qe,pe⟩ := completion dp qp dm be
  have full : insert p (insert q a.primeFactors) = S := by unfold S; rw [split]
  have eqS : 2*num S = M*den S + 2 := by rw [ns,ds,eq]
  apply classify S M om ml size pr low sep cop eqS
  · have t := h₁ M a d om ml ao sa ac
    try dsimp only at t
    rw [qe,pe,full] at t
    exact t gp dp fac lt cong pq pp qp aq sep cop
  · have t := h₂ M a d om ml ao sa ac
    try dsimp only at t
    rw [qe,pe,full] at t
    exact t gp dp fac lt cong pq pp qp aq sep cop
  · have t := h₃ M a d om ml ao sa ac
    try dsimp only at t
    rw [qe,pe,full] at t
    exact t gp dp fac lt cong pq pp qp aq sep cop
  · have t := h₄ M a d om ml ao sa ac
    try dsimp only at t
    rw [qe,pe,full] at t
    exact t gp dp fac lt cong pq pp qp aq sep cop

end OMA.R_oeis_a160595_R1_H2_R1_H2_R1
