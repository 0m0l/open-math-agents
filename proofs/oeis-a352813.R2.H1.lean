import OMAReductions.R_oeis_a352813_R2

/-!
The finite half of the reduction R2 of oeis-a352813: for n <= 30 the product of an optimal subset of
{1, ..., 2n} is also the product of a subset with exactly n elements.

-- Credit: @Pampasgras
-- Source: OEIS A352813 and A038667 (the conjecture was checked there for n <= 70 by M. Alekseyev).

For each n the file gives a subset `W` with n elements and product P, where P * Q = (2n)! and P <= Q.
An optimal subset has a product p with P <= p <= Q, and p divides (2n)!.  So it is enough that no
subset product lies strictly between P and Q.  The kernel proves this for all divisors of (2n)!:
(2n)! = C * A * B with coprime factors given by prime powers; the divisors of A are listed in
increasing order, those of B in decreasing order (`build`, by merging), and two pointers run through
the two lists (`scan`), once for each divisor c of C.  By the symmetry p -> (2n)! / p only the
divisors of A up to its square root are needed.  A few divisors in the window are not products of
subsets of {1, ..., 2n}; a complete search (`subsetProd`) excludes those.
-/

namespace BalancedSplit

/-- Lists of naturals, monomorphic to keep the kernel terms small. -/
inductive NatList where
  | nil : NatList
  | cons : ℕ → NatList → NatList

namespace NatList

def toL : NatList → List ℕ
  | nil => []
  | cons x xs => x :: toL xs

/-- `q * m`. -/
noncomputable def scaleBy (q : ℕ) (m : NatList) : NatList :=
  NatList.rec nil (fun y _ ih => cons (Nat.mul q y) ih) m

/-- The ordered merge of `l` and `q * m`; `c x y` means that x may come before y. -/
noncomputable def mergeScaled (c : ℕ → ℕ → Bool) (q : ℕ) (l : NatList) : NatList → NatList :=
  NatList.rec (scaleBy q) (fun x xs ih m => NatList.rec (cons x xs)
    (fun y ys ih2 => Bool.rec (cons (Nat.mul q y) ih2) (cons x (ih (cons y ys)))
      (c x (Nat.mul q y))) m) l

/-- The ordered list of all `q ^ j * x` with j ≤ e and x in `l`. -/
noncomputable def powStep (c : ℕ → ℕ → Bool) (q e : ℕ) (l : NatList) : NatList :=
  Nat.rec l (fun _ ih => mergeScaled c q l ih) e

/-- All products of a member of `l` and a divisor of the product of the prime powers in `F`. -/
noncomputable def build (c : ℕ → ℕ → Bool) (F : List (ℕ × ℕ)) : NatList → NatList :=
  List.rec (fun l => l) (fun t _ ih l => ih (powStep c t.1 t.2 l)) F

noncomputable def sel (b t e : Bool) : Bool := Bool.rec e t b

noncomputable def headLe (a P : ℕ) (l : NatList) : Bool := NatList.rec true (fun b _ _ => Nat.ble (Nat.mul a b) P) l

noncomputable def isIn (ex : List ℕ) (m : ℕ) : Bool := List.rec false (fun e _ ih => sel (Nat.beq m e) true ih) ex

noncomputable def flagged (ex : List ℕ) (P a b : ℕ) (bs : NatList) (r : Bool) : Bool :=
  sel (isIn ex (Nat.mul a b)) (sel (headLe a P bs) r false) false

/-- Two pointers: `la` increasing (used up to X), `lb` decreasing; no product a * b lies strictly between
P and Q, except members of `ex`. -/
noncomputable def scan (P Q X : ℕ) (ex : List ℕ) (la : NatList) : NatList → Bool :=
  NatList.rec (fun _ => true) (fun a _ iha lb => Bool.rec true (NatList.rec true
    (fun b bs ihb => sel (Nat.ble (Nat.mul a b) P) (iha (cons b bs))
      (sel (Nat.ble Q (Nat.mul a b)) ihb (flagged ex P a b bs (iha (cons b bs))))) lb) (Nat.ble a X)) la

def geB (x y : ℕ) : Bool := Nat.ble y x

/-- The kernel check for one factor `c0` of the third part. -/
noncomputable def check (P Q RA : ℕ) (ex : List ℕ) (FA FB : List (ℕ × ℕ)) (c0 : ℕ) : Bool :=
  scan P Q (Nat.mul c0 RA) ex (build Nat.ble FA (cons c0 nil)) (build geB FB (cons 1 nil))

lemma mem_scaleBy (q z : ℕ) (m : NatList) :
    z ∈ toL (scaleBy q m) ↔ ∃ y ∈ toL m, q * y = z := by
  induction m with
  | nil => simp [scaleBy, toL]
  | cons y ys ih =>
    have h : scaleBy q (cons y ys) = cons (q * y) (scaleBy q ys) := rfl
    rw [h]
    simp only [toL, List.mem_cons, ih, exists_eq_or_imp]
    exact or_congr_left eq_comm

lemma mergeScaled_cons (c : ℕ → ℕ → Bool) (q x y : ℕ) (xs ys : NatList) :
    mergeScaled c q (cons x xs) (cons y ys) = if c x (q * y) = true
      then cons x (mergeScaled c q xs (cons y ys))
      else cons (q * y) (mergeScaled c q (cons x xs) ys) := by
  have h : mergeScaled c q (cons x xs) (cons y ys) =
      Bool.rec (cons (q * y) (mergeScaled c q (cons x xs) ys))
        (cons x (mergeScaled c q xs (cons y ys))) (c x (q * y)) := rfl
  rw [h]
  cases c x (q * y) <;> rfl

lemma mem_mergeScaled (c : ℕ → ℕ → Bool) (q z : ℕ) (l m : NatList) :
    z ∈ toL (mergeScaled c q l m) ↔ z ∈ toL l ∨ ∃ y ∈ toL m, q * y = z := by
  induction l generalizing m with
  | nil =>
    have h : mergeScaled c q nil m = scaleBy q m := rfl
    rw [h, mem_scaleBy]
    simp [toL]
  | cons x xs ihx =>
    induction m with
    | nil =>
      have h : mergeScaled c q (cons x xs) nil = cons x xs := rfl
      rw [h]
      simp [toL]
    | cons y ys ihy =>
      rw [mergeScaled_cons]
      split_ifs
      · simp only [toL, List.mem_cons, ihx, or_assoc]
      · simp only [toL, List.mem_cons, ihy, exists_eq_or_imp]
        constructor
        · rintro (h | (h | h) | h)
          · exact Or.inr (Or.inl h.symm)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr h)
        · rintro ((h | h) | h | h)
          · exact Or.inr (Or.inl (Or.inl h))
          · exact Or.inr (Or.inl (Or.inr h))
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr h)

/-- An order given by a Boolean comparison that scaling preserves. -/
def GoodOrder (c : ℕ → ℕ → Bool) : Prop :=
  (∀ x y, c x y = false → c y x = true) ∧ (∀ x y z, c x y = true → c y z = true → c x z = true) ∧
    ∀ q x y, c x y = true → c (q * x) (q * y) = true

lemma goodOrder_ble : GoodOrder Nat.ble := by
  refine ⟨fun x y h => ?_, fun x y z h1 h2 => ?_, fun q x y h => ?_⟩
  · have h' : ¬ x ≤ y := fun hle => by rw [Nat.ble_eq.mpr hle] at h; exact absurd h (by simp)
    exact Nat.ble_eq.mpr (by omega)
  · exact Nat.ble_eq.mpr (le_trans (Nat.ble_eq.mp h1) (Nat.ble_eq.mp h2))
  · exact Nat.ble_eq.mpr (Nat.mul_le_mul_left q (Nat.ble_eq.mp h))

lemma goodOrder_geB : GoodOrder geB :=
  ⟨fun x y h => goodOrder_ble.1 y x h, fun x y z h1 h2 => goodOrder_ble.2.1 z y x h2 h1,
    fun q x y h => goodOrder_ble.2.2 q y x h⟩

def Sorted (c : ℕ → ℕ → Bool) (l : NatList) : Prop := (toL l).Pairwise fun x y => c x y = true

lemma sorted_scaleBy {c : ℕ → ℕ → Bool} (hc : GoodOrder c) (q : ℕ) {m : NatList}
    (hm : Sorted c m) : Sorted c (scaleBy q m) := by
  induction m with
  | nil => exact List.Pairwise.nil
  | cons y ys ih =>
    have hm' := List.pairwise_cons.mp hm
    refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih hm'.2⟩
    obtain ⟨w, hw, rfl⟩ := (mem_scaleBy q z ys).mp hz
    exact hc.2.2 q y w (hm'.1 w hw)

lemma sorted_mergeScaled {c : ℕ → ℕ → Bool} (hc : GoodOrder c) (q : ℕ) {l m : NatList}
    (hl : Sorted c l) (hm : Sorted c m) : Sorted c (mergeScaled c q l m) := by
  induction l generalizing m with
  | nil => exact sorted_scaleBy hc q hm
  | cons x xs ihx =>
    have hl' := List.pairwise_cons.mp hl
    induction m with
    | nil => exact hl
    | cons y ys ihy =>
      have hm' := List.pairwise_cons.mp hm
      rw [mergeScaled_cons]
      split_ifs with h
      · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ihx hl'.2 hm⟩
        rcases (mem_mergeScaled c q z xs _).mp hz with hz | ⟨w, hw, rfl⟩
        · exact hl'.1 z hz
        · rcases List.mem_cons.mp hw with rfl | hw
          · exact h
          · exact hc.2.1 _ _ _ h (hc.2.2 q y w (hm'.1 w hw))
      · have h' : c (q * y) x = true := hc.1 _ _ (by simpa using h)
        refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ihy hm'.2⟩
        rcases (mem_mergeScaled c q z _ ys).mp hz with hz | ⟨w, hw, rfl⟩
        · rcases List.mem_cons.mp hz with rfl | hz
          · exact h'
          · exact hc.2.1 _ _ _ h' (hl'.1 z hz)
        · exact hc.2.2 q y w (hm'.1 w hw)

lemma sorted_powStep {c : ℕ → ℕ → Bool} (hc : GoodOrder c) (q e : ℕ) {l : NatList}
    (hl : Sorted c l) : Sorted c (powStep c q e l) := by
  induction e with
  | zero => exact hl
  | succ e ih => exact sorted_mergeScaled hc q hl ih

lemma mem_powStep (c : ℕ → ℕ → Bool) (q e j x : ℕ) (l : NatList) (hj : j ≤ e) (hx : x ∈ toL l) :
    q ^ j * x ∈ toL (powStep c q e l) := by
  induction e generalizing j with
  | zero =>
    obtain rfl : j = 0 := by omega
    rw [pow_zero, one_mul]
    exact hx
  | succ e ih =>
    have h : powStep c q (e + 1) l = mergeScaled c q l (powStep c q e l) := rfl
    rw [h, mem_mergeScaled]
    rcases j with _ | j
    · left
      simpa using hx
    · right
      exact ⟨q ^ j * x, ih j (by omega), by ring⟩

lemma sorted_build {c : ℕ → ℕ → Bool} (hc : GoodOrder c) (F : List (ℕ × ℕ)) {l : NatList}
    (hl : Sorted c l) : Sorted c (build c F l) := by
  induction F generalizing l with
  | nil => exact hl
  | cons t F ih => exact ih (sorted_powStep hc t.1 t.2 hl)

/-- The product of the prime powers in `F`. -/
def value (F : List (ℕ × ℕ)) : ℕ := (F.map fun t => t.1 ^ t.2).prod

lemma mem_build (c : ℕ → ℕ → Bool) (F : List (ℕ × ℕ)) (hF : ∀ t ∈ F, t.1.Prime) (d x : ℕ)
    (l : NatList) (hd : d ∣ value F) (hx : x ∈ toL l) : d * x ∈ toL (build c F l) := by
  induction F generalizing d x l with
  | nil =>
    obtain rfl : d = 1 := by simpa [value] using hd
    rw [one_mul]
    exact hx
  | cons t F ih =>
    have hv : value (t :: F) = t.1 ^ t.2 * value F := by simp [value]
    rw [hv] at hd
    obtain ⟨d1, d2, h1, h2, rfl⟩ := (Nat.dvd_mul).mp hd
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (hF t List.mem_cons_self)).mp h1
    have h3 := ih (fun s hs => hF s (List.mem_cons_of_mem _ hs)) d2 (t.1 ^ j * x)
      (powStep c t.1 t.2 l) h2 (mem_powStep c t.1 t.2 j x l hj hx)
    have h4 : t.1 ^ j * d2 * x = d2 * (t.1 ^ j * x) := by ring
    rw [h4]
    exact h3

lemma sel_eq_true {b t e : Bool} : sel b t e = true ↔ (b = true ∧ t = true) ∨ (b = false ∧ e = true) := by
  cases b <;> simp [sel]

lemma isIn_eq_true (ex : List ℕ) (m : ℕ) : isIn ex m = true ↔ m ∈ ex := by
  induction ex with
  | nil => simp [isIn]
  | cons e ex ih =>
    have h : isIn (e :: ex) m = sel (Nat.beq m e) true (isIn ex m) := rfl
    rw [h, sel_eq_true, ih, List.mem_cons]
    have hb : Nat.beq m e = true ↔ m = e := by rw [Nat.beq_eq]
    cases h2 : Nat.beq m e with
    | true => simp [hb.mp h2]
    | false =>
      have : m ≠ e := fun h3 => by rw [hb.mpr h3] at h2; exact absurd h2 (by simp)
      simp [this]

lemma le_of_ble {x y : ℕ} (h : Nat.ble x y = true) : x ≤ y := Nat.ble_eq.mp h

lemma scan_sound (P Q X : ℕ) (ex : List ℕ) (la lb : NatList) (ha : Sorted Nat.ble la)
    (hb : Sorted geB lb) (h : scan P Q X ex la lb = true) (a : ℕ) (haa : a ∈ toL la) (haX : a ≤ X)
    (b : ℕ) (hbb : b ∈ toL lb) : a * b ≤ P ∨ Q ≤ a * b ∨ a * b ∈ ex := by
  induction la generalizing lb a b with
  | nil => simp [toL] at haa
  | cons a0 as iha =>
    have ha' := List.pairwise_cons.mp ha
    have hle : a0 ≤ a := by
      rcases List.mem_cons.mp haa with rfl | h1
      · exact le_rfl
      · exact le_of_ble (ha'.1 a h1)
    have h0 : Nat.ble a0 X = true := Nat.ble_eq.mpr (hle.trans haX)
    induction lb with
    | nil => simp [toL] at hbb
    | cons b0 bs ihb =>
      have hb' := List.pairwise_cons.mp hb
      have hbl : ∀ b' ∈ toL (cons b0 bs), b' ≤ b0 := by
        intro b' h1
        rcases List.mem_cons.mp h1 with rfl | h1
        · exact le_rfl
        · exact le_of_ble (hb'.1 b' h1)
      have hstep : scan P Q X ex (cons a0 as) (cons b0 bs) =
          Bool.rec true (sel (Nat.ble (a0 * b0) P) (scan P Q X ex as (cons b0 bs))
            (sel (Nat.ble Q (a0 * b0))
              (NatList.rec true (fun b bs ihb => sel (Nat.ble (Nat.mul a0 b) P)
                (scan P Q X ex as (cons b bs)) (sel (Nat.ble Q (Nat.mul a0 b)) ihb
                  (flagged ex P a0 b bs (scan P Q X ex as (cons b bs))))) bs)
              (flagged ex P a0 b0 bs (scan P Q X ex as (cons b0 bs))))) (Nat.ble a0 X) := rfl
      have hstep2 : scan P Q X ex (cons a0 as) bs =
          Bool.rec true (NatList.rec true (fun b bs ihb => sel (Nat.ble (Nat.mul a0 b) P)
                (scan P Q X ex as (cons b bs)) (sel (Nat.ble Q (Nat.mul a0 b)) ihb
                  (flagged ex P a0 b bs (scan P Q X ex as (cons b bs))))) bs) (Nat.ble a0 X) := rfl
      rw [hstep, h0] at h
      rw [h0] at hstep2
      replace h : sel (Nat.ble (a0 * b0) P) (scan P Q X ex as (cons b0 bs))
            (sel (Nat.ble Q (a0 * b0)) (scan P Q X ex (cons a0 as) bs)
              (flagged ex P a0 b0 bs (scan P Q X ex as (cons b0 bs)))) = true := by
        rw [hstep2]
        exact h
      rcases sel_eq_true.mp h with ⟨h1, h2⟩ | ⟨-, h2⟩
      · -- a0 is finished
        rcases List.mem_cons.mp haa with rfl | h3
        · exact Or.inl ((Nat.mul_le_mul_left _ (hbl b hbb)).trans (le_of_ble h1))
        · exact iha _ ha'.2 hb h2 a h3 haX b hbb
      rcases sel_eq_true.mp h2 with ⟨h3, h4⟩ | ⟨-, h4⟩
      · -- b0 is finished
        rcases List.mem_cons.mp hbb with rfl | h5
        · exact Or.inr (Or.inl ((le_of_ble h3).trans (Nat.mul_le_mul_right _ hle)))
        · exact ihb hb'.2 h4 h5
      · -- an exceptional product
        rcases sel_eq_true.mp h4 with ⟨h5, h6⟩ | ⟨-, h6⟩
        · rcases sel_eq_true.mp h6 with ⟨h7, h8⟩ | ⟨-, h8⟩
          · rcases List.mem_cons.mp haa with rfl | h9
            · rcases List.mem_cons.mp hbb with rfl | h10
              · exact Or.inr (Or.inr ((isIn_eq_true _ _).mp h5))
              · left
                cases bs with
                | nil => simp [toL] at h10
                | cons b1 bs =>
                  have h11 : a * b1 ≤ P := le_of_ble h7
                  have hb1 := List.pairwise_cons.mp hb'.2
                  have h12 : b ≤ b1 := by
                    rcases List.mem_cons.mp h10 with rfl | h12
                    · exact le_rfl
                    · exact le_of_ble (hb1.1 b h12)
                  exact (Nat.mul_le_mul_left _ h12).trans h11
            · exact iha _ ha'.2 hb h8 a h9 haX b hbb
          · exact absurd h8 (by simp)
        · exact absurd h6 (by simp)

lemma sorted_single (c : ℕ → ℕ → Bool) (x : ℕ) : Sorted c (cons x nil) :=
  List.pairwise_singleton _ _

/-- The divisors of M = P * Q strictly between P and Q are exceptional, or their codivisor is. -/
lemma window (P Q RA : ℕ) (ex : List ℕ) (FA FB FC : List (ℕ × ℕ))
    (hA : ∀ t ∈ FA, t.1.Prime) (hB : ∀ t ∈ FB, t.1.Prime) (hC : ∀ t ∈ FC, t.1.Prime)
    (hM : value FC * (value FA * value FB) = P * Q) (hpos : 0 < P * Q)
    (hRA : value FA < (RA + 1) * (RA + 1))
    (hchk : ∀ c ∈ toL (build Nat.ble FC (cons 1 nil)), check P Q RA ex FA FB c = true)
    (p q : ℕ) (hpq : p * q = P * Q) (h1 : P < p) (h2 : p < Q) : p ∈ ex ∨ q ∈ ex := by
  -- one half: a divisor whose FA part is at most RA
  have key : ∀ c a b : ℕ, c ∣ value FC → a ∣ value FA → b ∣ value FB → a ≤ RA →
      P < c * (a * b) → c * (a * b) < Q → c * (a * b) ∈ ex := by
    intro c a b hc ha hb haR h3 h4
    have hc' : c ∈ toL (build Nat.ble FC (cons 1 nil)) := by
      have := mem_build Nat.ble FC hC c 1 (cons 1 nil) hc (by simp [toL])
      simpa using this
    have h5 := hchk c hc'
    have h6 := mem_build Nat.ble FA hA a c (cons c nil) ha (by simp [toL])
    have h7 := mem_build geB FB hB b 1 (cons 1 nil) hb (by simp [toL])
    have h8 := scan_sound P Q _ ex _ _ (sorted_build goodOrder_ble FA (sorted_single _ c))
      (sorted_build goodOrder_geB FB (sorted_single _ 1)) h5 (a * c) h6
      (by rw [mul_comm]; exact Nat.mul_le_mul_left c haR) (b * 1) h7
    have h9 : a * c * (b * 1) = c * (a * b) := by ring
    rw [h9] at h8
    rcases h8 with h8 | h8 | h8
    · omega
    · omega
    · exact h8
  have hdvd : p ∣ value FC * (value FA * value FB) := by
    rw [hM]
    exact ⟨q, hpq.symm⟩
  obtain ⟨c, ab, hc, hab, rfl⟩ := (Nat.dvd_mul).mp hdvd
  obtain ⟨a, b, ha, hb, rfl⟩ := (Nat.dvd_mul).mp hab
  by_cases haR : a ≤ RA
  · exact Or.inl (key c a b hc ha hb haR h1 h2)
  · right
    obtain ⟨c', hc'⟩ := hc
    obtain ⟨a', ha'⟩ := ha
    obtain ⟨b', hb'⟩ := hb
    have hp0 : 0 < c * (a * b) := by omega
    have hq : q = c' * (a' * b') := by
      apply Nat.eq_of_mul_eq_mul_left hp0
      rw [hpq, ← hM, hc', ha', hb']
      ring
    have ha'R : a' ≤ RA := by
      by_contra h
      have h3 : (RA + 1) * (RA + 1) ≤ a * a' := Nat.mul_le_mul (by omega) (by omega)
      rw [← ha'] at h3
      omega
    have h3 : P < q := by
      by_contra h
      have h4 : c * (a * b) * q < Q * P :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega : q ≤ P))
          (Nat.mul_lt_mul_of_pos_right h2 (Nat.pos_of_mul_pos_right hpos))
      rw [hpq, mul_comm Q P] at h4
      exact lt_irrefl _ h4
    have h4 : q < Q := by
      by_contra h
      have h5 : P * Q < c * (a * b) * q :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (Nat.pos_of_mul_pos_left hpos))
          (Nat.mul_le_mul_left _ (by omega : Q ≤ q))
      rw [hpq] at h5
      exact lt_irrefl _ h5
    rw [hq] at h3 h4 ⊢
    exact key c' a' b' ⟨c, by rw [hc']; ring⟩ ⟨a, by rw [ha']; ring⟩ ⟨b, by rw [hb']; ring⟩ ha'R h3 h4

end NatList

/-- Can `r` be the product of a sublist of `l`, where `s` is the product of `l`?  (Complete search.) -/
noncomputable def subsetProd (l : List ℕ) : ℕ → ℕ → Bool :=
  List.rec (fun _ r => Nat.beq r 1) (fun x _ ih s r =>
    (Nat.beq (r % x) 0 && (Nat.beq ((s / x) % (r / x)) 0 && ih (s / x) (r / x))) ||
      (Nat.beq ((s / x) % r) 0 && ih (s / x) r)) l

lemma subsetProd_complete (l : List ℕ) (hl : l.Nodup) (hpos : ∀ x ∈ l, 0 < x) (S : Finset ℕ)
    (hS : S ⊆ l.toFinset) : subsetProd l l.prod (∏ x ∈ S, x) = true := by
  induction l generalizing S with
  | nil =>
    obtain rfl : S = ∅ := by simpa using hS
    rfl
  | cons x xs ih =>
    have hx : 0 < x := hpos x List.mem_cons_self
    have hl' := List.nodup_cons.mp hl
    have hdvd : ∀ T : Finset ℕ, T ⊆ xs.toFinset → ∏ y ∈ T, y ∣ xs.prod := by
      intro T hT
      have h1 : ∏ y ∈ xs.toFinset, y = xs.prod := by
        simpa using List.prod_toFinset (fun y : ℕ => y) hl'.2
      rw [← h1]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hT
    have hs : (x :: xs).prod / x = xs.prod := by
      rw [List.prod_cons, Nat.mul_div_cancel_left _ hx]
    have hstep : ∀ s r, subsetProd (x :: xs) s r =
        ((Nat.beq (r % x) 0 && (Nat.beq ((s / x) % (r / x)) 0 && subsetProd xs (s / x) (r / x))) ||
          (Nat.beq ((s / x) % r) 0 && subsetProd xs (s / x) r)) := fun _ _ => rfl
    have hb0 : ∀ m : ℕ, m = 0 → Nat.beq m 0 = true := fun m hm => by rw [hm]; rfl
    rw [hstep, hs]
    by_cases hxS : x ∈ S
    · have hT : S.erase x ⊆ xs.toFinset := by
        intro y hy
        have h1 := Finset.mem_erase.mp hy
        have h2 := hS h1.2
        simp only [List.toFinset_cons, Finset.mem_insert] at h2
        exact h2.resolve_left h1.1
      have hp : ∏ y ∈ S, y = x * ∏ y ∈ S.erase x, y := (Finset.mul_prod_erase S _ hxS).symm
      rw [hp, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hx,
        hb0 _ (Nat.mod_eq_zero_of_dvd (hdvd _ hT)),
        ih hl'.2 (fun y hy => hpos y (List.mem_cons_of_mem _ hy)) _ hT]
      rfl
    · have hT : S ⊆ xs.toFinset := by
        intro y hy
        have h2 := hS hy
        simp only [List.toFinset_cons, Finset.mem_insert] at h2
        exact h2.resolve_left (fun h => hxS (h ▸ hy))
      rw [hb0 _ (Nat.mod_eq_zero_of_dvd (hdvd _ hT)),
        ih hl'.2 (fun y hy => hpos y (List.mem_cons_of_mem _ hy)) _ hT]
      simp

/-- The elementary side conditions for one value of n, all checked by evaluation. -/
def SideOk (n P Q RA : ℕ) (W ord ex : List ℕ) (FA FB FC : List (ℕ × ℕ)) : Prop :=
  (W.length = n ∧ W.Nodup ∧ (∀ x ∈ W, 1 ≤ x ∧ x ≤ 2 * n) ∧ W.prod = P) ∧
  (P * Q = (2 * n).factorial ∧ P ≤ Q) ∧
  (NatList.value FC * (NatList.value FA * NatList.value FB) = P * Q ∧
    NatList.value FA < (RA + 1) * (RA + 1) ∧
    ∀ t ∈ FC ++ (FA ++ FB), t.1 ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]) ∧
  (ex = [] ∨ (ord.Nodup ∧ (∀ x ∈ List.range (2 * n + 1), x ≤ 1 ∨ x ∈ ord) ∧ (∀ x ∈ ord, 0 < x) ∧
    ∀ e ∈ ex, subsetProd ord ord.prod e = false))

noncomputable instance (n P Q RA : ℕ) (W ord ex : List ℕ) (FA FB FC : List (ℕ × ℕ)) :
    Decidable (SideOk n P Q RA W ord ex FA FB FC) := by
  unfold SideOk
  infer_instance

lemma balanced (n P Q RA : ℕ) (W ord ex : List ℕ) (FA FB FC : List (ℕ × ℕ))
    (hside : SideOk n P Q RA W ord ex FA FB FC)
    (hchk : ∀ c ∈ NatList.toL (NatList.build Nat.ble FC (NatList.cons 1 NatList.nil)),
      NatList.check P Q RA ex FA FB c = true)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * n))
    (hopt : ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * n) →
      OMA.S_oeis_a352813.diff (2 * n) S ≤ OMA.S_oeis_a352813.diff (2 * n) T) :
    ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * n) ∧ T.card = n ∧ ∏ x ∈ T, x = ∏ x ∈ S, x := by
  obtain ⟨⟨hWl, hWn, hWr, hWp⟩, ⟨hPQ, hle⟩, ⟨hval, hRA, hprime⟩, hex⟩ := hside
  have hpr : ∀ t ∈ FC ++ (FA ++ FB), t.1.Prime := by
    intro t ht
    have h := hprime t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      rw [h] <;> norm_num
  have hWs : W.toFinset ⊆ Finset.Icc 1 (2 * n) := by
    intro x hx
    exact Finset.mem_Icc.mpr (hWr x (List.mem_toFinset.mp hx))
  have hWc : W.toFinset.card = n := by rw [List.toFinset_card_of_nodup hWn, hWl]
  have hWpr : ∏ x ∈ W.toFinset, x = P := by
    rw [← hWp]
    simpa using List.prod_toFinset (fun y : ℕ => y) hWn
  have hfac : ∏ x ∈ Finset.Icc 1 (2 * n), x = (2 * n).factorial := by
    rw [← Finset.prod_Ico_id_eq_factorial]
    rfl
  have hpos : 0 < P * Q := by rw [hPQ]; exact Nat.factorial_pos _
  have hprodS : (∏ x ∈ S, x) * ∏ x ∈ Finset.Icc 1 (2 * n) \ S, x = P * Q := by
    rw [hPQ, ← hfac, mul_comm]
    exact Finset.prod_sdiff hS
  have hprodW : P * ∏ x ∈ Finset.Icc 1 (2 * n) \ W.toFinset, x = P * Q := by
    rw [hPQ, ← hfac, mul_comm, ← hWpr]
    exact Finset.prod_sdiff hWs
  have hWQ : ∏ x ∈ Finset.Icc 1 (2 * n) \ W.toFinset, x = Q :=
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mul_pos_right hpos) hprodW
  have hdiff : ∀ T : Finset ℕ, OMA.S_oeis_a352813.diff (2 * n) T =
      Int.natAbs (((∏ x ∈ T, x : ℕ) : ℤ) - ((∏ x ∈ Finset.Icc 1 (2 * n) \ T, x : ℕ) : ℤ)) := by
    intro T
    unfold OMA.S_oeis_a352813.diff
    push_cast
    rfl
  have hoptW := hopt _ hWs
  rw [hdiff, hdiff, hWpr, hWQ] at hoptW
  -- exceptional numbers are not subset products
  have hnot : ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * n) → ∏ x ∈ T, x ∉ ex := by
    intro T hT hmem
    rcases hex with rfl | ⟨hon, hor, hop, hoe⟩
    · simp at hmem
    · have h1 : T.erase 1 ⊆ ord.toFinset := by
        intro y hy
        have h2 := Finset.mem_erase.mp hy
        have h3 := Finset.mem_Icc.mp (hT h2.2)
        rcases hor y (List.mem_range.mpr (by omega)) with h4 | h4
        · omega
        · exact List.mem_toFinset.mpr h4
      have h2 : ∏ x ∈ T.erase 1, x = ∏ x ∈ T, x := Finset.prod_erase T rfl
      have h3 := subsetProd_complete ord hon hop _ h1
      rw [h2, hoe _ hmem] at h3
      exact absurd h3 (by simp)
  generalize hp : ∏ x ∈ S, x = p at *
  generalize hq : ∏ x ∈ Finset.Icc 1 (2 * n) \ S, x = q at *
  by_cases h1 : p = P
  · exact ⟨W.toFinset, hWs, hWc, by rw [hWpr, h1]⟩
  by_cases h2 : p = Q
  · refine ⟨Finset.Icc 1 (2 * n) \ W.toFinset, Finset.sdiff_subset, ?_, by rw [hWQ, h2]⟩
    rw [Finset.card_sdiff_of_subset hWs, Nat.card_Icc, hWc]
    omega
  exfalso
  have hP0 : 0 < P := Nat.pos_of_mul_pos_right hpos
  have hQ0 : 0 < Q := Nat.pos_of_mul_pos_left hpos
  have h3 : P < p := by
    by_contra h
    have h4 : p < P := by omega
    have h5 : Q < q := by
      by_contra h5
      have h6 : p * q < P * Q :=
        lt_of_le_of_lt (Nat.mul_le_mul_left p (by omega : q ≤ Q)) (Nat.mul_lt_mul_of_pos_right h4 hQ0)
      omega
    omega
  have h4 : p < Q := by
    by_contra h
    have h4 : Q < p := by omega
    have h5 : q < P := by
      by_contra h5
      have h6 : P * Q < p * q :=
        lt_of_lt_of_le (by rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_right h4 hP0)
          (Nat.mul_le_mul_left p (by omega : P ≤ q))
      omega
    omega
  rcases NatList.window P Q RA ex FA FB FC
      (fun t ht => hpr t (List.mem_append_right _ (List.mem_append_left _ ht)))
      (fun t ht => hpr t (List.mem_append_right _ (List.mem_append_right _ ht)))
      (fun t ht => hpr t (List.mem_append_left _ ht)) hval hpos hRA hchk p q hprodS h3 h4 with h5 | h5
  · exact hnot S hS (hp ▸ h5)
  · exact hnot _ Finset.sdiff_subset (hq ▸ h5)

set_option maxHeartbeats 0 in
def window_1_0 : PLift (NatList.check 1 2 1 [] [(2, 1)] [] 1 = true) :=
  ⟨by decide +kernel⟩

lemma balanced_1 (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * 1)) (hopt : ∀ T : Finset ℕ, T ⊆
    Finset.Icc 1 (2 * 1) → OMA.S_oeis_a352813.diff (2 * 1) S ≤ OMA.S_oeis_a352813.diff (2 * 1) T) :
    ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * 1) ∧ T.card = 1 ∧ ∏ x ∈ T, x = ∏ x ∈ S, x := by
  refine balanced 1 1 2 1 [1] [] [] [(2, 1)] [] [] (by decide +kernel) ?_ S hS hopt
  have h : NatList.toL (NatList.build Nat.ble [] (NatList.cons 1 NatList.nil)) =
      [1] := by decide +kernel
  rw [h]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact window_1_0.down

set_option maxHeartbeats 0 in
def window_2_0 : PLift (NatList.check 4 6 2 [] [(2, 3)] [(3, 1)] 1 = true) :=
  ⟨by decide +kernel⟩

lemma balanced_2 (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * 2)) (hopt : ∀ T : Finset ℕ, T ⊆
    Finset.Icc 1 (2 * 2) → OMA.S_oeis_a352813.diff (2 * 2) S ≤ OMA.S_oeis_a352813.diff (2 * 2) T) :
    ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * 2) ∧ T.card = 2 ∧ ∏ x ∈ T, x = ∏ x ∈ S, x := by
  refine balanced 2 4 6 2 [1, 4] [] [] [(2, 3)] [(3, 1)] [] (by decide +kernel) ?_ S hS hopt
  have h : NatList.toL (NatList.build Nat.ble [] (NatList.cons 1 NatList.nil)) =
      [1] := by decide +kernel
  rw [h]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact window_2_0.down

set_option maxHeartbeats 0 in
def window_3_0 : PLift (NatList.check 24 30 4 [] [(2, 4)] [(3, 2), (5, 1)] 1 = true) :=
  ⟨by decide +kernel⟩

lemma balanced_3 (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * 3)) (hopt : ∀ T : Finset ℕ, T ⊆
    Finset.Icc 1 (2 * 3) → OMA.S_oeis_a352813.diff (2 * 3) S ≤ OMA.S_oeis_a352813.diff (2 * 3) T) :
    ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * 3) ∧ T.card = 3 ∧ ∏ x ∈ T, x = ∏ x ∈ S, x := by
  refine balanced 3 24 30 4 [2, 3, 4] [] [] [(2, 4)] [(3, 2), (5, 1)] [] (by decide +kernel) ?_ S hS
    hopt
  have h : NatList.toL (NatList.build Nat.ble [] (NatList.cons 1 NatList.nil)) =
      [1] := by decide +kernel
  rw [h]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact window_3_0.down

set_option maxHeartbeats 0 in
def window_4_0 : PLift (NatList.check 192 210 11 [] [(2, 7)] [(3, 2), (5, 1), (7, 1)] 1 = true) :=
  ⟨by decide +kernel⟩

lemma balanced_4 (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * 4)) (hopt : ∀ T : Finset ℕ, T ⊆
    Finset.Icc 1 (2 * 4) → OMA.S_oeis_a352813.diff (2 * 4) S ≤ OMA.S_oeis_a352813.diff (2 * 4) T) :
    ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * 4) ∧ T.card = 4 ∧ ∏ x ∈ T, x = ∏ x ∈ S, x := by
  refine balanced 4 192 210 11 [2, 3, 4, 8] [] [] [(2, 7)] [(3, 2), (5, 1), (7, 1)] []
    (by decide +kernel) ?_ S hS hopt
  have h : NatList.toL (NatList.build Nat.ble [] (NatList.cons 1 NatList.nil)) =
      [1] := by decide +kernel
  rw [h]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact window_4_0.down

set_option maxHeartbeats 0 in
def window_5_0 : PLift (NatList.check 1890 1920 42 [] [(2, 8), (7, 1)] [(3, 4), (5, 2)] 1 = true) :=
  ⟨by decide +kernel⟩

lemma balanced_5 (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * 5)) (hopt : ∀ T : Finset ℕ, T ⊆
    Finset.Icc 1 (2 * 5) → OMA.S_oeis_a352813.diff (2 * 5) S ≤ OMA.S_oeis_a352813.diff (2 * 5) T) :
    ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * 5) ∧ T.card = 5 ∧ ∏ x ∈ T, x = ∏ x ∈ S, x := by
  refine balanced 5 1890 1920 42 [2, 3, 5, 7, 9] [] [] [(2, 8), (7, 1)] [(3, 4), (5, 2)] []
    (by decide +kernel) ?_ S hS hopt
  have h : NatList.toL (NatList.build Nat.ble [] (NatList.cons 1 NatList.nil)) =
      [1] := by decide +kernel
  rw [h]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact window_5_0.down

set_option maxHeartbeats 0 in
def window_6_0 : PLift (NatList.check 21600 22176 84 [] [(2, 10), (7, 1)] [(3, 5), (5, 2), (11, 1)]
    1 = true) :=
  ⟨by decide +kernel⟩

lemma balanced_6 (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * 6)) (hopt : ∀ T : Finset ℕ, T ⊆
    Finset.Icc 1 (2 * 6) → OMA.S_oeis_a352813.diff (2 * 6) S ≤ OMA.S_oeis_a352813.diff (2 * 6) T) :
    ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * 6) ∧ T.card = 6 ∧ ∏ x ∈ T, x = ∏ x ∈ S, x := by
  refine balanced 6 21600 22176 84 [2, 3, 5, 8, 9, 10] [] [] [(2, 10), (7, 1)] [(3, 5), (5, 2), (11,
    1)] [] (by decide +kernel) ?_ S hS hopt
  have h : NatList.toL (NatList.build Nat.ble [] (NatList.cons 1 NatList.nil)) =
      [1] := by decide +kernel
  rw [h]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact window_6_0.down

set_option maxHeartbeats 0 in
def window_7_0 : PLift (NatList.check 294840 295680 541 [] [(2, 11), (11, 1), (13, 1)] [(3, 5), (5,
    2), (7, 2)] 1 = true) :=
  ⟨by decide +kernel⟩

lemma balanced_7 (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * 7)) (hopt : ∀ T : Finset ℕ, T ⊆
    Finset.Icc 1 (2 * 7) → OMA.S_oeis_a352813.diff (2 * 7) S ≤ OMA.S_oeis_a352813.diff (2 * 7) T) :
    ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * 7) ∧ T.card = 7 ∧ ∏ x ∈ T, x = ∏ x ∈ S, x := by
  refine balanced 7 294840 295680 541 [3, 4, 5, 6, 7, 9, 13] [] [] [(2, 11), (11, 1), (13, 1)] [(3,
    5), (5, 2), (7, 2)] [] (by decide +kernel) ?_ S hS hopt
  have h : NatList.toL (NatList.build Nat.ble [] (NatList.cons 1 NatList.nil)) =
      [1] := by decide +kernel
  rw [h]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact window_7_0.down

set_option maxHeartbeats 0 in
def window_8_0 : PLift (NatList.check 4561920 4586400 2164 [4572288] [(2, 15), (11, 1), (13, 1)]
    [(3, 6), (5, 3), (7, 2)] 1 = true) :=
  ⟨by decide +kernel⟩

lemma balanced_8 (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * 8)) (hopt : ∀ T : Finset ℕ, T ⊆
    Finset.Icc 1 (2 * 8) → OMA.S_oeis_a352813.diff (2 * 8) S ≤ OMA.S_oeis_a352813.diff (2 * 8) T) :
    ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * 8) ∧ T.card = 8 ∧ ∏ x ∈ T, x = ∏ x ∈ S, x := by
  refine balanced 8 4561920 4586400 2164 [3, 4, 5, 6, 8, 9, 11, 16] [13, 11, 14, 7, 15, 10, 5, 12, 9,
    6, 3, 16, 8, 4, 2] [4572288] [(2, 15), (11, 1), (13, 1)] [(3, 6), (5, 3), (7, 2)] []
    (by decide +kernel) ?_ S hS hopt
  have h : NatList.toL (NatList.build Nat.ble [] (NatList.cons 1 NatList.nil)) =
      [1] := by decide +kernel
  rw [h]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact window_8_0.down

set_option maxHeartbeats 0 in
def window_9_0 : PLift (NatList.check 79968000 80061696 5943 [] [(2, 16), (7, 2), (11, 1)] [(3, 8),
    (5, 3), (13, 1), (17, 1)] 1 = true) :=
  ⟨by decide +kernel⟩

lemma balanced_9 (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * 9)) (hopt : ∀ T : Finset ℕ, T ⊆
    Finset.Icc 1 (2 * 9) → OMA.S_oeis_a352813.diff (2 * 9) S ≤ OMA.S_oeis_a352813.diff (2 * 9) T) :
    ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * 9) ∧ T.card = 9 ∧ ∏ x ∈ T, x = ∏ x ∈ S, x := by
  refine balanced 9 79968000 80061696 5943 [2, 4, 5, 7, 8, 10, 14, 15, 17] [] [] [(2, 16), (7, 2),
    (11, 1)] [(3, 8), (5, 3), (13, 1), (17, 1)] [] (by decide +kernel) ?_ S hS hopt
  have h : NatList.toL (NatList.build Nat.ble [] (NatList.cons 1 NatList.nil)) =
      [1] := by decide +kernel
  rw [h]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact window_9_0.down

set_option maxHeartbeats 0 in
def window_10_0 : PLift (NatList.check 1559376000 1560176640 42858 [] [(2, 18), (7, 2), (11, 1),
    (13, 1)] [(3, 8), (5, 4), (17, 1), (19, 1)] 1 = true) :=
  ⟨by decide +kernel⟩

lemma balanced_10 (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * 10)) (hopt : ∀ T : Finset ℕ, T ⊆
    Finset.Icc 1 (2 * 10) → OMA.S_oeis_a352813.diff (2 * 10) S ≤ OMA.S_oeis_a352813.diff (2 * 10) T)
    : ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * 10) ∧ T.card = 10 ∧ ∏ x ∈ T, x = ∏ x ∈ S, x := by
  refine balanced 10 1559376000 1560176640 42858 [3, 4, 5, 7, 8, 10, 13, 14, 15, 17] [] [] [(2, 18),
    (7, 2), (11, 1), (13, 1)] [(3, 8), (5, 4), (17, 1), (19, 1)] [] (by decide +kernel) ?_ S
    hS hopt
  have h : NatList.toL (NatList.build Nat.ble [] (NatList.cons 1 NatList.nil)) =
      [1] := by decide +kernel
  rw [h]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact window_10_0.down

set_option maxHeartbeats 0 in
def window_11_0 : PLift (NatList.check 33522128640 33530112000 199355 [] [(2, 19), (7, 3), (13, 1),
    (17, 1)] [(3, 9), (5, 4), (11, 2), (19, 1)] 1 = true) :=
  ⟨by decide +kernel⟩

lemma balanced_11 (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * 11)) (hopt : ∀ T : Finset ℕ, T ⊆
    Finset.Icc 1 (2 * 11) → OMA.S_oeis_a352813.diff (2 * 11) S ≤ OMA.S_oeis_a352813.diff (2 * 11) T)
    : ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * 11) ∧ T.card = 11 ∧ ∏ x ∈ T, x = ∏ x ∈ S, x := by
  refine balanced 11 33522128640 33530112000 199355 [2, 3, 4, 6, 11, 13, 15, 16, 17, 19, 21] [] []
    [(2, 19), (7, 3), (13, 1), (17, 1)] [(3, 9), (5, 4), (11, 2), (19, 1)] []
    (by decide +kernel) ?_ S hS hopt
  have h : NatList.toL (NatList.build Nat.ble [] (NatList.cons 1 NatList.nil)) =
      [1] := by decide +kernel
  rw [h]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact window_11_0.down

set_option maxHeartbeats 0 in
def window_12_0 : PLift (NatList.check 787652812800 787718131200 761142 [] [(2, 22), (5, 4), (13,
    1), (17, 1)] [(3, 10), (7, 3), (11, 2), (19, 1), (23, 1)] 1 = true) :=
  ⟨by decide +kernel⟩

lemma balanced_12 (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * 12)) (hopt : ∀ T : Finset ℕ, T ⊆
    Finset.Icc 1 (2 * 12) → OMA.S_oeis_a352813.diff (2 * 12) S ≤ OMA.S_oeis_a352813.diff (2 * 12) T)
    : ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * 12) ∧ T.card = 12 ∧ ∏ x ∈ T, x = ∏ x ∈ S, x := by
  refine balanced 12 787652812800 787718131200 761142 [2, 3, 6, 8, 9, 10, 14, 16, 17, 19, 20, 21] []
    [] [(2, 22), (5, 4), (13, 1), (17, 1)] [(3, 10), (7, 3), (11, 2), (19, 1), (23, 1)] []
    (by decide +kernel) ?_ S hS hopt
  have h : NatList.toL (NatList.build Nat.ble [] (NatList.cons 1 NatList.nil)) =
      [1] := by decide +kernel
  rw [h]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact window_12_0.down

set_option maxHeartbeats 0 in
def window_13_0 : PLift (NatList.check 20080974513600 20083261440000 2432815 [] [(2, 23), (7, 3),
    (11, 2), (17, 1)] [(3, 10), (5, 6), (13, 2), (19, 1), (23, 1)] 1 = true) :=
  ⟨by decide +kernel⟩

lemma balanced_13 (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * 13)) (hopt : ∀ T : Finset ℕ, T ⊆
    Finset.Icc 1 (2 * 13) → OMA.S_oeis_a352813.diff (2 * 13) S ≤ OMA.S_oeis_a352813.diff (2 * 13) T)
    : ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * 13) ∧ T.card = 13 ∧ ∏ x ∈ T, x = ∏ x ∈ S, x := by
  refine balanced 13 20080974513600 20083261440000 2432815 [3, 5, 6, 7, 9, 11, 12, 13, 14, 15, 18,
    21, 26] [] [] [(2, 23), (7, 3), (11, 2), (17, 1)] [(3, 10), (5, 6), (13, 2), (19, 1),
    (23, 1)] [] (by decide +kernel) ?_ S hS hopt
  have h : NatList.toL (NatList.build Nat.ble [] (NatList.cons 1 NatList.nil)) =
      [1] := by decide +kernel
  rw [h]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact window_13_0.down

set_option maxHeartbeats 0 in
def window_14_0 : PLift (NatList.check 552160113120000 552173794099200 12873249 [] [(2, 25), (7, 4),
    (11, 2), (17, 1)] [(3, 13), (5, 6), (13, 2), (19, 1), (23, 1)] 1 = true) :=
  ⟨by decide +kernel⟩

lemma balanced_14 (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * 14)) (hopt : ∀ T : Finset ℕ, T ⊆
    Finset.Icc 1 (2 * 14) → OMA.S_oeis_a352813.diff (2 * 14) S ≤ OMA.S_oeis_a352813.diff (2 * 14) T)
    : ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * 14) ∧ T.card = 14 ∧ ∏ x ∈ T, x = ∏ x ∈ S, x := by
  refine balanced 14 552160113120000 552173794099200 12873249 [3, 5, 6, 7, 9, 10, 11, 12, 15, 18, 20,
    22, 23, 27] [] [] [(2, 25), (7, 4), (11, 2), (17, 1)] [(3, 13), (5, 6), (13, 2), (19,
    1), (23, 1)] [] (by decide +kernel) ?_ S hS hopt
  have h : NatList.toL (NatList.build Nat.ble [] (NatList.cons 1 NatList.nil)) =
      [1] := by decide +kernel
  rw [h]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact window_14_0.down

set_option maxHeartbeats 0 in
def window_15_0 : PLift (NatList.check 16286186592000000 16286983961149440 79356036
    [16286248192500000] [(2, 26), (7, 4), (11, 2), (17, 1), (19, 1)] [(3, 14), (5, 7), (13, 2), (23,
    1), (29, 1)] 1 = true) :=
  ⟨by decide +kernel⟩

lemma balanced_15 (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * 15)) (hopt : ∀ T : Finset ℕ, T ⊆
    Finset.Icc 1 (2 * 15) → OMA.S_oeis_a352813.diff (2 * 15) S ≤ OMA.S_oeis_a352813.diff (2 * 15) T)
    : ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * 15) ∧ T.card = 15 ∧ ∏ x ∈ T, x = ∏ x ∈ S, x := by
  refine balanced 15 16286186592000000 16286983961149440 79356036 [2, 3, 4, 5, 9, 13, 15, 17, 18, 20,
    24, 25, 26, 27, 30] [29, 23, 19, 17, 26, 13, 22, 11, 28, 21, 14, 7, 30, 25, 20, 15, 10,
    5, 27, 24, 18, 12, 9, 6, 3, 16, 8, 4, 2] [16286248192500000] [(2, 26), (7, 4), (11, 2),
    (17, 1), (19, 1)] [(3, 14), (5, 7), (13, 2), (23, 1), (29, 1)] [] (by decide +kernel) ?_
    S hS hopt
  have h : NatList.toL (NatList.build Nat.ble [] (NatList.cons 1 NatList.nil)) =
      [1] := by decide +kernel
  rw [h]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact window_15_0.down

set_option maxHeartbeats 0 in
def window_16_0 : PLift (NatList.check 512954426234250000 512971179263262720 1053962577 [] [(2, 31),
    (7, 4), (17, 1), (19, 1), (23, 1), (29, 1)] [(3, 14), (5, 7), (11, 2), (13, 2), (31, 1)] 1 =
    true) :=
  ⟨by decide +kernel⟩

lemma balanced_16 (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * 16)) (hopt : ∀ T : Finset ℕ, T ⊆
    Finset.Icc 1 (2 * 16) → OMA.S_oeis_a352813.diff (2 * 16) S ≤ OMA.S_oeis_a352813.diff (2 * 16) T)
    : ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * 16) ∧ T.card = 16 ∧ ∏ x ∈ T, x = ∏ x ∈ S, x := by
  refine balanced 16 512954426234250000 512971179263262720 1053962577 [3, 5, 6, 7, 9, 10, 11, 13, 15,
    18, 19, 21, 25, 27, 29, 30] [] [] [(2, 31), (7, 4), (17, 1), (19, 1), (23, 1), (29, 1)]
    [(3, 14), (5, 7), (11, 2), (13, 2), (31, 1)] [] (by decide +kernel) ?_ S hS hopt
  have h : NatList.toL (NatList.build Nat.ble [] (NatList.cons 1 NatList.nil)) =
      [1] := by decide +kernel
  rw [h]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact window_16_0.down

set_option maxHeartbeats 0 in
def window_17_0 : PLift (NatList.check 17182334654776811520 17182344830976000000 4978047274 [] [(2,
    32), (5, 7), (13, 2), (19, 1), (23, 1)] [(3, 15), (7, 4), (11, 3), (17, 2), (29, 1), (31, 1)] 1
    = true) :=
  ⟨by decide +kernel⟩

lemma balanced_17 (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * 17)) (hopt : ∀ T : Finset ℕ, T ⊆
    Finset.Icc 1 (2 * 17) → OMA.S_oeis_a352813.diff (2 * 17) S ≤ OMA.S_oeis_a352813.diff (2 * 17) T)
    : ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * 17) ∧ T.card = 17 ∧ ∏ x ∈ T, x = ∏ x ∈ S, x := by
  refine balanced 17 17182334654776811520 17182344830976000000 4978047274 [3, 4, 6, 7, 8, 9, 11, 14,
    18, 19, 21, 22, 26, 27, 28, 30, 33] [] [] [(2, 32), (5, 7), (13, 2), (19, 1), (23, 1)]
    [(3, 15), (7, 4), (11, 3), (17, 2), (29, 1), (31, 1)] [] (by decide +kernel) ?_ S hS
    hopt
  have h : NatList.toL (NatList.build Nat.ble [] (NatList.cons 1 NatList.nil)) =
      [1] := by decide +kernel
  rw [h]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact window_17_0.down

set_option maxHeartbeats 0 in
def window_18_0 : PLift (NatList.check 609912476703129600000 609912636646989312000 24867841810 []
    [(2, 34), (7, 5), (13, 2), (19, 1), (23, 1), (29, 1)] [(3, 17), (5, 8), (11, 3), (17, 2), (31,
    1)] 1 = true) :=
  ⟨by decide +kernel⟩

lemma balanced_18 (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * 18)) (hopt : ∀ T : Finset ℕ, T ⊆
    Finset.Icc 1 (2 * 18) → OMA.S_oeis_a352813.diff (2 * 18) S ≤ OMA.S_oeis_a352813.diff (2 * 18) T)
    : ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * 18) ∧ T.card = 18 ∧ ∏ x ∈ T, x = ∏ x ∈ S, x := by
  refine balanced 18 609912476703129600000 609912636646989312000 24867841810 [3, 4, 5, 6, 8, 11, 12,
    13, 16, 17, 22, 24, 25, 30, 31, 32, 33, 35] [] [] [(2, 34), (7, 5), (13, 2), (19, 1),
    (23, 1), (29, 1)] [(3, 17), (5, 8), (11, 3), (17, 2), (31, 1)] [] (by decide +kernel) ?_
    S hS hopt
  have h : NatList.toL (NatList.build Nat.ble [] (NatList.cons 1 NatList.nil)) =
      [1] := by decide +kernel
  rw [h]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact window_18_0.down

set_option maxHeartbeats 0 in
def window_19_0 : PLift (NatList.check 22869674516165595955200 22869700970029056000000 137159285723
    [] [(2, 35), (7, 5), (13, 2), (17, 2), (23, 1), (29, 1)] [(3, 17), (5, 8), (11, 3), (19, 2),
    (31, 1), (37, 1)] 1 = true) :=
  ⟨by decide +kernel⟩

lemma balanced_19 (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * 19)) (hopt : ∀ T : Finset ℕ, T ⊆
    Finset.Icc 1 (2 * 19) → OMA.S_oeis_a352813.diff (2 * 19) S ≤ OMA.S_oeis_a352813.diff (2 * 19) T)
    : ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * 19) ∧ T.card = 19 ∧ ∏ x ∈ T, x = ∏ x ∈ S, x := by
  refine balanced 19 22869674516165595955200 22869700970029056000000 137159285723 [2, 3, 4, 6, 7, 9,
    14, 18, 19, 21, 24, 26, 27, 28, 30, 35, 36, 37, 38] [] [] [(2, 35), (7, 5), (13, 2),
    (17, 2), (23, 1), (29, 1)] [(3, 17), (5, 8), (11, 3), (19, 2), (31, 1), (37, 1)] []
    (by decide +kernel) ?_ S hS hopt
  have h : NatList.toL (NatList.build Nat.ble [] (NatList.cons 1 NatList.nil)) =
      [1] := by decide +kernel
  rw [h]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact window_19_0.down

set_option maxHeartbeats 0 in
def window_20_0 : PLift (NatList.check 903280055273332645708800 903280525773373440000000
    1088719204462 [] [(2, 38), (7, 5), (11, 3), (17, 2), (23, 1), (29, 1)] [(3, 18), (5, 9), (13,
    3), (19, 2), (31, 1), (37, 1)] 1 = true) :=
  ⟨by decide +kernel⟩

lemma balanced_20 (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * 20)) (hopt : ∀ T : Finset ℕ, T ⊆
    Finset.Icc 1 (2 * 20) → OMA.S_oeis_a352813.diff (2 * 20) S ≤ OMA.S_oeis_a352813.diff (2 * 20) T)
    : ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * 20) ∧ T.card = 20 ∧ ∏ x ∈ T, x = ∏ x ∈ S, x := by
  refine balanced 20 903280055273332645708800 903280525773373440000000 1088719204462 [3, 5, 6, 7, 9,
    11, 12, 13, 15, 18, 19, 23, 24, 26, 27, 29, 31, 36, 37, 39] [] [] [(2, 38), (7, 5), (11,
    3), (17, 2), (23, 1), (29, 1)] [(3, 18), (5, 9), (13, 3), (19, 2), (31, 1), (37, 1)] []
    (by decide +kernel) ?_ S hS hopt
  have h : NatList.toL (NatList.build Nat.ble [] (NatList.cons 1 NatList.nil)) =
      [1] := by decide +kernel
  rw [h]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact window_20_0.down

set_option maxHeartbeats 0 in
def window_21_0 : PLift (NatList.check 37483400873727547762802688 37483421594694768000000000
    8644012261346 [] [(2, 39), (5, 9), (17, 2), (19, 2), (23, 1), (29, 1)] [(3, 19), (7, 6), (11,
    3), (13, 3), (31, 1), (37, 1), (41, 1)] 1 = true) :=
  ⟨by decide +kernel⟩

lemma balanced_21 (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * 21)) (hopt : ∀ T : Finset ℕ, T ⊆
    Finset.Icc 1 (2 * 21) → OMA.S_oeis_a352813.diff (2 * 21) S ≤ OMA.S_oeis_a352813.diff (2 * 21) T)
    : ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * 21) ∧ T.card = 21 ∧ ∏ x ∈ T, x = ∏ x ∈ S, x := by
  refine balanced 21 37483400873727547762802688 37483421594694768000000000 8644012261346 [2, 3, 4, 6,
    8, 12, 13, 16, 18, 21, 23, 26, 27, 28, 29, 32, 34, 36, 39, 41, 42] [] [] [(2, 39), (5,
    9), (17, 2), (19, 2), (23, 1), (29, 1)] [(3, 19), (7, 6), (11, 3), (13, 3), (31, 1),
    (37, 1), (41, 1)] [] (by decide +kernel) ?_ S hS hopt
  have h : NatList.toL (NatList.build Nat.ble [] (NatList.cons 1 NatList.nil)) =
      [1] := by decide +kernel
  rw [h]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact window_21_0.down

set_option maxHeartbeats 0 in
def window_22_0 : PLift (NatList.check 1630420643333028298752000000 1630420705023833861259264000
    58279624493738 [] [(2, 41), (7, 6), (13, 3), (17, 2), (23, 1), (29, 1), (31, 1)] [(3, 19), (5,
    9), (11, 4), (19, 2), (37, 1), (41, 1), (43, 1)] 1 = true) :=
  ⟨by decide +kernel⟩

lemma balanced_22 (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * 22)) (hopt : ∀ T : Finset ℕ, T ⊆
    Finset.Icc 1 (2 * 22) → OMA.S_oeis_a352813.diff (2 * 22) S ≤ OMA.S_oeis_a352813.diff (2 * 22) T)
    : ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * 22) ∧ T.card = 22 ∧ ∏ x ∈ T, x = ∏ x ∈ S, x := by
  refine balanced 22 1630420643333028298752000000 1630420705023833861259264000 58279624493738 [2, 4,
    7, 8, 11, 13, 14, 15, 17, 19, 20, 21, 25, 26, 28, 30, 31, 32, 33, 34, 35, 42] [] [] [(2,
    41), (7, 6), (13, 3), (17, 2), (23, 1), (29, 1), (31, 1)] [(3, 19), (5, 9), (11, 4),
    (19, 2), (37, 1), (41, 1), (43, 1)] [] (by decide +kernel) ?_ S hS hopt
  have h : NatList.toL (NatList.build Nat.ble [] (NatList.cons 1 NatList.nil)) =
      [1] := by decide +kernel
  rw [h]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact window_22_0.down

set_option maxHeartbeats 0 in
def window_23_0 : PLift (NatList.check 74179656760211482796521261056 74179665964207964160000000000
    269860318490169 [] [(2, 42), (7, 6), (11, 4), (17, 2), (29, 1), (31, 1), (37, 1)] [(3, 21), (5,
    10), (13, 3), (19, 2), (23, 2), (41, 1), (43, 1)] 1 = true) :=
  ⟨by decide +kernel⟩

lemma balanced_23 (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * 23)) (hopt : ∀ T : Finset ℕ, T ⊆
    Finset.Icc 1 (2 * 23) → OMA.S_oeis_a352813.diff (2 * 23) S ≤ OMA.S_oeis_a352813.diff (2 * 23) T)
    : ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * 23) ∧ T.card = 23 ∧ ∏ x ∈ T, x = ∏ x ∈ S, x := by
  refine balanced 23 74179656760211482796521261056 74179665964207964160000000000 269860318490169 [3,
    4, 6, 7, 9, 11, 12, 13, 17, 18, 19, 21, 26, 27, 29, 31, 33, 36, 37, 38, 41, 42, 43] []
    [] [(2, 42), (7, 6), (11, 4), (17, 2), (29, 1), (31, 1), (37, 1)] [(3, 21), (5, 10),
    (13, 3), (19, 2), (23, 2), (41, 1), (43, 1)] [] (by decide +kernel) ?_ S hS hopt
  have h : NatList.toL (NatList.build Nat.ble [] (NatList.cons 1 NatList.nil)) =
      [1] := by decide +kernel
  rw [h]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact window_23_0.down

set_option maxHeartbeats 0 in
def window_24_0 : PLift (NatList.check 3523338586373472217094005785600
    3523338812950576732569600000000 3809645628593574 [3523338715929356353536000000000,
    3523338721686734756467200000000, 3523338785955308059946410573824] [(2, 46), (5, 10), (13, 3),
    (17, 2), (29, 1), (31, 1), (37, 1)] [(3, 22), (7, 6), (11, 4), (19, 2), (23, 2), (41, 1), (43,
    1), (47, 1)] 1 = true) :=
  ⟨by decide +kernel⟩

lemma balanced_24 (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * 24)) (hopt : ∀ T : Finset ℕ, T ⊆
    Finset.Icc 1 (2 * 24) → OMA.S_oeis_a352813.diff (2 * 24) S ≤ OMA.S_oeis_a352813.diff (2 * 24) T)
    : ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * 24) ∧ T.card = 24 ∧ ∏ x ∈ T, x = ∏ x ∈ S, x := by
  refine balanced 24 3523338586373472217094005785600 3523338812950576732569600000000 3809645628593574
    [3, 5, 6, 7, 9, 11, 12, 14, 17, 19, 21, 22, 23, 27, 28, 29, 33, 34, 35, 37, 38, 41, 42,
    47] [47, 43, 41, 37, 31, 29, 46, 23, 38, 19, 34, 17, 39, 26, 13, 44, 33, 22, 11, 42, 35,
    28, 21, 14, 7, 45, 40, 30, 25, 20, 15, 10, 5, 48, 36, 27, 24, 18, 12, 9, 6, 3, 32, 16,
    8, 4, 2] [3523338715929356353536000000000, 3523338721686734756467200000000,
    3523338785955308059946410573824] [(2, 46), (5, 10), (13, 3), (17, 2), (29, 1), (31, 1),
    (37, 1)] [(3, 22), (7, 6), (11, 4), (19, 2), (23, 2), (41, 1), (43, 1), (47, 1)] []
    (by decide +kernel) ?_ S hS hopt
  have h : NatList.toL (NatList.build Nat.ble [] (NatList.cons 1 NatList.nil)) =
      [1] := by decide +kernel
  rw [h]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact window_24_0.down

set_option maxHeartbeats 0 in
def window_25_0 : PLift (NatList.check 174396365800423074872376164352000
    174396370372298178483456000000000 12929878824956015 [174396365957241057841868800000000,
    174396367613196728818110673920000] [(2, 47), (7, 8), (13, 3), (17, 2), (19, 2), (29, 1), (31,
    1)] [(3, 22), (5, 12), (11, 4), (23, 2), (37, 1), (41, 1), (43, 1), (47, 1)] 1 = true) :=
  ⟨by decide +kernel⟩

lemma balanced_25 (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * 25)) (hopt : ∀ T : Finset ℕ, T ⊆
    Finset.Icc 1 (2 * 25) → OMA.S_oeis_a352813.diff (2 * 25) S ≤ OMA.S_oeis_a352813.diff (2 * 25) T)
    : ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * 25) ∧ T.card = 25 ∧ ∏ x ∈ T, x = ∏ x ∈ S, x := by
  refine balanced 25 174396365800423074872376164352000 174396370372298178483456000000000
    12929878824956015 [2, 4, 5, 6, 8, 9, 12, 13, 16, 18, 19, 24, 26, 29, 32, 33, 37, 39, 41,
    43, 44, 47, 48, 49, 50] [47, 43, 41, 37, 31, 29, 46, 23, 38, 19, 34, 17, 39, 26, 13, 44,
    33, 22, 11, 49, 42, 35, 28, 21, 14, 7, 50, 45, 40, 30, 25, 20, 15, 10, 5, 48, 36, 27,
    24, 18, 12, 9, 6, 3, 32, 16, 8, 4, 2] [174396365957241057841868800000000,
    174396367613196728818110673920000] [(2, 47), (7, 8), (13, 3), (17, 2), (19, 2), (29, 1),
    (31, 1)] [(3, 22), (5, 12), (11, 4), (23, 2), (37, 1), (41, 1), (43, 1), (47, 1)] []
    (by decide +kernel) ?_ S hS hopt
  have h : NatList.toL (NatList.build Nat.ble [] (NatList.cons 1 NatList.nil)) =
      [1] := by decide +kernel
  rw [h]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact window_25_0.down

set_option maxHeartbeats 0 in
def window_26_0 : PLift (NatList.check 8980989644207313539990846208000000
    8980989664426117649324310528000000 90317874173651525 [] [(2, 49), (7, 8), (11, 4), (19, 2), (23,
    2), (29, 1), (31, 1)] [(3, 23), (5, 12), (13, 4), (17, 3), (37, 1), (41, 1), (43, 1), (47, 1)] 1
    = true) :=
  ⟨by decide +kernel⟩

lemma balanced_26 (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * 26)) (hopt : ∀ T : Finset ℕ, T ⊆
    Finset.Icc 1 (2 * 26) → OMA.S_oeis_a352813.diff (2 * 26) S ≤ OMA.S_oeis_a352813.diff (2 * 26) T)
    : ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * 26) ∧ T.card = 26 ∧ ∏ x ∈ T, x = ∏ x ∈ S, x := by
  refine balanced 26 8980989644207313539990846208000000 8980989664426117649324310528000000
    90317874173651525 [3, 4, 5, 6, 9, 10, 13, 15, 18, 19, 20, 23, 25, 26, 27, 29, 31, 36,
    39, 41, 42, 43, 46, 47, 49, 52] [] [] [(2, 49), (7, 8), (11, 4), (19, 2), (23, 2), (29,
    1), (31, 1)] [(3, 23), (5, 12), (13, 4), (17, 3), (37, 1), (41, 1), (43, 1), (47, 1)] []
    (by decide +kernel) ?_ S hS hopt
  have h : NatList.toL (NatList.build Nat.ble [] (NatList.cons 1 NatList.nil)) =
      [1] := by decide +kernel
  rw [h]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact window_26_0.down

set_option maxHeartbeats 0 in
def window_27_0 : PLift (NatList.check 480461960587902966500022074880000000
    480461964266174925460448319897600000 797945886622356495 [] [(2, 50), (7, 8), (11, 4), (17, 3),
    (29, 1), (31, 1), (37, 1), (41, 1)] [(3, 26), (5, 12), (13, 4), (19, 2), (23, 2), (43, 1), (47,
    1), (53, 1)] 1 = true) :=
  ⟨by decide +kernel⟩

lemma balanced_27 (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * 27)) (hopt : ∀ T : Finset ℕ, T ⊆
    Finset.Icc 1 (2 * 27) → OMA.S_oeis_a352813.diff (2 * 27) S ≤ OMA.S_oeis_a352813.diff (2 * 27) T)
    : ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * 27) ∧ T.card = 27 ∧ ∏ x ∈ T, x = ∏ x ∈ S, x := by
  refine balanced 27 480461960587902966500022074880000000 480461964266174925460448319897600000
    797945886622356495 [3, 4, 5, 6, 9, 10, 12, 15, 17, 18, 19, 23, 25, 26, 29, 31, 33, 34,
    39, 41, 43, 44, 46, 49, 50, 52, 53] [] [] [(2, 50), (7, 8), (11, 4), (17, 3), (29, 1),
    (31, 1), (37, 1), (41, 1)] [(3, 26), (5, 12), (13, 4), (19, 2), (23, 2), (43, 1), (47,
    1), (53, 1)] [] (by decide +kernel) ?_ S hS hopt
  have h : NatList.toL (NatList.build Nat.ble [] (NatList.cons 1 NatList.nil)) =
      [1] := by decide +kernel
  rw [h]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact window_27_0.down

set_option maxHeartbeats 0 in
def window_28_0 : PLift (NatList.check 26664556662696695508878274047508480000
    26664556879715143970831298048000000000 7163754724128547749 [] [(2, 53), (5, 13), (13, 4), (17,
    3), (29, 1), (31, 1), (37, 1)] [(3, 26), (7, 9), (11, 5), (19, 2), (23, 2), (41, 1), (43, 1),
    (47, 1)] 1 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_28_1 : PLift (NatList.check 26664556662696695508878274047508480000
    26664556879715143970831298048000000000 7163754724128547749 [] [(2, 53), (5, 13), (13, 4), (17,
    3), (29, 1), (31, 1), (37, 1)] [(3, 26), (7, 9), (11, 5), (19, 2), (23, 2), (41, 1), (43, 1),
    (47, 1)] 53 = true) :=
  ⟨by decide +kernel⟩

lemma balanced_28 (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * 28)) (hopt : ∀ T : Finset ℕ, T ⊆
    Finset.Icc 1 (2 * 28) → OMA.S_oeis_a352813.diff (2 * 28) S ≤ OMA.S_oeis_a352813.diff (2 * 28) T)
    : ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * 28) ∧ T.card = 28 ∧ ∏ x ∈ T, x = ∏ x ∈ S, x := by
  refine balanced 28 26664556662696695508878274047508480000 26664556879715143970831298048000000000
    7163754724128547749 [2, 3, 4, 6, 8, 9, 15, 16, 18, 22, 23, 24, 27, 30, 32, 33, 36, 37,
    38, 39, 43, 44, 45, 46, 48, 52, 54, 55] [] [] [(2, 53), (5, 13), (13, 4), (17, 3), (29,
    1), (31, 1), (37, 1)] [(3, 26), (7, 9), (11, 5), (19, 2), (23, 2), (41, 1), (43, 1),
    (47, 1)] [(53, 1)] (by decide +kernel) ?_ S hS hopt
  have h : NatList.toL (NatList.build Nat.ble [(53, 1)] (NatList.cons 1 NatList.nil)) =
      [1, 53] := by decide +kernel
  rw [h]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨window_28_0.down, window_28_1.down⟩

set_option maxHeartbeats 0 in
def window_29_0 : PLift (NatList.check 1533154037497375202332163835494400000000
    1533154056144148393191362956728729600000 7867209124386255962
    [1533154047203367220514154889301119733760, 1533154047673144768735661280000000000000,
    1533154051105701991694297695125000000000, 1533154053981679505068208947200000000000] [(2, 54),
    (7, 9), (13, 4), (17, 3), (23, 2), (31, 1), (37, 1)] [(3, 27), (5, 13), (11, 5), (19, 3), (29,
    2), (41, 1), (43, 1)] 1 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_29_1 : PLift (NatList.check 1533154037497375202332163835494400000000
    1533154056144148393191362956728729600000 7867209124386255962
    [1533154047203367220514154889301119733760, 1533154047673144768735661280000000000000,
    1533154051105701991694297695125000000000, 1533154053981679505068208947200000000000] [(2, 54),
    (7, 9), (13, 4), (17, 3), (23, 2), (31, 1), (37, 1)] [(3, 27), (5, 13), (11, 5), (19, 3), (29,
    2), (41, 1), (43, 1)] 47 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_29_2 : PLift (NatList.check 1533154037497375202332163835494400000000
    1533154056144148393191362956728729600000 7867209124386255962
    [1533154047203367220514154889301119733760, 1533154047673144768735661280000000000000,
    1533154051105701991694297695125000000000, 1533154053981679505068208947200000000000] [(2, 54),
    (7, 9), (13, 4), (17, 3), (23, 2), (31, 1), (37, 1)] [(3, 27), (5, 13), (11, 5), (19, 3), (29,
    2), (41, 1), (43, 1)] 53 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_29_3 : PLift (NatList.check 1533154037497375202332163835494400000000
    1533154056144148393191362956728729600000 7867209124386255962
    [1533154047203367220514154889301119733760, 1533154047673144768735661280000000000000,
    1533154051105701991694297695125000000000, 1533154053981679505068208947200000000000] [(2, 54),
    (7, 9), (13, 4), (17, 3), (23, 2), (31, 1), (37, 1)] [(3, 27), (5, 13), (11, 5), (19, 3), (29,
    2), (41, 1), (43, 1)] 2491 = true) :=
  ⟨by decide +kernel⟩

lemma balanced_29 (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * 29)) (hopt : ∀ T : Finset ℕ, T ⊆
    Finset.Icc 1 (2 * 29) → OMA.S_oeis_a352813.diff (2 * 29) S ≤ OMA.S_oeis_a352813.diff (2 * 29) T)
    : ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * 29) ∧ T.card = 29 ∧ ∏ x ∈ T, x = ∏ x ∈ S, x := by
  refine balanced 29 1533154037497375202332163835494400000000
    1533154056144148393191362956728729600000 7867209124386255962 [2, 3, 4, 6, 8, 9, 13, 14,
    19, 21, 25, 26, 28, 29, 30, 31, 35, 38, 39, 42, 43, 44, 45, 49, 50, 52, 55, 56, 57] [53,
    47, 43, 41, 37, 31, 58, 29, 46, 23, 57, 38, 19, 51, 34, 17, 52, 39, 26, 13, 55, 44, 33,
    22, 11, 56, 49, 42, 35, 28, 21, 14, 7, 50, 45, 40, 30, 25, 20, 15, 10, 5, 54, 48, 36,
    27, 24, 18, 12, 9, 6, 3, 32, 16, 8, 4, 2] [1533154047203367220514154889301119733760,
    1533154047673144768735661280000000000000, 1533154051105701991694297695125000000000,
    1533154053981679505068208947200000000000] [(2, 54), (7, 9), (13, 4), (17, 3), (23, 2),
    (31, 1), (37, 1)] [(3, 27), (5, 13), (11, 5), (19, 3), (29, 2), (41, 1), (43, 1)] [(47,
    1), (53, 1)] (by decide +kernel) ?_ S hS hopt
  have h : NatList.toL (NatList.build Nat.ble [(47, 1), (53, 1)] (NatList.cons 1 NatList.nil)) =
      [1, 47, 53, 2491] := by decide +kernel
  rw [h]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨window_29_0.down, window_29_1.down, window_29_2.down, window_29_3.down⟩

set_option maxHeartbeats 0 in
def window_30_0 : PLift (NatList.check 91219444771615722714483986040916992000000
    91219444862600042497597179219148800000000 15734418248772511924
    [91219444861344117584922881515090863562500] [(2, 56), (7, 9), (13, 4), (17, 3), (23, 2), (31,
    1), (37, 1)] [(3, 28), (5, 14), (11, 5), (19, 3), (29, 2), (41, 1), (43, 1)] 1 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_30_1 : PLift (NatList.check 91219444771615722714483986040916992000000
    91219444862600042497597179219148800000000 15734418248772511924
    [91219444861344117584922881515090863562500] [(2, 56), (7, 9), (13, 4), (17, 3), (23, 2), (31,
    1), (37, 1)] [(3, 28), (5, 14), (11, 5), (19, 3), (29, 2), (41, 1), (43, 1)] 47 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_30_2 : PLift (NatList.check 91219444771615722714483986040916992000000
    91219444862600042497597179219148800000000 15734418248772511924
    [91219444861344117584922881515090863562500] [(2, 56), (7, 9), (13, 4), (17, 3), (23, 2), (31,
    1), (37, 1)] [(3, 28), (5, 14), (11, 5), (19, 3), (29, 2), (41, 1), (43, 1)] 53 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_30_3 : PLift (NatList.check 91219444771615722714483986040916992000000
    91219444862600042497597179219148800000000 15734418248772511924
    [91219444861344117584922881515090863562500] [(2, 56), (7, 9), (13, 4), (17, 3), (23, 2), (31,
    1), (37, 1)] [(3, 28), (5, 14), (11, 5), (19, 3), (29, 2), (41, 1), (43, 1)] 59 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_30_4 : PLift (NatList.check 91219444771615722714483986040916992000000
    91219444862600042497597179219148800000000 15734418248772511924
    [91219444861344117584922881515090863562500] [(2, 56), (7, 9), (13, 4), (17, 3), (23, 2), (31,
    1), (37, 1)] [(3, 28), (5, 14), (11, 5), (19, 3), (29, 2), (41, 1), (43, 1)] 2491 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_30_5 : PLift (NatList.check 91219444771615722714483986040916992000000
    91219444862600042497597179219148800000000 15734418248772511924
    [91219444861344117584922881515090863562500] [(2, 56), (7, 9), (13, 4), (17, 3), (23, 2), (31,
    1), (37, 1)] [(3, 28), (5, 14), (11, 5), (19, 3), (29, 2), (41, 1), (43, 1)] 2773 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_30_6 : PLift (NatList.check 91219444771615722714483986040916992000000
    91219444862600042497597179219148800000000 15734418248772511924
    [91219444861344117584922881515090863562500] [(2, 56), (7, 9), (13, 4), (17, 3), (23, 2), (31,
    1), (37, 1)] [(3, 28), (5, 14), (11, 5), (19, 3), (29, 2), (41, 1), (43, 1)] 3127 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def window_30_7 : PLift (NatList.check 91219444771615722714483986040916992000000
    91219444862600042497597179219148800000000 15734418248772511924
    [91219444861344117584922881515090863562500] [(2, 56), (7, 9), (13, 4), (17, 3), (23, 2), (31,
    1), (37, 1)] [(3, 28), (5, 14), (11, 5), (19, 3), (29, 2), (41, 1), (43, 1)] 146969 = true) :=
  ⟨by decide +kernel⟩

lemma balanced_30 (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * 30)) (hopt : ∀ T : Finset ℕ, T ⊆
    Finset.Icc 1 (2 * 30) → OMA.S_oeis_a352813.diff (2 * 30) S ≤ OMA.S_oeis_a352813.diff (2 * 30) T)
    : ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * 30) ∧ T.card = 30 ∧ ∏ x ∈ T, x = ∏ x ∈ S, x := by
  refine balanced 30 91219444771615722714483986040916992000000
    91219444862600042497597179219148800000000 15734418248772511924 [3, 5, 7, 9, 10, 11, 14,
    15, 18, 19, 20, 21, 22, 23, 27, 28, 31, 33, 35, 37, 41, 42, 43, 44, 46, 47, 49, 54, 55,
    56] [59, 53, 47, 43, 41, 37, 31, 58, 29, 46, 23, 57, 38, 19, 51, 34, 17, 52, 39, 26, 13,
    55, 44, 33, 22, 11, 56, 49, 42, 35, 28, 21, 14, 7, 60, 50, 45, 40, 30, 25, 20, 15, 10,
    5, 54, 48, 36, 27, 24, 18, 12, 9, 6, 3, 32, 16, 8, 4, 2]
    [91219444861344117584922881515090863562500] [(2, 56), (7, 9), (13, 4), (17, 3), (23, 2),
    (31, 1), (37, 1)] [(3, 28), (5, 14), (11, 5), (19, 3), (29, 2), (41, 1), (43, 1)] [(47,
    1), (53, 1), (59, 1)] (by decide +kernel) ?_ S hS hopt
  have h : NatList.toL (NatList.build Nat.ble [(47, 1), (53, 1), (59, 1)] (NatList.cons 1 NatList.nil)) =
      [1, 47, 53, 59, 2491, 2773, 3127, 146969] := by decide +kernel
  rw [h]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨window_30_0.down, window_30_1.down, window_30_2.down, window_30_3.down, window_30_4.down, window_30_5.down, window_30_6.down, window_30_7.down⟩

end BalancedSplit

theorem OMA.solution : OMA.R_oeis_a352813_R2.H1 := by
  intro n hn S hS hopt hc
  interval_cases n
  · exact absurd hc (Nat.not_lt_zero _)
  · exact BalancedSplit.balanced_1 S hS hopt
  · exact BalancedSplit.balanced_2 S hS hopt
  · exact BalancedSplit.balanced_3 S hS hopt
  · exact BalancedSplit.balanced_4 S hS hopt
  · exact BalancedSplit.balanced_5 S hS hopt
  · exact BalancedSplit.balanced_6 S hS hopt
  · exact BalancedSplit.balanced_7 S hS hopt
  · exact BalancedSplit.balanced_8 S hS hopt
  · exact BalancedSplit.balanced_9 S hS hopt
  · exact BalancedSplit.balanced_10 S hS hopt
  · exact BalancedSplit.balanced_11 S hS hopt
  · exact BalancedSplit.balanced_12 S hS hopt
  · exact BalancedSplit.balanced_13 S hS hopt
  · exact BalancedSplit.balanced_14 S hS hopt
  · exact BalancedSplit.balanced_15 S hS hopt
  · exact BalancedSplit.balanced_16 S hS hopt
  · exact BalancedSplit.balanced_17 S hS hopt
  · exact BalancedSplit.balanced_18 S hS hopt
  · exact BalancedSplit.balanced_19 S hS hopt
  · exact BalancedSplit.balanced_20 S hS hopt
  · exact BalancedSplit.balanced_21 S hS hopt
  · exact BalancedSplit.balanced_22 S hS hopt
  · exact BalancedSplit.balanced_23 S hS hopt
  · exact BalancedSplit.balanced_24 S hS hopt
  · exact BalancedSplit.balanced_25 S hS hopt
  · exact BalancedSplit.balanced_26 S hS hopt
  · exact BalancedSplit.balanced_27 S hS hopt
  · exact BalancedSplit.balanced_28 S hS hopt
  · exact BalancedSplit.balanced_29 S hS hopt
  · exact BalancedSplit.balanced_30 S hS hopt
