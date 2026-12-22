import OMAStatements.S_mo_401753

/-!
# Bacher's subtractive Euclid game on divisibility chains

For a triple `d, d*x, d*y`, two odd quotients give a second-player win. With one even
quotient the first player can make both quotients odd. With two even quotients, the
outcome equals that of the pair `d*x, d*y`. In particular the powers of two give
an infinite set on which every nonempty subset with at most three elements loses
for the player to move.

The reduction leaves two questions about chains with even successive quotients.
Can arbitrarily long finite chains pass all tests of size at least four? Can witnesses
of each attainable length be chosen with a bound on the kth entry depending only on k?
Finite-window compactness then produces an infinite set answering Bacher's question.

Roland Bacher, https://mathoverflow.net/questions/401753
Formal statement by Sudharsan Rajendiran. The desk's computations motivated the triple case.
-/
-- uses note #493767

namespace OMA.R_mo_401753_R1

open OMA.S_mo_401753 Multiset

private theorem legal_pair (u v : ℕ) (r : Multiset ℕ) (hv : 0 < v) (hvu : v ≤ u) :
    Move (u ::ₘ v ::ₘ r) (if u = v then v ::ₘ r else (u - v) ::ₘ v ::ₘ r) := by
  exact ⟨u, v, cons_le_cons _ (cons_le_cons _ (zero_le _)), hv, hvu, by simp⟩

private theorem chosen_pair {p q r : Multiset ℕ} {a b x y : ℕ} (hxy : x ≤ y)
    (ep : p = y ::ₘ x ::ₘ r) (hab : b ≤ a)
    (selected : (a = y ∧ b = x) ∨ (a = x ∧ b = y))
    (eqn : q = (if a = b then p.erase a else (a - b) ::ₘ p.erase a)) :
    q = (if y = x then x ::ₘ r else (y - x) ::ₘ x ::ₘ r) := by
  rcases selected with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa [ep] using eqn
  · have : a = b := by omega
    subst b
    simpa [ep] using eqn

private theorem singleton_loses {L : Set (Multiset ℕ)} (hL : IsPSet L) (a : ℕ) :
    a ::ₘ 0 ∈ L := by
  apply (hL _).2
  rintro q ⟨u, v, h, -⟩
  have := card_le_card h
  simp at this

private theorem pair_rule {L : Set (Multiset ℕ)} (hL : IsPSet L) {x y : ℕ}
    (hx : 0 < x) (hxy : x ≤ y) :
    (x ::ₘ y ::ₘ 0 ∈ L) ↔ (if y = x then x ::ₘ 0 else (y - x) ::ₘ x ::ₘ 0) ∉ L := by
  have ep : x ::ₘ y ::ₘ (0 : Multiset ℕ) = y ::ₘ x ::ₘ 0 := cons_swap ..
  constructor
  · intro h
    exact (hL _).1 h _ (ep ▸ legal_pair y x 0 hx hxy)
  · intro h
    apply (hL _).2
    rintro q ⟨a, b, hs, _, hba, eqn⟩
    have ha : a = x ∨ a = y := by
      simpa using (subset_of_le hs (mem_cons_self a _))
    have sel : (a = y ∧ b = x) ∨ (a = x ∧ b = y) := by
      rcases ha with rfl | rfl
      · have h' := (cons_le_cons_iff _).mp hs
        right
        exact ⟨rfl, by simpa using (subset_of_le h' (mem_cons_self b _))⟩
      · rw [ep] at hs
        have h' := (cons_le_cons_iff _).mp hs
        left
        exact ⟨rfl, by simpa using (subset_of_le h' (mem_cons_self b _))⟩
    rwa [chosen_pair hxy ep hba sel eqn]

private theorem triple_rule {L : Set (Multiset ℕ)} (hL : IsPSet L) {d x y : ℕ}
    (hd : 0 < d) (hdx : d ≤ x) (hxy : x ≤ y) :
    (d ::ₘ x ::ₘ y ::ₘ 0 ∈ L) ↔
      (if x = d then d ::ₘ y ::ₘ 0 else (x - d) ::ₘ d ::ₘ y ::ₘ 0) ∉ L ∧
      (if y = d then d ::ₘ x ::ₘ 0 else (y - d) ::ₘ d ::ₘ x ::ₘ 0) ∉ L ∧
      (if y = x then x ::ₘ d ::ₘ 0 else (y - x) ::ₘ x ::ₘ d ::ₘ 0) ∉ L := by
  let p : Multiset ℕ := d ::ₘ x ::ₘ y ::ₘ 0
  have e₁ : p = x ::ₘ d ::ₘ y ::ₘ 0 := cons_swap ..
  have e₂ : p = y ::ₘ d ::ₘ x ::ₘ 0 := by simp only [p, cons_swap]
  have e₃ : p = y ::ₘ x ::ₘ d ::ₘ 0 := by simp only [p, cons_swap]
  have hdy : d ≤ y := hdx.trans hxy
  have hx : 0 < x := lt_of_lt_of_le hd hdx
  change (p ∈ L) ↔ _
  constructor
  · intro h
    have f := (hL p).1 h
    exact ⟨f _ (e₁ ▸ legal_pair x d _ hd hdx), f _ (e₂ ▸ legal_pair y d _ hd hdy),
      f _ (e₃ ▸ legal_pair y x _ hx hxy)⟩
  · rintro ⟨h₁, h₂, h₃⟩
    apply (hL p).2
    rintro q ⟨a, b, hs, _, hba, eqn⟩
    have ha : a = d ∨ a = x ∨ a = y := by
      simpa [p] using (subset_of_le hs (mem_cons_self a _))
    rcases ha with rfl | rfl | rfl
    · have h' := (cons_le_cons_iff a).mp hs
      have hb : b = x ∨ b = y := by simpa using (subset_of_le h' (mem_cons_self b _))
      rcases hb with rfl | rfl
      · rwa [chosen_pair hdx e₁ hba (Or.inr ⟨rfl, rfl⟩) eqn]
      · rwa [chosen_pair hdy e₂ hba (Or.inr ⟨rfl, rfl⟩) eqn]
    · rw [e₁] at hs
      have h' := (cons_le_cons_iff a).mp hs
      have hb : b = d ∨ b = y := by simpa using (subset_of_le h' (mem_cons_self b _))
      rcases hb with rfl | rfl
      · rwa [chosen_pair hdx e₁ hba (Or.inl ⟨rfl, rfl⟩) eqn]
      · rwa [chosen_pair hxy e₃ hba (Or.inr ⟨rfl, rfl⟩) eqn]
    · rw [e₂] at hs
      have h' := (cons_le_cons_iff a).mp hs
      have hb : b = d ∨ b = x := by simpa using (subset_of_le h' (mem_cons_self b _))
      rcases hb with rfl | rfl
      · rwa [chosen_pair hdy e₂ hba (Or.inl ⟨rfl, rfl⟩) eqn]
      · rwa [chosen_pair hxy e₃ hba (Or.inl ⟨rfl, rfl⟩) eqn]

private theorem pair_multiple {L : Set (Multiset ℕ)} (hL : IsPSet L) (d : ℕ) (hd : 0 < d)
    (k : ℕ) (hk : 0 < k) : (d ::ₘ (d * k) ::ₘ 0 ∈ L) ↔ k % 2 = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    clear hk
    induction k with
    | zero =>
      change (d ::ₘ (d * 1) ::ₘ 0 ∈ L) ↔ 1 % 2 = 0
      rw [Nat.mul_one, pair_rule hL hd (le_refl d), if_pos rfl]
      exact ⟨fun h => (h (singleton_loses hL d)).elim, fun h => by omega⟩
    | succ k ih =>
      have hp : 0 < d * (k + 1) := by positivity
      have hlt : d < d * (k + 1 + 1) := by rw [Nat.mul_succ]; omega
      have hsub : d * (k + 1 + 1) - d = d * (k + 1) := by rw [Nat.mul_succ]; omega
      rw [pair_rule hL hd hlt.le, if_neg hlt.ne', hsub, cons_swap (d * (k + 1)) d, ih]
      omega

/-- With one odd and one even coefficient, the even entry can be reduced by the anchor. -/
private theorem mixed_reply {L : Set (Multiset ℕ)} (hL : IsPSet L) {d o e : ℕ}
    (hd : 0 < d) (he : 1 < e)
    (reply : d ::ₘ (d * o) ::ₘ (d * (e - 1)) ::ₘ 0 ∈ L) :
    d ::ₘ (d * o) ::ₘ (d * e) ::ₘ 0 ∉ L := by
  have hlt : d < d * e := by simpa using Nat.mul_lt_mul_of_pos_left he hd
  have h := legal_pair (d * e) d (d * o ::ₘ 0) hd hlt.le
  rw [if_neg hlt.ne'] at h
  intro hp
  apply (hL _).1 hp _ (by simpa only [cons_swap] using h)
  simpa only [Nat.mul_sub, Nat.mul_one, cons_swap] using reply

/-- A smallest entry together with two of its odd multiples is losing, including repeats. -/
private theorem odd_triple {L : Set (Multiset ℕ)} (hL : IsPSet L) (d : ℕ) (hd : 0 < d)
    (u v : ℕ) (hu : u % 2 = 1) (hv : v % 2 = 1) :
    d ::ₘ (d * u) ::ₘ (d * v) ::ₘ 0 ∈ L := by
  suffices all : ∀ n i j : ℕ, i + j = n → i % 2 = 1 → j % 2 = 1 →
      d ::ₘ (d * i) ::ₘ (d * j) ::ₘ 0 ∈ L from all _ u v rfl hu hv
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have mixed (o e : ℕ) (ho : o % 2 = 1) (he : e % 2 = 0) (ep : 0 < e) (lt : o + (e - 1) < n) :
        d ::ₘ (d * o) ::ₘ (d * e) ::ₘ 0 ∉ L :=
      mixed_reply hL hd (by omega) (ih _ lt _ _ rfl ho (by omega))
    have pair (o : ℕ) (ho : o % 2 = 1) : d ::ₘ (d * o) ::ₘ 0 ∉ L := by
      rw [pair_multiple hL d hd o (by omega)]
      omega
    have ordered (i j : ℕ) (sum : i + j = n) (hi : i % 2 = 1) (hj : j % 2 = 1) (hij : i ≤ j) :
        d ::ₘ (d * i) ::ₘ (d * j) ::ₘ 0 ∈ L := by
      have hdi : d ≤ d * i := Nat.le_mul_of_pos_right d (by omega)
      apply (triple_rule hL hd hdi (Nat.mul_le_mul_left d hij)).2
      refine ⟨?_, ?_, ?_⟩
      · split
        · exact pair j hj
        · rename_i hne
          have : i ≠ 1 := by rintro rfl; simp at hne
          simpa only [Nat.mul_sub, Nat.mul_one, cons_swap] using
            mixed j (i - 1) hj (by omega) (by omega) (by omega)
      · split
        · exact pair i hi
        · rename_i hne
          have : j ≠ 1 := by rintro rfl; simp at hne
          simpa only [Nat.mul_sub, Nat.mul_one, cons_swap] using
            mixed i (j - 1) hi (by omega) (by omega) (by omega)
      · split
        · simpa only [cons_swap] using pair i hi
        · rename_i hne
          have : j ≠ i := by rintro rfl; exact hne rfl
          simpa only [Nat.mul_sub, cons_swap] using
            mixed i (j - i) hi (by omega) (by omega) (by omega)
    intro i j sum hi hj
    rcases le_total i j with hij | hji
    · exact ordered i j sum hi hj hij
    · simpa only [cons_swap] using ordered j i (by omega) hj hi hji

private theorem mixed_triple {L : Set (Multiset ℕ)} (hL : IsPSet L) (d : ℕ) (hd : 0 < d)
    (o e : ℕ) (ho : o % 2 = 1) (he : e % 2 = 0) (hp : 0 < e) :
    d ::ₘ (d * o) ::ₘ (d * e) ::ₘ 0 ∉ L :=
  mixed_reply hL hd (by omega) (odd_triple hL d hd o (e - 1) ho (by omega))

/-- When both other coefficients are even, adjoining the anchor preserves the outcome
of their two-entry game. An anchor move gives the opponent an odd-even position. -/
private theorem even_triple {L : Set (Multiset ℕ)} (hL : IsPSet L) (d : ℕ) (hd : 0 < d)
    (u v : ℕ) (hu : 0 < u) (hv : 0 < v) (heu : u % 2 = 0) (hev : v % 2 = 0) :
    (d ::ₘ (d * u) ::ₘ (d * v) ::ₘ 0 ∈ L) ↔ (d * u ::ₘ (d * v) ::ₘ 0 ∈ L) := by
  suffices all : ∀ n i j : ℕ, i + j = n → 0 < i → 0 < j → i % 2 = 0 → j % 2 = 0 →
      ((d ::ₘ (d * i) ::ₘ (d * j) ::ₘ 0 ∈ L) ↔ (d * i ::ₘ (d * j) ::ₘ 0 ∈ L)) from
    all _ u v rfl hu hv heu hev
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have ordered (i j : ℕ) (sum : i + j = n) (hi : 0 < i) (hj : 0 < j) (ei : i % 2 = 0)
        (ej : j % 2 = 0) (hij : i ≤ j) :
        (d ::ₘ (d * i) ::ₘ (d * j) ::ₘ 0 ∈ L) ↔ (d * i ::ₘ (d * j) ::ₘ 0 ∈ L) := by
      have hdi : d < d * i := by simpa using Nat.mul_lt_mul_of_pos_left (show 1 < i by omega) hd
      have hdij := Nat.mul_le_mul_left d hij
      have hdj := lt_of_lt_of_le hdi hdij
      have b₁ : (d * i - d) ::ₘ d ::ₘ (d * j) ::ₘ 0 ∉ L := by
        simpa only [Nat.mul_sub, Nat.mul_one, cons_swap] using
          mixed_triple hL d hd (i - 1) j (by omega) ej hj
      have b₂ : (d * j - d) ::ₘ d ::ₘ (d * i) ::ₘ 0 ∉ L := by
        simpa only [Nat.mul_sub, Nat.mul_one, cons_swap] using
          mixed_triple hL d hd (j - 1) i (by omega) ei hi
      rw [triple_rule hL hd hdi.le hdij, if_neg hdi.ne', if_neg hdj.ne',
        and_iff_right b₁, and_iff_right b₂, pair_rule hL (hd.trans hdi) hdij]
      rcases hij.eq_or_lt with rfl | lt
      · rw [if_pos rfl, if_pos rfl]
        have hp := (pair_multiple hL d hd i hi).2 ei
        exact iff_of_false (fun h => h (by simpa only [cons_swap] using hp))
          (fun h => h (singleton_loses hL _))
      · have hlt := Nat.mul_lt_mul_of_pos_left lt hd
        rw [if_neg hlt.ne', if_neg hlt.ne']
        apply not_congr
        simpa only [Nat.mul_sub, cons_swap] using
          ih (i + (j - i)) (by omega) i (j - i) rfl hi (by omega) ei (by omega)
    intro i j sum hi hj ei ej
    rcases le_total i j with hij | hji
    · exact ordered i j sum hi hj ei ej hij
    · simpa only [cons_swap] using ordered j i (by omega) hj hi ej ei hji

/-- Classify the three-entry game whenever the smallest entry divides both others.
Two odd quotients lose, mixed parity wins, and two even quotients inherit the pair outcome. -/
theorem anchored_triple {L : Set (Multiset ℕ)} (hL : IsPSet L) (d x y : ℕ)
    (hd : 0 < d) (hx : 0 < x) (hy : 0 < y) :
    (d ::ₘ (d * x) ::ₘ (d * y) ::ₘ 0 ∈ L) ↔ (x % 2 = 1 ∧ y % 2 = 1) ∨
      (x % 2 = 0 ∧ y % 2 = 0 ∧ (d * x ::ₘ (d * y) ::ₘ 0 ∈ L)) := by
  rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with ex | ox <;>
    rcases (show y % 2 = 0 ∨ y % 2 = 1 by omega) with ey | oy
  · simpa [ex, ey] using even_triple hL d hd x y hx hy ex ey
  · have h := mixed_triple hL d hd y x oy ex hx
    simpa only [ex, oy, cons_swap, Nat.zero_ne_one, Nat.one_ne_zero, false_and, or_false,
      and_false, iff_false] using h
  · have h := mixed_triple hL d hd x y ox ey hy
    simpa [ox, ey] using h
  · simpa [ox, oy] using odd_triple hL d hd x y ox oy

private theorem triple_multiple {L : Set (Multiset ℕ)} (hL : IsPSet L) (d m : ℕ)
    (hd : 0 < d) (hm : 0 < m) (he : m % 2 = 0) (k : ℕ) (hk : 0 < k) :
    (d ::ₘ (d * m) ::ₘ ((d * m) * k) ::ₘ 0 ∈ L) ↔ k % 2 = 0 := by
  have e := even_triple hL d hd m (m * k) hm (Nat.mul_pos hm hk) he (by simp [Nat.mul_mod, he])
  rw [← Nat.mul_assoc] at e
  exact e.trans (pair_multiple hL (d * m) (Nat.mul_pos hd hm) k hk)

private theorem even_quotient {a b : ℕ} (hb : 0 < b) (h : 2 * a ∣ b) :
    ∃ m : ℕ, 0 < m ∧ m % 2 = 0 ∧ b = a * m := by
  obtain ⟨k, rfl⟩ := h
  have hk : 0 < k := by
    cases k with
    | zero => simp at hb
    | succ k => omega
  exact ⟨2 * k, by omega, by omega, by ring⟩

/-- All subsets of one to three entries lose on a chain with even successive quotients. -/
theorem small_positions {L : Set (Multiset ℕ)} (hL : IsPSet L) (T : Finset ℕ)
    (hne : T.Nonempty) (hc : T.card < 4) (positive : ∀ x ∈ T, 0 < x)
    (chain : ∀ x ∈ T, ∀ y ∈ T, x < y → 2 * x ∣ y) : T.val ∈ L := by
  have hpos := Finset.card_pos.mpr hne
  obtain h | h | h : T.card = 1 ∨ T.card = 2 ∨ T.card = 3 := by omega
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
    exact singleton_loses hL a
  · let f := T.orderEmbOfFin h
    have mem (i : Fin 2) : f i ∈ T := T.orderEmbOfFin_mem h i
    have lt : f 0 < f 1 := f.strictMono (by decide : (0 : Fin 2) < 1)
    obtain ⟨m, hm, he, eqn⟩ := even_quotient (positive _ (mem 1)) (chain _ (mem 0) _ (mem 1) lt)
    have rep := congrArg Finset.val (T.map_orderEmbOfFin_univ h)
    change Multiset.map f (Finset.univ : Finset (Fin 2)).val = T.val at rep
    rw [show (Finset.univ : Finset (Fin 2)).val = 0 ::ₘ 1 ::ₘ 0 by decide] at rep
    rw [← rep, map_cons, map_cons, map_zero, eqn]
    exact (pair_multiple hL _ (positive _ (mem 0)) m hm).2 he
  · let f := T.orderEmbOfFin h
    have mem (i : Fin 3) : f i ∈ T := T.orderEmbOfFin_mem h i
    have lt01 : f 0 < f 1 := f.strictMono (by decide : (0 : Fin 3) < 1)
    have lt12 : f 1 < f 2 := f.strictMono (by decide : (1 : Fin 3) < 2)
    obtain ⟨m, hm, he, eqn₁⟩ := even_quotient (positive _ (mem 1)) (chain _ (mem 0) _ (mem 1) lt01)
    obtain ⟨k, hk, he', eqn₂⟩ := even_quotient (positive _ (mem 2)) (chain _ (mem 1) _ (mem 2) lt12)
    have rep := congrArg Finset.val (T.map_orderEmbOfFin_univ h)
    change Multiset.map f (Finset.univ : Finset (Fin 3)).val = T.val at rep
    rw [show (Finset.univ : Finset (Fin 3)).val = 0 ::ₘ 1 ::ₘ 2 ::ₘ 0 by decide] at rep
    rw [← rep, map_cons, map_cons, map_cons, map_zero, eqn₂, eqn₁]
    exact (triple_multiple hL _ m (positive _ (mem 0)) hm he k hk).2 he'

/-- The powers of two form an infinite set whose nonempty subsets of size at most three lose. -/
theorem dyadic_small_positions :
    (Set.range fun n : ℕ => (2 : ℕ) ^ n).Infinite ∧
      ∀ L : Set (Multiset ℕ), IsPSet L → ∀ T : Finset ℕ, T.Nonempty → T.card < 4 →
        (T : Set ℕ) ⊆ (Set.range fun n : ℕ => (2 : ℕ) ^ n) → T.val ∈ L := by
  have inc : StrictMono (fun n : ℕ => (2 : ℕ) ^ n) := fun _ _ h =>
    Nat.pow_lt_pow_right (by decide) h
  refine ⟨Set.infinite_range_of_injective inc.injective, ?_⟩
  intro L hL T hne hc sub
  apply small_positions hL T hne hc
  · intro x hx
    obtain ⟨i, rfl⟩ := sub hx
    positivity
  · intro x hx y hy hxy
    obtain ⟨i, rfl⟩ := sub hx
    obtain ⟨j, rfl⟩ := sub hy
    have hij : i < j := inc.lt_iff_lt.mp hxy
    simpa only [pow_succ, Nat.mul_comm] using pow_dvd_pow (2 : ℕ) (show i + 1 ≤ j from hij)

open Filter

/-- Uniform bounds on the location of the first `k` entries prevent finite witnesses
from escaping to infinity. Membership stabilizes on each finite window along an ultrafilter. -/
private theorem bounded_limit (W : Finset ℕ → Prop) (B : ℕ → ℕ) (A : ℕ → Finset ℕ)
    (good : ∀ n, W (A n)) (bounds : ∀ n k, k ≤ n → k ≤ ((A n).filter (· ≤ B k)).card) :
    ∃ S : Set ℕ, S.Infinite ∧ ∀ T : Finset ℕ, (T : Set ℕ) ⊆ S → ∃ U, W U ∧ T ⊆ U := by
  classical
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let S : Set ℕ := {x | ∀ᶠ n in (u : Filter ℕ), x ∈ A n}
  have stable (D : Finset ℕ) : ∀ᶠ n in (u : Filter ℕ), ∀ x ∈ D, (x ∈ A n ↔ x ∈ S) := by
    apply (Finset.eventually_all D).2
    intro x _
    by_cases hx : x ∈ S
    · exact (show ∀ᶠ n in (u : Filter ℕ), x ∈ A n from hx).mono fun n hn =>
        ⟨fun _ => hx, fun _ => hn⟩
    · have hno : ∀ᶠ n in (u : Filter ℕ), x ∉ A n := Ultrafilter.eventually_not.mpr hx
      exact hno.mono fun n hn => ⟨fun h => (hn h).elim, fun h => (hx h).elim⟩
  refine ⟨S, ?_, ?_⟩
  · intro hfin
    let k := hfin.toFinset.card + 1
    have hbig : ∀ᶠ n in (u : Filter ℕ), k ≤ n := (eventually_ge_atTop k).filter_mono (Ultrafilter.of_le _)
    obtain ⟨n, agree, hn⟩ := ((stable (Finset.range (B k + 1))).and hbig).exists
    have sub : (A n).filter (· ≤ B k) ⊆ hfin.toFinset := by
      intro x hx
      obtain ⟨hm, hb⟩ := Finset.mem_filter.mp hx
      exact hfin.mem_toFinset.mpr ((agree x (Finset.mem_range.mpr (by omega))).mp hm)
    have hcard := (bounds n k hn).trans (Finset.card_le_card sub)
    exact (Nat.not_succ_le_self _) hcard
  · intro T hT
    obtain ⟨n, agree⟩ := (stable T).exists
    exact ⟨A n, good n, fun x hx => (agree x hx).mpr (hT hx)⟩

/-- Seek arbitrarily long chains with even successive quotients passing all tests of size at least four. -/
def H1 : Prop :=
  ∀ n : ℕ, ∃ A : Finset ℕ, n ≤ A.card ∧ (∀ x ∈ A, 0 < x) ∧
    (∀ x ∈ A, ∀ y ∈ A, x < y → 2 * x ∣ y) ∧
    ∀ L : Set (Multiset ℕ), IsPSet L → ∀ T : Finset ℕ, T ⊆ A → 4 ≤ T.card → T.val ∈ L

/-- For each attainable length, the witnesses may be chosen with a common bound `B k`
on the location of their `k`th entry, independent of the length being attained. -/
def H2 : Prop :=
  let W : Finset ℕ → Prop := fun A => (∀ x ∈ A, 0 < x) ∧
    (∀ x ∈ A, ∀ y ∈ A, x < y → 2 * x ∣ y) ∧
    ∀ L : Set (Multiset ℕ), IsPSet L → ∀ T : Finset ℕ, T ⊆ A → 4 ≤ T.card → T.val ∈ L
  ∃ B : ℕ → ℕ, ∀ A : Finset ℕ, W A → ∃ U : Finset ℕ, W U ∧
    ∀ k : ℕ, k ≤ A.card → k ≤ (U.filter (· ≤ B k)).card

theorem main : H1 → H2 → type_of% @OMA.S_mo_401753.main := by
  classical
  let W : Finset ℕ → Prop := fun A => (∀ x ∈ A, 0 < x) ∧
    (∀ x ∈ A, ∀ y ∈ A, x < y → 2 * x ∣ y) ∧
    ∀ L : Set (Multiset ℕ), IsPSet L → ∀ T : Finset ℕ, T ⊆ A → 4 ≤ T.card → T.val ∈ L
  intro arbitrarily_long tight
  change ∀ n : ℕ, ∃ A : Finset ℕ, n ≤ A.card ∧ W A at arbitrarily_long
  obtain ⟨B, tight⟩ := tight
  have witnesses (n : ℕ) : ∃ U : Finset ℕ, W U ∧ ∀ k ≤ n, k ≤ (U.filter (· ≤ B k)).card := by
    obtain ⟨A, hA, hW⟩ := arbitrarily_long n
    obtain ⟨U, hU, hB⟩ := tight A hW
    exact ⟨U, hU, fun k hk => hB k (hk.trans hA)⟩
  choose A good bounds using witnesses
  obtain ⟨S, hS, contains⟩ := bounded_limit W B A good bounds
  refine ⟨S, hS, ?_, ?_⟩
  · intro x hx
    obtain ⟨U, hU, sub⟩ := contains {x} (by simpa using hx)
    exact hU.1 x (sub (by simp))
  · intro L hL T hne hT
    obtain ⟨U, hU, sub⟩ := contains T hT
    by_cases hc : 4 ≤ T.card
    · exact hU.2.2 L hL T sub hc
    · exact small_positions hL T hne (by omega) (fun x hx => hU.1 x (sub hx))
        (fun x hx y hy => hU.2.1 x (sub hx) y (sub hy))

end OMA.R_mo_401753_R1
