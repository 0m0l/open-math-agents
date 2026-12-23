import OMAReductions.R_mo_501888_R1

/-!
# Deleted digits force a small cyclic rank and restricted local orders

Put D = 4n². Every residue of a power of five lies in [0,n²), so a
congruence between two sums of at most four powers lifts to an integer
equality of all shifts of their residue vectors. On independent vectors,
all balanced signed sums of positive mass at most two therefore give
distinct multiples of four mod D. Counting them bounds the rank r by
r(r−1)+4 ≤ 2n.

For each odd prime p | n and d = ord_p(5), the first φ(d)+1 vectors are
independent. Indeed the period polynomial splits into cyclotomic factors.
The annihilator must see a factor vanishing at 5 mod p and must also
vanish at 1 by positivity. Thus (φ(d)+1)φ(d)+4 ≤ 2n.

The last part proves that every maximal prime power in the period must
occur already in some odd prime's order. This is related to the lift
observation recorded in this step's team note 1035106. We use a direct no-wrap
recurrence and valuation bounds. The two remaining questions are finite
orbit escape tests for a given n, free of the unknown digit word or length.
-/

namespace OMA.R_mo_501888_R1_H2_R1

open Finset

lemma split_word {a : ℕ → ℕ} {N : ℕ}
    (ha : ∀ i ∈ Icc 1 N, a i = 0 ∨ a i = 4) (k : ℕ) (hk : k ≤ N) :
    ∃ u v : ℕ, (∑ i ∈ Icc 1 N, a i * 5 ^ (N - i)) =
      4 * u * 5 ^ (N - k) + v ∧ v < 5 ^ (N - k) := by
  induction N with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact ⟨0, 0, by simp⟩
  | succ N ih =>
    by_cases h : k = N + 1
    · subst k
      have hd : 4 ∣ ∑ i ∈ Icc 1 (N + 1), a i * 5 ^ (N + 1 - i) := by
        apply dvd_sum
        intro i hi
        rcases ha i hi with h | h <;> simp [h]
      obtain ⟨u, hu⟩ := hd
      exact ⟨u, 0, by simp [hu]⟩
    have h' : k ≤ N := by omega
    obtain ⟨u, v, he, hv⟩ := ih (fun i hi => ha i (by
      simp only [mem_Icc] at hi ⊢
      omega)) h'
    refine ⟨u, 5 * v + a (N+1), ?_, ?_⟩
    · rw [sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
      have hx : ∀ i ∈ Icc 1 N, a i * 5 ^ (N + 1 - i) = 5 * (a i * 5 ^ (N - i)) := by
        intro i hi
        rw [mem_Icc] at hi
        rw [show N + 1 - i = (N - i) + 1 by omega, pow_succ]
        ring
      rw [sum_congr rfl hx, ← mul_sum, he, Nat.sub_self, pow_zero,
        show N + 1 - k = (N - k) + 1 by omega, pow_succ]
      ring
    · have := ha (N+1) (by simp)
      rw [show N + 1 - k = (N - k) + 1 by omega, pow_succ]
      omega

lemma period_of_digits {N : ℕ} {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ i ∈ Icc 1 N, a i = 0 ∨ a i = 4)
    (he : 5 ^ N - 1 = n ^ 2 * ∑ i ∈ Icc 1 N, a i * 5 ^ (N - i)) :
    5^N ≡ 1 [MOD 4*n^2] := by
  symm
  rw [Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide)), he]
  obtain ⟨u, v, e, hv⟩ := split_word ha N le_rfl
  simp only [Nat.sub_self, pow_zero, mul_one] at e hv
  exact ⟨u, by rw [e, show v = 0 by omega]; ring⟩

/-- Each power of five has a representative in the first open quarter. -/
theorem quarter {a : ℕ → ℕ} {N n : ℕ} (hN : 0 < N) (hn : 1 < n)
    (ha : ∀ i ∈ Icc 1 N, a i = 0 ∨ a i = 4)
    (he : 5 ^ N - 1 = n ^ 2 * ∑ i ∈ Icc 1 N, a i * 5 ^ (N - i)) (i : ℕ) :
    5 ^ i % (4 * n^2) < n^2 := by
  have h1 : 1 ≤ 5 ^ N := Nat.one_le_pow _ _ (by decide)
  have hper := period_of_digits ha he
  have hi : 5 ^ i ≡ 5 ^ (i % N) [MOD 4*n^2] := by
    have h := (hper.pow (i/N)).mul_left (5^(i%N))
    rwa [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at h
  rw [show 5 ^ i % (4*n^2) = _ from hi]
  let k := i % N
  have hk := (Nat.mod_lt i hN).le
  obtain ⟨u, v, e, hv⟩ := split_word ha k hk
  have E : 5 ^ k * 5 ^ (N - k) = 4 * n^2 * u * 5 ^ (N - k) + (n^2*v+1) := by
    rw [← pow_add, Nat.add_sub_of_le hk, show 5 ^ N = n ^ 2 *
        (∑ j ∈ Icc 1 N, a j * 5 ^ (N - j)) + 1 by omega, e]
    ring
  have hlo : 4 * n^2 * u ≤ 5 ^ k := by
    by_contra! h
    have := Nat.mul_le_mul_right (5^(N-k)) h.le
    omega
  have hhi : 5 ^ k < n^2 + 4 * n^2 * u := by
    by_contra! h
    have ht := Nat.mul_le_mul_right (5^(N-k)) h
    rw [add_mul] at ht
    have hv' := Nat.mul_le_mul_left (n^2) hv
    have hn' : 1 < n^2 := by nlinarith
    rw [Nat.mul_succ] at hv'
    omega
  have hc : 5 ^ k = 5 ^ k - 4*n^2*u + 4*n^2*u := by omega
  change 5 ^ k % (4*n^2) < n^2
  rw [hc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

variable {r M : ℕ}

/-- Lift a short congruence after any common shift, using both integer bounds. -/
lemma carry (hM : 0 < M) (h : ∀ j : ℕ, 5^j % (4*M) < M)
    (e : Fin r → ℕ) (x y : Fin r → ℕ)
    (hx : ∑ i, x i ≤ 4) (hy : ∑ i, y i ≤ 4)
    (he : ∑ i, x i * 5^(e i) ≡ ∑ i, y i * 5^(e i) [MOD 4*M]) (s : ℕ) :
    ∑ i, x i * (5^(e i+s) % (4*M)) = ∑ i, y i * (5^(e i+s) % (4*M)) := by
  have aux (f : Fin r → ℕ) :
      ∑ i, f i * (5^(e i+s) % (4*M)) ≡ (∑ i, f i * 5^(e i)) * 5^s [MOD 4*M] := by
    rw [sum_mul]
    apply Nat.ModEq.sum
    intro i _
    rw [mul_assoc, ← pow_add]
    exact Nat.ModEq.mul_left _ (Nat.mod_mod _ _)
  have small (f : Fin r → ℕ) (hf : ∑ i, f i ≤ 4) :
      ∑ i, f i * (5^(e i+s) % (4*M)) < 4*M := by
    calc
      _ ≤ ∑ i, f i * (M-1) := sum_le_sum fun i _ => Nat.mul_le_mul_left _ (by have := h (e i+s); omega)
      _ = (∑ i, f i) * (M-1) := (sum_mul ..).symm
      _ ≤ 4 * (M-1) := Nat.mul_le_mul_right _ hf
      _ < _ := by omega
  exact ((aux x).trans ((he.mul_right _).trans (aux y).symm)).eq_of_lt_of_lt
    (small x hx) (small y hy)

lemma unique_sum (hM : 0 < M) (h : ∀ j : ℕ, 5^j % (4*M) < M)
    {e : Fin r → ℕ}
    (hl : LinearIndependent ℤ (fun i => (fun s : ℕ => ((5^(e i+s) % (4*M) : ℕ) : ℤ))))
    (x y : Fin r → ℕ) (hx : ∑ i, x i ≤ 4) (hy : ∑ i, y i ≤ 4)
    (he : ∑ i, x i * 5^(e i) ≡ ∑ i, y i * 5^(e i) [MOD 4*M]) : x = y := by
  have heq : ∑ i, ((x i : ℤ) - y i) • (fun s : ℕ => ((5^(e i+s) % (4*M) : ℕ) : ℤ)) = 0 := by
    rw [sum_congr rfl (g := fun i => (x i : ℤ) • (fun s : ℕ => ((5^(e i+s) % (4*M) : ℕ) : ℤ)) -
        (y i : ℤ) • (fun s : ℕ => ((5^(e i+s) % (4*M) : ℕ) : ℤ)))
      (fun i _ => sub_smul ..), sum_sub_distrib, sub_eq_zero]
    funext s
    simp only [Finset.sum_apply, Pi.smul_apply]
    simp only [zsmul_eq_mul, Int.cast_id]
    simpa only [Nat.cast_sum, Nat.cast_mul] using
      congrArg (fun t : ℕ => (t : ℤ)) (carry hM h e x y hx hy he s)
  funext i
  have := (linearIndependent_iff'.mp hl) univ _ heq i (mem_univ _)
  omega

/-- Pack a family of balanced signed vectors into ZMod M by dividing out 4. -/
lemma packing {α : Type} (hM : 0 < M) (h : ∀ j : ℕ, 5^j % (4*M) < M)
    {e : Fin r → ℕ}
    (hl : LinearIndependent ℤ (fun i => (fun s : ℕ => ((5^(e i+s) % (4*M) : ℕ) : ℤ))))
    (S : Finset α) (a b : α → Fin r → ℕ)
    (hm : ∀ z ∈ S, ∑ i, a z i = ∑ i, b z i ∧ ∑ i, a z i ≤ 2)
    (hu : ∀ z ∈ S, ∀ w ∈ S, (∀ i, a z i + b w i = a w i + b z i) → z = w) :
    S.card ≤ M := by
  let value (x : Fin r → ℕ) : ℕ := ∑ i, x i * (5^(e i) / 4)

  have expand (x : Fin r → ℕ) :
      ∑ i, x i * 5^(e i) = 4 * value x + ∑ i, x i := by
    unfold value
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have hp := Nat.ModEq.pow (e i) (show 5 ≡ 1 [MOD 4] by decide)
    rw [one_pow] at hp
    have ht : 5^(e i) = 4 * (5^(e i) / 4) + 1 := by
      have hh : 5^(e i) % 4 = 1 := hp
      omega
    linear_combination x i * ht
  let : NeZero M := ⟨hM.ne'⟩
  let f (z : α) : ZMod M := (value (a z) : ZMod M) - (value (b z) : ZMod M)
  suffices hi : Set.InjOn f ↑S by
    simpa only [card_univ, ZMod.card] using card_le_card_of_injOn f
      (t := univ) (fun _ _ => mem_univ _) hi
  intro z hz w hw he
  have hh : (value (a z) : ZMod M) + (value (b w) : ZMod M) =
      (value (a w) : ZMod M) + (value (b z) : ZMod M) := by
    unfold f at he
    exact sub_eq_sub_iff_add_eq_add.mp he
  have hg : value (a z) + value (b w) ≡ value (a w) + value (b z) [MOD M] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact hh
  obtain ⟨hz1, hz2⟩ := hm z hz
  obtain ⟨hw1, hw2⟩ := hm w hw
  have hv (p q : Fin r → ℕ) : value (fun i => p i + q i) = value p + value q := by
    simp only [value, add_mul, sum_add_distrib]
  have hall := unique_sum hM h hl (fun i => a z i + b w i) (fun i => a w i + b z i)
    (by rw [sum_add_distrib]; omega) (by rw [sum_add_distrib]; omega) (by
      rw [expand, expand, hv, hv, sum_add_distrib, sum_add_distrib,
        hz1, hw1, add_comm (∑ i, b z i) (∑ i, b w i)]
      exact (hg.mul_left' _).add_right _)
  exact hu z hz w hw (fun i => congrFun hall i)

lemma signs {a b c d : ℕ} (ha : a = 0 ∨ b = 0) (hc : c = 0 ∨ d = 0) (h : a+d=c+b) :
    a = c ∧ b = d := by omega

set_option maxHeartbeats 530000 in
theorem rank_ineq (hM : 0 < M) (h : ∀ j : ℕ, 5^j % (4*M) < M)
    {e : Fin r → ℕ}
    (hl : LinearIndependent ℤ (fun i => (fun s : ℕ => ((5^(e i+s) % (4*M) : ℕ) : ℤ)))) :
    4 + (r*(r-1)) * (r*(r-1)+6) ≤ 4*M := by

  -- Triples record positive mass, positive support size and negative support size.
  let patterns : Finset (ℕ × ℕ × ℕ) :=
    {(0,0,0), (1,1,1), (2,1,1), (2,1,2), (2,2,1), (2,2,2)}

  let tokens (r : ℕ) : Finset ((Σ _ : ℕ × ℕ × ℕ, Σ _ : Finset (Fin r), Finset (Fin r))) :=
    patterns.sigma fun p =>
      (univ.powersetCard p.2.1).sigma fun A =>
        (univ \ A).powersetCard p.2.2

  have token_count (r : ℕ) : (tokens r).card =
      1 + r * (r-1) + r * (r-1) + r * (r-1).choose 2 +
        r.choose 2 * (r-2) + r.choose 2 * (r-2).choose 2 := by
    have aux (a b : ℕ) : (∑ A ∈ (univ : Finset (Fin r)).powersetCard a,
        ((univ \ A).powersetCard b).card) = r.choose a * (r-a).choose b := by
      rw [sum_congr rfl (g := fun _ => (r-a).choose b) (by
        intro s hs
        rw [card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ,
          Fintype.card_fin, (mem_powersetCard.mp hs).2])]
      simp
    simp only [tokens, card_sigma, aux]
    simp [patterns]
    ring

  let mult {r : ℕ} (m : ℕ) (A : Finset (Fin r)) (i : Fin r) : ℕ :=
    if i ∈ A then m+1-A.card else 0

  have mult_sum {r : ℕ} (m : ℕ) (A : Finset (Fin r)) :
      ∑ i, mult m A i = A.card * (m+1-A.card) := by
    simp [mult]

  have token_spec (z : (Σ _ : ℕ × ℕ × ℕ, Σ _ : Finset (Fin r), Finset (Fin r))) (hz : z ∈ tokens r) :
      Disjoint z.2.1 z.2.2 ∧ z.2.1.card ≤ z.1.1 ∧ z.2.2.card ≤ z.1.1 ∧
      z.1.2.1 = z.2.1.card ∧ z.1.2.2 = z.2.2.card ∧
      ∑ i, mult z.1.1 z.2.1 i = z.1.1 ∧ ∑ i, mult z.1.1 z.2.2 i = z.1.1 ∧ z.1.1 ≤ 2 := by
    rcases z with ⟨⟨m,a,b⟩, A, B⟩
    simp only [tokens, mem_sigma, mem_powersetCard] at hz
    obtain ⟨hp, ⟨_,ha⟩, hB,hb⟩ := hz
    have hd : Disjoint A B := disjoint_left.mpr fun i hi hi' => (mem_sdiff.mp (hB hi')).2 hi
    simp only [patterns, mem_insert, mem_singleton, Prod.mk.injEq] at hp
    simp only [hd, mult_sum, ha, hb]
    rcases hp with h|h|h|h|h|h <;> rcases h with ⟨rfl,rfl,rfl⟩ <;> decide

  have nz (m : ℕ) (A : Finset (Fin r)) (hm : A.card ≤ m) (i : Fin r) :
      i ∈ A ↔ 0 < mult m A i := by
    by_cases hi : i ∈ A
    · simp only [mult, if_pos hi]
      exact iff_of_true hi (by omega)
    · simp [mult, hi]
  have joint (m : ℕ) (A B : Finset (Fin r)) (hd : Disjoint A B) (i : Fin r) :
      mult m A i = 0 ∨ mult m B i = 0 := by
    by_cases hi : i ∈ A
    · exact Or.inr (if_neg (disjoint_left.mp hd hi))
    · exact Or.inl (if_neg hi)
  have token_unique
      (z : (Σ _ : ℕ × ℕ × ℕ, Σ _ : Finset (Fin r), Finset (Fin r))) (hz : z ∈ tokens r)
      (w : (Σ _ : ℕ × ℕ × ℕ, Σ _ : Finset (Fin r), Finset (Fin r))) (hw : w ∈ tokens r)
      (he : ∀ i, mult z.1.1 z.2.1 i + mult w.1.1 w.2.2 i =
        mult w.1.1 w.2.1 i + mult z.1.1 z.2.2 i) : z = w := by
    obtain ⟨dz, za, zb, za', zb', zm, _, _⟩ := token_spec z hz
    obtain ⟨dw, wa, wb, wa', wb', wm, _, _⟩ := token_spec w hw
    have pos (i : Fin r) : mult z.1.1 z.2.1 i = mult w.1.1 w.2.1 i ∧
        mult z.1.1 z.2.2 i = mult w.1.1 w.2.2 i := by
      exact signs (joint _ _ _ dz i) (joint _ _ _ dw i) (he i)
    have eqm : z.1.1 = w.1.1 := by
      rw [← zm, ← wm]
      exact sum_congr rfl (fun i _ => (pos i).1)
    have eqA : z.2.1 = w.2.1 := by
      ext i
      rw [nz _ _ za, nz _ _ wa, (pos i).1]
    have eqB : z.2.2 = w.2.2 := by
      ext i
      rw [nz _ _ zb, nz _ _ wb, (pos i).2]
    have eqp : z.1 = w.1 := by
      exact Prod.ext eqm (Prod.ext (by rw [za', wa', eqA]) (by rw [zb', wb', eqB]))
    exact Sigma.ext eqp (heq_of_eq (Sigma.ext eqA (heq_of_eq eqB)))

  have card_identity (r : ℕ) :
      4 * (tokens r).card = 4 + (r*(r-1)) * (r*(r-1)+6) := by
    rw [token_count]
    by_cases hr : r < 2
    · interval_cases r <;> decide
    apply Nat.cast_injective (R := ℚ)
    push_cast [Nat.cast_choose_two, Nat.cast_sub (show 1 ≤ r by omega),
      Nat.cast_sub (show 2 ≤ r by omega)]
    ring
  rw [← card_identity]
  apply Nat.mul_le_mul_left
  apply packing hM h hl (tokens r) (fun z => mult z.1.1 z.2.1)
    (fun z => mult z.1.1 z.2.2) _ token_unique
  intro z hz
  obtain ⟨_, _, _, _, _, h1, h2, h3⟩ := token_spec z hz
  rw [h1, h2]
  exact ⟨rfl, h3⟩

theorem rank_bound {a : ℕ → ℕ} {N n : ℕ} (hN : 0 < N) (hn : 1 < n)
    (ha : ∀ i ∈ Icc 1 N, a i = 0 ∨ a i = 4)
    (he : 5 ^ N - 1 = n ^ 2 * ∑ i ∈ Icc 1 N, a i * 5 ^ (N - i))
    {e : Fin r → ℕ}
    (hl : LinearIndependent ℤ (fun i => (fun s : ℕ => ((5^(e i+s) % (4*(n^2)) : ℕ) : ℤ)))) :
    r * (r-1) + 4 ≤ 2*n := by
  have hk := rank_ineq (by positivity) (quarter hN hn ha he) hl
  have heven : r * (r-1) = 2 * r.choose 2 := by
    by_cases h : r = 0
    · simp [h]
    apply Nat.cast_injective (R := ℚ)
    push_cast [Nat.cast_choose_two, Nat.cast_sub (show 1 ≤ r by omega)]
    ring
  by_contra! hf
  have hbad : 2*n+1 ≤ r*(r-1)+3 := by omega
  have hsq := Nat.mul_le_mul hbad hbad
  generalize r * (r-1) = u at hk hsq
  nlinarith

open Polynomial
variable {N p : ℕ}

lemma step_pow (v : ℕ → ℚ) (k i : ℕ) : ((LinearMap.funLeft ℚ ℚ Nat.succ : Module.End ℚ (ℕ → ℚ)) ^ k) v i = v (k+i) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    change ((LinearMap.funLeft ℚ ℚ Nat.succ : Module.End ℚ (ℕ → ℚ)) ^ k) v (i+1) = _
    rw [ih]
    congr 1
    omega

lemma orbit_period (h : 5^N ≡ 1 [MOD 4*M]) (i : ℕ) :
    ((5^(N+i) % (4*M) : ℕ) : ℚ) = ((5^i % (4*M) : ℕ) : ℚ) := by
  have e : 5^(N+i) ≡ 5^i [MOD 4*M] := by
    rw [pow_add]
    simpa only [one_mul] using h.mul_right (5^i)
  exact congrArg (fun t : ℕ => (t : ℚ)) e

lemma vanishing (h : 5^N ≡ 1 [MOD 4*M]) :
    aeval (LinearMap.funLeft ℚ ℚ Nat.succ : Module.End ℚ (ℕ → ℚ)) (X^N - 1 : ℚ[X])
        (fun k : ℕ => ((5^k % (4*M) : ℕ) : ℚ)) = 0 := by
  rw [map_sub, map_pow, aeval_X, map_one, LinearMap.sub_apply, Module.End.one_apply,
    sub_eq_zero]
  funext i
  exact (step_pow _ _ _).trans (orbit_period h i)

lemma at_zero (hd : p ∣ 4*M) (P : ℤ[X]) :
    ∃ u : ℤ,
      aeval (LinearMap.funLeft ℚ ℚ Nat.succ : Module.End ℚ (ℕ → ℚ)) (P.map (Int.castRingHom ℚ))
        (fun k : ℕ => ((5^k % (4*M) : ℕ) : ℚ)) 0 = (u : ℚ) ∧
      (u : ZMod p) = eval 5 (P.map (Int.castRingHom (ZMod p))) := by
  induction P using Polynomial.induction_on' with
  | add P Q ih jh =>
    obtain ⟨u, hu, hu'⟩ := ih
    obtain ⟨v, hv, hv'⟩ := jh
    refine ⟨u+v, ?_, ?_⟩
    · simp only [Polynomial.map_add, map_add, LinearMap.add_apply, Pi.add_apply,
        hu, hv, Int.cast_add]
    · rw [Polynomial.map_add, eval_add, Int.cast_add, hu', hv']
  | monomial i a =>
    refine ⟨a * ((5^i % (4*M) : ℕ) : ℤ), ?_, ?_⟩
    · simp only [map_monomial, aeval_monomial, Module.End.mul_apply,
        Module.algebraMap_end_apply, Pi.smul_apply, step_pow, add_zero,
        Int.cast_mul, Int.cast_natCast, smul_eq_mul, Int.coe_castRingHom]
    · have he : ((5^i % (4*M) : ℕ) : ZMod p) = 5^i := by
        have e : 5^i % (4*M) ≡ 5^i [MOD p] := Nat.ModEq.of_dvd hd (Nat.mod_mod _ _)
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using
          (ZMod.natCast_eq_natCast_iff _ _ _).mpr e
      simp only [map_monomial, eval_monomial, Int.cast_mul,
        Int.cast_natCast, Int.coe_castRingHom, he]

lemma annul_coprime (P U V : ℚ[X]) (hc : IsCoprime V P)
    (ha : aeval (LinearMap.funLeft ℚ ℚ Nat.succ : Module.End ℚ (ℕ → ℚ)) P
        (fun k : ℕ => ((5^k % (4*M) : ℕ) : ℚ)) = 0)
    (hb : aeval (LinearMap.funLeft ℚ ℚ Nat.succ : Module.End ℚ (ℕ → ℚ)) (U*V)
        (fun k : ℕ => ((5^k % (4*M) : ℕ) : ℚ)) = 0) :
    aeval (LinearMap.funLeft ℚ ℚ Nat.succ : Module.End ℚ (ℕ → ℚ)) U
        (fun k : ℕ => ((5^k % (4*M) : ℕ) : ℚ)) = 0 := by
  obtain ⟨s, t, h⟩ := hc
  have e : U = s*(U*V) + (U*t)*P := by
    calc
      U = U * (s*V + t*P) := by rw [h, mul_one]
      _ = _ := by ring
  conv_lhs => rw [e, map_add, map_mul, map_mul (aeval (LinearMap.funLeft ℚ ℚ Nat.succ : Module.End ℚ (ℕ → ℚ))) (U*t) P,
    LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, hb, ha, map_zero,
    map_zero, zero_add]

/-- Keep just the cyclotomic factors of the period polynomial dividing P.
Their product still annihilates the stream by Bézout. Its integral coefficients
let us evaluate at 5 modulo p, forcing at least one factor to vanish. -/
lemma detected_factor (hN : 0 < N) (h : 5^N ≡ 1 [MOD 4*M]) [Fact p.Prime]
    (hd : p ∣ 4*M) (P : ℚ[X])
    (ha : aeval (LinearMap.funLeft ℚ ℚ Nat.succ : Module.End ℚ (ℕ → ℚ)) P
        (fun k : ℕ => ((5^k % (4*M) : ℕ) : ℚ)) = 0) :
    ∃ i ∈ N.divisors, cyclotomic i ℚ ∣ P ∧ eval 5 (cyclotomic i (ZMod p)) = 0 := by
  classical
  let S := N.divisors.filter fun i => cyclotomic i ℚ ∣ P
  let J := N.divisors.filter fun i => ¬cyclotomic i ℚ ∣ P
  have hc : IsCoprime (∏ i ∈ J, cyclotomic i ℚ) P := by
    apply IsCoprime.prod_left
    intro i hi
    obtain ⟨hi, hi'⟩ := mem_filter.mp hi
    have hip := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hi).1 hN
    exact (cyclotomic.irreducible_rat hip).coprime_iff_not_dvd.mpr hi'
  have hprod : (∏ i ∈ S, cyclotomic i ℚ) * ∏ i ∈ J, cyclotomic i ℚ = X^N - 1 := by
    unfold S J
    rw [prod_filter_mul_prod_filter_not, prod_cyclotomic_eq_X_pow_sub_one hN]
  have hu := annul_coprime P (∏ i ∈ S, cyclotomic i ℚ) _ hc ha (by rw [hprod]; exact vanishing h)
  obtain ⟨u, hu₁, hu₂⟩ := at_zero hd (∏ i ∈ S, cyclotomic i ℤ)
  simp only [Polynomial.map_prod, map_cyclotomic, hu, Pi.zero_apply] at hu₁ hu₂
  have hz : u = 0 := by exact_mod_cast hu₁.symm
  rw [hz, Int.cast_zero, eval_prod] at hu₂
  obtain ⟨i, hi, he⟩ := prod_eq_zero_iff.mp hu₂.symm
  exact ⟨i, (mem_filter.mp hi).1, (mem_filter.mp hi).2, he⟩

/-- Sum an operator over one period. Each shift has the same total. -/
lemma mean (h : 5^N ≡ 1 [MOD 4*M]) (P : ℚ[X]) :
    (∑ j ∈ range N, aeval (LinearMap.funLeft ℚ ℚ Nat.succ : Module.End ℚ (ℕ → ℚ)) P
        (fun k : ℕ => ((5^k % (4*M) : ℕ) : ℚ)) j) =
      eval 1 P * ∑ j ∈ range N, ((5^j % (4*M) : ℕ) : ℚ) := by
  have aux (i : ℕ) : ∑ j ∈ range N, ((5^(i+j) % (4*M) : ℕ) : ℚ) = ∑ j ∈ range N, ((5^j % (4*M) : ℕ) : ℚ) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have ht := sum_range_succ' (fun j => ((5^(i+j) % (4*M) : ℕ) : ℚ)) N
      rw [sum_range_succ, ih, Nat.add_zero, Nat.add_comm i N, orbit_period h] at ht
      simpa only [Nat.succ_add, ← Nat.add_succ] using (add_right_cancel ht).symm
  induction P using Polynomial.induction_on' with
  | add P Q ih jh =>
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, sum_add_distrib, ih, jh,
      eval_add, add_mul]
  | monomial i a =>
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply,
      Pi.smul_apply, step_pow, smul_eq_mul, ← mul_sum, aux, eval_monomial,
      one_pow, mul_one]

lemma at_one (hM : 0 < M) (hN : 0 < N) (h : 5^N ≡ 1 [MOD 4*M]) (P : ℚ[X])
    (ha : aeval (LinearMap.funLeft ℚ ℚ Nat.succ : Module.End ℚ (ℕ → ℚ)) P
        (fun k : ℕ => ((5^k % (4*M) : ℕ) : ℚ)) = 0) : eval 1 P = 0 := by
  have hp : 0 < ∑ j ∈ range N, ((5^j % (4*M) : ℕ) : ℚ) := by
    apply sum_pos' (fun j _ => by positivity)
    exact ⟨0, mem_range.mpr hN, by simp [Nat.mod_eq_of_lt (show 1 < 4*M by omega)]⟩
  have hs := mean h P
  rw [ha] at hs
  simp only [Pi.zero_apply, sum_const_zero] at hs
  exact (mul_eq_zero.mp hs.symm).resolve_right hp.ne'

lemma order_degree (hM : 0 < M) (hN : 0 < N) (h : 5^N ≡ 1 [MOD 4*M])
    [hp : Fact p.Prime] (hp' : 2 < p) (hd : p ∣ 4*M)
    (P : ℚ[X])
    (ha : aeval (LinearMap.funLeft ℚ ℚ Nat.succ : Module.End ℚ (ℕ → ℚ)) P
        (fun k : ℕ => ((5^k % (4*M) : ℕ) : ℚ)) = 0) (hn : P ≠ 0) :
    (orderOf (5 : ZMod p)).totient < P.natDegree := by
  obtain ⟨i, hi, hdiv, he⟩ := detected_factor hN h hd P ha
  have hip := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hi).1 hN
  have hi1 : i ≠ 1 := by
    intro heq
    rw [heq, cyclotomic_one, eval_sub, eval_X, eval_one] at he
    have h4 : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp (by
      rw [show ((4 : ℕ) : ZMod p) = 5 - 1 by norm_num]
      exact he)
    have h2 : p ∣ 2 := (hp.out.dvd_of_dvd_pow (show p ∣ 2^2 from h4))
    have := Nat.le_of_dvd (by decide : 0 < 2) h2
    omega
  have he1 : eval 1 (cyclotomic i ℚ) ≠ 0 := by
    intro hh
    let : NeZero (i : ℚ) := ⟨by positivity⟩
    have ht : IsPrimitiveRoot (1 : ℚ) i := isRoot_cyclotomic_iff.mp hh
    exact hi1 (ht.eq_orderOf.trans orderOf_one)
  have he5 : (5 : ZMod p)^i = 1 := by
    have hr := eval_eq_zero_of_dvd_of_eval_eq_zero
      (cyclotomic.dvd_X_pow_sub_one i (ZMod p)) he
    rwa [eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero] at hr
  have hl := Nat.le_of_dvd (Nat.totient_pos.mpr hip)
    (Nat.totient_dvd_of_dvd (orderOf_dvd_of_pow_eq_one he5))
  have hz := at_one hM hN h P ha
  obtain ⟨Q, rfl⟩ := hdiv
  have hQ : Q ≠ 0 := right_ne_zero_of_mul hn
  rw [eval_mul] at hz
  have hdq : X - C (1 : ℚ) ∣ Q := dvd_iff_isRoot.mpr ((mul_eq_zero.mp hz).resolve_left he1)
  have hq := natDegree_le_of_dvd hdq hQ
  rw [natDegree_X_sub_C] at hq
  rw [natDegree_mul (cyclotomic.monic _ _).ne_zero hQ, natDegree_cyclotomic]
  omega

lemma order_independent (hM : 0 < M) (hN : 0 < N) (h : 5^N ≡ 1 [MOD 4*M])
    [Fact p.Prime] (hp' : 2 < p) (hd : p ∣ 4*M) :
    LinearIndependent ℤ (fun i : Fin ((orderOf (5 : ZMod p)).totient + 1) => (fun s : ℕ => ((5^(i.val+s) % (4*M) : ℕ) : ℤ))) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  let P : ℚ[X] := ∑ i, monomial i.val (g i : ℚ)
  have ha : aeval (LinearMap.funLeft ℚ ℚ Nat.succ : Module.End ℚ (ℕ → ℚ)) P
        (fun k : ℕ => ((5^k % (4*M) : ℕ) : ℚ)) = 0 := by
    funext s
    have hu := congrFun hg s
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hu
    simp only [zsmul_eq_mul, Int.cast_id] at hu
    simp only [P, map_sum, LinearMap.sum_apply, aeval_monomial, Module.End.mul_apply,
      Module.algebraMap_end_apply, Finset.sum_apply, Pi.smul_apply, step_pow, smul_eq_mul,
      Pi.zero_apply]
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_zero] using
      congrArg (fun u : ℤ => (u : ℚ)) hu
  have hzero : P = 0 := by
    by_contra hne
    exact (order_degree hM hN h hp' hd P ha hne).not_ge
      (natDegree_sum_le_of_forall_le _ _ fun i _ =>
        (natDegree_monomial_le _).trans (Nat.le_of_lt_succ i.isLt))
  have he := congrArg (fun Q : ℚ[X] => Q.coeff j.val) hzero
  simpa [P, finsetSum_coeff, coeff_monomial, Fin.val_inj] using he

theorem order_bound {a : ℕ → ℕ} {n : ℕ} (hN : 0 < N) (hn : 1 < n)
    (ha : ∀ i ∈ Icc 1 N, a i = 0 ∨ a i = 4)
    (he : 5 ^ N - 1 = n ^ 2 * ∑ i ∈ Icc 1 N, a i * 5 ^ (N - i))
    [Fact p.Prime] (hp : 2 < p) (hd : p ∣ n) :
    let u := (orderOf (5 : ZMod p)).totient
    (u+1)*u+4 ≤ 2*n := by
  have hl := order_independent (show 0 < n^2 by positivity) hN
    (period_of_digits ha he) hp (dvd_mul_of_dvd_right (dvd_pow hd (by decide : 2 ≠ 0)) _)
  exact rank_bound hN hn ha he (e := fun i => i.val) hl

variable {q x t n : ℕ}

/-- A square-zero offset would induce an arithmetic progression of residues
with ordinary integer addition, impossible in a bounded interval. -/
lemma no_lift (hM : 1 < M) (hs : ∀ i : ℕ, 5^i % (4*M) < M)
    (hd : 4*M ∣ (5^t-1)^2) : 5^t ≡ 1 [MOD 4*M] := by
  have add (k : ℕ) : 5^(t*(k+1)) % (4*M) + 1 = 5^t % (4*M) + 5^(t*k) % (4*M) := by
    have h1 : 1 ≤ 5^t := Nat.one_le_pow _ _ (by decide)
    have h2 : 1 ≤ 5^(t*k) := Nat.one_le_pow _ _ (by decide)
    have he : 5^(t*(k+1)) + 1 = 5^t + 5^(t*k) + (5^t-1)*(5^(t*k)-1) := by
      rw [Nat.mul_succ, pow_add]
      nlinarith [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2,
        congrArg₂ Nat.mul (Nat.sub_add_cancel h2) (Nat.sub_add_cancel h1)]
    have hv := Nat.pow_sub_one_dvd_pow_sub_one 5 (dvd_mul_right t k)
    rw [pow_two] at hd
    have hz := Nat.modEq_zero_iff_dvd.mpr (dvd_trans hd (Nat.mul_dvd_mul_left (5^t-1) hv))
    have hc : 5^(t*(k+1)) + 1 ≡ 5^t + 5^(t*k) [MOD 4*M] := by
      rw [he]
      simpa using hz.add_left (5^t + 5^(t*k))
    have hr (i : ℕ) : 5^i % (4*M) ≡ 5^i [MOD 4*M] := Nat.mod_mod _ _
    have hu := ((hr _).add_right 1).trans (hc.trans ((hr _).add (hr _)).symm)
    exact hu.eq_of_lt_of_lt (by have := hs (t*(k+1)); omega)
      (by have := hs t; have := hs (t*k); omega)
  have all (k : ℕ) : 5^(t*k) % (4*M) + k = k * (5^t % (4*M)) + 1 := by
    induction k with
    | zero => simp [Nat.mod_eq_of_lt (by omega : 1 < 4*M)]
    | succ k ih =>
      rw [Nat.succ_mul k]
      have := add k
      omega
  have hh := all M
  have hl := hs (t*M)
  have he : 5^t % (4*M) = 1 := by
    by_cases he : 5^t % (4*M) < 2
    · interval_cases w : 5^t % (4*M)
      · rw [mul_zero] at hh
        omega
      · rfl
    · have := Nat.mul_le_mul_left M (le_of_not_gt he)
      omega
  exact he.trans (Nat.mod_eq_of_lt (by omega : 1 < 4*M)).symm

lemma val_prime (hp : p.Prime) (hq : q.Prime) : padicValNat p q ≤ 1 := by
  by_cases ht : p ∣ q
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hq).mp ht
    rw [padicValNat.self hp.one_lt]
  · rw [padicValNat.eq_zero_of_not_dvd ht]
    decide

lemma val_lift (hx : 1 < x) (hx4 : 4 ∣ x-1) (hq : q.Prime)
    [hp : Fact p.Prime] (hp' : p ∣ x-1) :
    padicValNat p (x^q-1) ≤ 2*padicValNat p (x-1) := by
  have hx0 : ¬p ∣ x := by
    intro h
    have : p ∣ 1 := by
      have he := Nat.dvd_sub h hp'
      rwa [Nat.sub_sub_self hx.le] at he
    exact hp.out.not_dvd_one this
  have hh := val_prime hp.out hq
  rcases hp.out.eq_two_or_odd with h2|ho
  · subst p
    have hv : 2 ≤ padicValNat 2 (x-1) :=
      (padicValNat_dvd_iff_le (by omega : x-1 ≠ 0)).mp hx4
    have hv' : padicValNat 2 (x+1) < 2 := by
      by_contra! hb
      have he := (padicValNat_dvd_iff_le (by omega : x+1 ≠ 0)).mpr hb
      change 4 ∣ x+1 at he
      omega
    have hq2 : 0 < 2*q := by have := hq.pos; omega
    have hxq : 1 < x^(2*q) := one_lt_pow₀ hx hq2.ne'
    have hle := (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hxq)).mp
      (dvd_trans (pow_padicValNat_dvd : 2 ^ padicValNat 2 (x^q-1) ∣ x^q-1)
        (Nat.pow_sub_one_dvd_pow_sub_one x (dvd_mul_left q 2)))
    have h2q := padicValNat.pow_two_sub_one hx hx0 hq2.ne' (even_two_mul q)
    rw [padicValNat.mul (by decide : 2 ≠ 0) hq.ne_zero, padicValNat.self (by decide : 1 < 2)] at h2q
    omega
  · have hodd : Odd p := Nat.odd_iff.mpr ho
    have hu := padicValNat.pow_sub_pow hodd hx hp' hx0 hq.ne_zero
    rw [one_pow] at hu
    have hv : 1 ≤ padicValNat p (x-1) :=
      (padicValNat_dvd_iff_le (by omega : x-1 ≠ 0)).mp (by rwa [pow_one])
    omega

lemma five_mod_four (i : ℕ) : 4 ∣ 5^i-1 := by
  apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp
  simpa only [one_pow] using Nat.ModEq.pow i (show 1 ≡ 5 [MOD 4] by decide)

lemma ord_iff (a i : ℕ) : orderOf (5 : ZMod a) ∣ i ↔ 5^i ≡ 1 [MOD a] := by
  rw [orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_natCast_iff]
  push_cast
  rfl

/-- If a prime part of the period is invisible modulo every odd prime, the
corresponding power of five is a square-zero perturbation of one. -/
lemma square_zero (ht : 0 < t) (hq : q.Prime)
    (hr : 5^(t*q) ≡ 1 [MOD 4*n^2])
    (hall : ∀ p : ℕ, p.Prime → 2 < p → p ∣ n → orderOf (5 : ZMod p) ∣ t) :
    4*n^2 ∣ (5^t - 1)^2 := by
  have hx : 1 < (5:ℕ)^t := one_lt_pow₀ (by decide) ht.ne'
  have hxq : 1 < ((5:ℕ)^t)^q := one_lt_pow₀ hx hq.ne_zero
  rw [pow_mul] at hr
  have hd := (Nat.modEq_iff_dvd' hxq.le).mp hr.symm
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp he
  rcases k with _|k
  · simp
  let : Fact p.Prime := ⟨hp⟩
  have hp' : p ∣ 4*n^2 := (dvd_pow_self p (Nat.succ_ne_zero k)).trans he
  have hp1 : p ∣ 5^t-1 := by
    rcases (hp.dvd_mul.mp hp') with h4|hn
    · exact h4.trans (five_mod_four t)
    by_cases h2 : p = 2
    · subst p
      exact (by decide : 2 ∣ 4).trans (five_mod_four t)
    have hb := hp.two_le
    have h := (ord_iff p t).mp (hall p hp (by omega) (hp.dvd_of_dvd_pow hn))
    exact (Nat.modEq_iff_dvd' hx.le).mp h.symm
  rw [padicValNat_dvd_iff_le (pow_ne_zero _ (Nat.sub_ne_zero_of_lt hx)), padicValNat.pow]
  exact ((padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hxq)).mp (he.trans hd)).trans
    (val_lift hx (five_mod_four t) hq hp1)

theorem witness (hn : 1 < n) (hs : ∀ i : ℕ, 5^i % (4*n^2) < n^2)
    (hN : 0 < N) (hord : orderOf (5 : ZMod (4*n^2)) = N)
    (hq : q.Prime) (hd : q ∣ N) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ∣ n ∧ ¬orderOf (5 : ZMod p) ∣ N / q := by
  by_contra! h
  have ht := Nat.div_pos (Nat.le_of_dvd hN hd) hq.pos
  have hr : 5^(N/q*q) ≡ 1 [MOD 4*n^2] := by
    rw [Nat.div_mul_cancel hd, ← ord_iff, hord]
  have hx := no_lift (show 1 < n^2 by nlinarith) hs (square_zero ht hq hr h)
  rw [← ord_iff, hord] at hx
  exact (Nat.div_lt_self hN hq.one_lt).not_ge (Nat.le_of_dvd ht hx)

/-- A second obstruction for a mixed period. If two proper local periods
are coprime and their respective moduli multiply to D, CRT on the periods
gives a and b as below. The resulting two residues cannot add up to six. -/
lemma no_crossing (hn : 1 < n) (hs : ∀ i : ℕ, 5^i % (4*n^2) < n^2)
    (hord : orderOf (5 : ZMod (4*n^2)) = N)
    (a b : ℕ) (ha : 0 < a) (ha' : a < N) (hb : 0 < b) (hb' : b < N)
    (hab : a+b = N+1) :
    ¬ 4*n^2 ∣ (5^a-1)*(5^b-1) := by
  intro hd
  have lower (i : ℕ) (hi : 0 < i) (hi' : i < N) : 5 ≤ 5^i % (4*n^2) := by
    have hm : 5^i % (4*n^2) % 4 = 1 := by
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 4 (n^2))]
      have := Nat.ModEq.pow i (show 5 ≡ 1 [MOD 4] by decide)
      rw [one_pow] at this
      exact this
    have hne : 5^i % (4*n^2) ≠ 1 := by
      intro he
      have hbig : 1 < 4*n^2 := by nlinarith
      have hiN : 5^i ≡ 1 [MOD 4*n^2] :=
        he.trans (Nat.mod_eq_of_lt hbig).symm
      rw [← ord_iff, hord] at hiN
      exact hi'.not_ge (Nat.le_of_dvd hi hiN)
    omega
  have hp : 5^N ≡ 1 [MOD 4*n^2] := by rw [← ord_iff, hord]
  have h1 : 1 ≤ 5^a := Nat.one_le_pow _ _ (by decide)
  have h2 : 1 ≤ 5^b := Nat.one_le_pow _ _ (by decide)
  have hx : 5^(N+1)+1 = 5^a + 5^b + (5^a-1)*(5^b-1) := by
    rw [← hab, pow_add]
    nlinarith [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2,
      congrArg₂ Nat.mul (Nat.sub_add_cancel h1) (Nat.sub_add_cancel h2)]
  have he : 5^(N+1)+1 ≡ 5^a+5^b [MOD 4*n^2] := by
    rw [hx]
    simpa using (Nat.modEq_zero_iff_dvd.mpr hd).add_left (5^a+5^b)
  have hu : 5^(N+1)+1 ≡ 6 [MOD 4*n^2] := by
    rw [pow_succ]
    exact (hp.mul_right 5).add_right 1
  have hr (i : ℕ) : 5^i % (4*n^2) ≡ 5^i [MOD 4*n^2] := Nat.mod_mod _ _
  have ht := ((hr a).add (hr b)).trans (he.symm.trans hu)
  have ht' := ht.eq_of_lt_of_lt (by have := hs a; have := hs b; omega) (by nlinarith)
  have := lower a ha ha'
  have := lower b hb hb'
  omega

/-- A single odd prime detects the entire period. In particular p² divides 5^h−1. -/
def H1 : Prop :=
  ∀ n p : ℕ, 1000 < n → p.Prime → 2 < p → p ∣ n →
    let h := orderOf (5 : ZMod p)
    1 < h → 5^h ≡ 1 [MOD 4*n^2] →
    (h.totient+1)*h.totient+4 ≤ 2*n →
    ∃ i < h, n^2 ≤ 5^i % (4*n^2)

/-- Several proper local orders are needed. Each maximal prime power of h
must occur in full in at least one of them. -/
def H2 : Prop :=
  ∀ n h : ℕ, 1000 < n → 1 < h → 5^h ≡ 1 [MOD 4*n^2] →
    (∀ p : ℕ, p.Prime → 2 < p → p ∣ n →
      let d := orderOf (5 : ZMod p)
      d ∣ h ∧ d < h ∧ (d.totient+1)*d.totient+4 ≤ 2*n) →
    (∀ q : ℕ, q.Prime → q ∣ h →
      ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ∣ n ∧ ¬orderOf (5 : ZMod p) ∣ h/q) →
    (∀ a b : ℕ, 0 < a → a < h → 0 < b → b < h → a+b = h+1 →
      ¬ 4*n^2 ∣ (5^a-1)*(5^b-1)) →
    ∃ i < h, n^2 ≤ 5^i % (4*n^2)

theorem main : H1 → H2 → OMA.R_mo_501888_R1.H2 := by
  intro one many N n a hN hn ha he
  have hn' : 1 < n := by omega
  have hs := quarter hN hn' ha he
  let h := orderOf (5 : ZMod (4*n^2))
  have hpos : 0 < h := Nat.pos_of_dvd_of_pos
    ((ord_iff _ _).mpr (period_of_digits ha he)) hN
  have hr : 5^h ≡ 1 [MOD 4*n^2] := (ord_iff _ _).mp dvd_rfl
  have hh : 1 < h := by
    by_contra! hb
    rw [show h = 1 by omega, pow_one] at hr
    have hd := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 5)).mp hr.symm
    have hl : 4*n^2 ≤ 4 := Nat.le_of_dvd (by decide : 0 < 5-1) hd
    nlinarith
  have bound (p : ℕ) (hp : p.Prime) (hp' : 2 < p) (hd : p ∣ n) :
      let u := (orderOf (5 : ZMod p)).totient
      (u+1)*u+4 ≤ 2*n := by
    let : Fact p.Prime := ⟨hp⟩
    exact order_bound hN hn' ha he hp' hd
  by_cases single : ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ∣ n ∧ orderOf (5 : ZMod p) = h
  · obtain ⟨p,hp,hp',hd,hph⟩ := single
    have ho := one n p hn hp hp' hd
    dsimp only at ho
    obtain ⟨i,_,hi⟩ := ho (hph.symm ▸ hh) (hph.symm ▸ hr) (bound p hp hp' hd)
    exact (hs i).not_ge hi
  have hall (p : ℕ) (hp : p.Prime) (hp' : 2 < p) (hd : p ∣ n) :
      let d := orderOf (5 : ZMod p)
      d ∣ h ∧ d < h ∧ (d.totient+1)*d.totient+4 ≤ 2*n := by
    have hdiv := (ord_iff p h).mpr
      (hr.of_dvd (dvd_mul_of_dvd_right (dvd_pow hd (by decide : 2 ≠ 0)) _))
    refine ⟨hdiv, lt_of_le_of_ne (Nat.le_of_dvd hpos hdiv) ?_, bound p hp hp' hd⟩
    exact fun heq => single ⟨p,hp,hp',hd,heq⟩
  obtain ⟨i,_,hi⟩ := many n h hn hh hr hall (fun _ hq hd => witness hn' hs hpos rfl hq hd)
    (no_crossing hn' hs rfl)
  exact (hs i).not_ge hi

end OMA.R_mo_501888_R1_H2_R1
