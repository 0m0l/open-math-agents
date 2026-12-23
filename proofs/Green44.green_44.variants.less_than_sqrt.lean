import FormalConjectures.GreensOpenProblems.«44»

/-!
Iterated interval-averaging second-moment sieve for Green's Problem 44.
-/

noncomputable section
open Finset

private def avg (H : ℕ) (f : ℤ → ℝ) (x : ℤ) : ℝ := (∑ t ∈ range H, f (x - t)) / H

private def smooth (H : ℕ) : ℕ → (ℤ → ℝ) → ℤ → ℝ
  | 0, f => f
  | k + 1, f => smooth H k (avg H f)

private lemma avg_le {H : ℕ} (hH : 0 < H) {f : ℤ → ℝ} {B : ℝ} (hf : ∀ x, f x ≤ B) (x : ℤ) :
    avg H f x ≤ B :=
  (div_le_iff₀ (by exact_mod_cast hH : (0 : ℝ) < H)).mpr
    (by simpa [mul_comm] using sum_le_sum (s := range H) fun t _ => hf (x - t))

private lemma smooth_le {H : ℕ} (hH : 0 < H) :
    ∀ k (f : ℤ → ℝ) {B : ℝ}, (∀ x, f x ≤ B) → ∀ x, smooth H k f x ≤ B
  | 0, _, _, hf, x => hf x
  | k + 1, _, _, hf, x => smooth_le hH k _ (avg_le hH hf) x

private lemma smooth_sum {ι : Type*} (s : Finset ι) (H : ℕ) :
    ∀ k (g : ι → ℤ → ℝ) (x : ℤ),
      smooth H k (fun y => ∑ i ∈ s, g i y) x = ∑ i ∈ s, smooth H k (g i) x
  | 0, _, _ => rfl
  | k + 1, g, x => by
    have ha : avg H (fun y => ∑ i ∈ s, g i y) = fun y => ∑ i ∈ s, avg H (g i) y := by
      funext y; simp only [avg, ← sum_div, sum_comm (s := range H) (t := s)]
    rw [smooth, ha, smooth_sum s H k]; rfl

private lemma smooth_small {q H : ℕ} (hq : 0 < q) (hH : 3 * q ≤ H) :
    ∀ k (f : ℤ → ℝ) (B : ℝ), (∀ x, ∑ t ∈ range q, f (x - t) = 0) →
      (∀ x, |f x| ≤ B) → ∀ x, |smooth H k f x| ≤ B / 3 ^ k
  | 0, _, _, _, hf, x => by simpa [smooth] using hf x
  | k + 1, f, B, hzb, hf, x => by
    have hzb' (y : ℤ) : ∑ t ∈ range q, avg H f (y - t) = 0 := by
      simp only [avg, ← sum_div, sum_comm (s := range q) (t := range H)]
      refine div_eq_zero_iff.mpr (.inl (sum_eq_zero fun t _ => ?_))
      simpa [sub_sub, add_comm] using hzb (y - t)
    have hmul (l : ℕ) (y : ℤ) : ∑ t ∈ range (l * q), f (y - t) = 0 := by
      induction l with
      | zero => simp
      | succ l ih =>
        rw [Nat.succ_mul, sum_range_add, ih, zero_add]
        simpa [sub_add_eq_sub_sub] using hzb (y - ↑(l * q))
    have havg (y : ℤ) : |avg H f y| ≤ B / 3 := by
      have hHp : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
      have hB : 0 ≤ B := (abs_nonneg _).trans (hf 0)
      have he : ∑ t ∈ range H, f (y - t) = ∑ t ∈ range (H % q), f (y - ↑(H / q * q + t)) := by
        conv_lhs => rw [← Nat.div_add_mod H q, Nat.mul_comm q, sum_range_add, hmul, zero_add]
      rw [avg, abs_div, abs_of_pos hHp, div_le_iff₀ hHp, he]
      have hq' : (3 : ℝ) * (H % q : ℕ) ≤ H := by
        exact_mod_cast (show 3 * (H % q) ≤ H by have := Nat.mod_lt H hq; omega)
      calc |∑ t ∈ range (H % q), f (y - ↑(H / q * q + t))|
          ≤ ∑ t ∈ range (H % q), |f (y - ↑(H / q * q + t))| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ range (H % q), B := sum_le_sum fun _ _ => hf _
        _ = (H % q : ℕ) * B := by simp
        _ ≤ B / 3 * H := by nlinarith
    simpa [smooth, pow_succ', ← div_mul_eq_div_div] using
      smooth_small hq hH k (avg H f) (B / 3) hzb' havg x

private lemma mass_le {H : ℕ} (hH : 0 < H) :
    ∀ (k : ℕ) (f : ℤ → ℝ), (∀ x, 0 ≤ f x) → ∀ (N : ℕ),
      (∑ x ∈ Icc 1 N, f (x : ℤ)) ≤ ∑ x ∈ Icc 1 (N + k * H), smooth H k f (x : ℤ)
  | 0, _, _, _ => by simp [smooth]
  | k + 1, f, hf, N => by
    have h1 : (∑ x ∈ Icc 1 N, f (x : ℤ)) ≤ ∑ x ∈ Icc 1 (N + H), avg H f (x : ℤ) := by
      simp only [avg, ← sum_div, sum_comm (t := range H)]
      refine (le_div_iff₀ (by exact_mod_cast hH : (0 : ℝ) < H)).mpr ?_
      calc (∑ x ∈ Icc 1 N, f x) * H = ∑ _ ∈ range H, ∑ x ∈ Icc 1 N, f x := by simp [mul_comm]
        _ ≤ ∑ t ∈ range H, ∑ x ∈ Icc 1 (N + H), f ((x : ℤ) - t) := sum_le_sum fun t ht => by
            have hsub : (Icc 1 N).image (· + t) ⊆ Icc 1 (N + H) := fun y hy => by
              obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
              rw [mem_Icc] at hz ⊢; have := mem_range.mp ht; omega
            have hinj : ∀ a ∈ Icc 1 N, ∀ b ∈ Icc 1 N, a + t = b + t → a = b := fun _ _ _ _ h => by omega
            calc ∑ x ∈ Icc 1 N, f x = ∑ y ∈ (Icc 1 N).image (· + t), f ((y : ℤ) - t) := by
                  rw [sum_image hinj]; refine sum_congr rfl fun z _ => by push_cast; ring_nf
              _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hf _
    have hnn (y : ℤ) : 0 ≤ avg H f y := div_nonneg (sum_nonneg fun _ _ => hf _) (Nat.cast_nonneg _)
    simpa [smooth, Nat.succ_mul, Nat.add_assoc, Nat.add_comm H] using
      h1.trans (mass_le hH k (avg H f) hnn (N + H))

theorem OMA.solution : type_of% @Green44.green_44.variants.less_than_sqrt := by
  classical
  intro N p A
  dsimp only
  intro hp hm hN hA
  let pick (i : Fin 900) : Fin 1000 := ⟨100 + i.val, by omega⟩
  have hlarge (i : Fin 900) : 5 ≤ p (pick i) := by
    have h0 := (hp 0).two_le
    have h1 := hm (show (0 : Fin 1000) < 1 by decide)
    have h2 := hm (show (1 : Fin 1000) < 2 by decide)
    have h3 := hm (show (2 : Fin 1000) < pick i from by change 2 < 100 + i.val; omega)
    omega
  let score {q : ℕ} (S : Finset (ZMod q)) (z : ZMod q) : ℝ :=
    1 - if z ∈ S then (q : ℝ) / S.card else 0
  let g (i : Fin 900) (y : ℤ) : ℝ := score (A (pick i)) (y : ZMod (p (pick i)))
  have hg (i : Fin 900) (y : ℤ) : |g i y| ≤ 3 / 2 := by
    dsimp [g, score]; split_ifs
    · have h5 := hlarge i; have ha := hA (pick i)
      have hc : (0 : ℝ) < (A (pick i)).card := by exact_mod_cast (by omega : 0 < (A (pick i)).card)
      have hu : (2 : ℝ) * p (pick i) ≤ 5 * (A (pick i)).card := by
        exact_mod_cast (by omega : 2 * p (pick i) ≤ 5 * (A (pick i)).card)
      rw [abs_le]
      exact ⟨by linarith [(div_le_iff₀ hc).mpr (by linarith : (p (pick i) : ℝ) ≤ 5 / 2 * (A (pick i)).card)],
        by linarith [div_nonneg (Nat.cast_nonneg (p (pick i)) : (0 : ℝ) ≤ p (pick i)) hc.le]⟩
    · norm_num
  have hprod (i j : Fin 900) (y : ℤ) : |g i y * g j y| ≤ 9 / 4 := by
    rw [abs_mul]; nlinarith [hg i y, hg j y, abs_nonneg (g i y), abs_nonneg (g j y)]
  have hNpos : 0 < N := by
    have := (hp 999).pos; nlinarith
  have hzb (i j : Fin 900) (hne : i ≠ j) :
      ∃ q, 0 < q ∧ q ≤ N ∧ ∀ x : ℤ, ∑ t ∈ range q, g i (x - t) * g j (x - t) = 0 := by
    let a := p (pick i); let b := p (pick j)
    have ha : a.Prime := hp _; have hb : b.Prime := hp _
    let : NeZero a := ⟨ha.ne_zero⟩; let : NeZero b := ⟨hb.ne_zero⟩
    have hab : a ≠ b := fun h => hne (Fin.ext (by have := congrArg Fin.val (hm.injective h); dsimp [pick] at this; omega))
    have hcop : a.Coprime b := (Nat.coprime_primes ha hb).mpr hab
    have hle (k : Fin 900) : p (pick k) ≤ p 999 := hm.monotone (Fin.le_last _)
    refine ⟨a * b, Nat.mul_pos ha.pos hb.pos, (Nat.mul_le_mul (hle i) (hle j)).trans (by simpa [sq] using hN.le), fun x => ?_⟩
    let e := (ZMod.finEquiv (a * b)).toEquiv.trans ((Equiv.subLeft (x : ZMod (a * b))).trans (ZMod.chineseRemainder hcop).toEquiv)
    let F (z : ZMod a × ZMod b) : ℝ := score (A (pick i)) z.1 * score (A (pick j)) z.2
    have hfin (m : Fin (a * b)) : ZMod.finEquiv (a * b) m = (m.val : ZMod (a * b)) := by
      have aux : ∀ (n : ℕ) [NeZero n] (k : Fin n), ZMod.finEquiv n k = (k.val : ZMod n) := by
        rintro (_ | n) hn k
        · exact absurd rfl hn.out
        · exact (ZMod.natCast_zmod_val (n := n + 1) k).symm
      exact aux (a * b) m
    have hBne : ((A (pick j)).card : ℝ) ≠ 0 := by
      have := hA (pick j); have := hlarge j; exact_mod_cast (show (A (pick j)).card ≠ 0 by omega)
    rw [← Fin.sum_univ_eq_sum_range]
    calc ∑ m : Fin (a * b), g i (x - m.1) * g j (x - m.1)
        = ∑ m : Fin (a * b), F (e m) := sum_congr rfl fun m _ => by
          simp [F, e, g, Equiv.subLeft, hfin, map_sub, map_natCast, map_intCast]
      _ = ∑ z, F z := e.sum_comp _
      _ = 0 := by
        rw [Fintype.sum_prod_type]
        have h0 : ∑ y : ZMod b, score (A (pick j)) y = 0 := by
          simp [score, sum_sub_distrib, sum_ite_mem, ZMod.card, hBne, mul_div_cancel₀, b]
        simp [F, ← mul_sum, h0]
  have hmom (x : ℤ) : smooth (3 * N) 8 (fun y => (∑ i, g i y) ^ 2) x ≤ 900 * (9 / 4 + 900 * (9 / 4 / 6561)) := by
    have hident : (fun y => (∑ i, g i y) ^ 2) = fun y => ∑ i, ∑ j, g i y * g j y := by
      funext y; simp only [sq, sum_mul, mul_sum]; exact sum_comm
    rw [hident, smooth_sum]; simp only [smooth_sum]
    calc ∑ i : Fin 900, ∑ j : Fin 900, smooth (3 * N) 8 (fun y => g i y * g j y) x
        ≤ ∑ i : Fin 900, ∑ j : Fin 900, ((if j = i then (9 : ℝ) / 4 else 0) + 9 / 4 / 6561) :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => by
            split_ifs with hij
            · exact (smooth_le (by omega) 8 _ (fun y => (le_abs_self _).trans (hprod i j y)) x).trans (by norm_num)
            · obtain ⟨q, hq, hqn, hq0⟩ := hzb i j (Ne.symm hij)
              have h := smooth_small hq (by omega : 3 * q ≤ 3 * N) 8 _ (9 / 4) hq0 (hprod i j) x
              exact (le_abs_self _).trans (by norm_num at h ⊢; exact h)
      _ = _ := by simp [sum_add_distrib]; ring
  let R := (Icc 1 N).filter fun x : ℕ => ∀ i, (x : ZMod (p i)) ∉ A i
  let W (y : ℤ) : ℝ := (∑ i, g i y) ^ 2
  have hmass : (R.card : ℝ) * 900 ^ 2 ≤ ∑ x ∈ Icc 1 N, W x := calc
    _ = ∑ x ∈ R, W x := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun u hu => by simp [W, g, score, (mem_filter.mp hu).2]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  have hbound : (R.card : ℝ) * 900 ^ 2 ≤ ((N + 8 * (3 * N) : ℕ) : ℝ) * (900 * (9 / 4 + 900 * (9 / 4 / 6561))) := by
    refine (hmass.trans (mass_le (by omega : 0 < 3 * N) 8 W (fun _ => sq_nonneg _) N)).trans ?_
    simpa [Nat.card_Icc] using sum_le_sum (s := Icc 1 (N + 8 * (3 * N))) fun x _ => hmom x
  change 10 * R.card ≤ N
  exact_mod_cast (show 10 * (R.card : ℝ) ≤ N by push_cast at hbound; nlinarith)

end
