import OMAStatements.S_arxiv_2304_14167

-- Reduction arxiv-2304.14167.R4 of On sum-intersecting families of positive integers
-- Credit: @mbilenko03
namespace OMA.R_arxiv_2304_14167_R4

def H1 : Prop :=
  ∀ n : ℕ, ∀ T ⊆ Finset.Icc 1 n, 3 ≤ T.card → T.card ≤ 9 →
    -(100 : ℤ) * ((3 * n.factorial : ℕ) : ℤ) ≤
      ∑ j ∈ Finset.range (3 * n.factorial),
        let S := (Finset.Icc 1 n).filter fun x =>
          2 * (3 * n.factorial) < 3 * ((2 * j + 1) * x % (2 * (3 * n.factorial))) ∧
            3 * ((2 * j + 1) * x % (2 * (3 * n.factorial))) < 4 * (3 * n.factorial)
        let H := T ∩ S
        (-1 : ℤ) ^ T.card *
          (if H.card = 0 then 300 else if H.card = 1 then -300 else
            let R := H.image fun x => x / H.gcd id
            ((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102),
                ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178),
                ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234),
                ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178),
                ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)] :
                  List (Finset ℕ × ℤ)).find? fun p => p.1 == R).map Prod.snd).getD
              (if H.card = 2 then 164 else 0))

def H2 : Prop :=
  ∀ n : ℕ, ∀ T ⊆ Finset.Icc 1 n, 10 ≤ T.card → T.card ≤ 21 →
    -(100 : ℤ) * ((3 * n.factorial : ℕ) : ℤ) ≤
      ∑ j ∈ Finset.range (3 * n.factorial),
        let S := (Finset.Icc 1 n).filter fun x =>
          2 * (3 * n.factorial) < 3 * ((2 * j + 1) * x % (2 * (3 * n.factorial))) ∧
            3 * ((2 * j + 1) * x % (2 * (3 * n.factorial))) < 4 * (3 * n.factorial)
        let H := T ∩ S
        (-1 : ℤ) ^ T.card *
          (if H.card = 0 then 300 else if H.card = 1 then -300 else
            let R := H.image fun x => x / H.gcd id
            ((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102),
                ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178),
                ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234),
                ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178),
                ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)] :
                  List (Finset ℕ × ℤ)).find? fun p => p.1 == R).map Prod.snd).getD
              (if H.card = 2 then 164 else 0))

open Finset
lemma cancel (U : Finset ℕ) (i : ℕ) (hi : i ∈ U) (f : Finset ℕ → ℤ)
    (h : ∀ T, i ∉ T → f (insert i T) = -f T) :
    ∑ T ∈ U.powerset, f T = 0 := by
  conv_lhs => rw [← insert_erase hi, sum_powerset_insert (notMem_erase i U)]
  rw [← sum_add_distrib]
  exact sum_eq_zero fun T hT => by
    rw [h T (fun e => notMem_erase i U (mem_powerset.mp hT e)), add_neg_cancel]
lemma update (T A : Finset ℕ) (i : ℕ) (h : i ∉ T) :
    (((-1 : ℤ) ^ (((insert i T) : Finset ℕ) ∩ A).card) : ℤ) = if i ∈ A then -(((-1 : ℤ) ^ (T ∩ A).card) : ℤ) else (((-1 : ℤ) ^ (T ∩ A).card) : ℤ) := by
  by_cases ha : i ∈ A
  · have e : (insert i T) ∩ A = insert i (T ∩ A) := by ext; simp; grind
    simp [e, card_insert_of_notMem (show i ∉ T ∩ A by simp [h]), pow_succ, ha]
  · have e : (insert i T) ∩ A = T ∩ A := by ext; simp; grind
    simp [e, ha]
lemma orth (U A B : Finset ℕ) (ha : A ⊆ U) (hb : B ⊆ U) :
    ∑ T ∈ U.powerset, (((-1 : ℤ) ^ (T ∩ A).card) : ℤ) * (((-1 : ℤ) ^ (T ∩ B).card) : ℤ) = if B = A then (2:ℤ)^U.card else 0 := by
  by_cases e : B = A
  · subst B
    have sq (T : Finset ℕ) : (((-1 : ℤ) ^ (T ∩ A).card) : ℤ) * (((-1 : ℤ) ^ (T ∩ A).card) : ℤ) = 1 := by
      skip
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    simp [sq]
  rw [if_neg e]
  obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ B ↔ i ∈ A) := by
    by_contra! h
    exact e (Finset.ext h)
  have hu : i ∈ U := by by_cases h : i ∈ A; exact ha h; exact hb (by tauto)
  apply cancel U i hu
  intro T ht
  rw [update T A i ht, update T B i ht]
  split_ifs <;> first | ring1 | tauto
lemma vanish (U A B S : Finset ℕ) (ha : A ⊆ U)
    (hi : ∃ x ∈ A ∩ B, ∃ y ∈ A ∩ B, ∃ z ∈ A ∩ B, x + y = z)
    (hs : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) (w : Finset ℕ → ℤ) :
    ∑ T ∈ U.powerset, (((-1 : ℤ)^T.card * w (T ∩ S)) : ℤ) * ((((-1 : ℤ) ^ (T ∩ A).card) : ℤ) * (((-1 : ℤ) ^ (T ∩ B).card) : ℤ)) = 0 := by
  obtain ⟨i, hi, hn⟩ : ∃ i ∈ A ∩ B, i ∉ S := by
    by_contra! h
    obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := hi
    exact hs x (h x hx) y (h y hy) (h _ hz)
  obtain ⟨a,b⟩ := mem_inter.mp hi
  apply cancel U i (ha a)
  intro T ht
  have e : (insert i T) ∩ S = T ∩ S := by ext; simp; grind
  rw [update T A i ht, update T B i ht, if_pos a, if_pos b]
  skip
  rw [e,card_insert_of_notMem ht,pow_succ]
  ring
theorem sharp (w : Finset ℕ → ℤ) (w0 : w ∅ = 300)
    (n : ℕ) (D : ℕ) (hd : 0 < D) (S : ℕ → Finset ℕ)
    (hs : ∀ j ∈ range D, ∀ x ∈ S j, ∀ y ∈ S j, x + y ∉ S j)
    (floor : ∀ T ⊆ Icc 1 n, T.Nonempty → -(100:ℤ)*D ≤ ∑ j ∈ range D, (((-1 : ℤ)^T.card * w (T ∩ ((S j) : Finset ℕ))) : ℤ))
    (F : Finset (Finset ℕ)) (hf : ∀ A ∈ F, A ⊆ Icc 1 n) (hi : OMA.S_arxiv_2304_14167.SumIntersecting F) :
    4 * F.card ≤ 2^n := by
  by_cases hz : F.card = 0
  · simp [hz]
  let U := Icc 1 n
  let L (T : Finset ℕ) := (100:ℤ)*D + ∑ j ∈ range D, (((-1 : ℤ)^T.card * w (T ∩ ((S j) : Finset ℕ))) : ℤ)
  let f (T : Finset ℕ) := ∑ A ∈ F, (((-1 : ℤ) ^ (T ∩ A).card) : ℤ)
  have key (A) (a : A ∈ F) (B) (b : B ∈ F) :
      ∑ T ∈ U.powerset, L T * ((((-1 : ℤ) ^ (T ∩ A).card) : ℤ) * (((-1 : ℤ) ^ (T ∩ B).card) : ℤ)) =
        100 * (D:ℤ) * (if B = A then 2^n else 0) := by
    have hU : U.card = n := by simp [U]
    have hv : ∑ T ∈ U.powerset, (∑ j ∈ range D, (((-1 : ℤ)^T.card * w (T ∩ ((S j) : Finset ℕ))) : ℤ)) * ((((-1 : ℤ) ^ (T ∩ A).card) : ℤ) * (((-1 : ℤ) ^ (T ∩ B).card) : ℤ)) = 0 := by
      simp_rw [sum_mul]
      rw [sum_comm]
      exact sum_eq_zero fun j hj => vanish U A B (S j) (hf A a) (hi A a B b) (hs j hj) w
    simp only [L, add_mul, sum_add_distrib]
    rw [hv, ← mul_sum, orth U A B (hf A a) (hf B b), hU, add_zero]
  have total : ∑ T ∈ U.powerset, L T * f T ^ 2 = (F.card:ℤ) * (100 * D * 2^n) := by
    simp only [f,sq,sum_mul,mul_sum]
    rw [sum_comm]
    rw [← nsmul_eq_mul, ← sum_const (s := F)]
    apply sum_congr rfl
    intro A a
    rw [sum_comm]
    rw [sum_congr rfl (fun B b => key B b A a)]
    simp [a]
  have h0 : L ∅ = 400 * D := by simp [L, w0]; ring
  have f0 : f ∅ = F.card := by simp [f]
  have low := single_le_sum (s := U.powerset) (f := fun T => L T * f T ^ 2)
    (fun T hT => mul_nonneg (show 0 ≤ L T from by
      by_cases e : T = ∅
      · rw [e,h0]; positivity
      have := floor T (mem_powerset.mp hT) (nonempty_iff_ne_empty.mpr e)
      unfold L; linarith) (sq_nonneg _))
    (mem_powerset.mpr (empty_subset U))
  rw [h0,f0,total] at low
  have pos : (0:ℤ) < 100 * D * F.card := by positivity
  have result : 4 * (F.card:ℤ) ≤ 2^n := le_of_mul_le_mul_left (by linarith) pos
  exact_mod_cast result
lemma free (n D j : ℕ) : ∀ x ∈ (((Icc 1 n).filter fun xA => 2*D < 3*((2*j+1)*xA % (2*D)) ∧ 3*((2*j+1)*xA % (2*D)) < 4*D) : Finset ℕ), ∀ y ∈ (((Icc 1 n).filter fun xA => 2*D < 3*((2*j+1)*xA % (2*D)) ∧ 3*((2*j+1)*xA % (2*D)) < 4*D) : Finset ℕ), x + y ∉ (((Icc 1 n).filter fun xA => 2*D < 3*((2*j+1)*xA % (2*D)) ∧ 3*((2*j+1)*xA % (2*D)) < 4*D) : Finset ℕ) := by
  intro x hx y hy h
  have ax := (mem_filter.mp hx).2
  have ay := (mem_filter.mp hy).2
  have az := (mem_filter.mp h).2
  rw [mul_add (2*j+1) x y, Nat.add_mod] at az
  let r := (2*j+1)*x % (2*D) + (2*j+1)*y % (2*D)
  change 2*D < 3*(r % (2*D)) ∧ 3*(r % (2*D)) < 4*D at az
  by_cases hr : r < 2*D
  · rw [Nat.mod_eq_of_lt hr] at az
    unfold r at *
    omega
  · rw [Nat.mod_eq_sub_mod (le_of_not_gt hr), Nat.mod_eq_of_lt (show r - 2*D < 2*D by unfold r; omega)] at az
    unfold r at *
    omega
theorem of_test (test : ((∀ n : ℕ, ∀ T ⊆ Icc 1 n, T.Nonempty → -(100:ℤ)*((3 * Nat.factorial n) : ℕ) ≤ ∑ j ∈ range (((3 * Nat.factorial n) : ℕ)), (((-1 : ℤ)^T.card * ((if ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 0 then 300 else if ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 1 then -300 else (((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun pW => pW.1 == ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).image (fun xW => xW / ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).gcd id))).map Prod.snd).getD (if ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 2 then 164 else 0)) : ℤ)) : ℤ)) : Prop)) : (∀ (n : ℕ) (𝓕 : Finset (Finset ℕ)), (∀ A ∈ 𝓕, A ⊆ Finset.Icc 1 n) → OMA.S_arxiv_2304_14167.SumIntersecting 𝓕 → 4 * 𝓕.card ≤ 2 ^ n) := by
  intro n F hf hi
  exact sharp (fun H => if H.card = 0 then 300 else if H.card = 1 then -300 else (((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun pW => pW.1 == H.image (fun xW => xW / H.gcd id))).map Prod.snd).getD (if H.card = 2 then 164 else 0)) (by simp []) n (((3 * Nat.factorial n) : ℕ)) (by skip; positivity)
    ((fun j => (Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ))) (fun j _ => free n (((3 * Nat.factorial n) : ℕ)) j) (test n) F hf hi
open Finset
private lemma exception_bounds (p : Finset ℕ × ℤ) (hp : p ∈ (([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ))) :
    p.1.card ≤ 3 ∧ -300 ≤ p.2 ∧ p.2 ≤ 300 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
    subst p <;> decide
lemma weight_bounds (H : Finset ℕ) : -300 ≤ ((if H.card = 0 then 300 else if H.card = 1 then -300 else (((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun pW => pW.1 == H.image (fun xW => xW / H.gcd id))).map Prod.snd).getD (if H.card = 2 then 164 else 0)) : ℤ) ∧ ((if H.card = 0 then 300 else if H.card = 1 then -300 else (((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun pW => pW.1 == H.image (fun xW => xW / H.gcd id))).map Prod.snd).getD (if H.card = 2 then 164 else 0)) : ℤ) ≤ 300 := by
  skip
  split
  · decide
  split
  · decide
  cases h : (([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun p => p.1 == H.image fun x => x / H.gcd id) with
  | none =>
    simp only [Option.map_none, Option.getD_none]
    split <;> decide
  | some p =>
    simpa using (exception_bounds p (List.mem_of_find?_eq_some h)).2
lemma weight_zero_of_four (H : Finset ℕ) (hH : 4 ≤ H.card) : ((if H.card = 0 then 300 else if H.card = 1 then -300 else (((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun pW => pW.1 == H.image (fun xW => xW / H.gcd id))).map Prod.snd).getD (if H.card = 2 then 164 else 0)) : ℤ) = 0 := by
  let R := H.image fun x => x / H.gcd id
  have hc : R.card = H.card := by
    unfold R
    apply Finset.card_image_of_injOn
    intro a ha b hb h
    have ha' : H.gcd id ∣ a := Finset.gcd_dvd ha
    have hb' : H.gcd id ∣ b := Finset.gcd_dvd hb
    simpa only [Nat.div_mul_cancel ha', Nat.div_mul_cancel hb'] using
      congrArg (fun x => x * H.gcd id) h
  have hnone : (([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun p => p.1 == R) = none := by
    cases h : (([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun p => p.1 == R) with
    | none => rfl
    | some p =>
      have hp : p ∈ (([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)) := List.mem_of_find?_eq_some h
      have hhbe : (p.1 == R) = true := List.find?_some (p := fun q : Finset ℕ × ℤ => q.1 == R) (a := p) h
      have he : p.1 = R := beq_iff_eq.mp hhbe
      have hh := (exception_bounds p hp).1
      rw [he, hc] at hh
      omega
  have h0 : H.card ≠ 0 := by omega
  have h1 : H.card ≠ 1 := by omega
  have h2 : H.card ≠ 2 := by omega
  simp only [if_neg h0, if_neg h1, if_neg h2]
  change (((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun p => p.1 == R)).map Prod.snd).getD 0 = 0
  rw [hnone]
  rfl
theorem of_centered_moments (T : Finset ℕ) (S : ℕ → Finset ℕ) (D : ℕ)
    (hT : 28 ≤ T.card)
    (hmean : ∑ j ∈ range D, (3 * ((T ∩ S j).card : ℤ) - (T.card : ℤ)) = 0)
    (hvar : 350 * (∑ j ∈ range D, (3 * ((T ∩ S j).card : ℤ) - (T.card : ℤ))^2)
      ≤ (D : ℤ) * (T.card : ℤ) * (25 * (T.card : ℤ) + 1459)) :
    -(100 : ℤ) * D ≤ ∑ j ∈ range D, (((-1 : ℤ)^T.card * ((if ((T ∩ ((S j) : Finset ℕ)) : Finset ℕ).card = 0 then 300 else if ((T ∩ ((S j) : Finset ℕ)) : Finset ℕ).card = 1 then -300 else (((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun pW => pW.1 == ((T ∩ ((S j) : Finset ℕ)) : Finset ℕ).image (fun xW => xW / ((T ∩ ((S j) : Finset ℕ)) : Finset ℕ).gcd id))).map Prod.snd).getD (if ((T ∩ ((S j) : Finset ℕ)) : Finset ℕ).card = 2 then 164 else 0)) : ℤ)) : ℤ) := by
  let k : ℤ := T.card
  let d : ℤ := k - 9
  let x (j : ℕ) : ℤ := (T ∩ S j).card
  let z (j : ℕ) : ℤ := 3 * x j - k
  let w (j : ℕ) : ℤ := (((-1 : ℤ)^T.card * ((if ((T ∩ ((S j) : Finset ℕ)) : Finset ℕ).card = 0 then 300 else if ((T ∩ ((S j) : Finset ℕ)) : Finset ℕ).card = 1 then -300 else (((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun pW => pW.1 == ((T ∩ ((S j) : Finset ℕ)) : Finset ℕ).image (fun xW => xW / ((T ∩ ((S j) : Finset ℕ)) : Finset ℕ).gcd id))).map Prod.snd).getD (if ((T ∩ ((S j) : Finset ℕ)) : Finset ℕ).card = 2 then 164 else 0)) : ℤ)) : ℤ)
  have hk : 28 ≤ k := by dsimp [k]; exact_mod_cast hT
  have hd : 0 < d := by dsimp [d]; omega
  have hnum : k * (25*k + 1459) ≤ 175*d^2 := by
    dsimp [d]
    nlinarith [sq_nonneg (k-28)]
  have hmean' : ∑ j ∈ range D, z j = 0 := hmean
  have hvar' : 350 * (∑ j ∈ range D, z j ^ 2) ≤
      (D : ℤ) * k * (25*k + 1459) := hvar
  have hv : 2 * (∑ j ∈ range D, z j ^ 2) ≤ (D : ℤ)*d^2 := by
    have ha := mul_le_mul_of_nonneg_left hnum (show (0:ℤ) ≤ D by positivity)
    nlinarith
  have hpoint (j : ℕ) : -3 * w j * d^2 ≤ 100 * (2*z j - d)^2 := by
    by_cases hj : 4 ≤ (T ∩ S j).card
    · dsimp only [w]
      rw [weight_zero_of_four _ hj]
      simp only [mul_zero, zero_mul]
      positivity
    · have hx : x j ≤ 3 := by dsimp [x]; exact_mod_cast (show (T ∩ S j).card ≤ 3 by omega)
      have hz : 2*z j - d ≤ -3*d := by dsimp [z, d]; omega
      have hs : 9*d^2 ≤ (2*z j-d)^2 := by
        nlinarith [mul_nonneg (show 0 ≤ -(2*z j-d) - 3*d by omega)
          (show 0 ≤ -(2*z j-d) + 3*d by omega)]
      have hw : -300 ≤ w j := by
        have hb := weight_bounds (T ∩ S j)
        dsimp [w]
        rcases Nat.even_or_odd T.card with he | ho
        · rw [he.neg_one_pow]; linarith
        · rw [ho.neg_one_pow]; linarith
      have hmul := mul_le_mul_of_nonneg_right hw (sq_nonneg d)
      linarith
  have hsum : (∑ j ∈ range D, (2*z j - d)^2) =
      4 * (∑ j ∈ range D, z j^2) + (D : ℤ)*d^2 := by
    have he (j : ℕ) : (2*z j - d)^2 = 4*z j^2 - (4*d)*z j + d^2 := by ring
    simp_rw [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, hmean']
    simp [mul_comm]
  have hL : (∑ j ∈ range D, -3 * w j * d^2) =
      -3 * (∑ j ∈ range D, w j)*d^2 := by rw [← sum_mul, ← mul_sum]
  have hR : (∑ j ∈ range D, 100 * (2*z j - d)^2) =
      100 * (∑ j ∈ range D, (2*z j-d)^2) := by rw [← mul_sum]
  have hall := sum_le_sum (s := range D) (fun j _ => hpoint j)
  rw [hL, hR, hsum] at hall
  have hx : -(100 : ℤ) * (D : ℤ) * d^2 ≤ (∑ j ∈ range D, w j)*d^2 := by
    nlinarith
  exact le_of_mul_le_mul_right hx (by positivity)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem five_point_grid :
    (100:ℤ)*1080 + ∑ j ∈ range 1080, (((-1 : ℤ)^({1,4,5,8,9} : Finset ℕ).card * ((if ((({1,4,5,8,9} : Finset ℕ) ∩ (((((Icc 1 9).filter fun xA => 2*1080 < 3*((2*j+1)*xA % (2*1080)) ∧ 3*((2*j+1)*xA % (2*1080)) < 4*1080) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 0 then 300 else if ((({1,4,5,8,9} : Finset ℕ) ∩ (((((Icc 1 9).filter fun xA => 2*1080 < 3*((2*j+1)*xA % (2*1080)) ∧ 3*((2*j+1)*xA % (2*1080)) < 4*1080) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 1 then -300 else (((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun pW => pW.1 == ((({1,4,5,8,9} : Finset ℕ) ∩ (((((Icc 1 9).filter fun xA => 2*1080 < 3*((2*j+1)*xA % (2*1080)) ∧ 3*((2*j+1)*xA % (2*1080)) < 4*1080) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).image (fun xW => xW / ((({1,4,5,8,9} : Finset ℕ) ∩ (((((Icc 1 9).filter fun xA => 2*1080 < 3*((2*j+1)*xA % (2*1080)) ∧ 3*((2*j+1)*xA % (2*1080)) < 4*1080) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).gcd id))).map Prod.snd).getD (if ((({1,4,5,8,9} : Finset ℕ) ∩ (((((Icc 1 9).filter fun xA => 2*1080 < 3*((2*j+1)*xA % (2*1080)) ∧ 3*((2*j+1)*xA % (2*1080)) < 4*1080) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 2 then 164 else 0)) : ℤ)) : ℤ) = 1004 := by
  decide
private lemma arc_residue (n a b j : ℕ) (ha : 0 < a) (hb : 0 < b) :
    a ∈ (((Icc 1 n).filter fun xA => 2*((3*a*b) : ℕ) < 3*((2*j+1)*xA % (2*((3*a*b) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((3*a*b) : ℕ))) < 4*((3*a*b) : ℕ)) : Finset ℕ) ↔ a ∈ Icc 1 n ∧ b ≤ j%(3*b) ∧ j%(3*b) < 2*b := by
  have he (l : ℕ) (hl : l < 3*b) :
      (2*((3*b)*(j/(3*b)) + l)+1) % (6*b) = 2*l+1 := by
    have hh : 2*((3*b)*(j/(3*b)) + l)+1 = (j/(3*b))*(6*b) + (2*l+1) := by ring
    rw [hh, Nat.mul_comm (j/(3*b)) (6*b), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hrem : (2*j+1) % (6*b) = 2*(j%(3*b))+1 := by
    have h := he (j%(3*b)) (Nat.mod_lt _ (by omega))
    rw [show (3*b)*(j/(3*b)) + j%(3*b) = j by
      simpa [add_comm] using Nat.mod_add_div j (3*b)] at h
    exact h
  have he' : ((2*j+1)*a) % (2*(3*a*b)) = a*(2*(j%(3*b))+1) := by
    rw [show (2*j+1)*a = a*(2*j+1) by ring,
      show 2*(3*a*b) = a*(6*b) by ring, Nat.mul_mod_mul_left, hrem]
  simp only [mem_filter, he']
  let r := j%(3*b)
  change (a ∈ Icc 1 n ∧ (2*(3*a*b) < 3*(a*(2*r+1)) ∧
    3*(a*(2*r+1)) < 4*(3*a*b))) ↔ _
  have hlo : 2*(3*a*b) < 3*(a*(2*r+1)) ↔ b ≤ r := by
    calc
      _ ↔ a*(6*b) < a*(3*(2*r+1)) := by
        rw [show 2*(3*a*b) = a*(6*b) by ring,
          show 3*(a*(2*r+1)) = a*(3*(2*r+1)) by ring]
      _ ↔ 6*b < 3*(2*r+1) := Nat.mul_lt_mul_left ha
      _ ↔ b ≤ r := by omega
  have hhi : 3*(a*(2*r+1)) < 4*(3*a*b) ↔ r < 2*b := by
    calc
      _ ↔ a*(3*(2*r+1)) < a*(12*b) := by
        rw [show 3*(a*(2*r+1)) = a*(3*(2*r+1)) by ring,
          show 4*(3*a*b) = a*(12*b) by ring]
      _ ↔ 3*(2*r+1) < 12*b := Nat.mul_lt_mul_left ha
      _ ↔ r < 2*b := by omega
  rw [hlo, hhi]
private lemma arc_refined (n a b m q r : ℕ) (ha : 0 < a) (hb : 0 < b) (hr : r < m) :
    a ∈ (((Icc 1 n).filter fun xA => 2*(((3*a*b)*m) : ℕ) < 3*((2*((q*m+r) : ℕ)+1)*xA % (2*(((3*a*b)*m) : ℕ))) ∧ 3*((2*((q*m+r) : ℕ)+1)*xA % (2*(((3*a*b)*m) : ℕ))) < 4*(((3*a*b)*m) : ℕ)) : Finset ℕ) ↔ a ∈ (((Icc 1 n).filter fun xA => 2*((3*a*b) : ℕ) < 3*((2*q+1)*xA % (2*((3*a*b) : ℕ))) ∧ 3*((2*q+1)*xA % (2*((3*a*b) : ℕ))) < 4*((3*a*b) : ℕ)) : Finset ℕ) := by
  have hm : 0 < m := by omega
  rw [show (3*a*b)*m = 3*a*(b*m) by ring, arc_residue n a (b*m) _ ha (by positivity),
    arc_residue n a b _ ha hb]
  have hu := Nat.mod_lt q (show 0 < 3*b by omega)
  have rem_lt : q%(3*b)*m+r < (3*b)*m := by
    have h1 : (q%(3*b)+1)*m ≤ (3*b)*m := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul] at h1
    omega
  have hrm : (q*m+r)%(3*(b*m)) = q%(3*b)*m+r := by
    let u := q%(3*b)
    let v := q/(3*b)
    have he : q = (3*b)*v + u := by
      simpa [u,v,add_comm] using (Nat.mod_add_div q (3*b)).symm
    have he' : q*m+r = v*(3*(b*m))+(u*m+r) := by rw [he]; ring
    rw [he', Nat.mul_comm v (3*(b*m)), Nat.mul_add_mod, Nat.mod_eq_of_lt]
    simpa [u, Nat.mul_assoc] using rem_lt
  rw [hrm]
  have lower : b*m ≤ q%(3*b)*m+r ↔ b ≤ q%(3*b) := by
    constructor
    · intro h
      by_contra! hh
      have h₁ : (q%(3*b)+1)*m ≤ b*m := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at h₁
      omega
    · intro h
      have h₁ := Nat.mul_le_mul_right m h
      omega
  have upper : q%(3*b)*m+r < 2*(b*m) ↔ q%(3*b) < 2*b := by
    rw [← Nat.mul_assoc]
    constructor
    · intro h
      by_contra! hh
      have h₁ := Nat.mul_le_mul_right m hh
      omega
    · intro h
      have h₁ : (q%(3*b)+1)*m ≤ (2*b)*m := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at h₁
      omega
  rw [lower, upper]
private lemma sum_blocks (D m : ℕ) (f : ℕ → ℤ) :
    ∑ j ∈ range (D*m), f j = ∑ q ∈ range D, ∑ r ∈ range m, f (q*m+r) := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
theorem grid_refinement (n D m : ℕ) (T : Finset ℕ)
    (hT : ∀ a ∈ T, ∃ b > 0, 0 < a ∧ D = 3*a*b) :
    (∑ j ∈ range (D*m), (((-1 : ℤ)^T.card * ((if ((T ∩ (((((Icc 1 n).filter fun xA => 2*((D*m) : ℕ) < 3*((2*j+1)*xA % (2*((D*m) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((D*m) : ℕ))) < 4*((D*m) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 0 then 300 else if ((T ∩ (((((Icc 1 n).filter fun xA => 2*((D*m) : ℕ) < 3*((2*j+1)*xA % (2*((D*m) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((D*m) : ℕ))) < 4*((D*m) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 1 then -300 else (((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun pW => pW.1 == ((T ∩ (((((Icc 1 n).filter fun xA => 2*((D*m) : ℕ) < 3*((2*j+1)*xA % (2*((D*m) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((D*m) : ℕ))) < 4*((D*m) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).image (fun xW => xW / ((T ∩ (((((Icc 1 n).filter fun xA => 2*((D*m) : ℕ) < 3*((2*j+1)*xA % (2*((D*m) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((D*m) : ℕ))) < 4*((D*m) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).gcd id))).map Prod.snd).getD (if ((T ∩ (((((Icc 1 n).filter fun xA => 2*((D*m) : ℕ) < 3*((2*j+1)*xA % (2*((D*m) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((D*m) : ℕ))) < 4*((D*m) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 2 then 164 else 0)) : ℤ)) : ℤ)) =
      (m : ℤ) * (∑ j ∈ range D, (((-1 : ℤ)^T.card * ((if ((T ∩ (((((Icc 1 n).filter fun xA => 2*D < 3*((2*j+1)*xA % (2*D)) ∧ 3*((2*j+1)*xA % (2*D)) < 4*D) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 0 then 300 else if ((T ∩ (((((Icc 1 n).filter fun xA => 2*D < 3*((2*j+1)*xA % (2*D)) ∧ 3*((2*j+1)*xA % (2*D)) < 4*D) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 1 then -300 else (((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun pW => pW.1 == ((T ∩ (((((Icc 1 n).filter fun xA => 2*D < 3*((2*j+1)*xA % (2*D)) ∧ 3*((2*j+1)*xA % (2*D)) < 4*D) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).image (fun xW => xW / ((T ∩ (((((Icc 1 n).filter fun xA => 2*D < 3*((2*j+1)*xA % (2*D)) ∧ 3*((2*j+1)*xA % (2*D)) < 4*D) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).gcd id))).map Prod.snd).getD (if ((T ∩ (((((Icc 1 n).filter fun xA => 2*D < 3*((2*j+1)*xA % (2*D)) ∧ 3*((2*j+1)*xA % (2*D)) < 4*D) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 2 then 164 else 0)) : ℤ)) : ℤ)) := by
  rw [sum_blocks, mul_sum]
  apply sum_congr rfl
  intro q _
  trans ∑ _r ∈ range m, (((-1 : ℤ)^T.card * ((if ((T ∩ (((((Icc 1 n).filter fun xA => 2*D < 3*((2*q+1)*xA % (2*D)) ∧ 3*((2*q+1)*xA % (2*D)) < 4*D) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 0 then 300 else if ((T ∩ (((((Icc 1 n).filter fun xA => 2*D < 3*((2*q+1)*xA % (2*D)) ∧ 3*((2*q+1)*xA % (2*D)) < 4*D) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 1 then -300 else (((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun pW => pW.1 == ((T ∩ (((((Icc 1 n).filter fun xA => 2*D < 3*((2*q+1)*xA % (2*D)) ∧ 3*((2*q+1)*xA % (2*D)) < 4*D) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).image (fun xW => xW / ((T ∩ (((((Icc 1 n).filter fun xA => 2*D < 3*((2*q+1)*xA % (2*D)) ∧ 3*((2*q+1)*xA % (2*D)) < 4*D) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).gcd id))).map Prod.snd).getD (if ((T ∩ (((((Icc 1 n).filter fun xA => 2*D < 3*((2*q+1)*xA % (2*D)) ∧ 3*((2*q+1)*xA % (2*D)) < 4*D) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 2 then 164 else 0)) : ℤ)) : ℤ)
  · apply sum_congr rfl
    intro r hr
    have he : T ∩ (((Icc 1 n).filter fun xA => 2*((D*m) : ℕ) < 3*((2*((q*m+r) : ℕ)+1)*xA % (2*((D*m) : ℕ))) ∧ 3*((2*((q*m+r) : ℕ)+1)*xA % (2*((D*m) : ℕ))) < 4*((D*m) : ℕ)) : Finset ℕ) = T ∩ (((Icc 1 n).filter fun xA => 2*D < 3*((2*q+1)*xA % (2*D)) ∧ 3*((2*q+1)*xA % (2*D)) < 4*D) : Finset ℕ) := by
      ext a
      simp only [mem_inter]
      by_cases ha : a ∈ T
      · obtain ⟨b,hb,ha',hD⟩ := hT a ha
        rw [hD]
        exact and_congr_right (fun _ => arc_refined n a b m q r ha' hb (mem_range.mp hr))
      · simp [ha]
    simp only [he]
  · simp
theorem five_point_factorial_grid :
    (100:ℤ)*((3 * Nat.factorial 9) : ℕ) + ∑ j ∈ range (((3 * Nat.factorial 9) : ℕ)), (((-1 : ℤ)^({1,4,5,8,9} : Finset ℕ).card * ((if ((({1,4,5,8,9} : Finset ℕ) ∩ (((((Icc 1 9).filter fun xA => 2*((((3 * Nat.factorial 9) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial 9) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial 9) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial 9) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 0 then 300 else if ((({1,4,5,8,9} : Finset ℕ) ∩ (((((Icc 1 9).filter fun xA => 2*((((3 * Nat.factorial 9) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial 9) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial 9) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial 9) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 1 then -300 else (((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun pW => pW.1 == ((({1,4,5,8,9} : Finset ℕ) ∩ (((((Icc 1 9).filter fun xA => 2*((((3 * Nat.factorial 9) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial 9) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial 9) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial 9) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).image (fun xW => xW / ((({1,4,5,8,9} : Finset ℕ) ∩ (((((Icc 1 9).filter fun xA => 2*((((3 * Nat.factorial 9) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial 9) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial 9) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial 9) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).gcd id))).map Prod.snd).getD (if ((({1,4,5,8,9} : Finset ℕ) ∩ (((((Icc 1 9).filter fun xA => 2*((((3 * Nat.factorial 9) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial 9) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial 9) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial 9) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 2 then 164 else 0)) : ℤ)) : ℤ)
      = (1008:ℤ) * 1004 := by
  have hd : ((3 * Nat.factorial 9) : ℕ) = 1080 * 1008 := by decide
  rw [hd, grid_refinement]
  · push_cast
    have h := five_point_grid
    linarith
  · intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with h|h|h|h|h <;> subst a
    · exact ⟨360, by decide, by decide, by decide⟩
    · exact ⟨90, by decide, by decide, by decide⟩
    · exact ⟨72, by decide, by decide, by decide⟩
    · exact ⟨45, by decide, by decide, by decide⟩
    · exact ⟨40, by decide, by decide, by decide⟩
private lemma normalized_card (H : Finset ℕ) :
    (H.image fun x => x / H.gcd id).card = H.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb h
  have ha' : H.gcd id ∣ a := Finset.gcd_dvd ha
  have hb' : H.gcd id ∣ b := Finset.gcd_dvd hb
  simpa only [Nat.div_mul_cancel ha', Nat.div_mul_cancel hb'] using
    congrArg (fun x => x * H.gcd id) h
private lemma exception_triple (p : Finset ℕ × ℤ) (hp : p ∈ (([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ))) :
    p.1.card = 3 → -235 ≤ p.2 ∧ p.2 ≤ 235 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
    subst p <;> decide
private lemma weight_bound_three (H : Finset ℕ) (hH : H.card = 3) :
    -235 ≤ ((if H.card = 0 then 300 else if H.card = 1 then -300 else (((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun pW => pW.1 == H.image (fun xW => xW / H.gcd id))).map Prod.snd).getD (if H.card = 2 then 164 else 0)) : ℤ) ∧ ((if H.card = 0 then 300 else if H.card = 1 then -300 else (((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun pW => pW.1 == H.image (fun xW => xW / H.gcd id))).map Prod.snd).getD (if H.card = 2 then 164 else 0)) : ℤ) ≤ 235 := by
  let R := H.image fun x => x / H.gcd id
  have hc : R.card = 3 := (normalized_card H).trans hH
  have h0 : H.card ≠ 0 := by omega
  have h1 : H.card ≠ 1 := by omega
  have h2 : H.card ≠ 2 := by omega
  simp only [if_neg h0, if_neg h1, if_neg h2]
  change -235 ≤ (((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun p => p.1 == R)).map Prod.snd).getD 0 ∧
    (((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun p => p.1 == R)).map Prod.snd).getD 0 ≤ 235
  cases hh : (([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun p => p.1 == R) with
  | none => decide
  | some p =>
    have hp := List.mem_of_find?_eq_some hh
    have hb : (p.1 == R) = true :=
      List.find?_some (p := fun q : Finset ℕ × ℤ => q.1 == R) (a := p) hh
    have he : p.1 = R := beq_iff_eq.mp hb
    exact exception_triple p hp (by rw [he, hc])
private lemma weight_quadratic (T S : Finset ℕ) :
    -56 * (((-1 : ℤ)^T.card * ((if ((T ∩ S) : Finset ℕ).card = 0 then 300 else if ((T ∩ S) : Finset ℕ).card = 1 then -300 else (((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun pW => pW.1 == ((T ∩ S) : Finset ℕ).image (fun xW => xW / ((T ∩ S) : Finset ℕ).gcd id))).map Prod.snd).getD (if ((T ∩ S) : Finset ℕ).card = 2 then 164 else 0)) : ℤ)) : ℤ) ≤
      235 * (((T ∩ S).card : ℤ)-10) * (((T ∩ S).card : ℤ)-11) := by
  let x : ℤ := (T ∩ S).card
  let w : ℤ := (((-1 : ℤ)^T.card * ((if ((T ∩ S) : Finset ℕ).card = 0 then 300 else if ((T ∩ S) : Finset ℕ).card = 1 then -300 else (((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun pW => pW.1 == ((T ∩ S) : Finset ℕ).image (fun xW => xW / ((T ∩ S) : Finset ℕ).gcd id))).map Prod.snd).getD (if ((T ∩ S) : Finset ℕ).card = 2 then 164 else 0)) : ℤ)) : ℤ)
  change -56*w ≤ 235*(x-10)*(x-11)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  by_cases h4 : 4 ≤ (T ∩ S).card
  · have hw : w = 0 := by
      dsimp only [w]
      rw [weight_zero_of_four _ h4, mul_zero]
    have hq : 0 ≤ (x-10)*(x-11) := by
      by_cases h : x ≤ 10
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    rw [hw]
    linarith
  · have xle : x ≤ 3 := by dsimp [x]; exact_mod_cast (show (T ∩ S).card ≤ 3 by omega)
    have hbound (B : ℤ) (hb : -B ≤ ((if ((T ∩ S) : Finset ℕ).card = 0 then 300 else if ((T ∩ S) : Finset ℕ).card = 1 then -300 else (((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun pW => pW.1 == ((T ∩ S) : Finset ℕ).image (fun xW => xW / ((T ∩ S) : Finset ℕ).gcd id))).map Prod.snd).getD (if ((T ∩ S) : Finset ℕ).card = 2 then 164 else 0)) : ℤ) ∧ ((if ((T ∩ S) : Finset ℕ).card = 0 then 300 else if ((T ∩ S) : Finset ℕ).card = 1 then -300 else (((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun pW => pW.1 == ((T ∩ S) : Finset ℕ).image (fun xW => xW / ((T ∩ S) : Finset ℕ).gcd id))).map Prod.snd).getD (if ((T ∩ S) : Finset ℕ).card = 2 then 164 else 0)) : ℤ) ≤ B) :
        -B ≤ w := by
      dsimp [w]
      rcases Nat.even_or_odd T.card with he | ho
      · rw [he.neg_one_pow]; linarith
      · rw [ho.neg_one_pow]; linarith
    have h300 := hbound 300 (weight_bounds _)
    have hcases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
    rcases hcases with h|h|h|h
    · rw [h]; linarith
    · rw [h]; linarith
    · rw [h]; linarith
    · have hNat : (T ∩ S).card = 3 := by
        dsimp [x] at h
        exact_mod_cast h
      have h235 := hbound 235 (weight_bound_three _ hNat)
      rw [h]; linarith
theorem of_centered_moments_from_22 (T : Finset ℕ) (S : ℕ → Finset ℕ) (D : ℕ)
    (hT : 22 ≤ T.card)
    (hmean : ∑ j ∈ range D, (3 * ((T ∩ S j).card : ℤ) - (T.card : ℤ)) = 0)
    (hvar : 350 * (∑ j ∈ range D, (3 * ((T ∩ S j).card : ℤ) - (T.card : ℤ))^2)
      ≤ (D : ℤ) * (T.card : ℤ) * (25 * (T.card : ℤ) + 1459)) :
    -(100 : ℤ) * D ≤ ∑ j ∈ range D, (((-1 : ℤ)^T.card * ((if ((T ∩ ((S j) : Finset ℕ)) : Finset ℕ).card = 0 then 300 else if ((T ∩ ((S j) : Finset ℕ)) : Finset ℕ).card = 1 then -300 else (((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun pW => pW.1 == ((T ∩ ((S j) : Finset ℕ)) : Finset ℕ).image (fun xW => xW / ((T ∩ ((S j) : Finset ℕ)) : Finset ℕ).gcd id))).map Prod.snd).getD (if ((T ∩ ((S j) : Finset ℕ)) : Finset ℕ).card = 2 then 164 else 0)) : ℤ)) : ℤ) := by
  by_cases h28 : 28 ≤ T.card
  · exact of_centered_moments T S D h28 hmean hvar
  · let k : ℤ := T.card
    let x (j : ℕ) : ℤ := (T ∩ S j).card
    let z (j : ℕ) : ℤ := 3*x j-k
    let w (j : ℕ) : ℤ := (((-1 : ℤ)^T.card * ((if ((T ∩ ((S j) : Finset ℕ)) : Finset ℕ).card = 0 then 300 else if ((T ∩ ((S j) : Finset ℕ)) : Finset ℕ).card = 1 then -300 else (((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun pW => pW.1 == ((T ∩ ((S j) : Finset ℕ)) : Finset ℕ).image (fun xW => xW / ((T ∩ ((S j) : Finset ℕ)) : Finset ℕ).gcd id))).map Prod.snd).getD (if ((T ∩ ((S j) : Finset ℕ)) : Finset ℕ).card = 2 then 164 else 0)) : ℤ)) : ℤ)
    let q (j : ℕ) : ℤ := (x j-10)*(x j-11)
    have hk : 22 ≤ k := by dsimp [k]; exact_mod_cast hT
    have hk' : k ≤ 27 := by dsimp [k]; exact_mod_cast (show T.card ≤ 27 by omega)
    have hmean' : ∑ j ∈ range D, z j = 0 := hmean
    have hvar' : 350 * (∑ j ∈ range D, z j ^ 2) ≤
        (D : ℤ) * k * (25*k + 1459) := hvar
    have hnum : 235 * (k*(25*k+1459) + 350*(k-30)*(k-33)) ≤ 100*56*9*350 := by
      nlinarith [mul_nonneg (show 0 ≤ k-22 by omega) (show 0 ≤ 27-k by omega)]
    have hpoly (j : ℕ) : 9*q j = z j^2+(2*k-63)*z j+(k-30)*(k-33) := by
      dsimp [q,z]
      ring
    have hsum : 9*(∑ j ∈ range D, q j) =
        (∑ j ∈ range D, z j^2)+(D:ℤ)*((k-30)*(k-33)) := by
      rw [mul_sum]
      simp_rw [hpoly, sum_add_distrib, ← mul_sum, hmean']
      simp; ring
    have hmaj : -56 * (∑ j ∈ range D, w j) ≤ 235*(∑ j ∈ range D, q j) := by
      rw [mul_sum, mul_sum]
      apply sum_le_sum
      intro j _
      have h := weight_quadratic T (S j)
      change -56*w j ≤ 235*(x j-10)*(x j-11) at h
      simpa [q, mul_assoc] using h
    have hmul := mul_le_mul_of_nonneg_left hnum (show (0:ℤ) ≤ D by positivity)
    change -(100:ℤ)*D ≤ ∑ j ∈ range D, w j
    nlinarith
private lemma arc_count_one (n a b : ℕ) (ha : a ∈ Icc 1 n) (_hb : 0 < b) :
    (∑ j ∈ range ((3*a)*b), if a ∈ (((Icc 1 n).filter fun xA => 2*(((3*a)*b) : ℕ) < 3*((2*j+1)*xA % (2*(((3*a)*b) : ℕ))) ∧ 3*((2*j+1)*xA % (2*(((3*a)*b) : ℕ))) < 4*(((3*a)*b) : ℕ)) : Finset ℕ) then (1:ℤ) else 0) =
      (a:ℤ)*b := by
  have ha' : 0 < a := by have := (mem_Icc.mp ha).1; omega
  have hbase : (∑ j ∈ range (3*a), if a ∈ (((Icc 1 n).filter fun xA => 2*((3*a) : ℕ) < 3*((2*j+1)*xA % (2*((3*a) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((3*a) : ℕ))) < 4*((3*a) : ℕ)) : Finset ℕ) then (1:ℤ) else 0) = a := by
    have he (j : ℕ) : a ∈ (((Icc 1 n).filter fun xA => 2*((3*a) : ℕ) < 3*((2*j+1)*xA % (2*((3*a) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((3*a) : ℕ))) < 4*((3*a) : ℕ)) : Finset ℕ) ↔ 1 ≤ j%3 ∧ j%3 < 2 := by
      simpa [ha] using arc_residue n a 1 j ha' (by decide)
    have hthree : 3*a = a*3 := by omega
    calc
      _ = ∑ j ∈ range (3*a), if 1 ≤ j%3 ∧ j%3 < 2 then (1:ℤ) else 0 := by
        simp_rw [he]
      _ = ∑ q ∈ range a, ∑ r ∈ range 3,
          if 1 ≤ (q*3+r)%3 ∧ (q*3+r)%3 < 2 then (1:ℤ) else 0 := by
        rw [hthree, sum_blocks]
      _ = a := by
        have hg (q : ℕ) : (∑ r ∈ range 3,
            if 1 ≤ (q*3+r)%3 ∧ (q*3+r)%3 < 2 then (1:ℤ) else 0) = 1 := by
          simp only [Nat.mul_comm q 3, Nat.mul_add_mod]
          decide
        simp_rw [hg]
        simp
  rw [sum_blocks]
  trans (b:ℤ) * (∑ q ∈ range (3*a), if a ∈ (((Icc 1 n).filter fun xA => 2*((3*a) : ℕ) < 3*((2*q+1)*xA % (2*((3*a) : ℕ))) ∧ 3*((2*q+1)*xA % (2*((3*a) : ℕ))) < 4*((3*a) : ℕ)) : Finset ℕ) then (1:ℤ) else 0)
  · rw [mul_sum]
    apply sum_congr rfl
    intro q _
    trans ∑ _r ∈ range b, if a ∈ (((Icc 1 n).filter fun xA => 2*((3*a) : ℕ) < 3*((2*q+1)*xA % (2*((3*a) : ℕ))) ∧ 3*((2*q+1)*xA % (2*((3*a) : ℕ))) < 4*((3*a) : ℕ)) : Finset ℕ) then (1:ℤ) else 0
    · apply sum_congr rfl
      intro r hr
      have ht : a ∈ (((Icc 1 n).filter fun xA => 2*(((3*a)*b) : ℕ) < 3*((2*((q*b+r) : ℕ)+1)*xA % (2*(((3*a)*b) : ℕ))) ∧ 3*((2*((q*b+r) : ℕ)+1)*xA % (2*(((3*a)*b) : ℕ))) < 4*(((3*a)*b) : ℕ)) : Finset ℕ) ↔ a ∈ (((Icc 1 n).filter fun xA => 2*((3*a) : ℕ) < 3*((2*q+1)*xA % (2*((3*a) : ℕ))) ∧ 3*((2*q+1)*xA % (2*((3*a) : ℕ))) < 4*((3*a) : ℕ)) : Finset ℕ) := by
        simpa using arc_refined n a 1 b q r ha' (by decide) (mem_range.mp hr)
      exact if_congr ht rfl rfl
    · simp
  · rw [hbase, mul_comm]
theorem factorial_grid_mean (n : ℕ) (T : Finset ℕ) (hT : T ⊆ Icc 1 n) :
    ∑ j ∈ range (((3 * Nat.factorial n) : ℕ)), (3 * ((T ∩ (((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)).card : ℤ) - (T.card : ℤ)) = 0 := by
  have hone (a : ℕ) (ha : a ∈ T) :
      3*(∑ j ∈ range (((3 * Nat.factorial n) : ℕ)), if a ∈ (((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ) then (1:ℤ) else 0) =
        (((3 * Nat.factorial n) : ℕ) : ℤ) := by
    have hp : 0 < a := by have := (mem_Icc.mp (hT ha)).1; omega
    obtain ⟨b,hb⟩ := Nat.dvd_factorial hp (mem_Icc.mp (hT ha)).2
    have hb' : 0 < b := by
      by_contra! hz
      have hbz : b = 0 := by omega
      rw [hbz, mul_zero] at hb
      exact (Nat.factorial_ne_zero n) hb
    have hc : ((3 * Nat.factorial n) : ℕ) = (3*a)*b := by skip; rw [hb]; ring
    rw [hc, arc_count_one n a b (hT ha) hb']
    push_cast
    ring
  have hcard (j : ℕ) : ((T ∩ (((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)).card : ℤ) =
      ∑ a ∈ T, if a ∈ (((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ) then (1:ℤ) else 0 := by
    rw [← sum_filter]
    have hf : T.filter (fun a => a ∈ (((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) = T ∩ (((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ) := by
      ext; simp
    rw [hf]
    simp
  simp_rw [hcard, sum_sub_distrib, ← mul_sum]
  rw [sum_comm, mul_sum]
  rw [sum_congr rfl (fun a ha => hone a ha)]
  simp [mul_comm]
theorem ratio_cutoff_budget :
    (2:ℚ)*(1/4-1/28) + 2*(1/7-1/28) + 4*(1/10-1/28) +
    2*(1/13-1/28) + 2*(1/16-1/28) + 2*(1/19-1/28) +
    4*(1/22-1/28) + 2*(1/25-1/28) < 28/25 := by norm_num
theorem factorial_grid_large_of_variance (n : ℕ) (T : Finset ℕ)
    (hT : T ⊆ Icc 1 n) (hcard : 22 ≤ T.card)
    (hvar : 350 * (∑ j ∈ range (((3 * Nat.factorial n) : ℕ)),
        (3 * ((T ∩ (((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)).card : ℤ) - (T.card : ℤ))^2)
      ≤ (((3 * Nat.factorial n) : ℕ) : ℤ) * (T.card : ℤ) * (25 * (T.card : ℤ) + 1459)) :
    -(100:ℤ)*((3 * Nat.factorial n) : ℕ) ≤ ∑ j ∈ range (((3 * Nat.factorial n) : ℕ)), (((-1 : ℤ)^T.card * ((if ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 0 then 300 else if ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 1 then -300 else (((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun pW => pW.1 == ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).image (fun xW => xW / ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).gcd id))).map Prod.snd).getD (if ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 2 then 164 else 0)) : ℤ)) : ℤ) :=
  of_centered_moments_from_22 T ((fun j => (Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ))) (((3 * Nat.factorial n) : ℕ)) hcard
    (factorial_grid_mean n T hT) hvar
theorem singleton_grid_slack (n a : ℕ) (ha : a ∈ Icc 1 n) :
    (100:ℤ)*((3 * Nat.factorial n) : ℕ) + ∑ j ∈ range (((3 * Nat.factorial n) : ℕ)), (((-1 : ℤ)^({a} : Finset ℕ).card * ((if ((({a} : Finset ℕ) ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 0 then 300 else if ((({a} : Finset ℕ) ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 1 then -300 else (((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun pW => pW.1 == ((({a} : Finset ℕ) ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).image (fun xW => xW / ((({a} : Finset ℕ) ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).gcd id))).map Prod.snd).getD (if ((({a} : Finset ℕ) ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 2 then 164 else 0)) : ℤ)) : ℤ) = 0 := by
  let D := ((3 * Nat.factorial n) : ℕ)
  let f (j : ℕ) : ℤ := if a ∈ (((Icc 1 n).filter fun xA => 2*D < 3*((2*j+1)*xA % (2*D)) ∧ 3*((2*j+1)*xA % (2*D)) < 4*D) : Finset ℕ) then 1 else 0
  have hT : ({a} : Finset ℕ) ⊆ Icc 1 n := by simpa using ha
  have hc (j : ℕ) : (({a} ∩ (((Icc 1 n).filter fun xA => 2*D < 3*((2*j+1)*xA % (2*D)) ∧ 3*((2*j+1)*xA % (2*D)) < 4*D) : Finset ℕ)).card : ℤ) = f j := by
    by_cases h : a ∈ (((Icc 1 n).filter fun xA => 2*D < 3*((2*j+1)*xA % (2*D)) ∧ 3*((2*j+1)*xA % (2*D)) < 4*D) : Finset ℕ)
    · have he : ({a} ∩ (((Icc 1 n).filter fun xA => 2*D < 3*((2*j+1)*xA % (2*D)) ∧ 3*((2*j+1)*xA % (2*D)) < 4*D) : Finset ℕ) : Finset ℕ) = {a} := Finset.singleton_inter_of_mem h
      rw [he]; simp only [f, if_pos h, card_singleton, Nat.cast_one]
    · have he : ({a} ∩ (((Icc 1 n).filter fun xA => 2*D < 3*((2*j+1)*xA % (2*D)) ∧ 3*((2*j+1)*xA % (2*D)) < 4*D) : Finset ℕ) : Finset ℕ) = ∅ := Finset.singleton_inter_of_notMem h
      rw [he]; simp only [f, if_neg h, card_empty, Nat.cast_zero]
  have hm := factorial_grid_mean n {a} hT
  change (∑ j ∈ range D, (3 * (({a} ∩ (((Icc 1 n).filter fun xA => 2*D < 3*((2*j+1)*xA % (2*D)) ∧ 3*((2*j+1)*xA % (2*D)) < 4*D) : Finset ℕ)).card : ℤ) -
    (({a} : Finset ℕ).card : ℤ))) = 0 at hm
  simp_rw [hc, card_singleton, Nat.cast_one, sum_sub_distrib, ← mul_sum] at hm
  simp at hm
  have hw (j : ℕ) : (((-1 : ℤ)^({a} : Finset ℕ).card * ((if ((({a} : Finset ℕ) ∩ (((((Icc 1 n).filter fun xA => 2*D < 3*((2*j+1)*xA % (2*D)) ∧ 3*((2*j+1)*xA % (2*D)) < 4*D) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 0 then 300 else if ((({a} : Finset ℕ) ∩ (((((Icc 1 n).filter fun xA => 2*D < 3*((2*j+1)*xA % (2*D)) ∧ 3*((2*j+1)*xA % (2*D)) < 4*D) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 1 then -300 else (((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun pW => pW.1 == ((({a} : Finset ℕ) ∩ (((((Icc 1 n).filter fun xA => 2*D < 3*((2*j+1)*xA % (2*D)) ∧ 3*((2*j+1)*xA % (2*D)) < 4*D) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).image (fun xW => xW / ((({a} : Finset ℕ) ∩ (((((Icc 1 n).filter fun xA => 2*D < 3*((2*j+1)*xA % (2*D)) ∧ 3*((2*j+1)*xA % (2*D)) < 4*D) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).gcd id))).map Prod.snd).getD (if ((({a} : Finset ℕ) ∩ (((((Icc 1 n).filter fun xA => 2*D < 3*((2*j+1)*xA % (2*D)) ∧ 3*((2*j+1)*xA % (2*D)) < 4*D) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 2 then 164 else 0)) : ℤ)) : ℤ) = 600 * f j - 300 := by
    by_cases h : a ∈ (((Icc 1 n).filter fun xA => 2*D < 3*((2*j+1)*xA % (2*D)) ∧ 3*((2*j+1)*xA % (2*D)) < 4*D) : Finset ℕ)
    · have he : ({a} ∩ (((Icc 1 n).filter fun xA => 2*D < 3*((2*j+1)*xA % (2*D)) ∧ 3*((2*j+1)*xA % (2*D)) < 4*D) : Finset ℕ) : Finset ℕ) = {a} := Finset.singleton_inter_of_mem h
      simp only [f, if_pos h]
      norm_num [he]
    · have he : ({a} ∩ (((Icc 1 n).filter fun xA => 2*D < 3*((2*j+1)*xA % (2*D)) ∧ 3*((2*j+1)*xA % (2*D)) < 4*D) : Finset ℕ) : Finset ℕ) = ∅ := Finset.singleton_inter_of_notMem h
      simp only [f, if_neg h]
      norm_num [he]
  change (100:ℤ)*D + ∑ j ∈ range D, (((-1 : ℤ)^({a} : Finset ℕ).card * ((if ((({a} : Finset ℕ) ∩ (((((Icc 1 n).filter fun xA => 2*D < 3*((2*j+1)*xA % (2*D)) ∧ 3*((2*j+1)*xA % (2*D)) < 4*D) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 0 then 300 else if ((({a} : Finset ℕ) ∩ (((((Icc 1 n).filter fun xA => 2*D < 3*((2*j+1)*xA % (2*D)) ∧ 3*((2*j+1)*xA % (2*D)) < 4*D) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 1 then -300 else (((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun pW => pW.1 == ((({a} : Finset ℕ) ∩ (((((Icc 1 n).filter fun xA => 2*D < 3*((2*j+1)*xA % (2*D)) ∧ 3*((2*j+1)*xA % (2*D)) < 4*D) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).image (fun xW => xW / ((({a} : Finset ℕ) ∩ (((((Icc 1 n).filter fun xA => 2*D < 3*((2*j+1)*xA % (2*D)) ∧ 3*((2*j+1)*xA % (2*D)) < 4*D) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).gcd id))).map Prod.snd).getD (if ((({a} : Finset ℕ) ∩ (((((Icc 1 n).filter fun xA => 2*D < 3*((2*j+1)*xA % (2*D)) ∧ 3*((2*j+1)*xA % (2*D)) < 4*D) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 2 then 164 else 0)) : ℤ)) : ℤ) = 0
  simp_rw [hw, sum_sub_distrib, ← mul_sum]
  simp
  linarith
private lemma rp_facts {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    0 < ((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)).1 ∧ 0 < ((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)).2 ∧
      ((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)).1.Coprime ((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)).2 ∧
      ((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)).1 ≠ ((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)).2 := by
  have ha' := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hb' := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 0 < a / a.gcd b
    apply Nat.pos_of_ne_zero
    intro e
    rw [e, zero_mul] at ha'
    omega
  · change 0 < b / a.gcd b
    apply Nat.pos_of_ne_zero
    intro e
    rw [e, zero_mul] at hb'
    omega
  · exact Nat.coprime_div_gcd_div_gcd (by positivity)
  · intro e
    exact hne (ha'.symm.trans ((congrArg (· * a.gcd b) e).trans hb'))
private lemma reducedPair_inj {a b c : ℕ} (ha : 0 < a)
    (h : (((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ) = (((a / a.gcd c, c / a.gcd c)) : ℕ × ℕ)) : b = c := by
  have e1 : a / a.gcd b = a / a.gcd c := congrArg Prod.fst h
  have e2 : b / a.gcd b = c / a.gcd c := congrArg Prod.snd h
  have ap := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have aq := Nat.div_mul_cancel (Nat.gcd_dvd_left a c)
  have bp := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have cq := Nat.div_mul_cancel (Nat.gcd_dvd_right a c)
  have hg : a.gcd b = a.gcd c := by
    have hp : 0 < a / a.gcd b := by
      apply Nat.pos_of_ne_zero
      intro h0
      rw [h0, zero_mul] at ap
      omega
    apply Nat.eq_of_mul_eq_mul_left hp
    rw [e1, aq]
    exact (congrArg (· * a.gcd b) e1).symm.trans ap
  rw [← bp, ← cq, e2, hg]
private lemma correction_nonneg (p : ℕ × ℕ) (hp : p ∈ ((((Icc 1 27).product (Icc 1 27)).filter fun pR => pR.1.Coprime pR.2 ∧ pR.1 ≠ pR.2 ∧ ((pR.1*pR.2) : ℕ) < 28 ∧ ((pR.1*pR.2) : ℕ) % 3 = 1) : Finset (ℕ × ℕ))) : 0 ≤ ((1/(((p.1*p.2) : ℕ) : ℚ)-1/28) : ℚ) := by
  have h := mem_filter.mp hp
  have hm := mem_product.mp h.1
  have hu := (mem_Icc.mp hm.1).1
  have hv := (mem_Icc.mp hm.2).1
  have hp0 : 0 < (((p.1*p.2) : ℕ) : ℚ) := by skip; positivity
  have hp28 : (((p.1*p.2) : ℕ) : ℚ) ≤ 28 := by exact_mod_cast (show ((p.1*p.2) : ℕ) ≤ 28 by omega)
  skip
  exact sub_nonneg.mpr
    (div_le_div_of_nonneg_left (by norm_num) hp0 hp28)
private lemma cov_point (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    ((if ((((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).1*((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).2) : ℕ) % 3 = 1 then 1 / (((((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).1*((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).2) : ℕ) : ℚ) else 0) : ℚ) ≤
      1/28 + if (((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ) ∈ ((((Icc 1 27).product (Icc 1 27)).filter fun pR => pR.1.Coprime pR.2 ∧ pR.1 ≠ pR.2 ∧ ((pR.1*pR.2) : ℕ) < 28 ∧ ((pR.1*pR.2) : ℕ) % 3 = 1) : Finset (ℕ × ℕ)) then ((1/(((((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).1*((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).2) : ℕ) : ℚ)-1/28) : ℚ) else 0 := by
  let p := (((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)
  obtain ⟨hu,hv,hcop,hneq⟩ := rp_facts ha hb hne
  change ((if ((p.1*p.2) : ℕ) % 3 = 1 then 1 / (((p.1*p.2) : ℕ) : ℚ) else 0) : ℚ) ≤ 1/28 + if p ∈ ((((Icc 1 27).product (Icc 1 27)).filter fun pR => pR.1.Coprime pR.2 ∧ pR.1 ≠ pR.2 ∧ ((pR.1*pR.2) : ℕ) < 28 ∧ ((pR.1*pR.2) : ℕ) % 3 = 1) : Finset (ℕ × ℕ)) then ((1/(((p.1*p.2) : ℕ) : ℚ)-1/28) : ℚ) else 0
  by_cases hsmall : ((p.1*p.2) : ℕ) < 28
  · by_cases hmod : ((p.1*p.2) : ℕ) % 3 = 1
    · have hp1 : p.1 ≤ ((p.1*p.2) : ℕ) := by
        skip; simpa using Nat.mul_le_mul_left p.1 (show 1 ≤ p.2 from hv)
      have hp2 : p.2 ≤ ((p.1*p.2) : ℕ) := by
        skip; simpa using Nat.mul_le_mul_right p.2 (show 1 ≤ p.1 from hu)
      have hmem : p ∈ ((((Icc 1 27).product (Icc 1 27)).filter fun pR => pR.1.Coprime pR.2 ∧ pR.1 ≠ pR.2 ∧ ((pR.1*pR.2) : ℕ) < 28 ∧ ((pR.1*pR.2) : ℕ) % 3 = 1) : Finset (ℕ × ℕ)) := mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hu, by omega⟩,mem_Icc.mpr ⟨hv, by omega⟩⟩,
          hcop,hneq,hsmall,hmod⟩
      simp only [if_pos hmod, if_pos hmem]
      linarith
    · have hmem : p ∉ ((((Icc 1 27).product (Icc 1 27)).filter fun pR => pR.1.Coprime pR.2 ∧ pR.1 ≠ pR.2 ∧ ((pR.1*pR.2) : ℕ) < 28 ∧ ((pR.1*pR.2) : ℕ) % 3 = 1) : Finset (ℕ × ℕ)) := fun h => hmod (mem_filter.mp h).2.2.2.2
      simp [hmod, hmem]
  · have hmem : p ∉ ((((Icc 1 27).product (Icc 1 27)).filter fun pR => pR.1.Coprime pR.2 ∧ pR.1 ≠ pR.2 ∧ ((pR.1*pR.2) : ℕ) < 28 ∧ ((pR.1*pR.2) : ℕ) % 3 = 1) : Finset (ℕ × ℕ)) := fun h => hsmall (mem_filter.mp h).2.2.2.1
    simp only [if_neg hmem, add_zero]
    split
    · have hp28 : (28:ℚ) ≤ (((p.1*p.2) : ℕ) : ℚ) := by
        exact_mod_cast (show 28 ≤ ((p.1*p.2) : ℕ) by omega)
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp28
    · norm_num
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma ratio_budget_checked : (∑ p ∈ ((((Icc 1 27).product (Icc 1 27)).filter fun pR => pR.1.Coprime pR.2 ∧ pR.1 ≠ pR.2 ∧ ((pR.1*pR.2) : ℕ) < 28 ∧ ((pR.1*pR.2) : ℕ) % 3 = 1) : Finset (ℕ × ℕ)), ((1/(((p.1*p.2) : ℕ) : ℚ)-1/28) : ℚ)) ≤ 28/25 := by
  have he : ((((Icc 1 27).product (Icc 1 27)).filter fun pR => pR.1.Coprime pR.2 ∧ pR.1 ≠ pR.2 ∧ ((pR.1*pR.2) : ℕ) < 28 ∧ ((pR.1*pR.2) : ℕ) % 3 = 1) : Finset (ℕ × ℕ)) = {(1,4),(1,7),(1,10),(1,13),(1,16),(1,19),(1,22),(1,25),(2,5),(2,11),(4,1),(5,2),(7,1),(10,1),(11,2),(13,1),(16,1),(19,1),(22,1),(25,1)} := by decide
  rw [he]
  norm_num [sum_insert]
theorem cov_row_bound (T : Finset ℕ) (a : ℕ) (ha : a ∈ T)
    (hpos : ∀ b ∈ T, 0 < b) :
    (∑ b ∈ T.erase a, ((if ((((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).1*((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).2) : ℕ) % 3 = 1 then 1 / (((((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).1*((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).2) : ℕ) : ℚ) else 0) : ℚ)) ≤
      ((T.erase a).card : ℚ)/28 + 28/25 := by
  let U := T.erase a
  let V := U.filter fun b => (((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ) ∈ ((((Icc 1 27).product (Icc 1 27)).filter fun pR => pR.1.Coprime pR.2 ∧ pR.1 ≠ pR.2 ∧ ((pR.1*pR.2) : ℕ) < 28 ∧ ((pR.1*pR.2) : ℕ) % 3 = 1) : Finset (ℕ × ℕ))
  have h1 : (∑ b ∈ U, ((if ((((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).1*((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).2) : ℕ) % 3 = 1 then 1 / (((((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).1*((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).2) : ℕ) : ℚ) else 0) : ℚ)) ≤
      (∑ b ∈ U, ((1:ℚ)/28 + (if (((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ) ∈ ((((Icc 1 27).product (Icc 1 27)).filter fun pR => pR.1.Coprime pR.2 ∧ pR.1 ≠ pR.2 ∧ ((pR.1*pR.2) : ℕ) < 28 ∧ ((pR.1*pR.2) : ℕ) % 3 = 1) : Finset (ℕ × ℕ)) then ((1/(((((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).1*((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).2) : ℕ) : ℚ)-1/28) : ℚ) else 0))) := by
    apply sum_le_sum
    intro b hb
    exact cov_point a b (hpos a ha) (hpos b (mem_erase.mp hb).2) (Ne.symm (mem_erase.mp hb).1)
  have h2 : (∑ b ∈ V, ((1/(((((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).1*((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).2) : ℕ) : ℚ)-1/28) : ℚ)) =
      ∑ p ∈ V.image ((fun b => (a / a.gcd b, b / a.gcd b))), ((1/(((p.1*p.2) : ℕ) : ℚ)-1/28) : ℚ) := by
    symm
    exact sum_image (fun b _ c _ h => reducedPair_inj (hpos a ha) h)
  have h3 : V.image ((fun b => (a / a.gcd b, b / a.gcd b))) ⊆ ((((Icc 1 27).product (Icc 1 27)).filter fun pR => pR.1.Coprime pR.2 ∧ pR.1 ≠ pR.2 ∧ ((pR.1*pR.2) : ℕ) < 28 ∧ ((pR.1*pR.2) : ℕ) % 3 = 1) : Finset (ℕ × ℕ)) := by
    intro p hp
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp hb).2
  have h4 : (∑ p ∈ V.image ((fun b => (a / a.gcd b, b / a.gcd b))), ((1/(((p.1*p.2) : ℕ) : ℚ)-1/28) : ℚ)) ≤ ∑ p ∈ ((((Icc 1 27).product (Icc 1 27)).filter fun pR => pR.1.Coprime pR.2 ∧ pR.1 ≠ pR.2 ∧ ((pR.1*pR.2) : ℕ) < 28 ∧ ((pR.1*pR.2) : ℕ) % 3 = 1) : Finset (ℕ × ℕ)), ((1/(((p.1*p.2) : ℕ) : ℚ)-1/28) : ℚ) :=
    sum_le_sum_of_subset_of_nonneg h3 (fun p hp _ => correction_nonneg p hp)
  have h6 : (∑ b ∈ U, (if (((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ) ∈ ((((Icc 1 27).product (Icc 1 27)).filter fun pR => pR.1.Coprime pR.2 ∧ pR.1 ≠ pR.2 ∧ ((pR.1*pR.2) : ℕ) < 28 ∧ ((pR.1*pR.2) : ℕ) % 3 = 1) : Finset (ℕ × ℕ)) then ((1/(((((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).1*((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).2) : ℕ) : ℚ)-1/28) : ℚ) else 0)) =
      ∑ b ∈ V, ((1/(((((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).1*((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).2) : ℕ) : ℚ)-1/28) : ℚ) := (Finset.sum_filter _ _).symm
  rw [sum_add_distrib, h6] at h1
  change (∑ b ∈ U, ((if ((((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).1*((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).2) : ℕ) % 3 = 1 then 1 / (((((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).1*((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).2) : ℕ) : ℚ) else 0) : ℚ)) ≤
      ((U.card : ℚ)/28) + 28/25
  have h5 : (∑ _b ∈ U, (1:ℚ)/28) = (U.card:ℚ)/28 := by simp [div_eq_mul_inv]
  rw [h5] at h1
  change (∑ b ∈ U, ((if ((((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).1*((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).2) : ℕ) % 3 = 1 then 1 / (((((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).1*((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).2) : ℕ) : ℚ) else 0) : ℚ)) ≤ (U.card:ℚ)/28 +
    ∑ b ∈ V, ((1/(((((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).1*((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).2) : ℕ) : ℚ)-1/28) : ℚ) at h1
  rw [h2] at h1
  linarith [ratio_budget_checked]
set_option maxHeartbeats 3000000 in
theorem variance_from_pair_cov (T : Finset ℕ) (D : ℕ) (Y : ℕ → ℕ → ℚ)
    (hpos : ∀ a ∈ T, 0 < a)
    (diag : ∀ a ∈ T, ∑ j ∈ range D, Y a j * Y a j = 2*(D : ℚ))
    (offdiag : ∀ a ∈ T, ∀ b ∈ T, a ≠ b →
      (∑ j ∈ range D, Y a j * Y b j) ≤ 2*(D : ℚ)*((if ((((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).1*((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).2) : ℕ) % 3 = 1 then 1 / (((((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).1*((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).2) : ℕ) : ℚ) else 0) : ℚ)) :
    350*(∑ j ∈ range D, (∑ a ∈ T, Y a j)^2) ≤
      (D : ℚ)*(T.card : ℚ)*(25*(T.card : ℚ)+1459) := by
  let A (a b : ℕ) : ℚ := ∑ j ∈ range D, Y a j * Y b j
  let C : ℚ := 2*(D:ℚ)
  let k : ℚ := T.card
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have expand : ∑ j ∈ range D, (∑ a ∈ T, Y a j)^2 = ∑ a ∈ T, ∑ b ∈ T, A a b := by
    simp only [sq, sum_mul, mul_sum, A]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    simp only [mul_comm]
  have row (a : ℕ) (ha : a ∈ T) :
      ∑ b ∈ T, A a b ≤ C*(1+(k-1)/28+28/25) := by
    have hd : A a a = C := diag a ha
    have hn : ((T.erase a).card : ℚ)+1 = k := by
      dsimp [k]
      exact_mod_cast card_erase_add_one ha
    have hrow : (∑ b ∈ T.erase a, A a b) ≤ C*(∑ b ∈ T.erase a, ((if ((((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).1*((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).2) : ℕ) % 3 = 1 then 1 / (((((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).1*((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).2) : ℕ) : ℚ) else 0) : ℚ)) := by
      rw [mul_sum]
      apply sum_le_sum
      intro b hb
      exact offdiag a ha b (mem_erase.mp hb).2 (Ne.symm (mem_erase.mp hb).1)
    have hrow₂ := mul_le_mul_of_nonneg_left (cov_row_bound T a ha hpos) hC
    rw [← sum_erase_add T _ ha, hd]
    have hx : ((T.erase a).card : ℚ) = k-1 := by linarith
    rw [hx] at hrow₂
    calc
      _ ≤ C*((k-1)/28 + 28/25) + C := add_le_add (hrow.trans hrow₂) (le_refl C)
      _ = _ := by ring
  rw [expand]
  calc
    _ ≤ 350 * (∑ _a ∈ T, C*(1+(k-1)/28+28/25)) := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum row) (by norm_num)
    _ = _ := by simp [k]; unfold C; ring
set_option maxHeartbeats 3000000 in
private lemma crt_sum_int (u v : ℕ) (hu : 0 < u) (hv : 0 < v) (hc : u.Coprime v)
    (f : ℕ → ℕ → ℤ) :
    ∑ q ∈ range (u*v), f (q%u) (q%v) = ∑ a ∈ range u, ∑ b ∈ range v, f a b := by
  rw [← sum_product (f := fun p : ℕ × ℕ => f p.1 p.2)]
  refine sum_bij' (fun q _ => (q%u,q%v))
    (fun p _ => (Nat.chineseRemainder hc p.1 p.2).1) ?_ ?_ ?_ ?_ ?_
  · intro q _
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hu), mem_range.mpr (Nat.mod_lt _ hv)⟩
  · intro p _
    exact mem_range.mpr (Nat.chineseRemainder_lt_mul hc _ _ (by omega) (by omega))
  · intro q hq
    have h := Nat.chineseRemainder_modEq_unique hc
      (Nat.mod_mod q u).symm (Nat.mod_mod q v).symm
    have h₁ := mem_range.mp hq
    have h₂ := Nat.chineseRemainder_lt_mul hc (q%u) (q%v) (by omega) (by omega)
    change q % (u*v) = ((Nat.chineseRemainder hc (q%u) (q%v)).1) % (u*v) at h
    rw [Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at h
    exact h.symm
  · intro p hp
    obtain ⟨hla, hlb⟩ := mem_product.mp hp
    have hm := (Nat.chineseRemainder hc p.1 p.2).2
    apply Prod.ext
    · change (Nat.chineseRemainder hc p.1 p.2).1 % u = p.1
      exact (show (Nat.chineseRemainder hc p.1 p.2).1 % u = p.1 % u from hm.1).trans
        (Nat.mod_eq_of_lt (mem_range.mp hla))
    · change (Nat.chineseRemainder hc p.1 p.2).1 % v = p.2
      exact (show (Nat.chineseRemainder hc p.1 p.2).1 % v = p.2 % v from hm.2).trans
        (Nat.mod_eq_of_lt (mem_range.mp hlb))
  · intros
    rfl
set_option maxHeartbeats 3000000 in
private lemma pair_blocks (D m : ℕ) (f : ℕ → ℤ) :
    ∑ j ∈ range (D*m), f j = ∑ q ∈ range D, ∑ r ∈ range m, f (q*m+r) := by
  induction D with
  | zero => simp
  | succ D ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
set_option maxHeartbeats 3000000 in
private lemma triple_mod (q r u : ℕ) (hu : 0 < u) (hr : r < 3) :
    (q*3+r)%(3*u) = (q%u)*3+r := by
  have hq : q = u*(q/u)+q%u := by
    simpa [Nat.add_comm] using (Nat.mod_add_div q u).symm
  have he : q*3+r = (3*u)*(q/u)+((q%u)*3+r) := by
    conv_lhs => rw [hq]
    ring
  rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt]
  have := Nat.mod_lt q hu
  omega
set_option maxHeartbeats 3000000 in
private lemma hitTotal_floor (u r : ℕ) (hu : 0 < u) (hr : r < 3) :
    ((∑ xH ∈ range u, ((if u ≤ 3*xH+r ∧ 3*xH+r < 2*u then 1 else 0) : ℤ)) : ℤ) = (((2*u+2-r)/3 - (u+2-r)/3 : ℕ):ℤ) := by
  have hF : (range u).filter (fun x => u ≤ 3*x+r ∧ 3*x+r < 2*u) =
      Ico ((u+2-r)/3) ((2*u+2-r)/3) := by
    ext x
    simp [mem_Ico]
    omega
  skip
  rw [← sum_filter, hF]
  simp
set_option maxHeartbeats 3000000 in
private lemma hitTotal_eval (u r : ℕ) (hu : 0 < u) (hr : r < 3) :
    3*((∑ xH ∈ range u, ((if u ≤ 3*xH+r ∧ 3*xH+r < 2*u then 1 else 0) : ℤ)) : ℤ) = (u:ℤ) + ((if u%3 = 1 then 1 else if u%3 = 2 then -1 else 0) : ℤ)*(if r = 1 then 2 else -1) := by
  rw [hitTotal_floor u r hu hr]
  have h : u%3 = 0 ∨ u%3 = 1 ∨ u%3 = 2 := by omega
  interval_cases r <;> rcases h with h|h|h <;> simp [h] <;> omega
set_option maxHeartbeats 3000000 in
theorem coprime_grid_pair_count (u v : ℕ) (hu : 0 < u) (hv : 0 < v) (hc : u.Coprime v) :
    3*(∑ j ∈ range ((u*v)*3),
      if u ≤ j%(3*u) ∧ j%(3*u) < 2*u ∧ v ≤ j%(3*v) ∧ j%(3*v) < 2*v
      then (1:ℤ) else 0) = (u:ℤ)*(v:ℤ)+2*((if u%3 = 1 then 1 else if u%3 = 2 then -1 else 0) : ℤ)*((if v%3 = 1 then 1 else if v%3 = 2 then -1 else 0) : ℤ) := by
  let G (r : ℕ) := ∑ q ∈ range (u*v), ((if u ≤ 3*((q%u) : ℕ)+r ∧ 3*((q%u) : ℕ)+r < 2*u then 1 else 0) : ℤ) * ((if v ≤ 3*((q%v) : ℕ)+r ∧ 3*((q%v) : ℕ)+r < 2*v then 1 else 0) : ℤ)
  have h1 :
      (∑ j ∈ range ((u*v)*3),
        if u ≤ j%(3*u) ∧ j%(3*u) < 2*u ∧ v ≤ j%(3*v) ∧ j%(3*v) < 2*v
        then (1:ℤ) else 0) = ∑ r ∈ range 3, G r := by
    rw [pair_blocks, sum_comm]
    apply sum_congr rfl
    intro r hr
    unfold G
    apply sum_congr rfl
    intro q _
    rw [triple_mod q r u hu (mem_range.mp hr), triple_mod q r v hv (mem_range.mp hr)]
    skip
    have eu : (q%u)*3+r = 3*(q%u)+r := by omega
    have ev : (q%v)*3+r = 3*(q%v)+r := by omega
    rw [eu, ev]
    have eq : (u ≤ 3*(q%u)+r ∧ 3*(q%u)+r < 2*u ∧ v ≤ 3*(q%v)+r ∧
        3*(q%v)+r < 2*v) ↔ ((u ≤ 3*(q%u)+r ∧ 3*(q%u)+r < 2*u) ∧
        (v ≤ 3*(q%v)+r ∧ 3*(q%v)+r < 2*v)) := by tauto
    simp only [eq]
    by_cases A : u ≤ 3*(q%u)+r ∧ 3*(q%u)+r < 2*u <;>
      by_cases B : v ≤ 3*(q%v)+r ∧ 3*(q%v)+r < 2*v <;>
      simp only [A, B, true_and, false_and, and_true, and_false, ite_true, ite_false, mul_zero,
        zero_mul, one_mul]
  have h2 (r : ℕ) : G r = ((∑ xH ∈ range u, ((if u ≤ 3*xH+r ∧ 3*xH+r < 2*u then 1 else 0) : ℤ)) : ℤ) * ((∑ xH ∈ range v, ((if v ≤ 3*xH+r ∧ 3*xH+r < 2*v then 1 else 0) : ℤ)) : ℤ) := by
    unfold G
    rw [crt_sum_int u v hu hv hc (fun x y => ((if u ≤ 3*x+r ∧ 3*x+r < 2*u then 1 else 0) : ℤ) * ((if v ≤ 3*y+r ∧ 3*y+r < 2*v then 1 else 0) : ℤ))]
    rw [sum_mul]
    simp_rw [mul_sum]
  have h3 : 9*(∑ r ∈ range 3, G r) = 3*((u:ℤ)*(v:ℤ)+2*((if u%3 = 1 then 1 else if u%3 = 2 then -1 else 0) : ℤ)*((if v%3 = 1 then 1 else if v%3 = 2 then -1 else 0) : ℤ)) := by
    rw [mul_sum]
    calc
      _ = ∑ r ∈ range 3, ((u:ℤ)+((if u%3 = 1 then 1 else if u%3 = 2 then -1 else 0) : ℤ)*(if r=1 then 2 else -1)) *
          ((v:ℤ)+((if v%3 = 1 then 1 else if v%3 = 2 then -1 else 0) : ℤ)*(if r=1 then 2 else -1)) := by
        apply sum_congr rfl
        intro r hr
        rw [h2, ← hitTotal_eval u r hu (mem_range.mp hr),
          ← hitTotal_eval v r hv (mem_range.mp hr)]
        ring
      _ = _ := by
        generalize ((if u%3 = 1 then 1 else if u%3 = 2 then -1 else 0) : ℤ) = mu
        generalize ((if v%3 = 1 then 1 else if v%3 = 2 then -1 else 0) : ℤ) = mv
        norm_num [sum_range_succ]
        ring
  rw [h1]
  linarith
set_option maxHeartbeats 3000000 in
private lemma grid_sum_hit (n a : ℕ) (ha : a ∈ Icc 1 n) :
    3*(∑ j ∈ range (((3 * Nat.factorial n) : ℕ)), ((if a ∈ (((Icc 1 n).filter fun xA => 2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ) < 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) ∧ 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) < 4*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ)) : Finset ℕ) then 1 else 0) : ℤ)) = (((3 * Nat.factorial n) : ℕ) : ℤ) := by
  have hT : ({a} : Finset ℕ) ⊆ Icc 1 n := by simpa using ha
  have he (j : ℕ) : (({a} ∩ (((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)).card:ℤ) = ((if a ∈ (((Icc 1 n).filter fun xA => 2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ) < 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) ∧ 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) < 4*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ)) : Finset ℕ) then 1 else 0) : ℤ) := by
    have eq : ({a} ∩ (((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ) : Finset ℕ) =
        if a ∈ (((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ) then {a} else ∅ := by
      split_ifs with hm
      · exact Finset.singleton_inter_of_mem hm
      · exact Finset.singleton_inter_of_notMem hm
    rw [eq]
    skip
    split <;> simp
  have hm := factorial_grid_mean n {a} hT
  simp_rw [he, card_singleton, Nat.cast_one, sum_sub_distrib, ← mul_sum] at hm
  simpa using sub_eq_zero.mp hm
set_option maxHeartbeats 3000000 in
private lemma grid_sum_centered_diag (n a : ℕ) (ha : a ∈ Icc 1 n) :
    ∑ j ∈ range (((3 * Nat.factorial n) : ℕ)), ((3*((if a ∈ (((Icc 1 n).filter fun xA => 2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ) < 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) ∧ 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) < 4*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ)) : Finset ℕ) then 1 else 0) : ℤ)-1) : ℤ) * ((3*((if a ∈ (((Icc 1 n).filter fun xA => 2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ) < 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) ∧ 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) < 4*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ)) : Finset ℕ) then 1 else 0) : ℤ)-1) : ℤ) = 2*(((3 * Nat.factorial n) : ℕ) : ℤ) := by
  have hw (j : ℕ) :
      ((3*((if a ∈ (((Icc 1 n).filter fun xA => 2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ) < 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) ∧ 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) < 4*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ)) : Finset ℕ) then 1 else 0) : ℤ)-1) : ℤ) * ((3*((if a ∈ (((Icc 1 n).filter fun xA => 2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ) < 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) ∧ 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) < 4*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ)) : Finset ℕ) then 1 else 0) : ℤ)-1) : ℤ) = 3*((if a ∈ (((Icc 1 n).filter fun xA => 2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ) < 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) ∧ 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) < 4*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ)) : Finset ℕ) then 1 else 0) : ℤ)+1 := by
    skip
    split <;> decide
  simp_rw [hw, sum_add_distrib, ← mul_sum, grid_sum_hit n a ha]
  simp
  ring
set_option maxHeartbeats 3000000 in
private lemma simultaneous_repeat (u v g : ℕ) :
    ∑ j ∈ range (((u*v)*3)*g), ((if u ≤ j%(3*u) ∧ j%(3*u) < 2*u ∧ v ≤ j%(3*v) ∧ j%(3*v) < 2*v then 1 else 0) : ℤ) =
      (g:ℤ) * ∑ j ∈ range ((u*v)*3), ((if u ≤ j%(3*u) ∧ j%(3*u) < 2*u ∧ v ≤ j%(3*v) ∧ j%(3*v) < 2*v then 1 else 0) : ℤ) := by
  rw [show (u*v*3)*g = g*(u*v*3) by ring, sum_blocks]
  have period (q r : ℕ) : ((if u ≤ ((q*(u*v*3)+r) : ℕ)%(3*u) ∧ ((q*(u*v*3)+r) : ℕ)%(3*u) < 2*u ∧ v ≤ ((q*(u*v*3)+r) : ℕ)%(3*v) ∧ ((q*(u*v*3)+r) : ℕ)%(3*v) < 2*v then 1 else 0) : ℤ) = ((if u ≤ r%(3*u) ∧ r%(3*u) < 2*u ∧ v ≤ r%(3*v) ∧ r%(3*v) < 2*v then 1 else 0) : ℤ) := by
    skip
    have h1 : (q*(u*v*3)+r)%(3*u) = r%(3*u) := by
      rw [show q*(u*v*3)+r = (3*u)*(q*v)+r by ring, Nat.mul_add_mod]
    have h2 : (q*(u*v*3)+r)%(3*v) = r%(3*v) := by
      rw [show q*(u*v*3)+r = (3*v)*(q*u)+r by ring, Nat.mul_add_mod]
    simp only [h1,h2]
  simp_rw [period]
  simp
set_option maxHeartbeats 3000000 in
private lemma both_grid_refine (n a b u v d m : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v)
    (hda : d = 3*a*v) (hdb : d = 3*b*u) :
    (∑ j ∈ range (d*m), ((if a ∈ (((Icc 1 n).filter fun xA => 2*(((d*m) : ℕ) : ℕ) < 3*((2*j+1)*xA % (2*(((d*m) : ℕ) : ℕ))) ∧ 3*((2*j+1)*xA % (2*(((d*m) : ℕ) : ℕ))) < 4*(((d*m) : ℕ) : ℕ)) : Finset ℕ) ∧ b ∈ (((Icc 1 n).filter fun xA => 2*(((d*m) : ℕ) : ℕ) < 3*((2*j+1)*xA % (2*(((d*m) : ℕ) : ℕ))) ∧ 3*((2*j+1)*xA % (2*(((d*m) : ℕ) : ℕ))) < 4*(((d*m) : ℕ) : ℕ)) : Finset ℕ) then 1 else 0) : ℤ)) =
      (m:ℤ) * ∑ j ∈ range d, ((if a ∈ (((Icc 1 n).filter fun xA => 2*d < 3*((2*j+1)*xA % (2*d)) ∧ 3*((2*j+1)*xA % (2*d)) < 4*d) : Finset ℕ) ∧ b ∈ (((Icc 1 n).filter fun xA => 2*d < 3*((2*j+1)*xA % (2*d)) ∧ 3*((2*j+1)*xA % (2*d)) < 4*d) : Finset ℕ) then 1 else 0) : ℤ) := by
  rw [sum_blocks, mul_sum]
  apply sum_congr rfl
  intro q _
  trans ∑ _r ∈ range m, ((if a ∈ (((Icc 1 n).filter fun xA => 2*d < 3*((2*q+1)*xA % (2*d)) ∧ 3*((2*q+1)*xA % (2*d)) < 4*d) : Finset ℕ) ∧ b ∈ (((Icc 1 n).filter fun xA => 2*d < 3*((2*q+1)*xA % (2*d)) ∧ 3*((2*q+1)*xA % (2*d)) < 4*d) : Finset ℕ) then 1 else 0) : ℤ)
  · apply sum_congr rfl
    intro r hr
    have e1 : a ∈ (((Icc 1 n).filter fun xA => 2*((d*m) : ℕ) < 3*((2*((q*m+r) : ℕ)+1)*xA % (2*((d*m) : ℕ))) ∧ 3*((2*((q*m+r) : ℕ)+1)*xA % (2*((d*m) : ℕ))) < 4*((d*m) : ℕ)) : Finset ℕ) ↔ a ∈ (((Icc 1 n).filter fun xA => 2*d < 3*((2*q+1)*xA % (2*d)) ∧ 3*((2*q+1)*xA % (2*d)) < 4*d) : Finset ℕ) := by
      simpa [hda] using arc_refined n a v m q r ha hv (mem_range.mp hr)
    have e2 : b ∈ (((Icc 1 n).filter fun xA => 2*((d*m) : ℕ) < 3*((2*((q*m+r) : ℕ)+1)*xA % (2*((d*m) : ℕ))) ∧ 3*((2*((q*m+r) : ℕ)+1)*xA % (2*((d*m) : ℕ))) < 4*((d*m) : ℕ)) : Finset ℕ) ↔ b ∈ (((Icc 1 n).filter fun xA => 2*d < 3*((2*q+1)*xA % (2*d)) ∧ 3*((2*q+1)*xA % (2*d)) < 4*d) : Finset ℕ) := by
      simpa [hdb] using arc_refined n b u m q r hb hu (mem_range.mp hr)
    skip
    exact if_congr (and_congr e1 e2) rfl rfl
  · simp
set_option maxHeartbeats 3000000 in
theorem factorial_pair_covariance (n a b : ℕ) (ha : a ∈ Icc 1 n)
    (hb : b ∈ Icc 1 n) (hne : a ≠ b) :
    ((((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ).1*(((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ).2) : ℕ) : ℤ) *
      (∑ j ∈ range (((3 * Nat.factorial n) : ℕ)), ((3*((if a ∈ (((Icc 1 n).filter fun xA => 2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ) < 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) ∧ 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) < 4*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ)) : Finset ℕ) then 1 else 0) : ℤ)-1) : ℤ) * ((3*((if b ∈ (((Icc 1 n).filter fun xA => 2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ) < 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) ∧ 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) < 4*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ)) : Finset ℕ) then 1 else 0) : ℤ)-1) : ℤ))
      = 2*(((3 * Nat.factorial n) : ℕ) : ℤ)*((if (((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)).1 : ℕ)%3 = 1 then 1 else if (((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)).1 : ℕ)%3 = 2 then -1 else 0) : ℤ)*((if (((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)).2 : ℕ)%3 = 1 then 1 else if (((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)).2 : ℕ)%3 = 2 then -1 else 0) : ℤ) := by
  let g := a.gcd b
  let u := ((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)).1
  let v := ((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)).2
  have ha' : 0 < a := (mem_Icc.mp ha).1
  have hb' : 0 < b := (mem_Icc.mp hb).1
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha'
  have hgu : g*u = a := by
    dsimp [g,u]
    rw [Nat.mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left a b)]
  have hgv : g*v = b := by
    dsimp [g,v]
    rw [Nat.mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_right a b)]
  obtain ⟨hu,hv,hcop,_⟩ := rp_facts ha' hb' hne
  change 0<u at hu
  change 0<v at hv
  change u.Coprime v at hcop
  have had := Nat.dvd_factorial ha' (mem_Icc.mp ha).2
  have hbd := Nat.dvd_factorial hb' (mem_Icc.mp hb).2
  have hgd : g ∣ Nat.factorial n := dvd_trans (Nat.gcd_dvd_left a b) had
  obtain ⟨s,hs⟩ := hgd
  rw [← hgu, hs] at had
  rw [← hgv, hs] at hbd
  obtain ⟨m,hm⟩ := hcop.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mul_dvd_mul_left hg had) (Nat.dvd_of_mul_dvd_mul_left hg hbd)
  let d := ((u*v)*3)*g
  have hda : d = 3*a*v := by dsimp [d]; rw [← hgu]; ring
  have hdb : d = 3*b*u := by dsimp [d]; rw [← hgv]; ring
  have hcells : ((3 * Nat.factorial n) : ℕ) = d*m := by skip; rw [hs,hm]; dsimp [d]; ring
  have hcore (j : ℕ) : ((if a ∈ (((Icc 1 n).filter fun xA => 2*d < 3*((2*j+1)*xA % (2*d)) ∧ 3*((2*j+1)*xA % (2*d)) < 4*d) : Finset ℕ) ∧ b ∈ (((Icc 1 n).filter fun xA => 2*d < 3*((2*j+1)*xA % (2*d)) ∧ 3*((2*j+1)*xA % (2*d)) < 4*d) : Finset ℕ) then 1 else 0) : ℤ) = ((if u ≤ j%(3*u) ∧ j%(3*u) < 2*u ∧ v ≤ j%(3*v) ∧ j%(3*v) < 2*v then 1 else 0) : ℤ) := by
    have h1 := arc_residue n a v j ha' hv
    have h2 := arc_residue n b u j hb' hu
    rw [← hda] at h1
    rw [← hdb] at h2
    skip
    apply if_congr _ rfl rfl
    tauto
  have hB : 3*(∑ j ∈ range (((3 * Nat.factorial n) : ℕ)), ((if a ∈ (((Icc 1 n).filter fun xA => 2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ) < 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) ∧ 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) < 4*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ)) : Finset ℕ) ∧ b ∈ (((Icc 1 n).filter fun xA => 2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ) < 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) ∧ 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) < 4*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ)) : Finset ℕ) then 1 else 0) : ℤ)) =
      (m:ℤ)*(g:ℤ)*((u:ℤ)*(v:ℤ)+2*((if u%3 = 1 then 1 else if u%3 = 2 then -1 else 0) : ℤ)*((if v%3 = 1 then 1 else if v%3 = 2 then -1 else 0) : ℤ)) := by
    rw [hcells, both_grid_refine n a b u v d m ha' hb' hu hv hda hdb]
    simp_rw [hcore]
    change 3*((m:ℤ)*(∑ j ∈ range (((u*v)*3)*g), ((if u ≤ j%(3*u) ∧ j%(3*u) < 2*u ∧ v ≤ j%(3*v) ∧ j%(3*v) < 2*v then 1 else 0) : ℤ))) = _
    rw [simultaneous_repeat]
    have h := coprime_grid_pair_count u v hu hv hcop
    change 3*(∑ j ∈ range ((u*v)*3), ((if u ≤ j%(3*u) ∧ j%(3*u) < 2*u ∧ v ≤ j%(3*v) ∧ j%(3*v) < 2*v then 1 else 0) : ℤ)) = _ at h
    calc
      _ = (m:ℤ)*(g:ℤ)*(3*∑ j ∈ range ((u*v)*3), ((if u ≤ j%(3*u) ∧ j%(3*u) < 2*u ∧ v ≤ j%(3*v) ∧ j%(3*v) < 2*v then 1 else 0) : ℤ)) := by ring
      _ = _ := by rw [h]
  have hexpand (j : ℕ) :
      ((3*((if a ∈ (((Icc 1 n).filter fun xA => 2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ) < 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) ∧ 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) < 4*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ)) : Finset ℕ) then 1 else 0) : ℤ)-1) : ℤ)*((3*((if b ∈ (((Icc 1 n).filter fun xA => 2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ) < 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) ∧ 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) < 4*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ)) : Finset ℕ) then 1 else 0) : ℤ)-1) : ℤ) =
        9*((if a ∈ (((Icc 1 n).filter fun xA => 2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ) < 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) ∧ 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) < 4*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ)) : Finset ℕ) ∧ b ∈ (((Icc 1 n).filter fun xA => 2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ) < 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) ∧ 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) < 4*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ)) : Finset ℕ) then 1 else 0) : ℤ) - 3*((if a ∈ (((Icc 1 n).filter fun xA => 2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ) < 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) ∧ 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) < 4*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ)) : Finset ℕ) then 1 else 0) : ℤ) -
        3*((if b ∈ (((Icc 1 n).filter fun xA => 2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ) < 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) ∧ 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) < 4*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ)) : Finset ℕ) then 1 else 0) : ℤ) + 1 := by
    by_cases ea : a ∈ (((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ) <;> by_cases eb : b ∈ (((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ) <;>
      norm_num [ea, eb]
  have hsum : (∑ j ∈ range (((3 * Nat.factorial n) : ℕ)), ((3*((if a ∈ (((Icc 1 n).filter fun xA => 2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ) < 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) ∧ 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) < 4*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ)) : Finset ℕ) then 1 else 0) : ℤ)-1) : ℤ) * ((3*((if b ∈ (((Icc 1 n).filter fun xA => 2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ) < 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) ∧ 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) < 4*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ)) : Finset ℕ) then 1 else 0) : ℤ)-1) : ℤ)) =
      9*(∑ j ∈ range (((3 * Nat.factorial n) : ℕ)), ((if a ∈ (((Icc 1 n).filter fun xA => 2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ) < 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) ∧ 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) < 4*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ)) : Finset ℕ) ∧ b ∈ (((Icc 1 n).filter fun xA => 2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ) < 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) ∧ 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) < 4*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ)) : Finset ℕ) then 1 else 0) : ℤ)) - (((3 * Nat.factorial n) : ℕ) : ℤ) := by
    simp_rw [hexpand, sum_add_distrib, sum_sub_distrib, ← mul_sum,
      grid_sum_hit n a ha, grid_sum_hit n b hb]
    simp
  have H : (((3 * Nat.factorial n) : ℕ) : ℤ) = (u:ℤ)*(v:ℤ)*3*g*m := by
    exact_mod_cast hcells
  have hs2 : (∑ j ∈ range (((3 * Nat.factorial n) : ℕ)), ((3*((if a ∈ (((Icc 1 n).filter fun xA => 2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ) < 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) ∧ 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) < 4*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ)) : Finset ℕ) then 1 else 0) : ℤ)-1) : ℤ) * ((3*((if b ∈ (((Icc 1 n).filter fun xA => 2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ) < 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) ∧ 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) < 4*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ)) : Finset ℕ) then 1 else 0) : ℤ)-1) : ℤ)) =
        6*(m:ℤ)*(g:ℤ)*((if u%3 = 1 then 1 else if u%3 = 2 then -1 else 0) : ℤ)*((if v%3 = 1 then 1 else if v%3 = 2 then -1 else 0) : ℤ) := by
    nlinarith [hsum, hB, H]
  change ((u*v:ℕ):ℤ) * _ = 2*(((3 * Nat.factorial n) : ℕ):ℤ)*((if u%3 = 1 then 1 else if u%3 = 2 then -1 else 0) : ℤ)*((if v%3 = 1 then 1 else if v%3 = 2 then -1 else 0) : ℤ)
  rw [hs2, H]
  push_cast
  ring
set_option maxHeartbeats 3000000 in
private lemma modSign_upper (u v : ℕ) :
    ((((if u%3 = 1 then 1 else if u%3 = 2 then -1 else 0) : ℤ)*((if v%3 = 1 then 1 else if v%3 = 2 then -1 else 0) : ℤ):ℤ):ℚ) ≤ if (u*v)%3 = 1 then 1 else 0 := by
  have hu : u%3 = 0 ∨ u%3 = 1 ∨ u%3 = 2 := by omega
  have hv : v%3 = 0 ∨ v%3 = 1 ∨ v%3 = 2 := by omega
  rw [Nat.mul_mod]
  rcases hu with h|h|h <;> rcases hv with j|j|j <;> norm_num [h, j]
set_option maxHeartbeats 3000000 in
theorem factorial_grid_variance (n : ℕ) (T : Finset ℕ) (hT : T ⊆ Icc 1 n) :
    350 * (∑ j ∈ range (((3 * Nat.factorial n) : ℕ)),
        (3 * ((T ∩ (((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)).card : ℤ) - (T.card : ℤ))^2)
      ≤ (((3 * Nat.factorial n) : ℕ) : ℤ) * (T.card : ℤ) * (25 * (T.card : ℤ) + 1459) := by
  let Y (a j : ℕ) : ℚ := (((3*((if a ∈ (((Icc 1 n).filter fun xA => 2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ) < 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) ∧ 3*((2*j+1)*xA % (2*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ))) < 4*(((((3 * Nat.factorial n) : ℕ)) : ℕ) : ℕ)) : Finset ℕ) then 1 else 0) : ℤ)-1) : ℤ) : ℤ)
  have hp (a : ℕ) (ha : a ∈ T) : 0<a := (mem_Icc.mp (hT ha)).1
  have hdiag (a : ℕ) (ha : a ∈ T) : ∑ j ∈ range (((3 * Nat.factorial n) : ℕ)), Y a j * Y a j = 2*(((3 * Nat.factorial n) : ℕ):ℚ) := by
    dsimp [Y]
    exact_mod_cast grid_sum_centered_diag n a (hT ha)
  have hoff (a : ℕ) (ha : a ∈ T) (b : ℕ) (hb : b ∈ T) (hne : a ≠ b) :
      (∑ j ∈ range (((3 * Nat.factorial n) : ℕ)), Y a j * Y b j) ≤
        2*(((3 * Nat.factorial n) : ℕ):ℚ)*((if ((((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).1*((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).2) : ℕ) % 3 = 1 then 1 / (((((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).1*((((((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)) : ℕ × ℕ) : ℕ × ℕ).2) : ℕ) : ℚ) else 0) : ℚ) := by
    let p := (((a / a.gcd b, b / a.gcd b)) : ℕ × ℕ)
    obtain ⟨hu,hv,_,_⟩ := rp_facts (hp a ha) (hp b hb) hne
    have hP : 0 < (((p.1*p.2) : ℕ) : ℚ) := by skip; positivity
    have hh : (((p.1*p.2) : ℕ):ℚ)*(∑ j ∈ range (((3 * Nat.factorial n) : ℕ)), Y a j * Y b j) =
        2*(((3 * Nat.factorial n) : ℕ):ℚ)*((((if p.1%3 = 1 then 1 else if p.1%3 = 2 then -1 else 0) : ℤ):ℤ):ℚ)*((((if p.2%3 = 1 then 1 else if p.2%3 = 2 then -1 else 0) : ℤ):ℤ):ℚ) := by
      dsimp [Y]
      exact_mod_cast factorial_pair_covariance n a b (hT ha) (hT hb) hne
    have hupp := mul_le_mul_of_nonneg_left (modSign_upper p.1 p.2)
      (show 0 ≤ 2*(((3 * Nat.factorial n) : ℕ):ℚ) by positivity)
    have hxx : (((p.1*p.2) : ℕ):ℚ)*((if ((p.1*p.2) : ℕ) % 3 = 1 then 1 / (((p.1*p.2) : ℕ) : ℚ) else 0) : ℚ) =
        if ((p.1*p.2) : ℕ) % 3 = 1 then 1 else 0 := by
      skip
      split
      · field_simp
      · simp
    apply le_of_mul_le_mul_left _ hP
    change (((p.1*p.2) : ℕ):ℚ)*(∑ j ∈ range (((3 * Nat.factorial n) : ℕ)), Y a j*Y b j) ≤
      (((p.1*p.2) : ℕ):ℚ)*(2*(((3 * Nat.factorial n) : ℕ):ℚ)*((if ((p.1*p.2) : ℕ) % 3 = 1 then 1 / (((p.1*p.2) : ℕ) : ℚ) else 0) : ℚ))
    rw [hh, show (((p.1*p.2) : ℕ):ℚ)*(2*(((3 * Nat.factorial n) : ℕ):ℚ)*((if ((p.1*p.2) : ℕ) % 3 = 1 then 1 / (((p.1*p.2) : ℕ) : ℚ) else 0) : ℚ)) =
      2*(((3 * Nat.factorial n) : ℕ):ℚ)*((((p.1*p.2) : ℕ):ℚ)*((if ((p.1*p.2) : ℕ) % 3 = 1 then 1 / (((p.1*p.2) : ℕ) : ℚ) else 0) : ℚ)) by ring, hxx]
    skip
    rw [Int.cast_mul] at hupp
    simpa only [mul_assoc] using hupp
  have hvar := variance_from_pair_cov T (((3 * Nat.factorial n) : ℕ)) Y hp hdiag hoff
  have hz (j : ℕ) : (∑ a ∈ T, Y a j) =
      3*((T ∩ (((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)).card:ℚ)-(T.card:ℚ) := by
    simp only [Y, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_one,
      sum_sub_distrib, ← mul_sum]
    have he : (∑ a ∈ T, (Int.cast (if a ∈ (((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ) then (1:ℤ) else 0):ℚ)) =
        ((T ∩ (((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)).card:ℚ) := by
      have hf : T.filter (fun a => a ∈ (((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) = T ∩ (((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ) := by
        ext a
        simp
      calc
        _ = ∑ a ∈ T, if a ∈ (((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ) then (1:ℚ) else 0 := by
          apply sum_congr rfl
          intro a _
          by_cases ha : a ∈ (((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ) <;> simp [ha]
        _ = _ := by rw [← sum_filter, hf]; simp
    rw [he]
    simp
  simp_rw [hz] at hvar
  exact_mod_cast hvar
set_option maxHeartbeats 3000000 in
theorem sharpTest_at_least_22 (n : ℕ) (T : Finset ℕ) (hT : T ⊆ Icc 1 n)
    (hcard : 22 ≤ T.card) :
    -(100:ℤ)*((3 * Nat.factorial n) : ℕ) ≤ ∑ j ∈ range (((3 * Nat.factorial n) : ℕ)), (((-1 : ℤ)^T.card * ((if ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 0 then 300 else if ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 1 then -300 else (((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun pW => pW.1 == ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).image (fun xW => xW / ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).gcd id))).map Prod.snd).getD (if ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 2 then 164 else 0)) : ℤ)) : ℤ) :=
  factorial_grid_large_of_variance n T hT hcard (factorial_grid_variance n T hT)
set_option maxHeartbeats 3000000 in
private lemma weight_ge_linear (H : Finset ℕ) : 300-600*(H.card:ℤ) ≤ ((if H.card = 0 then 300 else if H.card = 1 then -300 else (((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun pW => pW.1 == H.image (fun xW => xW / H.gcd id))).map Prod.snd).getD (if H.card = 2 then 164 else 0)) : ℤ) := by
  by_cases h0 : H.card = 0
  · norm_num [h0]
  · by_cases h1 : H.card = 1
    · norm_num [h1]
    · have hh : (2:ℤ) ≤ (H.card:ℤ) := by exact_mod_cast (show 2 ≤ H.card by omega)
      have hb := (weight_bounds H).1
      omega
set_option maxHeartbeats 3000000 in
theorem sharpTest_card_two (n : ℕ) (T : Finset ℕ) (ht : T ⊆ Icc 1 n) (hc : T.card = 2) :
    -(100:ℤ)*((3 * Nat.factorial n) : ℕ) ≤ ∑ j ∈ range (((3 * Nat.factorial n) : ℕ)), (((-1 : ℤ)^T.card * ((if ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 0 then 300 else if ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 1 then -300 else (((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun pW => pW.1 == ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).image (fun xW => xW / ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).gcd id))).map Prod.snd).getD (if ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 2 then 164 else 0)) : ℤ)) : ℤ) := by
  let x (j : ℕ) : ℤ := (T ∩ (((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)).card
  have he (j : ℕ) : (((-1 : ℤ)^T.card * ((if ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 0 then 300 else if ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 1 then -300 else (((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun pW => pW.1 == ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).image (fun xW => xW / ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).gcd id))).map Prod.snd).getD (if ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 2 then 164 else 0)) : ℤ)) : ℤ) =
      ((if ((T ∩ (((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ).card = 0 then 300 else if ((T ∩ (((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ).card = 1 then -300 else (((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun pW => pW.1 == ((T ∩ (((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ).image (fun xW => xW / ((T ∩ (((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ).gcd id))).map Prod.snd).getD (if ((T ∩ (((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ).card = 2 then 164 else 0)) : ℤ) := by norm_num [hc]
  have hs : (∑ j ∈ range (((3 * Nat.factorial n) : ℕ)), (300-600*x j)) ≤
      ∑ j ∈ range (((3 * Nat.factorial n) : ℕ)), (((-1 : ℤ)^T.card * ((if ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 0 then 300 else if ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 1 then -300 else (((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun pW => pW.1 == ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).image (fun xW => xW / ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).gcd id))).map Prod.snd).getD (if ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 2 then 164 else 0)) : ℤ)) : ℤ) := by
    apply sum_le_sum
    intro j _
    rw [he]
    exact weight_ge_linear _
  have hmean := factorial_grid_mean n T ht
  change (∑ j ∈ range (((3 * Nat.factorial n) : ℕ)), (3*x j - (T.card:ℤ))) = 0 at hmean
  simp_rw [hc, sum_sub_distrib, ← mul_sum] at hmean
  generalize ∑ j ∈ range (((3 * Nat.factorial n) : ℕ)), (((-1 : ℤ)^T.card * ((if ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 0 then 300 else if ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 1 then -300 else (((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun pW => pW.1 == ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).image (fun xW => xW / ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).gcd id))).map Prod.snd).getD (if ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 2 then 164 else 0)) : ℤ)) : ℤ) = Ssum at hs ⊢
  simp_rw [sum_sub_distrib, ← mul_sum] at hs
  simp only [sum_const, card_range, nsmul_eq_mul] at hmean hs
  norm_num at hmean hs
  push_cast at hmean hs ⊢
  linarith
set_option maxHeartbeats 3000000 in
theorem test_iff_middle_cardinality : ((∀ n : ℕ, ∀ T ⊆ Icc 1 n, T.Nonempty → -(100:ℤ)*((3 * Nat.factorial n) : ℕ) ≤ ∑ j ∈ range (((3 * Nat.factorial n) : ℕ)), (((-1 : ℤ)^T.card * ((if ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 0 then 300 else if ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 1 then -300 else (((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun pW => pW.1 == ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).image (fun xW => xW / ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).gcd id))).map Prod.snd).getD (if ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 2 then 164 else 0)) : ℤ)) : ℤ)) : Prop) ↔ ((∀ n : ℕ, ∀ T ⊆ Icc 1 n, 3 ≤ T.card → T.card ≤ 21 → -(100:ℤ)*((3 * Nat.factorial n) : ℕ) ≤ ∑ j ∈ range (((3 * Nat.factorial n) : ℕ)), (((-1 : ℤ)^T.card * ((if ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 0 then 300 else if ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 1 then -300 else (((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun pW => pW.1 == ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).image (fun xW => xW / ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).gcd id))).map Prod.snd).getD (if ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 2 then 164 else 0)) : ℤ)) : ℤ)) : Prop) := by
  constructor
  · intro h n T ht h3 _
    exact h n T ht (by rw [← card_pos]; omega)
  · intro h n T ht hne
    by_cases h22 : 22 ≤ T.card
    · exact sharpTest_at_least_22 n T ht h22
    · by_cases h3 : 3 ≤ T.card
      · exact h n T ht h3 (by omega)
      · by_cases h2 : T.card = 2
        · exact sharpTest_card_two n T ht h2
        · have hpos := card_pos.mpr hne
          obtain ⟨a,rfl⟩ := card_eq_one.mp (show T.card = 1 by omega)
          have he := singleton_grid_slack n a (ht (mem_singleton_self a))
          linarith
set_option maxHeartbeats 3000000 in
theorem bergerMani_of_middle_cardinality (h : ((∀ n : ℕ, ∀ T ⊆ Icc 1 n, 3 ≤ T.card → T.card ≤ 21 → -(100:ℤ)*((3 * Nat.factorial n) : ℕ) ≤ ∑ j ∈ range (((3 * Nat.factorial n) : ℕ)), (((-1 : ℤ)^T.card * ((if ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 0 then 300 else if ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 1 then -300 else (((([({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102), ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178), ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234), ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178), ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]) : List (Finset ℕ × ℤ)).find? (fun pW => pW.1 == ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).image (fun xW => xW / ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).gcd id))).map Prod.snd).getD (if ((T ∩ (((((Icc 1 n).filter fun xA => 2*((((3 * Nat.factorial n) : ℕ)) : ℕ) < 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) ∧ 3*((2*j+1)*xA % (2*((((3 * Nat.factorial n) : ℕ)) : ℕ))) < 4*((((3 * Nat.factorial n) : ℕ)) : ℕ)) : Finset ℕ)) : Finset ℕ)) : Finset ℕ).card = 2 then 164 else 0)) : ℤ)) : ℤ)) : Prop)) :
    (∀ (n : ℕ) (𝓕 : Finset (Finset ℕ)), (∀ A ∈ 𝓕, A ⊆ Finset.Icc 1 n) → OMA.S_arxiv_2304_14167.SumIntersecting 𝓕 → 4 * 𝓕.card ≤ 2 ^ n) :=
  of_test (test_iff_middle_cardinality.mpr h)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2304_14167.main := by
  intro h1 h2
  exact bergerMani_of_middle_cardinality (fun n T hT h3 h21 => by
    by_cases h9 : T.card ≤ 9
    · exact h1 n T hT h3 h9
    · exact h2 n T hT (by omega) h21)

end OMA.R_arxiv_2304_14167_R4
