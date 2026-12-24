import OMAReductions.R_oeis_a349931_R3

-- Reduction oeis-a349931.R3.H2.R1
-- Credit: @Aranduil

/-!
# A simultaneous binary and ternary test for the last Wilf progression

For the complementary Bell numbers B, form the falling-factorial moments
of orders 3k, 3k+1 and 3k+2 and divide each triple by 3^k. They satisfy
an integral recurrence. Modulo three the operator E^3 - E + 1 in the time
shift maps block k to k times the preceding block. Its cube vanishes.
It follows that shifting by 78 and subtracting the original sequence
gives three times another integral solution of the same system. Tripling
the shift gives a factor of nine. This proves the ternary difference
bound for all orders and restricts a potential zero to 74 modulo 234.

H1 is the binary counterpart, using pairs of moments. H2 concerns
the common roots of two finite Newton sums. For depth d one only
needs the first d samples along each progression, regardless of how
large the candidate is. The mod-5 condition of the parent is preserved.

The weighted-sum identity is adapted from the parent reduction by
@TheBeems (Apache-2.0). The binary localization in H1 is motivated by
Amdeberhan, De Angelis and Moll, Complementary Bell Numbers:
Arithmetical Properties and Wilf's Conjecture.
-/

namespace OMA.R_oeis_a349931_R3_H2_R1

private lemma period (u : ℕ → ZMod 3)
    (hu : ∀ n, u (n+9) = u (n+3) - u n) (n : ℕ) : u (n+78) = u n := by
  let step : ZMod 3 × ZMod 3 × ZMod 3 → ZMod 3 × ZMod 3 × ZMod 3 :=
    fun (x,y,z) => (y,z,y-x)
  have hc : ∀ x y z : ZMod 3, (step^[26] (x,y,z)).1 = x := by
    unfold step
    decide +kernel
  have hi (j : ℕ) : step^[j] (u n, u (n+3), u (n+6)) =
      (u (n+3*j),u (n+3*j+3),u (n+3*j+6)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, Nat.mul_succ, ← Nat.add_assoc]
      dsimp [step]
      rw [← hu (n+3*j)]
  exact (congrArg Prod.fst (hi 26)).symm.trans (hc _ _ _)

set_option maxHeartbeats 2500000 in
private lemma gains :
  let System := fun a b c : ℕ → ℕ → ℤ =>
    ∀ n k,
      a (n+1) k = b n k + (3*(k:ℤ)-1)*a n k - k*c n (k-1) ∧
      b (n+1) k = c n k + (3*(k:ℤ))*b n k - (3*(k:ℤ)+1)*a n k ∧
      c (n+1) k = 3*a n (k+1) + (3*(k:ℤ)+1)*c n k - (3*(k:ℤ)+2)*b n k
  let Good := fun x : ℕ → ℤ =>
    ∃ a b c, System a b c ∧ ∀ n, a n 0 = x n
  let Gain := fun d e : ℕ =>
    ∀ x, Good x → ∃ y, Good y ∧ ∀ n, x (n+d) - x n = 3^e * y n
  Gain 78 1 ∧ Gain 234 2 := by
  intro System Good Gain
  let lower (a : (ℕ → ℕ → ℤ)) : (ℕ → ℕ → ℤ) :=
    fun n k => a (n+3) k - a (n+1) k + a n k
  have lower_system {a b c : (ℕ → ℕ → ℤ)} (h : System a b c) :
      System (lower a) (lower b) (lower c) := by
    intro n k
    obtain ⟨ha,hb,hc⟩ := h n k
    obtain ⟨ia,ib,ic⟩ := h (n+1) k
    obtain ⟨ja,jb,jc⟩ := h (n+3) k
    simp only [lower, show n+1+3 = n+3+1 by omega]
    constructor
    · linear_combination ja - ia + ha
    constructor
    · linear_combination jb - ib + hb
    · linear_combination jc - ic + hc

  have lower_congr {a b c : (ℕ → ℕ → ℤ)} (h : System a b c) (n k : ℕ) :
      ((lower a n k : ℤ) : ZMod 3) = k * (a n (k-1) : ZMod 3) ∧
      ((lower b n k : ℤ) : ZMod 3) = k * (b n (k-1) : ZMod 3) ∧
      ((lower c n k : ℤ) : ZMod 3) = k * (c n (k-1) : ZMod 3) := by
    have ha (m j : ℕ) : (a (m+1) j : ZMod 3) =
        (b m j : ZMod 3) + (3*j - 1)*(a m j : ZMod 3) - j*(c m (j-1) : ZMod 3) := by
      rw [(h m j).1]
      push_cast
      rfl
    have hb (m j : ℕ) : (b (m+1) j : ZMod 3) =
        (c m j : ZMod 3) + 3*j*(b m j : ZMod 3) - (3*j+1)*(a m j : ZMod 3) := by
      rw [(h m j).2.1]
      push_cast
      rfl
    have hc (m j : ℕ) : (c (m+1) j : ZMod 3) =
        3*(a m (j+1) : ZMod 3) + (3*j+1)*(c m j : ZMod 3) -
        (3*j+2)*(b m j : ZMod 3) := by
      rw [(h m j).2.2]
      push_cast
      rfl
    have h3 : (3 : ZMod 3) = 0 := by decide
    simp only [h3, zero_mul, zero_add, one_mul, zero_sub, neg_mul] at ha hb hc
    simp only [lower, Int.cast_add, Int.cast_sub, show n+3 = n+1+1+1 by omega, ha, hb, hc]
    clear h3 ha hb hc h
    constructor
    · grind
    constructor <;> grind

  have triple_congr {a b c : (ℕ → ℕ → ℤ)} (h : System a b c) (n k : ℕ) :
      (a (n+9) k : ZMod 3) = (a (n+3) k : ZMod 3) - a n k ∧
      (b (n+9) k : ZMod 3) = (b (n+3) k : ZMod 3) - b n k ∧
      (c (n+9) k : ZMod 3) = (c (n+3) k : ZMod 3) - c n k := by
    have hp : (k : ZMod 3) * ((k-1 : ℕ) : ZMod 3) * ((k-1-1 : ℕ) : ZMod 3) = 0 := by
      rcases k with _ | _ | k
      · norm_num
      · norm_num
      · rw [Nat.succ_sub_one, Nat.succ_sub_one]
        push_cast
        exact (by decide : ∀ t : ZMod 3, (t+1+1)*(t+1)*t = 0) k
    obtain ⟨x,y,z⟩ := lower_congr (lower_system (lower_system h)) n k
    obtain ⟨x',y',z'⟩ := lower_congr (lower_system h) n (k-1)
    obtain ⟨x'',y'',z''⟩ := lower_congr h n (k-1-1)
    rw [x',x'',← mul_assoc,← mul_assoc,hp,zero_mul] at x
    rw [y',y'',← mul_assoc,← mul_assoc,hp,zero_mul] at y
    rw [z',z'',← mul_assoc,← mul_assoc,hp,zero_mul] at z
    simp only [lower, Int.cast_add, Int.cast_sub, Nat.add_assoc] at x y z
    constructor
    · grind
    constructor <;> grind
  have gain78 : Gain 78 1 := by
    intro x hx
    obtain ⟨a,b,c,h,hx⟩ := hx
    let diff (v : (ℕ → ℕ → ℤ)) : (ℕ → ℕ → ℤ) := fun n k => (v (n+78) k - v n k) / 3
    have invariant (v : (ℕ → ℕ → ℤ))
        (hv : ∀ n k, (v (n+9) k : ZMod 3) = (v (n+3) k : ZMod 3) - v n k)
        (n k : ℕ) : 3 * diff v n k = v (n+78) k - v n k := by
      have he := period (fun i => (v i k : ZMod 3)) (fun i => hv i k) n
      have hdiv : ((3:ℕ) : ℤ) ∣ v (n+78) k - v n k := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
        exact he
      exact Int.mul_ediv_cancel' hdiv
    have ha := invariant a (fun n k => (triple_congr h n k).1)
    have hb := invariant b (fun n k => (triple_congr h n k).2.1)
    have hc := invariant c (fun n k => (triple_congr h n k).2.2)
    refine ⟨fun n => diff a n 0, ⟨diff a, diff b, diff c, ?_, fun _ => rfl⟩, ?_⟩
    · intro n k
      obtain ⟨ia,ib,ic⟩ := h (n+78) k
      obtain ⟨ja,jb,jc⟩ := h n k
      have eq : n+1+78 = n+78+1 := by omega
      rw [← eq] at ia ib ic
      constructor
      · apply mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0)
        linear_combination ha (n+1) k + ia - ja - hb n k - (3*(k:ℤ)-1)*ha n k + k*hc n (k-1)
      constructor
      · apply mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0)
        linear_combination hb (n+1) k + ib - jb - hc n k - (3*(k:ℤ))*hb n k + (3*(k:ℤ)+1)*ha n k
      · apply mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0)
        linear_combination hc (n+1) k + ic - jc - 3*ha n (k+1) - (3*(k:ℤ)+1)*hc n k + (3*(k:ℤ)+2)*hb n k
    · intro n
      rw [pow_one, ha, hx, hx]

  have combine {y z : ℕ → ℤ} (hy : Good y) (hz : Good z) (t : ℤ) (d : ℕ) :
      Good (fun n => y n + t * (2*z n + z (n+d))) := by
    obtain ⟨a,b,c,h,hx⟩ := hy
    obtain ⟨u,v,w,g,hu⟩ := hz
    let f (s r : (ℕ → ℕ → ℤ)) : (ℕ → ℕ → ℤ) := fun n k => s n k + t * (2*r n k + r (n+d) k)
    refine ⟨f a u, f b v, f c w, ?_, ?_⟩
    · intro n k
      obtain ⟨ha,hb,hc⟩ := h n k
      obtain ⟨ia,ib,ic⟩ := g n k
      obtain ⟨ja,jb,jc⟩ := g (n+d) k
      simp only [f, show n+1+d = n+d+1 by omega]
      constructor
      · linear_combination ha + t*(2*ia + ja)
      constructor
      · linear_combination hb + t*(2*ib + jb)
      · linear_combination hc + t*(2*ic + jc)
    · intro n
      simp only [f, hx, hu]

  have three_steps {d e : ℕ} {x y z : ℕ → ℤ}
      (hy : ∀ n, x (n+d) - x n = 3^(e+1) * y n)
      (hz : ∀ n, y (n+d) - y n = 3^(e+1) * z n) (n : ℕ) :
      x (n+d*3) - x n = 3^(e+1+1) * (y n + 3^e * (2*z n + z (n+d))) := by
    rw [show n+d*3 = n+d+d+d by omega, pow_succ]
    linear_combination hy n + hy (n+d) + hy (n+d+d) +
      (3:ℤ)^(e+1)*(2*hz n + hz (n+d))

  have gain_mul {d e : ℕ} (h : Gain d (e+1)) : Gain (d*3) (e+1+1) := by
    intro x hx
    obtain ⟨y,hy,ey⟩ := h x hx
    obtain ⟨z,hz,ez⟩ := h y hy
    exact ⟨_, combine hy hz (3^e) d, three_steps ey ez⟩
  exact ⟨gain78,gain_mul (e := 0) gain78⟩

private theorem wilf_weighted_succ {R : Type*} [CommRing R] (f : R → R) (n : ℕ) :
    (∑ k ∈ Finset.range (n+1+1), f (k : R) * (-1)^k * (Nat.stirlingSecond (n+1) k : R)) =
    ∑ k ∈ Finset.range (n+1), ((k : R) * f (k : R) - f ((k : R)+1)) *
      (-1)^k * (Nat.stirlingSecond n k : R) := by
  let action (f : R → R) (x : R) : R :=
      x * f x - f (x + 1)

  let weighted (f : R → R) (n : ℕ) : R :=
      ∑ k ∈ Finset.range (n+1), f (k : R) * (-1)^k * (Nat.stirlingSecond n k : R)

  let A (k : ℕ) : R :=
    f (k : R) * (-1)^k * ((k : R) * (Nat.stirlingSecond n k : R))
  let B (k : ℕ) : R :=
    f ((k : R) + 1) * (-1)^k * (Nat.stirlingSecond n k : R)
  have f₀ : A 0 = 0 := by simp [A]
  have f₁ : A (n+1) = 0 := by
    simp [A, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n)]
  have shifted : (∑ k ∈ Finset.range (n+1), A (k+1)) =
      ∑ k ∈ Finset.range (n+1), A k := by
    have s₁ := Finset.sum_range_succ' A (n+1)
    have s₂ := Finset.sum_range_succ A (n+1)
    rw [f₀, add_zero] at s₁
    rw [f₁, add_zero] at s₂
    exact s₁.symm.trans s₂
  change weighted f (n+1) = weighted (action f) n
  calc
    weighted f (n+1) =
        ∑ k ∈ Finset.range (n+1), (A (k+1) - B k) := by
      simp only [weighted]
      rw [Finset.sum_range_succ']
      simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, mul_zero, add_zero]
      apply Finset.sum_congr rfl
      intro k _
      rw [Nat.stirlingSecond_succ_succ]
      simp only [A, B, Nat.cast_add, Nat.cast_one, Nat.cast_mul, pow_succ]
      ring
    _ = (∑ k ∈ Finset.range (n+1), A k) -
        ∑ k ∈ Finset.range (n+1), B k := by rw [Finset.sum_sub_distrib, shifted]
    _ = weighted (action f) n := by
      simp only [weighted]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      simp only [A, B, action]
      ring

set_option maxRecDepth 18000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
private lemma bell_data :
  let System := fun a b c : ℕ → ℕ → ℤ =>
    ∀ n k,
      a (n+1) k = b n k + (3*(k:ℤ)-1)*a n k - k*c n (k-1) ∧
      b (n+1) k = c n k + (3*(k:ℤ))*b n k - (3*(k:ℤ)+1)*a n k ∧
      c (n+1) k = 3*a n (k+1) + (3*(k:ℤ)+1)*c n k - (3*(k:ℤ)+2)*b n k
  let Good := fun x : ℕ → ℤ =>
    ∃ a b c, System a b c ∧ ∀ n, a n 0 = x n
  let B : ℕ → ℤ := fun m =>
    ∑ k ∈ Finset.range (m+1), (-1 : ℤ)^k * (Nat.stirlingSecond m k : ℤ)
  Good B ∧ (27:ℤ) ∣ B 74 ∧ (27:ℤ) ∣ B 152 - 18 ∧ (27:ℤ) ∣ B 230 - 9 := by
  intro System Good B

  let fall : ℕ → ℤ → ℤ :=
    Nat.rec (fun _ => 1) (fun j f x => f x * (x - (j : ℤ)))
  have fall0 (x : ℤ) : fall 0 x = 1 := rfl
  have fallS (j : ℕ) (x : ℤ) : fall (j+1) x = fall j x * (x - (j : ℤ)) := rfl
  have translated (j : ℕ) (x : ℤ) :
      fall (j+1) (x+1) = fall (j+1) x + (j+1 : ℤ) * fall j x := by
    induction j with
    | zero => simp [fall0,fallS]
    | succ j ih =>
      rw [fallS (j+1) (x+1), ih, fallS (j+1) x, fallS j x]
      push_cast
      ring

  let moment (n j : ℕ) : ℤ :=
    ∑ k ∈ Finset.range (n+1), fall j k * (-1)^k * (Nat.stirlingSecond n k : ℤ)

  have first_step (n : ℕ) :
      moment (n+1) 0 = moment n 1 - moment n 0 := by
    unfold moment
    rw [wilf_weighted_succ, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp [fall0,fallS]
    ring

  have moment_step (n j : ℕ) :
      moment (n+1) (j+1) = moment n (j+2) + (j : ℤ) * moment n (j+1) -
        (j+1 : ℤ) * moment n j := by
    unfold moment
    rw [wilf_weighted_succ, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [translated, show fall (j+2) k = fall (j+1) k * ((k : ℤ) - ((j+1 : ℕ) : ℤ)) from rfl]
    push_cast
    ring

  let states : ℕ → ℕ → ℤ × ℤ × ℤ :=
    Nat.rec (fun k => (if k = 0 then 1 else 0, 0, 0)) (fun _ u k =>
      let s := u k
      (s.2.1 + (3*(k:ℤ)-1)*s.1 - k*(u (k-1)).2.2,
       s.2.2 + (3*(k:ℤ))*s.2.1 - (3*(k:ℤ)+1)*s.1,
       3*(u (k+1)).1 + (3*(k:ℤ)+1)*s.2.2 - (3*(k:ℤ)+2)*s.2.1))
  have state0 (k : ℕ) : states 0 k = (if k = 0 then 1 else 0, 0, 0) := rfl
  have stateS (n k : ℕ) : states (n+1) k =
      ((states n k).2.1 + (3*(k:ℤ)-1)*(states n k).1 - k*(states n (k-1)).2.2,
       (states n k).2.2 + (3*(k:ℤ))*(states n k).2.1 - (3*(k:ℤ)+1)*(states n k).1,
       3*(states n (k+1)).1 + (3*(k:ℤ)+1)*(states n k).2.2 - (3*(k:ℤ)+2)*(states n k).2.1) := rfl
  have at_zero (j : ℕ) : moment 0 (j+1) = 0 := by
    have h : fall (j+1) 0 = 0 := by
      induction j with
      | zero => simp [fall0,fallS]
      | succ j ih => rw [fallS (j+1) 0, ih, zero_mul]
    simp [moment, h]

  have normalized (n k : ℕ) :
      moment n (3*k) = 3^k * (states n k).1 ∧
      moment n (3*k+1) = 3^k * (states n k).2.1 ∧
      moment n (3*k+2) = 3^k * (states n k).2.2 := by
    induction n generalizing k with
    | zero =>
      cases k with
      | zero => simp [state0, at_zero, show moment 0 0 = 1 by simp [moment, fall0]]
      | succ k =>
        rw [Nat.mul_succ, at_zero (3*k+2), at_zero (3*k+3), at_zero (3*k+4)]
        simp [state0]
    | succ n ih =>
      obtain ⟨a,b,c⟩ := ih k
      rw [stateS]
      dsimp only
      constructor
      · cases k with
        | zero =>
          rw [first_step]
          norm_num at a b ⊢
          rw [a,b]
          ring
        | succ k =>
          have e : 3*(k+1) = 3*k+2+1 := by omega
          have h := moment_step n (3*k+2)
          rw [← e, show 3*k+2+2 = 3*(k+1)+1 by omega, b, a, (ih k).2.2] at h
          rw [h, Nat.succ_sub_one, pow_succ]
          push_cast
          ring
      constructor
      · rw [moment_step, a,b,c]
        push_cast
        ring
      · have h := moment_step n (3*k+1)
        rw [show 3*k+1+2 = 3*(k+1) by omega, (ih (k+1)).1, pow_succ, c, b] at h
        rw [h]
        push_cast
        ring

  have moment_good : Good (fun n => moment n 0) := by
    refine ⟨fun n k => (states n k).1, fun n k => (states n k).2.1,
      fun n k => (states n k).2.2, ?_, ?_⟩
    · intro n k
      dsimp only
      rw [stateS]
      exact ⟨rfl,rfl,rfl⟩
    · intro n
      simpa using (normalized n 0).1.symm

  let fall81 : ℕ → ZMod 81 → ZMod 81 :=
    Nat.rec (fun _ => 1) (fun j f x => f x * (x - (j : ZMod 81)))
  have f0 (x : ZMod 81) : fall81 0 x = 1 := rfl
  have fS (j : ℕ) (x : ZMod 81) : fall81 (j+1) x = fall81 j x * (x - (j : ZMod 81)) := rfl
  have top_zero (n : ℕ) : (moment n 9 : ZMod 81) = 0 := by
    have hf (k : ℤ) (j : ℕ) : (Int.cast (fall j k) : ZMod 81) = fall81 j (k : ZMod 81) := by
      induction j with
      | zero => simp [fall0,f0]
      | succ j ih =>
        rw [fallS j k, fS j, Int.cast_mul, ih, Int.cast_sub, Int.cast_natCast]
    have hv : ∀ u : ZMod 81, fall81 9 u = 0 := by unfold fall81; decide +kernel
    simp [moment, hf, hv]

  let Window := ZMod 81 × ZMod 81 × ZMod 81 × ZMod 81 × ZMod 81 × ZMod 81 × ZMod 81 × ZMod 81 × ZMod 81

  let step : Window → Window
    | (a, b, c, d, e, f, g, h, i) => (b - a, c + 0 * b - 1 * a, d + 1 * c - 2 * b, e + 2 * d - 3 * c, f + 3 * e - 4 * d, g + 4 * f - 5 * e, h + 5 * g - 6 * f, i + 6 * h - 7 * g, 0 + 7 * i - 8 * h)

  let orbit : ℕ → Window :=
    Nat.rec (1, 0, 0, 0, 0, 0, 0, 0, 0) (fun _ s => step s)

  have orbit_step (n : ℕ) : orbit (n+1) = step (orbit n) := rfl

  have orbit_correct (n : ℕ) :
      ((moment n 0 : ZMod 81), (moment n 1 : ZMod 81), (moment n 2 : ZMod 81), (moment n 3 : ZMod 81), (moment n 4 : ZMod 81), (moment n 5 : ZMod 81), (moment n 6 : ZMod 81), (moment n 7 : ZMod 81), (moment n 8 : ZMod 81)) = orbit n := by
    induction n with
    | zero => simp [orbit, moment, fall0, fallS]
    | succ n ih =>
      rw [orbit_step, ← ih]
      norm_num [step, first_step, moment_step, top_zero]
  have certificate :
      (orbit 74).1 = 27 ∧ (orbit 152).1 = 72 ∧ (orbit 230).1 = 36 := by
    unfold orbit step Window
    decide +kernel
  have residue81 {n r : ℕ} (h : (orbit n).1 = (r : ZMod 81)) :
      (81:ℤ) ∣ moment n 0 - (r:ℤ) := by
    have hf : (moment n 0 : ZMod 81) = (orbit n).1 :=
      congrArg Prod.fst (orbit_correct n)
    change ((81:ℕ) : ℤ) ∣ _
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, hf, h, sub_self]
  obtain ⟨hu,hv,hw⟩ := certificate
  have hu' := residue81 (n := 74) (r := 27) (by exact_mod_cast hu)
  have hv' := residue81 (n := 152) (r := 72) (by exact_mod_cast hv)
  have hw' := residue81 (n := 230) (r := 36) (by exact_mod_cast hw)
  have he : B = fun n => moment n 0 := by
    funext n
    simp [B,moment,fall0]
  rw [he]
  dsimp only
  exact ⟨moment_good,by omega,by omega,by omega⟩

private lemma ternary :
  let B : ℕ → ℤ := fun m =>
    ∑ k ∈ Finset.range (m+1), (-1 : ℤ)^k * (Nat.stirlingSecond m k : ℤ)
  (∀ m : ℕ, m % 78 = 74 → B m = 0 → m % 234 = 74) ∧
  (∀ j n : ℕ, (3:ℤ)^(2*j) ∣ ((fun f : ℕ → ℤ => fun i => f (i+234) - f i)^[j] B) n) := by
  intro B
  let System := fun a b c : ℕ → ℕ → ℤ =>
    ∀ n k,
      a (n+1) k = b n k + (3*(k:ℤ)-1)*a n k - k*c n (k-1) ∧
      b (n+1) k = c n k + (3*(k:ℤ))*b n k - (3*(k:ℤ)+1)*a n k ∧
      c (n+1) k = 3*a n (k+1) + (3*(k:ℤ)+1)*c n k - (3*(k:ℤ)+2)*b n k
  let Good := fun x : ℕ → ℤ =>
    ∃ a b c, System a b c ∧ ∀ n, a n 0 = x n
  let Gain := fun d e : ℕ =>
    ∀ x, Good x → ∃ y, Good y ∧ ∀ n, x (n+d) - x n = 3^e * y n
  have gall : Gain 78 1 ∧ Gain 234 2 := gains
  obtain ⟨gain78,gain234⟩ := gall
  have data : Good B ∧ (27:ℤ) ∣ B 74 ∧ (27:ℤ) ∣ B 152 - 18 ∧ (27:ℤ) ∣ B 230 - 9 :=
    bell_data
  obtain ⟨hB,h74,h152,h230⟩ := data
  have initial_digit {x : ℕ → ℤ} (hx : Good x) (h0 : (27:ℤ) ∣ x 74)
      (h1 : (27:ℤ) ∣ x 152 - 18) (h2 : (27:ℤ) ∣ x 230 - 9)
      (m : ℕ) (hm : m % 78 = 74) (hz : x m = 0) : m % 234 = 74 := by
    obtain ⟨y,hy,ey⟩ := gain78 _ hx
    obtain ⟨z,hz',ez⟩ := gain78 _ hy
    obtain ⟨w,_,ew⟩ := gain78 _ hz'
    obtain ⟨s,hs⟩ := h1
    obtain ⟨t,ht⟩ := h2
    have iy := ey 74
    have iz := ez 74
    have iy' := ey 152
    norm_num at iy iz iy'
    have zw (q : ℕ) : (3:ℤ) ∣ z (74+78*q) := by
      induction q with
      | zero => simp only [mul_zero,add_zero]; omega
      | succ q ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc]
        have he := ew (74+78*q)
        simp only [pow_one] at he
        omega
    have yw (q : ℕ) : (9:ℤ) ∣ y (74+78*q) - 6 := by
      induction q with
      | zero => simp only [mul_zero,add_zero]; omega
      | succ q ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc]
        have he := ez (74+78*q)
        simp only [pow_one] at he
        have := zw q
        omega
    have xw (q : ℕ) : (27:ℤ) ∣ x (74+78*q) - 18*(q:ℤ) := by
      induction q with
      | zero => simpa using h0
      | succ q ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc, Nat.cast_succ]
        have he := ey (74+78*q)
        simp only [pow_one] at he
        have := yw q
        omega
    have ht' := xw (m/78)
    rw [show 74 + 78 * (m / 78) = m by omega, hz] at ht'
    omega
  refine ⟨initial_digit hB h74 h152 h230, ?_⟩
  intro j n
  let L := fun f : ℕ → ℤ => fun i => f (i+234) - f i
  have hh (i : ℕ) : ∃ y, Good y ∧ ∀ t, L^[i] B t = 3^(2*i) * y t := by
    induction i with
    | zero => exact ⟨B,hB,fun t => by simp⟩
    | succ i ih =>
      obtain ⟨y,hy,ey⟩ := ih
      obtain ⟨z,hz,ez⟩ := gain234 _ hy
      refine ⟨z,hz,fun t => ?_⟩
      rw [Function.iterate_succ_apply']
      change L^[i] B (t+234) - L^[i] B t = _
      rw [ey,ey,← mul_sub,ez,Nat.mul_succ,pow_add,mul_assoc]
  obtain ⟨y,_,ey⟩ := hh j
  exact ⟨y n, ey n⟩

private lemma interpolate (x : ℕ → ℤ) (h n d : ℕ) (q : ℤ)
    (hd : ∀ i, q ∣ ((fun f : ℕ → ℤ => fun r => f (r+h) - f r)^[d] x) i)
    (t : ℕ) :
    q ∣ x (n+h*t) - ∑ j ∈ Finset.range d, (t.choose j:ℤ) *
      ((fun f : ℕ → ℤ => fun i => f (i+h) - f i)^[j] x) n := by
  let L := fun f : ℕ → ℤ => fun i => f (i+h) - f i
  change q ∣ x (n+h*t) - ∑ j ∈ Finset.range d, (t.choose j:ℤ) * L^[j] x n
  induction d generalizing x t with
  | zero => simpa using hd (n+h*t)
  | succ d ih =>
    have hh : ∀ i, q ∣ ((fun f : ℕ → ℤ => fun r => f (r+h) - f r)^[d] (L x)) i := by
      intro i
      simpa only [Function.iterate_succ_apply, L] using hd i
    induction t with
    | zero =>
      rw [Finset.sum_range_succ']
      simp
    | succ t ht =>
      have pascal : (∑ j ∈ Finset.range (d+1), ((t+1).choose j:ℤ) * L^[j] x n) =
          (∑ j ∈ Finset.range (d+1), (t.choose j:ℤ) * L^[j] x n) +
          ∑ j ∈ Finset.range d, (t.choose j:ℤ) * L^[j] (L x) n := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun j => (t.choose j:ℤ) * L^[j] x n) d]
        simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Nat.cast_add, add_mul,
          Finset.sum_add_distrib, Function.iterate_succ_apply]
        abel
      rw [Nat.mul_succ, ← Nat.add_assoc, pascal]
      have hnext := ih (L x) hh t
      change q ∣ (x (n+h*t+h) - x (n+h*t)) -
        ∑ j ∈ Finset.range d, (t.choose j:ℤ) * L^[j] (L x) n at hnext
      convert dvd_add ht hnext using 1 <;> first | rfl | abel

/-- The binary half. The localization and 48-shift divisibility follow
from the paired moment recurrence. -/
def H1 : Prop :=
  let B : ℕ → ℤ := fun m =>
    ∑ k ∈ Finset.range (m+1), (-1 : ℤ)^k * (Nat.stirlingSecond m k : ℤ)
  (∀ m : ℕ, m % 12 = 2 → B m = 0 → m = 2 ∨ m % 48 = 38) ∧
  (∀ j n : ℕ, (2:ℤ)^(4*j) ∣ ((fun f : ℕ → ℤ => fun i => f (i+48) - f i)^[j] B) n)

/-- Finite Newton tests for the two primes. For every fixed cutoff K,
some truncation depth should eliminate all k up through K that pass
the small modulo-five sieve. Only the first d terms of each expansion are used. -/
def H2 : Prop :=
  let B : ℕ → ℤ := fun m =>
    ∑ k ∈ Finset.range (m+1), (-1 : ℤ)^k * (Nat.stirlingSecond m k : ℤ)
  let P := fun (d s r t : ℕ) =>
    ∑ j ∈ Finset.range d, (t.choose j:ℤ) *
      ((fun f : ℕ → ℤ => fun i => f (i+s) - f i)^[j] B) r
  let state5 : ℕ → (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) :=
    Nat.rec (1, -1, 0, 1, 1) (fun _ s => match s with | (a,b,c,e,f) => (b,c,e,f,b-a))
  ∀ K : ℕ, ∃ d : ℕ, 0 < d ∧ ∀ k : ℕ, k ≤ K →
    (state5 ((1478+1872*k) % 1562)).1 = 0 →
    ¬ ((2:ℤ)^(4*d) ∣ P d 48 38 (30+39*k) ∧ (3:ℤ)^(2*d) ∣ P d 234 74 (6+8*k))

theorem main : H1 → H2 → OMA.R_oeis_a349931_R3.H2 := by
  intro hbin hsep m hm h5 hz
  let B : ℕ → ℤ := fun n =>
    ∑ k ∈ Finset.range (n+1), (-1 : ℤ)^k * (Nat.stirlingSecond n k : ℤ)
  have he : B m = 0 := hz
  have h48 : m % 48 = 38 := (hbin.1 m (by omega) hz).resolve_left (by omega)
  have h234 := ternary.1 m (by omega) hz
  let k := m / 1872
  have hk : m = 1478 + 1872*k := by dsimp [k]; omega
  obtain ⟨d,_,ht⟩ := hsep k
  rw [hk] at h5
  apply False.elim
  apply ht k le_rfl h5
  have hx := interpolate B 48 38 d ((2:ℤ)^(4*d)) (hbin.2 d) (30+39*k)
  have hy := interpolate B 234 74 d ((3:ℤ)^(2*d)) (ternary.2 d) (6+8*k)
  rw [show 38+48*(30+39*k) = m by omega, he, zero_sub, dvd_neg] at hx
  rw [show 74+234*(6+8*k) = m by omega, he, zero_sub, dvd_neg] at hy
  exact ⟨hx,hy⟩

end OMA.R_oeis_a349931_R3_H2_R1
