import OMAReductions.R_Erdos86_erdos_86_R2

/-!
# Density increments on parallel faces of a cube

A large variance of the normalized degree gives a bias if the starting
vertex is sampled proportionally to its degree. The bias survives on a
fixed-dimensional face unless flipping a coordinate changes the degree
appreciably. Restricting to an actual face preserves the exclusion of
four-cycles. The final two estimates on balanced directions remain open.
-/

-- Credit: @mohui666
namespace OMA.R_Erdos86_erdos_86_R2_H2_R1

open Filter Finset SimpleGraph OMA.R_Erdos86_erdos_86_R2
open scoped BigOperators

lemma cube_size {n : ℕ} : ((univ : Finset (Fin n → Bool)).card : ℝ) = 2^n := by
  simp

lemma mask_invol {n : ℕ} (s : Finset (Fin n)) :
    Function.Involutive (fun x : Fin n → Bool => fun i => if i ∈ s then !(x i) else x i) := by
  intro x
  funext i
  by_cases h : i ∈ s <;> simp [h]

lemma mask_shift {n : ℕ} (s : Finset (Fin n)) (x : Fin n → Bool)
    {j : Fin n} (hj : j ∉ s) :
    (fun i => if i ∈ insert j s then !(x i) else x i) =
    (fun i => if i ∈ s then !(Function.update x j (!x j) i) else Function.update x j (!x j) i) := by
  funext i
  by_cases h : i = j
  · subst i
    simp [hj]
  · simp [h]

/-- Translation in several directions costs at most the sum of the individual variations. -/
lemma mask_cost {n : ℕ} (w : (Fin n → Bool) → ℝ) (s : Finset (Fin n)) :
    (∑ x : Fin n → Bool, |w (fun i => if i ∈ s then !(x i) else x i) - w x|) ≤
      ∑ i ∈ s, ∑ x : Fin n → Bool, |w (Function.update x i (!x i)) - w x| := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let D := fun x : Fin n → Bool => |w (fun j => if j ∈ s then !(x j) else x j) - w x|
    rw [sum_insert hi]
    calc
      _ ≤ ∑ x : Fin n → Bool, (|w (Function.update x i (!x i)) - w x| +
            D (Function.update x i (!x i))) := by
        apply sum_le_sum
        intro x _
        rw [mask_shift s x hi, add_comm]
        exact abs_sub_le _ _ _
      _ ≤ _ := by
        rw [sum_add_distrib, sum_flip i D]
        exact add_le_add le_rfl ih

/-- An embedding of a face intertwines each coordinate flip with the corresponding
ambient flip. The order and signs of the chosen directions do not matter. -/
lemma face_flip {n k : ℕ} (e : Fin k → Fin n) (he : Function.Injective e)
    (x : Fin n → Bool) (b : Fin k → Bool) (j : Fin k) :
    let F := fun c : Fin k → Bool => fun i : Fin n =>
      if i ∈ (univ.filter fun r => c r = true).image e then !(x i) else x i
    F (Function.update b j (!b j)) = Function.update (F b) (e j) (!(F b (e j))) := by
  intro F
  funext i
  by_cases h : i = e j
  · subst i
    simp [F, Finset.mem_image, he.eq_iff]
    cases b j <;> simp
  · have same : i ∈ (univ.filter fun r => Function.update b j (!b j) r = true).image e ↔
          i ∈ (univ.filter fun r => b r = true).image e := by
      simp only [mem_image, mem_filter, mem_univ, true_and]
      apply exists_congr
      intro r
      by_cases h' : r = j
      · subst r
        simp [Ne.symm h]
      · rw [Function.update_of_ne h']
    rw [Function.update_of_ne h]
    unfold F
    simp only [same]

lemma shift_test {n : ℕ} (w f : (Fin n → Bool) → ℝ) (s : Finset (Fin n))
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    (∑ x, w x * f x) -
      (∑ i ∈ s, ∑ x : Fin n → Bool, |w (Function.update x i (!x i)) - w x|) ≤
      ∑ x : Fin n → Bool, w x * f (fun i => if i ∈ s then !(x i) else x i) := by
  let u := fun x : Fin n → Bool => fun i => if i ∈ s then !(x i) else x i
  have hi : Function.Involutive u := mask_invol s
  have h := Equiv.sum_comp hi.toPerm (fun x => w x * f (u x))
  change (∑ x, w (u x) * f (u (u x))) = ∑ x, w x * f (u x) at h
  change _ ≤ ∑ x, w x * f (u x)
  rw [← h]
  have twice (x) : u (u x) = x := hi x
  simp only [twice]
  refine (sub_le_sub_left (mask_cost w s) _).trans ?_
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro x _
  have hle := mul_le_mul_of_nonneg_right (neg_le_abs (w (u x) - w x)) (hf x).1
  have hlt := mul_le_mul_of_nonneg_left (hf x).2 (abs_nonneg (w (u x) - w x))
  change w x * f x - |w (u x) - w x| ≤ _
  nlinarith

lemma all_shifts {n k : ℕ} (w : (Fin n → Bool) → ℝ)
    (a : (Fin n → Bool) → Fin n → ℝ) (ha : ∀ x i, 0 ≤ a x i ∧ a x i ≤ 1)
    (e : Fin k → Fin n) (he : Function.Injective e) (r : ℝ)
    (good : ∀ i : Fin k,
      r * (∑ x, w x) ≤ (∑ x, w x * a x (e i)) -
        (k : ℝ) * ∑ x, |w (Function.update x (e i) (!x (e i))) - w x|)
    (b : Fin k → Bool) :
    let u := fun x : Fin n → Bool => fun i : Fin n =>
      if i ∈ (univ.filter fun j => b j = true).image e then !(x i) else x i
    (k : ℝ) * r * (∑ x, w x) ≤ ∑ x, w x * ∑ i, a (u x) (e i) := by
  intro u
  let t := (univ.filter fun j => b j = true).image e
  let c := fun i => ∑ x, |w (Function.update x i (!x i)) - w x|
  have costs : ∑ i ∈ t, c i ≤ ∑ i, c (e i) := by
    rw [← sum_image (show Set.InjOn e ↑(univ : Finset (Fin k)) from he.injOn)]
    exact sum_le_sum_of_subset_of_nonneg (image_mono e (filter_subset _ _))
      (fun i _ _ => sum_nonneg (fun _ _ => abs_nonneg _))
  have hsum := sum_le_sum (s := univ) (fun i _ => good i)
  have hu (i : Fin k) : (∑ x, w x * a x (e i)) - (∑ j, c (e j)) ≤
        ∑ x, w x * a (u x) (e i) :=
    (sub_le_sub_left costs _).trans (shift_test w (fun x => a x (e i)) t (fun x => ha x (e i)))
  have tall := sum_le_sum (s := univ) (fun i _ => hu i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_sub_distrib,
    ← mul_sum] at hsum
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at tall
  rw [mul_assoc]
  refine (hsum.trans tall).trans_eq ?_
  rw [sum_comm]
  exact sum_congr rfl fun x _ => (mul_sum _ _ _).symm

lemma select_base {X B : Type} [Fintype X] [Fintype B] (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hw' : 0 < ∑ x, w x)
    (f : X → B → ℝ) (r : ℝ) (h : ∀ b, r * (∑ x, w x) ≤ ∑ x, w x * f x b) :
    ∃ x, (Fintype.card B : ℝ) * r ≤ ∑ b, f x b := by
  obtain ⟨x, _, hx⟩ : ∃ x ∈ univ, 0 < w x := by
    by_contra! hb
    exact hw'.not_ge (sum_nonpos hb)
  by_contra! hbad
  have hup : (∑ x, w x * ∑ b, f x b) < ∑ x, w x * ((Fintype.card B : ℝ) * r) :=
    sum_lt_sum (fun y _ => mul_le_mul_of_nonneg_left (hbad y).le (hw y))
      ⟨x, mem_univ _, mul_lt_mul_of_pos_left (hbad x) hx⟩
  have hd := sum_le_sum (s := univ) (fun b _ => h b)
  rw [sum_const, card_univ, nsmul_eq_mul, sum_comm] at hd
  simp only [mul_sum] at hup
  rw [← sum_mul] at hup
  apply not_lt_of_ge hd
  rwa [← mul_assoc, mul_comm _ (∑ x, w x)]

/-- Select k directions beating a prescribed baseline from a total surplus.
The scores may be negative. Only their excess over the baseline is bounded. -/
lemma pick_directions {n k : ℕ} (score : Fin n → ℝ) (r B : ℝ)
    (hB : 0 < B) (cap : ∀ i, score i ≤ r + B)
    (hs : (k : ℝ) * B ≤ ∑ i, (score i - r)) :
    ∃ e : Fin k → Fin n, Function.Injective e ∧ ∀ j, r ≤ score (e j) := by
  let s := univ.filter fun i => r ≤ score i
  have hcard : k ≤ s.card := by
    have bound : (k : ℝ) * B ≤ (s.card : ℝ) * B := by
      refine hs.trans ?_
      calc
        _ ≤ ∑ i, if r ≤ score i then B else 0 := by
          apply sum_le_sum
          intro i _
          split_ifs with h <;> linarith [cap i]
        _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact_mod_cast (le_of_mul_le_mul_right bound hB)
  obtain ⟨t, hts, ht⟩ := exists_subset_card_eq hcard
  let g := (equivFinOfCardEq ht).symm
  refine ⟨fun j => (g j).1, fun i j h => g.injective (Subtype.ext h), ?_⟩
  intro j
  exact (mem_filter.mp (hts (g j).2)).2

/-- A degree-biased sample can be replaced by a genuine unweighted face.
The movement cost is charged once for each of the k chosen directions. -/
lemma face_selected {n k : ℕ} (a : (Fin n → Bool) → Fin n → ℝ)
    (ha : ∀ x i, a x i = 0 ∨ a x i = 1)
    (hs : ∀ x i, a (Function.update x i (!x i)) i = a x i)
    (hn : ∀ x i j, i ≠ j → a x i = 1 → a x j = 1 →
      a (Function.update x i (!x i)) j = 1 → a (Function.update x j (!x j)) i = 0)
    (w : (Fin n → Bool) → ℝ) (hw : ∀ x, 0 ≤ w x) (hw' : 0 < ∑ x, w x)
    (r : ℝ) (e : Fin k → Fin n) (he : Function.Injective e)
    (good : ∀ j, r * (∑ x, w x) ≤ (∑ x, w x * a x (e j)) -
      (k : ℝ) * (∑ x, |w (Function.update x (e j) (!x (e j))) - w x|)) :
    ∃ b : (Fin k → Bool) → Fin k → ℝ,
      (∀ x i, b x i = 0 ∨ b x i = 1) ∧
      (∀ x i, b (Function.update x i (!x i)) i = b x i) ∧
      (∀ x i j, i ≠ j → b x i = 1 → b x j = 1 →
        b (Function.update x i (!x i)) j = 1 → b (Function.update x j (!x j)) i = 0) ∧
      r * (k : ℝ) * 2^k ≤ ∑ y, ∑ i, b y i := by
  have rng (x i) : 0 ≤ a x i ∧ a x i ≤ 1 := by rcases ha x i with h|h <;> rw [h] <;> norm_num
  let F := fun (x : Fin n → Bool) (z : Fin k → Bool) => fun i : Fin n =>
    if i ∈ (univ.filter fun j => z j = true).image e then !(x i) else x i
  let B := fun (x : Fin n → Bool) (z : Fin k → Bool) (i : Fin k) => a (F x z) (e i)
  obtain ⟨x, hx⟩ := select_base w hw hw' (fun x z => ∑ i, B x z i) ((k : ℝ) * r)
    (fun z => all_shifts w a rng e he r good z)
  have map (z : Fin k → Bool) (j : Fin k) :
      F x (Function.update z j (!z j)) =
        Function.update (F x z) (e j) (!(F x z (e j))) := face_flip e he x z j
  refine ⟨B x, fun z i => ha _ _, ?_, ?_, ?_⟩
  · intro z i
    unfold B
    rw [map, hs]
  · intro z i j hij h₁ h₂ h₃
    unfold B at h₃ ⊢
    rw [map] at h₃ ⊢
    exact hn (F x z) (e i) (e j) (he.ne hij) h₁ h₂ h₃
  · have hc : (Fintype.card (Fin k → Bool) : ℝ) = 2^k := by simp
    rw [hc] at hx
    exact (show r * (k : ℝ) * 2^k = 2^k * (k * r) by ring).trans_le hx

lemma face_transfer {n k : ℕ} (a : (Fin n → Bool) → Fin n → ℝ)
    (ha : ∀ x i, a x i = 0 ∨ a x i = 1)
    (hs : ∀ x i, a (Function.update x i (!x i)) i = a x i)
    (hn : ∀ x i j, i ≠ j → a x i = 1 → a x j = 1 →
      a (Function.update x i (!x i)) j = 1 → a (Function.update x j (!x j)) i = 0)
    (w : (Fin n → Bool) → ℝ) (hw : ∀ x, 0 ≤ w x) (hw' : 0 < ∑ x, w x)
    (hw1 : ∑ x, w x ≤ 2^n) (r : ℝ) (hr : 0 ≤ r)
    (surplus : (k : ℝ) * 2^n ≤ ∑ i, ((∑ x, w x * a x i) -
      (k : ℝ) * (∑ x, |w (Function.update x i (!x i)) - w x|) - r * (∑ x, w x))) :
    ∃ b : (Fin k → Bool) → Fin k → ℝ,
      (∀ x i, b x i = 0 ∨ b x i = 1) ∧
      (∀ x i, b (Function.update x i (!x i)) i = b x i) ∧
      (∀ x i j, i ≠ j → b x i = 1 → b x j = 1 →
        b (Function.update x i (!x i)) j = 1 → b (Function.update x j (!x j)) i = 0) ∧
      r * (k : ℝ) * 2^k ≤ ∑ y, ∑ i, b y i := by
  have rng (x i) : 0 ≤ a x i ∧ a x i ≤ 1 := by rcases ha x i with h|h <;> rw [h] <;> norm_num
  let c := fun i => ∑ x, |w (Function.update x i (!x i)) - w x|
  let score := fun i => (∑ x, w x * a x i) - (k : ℝ) * c i
  have cap (i) : score i ≤ r * (∑ x, w x) + 2^n := by
    have hle : (∑ x, w x * a x i) ≤ ∑ x, w x :=
      sum_le_sum fun x _ => mul_le_of_le_one_right (hw x) (rng x i).2
    have hc : 0 ≤ c i := sum_nonneg fun _ _ => abs_nonneg _
    unfold score
    linarith [mul_nonneg hr hw'.le, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hc]
  obtain ⟨e,he,good⟩ := pick_directions (k := k) score _ _ (by positivity) cap surplus
  exact face_selected a ha hs hn w hw hw' r e he good

/-- A large L1 spread of the directional densities yields a denser face
even with a uniformly distributed starting vertex. -/
lemma direction_increment {n k : ℕ} (a : (Fin n → Bool) → Fin n → ℝ)
    (ha : ∀ x i, a x i = 0 ∨ a x i = 1)
    (hs : ∀ x i, a (Function.update x i (!x i)) i = a x i)
    (hn : ∀ x i j, i ≠ j → a x i = 1 → a x j = 1 →
      a (Function.update x i (!x i)) j = 1 → a (Function.update x j (!x j)) i = 0)
    (p γ : ℝ) (hp : 0 ≤ p) (hg : 0 < γ) (size : 4 * (k : ℝ) ≤ γ * n)
    (avg : ∑ x, ∑ i, a x i = p * (n : ℝ) * 2^n)
    (spread : γ * n * 2^n ≤ ∑ i, |(∑ x, a x i) - p * 2^n|) :
    ∃ b : (Fin k → Bool) → Fin k → ℝ,
      (∀ x i, b x i = 0 ∨ b x i = 1) ∧
      (∀ x i, b (Function.update x i (!x i)) i = b x i) ∧
      (∀ x i j, i ≠ j → b x i = 1 → b x j = 1 →
        b (Function.update x i (!x i)) j = 1 → b (Function.update x j (!x j)) i = 0) ∧
      (p + γ / 4) * (k : ℝ) * 2^k ≤ ∑ y, ∑ i, b y i := by
  let F := fun i => (∑ x, a x i) - p * 2^n
  let B := (2 : ℝ)^n
  have hB : 0 < B := by unfold B; positivity
  let g := fun i => max (F i) 0
  have zero : ∑ i, F i = 0 := by
    unfold F
    rw [sum_sub_distrib, sum_comm, avg, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have twice : 2 * ∑ i, g i = ∑ i, |F i| := by
    calc
      _ = ∑ i, (|F i| + F i) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        unfold g
        rcases le_total 0 (F i) with hi|hi
        · rw [max_eq_left hi, abs_of_nonneg hi]; ring
        · rw [max_eq_right hi, abs_of_nonpos hi]; ring
      _ = _ := by rw [sum_add_distrib, zero, add_zero]
  have lo : 0 < γ / 4 * B := by positivity
  have cap (i) : g i ≤ γ / 4 * B + B := by
    have hi : (∑ x, a x i) ≤ B := by
      calc
        _ ≤ ∑ _x : Fin n → Bool, (1:ℝ) := by
          apply sum_le_sum
          intro x _
          rcases ha x i with h|h <;> norm_num [h]
        _ = B := by simp [B]
    have h : F i ≤ B := sub_le_self _ (mul_nonneg hp hB.le) |>.trans hi
    exact (max_le h hB.le).trans (le_add_of_nonneg_left lo.le)
  have tot : (k : ℝ) * B ≤ ∑ i, (g i - γ / 4 * B) := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    change γ * n * B ≤ ∑ i, |F i| at spread
    linarith [mul_le_mul_of_nonneg_right size hB.le]
  obtain ⟨e,he,good⟩ := pick_directions g _ _ hB cap tot
  refine face_selected a ha hs hn (fun _ => 1) (fun _ => by norm_num) ?_
    (p + γ/4) e he ?_
  · simp
  · intro j
    have hh : γ / 4 * B ≤ F (e j) := (le_max_iff.mp (good j)).resolve_right (not_le.mpr lo)
    change γ / 4 * B ≤ (∑ x, a x (e j)) - p * B at hh
    simp only [one_mul, sub_self, abs_zero, sum_const_zero, mul_zero, sub_zero,
      sum_const, nsmul_eq_mul, cube_size, mul_one]
    change (p + γ/4) * B ≤ _
    linarith

/-- If variance is high but a one-bit flip usually changes the normalized degree
very little, degree-biased sampling increases density by a fixed amount. -/
lemma degree_increment {n k : ℕ} (a : (Fin n → Bool) → Fin n → ℝ)
    (ha : ∀ x i, a x i = 0 ∨ a x i = 1)
    (hs : ∀ x i, a (Function.update x i (!x i)) i = a x i)
    (hn : ∀ x i j, i ≠ j → a x i = 1 → a x j = 1 →
      a (Function.update x i (!x i)) j = 1 → a (Function.update x j (!x j)) i = 0)
    (D : (Fin n → Bool) → ℝ) (p η : ℝ) (hp : 0 < p) (hp1 : p ≤ 1)
    (hd : ∀ x, 0 ≤ D x) (hd' : ∀ x, ∑ i, a x i = (n : ℝ) * D x)
    (hm : ∑ x, D x = p * 2^n) (heta : 0 < η)
    (size : 4 * (k : ℝ) ≤ η * n)
    (var : η * 2^n ≤ ∑ x, (D x - p)^2)
    (cost : (k : ℝ) * (∑ i, ∑ x, |D (Function.update x i (!x i)) - D x|) ≤
        η / 4 * n * 2^n) :
    ∃ b : (Fin k → Bool) → Fin k → ℝ,
      (∀ x i, b x i = 0 ∨ b x i = 1) ∧
      (∀ x i, b (Function.update x i (!x i)) i = b x i) ∧
      (∀ x i j, i ≠ j → b x i = 1 → b x j = 1 →
        b (Function.update x i (!x i)) j = 1 → b (Function.update x j (!x j)) i = 0) ∧
      (p + η / 2) * (k : ℝ) * 2^k ≤ ∑ y, ∑ i, b y i := by
  have hB : 0 < (2:ℝ)^n := by positivity
  have hsum : (∑ x, (D x - p)^2) = (∑ x, D x^2) - p^2 * 2^n := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hm,
      sum_const, nsmul_eq_mul, cube_size]
    ring
  have squares : ∑ i, ∑ x, D x * a x i = (n : ℝ) * ∑ x, D x^2 := by
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro x _
    rw [← mul_sum, hd']
    ring
  have mass : 0 < ∑ x, D x := by rw [hm]; positivity
  have small : ∑ x, D x ≤ 2^n := by rw [hm]; exact mul_le_of_le_one_left hB.le hp1
  refine face_transfer a ha hs hn D hd mass small (p + η/2) (by positivity) ?_
  rw [sum_sub_distrib, sum_sub_distrib, squares, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, hm]
  rw [hsum] at var
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have b₁ := mul_le_mul_of_nonneg_right size hB.le
  have b₂ := mul_le_mul_of_nonneg_left var hn0
  have b₃ := mul_le_mul_of_nonneg_right hp1 (show 0 ≤ η * n * (2:ℝ)^n by positivity)
  linarith only [b₁,b₂,b₃,cost]

/-- On an off-diagonal square with both j-edges present there is at most
one i-edge. Pairing the two possible roots translated in direction j gives
a nonpositive signed overlap. The diagonal is kept in the exact bound. -/
lemma parallel_bound {n : ℕ} (a : (Fin n → Bool) → Fin n → ℝ)
    (ha : ∀ x i, a x i = 0 ∨ a x i = 1)
    (hs : ∀ x i, a (Function.update x i (!x i)) i = a x i)
    (hn : ∀ x i j, i ≠ j → a x i = 1 → a x j = 1 →
      a (Function.update x i (!x i)) j = 1 → a (Function.update x j (!x j)) i = 0)
    (i j : Fin n) :
    let s := fun x i => 2 * a x i - 1
    (∑ x, s x i * a x j * a (Function.update x i (!x i)) j) ≤
      if i = j then ∑ x, a x i else 0 := by
  intro s
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    apply sum_le_sum
    intro x _
    unfold s
    rw [hs]
    rcases ha x i with h|h <;> norm_num [h]
  rw [if_neg hij]
  let f := fun x => s x i * a x j * a (Function.update x i (!x i)) j
  have point (x) : f x + f (Function.update x j (!x j)) ≤ 0 := by
    have opp : a (Function.update (Function.update x j (!x j)) i
        (!(Function.update x j (!x j) i))) j = a (Function.update x i (!x i)) j := by
      rw [flip_comm x (Ne.symm hij), hs]
    unfold f s
    rw [opp, hs]
    rcases ha x j with hj|hj
    · simp [hj]
    rcases ha (Function.update x i (!x i)) j with ht|ht
    · simp [ht]
    rw [hj, ht]
    rcases ha x i with hi|hi
    · rcases ha (Function.update x j (!x j)) i with h|h <;> norm_num [hi,h]
    · norm_num [hi, hn x i j hij hi hj ht]
  have b := sum_nonpos (s := univ) (fun x _ => point x)
  rw [sum_add_distrib, sum_flip j f] at b
  change (∑ x, f x) ≤ 0
  linarith

/-- A cubic directional correlation is forced negative by both density
and nonuniform degrees. No independence assumption enters the inequality. -/
lemma signed_bound {n : ℕ} (a : (Fin n → Bool) → Fin n → ℝ)
    (ha : ∀ x i, a x i = 0 ∨ a x i = 1)
    (hs : ∀ x i, a (Function.update x i (!x i)) i = a x i)
    (hn : ∀ x i j, i ≠ j → a x i = 1 → a x j = 1 →
      a (Function.update x i (!x i)) j = 1 → a (Function.update x j (!x j)) i = 0)
    (D : (Fin n → Bool) → ℝ) (p : ℝ) (hd : ∀ x, ∑ i, a x i = (n : ℝ) * D x)
    (hm : ∑ x, D x = p * 2^n) :
    let s := fun x i => 2 * a x i - 1
    (∑ i, ∑ j, ∑ x, s x i * s x j * s (Function.update x i (!x i)) j) +
      2 * (n : ℝ)^2 * (∑ x, (2*D x-1)^2) + (2*p-1) * n^2 * 2^n ≤
        4*p*n*2^n := by
  intro s
  have sn (x i) : s (Function.update x i (!x i)) i = s x i := by simp [s, hs]
  have one (i j : Fin n) :
      (∑ x, s x i * s x j * s (Function.update x i (!x i)) j) +
        2 * (∑ x, s x i * s x j) + (∑ x, s x i) ≤
      4 * (if i = j then ∑ x, a x i else 0) := by
    have pair := sum_flip i (fun x => s x i * s x j)
    simp only [sn] at pair
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (parallel_bound a ha hs hn i j)
      (show (0:ℝ) ≤ 4 by norm_num))
    rw [two_mul]
    conv_lhs =>
      lhs
      rhs
      rhs
      rw [← pair]
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro x _
    unfold s
    ring
  have all := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => one i j
  have ds (x) : ∑ i, s x i = (n:ℝ) * (2*D x-1) := by
    unfold s
    rw [sum_sub_distrib, ← mul_sum, hd, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have two : (∑ i, ∑ j, ∑ x, s x i * s x j) =
      (n:ℝ)^2 * ∑ x, (2*D x-1)^2 := by
    calc
      _ = ∑ i, ∑ x, ∑ j, s x i * s x j := sum_congr rfl fun _ _ => sum_comm
      _ = _ := by
        rw [sum_comm, mul_sum]
        apply sum_congr rfl
        intro x _
        simp only [← mul_sum, ← sum_mul, ds]
        ring
  have sumS : ∑ i, ∑ x, s x i = (n : ℝ) * (2*p-1) * 2^n := by
    rw [sum_comm]
    simp only [ds, ← mul_sum, sum_sub_distrib, hm, sum_const, nsmul_eq_mul, cube_size]
    ring
  have sumA : (∑ i, ∑ x, a x i) = (n : ℝ) * p * 2^n := by
    rw [sum_comm]
    simp only [hd, ← mul_sum, hm]
    ring
  simp only [sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, if_true,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at all
  rw [two, sumS, sumA] at all
  linarith only [all]

/-- Near-regular obstruction. In a directionally balanced square-free array
of fixed positive excess, the normalized vertex degrees cannot concentrate. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η γ : ℝ, 0 < η ∧ 0 < γ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ a : (Fin n → Bool) → Fin n → ℝ,
    (∀ x i, a x i = 0 ∨ a x i = 1) →
    (∀ x i, a (Function.update x i (!x i)) i = a x i) →
    (∀ x i j, i ≠ j → a x i = 1 → a x j = 1 →
      a (Function.update x i (!x i)) j = 1 → a (Function.update x j (!x j)) i = 0) →
    ∀ (D : (Fin n → Bool) → ℝ) (p : ℝ),
    (∀ x, ∑ i, a x i = (n : ℝ) * D x) → (∑ x, D x) = p * 2^n →
    1 / 2 + ε ≤ p →
    (∑ i, |(∑ x, a x i) - p * 2^n|) ≤ γ * n * 2^n →
    let s := fun x i => 2 * a x i - 1
    (∑ i, ∑ j, ∑ x, s x i * s x j * s (Function.update x i (!x i)) j) +
      2 * (n : ℝ)^2 * (∑ x, (2*D x-1)^2) + (2*p-1) * n^2 * 2^n ≤
        4*p*n*2^n →
    η * 2^n ≤ ∑ x, (D x - p)^2

/-- Oscillation obstruction. On the high-variance branch, for each prescribed
tolerance it suffices to control average variation under a single bit flip
on sufficiently directionally balanced arrays. -/
def H2 : Prop :=
  ∀ ε η τ : ℝ, 0 < ε → 0 < η → 0 < τ → ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ a : (Fin n → Bool) → Fin n → ℝ,
    (∀ x i, a x i = 0 ∨ a x i = 1) →
    (∀ x i, a (Function.update x i (!x i)) i = a x i) →
    (∀ x i j, i ≠ j → a x i = 1 → a x j = 1 →
      a (Function.update x i (!x i)) j = 1 → a (Function.update x j (!x j)) i = 0) →
    ∀ (D : (Fin n → Bool) → ℝ) (p : ℝ),
    (∀ x, ∑ i, a x i = (n : ℝ) * D x) → (∑ x, D x) = p * 2^n →
    1 / 2 + ε ≤ p →
    (∑ i, |(∑ x, a x i) - p * 2^n|) ≤ γ * n * 2^n →
    let s := fun x i => 2 * a x i - 1
    (∑ i, ∑ j, ∑ x, s x i * s x j * s (Function.update x i (!x i)) j) +
      2 * (n : ℝ)^2 * (∑ x, (2*D x-1)^2) + (2*p-1) * n^2 * 2^n ≤
        4*p*n*2^n →
    η * 2^n ≤ (∑ x, (D x - p)^2) →
    (∑ i, ∑ x, |D (Function.update x i (!x i)) - D x|) ≤ τ * n * 2^n

/-- A positive fixed jump cannot be available from every attainable level.
No attainment of the supremum of levels is assumed. -/
lemma last_level (P : ℝ → Prop) (upper : ∀ t, P t → t ≤ 1)
    (p δ : ℝ) (start : P p) (hd : 0 < δ) :
    ∃ q, p ≤ q ∧ P q ∧ ¬ P (q + δ) := by
  by_contra! h
  have step (m : ℕ) : P (p + m * δ) := by
    induction m with
    | zero => simpa using start
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact h _ (le_add_of_nonneg_right (by positivity)) ih
  obtain ⟨m,hm⟩ := exists_nat_gt ((1-p)/δ)
  have := (div_lt_iff₀ hd).mp hm
  linarith [upper _ (step m)]

lemma large_size (k : ℕ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, 4 * (k : ℝ) ≤ d * n := by
  obtain ⟨m,hm⟩ := exists_nat_gt (4 * (k : ℝ) / d)
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [mul_comm d]
  exact (div_le_iff₀ hd).mp (hm.le.trans (by exact_mod_cast hn))

lemma mass_bound {n : ℕ} (a : (Fin n → Bool) → Fin n → ℝ)
    (ha : ∀ x i, a x i = 0 ∨ a x i = 1) :
    (∑ x, ∑ i, a x i) ≤ (n : ℝ) * 2^n := by
  calc
    _ ≤ ∑ _x : Fin n → Bool, ∑ _i : Fin n, (1:ℝ) := by
      apply sum_le_sum
      intro x _
      apply sum_le_sum
      intro i _
      rcases ha x i with h|h <;> norm_num [h]
    _ = _ := by simp [mul_comm]

/- The two increments need different scales. First freeze k using the variance
gain. Next choose the directional tolerance at this fixed k, and only then freeze
the dimension for the imbalance gain. -/
set_option maxHeartbeats 1400000 in
lemma density_cutoff (h₁ : H1) (h₂ : H2) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ¬ (∃ b : (Fin n → Bool) → Fin n → ℝ,
      (∀ x i, b x i = 0 ∨ b x i = 1) ∧
      (∀ x i, b (Function.update x i (!x i)) i = b x i) ∧
      (∀ x i j, i ≠ j → b x i = 1 → b x j = 1 →
        b (Function.update x i (!x i)) j = 1 → b (Function.update x j (!x j)) i = 0) ∧
      (1/2+ε) * (n : ℝ) * 2^n ≤ ∑ y, ∑ i, b y i) := by
  let A := fun (r : ℝ) (n : ℕ) => ∃ b : (Fin n → Bool) → Fin n → ℝ,
      (∀ x i, b x i = 0 ∨ b x i = 1) ∧
      (∀ x i, b (Function.update x i (!x i)) i = b x i) ∧
      (∀ x i j, i ≠ j → b x i = 1 → b x j = 1 →
        b (Function.update x i (!x i)) j = 1 → b (Function.update x j (!x j)) i = 0) ∧
      r * (n : ℝ) * 2^n ≤ ∑ y, ∑ i, b y i
  let P := fun r => ∃ᶠ n : ℕ in atTop, A r n
  have upper (r) (hr : P r) : r ≤ 1 := by
    obtain ⟨n,hn,b,hb,_,_,h⟩ := frequently_atTop.mp hr 1
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have l := h.trans (mass_bound b hb)
    rw [mul_assoc] at l
    exact le_of_mul_le_mul_right (by simpa using l : r * ((n:ℝ)*2^n) ≤ 1 * ((n:ℝ)*2^n))
      (by positivity)
  have blocked (r) (hr : ¬ P r) : ∃ k : ℕ, 0 < k ∧ ¬ A r k := by
    obtain ⟨k,hk⟩ := eventually_atTop.mp (not_frequently.mp hr)
    exact ⟨k+1, by omega, hk _ (by omega)⟩
  change ∀ᶠ n in atTop, ¬ A (1/2+ε) n
  rw [← not_frequently]
  intro start
  obtain ⟨η,γ₁,hη,hγ₁,near⟩ := h₁ ε he
  obtain ⟨p₀,hp₀,at₀,off⟩ :=
    last_level P upper (1/2+ε) (η/2) start (by positivity)
  obtain ⟨k,hk,hblocked⟩ := blocked _ off
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  let τ := η / 4 / k
  have hτ : 0 < τ := by unfold τ; positivity
  obtain ⟨γ₂,hγ₂,rough⟩ := h₂ ε η τ he hη hτ
  let γ := min γ₁ γ₂
  have hg : 0 < γ := lt_min hγ₁ hγ₂
  obtain ⟨q,hq,atq,offq⟩ := last_level P upper p₀ (γ/4) at₀ (by positivity)
  obtain ⟨l,_,hblockl⟩ := blocked _ offq
  have big := (eventually_gt_atTop (0:ℕ)).and (near.and (rough.and
    ((large_size k hη).and (large_size l hg))))
  obtain ⟨n,⟨a,ha,hs,hn,density⟩,hnpos,reg,osc,sizek,sizel⟩ :=
    (Filter.Frequently.and_eventually atq big).exists
  have npos : 0 < (n : ℝ) := by exact_mod_cast hnpos
  let D := fun x => (∑ i, a x i) / n
  let p := (∑ x, D x) / (2:ℝ)^n
  have hd (x) : 0 ≤ D x := by
    apply div_nonneg _ npos.le
    exact sum_nonneg fun i _ => by rcases ha x i with h|h <;> norm_num [h]
  have hd' (x) : ∑ i, a x i = (n : ℝ) * D x := (mul_div_cancel₀ _ npos.ne').symm
  have hm : ∑ x, D x = p * 2^n := (div_mul_cancel₀ _ (by positivity : (2:ℝ)^n ≠ 0)).symm
  have avg : ∑ x, ∑ i, a x i = p * (n:ℝ) * 2^n := by
    simp only [hd', ← mul_sum, hm]
    ring
  have mult : 0 < (n : ℝ) * 2^n := by positivity
  have hpq : q ≤ p := by
    apply le_of_mul_le_mul_right _ mult
    simpa only [← mul_assoc] using density.trans_eq avg
  have hp : 1/2+ε ≤ p := hp₀.trans (hq.trans hpq)
  have hpos : 0 < p := by linarith only [hp,he]
  have hp1 : p ≤ 1 := by
    apply le_of_mul_le_mul_right _ mult
    simpa only [one_mul, ← mul_assoc] using avg.symm.trans_le (mass_bound a ha)
  have spread : (∑ i, |(∑ x, a x i) - p * 2^n|) ≤ γ * n * 2^n := by
    by_contra! high
    obtain ⟨b,hb,sb,nb,db⟩ := direction_increment a ha hs hn p γ hpos.le hg sizel avg high.le
    apply hblockl
    refine ⟨b,hb,sb,nb,le_trans ?_ db⟩
    gcongr
  have spread' {t : ℝ} (ht : γ ≤ t) :
      (∑ i, |(∑ x, a x i) - p * 2^n|) ≤ t * n * 2^n := by
    apply spread.trans
    gcongr
  have corr := signed_bound a ha hs hn D p hd' hm
  have var := reg a ha hs hn D p hd' hm hp (spread' (min_le_left _ _)) corr
  have cost := osc a ha hs hn D p hd' hm hp (spread' (min_le_right _ _)) corr var
  have cost' : (k : ℝ) * (∑ i, ∑ x, |D (Function.update x i (!x i)) - D x|) ≤
        η / 4 * n * 2^n := by
    refine (mul_le_mul_of_nonneg_left cost hk'.le).trans_eq ?_
    rw [← mul_assoc, ← mul_assoc]
    have eq : (k : ℝ) * τ = η/4 := mul_div_cancel₀ _ hk'.ne'
    rw [eq]
  obtain ⟨b,hb,sb,nb,db⟩ := degree_increment a ha hs hn D p η hpos hp1 hd hd' hm hη sizek var cost'
  apply hblocked
  refine ⟨b,hb,sb,nb,le_trans ?_ db⟩
  have : p₀ ≤ p := hq.trans hpq
  gcongr

/-- The transfer actually handles every positive excess with no variance
assumption on the input graph. Only the last theorem specializes to the
registered high-variance step. -/
lemma dense_graph (h₁ : H1) (h₂ : H2) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : SimpleGraph (Fin n → Bool), H ≤ hypercube n →
      (1/2+ε) * n * 2^(n-1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) → cycleGraph 4 ⊑ H := by
  classical
  filter_upwards [density_cutoff h₁ h₂ ε he, eventually_gt_atTop (0:ℕ)] with n no hn H sub h
  by_contra hf
  let a := fun (x : Fin n → Bool) (i : Fin n) =>
    if H.Adj x (Function.update x i (!x i)) then (1:ℝ) else 0
  have one (x i) : a x i = 1 ↔ H.Adj x (Function.update x i (!x i)) := by
    simp [a]
  apply no
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · intro x i
    unfold a
    split <;> simp
  · intro x i
    unfold a
    rw [flip_invol]
    rw [H.adj_comm]
  · intro x i j hij hi hj ht
    have contra : ¬ H.Adj (Function.update x j (!x j))
        (Function.update (Function.update x j (!x j)) i (!Function.update x j (!x j) i)) := by
      intro bad
      rw [flip_comm x (Ne.symm hij)] at bad
      exact no_square_of_c4_free H hf x hij
        ⟨(one x i).mp hi, (one _ j).mp ht, bad.symm, ((one x j).mp hj).symm⟩
    exact if_neg contra
  · have inc : ∑ i, ∑ x, a x i = 2 * (H.edgeSet.ncard : ℝ) := by
      have eq := congrArg (fun r : ℕ => (r : ℝ)) (sum_adj_dir_eq_sum_degree H sub)
      simpa [a, Nat.cast_sum, apply_ite] using eq
    rw [sum_comm, inc]
    have pow : (2:ℝ)^n = 2^(n-1 : ℕ) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [pow]
    linarith only [h]

theorem main : H1 → H2 → OMA.R_Erdos86_erdos_86_R2.H2 := by
  intro h₁ h₂ ε he _
  filter_upwards [dense_graph h₁ h₂ ε he] with n go
  intro H sub
  dsimp only
  intro h _ _ _ _
  exact go H sub h

end OMA.R_Erdos86_erdos_86_R2_H2_R1
