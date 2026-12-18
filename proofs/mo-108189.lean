import OMAStatements.S_mo_108189

/-!
Count cube edges by their differing coordinate. This converts each ball's edge
counts to a binomial sum and makes the admissibility threshold explicit.
In even dimensions the best ball has expansion equal to a normalized central
binomial coefficient, whose elementary recurrence yields the unbounded ratio.
-/

namespace OMA.HypercubeExpansion

open Finset OMA.S_mo_108189

private def flip {n : ℕ} (x : Vertex n) (i : Fin n) : Vertex n :=
  Function.update x i (!x i)

private lemma flip_apply {n : ℕ} (x : Vertex n) (i : Fin n) : flip x i i = !x i := by
  simp [flip]

private lemma flip_apply_ne {n : ℕ} (x : Vertex n) (i j : Fin n) (h : j ≠ i) :
    flip x i j = x j := by simp [flip, Function.update_of_ne h]

private lemma bool_eq_not {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

private lemma diff_flip {n : ℕ} (x : Vertex n) (i : Fin n) :
    (univ.filter fun j => x j ≠ flip x i j) = {i} := by
  ext j
  by_cases h : j = i
  · subst j
    cases hx : x i <;> simp [flip_apply, hx]
  · simp [flip_apply_ne _ _ _ h, h]

private lemma edge_card {n : ℕ} (S T : Finset (Vertex n)) :
    ((S.product T).filter fun xy => hamming xy.1 xy.2 = 1).card =
      ∑ i : Fin n, (S.filter fun x => flip x i ∈ T).card := by
  classical
  rw [← card_sigma]
  symm
  apply card_bij (fun ix _ => (ix.2, flip ix.2 ix.1))
  · intro ix hix
    simpa [hamming, diff_flip] using hix
  · intro ix _ iy _ eq
    have hv : ix.2 = iy.2 := congrArg Prod.fst eq
    have hf : flip ix.2 ix.1 = flip iy.2 iy.1 := congrArg Prod.snd eq
    have hi : ix.1 = iy.1 := by
      have hs := (diff_flip ix.2 ix.1).symm.trans (by rw [hf, hv, diff_flip])
      simpa using hs
    cases ix
    cases iy
    simp_all
  · intro xy hxy
    obtain ⟨hx, hy, hdist⟩ : xy.1 ∈ S ∧ xy.2 ∈ T ∧ hamming xy.1 xy.2 = 1 := by
      simpa [and_assoc] using hxy
    obtain ⟨i, hi⟩ := card_eq_one.mp hdist
    have hf : flip xy.1 i = xy.2 := by
      funext j
      by_cases h : j = i
      · subst j
        rw [flip_apply]
        apply (bool_eq_not _).symm
        have hm : i ∈ univ.filter (fun j => xy.1 j ≠ xy.2 j) := by rw [hi]; simp
        simpa using hm
      · rw [flip_apply_ne _ _ _ h]
        by_contra hn
        have hm : j ∈ univ.filter (fun j => xy.1 j ≠ xy.2 j) := by simp [hn]
        rw [hi, mem_singleton] at hm
        exact h hm
    exact ⟨⟨i, xy.1⟩, by simp [hx, hf, hy], by simp [hf]⟩

/-- Record whether the distinguished coordinate differs from the centre, and the other
    differing coordinates, renumbered after removing that coordinate. -/
private def encode {n : ℕ} (c : Vertex (n+1)) (i : Fin (n+1)) (x : Vertex (n+1)) :
    Bool × Finset (Fin n) :=
  (decide (c i ≠ x i), univ.filter fun j => c (i.succAbove j) ≠ x (i.succAbove j))

private def setBit (original diff : Bool) : Bool := if diff then !original else original

private def decode {n : ℕ} (c : Vertex (n+1)) (i : Fin (n+1))
    (bs : Bool × Finset (Fin n)) : Vertex (n+1) :=
  i.insertNth (setBit (c i) bs.1) (fun j => setBit (c (i.succAbove j)) (decide (j ∈ bs.2)))

private lemma setBit_diff (b d : Bool) : decide (b ≠ setBit b d) = d := by
  cases b <;> cases d <;> decide

private lemma setBit_original (b a : Bool) : setBit b (decide (b ≠ a)) = a := by
  cases b <;> cases a <;> decide

private lemma encode_decode {n : ℕ} (c : Vertex (n+1)) (i : Fin (n+1))
    (bs : Bool × Finset (Fin n)) : encode c i (decode c i bs) = bs := by
  rcases bs with ⟨b, s⟩
  apply Prod.ext
  · simp only [encode, decode, Fin.insertNth_apply_same, setBit_diff]
  · ext j
    by_cases h : j ∈ s <;> simp [encode, decode, h, setBit]

private lemma decode_encode {n : ℕ} (c : Vertex (n+1)) (i : Fin (n+1))
    (x : Vertex (n+1)) : decode c i (encode c i x) = x := by
  funext j
  refine i.succAboveCases ?_ (fun k => ?_) j
  · simp only [decode, encode, Fin.insertNth_apply_same, setBit_original]
  · simp only [decode, encode, Fin.insertNth_apply_succAbove, mem_filter, mem_univ,
      true_and, setBit_original]

private lemma hamming_encode {n : ℕ} (c : Vertex (n+1)) (i : Fin (n+1))
    (x : Vertex (n+1)) : hamming c x = (encode c i x).2.card + (encode c i x).1.toNat := by
  classical
  unfold hamming encode
  rw [card_filter, Fin.sum_univ_succAbove _ i, card_filter]
  by_cases h : c i ≠ x i <;> simp [h, Nat.add_comm]

private lemma encode_flip {n : ℕ} (c : Vertex (n+1)) (i : Fin (n+1))
    (x : Vertex (n+1)) : encode c i (flip x i) = (!(encode c i x).1, (encode c i x).2) := by
  apply Prod.ext
  · simp only [encode, flip_apply]
    cases c i <;> cases x i <;> simp
  · simp only [encode, flip_apply_ne _ _ _ (Fin.succAbove_ne _ _)]

private def subsets (n : ℕ) : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powerset

private def small (n r : ℕ) : Finset (Finset (Fin n)) := (subsets n).filter (fun s => s.card < r)

private lemma subsets_card (n : ℕ) : (subsets n).card = 2 ^ n := by
  simp [subsets]

private lemma small_card (n r : ℕ) : (small n r).card = ∑ k ∈ range r, n.choose k := by
  classical
  have e : (∑ k ∈ range r, n.choose k) =
      ((range r).sigma fun k => (univ : Finset (Fin n)).powersetCard k).card := by
    simp [card_sigma, card_powersetCard]
  rw [e]
  symm
  apply card_bij (fun ks _ => ks.2)
  · intro ks hks
    have ⟨hk, hs⟩ := mem_sigma.mp hks
    have hc := (mem_powersetCard.mp hs).2
    simp [small, subsets, hc, mem_range.mp hk]
  · intro ks hks ls hls h
    have hk := (mem_powersetCard.mp (mem_sigma.mp hks).2).2
    have hl := (mem_powersetCard.mp (mem_sigma.mp hls).2).2
    cases ks
    cases ls
    simp_all
  · intro s hs
    exact ⟨⟨s.card, s⟩, by simpa [small, subsets, mem_powersetCard] using hs, rfl⟩

private lemma encoded_card {n : ℕ} (c : Vertex (n+1)) (i : Fin (n+1))
    (U : Finset (Vertex (n+1))) (V : Finset (Bool × Finset (Fin n)))
    (h : ∀ x, x ∈ U ↔ encode c i x ∈ V) : U.card = V.card := by
  classical
  apply card_bij (fun x _ => encode c i x)
  · exact fun x hx => (h x).mp hx
  · intro x _ y _ he
    calc
      x = decode c i (encode c i x) := (decode_encode c i x).symm
      _ = decode c i (encode c i y) := congrArg (decode c i) he
      _ = y := decode_encode c i y
  · intro bs hb
    refine ⟨decode c i bs, (h _).mpr ?_, encode_decode c i bs⟩
    simpa only [encode_decode] using hb

private lemma ball_edge_counts (n r : ℕ) (c : Vertex (n+1)) :
    inducedVolume (hammingBall c r) = (n+1) * (2 * (small n r).card) ∧
      boundaryEdges (hammingBall c r) = (n+1) * n.choose r := by
  classical
  let S := hammingBall c r
  have inside (i : Fin (n+1)) : (S.filter fun x => flip x i ∈ S).card = 2 * (small n r).card := by
    rw [encoded_card c i _ ((univ : Finset Bool) ×ˢ small n r), card_product]
    · simp
    · intro x
      simp only [S, hammingBall, mem_filter, mem_univ, true_and, mem_product, small, subsets,
        mem_powerset, subset_univ, hamming_encode c i, encode_flip c i]
      cases (encode c i x).1 <;> simp <;> omega
  have across (i : Fin (n+1)) : (S.filter fun x => flip x i ∈ univ \ S).card = n.choose r := by
    rw [encoded_card c i _ (({false} : Finset Bool) ×ˢ (univ : Finset (Fin n)).powersetCard r),
      card_product, card_singleton, one_mul, card_powersetCard, card_univ, Fintype.card_fin]
    intro x
    simp only [S, hammingBall, mem_filter, mem_sdiff, mem_univ, true_and, mem_product,
      mem_singleton, mem_powersetCard, subset_univ, hamming_encode c i, encode_flip c i]
    cases (encode c i x).1 <;> simp <;> omega
  constructor
  · change ((S.product S).filter _).card = _
    rw [edge_card]
    simp [inside]
  · change ((S.product (univ \ S)).filter _).card = _
    rw [edge_card]
    simp only [across, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl

private lemma total_volume (n : ℕ) : inducedVolume (univ : Finset (Vertex (n+1))) = (n+1) * 2 ^ (n+1) := by
  classical
  rw [inducedVolume, edge_card]
  simp [Vertex]

private lemma half_counts (d : ℕ) :
    IsAdmissible (coordinateHalf d) ∧ expansionRatio (coordinateHalf d) = 1 / ((d : ℝ) + 1) := by
  classical
  let S := coordinateHalf d
  let c : Vertex (d+2) := fun _ => false
  have cardS : S.card = 2 ^ (d+1) := by
    rw [encoded_card c 0 _ (({false} : Finset Bool) ×ˢ subsets (d+1)),
      card_product, card_singleton, one_mul, subsets_card]
    intro x
    cases h : x 0 <;> simp [S, coordinateHalf, encode, c, subsets, h]
  have flips (x : Vertex (d+2)) (hx : x ∈ S) (i : Fin (d+2)) : flip x i ∈ S ↔ i ≠ 0 := by
    have hx0 : x 0 = false := by simpa [S, coordinateHalf] using hx
    by_cases hi : i = 0
    · subst i
      simp [S, coordinateHalf, flip_apply, hx0]
    · have h0 : (0 : Fin (d+2)) ≠ i := fun eq => hi eq.symm
      simp [S, coordinateHalf, flip_apply_ne _ _ _ h0, hx0, hi]
  have vol : inducedVolume S = (d+1) * 2 ^ (d+1) := by
    rw [inducedVolume, edge_card]
    have filtered (i : Fin (d+2)) : (S.filter fun x => flip x i ∈ S) = if i = 0 then ∅ else S := by
      ext x
      by_cases hx : x ∈ S <;> by_cases h : i = 0 <;> simp_all
    simp_rw [filtered, apply_ite Finset.card, card_empty, cardS]
    rw [Fin.sum_univ_succ]
    simp [Fin.succ_ne_zero]
  have boundary : boundaryEdges S = 2 ^ (d+1) := by
    rw [boundaryEdges, edge_card]
    have filtered (i : Fin (d+2)) : (S.filter fun x => flip x i ∈ univ \ S) = if i = 0 then S else ∅ := by
      ext x
      by_cases hx : x ∈ S <;> by_cases h : i = 0 <;> simp_all
    simp_rw [filtered, apply_ite Finset.card, card_empty, cardS]
    rw [Fin.sum_univ_succ]
    simp [Fin.succ_ne_zero]
  constructor
  · rw [IsAdmissible, vol, total_volume (d+1)]
    refine ⟨by positivity, ?_⟩
    rw [show (2 : ℕ) ^ (d+1+1) = 2^(d+1)*2 from pow_succ 2 (d+1)]
    calc
      2*((d+1)*2^(d+1)) = (d+1)*(2^(d+1)*2) := by ring
      _ ≤ (d+1+1)*(2^(d+1)*2) := Nat.mul_le_mul_right _ (by omega)
  · rw [expansionRatio, boundary, vol]
    push_cast
    have hp : (2 : ℝ) ^ (d + 1) ≠ 0 := by positivity
    field_simp

private def mass (n r : ℕ) : ℕ := ∑ k ∈ range r, n.choose k

private lemma mass_split (n r : ℕ) (hr : r ≤ n+1) :
    mass n r + mass n (n+1-r) = 2 ^ n := by
  have ht : r + (n + 1 - r) = n + 1 := by omega
  have h := Nat.sum_range_choose n
  rw [← ht, sum_range_add] at h
  rw [← sum_range_reflect (fun j => n.choose (r+j)) (n+1-r)] at h
  have ht' : ∑ j ∈ range (n+1-r), n.choose (r + (n+1-r-1-j)) = mass n (n+1-r) := by
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [show r + (n+1-r-1-j) = n-j by omega, Nat.choose_symm (by omega : j ≤ n)]
  rw [ht'] at h
  exact h

private lemma mass_mono (n : ℕ) : Monotone (mass n) := by
  intro a b h
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (by intros; omega)

private lemma mass_zero_iff (n r : ℕ) : mass n r = 0 ↔ r = 0 := by
  constructor
  · intro he
    by_contra h
    have hm := mass_mono n (show 1 ≤ r by omega)
    have hm1 : mass n 1 = 1 := by simp [mass]
    omega
  · rintro rfl
    simp [mass]

private lemma mass_half_iff (n r : ℕ) : 2 * mass n r ≤ 2 ^ n ↔ r ≤ (n+1)/2 := by
  constructor
  · intro h
    by_contra! hr
    let k := (n+1)/2
    have h1 : k+1 ≤ n+1 := by dsimp [k]; omega
    have h2 := mass_split n (k+1) h1
    have h3 := mass_mono n (show k+1 ≤ r by dsimp [k]; omega)
    have h4 := mass_mono n (show n+1-(k+1) ≤ k by dsimp [k]; omega)
    have h5 : mass n (k+1) = mass n k + n.choose k := by simp [mass, sum_range_succ]
    have hp : 0 < n.choose k := Nat.choose_pos (by dsimp [k]; omega)
    omega
  · intro hr
    have hsplit := mass_split n r (by omega)
    have hmono := mass_mono n (show r ≤ n+1-r by omega)
    omega

private lemma ball_admissible (n r : ℕ) (c : Vertex (n+1)) :
    IsAdmissible (hammingBall c r) ↔ 0 < r ∧ r ≤ (n+1)/2 := by
  rw [IsAdmissible, (ball_edge_counts n r c).1, total_volume, small_card]
  change (0 < (n+1) * (2 * mass n r) ∧ 2 * ((n+1) * (2 * mass n r)) ≤ (n+1)*2^(n+1)) ↔ _
  have hpos : 0 < (n+1) * (2 * mass n r) ↔ 0 < r := by
    constructor
    · intro hp
      by_contra! hz
      have hr0 : r = 0 := by omega
      simp [mass, hr0] at hp
    · intro hp
      have hm : 0 < mass n r := Nat.pos_of_ne_zero (fun h => (Nat.ne_of_gt hp) ((mass_zero_iff n r).mp h))
      exact Nat.mul_pos (by omega) (Nat.mul_pos (by decide) hm)
  have hle : 2 * ((n+1) * (2 * mass n r)) ≤ (n+1)*2^(n+1) ↔ 2 * mass n r ≤ 2^n := by
    rw [pow_succ, show 2 * ((n+1) * (2 * mass n r)) = ((n+1)*2) * (2 * mass n r) by ring,
      show (n+1)*(2^n*2) = ((n+1)*2)*2^n by ring]
    exact Nat.mul_le_mul_left_iff (by positivity)
  rw [hpos, hle, mass_half_iff]

private lemma ball_ratio (n r : ℕ) (c : Vertex (n+1)) :
    expansionRatio (hammingBall c r) = (n.choose r : ℝ) / (2 * (mass n r : ℝ)) := by
  rcases ball_edge_counts n r c with ⟨hv,hb⟩
  rw [expansionRatio, hv, hb, small_card]
  push_cast
  rw [mul_div_mul_left _ _ (by positivity : (n : ℝ) + 1 ≠ 0)]
  simp only [mass, Nat.cast_sum]

private lemma ratio_step {n r : ℕ} (hr : 0 < r) (hn : r < n) :
    (n.choose (r+1) : ℝ) / (2 * (mass n (r+1) : ℝ)) ≤
    (n.choose r : ℝ) / (2 * (mass n r : ℝ)) := by
  have hmass (k : ℕ) (hk : 0 < k) : 0 < (mass n k : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (fun hz => (Nat.ne_of_gt hk) ((mass_zero_iff n k).mp hz))
  rw [div_le_div_iff₀ (by linarith [hmass (r+1) (by omega)] : 0 < 2 * (mass n (r+1) : ℝ))
    (by linarith [hmass r hr] : 0 < 2 * (mass n r : ℝ))]
  suffices key : ∑ j ∈ range r, (n.choose (r+1) : ℝ) * n.choose j ≤
      (n.choose r : ℝ) * mass n (r+1) by
    rw [← mul_sum, ← Nat.cast_sum] at key
    change (n.choose (r+1) : ℝ) * (mass n r : ℝ) ≤ _ at key
    calc
      _ = 2 * ((n.choose (r+1) : ℝ) * (mass n r : ℝ)) := by ring
      _ ≤ 2 * ((n.choose r : ℝ) * (mass n (r+1) : ℝ)) :=
        mul_le_mul_of_nonneg_left key (by norm_num)
      _ = _ := by ring
  have qt (j : ℕ) (hj : j ≤ n) :
      (n.choose (j+1) : ℝ) = (n.choose j : ℝ) * ((n : ℝ)-j) / (j+1) := by
    apply (eq_div_iff (by positivity : (j : ℝ)+1 ≠ 0)).2
    have e := Nat.choose_succ_right_eq n j
    exact_mod_cast e
  calc
    _ ≤ ∑ j ∈ range r, (n.choose r : ℝ) * n.choose (j+1) := by
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      have h1 : (j : ℝ) ≤ r := by exact_mod_cast hj'.le
      have h2 : (r : ℝ) ≤ n := by exact_mod_cast hn.le
      have hq : ((n : ℝ)-r) / (r+1) ≤ ((n : ℝ)-j) / (j+1) := by
        rw [div_le_div_iff₀ (by positivity : 0 < (r : ℝ)+1) (by positivity : 0 < (j : ℝ)+1)]
        nlinarith [mul_nonneg (show 0 ≤ (r : ℝ)-j by linarith) (show 0 ≤ (n : ℝ)+1 by positivity)]
      rw [qt r hn.le, qt j (by omega : j ≤ n)]
      convert mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (n.choose r : ℝ)*n.choose j) using 1 <;> ring
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold mass
      push_cast
      rw [sum_range_succ']
      linarith [Nat.cast_nonneg (α := ℝ) (n.choose 0)]

private lemma ratio_mono (n r s : ℕ) (c : Vertex (n+1)) (hr : 0 < r) (hrs : r ≤ s)
    (hs : s ≤ n) : expansionRatio (hammingBall c s) ≤ expansionRatio (hammingBall c r) := by
  rw [ball_ratio, ball_ratio]
  induction s, hrs using Nat.le_induction with
  | base => exact le_rfl
  | succ t hrt ih =>
    exact (ratio_step (by omega) (by omega)).trans (ih (by omega))

private lemma ratio_best (n r : ℕ) (c : Vertex (n+1)) (hr : 0 < r) (h : r ≤ (n+1)/2) :
    expansionRatio (hammingBall c ((n+1)/2)) ≤ expansionRatio (hammingBall c r) :=
  ratio_mono n r ((n+1)/2) c hr h (by omega)

private noncomputable def central (m : ℕ) : ℝ := (m.centralBinom : ℝ) / 4 ^ m

private lemma central_nonneg (m : ℕ) : 0 ≤ central m := by unfold central; positivity

private lemma central_succ (m : ℕ) :
    central (m+1) * (2*((m : ℝ)+1)) = central m * (2*(m : ℝ)+1) := by
  unfold central
  have h := Nat.succ_mul_centralBinom_succ m
  have he : ((m : ℝ)+1) * ((m+1).centralBinom : ℝ) =
      2*(2*(m : ℝ)+1)*(m.centralBinom : ℝ) := by exact_mod_cast h
  rw [pow_succ]
  field_simp
  nlinarith [he]

private lemma central_square (m : ℕ) (hm : 0 < m) : 1 ≤ 4 * (m : ℝ) * central m ^ 2 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [central, Nat.centralBinom, Nat.choose]
  | succ k hk ih =>
    have hp : 0 < (k : ℝ)+1 := by positivity
    have hk' : 0 ≤ (k : ℝ) := by positivity
    have hrec := central_succ k
    have hsq := congrArg (fun x : ℝ => x ^ 2) hrec
    simp only [mul_pow] at hsq
    have h1 : (k : ℝ)+1 ≤ (4*(k : ℝ)*central k^2)*((k : ℝ)+1) :=
      by simpa only [one_mul] using (mul_le_mul_of_nonneg_right ih hp.le)
    have hprod : (4*(k : ℝ)*central k^2)*((k : ℝ)+1) ≤ central k^2 * (2*(k : ℝ)+1)^2 := by
      nlinarith [sq_nonneg (central k)]
    have h2 : (k : ℝ)+1 ≤ (4*((k : ℝ)+1)*central (k+1)^2)*((k : ℝ)+1) := by
      linarith only [h1.trans hprod, hsq]
    have h2' : (1 : ℝ)*((k : ℝ)+1) ≤ (4*((k : ℝ)+1)*central (k+1)^2)*((k : ℝ)+1) := by
      simpa only [one_mul] using h2
    have h3 := le_of_mul_le_mul_right h2' hp
    exact_mod_cast h3

private lemma best_even (m : ℕ) (hm : 0 < m) (c : Vertex (2*m-1+1)) :
    expansionRatio (hammingBall c m) = central m := by
  rw [ball_ratio, central]
  have hm1 : 2*m-1+1 = 2*m := by omega
  have hmass : 2 * mass (2*m-1) m = 2 ^ (2*m-1) := by
    have h := mass_split (2*m-1) m (by omega)
    rw [show 2*m-1+1-m = m by omega, ← two_mul] at h
    exact h
  have hchoose : (2*m).choose m = 2 * (2*m-1).choose m := by
    have h := Nat.choose_succ_succ (2*m-1) (m-1)
    simp only [Nat.succ_eq_add_one, hm1, show m-1+1 = m by omega] at h
    have hs : (2*m-1).choose (m-1) = (2*m-1).choose m := by
      simpa only [show 2*m-1-m = m-1 by omega] using (Nat.choose_symm (by omega : m ≤ 2*m-1))
    omega
  rw [Nat.centralBinom_eq_two_mul_choose, hchoose]
  have hc : 2 * (mass (2*m-1) m : ℝ) = (2 : ℝ) ^ (2*m-1) := by exact_mod_cast hmass
  rw [hc, show (4:ℝ)^m = 2 ^ (2*m) by rw [show (4:ℝ) = 2^2 by norm_num, pow_mul]]
  rw [← hm1, pow_succ]
  push_cast
  ring

end OMA.HypercubeExpansion

open OMA.S_mo_108189 OMA.HypercubeExpansion in
theorem OMA.solution : type_of% @OMA.S_mo_108189.main := by
  classical
  refine ⟨half_counts, ?_, ?_⟩
  · intro d c
    dsimp only
    have hv : 0 < (d+2)/2 := by omega
    refine ⟨(ball_admissible (d+1) _ c).2 ⟨hv,le_rfl⟩, ?_, ?_⟩
    · rw [ball_ratio, mass, Nat.cast_sum]
    · intro r hr
      have bounds := (ball_admissible (d+1) r c).1 hr
      exact ratio_best (d+1) r c bounds.1 bounds.2
  · intro C hC
    obtain ⟨m, hm⟩ := exists_nat_gt (4*C^2 + 1)
    have mp : 0 < m := by
      by_contra! hzero
      have hz : m = 0 := by omega
      subst m
      norm_num at hm
      nlinarith
    let d := 2*m-2
    have hd : d+2 = 2*m-1+1 := by dsimp [d]; omega
    have hD : (d+2)/2 = m := by dsimp [d]; omega
    have hdm : (m : ℝ) ≤ (d : ℝ)+1 := by exact_mod_cast (show m ≤ d+1 by dsimp [d]; omega)
    have sq := central_square m mp
    have hs := mul_le_mul_of_nonneg_right sq (show 0 ≤ (m : ℝ)/4 by positivity)
    have hb : C < (m : ℝ)*central m := by
      by_contra! hc
      have hp : 0 ≤ (m : ℝ)*central m := mul_nonneg (by positivity) (central_nonneg m)
      have hq := mul_le_mul hc hc hp hC.le
      nlinarith [hs]
    refine ⟨d, fun c r hr => ?_⟩
    have bounds := (ball_admissible (d+1) r c).1 hr
    have best := ratio_best (d+1) r c bounds.1 bounds.2
    rw [hD] at best
    have ev : ∀ g : Vertex (d+2), expansionRatio (hammingBall g m) = central m := by
      rw [hd]
      exact best_even m mp
    rw [(half_counts d).2]
    apply lt_of_lt_of_le _ best
    rw [ev c, mul_one_div, div_lt_iff₀ (by positivity : 0 < (d : ℝ)+1)]
    exact hb.trans_le (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hdm (central_nonneg m))
