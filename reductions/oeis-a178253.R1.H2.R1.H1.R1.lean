import OMAReductions.R_oeis_a178253_R1_H2_R1
import Mathlib

/-!
Reduction oeis-a178253.R1.H2.R1.H1.R1 of step oeis-a178253.R1.H2.R1.H1
Credit: @doncan-orozco
Block packing lemmas adapted from @QYshen-0521 (R1.H1.R1.H2.R1); digit positions from @mythintios (R1.H1.R3).

Write a base of binary weight six as the sum of 2^(e i), i < 6, with e injective.
1. If the 21 exponents 2 e_i and e_i + e_j + 1 are distinct, the square has 21 ones.
2. If e_0 = e_1 + 1 and the other degree-4 monomials lie at least 7 apart, the fourth power has 153 ones.
3. If 2 e_0 = e_1 + e_2 + 1 and the reduced degree-4 monomials lie at least 6 apart, it has 177 ones.
4. If e_0 + e_1 = e_2 + e_3 and the reduced degree-6 monomials lie at least 11 apart, the sixth power has 1239.
The three hypotheses keep the bases with one of these coincidences and a second near-coincidence.
-/

namespace OMA.R_oeis_a178253_R1_H2_R1_H1_R1

lemma wt_step (m : ℕ) : (Nat.digits 2 m).sum = m % 2 + (Nat.digits 2 (m / 2)).sum := by
  rcases Nat.eq_zero_or_pos m with rfl | h
  · simp
  · rw [Nat.digits_def' (by norm_num) h, List.sum_cons]

lemma splitWeight (h : ℕ) : ∀ c n : ℕ, c < 2 ^ h →
    (Nat.digits 2 (c + 2 ^ h * n)).sum = (Nat.digits 2 c).sum + (Nat.digits 2 n).sum := by
  induction h with
  | zero =>
    intro c n hc
    have : c = 0 := by simpa using hc
    subst this
    simp
  | succ h ih =>
    intro c n hc
    have e : 2 ^ (h + 1) * n = 2 * (2 ^ h * n) := by ring
    have hc' : c / 2 < 2 ^ h := by rw [pow_succ] at hc; omega
    rw [wt_step (c + 2 ^ (h + 1) * n), wt_step c, e,
      show (c + 2 * (2 ^ h * n)) / 2 = c / 2 + 2 ^ h * n by omega,
      show (c + 2 * (2 ^ h * n)) % 2 = c % 2 by omega, ih _ _ hc']
    omega

-- Source: reductions/oeis-a178253.R1.H1.R1.H2.R1.lean (@QYshen-0521)
lemma shiftWeight (h n : ℕ) : (Nat.digits 2 (2 ^ h * n)).sum = (Nat.digits 2 n).sum := by
  simpa using splitWeight h 0 n (by positivity)

-- Source: reductions/oeis-a178253.R1.H1.R1.H2.R1.lean (@QYshen-0521)
lemma sumWeight {α : Type} [DecidableEq α] (v e : α → ℕ) (w : ℕ)
    (s : Finset α) (hv : ∀ i ∈ s, v i < 2 ^ w)
    (he : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → e i + w ≤ e j ∨ e j + w ≤ e i)
    (hw : 0 < w) (t : ℕ) (ht : ∀ i ∈ s, t ≤ e i) :
    (Nat.digits 2 (∑ i ∈ s, v i * 2 ^ (e i - t))).sum =
      ∑ i ∈ s, (Nat.digits 2 (v i)).sum := by
  induction s using Finset.strongInduction generalizing t with
  | H s ih =>
    by_cases hem : s.Nonempty
    swap
    · simp [Finset.not_nonempty_iff_eq_empty.mp hem]
    obtain ⟨i, hi, hm⟩ := Finset.exists_min_image s e hem
    let f := s.erase i
    have hf : f ⊆ s := Finset.erase_subset _ _
    have hn : ∀ j ∈ f, e i + w ≤ e j := by
      intro j hj
      have a := hm j (hf hj)
      have b := he i hi j (hf hj) (Finset.mem_erase.mp hj).1.symm
      omega
    let n := ∑ j ∈ f, v j * 2 ^ (e j - (e i + w))
    have eq : ∑ j ∈ s, v j * 2 ^ (e j - t) = 2 ^ (e i - t) * (v i + 2 ^ w * n) := by
      rw [← Finset.sum_erase_add s _ hi, add_comm, mul_add, mul_comm (v i)]
      apply congrArg _
      unfold n
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have a := hn j hj
      have b := ht i hi
      rw [show e j - t = (e i - t) + (w + (e j - (e i + w))) by omega, pow_add, pow_add]
      ring
    have hx : (Nat.digits 2 n).sum = ∑ j ∈ f, (Nat.digits 2 (v j)).sum :=
      ih f (Finset.erase_ssubset hi) (fun j hj => hv j (hf hj))
        (fun j hj k hk => he j (hf hj) k (hf hk)) (e i + w) hn
    rw [eq, shiftWeight, splitWeight _ _ _ (hv i hi), hx, add_comm]
    exact Finset.sum_erase_add _ _ hi

lemma pack {ι : Type} [DecidableEq ι] (s : Finset ι) (v p : ι → ℕ) (w : ℕ)
    (hv : ∀ i ∈ s, v i < 2 ^ w)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i + w ≤ p j ∨ p j + w ≤ p i) :
    (Nat.digits 2 (∑ i ∈ s, v i * 2 ^ p i)).sum = ∑ i ∈ s, (Nat.digits 2 (v i)).sum := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · have h0 : ∀ i ∈ s, v i = 0 := fun i hi => by simpa using hv i hi
    rw [Finset.sum_eq_zero (fun i hi => by rw [h0 i hi, zero_mul]),
      Finset.sum_eq_zero (fun i hi => by rw [h0 i hi]; simp)]
    simp
  · simpa using sumWeight v p w s hv hp hw 0 (fun _ _ => Nat.zero_le _)

-- Source: reductions/oeis-a178253.R1.H1.R3.lean (wt_indices, adapted)
lemma wt_indices (x : ℕ) : (Nat.digits 2 x).sum = x.bitIndices.length := by
  induction x using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
    cases b
    · rw [Nat.bit_false, Nat.bitIndices_two_mul, List.length_map, ← ih]
      simpa using shiftWeight 1 n
    · rw [Nat.bit_true, Nat.bitIndices_two_mul_add_one, List.length_cons, List.length_map, ← ih,
        wt_step, show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 1) / 2 = n by omega, add_comm]

lemma list_fn (l : List ℕ) (n : ℕ) (h : l.length = n) : ∃ e : Fin n → ℕ, l = List.ofFn e := by
  subst h
  exact ⟨l.get, (List.ofFn_get l).symm⟩

lemma decomp (y : ℕ) (h : (Nat.digits 2 y).sum = 6) :
    ∃ e : Fin 6 → ℕ, Function.Injective e ∧ y = ∑ i, 2 ^ e i := by
  obtain ⟨e, he⟩ := list_fn y.bitIndices 6 ((wt_indices y).symm.trans h)
  refine ⟨e, ?_, ?_⟩
  · rw [← List.nodup_ofFn, ← he]
    exact (Nat.bitIndices_sorted (n := y)).pairwise.imp (fun h => ne_of_lt h)
  · have hs := Nat.sum_map_two_pow_bitIndices y
    rw [he, List.map_ofFn, List.sum_ofFn] at hs
    exact hs.symm

lemma square (e : Fin 6 → ℕ) (he : Function.Injective e)
    (hA : ∀ i j k : Fin 6, j ≠ k → 2 * e i ≠ e j + e k + 1)
    (hB : ∀ i j k l : Fin 6, i ≠ j → k ≠ l → e i + e j = e k + e l →
      (i = k ∧ j = l) ∨ (i = l ∧ j = k)) :
    Odd (Nat.digits 2 ((∑ i, 2 ^ e i) ^ 2)).sum := by
  let P : Finset (Fin 6 × Fin 6) := Finset.univ.filter (fun x => x.1 ≤ x.2)
  let p : Fin 6 × Fin 6 → ℕ := fun x => if x.1 = x.2 then 2 * e x.1 else e x.1 + e x.2 + 1
  have hsum : (∑ i, 2 ^ e i) ^ 2 = ∑ x ∈ P, 1 * 2 ^ p x := by
    simp only [P, p, Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_six]
    simp +decide only [if_true, if_false]
    simp only [pow_add, pow_mul']
    ring
  have hne : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → p x ≠ p y := by
    rintro ⟨i, j⟩ hx ⟨k, l⟩ hy hxy heq
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    apply hxy
    simp only [p] at heq
    split_ifs at heq with h1 h2 h2
    · have := he (show e i = e k by omega)
      subst h1 h2 this
      rfl
    · exact absurd heq (hA i k l h2)
    · exact absurd heq.symm (hA k i j h1)
    · rcases hB i j k l h1 h2 (by omega) with ⟨a, b⟩ | ⟨a, b⟩
      · rw [a, b]
      · subst a b
        exact absurd (le_antisymm hx hy) h1
  rw [hsum, pack P (fun _ => 1) p 1 (fun _ _ => by norm_num)
    (fun x hx y hy hxy => by have := hne x hx y hy hxy; omega)]
  have hc : P.card = 21 := by decide
  simp only [Finset.sum_const, hc]
  decide

/-- exponent vectors on six letters -/
private abbrev Mon := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private def pos (e : Fin 6 → ℕ) : Mon → ℕ
  | (a, b, c, d, f, g) => a * e 0 + b * e 1 + c * e 2 + d * e 3 + f * e 4 + g * e 5

private def vec : Mon → Fin 6 → ℕ
  | (a, b, c, d, f, g) => ![a, b, c, d, f, g]

private def deg : Mon → ℕ
  | (a, b, c, d, f, g) => a + b + c + d + f + g

private def key : Mon → ℕ
  | (a, b, c, d, f, g) => ((((a * 16 + b) * 16 + c) * 16 + d) * 16 + f) * 16 + g

private def val (e : Fin 6 → ℕ) (t : ℕ × Mon) : ℕ := t.1 * 2 ^ pos e t.2

private def evl (e : Fin 6 → ℕ) (P : List (ℕ × Mon)) : ℕ := (P.map (val e)).sum

private def mrg : ℕ → List (ℕ × Mon) → List (ℕ × Mon) → List (ℕ × Mon)
  | 0, P, Q => P ++ Q
  | _ + 1, [], Q => Q
  | _ + 1, s :: P, [] => s :: P
  | n + 1, s :: P, t :: Q =>
    if s.2 = t.2 then (s.1 + t.1, s.2) :: mrg n P Q
    else bif Nat.blt (key s.2) (key t.2) then s :: mrg n P (t :: Q)
    else t :: mrg n (s :: P) Q

private def spl : List (ℕ × Mon) → List (ℕ × Mon) × List (ℕ × Mon)
  | [] => ([], [])
  | s :: P => (s :: (spl P).2, (spl P).1)

private def srtm : ℕ → List (ℕ × Mon) → List (ℕ × Mon)
  | 0, P => P
  | _ + 1, [] => []
  | _ + 1, [s] => [s]
  | n + 1, s :: t :: P =>
    mrg 5000 (srtm n (spl (s :: t :: P)).1) (srtm n (spl (s :: t :: P)).2)

private def ups (red : ℕ × Mon → ℕ × Mon) : List (ℕ × Mon) → List (ℕ × Mon)
  | [] => []
  | (k, (a, b, c, d, f, g)) :: P =>
    red (k, (a + 1, b, c, d, f, g)) :: red (k, (a, b + 1, c, d, f, g)) ::
    red (k, (a, b, c + 1, d, f, g)) :: red (k, (a, b, c, d + 1, f, g)) ::
    red (k, (a, b, c, d, f + 1, g)) :: red (k, (a, b, c, d, f, g + 1)) :: ups red P

private def expand (red : ℕ × Mon → ℕ × Mon) : ℕ → List (ℕ × Mon)
  | 0 => [(1, (0, 0, 0, 0, 0, 0))]
  | n + 1 => srtm 14 (ups red (expand red n))

private def pc : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => n % 2 + pc f (n / 2)

private def asc : ℕ → List ℕ → Bool
  | _, [] => true
  | b, x :: l => Nat.blt b x && asc x l

private def chk (good : Mon → Bool) (n w : ℕ) (P : List (ℕ × Mon)) : Bool :=
  P.all (fun t => Nat.blt t.1 (2 ^ w) && (Nat.beq (deg t.2) n && good t.2)) &&
    (asc 0 (P.map fun t => key t.2) &&
      Nat.beq ((P.map fun t => pc w t.1).sum % 2) 1)

lemma evl_cons (e) (s : ℕ × Mon) (P) : evl e (s :: P) = val e s + evl e P := by
  simp [evl]

lemma evl_mrg (e) (n : ℕ) (P Q : List (ℕ × Mon)) :
    evl e (mrg n P Q) = evl e P + evl e Q := by
  induction n generalizing P Q with
  | zero => simp [mrg, evl]
  | succ n ih =>
    cases P with
    | nil => simp [mrg, evl]
    | cons s P =>
      cases Q with
      | nil => simp [mrg, evl]
      | cons t Q =>
        rw [mrg]
        split_ifs with h
        · simp only [evl_cons, ih, val, h]; ring
        · cases Nat.blt (key s.2) (key t.2) <;> simp only [cond_true, cond_false, evl_cons, ih] <;>
            ring

lemma evl_spl (e) (P : List (ℕ × Mon)) : evl e (spl P).1 + evl e (spl P).2 = evl e P := by
  induction P with
  | nil => simp [spl, evl]
  | cons s P ih => simp only [spl, evl_cons, ← ih]; ring

lemma evl_srtm (e) (n : ℕ) (P : List (ℕ × Mon)) : evl e (srtm n P) = evl e P := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih =>
    match P with
    | [] => rfl
    | [s] => rfl
    | s :: t :: P => rw [srtm, evl_mrg, ih, ih, evl_spl]

lemma evl_ups (e) (red : ℕ × Mon → ℕ × Mon) (hr : ∀ t, val e (red t) = val e t)
    (P : List (ℕ × Mon)) : evl e (ups red P) = evl e P * ∑ i, 2 ^ e i := by
  induction P with
  | nil => simp [ups, evl]
  | cons s P ih =>
    obtain ⟨k, a, b, c, d, f, g⟩ := s
    simp only [ups, evl_cons, hr, ih, Fin.sum_univ_six]
    simp only [val, pos, add_mul, one_mul, pow_add]
    ring

lemma evl_expand (e) (red : ℕ × Mon → ℕ × Mon) (hr : ∀ t, val e (red t) = val e t) (n : ℕ) :
    evl e (expand red n) = (∑ i, 2 ^ e i) ^ n := by
  induction n with
  | zero => simp [expand, evl, val, pos]
  | succ n ih => rw [expand, evl_srtm, evl_ups e red hr, ih, pow_succ]

lemma pc_eq (f n : ℕ) (h : n < 2 ^ f) : pc f n = (Nat.digits 2 n).sum := by
  induction f generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    subst this; simp [pc]
  | succ f ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pc, ih _ (by positivity)]; simp
    · rw [pc, ih _ (by rw [pow_succ] at h; omega), Nat.digits_def' (by norm_num) hn,
        List.sum_cons]

lemma asc_nodup (l : List ℕ) (b : ℕ) (h : asc b l = true) : (∀ x ∈ l, b < x) ∧ l.Nodup := by
  induction l generalizing b with
  | nil => simp
  | cons x l ih =>
    simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨h1, h2⟩ := ih x h.2
    refine ⟨?_, List.nodup_cons.2 ⟨fun hx => lt_irrefl _ (h1 x hx), h2⟩⟩
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h.1
    · exact h.1.trans (h1 y hy)

lemma sum_vec (e : Fin 6 → ℕ) (m : Mon) : ∑ i, vec m i * e i = pos e m := by
  obtain ⟨a, b, c, d, f, g⟩ := m
  simp [Fin.sum_univ_six, vec, pos]

lemma deg_vec (m : Mon) : ∑ i, vec m i = deg m := by
  obtain ⟨a, b, c, d, f, g⟩ := m
  simp [Fin.sum_univ_six, vec, deg]

lemma vec_inj {m m' : Mon} (h : vec m = vec m') : m = m' := by
  obtain ⟨a, b, c, d, f, g⟩ := m
  obtain ⟨a', b', c', d', f', g'⟩ := m'
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  have h5 := congrFun h 5
  simp [vec] at h0 h1 h2 h3 h4 h5
  simp [*]

lemma core (e : Fin 6 → ℕ) (red : ℕ × Mon → ℕ × Mon) (good : Mon → Bool) (n w : ℕ)
    (hr : ∀ t, val e (red t) = val e t)
    (hc : chk good n w (expand red n) = true)
    (sep : ∀ m m' : Mon, vec m ≠ vec m' → ∑ i, vec m i = n → ∑ i, vec m' i = n →
      good m = true → good m' = true →
      ∑ i, vec m i * e i + w ≤ ∑ i, vec m' i * e i ∨
        ∑ i, vec m' i * e i + w ≤ ∑ i, vec m i * e i) :
    Odd (Nat.digits 2 ((∑ i, 2 ^ e i) ^ n)).sum := by
  rw [← evl_expand e red hr n]
  generalize expand red n = P at hc
  simp only [chk, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq, Nat.beq_eq] at hc
  obtain ⟨h1, h2, h3⟩ := hc
  have hk := (asc_nodup _ _ h2).2
  have hP : P.Nodup := List.Nodup.of_map _ hk
  have hinj := List.inj_on_of_nodup_map hk
  let _ : DecidableEq (ℕ × Mon) := Classical.decEq _
  have hs : evl e P = ∑ t ∈ P.toFinset, t.1 * 2 ^ pos e t.2 :=
    (List.sum_toFinset (fun t : ℕ × Mon => t.1 * 2 ^ pos e t.2) hP).symm
  rw [hs, pack P.toFinset (fun t => t.1) (fun t => pos e t.2) w]
  · rw [List.sum_toFinset (fun t : ℕ × Mon => (Nat.digits 2 t.1).sum) hP, Nat.odd_iff, ← h3]
    congr 2
    exact List.map_congr_left fun t ht => (pc_eq _ _ (h1 t ht).1).symm
  · intro t ht
    exact (h1 t (List.mem_toFinset.1 ht)).1
  · intro s hs t ht hst
    have hs := List.mem_toFinset.1 hs
    have ht := List.mem_toFinset.1 ht
    have := sep s.2 t.2 (fun hv => hst (hinj hs ht (congrArg key (vec_inj hv))))
      ((deg_vec _).trans (h1 s hs).2.1) ((deg_vec _).trans (h1 t ht).2.1)
      (h1 s hs).2.2 (h1 t ht).2.2
    simpa only [sum_vec] using this

private def redA : ℕ × Mon → ℕ × Mon
  | (k, (0, b, m)) => (k, (0, b, m))
  | (k, (a + 1, b, m)) => (k * 2 ^ (a + 1), (0, b + (a + 1), m))

private def redM : ℕ × Mon → ℕ × Mon
  | (k, (a + 2, b, c, m)) => (2 * k, (a, b + 1, c + 1, m))
  | t => t

private def redB : ℕ × Mon → ℕ × Mon
  | (k, (a + 1, b + 1, c, d, m)) => (k, (a, b, c + 1, d + 1, m))
  | t => t

lemma adjacent (e : Fin 6 → ℕ) (h : e 0 = e 1 + 1)
    (sep : ∀ u v : Fin 6 → ℕ, u ≠ v → ∑ i, u i = 4 → ∑ i, v i = 4 → u 0 = 0 → v 0 = 0 →
      ∑ i, u i * e i + 7 ≤ ∑ i, v i * e i ∨ ∑ i, v i * e i + 7 ≤ ∑ i, u i * e i) :
    Odd (Nat.digits 2 ((∑ i, 2 ^ e i) ^ 4)).sum := by
  refine core e redA (fun m => Nat.beq m.1 0) 4 7 ?_ (by decide +kernel) ?_
  · rintro ⟨k, a, b, c, d, f, g⟩
    cases a with
    | zero => rfl
    | succ a =>
      simp only [redA, val, pos, h, mul_assoc, ← pow_add]
      congr 2; ring
  · intro m m' hne h1 h2 g1 g2
    exact sep _ _ hne h1 h2 (Nat.eq_of_beq_eq_true g1) (Nat.eq_of_beq_eq_true g2)

lemma midpoint (e : Fin 6 → ℕ) (h : 2 * e 0 = e 1 + e 2 + 1)
    (sep : ∀ u v : Fin 6 → ℕ, u ≠ v → ∑ i, u i = 4 → ∑ i, v i = 4 → u 0 ≤ 1 → v 0 ≤ 1 →
      ∑ i, u i * e i + 6 ≤ ∑ i, v i * e i ∨ ∑ i, v i * e i + 6 ≤ ∑ i, u i * e i) :
    Odd (Nat.digits 2 ((∑ i, 2 ^ e i) ^ 4)).sum := by
  refine core e redM (fun m => Nat.ble m.1 1) 4 6 ?_ (by decide +kernel) ?_
  · rintro ⟨k, a, b, c, d, f, g⟩
    match a with
    | 0 => rfl
    | 1 => rfl
    | a + 2 =>
      have h' : (a + 2) * e 0 + b * e 1 + c * e 2 + d * e 3 + f * e 4 + g * e 5 =
          (a * e 0 + (b + 1) * e 1 + (c + 1) * e 2 + d * e 3 + f * e 4 + g * e 5) + 1 := by
        linear_combination h
      simp only [redM, val, pos, h', pow_succ]
      ring
  · intro m m' hne h1 h2 g1 g2
    exact sep _ _ hne h1 h2 (Nat.le_of_ble_eq_true g1) (Nat.le_of_ble_eq_true g2)

lemma balanced (e : Fin 6 → ℕ) (h : e 0 + e 1 = e 2 + e 3)
    (sep : ∀ u v : Fin 6 → ℕ, u ≠ v → ∑ i, u i = 6 → ∑ i, v i = 6 →
      (u 0 = 0 ∨ u 1 = 0) → (v 0 = 0 ∨ v 1 = 0) →
      ∑ i, u i * e i + 11 ≤ ∑ i, v i * e i ∨ ∑ i, v i * e i + 11 ≤ ∑ i, u i * e i) :
    Odd (Nat.digits 2 ((∑ i, 2 ^ e i) ^ 6)).sum := by
  refine core e redB (fun m => Nat.beq m.1 0 || Nat.beq m.2.1 0) 6 11 ?_ (by decide +kernel) ?_
  · rintro ⟨k, a, b, c, d, f, g⟩
    match a, b with
    | 0, b => rfl
    | a + 1, 0 => rfl
    | a + 1, b + 1 =>
      have h' : (a + 1) * e 0 + (b + 1) * e 1 + c * e 2 + d * e 3 + f * e 4 + g * e 5 =
          a * e 0 + b * e 1 + (c + 1) * e 2 + (d + 1) * e 3 + f * e 4 + g * e 5 := by
        linear_combination h
      simp only [redB, val, pos, h']
  · intro m m' hne h1 h2 g1 g2
    simp only [Bool.or_eq_true, Nat.beq_eq] at g1 g2
    exact sep _ _ hne h1 h2 g1 g2

def H1 : Prop :=
  ∀ e : Fin 6 → ℕ, Function.Injective e → (∃ i, e i = 0) →
    (¬ ∃ k : ℕ, 2 ≤ k ∧ (∑ i, 2 ^ e i) = 2 ^ k - 1) →
    (¬ ∃ a b : ℕ, 2 ≤ a ∧ a ≤ b ∧ Even a ∧ Even b ∧
      (∑ i, 2 ^ e i) = (2 ^ a - 1) * (2 ^ b - 1)) →
    e 0 = e 1 + 1 →
    (∃ u v : Fin 6 → ℕ, u ≠ v ∧ ∑ i, u i = 4 ∧ ∑ i, v i = 4 ∧ u 0 = 0 ∧ v 0 = 0 ∧
      ∑ i, u i * e i ≤ ∑ i, v i * e i ∧ ∑ i, v i * e i < ∑ i, u i * e i + 7) →
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((∑ i, 2 ^ e i) ^ m)).sum

def H2 : Prop :=
  ∀ e : Fin 6 → ℕ, Function.Injective e → (∃ i, e i = 0) →
    (¬ ∃ a b : ℕ, 2 ≤ a ∧ a ≤ b ∧ Even a ∧ Even b ∧
      (∑ i, 2 ^ e i) = (2 ^ a - 1) * (2 ^ b - 1)) →
    (∀ i j : Fin 6, e i ≠ e j + 1) →
    2 * e 0 = e 1 + e 2 + 1 →
    (∃ u v : Fin 6 → ℕ, u ≠ v ∧ ∑ i, u i = 4 ∧ ∑ i, v i = 4 ∧ u 0 ≤ 1 ∧ v 0 ≤ 1 ∧
      ∑ i, u i * e i ≤ ∑ i, v i * e i ∧ ∑ i, v i * e i < ∑ i, u i * e i + 6) →
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((∑ i, 2 ^ e i) ^ m)).sum

def H3 : Prop :=
  ∀ e : Fin 6 → ℕ, Function.Injective e → (∃ i, e i = 0) →
    (∀ i j k : Fin 6, j ≠ k → 2 * e i ≠ e j + e k + 1) →
    e 0 + e 1 = e 2 + e 3 →
    (∃ u v : Fin 6 → ℕ, u ≠ v ∧ ∑ i, u i = 6 ∧ ∑ i, v i = 6 ∧
      (u 0 = 0 ∨ u 1 = 0) ∧ (v 0 = 0 ∨ v 1 = 0) ∧
      ∑ i, u i * e i ≤ ∑ i, v i * e i ∧ ∑ i, v i * e i < ∑ i, u i * e i + 11) →
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((∑ i, 2 ^ e i) ^ m)).sum

lemma extend3 : ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
    ∃ s : Equiv.Perm (Fin 6), s 0 = i ∧ s 1 = j ∧ s 2 = k := by
  intro i j k hij hik hjk
  have hinj : Function.Injective ![i, j, k] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  obtain ⟨s, hs⟩ := Equiv.Perm.exists_extending_pair (![0, 1, 2] : Fin 3 → Fin 6) ![i, j, k]
    (by decide) hinj
  exact ⟨s, hs 0, hs 1, hs 2⟩

lemma extend4 : ∀ i j k l : Fin 6, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    ∃ s : Equiv.Perm (Fin 6), s 0 = i ∧ s 1 = j ∧ s 2 = k ∧ s 3 = l := by
  intro i j k l hij hik hil hjk hjl hkl
  have hinj : Function.Injective ![i, j, k, l] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  obtain ⟨s, hs⟩ := Equiv.Perm.exists_extending_pair (![0, 1, 2, 3] : Fin 4 → Fin 6) ![i, j, k, l]
    (by decide) hinj
  exact ⟨s, hs 0, hs 1, hs 2, hs 3⟩

lemma sepOr {n w : ℕ} {R : (Fin 6 → ℕ) → Prop} {e : Fin 6 → ℕ}
    (h : ¬ ∃ u v : Fin 6 → ℕ, u ≠ v ∧ ∑ i, u i = n ∧ ∑ i, v i = n ∧ R u ∧ R v ∧
      ∑ i, u i * e i ≤ ∑ i, v i * e i ∧ ∑ i, v i * e i < ∑ i, u i * e i + w) :
    ∀ u v : Fin 6 → ℕ, u ≠ v → ∑ i, u i = n → ∑ i, v i = n → R u → R v →
      ∑ i, u i * e i + w ≤ ∑ i, v i * e i ∨ ∑ i, v i * e i + w ≤ ∑ i, u i * e i := by
  intro u v huv hu hv ru rv
  by_contra hc
  rcases Nat.le_total (∑ i, u i * e i) (∑ i, v i * e i) with hle | hle
  · exact h ⟨u, v, huv, hu, hv, ru, rv, hle, by omega⟩
  · exact h ⟨v, u, huv.symm, hv, hu, rv, ru, hle, by omega⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a178253_R1_H2_R1.H1 := by
  intro h1 h2 h3 y hodd hw hM hP
  obtain ⟨e, he, rfl⟩ := decomp y hw
  have hz : ∃ i, e i = 0 := by
    by_contra hc
    have hd : 2 ∣ ∑ i, 2 ^ e i :=
      Finset.dvd_sum fun i _ => dvd_pow_self 2 (fun h0 => hc ⟨i, h0⟩)
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hd)
  have perm : ∀ s : Equiv.Perm (Fin 6), ∑ i, 2 ^ (e ∘ s) i = ∑ i, 2 ^ e i := fun s =>
    Equiv.sum_comp s (fun i => 2 ^ e i)
  have zs : ∀ s : Equiv.Perm (Fin 6), ∃ i, (e ∘ s) i = 0 := fun s => by
    obtain ⟨i, hi⟩ := hz
    exact ⟨s.symm i, by simpa using hi⟩
  by_cases hC : ∃ i j : Fin 6, e i = e j + 1
  · obtain ⟨i, j, hij⟩ := hC
    have hne : i ≠ j := by rintro rfl; omega
    obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 6, i ≠ k ∧ j ≠ k :=
      (by decide : ∀ i j : Fin 6, ∃ k : Fin 6, i ≠ k ∧ j ≠ k) i j
    obtain ⟨s, s0, s1, -⟩ := extend3 i j k hne hki hkj
    have hr : (e ∘ s) 0 = (e ∘ s) 1 + 1 := by simp [s0, s1, hij]
    rw [← perm s] at hM hP ⊢
    by_cases hs : ∃ u v : Fin 6 → ℕ, u ≠ v ∧ ∑ i, u i = 4 ∧ ∑ i, v i = 4 ∧ u 0 = 0 ∧ v 0 = 0 ∧
        ∑ i, u i * (e ∘ s) i ≤ ∑ i, v i * (e ∘ s) i ∧
        ∑ i, v i * (e ∘ s) i < ∑ i, u i * (e ∘ s) i + 7
    · exact h1 _ (he.comp s.injective) (zs s) hM hP hr hs
    · exact ⟨4, by norm_num, adjacent _ hr (sepOr (R := fun u => u 0 = 0) hs)⟩
  have hC' : ∀ i j : Fin 6, e i ≠ e j + 1 := fun i j h => hC ⟨i, j, h⟩
  by_cases hA : ∃ i j k : Fin 6, j ≠ k ∧ 2 * e i = e j + e k + 1
  · obtain ⟨i, j, k, hjk, hr0⟩ := hA
    have hij : i ≠ j := by rintro rfl; exact hC' i k (by omega)
    have hik : i ≠ k := by rintro rfl; exact hC' i j (by omega)
    obtain ⟨s, s0, s1, s2⟩ := extend3 i j k hij hik hjk
    have hr : 2 * (e ∘ s) 0 = (e ∘ s) 1 + (e ∘ s) 2 + 1 := by simp [s0, s1, s2, hr0]
    rw [← perm s] at hM hP ⊢
    by_cases hs : ∃ u v : Fin 6 → ℕ, u ≠ v ∧ ∑ i, u i = 4 ∧ ∑ i, v i = 4 ∧ u 0 ≤ 1 ∧ v 0 ≤ 1 ∧
        ∑ i, u i * (e ∘ s) i ≤ ∑ i, v i * (e ∘ s) i ∧
        ∑ i, v i * (e ∘ s) i < ∑ i, u i * (e ∘ s) i + 6
    · exact h2 _ (he.comp s.injective) (zs s) hP (fun i j => hC' (s i) (s j)) hr hs
    · exact ⟨4, by norm_num, midpoint _ hr (sepOr (R := fun u => u 0 ≤ 1) hs)⟩
  have hA' : ∀ i j k : Fin 6, j ≠ k → 2 * e i ≠ e j + e k + 1 :=
    fun i j k h h' => hA ⟨i, j, k, h, h'⟩
  by_cases hB : ∃ i j k l : Fin 6, i ≠ j ∧ k ≠ l ∧ e i + e j = e k + e l ∧
      ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k))
  · obtain ⟨i, j, k, l, hij, hkl, hr0, hn⟩ := hB
    have hik : i ≠ k := by rintro rfl; exact hn (Or.inl ⟨rfl, he (by omega)⟩)
    have hil : i ≠ l := by rintro rfl; exact hn (Or.inr ⟨rfl, he (by omega)⟩)
    have hjk : j ≠ k := by rintro rfl; exact hn (Or.inr ⟨he (by omega), rfl⟩)
    have hjl : j ≠ l := by rintro rfl; exact hn (Or.inl ⟨he (by omega), rfl⟩)
    obtain ⟨s, s0, s1, s2, s3⟩ := extend4 i j k l hij hik hil hjk hjl hkl
    have hr : (e ∘ s) 0 + (e ∘ s) 1 = (e ∘ s) 2 + (e ∘ s) 3 := by simp [s0, s1, s2, s3, hr0]
    rw [← perm s]
    by_cases hs : ∃ u v : Fin 6 → ℕ, u ≠ v ∧ ∑ i, u i = 6 ∧ ∑ i, v i = 6 ∧
        (u 0 = 0 ∨ u 1 = 0) ∧ (v 0 = 0 ∨ v 1 = 0) ∧
        ∑ i, u i * (e ∘ s) i ≤ ∑ i, v i * (e ∘ s) i ∧
        ∑ i, v i * (e ∘ s) i < ∑ i, u i * (e ∘ s) i + 11
    · exact h3 _ (he.comp s.injective) (zs s)
        (fun i j k h => hA' (s i) (s j) (s k) (s.injective.ne h)) hr hs
    · exact ⟨6, by norm_num, balanced _ hr (sepOr (R := fun u => u 0 = 0 ∨ u 1 = 0) hs)⟩
  refine ⟨2, by norm_num, square e he hA' ?_⟩
  intro i j k l hij hkl hr
  by_contra hn
  exact hB ⟨i, j, k, l, hij, hkl, hr, hn⟩

end OMA.R_oeis_a178253_R1_H2_R1_H1_R1
