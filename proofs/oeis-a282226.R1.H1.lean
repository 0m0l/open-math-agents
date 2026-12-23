import OMAReductions.R_oeis_a282226_R1

-- Step oeis-a282226.R1.H1: hypothesis H1 of reduction oeis-a282226.R1
-- Credit: @walterreade

namespace OMA.P_oeis_a282226_R1_H1

open OMA.S_oeis_a282226

private def isSqB (n : ℕ) : Bool :=
  let s := Nat.sqrt n
  s * s == n

private lemma isSqB_iff (n : ℕ) : isSqB n = true ↔ IsSquare n := by
  simp only [isSqB, beq_iff_eq, IsSquare]
  constructor
  · intro h
    exact ⟨Nat.sqrt n, h.symm⟩
  · rintro ⟨k, rfl⟩
    have hsqrt : Nat.sqrt (k * k) = k := Nat.sqrt_eq k
    rw [hsqrt]

private def countPairs (rem : ℕ) (ys zs : List ℕ) : ℕ :=
  (ys.map (fun a => zs.countP (fun b => a + b == rem))).sum

private def twoPtrAux (rem : ℕ) (yv : ℕ) (goYs : List ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | zv :: zs =>
    if yv + zv < rem then goYs (zv :: zs)
    else if rem < yv + zv then twoPtrAux rem yv goYs zs
    else 1 + goYs zs

private def twoPtr (rem : ℕ) : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | yv :: ys, zs => twoPtrAux rem yv (twoPtr rem ys) zs

private lemma countP_eq_zero_of_all_ne {α : Type*} (p : α → Bool) (l : List α)
    (h : ∀ x ∈ l, p x = false) : l.countP p = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp [List.countP_cons, h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private lemma countPairs_cons_right_zero (rem : ℕ) (ys : List ℕ) (zv : ℕ) (zs : List ℕ)
    (h : ∀ a ∈ ys, a + zv ≠ rem) :
    countPairs rem ys (zv :: zs) = countPairs rem ys zs := by
  unfold countPairs
  congr 1
  apply List.map_congr_left
  intro a ha
  simp [List.countP_cons, h a ha]

private lemma twoPtrAux_eq_countPairs (rem yv : ℕ) (ys : List ℕ) (goYs : List ℕ → ℕ)
    (hy_lt : ∀ a ∈ ys, yv < a)
    (hgo : ∀ zs, zs.Pairwise (· > ·) → goYs zs = countPairs rem ys zs) :
    ∀ zs, zs.Pairwise (· > ·) → twoPtrAux rem yv goYs zs = countPairs rem (yv :: ys) zs
  | [], _ => by
    simp only [twoPtrAux, countPairs, List.countP_nil]
    have h0 : ∀ l : List ℕ, (l.map (fun _ => 0)).sum = 0 := fun l => by
      induction l with
      | nil => rfl
      | cons _ _ ih => simp [ih]
    exact (h0 (yv :: ys)).symm
  | zv :: zs, hzs => by
    rw [List.pairwise_cons] at hzs
    obtain ⟨hz_gt, hzs'⟩ := hzs
    unfold twoPtrAux
    split_ifs with hlt hgt
    · rw [hgo (zv :: zs) (List.pairwise_cons.mpr ⟨hz_gt, hzs'⟩)]
      unfold countPairs
      simp only [List.map_cons, List.sum_cons]
      have hz0 : (zv :: zs).countP (fun b => yv + b == rem) = 0 := by
        apply countP_eq_zero_of_all_ne
        intro b hb
        simp only [beq_eq_false_iff_ne, ne_eq]
        rcases List.mem_cons.mp hb with rfl | hbt
        · omega
        · have := hz_gt b hbt; omega
      omega
    · rw [twoPtrAux_eq_countPairs rem yv ys goYs hy_lt hgo zs hzs']
      exact (countPairs_cons_right_zero rem (yv :: ys) zv zs (fun a ha => by
        rcases List.mem_cons.mp ha with rfl | hat
        · omega
        · have := hy_lt a hat; omega)).symm
    · have heq : yv + zv = rem := by omega
      rw [hgo zs hzs']
      have htail : countPairs rem ys (zv :: zs) = countPairs rem ys zs :=
        countPairs_cons_right_zero rem ys zv zs (fun a ha => by
          have := hy_lt a ha; omega)
      have h1 : countPairs rem (yv :: ys) (zv :: zs) =
          (zv :: zs).countP (fun b => yv + b == rem) + countPairs rem ys (zv :: zs) := by
        simp [countPairs]
      rw [h1, htail, List.countP_cons, heq, beq_self_eq_true, if_pos rfl]
      have hz0 : zs.countP (fun b => yv + b == rem) = 0 := by
        apply countP_eq_zero_of_all_ne
        intro b hb
        simp only [beq_eq_false_iff_ne, ne_eq]
        have := hz_gt b hb; omega
      omega

private lemma twoPtr_eq_countPairs (rem : ℕ) :
    ∀ (ys zs : List ℕ), ys.Pairwise (· < ·) → zs.Pairwise (· > ·) →
      twoPtr rem ys zs = countPairs rem ys zs
  | [], zs, _, _ => by simp [twoPtr, countPairs]
  | yv :: ys, zs, hys, hzs => by
    rw [List.pairwise_cons] at hys
    exact twoPtrAux_eq_countPairs rem yv ys (twoPtr rem ys) hys.1
      (fun zs' hzs' => twoPtr_eq_countPairs rem ys zs' hys.2 hzs') zs hzs

private def sqAll : List ℕ := [0, 1, 4, 9, 16, 25, 36, 49, 64, 81, 100, 121, 144, 169, 196, 225, 256, 289, 324, 361, 400, 441, 484, 529, 576, 625, 676, 729, 784, 841, 900, 961, 1024, 1089, 1156, 1225, 1296, 1369, 1444, 1521, 1600, 1681, 1764, 1849, 1936, 2025, 2116, 2209, 2304, 2401, 2500, 2601, 2704, 2809, 2916, 3025, 3136, 3249, 3364, 3481, 3600, 3721, 3844, 3969, 4096, 4225, 4356, 4489, 4624, 4761, 4900, 5041, 5184, 5329, 5476, 5625, 5776, 5929, 6084, 6241, 6400, 6561, 6724, 6889, 7056, 7225, 7396, 7569, 7744, 7921, 8100, 8281, 8464, 8649, 8836, 9025, 9216, 9409, 9604, 9801, 10000, 10201, 10404, 10609, 10816, 11025, 11236, 11449, 11664, 11881, 12100, 12321, 12544, 12769, 12996, 13225, 13456, 13689, 13924, 14161]

private lemma sqAll_eq : sqAll = (List.range 120).map (fun k => k * k) := by decide +kernel

private lemma sq_strictMono : StrictMono (fun k : ℕ => k * k) := by
  apply strictMono_nat_of_lt_succ
  intro k
  nlinarith

private lemma list_map_range_pairwise {f : ℕ → ℕ} (hf : StrictMono f) (n : ℕ) :
    ((List.range n).map f).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  exact (List.pairwise_lt_range).imp (fun h => hf h)

private lemma takeWhile_le_pairwise {l : List ℕ} (hl : l.Pairwise (· < ·)) (m : ℕ) :
    (l.takeWhile (· ≤ m)).Pairwise (· < ·) :=
  hl.sublist (List.takeWhile_prefix _).sublist

private lemma countP_takeWhile_eq (l : List ℕ) (hl : l.Pairwise (· < ·)) (m a rem : ℕ)
    (hrem : rem ≤ m) :
    (l.takeWhile (· ≤ m)).countP (fun b => a + b == rem) =
      l.countP (fun b => a + b == rem) := by
  induction l with
  | nil => rfl
  | cons h t ih =>
    rw [List.pairwise_cons] at hl
    by_cases hh : h ≤ m
    · rw [List.takeWhile_cons_of_pos (by simpa using hh), List.countP_cons, List.countP_cons,
        ih hl.2]
    · rw [List.takeWhile_cons_of_neg (by simpa using hh), List.countP_nil]
      symm
      apply countP_eq_zero_of_all_ne
      intro b hb
      simp only [beq_eq_false_iff_ne, ne_eq]
      rcases List.mem_cons.mp hb with rfl | hbt
      · omega
      · have := hl.1 b hbt; omega

private lemma countPairs_takeWhile_eq (ys zs : List ℕ)
    (hys : ys.Pairwise (· < ·)) (hzs : zs.Pairwise (· < ·))
    (m rem : ℕ) (hrem : rem ≤ m) :
    countPairs rem (ys.takeWhile (· ≤ m)) ((zs.takeWhile (· ≤ m)).reverse) =
      countPairs rem ys zs := by
  have hrev : ∀ a, ((zs.takeWhile (· ≤ m)).reverse).countP (fun b => a + b == rem) =
      zs.countP (fun b => a + b == rem) := by
    intro a
    rw [List.countP_reverse]
    exact countP_takeWhile_eq zs hzs m a rem hrem
  unfold countPairs
  have h1 : ((ys.takeWhile (· ≤ m)).map
      (fun a => ((zs.takeWhile (· ≤ m)).reverse).countP (fun b => a + b == rem))).sum =
      ((ys.takeWhile (· ≤ m)).map (fun a => zs.countP (fun b => a + b == rem))).sum := by
    congr 1; apply List.map_congr_left; intro a _; exact hrev a
  rw [h1]
  clear h1 hrev
  induction ys with
  | nil => rfl
  | cons h t ih =>
    rw [List.pairwise_cons] at hys
    by_cases hh : h ≤ m
    · rw [List.takeWhile_cons_of_pos (by simpa using hh), List.map_cons, List.sum_cons,
        List.map_cons, List.sum_cons, ih hys.2]
    · rw [List.takeWhile_cons_of_neg (by simpa using hh), List.map_nil, List.sum_nil]
      symm
      have hall0 : ∀ a ∈ h :: t, zs.countP (fun b => a + b == rem) = 0 := by
        intro a ha
        apply countP_eq_zero_of_all_ne
        intro b _
        simp only [beq_eq_false_iff_ne, ne_eq]
        rcases List.mem_cons.mp ha with rfl | hat
        · omega
        · have := hys.1 a hat; omega
      have hlist : ∀ l : List ℕ, (∀ a ∈ l, zs.countP (fun b => a + b == rem) = 0) →
          (l.map (fun a => zs.countP (fun b => a + b == rem))).sum = 0 := by
        intro l hl
        induction l with
        | nil => rfl
        | cons x xs ihx => simp [hl x List.mem_cons_self, ihx (fun u hu => hl u (List.mem_cons_of_mem x hu))]
      exact hlist (h :: t) hall0

private lemma list_countP_eq_finset_sum (l : List ℕ) (p : ℕ → Prop) [DecidablePred p] :
    l.countP (fun x => decide (p x)) = (l.map (fun x => if p x then 1 else 0)).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons, ih]
    by_cases h : p a <;> simp [h] <;> omega

private lemma sum_range_map (n : ℕ) (g : ℕ → ℕ) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

private def countZW (rem : ℕ) : ℕ :=
  let s := sqAll.takeWhile (· ≤ rem)
  let total := twoPtr rem s s.reverse
  let diag := if rem % 2 == 0 && isSqB (rem / 2) then 1 else 0
  (total + diag) / 2

private lemma card_filter_le_eq (S : Finset (ℕ × ℕ)) (hswap : ∀ p ∈ S, p.swap ∈ S) :
    2 * (S.filter (fun p => p.1 ≤ p.2)).card = S.card + (S.filter (fun p => p.1 = p.2)).card := by
  set Sle := S.filter (fun p => p.1 ≤ p.2)
  set Sge := S.filter (fun p => p.2 ≤ p.1)
  set Seq := S.filter (fun p => p.1 = p.2)
  have hunion : Sle ∪ Sge = S := by
    ext p; simp only [Sle, Sge, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; rcases le_total p.1 p.2 with hle | hge
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, hge⟩
  have hinter : Sle ∩ Sge = Seq := by
    ext p; simp only [Sle, Sge, Seq, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h, h1⟩, ⟨_, h2⟩⟩; exact ⟨h, le_antisymm h1 h2⟩
    · rintro ⟨h, heq⟩; exact ⟨⟨h, heq.le⟩, ⟨h, heq.ge⟩⟩
  have hcard_rel : Sle.card + Sge.card = S.card + Seq.card := by
    rw [← hunion, ← hinter]
    exact (Finset.card_union_add_card_inter Sle Sge).symm
  have hsymm : Sle.card = Sge.card := by
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro p hp
      simp only [Sle, Sge, Finset.mem_filter, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨hswap p hp.1, hp.2⟩
    · intro p1 _ p2 _ h; exact Prod.swap_injective h
    · intro p hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      simp only [Sle, Sge, Finset.mem_filter, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨hswap p hp.1, hp.2⟩
  omega

set_option maxRecDepth 4000 in
private lemma countZW_eq_card (rem : ℕ) (hrem : rem ≤ 14250) :
    countZW rem =
      ((Finset.range 120 ×ˢ Finset.range 120).filter
        (fun p => p.1 ^ 2 + p.2 ^ 2 = rem ∧ p.1 ≤ p.2)).card := by
  set S : Finset (ℕ × ℕ) :=
    (Finset.range 120 ×ˢ Finset.range 120).filter (fun p => p.1 ^ 2 + p.2 ^ 2 = rem)
  set Sle : Finset (ℕ × ℕ) := S.filter (fun p => p.1 ≤ p.2)
  set Seq : Finset (ℕ × ℕ) := S.filter (fun p => p.1 = p.2)
  have hSle_eq : Sle = (Finset.range 120 ×ˢ Finset.range 120).filter
      (fun p => p.1 ^ 2 + p.2 ^ 2 = rem ∧ p.1 ≤ p.2) := by
    ext p; simp [Sle, S, and_assoc]
  rw [← hSle_eq]
  have hcard_rel : 2 * Sle.card = S.card + Seq.card := by
    apply card_filter_le_eq S
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by omega⟩
  have hS_eq : twoPtr rem (sqAll.takeWhile (· ≤ rem)) ((sqAll.takeWhile (· ≤ rem)).reverse) = S.card := by
    have hsq : sqAll.Pairwise (· < ·) := sqAll_eq ▸ list_map_range_pairwise sq_strictMono 120
    rw [twoPtr_eq_countPairs _ _ _ (takeWhile_le_pairwise hsq rem)
      (List.pairwise_reverse.mpr (takeWhile_le_pairwise hsq rem))]
    rw [countPairs_takeWhile_eq sqAll sqAll hsq hsq rem rem le_rfl]
    dsimp only [S]
    rw [Finset.card_filter, Finset.sum_product]
    unfold countPairs
    rw [sqAll_eq]
    simp only [List.map_map, Function.comp_def]
    rw [sum_range_map]
    apply Finset.sum_congr rfl
    intro z _
    rw [List.countP_map]
    have hc : (List.range 120).countP ((fun b => z * z + b == rem) ∘ fun k => k * k) =
        ((List.range 120).map (fun w => if z * z + w * w = rem then 1 else 0)).sum := by
      have h1 := list_countP_eq_finset_sum (List.range 120) (fun w => z * z + w * w = rem)
      convert h1 using 2
      funext w
      rfl
    rw [hc, sum_range_map]
    apply Finset.sum_congr rfl
    intro w _
    have hiff : (z * z + w * w = rem) ↔ (z ^ 2 + w ^ 2 = rem) := by
      rw [pow_two, pow_two]
    exact if_congr hiff rfl rfl
  have hSeq_eq : (if rem % 2 == 0 && isSqB (rem / 2) then 1 else 0) = Seq.card := by
    by_cases h : rem % 2 = 0 ∧ IsSquare (rem / 2)
    · have hb : (rem % 2 == 0 && isSqB (rem / 2)) = true := by
        simp [h.1, (isSqB_iff _).mpr h.2]
      rw [if_pos hb]
      obtain ⟨k, hk⟩ := h.2
      have hkle : k * k ≤ 7125 := by omega
      have hk120 : k < 120 := by nlinarith
      have hset : Seq = {(k, k)} := by
        ext ⟨z, w⟩
        simp only [Seq, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨_, heq⟩, rfl⟩
          have hz2 : z * z = k * k := by
            rw [pow_two] at heq
            omega
          have hzk : z = k := by nlinarith
          exact ⟨hzk, hzk⟩
        · rintro ⟨rfl, rfl⟩
          refine ⟨⟨⟨hk120, hk120⟩, ?_⟩, rfl⟩
          rw [pow_two]
          omega
      rw [hset, Finset.card_singleton]
    · have hb : (rem % 2 == 0 && isSqB (rem / 2)) = false := by
        cases hc : (rem % 2 == 0 && isSqB (rem / 2))
        · rfl
        · exfalso
          simp only [Bool.and_eq_true, beq_iff_eq, isSqB_iff] at hc
          exact h hc
      rw [if_neg (by simp [hb])]
      symm
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro ⟨z, w⟩ hmem
      simp only [Seq, S, Finset.mem_filter] at hmem
      obtain ⟨⟨_, heq⟩, hzw⟩ := hmem
      subst hzw
      apply h
      rw [pow_two] at heq
      exact ⟨by omega, ⟨z, by omega⟩⟩
  dsimp only [countZW]
  rw [hS_eq, hSeq_eq]
  omega

private def xySums : List ℕ := [0, 36, 576, 2916, 9216, 1, 2, 5, 26, 50, 145, 226, 485, 677, 1226, 1601, 2602, 3250, 4901, 5930, 8465, 10001, 13690, 16, 32, 80, 416, 800, 2320, 3616, 7760, 10832, 81, 90, 162, 405, 981, 2106, 4050, 7137, 11745, 256, 260, 356, 512, 1280, 2020, 4612, 6656, 12800, 625, 626, 641, 661, 746, 821, 1066, 1250, 1781, 2146, 3125, 3761, 5386, 6401, 8906, 10426, 14081, 1296, 1440, 2592, 6480, 2401, 2410, 2426, 2501, 2570, 2801, 2977, 3490, 3845, 4802, 5426, 7025, 8026, 10501, 12005, 4096, 4160, 4292, 4996, 5696, 8192, 10180, 6561, 6597, 6786, 7290, 8325, 10161, 13122, 10000, 10016, 10256, 10576, 11936, 13136]

private lemma xySums_eq :
    xySums =
      ((((List.range 11).map (fun a => a * a)).flatMap (fun x =>
        (List.range 120).map (fun y => (x, y)))).filter
        (fun p : ℕ × ℕ => p.1 * p.1 + p.2 * p.2 ≤ 14250 && isSqB (p.1 + 24 * p.2))).map
        (fun p : ℕ × ℕ => p.1 * p.1 + p.2 * p.2) := by
  decide +kernel

private def countWaysB (m : ℕ) : ℕ :=
  (xySums.map (fun s => if s ≤ m then countZW (m - s) else 0)).sum

private lemma list_map_filter_sum {α : Type*} (l : List α) (p : α → Bool) (f : α → ℕ) :
    ((l.filter p).map f).sum = (l.map (fun x => if p x then f x else 0)).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases h : p a <;> simp [ih]

private lemma list_flatMap_map_sum {α β : Type*} (l : List α) (g : α → List β) (f : β → ℕ) :
    ((l.flatMap g).map f).sum = (l.map (fun a => ((g a).map f).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma r_eq_countWaysB (m : ℕ) (hm : m ≤ 14250) : r m = countWaysB m := by
  unfold r
  set F : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    ((Finset.range 11 ×ˢ Finset.range 120) ×ˢ (Finset.range 120 ×ˢ Finset.range 120)).filter
      (fun u => (u.1.1 * u.1.1) ^ 2 + u.1.2 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2 = m ∧
        u.2.1 ≤ u.2.2 ∧ IsSquare (u.1.1 * u.1.1 + 24 * u.1.2))
  have hbij : Set.ncard {t : ℕ × ℕ × ℕ × ℕ | t.1 ^ 2 + t.2.1 ^ 2 + t.2.2.1 ^ 2 + t.2.2.2 ^ 2 = m ∧
      t.2.2.1 ≤ t.2.2.2 ∧ IsSquare t.1 ∧ IsSquare (t.1 + 24 * t.2.1)} = F.card := by
    have hset : {t : ℕ × ℕ × ℕ × ℕ | t.1 ^ 2 + t.2.1 ^ 2 + t.2.2.1 ^ 2 + t.2.2.2 ^ 2 = m ∧
        t.2.2.1 ≤ t.2.2.2 ∧ IsSquare t.1 ∧ IsSquare (t.1 + 24 * t.2.1)} =
        (F.image (fun u => (u.1.1 * u.1.1, u.1.2, u.2.1, u.2.2)) : Set (ℕ × ℕ × ℕ × ℕ)) := by
      ext ⟨x, y, z, w⟩
      simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_image, F, Finset.mem_filter,
        Finset.mem_product, Finset.mem_range, Prod.mk.injEq]
      constructor
      · rintro ⟨heq, hzw, ⟨a, rfl⟩, hsq2⟩
        have ha : a < 11 := by
          have : (a * a) ^ 2 ≤ 14250 := by omega
          have : a * a < 120 := by nlinarith
          nlinarith
        have hy : y < 120 := by nlinarith
        have hz : z < 120 := by nlinarith
        have hw : w < 120 := by nlinarith
        exact ⟨((a, y), (z, w)), ⟨⟨⟨ha, hy⟩, ⟨hz, hw⟩⟩, heq, hzw, hsq2⟩, rfl, rfl, rfl, rfl⟩
      · rintro ⟨⟨⟨a, y'⟩, ⟨z', w'⟩⟩, ⟨_, heq, hzw, hsq2⟩, rfl, rfl, rfl, rfl⟩
        exact ⟨heq, hzw, ⟨a, rfl⟩, hsq2⟩
    rw [hset, Set.ncard_coe_finset]
    apply Finset.card_image_of_injective
    intro ⟨⟨a1, y1⟩, ⟨z1, w1⟩⟩ ⟨⟨a2, y2⟩, ⟨z2, w2⟩⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨ha, rfl, rfl, rfl⟩ := h
    have haeq : a1 = a2 := by nlinarith
    subst haeq
    rfl
  rw [hbij]
  dsimp only [F]
  rw [Finset.card_filter]
  rw [Finset.sum_product, Finset.sum_product]
  dsimp only [countWaysB]
  rw [xySums_eq, List.map_map, list_map_filter_sum, list_flatMap_map_sum, List.map_map]
  simp only [Function.comp_def]
  rw [sum_range_map]
  symm
  apply Finset.sum_congr rfl
  intro a _
  rw [List.map_map]
  simp only [Function.comp_def]
  rw [sum_range_map]
  apply Finset.sum_congr rfl
  intro y _
  set s := (a * a) * (a * a) + y * y
  have hs_eq : (a * a) ^ 2 + y ^ 2 = s := by dsimp [s]; ring
  by_cases hcond : s ≤ m ∧ IsSquare (a * a + 24 * y)
  · have hb : (s ≤ 14250 && isSqB (a * a + 24 * y)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, isSqB_iff]
      exact ⟨by omega, hcond.2⟩
    rw [if_pos hb, if_pos hcond.1]
    rw [countZW_eq_card (m - s) (by omega)]
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro ⟨z, w⟩ _
    have hiff : (z ^ 2 + w ^ 2 = m - s ∧ z ≤ w) ↔
        ((a * a) ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = m ∧ z ≤ w ∧ IsSquare (a * a + 24 * y)) := by
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2, hcond.2⟩
      · rintro ⟨h1, h2, _⟩; exact ⟨by omega, h2⟩
    exact if_congr hiff rfl rfl
  · have hzero : (if (s ≤ 14250 && isSqB (a * a + 24 * y)) = true then
        if s ≤ m then countZW (m - s) else 0 else 0) = 0 := by
      split_ifs with h1 h2
      · exfalso
        simp only [Bool.and_eq_true, decide_eq_true_eq, isSqB_iff] at h1
        exact hcond ⟨h2, h1.2⟩
      · rfl
      · rfl
    rw [hzero]
    symm
    apply Finset.sum_eq_zero
    intro ⟨z, w⟩ _
    rw [if_neg]
    intro h
    exact hcond ⟨by omega, h.2.2⟩

private def witnessM : List ℕ := [0, 0, 1, 2, 10, 18, 34, 41, 52, 66, 100, 90, 130, 261, 306, 226, 370, 426, 405, 612, 585, 661, 626, 770, 666, 756, 706, 810, 981, 882, 1026, 1266, 1170, 1330, 1530, 1476, 1426, 1881, 1701, 2650, 2410, 2506, 1666, 1386, 2226, 3861, 2626, 3366, 3006, 2106, 2610, 3346, 3186, 3226, 4410, 3786, 3850, 2826, 3762, 4026, 4500, 4581, 5046, 7930, 4851, 5346, 5746, 6006, 4266, 3906, 7090, 5526, 4626, 7686, 6570, 8820, 9426, 6426, 7426, 9330, 8026, 7026, 8226, 7546, 6786, 10986, 7986, 10170, 12546, 7866, 11106, 10066, 9226, 10450, 10906, 10926, 14250, 12906, 10386, 12276, 13266]

private def checkOne (n : ℕ) : Bool :=
  let m := witnessM.getD n 0
  m ≤ 14250 && countWaysB m == n

private def checkRange (lo len : ℕ) : Bool :=
  (List.range len).all (fun i => checkOne (lo + i))

private lemma checkChunk0 : checkRange 1 10 = true := by decide +kernel
private lemma checkChunk1 : checkRange 11 10 = true := by decide +kernel
private lemma checkChunk2 : checkRange 21 10 = true := by decide +kernel
private lemma checkChunk3 : checkRange 31 10 = true := by decide +kernel
private lemma checkChunk4 : checkRange 41 10 = true := by decide +kernel
private lemma checkChunk5 : checkRange 51 10 = true := by decide +kernel
private lemma checkChunk6 : checkRange 61 10 = true := by decide +kernel
private lemma checkChunk7 : checkRange 71 10 = true := by decide +kernel
private lemma checkChunk8 : checkRange 81 10 = true := by decide +kernel
private lemma checkChunk9 : checkRange 91 10 = true := by decide +kernel

private lemma checkOne_true (n : ℕ) (hn0 : 0 < n) (hn100 : n ≤ 100) : checkOne n = true := by
  if h0 : n ≤ 10 then
    have := List.all_eq_true.mp checkChunk0 (n - 1) (List.mem_range.mpr (by omega))
    rwa [show 1 + (n - 1) = n by omega] at this
  else if h1 : n ≤ 20 then
    have := List.all_eq_true.mp checkChunk1 (n - 11) (List.mem_range.mpr (by omega))
    rwa [show 11 + (n - 11) = n by omega] at this
  else if h2 : n ≤ 30 then
    have := List.all_eq_true.mp checkChunk2 (n - 21) (List.mem_range.mpr (by omega))
    rwa [show 21 + (n - 21) = n by omega] at this
  else if h3 : n ≤ 40 then
    have := List.all_eq_true.mp checkChunk3 (n - 31) (List.mem_range.mpr (by omega))
    rwa [show 31 + (n - 31) = n by omega] at this
  else if h4 : n ≤ 50 then
    have := List.all_eq_true.mp checkChunk4 (n - 41) (List.mem_range.mpr (by omega))
    rwa [show 41 + (n - 41) = n by omega] at this
  else if h5 : n ≤ 60 then
    have := List.all_eq_true.mp checkChunk5 (n - 51) (List.mem_range.mpr (by omega))
    rwa [show 51 + (n - 51) = n by omega] at this
  else if h6 : n ≤ 70 then
    have := List.all_eq_true.mp checkChunk6 (n - 61) (List.mem_range.mpr (by omega))
    rwa [show 61 + (n - 61) = n by omega] at this
  else if h7 : n ≤ 80 then
    have := List.all_eq_true.mp checkChunk7 (n - 71) (List.mem_range.mpr (by omega))
    rwa [show 71 + (n - 71) = n by omega] at this
  else if h8 : n ≤ 90 then
    have := List.all_eq_true.mp checkChunk8 (n - 81) (List.mem_range.mpr (by omega))
    rwa [show 81 + (n - 81) = n by omega] at this
  else
    have := List.all_eq_true.mp checkChunk9 (n - 91) (List.mem_range.mpr (by omega))
    rwa [show 91 + (n - 91) = n by omega] at this

theorem h1 : OMA.R_oeis_a282226_R1.H1 := by
  intro n hn100 hn0
  have hck := checkOne_true n hn0 hn100
  unfold checkOne at hck
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hck
  obtain ⟨hmle, hcnt⟩ := hck
  refine ⟨witnessM.getD n 0, ?_⟩
  rw [r_eq_countWaysB _ hmle]
  exact hcnt

end OMA.P_oeis_a282226_R1_H1

theorem OMA.solution : OMA.R_oeis_a282226_R1.H1 :=
  OMA.P_oeis_a282226_R1_H1.h1
