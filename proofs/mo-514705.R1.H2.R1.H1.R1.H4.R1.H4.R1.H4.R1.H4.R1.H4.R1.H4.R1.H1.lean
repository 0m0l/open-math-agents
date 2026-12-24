import OMAReductions.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
A five-point set U containing a member S of size three, with U.erase a a member for every a in S,
forces an abundant coordinate in a union-closed family.

Method: positive integer weights on the points give every outside-trace fibre a nonnegative excess.
This is certified by a small branch-and-bound tree with integer Farkas multipliers, checked in the
kernel. Configurations are normalized by sorting incidence columns.
-/

namespace OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1

open Finset

/-- A branch-and-bound certificate. A leaf holds a scale and integer multipliers for the join
inequalities `v i + v j - v (i ||| j) ≤ 1` and the push inequalities `v i ≤ v (i ||| g)`. -/
inductive Cert where
  | leaf (D : ℕ) (J P : List (ℕ × ℕ × ℕ))
  | split (i : ℕ) (a b : Cert)

def posP : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (m, i, _) :: r, x => (bif x == i then m else 0) + posP r x

def posJ : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (m, i, j) :: r, x => (bif x == i then m else 0) + (bif x == j then m else 0) + posJ r x

def pos (J P : List (ℕ × ℕ × ℕ)) (x : ℕ) : ℕ := posJ J x + posP P x

def neg : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (m, i, j) :: r, x => (bif x == i ||| j then m else 0) + neg r x

def rhs : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _, _) :: r => m + rhs r

def mem : List ℕ → ℕ → Bool
  | [], _ => false
  | a :: r, x => a == x || mem r x

lemma mem_iff (l : List ℕ) (x : ℕ) : mem l x = true ↔ x ∈ l := by
  induction l with
  | nil => simp [mem]
  | cons a r ih => simp only [mem, Bool.or_eq_true, beq_iff_eq, ih, List.mem_cons, @eq_comm ℕ a x]

def wt : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: r, x => (x % 2) * a + wt r (x / 2)

/-- Total loss and total gain of the residual coefficients over the indices below `n`. -/
def loss (Z O : List ℕ) (p q : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => loss Z O p q n +
      (bif mem O n then q n else bif mem Z n then 0 else q n - p n)

def gain (O : List ℕ) (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => gain O p n + (bif mem O n then p n else 0)

def inJ (N : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (_, i, j) :: r => Nat.blt i N && Nat.blt j N && Nat.blt (i ||| j) N && inJ N r

def inG (G : List ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (_, _, g) :: r => mem G g && inG G r

def Cert.ok (N : ℕ) (G ws : List ℕ) (al be : ℕ) : Cert → List ℕ → List ℕ → Bool
  | .leaf D J P, Z, O =>
      inJ N J && inJ N P && inG G P &&
      Nat.blt (loss Z O (fun x => D * (al * wt ws x) + pos J P x)
          (fun x => D * be + (neg J x + neg P x)) N + rhs J)
        (D + gain O (fun x => D * (al * wt ws x) + pos J P x) N)
  | .split i a b, Z, O => a.ok N G ws al be (i :: Z) O && b.ok N G ws al be Z (i :: O)

lemma sum_ind (N i : ℕ) (hi : i < N) (m : ℕ) (v : ℕ → ℤ) :
    ∑ x ∈ range N, ((bif x == i then m else 0 : ℕ) : ℤ) * v x = m * v i := by
  rw [sum_eq_single i]
  · simp
  · intro b _ hb
    have h : (b == i) = false := beq_eq_false_iff_ne.mpr hb
    simp [h]
  · intro h
    exact absurd (mem_range.mpr hi) h

lemma sum_push (N : ℕ) (G : List ℕ) (v : ℕ → ℤ)
    (push : ∀ g ∈ G, ∀ i, v i ≤ v (i ||| g)) :
    ∀ P : List (ℕ × ℕ × ℕ), inJ N P = true → inG G P = true →
      ∑ x ∈ range N, ((posP P x : ℤ) - neg P x) * v x ≤ 0
  | [], _, _ => by simp [posP, neg]
  | (m, i, g) :: r, h, h' => by
      simp only [inJ, inG, Bool.and_eq_true, Nat.blt_eq, mem_iff] at h h'
      have ih := sum_push N G v push r h.2 h'.2
      have e : ∑ x ∈ range N, ((posP ((m, i, g) :: r) x : ℤ) - neg ((m, i, g) :: r) x) * v x =
          ∑ x ∈ range N, ((bif x == i then m else 0 : ℕ) : ℤ) * v x -
          ∑ x ∈ range N, ((bif x == i ||| g then m else 0 : ℕ) : ℤ) * v x +
          ∑ x ∈ range N, ((posP r x : ℤ) - neg r x) * v x := by
        rw [← sum_sub_distrib, ← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        simp only [pos, posP, posJ, neg, Nat.cast_add]
        ring
      rw [e, sum_ind N i h.1.1.1, sum_ind N _ h.1.2]
      have := mul_le_mul_of_nonneg_left (push g h'.1 i) (Int.natCast_nonneg m)
      linarith

lemma sum_rows (N : ℕ) (G : List ℕ) (v : ℕ → ℤ)
    (join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (push : ∀ g ∈ G, ∀ i, v i ≤ v (i ||| g)) (P : List (ℕ × ℕ × ℕ))
    (hP : inJ N P = true) (hG : inG G P = true) :
    ∀ J : List (ℕ × ℕ × ℕ), inJ N J = true →
      ∑ x ∈ range N, ((pos J P x : ℤ) - (neg J x + neg P x : ℕ)) * v x ≤ rhs J
  | [], _ => by simpa [pos, posJ, neg, rhs] using sum_push N G v push P hP hG
  | (m, i, j) :: r, h => by
      simp only [inJ, Bool.and_eq_true, Nat.blt_eq] at h
      have ih := sum_rows N G v join push P hP hG r h.2
      have e : ∑ x ∈ range N,
            ((pos ((m, i, j) :: r) P x : ℤ) - (neg ((m, i, j) :: r) x + neg P x : ℕ)) * v x =
          ∑ x ∈ range N, ((bif x == i then m else 0 : ℕ) : ℤ) * v x +
          ∑ x ∈ range N, ((bif x == j then m else 0 : ℕ) : ℤ) * v x -
          ∑ x ∈ range N, ((bif x == i ||| j then m else 0 : ℕ) : ℤ) * v x +
          ∑ x ∈ range N, ((pos r P x : ℤ) - (neg r x + neg P x : ℕ)) * v x := by
        rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        simp only [pos, posP, posJ, neg, Nat.cast_add]
        ring
      rw [e, sum_ind N i h.1.1.1, sum_ind N j h.1.1.2, sum_ind N _ h.1.2]
      have := mul_le_mul_of_nonneg_left (join i j) (Int.natCast_nonneg m)
      simp only [rhs]
      push_cast at ih ⊢
      linarith

lemma sum_low (Z O : List ℕ) (p q : ℕ → ℕ) (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (hZ : ∀ i ∈ Z, v i = 0) (hO : ∀ i ∈ O, v i = 1) :
    ∀ n : ℕ, (gain O p n : ℤ) - loss Z O p q n ≤ ∑ x ∈ range n, ((p x : ℤ) - q x) * v x
  | 0 => by simp [gain, loss]
  | n + 1 => by
      have ih := sum_low Z O p q v bit hZ hO n
      rw [sum_range_succ]
      simp only [gain, loss, Nat.cast_add]
      cases h1 : mem O n
      · cases h2 : mem Z n
        · simp only [cond_false]
          rcases bit n with h | h <;> rw [h] <;> push_cast <;> omega
        · rw [hZ n ((mem_iff Z n).mp h2)]
          simp
          linarith
      · rw [hO n ((mem_iff O n).mp h1)]
        simp only [cond_true]
        linarith

lemma Cert.sound (N : ℕ) (G ws : List ℕ) (al be : ℕ) (v : ℕ → ℤ)
    (bit : ∀ i, v i = 0 ∨ v i = 1) (join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (push : ∀ g ∈ G, ∀ i, v i ≤ v (i ||| g)) :
    ∀ (c : Cert) (Z O : List ℕ), c.ok N G ws al be Z O = true →
      (∀ i ∈ Z, v i = 0) → (∀ i ∈ O, v i = 1) →
      0 ≤ ∑ x ∈ range N, ((al : ℤ) * wt ws x - be) * v x
  | .leaf D J P, Z, O, h, hZ, hO => by
      simp only [Cert.ok, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      have a := sum_low Z O (fun x => D * (al * wt ws x) + pos J P x)
          (fun x => D * be + (neg J x + neg P x)) v bit hZ hO N
      have b := sum_rows N G v join push P h2 h3 J h1
      have e : ∑ x ∈ range N, (((D * (al * wt ws x) + pos J P x : ℕ) : ℤ) -
            ((D * be + (neg J x + neg P x) : ℕ) : ℤ)) * v x =
          D * ∑ x ∈ range N, ((al : ℤ) * wt ws x - be) * v x +
          ∑ x ∈ range N, ((pos J P x : ℤ) - (neg J x + neg P x : ℕ)) * v x := by
        rw [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        push_cast
        ring
      rw [e] at a
      have h4' := (Nat.cast_lt (α := ℤ)).mpr h4
      push_cast at h4'
      by_contra! hneg
      have : (D : ℤ) * ∑ x ∈ range N, ((al : ℤ) * wt ws x - be) * v x ≤ D * (-1) :=
        mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg D)
      push_cast at a b
      linarith
  | .split i c d, Z, O, h, hZ, hO => by
      simp only [Cert.ok, Bool.and_eq_true] at h
      rcases bit i with hi | hi
      · exact Cert.sound N G ws al be v bit join push c _ _ h.1
          (by simpa using ⟨hi, hZ⟩) hO
      · exact Cert.sound N G ws al be v bit join push d _ _ h.2 hZ
          (by simpa using ⟨hi, hO⟩)

def dec (K x : ℕ) : Finset (Fin K) := univ.filter (fun a => x.testBit a.val)

lemma mem_dec {K x : ℕ} (a : Fin K) : a ∈ dec K x ↔ x.testBit a.val = true := by simp [dec]

lemma dec_or (K i j : ℕ) : dec K (i ||| j) = dec K i ∪ dec K j := by
  ext a
  simp [mem_dec]

lemma dec_inj {K x y : ℕ} (hx : x < 2 ^ K) (hy : y < 2 ^ K) (h : dec K x = dec K y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < K
  · have := Finset.ext_iff.mp h ⟨i, hi⟩
    simp only [mem_dec] at this
    exact Bool.eq_iff_iff.mpr this
  · have hK : 2 ^ K ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx hK), Nat.testBit_lt_two_pow (lt_of_lt_of_le hy hK)]

lemma dec_image (K : ℕ) : (range (2 ^ K)).image (dec K) = univ := by
  apply eq_univ_of_card
  rw [card_image_of_injOn, card_range]
  · simp
  · intro x hx y hy h
    exact dec_inj (by simpa using hx) (by simpa using hy) h

lemma sum_dec (K : ℕ) (D : Finset (Finset (Fin K))) (s : Finset (Fin K) → ℤ) :
    ∑ U ∈ D, s U = ∑ x ∈ range (2 ^ K), s (dec K x) * (if dec K x ∈ D then (1 : ℤ) else 0) := by
  have h : ∑ U ∈ D, s U = ∑ U : Finset (Fin K), s U * (if U ∈ D then (1 : ℤ) else 0) := by
    simp [mul_ite]
  rw [h, ← dec_image K, sum_image]
  intro x hx y hy h
  exact dec_inj (by simpa using hx) (by simpa using hy) h

def pull {m c : ℕ} (e : Fin c ↪ Fin m) (X : Finset (Fin m)) : Finset (Fin c) :=
  univ.filter (fun i => e i ∈ X)

lemma mem_pull {m c : ℕ} (e : Fin c ↪ Fin m) (X : Finset (Fin m)) (i : Fin c) :
    i ∈ pull e X ↔ e i ∈ X := by simp [pull]

lemma score_sum {m c : ℕ} (F : Finset (Finset (Fin m))) (e : Fin c ↪ Fin m)
    (w : Fin c → ℤ) :
    ∑ X ∈ F, ∑ i, w i * (if e i ∈ X then (1 : ℤ) else -1) =
      ∑ i, w i * (2 * ((F.filter (e i ∈ ·)).card : ℤ) - F.card) := by
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum]
  congr 1
  have h : ∀ X ∈ F, (if e i ∈ X then (1 : ℤ) else -1) =
      2 * (if e i ∈ X then (1 : ℤ) else 0) - 1 := by
    intro X _
    split_ifs <;> norm_num
  rw [sum_congr rfl h, sum_sub_distrib, ← mul_sum, sum_boole]
  simp

lemma local_criterion {m c : ℕ} (F : Finset (Finset (Fin m))) (e : Fin c ↪ Fin m)
    (w : Fin c → ℤ) (hw0 : ∀ i, 0 ≤ w i) (hwp : 0 < ∑ i, w i)
    (huc : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F)
    (loc : ∀ D : Finset (Finset (Fin c)), (∀ U ∈ D, ∀ V ∈ D, U ∪ V ∈ D) →
      (∀ H : Finset (Fin c), H.map e ∈ F → ∀ U ∈ D, U ∪ H ∈ D) →
      0 ≤ ∑ U ∈ D, ∑ i, w i * (if i ∈ U then (1 : ℤ) else -1)) :
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card := by
  classical
  obtain ⟨B, hB⟩ : ∃ B : Finset (Fin m), B = univ.map e := ⟨_, rfl⟩
  have pos : 0 ≤ ∑ X ∈ F, ∑ i, w i * (if e i ∈ X then (1 : ℤ) else -1) := by
    have maps : ∀ X ∈ F, X \ B ∈ F.image (· \ B) := fun X hX => mem_image_of_mem _ hX
    rw [← sum_fiberwise_of_maps_to maps]
    apply sum_nonneg
    intro K _
    have inj : ∀ X ∈ F.filter (fun X => X \ B = K), ∀ Y ∈ F.filter (fun X => X \ B = K),
        pull e X = pull e Y → X = Y := by
      intro X hX Y hY h
      have hx := (mem_filter.mp hX).2
      have hy := (mem_filter.mp hY).2
      ext a
      by_cases ha : a ∈ B
      · rw [hB] at ha
        obtain ⟨i, _, rfl⟩ := mem_map.mp ha
        rw [← mem_pull, ← mem_pull, h]
      · have h1 : a ∈ X \ B ↔ a ∈ Y \ B := by rw [hx, hy]
        simpa [ha] using h1
    have key := loc ((F.filter (fun X => X \ B = K)).image (pull e)) (by
      intro U hU V hV
      obtain ⟨X, hX, rfl⟩ := mem_image.mp hU
      obtain ⟨Y, hY, rfl⟩ := mem_image.mp hV
      obtain ⟨hXF, hXK⟩ := mem_filter.mp hX
      obtain ⟨hYF, hYK⟩ := mem_filter.mp hY
      refine mem_image.mpr ⟨X ∪ Y, mem_filter.mpr ⟨huc X hXF Y hYF, ?_⟩, ?_⟩
      · rw [union_sdiff_distrib, hXK, hYK, union_self]
      · ext i
        simp [mem_pull]) (by
      intro H hH U hU
      obtain ⟨X, hX, rfl⟩ := mem_image.mp hU
      obtain ⟨hXF, hXK⟩ := mem_filter.mp hX
      have hz : H.map e \ B = ∅ := by
        rw [hB]
        exact sdiff_eq_empty_iff_subset.mpr (map_subset_map.mpr (subset_univ _))
      refine mem_image.mpr ⟨X ∪ H.map e, mem_filter.mpr ⟨huc X hXF _ hH, ?_⟩, ?_⟩
      · rw [union_sdiff_distrib, hXK, hz, union_empty]
      · ext i
        simp [mem_pull])
    rw [sum_image inj] at key
    simpa only [mem_pull] using key
  by_contra! h
  rw [score_sum] at pos
  have up : ∑ i, w i * (2 * ((F.filter (e i ∈ ·)).card : ℤ) - F.card) ≤ ∑ i, w i * (-1) := by
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hw0 i)
    have := h (e i)
    omega
  rw [← sum_mul] at up
  linarith


def wf (ws : List ℕ) (i : ℕ) : ℕ := ws.getD i 0

structure Conf where
  G : List ℕ
  ws : List ℕ
  al : ℕ
  be : ℕ
  c : Cert

/-- The full check of one configuration on `K` points. -/
def Conf.ok (K : ℕ) (t : Conf) : Bool :=
  t.c.ok (2 ^ K) t.G t.ws t.al t.be [] [] &&
  (decide (0 < t.al) && decide (2 * t.be = t.al * ∑ i : Fin K, wf t.ws i) &&
    decide (0 < ∑ i : Fin K, wf t.ws i) &&
    (List.range (2 ^ K)).all fun x =>
      Nat.beq (wt t.ws x) (∑ i : Fin K, bif x.testBit i.val then wf t.ws i else 0))

lemma Conf.sound {m K : ℕ} (t : Conf) (ht : t.ok K = true) (F : Finset (Finset (Fin m)))
    (e : Fin K ↪ Fin m) (huc : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F)
    (hG : ∀ g ∈ t.G, (dec K g).map e ∈ F) :
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card := by
  classical
  simp only [Conf.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at ht
  obtain ⟨hc, ⟨⟨hal, hbe⟩, hwp⟩, hw⟩ := ht
  apply local_criterion F e (fun i => (wf t.ws i : ℤ)) (fun i => Int.natCast_nonneg _)
    (by exact_mod_cast hwp) huc
  intro D closed gens
  let v (i : ℕ) : ℤ := if dec K i ∈ D then 1 else 0
  have bit (i) : v i = 0 ∨ v i = 1 := by dsimp [v]; split <;> simp
  have join (i j) : v i + v j - v (i ||| j) ≤ 1 := by
    dsimp only [v]
    rw [dec_or]
    by_cases a : dec K i ∈ D <;> by_cases b : dec K j ∈ D
    · simp [a, b, closed _ a _ b]
    all_goals simp only [a, b, if_true, if_false]; split_ifs <;> omega
  have push : ∀ g ∈ t.G, ∀ i, v i ≤ v (i ||| g) := by
    intro g hg i
    dsimp only [v]
    rw [dec_or]
    by_cases a : dec K i ∈ D
    · simp [a, gens _ (hG g hg) _ a]
    · simp only [a, if_false]; split_ifs <;> omega
  have key := Cert.sound (2 ^ K) t.G t.ws t.al t.be v bit join push t.c [] [] hc (by simp) (by simp)
  rw [sum_dec]
  have e1 : ∀ x ∈ range (2 ^ K), (t.al : ℤ) * ((∑ i : Fin K, (wf t.ws i : ℤ) *
        (if i ∈ dec K x then (1 : ℤ) else -1)) * (if dec K x ∈ D then (1 : ℤ) else 0)) =
      2 * (((t.al : ℤ) * wt t.ws x - t.be) * v x) := by
    intro x hx
    have h1 := Nat.eq_of_beq_eq_true (hw x (mem_range.mp hx))
    have h2 : ∑ i : Fin K, (wf t.ws i : ℤ) * (if i ∈ dec K x then (1 : ℤ) else -1) =
        2 * wt t.ws x - ∑ i : Fin K, (wf t.ws i : ℤ) := by
      rw [h1]
      push_cast
      rw [mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      by_cases hb : x.testBit i.val = true
      · have h' : i ∈ dec K x := (mem_dec i).mpr hb
        simp only [h', hb, if_true, cond_true]
        ring
      · have h' : i ∉ dec K x := fun h => hb ((mem_dec i).mp h)
        simp only [Bool.not_eq_true] at hb
        simp only [h', hb, if_false, cond_false]
        push_cast
        ring
    have h3 : (2 : ℤ) * t.be = t.al * ∑ i : Fin K, (wf t.ws i : ℤ) := by exact_mod_cast hbe
    rw [h2]
    change _ * (_ * v x) = _
    linear_combination (v x) * h3
  have e2 : (t.al : ℤ) * ∑ x ∈ range (2 ^ K), ((∑ i : Fin K, (wf t.ws i : ℤ) *
        (if i ∈ dec K x then (1 : ℤ) else -1)) * (if dec K x ∈ D then (1 : ℤ) else 0)) =
      2 * ∑ x ∈ range (2 ^ K), ((t.al : ℤ) * wt t.ws x - t.be) * v x := by
    rw [mul_sum, mul_sum]
    exact sum_congr rfl e1
  have h5 : 0 ≤ (t.al : ℤ) * ∑ x ∈ range (2 ^ K), ((∑ i : Fin K, (wf t.ws i : ℤ) *
        (if i ∈ dec K x then (1 : ℤ) else -1)) * (if dec K x ∈ D then (1 : ℤ) else 0)) := by
    rw [e2]; linarith
  exact nonneg_of_mul_nonneg_right h5 (by exact_mod_cast hal)

/-! ### Four sets with sorted incidence columns -/

def bt (x j : ℕ) : ℕ := bif x.testBit j then 1 else 0

def cnt (q : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: r => (bif Nat.beq (x &&& q) 0 then 0 else 1) + cnt q r

def leq : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: r, b :: s => Nat.beq a b && leq r s
  | _, _ => false

/-- `s` carries the generators `G` to rows of the column list `l`. -/
def carries (K : ℕ) (G l s : List ℕ) : Bool :=
  ((List.range K).all fun i => Nat.blt (s.getD i 0) K) &&
  ((List.range K).all fun y => (List.range K).any fun i => Nat.beq (s.getD i 0) y) &&
  G.all fun g => (List.range 4).any fun j => (List.range K).all fun i =>
    g.testBit i == (l.getD (s.getD i 0) 0).testBit j

def test (K : ℕ) (T : List (List ℕ × ℕ × List ℕ)) (CS : List Conf) (req : List (ℕ × ℕ))
    (l : List ℕ) : Bool :=
  (req.any fun r => Nat.blt (cnt r.1 l) r.2) ||
  T.any fun t => leq t.1 l && (match CS[t.2.1]? with
    | some c => carries K c.G l t.2.2
    | none => false)

def run (chk : List ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, a, b, c, d, acc =>
      !(Nat.beq a 0 && Nat.beq b 0 && Nat.beq c 0 && Nat.beq d 0) || chk acc
  | k + 1, lo, a, b, c, d, acc => (List.range 16).all fun x =>
      Nat.blt x lo || Nat.blt a (bt x 0) || Nat.blt b (bt x 1) || Nat.blt c (bt x 2) ||
        Nat.blt d (bt x 3) ||
        run chk k x (a - bt x 0) (b - bt x 1) (c - bt x 2) (d - bt x 3) (acc ++ [x])

def rowsum (j : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: r => bt x j + rowsum j r

lemma run_sound (chk : List ℕ → Bool) : ∀ (l : List ℕ) (lo a b c d : ℕ) (acc : List ℕ),
    run chk l.length lo a b c d acc = true → (lo :: l).Pairwise (· ≤ ·) → (∀ x ∈ l, x < 16) →
    rowsum 0 l = a → rowsum 1 l = b → rowsum 2 l = c → rowsum 3 l = d → chk (acc ++ l) = true
  | [], lo, a, b, c, d, acc, h, _, _, ha, hb, hc, hd => by
      simp only [rowsum] at ha hb hc hd
      subst ha hb hc hd
      simpa [run] using h
  | x :: l, lo, a, b, c, d, acc, h, hs, hl, ha, hb, hc, hd => by
      simp only [rowsum] at ha hb hc hd
      have h1 := List.all_eq_true.mp h x (List.mem_range.mpr (hl x (by simp)))
      have hlo : lo ≤ x := (List.pairwise_cons.mp hs).1 x (by simp)
      simp only [Bool.or_eq_true, Nat.blt_eq] at h1
      have h2 : run chk l.length x (a - bt x 0) (b - bt x 1) (c - bt x 2) (d - bt x 3)
          (acc ++ [x]) = true := by
        rcases h1 with ((((h | h) | h) | h) | h) | h
        all_goals first | exact h | (exfalso; omega)
      have := run_sound chk l x _ _ _ _ _ h2 (List.pairwise_cons.mp hs).2
        (fun y hy => hl y (by simp [hy])) (by omega) (by omega) (by omega) (by omega)
      simpa using this

lemma leq_eq : ∀ l s : List ℕ, leq l s = true → l = s
  | [], [], _ => rfl
  | a :: r, b :: s, h => by
      simp only [leq, Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1, leq_eq r s h.2]
  | [], _ :: _, h => by simp [leq] at h
  | _ :: _, [], h => by simp [leq] at h

lemma cnt_ofFn (q : ℕ) : ∀ (K : ℕ) (f : Fin K → ℕ),
    cnt q (List.ofFn f) = (univ.filter (fun i => f i &&& q ≠ 0)).card
  | 0, f => by simp [cnt]
  | K + 1, f => by
      rw [List.ofFn_succ, cnt, cnt_ofFn q K, card_filter, card_filter, Fin.sum_univ_succ]
      congr 1
      by_cases h : f 0 &&& q = 0
      · simp [h]
      · have : Nat.beq (f 0 &&& q) 0 = false := by
          rw [← Bool.not_eq_true, Nat.beq_eq]; exact h
        simp [h, this]

lemma rowsum_ofFn (j : ℕ) : ∀ (K : ℕ) (f : Fin K → ℕ),
    rowsum j (List.ofFn f) = (univ.filter (fun i => (f i).testBit j = true)).card
  | 0, f => by simp [rowsum]
  | K + 1, f => by
      rw [List.ofFn_succ, rowsum, rowsum_ofFn j K, card_filter, card_filter, Fin.sum_univ_succ]
      congr 1
      cases h : (f 0).testBit j <;> simp [bt, h]

section Four
variable {m : ℕ} (A B C D : Finset (Fin m))

def col (x : Fin m) : ℕ :=
  (if x ∈ A then 1 else 0) + (if x ∈ B then 2 else 0) + (if x ∈ C then 4 else 0) +
    (if x ∈ D then 8 else 0)

lemma col_lt (x : Fin m) : col A B C D x < 16 := by
  unfold col; split_ifs <;> omega

/-- The points lying in one of the sets selected by the mask `q`. -/
def sel (q : ℕ) : Finset (Fin m) := univ.filter (fun x => col A B C D x &&& q ≠ 0)

def row (j : ℕ) : Finset (Fin m) := univ.filter (fun x => (col A B C D x).testBit j = true)

lemma mem_row (j : ℕ) (x : Fin m) : x ∈ row A B C D j ↔ (col A B C D x).testBit j = true := by
  simp [row]

lemma row0 : row A B C D 0 = A := by
  ext x
  rw [mem_row]
  by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases c : x ∈ C <;> by_cases d : x ∈ D <;>
    simp [col, a, b, c, d, Nat.testBit]

lemma row1 : row A B C D 1 = B := by
  ext x
  rw [mem_row]
  by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases c : x ∈ C <;> by_cases d : x ∈ D <;>
    simp [col, a, b, c, d, Nat.testBit]

lemma row2 : row A B C D 2 = C := by
  ext x
  rw [mem_row]
  by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases c : x ∈ C <;> by_cases d : x ∈ D <;>
    simp [col, a, b, c, d, Nat.testBit]

lemma row3 : row A B C D 3 = D := by
  ext x
  rw [mem_row]
  by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases c : x ∈ C <;> by_cases d : x ∈ D <;>
    simp [col, a, b, c, d, Nat.testBit]

lemma four {K a b c d : ℕ} (F : Finset (Finset (Fin m))) (huc : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F)
    (hA : A ∈ F) (hB : B ∈ F) (hC : C ∈ F) (hD : D ∈ F)
    (cA : A.card = a) (cB : B.card = b) (cC : C.card = c) (cD : D.card = d)
    (hU : (A ∪ B ∪ C ∪ D).card = K) (T : List (List ℕ × ℕ × List ℕ)) (CS : List Conf)
    (req : List (ℕ × ℕ)) (hreq : ∀ r ∈ req, r.2 ≤ (sel A B C D r.1).card)
    (hCS : ∀ t ∈ CS, t.ok K = true) (hrun : run (test K T CS req) K 0 a b c d [] = true) :
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card := by
  classical
  obtain ⟨e₀, he₀⟩ : ∃ e : Fin K ↪ Fin m, univ.map e = A ∪ B ∪ C ∪ D := by
    let h : Fin K ≃ (A ∪ B ∪ C ∪ D : Finset (Fin m)) := Fintype.equivOfCardEq
      (by rw [Fintype.card_fin, Fintype.card_coe, hU])
    refine ⟨h.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
    ext v
    simp only [mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact (h i).2
    · intro hv; exact ⟨h.symm ⟨v, hv⟩, congrArg Subtype.val (h.apply_symm_apply _)⟩
  let σ := Tuple.sort (fun i => col A B C D (e₀ i))
  let e : Fin K ↪ Fin m := σ.toEmbedding.trans e₀
  have he : univ.map e = A ∪ B ∪ C ∪ D := by
    rw [← he₀]; ext v
    simp only [mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨σ i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨σ.symm i, by simp [e]⟩
  let f : Fin K → ℕ := fun i => col A B C D (e i)
  have mono : Monotone f := Tuple.monotone_sort (fun i => col A B C D (e₀ i))
  have hit (x : Fin m) (hx : col A B C D x ≠ 0) : ∃ i, e i = x := by
    have : x ∈ univ.map e := by
      rw [he]
      by_contra h
      simp only [mem_union, not_or] at h
      exact hx (by simp [col, h])
    simpa using this
  have cardq (P : ℕ → Prop) [DecidablePred P] (h0 : ¬ P 0) :
      (univ.filter (fun i => P (f i))).card = (univ.filter (fun x => P (col A B C D x))).card := by
    rw [← card_map e]
    congr 1
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx
      obtain ⟨i, rfl⟩ := hit x (fun h => h0 (h ▸ hx))
      exact ⟨i, hx, rfl⟩
  have rs (j : ℕ) : rowsum j (List.ofFn f) = (row A B C D j).card := by
    rw [rowsum_ofFn, row]
    exact cardq (fun y => y.testBit j = true) (by simp)
  have key := run_sound (test K T CS req) (List.ofFn f) 0 a b c d [] (by simpa using hrun)
    (List.pairwise_cons.mpr ⟨fun _ _ => Nat.zero_le _, List.pairwise_ofFn.mpr
      (fun i j hij => mono hij.le)⟩)
    (by intro x hx; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact col_lt A B C D _)
    (by rw [rs, row0, cA]) (by rw [rs, row1, cB]) (by rw [rs, row2, cC]) (by rw [rs, row3, cD])
  simp only [List.nil_append, test, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at key
  rcases key with ⟨r, hr, hlt⟩ | ⟨t, _, _, h2⟩
  · exfalso
    have h1 := hreq r hr
    have h3 : cnt r.1 (List.ofFn f) = (sel A B C D r.1).card := by
      rw [cnt_ofFn, sel]
      exact cardq (fun y => y &&& r.1 ≠ 0) (by simp)
    rw [Nat.blt_eq] at hlt
    omega
  · cases hq : CS[t.2.1]? with
    | none => simp [hq] at h2
    | some cf =>
      simp only [hq, carries, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
        Nat.blt_eq, Nat.beq_eq, beq_iff_eq] at h2
      obtain ⟨⟨s1, s2⟩, s3⟩ := h2
      let τ : Fin K → Fin K := fun i => ⟨t.2.2.getD i 0, s1 i i.2⟩
      have sur : Function.Surjective τ := by
        intro y
        obtain ⟨i, hi, h⟩ := s2 y y.2
        exact ⟨⟨i, hi⟩, Fin.ext h⟩
      have inj : Function.Injective τ := Finite.injective_iff_surjective.mpr sur
      apply Conf.sound cf (hCS cf (List.mem_of_getElem? hq)) F ((⟨τ, inj⟩ : Fin K ↪ Fin K).trans e) huc
      intro g hg
      obtain ⟨j, hj, hall⟩ := s3 g hg
      have hrow : (dec K g).map ((⟨τ, inj⟩ : Fin K ↪ Fin K).trans e) = row A B C D j := by
        ext x
        simp only [mem_map, mem_dec, mem_row]
        have gt (i : Fin K) : g.testBit i = (col A B C D (e (τ i))).testBit j := by
          rw [hall i i.2]
          congr 1
          rw [List.getD_eq_getElem _ _ (by simpa using s1 i i.2)]
          simp [f, τ]
        constructor
        · rintro ⟨i, hi, rfl⟩
          rw [gt] at hi
          exact hi
        · intro hx
          obtain ⟨y, rfl⟩ := hit x (fun h => by rw [h] at hx; simp at hx)
          obtain ⟨i, rfl⟩ := sur y
          exact ⟨i, by rw [gt]; exact hx, rfl⟩
      rw [hrow]
      interval_cases j
      · rw [row0]; exact hA
      · rw [row1]; exact hB
      · rw [row2]; exact hC
      · rw [row3]; exact hD

/-- Lower bounds for the selected unions from the unions themselves. -/
lemma sel_union (q : ℕ) (X : Finset (Fin m)) (h : ∀ x ∈ X, col A B C D x &&& q ≠ 0) {n : ℕ}
    (hn : n ≤ X.card) : n ≤ (sel A B C D q).card :=
  hn.trans (card_le_card fun x hx => by simpa [sel] using h x hx)

end Four
/-- Lower bound for the union selected by a mask. -/
lemma sel_ge {m : ℕ} (A B C D : Finset (Fin m)) (q n : ℕ)
    (h : n ≤ ((if q.testBit 0 then A else ∅) ∪ (if q.testBit 1 then B else ∅) ∪
      (if q.testBit 2 then C else ∅) ∪ (if q.testBit 3 then D else ∅)).card) (hq : q < 16) :
    n ≤ (sel A B C D q).card := by
  refine h.trans (card_le_card fun x hx => ?_)
  simp only [sel, mem_filter, mem_univ, true_and]
  have fact : ∀ q < 16, ∀ a b c d : Bool,
      ((q.testBit 0 && a) || (q.testBit 1 && b) || (q.testBit 2 && c) || (q.testBit 3 && d)) = true →
      ((bif a then 1 else 0) + (bif b then 2 else 0) + (bif c then 4 else 0) +
        (bif d then 8 else 0)) &&& q ≠ 0 := by decide +kernel
  have h1 := fact q hq (decide (x ∈ A)) (decide (x ∈ B)) (decide (x ∈ C)) (decide (x ∈ D)) (by
    simp only [mem_union] at hx
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rcases hx with ((hx | hx) | hx) | hx <;> split_ifs at hx with h' <;> simp_all)
  simpa [col, Bool.cond_decide] using h1

def conf0 : Conf where
  G := [7,27,29,30]
  ws := [2,2,2,1,1]
  al := 1
  be := 4
  c :=
  (.split 7 (.leaf 1 [] [(4,0,7), (2,1,7), (2,2,7), (2,4,7), (3,8,7), (2,16,7), (1,17,7),
    (2,24,7), (1,10,27), (1,12,27), (1,18,27), (1,20,27), (1,9,29), (1,16,29)]) (.leaf 1 [(1,4,9),
    (1,1,10), (1,2,12), (1,2,17), (1,4,18), (1,1,20)] [(3,8,7), (3,16,7), (2,0,27), (4,7,27),
    (2,0,29), (2,24,30)]))

lemma conf0_ok : conf0.ok 5 = true := by decide +kernel

def confs : List Conf := [conf0]

lemma confs_ok : ∀ t ∈ confs, t.ok 5 = true := by
  simp only [confs, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact conf0_ok

/-- Sorted column list, index of its configuration, and a permutation carrying one to the other. -/
def table : List (List ℕ × ℕ × List ℕ) := [
  ([7, 11, 13, 14, 14], 0, [0, 1, 2, 3, 4])]

theorem prove : OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
  classical
  intro m F U S huc hU hS cS hSU hall
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp cS
  have ha : a ∈ U := hSU (by simp)
  have hb : b ∈ U := hSU (by simp)
  have hc : c ∈ U := hSU (by simp)
  have er {x : Fin m} (hx : x ∈ U) : (U.erase x).card = 4 := by rw [card_erase_of_mem hx, hU]
  have two {x y : Fin m} (hxy : x ≠ y) : U.erase x ∪ U.erase y = U := by
    ext z
    simp only [mem_union, mem_erase]
    constructor
    · rintro (h | h) <;> exact h.2
    · intro h
      by_cases hz : z = x
      · exact Or.inr ⟨fun h' => hxy (hz.symm.trans h'), h⟩
      · exact Or.inl ⟨hz, h⟩
  have one {x : Fin m} (hx : x ∈ ({a, b, c} : Finset (Fin m))) : {a, b, c} ∪ U.erase x = U := by
    ext z
    simp only [mem_union, mem_erase]
    constructor
    · rintro (h | h)
      · exact hSU h
      · exact h.2
    · intro h
      by_cases hz : z = x
      · exact Or.inl (hz ▸ hx)
      · exact Or.inr ⟨hz, h⟩
  have all : {a, b, c} ∪ U.erase a ∪ U.erase b ∪ U.erase c = U := by
    rw [one (by simp), union_eq_left.mpr (erase_subset b U), union_eq_left.mpr (erase_subset c U)]
  apply four {a, b, c} (U.erase a) (U.erase b) (U.erase c) F huc hS (hall a (by simp))
    (hall b (by simp)) (hall c (by simp)) cS (er ha) (er hb) (er hc) (by rw [all, hU])
    table confs [(3, 5), (5, 5), (9, 5), (6, 5), (10, 5), (12, 5)] ?_ confs_ok (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨sel_ge _ _ _ _ 3 5 ?_ (by decide), sel_ge _ _ _ _ 5 5 ?_ (by decide),
    sel_ge _ _ _ _ 9 5 ?_ (by decide), sel_ge _ _ _ _ 6 5 ?_ (by decide),
    sel_ge _ _ _ _ 10 5 ?_ (by decide), sel_ge _ _ _ _ 12 5 ?_ (by decide)⟩
  · simpa [Nat.testBit] using (congrArg card (one (x := a) (by simp))).trans hU |>.ge
  · simpa [Nat.testBit] using (congrArg card (one (x := b) (by simp))).trans hU |>.ge
  · simpa [Nat.testBit] using (congrArg card (one (x := c) (by simp))).trans hU |>.ge
  · simpa [Nat.testBit] using (congrArg card (two hab)).trans hU |>.ge
  · simpa [Nat.testBit] using (congrArg card (two hac)).trans hU |>.ge
  · simpa [Nat.testBit] using (congrArg card (two hbc)).trans hU |>.ge

end OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 :=
  OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1.prove
