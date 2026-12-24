import OMAReductions.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Seven four-element members inside six points force an abundant coordinate: FC(4, 6) = 7 (Morris)
(mo-514705...H3.R1.H2).

Every 7-element collection of 4-subsets of Fin 6 falls into one of 24 S_6-orbits. Each orbit is
certified by an integer Farkas branch-and-bound tree on 64 vertices, checked in independent kernel
chunks.
-/

namespace OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2

open Finset

inductive Cert where
  | leaf (D : ℕ) (J P : List (ℕ × ℕ × ℕ))
  | split (i : ℕ) (a b : Cert)
  deriving Inhabited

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

lemma dec_top (K : ℕ) : dec K (2 ^ K - 1) = univ := by
  ext a
  simp [mem_dec, a.isLt]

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

lemma map_pull_eq {m c : ℕ} (e : Fin c ↪ Fin m) {X : Finset (Fin m)}
    (hX : X ⊆ univ.map e) : (pull e X).map e = X := by
  ext a
  simp only [mem_map, mem_pull]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro ha
    obtain ⟨i, _, rfl⟩ := mem_map.mp (hX ha)
    exact ⟨i, ha, rfl⟩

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

def listOr : List ℕ → ℕ
  | [] => 0
  | g :: r => g ||| listOr r

lemma union_listOr {m K : ℕ} (F : Finset (Finset (Fin m))) (e : Fin K ↪ Fin m)
    (D : Finset (Finset (Fin K)))
    (gens : ∀ H : Finset (Fin K), H.map e ∈ F → ∀ U ∈ D, U ∪ H ∈ D) :
    ∀ G : List ℕ, (∀ g ∈ G, (dec K g).map e ∈ F) →
      ∀ U ∈ D, U ∪ dec K (listOr G) ∈ D
  | [], _, U, hU => by simpa [listOr, dec] using hU
  | g :: r, hG, U, hU => by
      have ih := union_listOr F e D gens r (fun x hx => hG x (by simp [hx])) U hU
      have hmem := gens (dec K g) (hG g (by simp)) _ ih
      simpa only [listOr, dec_or, union_assoc, union_comm (dec K g)] using hmem

def wf (ws : List ℕ) (i : ℕ) : ℕ := ws.getD i 0

structure Conf where
  G : List ℕ
  ws : List ℕ
  al : ℕ
  be : ℕ
  c : Cert
  deriving Inhabited

def Conf.ok (K : ℕ) (t : Conf) : Bool :=
  (listOr t.G == 2 ^ K - 1) &&
  t.c.ok (2 ^ K) t.G t.ws t.al t.be [] [2 ^ K - 1] &&
  (decide (0 < t.al) && decide (2 * t.be = t.al * ∑ i : Fin K, wf t.ws i) &&
    decide (0 < ∑ i : Fin K, wf t.ws i) &&
    (List.range (2 ^ K)).all fun x =>
      Nat.beq (wt t.ws x) (∑ i : Fin K, bif x.testBit i.val then wf t.ws i else 0))

lemma Conf.sound {m K : ℕ} (t : Conf) (ht : t.ok K = true) (F : Finset (Finset (Fin m)))
    (e : Fin K ↪ Fin m) (huc : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F)
    (hG : ∀ g ∈ t.G, (dec K g).map e ∈ F) :
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card := by
  classical
  simp only [Conf.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at ht
  obtain ⟨⟨hor, hc⟩, ⟨⟨hal, hbe⟩, hwp⟩, hw⟩ := ht
  apply local_criterion F e (fun i => (wf t.ws i : ℤ)) (fun i => Int.natCast_nonneg _)
    (by exact_mod_cast hwp) huc
  intro D closed gens
  by_cases hDne : D.Nonempty
  · obtain ⟨U₀, hU₀⟩ := hDne
    have huniv : univ ∈ D := by
      have h1 := union_listOr F e D gens t.G hG U₀ hU₀
      rwa [hor, dec_top, Finset.union_eq_right.mpr (subset_univ U₀)] at h1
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
    have htop : ∀ i ∈ ([2 ^ K - 1] : List ℕ), v i = 1 := by
      intro i hi
      simp only [List.mem_singleton] at hi
      subst hi
      simp [v, dec_top, huniv]
    have key := Cert.sound (2 ^ K) t.G t.ws t.al t.be v bit join push t.c [] [2 ^ K - 1] hc
      (by simp) htop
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
  · rw [not_nonempty_iff_eq_empty.mp hDne]
    simp

lemma coordinates {V : Type} [DecidableEq V] (B : Finset V) {b : ℕ} (size : B.card = b) :
    ∃ e : Fin b ↪ V, univ.map e = B := by
  classical
  let h : Fin b ≃ B := Fintype.equivOfCardEq (by simpa using size.symm)
  let e := h.toEmbedding.trans (Function.Embedding.subtype (· ∈ B))
  refine ⟨e, ?_⟩
  ext v
  constructor
  · intro hv
    obtain ⟨i, _, rfl⟩ := mem_map.mp hv
    exact (h i).2
  · intro hv
    exact mem_map.mpr ⟨h.symm ⟨v, hv⟩, mem_univ _, congrArg Subtype.val (h.apply_symm_apply _)⟩

def permDigit (K p idx : ℕ) : ℕ := (p / K ^ idx) % K

def permInj (K p : ℕ) : Bool :=
  (List.range K).all fun i => Nat.blt (permDigit K p i) K &&
    ((List.range K).all fun j => !(i != j) || !(permDigit K p i == permDigit K p j))

def permEmb (K p : ℕ) (hp : permInj K p = true) : Fin K ↪ Fin K where
  toFun i := ⟨permDigit K p i.val, by
    simp only [permInj, List.all_eq_true, List.mem_range, Bool.and_eq_true, Nat.blt_eq] at hp
    exact (hp i.val i.isLt).1⟩
  inj' i j hij := by
    by_contra hne
    have hval : permDigit K p i.val = permDigit K p j.val := congrArg Fin.val hij
    have hne_val : i.val ≠ j.val := fun h => hne (Fin.ext h)
    simp only [permInj, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', bne_eq_false_iff_eq, beq_eq_false_iff_ne] at hp
    have h2 := (hp i.val i.isLt).2 j.val j.isLt
    rcases h2 with h | h
    · exact hne_val h
    · exact h hval

lemma permEmb_val (K p : ℕ) (hp : permInj K p = true) (i : Fin K) :
    (permEmb K p hp i).val = permDigit K p i.val := rfl

def hasPerm (K p : ℕ) (G L : List ℕ) : Bool :=
  permInj K p &&
  G.all fun g => L.any fun l => (List.range K).all fun i => g.testBit i == l.testBit (permDigit K p i)

lemma perm_carries_eq {K p g l : ℕ} (hp : permInj K p = true)
    (hgl : ((List.range K).all fun i => g.testBit i == l.testBit (permDigit K p i)) = true) :
    (dec K g).map (permEmb K p hp) = dec K l := by
  have hbij : Function.Bijective (permEmb K p hp) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨(permEmb K p hp).injective, rfl⟩
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hgl
  ext b
  obtain ⟨i, rfl⟩ := hbij.2 b
  simp only [mem_map, mem_dec]
  constructor
  · rintro ⟨a, ha, hea⟩
    have hai : a = i := (permEmb K p hp).injective hea
    subst hai
    rw [permEmb_val, ← hgl a.val a.isLt]
    exact ha
  · intro hb
    refine ⟨i, ?_, rfl⟩
    rw [permEmb_val] at hb
    rw [hgl i.val i.isLt]
    exact hb

lemma hasPerm_sound {m K p : ℕ} (F : Finset (Finset (Fin m))) (e : Fin K ↪ Fin m)
    (G L : List ℕ) (hL : ∀ l ∈ L, (dec K l).map e ∈ F) (hh : hasPerm K p G L = true) :
    ∃ e' : Fin K ↪ Fin m, ∀ g ∈ G, (dec K g).map e' ∈ F := by
  simp only [hasPerm, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hh
  obtain ⟨hp, hall⟩ := hh
  refine ⟨(permEmb K p hp).trans e, fun g hg => ?_⟩
  obtain ⟨l, hlL, hgl⟩ := hall g hg
  rw [← Finset.map_map, perm_carries_eq hp (List.all_eq_true.mpr hgl)]
  exact hL l hlL

def masks4 : List ℕ :=
  (List.range 64).filter fun x => Nat.beq (dec 6 x).card 4

def enumSub : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | _, [] => []
  | k + 1, x :: r => (enumSub k r).map (x :: ·) ++ enumSub (k + 1) r

lemma enumSub_complete : ∀ (ms : List ℕ) (k : ℕ) (L : List ℕ),
    L.length = k → L.Pairwise (· < ·) → (∀ x ∈ L, x ∈ ms) →
    ms.Pairwise (· < ·) → L ∈ enumSub k ms
  | ms, 0, L, hlen, _, _, _ => by
      rw [List.length_eq_zero_iff] at hlen
      subst hlen
      simp [enumSub]
  | [], k + 1, L, hlen, _, hmem, _ => by
      cases L with
      | nil => simp at hlen
      | cons a r => simpa using hmem a (by simp)
  | x :: r, k + 1, L, hlen, hL, hmem, hms => by
      cases L with
      | nil => simp at hlen
      | cons a L' =>
          simp only [enumSub, List.mem_append, List.mem_map]
          have ha : a = x ∨ a ∈ r := by
            have := hmem a (by simp)
            simpa using this
          rcases ha with rfl | har
          · left
            refine ⟨L', ?_, rfl⟩
            apply enumSub_complete r k L' (by simpa using hlen) (List.pairwise_cons.mp hL).2
            · intro y hy
              have hy_in := hmem y (by simp [hy])
              have hxy : a < y := (List.pairwise_cons.mp hL).1 y hy
              rcases List.mem_cons.mp hy_in with rfl | hyr
              · exact absurd hxy (lt_irrefl _)
              · exact hyr
            · exact (List.pairwise_cons.mp hms).2
          · right
            apply enumSub_complete r (k + 1) (a :: L') hlen hL
            · intro y hy
              rcases List.mem_cons.mp hy with rfl | hyL'
              · exact har
              · have hy_in := hmem y (by simp [hyL'])
                have hxa : x < a := (List.pairwise_cons.mp hms).1 a har
                have hay : a < y := (List.pairwise_cons.mp hL).1 y hyL'
                rcases List.mem_cons.mp hy_in with rfl | hyr
                · exact absurd (lt_trans hxa hay) (lt_irrefl y)
                · exact hyr
            · exact (List.pairwise_cons.mp hms).2

lemma masks4_pairwise : masks4.Pairwise (· < ·) := by decide +kernel

def checkPairs (CS : List Conf) : List (List ℕ) → List ℕ → Bool
  | [], [] => true
  | L :: ls, code :: cs =>
      let idx := code / 46656
      let p := code % 46656
      (match CS[idx]? with
       | some c => hasPerm 6 p c.G L
       | none => false) && checkPairs CS ls cs
  | _, _ => false

lemma checkPairs_sound (CS : List Conf) (hCS : ∀ c ∈ CS, c.ok 6 = true)
    (F : Finset (Finset (Fin m))) (huc : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F)
    (e : Fin 6 ↪ Fin m) :
    ∀ (ls : List (List ℕ)) (cs : List ℕ),
      checkPairs CS ls cs = true →
      ∀ L ∈ ls, (∀ l ∈ L, (dec 6 l).map e ∈ F) →
      ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card
  | [], [], _, L, hL, _ => by simp at hL
  | [], _ :: _, h, _, _, _ => by simp [checkPairs] at h
  | _ :: _, [], h, _, _, _ => by simp [checkPairs] at h
  | L :: ls, code :: cs, h, L', hL', hF => by
      simp only [checkPairs, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hL' with rfl | hL'mem
      · cases hget : CS[code / 46656]? with
        | none => simp [hget] at h
        | some c =>
            have hp := h.1
            rw [hget] at hp
            obtain ⟨e', he'⟩ := hasPerm_sound F e c.G L' hF hp
            exact Conf.sound c (hCS c (List.mem_of_getElem? hget)) F e' huc he'
      · exact checkPairs_sound CS hCS F huc e ls cs h.2 L' hL'mem hF

def CS : List Conf := [
  { G := [15, 23, 27, 29, 30, 39, 43], ws := [1, 1, 1, 1, 1, 0], al := 2, be := 5, c := .split 0 (.split 1 (.split 2 (.split 32 (.leaf 1 [(1, 35, 49), (1, 38, 42), (1, 40, 50), (1, 52, 56)] [(1, 3, 15), (1, 4, 15), (2, 4, 23), (1, 5, 23), (1, 6, 23), (3, 8, 27), (1, 9, 15), (1, 10, 30), (1, 12, 29), (3, 16, 15), (1, 17, 29), (1, 18, 15), (1, 20, 29), (1, 23, 15), (1, 24, 30), (3, 33, 15), (3, 34, 30), (3, 36, 23), (1, 37, 39), (2, 40, 27), (1, 41, 43), (1, 44, 29), (1, 48, 27), (2, 48, 29)]) (.leaf 1 [(1, 33, 44), (1, 33, 56), (1, 34, 49), (1, 34, 52), (1, 36, 40), (1, 36, 42), (1, 37, 48), (1, 40, 50), (1, 44, 48)] [(1, 3, 27), (3, 4, 27), (1, 5, 23), (1, 6, 30), (2, 8, 15), (1, 8, 29), (1, 9, 29), (1, 10, 27), (1, 12, 15), (2, 16, 23), (1, 16, 27), (1, 17, 15), (1, 18, 30), (1, 20, 29), (1, 24, 15), (3, 32, 15), (3, 32, 23), (3, 32, 27), (3, 32, 29), (3, 32, 30), (1, 32, 39), (1, 32, 43)])) (.leaf 1 [(1, 2, 5), (1, 2, 12), (1, 3, 16), (1, 6, 16), (1, 8, 17), (1, 8, 18), (1, 8, 20), (1, 9, 10), (1, 24, 33), (1, 33, 44), (1, 33, 52), (1, 34, 56), (1, 35, 48), (1, 36, 42), (1, 36, 48), (1, 36, 50), (1, 40, 52)] [(6, 2, 15), (3, 2, 23), (3, 2, 27), (5, 2, 29), (3, 2, 30), (4, 2, 39), (4, 2, 43), (3, 4, 29), (3, 15, 43), (2, 32, 29), (3, 32, 30), (3, 39, 23), (3, 43, 27), (1, 49, 29)])) (.leaf 1 [(1, 1, 8), (1, 1, 12), (1, 1, 18), (1, 1, 20), (1, 2, 9), (1, 2, 16), (1, 3, 5), (1, 4, 18), (1, 4, 24), (1, 6, 8), (1, 9, 16), (1, 10, 16), (1, 17, 34), (1, 33, 56), (1, 34, 44), (1, 36, 41), (1, 36, 49), (1, 38, 48), (1, 40, 50), (1, 40, 52)] [(6, 1, 15), (3, 1, 23), (3, 1, 27), (3, 1, 29), (5, 1, 30), (4, 1, 39), (4, 1, 43), (1, 2, 30), (1, 4, 30), (1, 8, 30), (3, 15, 43), (1, 32, 29), (3, 32, 30), (3, 39, 23), (3, 43, 27), (2, 48, 29)])) (.leaf 1 [(1, 1, 12), (1, 1, 16), (1, 1, 20), (1, 2, 9), (1, 2, 17), (1, 2, 20), (1, 3, 4), (1, 4, 16), (1, 4, 24), (1, 5, 52), (1, 6, 8), (1, 8, 17), (1, 8, 36), (1, 10, 16), (1, 18, 36), (1, 33, 44), (1, 33, 50), (1, 34, 56), (1, 38, 40), (1, 40, 49), (1, 44, 48)] [(11, 0, 15), (3, 0, 23), (3, 0, 27), (3, 0, 29), (3, 0, 30), (4, 0, 39), (4, 0, 43), (5, 15, 30), (3, 15, 43), (3, 32, 29), (2, 32, 30), (3, 39, 23), (1, 42, 30), (3, 43, 27)]) },
  { G := [15, 23, 27, 29, 30, 39, 57], ws := [1, 1, 1, 1, 1, 0], al := 2, be := 5, c := .split 0 (.split 1 (.split 2 (.split 32 (.leaf 1 [(1, 34, 41), (1, 37, 44), (1, 38, 50), (1, 40, 52)] [(1, 3, 27), (2, 4, 15), (1, 4, 29), (1, 5, 29), (1, 6, 23), (1, 8, 15), (2, 8, 23), (1, 9, 27), (1, 10, 23), (1, 12, 23), (1, 16, 29), (2, 16, 30), (1, 17, 15), (1, 18, 23), (1, 20, 23), (1, 24, 27), (3, 33, 15), (2, 34, 27), (1, 35, 39), (1, 36, 29), (2, 36, 30), (2, 40, 29), (1, 42, 30), (3, 48, 23), (1, 49, 57), (1, 56, 27)]) (.leaf 1 [(1, 33, 42), (1, 33, 52), (1, 34, 44), (1, 34, 49), (1, 36, 41), (1, 36, 56), (1, 38, 48), (1, 40, 50)] [(1, 3, 15), (3, 4, 27), (1, 5, 23), (1, 6, 23), (2, 8, 15), (1, 8, 27), (1, 9, 29), (1, 10, 30), (1, 12, 30), (1, 16, 15), (2, 16, 27), (1, 17, 29), (1, 18, 23), (1, 20, 29), (1, 24, 15), (3, 32, 15), (3, 32, 23), (3, 32, 27), (3, 32, 29), (3, 32, 30), (1, 32, 39), (1, 32, 57)])) (.leaf 1 [(1, 2, 9), (1, 2, 17), (1, 2, 20), (1, 2, 24), (1, 3, 4), (1, 5, 16), (1, 6, 8), (1, 8, 49), (1, 8, 52), (1, 10, 44), (1, 12, 16), (1, 18, 36), (1, 33, 42), (1, 33, 50), (1, 34, 56), (1, 36, 41), (1, 37, 48)] [(6, 2, 15), (3, 2, 23), (3, 2, 27), (5, 2, 29), (3, 2, 30), (4, 2, 39), (3, 2, 57), (2, 4, 29), (3, 15, 39), (1, 16, 29), (2, 32, 29), (3, 32, 30), (1, 33, 29), (3, 39, 23)])) (.leaf 1 [(1, 1, 6), (1, 1, 16), (1, 1, 18), (1, 2, 12), (1, 2, 20), (1, 3, 8), (1, 4, 9), (1, 4, 17), (1, 4, 24), (1, 5, 40), (1, 8, 17), (1, 10, 16), (1, 34, 41), (1, 34, 52), (1, 35, 48), (1, 36, 42), (1, 36, 49), (1, 40, 50), (1, 44, 56)] [(6, 1, 15), (3, 1, 23), (3, 1, 27), (3, 1, 29), (5, 1, 30), (4, 1, 39), (7, 1, 57), (1, 2, 30), (1, 8, 30), (3, 15, 39), (1, 16, 30), (1, 32, 30), (3, 39, 23), (2, 48, 30), (3, 57, 27), (3, 57, 29)])) (.leaf 2 [(1, 1, 8), (2, 1, 18), (2, 1, 20), (1, 1, 42), (2, 2, 9), (1, 2, 12), (2, 2, 24), (2, 3, 4), (1, 4, 8), (1, 4, 9), (2, 4, 10), (1, 5, 8), (1, 5, 48), (2, 6, 16), (2, 8, 17), (1, 8, 38), (2, 12, 16), (2, 16, 35), (2, 33, 44), (1, 34, 41), (2, 34, 52), (2, 36, 48), (1, 37, 48), (1, 38, 42), (2, 40, 50), (2, 40, 52)] [(22, 0, 15), (6, 0, 23), (6, 0, 27), (6, 0, 29), (6, 0, 30), (8, 0, 39), (14, 0, 57), (10, 15, 30), (6, 15, 39), (4, 36, 30), (6, 39, 23), (2, 56, 30), (6, 57, 27), (6, 57, 29)]) },
  { G := [15, 23, 27, 29, 39, 43, 45], ws := [5, 4, 4, 4, 3, 3], al := 2, be := 23, c := .split 0 (.split 1 (.split 2 (.split 3 (.leaf 1 [(2, 4, 9), (3, 9, 10), (1, 18, 28), (5, 18, 36), (2, 20, 40), (1, 20, 42), (1, 22, 24), (4, 24, 34), (1, 26, 52), (3, 36, 56)] [(11, 4, 15), (2, 4, 23), (3, 5, 29), (2, 5, 45), (7, 6, 39), (6, 8, 27), (4, 8, 29), (5, 8, 43), (4, 10, 39), (7, 12, 45), (17, 16, 15), (7, 17, 23), (3, 18, 27), (6, 20, 39), (2, 24, 29), (2, 24, 45), (13, 32, 15), (4, 32, 23), (7, 33, 29), (1, 34, 39), (4, 34, 43), (1, 36, 23), (1, 38, 39), (3, 40, 27), (4, 40, 29), (1, 44, 29), (2, 48, 23), (9, 48, 27), (1, 49, 29), (3, 50, 27), (2, 52, 23)]) (.leaf 1 [(3, 3, 4), (3, 3, 8), (1, 3, 17), (1, 3, 33), (7, 3, 48), (3, 4, 9), (1, 4, 17), (2, 4, 26), (1, 4, 50), (5, 5, 48), (3, 6, 8), (4, 6, 24), (1, 8, 18), (1, 8, 38), (3, 8, 52), (1, 9, 17), (1, 9, 32), (6, 10, 20), (1, 10, 50), (1, 12, 22), (5, 12, 34), (1, 12, 42), (1, 14, 48), (1, 14, 56), (2, 16, 32), (1, 17, 36), (3, 17, 40), (4, 18, 36), (3, 18, 40), (1, 18, 44), (3, 20, 40), (4, 24, 33), (1, 24, 50), (1, 28, 34), (6, 30, 32), (1, 33, 36), (3, 34, 60), (1, 36, 49), (2, 36, 56)] [(11, 3, 15), (9, 3, 23), (9, 3, 27), (17, 3, 29), (24, 3, 39), (24, 3, 43), (17, 3, 45), (5, 4, 45), (4, 8, 45), (9, 16, 29), (6, 16, 45), (8, 32, 29), (1, 33, 29), (15, 39, 23), (15, 43, 27)])) (.leaf 1 [(3, 2, 5), (1, 2, 12), (3, 2, 36), (2, 2, 60), (3, 3, 8), (2, 3, 48), (2, 4, 9), (1, 4, 42), (1, 5, 8), (1, 5, 32), (3, 6, 24), (4, 6, 48), (5, 8, 32), (3, 9, 32), (1, 10, 20), (6, 10, 36), (1, 12, 18), (5, 12, 48), (4, 16, 38), (2, 16, 41), (1, 16, 44), (1, 17, 18), (1, 17, 20), (1, 17, 24), (4, 17, 40), (1, 18, 28), (2, 18, 33), (4, 18, 60), (1, 20, 26), (1, 20, 33), (2, 20, 34), (3, 20, 40), (1, 22, 56), (5, 24, 34), (1, 33, 34), (3, 33, 50), (1, 34, 52), (1, 40, 49), (6, 40, 54), (2, 52, 56)] [(11, 2, 15), (9, 2, 23), (9, 2, 27), (17, 2, 29), (24, 2, 39), (24, 2, 43), (17, 2, 45), (9, 4, 29), (3, 4, 45), (6, 8, 45), (10, 16, 45), (5, 32, 29), (15, 39, 23), (15, 43, 27)])) (.leaf 1 [(2, 1, 12), (1, 1, 16), (1, 1, 20), (3, 1, 56), (6, 2, 8), (2, 2, 28), (2, 2, 32), (3, 3, 4), (2, 3, 48), (2, 4, 8), (1, 4, 10), (1, 4, 33), (1, 4, 50), (2, 5, 8), (4, 5, 48), (3, 6, 24), (4, 6, 40), (1, 8, 16), (1, 8, 20), (1, 8, 33), (3, 9, 10), (2, 9, 48), (6, 10, 36), (2, 10, 52), (8, 12, 18), (1, 16, 38), (1, 16, 42), (1, 17, 18), (1, 17, 24), (3, 17, 34), (2, 17, 36), (2, 20, 34), (5, 20, 40), (1, 22, 34), (2, 24, 33), (4, 24, 34), (1, 26, 44), (6, 30, 32), (1, 33, 34), (2, 33, 50), (4, 46, 48), (1, 49, 52)] [(45, 1, 15), (9, 1, 23), (9, 1, 27), (9, 1, 29), (24, 1, 39), (24, 1, 43), (24, 1, 45), (17, 15, 29), (17, 15, 45), (15, 39, 23), (15, 43, 27), (15, 45, 29)])) (.leaf 1 [(1, 1, 4), (3, 1, 10), (1, 1, 20), (1, 1, 34), (3, 1, 50), (1, 1, 52), (7, 2, 8), (1, 2, 12), (1, 2, 28), (3, 3, 4), (1, 3, 16), (1, 3, 48), (1, 4, 33), (10, 4, 58), (3, 5, 8), (3, 5, 48), (7, 6, 40), (1, 8, 16), (1, 8, 17), (1, 8, 22), (2, 9, 48), (11, 10, 48), (5, 12, 18), (1, 12, 48), (7, 16, 32), (1, 16, 38), (1, 16, 42), (2, 17, 34), (3, 17, 36), (3, 18, 36), (1, 18, 49), (2, 20, 58), (5, 24, 33), (5, 24, 34), (1, 26, 44), (1, 33, 40), (1, 34, 52), (3, 36, 56), (1, 40, 52)] [(45, 0, 15), (9, 0, 23), (9, 0, 27), (9, 0, 29), (24, 0, 39), (24, 0, 43), (24, 0, 45), (17, 15, 29), (17, 15, 45), (15, 39, 23), (15, 43, 27), (15, 45, 29)]) },
  { G := [15, 23, 27, 29, 39, 43, 46], ws := [2, 2, 2, 2, 1, 1], al := 2, be := 10, c := .split 0 (.split 1 (.split 2 (.leaf 1 [(2, 5, 8), (2, 6, 48), (2, 17, 34), (2, 40, 49)] [(2, 3, 15), (2, 4, 39), (4, 4, 46), (2, 8, 15), (2, 8, 43), (2, 9, 29), (2, 10, 43), (2, 12, 15), (4, 16, 23), (4, 16, 27), (2, 17, 29), (4, 18, 46), (4, 20, 15), (4, 24, 15), (8, 32, 15), (4, 33, 23), (2, 34, 23), (2, 36, 29), (2, 36, 39), (2, 40, 27), (4, 48, 27), (2, 50, 46), (2, 52, 29), (2, 56, 29)]) (.leaf 1 [(2, 2, 5), (2, 2, 12), (2, 3, 8), (2, 4, 9), (2, 4, 40), (2, 6, 24), (2, 8, 37), (2, 10, 20), (2, 17, 34), (2, 17, 36), (2, 20, 56), (2, 24, 49), (2, 33, 36), (2, 33, 44), (2, 34, 52), (2, 40, 50)] [(14, 2, 15), (4, 2, 23), (4, 2, 27), (8, 2, 29), (10, 2, 39), (10, 2, 43), (4, 2, 46), (2, 4, 29), (2, 8, 29), (8, 15, 46), (6, 16, 46), (6, 39, 23), (6, 43, 27), (6, 48, 29)])) (.leaf 1 [(2, 1, 12), (2, 2, 9), (2, 3, 4), (2, 4, 10), (1, 4, 18), (1, 4, 32), (1, 5, 40), (1, 6, 24), (1, 6, 56), (3, 8, 37), (2, 8, 49), (1, 8, 50), (1, 17, 34), (2, 17, 36), (2, 18, 20), (1, 18, 40), (2, 20, 40), (3, 22, 24), (3, 33, 36), (1, 33, 50), (2, 34, 52)] [(14, 1, 15), (4, 1, 23), (4, 1, 27), (4, 1, 29), (10, 1, 39), (10, 1, 43), (8, 1, 46), (4, 2, 46), (8, 15, 29), (4, 16, 46), (6, 39, 23), (6, 43, 27), (6, 48, 29)])) (.leaf 1 [(2, 1, 12), (2, 1, 44), (2, 2, 9), (2, 3, 4), (2, 4, 8), (2, 4, 40), (2, 5, 52), (2, 6, 8), (2, 8, 20), (2, 10, 20), (2, 12, 33), (2, 17, 34), (2, 18, 28), (2, 18, 36), (2, 24, 33), (2, 24, 36), (2, 40, 50)] [(22, 0, 15), (4, 0, 23), (4, 0, 27), (4, 0, 29), (10, 0, 39), (10, 0, 43), (4, 0, 46), (8, 15, 29), (8, 15, 46), (6, 16, 46), (6, 32, 29), (6, 39, 23), (6, 43, 27)]) },
  { G := [15, 23, 27, 29, 39, 43, 51], ws := [4, 3, 3, 3, 3, 2], al := 2, be := 18, c := .split 0 (.split 1 (.split 2 (.split 3 (.leaf 1 [(2, 8, 17), (2, 9, 10), (2, 12, 34), (2, 16, 38), (2, 18, 40), (2, 20, 50), (2, 24, 34), (4, 24, 36)] [(8, 4, 15), (4, 4, 23), (2, 5, 23), (2, 5, 43), (2, 6, 23), (4, 6, 27), (10, 8, 23), (2, 9, 27), (4, 10, 27), (4, 12, 29), (2, 16, 27), (4, 16, 29), (4, 16, 39), (2, 17, 51), (4, 18, 51), (4, 20, 39), (10, 32, 15), (4, 32, 23), (2, 33, 39), (4, 33, 43), (4, 34, 39), (4, 36, 29), (6, 40, 27), (2, 42, 43), (2, 44, 29), (4, 48, 27), (4, 48, 29), (2, 52, 29), (2, 56, 27)]) (.leaf 1 [(2, 3, 4), (2, 3, 8), (2, 3, 16), (2, 4, 58), (2, 5, 8), (2, 5, 16), (4, 6, 40), (2, 6, 48), (6, 8, 54), (2, 9, 16), (2, 9, 48), (6, 10, 20), (6, 12, 33), (2, 16, 38), (4, 17, 40), (6, 18, 36), (4, 24, 34), (2, 24, 36), (2, 42, 48), (2, 44, 50), (2, 52, 56)] [(20, 3, 15), (8, 3, 23), (8, 3, 27), (14, 3, 29), (6, 3, 39), (6, 3, 43), (30, 3, 51), (8, 4, 29), (12, 15, 43), (12, 32, 29), (12, 51, 39), (12, 51, 43)])) (.leaf 1 [(2, 2, 5), (6, 2, 8), (2, 3, 8), (2, 3, 16), (2, 4, 9), (2, 4, 18), (2, 5, 16), (4, 6, 24), (2, 6, 40), (3, 8, 17), (2, 8, 52), (2, 9, 16), (4, 10, 20), (6, 10, 52), (2, 10, 56), (6, 12, 33), (2, 20, 34), (2, 22, 40), (2, 24, 34), (3, 25, 40), (2, 30, 32), (6, 36, 48), (2, 36, 50), (2, 38, 42), (2, 44, 48)] [(20, 2, 15), (8, 2, 23), (8, 2, 27), (14, 2, 29), (6, 2, 39), (6, 2, 43), (30, 2, 51), (7, 4, 29), (12, 15, 43), (1, 16, 29), (12, 32, 29), (12, 51, 39), (12, 51, 43)])) (.leaf 1 [(4, 1, 4), (2, 1, 6), (2, 1, 10), (2, 1, 12), (2, 1, 18), (2, 2, 56), (8, 4, 16), (2, 5, 16), (2, 5, 40), (4, 5, 48), (4, 6, 48), (2, 8, 17), (6, 8, 20), (2, 8, 50), (4, 9, 36), (4, 10, 20), (4, 12, 18), (2, 17, 36), (4, 20, 40), (6, 24, 33), (6, 28, 34), (2, 30, 32), (2, 34, 52), (2, 36, 42), (2, 38, 44), (2, 40, 54)] [(34, 1, 15), (8, 1, 23), (8, 1, 27), (8, 1, 29), (6, 1, 39), (6, 1, 43), (30, 1, 51), (14, 15, 29), (12, 15, 43), (12, 32, 29), (12, 51, 39), (12, 51, 43)])) (.leaf 1 [(2, 1, 6), (4, 1, 8), (2, 1, 10), (2, 1, 12), (2, 3, 16), (2, 4, 34), (10, 4, 56), (4, 5, 48), (2, 6, 40), (2, 6, 52), (2, 8, 17), (2, 8, 18), (2, 8, 32), (2, 8, 38), (6, 9, 36), (2, 9, 48), (2, 10, 20), (2, 10, 48), (4, 12, 18), (2, 16, 38), (8, 16, 40), (2, 17, 20), (2, 20, 33), (4, 24, 33), (2, 24, 42), (2, 26, 36), (6, 34, 60), (2, 44, 50)] [(34, 0, 15), (8, 0, 23), (8, 0, 27), (8, 0, 29), (6, 0, 39), (6, 0, 43), (30, 0, 51), (14, 15, 29), (12, 15, 43), (12, 32, 29), (12, 51, 39), (12, 51, 43)]) },
  { G := [15, 23, 27, 29, 39, 43, 53], ws := [5, 4, 4, 4, 4, 3], al := 2, be := 24, c := .split 0 (.split 1 (.split 2 (.split 3 (.leaf 1 [(2, 4, 9), (2, 8, 17), (2, 16, 38), (2, 17, 18), (1, 17, 20), (2, 18, 36), (6, 24, 34), (2, 34, 44), (2, 36, 50), (2, 42, 52)] [(10, 4, 15), (4, 4, 23), (6, 5, 23), (8, 6, 27), (10, 8, 23), (4, 8, 27), (4, 9, 27), (2, 10, 27), (6, 10, 43), (8, 12, 53), (10, 16, 29), (4, 16, 39), (1, 17, 53), (4, 18, 39), (7, 20, 53), (2, 24, 53), (16, 32, 15), (2, 32, 23), (8, 33, 39), (2, 34, 23), (4, 36, 23), (2, 36, 29), (8, 40, 27), (2, 40, 43), (6, 48, 27), (4, 48, 29), (2, 56, 27)]) (.leaf 1 [(2, 3, 4), (2, 3, 8), (2, 3, 17), (8, 3, 48), (2, 4, 16), (2, 4, 56), (2, 5, 8), (2, 5, 17), (2, 5, 40), (8, 6, 16), (2, 8, 17), (4, 8, 20), (4, 8, 22), (6, 9, 36), (4, 10, 20), (2, 10, 48), (2, 10, 52), (6, 12, 34), (2, 12, 50), (2, 16, 42), (2, 16, 44), (4, 18, 36), (2, 18, 38), (2, 18, 40), (2, 20, 40), (4, 22, 40), (8, 24, 33), (4, 28, 34)] [(26, 3, 15), (10, 3, 23), (10, 3, 27), (18, 3, 29), (8, 3, 39), (24, 3, 43), (16, 3, 53), (5, 4, 29), (6, 4, 53), (2, 8, 29), (16, 15, 43), (2, 16, 29), (16, 32, 29), (2, 32, 53), (16, 43, 27)])) (.leaf 1 [(2, 2, 5), (10, 2, 8), (2, 3, 8), (2, 3, 18), (2, 3, 48), (2, 4, 9), (2, 4, 42), (4, 5, 40), (4, 6, 48), (2, 6, 50), (2, 6, 56), (2, 8, 54), (2, 9, 16), (2, 9, 36), (8, 10, 20), (8, 10, 36), (2, 10, 52), (4, 12, 48), (4, 12, 50), (4, 16, 34), (2, 16, 38), (2, 16, 44), (4, 16, 46), (6, 17, 34), (6, 18, 40), (8, 24, 33)] [(26, 2, 15), (10, 2, 23), (10, 2, 27), (18, 2, 29), (8, 2, 39), (24, 2, 43), (16, 2, 53), (10, 4, 29), (2, 4, 53), (2, 8, 53), (16, 15, 43), (2, 16, 53), (14, 32, 29), (4, 32, 53), (16, 43, 27)])) (.leaf 1 [(2, 1, 12), (2, 1, 20), (2, 2, 9), (2, 2, 17), (2, 2, 36), (2, 2, 44), (2, 3, 4), (4, 3, 48), (2, 4, 8), (2, 4, 34), (2, 4, 42), (6, 5, 40), (8, 6, 40), (2, 8, 17), (6, 8, 32), (6, 8, 38), (2, 9, 36), (2, 9, 48), (2, 10, 16), (6, 10, 20), (2, 12, 18), (4, 12, 48), (2, 12, 50), (2, 16, 33), (12, 16, 46), (2, 17, 34), (6, 18, 36), (6, 24, 33), (2, 24, 34), (2, 26, 32), (2, 34, 49), (2, 34, 56), (2, 40, 52)] [(44, 1, 15), (10, 1, 23), (10, 1, 27), (10, 1, 29), (8, 1, 39), (24, 1, 43), (40, 1, 53), (18, 15, 29), (16, 15, 43), (16, 43, 27), (16, 53, 29), (16, 53, 39)])) (.leaf 1 [(2, 1, 10), (2, 1, 12), (2, 1, 20), (2, 1, 24), (2, 1, 56), (2, 2, 12), (6, 2, 32), (2, 2, 44), (2, 3, 4), (2, 3, 16), (2, 4, 8), (2, 4, 16), (6, 4, 34), (2, 5, 40), (8, 6, 24), (10, 8, 16), (4, 8, 38), (6, 9, 36), (6, 10, 52), (4, 12, 48), (2, 12, 50), (2, 14, 48), (2, 16, 42), (6, 17, 40), (8, 18, 33), (6, 20, 34), (2, 20, 40), (4, 24, 34), (4, 24, 38), (4, 36, 48)] [(44, 0, 15), (10, 0, 23), (10, 0, 27), (10, 0, 29), (8, 0, 39), (24, 0, 43), (40, 0, 53), (18, 15, 29), (16, 15, 43), (16, 43, 27), (16, 53, 29), (16, 53, 39)]) },
  { G := [15, 23, 27, 29, 39, 43, 54], ws := [3, 3, 3, 2, 2, 2], al := 2, be := 15, c := .split 0 (.split 1 (.split 2 (.leaf 1 [(1, 4, 17), (1, 8, 50), (1, 8, 52), (2, 9, 48), (1, 16, 44), (1, 17, 18), (1, 17, 34), (2, 24, 34), (1, 28, 32), (1, 33, 34), (1, 36, 41), (1, 40, 49)] [(3, 3, 15), (1, 4, 15), (7, 4, 23), (3, 5, 39), (2, 6, 39), (1, 6, 54), (3, 8, 15), (5, 8, 23), (1, 8, 54), (3, 9, 27), (4, 10, 43), (1, 10, 54), (5, 12, 54), (10, 16, 39), (2, 17, 27), (4, 18, 54), (5, 20, 15), (1, 24, 15), (4, 24, 29), (1, 25, 29), (1, 26, 54), (1, 32, 15), (9, 32, 29), (1, 33, 15), (2, 33, 27), (1, 33, 39), (1, 34, 39), (4, 36, 15), (5, 40, 15), (1, 40, 54), (1, 42, 43), (1, 48, 23), (4, 48, 27), (3, 56, 27)]) (.leaf 1 [(1, 2, 4), (3, 2, 5), (1, 2, 8), (1, 2, 20), (3, 3, 32), (2, 4, 9), (2, 4, 33), (1, 4, 34), (1, 6, 10), (3, 6, 40), (1, 8, 52), (1, 9, 10), (2, 9, 12), (2, 10, 20), (2, 10, 36), (2, 12, 18), (1, 12, 56), (3, 13, 32), (2, 16, 35), (1, 16, 37), (1, 16, 42), (1, 17, 18), (1, 17, 20), (1, 17, 34), (2, 17, 36), (1, 20, 26), (2, 24, 33), (1, 25, 32), (1, 28, 44), (1, 33, 50), (1, 34, 49), (2, 34, 56), (1, 36, 41)] [(18, 2, 15), (7, 2, 23), (5, 2, 27), (11, 2, 29), (7, 2, 39), (14, 2, 43), (16, 2, 54), (3, 4, 29), (9, 8, 54), (11, 15, 43), (2, 16, 29), (2, 32, 29), (9, 43, 27), (7, 48, 29), (11, 54, 39)])) (.leaf 1 [(2, 1, 6), (1, 1, 12), (4, 1, 16), (1, 1, 50), (1, 1, 56), (1, 2, 5), (1, 2, 8), (1, 2, 9), (1, 2, 44), (1, 3, 17), (1, 3, 32), (4, 4, 10), (2, 4, 17), (1, 4, 26), (1, 4, 32), (2, 5, 40), (1, 6, 32), (3, 9, 36), (2, 10, 56), (4, 12, 18), (3, 14, 32), (1, 16, 41), (2, 17, 20), (3, 17, 34), (1, 17, 36), (1, 18, 20), (2, 20, 40), (3, 21, 33), (1, 24, 34), (1, 25, 32), (1, 28, 32), (1, 33, 36), (1, 33, 52), (1, 34, 49), (1, 36, 42)] [(29, 1, 15), (7, 1, 23), (5, 1, 27), (5, 1, 29), (7, 1, 39), (14, 1, 43), (11, 1, 54), (5, 2, 54), (11, 15, 29), (11, 15, 43), (6, 24, 54), (2, 32, 29), (3, 40, 54), (9, 43, 27), (7, 48, 29)])) (.leaf 2 [(4, 1, 6), (2, 1, 12), (2, 1, 18), (1, 1, 44), (5, 1, 48), (2, 2, 5), (2, 2, 9), (2, 2, 12), (8, 2, 40), (1, 3, 34), (5, 3, 48), (4, 4, 8), (5, 4, 16), (9, 4, 42), (2, 5, 33), (2, 5, 52), (2, 6, 32), (7, 9, 36), (4, 10, 20), (6, 12, 18), (4, 12, 48), (1, 16, 37), (2, 17, 20), (5, 17, 34), (2, 18, 20), (7, 20, 49), (6, 24, 33), (2, 26, 56), (2, 28, 32), (1, 33, 34), (1, 33, 36), (3, 34, 56), (2, 36, 41), (2, 40, 50), (1, 42, 44)] [(58, 0, 15), (14, 0, 23), (10, 0, 27), (10, 0, 29), (14, 0, 39), (28, 0, 43), (32, 0, 54), (18, 8, 54), (22, 15, 29), (22, 15, 43), (18, 32, 29), (18, 43, 27), (22, 54, 39)]) },
  { G := [15, 23, 27, 29, 39, 43, 60], ws := [1, 1, 1, 1, 1, 1], al := 2, be := 6, c := .split 0 (.split 1 (.leaf 1 [(2, 12, 18), (2, 17, 40), (2, 20, 33)] [(2, 2, 15), (2, 2, 23), (2, 3, 27), (4, 4, 27), (2, 5, 29), (2, 6, 60), (2, 8, 27), (2, 8, 43), (2, 9, 60), (2, 10, 60), (2, 16, 39), (2, 16, 43), (2, 24, 60), (2, 27, 43), (4, 32, 15), (2, 34, 39), (2, 36, 23), (2, 48, 29)]) (.leaf 1 [(2, 3, 16), (2, 4, 34), (2, 5, 40), (2, 6, 16), (2, 8, 38), (2, 10, 48), (2, 12, 18), (2, 17, 36), (2, 19, 32), (2, 22, 32), (2, 24, 33)] [(10, 1, 15), (2, 1, 23), (2, 1, 27), (2, 1, 29), (6, 1, 39), (6, 1, 43), (4, 1, 60), (4, 2, 60), (2, 4, 60), (4, 15, 29), (4, 15, 43), (4, 39, 23), (4, 43, 27)])) (.leaf 1 [(2, 3, 49), (2, 4, 50), (2, 5, 48), (2, 6, 32), (2, 8, 38), (2, 9, 36), (2, 10, 20), (2, 16, 34), (2, 17, 32), (2, 18, 40), (2, 24, 33)] [(10, 0, 15), (2, 0, 23), (2, 0, 27), (2, 0, 29), (6, 0, 39), (6, 0, 43), (6, 0, 60), (4, 2, 60), (4, 15, 29), (4, 15, 43), (4, 39, 23), (4, 43, 27), (4, 60, 29)]) },
  { G := [15, 23, 27, 29, 39, 46, 54], ws := [2, 2, 2, 2, 2, 1], al := 2, be := 11, c := .split 0 (.split 1 (.split 2 (.leaf 1 [(1, 4, 17), (1, 5, 6), (1, 6, 18), (1, 8, 17), (1, 8, 18), (3, 9, 48), (1, 16, 35), (1, 17, 34), (1, 33, 50)] [(2, 3, 15), (1, 3, 39), (5, 4, 23), (1, 4, 54), (2, 5, 15), (1, 6, 15), (5, 8, 23), (2, 10, 46), (1, 10, 54), (2, 12, 29), (1, 12, 54), (1, 16, 15), (5, 16, 27), (1, 18, 46), (3, 20, 15), (3, 24, 29), (3, 32, 15), (6, 32, 23), (4, 33, 15), (1, 34, 39), (3, 34, 54), (5, 36, 29), (1, 37, 39), (1, 38, 54), (5, 40, 27), (1, 41, 27), (1, 42, 54), (1, 44, 46), (2, 48, 29), (1, 49, 23), (1, 52, 54), (3, 54, 46), (1, 56, 27)]) (.leaf 1 [(1, 2, 9), (1, 2, 12), (1, 2, 20), (1, 3, 4), (1, 3, 16), (1, 3, 48), (2, 4, 8), (1, 4, 17), (1, 5, 8), (2, 5, 48), (2, 6, 8), (1, 6, 24), (1, 8, 50), (1, 9, 16), (1, 10, 16), (1, 10, 20), (1, 10, 33), (1, 12, 18), (2, 12, 48), (2, 14, 16), (1, 16, 37), (1, 16, 40), (2, 17, 34), (2, 18, 40), (1, 20, 24), (1, 24, 49), (1, 33, 42), (1, 33, 44), (2, 33, 56), (1, 35, 40), (1, 36, 41)] [(12, 2, 15), (5, 2, 23), (5, 2, 27), (9, 2, 29), (3, 2, 39), (3, 2, 46), (17, 2, 54), (4, 4, 29), (2, 8, 29), (7, 15, 46), (6, 32, 27), (4, 32, 29), (2, 34, 27), (4, 36, 29), (7, 54, 39), (7, 54, 46)])) (.leaf 1 [(1, 1, 8), (1, 1, 16), (2, 1, 42), (1, 2, 20), (1, 2, 24), (1, 3, 4), (1, 3, 10), (1, 3, 16), (1, 4, 10), (1, 4, 56), (1, 5, 9), (1, 5, 16), (1, 5, 40), (3, 6, 24), (2, 8, 16), (2, 8, 34), (1, 9, 16), (2, 9, 48), (1, 10, 48), (1, 12, 16), (2, 12, 18), (3, 17, 34), (1, 17, 36), (1, 18, 40), (2, 20, 40), (1, 24, 33), (1, 33, 44), (1, 33, 52), (1, 35, 40), (1, 36, 49), (1, 37, 41), (1, 42, 48)] [(14, 1, 15), (5, 1, 23), (5, 1, 27), (5, 1, 29), (3, 1, 39), (7, 1, 46), (7, 1, 54), (3, 2, 46), (2, 2, 54), (4, 4, 54), (2, 8, 54), (9, 15, 29), (5, 32, 27), (4, 32, 29), (1, 33, 27), (3, 36, 29), (1, 38, 54), (1, 48, 27), (1, 50, 46), (4, 54, 46)])) (.leaf 2 [(2, 1, 10), (2, 1, 18), (2, 1, 42), (2, 1, 50), (6, 2, 28), (1, 2, 56), (2, 3, 6), (2, 3, 48), (1, 4, 9), (2, 4, 17), (3, 4, 18), (2, 4, 24), (1, 5, 8), (5, 5, 40), (2, 6, 8), (2, 6, 16), (2, 8, 17), (3, 8, 22), (1, 8, 37), (2, 8, 48), (2, 8, 49), (2, 9, 34), (3, 10, 16), (1, 10, 20), (6, 12, 16), (3, 16, 36), (2, 17, 34), (1, 18, 40), (5, 20, 33), (4, 24, 33), (1, 26, 34), (2, 34, 41), (3, 34, 56), (1, 37, 52), (4, 40, 52), (2, 44, 48)] [(42, 0, 15), (10, 0, 23), (10, 0, 27), (10, 0, 29), (6, 0, 39), (6, 0, 46), (34, 0, 54), (18, 15, 29), (14, 15, 46), (7, 32, 27), (11, 32, 29), (1, 33, 27), (2, 35, 27), (3, 36, 29), (1, 40, 27), (4, 48, 27), (14, 54, 39), (14, 54, 46)]) },
  { G := [15, 23, 27, 29, 39, 46, 57], ws := [2, 2, 2, 2, 1, 1], al := 2, be := 10, c := .split 0 (.split 1 (.split 2 (.leaf 1 [(2, 4, 9), (2, 4, 10), (2, 17, 34), (1, 20, 33), (2, 50, 52)] [(2, 3, 39), (2, 4, 15), (2, 5, 15), (2, 6, 15), (4, 8, 27), (2, 8, 29), (2, 12, 46), (4, 16, 15), (4, 16, 23), (2, 17, 29), (4, 18, 46), (3, 20, 39), (4, 24, 15), (8, 32, 15), (3, 33, 23), (2, 34, 27), (2, 36, 39), (2, 36, 46), (2, 40, 29), (2, 40, 57), (4, 48, 27), (2, 48, 29), (2, 49, 29), (2, 56, 46)]) (.leaf 1 [(2, 2, 5), (2, 2, 9), (3, 2, 24), (2, 3, 40), (2, 6, 8), (2, 8, 36), (1, 8, 49), (1, 8, 52), (2, 10, 33), (1, 12, 18), (1, 12, 48), (2, 17, 34), (1, 17, 36), (1, 17, 52), (3, 20, 26), (1, 20, 34), (1, 24, 34), (2, 33, 44), (1, 36, 50), (1, 40, 50)] [(14, 2, 15), (4, 2, 23), (4, 2, 27), (8, 2, 29), (10, 2, 39), (4, 2, 46), (6, 2, 57), (4, 4, 29), (2, 4, 57), (8, 15, 46), (6, 16, 46), (4, 32, 29), (6, 39, 23), (1, 49, 57)])) (.leaf 1 [(2, 1, 6), (2, 1, 10), (2, 1, 12), (1, 1, 42), (2, 2, 8), (2, 2, 12), (2, 3, 40), (2, 4, 8), (2, 4, 24), (2, 4, 50), (2, 5, 8), (2, 9, 36), (1, 10, 20), (1, 10, 33), (2, 13, 32), (2, 16, 34), (2, 17, 50), (3, 18, 28), (1, 18, 40), (1, 20, 24), (1, 24, 34), (1, 34, 40), (2, 36, 49), (2, 52, 56)] [(14, 1, 15), (4, 1, 23), (4, 1, 27), (4, 1, 29), (10, 1, 39), (8, 1, 46), (14, 1, 57), (2, 2, 46), (8, 15, 29), (4, 16, 46), (2, 20, 46), (2, 32, 46), (6, 39, 23), (6, 57, 27), (6, 57, 29)])) (.leaf 1 [(2, 1, 6), (1, 1, 32), (1, 1, 34), (2, 2, 9), (3, 2, 24), (1, 2, 41), (2, 3, 40), (2, 4, 10), (1, 4, 16), (1, 4, 32), (1, 4, 56), (2, 5, 8), (4, 8, 33), (1, 12, 18), (1, 12, 33), (2, 17, 36), (2, 18, 49), (3, 20, 26), (2, 20, 34), (1, 24, 52), (1, 35, 40), (3, 36, 41), (1, 40, 50), (1, 50, 56)] [(22, 0, 15), (4, 0, 23), (4, 0, 27), (4, 0, 29), (10, 0, 39), (4, 0, 46), (14, 0, 57), (8, 15, 29), (8, 15, 46), (5, 16, 46), (6, 39, 23), (1, 52, 46), (6, 57, 27), (6, 57, 29)]) },
  { G := [15, 23, 27, 29, 39, 46, 58], ws := [2, 2, 2, 2, 1, 1], al := 2, be := 10, c := .split 0 (.split 1 (.split 2 (.leaf 1 [(2, 5, 6), (2, 10, 20), (1, 17, 34), (2, 20, 33), (1, 40, 49), (1, 49, 56)] [(2, 3, 58), (6, 4, 15), (4, 8, 23), (2, 8, 27), (2, 9, 39), (2, 12, 29), (4, 16, 23), (2, 16, 27), (2, 16, 29), (3, 17, 58), (4, 18, 46), (4, 24, 15), (2, 32, 15), (6, 32, 29), (2, 33, 15), (2, 34, 15), (1, 34, 46), (4, 36, 39), (3, 40, 46), (4, 48, 23), (2, 48, 58), (2, 50, 23), (2, 52, 46), (1, 56, 27)]) (.leaf 1 [(2, 2, 8), (2, 3, 4), (2, 5, 40), (2, 6, 8), (2, 8, 32), (2, 9, 34), (4, 10, 20), (2, 12, 33), (2, 17, 40), (2, 17, 52), (2, 18, 36), (2, 18, 49), (2, 33, 42), (2, 34, 40), (2, 36, 56)] [(14, 2, 15), (4, 2, 23), (4, 2, 27), (8, 2, 29), (10, 2, 39), (4, 2, 46), (14, 2, 58), (8, 15, 46), (4, 24, 29), (6, 32, 29), (6, 39, 23), (6, 58, 27), (6, 58, 46)])) (.leaf 1 [(2, 1, 8), (2, 1, 12), (4, 1, 44), (2, 2, 5), (2, 3, 8), (2, 4, 40), (2, 4, 50), (2, 6, 8), (4, 9, 34), (2, 10, 20), (2, 18, 20), (2, 18, 33), (2, 22, 24), (2, 24, 36), (2, 33, 56), (2, 36, 40), (2, 49, 52)] [(14, 1, 15), (4, 1, 23), (4, 1, 27), (4, 1, 29), (10, 1, 39), (8, 1, 46), (6, 1, 58), (4, 2, 46), (2, 4, 58), (8, 15, 29), (4, 16, 46), (2, 16, 58), (6, 39, 23), (6, 48, 29)])) (.leaf 1 [(1, 1, 2), (2, 1, 10), (2, 1, 12), (1, 1, 36), (2, 2, 5), (2, 2, 20), (1, 2, 41), (3, 3, 40), (2, 4, 9), (2, 4, 26), (1, 4, 40), (1, 4, 56), (2, 6, 8), (2, 8, 18), (1, 8, 33), (1, 8, 37), (2, 13, 32), (2, 17, 34), (2, 20, 34), (2, 22, 24), (2, 24, 49), (1, 33, 44), (2, 33, 52), (1, 36, 56)] [(22, 0, 15), (4, 0, 23), (4, 0, 27), (4, 0, 29), (10, 0, 39), (4, 0, 46), (14, 0, 58), (8, 15, 29), (8, 15, 46), (4, 32, 29), (2, 36, 29), (6, 39, 23), (6, 58, 27), (6, 58, 46)]) },
  { G := [15, 23, 27, 29, 39, 58, 60], ws := [1, 1, 1, 1, 1, 1], al := 2, be := 6, c := .split 0 (.split 1 (.leaf 1 [(2, 3, 40), (2, 6, 48), (2, 24, 33)] [(2, 2, 15), (2, 2, 23), (2, 4, 29), (2, 4, 60), (2, 5, 39), (2, 8, 27), (2, 8, 58), (2, 9, 58), (2, 10, 60), (2, 12, 23), (2, 16, 15), (2, 16, 29), (2, 17, 58), (2, 18, 60), (2, 20, 29), (4, 29, 60), (4, 32, 15), (2, 34, 23), (2, 36, 23)]) (.leaf 1 [(2, 1, 4), (2, 3, 41), (2, 4, 32), (2, 5, 40), (2, 5, 48), (2, 6, 16), (2, 8, 22), (2, 9, 32), (2, 10, 36), (2, 17, 34), (2, 18, 36), (2, 24, 33)] [(10, 1, 15), (2, 1, 23), (2, 1, 27), (2, 1, 29), (6, 1, 39), (4, 1, 58), (4, 1, 60), (4, 2, 60), (2, 8, 58), (2, 12, 60), (4, 15, 29), (4, 15, 39), (4, 39, 23)])) (.leaf 1 [(2, 2, 20), (2, 3, 48), (2, 5, 40), (2, 6, 32), (2, 8, 38), (2, 9, 34), (2, 12, 18), (2, 17, 36), (2, 22, 32), (2, 24, 33)] [(10, 0, 15), (2, 0, 23), (2, 0, 27), (2, 0, 29), (6, 0, 39), (6, 0, 58), (10, 0, 60), (4, 15, 29), (4, 15, 39), (4, 39, 23), (4, 58, 27), (4, 60, 29), (4, 60, 58)]) },
  { G := [15, 23, 27, 29, 46, 54, 58], ws := [1, 2, 2, 2, 2, 1], al := 2, be := 10, c := .split 0 (.split 1 (.split 2 (.leaf 1 [(2, 3, 36), (2, 4, 10), (2, 16, 35), (2, 16, 37)] [(2, 3, 15), (2, 4, 15), (2, 4, 23), (2, 5, 23), (2, 5, 27), (2, 6, 27), (4, 8, 23), (2, 8, 46), (4, 9, 46), (2, 12, 29), (2, 16, 58), (4, 17, 27), (2, 18, 46), (2, 20, 46), (2, 24, 29), (2, 32, 15), (2, 32, 23), (4, 32, 54), (4, 33, 23), (2, 33, 27), (4, 34, 27), (2, 36, 46), (2, 40, 29), (2, 40, 58), (2, 41, 29), (4, 48, 46), (2, 49, 29)]) (.leaf 1 [(1, 2, 4), (2, 2, 12), (2, 2, 20), (2, 4, 18), (2, 4, 24), (1, 4, 48), (1, 5, 40), (2, 5, 49), (3, 6, 8), (2, 8, 22), (1, 8, 52), (1, 9, 36), (1, 9, 48), (1, 9, 49), (2, 10, 16), (3, 14, 16), (1, 16, 44), (2, 17, 32), (1, 17, 33), (2, 34, 37), (2, 34, 41), (2, 35, 49), (3, 36, 40), (2, 44, 48)] [(10, 2, 15), (4, 2, 23), (4, 2, 27), (8, 2, 29), (4, 2, 46), (10, 2, 54), (18, 2, 58), (1, 5, 29), (1, 9, 29), (6, 15, 46), (1, 17, 29), (6, 32, 29), (6, 54, 23), (6, 58, 27), (8, 58, 54)])) (.leaf 1 [(2, 2, 8), (1, 2, 28), (2, 3, 33), (2, 3, 49), (2, 4, 18), (1, 4, 24), (2, 5, 35), (2, 5, 41), (2, 6, 8), (2, 9, 35), (2, 9, 49), (2, 10, 16), (2, 10, 20), (2, 12, 16), (2, 17, 33), (2, 17, 37), (1, 24, 36), (3, 36, 48), (3, 40, 52)] [(12, 1, 15), (4, 1, 23), (4, 1, 27), (4, 1, 29), (6, 1, 46), (6, 1, 54), (6, 1, 58), (3, 2, 46), (3, 4, 58), (2, 8, 54), (8, 15, 29), (2, 16, 46), (4, 32, 29), (1, 32, 46), (3, 32, 58), (2, 33, 29), (4, 34, 54), (1, 40, 58), (1, 48, 46)])) (.leaf 1 [(4, 2, 16), (2, 2, 20), (2, 4, 10), (4, 4, 26), (2, 5, 34), (2, 5, 49), (2, 6, 24), (6, 8, 18), (2, 9, 32), (2, 9, 35), (2, 12, 16), (2, 17, 34), (2, 17, 41), (4, 36, 48), (2, 37, 41), (4, 40, 52)] [(18, 0, 15), (4, 0, 23), (4, 0, 27), (4, 0, 29), (4, 0, 46), (10, 0, 54), (18, 0, 58), (8, 15, 29), (6, 15, 46), (6, 32, 29), (6, 54, 23), (6, 58, 27), (8, 58, 54)]) },
  { G := [15, 23, 27, 39, 43, 51, 60], ws := [1, 1, 1, 1, 1, 1], al := 2, be := 6, c := .split 0 (.split 1 (.leaf 1 [(2, 5, 48), (2, 6, 24), (2, 12, 17)] [(2, 2, 15), (2, 2, 23), (2, 3, 27), (2, 4, 43), (2, 4, 51), (2, 8, 43), (2, 8, 51), (2, 9, 60), (2, 10, 60), (4, 16, 15), (2, 18, 60), (2, 20, 60), (2, 32, 23), (2, 32, 27), (2, 33, 60), (2, 34, 51), (2, 36, 39), (2, 40, 15)]) (.leaf 1 [(2, 4, 16), (2, 5, 40), (2, 6, 32), (2, 8, 50), (2, 9, 20), (2, 10, 20), (2, 12, 34), (2, 16, 38), (2, 17, 36), (2, 18, 32), (2, 24, 33)] [(10, 1, 15), (2, 1, 23), (2, 1, 27), (2, 1, 39), (2, 1, 43), (10, 1, 51), (4, 1, 60), (4, 2, 60), (4, 15, 27), (4, 15, 43), (2, 48, 60), (4, 51, 39), (4, 51, 43)])) (.leaf 1 [(2, 2, 48), (2, 4, 9), (2, 5, 24), (2, 6, 40), (2, 8, 49), (2, 10, 32), (2, 12, 18), (2, 13, 32), (2, 16, 33), (2, 16, 42), (2, 17, 36), (2, 20, 50)] [(10, 0, 15), (2, 0, 23), (2, 0, 27), (2, 0, 39), (2, 0, 43), (10, 0, 51), (2, 0, 60), (4, 1, 60), (2, 2, 60), (4, 15, 27), (4, 15, 43), (2, 34, 60), (4, 51, 39), (4, 51, 43)]) },
  { G := [15, 23, 27, 39, 43, 53, 57], ws := [4, 3, 3, 3, 3, 3], al := 2, be := 19, c := .split 0 (.split 1 (.split 2 (.split 3 (.leaf 1 [(2, 6, 40), (1, 8, 17), (1, 8, 38), (1, 9, 32), (1, 12, 26), (1, 14, 22), (5, 18, 36), (2, 18, 40), (3, 20, 40), (1, 28, 32), (1, 36, 56)] [(7, 4, 15), (6, 4, 23), (5, 5, 27), (5, 6, 27), (3, 8, 23), (7, 8, 27), (1, 8, 39), (4, 9, 43), (7, 10, 39), (5, 12, 39), (1, 12, 53), (9, 16, 39), (4, 16, 57), (4, 17, 57), (1, 20, 23), (3, 20, 39), (7, 24, 53), (11, 32, 27), (2, 33, 43), (3, 33, 57), (1, 34, 27), (6, 34, 39), (1, 36, 39), (1, 42, 43), (1, 44, 53), (7, 48, 53), (1, 50, 27), (1, 52, 23), (4, 57, 53)]) (.leaf 1 [(1, 3, 6), (1, 3, 8), (1, 3, 18), (1, 3, 32), (6, 3, 48), (2, 3, 50), (1, 4, 10), (1, 4, 17), (1, 4, 26), (1, 4, 32), (1, 4, 33), (1, 4, 41), (1, 5, 8), (3, 5, 24), (1, 5, 40), (1, 6, 32), (3, 6, 40), (1, 6, 48), (1, 6, 56), (2, 8, 18), (2, 8, 33), (1, 8, 52), (1, 9, 16), (4, 9, 36), (4, 10, 20), (1, 10, 48), (4, 12, 17), (1, 12, 33), (2, 12, 34), (2, 14, 48), (3, 16, 32), (1, 16, 33), (1, 16, 44), (1, 18, 34), (4, 18, 36), (3, 20, 40), (1, 22, 42), (4, 24, 34), (2, 26, 38), (1, 28, 34)] [(33, 3, 15), (7, 3, 23), (7, 3, 27), (7, 3, 39), (7, 3, 43), (13, 3, 53), (13, 3, 57), (7, 4, 57), (6, 8, 53), (1, 8, 57), (13, 15, 27), (13, 15, 43), (6, 16, 57), (7, 32, 53)])) (.leaf 1 [(1, 2, 5), (1, 2, 9), (1, 2, 17), (3, 2, 28), (1, 2, 44), (1, 2, 52), (1, 3, 32), (4, 3, 48), (1, 4, 24), (1, 4, 33), (1, 4, 41), (1, 4, 42), (1, 5, 8), (1, 5, 16), (2, 5, 40), (4, 6, 26), (2, 6, 48), (1, 6, 56), (1, 8, 17), (3, 8, 18), (1, 8, 20), (1, 8, 50), (2, 9, 32), (2, 9, 36), (4, 10, 20), (3, 10, 36), (1, 12, 17), (3, 12, 18), (2, 12, 33), (1, 12, 48), (1, 14, 16), (1, 16, 33), (1, 16, 38), (2, 17, 34), (1, 18, 33), (2, 20, 40), (1, 22, 34), (4, 24, 34), (2, 24, 36), (10, 30, 32)] [(33, 2, 15), (7, 2, 23), (7, 2, 27), (7, 2, 39), (7, 2, 43), (13, 2, 53), (13, 2, 57), (5, 4, 53), (4, 4, 57), (6, 8, 53), (13, 15, 27), (13, 15, 43), (2, 16, 53), (7, 16, 57), (3, 40, 53)])) (.leaf 1 [(1, 1, 12), (1, 1, 20), (2, 1, 32), (3, 1, 36), (4, 2, 8), (1, 2, 9), (1, 2, 44), (2, 2, 56), (1, 3, 4), (2, 3, 16), (6, 4, 10), (1, 4, 26), (1, 4, 42), (3, 5, 24), (2, 5, 40), (7, 6, 48), (1, 8, 17), (2, 8, 37), (6, 8, 54), (1, 9, 32), (3, 9, 36), (1, 10, 20), (3, 10, 56), (3, 12, 17), (3, 12, 34), (3, 14, 16), (4, 14, 48), (4, 16, 32), (1, 16, 33), (1, 16, 36), (1, 17, 28), (6, 18, 33), (2, 18, 38), (2, 19, 34), (5, 20, 40), (1, 22, 32), (4, 24, 32), (1, 33, 34), (1, 34, 52), (1, 50, 52)] [(33, 1, 15), (7, 1, 23), (7, 1, 27), (7, 1, 39), (7, 1, 43), (20, 1, 53), (33, 1, 57), (13, 15, 27), (13, 15, 43), (13, 53, 39), (13, 57, 43), (13, 57, 53)])) (.leaf 1 [(2, 1, 8), (1, 1, 10), (1, 1, 20), (4, 1, 32), (1, 1, 34), (1, 1, 48), (2, 2, 4), (4, 2, 16), (1, 2, 44), (1, 2, 52), (1, 3, 4), (7, 4, 16), (2, 4, 24), (1, 4, 26), (1, 5, 8), (4, 5, 40), (2, 6, 24), (2, 6, 40), (1, 6, 48), (4, 6, 56), (1, 8, 17), (1, 8, 22), (5, 8, 32), (3, 8, 54), (7, 9, 20), (5, 10, 48), (1, 10, 54), (3, 12, 33), (1, 12, 38), (1, 12, 42), (1, 14, 16), (1, 17, 18), (3, 17, 34), (4, 18, 33), (6, 18, 36), (5, 20, 40), (1, 20, 50), (3, 24, 32), (3, 28, 34), (1, 33, 36), (1, 33, 40)] [(33, 0, 15), (7, 0, 23), (7, 0, 27), (7, 0, 39), (7, 0, 43), (20, 0, 53), (33, 0, 57), (13, 15, 27), (13, 15, 43), (13, 53, 39), (13, 57, 43), (13, 57, 53)]) },
  { G := [15, 23, 27, 39, 43, 53, 58], ws := [3, 3, 2, 2, 2, 2], al := 2, be := 14, c := .split 0 (.split 1 (.split 2 (.leaf 1 [(2, 3, 18), (2, 5, 6), (4, 12, 34), (2, 18, 36), (2, 44, 48)] [(6, 4, 15), (4, 4, 23), (2, 5, 23), (2, 6, 27), (2, 8, 23), (6, 8, 27), (2, 8, 53), (4, 9, 53), (4, 10, 43), (2, 12, 58), (8, 16, 39), (2, 16, 43), (4, 17, 53), (6, 20, 58), (6, 24, 15), (2, 28, 53), (10, 32, 15), (2, 33, 39), (2, 33, 43), (4, 36, 39), (6, 40, 27), (4, 48, 58), (2, 52, 23), (2, 56, 27)]) (.leaf 1 [(2, 2, 12), (2, 3, 32), (2, 5, 6), (2, 5, 24), (2, 6, 40), (2, 8, 52), (2, 9, 10), (2, 9, 36), (2, 10, 20), (2, 12, 34), (2, 14, 16), (2, 17, 18), (2, 17, 28), (2, 18, 36), (2, 20, 34), (4, 24, 33)] [(26, 2, 15), (6, 2, 23), (6, 2, 27), (6, 2, 39), (6, 2, 43), (10, 2, 53), (14, 2, 58), (4, 4, 53), (6, 4, 58), (8, 8, 53), (10, 15, 27), (10, 15, 43), (2, 44, 58), (10, 58, 43)])) (.leaf 1 [(2, 1, 2), (1, 1, 6), (2, 1, 12), (1, 1, 28), (2, 1, 32), (1, 2, 5), (2, 2, 9), (2, 2, 33), (1, 2, 52), (4, 3, 48), (3, 5, 24), (1, 6, 20), (2, 6, 48), (2, 9, 36), (4, 10, 20), (4, 12, 34), (2, 13, 32), (3, 17, 18), (1, 17, 56), (1, 18, 33), (1, 19, 32), (1, 20, 40), (1, 22, 32), (3, 24, 33), (1, 28, 56)] [(26, 1, 15), (6, 1, 23), (6, 1, 27), (6, 1, 39), (6, 1, 43), (14, 1, 53), (10, 1, 58), (8, 4, 58), (1, 8, 53), (10, 15, 27), (10, 15, 43), (4, 16, 58), (5, 40, 53), (2, 44, 53), (10, 53, 39)])) (.leaf 1 [(2, 1, 2), (2, 1, 6), (2, 1, 18), (2, 1, 28), (2, 2, 9), (4, 2, 49), (2, 3, 32), (2, 3, 48), (2, 5, 40), (2, 5, 44), (2, 6, 24), (2, 9, 20), (4, 10, 36), (2, 12, 18), (4, 17, 32), (4, 20, 34), (4, 24, 33), (2, 36, 56)] [(26, 0, 15), (6, 0, 23), (6, 0, 27), (6, 0, 39), (6, 0, 43), (14, 0, 53), (14, 0, 58), (8, 4, 58), (8, 8, 53), (10, 15, 27), (10, 15, 43), (10, 53, 39), (10, 58, 43)]) },
  { G := [15, 23, 27, 39, 43, 53, 60], ws := [1, 1, 1, 1, 1, 1], al := 2, be := 6, c := .split 0 (.split 1 (.leaf 1 [(2, 5, 40), (2, 9, 20), (2, 24, 33)] [(2, 2, 15), (2, 2, 23), (2, 3, 27), (2, 4, 27), (2, 4, 60), (2, 6, 60), (2, 8, 43), (2, 8, 53), (2, 10, 60), (2, 12, 23), (2, 16, 39), (2, 16, 43), (2, 17, 60), (2, 18, 43), (4, 32, 15), (2, 34, 39), (2, 36, 53), (2, 48, 23)]) (.leaf 1 [(2, 3, 48), (2, 5, 24), (2, 6, 40), (2, 8, 34), (2, 9, 32), (2, 10, 20), (2, 12, 33), (2, 16, 41), (2, 16, 42), (2, 18, 36)] [(10, 1, 15), (2, 1, 23), (2, 1, 27), (2, 1, 39), (6, 1, 43), (6, 1, 53), (4, 1, 60), (4, 2, 60), (2, 4, 60), (4, 15, 27), (4, 15, 43), (4, 43, 27), (4, 53, 39)])) (.leaf 1 [(2, 3, 48), (2, 5, 40), (2, 6, 48), (2, 8, 16), (2, 8, 17), (2, 9, 20), (2, 10, 36), (2, 12, 18), (2, 16, 32), (2, 24, 33), (2, 24, 34), (2, 25, 32)] [(10, 0, 15), (2, 0, 23), (2, 0, 27), (2, 0, 39), (6, 0, 43), (6, 0, 53), (6, 0, 60), (4, 2, 60), (4, 15, 27), (4, 15, 43), (4, 43, 27), (4, 53, 39), (4, 60, 53)]) },
  { G := [15, 23, 27, 39, 45, 54, 57], ws := [2, 2, 2, 1, 2, 2], al := 2, be := 11, c := .split 0 (.split 1 (.split 2 (.split 3 (.leaf 2 [(2, 4, 17), (2, 9, 28), (2, 10, 33), (2, 12, 17), (2, 14, 24), (2, 16, 36), (2, 17, 33), (2, 18, 48), (1, 24, 36), (2, 41, 42), (2, 44, 56)] [(10, 4, 23), (2, 4, 27), (6, 5, 27), (6, 6, 27), (4, 8, 45), (8, 8, 54), (6, 8, 57), (6, 9, 27), (2, 9, 39), (6, 10, 54), (2, 10, 57), (2, 11, 57), (6, 12, 15), (2, 12, 45), (2, 13, 57), (12, 16, 39), (4, 18, 54), (3, 20, 45), (3, 20, 54), (7, 24, 45), (2, 25, 45), (2, 26, 57), (2, 32, 15), (6, 32, 23), (4, 32, 27), (2, 32, 39), (2, 33, 39), (6, 34, 39), (3, 36, 54), (10, 40, 15), (4, 48, 27)]) (.leaf 1 [(3, 3, 16), (1, 3, 32), (2, 3, 40), (3, 3, 48), (1, 4, 18), (1, 4, 34), (1, 5, 16), (1, 5, 32), (3, 6, 24), (1, 11, 41), (1, 12, 25), (1, 12, 34), (1, 12, 56), (1, 13, 16), (1, 14, 40), (1, 16, 34), (1, 16, 36), (1, 17, 32), (2, 17, 36), (2, 18, 40), (2, 19, 32), (3, 20, 33), (1, 24, 44), (1, 26, 32)] [(10, 3, 15), (5, 3, 23), (3, 3, 27), (5, 3, 39), (7, 3, 45), (9, 3, 54), (7, 3, 57), (4, 4, 54), (2, 8, 54), (6, 8, 57), (5, 9, 45), (4, 10, 54), (1, 12, 45), (7, 15, 27), (3, 45, 57), (4, 57, 45)])) (.leaf 1 [(1, 2, 5), (2, 2, 17), (2, 2, 24), (2, 2, 32), (1, 2, 33), (3, 3, 48), (1, 4, 17), (1, 5, 36), (1, 5, 52), (1, 6, 16), (1, 6, 32), (1, 6, 40), (2, 9, 20), (1, 9, 28), (2, 9, 34), (1, 10, 36), (3, 12, 18), (2, 12, 56), (1, 14, 40), (1, 16, 33), (2, 16, 34), (1, 16, 36), (1, 16, 44), (1, 19, 34), (1, 20, 32), (1, 24, 40), (1, 25, 32), (3, 26, 32), (1, 41, 42)] [(10, 2, 15), (5, 2, 23), (3, 2, 27), (5, 2, 39), (7, 2, 45), (14, 2, 54), (7, 2, 57), (3, 4, 45), (3, 4, 57), (7, 8, 54), (2, 8, 57), (1, 13, 57), (7, 15, 27), (1, 16, 45), (2, 24, 45), (9, 54, 39)])) (.leaf 1 [(2, 1, 4), (1, 1, 6), (2, 1, 18), (1, 1, 42), (1, 2, 16), (1, 2, 41), (3, 3, 32), (1, 4, 17), (1, 4, 25), (1, 4, 26), (1, 5, 28), (1, 5, 32), (3, 5, 48), (1, 6, 16), (1, 6, 32), (1, 9, 20), (2, 10, 12), (2, 10, 20), (1, 10, 56), (1, 11, 40), (2, 12, 56), (3, 14, 40), (1, 16, 33), (1, 16, 34), (2, 16, 35), (1, 16, 36), (2, 17, 36), (2, 18, 33), (1, 19, 32), (1, 24, 32), (2, 24, 34), (1, 24, 40), (1, 24, 44)] [(17, 1, 15), (5, 1, 23), (3, 1, 27), (5, 1, 39), (3, 1, 45), (9, 1, 54), (17, 1, 57), (5, 2, 54), (7, 8, 54), (7, 15, 27), (7, 15, 45), (7, 57, 27), (7, 57, 45)])) (.leaf 1 [(1, 1, 4), (1, 1, 6), (2, 1, 34), (1, 1, 36), (2, 1, 52), (2, 2, 17), (1, 2, 44), (2, 3, 40), (1, 3, 48), (1, 4, 9), (2, 4, 10), (1, 4, 24), (1, 4, 25), (1, 4, 56), (1, 5, 17), (3, 5, 48), (1, 6, 16), (1, 6, 32), (2, 10, 20), (1, 11, 41), (2, 13, 24), (1, 14, 24), (2, 14, 32), (1, 16, 32), (1, 16, 33), (1, 16, 34), (1, 16, 35), (2, 16, 36), (2, 18, 33), (1, 18, 40), (1, 19, 32), (1, 20, 32), (1, 24, 42), (1, 26, 32), (2, 28, 40)] [(17, 0, 15), (5, 0, 23), (3, 0, 27), (5, 0, 39), (3, 0, 45), (14, 0, 54), (17, 0, 57), (2, 8, 54), (5, 12, 54), (7, 15, 27), (7, 15, 45), (9, 54, 39), (7, 57, 27), (7, 57, 45)]) },
  { G := [15, 23, 27, 39, 45, 57, 58], ws := [2, 2, 1, 2, 2, 2], al := 2, be := 11, c := .split 0 (.split 1 (.split 2 (.split 3 (.leaf 2 [(2, 6, 28), (4, 10, 20), (2, 14, 34), (2, 17, 32), (1, 18, 48), (2, 20, 34), (4, 20, 40), (2, 34, 40), (2, 38, 52)] [(4, 4, 23), (4, 4, 27), (6, 4, 39), (4, 4, 45), (2, 5, 45), (8, 5, 57), (4, 6, 15), (2, 6, 45), (2, 6, 58), (2, 7, 23), (4, 8, 27), (10, 8, 57), (6, 9, 27), (2, 10, 57), (10, 12, 23), (2, 13, 15), (12, 16, 39), (2, 16, 58), (4, 17, 58), (1, 18, 57), (4, 18, 58), (2, 21, 45), (2, 22, 58), (2, 24, 45), (4, 24, 58), (12, 32, 15), (6, 33, 27), (10, 36, 58), (2, 37, 23), (2, 44, 57), (5, 48, 27)]) (.leaf 1 [(2, 3, 8), (1, 3, 16), (2, 3, 17), (1, 3, 32), (3, 3, 40), (1, 3, 42), (3, 3, 48), (1, 5, 28), (1, 5, 52), (1, 9, 16), (1, 9, 32), (2, 10, 32), (1, 11, 32), (1, 12, 17), (2, 12, 18), (1, 12, 34), (1, 12, 38), (1, 13, 20), (1, 14, 20), (1, 16, 33), (1, 18, 32), (2, 19, 33), (2, 20, 34), (1, 20, 37), (1, 21, 36), (3, 24, 36)] [(10, 3, 15), (3, 3, 23), (5, 3, 27), (10, 3, 39), (7, 3, 45), (9, 3, 58), (7, 4, 57), (2, 4, 58), (3, 5, 45), (4, 6, 58), (5, 8, 58), (1, 9, 57), (7, 15, 27), (4, 16, 57), (7, 39, 23)])) (.leaf 1 [(1, 2, 17), (2, 2, 41), (1, 2, 44), (1, 3, 8), (1, 3, 32), (1, 3, 50), (1, 5, 24), (1, 5, 36), (1, 5, 48), (2, 6, 24), (2, 6, 40), (1, 6, 48), (1, 8, 17), (1, 8, 18), (1, 8, 21), (3, 9, 32), (2, 10, 33), (1, 10, 34), (2, 12, 52), (1, 13, 16), (1, 14, 22), (2, 16, 34), (1, 16, 38), (1, 16, 40), (1, 17, 32), (1, 18, 33), (1, 18, 36), (1, 20, 36), (2, 20, 37), (1, 28, 48)] [(10, 2, 15), (3, 2, 23), (5, 2, 27), (10, 2, 39), (7, 2, 45), (9, 2, 57), (5, 2, 58), (7, 4, 57), (2, 4, 58), (1, 5, 45), (3, 8, 57), (3, 12, 58), (7, 15, 27), (2, 16, 57), (2, 20, 58), (2, 32, 45), (7, 39, 23)])) (.leaf 1 [(1, 1, 2), (1, 1, 10), (1, 1, 12), (1, 1, 18), (1, 1, 42), (2, 1, 48), (2, 2, 32), (1, 2, 33), (1, 2, 48), (2, 3, 40), (2, 3, 49), (1, 5, 24), (1, 5, 52), (1, 6, 40), (1, 6, 44), (3, 6, 52), (1, 8, 18), (1, 8, 32), (1, 8, 33), (1, 8, 52), (1, 9, 16), (2, 9, 34), (2, 10, 32), (1, 12, 18), (1, 12, 22), (1, 12, 38), (2, 13, 20), (1, 14, 16), (1, 16, 33), (4, 16, 36), (3, 17, 34), (1, 20, 37), (1, 21, 32), (1, 24, 36), (1, 24, 40), (1, 28, 32)] [(17, 1, 15), (3, 1, 23), (5, 1, 27), (10, 1, 39), (3, 1, 45), (12, 1, 57), (9, 1, 58), (2, 2, 58), (5, 4, 58), (3, 8, 58), (7, 15, 27), (7, 15, 45), (2, 20, 58), (7, 39, 23), (7, 57, 45)])) (.leaf 1 [(2, 1, 2), (1, 1, 34), (2, 1, 40), (1, 2, 17), (4, 2, 41), (3, 3, 16), (2, 3, 48), (3, 5, 24), (1, 5, 36), (1, 6, 16), (1, 6, 44), (1, 6, 52), (1, 8, 16), (1, 8, 17), (1, 8, 20), (3, 8, 33), (1, 8, 38), (1, 9, 10), (1, 9, 34), (1, 10, 16), (1, 10, 32), (3, 12, 18), (1, 14, 36), (1, 16, 34), (1, 17, 48), (3, 19, 32), (2, 20, 37), (1, 20, 40), (1, 21, 36), (2, 22, 32), (1, 24, 32), (2, 28, 36)] [(17, 0, 15), (3, 0, 23), (5, 0, 27), (10, 0, 39), (3, 0, 45), (12, 0, 57), (14, 0, 58), (7, 4, 58), (7, 15, 27), (7, 15, 45), (7, 39, 23), (7, 57, 45), (9, 58, 57)]) },
  { G := [15, 23, 27, 39, 45, 58, 60], ws := [1, 1, 1, 1, 1, 1], al := 2, be := 6, c := .split 0 (.split 1 (.leaf 1 [(2, 6, 48), (1, 9, 20), (1, 10, 36), (2, 24, 33)] [(2, 2, 23), (2, 2, 27), (2, 3, 39), (2, 4, 45), (2, 4, 60), (2, 5, 60), (4, 8, 58), (1, 9, 60), (1, 10, 60), (2, 12, 15), (4, 16, 15), (2, 17, 39), (2, 18, 60), (1, 20, 45), (4, 32, 15), (2, 34, 23), (1, 36, 58), (2, 40, 27), (2, 58, 27)]) (.leaf 1 [(2, 1, 36), (2, 3, 40), (2, 4, 18), (2, 4, 42), (2, 6, 16), (2, 8, 22), (2, 9, 20), (2, 10, 32), (2, 17, 34), (2, 22, 32), (2, 24, 33), (2, 37, 48)] [(10, 1, 15), (2, 1, 23), (2, 1, 27), (6, 1, 39), (2, 1, 45), (4, 1, 58), (4, 1, 60), (4, 2, 60), (2, 8, 58), (2, 12, 60), (4, 15, 27), (4, 15, 45), (4, 39, 23)])) (.leaf 1 [(2, 1, 10), (2, 2, 16), (2, 3, 48), (2, 5, 48), (2, 6, 40), (2, 9, 20), (2, 11, 32), (2, 12, 18), (2, 16, 32), (2, 17, 34), (2, 18, 36), (2, 24, 33)] [(10, 0, 15), (2, 0, 23), (2, 0, 27), (6, 0, 39), (2, 0, 45), (6, 0, 58), (10, 0, 60), (4, 15, 27), (4, 15, 45), (4, 39, 23), (4, 58, 27), (4, 60, 45), (4, 60, 58)]) },
  { G := [15, 23, 27, 39, 57, 58, 60], ws := [1, 1, 1, 1, 1, 1], al := 2, be := 6, c := .split 0 (.split 1 (.leaf 1 [(2, 6, 48), (2, 10, 36), (2, 12, 33)] [(2, 2, 15), (2, 2, 27), (2, 3, 39), (4, 4, 57), (2, 5, 23), (4, 8, 58), (2, 9, 58), (4, 16, 15), (2, 17, 39), (2, 18, 60), (2, 20, 60), (2, 24, 57), (4, 32, 15), (2, 34, 23), (2, 40, 27), (2, 58, 60)]) (.leaf 1 [(1, 1, 28), (2, 1, 36), (1, 2, 20), (1, 2, 44), (2, 4, 26), (1, 4, 40), (1, 4, 41), (1, 5, 24), (1, 5, 41), (1, 6, 32), (1, 6, 48), (2, 8, 18), (1, 8, 38), (2, 9, 32), (2, 10, 33), (1, 12, 16), (2, 16, 37), (2, 17, 34), (1, 22, 32)] [(10, 1, 15), (2, 1, 23), (2, 1, 27), (6, 1, 39), (2, 1, 57), (4, 1, 58), (4, 1, 60), (2, 2, 60), (1, 8, 58), (1, 12, 60), (4, 15, 27), (4, 15, 39), (1, 20, 58), (1, 24, 58), (4, 39, 23), (1, 40, 58), (1, 48, 60), (1, 58, 60)])) (.leaf 1 [(2, 3, 48), (2, 4, 9), (2, 5, 24), (2, 6, 40), (2, 10, 33), (2, 12, 18), (2, 13, 32), (2, 17, 36), (2, 20, 34)] [(10, 0, 15), (2, 0, 23), (2, 0, 27), (6, 0, 39), (2, 0, 57), (6, 0, 58), (10, 0, 60), (4, 15, 27), (4, 15, 39), (4, 39, 23), (4, 58, 57), (4, 60, 57), (4, 60, 58)]) },
  { G := [15, 23, 27, 45, 46, 53, 54], ws := [2, 2, 2, 2, 2, 1], al := 2, be := 11, c := .split 0 (.split 1 (.split 2 (.split 3 (.leaf 1 [(1, 6, 16), (1, 9, 10), (1, 17, 18), (2, 17, 34), (3, 24, 33), (1, 34, 49), (1, 35, 41)] [(5, 4, 15), (2, 4, 23), (1, 5, 23), (2, 5, 53), (2, 6, 23), (1, 8, 53), (5, 8, 54), (2, 9, 23), (2, 10, 23), (3, 12, 23), (2, 16, 15), (3, 16, 27), (1, 16, 53), (2, 18, 27), (1, 20, 45), (2, 20, 54), (7, 32, 15), (2, 32, 23), (2, 33, 27), (2, 34, 46), (3, 36, 23), (2, 36, 45), (1, 37, 45), (1, 38, 54), (2, 40, 27), (3, 40, 53), (1, 42, 46), (1, 44, 54), (2, 48, 23), (3, 48, 27), (1, 50, 46), (1, 52, 45), (1, 56, 45)]) (.leaf 1 [(1, 3, 4), (1, 3, 8), (1, 3, 16), (3, 3, 36), (3, 3, 40), (3, 3, 48), (1, 4, 17), (1, 4, 18), (1, 5, 9), (2, 5, 24), (1, 6, 8), (1, 8, 17), (1, 8, 18), (1, 8, 50), (1, 9, 48), (2, 10, 20), (1, 12, 16), (1, 12, 17), (1, 12, 18), (1, 16, 41), (1, 16, 42), (1, 16, 44), (1, 36, 56), (1, 40, 49), (1, 40, 52)] [(14, 3, 15), (5, 3, 23), (5, 3, 27), (7, 3, 46), (7, 3, 54), (3, 4, 46), (1, 4, 53), (2, 6, 54), (2, 8, 54), (9, 15, 27), (2, 16, 45), (6, 32, 27), (1, 32, 45), (2, 32, 53), (5, 33, 45), (4, 34, 54), (1, 35, 27), (1, 36, 54), (1, 37, 45), (1, 38, 54), (4, 45, 53), (5, 54, 46)])) (.leaf 1 [(1, 2, 9), (1, 2, 17), (1, 2, 28), (1, 3, 4), (1, 3, 36), (1, 3, 40), (1, 4, 9), (1, 4, 26), (3, 5, 16), (1, 6, 8), (1, 6, 16), (1, 6, 24), (1, 8, 17), (2, 8, 20), (2, 8, 21), (1, 8, 50), (1, 9, 56), (2, 10, 16), (1, 10, 48), (1, 12, 17), (2, 12, 18), (1, 16, 41), (1, 18, 33), (1, 20, 40), (1, 24, 33), (1, 24, 34), (1, 33, 34), (1, 33, 38), (1, 33, 48), (1, 34, 37), (2, 34, 49), (1, 35, 40), (1, 35, 42), (1, 40, 52), (1, 44, 48)] [(14, 2, 15), (5, 2, 23), (5, 2, 27), (7, 2, 45), (3, 2, 46), (7, 2, 53), (10, 2, 54), (3, 4, 45), (1, 4, 53), (9, 15, 27), (7, 32, 27), (2, 32, 53), (4, 36, 53), (1, 40, 53), (2, 48, 45), (4, 53, 45), (7, 54, 46)])) (.leaf 1 [(1, 1, 4), (1, 1, 6), (1, 1, 10), (1, 1, 24), (1, 2, 28), (1, 2, 37), (1, 3, 16), (2, 3, 48), (1, 4, 9), (1, 4, 17), (3, 4, 26), (4, 5, 24), (1, 6, 8), (1, 6, 16), (2, 8, 16), (2, 8, 18), (2, 8, 20), (2, 9, 34), (2, 10, 16), (1, 12, 17), (1, 12, 18), (1, 12, 48), (1, 16, 42), (1, 17, 40), (1, 20, 40), (1, 33, 38), (1, 33, 50), (1, 33, 56), (1, 34, 41), (2, 34, 48), (1, 35, 36), (1, 40, 49), (2, 40, 50), (1, 44, 52)] [(14, 1, 15), (5, 1, 23), (5, 1, 27), (3, 1, 45), (7, 1, 46), (10, 1, 53), (7, 1, 54), (3, 2, 46), (2, 2, 54), (1, 4, 54), (9, 15, 27), (6, 32, 27), (3, 32, 54), (1, 33, 27), (4, 36, 54), (7, 53, 45), (7, 54, 46)])) (.leaf 1 [(1, 1, 4), (1, 1, 8), (1, 1, 12), (1, 1, 18), (1, 1, 38), (1, 2, 5), (1, 2, 12), (2, 2, 16), (2, 2, 41), (1, 2, 49), (1, 3, 10), (2, 3, 36), (3, 4, 26), (1, 5, 16), (2, 5, 24), (1, 6, 16), (2, 6, 24), (1, 8, 16), (4, 8, 18), (1, 8, 33), (1, 9, 16), (3, 9, 20), (2, 10, 48), (1, 12, 16), (3, 17, 40), (1, 33, 34), (1, 33, 42), (2, 35, 48), (1, 36, 56), (1, 40, 50), (1, 40, 52), (1, 44, 48)] [(21, 0, 15), (5, 0, 23), (5, 0, 27), (3, 0, 45), (3, 0, 46), (10, 0, 53), (17, 0, 54), (9, 15, 27), (7, 15, 46), (3, 32, 27), (4, 34, 27), (7, 53, 45), (7, 54, 46), (7, 54, 53)]) },
  { G := [15, 23, 27, 45, 46, 53, 58], ws := [1, 1, 1, 1, 1, 1], al := 2, be := 6, c := .split 0 (.split 1 (.leaf 1 [(2, 6, 48), (2, 20, 40), (2, 24, 33)] [(2, 2, 23), (2, 2, 27), (2, 3, 53), (4, 4, 58), (2, 5, 45), (4, 8, 53), (2, 9, 58), (2, 10, 58), (2, 12, 15), (4, 16, 15), (2, 17, 53), (2, 18, 58), (4, 32, 15), (2, 34, 23), (2, 36, 46), (2, 58, 27)]) (.leaf 1 [(1, 1, 6), (1, 1, 32), (1, 2, 36), (1, 3, 36), (1, 3, 49), (2, 5, 24), (1, 6, 34), (1, 7, 32), (2, 9, 48), (2, 10, 33), (2, 12, 18), (1, 16, 33), (2, 16, 38), (1, 17, 34), (2, 20, 40)] [(6, 1, 15), (2, 1, 23), (2, 1, 27), (2, 1, 45), (4, 1, 46), (10, 1, 53), (4, 1, 58), (1, 2, 46), (2, 2, 58), (4, 4, 58), (1, 8, 46), (4, 15, 27), (4, 53, 23), (4, 53, 45)])) (.leaf 1 [(2, 1, 16), (2, 2, 49), (2, 3, 36), (2, 4, 18), (2, 4, 56), (2, 6, 48), (2, 8, 17), (2, 9, 34), (2, 10, 22), (2, 12, 17), (2, 16, 33), (2, 20, 40), (2, 24, 32), (2, 25, 32)] [(10, 0, 15), (2, 0, 23), (2, 0, 27), (2, 0, 45), (2, 0, 46), (10, 0, 53), (10, 0, 58), (4, 15, 27), (4, 15, 46), (4, 53, 23), (4, 53, 45), (4, 58, 27), (4, 58, 46)]) },
  { G := [15, 23, 27, 45, 53, 58, 60], ws := [1, 1, 1, 1, 1, 1], al := 2, be := 6, c := .split 0 (.split 1 (.leaf 1 [(2, 6, 48), (2, 10, 36), (2, 24, 33)] [(2, 2, 23), (2, 2, 27), (2, 3, 53), (2, 4, 45), (2, 4, 53), (2, 5, 60), (2, 8, 53), (2, 8, 58), (2, 9, 58), (2, 12, 15), (4, 16, 15), (2, 17, 58), (2, 18, 60), (2, 20, 58), (4, 32, 15), (2, 34, 23), (2, 40, 60)]) (.leaf 1 [(2, 1, 42), (2, 2, 8), (2, 3, 36), (2, 5, 24), (2, 6, 40), (2, 9, 48), (2, 10, 16), (2, 10, 32), (2, 12, 26), (2, 18, 33), (2, 20, 34)] [(10, 1, 15), (2, 1, 23), (2, 1, 27), (2, 1, 45), (6, 1, 53), (4, 1, 58), (4, 1, 60), (2, 2, 60), (2, 4, 58), (2, 4, 60), (2, 8, 58), (4, 15, 27), (4, 15, 45), (4, 53, 23)])) (.leaf 1 [(2, 1, 2), (2, 3, 40), (2, 3, 48), (2, 5, 34), (2, 6, 40), (2, 8, 32), (2, 10, 20), (2, 12, 17), (2, 18, 36), (2, 24, 33)] [(10, 0, 15), (2, 0, 23), (2, 0, 27), (2, 0, 45), (6, 0, 53), (6, 0, 58), (10, 0, 60), (4, 15, 27), (4, 15, 45), (4, 53, 23), (4, 58, 27), (4, 60, 53), (4, 60, 58)]) }
]

private theorem conf_0_ok : (CS[0]!).ok 6 = true := by decide +kernel
private theorem conf_1_ok : (CS[1]!).ok 6 = true := by decide +kernel
private theorem conf_2_ok : (CS[2]!).ok 6 = true := by decide +kernel
private theorem conf_3_ok : (CS[3]!).ok 6 = true := by decide +kernel
private theorem conf_4_ok : (CS[4]!).ok 6 = true := by decide +kernel
private theorem conf_5_ok : (CS[5]!).ok 6 = true := by decide +kernel
private theorem conf_6_ok : (CS[6]!).ok 6 = true := by decide +kernel
private theorem conf_7_ok : (CS[7]!).ok 6 = true := by decide +kernel
private theorem conf_8_ok : (CS[8]!).ok 6 = true := by decide +kernel
private theorem conf_9_ok : (CS[9]!).ok 6 = true := by decide +kernel
private theorem conf_10_ok : (CS[10]!).ok 6 = true := by decide +kernel
private theorem conf_11_ok : (CS[11]!).ok 6 = true := by decide +kernel
private theorem conf_12_ok : (CS[12]!).ok 6 = true := by decide +kernel
private theorem conf_13_ok : (CS[13]!).ok 6 = true := by decide +kernel
private theorem conf_14_ok : (CS[14]!).ok 6 = true := by decide +kernel
private theorem conf_15_ok : (CS[15]!).ok 6 = true := by decide +kernel
private theorem conf_16_ok : (CS[16]!).ok 6 = true := by decide +kernel
private theorem conf_17_ok : (CS[17]!).ok 6 = true := by decide +kernel
private theorem conf_18_ok : (CS[18]!).ok 6 = true := by decide +kernel
private theorem conf_19_ok : (CS[19]!).ok 6 = true := by decide +kernel
private theorem conf_20_ok : (CS[20]!).ok 6 = true := by decide +kernel
private theorem conf_21_ok : (CS[21]!).ok 6 = true := by decide +kernel
private theorem conf_22_ok : (CS[22]!).ok 6 = true := by decide +kernel
private theorem conf_23_ok : (CS[23]!).ok 6 = true := by decide +kernel
private theorem CS_ok : ∀ c ∈ CS, c.ok 6 = true := by
  intro c hc; simp only [CS, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact conf_0_ok
  · exact conf_1_ok
  · exact conf_2_ok
  · exact conf_3_ok
  · exact conf_4_ok
  · exact conf_5_ok
  · exact conf_6_ok
  · exact conf_7_ok
  · exact conf_8_ok
  · exact conf_9_ok
  · exact conf_10_ok
  · exact conf_11_ok
  · exact conf_12_ok
  · exact conf_13_ok
  · exact conf_14_ok
  · exact conf_15_ok
  · exact conf_16_ok
  · exact conf_17_ok
  · exact conf_18_ok
  · exact conf_19_ok
  · exact conf_20_ok
  · exact conf_21_ok
  · exact conf_22_ok
  · exact conf_23_ok

def tbl_0 : List ℕ := [
  44790, 44760, 44725, 43710, 43680, 43645, 91446, 91441, 91406, 44550, 44515, 42450, 91266, 91261, 42390, 42355,
  91191, 44300, 90006, 41160, 91046, 41130, 91011, 41060, 90001, 89786, 39865, 88491, 39835, 39800, 43260, 43225,
  42180, 42145, 89896, 43010, 40920, 89716, 40850, 88456, 39625, 39590, 41715, 40635, 39375, 138102, 184758, 231414,
  278070, 324726, 277890, 324546, 371382, 184728, 276990, 231384, 324696, 277680, 371352, 324336, 323646, 323616, 418038, 464694,
  511350, 511320, 137022, 183678, 276630, 323286, 370302, 183648, 276420, 370272, 323076, 463614, 510270, 510240, 461754, 460674,
  558006, 184518, 275730, 277650, 371142, 231174, 324486, 324306, 322386, 464514, 511170, 322326, 417858, 511110, 275550, 322206,
  135762, 182418, 369042, 463044, 275130, 462354, 460884, 368982, 509010, 557826, 182358, 321786, 508950, 464304, 321096, 510960,
  321066, 510930, 417648, 276360, 463254, 275100, 462174, 461064, 320916, 134472, 367752, 181128, 367722, 557616, 507720, 320706,
  181098, 507690, 369852, 509910, 368772, 508830, 556566, 509700, 367512, 556356, 507540, 555066, 604662, 604632, 508410, 507330,
  604422, 183228, 229884, 323196, 323016, 322116, 416598, 509820, 182148, 321756, 508740, 320856, 509640, 416388, 320676, 180888,
  507480, 508380, 507300, 603132, 415098
]

private theorem chunk_0_ok : checkPairs CS ((enumSub 3 [30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [15, 23, 27, 29] ++ t)) tbl_0 = true := by decide +kernel

def tbl_1 : List ℕ := [
  178278, 138097, 231409, 324721, 278065, 324541, 277885, 371377, 184693, 323641, 418033, 323581, 511345, 464689, 511285, 276985,
  324661, 231349, 371317, 277465, 324121, 170718, 137017, 323281, 276625, 370297, 183613, 510265, 463609, 510205, 370237, 276205,
  322861, 461539, 558001, 459379, 184483, 322381, 511165, 464509, 417853, 322291, 511075, 275725, 371107, 277435, 324451, 231139,
  324091, 322201, 275545, 162978, 135757, 369037, 462829, 509005, 368947, 557821, 462349, 274915, 459589, 182323, 508915, 321571,
  464089, 510745, 319801, 510715, 319771, 417433, 509905, 369817, 508825, 368737, 556561, 509485, 604657, 554851, 604597, 556141,
  366217, 506245, 508195, 604387, 506035, 463249, 276145, 462169, 274885, 459769, 319621, 557401, 366427, 506425, 366457, 133177,
  179833, 319411, 506395, 179803, 183193, 416593, 322081, 509785, 323161, 229849, 322801, 182113, 508705, 321541, 509425, 319561,
  416173, 508165, 603097, 506005, 319381, 506185, 179593, 414883, 38310, 224934, 271590, 318246, 271410, 318066, 364902, 224929,
  318241, 271585, 318061, 271405, 364897, 217374, 217369, 209634, 209629, 651318, 403958, 697974, 744630, 791286, 744450, 697969,
  791281, 396183, 791106, 791101, 411518, 316046, 316016, 504830, 504800, 458174, 264030, 310681, 696894, 743550, 790206, 309566,
  689304, 782616, 735960, 837942, 836857, 829262, 884598, 878088, 931254, 310686, 264025, 743190, 696889, 790201, 309536, 836862,
  837937, 822782, 782581, 689269, 735925, 884593, 931249, 878053, 30750, 263670, 310326, 357342, 310321, 263665, 357337, 395968,
  789846, 789841, 497270, 497240, 450614, 883518, 870528, 930174, 883513, 930169, 870493, 977910, 411303, 504615, 504585, 314751,
  314721, 457959, 695634, 742290, 256290, 302941, 788946, 884418, 688014, 837762, 877878, 781326, 835597, 931074, 301791, 734670,
  827967, 742110, 695629, 302946, 256285, 788941, 884413, 835602, 781291, 931069, 837757, 687979, 877843, 301761, 815007, 734635,
  403528, 256110, 302761, 788766, 302766, 256105, 788761, 23010, 349602, 349597, 882258, 882253, 977730, 489495, 862758, 928909,
  489465, 928914, 862723, 442839, 883158, 883153, 882078, 882073, 976470, 1024566, 1017596, 1071222, 872408, 1071042, 1017416, 871328,
  1024386, 872403, 871323, 496840, 680244, 836502, 870108, 835422, 773521, 929809, 489280, 862548, 928729, 1009826, 1070142, 864638,
  1002051, 573557, 1117878, 1068882, 1117698, 1116433, 856863, 496810, 773556, 835417, 929814, 836497, 680209, 870073, 489250, 928734,
  862513, 1069782, 1009646, 863558, 1068702, 1116438, 1117693, 1001871, 1117873, 565787, 855783, 306976, 306946, 450184, 300496, 726900,
  820192, 300466, 813712, 726865, 442624, 1023126, 864628, 863548, 856858, 855778
]

private theorem chunk_1_ok : checkPairs CS ((enumSub 4 [30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [15, 23, 27] ++ t)) tbl_1 = true := by decide +kernel

def tbl_2 : List ℕ := [
  178248, 178213, 417998, 323606, 323576, 511310, 511280, 464654, 138062, 324686, 231374, 278030, 324326, 371342, 277670, 324656,
  276950, 231344, 371312, 324116, 277460, 170688, 170653, 510230, 510200, 463574, 136982, 323066, 370262, 276410, 370232, 322856,
  276200, 557966, 460244, 459164, 184268, 510950, 321086, 464294, 417638, 510860, 320996, 510740, 464084, 319796, 510680, 417428,
  319736, 509690, 509480, 604622, 604592, 553556, 369602, 507530, 556346, 367442, 556136, 506240, 366182, 604172, 506900, 505820,
  370892, 274430, 277400, 324236, 324056, 230924, 320906, 462824, 507710, 557606, 367652, 274250, 155208, 367742, 134462, 461054,
  459584, 273620, 507620, 181028, 320276, 463034, 319616, 557396, 506420, 366392, 276110, 460874, 459764, 273590, 366452, 179828,
  133172, 506360, 319196, 179768, 182978, 416378, 509570, 320786, 509390, 416168, 319526, 602882, 506870, 505790, 322946, 322766,
  229634, 507410, 180818, 320246, 506150, 319166, 179558, 413588, 38280, 269430, 224904, 318216, 271200, 364872, 317856, 316081,
  411553, 316021, 504865, 458209, 504805, 262950, 309601, 689334, 735990, 782646, 310646, 696864, 790176, 743520, 831462, 829297,
  836822, 878118, 884568, 924774, 318206, 224894, 271550, 317846, 364862, 271190, 217344, 403993, 697944, 791256, 744600, 217334,
  201864, 651288, 201854, 744240, 791246, 697934, 790896, 388443, 790886, 310656, 309541, 823902, 822817, 837902, 263990, 742980,
  790166, 696854, 782576, 735920, 689264, 931214, 884558, 878048, 30720, 263460, 357312, 310116, 497305, 450649, 497245, 870558,
  883488, 917214, 310106, 357302, 263450, 789636, 388228, 789626, 930134, 883478, 870488, 977880, 504435, 411123, 504375, 313491,
  457779, 313431, 694344, 884208, 686754, 877698, 837552, 741000, 248520, 787656, 295166, 780066, 930864, 834302, 733410, 294051,
  826707, 882948, 1024536, 1017811, 873703, 1071192, 882938, 880788, 976260, 880778, 1070832, 871543, 1017451, 873693, 1024176, 871533,
  496660, 678984, 869928, 836292, 1010041, 865933, 1070112, 581297, 994491, 1117848, 834132, 929594, 772226, 854808, 481540, 927434,
  1117488, 1067592, 1116218, 850383, 740820, 884198, 834312, 930854, 779996, 694334, 295176, 787646, 248510, 837542, 877628, 686684,
  807267, 293991, 733340, 403348, 248340, 787476, 294986, 880968, 977520, 880958, 855018, 481755, 927614, 294996, 787466, 248330,
  341832, 15240, 341822, 927624, 481695, 854948, 435099, 496600, 772296, 929604, 834122, 1069572, 863773, 1009681, 1116228, 1067412,
  1117478, 836282, 869858, 678914, 927444, 481480, 854738, 1117838, 994131, 565757, 848223, 305716, 450004, 305656, 725640, 292756,
  818932, 865918, 1022916, 863758, 850378, 805972, 292696, 725570, 434884, 848218
]

private theorem chunk_2_ok : checkPairs CS ((enumSub 4 [30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [15, 23, 29] ++ t)) tbl_2 = true := by decide +kernel

def tbl_3 : List ℕ := [
  38245, 316086, 316056, 411558, 458214, 504870, 504840, 269425, 318181, 224869, 364837, 270985, 317641, 309606, 262945, 735450,
  689329, 782641, 310616, 829302, 831457, 823862, 790141, 696829, 743485, 878113, 924769, 884533, 318176, 269390, 224864, 364832,
  317636, 270980, 309576, 310621, 822822, 823897, 831422, 262910, 735240, 782606, 689294, 790136, 743480, 696824, 924734, 878078,
  884528, 403998, 217309, 791221, 697909, 744565, 217304, 791216, 744560, 697904, 651253, 194089, 194084, 790681, 790676, 380673,
  30685, 450654, 497310, 497280, 357277, 263245, 309901, 870553, 917209, 883453, 357272, 309896, 263240, 917174, 870518, 883448,
  789421, 789416, 380458, 977845, 504225, 504195, 410913, 457569, 312201, 312171, 1024501, 882733, 873918, 1017846, 1064502, 882728,
  872838, 1064322, 1017666, 967230, 879493, 879488, 873903, 872823, 1023961, 883993, 693049, 877483, 685459, 837337, 739705, 930649,
  778771, 833012, 786361, 240745, 287396, 732115, 825417, 286281, 496450, 866148, 1010076, 1056732, 869713, 677689, 836077, 581267,
  1094538, 986751, 929384, 832837, 770966, 1117273, 1116008, 1066297, 847033, 926144, 473770, 842823, 883988, 739525, 930644, 833017,
  778736, 693044, 877448, 837332, 685424, 786356, 287401, 240740, 825387, 732080, 286251, 496420, 865068, 1056552, 1009896, 929389,
  771001, 832832, 1116013, 1117268, 1066117, 869678, 836072, 677654, 1086798, 573497, 986571, 926149, 846998, 473740, 841743, 403138,
  959460, 879673, 879668, 786181, 240565, 287216, 847243, 926324, 473985, 786176, 287221, 240560, 926329, 847208, 473955, 334057,
  334052, 7465, 427329, 449794, 304426, 304396, 866128, 865048, 1022701, 724345, 817642, 284986, 842818, 817612, 724310, 284956,
  841738, 427114
]

private theorem chunk_3_ok : checkPairs CS ((enumSub 4 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [15, 23, 30] ++ t)) tbl_3 = true := by decide +kernel

def tbl_4 : List ℕ := [
  36150, 36120, 36085, 84966, 84961, 84926, 129462, 176118, 268890, 315546, 362742, 176088, 268680, 362712, 315336, 456054,
  502710, 502680, 454014, 452934, 551526, 169638, 129457, 315541, 268885, 362737, 176053, 502705, 456049, 502645, 362677, 268465,
  315121, 453799, 551521, 451639, 29670, 262410, 309066, 356262, 309061, 262405, 356257, 394673, 782106, 782101, 496190, 496160,
  449534, 875958, 869448, 922614, 875953, 922609, 869413, 971430, 169608, 169573, 502670, 502640, 456014, 129422, 315326, 362702,
  268670, 362672, 315116, 268460, 551486, 452504, 451424, 29640, 262200, 356232, 308856, 496225, 449569, 496165, 869478, 875928,
  916134, 308846, 356222, 262190, 781896, 386933, 781886, 922574, 875918, 869408, 971400, 29605, 449574, 496230, 496200, 356197,
  261985, 308641, 869473, 916129, 875893, 356192, 308636, 261980, 916094, 869438, 875888, 781681, 781676, 379163, 971365, 77406,
  77401, 77366, 446244, 445164, 543966, 446029, 543961, 443869, 963870, 543926, 444734, 443654, 963840, 963805, 597927, 597897,
  500655, 500445, 545811, 597687, 499575, 547101, 499155, 547311, 498285, 498075, 360537, 359457, 358197, 590152, 671034, 1001191,
  993416, 860898, 859423, 1111158, 487625, 827262, 1061262, 853338, 1110978, 851648, 826182, 480065, 1060002, 920559, 919479, 1107183,
  764241, 590122, 859638, 860683, 1103388, 1001226, 669739, 985676, 487415, 1047882, 827047, 1110763, 845563, 844088, 920349, 1106973,
  918189, 824887, 1058707, 472295, 762981, 492880, 492670, 538036, 486365, 819492, 1053492, 486155, 1046802, 819277, 530231, 1097908,
  911284, 910204, 903479, 902399, 589912, 852078, 1103208, 852908, 1102993, 844303, 845348, 1105683, 919059, 917979, 993486, 985711,
  661964, 1040142, 479645, 825752, 1058672, 824672, 472085, 755241, 491800, 539326, 491380, 818412, 478805, 1052232, 912574, 1099198,
  910414, 903449, 1039062, 478385, 817982, 523751, 894839, 539536, 490510, 490300, 912784, 911704, 1099408, 817117, 1050937, 471035,
  902369, 1050902, 816902, 470825, 894809, 516191, 352762, 351682, 350422, 764026, 762766, 755026
]

private theorem chunk_4_ok : checkPairs CS ((enumSub 5 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [15, 23] ++ t)) tbl_4 = true := by decide +kernel

def tbl_5 : List ℕ := [
  178038, 178003, 417783, 511095, 511065, 322311, 322281, 464439, 177788, 510915, 417603, 510855, 321051, 464259, 320991, 510705,
  510675, 417393, 464049, 319761, 319731, 604407, 604377, 508395, 508185, 553551, 604167, 507315, 554841, 506895, 555051, 506025,
  505815, 368307, 367227, 365967, 137847, 324471, 324291, 371127, 231159, 277815, 277635, 324441, 371097, 324081, 275655, 231129,
  277425, 508935, 508905, 162918, 162883, 462279, 557751, 321771, 368937, 460239, 368967, 321561, 459159, 135687, 275115, 274905,
  370887, 324231, 324051, 274395, 277395, 230919, 507675, 557571, 320691, 461529, 367647, 507615, 155178, 461019, 181023, 367707,
  459369, 320271, 274035, 134427, 273615, 557361, 506385, 461739, 319401, 366387, 506355, 460659, 366417, 319191, 459729, 179793,
  179763, 274815, 273555, 133137, 601587, 415083, 508095, 506835, 508275, 414873, 505755, 181683, 320571, 319311, 507195, 505935,
  413583, 321651, 180603, 319131, 321471, 320211, 179343, 228339, 38070, 268170, 271170, 364662, 224694, 318006, 317826, 314821,
  504685, 458029, 411373, 314731, 504595, 688074, 734730, 255210, 301861, 781386, 877938, 695574, 831282, 884358, 788886, 828037,
  924594, 302871, 742230, 835527, 504470, 313526, 457814, 411158, 504380, 313436, 686784, 877728, 694314, 884178, 831072, 733440,
  247440, 780096, 294086, 787626, 924384, 826742, 740970, 295131, 834267, 1018021, 874993, 881658, 1024326, 1070982, 874988, 880578,
  1070802, 1024146, 974970, 871753, 871748, 881643, 880563, 1017481, 588857, 671244, 1002481, 994706, 862188, 859453, 1117638, 488920,
  835002, 1068822, 854628, 1117458, 851678, 833922, 481360, 1067562, 928299, 927219, 1114923, 764451, 317991, 317811, 364647, 224679,
  271335, 271155, 697734, 791046, 209574, 396253, 744390, 790866, 201834, 744210, 388478, 651078, 791031, 790851, 209559, 201819,
  697719, 816162, 815077, 302886, 301771, 837687, 930999, 741690, 781281, 884343, 788871, 734625, 877833, 256215, 695559, 687969,
  862818, 255690, 489565, 882198, 349542, 442909, 909474, 22950, 302346, 489475, 788346, 928839, 977670, 302331, 388048, 882183,
  349527, 788331, 862713, 255675, 834282, 930819, 740610, 884163, 779991, 807302, 295146, 837507, 293996, 787611, 877623, 733335,
  694299, 248475, 686679, 855048, 248130, 880938, 481790, 787266, 977490, 927579, 395608, 294771, 880923, 341802, 927594, 435134,
  294786, 15210, 481700, 787251, 341787, 854943, 248115, 1114938, 764556, 1068282, 1067202, 928314, 856213, 1117443, 488830, 833907,
  1001941, 927234, 1117623, 848438, 834987, 481270, 994166, 862083, 854523, 565547, 671139, 717900, 859438, 851668, 297976, 291496,
  1021626, 442264, 811192, 856198, 297886, 804712, 434704, 848428, 291406, 717795
]

private theorem chunk_5_ok : checkPairs CS ((enumSub 4 [30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [15, 27, 29] ++ t)) tbl_5 = true := by decide +kernel

def tbl_6 : List ℕ := [
  38035, 314826, 458034, 504690, 314766, 411378, 504630, 268165, 364627, 270955, 317971, 224659, 317611, 734370, 688069, 301866,
  255205, 781381, 877933, 828042, 788851, 924589, 831277, 695539, 884323, 302841, 816087, 742195, 504260, 457604, 312236, 504200,
  410948, 312176, 875208, 1018056, 1024291, 881443, 1064712, 875198, 873048, 968520, 873038, 1064352, 879283, 1023931, 881433, 1017696,
  879273, 877513, 685489, 883963, 693019, 830857, 732145, 924169, 786331, 825452, 778801, 239665, 286316, 739675, 832977, 287361,
  588827, 859668, 861973, 1102098, 1002516, 669949, 986966, 488710, 1049172, 834787, 1117243, 846853, 844118, 928089, 1114713, 925929,
  832627, 1066267, 473590, 763191, 317961, 364617, 317601, 268095, 224649, 270945, 815082, 816157, 301806, 302851, 831207, 924519,
  733950, 788841, 877863, 781311, 742185, 884313, 255135, 687999, 695529, 791011, 697699, 396258, 209539, 744355, 790651, 791001,
  651043, 790641, 744345, 194059, 380708, 209529, 697689, 194049, 862813, 442914, 349507, 909469, 489570, 255475, 882163, 22915,
  489510, 302131, 909399, 788131, 977635, 349497, 862743, 788121, 302121, 882153, 380278, 255465, 930609, 832987, 883953, 739315,
  778731, 825392, 877443, 786321, 732075, 837297, 287371, 286256, 693009, 685419, 240705, 1114723, 857508, 928099, 1117233, 1048812,
  763261, 1065907, 488650, 1002156, 832617, 1086618, 925939, 841958, 861903, 573287, 846783, 834777, 986606, 473530, 669879, 847273,
  952980, 785971, 926289, 879643, 240355, 474020, 395398, 879633, 287001, 926299, 334027, 427364, 785961, 847203, 334017, 287011,
  473960, 7435, 240345, 859648, 716605, 844108, 442054, 857488, 809902, 296686, 1021411, 283726, 296626, 809842, 841948, 426934,
  716535, 283666
]

private theorem chunk_6_ok : checkPairs CS ((enumSub 4 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [15, 27, 30] ++ t)) tbl_6 = true := by decide +kernel

def tbl_7 : List ℕ := [
  34890, 84786, 84781, 34830, 34795, 84711, 267810, 314466, 128202, 174858, 361482, 455304, 267390, 454794, 453144, 361422,
  501450, 551346, 174798, 314046, 501390, 314461, 267805, 161898, 128197, 361477, 455089, 501445, 361387, 551341, 454789, 267175,
  451849, 174763, 501355, 313831, 402233, 254850, 301501, 781026, 301506, 254845, 781021, 21930, 348522, 348517, 874698, 874693,
  971250, 488415, 861678, 921349, 488385, 921354, 861643, 441759, 501950, 501740, 598142, 598112, 545816, 361832, 499790, 548606,
  359672, 548396, 498500, 358412, 597692, 499160, 498080, 495365, 678774, 868638, 828552, 1008751, 865903, 1062552, 582592, 993201,
  1111368, 826392, 921854, 772016, 853518, 480245, 919694, 1111008, 1060032, 1108478, 850353, 495155, 866118, 1008786, 1055442, 868423,
  677479, 828337, 582562, 1095828, 985461, 921644, 825097, 770756, 1110793, 1108268, 1058737, 845743, 918404, 472475, 842793, 492845,
  492635, 538001, 486400, 819462, 1053282, 486190, 1047012, 819247, 530266, 1097873, 911249, 910169, 903514, 902434, 501375, 501345,
  161838, 161803, 454719, 551271, 314031, 361377, 452499, 361407, 313821, 451419, 128127, 267375, 267165, 861738, 254430, 488485,
  874638, 348462, 441829, 908394, 21870, 301086, 488395, 780606, 921279, 971190, 301071, 386753, 874623, 348447, 780591, 861633,
  254415, 861733, 441834, 348427, 908389, 488490, 254215, 874603, 21835, 488430, 300871, 908319, 780391, 971155, 348417, 861663,
  780381, 300861, 874593, 378983, 254205, 439764, 439549, 956130, 69666, 437604, 536221, 69661, 536226, 436309, 69591, 536151,
  956070, 956035, 436959, 435879, 1105688, 850998, 1095253, 919064, 1095468, 843223, 917984, 582142, 852873, 845313, 1039962, 1058667,
  755276, 993306, 479615, 824667, 985531, 825747, 472055, 661929, 810852, 906094, 911189, 484240, 477725, 1092718, 532846, 1044492,
  902854, 483610, 1037802, 525041, 895049, 477095, 810207, 906304, 809557, 910109, 533056, 904144, 1043197, 482950, 1092928, 469955,
  482530, 1043127, 894989, 517481, 809127, 469535, 346282, 771586, 770326, 344122, 342862, 754846
]

private theorem chunk_7_ok : checkPairs CS ((enumSub 5 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [15, 27] ++ t)) tbl_7 = true := by decide +kernel

def tbl_8 : List ℕ := [
  37820, 457824, 313536, 504480, 313506, 504450, 411168, 457609, 504265, 312241, 504235, 312211, 410953, 875418, 875413, 874338,
  874333, 968730, 1018086, 1024076, 1064742, 880148, 1064562, 1023896, 879068, 1017906, 880143, 879063, 364412, 266870, 270920, 317756,
  317576, 224444, 733080, 877718, 826752, 924374, 787556, 686774, 294096, 780086, 247430, 831062, 884108, 694244, 808347, 295071,
  740900, 877508, 731785, 924164, 825457, 786296, 685484, 883928, 830852, 692984, 778796, 286321, 239660, 832947, 739640, 287331,
  588617, 852108, 1101918, 854198, 1101703, 844333, 846638, 1113423, 926799, 925719, 994776, 987001, 662174, 1041432, 480940, 833492,
  1066232, 832412, 473380, 755451, 364407, 317751, 317571, 266835, 270915, 224439, 826722, 924339, 732870, 877683, 787551, 808382,
  294066, 831027, 295076, 780051, 884103, 740895, 686739, 247395, 694239, 924129, 825427, 877473, 731575, 786291, 832952, 883923,
  778761, 739635, 830817, 286291, 287336, 685449, 692979, 239625, 1113428, 851028, 1093963, 926804, 1094178, 843253, 925724, 580847,
  854163, 846603, 1041252, 1066227, 755486, 994596, 480910, 832407, 986821, 833487, 473350, 662139, 790796, 790616, 790791, 790611,
  650828, 697484, 388488, 744140, 201764, 744135, 380713, 194024, 697479, 201759, 194019, 855038, 435144, 901694, 341732, 901659,
  977420, 786836, 855003, 341727, 786831, 481800, 880868, 247700, 481770, 15140, 294356, 880863, 294351, 380068, 247695, 847268,
  945420, 926259, 785756, 926264, 427369, 333992, 847233, 785751, 333987, 879608, 474025, 240140, 879603, 387628, 286791, 473995,
  286796, 7400, 240135, 852088, 844318, 708830, 851008, 434284, 802132, 843238, 802102, 426724, 708795, 1020116, 288916, 282436,
  288886, 282406
]

private theorem chunk_8_ok : checkPairs CS ((enumSub 4 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [15, 29, 30] ++ t)) tbl_8 = true := by decide +kernel

def tbl_9 : List ℕ := [
  82266, 33600, 84566, 33570, 84531, 33500, 268590, 455514, 267330, 454434, 453504, 313176, 126912, 360192, 173568, 360162,
  551136, 500160, 312966, 173538, 500130, 502165, 362047, 501085, 360967, 548821, 501745, 598177, 547111, 598117, 548401, 358447,
  498505, 500455, 597907, 498295, 495545, 680034, 828762, 868818, 827682, 773311, 922069, 487985, 861258, 920989, 1008536, 1062582,
  864608, 1000761, 574852, 1111398, 1061322, 1111218, 1108693, 856833, 313166, 455084, 500150, 551126, 360092, 266510, 154128, 360182,
  126902, 453494, 451844, 265880, 500060, 173468, 312536, 402053, 247080, 779736, 293726, 873408, 971040, 873398, 853938, 480675,
  920054, 293736, 779726, 247070, 340752, 14160, 340742, 920064, 480615, 853868, 434019, 495125, 865038, 1055262, 1008606, 921649,
  770791, 825092, 1108273, 1110788, 1058377, 868388, 828332, 677444, 1088088, 574792, 985281, 918409, 845708, 472445, 841713, 491765,
  539291, 491345, 818382, 478840, 1052022, 912539, 1099163, 910379, 903454, 1039272, 478420, 817952, 523786, 894874, 500115, 551091,
  312951, 453789, 360087, 500055, 154098, 453459, 173463, 360147, 451629, 312531, 266295, 126867, 265875, 853968, 246870, 873378,
  480710, 779526, 971010, 920019, 394313, 293511, 873363, 340722, 920034, 434054, 293526, 14130, 480620, 779511, 340707, 853863,
  246855, 1106983, 857478, 920359, 1110753, 1047522, 763051, 1058167, 487355, 1000866, 824877, 1087908, 918199, 841928, 860613, 574582,
  845493, 827037, 985316, 472235, 669669, 810822, 906059, 911194, 484205, 477760, 1092683, 532811, 1044282, 902819, 483575, 1038012,
  525076, 895084, 477130, 810177, 853958, 434064, 900614, 340652, 900579, 970940, 779096, 853923, 340647, 779091, 480720, 873308,
  246440, 480690, 14060, 293096, 873303, 293091, 378773, 246435, 432204, 948360, 431774, 431124, 61896, 528446, 948330, 528411,
  948260, 430479, 528456, 61886, 428534, 61851, 428319, 898744, 910289, 801782, 897664, 525496, 1035422, 902729, 1035387, 517691,
  801567, 1085368, 475180, 468665, 474970, 468455, 772666, 338722, 770146, 337642, 762406, 335122
]

private theorem chunk_9_ok : checkPairs CS ((enumSub 5 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [15, 29] ++ t)) tbl_9 = true := by decide +kernel

def tbl_10 : List ℕ := [
  82261, 82046, 32305, 80751, 32275, 32240, 362082, 502170, 361002, 501090, 548826, 501960, 359742, 548616, 499800, 547326,
  598182, 598152, 500670, 499590, 597942, 455509, 268375, 454429, 267115, 452209, 311881, 550921, 358867, 498865, 358897, 125617,
  172273, 311671, 498835, 172243, 495515, 773346, 827677, 922074, 828757, 679999, 868783, 487955, 920994, 861223, 1062042, 1008356,
  863528, 1060962, 1108698, 1111213, 1000581, 1111393, 567082, 855753, 455294, 311876, 550916, 498860, 358832, 268340, 453134, 452204,
  265820, 358892, 172268, 125612, 498800, 311456, 172208, 495305, 772086, 921864, 826382, 1061832, 863743, 1008391, 1108488, 1059672,
  1110998, 828542, 868568, 678704, 919704, 480185, 853448, 1111358, 992841, 567052, 848193, 401843, 959430, 872113, 872108, 778441,
  239305, 285956, 846163, 918764, 472905, 778436, 285961, 239300, 918769, 846128, 472875, 332977, 332972, 6385, 426249, 539501,
  490475, 490265, 912749, 911669, 1099373, 817087, 1050727, 471070, 902374, 1050692, 816872, 470860, 894814, 516226, 550881, 498825,
  453999, 311661, 358827, 498795, 452919, 358857, 311451, 452169, 172233, 172203, 267045, 265785, 125577, 1107198, 764346, 1060542,
  1059462, 920574, 856183, 1110963, 487535, 826167, 1000651, 919494, 1111143, 848408, 827247, 479975, 992876, 860793, 853233, 566842,
  670929, 846193, 952950, 778231, 918729, 872083, 239095, 472940, 394103, 872073, 285741, 918739, 332947, 426284, 778221, 846123,
  332937, 285751, 472880, 6355, 239085, 906269, 809527, 910114, 533021, 904109, 1042987, 482915, 1092893, 469990, 482495, 1042917,
  894994, 517516, 809097, 469570, 846188, 945390, 918699, 778016, 918704, 426289, 332912, 846153, 778011, 332907, 872048, 472945,
  238880, 872043, 386333, 285531, 472915, 285536, 6320, 238875, 898709, 910294, 801752, 897629, 525461, 1035212, 902734, 1035177,
  517726, 801537, 1085333, 475145, 468700, 474935, 468490, 959290, 424429, 424214, 952810, 945250, 520641, 423349, 520676, 54121,
  422919, 520681, 422054, 54116, 421839, 54081, 772486, 771226, 330982, 763486, 329902, 328642
]

private theorem chunk_10_ok : checkPairs CS ((enumSub 5 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [15, 30] ++ t)) tbl_10 = true := by decide +kernel

def tbl_11 : List ℕ := [
  35490, 35455, 34410, 34375, 82121, 35240, 33150, 81941, 33080, 80681, 31855, 31820, 33945, 32865, 31605, 175458,
  222114, 315426, 315246, 314346, 408858, 502050, 174378, 313986, 500970, 313086, 501870, 408648, 312906, 173118, 499710, 500610,
  499530, 595362, 407358, 175423, 408853, 314311, 502015, 315391, 222079, 315031, 174343, 500935, 313771, 501655, 311791, 408433,
  500395, 595327, 498235, 311611, 498415, 171823, 407143, 306761, 306731, 448889, 300281, 726690, 819977, 300251, 813497, 726655,
  441329, 1015386, 864593, 863513, 856823, 855743, 175208, 408638, 501800, 313016, 501620, 408428, 311756, 595112, 499100, 498020,
  315176, 314996, 221864, 499640, 173048, 312476, 498380, 311396, 171788, 405848, 305501, 448709, 305441, 725430, 292541, 818717,
  865883, 1015176, 863723, 850343, 805757, 292481, 725360, 433589, 848183, 448499, 304211, 304181, 866093, 865013, 1014961, 724135,
  817427, 284771, 842783, 817397, 724100, 284741, 841703, 425819, 352757, 351677, 350417, 764021, 762761, 755021, 593817, 407343,
  500325, 499065, 500505, 407133, 497985, 173913, 312801, 311541, 499425, 498165, 405843, 313881, 172833, 311361, 313701, 312441,
  171573, 220569, 717690, 859403, 851633, 297761, 291281, 1013886, 440969, 810977, 856163, 297671, 804497, 433409, 848393, 291191,
  717585, 859613, 716395, 844073, 440759, 857453, 809687, 296471, 1013671, 283511, 296411, 809627, 841913, 425639, 716325, 283451,
  346277, 771581, 770321, 344117, 342857, 754841, 852053, 844283, 708620, 850973, 432989, 801917, 843203, 801887, 425429, 708585,
  1012376, 288701, 282221, 288671, 282191, 772661, 338717, 770141, 337637, 762401, 335117, 772481, 771221, 330977, 763481, 329897,
  328637, 632698
]

private theorem chunk_11_ok : checkPairs CS ((enumSub 6 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [15] ++ t)) tbl_11 = true := by decide +kernel

def tbl_12 : List ℕ := [
  603112, 603082, 416488, 509620, 509410, 508360, 508150, 553516, 602872, 509800, 416308, 509380, 507280, 554806, 506860, 509770,
  509560, 416098, 555016, 505990, 505780, 170268, 170233, 322096, 322066, 463144, 170018, 320836, 462964, 320776, 462754, 319546,
  319516, 368302, 367222, 365962, 601582, 508720, 507460, 556066, 415048, 508090, 506830, 508690, 556276, 506170, 508270, 414838,
  505750, 323176, 323146, 162708, 162673, 462064, 369592, 320656, 461494, 367432, 461704, 319366, 366172, 181678, 320566, 319306,
  556456, 507400, 506140, 507190, 505930, 413548, 322996, 369802, 321736, 368722, 460204, 322936, 154968, 460804, 180808, 460624,
  366202, 319156, 321646, 180598, 319126, 369832, 322786, 368752, 321526, 459124, 322756, 367492, 459334, 320236, 459514, 179578,
  179548, 321466, 320206, 179338, 136552, 229864, 276520, 276340, 275440, 229834, 276130, 135472, 275080, 274870, 274180, 276100,
  229624, 274000, 134212, 273580, 274810, 273550, 132922, 228334, 595337, 680334, 679044, 1010461, 671274, 1002691, 994916, 726990,
  869988, 868513, 862218, 860743, 1116348, 260430, 307081, 253950, 300601, 773646, 496730, 694104, 882888, 823332, 881628, 1023036,
  1069692, 488955, 834972, 1068612, 870198, 725700, 868508, 854658, 1116168, 852968, 263400, 496945, 695364, 823542, 883068, 305786,
  246180, 772356, 292826, 880548, 1069512, 1022856, 833892, 481395, 1067352, 356892, 450289, 788676, 820297, 916854, 450074, 787416,
  916644, 819002, 974940, 864193, 864188, 928264, 927184, 1114888, 30300, 216924, 310236, 310056, 403633, 306961, 496825, 302656,
  742020, 835312, 403418, 496610, 305666, 740760, 294916, 834052, 881608, 880528, 1009741, 764446, 862638, 854868, 1114908, 717930,
  860733, 852963, 696444, 815982, 255660, 489385, 881988, 834072, 248100, 880728, 481610, 764586, 1068252, 1067172, 298011, 291531,
  1021596, 789756, 813817, 349332, 442729, 909294, 929524, 787236, 976200, 927364, 928284, 856423, 1116148, 442299, 811227, 856413,
  310216, 209364, 396073, 743100, 302676, 300481, 836392, 22740, 302316, 489265, 740580, 882868, 772216, 395643, 294736, 880708,
  488835, 833872, 1001971, 297891, 789576, 929704, 788316, 928624, 976380, 806042, 341592, 927384, 434954, 927204, 1116328, 848648,
  804747, 434739, 848643, 310036, 201624, 742920, 388298, 741660, 773506, 883048, 302296, 388083, 881968, 294936, 836212, 292706,
  294756, 15000, 481490, 834952, 481275, 994196, 291411, 356872, 649788, 789736, 789556, 788656, 726850, 870058, 349312, 788296,
  862498, 787396, 869848, 725560, 787216, 341572, 854728, 862078, 854518, 564257, 717790, 216904, 263560, 263380, 209344, 201604,
  696424, 256000, 695344, 680194, 255640, 694084, 248260, 678904, 248080, 671134
]

private theorem chunk_12_ok : checkPairs CS ((enumSub 4 [30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [23, 27, 29] ++ t)) tbl_12 = true := by decide +kernel

def tbl_13 : List ℕ := [
  595307, 726810, 868728, 869773, 860958, 862003, 1108578, 680329, 1010496, 677749, 1002726, 669979, 987176, 307086, 260425, 300606,
  253945, 773641, 496520, 1023001, 881413, 1057152, 882673, 692809, 823117, 488745, 1049382, 834757, 870193, 868718, 724405, 1115953,
  846883, 845408, 450294, 356857, 820302, 788641, 916849, 449864, 865488, 962040, 865478, 916429, 786121, 817712, 928054, 1114678,
  925894, 496950, 263185, 823537, 695329, 883033, 304496, 1056612, 879253, 1022641, 771061, 238405, 285056, 832597, 1066057, 473625,
  30265, 306996, 403638, 496860, 310201, 216889, 309841, 302626, 815872, 741985, 496430, 403208, 304406, 881398, 1009956, 879238,
  739465, 832762, 287146, 763186, 862633, 1114693, 847093, 860943, 716635, 845403, 813822, 789721, 442734, 349297, 909289, 929314,
  857718, 928069, 1115938, 954270, 785941, 926074, 442089, 857703, 809937, 815977, 696409, 489390, 255445, 881953, 832777, 1048842,
  763291, 1065877, 879433, 240325, 473840, 296721, 1021381, 283761, 310186, 300516, 302641, 823432, 396078, 209329, 743065, 22705,
  489300, 302101, 882658, 739285, 770956, 488655, 1002186, 832582, 395433, 879418, 286966, 296631, 916744, 789361, 909184, 788101,
  976345, 817622, 1085358, 925909, 842168, 926089, 333817, 427184, 809847, 842163, 426969, 356842, 726180, 788626, 870088, 789706,
  649753, 789346, 349282, 862528, 788086, 869668, 786106, 724300, 861898, 571997, 846778, 785926, 846988, 333802, 716530, 309826,
  773536, 741970, 883018, 743050, 193849, 380528, 302086, 881938, 380313, 836002, 287161, 284966, 834742, 986636, 473535, 286981,
  473750, 7225, 283671, 260320, 216874, 263170, 253840, 680224, 695314, 209314, 696394, 193834, 255430, 692794, 677644, 240490,
  669874, 240310
]

private theorem chunk_13_ok : checkPairs CS ((enumSub 4 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [23, 27, 30] ++ t)) tbl_13 = true := by decide +kernel

def tbl_14 : List ℕ := [
  408713, 501845, 501635, 500585, 500375, 545741, 260250, 306901, 253770, 300421, 773466, 495470, 686334, 875118, 822072, 873858,
  1015266, 1061922, 487695, 827202, 1060842, 306906, 260245, 300426, 253765, 773461, 495260, 1015231, 873643, 1056072, 874903, 685039,
  821857, 487485, 1048302, 826987, 27150, 120462, 167118, 353742, 160638, 120457, 353737, 20670, 347262, 347257, 590582, 590552,
  538046, 582807, 991906, 1103808, 582777, 1096038, 984166, 530271, 448824, 448609, 866958, 866953, 963510, 355352, 818832, 915374,
  779576, 915164, 817537, 778316, 1105613, 918989, 917909, 77046, 259620, 447054, 445584, 493705, 353617, 543601, 487120, 860388,
  913609, 492230, 542126, 352112, 852438, 479165, 912134, 1103053, 1101788, 1050997, 903519, 77041, 353652, 493710, 543606, 447049,
  259405, 444289, 487090, 913614, 860353, 541916, 490940, 350852, 1103268, 1052292, 1101998, 844663, 910844, 471395, 902439, 27060,
  27025, 76936, 167028, 306276, 493620, 166993, 493585, 306061, 440464, 589922, 491390, 490310, 850318, 842758, 860478, 860473,
  441054, 440839, 955950, 1097918, 811062, 907389, 918959, 907599, 809767, 917879, 347577, 779361, 778101, 493600, 253140, 487225,
  866868, 440574, 347137, 907129, 69486, 437814, 536041, 851178, 1095283, 911294, 484455, 477905, 1094013, 534351, 904359, 1043227,
  344337, 493570, 347172, 440569, 907134, 487230, 252925, 866833, 69481, 536046, 436519, 1095498, 843403, 910214, 534141, 1044522,
  903069, 483165, 1094223, 470135, 343077, 160548, 160513, 446944, 20580, 299796, 487105, 20545, 487140, 299581, 69376, 582147,
  851578, 844018, 483615, 482535, 543496, 772836, 913504, 963420, 907024, 772621, 963385, 535936, 955860, 955825, 1038702, 1050892,
  755096, 1037622, 526301, 895229, 1043122, 895199, 518741, 754881, 306256, 353602, 444724, 299776, 385493, 866848, 347122, 860368,
  772606, 436954, 992046, 478325, 816892, 477065, 809122, 353632, 306046, 443644, 347152, 772816, 860338, 299566, 866818, 377723,
  435874, 984271, 817972, 470765, 810202, 469505, 120352, 259600, 259390, 253120, 252910, 661714
]

private theorem chunk_14_ok : checkPairs CS ((enumSub 5 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [23, 27] ++ t)) tbl_14 = true := by decide +kernel

def tbl_15 : List ℕ := [
  595097, 868938, 725520, 869768, 853398, 1108398, 854228, 868933, 869978, 724225, 1108183, 845623, 846668, 450084, 449869, 866778,
  866773, 962250, 356642, 819012, 916634, 787346, 916424, 817717, 786086, 1113388, 926764, 925684, 1010526, 679034, 677744, 994986,
  987211, 662204, 305796, 496525, 1022786, 1057182, 880118, 259130, 292836, 772346, 246170, 882638, 823112, 692774, 1041642, 480975,
  833462, 496740, 304501, 1056822, 1022606, 879038, 263150, 823322, 882818, 694034, 771056, 285061, 238400, 1066022, 832382, 473415,
  30050, 305736, 496680, 403428, 496465, 304441, 403213, 1010166, 880108, 879028, 309986, 309806, 216674, 808132, 294856, 740690,
  832732, 739430, 287116, 755446, 1113398, 854858, 847088, 853383, 845613, 708860, 818952, 916354, 851238, 1092703, 926774, 789506,
  434964, 901514, 341522, 946710, 926044, 785726, 851223, 434319, 802167, 916564, 817657, 1092918, 843463, 925694, 789326, 901444,
  976130, 786806, 926054, 427189, 333782, 843453, 802107, 426759, 356632, 725100, 869908, 787336, 869698, 723805, 786076, 579557,
  854158, 846598, 789496, 789316, 649538, 854788, 341512, 786796, 847018, 785716, 333772, 708790, 808202, 832742, 1041282, 1066012,
  755516, 696194, 481620, 880658, 247670, 879398, 473845, 240110, 1020086, 288951, 282471, 309976, 292776, 823252, 294866, 882628,
  770986, 739420, 994626, 480915, 832372, 388308, 742850, 201554, 481560, 14930, 294326, 879388, 387663, 286756, 288891, 309796,
  772276, 882808, 740680, 823042, 285001, 287126, 986851, 833452, 473355, 742840, 380533, 193814, 880648, 294316, 380103, 473785,
  286766, 7190, 282411, 259060, 263140, 216664, 678964, 246100, 694024, 677674, 692764, 238330, 662134, 696184, 201544, 193804,
  247660, 240100
]

private theorem chunk_15_ok : checkPairs CS ((enumSub 4 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [23, 29, 30] ++ t)) tbl_15 = true := by decide +kernel

def tbl_16 : List ℕ := [
  502025, 408533, 501605, 499505, 547031, 499085, 262110, 495685, 687594, 822282, 875298, 305606, 246000, 772176, 292646, 872778,
  1061742, 1015086, 826122, 480135, 1059582, 449034, 355567, 820122, 780871, 915589, 448604, 865668, 963300, 865658, 915169, 778351,
  817532, 920279, 1106903, 918119, 75786, 259590, 446874, 445764, 493525, 353407, 542341, 486905, 860178, 913429, 492410, 543386,
  352322, 852648, 479380, 912314, 1101793, 1103048, 1050817, 903489, 305616, 495265, 1015016, 1056102, 872348, 258950, 292656, 772166,
  245990, 874868, 821852, 685004, 1040562, 479715, 825692, 25860, 119172, 352452, 165828, 590617, 539341, 590557, 999466, 575067,
  1103838, 152868, 352442, 119162, 339492, 12900, 339482, 1088298, 575007, 983986, 523791, 76826, 352392, 543396, 492420, 541921,
  350887, 490945, 1053582, 1103478, 1102213, 445754, 444284, 258110, 912324, 479320, 852578, 910849, 844628, 471365, 894879, 25800,
  76756, 25730, 305196, 165768, 492360, 492685, 590137, 490525, 856798, 492290, 165698, 304766, 432724, 841678, 852708, 1099213,
  811002, 907319, 918969, 852698, 433494, 948180, 433064, 900039, 918059, 801992, 780441, 340017, 777921, 492340, 245580, 865608,
  479450, 857658, 912589, 1102978, 484385, 477975, 1093943, 432804, 899354, 339362, 431334, 61716, 528266, 897879, 526791, 1035452,
  337857, 543316, 771756, 963240, 912244, 1046262, 762871, 1050397, 534071, 1044102, 902999, 899284, 963170, 771326, 948120, 528196,
  948050, 902939, 1035382, 518951, 762441, 305176, 446014, 352312, 393053, 292216, 865588, 486065, 999606, 817102, 483545, 852628,
  339352, 771316, 430474, 801562, 492280, 339432, 912264, 432794, 1087938, 910429, 842108, 1038042, 526371, 895299, 479460, 865538,
  245150, 528276, 61706, 428744, 1086663, 475395, 468845, 335337, 152808, 445684, 165688, 292236, 12840, 479330, 859318, 574587,
  844198, 477135, 479400, 12770, 291806, 61636, 474975, 352372, 443854, 304756, 771736, 339412, 852568, 819262, 984056, 470945,
  810142, 865528, 291796, 377513, 428314, 468425, 258520, 119092, 258100, 245560, 669454, 245140
]

private theorem chunk_16_ok : checkPairs CS ((enumSub 5 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [23, 29] ++ t)) tbl_16 = true := by decide +kernel

def tbl_17 : List ℕ := [
  501995, 501785, 408323, 547241, 498215, 498005, 355602, 449029, 780906, 820117, 915594, 448814, 779646, 915384, 818822, 967170,
  864373, 864368, 920489, 919409, 1107113, 495690, 261895, 822277, 687559, 875263, 304316, 1055352, 871483, 1014871, 770881, 238225,
  284876, 824827, 1058287, 472365, 75781, 353442, 493530, 542346, 446869, 259375, 444469, 486875, 913434, 860143, 543176, 491120,
  351062, 1102008, 1052112, 1103258, 844873, 911024, 471610, 902409, 495480, 304321, 1055562, 1014836, 871268, 261860, 822062, 875048,
  686264, 770876, 284881, 238220, 1058252, 824612, 472155, 75566, 352182, 542136, 492240, 543181, 351097, 491125, 1053402, 1102218,
  1103473, 445574, 444464, 258080, 912144, 479105, 852368, 911029, 844838, 471580, 894849, 24565, 539556, 590622, 590592, 351157,
  117877, 164533, 999286, 1103833, 567297, 351152, 164528, 117872, 1103798, 991546, 567267, 331717, 331712, 5125, 516231, 72976,
  24505, 24470, 492900, 491820, 590172, 303901, 491065, 164473, 855718, 491030, 303686, 164438, 848158, 424954, 1099428, 844933,
  907529, 809707, 917889, 844928, 899969, 918069, 801932, 967065, 425719, 425504, 780261, 779001, 332277, 543106, 764166, 1052772,
  1051692, 954210, 770461, 910954, 534281, 904289, 1042807, 946650, 910924, 770246, 897809, 526721, 1035032, 954105, 946545, 520426,
  763521, 491050, 912804, 856363, 1103188, 864313, 237805, 471680, 483095, 1094153, 470205, 910934, 425029, 331622, 902949, 1034962,
  519021, 423559, 520496, 53941, 330117, 446224, 303886, 351052, 486245, 818392, 999391, 392843, 864298, 284446, 482465, 844858,
  770236, 331612, 801502, 422914, 491020, 911724, 1103368, 848588, 910969, 331657, 425024, 1042702, 895209, 518811, 864278, 471685,
  237590, 1086593, 475325, 468915, 520501, 422264, 53936, 328857, 445144, 351082, 303676, 819472, 478685, 991616, 770446, 844828,
  331642, 809062, 864268, 385073, 284236, 474905, 421834, 444394, 164458, 164428, 859498, 851938, 566847, 284461, 471590, 5065,
  469575, 471625, 284246, 5030, 468495, 53866, 259270, 258010, 117802, 670714, 237790, 237580
]

private theorem chunk_17_ok : checkPairs CS ((enumSub 5 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [23, 30] ++ t)) tbl_17 = true := by decide +kernel

def tbl_18 : List ℕ := [
  168978, 168943, 314321, 314291, 455369, 168728, 313061, 455189, 313001, 454979, 311771, 311741, 360527, 359447, 358187, 29010,
  215634, 308946, 308766, 402373, 306751, 495535, 301361, 734250, 827537, 402158, 495320, 305456, 732990, 293621, 826277, 873833,
  872753, 1008481, 764231, 28975, 306786, 402378, 495570, 308911, 215599, 308551, 301331, 814577, 734215, 495140, 401948, 304196,
  873623, 1008696, 871463, 731695, 824987, 285851, 762971, 26850, 26815, 75641, 166818, 306246, 493410, 166783, 493375, 306031,
  440249, 588632, 491360, 490280, 850313, 842753, 28760, 305526, 495390, 402168, 495175, 304231, 401953, 1008906, 872333, 871253,
  308696, 308516, 215384, 806837, 293561, 732920, 824957, 731660, 285821, 755231, 25590, 75461, 25520, 305166, 165558, 492150,
  492655, 588847, 490495, 856793, 492080, 165488, 304736, 432509, 841673, 72941, 24295, 24260, 492870, 491790, 588882, 303871,
  490855, 164263, 855713, 490820, 303656, 164228, 848153, 424739, 26170, 25090, 23830, 399588, 399373, 398078, 586042, 717510,
  860663, 852893, 860873, 716215, 845333, 347567, 779351, 778091, 853313, 845543, 708440, 780431, 340007, 777911, 780251, 778991,
  332267, 640473, 399568, 492550, 491290, 297581, 291101, 1006116, 439499, 857633, 809507, 344327, 851153, 431729, 801737, 337847,
  763511, 492730, 399358, 490210, 439709, 810797, 856343, 296291, 1005901, 283331, 343067, 843383, 801677, 424169, 762431, 330107,
  166138, 305026, 303766, 297461, 296201, 708370, 491650, 490390, 398068, 804317, 432149, 848573, 809417, 842093, 424379, 754871,
  1004606, 288521, 282041, 335327, 328847, 306106, 165058, 303586, 290981, 716110, 288461, 305926, 304666, 163798, 717370, 283241,
  281981, 212794
]

private theorem chunk_18_ok : checkPairs CS ((enumSub 6 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [23] ++ t)) tbl_18 = true := by decide +kernel

def tbl_19 : List ℕ := [
  593807, 861378, 853608, 1107138, 717750, 861993, 854223, 861373, 1106923, 845833, 862203, 716455, 846663, 860298, 860293, 442314,
  442099, 954690, 1097888, 811242, 908649, 926734, 908859, 809947, 925654, 348867, 787131, 785871, 1105628, 853598, 845828, 854643,
  846873, 708680, 852528, 1099183, 811212, 908614, 926739, 852518, 434754, 946920, 434324, 901299, 925834, 802172, 788211, 341307,
  785691, 1099398, 844753, 908824, 809917, 925659, 844748, 901264, 925839, 802142, 974835, 426979, 426764, 788031, 786771, 333567,
  586037, 717540, 861958, 854188, 862168, 716245, 846628, 348862, 787126, 785866, 854608, 846838, 708470, 788206, 341302, 785686,
  788026, 786766, 333562, 648243, 1002786, 995016, 987241, 671259, 669969, 662199, 1021491, 1049442, 298026, 488755, 880083, 1041672,
  291546, 881343, 480980, 764571, 815337, 833427, 251355, 244875, 692559, 1049262, 1021311, 488970, 296731, 879003, 1065807, 815547,
  763281, 832347, 881523, 283771, 473420, 255375, 693819, 237105, 1002606, 297996, 488725, 880078, 488940, 296701, 878998, 22275,
  395658, 395443, 807952, 832522, 755476, 302211, 294646, 739215, 302031, 740475, 286906, 208899, 1041492, 1065802, 807987, 832527,
  755511, 1020051, 481410, 879183, 288956, 880443, 473635, 282476, 694899, 247635, 240075, 994836, 291516, 881338, 480950, 815512,
  763246, 832342, 302206, 294651, 739210, 481380, 879178, 288926, 388098, 14715, 387668, 741555, 294291, 286726, 201339, 987061,
  764536, 815302, 833422, 881518, 283741, 473390, 302026, 740470, 286911, 880438, 473605, 282446, 741550, 294286, 286731, 380323,
  380108, 6975, 193599, 671224, 669934, 662164, 251320, 244840, 692554, 255370, 693814, 237070, 208894, 694894, 247630, 240070,
  201334, 193594
]

private theorem chunk_19_ok : checkPairs CS ((enumSub 4 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [27, 29, 30] ++ t)) tbl_19 = true := by decide +kernel

def tbl_20 : List ℕ := [
  500945, 499685, 548291, 407273, 500315, 499055, 688674, 814722, 254370, 488125, 874218, 826302, 246810, 872958, 480350, 764406,
  1060482, 1059402, 297831, 291351, 1013826, 813642, 781951, 441474, 348007, 908029, 921539, 857898, 920299, 1108163, 955530, 778171,
  918299, 440829, 857883, 809757, 493385, 253110, 487045, 866658, 440394, 346927, 906949, 68226, 437994, 534781, 851388, 1094023,
  911264, 484635, 478120, 1095273, 535611, 904539, 1043047, 344547, 818742, 915059, 851418, 1092733, 919004, 781736, 433704, 900254,
  340232, 947970, 918269, 777956, 851403, 433059, 801987, 492125, 245550, 865398, 479270, 857868, 912559, 1101683, 484600, 478155,
  1095238, 432624, 899174, 339152, 431514, 60456, 527006, 898059, 528051, 1035272, 338067, 541811, 764196, 1052742, 1051662, 955500,
  770431, 910739, 535576, 904504, 1042837, 947940, 910709, 770216, 898024, 528016, 1035062, 955395, 947835, 519131, 763551, 399533,
  492545, 491285, 297616, 291136, 1006086, 439534, 857848, 809542, 344542, 851368, 431764, 801772, 338062, 763546, 1013721, 1048362,
  297846, 487495, 872313, 1040592, 291366, 873573, 479720, 764391, 814077, 825657, 251175, 244695, 684789, 1005946, 111402, 582877,
  575102, 344682, 532861, 1096098, 18090, 158058, 582787, 338202, 1088328, 525086, 151578, 11610, 575012, 344667, 338187, 982726,
  111387, 1047102, 344652, 534151, 1095918, 535626, 343147, 1094653, 69051, 484650, 483175, 904554, 903079, 895094, 437979, 478030,
  843333, 436509, 851283, 470075, 250335, 297636, 486205, 864538, 18060, 158028, 582577, 69016, 484620, 482965, 17955, 484515,
  431464, 841858, 157923, 296991, 1039332, 338172, 1088148, 526376, 904524, 902869, 895304, 484510, 431499, 842073, 528066, 1086878,
  335372, 478170, 61491, 475400, 857763, 428739, 468815, 243855, 291156, 865798, 478430, 151548, 11580, 574802, 437944, 478035,
  843118, 157918, 478140, 61456, 475190, 11475, 290511, 764176, 812782, 817882, 344632, 338152, 982761, 436294, 851278, 469865,
  296986, 857758, 428524, 468605, 290506, 376223, 250960, 244480, 677014, 111352, 250330, 243850
]

private theorem chunk_20_ok : checkPairs CS ((enumSub 5 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [27, 29] ++ t)) tbl_20 = true := by decide +kernel

def tbl_21 : List ℕ := [
  500915, 548501, 498395, 500495, 407063, 497975, 781986, 813637, 348042, 441469, 908034, 921749, 779466, 968430, 919589, 920514,
  856603, 1108373, 441039, 811047, 856593, 814717, 688639, 488130, 254155, 874183, 825007, 1047582, 763111, 1058107, 871663, 239035,
  472580, 296541, 1013611, 283581, 493355, 346962, 440389, 906954, 487050, 252895, 866623, 68221, 534786, 436699, 1094238, 843613,
  910184, 535401, 1044342, 903249, 483345, 1095483, 470350, 343287, 915269, 817447, 1092948, 843643, 917924, 781556, 900149, 968360,
  779036, 918284, 425929, 332492, 843633, 801897, 425499, 542021, 771726, 961950, 912029, 1046292, 762901, 1050367, 535366, 1044132,
  903214, 899069, 961880, 771296, 946830, 526901, 946760, 903154, 1035167, 520246, 762471, 490835, 912774, 856573, 1101893, 864103,
  237775, 471500, 483310, 1095448, 470385, 910724, 424849, 331412, 903159, 1034957, 520281, 423739, 519236, 52681, 330327, 492725,
  399323, 490205, 439744, 810832, 856558, 296326, 1005871, 283366, 343282, 843598, 801682, 424204, 762466, 330322, 1048002, 1013541,
  487710, 296551, 871233, 1058037, 814287, 763101, 824577, 873753, 283591, 472160, 254085, 686049, 236925, 1046922, 344442, 535411,
  1094658, 534366, 343357, 1095913, 67791, 484470, 483355, 904374, 903259, 895064, 437799, 477815, 843543, 436689, 851073, 470290,
  250305, 1005766, 533076, 343387, 1096093, 582882, 110107, 567332, 16795, 582822, 156763, 1096023, 330427, 517526, 343377, 990286,
  330417, 156753, 567272, 3835, 110097, 486420, 296341, 863458, 66496, 484260, 483325, 16765, 582612, 156733, 16695, 483255,
  848338, 423694, 295911, 156663, 1050262, 904164, 903229, 895244, 1095808, 330397, 518816, 483250, 848553, 423729, 1086773, 520291,
  328892, 856503, 475295, 422259, 470395, 468920, 53721, 236295, 812992, 762886, 816802, 437584, 477605, 843538, 343342, 990321,
  330382, 295906, 856498, 475085, 422044, 383783, 282946, 865978, 283381, 470870, 436654, 850858, 470295, 156718, 567062, 3805,
  156658, 470365, 468710, 53686, 282951, 3735, 252790, 678274, 236710, 250270, 110062, 236290
]

private theorem chunk_21_ok : checkPairs CS ((enumSub 5 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [27, 30] ++ t)) tbl_21 = true := by decide +kernel

def tbl_22 : List ℕ := [
  315401, 315371, 161418, 161383, 454289, 361817, 312881, 453719, 359657, 453929, 311591, 358397, 173903, 312791, 311531, 308921,
  208074, 394813, 735330, 301386, 300271, 828617, 21450, 301026, 487975, 732810, 875093, 772001, 394383, 293441, 872933, 487545,
  826097, 1000711, 297681, 308891, 300306, 301351, 822137, 394818, 208039, 735295, 21415, 488010, 300811, 874883, 731515, 770741,
  487365, 1000926, 824807, 394173, 871643, 285671, 296421, 160338, 160303, 446729, 20370, 299766, 486895, 20335, 486930, 299551,
  68081, 580857, 851573, 844013, 483585, 482505, 355337, 725070, 868613, 779561, 868403, 723775, 778301, 579562, 852863, 845303,
  781721, 781541, 641768, 853493, 340217, 779021, 845723, 777941, 332477, 708575, 305141, 445979, 352097, 393088, 292181, 865373,
  486070, 999636, 817067, 483550, 852413, 339137, 771281, 430439, 801527, 446189, 303851, 350837, 486250, 818357, 999421, 392878,
  864083, 284411, 482470, 844643, 770201, 331397, 801497, 422879, 166133, 305021, 303761, 297466, 296206, 708365, 1001346, 297786,
  487435, 872303, 487650, 296491, 871223, 20985, 394398, 394183, 806657, 824747, 755261, 300921, 293351, 731445, 300741, 732705,
  285611, 207609, 297606, 486175, 864533, 17850, 157818, 581287, 67721, 484410, 482935, 17745, 484305, 431249, 841853, 157713,
  296961, 486390, 296311, 863453, 66461, 484230, 483115, 16555, 581322, 156523, 16485, 483045, 848333, 423479, 295881, 156453,
  19690, 393108, 392893, 17530, 16270, 390303, 805397, 816977, 755081, 484090, 431069, 842063, 482830, 848543, 423299, 390298,
  996831, 335357, 328877, 288311, 281831, 299626, 292061, 723670, 157498, 295846, 288281, 299446, 724930, 284321, 296926, 156238,
  281801, 206314
]

private theorem chunk_22_ok : checkPairs CS ((enumSub 6 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [27] ++ t)) tbl_22 = true := by decide +kernel

def tbl_23 : List ℕ := [
  548681, 499625, 498365, 499415, 498155, 405773, 781806, 921929, 780546, 920849, 968610, 805862, 340302, 919614, 433694, 919434,
  1108553, 848828, 804567, 433479, 848823, 915449, 781591, 907889, 780331, 968575, 817412, 1085388, 918139, 842348, 918319, 332527,
  425924, 809637, 842343, 425709, 542201, 772806, 913289, 962130, 906809, 772591, 962095, 534641, 954570, 954535, 1038732, 1050677,
  755126, 1037652, 527596, 895444, 1042907, 895414, 520036, 754911, 806942, 824972, 1040022, 1058237, 755336, 688424, 480360, 872888,
  246380, 871628, 472585, 238820, 1012316, 288771, 282291, 492065, 339222, 912054, 432614, 1086678, 910399, 842318, 1037862, 527631,
  895479, 479280, 865328, 245120, 527016, 60446, 428924, 1087923, 475575, 469060, 335547, 490805, 911694, 1102073, 848798, 910759,
  331447, 424844, 1042697, 895419, 520071, 864068, 471505, 237560, 1087888, 475540, 469095, 519241, 422444, 52676, 329067, 491645,
  490385, 398033, 804352, 432184, 848788, 809422, 842308, 424414, 754906, 1004576, 288556, 282076, 335542, 329062, 1040232, 1058027,
  806727, 824757, 755331, 1012281, 480150, 871413, 288776, 872673, 472375, 282296, 687129, 246345, 238785, 1039152, 337962, 1086888,
  527636, 904314, 902839, 895484, 484295, 431319, 842283, 526806, 1088138, 335582, 477990, 60231, 475580, 857553, 428919, 469030,
  243825, 1050257, 904134, 903019, 895454, 1094513, 330187, 520076, 483035, 848763, 423549, 1088068, 519031, 329102, 856293, 475510,
  422439, 470215, 469100, 52461, 236265, 805432, 816982, 755116, 484085, 431104, 842278, 482825, 848758, 423334, 390263, 996801,
  335572, 329092, 288346, 281866, 1004506, 525516, 1088318, 335612, 1088283, 517741, 329132, 996766, 335607, 329127, 575112, 567337,
  102332, 575082, 9020, 148988, 567307, 148983, 2540, 102327, 478860, 863638, 288566, 477780, 58936, 475550, 856078, 475515,
  422404, 288351, 574872, 8990, 148958, 8955, 148923, 864898, 471085, 282086, 857338, 428884, 469035, 470005, 469070, 51166,
  281871, 567097, 148948, 2510, 148918, 2475, 679354, 245050, 237490, 243790, 236230, 102292
]

private theorem chunk_23_ok : checkPairs CS ((enumSub 5 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [29, 30] ++ t)) tbl_23 = true := by decide +kernel

def tbl_24 : List ℕ := [
  315221, 362027, 313961, 360947, 452429, 315161, 153678, 453029, 173033, 452849, 358427, 311381, 313871, 172823, 311351, 308741,
  200334, 735150, 387038, 733890, 773291, 875273, 301001, 386823, 874193, 293646, 828437, 292496, 293466, 13710, 480200, 827177,
  479985, 992936, 291201, 355547, 726150, 780851, 868793, 781931, 641983, 781571, 347987, 861233, 780311, 868373, 778331, 724085,
  860603, 572002, 845483, 778151, 845693, 332507, 716315, 306221, 353387, 444689, 299741, 385528, 866633, 346907, 860153, 772571,
  436919, 992076, 478330, 816857, 477070, 809087, 308681, 292566, 821957, 293576, 874853, 770771, 731645, 993366, 479625, 824597,
  387048, 735080, 200264, 480270, 13640, 293036, 871613, 386403, 285461, 288681, 152598, 445469, 165473, 292206, 12630, 479120,
  859313, 573297, 844193, 477105, 479190, 12560, 291776, 60341, 474945, 445109, 350867, 303641, 819437, 478690, 991646, 770411,
  844613, 331427, 809057, 864053, 385108, 284201, 474910, 421799, 306101, 165053, 303581, 290986, 716105, 288466, 993576, 291306,
  873563, 479660, 814217, 763031, 824567, 300911, 293361, 731435, 480090, 871403, 288716, 386838, 13425, 386408, 733785, 293001,
  285431, 200049, 291126, 865793, 478400, 151338, 11370, 573512, 437729, 477825, 843113, 157703, 477930, 60161, 475160, 11265,
  290481, 812957, 762851, 816797, 437549, 477610, 843323, 343127, 990351, 330167, 295871, 856283, 475090, 422009, 383818, 282911,
  299621, 292066, 723665, 157493, 295841, 288286, 478830, 863633, 288536, 477750, 58901, 475340, 856073, 475305, 422189, 288321,
  573582, 8780, 148748, 8745, 148713, 385548, 12130, 385118, 11050, 383823, 8530, 726010, 291706, 284141, 290446, 282881,
  148498, 198754
]

private theorem chunk_24_ok : checkPairs CS ((enumSub 6 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [29] ++ t)) tbl_24 = true := by decide +kernel

def tbl_25 : List ℕ := [
  362057, 315011, 360977, 313751, 451349, 314981, 359717, 451559, 312461, 451739, 171803, 171773, 313691, 312431, 171563, 355577,
  642018, 781961, 781781, 780881, 726635, 868763, 348017, 780521, 861203, 779621, 868553, 725345, 779441, 340277, 853433, 860783,
  853223, 564262, 717575, 308531, 773321, 734195, 875243, 735275, 192559, 379268, 300791, 874163, 379053, 828227, 285871, 284756,
  826967, 985376, 472245, 285691, 472460, 5935, 283461, 353417, 306011, 443609, 346937, 772781, 860123, 299531, 866603, 377758,
  435839, 984301, 817937, 470770, 810167, 469510, 308501, 772061, 875033, 732905, 821747, 284791, 285836, 985591, 825677, 472065,
  735065, 379273, 192524, 872873, 293021, 378843, 472495, 285476, 5900, 282201, 352157, 443819, 304721, 771701, 339197, 852353,
  819227, 984086, 470950, 810137, 865313, 291761, 377548, 428279, 468430, 444179, 164243, 164213, 859493, 851933, 565557, 284431,
  471380, 4855, 469545, 471415, 284216, 4820, 468465, 52571, 305921, 304661, 163793, 717365, 283246, 281986, 985801, 764321,
  814007, 825647, 873743, 283531, 472100, 300731, 732695, 285621, 872663, 472315, 282236, 733775, 292991, 285441, 379063, 378848,
  5685, 192309, 764141, 812747, 817877, 344417, 337937, 982791, 436259, 851063, 469870, 296951, 857543, 428489, 468610, 290471,
  376258, 865973, 283351, 470840, 436439, 850853, 470085, 156503, 565772, 3595, 156443, 470155, 468680, 52391, 282921, 3525,
  299441, 724925, 284326, 296921, 156233, 281806, 864893, 471055, 282056, 857333, 428669, 468825, 469975, 468860, 51131, 281841,
  565807, 148733, 2300, 148703, 2265, 726005, 291701, 284146, 290441, 282886, 148493, 377773, 377558, 4390, 376263, 3310,
  2050, 191014, 128777, 222089, 268745, 268565, 267665, 222059, 268355, 127697, 267305, 267095, 266405, 268325, 221849, 266225,
  126437, 265805, 267035, 265775, 125147, 220559, 215609, 262265, 262085, 208049, 200309, 688649, 254705, 687569, 679979, 254345,
  686309, 246965, 678689, 246785, 670919, 260105, 215579, 261875, 253625, 680009, 687539, 208019, 688619, 192539, 254135, 685019,
  677429, 239195, 669659, 239015, 120137, 259565, 259355, 253085, 252875, 661709, 258845, 261845, 215369, 678749, 245885, 686249,
  677459, 684989, 238115, 661919, 688409, 200249, 192509, 246365, 238805, 258485, 118877, 258065, 245525, 669449, 245105, 259265,
  258005, 117587, 670709, 237755, 237545, 212789, 671009, 669719, 661949, 251105, 244625, 684779, 254075, 686039, 236855, 207599,
  687119, 246335, 238775, 200039, 192299, 250925, 244445, 677009, 111137, 250295, 243815, 252785, 678269, 236675, 250265, 109847,
  236255, 206309, 679349, 245045, 237485, 243785, 236225, 102077, 198749, 191009
]

private theorem chunk_25_ok : checkPairs CS (enumSub 7 [30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60]) tbl_25 = true := by decide +kernel

private lemma masks4_eq : masks4 = [15, 23, 27, 29, 30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60] := by decide +kernel

private lemma all7_sound {m : ℕ} (F : Finset (Finset (Fin m)))
    (huc : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F) (e : Fin 6 ↪ Fin m)
    (L : List ℕ) (hL : L ∈ enumSub 7 masks4) (hF : ∀ l ∈ L, (dec 6 l).map e ∈ F) :
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card := by
  rw [masks4_eq] at hL
  have hL_eq : L = [] ++ L := rfl
  change _ ∈ (enumSub 6 [23, 27, 29, 30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (15 :: ·) ++ enumSub 7 [23, 27, 29, 30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60] at hL
  rcases List.mem_append.mp hL with hL_l | hL_r
  · obtain ⟨t_1, ht_1, hteq⟩ := List.mem_map.mp hL_l
    have hL_eq' : L = [15] ++ t_1 := by rw [hL_eq, ← hteq]; simp
    clear hL_eq; rename' hL_eq' => hL_eq
    change _ ∈ (enumSub 5 [27, 29, 30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (23 :: ·) ++ enumSub 6 [27, 29, 30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60] at ht_1
    rcases List.mem_append.mp ht_1 with hL_l | hL_r
    · obtain ⟨t_2, ht_2, hteq⟩ := List.mem_map.mp hL_l
      have hL_eq' : L = [15, 23] ++ t_2 := by rw [hL_eq, ← hteq]; simp
      clear hL_eq; rename' hL_eq' => hL_eq
      change _ ∈ (enumSub 4 [29, 30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (27 :: ·) ++ enumSub 5 [29, 30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60] at ht_2
      rcases List.mem_append.mp ht_2 with hL_l | hL_r
      · obtain ⟨t_3, ht_3, hteq⟩ := List.mem_map.mp hL_l
        have hL_eq' : L = [15, 23, 27] ++ t_3 := by rw [hL_eq, ← hteq]; simp
        clear hL_eq; rename' hL_eq' => hL_eq
        change _ ∈ (enumSub 3 [30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (29 :: ·) ++ enumSub 4 [30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60] at ht_3
        rcases List.mem_append.mp ht_3 with hL_l | hL_r
        · obtain ⟨t_4, ht_4, hteq⟩ := List.mem_map.mp hL_l
          have hL_eq' : L = [15, 23, 27, 29] ++ t_4 := by rw [hL_eq, ← hteq]; simp
          clear hL_eq; rename' hL_eq' => hL_eq
          have hL_in : L ∈ (enumSub 3 [30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [15, 23, 27, 29] ++ t) := by
            rw [List.mem_map]; exact ⟨_, ht_4, by simp [hL_eq]⟩
          exact checkPairs_sound CS CS_ok F huc e _ tbl_0 chunk_0_ok L hL_in hF
        · have ht_3' := hL_r
          have hL_in : L ∈ (enumSub 4 [30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [15, 23, 27] ++ t) := by
            rw [List.mem_map]; exact ⟨_, ht_3', by simp [hL_eq]⟩
          exact checkPairs_sound CS CS_ok F huc e _ tbl_1 chunk_1_ok L hL_in hF
      · have ht_2' := hL_r
        change _ ∈ (enumSub 4 [30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (29 :: ·) ++ enumSub 5 [30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60] at ht_2'
        rcases List.mem_append.mp ht_2' with hL_l | hL_r
        · obtain ⟨t_5, ht_5, hteq⟩ := List.mem_map.mp hL_l
          have hL_eq' : L = [15, 23, 29] ++ t_5 := by rw [hL_eq, ← hteq]; simp
          clear hL_eq; rename' hL_eq' => hL_eq
          have hL_in : L ∈ (enumSub 4 [30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [15, 23, 29] ++ t) := by
            rw [List.mem_map]; exact ⟨_, ht_5, by simp [hL_eq]⟩
          exact checkPairs_sound CS CS_ok F huc e _ tbl_2 chunk_2_ok L hL_in hF
        · have ht_2'' := hL_r
          change _ ∈ (enumSub 4 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (30 :: ·) ++ enumSub 5 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60] at ht_2''
          rcases List.mem_append.mp ht_2'' with hL_l | hL_r
          · obtain ⟨t_6, ht_6, hteq⟩ := List.mem_map.mp hL_l
            have hL_eq' : L = [15, 23, 30] ++ t_6 := by rw [hL_eq, ← hteq]; simp
            clear hL_eq; rename' hL_eq' => hL_eq
            have hL_in : L ∈ (enumSub 4 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [15, 23, 30] ++ t) := by
              rw [List.mem_map]; exact ⟨_, ht_6, by simp [hL_eq]⟩
            exact checkPairs_sound CS CS_ok F huc e _ tbl_3 chunk_3_ok L hL_in hF
          · have ht_2''' := hL_r
            have hL_in : L ∈ (enumSub 5 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [15, 23] ++ t) := by
              rw [List.mem_map]; exact ⟨_, ht_2''', by simp [hL_eq]⟩
            exact checkPairs_sound CS CS_ok F huc e _ tbl_4 chunk_4_ok L hL_in hF
    · have ht_1' := hL_r
      change _ ∈ (enumSub 5 [29, 30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (27 :: ·) ++ enumSub 6 [29, 30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60] at ht_1'
      rcases List.mem_append.mp ht_1' with hL_l | hL_r
      · obtain ⟨t_7, ht_7, hteq⟩ := List.mem_map.mp hL_l
        have hL_eq' : L = [15, 27] ++ t_7 := by rw [hL_eq, ← hteq]; simp
        clear hL_eq; rename' hL_eq' => hL_eq
        change _ ∈ (enumSub 4 [30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (29 :: ·) ++ enumSub 5 [30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60] at ht_7
        rcases List.mem_append.mp ht_7 with hL_l | hL_r
        · obtain ⟨t_8, ht_8, hteq⟩ := List.mem_map.mp hL_l
          have hL_eq' : L = [15, 27, 29] ++ t_8 := by rw [hL_eq, ← hteq]; simp
          clear hL_eq; rename' hL_eq' => hL_eq
          have hL_in : L ∈ (enumSub 4 [30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [15, 27, 29] ++ t) := by
            rw [List.mem_map]; exact ⟨_, ht_8, by simp [hL_eq]⟩
          exact checkPairs_sound CS CS_ok F huc e _ tbl_5 chunk_5_ok L hL_in hF
        · have ht_7' := hL_r
          change _ ∈ (enumSub 4 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (30 :: ·) ++ enumSub 5 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60] at ht_7'
          rcases List.mem_append.mp ht_7' with hL_l | hL_r
          · obtain ⟨t_9, ht_9, hteq⟩ := List.mem_map.mp hL_l
            have hL_eq' : L = [15, 27, 30] ++ t_9 := by rw [hL_eq, ← hteq]; simp
            clear hL_eq; rename' hL_eq' => hL_eq
            have hL_in : L ∈ (enumSub 4 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [15, 27, 30] ++ t) := by
              rw [List.mem_map]; exact ⟨_, ht_9, by simp [hL_eq]⟩
            exact checkPairs_sound CS CS_ok F huc e _ tbl_6 chunk_6_ok L hL_in hF
          · have ht_7'' := hL_r
            have hL_in : L ∈ (enumSub 5 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [15, 27] ++ t) := by
              rw [List.mem_map]; exact ⟨_, ht_7'', by simp [hL_eq]⟩
            exact checkPairs_sound CS CS_ok F huc e _ tbl_7 chunk_7_ok L hL_in hF
      · have ht_1'' := hL_r
        change _ ∈ (enumSub 5 [30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (29 :: ·) ++ enumSub 6 [30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60] at ht_1''
        rcases List.mem_append.mp ht_1'' with hL_l | hL_r
        · obtain ⟨t_10, ht_10, hteq⟩ := List.mem_map.mp hL_l
          have hL_eq' : L = [15, 29] ++ t_10 := by rw [hL_eq, ← hteq]; simp
          clear hL_eq; rename' hL_eq' => hL_eq
          change _ ∈ (enumSub 4 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (30 :: ·) ++ enumSub 5 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60] at ht_10
          rcases List.mem_append.mp ht_10 with hL_l | hL_r
          · obtain ⟨t_11, ht_11, hteq⟩ := List.mem_map.mp hL_l
            have hL_eq' : L = [15, 29, 30] ++ t_11 := by rw [hL_eq, ← hteq]; simp
            clear hL_eq; rename' hL_eq' => hL_eq
            have hL_in : L ∈ (enumSub 4 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [15, 29, 30] ++ t) := by
              rw [List.mem_map]; exact ⟨_, ht_11, by simp [hL_eq]⟩
            exact checkPairs_sound CS CS_ok F huc e _ tbl_8 chunk_8_ok L hL_in hF
          · have ht_10' := hL_r
            have hL_in : L ∈ (enumSub 5 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [15, 29] ++ t) := by
              rw [List.mem_map]; exact ⟨_, ht_10', by simp [hL_eq]⟩
            exact checkPairs_sound CS CS_ok F huc e _ tbl_9 chunk_9_ok L hL_in hF
        · have ht_1''' := hL_r
          change _ ∈ (enumSub 5 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (30 :: ·) ++ enumSub 6 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60] at ht_1'''
          rcases List.mem_append.mp ht_1''' with hL_l | hL_r
          · obtain ⟨t_12, ht_12, hteq⟩ := List.mem_map.mp hL_l
            have hL_eq' : L = [15, 30] ++ t_12 := by rw [hL_eq, ← hteq]; simp
            clear hL_eq; rename' hL_eq' => hL_eq
            have hL_in : L ∈ (enumSub 5 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [15, 30] ++ t) := by
              rw [List.mem_map]; exact ⟨_, ht_12, by simp [hL_eq]⟩
            exact checkPairs_sound CS CS_ok F huc e _ tbl_10 chunk_10_ok L hL_in hF
          · have ht_1'''' := hL_r
            have hL_in : L ∈ (enumSub 6 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [15] ++ t) := by
              rw [List.mem_map]; exact ⟨_, ht_1'''', by simp [hL_eq]⟩
            exact checkPairs_sound CS CS_ok F huc e _ tbl_11 chunk_11_ok L hL_in hF
  · have hL' := hL_r
    change _ ∈ (enumSub 6 [27, 29, 30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (23 :: ·) ++ enumSub 7 [27, 29, 30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60] at hL'
    rcases List.mem_append.mp hL' with hL_l | hL_r
    · obtain ⟨t_13, ht_13, hteq⟩ := List.mem_map.mp hL_l
      have hL_eq' : L = [23] ++ t_13 := by rw [hL_eq, ← hteq]; simp
      clear hL_eq; rename' hL_eq' => hL_eq
      change _ ∈ (enumSub 5 [29, 30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (27 :: ·) ++ enumSub 6 [29, 30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60] at ht_13
      rcases List.mem_append.mp ht_13 with hL_l | hL_r
      · obtain ⟨t_14, ht_14, hteq⟩ := List.mem_map.mp hL_l
        have hL_eq' : L = [23, 27] ++ t_14 := by rw [hL_eq, ← hteq]; simp
        clear hL_eq; rename' hL_eq' => hL_eq
        change _ ∈ (enumSub 4 [30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (29 :: ·) ++ enumSub 5 [30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60] at ht_14
        rcases List.mem_append.mp ht_14 with hL_l | hL_r
        · obtain ⟨t_15, ht_15, hteq⟩ := List.mem_map.mp hL_l
          have hL_eq' : L = [23, 27, 29] ++ t_15 := by rw [hL_eq, ← hteq]; simp
          clear hL_eq; rename' hL_eq' => hL_eq
          have hL_in : L ∈ (enumSub 4 [30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [23, 27, 29] ++ t) := by
            rw [List.mem_map]; exact ⟨_, ht_15, by simp [hL_eq]⟩
          exact checkPairs_sound CS CS_ok F huc e _ tbl_12 chunk_12_ok L hL_in hF
        · have ht_14' := hL_r
          change _ ∈ (enumSub 4 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (30 :: ·) ++ enumSub 5 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60] at ht_14'
          rcases List.mem_append.mp ht_14' with hL_l | hL_r
          · obtain ⟨t_16, ht_16, hteq⟩ := List.mem_map.mp hL_l
            have hL_eq' : L = [23, 27, 30] ++ t_16 := by rw [hL_eq, ← hteq]; simp
            clear hL_eq; rename' hL_eq' => hL_eq
            have hL_in : L ∈ (enumSub 4 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [23, 27, 30] ++ t) := by
              rw [List.mem_map]; exact ⟨_, ht_16, by simp [hL_eq]⟩
            exact checkPairs_sound CS CS_ok F huc e _ tbl_13 chunk_13_ok L hL_in hF
          · have ht_14'' := hL_r
            have hL_in : L ∈ (enumSub 5 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [23, 27] ++ t) := by
              rw [List.mem_map]; exact ⟨_, ht_14'', by simp [hL_eq]⟩
            exact checkPairs_sound CS CS_ok F huc e _ tbl_14 chunk_14_ok L hL_in hF
      · have ht_13' := hL_r
        change _ ∈ (enumSub 5 [30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (29 :: ·) ++ enumSub 6 [30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60] at ht_13'
        rcases List.mem_append.mp ht_13' with hL_l | hL_r
        · obtain ⟨t_17, ht_17, hteq⟩ := List.mem_map.mp hL_l
          have hL_eq' : L = [23, 29] ++ t_17 := by rw [hL_eq, ← hteq]; simp
          clear hL_eq; rename' hL_eq' => hL_eq
          change _ ∈ (enumSub 4 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (30 :: ·) ++ enumSub 5 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60] at ht_17
          rcases List.mem_append.mp ht_17 with hL_l | hL_r
          · obtain ⟨t_18, ht_18, hteq⟩ := List.mem_map.mp hL_l
            have hL_eq' : L = [23, 29, 30] ++ t_18 := by rw [hL_eq, ← hteq]; simp
            clear hL_eq; rename' hL_eq' => hL_eq
            have hL_in : L ∈ (enumSub 4 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [23, 29, 30] ++ t) := by
              rw [List.mem_map]; exact ⟨_, ht_18, by simp [hL_eq]⟩
            exact checkPairs_sound CS CS_ok F huc e _ tbl_15 chunk_15_ok L hL_in hF
          · have ht_17' := hL_r
            have hL_in : L ∈ (enumSub 5 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [23, 29] ++ t) := by
              rw [List.mem_map]; exact ⟨_, ht_17', by simp [hL_eq]⟩
            exact checkPairs_sound CS CS_ok F huc e _ tbl_16 chunk_16_ok L hL_in hF
        · have ht_13'' := hL_r
          change _ ∈ (enumSub 5 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (30 :: ·) ++ enumSub 6 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60] at ht_13''
          rcases List.mem_append.mp ht_13'' with hL_l | hL_r
          · obtain ⟨t_19, ht_19, hteq⟩ := List.mem_map.mp hL_l
            have hL_eq' : L = [23, 30] ++ t_19 := by rw [hL_eq, ← hteq]; simp
            clear hL_eq; rename' hL_eq' => hL_eq
            have hL_in : L ∈ (enumSub 5 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [23, 30] ++ t) := by
              rw [List.mem_map]; exact ⟨_, ht_19, by simp [hL_eq]⟩
            exact checkPairs_sound CS CS_ok F huc e _ tbl_17 chunk_17_ok L hL_in hF
          · have ht_13''' := hL_r
            have hL_in : L ∈ (enumSub 6 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [23] ++ t) := by
              rw [List.mem_map]; exact ⟨_, ht_13''', by simp [hL_eq]⟩
            exact checkPairs_sound CS CS_ok F huc e _ tbl_18 chunk_18_ok L hL_in hF
    · have hL'' := hL_r
      change _ ∈ (enumSub 6 [29, 30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (27 :: ·) ++ enumSub 7 [29, 30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60] at hL''
      rcases List.mem_append.mp hL'' with hL_l | hL_r
      · obtain ⟨t_20, ht_20, hteq⟩ := List.mem_map.mp hL_l
        have hL_eq' : L = [27] ++ t_20 := by rw [hL_eq, ← hteq]; simp
        clear hL_eq; rename' hL_eq' => hL_eq
        change _ ∈ (enumSub 5 [30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (29 :: ·) ++ enumSub 6 [30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60] at ht_20
        rcases List.mem_append.mp ht_20 with hL_l | hL_r
        · obtain ⟨t_21, ht_21, hteq⟩ := List.mem_map.mp hL_l
          have hL_eq' : L = [27, 29] ++ t_21 := by rw [hL_eq, ← hteq]; simp
          clear hL_eq; rename' hL_eq' => hL_eq
          change _ ∈ (enumSub 4 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (30 :: ·) ++ enumSub 5 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60] at ht_21
          rcases List.mem_append.mp ht_21 with hL_l | hL_r
          · obtain ⟨t_22, ht_22, hteq⟩ := List.mem_map.mp hL_l
            have hL_eq' : L = [27, 29, 30] ++ t_22 := by rw [hL_eq, ← hteq]; simp
            clear hL_eq; rename' hL_eq' => hL_eq
            have hL_in : L ∈ (enumSub 4 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [27, 29, 30] ++ t) := by
              rw [List.mem_map]; exact ⟨_, ht_22, by simp [hL_eq]⟩
            exact checkPairs_sound CS CS_ok F huc e _ tbl_19 chunk_19_ok L hL_in hF
          · have ht_21' := hL_r
            have hL_in : L ∈ (enumSub 5 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [27, 29] ++ t) := by
              rw [List.mem_map]; exact ⟨_, ht_21', by simp [hL_eq]⟩
            exact checkPairs_sound CS CS_ok F huc e _ tbl_20 chunk_20_ok L hL_in hF
        · have ht_20' := hL_r
          change _ ∈ (enumSub 5 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (30 :: ·) ++ enumSub 6 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60] at ht_20'
          rcases List.mem_append.mp ht_20' with hL_l | hL_r
          · obtain ⟨t_23, ht_23, hteq⟩ := List.mem_map.mp hL_l
            have hL_eq' : L = [27, 30] ++ t_23 := by rw [hL_eq, ← hteq]; simp
            clear hL_eq; rename' hL_eq' => hL_eq
            have hL_in : L ∈ (enumSub 5 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [27, 30] ++ t) := by
              rw [List.mem_map]; exact ⟨_, ht_23, by simp [hL_eq]⟩
            exact checkPairs_sound CS CS_ok F huc e _ tbl_21 chunk_21_ok L hL_in hF
          · have ht_20'' := hL_r
            have hL_in : L ∈ (enumSub 6 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [27] ++ t) := by
              rw [List.mem_map]; exact ⟨_, ht_20'', by simp [hL_eq]⟩
            exact checkPairs_sound CS CS_ok F huc e _ tbl_22 chunk_22_ok L hL_in hF
      · have hL''' := hL_r
        change _ ∈ (enumSub 6 [30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (29 :: ·) ++ enumSub 7 [30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60] at hL'''
        rcases List.mem_append.mp hL''' with hL_l | hL_r
        · obtain ⟨t_24, ht_24, hteq⟩ := List.mem_map.mp hL_l
          have hL_eq' : L = [29] ++ t_24 := by rw [hL_eq, ← hteq]; simp
          clear hL_eq; rename' hL_eq' => hL_eq
          change _ ∈ (enumSub 5 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (30 :: ·) ++ enumSub 6 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60] at ht_24
          rcases List.mem_append.mp ht_24 with hL_l | hL_r
          · obtain ⟨t_25, ht_25, hteq⟩ := List.mem_map.mp hL_l
            have hL_eq' : L = [29, 30] ++ t_25 := by rw [hL_eq, ← hteq]; simp
            clear hL_eq; rename' hL_eq' => hL_eq
            have hL_in : L ∈ (enumSub 5 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [29, 30] ++ t) := by
              rw [List.mem_map]; exact ⟨_, ht_25, by simp [hL_eq]⟩
            exact checkPairs_sound CS CS_ok F huc e _ tbl_23 chunk_23_ok L hL_in hF
          · have ht_24' := hL_r
            have hL_in : L ∈ (enumSub 6 [39, 43, 45, 46, 51, 53, 54, 57, 58, 60]).map (fun t => [29] ++ t) := by
              rw [List.mem_map]; exact ⟨_, ht_24', by simp [hL_eq]⟩
            exact checkPairs_sound CS CS_ok F huc e _ tbl_24 chunk_24_ok L hL_in hF
        · exact checkPairs_sound CS CS_ok F huc e _ tbl_25 chunk_25_ok L hL_r hF

private lemma mem_masks4 {x : ℕ} (hx : x < 64) (hc : (dec 6 x).card = 4) :
    x ∈ masks4 := by
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hx, by simpa using hc⟩

lemma prove_h2 : OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro m F U T huc hU6 hTF hT7 hT4
  obtain ⟨e, he⟩ := coordinates U hU6
  let pullT : Finset (Finset (Fin 6)) := T.image (pull e)
  have hp_inj : Set.InjOn (pull e) (T : Set (Finset (Fin m))) := by
    intro A hA B hB hab
    have hAe : A ⊆ univ.map e := by rw [he]; exact (hT4 A hA).2
    have hBe : B ⊆ univ.map e := by rw [he]; exact (hT4 B hB).2
    rw [← map_pull_eq e hAe, ← map_pull_eq e hBe, hab]
  have hp_card : pullT.card = 7 := by
    rw [card_image_of_injOn hp_inj, hT7]
  have hcode : ∀ S ∈ pullT, ∃ x ∈ masks4, dec 6 x = S ∧ (dec 6 x).map e ∈ F := by
    intro S hS
    obtain ⟨A, hAT, rfl⟩ := mem_image.mp hS
    obtain ⟨x, hx, hdx⟩ := mem_image.mp (dec_image 6 ▸ mem_univ (pull e A))
    rw [mem_range] at hx
    have hAe : A ⊆ univ.map e := by rw [he]; exact (hT4 A hAT).2
    have hmA : (dec 6 x).map e = A := by rw [hdx]; exact map_pull_eq e hAe
    have hxc : (dec 6 x).card = 4 := by rw [← card_map e, hmA, (hT4 A hAT).1]
    exact ⟨x, mem_masks4 hx hxc, hdx, hmA.symm ▸ hTF hAT⟩
  let X : Finset ℕ := (range 64).filter (fun x => dec 6 x ∈ pullT)
  have hX_img : X.image (dec 6) = pullT := by
    ext S
    simp only [mem_image, X, mem_filter, mem_range]
    constructor
    · rintro ⟨x, ⟨_, hx⟩, rfl⟩
      exact hx
    · intro hS
      obtain ⟨x, hxm, hdx, _⟩ := hcode S hS
      have hxr : x < 64 := by
        have := List.mem_range.mp (List.mem_filter.mp hxm).1
        simpa using this
      exact ⟨x, ⟨hxr, hdx.symm ▸ hS⟩, hdx⟩
  have hX_inj : Set.InjOn (dec 6) (X : Set ℕ) := by
    intro x hx y hy hxy
    simp only [X, mem_coe, mem_filter, mem_range] at hx hy
    exact dec_inj hx.1 hy.1 hxy
  have hX_card : X.card = 7 := by
    rw [← card_image_of_injOn hX_inj, hX_img, hp_card]
  let L : List ℕ := X.sort
  have hL_len : L.length = 7 := by simp [L, hX_card]
  have hL_pw : L.Pairwise (· < ·) := X.sortedLT_sort.pairwise
  have hL_mem : ∀ x ∈ L, x ∈ masks4 := by
    intro x hx
    have hxX : x ∈ X := (X.mem_sort _).mp hx
    obtain ⟨hxr, hxp⟩ := mem_filter.mp hxX
    have hxlt : x < 64 := (mem_range.mp hxr)
    obtain ⟨y, hym, hdy, _⟩ := hcode (dec 6 x) hxp
    have hylt : y < 64 := by
      have := List.mem_range.mp (List.mem_filter.mp hym).1
      simpa using this
    have heq : x = y := dec_inj hxlt hylt hdy.symm
    exact heq ▸ hym
  have hL_in : L ∈ enumSub 7 masks4 :=
    enumSub_complete masks4 7 L hL_len hL_pw hL_mem masks4_pairwise
  have hL_F : ∀ l ∈ L, (dec 6 l).map e ∈ F := by
    intro l hl
    have hlX : l ∈ X := (X.mem_sort _).mp hl
    have hlp : dec 6 l ∈ pullT := (mem_filter.mp hlX).2
    obtain ⟨A, hAT, hAe⟩ := mem_image.mp hlp
    have hAsub : A ⊆ univ.map e := by rw [he]; exact (hT4 A hAT).2
    have hmap : (dec 6 l).map e = A := by rw [← hAe]; exact map_pull_eq e hAsub
    exact hmap.symm ▸ hTF hAT
  exact all7_sound F huc e L hL_in hL_F

end OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H2 :=
  OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2.prove_h2
